/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2CmdNttPolyOp
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 2 Boot, Command-Loop Dispatcher, Cycle Counter & Halt (`Core2Dispatch`)

Pure `BioIsa` streaming execution layer (`Core2Exec`, clock-polymorphic) and verified machine-code
proofs for the entire command-loop harness of `baoweb_2k1p_768_c2` (`0x000..0x0ca`):
- `_start` (`0x000 → 0x020`): initializes `x2 = 0x09e0`, `x3 = 3329`, `st[1..3] = 0`,
  `st[4] = 0x0758`.
- `.Lcmd_loop` + `.Lcmd_jtbl` (`0x020 → entryPc`): pops `cmd` from `FIFO2`, dispatches opcodes
  `0..15` (including direct halt on `15`, cycle readout on `11`, and jump-table dispatch for
  `0..10, 12..14`, recording `st[7] := arg` and `st[0] := clk0`).
- `.Lcmd_done` / `.Lcmd_done_wait` / `.Lrec_cyc` / `.Lwait_own_empty` (`0x06c`/`0x070 → 0x020`):
  records cycle counters `st[1]`/`st[2]` via `x31` and optionally synchronizes on `ev[28]` (`x30`).
- `.Lcmd_get_cyc` (`0x09c → 0x020`): emits `[last_cyc, tot_cyc, clk]` on `FIFO2`, optional reset.
- `.L_cmd_halt` (`0x0b0 → 0x0c8` trapped): zeroizes `x5..x15` and `x26` (`gpioMask = 0`) and traps.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Clock-Polymorphic Pure `BioIsa` Streaming Judgment (`Core2Exec`) -/

/-- Pure `BioIsa` streaming execution of Core 2 with explicit per-step clock traces,
interleaved with peer/host pushes on `FIFO{0,1,2}` (`≠ FIFO3`) and host drains on `FIFO2`.
Zero Kraken TCB types appear in `Core2Exec`. -/
inductive Core2Exec :
    BioCoreState → BioSharedState → BioCoreState → BioSharedState →
    List (FifoId × BitVec 32) → List (BitVec 32) → List BioIoOp → List (BitVec 32) → Prop where
  | refl (c : BioCoreState) (sh : BioSharedState) :
      Core2Exec c sh c sh [] [] [] []
  | coreBurst {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
      {clks : List (BitVec 30)} {ops : List BioIoOp} {pcs : List (BitVec 32)}
      (hex : CoreIoExec 2 c₀ sh₀ clks c₁ sh₁ ops pcs)
      (hsafe : Core2SafeOps ops) :
      Core2Exec c₀ sh₀ c₁ sh₁ [] [] ops pcs
  | peerPush {c : BioCoreState} {sh : BioSharedState} {fid : FifoId} {v : BitVec 32}
      (hne3 : fid ≠ ⟨3, by decide⟩)
      (hlen : (sh.fifos.get fid).entries.length < bioFifoDepth) :
      Core2Exec c sh c
        { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }
        [(fid, v)] [] [] []
  | hostDrain2 {c : BioCoreState} {sh : BioSharedState} {v : BitVec 32} {rest : List (BitVec 32)}
      (hent : (sh.fifos.get ⟨2, by decide⟩).entries = v :: rest) :
      Core2Exec c sh c
        { sh with fifos := sh.fifos.set ⟨2, by decide⟩ ((sh.fifos.get ⟨2, by decide⟩).pop.2) }
        [] [v] [] []
  | trans {c₀ c₁ c₂ : BioCoreState} {sh₀ sh₁ sh₂ : BioSharedState}
      {in₁ in₂ : List (FifoId × BitVec 32)} {out₁ out₂ : List (BitVec 32)}
      {ops₁ ops₂ : List BioIoOp} {pcs₁ pcs₂ : List (BitVec 32)}
      (h₁ : Core2Exec c₀ sh₀ c₁ sh₁ in₁ out₁ ops₁ pcs₁)
      (h₂ : Core2Exec c₁ sh₁ c₂ sh₂ in₂ out₂ ops₂ pcs₂) :
      Core2Exec c₀ sh₀ c₂ sh₂ (in₁ ++ in₂) (out₁ ++ out₂) (ops₁ ++ ops₂) (pcs₁ ++ pcs₂)

theorem Core2Exec.ofStream {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    {inF : List (FifoId × BitVec 32)} {outF : List (BitVec 32)}
    {ops : List BioIoOp} {pcs : List (BitVec 32)}
    (h : Core2StreamExec c₀ sh₀ c₁ sh₁ inF outF ops pcs) :
    Core2Exec c₀ sh₀ c₁ sh₁ inF outF ops pcs := by
  induction h with
  | refl c sh => exact Core2Exec.refl c sh
  | coreBurst hex hs =>
    exact Core2Exec.coreBurst (hex (List.replicate _ 0#30) List.length_replicate) hs
  | peerPush hne hlen => exact Core2Exec.peerPush hne hlen
  | hostDrain2 hent => exact Core2Exec.hostDrain2 hent
  | trans _ _ ih₁ ih₂ => exact Core2Exec.trans ih₁ ih₂

theorem Core2Exec.safeOps {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    {inF : List (FifoId × BitVec 32)} {outF : List (BitVec 32)}
    {ops : List BioIoOp} {pcs : List (BitVec 32)}
    (h : Core2Exec c₀ sh₀ c₁ sh₁ inF outF ops pcs) : Core2SafeOps ops := by
  induction h with
  | refl _ _ => exact core2SafeOps_nil
  | coreBurst _ hs => exact hs
  | peerPush _ _ => exact core2SafeOps_nil
  | hostDrain2 _ => exact core2SafeOps_nil
  | trans _ _ ih₁ ih₂ => exact core2SafeOps_append ih₁ ih₂

theorem Core2Exec.preserves_fifo3_events {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    {inF : List (FifoId × BitVec 32)} {outF : List (BitVec 32)}
    {ops : List BioIoOp} {pcs : List (BitVec 32)}
    (h : Core2Exec c₀ sh₀ c₁ sh₁ inF outF ops pcs) :
    sh₁.fifos.get ⟨3, by decide⟩ = sh₀.fifos.get ⟨3, by decide⟩ ∧
    sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  induction h with
  | refl _ _ => exact ⟨rfl, rfl, rfl⟩
  | coreBurst hex hsafe =>
    have ⟨hf, he⟩ := coreIoExec_fifo3_events_of_safe hex hsafe
    have hfe : ∀ (sh : BioSharedState) (os : List BioIoOp),
        (applyBioIoOps sh os).fifoEvents = sh.fifoEvents := by
      intro sh os
      induction os generalizing sh with
      | nil => rfl
      | cons o rest iho =>
        change (applyBioIoOps (applyBioIoOp sh o) rest).fifoEvents = sh.fifoEvents
        rw [iho]
        cases o <;> rfl
    exact ⟨hf, he, hex.comm_eq.2.2.1.trans (hfe _ _)⟩
  | peerPush hne3 _ => exact ⟨Vec4.get_set_of_ne _ hne3 _, rfl, rfl⟩
  | hostDrain2 _ =>
    exact ⟨Vec4.get_set_of_ne _ (by decide : (⟨2, by decide⟩ : FifoId) ≠ ⟨3, by decide⟩) _,
      rfl, rfl⟩
  | trans _ _ ih₁ ih₂ =>
    exact ⟨ih₂.1.trans ih₁.1, ih₂.2.1.trans ih₁.2.1, ih₂.2.2.trans ih₁.2.2⟩

private theorem vec4_set_get_self' {α : Type} (v : Vec4 α) (i : Fin 4) :
    v.set i (v.get i) = v := by
  rcases v with ⟨a, b, c, d⟩
  rcases i with ⟨n, hn⟩
  have h4 : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;> rfl

private theorem vec4_set_set_same' {α : Type} (v : Vec4 α) (i : Fin 4) (a b : α) :
    (v.set i a).set i b = v.set i b := by
  rcases v with ⟨x0, x1, x2, x3⟩
  rcases i with ⟨n, hn⟩
  have h4 : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;> rfl

/-- Lift any `Core2Exec` derivation directly into pure `BioIsa.BioSystemSteps` (zero Kraken TCB). -/
theorem Core2Exec.to_bioSystemSteps {sys : BioSystem} {c₁ : BioCoreState}
    {sh₁ : BioSharedState} {inF : List (FifoId × BitVec 32)} {outF : List (BitVec 32)}
    {ops : List BioIoOp} {pcs : List (BitVec 32)}
    (hen : sys.coreEnabled.get ⟨2, by decide⟩ = true)
    (h : Core2Exec (sys.cores.get ⟨2, by decide⟩) sys.shared c₁ sh₁ inF outF ops pcs) :
    ∃ evs : List BioEvent,
      BioSystemSteps evs sys
        { sys with cores := sys.cores.set ⟨2, by decide⟩ c₁, shared := sh₁ } := by
  suffices hGen : ∀ (c₀ c₁ : BioCoreState) (sh₀ sh₁ : BioSharedState) inF outF ops pcs,
      Core2Exec c₀ sh₀ c₁ sh₁ inF outF ops pcs →
      ∀ s : BioSystem, s.coreEnabled.get ⟨2, by decide⟩ = true →
        s.cores.get ⟨2, by decide⟩ = c₀ → s.shared = sh₀ →
        ∃ evs : List BioEvent, BioSystemSteps evs s
          { s with cores := s.cores.set ⟨2, by decide⟩ c₁, shared := sh₁ } from
    hGen _ _ _ _ _ _ _ _ h sys hen rfl rfl
  intro c₀ c₁ sh₀ sh₁ inF outF ops pcs h
  induction h with
  | refl c sh =>
    intro s _ hcg hsh
    refine ⟨[], ?_⟩
    have hEq : { s with cores := s.cores.set ⟨2, by decide⟩ c, shared := sh } = s := by
      cases s
      simp only [BioSystem.mk.injEq] at *
      exact ⟨by rw [← hcg]; exact vec4_set_get_self' _ _, trivial, trivial, hsh.symm⟩
    rw [hEq]
    exact BioSystemSteps.nil _
  | @coreBurst c₀ c₁ sh₀ sh₁ clks ops pcs hex _ =>
    intro s henS hcg hsh
    have hrun : Bio.Verify.CoreRefines.bioCoreSteps ⟨2, by decide⟩ c₀ sh₀ (nonQuantumEnvs clks) =
        (c₁, sh₁) := hex.run_eq
    have hl := bioSystemSteps_coreRun_lift s ⟨2, by decide⟩ clks henS
    rw [hcg, hsh, hrun] at hl
    exact ⟨clks.map fun clk => .coreStep ⟨2, by decide⟩ clk, hl⟩
  | @peerPush c sh fid v _ _ =>
    intro s _ hcg hsh
    refine ⟨[.host (.pushFifo fid v)], ?_⟩
    have h1 : (stepSystem s (.host (.pushFifo fid v))).1 =
        { s with cores := s.cores.set ⟨2, by decide⟩ c,
                 shared := { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) } } := by
      cases s
      simp only [stepSystem, applyHostAction, BioSystem.mk.injEq] at *
      exact ⟨by rw [← hcg]; exact (vec4_set_get_self' _ _).symm, trivial, trivial,
        by subst hsh; rfl⟩
    exact BioSystemSteps.cons h1 (BioSystemSteps.nil _)
  | @hostDrain2 c sh v rest _ =>
    intro s _ hcg hsh
    refine ⟨[.host (.popFifo ⟨2, by decide⟩)], ?_⟩
    have h1 : (stepSystem s (.host (.popFifo ⟨2, by decide⟩))).1 =
        { s with
          cores := s.cores.set ⟨2, by decide⟩ c
          shared :=
            { sh with fifos := sh.fifos.set ⟨2, by decide⟩ (sh.fifos.get ⟨2,
                                                     by decide⟩).pop.2 } } := by
      cases s
      simp only [stepSystem, applyHostAction, BioSystem.mk.injEq] at *
      exact ⟨by rw [← hcg]; exact (vec4_set_get_self' _ _).symm, trivial, trivial,
        by subst hsh; rfl⟩
    exact BioSystemSteps.cons h1 (BioSystemSteps.nil _)
  | @trans c₀ c₁ c₂ sh₀ sh₁ sh₂ in₁ in₂ out₁ out₂ ops₁ ops₂ pcs₁ pcs₂ _ _ ih₁ ih₂ =>
    intro s henS hcg hsh
    obtain ⟨evs₁, h₁⟩ := ih₁ s henS hcg hsh
    let sMid := { s with cores := s.cores.set ⟨2, by decide⟩ c₁, shared := sh₁ }
    obtain ⟨evs₂, h₂⟩ := ih₂ sMid henS (by dsimp only [sMid]; exact Vec4.get_set_same _ _ _) rfl
    have hEq : { sMid with cores := sMid.cores.set ⟨2, by decide⟩ c₂, shared := sh₂ } =
        { s with cores := s.cores.set ⟨2, by decide⟩ c₂, shared := sh₂ } := by
      dsimp only [sMid]
      exact congrArg (fun cs => { s with cores := cs, shared := sh₂ })
        (vec4_set_set_same' s.cores ⟨2, by decide⟩ c₁ c₂)
    rw [hEq] at h₂
    have hApp : ∀ {e₁ e₂ s₀ s₁ s₂}, BioSystemSteps e₁ s₀ s₁ → BioSystemSteps e₂ s₁ s₂ →
        BioSystemSteps (e₁ ++ e₂) s₀ s₂ := by
      intro e₁ e₂ s₀ s₁ s₂ ha hb
      induction ha with
      | nil _ => exact hb
      | cons hstep _ iha => exact BioSystemSteps.cons hstep (iha hb)
    exact ⟨evs₁ ++ evs₂, hApp h₁ h₂⟩

/-! ## 2. Core 2 Ready-at-`.Lcmd_loop` Invariant (`Core2LoopInv`) & Boot (`_start`) -/

/-- Pure `BioIsa` invariant at `.Lcmd_loop` (`pc = 0x020`): Core 2 is running `baoweb_2k1p_768_c2`
with initialized `x2 = 0x09e0`, `x3 = 3329`, `st[4] = 0x0758`, empty `FIFO{0,1,2}`, and
`Core2Fifo2EmptyEvCfg` armed (`ev[28]` fires when `FIFO2` is empty). -/
def Core2LoopInv (st : Fin 392 → BitVec 32) (c : BioCoreState) (sh : BioSharedState) : Prop :=
  c.trapped = false ∧ c.pendingWb = none ∧ c.pc = 0x020#32 ∧
  c.regs.get .x2 = 0x09e0#32 ∧ c.regs.get .x3 = 3329#32 ∧
  st ⟨4, by decide⟩ = 0x0758#32 ∧
  Core2ImemLoaded sh.imems ∧
  readBioWords 2 sh 0x09e0#32 392 = List.ofFn st ∧
  (∀ f : Fin 3, (sh.fifos.get ⟨f.val, by omega⟩).entries = []) ∧
  Core2Fifo2EmptyEvCfg sh.fifoEvents

/-- Initial stack state after `_start` (`0x000 → 0x020`). -/
noncomputable def c2BootStack (st : Fin 392 → BitVec 32) : Fin 392 → BitVec 32 :=
  c2StackSet (c2StackSet (c2StackSet (c2StackSet st ⟨2, by decide⟩ 0#32)
    ⟨1, by decide⟩ 0#32) ⟨3, by decide⟩ 0#32) ⟨4, by decide⟩ 0x0758#32

/-- **Boot `_start` (`0x000 → 0x020`) `Core2Exec` Spec:** establishes `Core2LoopInv` on
`c2BootStack st` while preserving `FIFO3` and `eventBits`. -/
theorem core2_boot_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st : Fin 392 → BitVec 32}
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0x000#32)
    (him : Core2ImemLoaded sh₀.imems)
    (hst : readBioWords 2 sh₀ 0x09e0#32 392 = List.ofFn st)
    (hemp : ∀ f : Fin 3, (sh₀.fifos.get ⟨f.val, by omega⟩).entries = [])
    (hcfg : Core2Fifo2EmptyEvCfg sh₀.fifoEvents) :
    ∃ c₁ sh₁,
      Core2Exec c₀ sh₀ c₁ sh₁ [] [] [] (fetchPcsOfLeak c2StartLeak) ∧
      Core2LoopInv (c2BootStack st) c₁ sh₁ ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  obtain ⟨r1, hR, h2, h3, _⟩ := c2_start_spec c₀.toScratchRegFile st {}
  obtain ⟨c₁, sh₁, hEx, hnt1, hnp1, hpc1, hreg1, _, _, him1, hst1, hfif1, hev1, hfev1⟩ :=
    c2Reach_to_coreIoExec (by decide) (by decide) (by decide) hnt hnp hpc him hst hR
      c2StartLeak_safe
  refine ⟨c₁, sh₁,
    Core2Exec.coreBurst (hEx (List.replicate _ 0#30) List.length_replicate) core2SafeOps_nil,
    ⟨hnt1, hnp1, hpc1, by rw [hreg1 .x2 (by decide), h2], by rw [hreg1 .x3 (by decide), h3],
      by unfold c2BootStack; exact c2StackSet_same _ _ _,
      him1, hst1, fun f => by rw [hfif1]; exact hemp f, by rw [hfev1]; exact hcfg⟩,
    hfif1, hev1, hfev1⟩

/-! ## 3. `.Lwait_own_empty` (`0x088 → 0x020`) & `.Lcmd_done{,_wait}` (`0x06c`/`0x070 → 0x020`) -/

/-- Exact PC trace of `.Lwait_own_empty` (`0x088 → 0x020`). -/
def c2WaitEmptyPcs : List (BitVec 32) :=
  [0x088#32, 0x08c#32, 0x090#32, 0x094#32, 0x098#32, 0x09a#32]

/-- **`.Lwait_own_empty` (`0x088 → 0x020`) `Core2Exec` Spec:** arms `x27 = 0x1000_0000`,
synchronizes on `x30` (`ev[28]`, satisfied when `FIFO2` is empty under `Core2Fifo2EmptyEvCfg`),
and returns to `.Lcmd_loop` (`0x020`). -/
theorem core2_wait_own_empty_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st : Fin 392 → BitVec 32}
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0x088#32)
    (hx2 : c₀.regs.get .x2 = 0x09e0#32) (hx3 : c₀.regs.get .x3 = 3329#32)
    (hst4 : st ⟨4, by decide⟩ = 0x0758#32)
    (him : Core2ImemLoaded sh₀.imems)
    (hst : readBioWords 2 sh₀ 0x09e0#32 392 = List.ofFn st)
    (hemp : ∀ f : Fin 3, (sh₀.fifos.get ⟨f.val, by omega⟩).entries = [])
    (hcfg : Core2Fifo2EmptyEvCfg sh₀.fifoEvents) :
    ∃ c₁ sh₁ ops,
      Core2Exec c₀ sh₀ c₁ sh₁ [] [] ops c2WaitEmptyPcs ∧
      Core2LoopInv st c₁ sh₁ ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  have n0 := c2_step_imm (d := ⟨c₀.toScratchRegFile, mkCore2Mem st, {}⟩) (rd := .x0) (v := 0#32)
    (by decide) (c2_fd 0x088 4 ⟨.ADDI .x0 .x0 (.int64 0)⟩ (by decide +kernel))
    (Or.inl ⟨.x0, 0, rfl, by rw [RegFile.get_x0]; decide⟩)
  rw [RegFile.set_x0] at n0
  have n1 := c2_step_imm (d := ⟨c₀.toScratchRegFile, mkCore2Mem st, {}⟩) (rd := .x0) (v := 0#32)
    (by decide) (c2_fd 0x08c 4 ⟨.ADDI .x0 .x0 (.int64 0)⟩ (by decide +kernel))
    (Or.inl ⟨.x0, 0, rfl, by rw [RegFile.get_x0]; decide⟩)
  rw [RegFile.set_x0] at n1
  have n2 := c2_step_imm (d := ⟨c₀.toScratchRegFile, mkCore2Mem st, {}⟩) (rd := .x14)
    (v := 0x10000000#32) (by decide)
    (c2_fd 0x090 4 ⟨.LUI .x14 (.int64 65536)⟩ (by decide +kernel))
    (Or.inr (Or.inl ⟨65536, rfl, by decide⟩))
  let rn1 := c₀.toScratchRegFile.set .x14 0x10000000#32
  have n3 := c2_step_imm (d := ⟨rn1, mkCore2Mem st, {}⟩) (rd := .x27) (v := 0x10000000#32)
    (by decide) (c2_fd 0x094 4 ⟨.ADDI .x27 .x14 (.int64 0)⟩ (by decide +kernel))
    (Or.inl ⟨.x14, 0, rfl, by dsimp only [rn1]; rw [RegFile.get_set_same _ (by decide)]; decide⟩)
  let rn2 := rn1.set .x27 0x10000000#32
  obtain ⟨cA, shA, hExA, hntA, hnpA, hpcA, hregA, _, h27A, himA, hstA, hfifA, hevA, hfevA⟩ :=
    c2Reach_to_coreIoExec (by decide) (by decide) (by decide) hnt hnp hpc him hst
      (((n0.trans n1).trans n2).trans n3) (c2LeakSafe_check_events _ (by decide +kernel))
  have h27Val : cA.eventMask = 0x10000000#32 := by
    rw [h27A]; dsimp only [rn2]; exact RegFile.get_set_same _ (by decide) _
  have hReady : (cA.eventMask &&& shA.aggregatedEvents) ≠ 0#32 := by
    rw [h27Val]
    exact core2Fifo2Empty_enables_ev28 (by rw [hfevA]; exact hcfg)
      (by rw [hfifA]; exact hemp ⟨2, by decide⟩)
  have hEv := core2_io_evWait (c := cA) (sh := shA) (pc := 0x098) (sz := 2) (rd := .x14)
    (ins := ⟨.ADD .x14 .x0 .x30⟩) 0#30 hntA hnpA hpcA himA
    (by decide +kernel) (Or.inr rfl) (by decide) (by decide) (Or.inr hReady)
  let cB : BioCoreState :=
    { cA with pc := ((0x098#32 &&& ~~~1#32) + 2#32) &&& ~~~1#32,
              regs := cA.regs.set .x14 shA.aggregatedEvents }
  have hpcB : cB.pc = 0x09a#32 := by dsimp only [cB]; decide
  have j0 := c2_step_jal (d := ⟨cB.toScratchRegFile, mkCore2Mem st, {}⟩) (tgt := 0x020)
    (by decide) (by decide) (by decide)
    (c2_fd 0x09a 2 ⟨.JAL .x0 (.int64 (-122))⟩ (by decide +kernel)) (by decide)
  rw [RegFile.set_x0] at j0
  obtain ⟨c1, sh1, hEx1, hnt1, hnp1, hpc1, hreg1, _, _, him1, hst1, hfif1, hev1, hfev1⟩ :=
    c2Reach_to_coreIoExec (core₀ := cB) (by decide) (by decide) (by decide) hntA hnpA hpcB
      himA hstA j0 (c2LeakSafe_check_events _ (by decide +kernel))
  have hB1 := Core2Exec.coreBurst (hExA (List.replicate _ 0#30) List.length_replicate)
    core2SafeOps_nil
  have hB2 := Core2Exec.coreBurst (by simpa only [hpcA] using hEv.1) hEv.2
  have hB3 := Core2Exec.coreBurst (hEx1 (List.replicate _ 0#30) List.length_replicate)
    core2SafeOps_nil
  have hTot := (hB1.trans hB2).trans hB3
  exact ⟨c1, sh1, _,
    by simpa only [c2WaitEmptyPcs, fetchPcsOfLeak_append, fetchPcsOfLeak, List.nil_append,
      List.append_nil, List.cons_append, List.append_assoc] using hTot,
    ⟨hnt1, hnp1, hpc1,
      by rw [hreg1 .x2 (by decide), cB.toScratchRegFile_get_lt16 (by decide)]
         dsimp only [cB]; rw [BioRegs.get_set_of_ne _ (by decide), hregA .x2 (by decide)]
         dsimp only [rn2, rn1]
         rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
           c₀.toScratchRegFile_get_lt16 (by decide), hx2],
      by rw [hreg1 .x3 (by decide), cB.toScratchRegFile_get_lt16 (by decide)]
         dsimp only [cB]; rw [BioRegs.get_set_of_ne _ (by decide), hregA .x3 (by decide)]
         dsimp only [rn2, rn1]
         rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
           c₀.toScratchRegFile_get_lt16 (by decide), hx3],
      hst4, him1, hst1, fun f => by rw [hfif1, hfifA]; exact hemp f,
      by rw [hfev1, hfevA]; exact hcfg⟩,
    hfif1.trans hfifA, hev1.trans hevA, hfev1.trans hfevA⟩

/-- Updated stack after `.Lrec_cyc` records `clkEnd - st[0]` (masked to 30 bits) into `st[1]`
and adds it to `st[2]`. -/
noncomputable def c2RecCycStack (st : Fin 392 → BitVec 32) (clkEnd : BitVec 30) :
    Fin 392 → BitVec 32 :=
  let diff := (((2#2 ++ clkEnd) - st ⟨0, by decide⟩) <<< 2).ushiftRight 2
  c2StackSet (c2StackSet st ⟨1, by decide⟩ diff) ⟨2, by decide⟩ (st ⟨2, by decide⟩ + diff)

/-- Exact PC trace of `.Lcmd_done` (`waitEmpty = false`, `0x070 → 0x020`) or `.Lcmd_done_wait`
(`waitEmpty = true`, `0x06c → 0x020`). -/
def c2CmdDonePcs (waitEmpty : Bool) : List (BitVec 32) :=
  (if waitEmpty then [0x06c#32, 0x06e#32] else [0x070#32]) ++
  [0x074#32, 0x076#32, 0x078#32, 0x07a#32, 0x07c#32, 0x07e#32, 0x080#32, 0x082#32,
   0x084#32, 0x086#32] ++
  (if waitEmpty then c2WaitEmptyPcs else [])

/-- **`.Lcmd_done` / `.Lcmd_done_wait` (`0x070`/`0x06c → 0x020`) `Core2Exec` Spec:**
records cycle diff into `st[1]`/`st[2]` via `x31` (`clkEnd`), optionally waits on `ev[28]`,
and restores `Core2LoopInv` on `c2RecCycStack st clkEnd`. -/
theorem core2_cmd_done_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st : Fin 392 → BitVec 32} (waitEmpty : Bool) (clkEnd : BitVec 30)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = if waitEmpty then 0x06c#32 else 0x070#32)
    (hx2 : c₀.regs.get .x2 = 0x09e0#32) (hx3 : c₀.regs.get .x3 = 3329#32)
    (hst4 : st ⟨4, by decide⟩ = 0x0758#32)
    (him : Core2ImemLoaded sh₀.imems)
    (hst : readBioWords 2 sh₀ 0x09e0#32 392 = List.ofFn st)
    (hemp : ∀ f : Fin 3, (sh₀.fifos.get ⟨f.val, by omega⟩).entries = [])
    (hcfg : Core2Fifo2EmptyEvCfg sh₀.fifoEvents) :
    let st' := c2RecCycStack st clkEnd
    ∃ c₁ sh₁ ops,
      Core2Exec c₀ sh₀ c₁ sh₁ [] [] ops (c2CmdDonePcs waitEmpty) ∧
      Core2LoopInv st' c₁ sh₁ ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  intro st'
  -- Step 1: `0x06c..0x06e` or `0x070` → `0x074` with `x12 = if waitEmpty then 1 else 0`
  have hPre : ∃ cA shA,
      Core2Exec c₀ sh₀ cA shA [] [] []
        (if waitEmpty then [0x06c#32, 0x06e#32] else [0x070#32]) ∧
      cA.trapped = false ∧ cA.pendingWb = none ∧ cA.pc = 0x074#32 ∧
      cA.regs.get .x2 = 0x09e0#32 ∧ cA.regs.get .x3 = 3329#32 ∧
      cA.regs.get .x12 = (if waitEmpty then 1#32 else 0#32) ∧
      Core2ImemLoaded shA.imems ∧ readBioWords 2 shA 0x09e0#32 392 = List.ofFn st ∧
      shA.fifos = sh₀.fifos ∧ shA.eventBits = sh₀.eventBits ∧
      shA.fifoEvents = sh₀.fifoEvents := by
    cases waitEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte] at hpc ⊢
      have p0 := c2_step_imm (d := ⟨c₀.toScratchRegFile, mkCore2Mem st, {}⟩) (rd := .x12)
        (v := 0#32) (by decide) (c2_fd 0x070 4 ⟨.ADDI .x12 .x0 (.int64 0)⟩ (by decide +kernel))
        (Or.inl ⟨.x0, 0, rfl, by rw [RegFile.get_x0]; decide⟩)
      obtain ⟨cA, shA, hEx, hntA, hnpA, hpcA, hregA, _, _, himA, hstA, hfifA, hevA, hfevA⟩ :=
        c2Reach_to_coreIoExec (by decide) (by decide) (by decide) hnt hnp hpc him hst p0
          (c2LeakSafe_check_events _ (by decide +kernel))
      exact ⟨cA, shA,
        by simpa only [fetchPcsOfLeak] using
          Core2Exec.coreBurst (hEx (List.replicate _ 0#30) List.length_replicate) core2SafeOps_nil,
        hntA, hnpA, hpcA,
        by rw [hregA .x2 (by decide), RegFile.get_set_of_ne _ (by decide),
          c₀.toScratchRegFile_get_lt16 (by decide), hx2],
        by rw [hregA .x3 (by decide), RegFile.get_set_of_ne _ (by decide),
          c₀.toScratchRegFile_get_lt16 (by decide), hx3],
        by rw [hregA .x12 (by decide), RegFile.get_set_same _ (by decide)],
        himA, hstA, hfifA, hevA, hfevA⟩
    · simp only [↓reduceIte] at hpc ⊢
      have p0 := c2_step_imm (d := ⟨c₀.toScratchRegFile, mkCore2Mem st, {}⟩) (rd := .x12)
        (v := 1#32) (by decide) (c2_fd 0x06c 2 ⟨.ADDI .x12 .x0 (.int64 1)⟩ (by decide +kernel))
        (Or.inl ⟨.x0, 1, rfl, by rw [RegFile.get_x0]; decide⟩)
      let rp1 := c₀.toScratchRegFile.set .x12 1#32
      have p1 := c2_step_jal (d := ⟨rp1, mkCore2Mem st, {}⟩) (tgt := 0x074)
        (by decide) (by decide) (by decide)
        (c2_fd 0x06e 2 ⟨.JAL .x0 (.int64 6)⟩ (by decide +kernel)) (by decide)
      rw [RegFile.set_x0] at p1
      obtain ⟨cA, shA, hEx, hntA, hnpA, hpcA, hregA, _, _, himA, hstA, hfifA, hevA, hfevA⟩ :=
        c2Reach_to_coreIoExec (by decide) (by decide) (by decide) hnt hnp hpc him hst
          (p0.trans p1) (c2LeakSafe_check_events _ (by decide +kernel))
      exact ⟨cA, shA,
        by simpa only [fetchPcsOfLeak_append, fetchPcsOfLeak, List.cons_append, List.nil_append]
          using Core2Exec.coreBurst (hEx (List.replicate _ 0#30) List.length_replicate)
            core2SafeOps_nil,
        hntA, hnpA, hpcA,
        by rw [hregA .x2 (by decide)]; dsimp only [rp1]
           rw [RegFile.get_set_of_ne _ (by decide), c₀.toScratchRegFile_get_lt16 (by decide), hx2],
        by rw [hregA .x3 (by decide)]; dsimp only [rp1]
           rw [RegFile.get_set_of_ne _ (by decide), c₀.toScratchRegFile_get_lt16 (by decide), hx3],
        by rw [hregA .x12 (by decide)]; dsimp only [rp1]
           exact RegFile.get_set_same _ (by decide) _,
        himA, hstA, hfifA, hevA, hfevA⟩
  obtain ⟨cA, shA, hExA, hntA, hnpA, hpcA, h2A, h3A, h12A, himA, hstA, hfifA, hevA, hfevA⟩ := hPre
  -- Step 2: `0x074: c.mv x10, x31`
  have hClk := core2_io_clkRead (c := cA) (sh := shA) (pc := 0x074) (sz := 2) (rd := .x10)
    (ins := ⟨.ADD .x10 .x0 .x31⟩) clkEnd hntA hnpA hpcA himA
    (by decide +kernel) (Or.inr rfl) (by decide) (by decide)
  let cB : BioCoreState :=
    { cA with pc := ((0x074#32 &&& ~~~1#32) + 2#32) &&& ~~~1#32,
              regs := cA.regs.set .x10 (2#2 ++ clkEnd) }
  have hpcB : cB.pc = 0x076#32 := by dsimp only [cB]; decide
  have hB2 : cB.regs.get .x2 = 0x09e0#32 := by
    dsimp only [cB]; rw [BioRegs.get_set_of_ne _ (by decide), h2A]
  have hB3 : cB.regs.get .x3 = 3329#32 := by
    dsimp only [cB]; rw [BioRegs.get_set_of_ne _ (by decide), h3A]
  have hB10 : cB.regs.get .x10 = 2#2 ++ clkEnd := by
    dsimp only [cB]; exact BioRegs.get_set_same _ (by decide) (by decide) _
  have hB12 : cB.regs.get .x12 = if waitEmpty then 1#32 else 0#32 := by
    dsimp only [cB]; rw [BioRegs.get_set_of_ne _ (by decide), h12A]
  -- Step 3: `0x076..0x086 → 0x020` (if `!waitEmpty`) or `0x088` (if `waitEmpty`)
  let diff := (((2#2 ++ clkEnd) - st ⟨0, by decide⟩) <<< 2).ushiftRight 2
  let st1 := c2StackSet st ⟨1, by decide⟩ diff
  have r0 := c2_step_lw_stack (regs := cB.toScratchRegFile) (st := st) (csrs := {})
    (idx := ⟨0, by decide⟩) (by decide)
    (c2_fd 0x076 2 ⟨.LW .x11 { base := .x2, offset := .int64 0 }⟩ (by decide +kernel))
    (by rw [cB.toScratchRegFile_get_lt16 (by decide), hB2]; decide)
  let rr1 := cB.toScratchRegFile.set .x11 (st ⟨0, by decide⟩)
  have r1 := c2_step_alu3 (d := ⟨rr1, mkCore2Mem st, {}⟩) (rd := .x10)
    (v := (2#2 ++ clkEnd) - st ⟨0, by decide⟩) (by decide)
    (c2_fd 0x078 2 ⟨.SUB .x10 .x10 .x11⟩ (by decide +kernel))
    (Or.inr (Or.inl ⟨.x10, .x11, rfl, by
      dsimp only [rr1]; rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
        cB.toScratchRegFile_get_lt16 (by decide), hB10]⟩))
  let rr2 := rr1.set .x10 ((2#2 ++ clkEnd) - st ⟨0, by decide⟩)
  have r2 := c2_step_imm (d := ⟨rr2, mkCore2Mem st, {}⟩) (rd := .x10)
    (v := ((2#2 ++ clkEnd) - st ⟨0, by decide⟩) <<< 2) (by decide)
    (c2_fd 0x07a 2 ⟨.SLLI .x10 .x10 2⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x10, 2, rfl, by decide, by
      dsimp only [rr2]; rw [RegFile.get_set_same _ (by decide)]⟩))))))
  let rr3 := rr2.set .x10 (((2#2 ++ clkEnd) - st ⟨0, by decide⟩) <<< 2)
  have r3 := c2_step_imm (d := ⟨rr3, mkCore2Mem st, {}⟩) (rd := .x10) (v := diff) (by decide)
    (c2_fd 0x07c 2 ⟨.SRLI .x10 .x10 2⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x10, 2, rfl, by decide, by
      dsimp only [rr3, diff]; rw [RegFile.get_set_same _ (by decide)]⟩))))))
  let rr4 := rr3.set .x10 diff
  have hrr4_2 : rr4.get .x2 = 0x09e0#32 := by
    dsimp only [rr4, rr3, rr2, rr1]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      cB.toScratchRegFile_get_lt16 (by decide), hB2]
  have r4 := c2_step_sw_stack (regs := rr4) (st := st) (csrs := {}) (idx := ⟨1, by decide⟩)
    (by decide) (c2_fd 0x07e 2 ⟨.SW .x10 { base := .x2, offset := .int64 4 }⟩ (by decide +kernel))
    (by rw [hrr4_2]; decide)
  rw [RegFile.get_set_same _ (by decide)] at r4
  have hst1_2 : st1 ⟨2, by decide⟩ = st ⟨2, by decide⟩ := by
    dsimp only [st1]
    exact c2StackSet_ne st (by decide : (⟨2, by decide⟩ : Fin 392) ≠ ⟨1, by decide⟩) diff
  have r5 := c2_step_lw_stack (regs := rr4) (st := st1) (csrs := {}) (idx := ⟨2, by decide⟩)
    (by decide) (c2_fd 0x080 2 ⟨.LW .x11 { base := .x2, offset := .int64 8 }⟩ (by decide +kernel))
    (by rw [hrr4_2]; decide)
  rw [hst1_2] at r5
  let rr5 := rr4.set .x11 (st ⟨2, by decide⟩)
  have r6 := c2_step_alu3 (d := ⟨rr5, mkCore2Mem st1, {}⟩) (rd := .x11)
    (v := st ⟨2, by decide⟩ + diff) (by decide)
    (c2_fd 0x082 2 ⟨.ADD .x11 .x11 .x10⟩ (by decide +kernel))
    (Or.inl ⟨.x11, .x10, rfl, by
      dsimp only [rr5, rr4]; rw [RegFile.get_set_same _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]⟩)
  let rr6 := rr5.set .x11 (st ⟨2, by decide⟩ + diff)
  have hrr6Pres : ∀ r, r ≠ .x10 → r ≠ .x11 → rr6.get r = cB.toScratchRegFile.get r := by
    intro r h10 h11
    dsimp only [rr6, rr5, rr4, rr3, rr2, rr1]
    rw [RegFile.get_set_of_ne _ h11.symm, RegFile.get_set_of_ne _ h11.symm,
      RegFile.get_set_of_ne _ h10.symm, RegFile.get_set_of_ne _ h10.symm,
      RegFile.get_set_of_ne _ h10.symm, RegFile.get_set_of_ne _ h11.symm]
  have r7 := c2_step_sw_stack (regs := rr6) (st := st1) (csrs := {}) (idx := ⟨2, by decide⟩)
    (by decide) (c2_fd 0x084 2 ⟨.SW .x11 { base := .x2, offset := .int64 8 }⟩ (by decide +kernel))
    (by rw [hrr6Pres .x2 (by decide) (by decide), cB.toScratchRegFile_get_lt16 (by decide), hB2]
        decide)
  rw [RegFile.get_set_same _ (by decide)] at r7
  have hbeq : (rr6.get .x12 == rr6.get .x0) = !waitEmpty := by
    rw [hrr6Pres .x12 (by decide) (by decide), cB.toScratchRegFile_get_lt16 (by decide),
      hB12, RegFile.get_x0]
    cases waitEmpty <;> decide
  have r8 := c2_step_branch (d := ⟨rr6, mkCore2Mem st', {}⟩) (tgt := 0x020)
    (taken := !waitEmpty) (by decide) (by decide) (by decide)
    (c2_fd 0x086 2 ⟨.BEQ .x12 .x0 (.int64 (-102))⟩ (by decide +kernel))
    (Or.inl ⟨.x12, .x0, rfl, hbeq⟩) (by decide)
  obtain ⟨cC, shC, hExC, hntC, hnpC, hpcC, hregC, _, _, himC, hstC, hfifC, hevC, hfevC⟩ :=
    c2Reach_to_coreIoExec (core₀ := cB) (by decide) (by decide) (by cases waitEmpty <;> decide)
      hntA hnpA hpcB himA hstA
      ((((((((r0.trans r1).trans r2).trans r3).trans r4).trans r5).trans r6).trans r7).trans r8)
      (by cases waitEmpty <;> exact c2LeakSafe_check_events _ (by decide +kernel))
  have hC2 : cC.regs.get .x2 = 0x09e0#32 := by
    rw [hregC .x2 (by decide), hrr6Pres .x2 (by decide) (by decide),
      cB.toScratchRegFile_get_lt16 (by decide), hB2]
  have hC3 : cC.regs.get .x3 = 3329#32 := by
    rw [hregC .x3 (by decide), hrr6Pres .x3 (by decide) (by decide),
      cB.toScratchRegFile_get_lt16 (by decide), hB3]
  have hst'4 : st' ⟨4, by decide⟩ = 0x0758#32 := by
    dsimp only [st', c2RecCycStack]
    rw [c2StackSet_ne _ (by decide), c2StackSet_ne _ (by decide), hst4]
  have hRunMid := (hExA.trans (Core2Exec.coreBurst (by
                                                      simpa only [hpcA] using hClk.1) hClk.2)).trans
    (Core2Exec.coreBurst (hExC (List.replicate _ 0#30) List.length_replicate) core2SafeOps_nil)
  cases waitEmpty
  · simp only [Bool.not_false, ↓reduceIte] at hpcC
    exact ⟨cC, shC, _,
      by simpa only [c2CmdDonePcs, Bool.false_eq_true, ↓reduceIte, fetchPcsOfLeak_append,
        fetchPcsOfLeak, List.nil_append, List.append_nil, List.cons_append, List.append_assoc]
        using hRunMid,
      ⟨hntC, hnpC, hpcC, hC2, hC3, hst'4, himC, hstC,
        fun f => by rw [hfifC, hfifA]; exact hemp f, by rw [hfevC, hfevA]; exact hcfg⟩,
      hfifC.trans hfifA, hevC.trans hevA, hfevC.trans hfevA⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpcC
    obtain ⟨c1, sh1, opsW, hExW, hInv1, hfif1, hev1, hfev1⟩ :=
      core2_wait_own_empty_exec hntC hnpC hpcC hC2 hC3 hst'4 himC hstC
        (fun f => by rw [hfifC, hfifA]; exact hemp f) (by rw [hfevC, hfevA]; exact hcfg)
    exact ⟨c1, sh1, _,
      by simpa only [c2CmdDonePcs, ↓reduceIte, fetchPcsOfLeak_append, fetchPcsOfLeak,
        List.nil_append, List.append_nil, List.cons_append, List.append_assoc]
        using hRunMid.trans hExW,
      hInv1, hfif1.trans (hfifC.trans hfifA), hev1.trans (hevC.trans hevA),
      hfev1.trans (hfevC.trans hfevA)⟩


end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
