/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1.GhashObsBridge
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 3 GHASH Unbounded Idle Poll Loop (`BaoWeb3Plus1.GhashIdlePoll`)

Private-helper module proving that once Core 3 finishes a GHASH job and sits at `mailbox_poll`
(`pc = 0x10#32`, `mbCmd = lastAck`), ANY arbitrary number `n : Nat` of subsequent Core 3 steps:
1. Loops cleanly through `{0x10, 0x14, 0x16, 0x18, 0x1c, 0x1e, 0x20, 0x22} ⊆ ghashValidPcs`,
2. Preserves the ENTIRE `BioSharedState` bit-for-bit (`sh₁ = sh₀`, zero stores),
3. Preserves `trapped = false`, `pendingWb = none`, `NoQuantumAccess 3`, `StepPrecondStream 3`,
4. Emits a 100% secret-independent `(pc, bdmaBusAddr?, status)` trace (`bioBdmaObsList 3`) and
   `pc` sequence for EVERY prefix length `n : Nat`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Idle Poll Loop Leak Traces, PCs, and BDMA Observations -/

/-- Exact `LeakTrace` of the 16-iteration spin delay (`0x1e, 0x20` repeated `k` times). -/
noncomputable def idleDelayLeak : Nat → LeakTrace 32
  | 0 => []
  | 1 => [.fetch 0x1e#32 2, .fetch 0x20#32 2, .branch false]
  | k + 2 => [.fetch 0x1e#32 2, .fetch 0x20#32 2, .branch true] ++ idleDelayLeak (k + 1)

/-- Exact `LeakTrace` of `mailbox_poll` entry (`0x10` → `0x16`, `2` steps). -/
noncomputable def idleEntryLeak : LeakTrace 32 :=
  [.fetch 0x10#32 4, .fetch 0x14#32 2, .load 0x02FC#32 .W32]

/-- Exact `LeakTrace` of one idle poll iteration (`0x16` → `0x16`, `36` steps). -/
noncomputable def idleIterLeak : LeakTrace 32 :=
  [.fetch 0x16#32 2, .load 0x50000004#32 .W32, .fetch 0x18#32 4, .branch false,
   .fetch 0x1c#32 2] ++ idleDelayLeak 16 ++ [.fetch 0x22#32 2, .jump]

/-- Exact `LeakTrace` of `idleEntryLeak` followed by `q` idle iterations (`2 + 36 * q` steps). -/
noncomputable def idlePollLeak (q : Nat) : LeakTrace 32 :=
  idleEntryLeak ++ (List.replicate q idleIterLeak).flatten

/-- Exact PC list of `idlePollLeak q`. -/
noncomputable def idlePollPcs (q : Nat) : List (BitVec 32) :=
  fetchPcsOfLeak (idlePollLeak q)

/-- Exact `(pc, bdmaBusAddr?, status)` trace of `idlePollLeak q`. -/
noncomputable def idlePollBdmaObs (cfg : FilterConfig) (q : Nat) : List BioObsEvent :=
  bdmaObsOfExtLeak cfg (extBusLeak (idlePollLeak q))

/-- The 8 valid PCs visited by Core 3 during the idle `mailbox_poll` loop. -/
def ghashIdleLoopPcs : List (BitVec 32) :=
  [0x10#32, 0x14#32, 0x16#32, 0x18#32, 0x1c#32, 0x1e#32, 0x20#32, 0x22#32]

theorem idlePollPcs_length (q : Nat) : (idlePollPcs q).length = 2 + 36 * q := by
  have hEnt : (fetchPcsOfLeak idleEntryLeak).length = 2 := by
    simp [idleEntryLeak, fetchPcsOfLeak]
  have hDel : ∀ k, (fetchPcsOfLeak (idleDelayLeak k)).length = 2 * k := by
    intro k
    induction k with
    | zero => rfl
    | succ k' ih =>
      cases k' with
      | zero => simp [idleDelayLeak, fetchPcsOfLeak]
      | succ k'' =>
        simp only [idleDelayLeak, fetchPcsOfLeak_append, List.length_append, ih, fetchPcsOfLeak,
          List.length_cons, List.length_nil]
        omega
  have hIter : (fetchPcsOfLeak idleIterLeak).length = 36 := by
    simp only [idleIterLeak, fetchPcsOfLeak_append, List.length_append, hDel 16, fetchPcsOfLeak,
      List.length_cons, List.length_nil]
  have hFlat : ∀ m, (fetchPcsOfLeak (List.replicate m idleIterLeak).flatten).length = 36 * m := by
    intro m
    induction m with
    | zero => rfl
    | succ m' ih =>
      simp only [List.replicate_succ, List.flatten_cons, fetchPcsOfLeak_append, List.length_append,
        hIter, ih]
      omega
  simp only [idlePollPcs, idlePollLeak, fetchPcsOfLeak_append, List.length_append, hEnt, hFlat]

theorem idlePollPcs_subset (q : Nat) : ∀ pc ∈ idlePollPcs q, pc ∈ ghashIdleLoopPcs := by
  have hDel : ∀ k, ∀ pc ∈ fetchPcsOfLeak (idleDelayLeak k), pc ∈ ghashIdleLoopPcs := by
    intro k
    induction k with
    | zero => exact fun _ h => nomatch h
    | succ k' ih =>
      cases k' with
      | zero =>
        intro pc hpc
        simp only [idleDelayLeak, fetchPcsOfLeak, List.mem_cons, List.not_mem_nil, or_false] at hpc
        rcases hpc with rfl | rfl <;> decide
      | succ k'' =>
        intro pc hpc
        rw [idleDelayLeak, fetchPcsOfLeak_append] at hpc
        rcases List.mem_append.mp hpc with h1 | h2
        · simp only [fetchPcsOfLeak, List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl <;> decide
        · exact ih pc h2
  have hIter : ∀ pc ∈ fetchPcsOfLeak idleIterLeak, pc ∈ ghashIdleLoopPcs := by
    intro pc hpc
    simp only [idleIterLeak, fetchPcsOfLeak_append, List.mem_append] at hpc
    rcases hpc with (h1 | h2) | h3
    · simp only [fetchPcsOfLeak, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl <;> decide
    · exact hDel 16 pc h2
    · simp only [fetchPcsOfLeak, List.mem_cons, List.not_mem_nil, or_false] at h3
      subst h3
      decide
  have hFlat : ∀ m, ∀ pc ∈ fetchPcsOfLeak (List.replicate m idleIterLeak).flatten,
      pc ∈ ghashIdleLoopPcs := by
    intro m
    induction m with
    | zero => exact fun _ h => nomatch h
    | succ m' ih =>
      intro pc hpc
      rw [List.replicate_succ, List.flatten_cons, fetchPcsOfLeak_append] at hpc
      rcases List.mem_append.mp hpc with h1 | h2
      · exact hIter pc h1
      · exact ih pc h2
  intro pc hpc
  rw [idlePollPcs, idlePollLeak, fetchPcsOfLeak_append] at hpc
  rcases List.mem_append.mp hpc with h1 | h2
  · simp only [idleEntryLeak, fetchPcsOfLeak, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl <;> decide
  · exact hFlat q pc h2

theorem ghashIdleLoopPcs_valid : ∀ pc ∈ ghashIdleLoopPcs, pc.toNat ∈ ghashValidPcs := by
  intro pc hpc
  simp only [ghashIdleLoopPcs, List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dec_0x10.2
  · exact dec_0x14.2
  · exact dec_0x16.2
  · exact dec_0x18.2
  · exact dec_0x1c.2
  · exact dec_0x1e.2
  · exact dec_0x20.2
  · exact dec_0x22.2

end

/-! ## 2. Private `CtReach` + Zero-Store Shared-State Preservation -/

private noncomputable def idleRegsOfCore (c : BioCoreState) : RegFile 32 :=
  { X1 := c.regs.get .x1, X2 := c.regs.get .x2, X3 := c.regs.get .x3, X4 := c.regs.get .x4,
    X5 := c.regs.get .x5, X6 := c.regs.get .x6, X7 := c.regs.get .x7, X8 := c.regs.get .x8,
    X9 := c.regs.get .x9, X10 := c.regs.get .x10, X11 := c.regs.get .x11, X12 := c.regs.get .x12,
    X13 := c.regs.get .x13, X14 := c.regs.get .x14, X15 := c.regs.get .x15,
    X26 := c.gpioMask, X27 := c.eventMask }

private theorem idleRegsOfCore_lt16 (c : BioCoreState) (r : Reg) (hr : r.toNat < 16) :
    (idleRegsOfCore c).get r = c.regs.get r := by
  cases r <;> first | rfl | exact absurd hr (by decide)

private noncomputable def idleSnapshotMem (sh : BioSharedState) : GhashMemState where
  sram := sramOfShared sh
  mbCmd := mbCmdOfShared sh
  mbAck? := none
  mbBody := mbBodyOfShared sh
  dmaBase := 0x50000080#32
  dmaWords := []

private theorem idleDelay_ct_spec {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (k : Nat) (hk : 1 ≤ k) (hkLt : k ≤ 16) (hx12 : regs.get .x12 = BitVec.ofNat 32 k) :
    ∃ regs' : RegFile 32,
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x1e⟩
        ⟨⟨regs', mkGhashMem m, csrs⟩, Int64.ofNat 0x22⟩ (idleDelayLeak k) ∧
      regs'.get .x2 = regs.get .x2 ∧ regs'.get .x13 = regs.get .x13 ∧
      regs'.get .x15 = regs.get .x15 ∧
      GhashPureLeak (idleDelayLeak k) := by
  induction k generalizing regs with
  | zero => omega
  | succ k' ih =>
    let r1 := regs.set .x12 (BitVec.ofNat 32 k')
    have i0 := ct_addi_v (d := ⟨regs, mkGhashMem m, csrs⟩) (v := BitVec.ofNat 32 k')
      dec_0x1e.1 (by
        rw [hx12]
        wnf_omega)
    cases k' with
    | zero =>
      have i1 := ct_branch (d := ⟨r1, mkGhashMem m, csrs⟩) (pc := 0x20) (sz := 2) (tgt := 0x1e)
        (taken := false) (by decide) (by decide) (by decide) dec_0x20.1
        (Or.inr (Or.inl ⟨.x12, .x0, -2, rfl, by simp [r1], by decide⟩))
      refine ⟨r1, by simpa [idleDelayLeak] using i0.trans i1,
        by simp [r1], by simp [r1], by simp [r1], ?_⟩
      intro e he
      simp only [idleDelayLeak, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨dec_0x1e.2, by decide⟩
      · exact ⟨dec_0x20.2, by decide⟩
      · trivial
    | succ k'' =>
      have hne : (r1.get .x12 != r1.get .x0) = true := by
        simp only [r1, RegFile.get_x0, bne_iff_ne]
        change BitVec.ofNat 32 (k'' + 1) ≠ 0#32
        intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        omega
      have i1 := ct_branch (d := ⟨r1, mkGhashMem m, csrs⟩) (pc := 0x20) (sz := 2) (tgt := 0x1e)
        (taken := true) (by decide) (by decide) (by decide) dec_0x20.1
        (Or.inr (Or.inl ⟨.x12, .x0, -2, rfl, hne, by decide⟩))
      obtain ⟨rFin, hTail, h2, h13, h15, hPT⟩ :=
        ih (regs := r1) (by omega) (by omega) (by simp [r1])
      have hP0 : GhashPureLeak [.fetch 0x1e#32 2, .fetch 0x20#32 2, .branch true] := by
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact ⟨dec_0x1e.2, by decide⟩
        · exact ⟨dec_0x20.2, by decide⟩
        · trivial
      refine ⟨rFin, by simpa [idleDelayLeak] using (i0.trans i1).trans hTail,
        by simpa [r1] using h2, by simpa [r1] using h13, by simpa [r1] using h15,
        ghashPureLeak_append hP0 hPT⟩

private theorem idleIter_ct_spec {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    (hsp : regs.get .x2 = 0x02D0#32) (ha3 : regs.get .x13 = 0x50000000#32)
    (ha5 : regs.get .x15 = m.mbCmd) :
    ∃ regs' : RegFile 32,
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x16⟩
        ⟨⟨regs', mkGhashMem m, csrs⟩, Int64.ofNat 0x16⟩ idleIterLeak ∧
      regs'.get .x2 = 0x02D0#32 ∧ regs'.get .x13 = 0x50000000#32 ∧
      regs'.get .x15 = m.mbCmd ∧ GhashPureLeak idleIterLeak := by
  let r1 := regs.set .x14 m.mbCmd
  let r2 := r1.set .x12 16#32
  have i0 := ct_lw_mbCmd_f (regs := regs) (m := m) (csrs := csrs) hcfg hdma dec_0x16.1
    (by simp [ha3])
  have i1 := ct_branch (d := ⟨r1, mkGhashMem m, csrs⟩) (pc := 0x18) (sz := 4) (tgt := 0x24)
    (taken := false) (by decide) (by decide) (by decide) dec_0x18.1
    (Or.inr (Or.inl ⟨.x14, .x15, 12, rfl, by simp [r1, ha5], by decide⟩))
  have i2 := ct_addi_v (d := ⟨r1, mkGhashMem m, csrs⟩) (v := 16#32) dec_0x1c.1 (by simp)
  obtain ⟨r3, hDel, h2, h13, h15, hPDel⟩ :=
    idleDelay_ct_spec (regs := r2) (m := m) (csrs := csrs) 16 (by decide) (by decide) (by simp [r2])
  have i3 := ct_jal (d := ⟨r3, mkGhashMem m, csrs⟩) (pc := 0x22) (sz := 2) (tgt := 0x16)
    (by decide) (by decide) (by decide) dec_0x22.1 (by decide)
  have hP0 : GhashPureLeak
      [.fetch 0x16#32 2, .load 0x50000004#32 .W32, .fetch 0x18#32 4, .branch false,
       .fetch 0x1c#32 2] := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact ⟨dec_0x16.2, by decide⟩
    · trivial
    · exact ⟨dec_0x18.2, by decide⟩
    · trivial
    · exact ⟨dec_0x1c.2, by decide⟩
  have hP1 : GhashPureLeak [.fetch 0x22#32 2, .jump] := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨dec_0x22.2, by decide⟩
    · trivial
  have hall := i0.trans (i1.trans (i2.trans (hDel.trans i3)))
  refine ⟨r3.set .x0 0x24#32, by simpa [idleIterLeak, List.append_assoc] using hall,
    by simpa [r2, r1, hsp] using h2, by simpa [r2, r1, ha3] using h13,
    by simpa [r2, r1, ha5] using h15,
    ghashPureLeak_append (ghashPureLeak_append hP0 hPDel) hP1⟩

private theorem idlePoll_ct_spec {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    (hsp : regs.get .x2 = 0x02D0#32) (heq : m.mbCmd = m.sram ⟨11, by decide⟩) (q : Nat) :
    ∃ regs' : RegFile 32,
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x10⟩
        ⟨⟨regs', mkGhashMem m, csrs⟩, Int64.ofNat 0x16⟩ (idlePollLeak q) ∧
      GhashPureLeak (idlePollLeak q) := by
  let r1 := regs.set .x13 0x50000000#32
  let r2 := r1.set .x15 (m.sram ⟨11, by decide⟩)
  have i0 := ct_lui_v (d := ⟨regs, mkGhashMem m, csrs⟩) (v := 0x50000000#32) dec_0x10.1 (by decide)
  have i1 := ct_lw_sram_f (idx := ⟨11, by decide⟩) (regs := r1) (m := m) (csrs := csrs)
    hcfg hdma dec_0x14.1 (by simp [r1, hsp])
  have hPEnt : GhashPureLeak idleEntryLeak := by
    intro e he
    simp only [idleEntryLeak, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨dec_0x10.2, by decide⟩
    · exact ⟨dec_0x14.2, by decide⟩
    · trivial
  have hLoop : ∀ mQ (r : RegFile 32),
      r.get .x2 = 0x02D0#32 → r.get .x13 = 0x50000000#32 → r.get .x15 = m.mbCmd →
      ∃ r', CtReach ⟨⟨r, mkGhashMem m, csrs⟩, Int64.ofNat 0x16⟩
        ⟨⟨r', mkGhashMem m, csrs⟩, Int64.ofNat 0x16⟩ (List.replicate mQ idleIterLeak).flatten ∧
        GhashPureLeak (List.replicate mQ idleIterLeak).flatten := by
    intro mQ
    induction mQ with
    | zero => exact fun r _ _ _ => ⟨r, .refl _, ghashPureLeak_nil⟩
    | succ k ih =>
      intro r h2 h13 h15
      obtain ⟨r', hOne, h2', h13', h15', hP1⟩ := idleIter_ct_spec hcfg hdma h2 h13 h15
      obtain ⟨r'', hRest, hPR⟩ := ih r' h2' h13' h15'
      exact ⟨r'', hOne.trans hRest, ghashPureLeak_append hP1 hPR⟩
  obtain ⟨rFin, hL, hPL⟩ := hLoop q r2 (by simp [r2, r1, hsp]) (by simp [r2, r1])
    (by simp [r2, heq])
  have hall := (i0.trans i1).trans hL
  exact ⟨rFin, by simpa [idlePollLeak, idleEntryLeak, List.append_assoc] using hall,
    ghashPureLeak_append hPEnt hPL⟩

private def isIdleReadOnlyOp : Operation → Bool
  | .LUI _ _ | .ADDI _ _ _ | .LW _ _ | .BNE _ _ _ | .JAL _ _ => true
  | _ => false

private theorem idlePc_decode_readOnly {pc : BitVec 32} (hpc : pc ∈ ghashIdleLoopPcs)
    {d : DecodedBioInstr}
    (hdec : bioDecode (readU16LE ghashImg pc.toNat) (readU32LE ghashImg pc.toNat) = some d)
    (hMeta : checkGhashPcMeta pc.toNat = true) :
    isPureRv32eBioInstr d = true ∧ isIdleReadOnlyOp d.instr.op = true := by
  have hPure : isPureRv32eBioInstr d = true := by
    have hNoClk : isGhashClkPc (BitVec.ofNat 32 pc.toNat) = false := by
      simp only [ghashIdleLoopPcs, List.mem_cons, List.not_mem_nil, or_false] at hpc
      rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    unfold checkGhashPcMeta at hMeta
    dsimp only at hMeta
    rw [hdec] at hMeta
    simp only [Bool.and_eq_true, Bool.or_eq_true, hNoClk, Bool.false_eq_true, false_or] at hMeta
    exact hMeta.1.1.1.2
  have hOp : isIdleReadOnlyOp d.instr.op = true := by
    have hOfFd : ∀ (pcN sz : Nat) (ins : Instr),
        pc = BitVec.ofNat 32 pcN → pcN < 706 →
        fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pcN) = some (sz, ins) →
        isIdleReadOnlyOp ins.op = true → isIdleReadOnlyOp d.instr.op = true := by
      intro pcN sz ins hpcEq hlt hfd hro
      subst hpcEq
      have hpcNat : (BitVec.ofNat 32 pcN).toNat = pcN := by
        simp only [BitVec.toNat_ofNat]
        omega
      rw [hpcNat] at hdec
      have hNatEq : (Int64.ofNat pcN).toUInt64.toNat = pcN := by
        change (BitVec.ofNat 64 pcN).toNat = pcN
        simp only [BitVec.toNat_ofNat]
        omega
      have hin : pcInImage 0#32 ghashImg.size (Int64.ofNat pcN) := by
        unfold pcInImage
        rw [ghashImg_size, hNatEq]
        simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_le, true_and]
        omega
      have hEq := fetchDecode_eq_bioDecode_ghash hin hNatEq hfd hdec
      rw [hEq.1]
      exact hro
    simp only [ghashIdleLoopPcs, List.mem_cons, List.not_mem_nil, or_false] at hpc
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hOfFd 0x10 4 _ rfl (by decide) dec_0x10.1 rfl
    · exact hOfFd 0x14 2 _ rfl (by decide) dec_0x14.1 rfl
    · exact hOfFd 0x16 2 _ rfl (by decide) dec_0x16.1 rfl
    · exact hOfFd 0x18 4 _ rfl (by decide) dec_0x18.1 rfl
    · exact hOfFd 0x1c 2 _ rfl (by decide) dec_0x1c.1 rfl
    · exact hOfFd 0x1e 2 _ rfl (by decide) dec_0x1e.1 rfl
    · exact hOfFd 0x20 2 _ rfl (by decide) dec_0x20.1 rfl
    · exact hOfFd 0x22 2 _ rfl (by decide) dec_0x22.1 rfl
  exact ⟨hPure, hOp⟩

private def effectsNoStore : Kraken.RISCV.Effects 32 → Prop
  | .done _ => True
  | .gp_unaligned _ _ => True
  | .require_read_access _ k | .require_write_access _ k | .require_exec_access _ k =>
      effectsNoStore (k ())
  | .nonmem_load _ _ _ k => ∀ v d', effectsNoStore (k v d')
  | _ => False

private theorem evalBioEffects_sh_eq_of_noStore (eff : Kraken.RISCV.Effects 32)
    (sh : BioSharedState) (hns : effectsNoStore eff) :
    ∀ ms sh', evalBioEffects 3 sh eff = some (ms, sh') → sh' = sh := by
  induction eff generalizing sh with
  | done _ =>
    intro _ _ h
    simp only [evalBioEffects, Option.some.injEq, Prod.mk.injEq] at h
    exact h.2.symm
  | gp_unaligned _ _ => exact fun _ _ h => nomatch h
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () sh hns
  | nonmem_load _ _ _ _ ih => exact ih _ _ sh (hns _ _)
  | _ => exact False.elim hns

private theorem idlePc_stepCore_preserves_sh {c : BioCoreState} {sh : BioSharedState}
    {env : BioCoreEnv}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (him : GhashCore3ImemLoaded sh.imems)
    (hpc : c.pc ∈ ghashIdleLoopPcs) :
    (stepCore 3 c sh env).2.1 = sh := by
  obtain ⟨d, hdec, hdecImg, hMeta⟩ :=
    ghash_bioDecode_of_validPc him (ghashIdleLoopPcs_valid c.pc hpc)
  obtain ⟨hPure, hOpRo⟩ := idlePc_decode_readOnly hpc hdecImg hMeta
  have hwf := isPureRv32eBioInstr_implies_wellFormed hPure
  have hopP : opUsesOnlyRv32eRegs d.instr.op = true := ((Bool.and_eq_true _ _).mp hPure).2
  rw [stepCore_eq_clean_of_wellFormed 3 c sh env hnt hnp hdec hwf]
  have hZ1 : ∀ r : Reg, r.toNat < 16 → fifoMaskOfReg r = 0#4 :=
    fun r hr => by cases r <;> first | rfl | exact absurd hr (by decide)
  have hZ2 : ∀ r : Reg, r.toNat < 16 → (r == .x30) = false :=
    fun r hr => by cases r <;> first | rfl | exact absurd hr (by decide)
  have hPop0 : popMaskedFifos sh 0#4 = sh := by
    cases sh with
    | mk f _ _ _ _ _ _ _ =>
      cases f
      rfl
  have hopP' := hopP
  unfold opUsesOnlyRv32eRegs at hopP'
  simp only [Bool.and_eq_true] at hopP'
  have hArchF : archFifoRdMask d.instr.op = 0#4 := by
    unfold archFifoRdMask
    cases hs1 : (opSrcRegs d.instr.op).1 <;> cases hs2 : (opSrcRegs d.instr.op).2 <;>
      simp only [hs1, hs2, decide_eq_true_eq] at hopP' ⊢ <;>
      simp [hZ1, hopP']
  have hArchE : archEventRd d.instr.op = false := by
    unfold archEventRd
    cases hs1 : (opSrcRegs d.instr.op).1 <;> cases hs2 : (opSrcRegs d.instr.op).2 <;>
      simp only [hs1, hs2, decide_eq_true_eq] at hopP' ⊢
    · rfl
    · simp [hZ2 _ hopP'.2]
    · simp [hZ2 _ hopP'.1.2]
    · simp [hZ2 _ hopP'.1.2, hZ2 _ hopP'.2]
  have hArb : checkArchReadBlock c sh d.instr.op = none := by
    simp [checkArchReadBlock, hArchF, firstEmptyFifo, hArchE]
  unfold stepCoreCleanOp
  rw [hArb, hArchF, hPop0]
  dsimp only
  have hDpSh : ∀ (op : Operation) (er : RegFile 32) (pc32 : BitVec 32) (sz : Nat)
      (rd? : Option Reg) (n : BitVec 32) (w? : Option (BitVec 32)) (sh' : BioSharedState),
      isIdleReadOnlyOp op = true →
      execBioDatapathOp 3 sh er pc32 op sz rd? = some (n, w?, sh') → sh' = sh := by
    intro op er pc32 sz rd? n w? sh' hro hdp
    unfold execBioDatapathOp at hdp
    dsimp only at hdp
    have hEffNs : ∀ (p : Std.Rco Int64) (md : MachineData 32)
        (kFall : MachineData 32 → Effects 32) (kBr : Int64 → MachineData 32 → Effects 32),
        (∀ md', effectsNoStore (kFall md')) → (∀ t md', effectsNoStore (kBr t md')) →
        letI : Kraken.Labels := ⟨fun _ => none⟩
        effectsNoStore (Operation.interp Config.rv32imc op p md kFall kBr) := by
      intro p md kFall kBr hF hB
      letI : Kraken.Labels := ⟨fun _ => none⟩
      cases op with
      | LUI _ _ | ADDI _ _ _ | BNE _ _ _ | JAL _ _ =>
        dsimp only [Operation.interp, MachineData.setReg, effectsNoStore]
        first | exact hF _ | exact hB _ _ | (split <;> first | exact hF _ | exact hB _ _)
      | LW _ _ =>
        dsimp only [Operation.interp, MachineData.load, MachineData.setReg,
          Kraken.require_access, effectsNoStore]
        split
        · trivial
        · split
          · dsimp only [effectsNoStore]
            split
            · exact hF _
            · exact fun _ _ => hF _
          · dsimp only [effectsNoStore]
            split
            · exact hF _
            · exact fun _ _ => hF _
      | _ => simp [isIdleReadOnlyOp] at hro
    cases hEv : evalBioEffects 3 sh _ with
    | some pair =>
      rw [hEv] at hdp
      cases hdp
      refine evalBioEffects_sh_eq_of_noStore _ sh ?_ pair.1 pair.2 hEv
      exact hEffNs _ _ _ _ (fun _ => trivial) (fun _ _ => trivial)
    | none =>
      rw [hEv] at hdp
      cases op with
      | LUI _ _ | ADDI _ _ _ | BNE _ _ _ | JAL _ _ =>
        simp [execMisalignedFallback] at hdp
      | LW _ _ =>
        simp [execMisalignedFallback] at hdp
        exact hdp.2.2.symm
      | _ => simp [isIdleReadOnlyOp] at hro
  cases hdp : execBioDatapathOp 3 sh (archEvalRegs 3 c sh env d.instr.op) (c.pc &&& ~~~1#32)
      d.instr.op d.size (opArchRd d.instr.op) with
  | none => rfl
  | some p =>
    rcases p with ⟨nextPc, wdata?, sh'⟩
    have hsh' := hDpSh d.instr.op _ _ _ _ _ _ _ hOpRo hdp
    rw [hsh']
    cases hrd : opArchRd d.instr.op with
    | none => rfl
    | some rd =>
      cases wdata? with
      | none => rfl
      | some wdata =>
        have hrdLt : rd.toNat < 16 := by
          rw [hrd] at hopP'
          simpa using hopP'.1.1
        have hCwb : checkWriteBlock sh env rd = none := by
          cases rd <;> first | rfl | exact absurd hrdLt (by decide)
        have hDw : (applyDeviceWrite c sh rd wdata).2 = sh := by
          cases rd <;> first | rfl | exact absurd hrdLt (by decide)
        dsimp only
        rw [hCwb]
        exact hDw

/-! ## 3. Public Unbounded Idle-Poll Theorem (`ghash_core3_idle_prefix`) -/

@[expose] public section

/-- **Unbounded Idle-Poll Prefix Theorem (`ghash_core3_idle_prefix`):**
From ANY `GhashCore3AtPoll c₀ sh₀ jobs lastAck` with `mbCmdOfShared sh₀ = lastAck` and ANY
clock list `clks : List (BitVec 30)` of arbitrary length `n`, stepping Core 3 along `clks`:
1. Preserves `sh₀` bit-for-bit (`sh₁ = sh₀`) at EVERY prefix `k ≤ n`,
2. Keeps Core 3 untrapped, no `pendingWb`, `pc ∈ ghashIdleLoopPcs ⊆ ghashValidPcs`,
   `NoQuantumAccess 3`, and `StepPrecondStream 3`,
3. Emits exact secret-independent `(pc, bdmaBusAddr?, status)` observations
   `(idlePollBdmaObs sh₀.filter (n + 1)).take n` and secret-independent PCs! -/
theorem ghash_core3_idle_prefix {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {jobs lastAck : BitVec 32}
    (hPoll : GhashCore3AtPoll c₀ sh₀ jobs lastAck)
    (hIdle : mbCmdOfShared sh₀ = lastAck)
    (clks : List (BitVec 30)) :
    let q := clks.length + 1
    let (c₁, sh₁) := bioCoreSteps 3 c₀ sh₀ (nonQuantumEnvs clks)
    sh₁ = sh₀ ∧
    c₁.trapped = false ∧ c₁.pendingWb = none ∧
    c₁.pc = (idlePollPcs q)[clks.length]'(by
      rw [idlePollPcs_length]
      omega) ∧
    c₁.pc ∈ ghashIdleLoopPcs ∧
    NoQuantumAccess 3 c₁ sh₁ ∧
    (∀ clk, StepPrecondStream 3 c₁ sh₁ { quantum := false, clkCount := clk }) ∧
    bioBdmaObsList 3 c₀ sh₀ clks = (idlePollBdmaObs sh₀.filter q).take clks.length ∧
    (∀ (k : Nat) (hk : k ≤ clks.length),
      (bioCoreSteps 3 c₀ sh₀ (nonQuantumEnvs (clks.take k))).1.pc =
        (idlePollPcs q)[k]'(by
          rw [idlePollPcs_length]
          omega)) := by
  intro q
  rcases hPoll with ⟨hnt, hnp, hpc, hsp, him, hcfg, _, hlack⟩
  have hdma0 : GhashDmaValid sh₀.filter 0x50000080#32 [] := by
    refine ⟨by decide, by decide, ?_⟩
    have := hcfg.2.2.1
    unfold ifram0Window0End
    simp only [BitVec.toNat_ofNat, List.length_nil, Nat.mul_zero, Nat.add_zero]
    omega
  let m0 := idleSnapshotMem sh₀
  have hrel0 : BioKrakenRelScratch 3 ghashImg 0#32 c₀ sh₀
      ⟨⟨idleRegsOfCore c₀, mkGhashMem m0, {}⟩, Int64.ofNat 0x10⟩ := by
    have hinv := mkGhashMem_invariants hcfg m0 hdma0
    refine ⟨⟨hnt, hnp, by simp [hpc],
      hpc.symm ▸ (int64_ofNat_zx 0x10 (by decide)).symm,
      fun r hr => idleRegsOfCore_lt16 c₀ r hr,
      bioMemAgrees_mkGhashMem hcfg m0 hdma0 (fun _ => rfl) rfl (fun _ h => nomatch h)
        (fun _ => rfl) (fun _ h => absurd h (by simp [m0, idleSnapshotMem])),
      hinv.1, ghashCodeMatchesImage him, fun a ha => by simpa [ghashImg_size] using hinv.2.1 a ha⟩,
      rfl, rfl⟩
  obtain ⟨_, hCt, hPure⟩ := idlePoll_ct_spec hcfg (regs := idleRegsOfCore c₀) (m := m0) (csrs := {})
    hdma0 (by rw [idleRegsOfCore_lt16 _ .x2 (by decide), hsp])
    (by
      change mbCmdOfShared sh₀ = sramOfShared sh₀ ⟨11, by decide⟩
      rw [hlack, hIdle]) q
  obtain ⟨cEnd, shEnd, hExAll, _, _, _⟩ :=
    bioCoreExec3_of_ctReach him hrel0 (mkGhashMem_invariants hcfg m0 hdma0).2.2.1 hCt hPure
  let clksPad := clks ++ List.replicate (2 + 36 * q - clks.length) 0#30
  have hPadLen : clksPad.length = (idlePollPcs q).length := by
    rw [idlePollPcs_length]
    simp only [clksPad, List.length_append, List.length_replicate]
    omega
  have hEx := hExAll clksPad hPadLen
  have hObsPad := ctReach_bioBdmaObsList him hrel0 hCt hPure clksPad hPadLen
  have hTakePad : ∀ k ≤ clks.length, clksPad.take k = clks.take k := fun k hk =>
    List.take_append_of_le_length hk
  have hSafe : ∀ (k : Nat) (hk : k ≤ clks.length),
      let (ck, shk) := bioCoreSteps 3 c₀ sh₀ (nonQuantumEnvs (clks.take k))
      ck.trapped = false ∧ ck.pendingWb = none ∧
      ck.pc = (idlePollPcs q)[k]'(by
        rw [idlePollPcs_length]
        omega) ∧
      ck.pc ∈ ghashIdleLoopPcs ∧
      NoQuantumAccess 3 ck shk ∧
      (∀ clk, StepPrecondStream 3 ck shk { quantum := false, clkCount := clk }) ∧
      shk = sh₀ := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 := hEx.prefix_safe 0 (by
        rw [hPadLen, idlePollPcs_length]
        omega)
      have hp0 := hEx.pcs_at 0 (by
        rw [hPadLen, idlePollPcs_length]
        omega)
      simp only [List.take_zero, nonQuantumEnvs, List.map_nil, bioCoreSteps] at h0 hp0 ⊢
      exact ⟨h0.1, h0.2.1, hp0, hp0 ▸ idlePollPcs_subset q _ (List.getElem_mem _),
        h0.2.2.1, fun clk => h0.2.2.2.2.1 { quantum := false, clkCount := clk }, trivial⟩
    | succ k' ih =>
      intro hk
      have hkLt : k' + 1 < clksPad.length := by
        rw [hPadLen, idlePollPcs_length]
        omega
      have hPrev := ih (by omega)
      have hS := hEx.prefix_safe (k' + 1) hkLt
      have hPc := hEx.pcs_at (k' + 1) hkLt
      rw [hTakePad (k' + 1) hk] at hS hPc
      have hStepSh : (bioCoreSteps 3 c₀ sh₀ (nonQuantumEnvs (clks.take (k' + 1)))).2 = sh₀ := by
        have hlt : k' < clks.length := by omega
        have hEnv : nonQuantumEnvs (clks.take (k' + 1)) =
            nonQuantumEnvs (clks.take k') ++ [{ quantum := false, clkCount := clks[k'] }] := by
          simp only [nonQuantumEnvs, List.take_succ_eq_append_getElem hlt, List.map_append,
            List.map_cons, List.map_nil]
        rw [hEnv, bioCoreSteps_append]
        rcases hRun : bioCoreSteps 3 c₀ sh₀ (nonQuantumEnvs (clks.take k')) with ⟨ck, shk⟩
        rw [hRun] at hPrev
        dsimp only [bioCoreSteps] at hPrev ⊢
        rw [hPrev.2.2.2.2.2.2]
        exact idlePc_stepCore_preserves_sh hPrev.1 hPrev.2.1 him hPrev.2.2.2.1
      rcases hRun : bioCoreSteps 3 c₀ sh₀ (nonQuantumEnvs (clks.take (k' + 1))) with ⟨ck, shk⟩
      rw [hRun] at hS hPc hStepSh
      exact ⟨hS.1, hS.2.1, hPc, hPc ▸ idlePollPcs_subset q _ (List.getElem_mem _),
        hS.2.2.1, fun clk => hS.2.2.2.2.1 { quantum := false, clkCount := clk }, hStepSh⟩
  have hEnd := hSafe clks.length (Nat.le_refl _)
  rw [List.take_length] at hEnd
  rcases hRunEnd : bioCoreSteps 3 c₀ sh₀ (nonQuantumEnvs clks) with ⟨c₁, sh₁⟩
  rw [hRunEnd] at hEnd
  refine ⟨hEnd.2.2.2.2.2.2, hEnd.1, hEnd.2.1, hEnd.2.2.1, hEnd.2.2.2.1, hEnd.2.2.2.2.1,
    hEnd.2.2.2.2.2.1, ?_, fun k hk => (hSafe k hk).2.2.1⟩
  have hTk : clks = clksPad.take clks.length := by
    rw [hTakePad clks.length (Nat.le_refl _), List.take_length]
  have h1 := bioBdmaObsList_take 3 c₀ sh₀ clksPad clks.length
  rw [← hTk, hObsPad] at h1
  exact h1

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1
