/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23MixedStep
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23PureLift
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23Step
import Kraken.RISCV.Regs

/-!
# Reusable `CoreIoExec` Pure-Block & Control-Flow Stepping Kit (`Ecdsa4Bio.Core23IoKit`)

Zero-duplication `CoreIoExec` composition, framing, FIFO queue, and single-instruction/block
lifters (`coreIoExec_chain`, `coreIoExec_castOps`, `coreIoExec_castPcs`, `sl_sltiu`,
`step_pureSL`, `step_pureJal`, `step_pureBeq`, `step_pureBne`, `step_pureBge`, `step_pureJr`)
reused across `fe_mul`, `bc_run`, SafeGCD, `Core2Driver`, and `Core3Driver`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. `CoreIoExec` Composition & Framing -/

theorem coreIoExec_castOps {cid : CoreId} {c₀ c₁ : BioCoreState}
    {sh₀ sh₁ : BioSharedState} {clks : List (BitVec 30)} {ops ops' : List BioIoOp}
    {pcs : List (BitVec 32)}
    (h : CoreIoExec cid c₀ sh₀ clks c₁ sh₁ ops pcs)
    (heq : SharedCommStateEq (applyBioIoOps sh₀ ops) (applyBioIoOps sh₀ ops')) :
    CoreIoExec cid c₀ sh₀ clks c₁ sh₁ ops' pcs :=
  { h with comm_eq := sharedCommStateEq_trans h.comm_eq heq }

theorem coreIoExec_castPcs {cid : CoreId} {c₀ c₁ : BioCoreState}
    {sh₀ sh₁ : BioSharedState} {clks : List (BitVec 30)} {ops : List BioIoOp}
    {pcs pcs' : List (BitVec 32)}
    (h : CoreIoExec cid c₀ sh₀ clks c₁ sh₁ ops pcs) (heq : pcs = pcs') :
    CoreIoExec cid c₀ sh₀ clks c₁ sh₁ ops pcs' :=
  heq ▸ h

theorem coreIoExec_chain {cid : CoreId} {c₀ c₁ c₂ : BioCoreState}
    {sh₀ sh₁ sh₂ : BioSharedState} {ops₁ ops₂ : List BioIoOp} {pcs₁ pcs₂ : List (BitVec 32)}
    (h₁ : ∀ clks, clks.length = pcs₁.length → CoreIoExec cid c₀ sh₀ clks c₁ sh₁ ops₁ pcs₁)
    (h₂ : ∀ clks, clks.length = pcs₂.length → CoreIoExec cid c₁ sh₁ clks c₂ sh₂ ops₂ pcs₂) :
    ∀ clks, clks.length = (pcs₁ ++ pcs₂).length →
      CoreIoExec cid c₀ sh₀ clks c₂ sh₂ (ops₁ ++ ops₂) (pcs₁ ++ pcs₂) := fun clks hlen => by
  have hlen' : clks.length = pcs₁.length + pcs₂.length := by simpa using hlen
  have hsplit : clks.take pcs₁.length ++ clks.drop pcs₁.length = clks := List.take_append_drop _ _
  rw [← hsplit]
  exact (h₁ _ (by simp [hlen'])).trans (h₂ _ (by simp [hlen']))

theorem coreIoExec_chain_nilL {cid : CoreId} {c₀ c₁ c₂ : BioCoreState}
    {sh₀ sh₁ sh₂ : BioSharedState} {ops₂ : List BioIoOp} {pcs₁ pcs₂ : List (BitVec 32)}
    (h₁ : ∀ clks, clks.length = pcs₁.length → CoreIoExec cid c₀ sh₀ clks c₁ sh₁ [] pcs₁)
    (h₂ : ∀ clks, clks.length = pcs₂.length → CoreIoExec cid c₁ sh₁ clks c₂ sh₂ ops₂ pcs₂) :
    ∀ clks, clks.length = (pcs₁ ++ pcs₂).length →
      CoreIoExec cid c₀ sh₀ clks c₂ sh₂ ops₂ (pcs₁ ++ pcs₂) :=
  coreIoExec_chain h₁ h₂

theorem coreIoExec_chain_nilR {cid : CoreId} {c₀ c₁ c₂ : BioCoreState}
    {sh₀ sh₁ sh₂ : BioSharedState} {ops₁ : List BioIoOp} {pcs₁ pcs₂ : List (BitVec 32)}
    (h₁ : ∀ clks, clks.length = pcs₁.length → CoreIoExec cid c₀ sh₀ clks c₁ sh₁ ops₁ pcs₁)
    (h₂ : ∀ clks, clks.length = pcs₂.length → CoreIoExec cid c₁ sh₁ clks c₂ sh₂ [] pcs₂) :
    ∀ clks, clks.length = (pcs₁ ++ pcs₂).length →
      CoreIoExec cid c₀ sh₀ clks c₂ sh₂ ops₁ (pcs₁ ++ pcs₂) := fun clks hlen => by
  simpa using coreIoExec_chain h₁ h₂ clks hlen

theorem coreIoExec_single_of_forall {cid : CoreId} {c₀ c₁ : BioCoreState}
    {sh₀ sh₁ : BioSharedState} {ops : List BioIoOp} {pc : BitVec 32}
    (h : ∀ clk : BitVec 30, CoreIoExec cid c₀ sh₀ [clk] c₁ sh₁ ops [pc]) :
    ∀ clks : List (BitVec 30), clks.length = [pc].length →
      CoreIoExec cid c₀ sh₀ clks c₁ sh₁ ops [pc] := fun clks hlen => by
  match clks, hlen with
  | [clk], _ => exact h clk

theorem coreIoExec_comm_nil {cid : CoreId} {c₀ c₁ : BioCoreState}
    {sh₀ sh₁ : BioSharedState} {pcs : List (BitVec 32)}
    (h : ∀ clks : List (BitVec 30), clks.length = pcs.length →
      CoreIoExec cid c₀ sh₀ clks c₁ sh₁ [] pcs) :
    sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧ sh₁.filter = sh₀.filter := by
  have hcm := (h (List.replicate pcs.length 0#30) (by simp)).comm_eq
  exact ⟨hcm.1, hcm.2.1, hcm.2.2.2.2.1⟩

theorem bioLocalSramDom_of_iff {dm₀ dm₁ : Mem 32}
    (hloc : BioLocalSramDom dm₀) (hiff : ∀ a, a ∈ dm₁ ↔ a ∈ dm₀) :
    BioLocalSramDom dm₁ := fun a ha => hloc a ((hiff a).mp ha)

theorem bioOffDmemPreserved_trans'' {cid : CoreId} {dm₀ dm₁ : Mem 32}
    {sh₀ sh₁ sh₂ : BioSharedState}
    (hiff : ∀ a, a ∈ dm₁ ↔ a ∈ dm₀) (hflt : sh₁.filter = sh₀.filter)
    (h₁ : bioOffDmemPreserved cid dm₀ sh₀ sh₁)
    (h₂ : bioOffDmemPreserved cid dm₁ sh₁ sh₂) :
    bioOffDmemPreserved cid dm₀ sh₀ sh₂ :=
  ⟨fun a hna hf => (h₂.1 a (fun h => hna ((hiff a).mp h)) (hflt ▸ hf)).trans (h₁.1 a hna hf),
   fun w hw => (h₂.2.1 w fun k hk hm => hw k hk ((hiff _).mp hm)).trans (h₁.2.1 w hw),
   fun w hw => (h₂.2.2 w fun k hk hm => hw k hk ((hiff _).mp hm)).trans (h₁.2.2 w hw)⟩

theorem bioOffDmemPreserved_setFifo (cid : CoreId) (dm : Mem 32) (sh : BioSharedState)
    (fid : FifoId) (q : BioFifo) :
    bioOffDmemPreserved cid dm sh { sh with fifos := sh.fifos.set fid q } :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem c23TextWords_fit (cid : CoreId) :
    (0#32 : BitVec 32).toNat + 4 * (c23TextWords cid).length ≤ 2 ^ 32 := by
  rw [c23TextWords_length]
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => simp only [c23TextWordCount]; decide

/-! ## 2. `sl_sltiu` and Pure Block / Control-Flow `CoreIoExec` Lifters -/

theorem sl_sltiu {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base off sz tr rd rs1 rest Q} {imm : Int64} {v : BitVec 32}
    (hv : (if (rf.get rs1).ult (imm.toBitVec.setWidth 32) then 1#32 else 0#32) = v)
    (hcont : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) sz]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩
      ((sz, ⟨.SLTIU rd rs1 imm⟩) :: rest) Q := by
  refine execStraightLineCT_regStep (rd := rd) (v := v) ?_ hcont
  kstep_c23
  rw [pcAt_setWidth32]
  exact ⟨pcAt_add base off sz, by congr 1; exact congrArg (rf.set rd) hv, rfl⟩

/-- Lift any straight-line pure RV32IMC block in `c23TextWords cid` directly to `CoreIoExec`. -/
theorem step_pureSL {cid : CoreId} {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : MachineState 32} {h0 : Nat} {blk : List (Nat × Instr)}
    {P : MachineState 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * h0))
    (hchk : checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop h0) blk = true)
    (hSL : execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨ks₀.data, pcAt 0#32 (2 * h0)⟩, []⟩ blk
      (fun st => P st.ms ∧ fetchPcsOfLeak st.leak = blockPcs 0#32 (2 * h0) blk)) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (blockPcs 0#32 (2 * h0) blk).length →
        CoreIoExec cid core₀ shared₀ clks core' shared' [] (blockPcs 0#32 (2 * h0) blk)) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      P ks' ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  have hfit := c23TextWords_fit cid
  have hblk : checkStraightLineBlock Config.rv32imc (c23TextBytes cid) 0#32
      (pcAt 0#32 (2 * h0)) blk = true :=
    checkStraightLineBlock_of_halfStream (h0 := h0) hfit (by decide) hchk
  have hpure := bioFetchPureAt_of_halfStream (h0 := h0) hfit (by decide) hchk
  have hev0 := straightLineBlock_sound (cfg := Config.rv32imc) hblk hSL
  have hks : (⟨⟨ks₀.data, pcAt 0#32 (2 * h0)⟩, []⟩ : MachineStateCT 32) = ⟨ks₀, []⟩ := by
    cases ks₀; dsimp only at hpc₀; rw [hpc₀]
  rw [hks] at hev0
  let Q : MachineState 32 → LeakTrace 32 → Prop := fun ms L =>
    P ms ∧ fetchPcsOfLeak L = blockPcs 0#32 (2 * h0) blk
  have hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c23TextBytes cid) 0#32)
      (fun st => ∃ L, st.leak = [] ++ L ∧
        (∀ pc ∈ fetchPcsOfLeak L, BioFetchPureAt (c23TextBytes cid) 0#32 pc) ∧ Q st.ms L)
      ⟨ks₀, []⟩ :=
    eventually_trans _ _ _ _ hev0 fun st ⟨hP, hPcs⟩ => .done _
      ⟨st.leak, rfl, fun pc hm => hpure pc (hPcs ▸ hm), hP, hPcs⟩
  obtain ⟨L, core', shared', ks', hExec, hrel', ⟨hP, hPcs⟩, hdom, hoff⟩ :=
    coreIoExec_of_eventually_fetchPure (P := Q) hrel₀ hlocal₀ hev
  rw [hPcs] at hExec
  exact ⟨core', shared', ks', hExec, hrel', hP, hdom, hoff⟩

/-- Lift a single pure `JAL` instruction in `c23TextWords cid` directly to `CoreIoExec`. -/
theorem step_pureJal {cid : CoreId} {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : MachineState 32} {h0 sz tgtOff : Nat} {rd : Reg} {imm : Int64}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * h0))
    (hchk : checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop h0)
      [(sz, ⟨.JAL rd imm⟩)] = true)
    (htgt : (0#32 + BitVec.ofNat 32 (2 * h0)) + imm.toBitVec.setWidth 32 =
      0#32 + BitVec.ofNat 32 tgtOff)
    (heven : (0#32 + BitVec.ofNat 32 tgtOff).toNat % 2 = 0) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = [BitVec.ofNat 32 (2 * h0)].length →
        CoreIoExec cid core₀ shared₀ clks core' shared' [] [BitVec.ofNat 32 (2 * h0)]) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 tgtOff ∧
      ks'.data.regs = ks₀.data.regs.set rd (BitVec.ofNat 32 (2 * h0) + BitVec.ofNat 32 sz) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  have hfit := c23TextWords_fit cid
  have hfd : fetchDecode Config.rv32imc (c23TextBytes cid) 0#32 (pcAt 0#32 (2 * h0)) =
      some (sz, ⟨.JAL rd imm⟩) :=
    fetchDecode_of_halfStream_single (h0 := h0) hfit (by decide) hchk
  have hpure := bioFetchPureAt_of_halfStream (h0 := h0) hfit (by decide) hchk
  let Q : MachineState 32 → LeakTrace 32 → Prop := fun ms L =>
    ms.pc = pcAt 0#32 tgtOff ∧
    ms.data.regs = ks₀.data.regs.set rd (BitVec.ofNat 32 (2 * h0) + BitVec.ofNat 32 sz) ∧
    ms.data.dmem = ks₀.data.dmem ∧
    fetchPcsOfLeak L = [BitVec.ofNat 32 (2 * h0)]
  have hev0 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c23TextBytes cid) 0#32)
      (fun st => ∃ L, st.leak = [] ++ L ∧
        (∀ pc ∈ fetchPcsOfLeak L, BioFetchPureAt (c23TextBytes cid) 0#32 pc) ∧ Q st.ms L)
      ⟨⟨⟨ks₀.data.regs, ks₀.data.dmem, ks₀.data.csrs⟩, pcAt 0#32 (2 * h0)⟩, []⟩ := by
    refine byteStepCT_jal_step hfd htgt heven (.done _ ?_)
    refine ⟨[.fetch (0#32 + BitVec.ofNat 32 (2 * h0)) sz, .jump], rfl, ?_,
      rfl, by simp [BitVec.zero_add, BitVec.ofNat_add], rfl,
      by simp [fetchPcsOfLeak, BitVec.zero_add]⟩
    intro pc hm
    simp only [fetchPcsOfLeak, List.mem_singleton] at hm
    exact hpure pc (by simp [blockPcs, hm])
  have hks : (⟨⟨⟨ks₀.data.regs, ks₀.data.dmem, ks₀.data.csrs⟩, pcAt 0#32 (2 * h0)⟩, []⟩ :
      MachineStateCT 32) = ⟨ks₀, []⟩ := by
    cases ks₀ with | mk d pc => cases d; dsimp only at hpc₀; rw [hpc₀]
  rw [hks] at hev0
  obtain ⟨L, core', shared', ks', hExec, hrel', ⟨hpc', hregs', hdm', hPcs⟩, hdom, hoff⟩ :=
    coreIoExec_of_eventually_fetchPure (P := Q) hrel₀ hlocal₀ hev0
  rw [hPcs] at hExec
  exact ⟨core', shared', ks', hExec, hrel', hpc', hregs', hdm', hdom, hoff⟩

/-- Lift a single pure `BEQ` instruction in `c23TextWords cid` directly to `CoreIoExec`. -/
theorem step_pureBeq {cid : CoreId} {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : MachineState 32} {h0 sz tgtOff : Nat} {rs1 rs2 : Reg} {imm : Int64}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * h0))
    (hchk : checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop h0)
      [(sz, ⟨.BEQ rs1 rs2 imm⟩)] = true)
    (htgt : (0#32 + BitVec.ofNat 32 (2 * h0)) + imm.toBitVec.setWidth 32 =
      0#32 + BitVec.ofNat 32 tgtOff)
    (heven : (0#32 + BitVec.ofNat 32 tgtOff).toNat % 2 = 0) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = [BitVec.ofNat 32 (2 * h0)].length →
        CoreIoExec cid core₀ shared₀ clks core' shared' [] [BitVec.ofNat 32 (2 * h0)]) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = (if (ks₀.data.regs.get rs1 == ks₀.data.regs.get rs2) then pcAt 0#32 tgtOff
                else pcAt 0#32 (2 * h0 + sz)) ∧
      ks'.data = ks₀.data ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  have hfit := c23TextWords_fit cid
  have hfd : fetchDecode Config.rv32imc (c23TextBytes cid) 0#32 (pcAt 0#32 (2 * h0)) =
      some (sz, ⟨.BEQ rs1 rs2 imm⟩) :=
    fetchDecode_of_halfStream_single (h0 := h0) hfit (by decide) hchk
  have hpure := bioFetchPureAt_of_halfStream (h0 := h0) hfit (by decide) hchk
  let Q : MachineState 32 → LeakTrace 32 → Prop := fun ms L =>
    ms.pc = (if (ks₀.data.regs.get rs1 == ks₀.data.regs.get rs2) then pcAt 0#32 tgtOff
             else pcAt 0#32 (2 * h0 + sz)) ∧
    ms.data = ks₀.data ∧
    fetchPcsOfLeak L = [BitVec.ofNat 32 (2 * h0)]
  have hev0 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c23TextBytes cid) 0#32)
      (fun st => ∃ L, st.leak = [] ++ L ∧
        (∀ pc ∈ fetchPcsOfLeak L, BioFetchPureAt (c23TextBytes cid) 0#32 pc) ∧ Q st.ms L)
      ⟨⟨⟨ks₀.data.regs, ks₀.data.dmem, ks₀.data.csrs⟩, pcAt 0#32 (2 * h0)⟩, []⟩ := by
    refine byteStepCT_beq_step hfd htgt heven (.done _ ?_)
    refine ⟨[.fetch (0#32 + BitVec.ofNat 32 (2 * h0)) sz,
             .branch (ks₀.data.regs.get rs1 == ks₀.data.regs.get rs2)], rfl, ?_,
      rfl, rfl, by simp [fetchPcsOfLeak, BitVec.zero_add]⟩
    intro pc hm
    simp only [fetchPcsOfLeak, List.mem_singleton] at hm
    exact hpure pc (by simp [blockPcs, hm])
  have hks : (⟨⟨⟨ks₀.data.regs, ks₀.data.dmem, ks₀.data.csrs⟩, pcAt 0#32 (2 * h0)⟩, []⟩ :
      MachineStateCT 32) = ⟨ks₀, []⟩ := by
    cases ks₀ with | mk d pc => cases d; dsimp only at hpc₀; rw [hpc₀]
  rw [hks] at hev0
  obtain ⟨L, core', shared', ks', hExec, hrel', ⟨hpc', hd', hPcs⟩, hdom, hoff⟩ :=
    coreIoExec_of_eventually_fetchPure (P := Q) hrel₀ hlocal₀ hev0
  rw [hPcs] at hExec
  exact ⟨core', shared', ks', hExec, hrel', hpc', hd', hdom, hoff⟩

/-- Lift a single pure `BNE` instruction in `c23TextWords cid` directly to `CoreIoExec`. -/
theorem step_pureBne {cid : CoreId} {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : MachineState 32} {h0 sz tgtOff : Nat} {rs1 rs2 : Reg} {imm : Int64}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * h0))
    (hchk : checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop h0)
      [(sz, ⟨.BNE rs1 rs2 imm⟩)] = true)
    (htgt : (0#32 + BitVec.ofNat 32 (2 * h0)) + imm.toBitVec.setWidth 32 =
      0#32 + BitVec.ofNat 32 tgtOff)
    (heven : (0#32 + BitVec.ofNat 32 tgtOff).toNat % 2 = 0) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = [BitVec.ofNat 32 (2 * h0)].length →
        CoreIoExec cid core₀ shared₀ clks core' shared' [] [BitVec.ofNat 32 (2 * h0)]) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = (if (ks₀.data.regs.get rs1 != ks₀.data.regs.get rs2) then pcAt 0#32 tgtOff
                else pcAt 0#32 (2 * h0 + sz)) ∧
      ks'.data = ks₀.data ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  have hfit := c23TextWords_fit cid
  have hfd : fetchDecode Config.rv32imc (c23TextBytes cid) 0#32 (pcAt 0#32 (2 * h0)) =
      some (sz, ⟨.BNE rs1 rs2 imm⟩) :=
    fetchDecode_of_halfStream_single (h0 := h0) hfit (by decide) hchk
  have hpure := bioFetchPureAt_of_halfStream (h0 := h0) hfit (by decide) hchk
  let Q : MachineState 32 → LeakTrace 32 → Prop := fun ms L =>
    ms.pc = (if (ks₀.data.regs.get rs1 != ks₀.data.regs.get rs2) then pcAt 0#32 tgtOff
             else pcAt 0#32 (2 * h0 + sz)) ∧
    ms.data = ks₀.data ∧
    fetchPcsOfLeak L = [BitVec.ofNat 32 (2 * h0)]
  have hev0 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c23TextBytes cid) 0#32)
      (fun st => ∃ L, st.leak = [] ++ L ∧
        (∀ pc ∈ fetchPcsOfLeak L, BioFetchPureAt (c23TextBytes cid) 0#32 pc) ∧ Q st.ms L)
      ⟨⟨⟨ks₀.data.regs, ks₀.data.dmem, ks₀.data.csrs⟩, pcAt 0#32 (2 * h0)⟩, []⟩ := by
    refine byteStepCT_bne_step hfd htgt heven (.done _ ?_)
    refine ⟨[.fetch (0#32 + BitVec.ofNat 32 (2 * h0)) sz,
             .branch (ks₀.data.regs.get rs1 != ks₀.data.regs.get rs2)], rfl, ?_,
      rfl, rfl, by simp [fetchPcsOfLeak, BitVec.zero_add]⟩
    intro pc hm
    simp only [fetchPcsOfLeak, List.mem_singleton] at hm
    exact hpure pc (by simp [blockPcs, hm])
  have hks : (⟨⟨⟨ks₀.data.regs, ks₀.data.dmem, ks₀.data.csrs⟩, pcAt 0#32 (2 * h0)⟩, []⟩ :
      MachineStateCT 32) = ⟨ks₀, []⟩ := by
    cases ks₀ with | mk d pc => cases d; dsimp only at hpc₀; rw [hpc₀]
  rw [hks] at hev0
  obtain ⟨L, core', shared', ks', hExec, hrel', ⟨hpc', hd', hPcs⟩, hdom, hoff⟩ :=
    coreIoExec_of_eventually_fetchPure (P := Q) hrel₀ hlocal₀ hev0
  rw [hPcs] at hExec
  exact ⟨core', shared', ks', hExec, hrel', hpc', hd', hdom, hoff⟩

/-- Lift a single pure `BGE` instruction in `c23TextWords cid` directly to `CoreIoExec`. -/
theorem step_pureBge {cid : CoreId} {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : MachineState 32} {h0 sz tgtOff : Nat} {rs1 rs2 : Reg} {imm : Int64}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * h0))
    (hchk : checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop h0)
      [(sz, ⟨.BGE rs1 rs2 imm⟩)] = true)
    (htgt : (0#32 + BitVec.ofNat 32 (2 * h0)) + imm.toBitVec.setWidth 32 =
      0#32 + BitVec.ofNat 32 tgtOff)
    (heven : (0#32 + BitVec.ofNat 32 tgtOff).toNat % 2 = 0) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = [BitVec.ofNat 32 (2 * h0)].length →
        CoreIoExec cid core₀ shared₀ clks core' shared' [] [BitVec.ofNat 32 (2 * h0)]) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = (if !(ks₀.data.regs.get rs1).slt (ks₀.data.regs.get rs2) then pcAt 0#32 tgtOff
                else pcAt 0#32 (2 * h0 + sz)) ∧
      ks'.data = ks₀.data ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  have hfit := c23TextWords_fit cid
  have hfd : fetchDecode Config.rv32imc (c23TextBytes cid) 0#32 (pcAt 0#32 (2 * h0)) =
      some (sz, ⟨.BGE rs1 rs2 imm⟩) :=
    fetchDecode_of_halfStream_single (h0 := h0) hfit (by decide) hchk
  have hpure := bioFetchPureAt_of_halfStream (h0 := h0) hfit (by decide) hchk
  let Q : MachineState 32 → LeakTrace 32 → Prop := fun ms L =>
    ms.pc = (if !(ks₀.data.regs.get rs1).slt (ks₀.data.regs.get rs2) then pcAt 0#32 tgtOff
             else pcAt 0#32 (2 * h0 + sz)) ∧
    ms.data = ks₀.data ∧
    fetchPcsOfLeak L = [BitVec.ofNat 32 (2 * h0)]
  have hev0 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c23TextBytes cid) 0#32)
      (fun st => ∃ L, st.leak = [] ++ L ∧
        (∀ pc ∈ fetchPcsOfLeak L, BioFetchPureAt (c23TextBytes cid) 0#32 pc) ∧ Q st.ms L)
      ⟨⟨⟨ks₀.data.regs, ks₀.data.dmem, ks₀.data.csrs⟩, pcAt 0#32 (2 * h0)⟩, []⟩ := by
    refine byteStepCT_bge_step hfd htgt heven (.done _ ?_)
    refine ⟨[.fetch (0#32 + BitVec.ofNat 32 (2 * h0)) sz,
             .branch !(ks₀.data.regs.get rs1).slt (ks₀.data.regs.get rs2)], rfl, ?_,
      rfl, rfl, by simp [fetchPcsOfLeak, BitVec.zero_add]⟩
    intro pc hm
    simp only [fetchPcsOfLeak, List.mem_singleton] at hm
    exact hpure pc (by simp [blockPcs, hm])
  have hks : (⟨⟨⟨ks₀.data.regs, ks₀.data.dmem, ks₀.data.csrs⟩, pcAt 0#32 (2 * h0)⟩, []⟩ :
      MachineStateCT 32) = ⟨ks₀, []⟩ := by
    cases ks₀ with | mk d pc => cases d; dsimp only at hpc₀; rw [hpc₀]
  rw [hks] at hev0
  obtain ⟨L, core', shared', ks', hExec, hrel', ⟨hpc', hd', hPcs⟩, hdom, hoff⟩ :=
    coreIoExec_of_eventually_fetchPure (P := Q) hrel₀ hlocal₀ hev0
  rw [hPcs] at hExec
  exact ⟨core', shared', ks', hExec, hrel', hpc', hd', hdom, hoff⟩

/-- Lift a single pure `JR` (`JALR x0, rs1, 0`) instruction directly to `CoreIoExec`. -/
theorem step_pureJr {cid : CoreId} {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : MachineState 32} {h0 sz : Nat} {rs1 : Reg} {linkVal : BitVec 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * h0))
    (hchk : checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop h0)
      [(sz, ⟨.JALR .x0 rs1 (.int64 0)⟩)] = true)
    (hrs1 : ks₀.data.regs.get rs1 = linkVal) (heven : linkVal.getLsbD 0 = false) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = [BitVec.ofNat 32 (2 * h0)].length →
        CoreIoExec cid core₀ shared₀ clks core' shared' [] [BitVec.ofNat 32 (2 * h0)]) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = Int64.ofBitVec (linkVal.zeroExtend 64) ∧
      ks'.data = ks₀.data ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  have hfit := c23TextWords_fit cid
  have hfd : fetchDecode Config.rv32imc (c23TextBytes cid) 0#32 (pcAt 0#32 (2 * h0)) =
      some (sz, ⟨.JALR .x0 rs1 (.int64 0)⟩) :=
    fetchDecode_of_halfStream_single (h0 := h0) hfit (by decide) hchk
  have hpure := bioFetchPureAt_of_halfStream (h0 := h0) hfit (by decide) hchk
  let Q : MachineState 32 → LeakTrace 32 → Prop := fun ms L =>
    ms.pc = Int64.ofBitVec (linkVal.zeroExtend 64) ∧
    ms.data = ks₀.data ∧
    fetchPcsOfLeak L = [BitVec.ofNat 32 (2 * h0)]
  have hev0 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c23TextBytes cid) 0#32)
      (fun st => ∃ L, st.leak = [] ++ L ∧
        (∀ pc ∈ fetchPcsOfLeak L, BioFetchPureAt (c23TextBytes cid) 0#32 pc) ∧ Q st.ms L)
      ⟨⟨⟨ks₀.data.regs, ks₀.data.dmem, ks₀.data.csrs⟩, pcAt 0#32 (2 * h0)⟩, []⟩ := by
    refine byteStepCT_jr_done hfd hrs1 heven ?_
    refine ⟨[.fetch (0#32 + BitVec.ofNat 32 (2 * h0)) sz, .jalr linkVal], rfl, ?_,
      rfl, rfl, by simp [fetchPcsOfLeak, BitVec.zero_add]⟩
    intro pc hm
    simp only [fetchPcsOfLeak, List.mem_singleton] at hm
    exact hpure pc (by simp [blockPcs, hm])
  have hks : (⟨⟨⟨ks₀.data.regs, ks₀.data.dmem, ks₀.data.csrs⟩, pcAt 0#32 (2 * h0)⟩, []⟩ :
      MachineStateCT 32) = ⟨ks₀, []⟩ := by
    cases ks₀ with | mk d pc => cases d; dsimp only at hpc₀; rw [hpc₀]
  rw [hks] at hev0
  obtain ⟨L, core', shared', ks', hExec, hrel', ⟨hpc', hd', hPcs⟩, hdom, hoff⟩ :=
    coreIoExec_of_eventually_fetchPure (P := Q) hrel₀ hlocal₀ hev0
  rw [hPcs] at hExec
  exact ⟨core', shared', ks', hExec, hrel', hpc', hd', hdom, hoff⟩

/-! ## 3. `BioFifo` & PC Helpers -/

theorem bioFifo_entries_pop {f : BioFifo} {v : BitVec 32} {rest : List (BitVec 32)}
    (h : f.entries = v :: rest) : f.pop.2.entries = rest := by
  simp [BioFifo.pop, h]

theorem bioFifo_writable_of_len_lt8 {f : BioFifo} (h : f.entries.length < 8) :
    f.writable = true := by
  simp only [BioFifo.writable, bioFifoDepth]
  exact decide_eq_true (by omega)

theorem bioFifo_entries_push {f : BioFifo} {v : BitVec 32} (h : f.entries.length < 8) :
    (f.push v).entries = f.entries ++ [v] := by
  have hw : f.writable = true := bioFifo_writable_of_len_lt8 h
  simp [BioFifo.push, hw]

theorem corePc_of_rel_pcAt {cid : CoreId} {img : ByteArray} {core : BioCoreState}
    {shared : BioSharedState} {ks : MachineState 32} {off : Nat}
    (hrel : BioKrakenRelScratch cid img 0#32 core shared ks)
    (hpc : ks.pc = pcAt 0#32 off) : core.pc = BitVec.ofNat 32 off := by
  have h1 := hrel.pcEq
  rw [hpc] at h1
  unfold pcAt at h1
  rw [BitVec.zero_add] at h1
  have h2 := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) h1
  simpa [int64_setWidth32_zeroExtend'] using h2.symm

/-- Existential (O(1) term-size) wrapper for `step_pushFifo`. -/
theorem step_pushFifo_ex {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {h0 sz : Nat} {fid : FifoId} {rs : Reg}
    {v : BitVec 32} {es : List (BitVec 32)}
    (hrel : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c sh ks)
    (hpc : ks.pc = pcAt 0#32 (2 * h0)) (hsz : sz = 2 ∨ sz = 4)
    (hchk : checkBioInsnAt (c23TextWords cid) h0 sz (.ADD (fifoReg fid) .x0 rs) = true)
    (hrs : isRv32eScratchReg rs = true) (hv : ks.data.regs.get rs = v)
    (hent : (sh.fifos.get fid).entries = es) (hlen : es.length < 8) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = [BitVec.ofNat 32 (2 * h0)].length →
        CoreIoExec cid c sh clks c' sh' [.fifoPush fid v] [BitVec.ofNat 32 (2 * h0)]) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = pcAt 0#32 (2 * h0 + sz) ∧
      ks'.data = ks.data ∧
      (sh'.fifos.get fid).entries = es ++ [v] ∧
      (∀ f : FifoId, f ≠ fid → sh'.fifos.get f = sh.fifos.get f) ∧
      sh'.eventBits = sh.eventBits ∧
      sh'.filter = sh.filter ∧
      bioOffDmemPreserved cid ks.data.dmem sh sh' := by
  have hw := bioFifo_writable_of_len_lt8 (by rw [hent]; exact hlen)
  rcases step_pushFifo hrel (corePc_of_rel_pcAt hrel hpc) hsz hchk hrs hw with ⟨hE, hR⟩
  refine ⟨_, _, _, fun clks h => hv ▸ coreIoExec_single_of_forall hE clks h, hR, rfl, rfl,
    ?_, fun f hf => Vec4.get_set_of_ne _ hf.symm _, rfl, rfl, bioOffDmemPreserved_setFifo ..⟩
  rw [Vec4.get_set_same, hv, bioFifo_entries_push (by rw [hent]; exact hlen), hent]

/-- Existential (O(1) term-size) wrapper for `step_popFifo_add`. -/
theorem step_popFifo_add_ex {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {h0 sz : Nat} {fid : FifoId} {rd rs1 : Reg}
    {v : BitVec 32} {rest : List (BitVec 32)}
    (hrel : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c sh ks)
    (hpc : ks.pc = pcAt 0#32 (2 * h0)) (hsz : sz = 2 ∨ sz = 4)
    (hchk : checkBioInsnAt (c23TextWords cid) h0 sz (.ADD rd rs1 (fifoReg fid)) = true)
    (hrs1 : rs1.toNat < 16) (hrd0 : rd ≠ .x0) (hrdSc : isRv32eScratchReg rd = true)
    (hent : (sh.fifos.get fid).entries = v :: rest) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = [BitVec.ofNat 32 (2 * h0)].length →
        CoreIoExec cid c sh clks c' sh' [.fifoPop fid v] [BitVec.ofNat 32 (2 * h0)]) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = pcAt 0#32 (2 * h0 + sz) ∧
      ks'.data.regs = ks.data.regs.set rd (ks.data.regs.get rs1 + v) ∧
      ks'.data.dmem = ks.data.dmem ∧
      (sh'.fifos.get fid).entries = rest ∧
      (sh'.fifos.get fid).lastRead = v ∧
      (∀ f : FifoId, f ≠ fid → sh'.fifos.get f = sh.fifos.get f) ∧
      sh'.eventBits = sh.eventBits ∧
      sh'.filter = sh.filter ∧
      bioOffDmemPreserved cid ks.data.dmem sh sh' := by
  rcases step_popFifo_add hrel (corePc_of_rel_pcAt hrel hpc) hsz hchk hrs1 hrd0 hrdSc hent
    with ⟨hE, hR⟩
  refine ⟨_, _, _, coreIoExec_single_of_forall hE, hR, rfl, rfl, rfl,
    by rw [Vec4.get_set_same]; exact bioFifo_entries_pop hent,
    by rw [Vec4.get_set_same]; simp [BioFifo.pop, hent],
    fun f hf => Vec4.get_set_of_ne _ hf.symm _, rfl, rfl, bioOffDmemPreserved_setFifo ..⟩

/-- Existential (O(1) term-size) wrapper for `step_popFifo_addi`. -/
theorem step_popFifo_addi_ex {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {h0 : Nat} {fid : FifoId} {rd : Reg}
    {v : BitVec 32} {rest : List (BitVec 32)}
    (hrel : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c sh ks)
    (hpc : ks.pc = pcAt 0#32 (2 * h0))
    (hchk : checkBioInsnAt (c23TextWords cid) h0 4 (.ADDI rd (fifoReg fid) (.int64 0)) = true)
    (hrd0 : rd ≠ .x0) (hrdSc : isRv32eScratchReg rd = true)
    (hent : (sh.fifos.get fid).entries = v :: rest) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = [BitVec.ofNat 32 (2 * h0)].length →
        CoreIoExec cid c sh clks c' sh' [.fifoPop fid v] [BitVec.ofNat 32 (2 * h0)]) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = pcAt 0#32 (2 * h0 + 4) ∧
      ks'.data.regs = ks.data.regs.set rd v ∧
      ks'.data.dmem = ks.data.dmem ∧
      (sh'.fifos.get fid).entries = rest ∧
      (sh'.fifos.get fid).lastRead = v ∧
      (∀ f : FifoId, f ≠ fid → sh'.fifos.get f = sh.fifos.get f) ∧
      sh'.eventBits = sh.eventBits ∧
      sh'.filter = sh.filter ∧
      bioOffDmemPreserved cid ks.data.dmem sh sh' := by
  rcases step_popFifo_addi hrel (corePc_of_rel_pcAt hrel hpc) hchk hrd0 hrdSc hent with ⟨hE, hR⟩
  refine ⟨_, _, _, coreIoExec_single_of_forall hE, hR, rfl, rfl, rfl,
    by rw [Vec4.get_set_same]; exact bioFifo_entries_pop hent,
    by rw [Vec4.get_set_same]; simp [BioFifo.pop, hent],
    fun f hf => Vec4.get_set_of_ne _ hf.symm _, rfl, rfl, bioOffDmemPreserved_setFifo ..⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
