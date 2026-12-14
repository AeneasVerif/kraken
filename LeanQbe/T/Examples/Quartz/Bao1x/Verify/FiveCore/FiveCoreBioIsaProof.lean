/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBioCoreProofs
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.ProgCommon

/-!
# 4-Core BIO Coprocessor Pipeline Proof (`FiveCore.FiveCoreBioIsaProof`)

Strictly Tier-0 (`<= std3`, zero `sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`)
whole-system verification of all four Baochip-1x BIO PicoRV32 coprocessor programs
(`bioProg0Words..bioProg3Words`) on `BioIsa.System.BioSystem` (re-exporting all per-core
symbolic execution and `KrakenBridge` lifts from `FiveCoreBioCoreProofs`):

1. **Arbitrary-Interleaving 4-Core `BioSystem` Invariant & Safety (`FiveCoreBioInv`):**
   - `fiveCoreBioInv_init`, `fiveCoreBioInv_env_preserved`,
     `fiveCoreBioInv_env_trace_preserved`, `fiveCoreBioInv_pre_seed_no_done`,
     `fiveCoreBioInv_push_seed`, `fiveCoreBioInv_done_implies_result`,
     `fiveCoreBioInv_race_free`.
2. **Constructive Multi-Core Reachability & 4-Core Necessity:**
   - `fiveCore_bioSystem_reaches_ready_and_done` + `fiveCore_bioSystem_witness_10`: concrete
     `List BioEvent` schedule reaching READY (`event[1] = 1`) and post-seed DONE
     (`event[0] = 1`, `FIFO 0 = [fiveCoreSpec x]`, `gpio.out[0] = 1`, all 4 cores parked,
     zero traps).
   - `fiveCore_bioSystem_requires_all_4_cores`: disabling ANY single core `j : CoreId`
     keeps `event[0] = 0` and `gpio.out[0] = 0` across ALL `IsEnvBioEvent` traces.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs

public section

/-! ## 1. Arbitrary-Interleaving 4-Core `BioSystem` Invariant & Safety (`FiveCoreBioInv`) -/

/-- Four-phase stage index for the serial 4-core BIO cooperative pipeline
(`≤ 8` sub-stages per phase, avoiding large matcher/split blowups). -/
inductive FiveCorePhase where
  | core0 (s : Fin 6)
  | core1 (s : Fin 3)
  | core2 (s : Fin 5)
  | core3 (s : Fin 8)
  deriving DecidableEq, Repr

/-- Common base invariant parameterized by `coreEnabled = en` (instantiated with
`Vec4.replicate true` in `FiveCoreBioInv` and `(Vec4.replicate true).set j false` for
4-core necessity). -/
@[expose] def FiveCoreBaseInvWith (en : Vec4 Bool) (sys : BioSystem) : Prop :=
  sys.coreEnabled = en ∧
  AllBioProgsLoaded sys.shared.imems ∧
  (∀ cid : CoreId,
    (sys.cores.get cid).trapped = false ∧
    (sys.cores.get cid).pendingWb = none ∧
    (sys.cores.get cid).gpioMask = bioGpioMaskReset ∧
    (sys.cores.get cid).eventMask = 0#32)

/-- Phase 0 invariant: Core 0 at `pc ∈ {0, 4, 8, 12, 16, 20}`, Cores 1–3 waiting at `0`. -/
@[expose] def StageCore0 (x : BitVec 32) (seeded : Bool) (s : Fin 6) (sys : BioSystem) : Prop :=
  (sys.cores.get 1).pc = 0#32 ∧ (sys.cores.get 2).pc = 0#32 ∧ (sys.cores.get 3).pc = 0#32 ∧
  (sys.shared.fifos.get 1).entries = [] ∧ (sys.shared.fifos.get 2).entries = [] ∧
  (sys.shared.fifos.get 3).entries = [] ∧ sys.shared.gpio.out = 0#32 ∧
  match s.val with
  | 0 => (sys.cores.get 0).pc = 0#32 ∧ sys.shared.eventBits = 0#24 ∧
         (sys.shared.fifos.get 0).entries = if seeded then [x] else []
  | 1 => (sys.cores.get 0).pc = 4#32 ∧ sys.shared.eventBits = 2#24 ∧
         (sys.shared.fifos.get 0).entries = if seeded then [x] else []
  | 2 => seeded = true ∧ (sys.cores.get 0).pc = 8#32 ∧ (sys.cores.get 0).regs.X10 = x ∧
         sys.shared.eventBits = 2#24 ∧ sys.shared.fifos.get 0 = { entries := [], lastRead := x }
  | 3 => seeded = true ∧ (sys.cores.get 0).pc = 12#32 ∧ (sys.cores.get 0).regs.X10 = x ∧
         (sys.cores.get 0).regs.X11 = 3#32 ∧ sys.shared.eventBits = 2#24 ∧
         sys.shared.fifos.get 0 = { entries := [], lastRead := x }
  | 4 => seeded = true ∧ (sys.cores.get 0).pc = 16#32 ∧
         (sys.cores.get 0).regs.X10 = 3#32 * x ∧ sys.shared.eventBits = 2#24 ∧
         sys.shared.fifos.get 0 = { entries := [], lastRead := x }
  | _ => seeded = true ∧ (sys.cores.get 0).pc = 20#32 ∧
         (sys.cores.get 0).regs.X10 = bioCore0Spec x ∧ sys.shared.eventBits = 2#24 ∧
         sys.shared.fifos.get 0 = { entries := [], lastRead := x }

/-- Phase 1 invariant: Core 0 parked at `24`, Core 1 at `pc ∈ {0, 4, 8}`, Cores 2–3 at `0`. -/
@[expose] def StageCore1 (x : BitVec 32) (s : Fin 3) (sys : BioSystem) : Prop :=
  let y0 := bioCore0Spec x
  (sys.cores.get 0).pc = 24#32 ∧ (sys.cores.get 2).pc = 0#32 ∧ (sys.cores.get 3).pc = 0#32 ∧
  sys.shared.fifos.get 0 = { entries := [], lastRead := x } ∧
  (sys.shared.fifos.get 2).entries = [] ∧ (sys.shared.fifos.get 3).entries = [] ∧
  sys.shared.eventBits = 2#24 ∧ sys.shared.gpio.out = 0#32 ∧
  match s.val with
  | 0 => (sys.cores.get 1).pc = 0#32 ∧ (sys.shared.fifos.get 1).entries = [y0]
  | 1 => (sys.cores.get 1).pc = 4#32 ∧ (sys.cores.get 1).regs.X10 = y0 ∧
         (sys.shared.fifos.get 1).entries = []
  | _ => (sys.cores.get 1).pc = 8#32 ∧ (sys.cores.get 1).regs.X10 = bioCore1Spec y0 ∧
         (sys.shared.fifos.get 1).entries = []

/-- Phase 2 invariant: Cores 0–1 parked, Core 2 at `pc ∈ {0, 4, 8, 12, 16}`, Core 3 at `0`. -/
@[expose] def StageCore2 (x : BitVec 32) (s : Fin 5) (sys : BioSystem) : Prop :=
  let y1 := bioCore1Spec (bioCore0Spec x)
  (sys.cores.get 0).pc = 24#32 ∧ (sys.cores.get 1).pc = 12#32 ∧ (sys.cores.get 3).pc = 0#32 ∧
  sys.shared.fifos.get 0 = { entries := [], lastRead := x } ∧
  (sys.shared.fifos.get 1).entries = [] ∧ (sys.shared.fifos.get 3).entries = [] ∧
  sys.shared.eventBits = 2#24 ∧ sys.shared.gpio.out = 0#32 ∧
  match s.val with
  | 0 => (sys.cores.get 2).pc = 0#32 ∧ (sys.shared.fifos.get 2).entries = [y1]
  | 1 => (sys.cores.get 2).pc = 4#32 ∧ (sys.cores.get 2).regs.X10 = y1 ∧
         (sys.shared.fifos.get 2).entries = []
  | 2 => (sys.cores.get 2).pc = 8#32 ∧ (sys.cores.get 2).regs.X10 = y1 ∧
         (sys.cores.get 2).regs.X11 = 5#32 ∧ (sys.shared.fifos.get 2).entries = []
  | 3 => (sys.cores.get 2).pc = 12#32 ∧ (sys.cores.get 2).regs.X10 = 5#32 * y1 ∧
         (sys.shared.fifos.get 2).entries = []
  | _ => (sys.cores.get 2).pc = 16#32 ∧ (sys.cores.get 2).regs.X10 = bioCore2Spec y1 ∧
         (sys.shared.fifos.get 2).entries = []

/-- Phase 3 invariant: Cores 0–2 parked, Core 3 at `pc ∈ {0, 4, 8, 12, 16, 20, 24, 28}`. -/
@[expose] def StageCore3 (x : BitVec 32) (s : Fin 8) (sys : BioSystem) : Prop :=
  let y2 := bioCore2Spec (bioCore1Spec (bioCore0Spec x))
  (sys.cores.get 0).pc = 24#32 ∧ (sys.cores.get 1).pc = 12#32 ∧ (sys.cores.get 2).pc = 20#32 ∧
  (sys.shared.fifos.get 1).entries = [] ∧ (sys.shared.fifos.get 2).entries = [] ∧
  match s.val with
  | 0 => (sys.cores.get 3).pc = 0#32 ∧
         sys.shared.fifos.get 0 = { entries := [], lastRead := x } ∧
         (sys.shared.fifos.get 3).entries = [y2] ∧
         sys.shared.eventBits = 2#24 ∧ sys.shared.gpio.out = 0#32
  | 1 => (sys.cores.get 3).pc = 4#32 ∧ (sys.cores.get 3).regs.X10 = y2 ∧
         sys.shared.fifos.get 0 = { entries := [], lastRead := x } ∧
         (sys.shared.fifos.get 3).entries = [] ∧
         sys.shared.eventBits = 2#24 ∧ sys.shared.gpio.out = 0#32
  | 2 => (sys.cores.get 3).pc = 8#32 ∧ (sys.cores.get 3).regs.X10 = y2 ∧
         (sys.cores.get 3).regs.X11.ushiftRight 15 = 3#32 ∧
         sys.shared.fifos.get 0 = { entries := [], lastRead := x } ∧
         (sys.shared.fifos.get 3).entries = [] ∧
         sys.shared.eventBits = 2#24 ∧ sys.shared.gpio.out = 0#32
  | 3 => (sys.cores.get 3).pc = 12#32 ∧ (sys.cores.get 3).regs.X10 = y2 ∧
         (sys.cores.get 3).regs.X11 = 3#32 ∧
         sys.shared.fifos.get 0 = { entries := [], lastRead := x } ∧
         (sys.shared.fifos.get 3).entries = [] ∧
         sys.shared.eventBits = 2#24 ∧ sys.shared.gpio.out = 0#32
  | 4 => (sys.cores.get 3).pc = 16#32 ∧ (sys.cores.get 3).regs.X10 = fiveCoreSpec x ∧
         sys.shared.fifos.get 0 = { entries := [], lastRead := x } ∧
         (sys.shared.fifos.get 3).entries = [] ∧
         sys.shared.eventBits = 2#24 ∧ sys.shared.gpio.out = 0#32
  | 5 => (sys.cores.get 3).pc = 20#32 ∧
         sys.shared.fifos.get 0 = { entries := [fiveCoreSpec x], lastRead := x } ∧
         (sys.shared.fifos.get 3).entries = [] ∧
         sys.shared.eventBits = 2#24 ∧ sys.shared.gpio.out = 0#32
  | 6 => (sys.cores.get 3).pc = 24#32 ∧
         sys.shared.fifos.get 0 = { entries := [fiveCoreSpec x], lastRead := x } ∧
         (sys.shared.fifos.get 3).entries = [] ∧
         sys.shared.eventBits = 3#24 ∧ sys.shared.gpio.out = 0#32
  | _ => (sys.cores.get 3).pc = 28#32 ∧
         sys.shared.fifos.get 0 = { entries := [fiveCoreSpec x], lastRead := x } ∧
         (sys.shared.fifos.get 3).entries = [] ∧
         sys.shared.eventBits = 3#24 ∧ sys.shared.gpio.out = 1#32

/-- Phase-indexed 4-core invariant predicate. -/
@[expose] def FiveCorePhaseInv (x : BitVec 32) (seeded : Bool) (ph : FiveCorePhase)
    (sys : BioSystem) : Prop :=
  match ph with
  | .core0 s => StageCore0 x seeded s sys
  | .core1 s => seeded = true ∧ StageCore1 x s sys
  | .core2 s => seeded = true ∧ StageCore2 x s sys
  | .core3 s => seeded = true ∧ StageCore3 x s sys

/-- **Arbitrary-Interleaving 4-Core `BioSystem` Invariant (`FiveCoreBioInv`):**
Characterizes every reachable 4-core `BioSystem` state from post-`finishRestart` reset under
arbitrary interleavings of `coreStep`, `quantumTick`, and `pinChange`, both pre-seed
(`seeded = false`) and post-seed (`seeded = true`). -/
@[expose] def FiveCoreBioInv (x : BitVec 32) (seeded : Bool) (sys : BioSystem) : Prop :=
  FiveCoreBaseInvWith (Vec4.replicate true) sys ∧
  ∃ ph : FiveCorePhase, FiveCorePhaseInv x seeded ph sys

/-- Next decoded instruction for enabled, non-trapped, non-stalled core `cid` in `sys`. -/
@[expose] def bioCoreNextDecoded (cid : CoreId) (sys : BioSystem) : Option DecodedBioInstr :=
  let c := sys.cores.get cid
  if !sys.coreEnabled.get cid || c.trapped || c.pendingWb.isSome then none
  else bioDecode (bioFetchHalf cid sys.shared (c.pc &&& ~~~1#32))
                 (bioFetchWord32 cid sys.shared (c.pc &&& ~~~1#32))

/-- True iff core `cid`'s next instruction reads FIFO `fid` (`x16..x19`). -/
@[expose] def coreReadsFifo (cid : CoreId) (fid : FifoId) (sys : BioSystem) : Bool :=
  match bioCoreNextDecoded cid sys with
  | some d => (bioFifoRdMask d).getLsbD fid.val
  | none   => false

/-- True iff core `cid`'s next instruction writes FIFO `fid` (`x16..x19`). -/
@[expose] def coreWritesFifo (cid : CoreId) (fid : FifoId) (sys : BioSystem) : Bool :=
  match bioCoreNextDecoded cid sys with
  | some d =>
    match d.rd with
    | some r => regToFifo? r == some fid
    | none   => false
  | none   => false

/-- True iff core `cid`'s next instruction writes `x28` (`event_set`, E10 `priority_demux`). -/
@[expose] def coreWritesEventSet (cid : CoreId) (sys : BioSystem) : Bool :=
  match bioCoreNextDecoded cid sys with
  | some d => d.rd == some .x28
  | none   => false

/-- True iff core `cid`'s next instruction writes `x29` (`event_clr`, E10 `scc_ff`). -/
@[expose] def coreWritesEventClr (cid : CoreId) (sys : BioSystem) : Bool :=
  match bioCoreNextDecoded cid sys with
  | some d => d.rd == some .x29
  | none   => false

/-- True iff core `cid`'s next instruction writes a GPIO register (`x21..x25`). -/
@[expose] def coreWritesGpio (cid : CoreId) (sys : BioSystem) : Bool :=
  match bioCoreNextDecoded cid sys with
  | some d =>
    match d.rd with
    | some .x21 | some .x22 | some .x23 | some .x24 | some .x25 => true
    | _ => false
  | none   => false

end

/-! ### Private Helpers for `FiveCoreBioInv` Preservation, Race Freedom & 4-Core Necessity -/

private theorem fin4_cases (c : Fin 4) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
  rcases c with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr rfl))

private def phaseAllowedWhenDisabled (j : CoreId) : FiveCorePhase → Prop
  | .core0 s => j.val = 0 → s.val ≤ 1
  | .core1 s => j.val ≠ 0 ∧ (j.val = 1 → s.val = 0)
  | .core2 s => j.val ≠ 0 ∧ j.val ≠ 1 ∧ (j.val = 2 → s.val = 0)
  | .core3 s => j.val = 3 ∧ s.val = 0

private theorem isWaitingQuantum_false_of_bioProg (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (idx : Nat) (hidx : idx < (bioProgWords cid).length)
    (him : bioProgImemLoaded cid (sh.imems.get cid))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 (4 * idx)) :
    isWaitingQuantum cid c sh = false := by
  unfold isWaitingQuantum
  rcases fin4_cases cid with rfl | rfl | rfl | rfl
  · change idx < 7 at hidx
    match idx, hidx with
    | 0, _ => rw [(bioProg0_ready_step c sh _ him hnt hnp hpc).1]
    | 1, _ =>
      cases hr : (sh.fifos.get 0).readable
      · rw [bioProg0_step_pc4_empty c sh _ him hnt hnp hpc hr]
      · rw [bioProg0_step_pc4_ok c sh _ him hnt hnp hpc hr]
    | 2, _ => rw [bioProg0_step_pc8 c sh _ him hnt hnp hpc]
    | 3, _ => rw [bioProg0_step_pc12 c sh _ him hnt hnp hpc]
    | 4, _ => rw [bioProg0_step_pc16 c sh _ him hnt hnp hpc]
    | 5, _ =>
      cases hw : (sh.fifos.get 1).writable
      · rw [stepCore_eq_clean_of_word 0 c sh _ 5 _
              ⟨⟨.ADDI .x17 .a0 (.int64 0)⟩, 4, .a0, .x0, true, false, some .x17⟩
              (by omega) hnt hnp hpc (him 5 (by decide)) rfl rfl]
        have hcl : stepCoreCleanOp 0 c sh { quantum := false }
            (.ADDI .x17 .a0 (.int64 0)) 4 = _ :=
          stepCoreCleanOp_mv_pushFifo_full 0 c sh { quantum := false } 1 .a0 4 (by decide) hw
        dsimp only; rw [hcl]
      · rw [bioProg0_step_pc20_ok c sh _ him hnt hnp hpc hw]
    | 6, _ => rw [bioProg0_step_pc24 c sh _ him hnt hnp hpc]
  · change idx < 4 at hidx
    match idx, hidx with
    | 0, _ =>
      cases hr : (sh.fifos.get 1).readable
      · rw [bioProg1_step_pc0_empty c sh _ him hnt hnp hpc hr]
      · rw [bioProg1_step_pc0_ok c sh _ him hnt hnp hpc hr]
    | 1, _ => rw [bioProg1_step_pc4 c sh _ him hnt hnp hpc]
    | 2, _ =>
      cases hw : (sh.fifos.get 2).writable
      · rw [stepCore_eq_clean_of_word 1 c sh _ 2 _
              ⟨⟨.ADDI .x18 .a0 (.int64 0)⟩, 4, .a0, .x0, true, false, some .x18⟩
              (by omega) hnt hnp hpc (him 2 (by decide)) rfl rfl]
        have hcl : stepCoreCleanOp 1 c sh { quantum := false }
            (.ADDI .x18 .a0 (.int64 0)) 4 = _ :=
          stepCoreCleanOp_mv_pushFifo_full 1 c sh { quantum := false } 2 .a0 4 (by decide) hw
        dsimp only; rw [hcl]
      · rw [bioProg1_step_pc8_ok c sh _ him hnt hnp hpc hw]
    | 3, _ => rw [bioProg1_step_pc12 c sh _ him hnt hnp hpc]
  · change idx < 6 at hidx
    match idx, hidx with
    | 0, _ =>
      cases hr : (sh.fifos.get 2).readable
      · rw [bioProg2_step_pc0_empty c sh _ him hnt hnp hpc hr]
      · rw [bioProg2_step_pc0_ok c sh _ him hnt hnp hpc hr]
    | 1, _ => rw [bioProg2_step_pc4 c sh _ him hnt hnp hpc]
    | 2, _ => rw [bioProg2_step_pc8 c sh _ him hnt hnp hpc]
    | 3, _ => rw [bioProg2_step_pc12 c sh _ him hnt hnp hpc]
    | 4, _ =>
      cases hw : (sh.fifos.get 3).writable
      · rw [stepCore_eq_clean_of_word 2 c sh _ 4 _
              ⟨⟨.ADDI .x19 .a0 (.int64 0)⟩, 4, .a0, .x0, true, false, some .x19⟩
              (by omega) hnt hnp hpc (him 4 (by decide)) rfl rfl]
        have hcl : stepCoreCleanOp 2 c sh { quantum := false }
            (.ADDI .x19 .a0 (.int64 0)) 4 = _ :=
          stepCoreCleanOp_mv_pushFifo_full 2 c sh { quantum := false } 3 .a0 4 (by decide) hw
        dsimp only; rw [hcl]
      · rw [bioProg2_step_pc16_ok c sh _ him hnt hnp hpc hw]
    | 5, _ => rw [bioProg2_step_pc20 c sh _ him hnt hnp hpc]
  · change idx < 8 at hidx
    match idx, hidx with
    | 0, _ =>
      cases hr : (sh.fifos.get 3).readable
      · rw [bioProg3_step_pc0_empty c sh _ him hnt hnp hpc hr]
      · rw [bioProg3_step_pc0_ok c sh _ him hnt hnp hpc hr]
    | 1, _ => rw [bioProg3_step_pc4 c sh _ him hnt hnp hpc]
    | 2, _ => rw [bioProg3_step_pc8 c sh _ him hnt hnp hpc]
    | 3, _ => rw [bioProg3_step_pc12 c sh _ him hnt hnp hpc]
    | 4, _ =>
      cases hw : (sh.fifos.get 0).writable
      · rw [stepCore_eq_clean_of_word 3 c sh _ 4 _
              ⟨⟨.ADDI .x16 .a0 (.int64 0)⟩, 4, .a0, .x0, true, false, some .x16⟩
              (by omega) hnt hnp hpc (him 4 (by decide)) rfl rfl]
        have hcl : stepCoreCleanOp 3 c sh { quantum := false }
            (.ADDI .x16 .a0 (.int64 0)) 4 = _ :=
          stepCoreCleanOp_mv_pushFifo_full 3 c sh { quantum := false } 0 .a0 4 (by decide) hw
        dsimp only; rw [hcl]
      · rw [bioProg3_step_pc16_ok c sh _ him hnt hnp hpc hw]
    | 5, _ => rw [bioProg3_step_pc20 c sh _ him hnt hnp hpc]
    | 6, _ => rw [bioProg3_step_pc24 c sh _ him hnt hnp hpc]
    | 7, _ => rw [bioProg3_step_pc28 c sh _ him hnt hnp hpc]

private theorem fiveCorePhase_valid_pcs {x : BitVec 32} {seeded : Bool}
    {ph : FiveCorePhase} {sys : BioSystem}
    (hPh : FiveCorePhaseInv x seeded ph sys) (cid : CoreId) :
    ∃ idx, idx < (bioProgWords cid).length ∧
      (sys.cores.get cid).pc = BitVec.ofNat 32 (4 * idx) := by
  rcases fin4_cases cid with rfl | rfl | rfl | rfl
  · cases ph with
    | core0 s =>
      rcases s with ⟨sv, hsv⟩; rcases hPh with ⟨_, _, _, _, _, _, _, hst⟩
      match sv, hsv with
      | 0, _ => exact ⟨0, by decide, hst.1⟩
      | 1, _ => exact ⟨1, by decide, hst.1⟩
      | 2, _ => exact ⟨2, by decide, hst.2.1⟩
      | 3, _ => exact ⟨3, by decide, hst.2.1⟩
      | 4, _ => exact ⟨4, by decide, hst.2.1⟩
      | 5, _ => exact ⟨5, by decide, hst.2.1⟩
    | core1 _ => exact ⟨6, by decide, hPh.2.1⟩
    | core2 _ => exact ⟨6, by decide, hPh.2.1⟩
    | core3 _ => exact ⟨6, by decide, hPh.2.1⟩
  · cases ph with
    | core0 _ => exact ⟨0, by decide, hPh.1⟩
    | core1 s =>
      rcases s with ⟨sv, hsv⟩; rcases hPh.2 with ⟨_, _, _, _, _, _, _, _, hst⟩
      match sv, hsv with
      | 0, _ => exact ⟨0, by decide, hst.1⟩
      | 1, _ => exact ⟨1, by decide, hst.1⟩
      | 2, _ => exact ⟨2, by decide, hst.1⟩
    | core2 _ => exact ⟨3, by decide, hPh.2.2.1⟩
    | core3 _ => exact ⟨3, by decide, hPh.2.2.1⟩
  · cases ph with
    | core0 _ => exact ⟨0, by decide, hPh.2.1⟩
    | core1 _ => exact ⟨0, by decide, hPh.2.2.1⟩
    | core2 s =>
      rcases s with ⟨sv, hsv⟩; rcases hPh.2 with ⟨_, _, _, _, _, _, _, _, hst⟩
      match sv, hsv with
      | 0, _ => exact ⟨0, by decide, hst.1⟩
      | 1, _ => exact ⟨1, by decide, hst.1⟩
      | 2, _ => exact ⟨2, by decide, hst.1⟩
      | 3, _ => exact ⟨3, by decide, hst.1⟩
      | 4, _ => exact ⟨4, by decide, hst.1⟩
    | core3 _ => exact ⟨5, by decide, hPh.2.2.2.1⟩
  · cases ph with
    | core0 _ => exact ⟨0, by decide, hPh.2.2.1⟩
    | core1 _ => exact ⟨0, by decide, hPh.2.2.2.1⟩
    | core2 _ => exact ⟨0, by decide, hPh.2.2.2.1⟩
    | core3 s =>
      rcases s with ⟨sv, hsv⟩; rcases hPh.2 with ⟨_, _, _, _, _, hst⟩
      match sv, hsv with
      | 0, _ => exact ⟨0, by decide, hst.1⟩
      | 1, _ => exact ⟨1, by decide, hst.1⟩
      | 2, _ => exact ⟨2, by decide, hst.1⟩
      | 3, _ => exact ⟨3, by decide, hst.1⟩
      | 4, _ => exact ⟨4, by decide, hst.1⟩
      | 5, _ => exact ⟨5, by decide, hst.1⟩
      | 6, _ => exact ⟨6, by decide, hst.1⟩
      | 7, _ => exact ⟨7, by decide, hst.1⟩

private theorem updateGpioSnap_out (g : GpioState) (mask : BitVec 4) :
    (updateGpioSnap g mask).out = g.out := by
  unfold updateGpioSnap
  dsimp only
  split <;> split <;> rfl

private theorem releaseQuantumCore_noop_of_not_waiting (sys : BioSystem)
    (mask : BitVec 4) (clkCounts : Vec4 (BitVec 30)) (cid : CoreId)
    (hnowait : isWaitingQuantum cid (sys.cores.get cid) sys.shared = false) :
    let s' := releaseQuantumCore sys mask clkCounts cid
    s'.cores = sys.cores ∧ s'.coreEnabled = sys.coreEnabled ∧ s'.shared = sys.shared := by
  unfold releaseQuantumCore
  cases hm : mask.getLsbD cid.val
  · simp only [Bool.not_false, ↓reduceIte, and_self]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases he : sys.coreEnabled.get cid
    · simp only [Bool.not_false, ↓reduceIte, and_self]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnowait, and_self]

private theorem fiveCorePhaseInv_of_proj_eq {x : BitVec 32} {seeded : Bool}
    {ph : FiveCorePhase} {s1 s2 : BioSystem}
    (hc : s2.cores = s1.cores) (hf : s2.shared.fifos = s1.shared.fifos)
    (hev : s2.shared.eventBits = s1.shared.eventBits)
    (hgo : s2.shared.gpio.out = s1.shared.gpio.out)
    (hPh : FiveCorePhaseInv x seeded ph s1) :
    FiveCorePhaseInv x seeded ph s2 := by
  cases ph with
  | core0 s =>
    rcases s with ⟨sv, hsv⟩
    unfold FiveCorePhaseInv StageCore0 at hPh ⊢
    rw [hc, hf, hev, hgo]; exact hPh
  | core1 s =>
    rcases s with ⟨sv, hsv⟩
    unfold FiveCorePhaseInv StageCore1 at hPh ⊢
    rw [hc, hf, hev, hgo]; exact hPh
  | core2 s =>
    rcases s with ⟨sv, hsv⟩
    unfold FiveCorePhaseInv StageCore2 at hPh ⊢
    rw [hc, hf, hev, hgo]; exact hPh
  | core3 s =>
    rcases s with ⟨sv, hsv⟩
    unfold FiveCorePhaseInv StageCore3 at hPh ⊢
    rw [hc, hf, hev, hgo]; exact hPh

private theorem fiveCoreBaseInvWith_of_proj_eq {en : Vec4 Bool} {s1 s2 : BioSystem}
    (hc : s2.cores = s1.cores) (hen : s2.coreEnabled = s1.coreEnabled)
    (him : s2.shared.imems = s1.shared.imems)
    (hBase : FiveCoreBaseInvWith en s1) :
    FiveCoreBaseInvWith en s2 := by
  unfold FiveCoreBaseInvWith at hBase ⊢
  rw [hc, hen, him]; exact hBase

private theorem fiveCoreBaseInvWith_updateCore {en : Vec4 Bool} {sys : BioSystem}
    (cid : CoreId) (c' : BioCoreState) (sh' : BioSharedState)
    (hBase : FiveCoreBaseInvWith en sys)
    (him : sh'.imems = sys.shared.imems)
    (hnt : c'.trapped = false) (hnp : c'.pendingWb = none)
    (hgm : c'.gpioMask = bioGpioMaskReset) (hem : c'.eventMask = 0#32) :
    FiveCoreBaseInvWith en { sys with cores := sys.cores.set cid c', shared := sh' } := by
  refine ⟨hBase.1, by rw [him]; exact hBase.2.1, fun j => ?_⟩
  by_cases hj : j = cid
  · subst hj; simp only [Vec4.get_set_same]; exact ⟨hnt, hnp, hgm, hem⟩
  · simp only [Vec4.get_set_of_ne _ (Ne.symm hj)]; exact hBase.2.2 j

private theorem stepSystem_coreStep_noop {sys : BioSystem} {cid : CoreId} {clk : BitVec 30}
    {st : StepStatus}
    (hstep : stepCore cid (sys.cores.get cid) sys.shared
               { quantum := false, clkCount := clk } = (sys.cores.get cid, sys.shared, st)) :
    (stepSystem sys (.coreStep cid clk)).1 = sys := by
  unfold stepSystem
  cases hen : sys.coreEnabled.get cid
  · simp only [hen, Bool.not_false, ↓reduceIte]
  · simp only [hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hstep, vec4_set_get_self]


private theorem fiveCorePhase_coreStep_core0 {en : Vec4 Bool} {x : BitVec 32}
    {seeded : Bool} {s : Fin 6} {sys : BioSystem}
    (cid : CoreId) (clk : BitVec 30)
    (hen : en.get cid = true)
    (hBase : FiveCoreBaseInvWith en sys)
    (hPh : FiveCorePhaseInv x seeded (.core0 s) sys) :
    let sys' := (stepSystem sys (.coreStep cid clk)).1
    FiveCoreBaseInvWith en sys' ∧
    sys'.shared.imems = sys.shared.imems ∧
    sys'.shared.extMem = sys.shared.extMem ∧
    ∃ ph', FiveCorePhaseInv x seeded ph' sys' ∧
      (∀ j : CoreId, en.get j = false → phaseAllowedWhenDisabled j (.core0 s) →
        phaseAllowedWhenDisabled j ph') := by
  dsimp only
  have hsysEn : sys.coreEnabled.get cid = true := by rw [hBase.1]; exact hen
  have hcidNeDis : ∀ j : CoreId, en.get j = false → j ≠ cid := fun j hj heq => by
    subst heq; rw [hj] at hen; cases hen
  have him := hBase.2.1
  have hcore := hBase.2.2
  have hnoop : (stepSystem sys (.coreStep cid clk)).1 = sys →
      FiveCoreBaseInvWith en (stepSystem sys (.coreStep cid clk)).1 ∧
      (stepSystem sys (.coreStep cid clk)).1.shared.imems = sys.shared.imems ∧
      (stepSystem sys (.coreStep cid clk)).1.shared.extMem = sys.shared.extMem ∧
      ∃ ph', FiveCorePhaseInv x seeded ph' (stepSystem sys (.coreStep cid clk)).1 ∧
        (∀ j : CoreId, en.get j = false → phaseAllowedWhenDisabled j (.core0 s) →
          phaseAllowedWhenDisabled j ph') := fun hEq => by
    rw [hEq]; exact ⟨hBase, rfl, rfl, .core0 s, hPh, fun _ _ hp => hp⟩
  rcases s with ⟨sv, hsv⟩
  rcases hPh with ⟨hp1, hp2, hp3, hf1, hf2, hf3, hgo, hst⟩
  rcases fin4_cases cid with rfl | rfl | rfl | rfl
  · have hjNe0 : ∀ j : CoreId, en.get j = false → j.val ≠ 0 := fun j hj hv =>
      hcidNeDis j hj (Fin.ext hv)
    match sv, hsv with
    | 0, _ =>
      rcases hst with ⟨hp0, hev, hf0⟩
      have hstep := (bioProg0_ready_step (sys.cores.get 0) sys.shared
        { quantum := false, clkCount := clk } (him 0) (hcore 0).1 (hcore 0).2.1 hp0).1
      have hEq : (stepSystem sys (.coreStep 0 clk)).1 =
          { sys with
            cores := sys.cores.set 0 { sys.cores.get 0 with pc := 4#32 }
            shared := { sys.shared with eventBits := 2#24 } } := by
        unfold stepSystem
        simp only [hsysEn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hstep, hev]; rfl
      rw [hEq]
      refine ⟨fiveCoreBaseInvWith_updateCore 0 _ _ hBase rfl (hcore 0).1 (hcore 0).2.1
        (hcore 0).2.2.1 (hcore 0).2.2.2, rfl, rfl, .core0 ⟨1, by decide⟩, ?_,
        fun j hj _ hj0 => absurd hj0 (hjNe0 j hj)⟩
      exact ⟨by simp [Vec4.get_set_of_ne, hp1], by simp [Vec4.get_set_of_ne, hp2],
        by simp [Vec4.get_set_of_ne, hp3], hf1, hf2, hf3, hgo,
        by simp [Vec4.get_set_same], rfl, hf0⟩
    | 1, _ =>
      rcases hst with ⟨hp0, hev, hf0⟩
      cases seeded with
      | false =>
        apply hnoop
        have he0 : (sys.shared.fifos.get 0).readable = false := by
          unfold BioFifo.readable; simp only [Bool.false_eq_true, ↓reduceIte] at hf0; rw [hf0]
          rfl
        exact stepSystem_coreStep_noop
          (bioProg0_step_pc4_empty _ _ _ (him 0) (hcore 0).1 (hcore 0).2.1 hp0 he0)
      | true =>
        simp only [↓reduceIte] at hf0
        have hr0 : (sys.shared.fifos.get 0).readable = true := by
          unfold BioFifo.readable; rw [hf0]; rfl
        have hstep := bioProg0_step_pc4_ok (sys.cores.get 0) sys.shared
          { quantum := false, clkCount := clk } (him 0) (hcore 0).1 (hcore 0).2.1 hp0 hr0
        have hEq : (stepSystem sys (.coreStep 0 clk)).1 =
            { sys with
              cores := sys.cores.set 0
                { sys.cores.get 0 with pc := 8#32, regs := (sys.cores.get 0).regs.set .a0 x }
              shared := { sys.shared with
                fifos := sys.shared.fifos.set 0 { entries := [], lastRead := x } } } := by
          unfold stepSystem
          simp only [hsysEn, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          dsimp only [BioFifo.pop] at hstep; rw [hf0] at hstep; rw [hstep]
        rw [hEq]
        refine ⟨fiveCoreBaseInvWith_updateCore 0 _ _ hBase rfl (hcore 0).1 (hcore 0).2.1
          (hcore 0).2.2.1 (hcore 0).2.2.2, rfl, rfl, .core0 ⟨2, by decide⟩, ?_,
          fun j hj _ hj0 => absurd hj0 (hjNe0 j hj)⟩
        exact ⟨by simp [Vec4.get_set_of_ne, hp1], by simp [Vec4.get_set_of_ne, hp2],
          by simp [Vec4.get_set_of_ne, hp3],
          by simp [Vec4.get_set_of_ne, hf1], by simp [Vec4.get_set_of_ne, hf2],
          by simp [Vec4.get_set_of_ne, hf3], hgo,
          rfl, by rw [Vec4.get_set_same], by rw [Vec4.get_set_same]; rfl,
          hev, by rw [Vec4.get_set_same]⟩
    | 2, _ =>
      rcases hst with ⟨hseed, hp0, ha0, hev, hf0⟩
      have hstep := bioProg0_step_pc8 (sys.cores.get 0) sys.shared
        { quantum := false, clkCount := clk } (him 0) (hcore 0).1 (hcore 0).2.1 hp0
      have hEq : (stepSystem sys (.coreStep 0 clk)).1 =
          { sys with
            cores := sys.cores.set 0
              { sys.cores.get 0 with
                  pc := 12#32, regs := (sys.cores.get 0).regs.set .a1 3#32 } } := by
        unfold stepSystem
        simp only [hsysEn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hstep]
      rw [hEq]
      refine ⟨fiveCoreBaseInvWith_updateCore 0 _ _ hBase rfl (hcore 0).1 (hcore 0).2.1
        (hcore 0).2.2.1 (hcore 0).2.2.2, rfl, rfl, .core0 ⟨3, by decide⟩, ?_,
        fun j hj _ hj0 => absurd hj0 (hjNe0 j hj)⟩
      exact ⟨by simp [Vec4.get_set_of_ne, hp1], by simp [Vec4.get_set_of_ne, hp2],
        by simp [Vec4.get_set_of_ne, hp3], hf1, hf2, hf3, hgo,
        hseed, by rw [Vec4.get_set_same], by rw [Vec4.get_set_same]; exact ha0,
        by rw [Vec4.get_set_same]; rfl, hev, hf0⟩
    | 3, _ =>
      rcases hst with ⟨hseed, hp0, ha0, ha1, hev, hf0⟩
      have hstep := bioProg0_step_pc12 (sys.cores.get 0) sys.shared
        { quantum := false, clkCount := clk } (him 0) (hcore 0).1 (hcore 0).2.1 hp0
      have hEq : (stepSystem sys (.coreStep 0 clk)).1 =
          { sys with
            cores := sys.cores.set 0
              { sys.cores.get 0 with
                  pc := 16#32, regs := (sys.cores.get 0).regs.set .a0 (3#32 * x) } } := by
        unfold stepSystem
        simp only [hsysEn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hstep, ha0, ha1,
          BitVec.mul_comm x 3#32]
      rw [hEq]
      refine ⟨fiveCoreBaseInvWith_updateCore 0 _ _ hBase rfl (hcore 0).1 (hcore 0).2.1
        (hcore 0).2.2.1 (hcore 0).2.2.2, rfl, rfl, .core0 ⟨4, by decide⟩, ?_,
        fun j hj _ hj0 => absurd hj0 (hjNe0 j hj)⟩
      exact ⟨by simp [Vec4.get_set_of_ne, hp1], by simp [Vec4.get_set_of_ne, hp2],
        by simp [Vec4.get_set_of_ne, hp3], hf1, hf2, hf3, hgo,
        hseed, by rw [Vec4.get_set_same], by rw [Vec4.get_set_same]; rfl, hev, hf0⟩
    | 4, _ =>
      rcases hst with ⟨hseed, hp0, ha0, hev, hf0⟩
      have hstep := bioProg0_step_pc16 (sys.cores.get 0) sys.shared
        { quantum := false, clkCount := clk } (him 0) (hcore 0).1 (hcore 0).2.1 hp0
      have hEq : (stepSystem sys (.coreStep 0 clk)).1 =
          { sys with
            cores := sys.cores.set 0
              { sys.cores.get 0 with
                  pc := 20#32, regs := (sys.cores.get 0).regs.set .a0 (bioCore0Spec x) } } := by
        unfold stepSystem
        simp only [hsysEn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hstep, ha0]
        rfl
      rw [hEq]
      refine ⟨fiveCoreBaseInvWith_updateCore 0 _ _ hBase rfl (hcore 0).1 (hcore 0).2.1
        (hcore 0).2.2.1 (hcore 0).2.2.2, rfl, rfl, .core0 ⟨5, by decide⟩, ?_,
        fun j hj _ hj0 => absurd hj0 (hjNe0 j hj)⟩
      exact ⟨by simp [Vec4.get_set_of_ne, hp1], by simp [Vec4.get_set_of_ne, hp2],
        by simp [Vec4.get_set_of_ne, hp3], hf1, hf2, hf3, hgo,
        hseed, by rw [Vec4.get_set_same], by rw [Vec4.get_set_same]; rfl, hev, hf0⟩
    | 5, _ =>
      rcases hst with ⟨hseed, hp0, ha0, hev, hf0⟩
      have hw1 : (sys.shared.fifos.get 1).writable = true := by
        unfold BioFifo.writable; rw [hf1]; decide
      have hstep := bioProg0_step_pc20_ok (sys.cores.get 0) sys.shared
        { quantum := false, clkCount := clk } (him 0) (hcore 0).1 (hcore 0).2.1 hp0 hw1
      have hEq : (stepSystem sys (.coreStep 0 clk)).1 =
          { sys with
            cores := sys.cores.set 0 { sys.cores.get 0 with pc := 24#32 }
            shared := { sys.shared with
              fifos := sys.shared.fifos.set 1
                ((sys.shared.fifos.get 1).push (bioCore0Spec x)) } } := by
        unfold stepSystem
        simp only [hsysEn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hstep, ha0]
      rw [hEq]
      refine ⟨fiveCoreBaseInvWith_updateCore 0 _ _ hBase rfl (hcore 0).1 (hcore 0).2.1
        (hcore 0).2.2.1 (hcore 0).2.2.2, rfl, rfl, .core1 ⟨0, by decide⟩, ?_,
        fun j hj _ => ⟨hjNe0 j hj, fun _ => rfl⟩⟩
      refine ⟨hseed, by simp [Vec4.get_set_same], by simp [Vec4.get_set_of_ne, hp2],
        by simp [Vec4.get_set_of_ne, hp3], by simp [Vec4.get_set_of_ne, hf0],
        by simp [Vec4.get_set_of_ne, hf2], by simp [Vec4.get_set_of_ne, hf3],
        hev, hgo, by simp [Vec4.get_set_of_ne, hp1], ?_⟩
      simp only [Vec4.get_set_same, BioFifo.push, hw1, ↓reduceIte, hf1]; rfl
  · apply hnoop
    have he1 : (sys.shared.fifos.get 1).readable = false := by
      unfold BioFifo.readable; rw [hf1]; rfl
    exact stepSystem_coreStep_noop
      (bioProg1_step_pc0_empty _ _ _ (him 1) (hcore 1).1 (hcore 1).2.1 hp1 he1)
  · apply hnoop
    have he2 : (sys.shared.fifos.get 2).readable = false := by
      unfold BioFifo.readable; rw [hf2]; rfl
    exact stepSystem_coreStep_noop
      (bioProg2_step_pc0_empty _ _ _ (him 2) (hcore 2).1 (hcore 2).2.1 hp2 he2)
  · apply hnoop
    have he3 : (sys.shared.fifos.get 3).readable = false := by
      unfold BioFifo.readable; rw [hf3]; rfl
    exact stepSystem_coreStep_noop
      (bioProg3_step_pc0_empty _ _ _ (him 3) (hcore 3).1 (hcore 3).2.1 hp3 he3)

private theorem fiveCorePhase_coreStep_core1 {en : Vec4 Bool} {x : BitVec 32}
    {seeded : Bool} {s : Fin 3} {sys : BioSystem}
    (cid : CoreId) (clk : BitVec 30)
    (hen : en.get cid = true)
    (hBase : FiveCoreBaseInvWith en sys)
    (hPh : FiveCorePhaseInv x seeded (.core1 s) sys) :
    let sys' := (stepSystem sys (.coreStep cid clk)).1
    FiveCoreBaseInvWith en sys' ∧
    sys'.shared.imems = sys.shared.imems ∧
    sys'.shared.extMem = sys.shared.extMem ∧
    ∃ ph', FiveCorePhaseInv x seeded ph' sys' ∧
      (∀ j : CoreId, en.get j = false → phaseAllowedWhenDisabled j (.core1 s) →
        phaseAllowedWhenDisabled j ph') := by
  dsimp only
  have hsysEn : sys.coreEnabled.get cid = true := by rw [hBase.1]; exact hen
  have hcidNeDis : ∀ j : CoreId, en.get j = false → j ≠ cid := fun j hj heq => by
    subst heq; rw [hj] at hen; cases hen
  have him := hBase.2.1
  have hcore := hBase.2.2
  have hnoop : (stepSystem sys (.coreStep cid clk)).1 = sys →
      FiveCoreBaseInvWith en (stepSystem sys (.coreStep cid clk)).1 ∧
      (stepSystem sys (.coreStep cid clk)).1.shared.imems = sys.shared.imems ∧
      (stepSystem sys (.coreStep cid clk)).1.shared.extMem = sys.shared.extMem ∧
      ∃ ph', FiveCorePhaseInv x seeded ph' (stepSystem sys (.coreStep cid clk)).1 ∧
        (∀ j : CoreId, en.get j = false → phaseAllowedWhenDisabled j (.core1 s) →
          phaseAllowedWhenDisabled j ph') := fun hEq => by
    rw [hEq]; exact ⟨hBase, rfl, rfl, .core1 s, hPh, fun _ _ hp => hp⟩
  rcases s with ⟨sv, hsv⟩
  rcases hPh with ⟨hseed, hp0, hp2, hp3, hf0, hf2, hf3, hev, hgo, hst⟩
  rcases fin4_cases cid with rfl | rfl | rfl | rfl
  · apply hnoop
    exact stepSystem_coreStep_noop
      (bioProg0_step_pc24 _ _ _ (him 0) (hcore 0).1 (hcore 0).2.1 hp0)
  · have hjNe1 : ∀ j : CoreId, en.get j = false → j.val ≠ 1 := fun j hj hv =>
      hcidNeDis j hj (Fin.ext hv)
    match sv, hsv with
    | 0, _ =>
      rcases hst with ⟨hp1, hf1⟩
      have hr1 : (sys.shared.fifos.get 1).readable = true := by
        unfold BioFifo.readable; rw [hf1]; rfl
      have hstep := bioProg1_step_pc0_ok (sys.cores.get 1) sys.shared
        { quantum := false, clkCount := clk } (him 1) (hcore 1).1 (hcore 1).2.1 hp1 hr1
      have hEq : (stepSystem sys (.coreStep 1 clk)).1 =
          { sys with
            cores := sys.cores.set 1
              { sys.cores.get 1 with
                  pc := 4#32, regs := (sys.cores.get 1).regs.set .a0 (bioCore0Spec x) }
            shared := { sys.shared with
              fifos := sys.shared.fifos.set 1
                { entries := [], lastRead := bioCore0Spec x } } } := by
        unfold stepSystem
        simp only [hsysEn, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        dsimp only [BioFifo.pop] at hstep; rw [hf1] at hstep; rw [hstep]
      rw [hEq]
      refine ⟨fiveCoreBaseInvWith_updateCore 1 _ _ hBase rfl (hcore 1).1 (hcore 1).2.1
        (hcore 1).2.2.1 (hcore 1).2.2.2, rfl, rfl, .core1 ⟨1, by decide⟩, ?_,
        fun j hj hall => ⟨hall.1, fun hj1 => absurd hj1 (hjNe1 j hj)⟩⟩
      exact ⟨hseed, by simp [Vec4.get_set_of_ne, hp0], by simp [Vec4.get_set_of_ne, hp2],
        by simp [Vec4.get_set_of_ne, hp3], by simp [Vec4.get_set_of_ne, hf0],
        by simp [Vec4.get_set_of_ne, hf2], by simp [Vec4.get_set_of_ne, hf3],
        hev, hgo, by rw [Vec4.get_set_same], by rw [Vec4.get_set_same]; rfl,
        by rw [Vec4.get_set_same]⟩
    | 1, _ =>
      rcases hst with ⟨hp1, ha0, hf1⟩
      have hstep := bioProg1_step_pc4 (sys.cores.get 1) sys.shared
        { quantum := false, clkCount := clk } (him 1) (hcore 1).1 (hcore 1).2.1 hp1
      have hEq : (stepSystem sys (.coreStep 1 clk)).1 =
          { sys with
            cores := sys.cores.set 1
              { sys.cores.get 1 with
                  pc := 8#32
                  regs := (sys.cores.get 1).regs.set .a0
                    (bioCore1Spec (bioCore0Spec x)) } } := by
        unfold stepSystem
        simp only [hsysEn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hstep, ha0]; rfl
      rw [hEq]
      refine ⟨fiveCoreBaseInvWith_updateCore 1 _ _ hBase rfl (hcore 1).1 (hcore 1).2.1
        (hcore 1).2.2.1 (hcore 1).2.2.2, rfl, rfl, .core1 ⟨2, by decide⟩, ?_,
        fun j hj hall => ⟨hall.1, fun hj1 => absurd hj1 (hjNe1 j hj)⟩⟩
      exact ⟨hseed, by simp [Vec4.get_set_of_ne, hp0], by simp [Vec4.get_set_of_ne, hp2],
        by simp [Vec4.get_set_of_ne, hp3], hf0, hf2, hf3, hev, hgo,
        by rw [Vec4.get_set_same], by rw [Vec4.get_set_same]; rfl, hf1⟩
    | 2, _ =>
      rcases hst with ⟨hp1, ha0, hf1⟩
      have hw2 : (sys.shared.fifos.get 2).writable = true := by
        unfold BioFifo.writable; rw [hf2]; decide
      have hstep := bioProg1_step_pc8_ok (sys.cores.get 1) sys.shared
        { quantum := false, clkCount := clk } (him 1) (hcore 1).1 (hcore 1).2.1 hp1 hw2
      have hEq : (stepSystem sys (.coreStep 1 clk)).1 =
          { sys with
            cores := sys.cores.set 1 { sys.cores.get 1 with pc := 12#32 }
            shared := { sys.shared with
              fifos := sys.shared.fifos.set 2
                ((sys.shared.fifos.get 2).push (bioCore1Spec (bioCore0Spec x))) } } := by
        unfold stepSystem
        simp only [hsysEn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hstep, ha0]
      rw [hEq]
      refine ⟨fiveCoreBaseInvWith_updateCore 1 _ _ hBase rfl (hcore 1).1 (hcore 1).2.1
        (hcore 1).2.2.1 (hcore 1).2.2.2, rfl, rfl, .core2 ⟨0, by decide⟩, ?_,
        fun j hj hall => ⟨hall.1, hjNe1 j hj, fun _ => rfl⟩⟩
      refine ⟨hseed, by simp [Vec4.get_set_of_ne, hp0], by simp [Vec4.get_set_same],
        by simp [Vec4.get_set_of_ne, hp3], by simp [Vec4.get_set_of_ne, hf0],
        by simp [Vec4.get_set_of_ne, hf1], by simp [Vec4.get_set_of_ne, hf3],
        hev, hgo, by simp [Vec4.get_set_of_ne, hp2], ?_⟩
      simp only [Vec4.get_set_same, BioFifo.push, hw2, ↓reduceIte, hf2]; rfl
  · apply hnoop
    have he2 : (sys.shared.fifos.get 2).readable = false := by
      unfold BioFifo.readable; rw [hf2]; rfl
    exact stepSystem_coreStep_noop
      (bioProg2_step_pc0_empty _ _ _ (him 2) (hcore 2).1 (hcore 2).2.1 hp2 he2)
  · apply hnoop
    have he3 : (sys.shared.fifos.get 3).readable = false := by
      unfold BioFifo.readable; rw [hf3]; rfl
    exact stepSystem_coreStep_noop
      (bioProg3_step_pc0_empty _ _ _ (him 3) (hcore 3).1 (hcore 3).2.1 hp3 he3)

private theorem fiveCorePhase_coreStep_core2 {en : Vec4 Bool} {x : BitVec 32}
    {seeded : Bool} {s : Fin 5} {sys : BioSystem}
    (cid : CoreId) (clk : BitVec 30)
    (hen : en.get cid = true)
    (hBase : FiveCoreBaseInvWith en sys)
    (hPh : FiveCorePhaseInv x seeded (.core2 s) sys) :
    let sys' := (stepSystem sys (.coreStep cid clk)).1
    FiveCoreBaseInvWith en sys' ∧
    sys'.shared.imems = sys.shared.imems ∧
    sys'.shared.extMem = sys.shared.extMem ∧
    ∃ ph', FiveCorePhaseInv x seeded ph' sys' ∧
      (∀ j : CoreId, en.get j = false → phaseAllowedWhenDisabled j (.core2 s) →
        phaseAllowedWhenDisabled j ph') := by
  dsimp only
  have hsysEn : sys.coreEnabled.get cid = true := by rw [hBase.1]; exact hen
  have hcidNeDis : ∀ j : CoreId, en.get j = false → j ≠ cid := fun j hj heq => by
    subst heq; rw [hj] at hen; cases hen
  have him := hBase.2.1
  have hcore := hBase.2.2
  have hnoop : (stepSystem sys (.coreStep cid clk)).1 = sys →
      FiveCoreBaseInvWith en (stepSystem sys (.coreStep cid clk)).1 ∧
      (stepSystem sys (.coreStep cid clk)).1.shared.imems = sys.shared.imems ∧
      (stepSystem sys (.coreStep cid clk)).1.shared.extMem = sys.shared.extMem ∧
      ∃ ph', FiveCorePhaseInv x seeded ph' (stepSystem sys (.coreStep cid clk)).1 ∧
        (∀ j : CoreId, en.get j = false → phaseAllowedWhenDisabled j (.core2 s) →
          phaseAllowedWhenDisabled j ph') := fun hEq => by
    rw [hEq]; exact ⟨hBase, rfl, rfl, .core2 s, hPh, fun _ _ hp => hp⟩
  rcases s with ⟨sv, hsv⟩
  rcases hPh with ⟨hseed, hp0, hp1, hp3, hf0, hf1, hf3, hev, hgo, hst⟩
  rcases fin4_cases cid with rfl | rfl | rfl | rfl
  · apply hnoop
    exact stepSystem_coreStep_noop
      (bioProg0_step_pc24 _ _ _ (him 0) (hcore 0).1 (hcore 0).2.1 hp0)
  · apply hnoop
    exact stepSystem_coreStep_noop
      (bioProg1_step_pc12 _ _ _ (him 1) (hcore 1).1 (hcore 1).2.1 hp1)
  · have hjNe2 : ∀ j : CoreId, en.get j = false → j.val ≠ 2 := fun j hj hv =>
      hcidNeDis j hj (Fin.ext hv)
    match sv, hsv with
    | 0, _ =>
      rcases hst with ⟨hp2, hf2⟩
      have hr2 : (sys.shared.fifos.get 2).readable = true := by
        unfold BioFifo.readable; rw [hf2]; rfl
      have hstep := bioProg2_step_pc0_ok (sys.cores.get 2) sys.shared
        { quantum := false, clkCount := clk } (him 2) (hcore 2).1 (hcore 2).2.1 hp2 hr2
      have hEq : (stepSystem sys (.coreStep 2 clk)).1 =
          { sys with
            cores := sys.cores.set 2
              { sys.cores.get 2 with
                  pc := 4#32
                  regs := (sys.cores.get 2).regs.set .a0 (bioCore1Spec (bioCore0Spec x)) }
            shared := { sys.shared with
              fifos := sys.shared.fifos.set 2
                { entries := [], lastRead := bioCore1Spec (bioCore0Spec x) } } } := by
        unfold stepSystem
        simp only [hsysEn, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        dsimp only [BioFifo.pop] at hstep; rw [hf2] at hstep; rw [hstep]
      rw [hEq]
      refine ⟨fiveCoreBaseInvWith_updateCore 2 _ _ hBase rfl (hcore 2).1 (hcore 2).2.1
        (hcore 2).2.2.1 (hcore 2).2.2.2, rfl, rfl, .core2 ⟨1, by decide⟩, ?_,
        fun j hj hall => ⟨hall.1, hall.2.1, fun hj2 => absurd hj2 (hjNe2 j hj)⟩⟩
      exact ⟨hseed, by simp [Vec4.get_set_of_ne, hp0], by simp [Vec4.get_set_of_ne, hp1],
        by simp [Vec4.get_set_of_ne, hp3], by simp [Vec4.get_set_of_ne, hf0],
        by simp [Vec4.get_set_of_ne, hf1], by simp [Vec4.get_set_of_ne, hf3],
        hev, hgo, by rw [Vec4.get_set_same], by rw [Vec4.get_set_same]; rfl,
        by rw [Vec4.get_set_same]⟩
    | 1, _ =>
      rcases hst with ⟨hp2, ha0, hf2⟩
      have hstep := bioProg2_step_pc4 (sys.cores.get 2) sys.shared
        { quantum := false, clkCount := clk } (him 2) (hcore 2).1 (hcore 2).2.1 hp2
      have hEq : (stepSystem sys (.coreStep 2 clk)).1 =
          { sys with
            cores := sys.cores.set 2
              { sys.cores.get 2 with
                  pc := 8#32, regs := (sys.cores.get 2).regs.set .a1 5#32 } } := by
        unfold stepSystem
        simp only [hsysEn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hstep]
      rw [hEq]
      refine ⟨fiveCoreBaseInvWith_updateCore 2 _ _ hBase rfl (hcore 2).1 (hcore 2).2.1
        (hcore 2).2.2.1 (hcore 2).2.2.2, rfl, rfl, .core2 ⟨2, by decide⟩, ?_,
        fun j hj hall => ⟨hall.1, hall.2.1, fun hj2 => absurd hj2 (hjNe2 j hj)⟩⟩
      exact ⟨hseed, by simp [Vec4.get_set_of_ne, hp0], by simp [Vec4.get_set_of_ne, hp1],
        by simp [Vec4.get_set_of_ne, hp3], hf0, hf1, hf3, hev, hgo,
        by rw [Vec4.get_set_same], by rw [Vec4.get_set_same]; exact ha0,
        by rw [Vec4.get_set_same]; rfl, hf2⟩
    | 2, _ =>
      rcases hst with ⟨hp2, ha0, ha1, hf2⟩
      have hstep := bioProg2_step_pc8 (sys.cores.get 2) sys.shared
        { quantum := false, clkCount := clk } (him 2) (hcore 2).1 (hcore 2).2.1 hp2
      have hEq : (stepSystem sys (.coreStep 2 clk)).1 =
          { sys with
            cores := sys.cores.set 2
              { sys.cores.get 2 with
                  pc := 12#32
                  regs := (sys.cores.get 2).regs.set .a0
                    (5#32 * bioCore1Spec (bioCore0Spec x)) } } := by
        unfold stepSystem
        simp only [hsysEn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hstep, ha0, ha1,
          BitVec.mul_comm (bioCore1Spec (bioCore0Spec x)) 5#32]
      rw [hEq]
      refine ⟨fiveCoreBaseInvWith_updateCore 2 _ _ hBase rfl (hcore 2).1 (hcore 2).2.1
        (hcore 2).2.2.1 (hcore 2).2.2.2, rfl, rfl, .core2 ⟨3, by decide⟩, ?_,
        fun j hj hall => ⟨hall.1, hall.2.1, fun hj2 => absurd hj2 (hjNe2 j hj)⟩⟩
      exact ⟨hseed, by simp [Vec4.get_set_of_ne, hp0], by simp [Vec4.get_set_of_ne, hp1],
        by simp [Vec4.get_set_of_ne, hp3], hf0, hf1, hf3, hev, hgo,
        by rw [Vec4.get_set_same], by rw [Vec4.get_set_same]; rfl, hf2⟩
    | 3, _ =>
      rcases hst with ⟨hp2, ha0, hf2⟩
      have hstep := bioProg2_step_pc12 (sys.cores.get 2) sys.shared
        { quantum := false, clkCount := clk } (him 2) (hcore 2).1 (hcore 2).2.1 hp2
      have hEq : (stepSystem sys (.coreStep 2 clk)).1 =
          { sys with
            cores := sys.cores.set 2
              { sys.cores.get 2 with
                  pc := 16#32
                  regs := (sys.cores.get 2).regs.set .a0
                    (bioCore2Spec (bioCore1Spec (bioCore0Spec x))) } } := by
        unfold stepSystem
        simp only [hsysEn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hstep, ha0]; rfl
      rw [hEq]
      refine ⟨fiveCoreBaseInvWith_updateCore 2 _ _ hBase rfl (hcore 2).1 (hcore 2).2.1
        (hcore 2).2.2.1 (hcore 2).2.2.2, rfl, rfl, .core2 ⟨4, by decide⟩, ?_,
        fun j hj hall => ⟨hall.1, hall.2.1, fun hj2 => absurd hj2 (hjNe2 j hj)⟩⟩
      exact ⟨hseed, by simp [Vec4.get_set_of_ne, hp0], by simp [Vec4.get_set_of_ne, hp1],
        by simp [Vec4.get_set_of_ne, hp3], hf0, hf1, hf3, hev, hgo,
        by rw [Vec4.get_set_same], by rw [Vec4.get_set_same]; rfl, hf2⟩
    | 4, _ =>
      rcases hst with ⟨hp2, ha0, hf2⟩
      have hw3 : (sys.shared.fifos.get 3).writable = true := by
        unfold BioFifo.writable; rw [hf3]; decide
      have hstep := bioProg2_step_pc16_ok (sys.cores.get 2) sys.shared
        { quantum := false, clkCount := clk } (him 2) (hcore 2).1 (hcore 2).2.1 hp2 hw3
      have hEq : (stepSystem sys (.coreStep 2 clk)).1 =
          { sys with
            cores := sys.cores.set 2 { sys.cores.get 2 with pc := 20#32 }
            shared := { sys.shared with
              fifos := sys.shared.fifos.set 3
                ((sys.shared.fifos.get 3).push
                  (bioCore2Spec (bioCore1Spec (bioCore0Spec x)))) } } := by
        unfold stepSystem
        simp only [hsysEn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hstep, ha0]
      have hj3 : ∀ j : CoreId, en.get j = false →
          phaseAllowedWhenDisabled j (.core2 ⟨4, by decide⟩) → j.val = 3 := by
        intro j hj hall
        have := j.isLt; have := hall.1; have := hall.2.1; have := hjNe2 j hj; omega
      rw [hEq]
      refine ⟨fiveCoreBaseInvWith_updateCore 2 _ _ hBase rfl (hcore 2).1 (hcore 2).2.1
        (hcore 2).2.2.1 (hcore 2).2.2.2, rfl, rfl, .core3 ⟨0, by decide⟩, ?_,
        fun j hj hall => ⟨hj3 j hj hall, rfl⟩⟩
      refine ⟨hseed, by simp [Vec4.get_set_of_ne, hp0], by simp [Vec4.get_set_of_ne, hp1],
        by simp [Vec4.get_set_same], by simp [Vec4.get_set_of_ne, hf1],
        by simp [Vec4.get_set_of_ne, hf2], by simp [Vec4.get_set_of_ne, hp3],
        by simp [Vec4.get_set_of_ne, hf0], ?_, hev, hgo⟩
      simp only [Vec4.get_set_same, BioFifo.push, hw3, ↓reduceIte, hf3]; rfl
  · apply hnoop
    have he3 : (sys.shared.fifos.get 3).readable = false := by
      unfold BioFifo.readable; rw [hf3]; rfl
    exact stepSystem_coreStep_noop
      (bioProg3_step_pc0_empty _ _ _ (him 3) (hcore 3).1 (hcore 3).2.1 hp3 he3)

private theorem fiveCorePhase_coreStep_core3 {en : Vec4 Bool} {x : BitVec 32}
    {seeded : Bool} {s : Fin 8} {sys : BioSystem}
    (cid : CoreId) (clk : BitVec 30)
    (hen : en.get cid = true)
    (hBase : FiveCoreBaseInvWith en sys)
    (hPh : FiveCorePhaseInv x seeded (.core3 s) sys) :
    let sys' := (stepSystem sys (.coreStep cid clk)).1
    FiveCoreBaseInvWith en sys' ∧
    sys'.shared.imems = sys.shared.imems ∧
    sys'.shared.extMem = sys.shared.extMem ∧
    ∃ ph', FiveCorePhaseInv x seeded ph' sys' ∧
      (∀ j : CoreId, en.get j = false → phaseAllowedWhenDisabled j (.core3 s) →
        phaseAllowedWhenDisabled j ph') := by
  dsimp only
  have hsysEn : sys.coreEnabled.get cid = true := by rw [hBase.1]; exact hen
  have hcidNeDis : ∀ j : CoreId, en.get j = false → j ≠ cid := fun j hj heq => by
    subst heq; rw [hj] at hen; cases hen
  have him := hBase.2.1
  have hcore := hBase.2.2
  have hnoop : (stepSystem sys (.coreStep cid clk)).1 = sys →
      FiveCoreBaseInvWith en (stepSystem sys (.coreStep cid clk)).1 ∧
      (stepSystem sys (.coreStep cid clk)).1.shared.imems = sys.shared.imems ∧
      (stepSystem sys (.coreStep cid clk)).1.shared.extMem = sys.shared.extMem ∧
      ∃ ph', FiveCorePhaseInv x seeded ph' (stepSystem sys (.coreStep cid clk)).1 ∧
        (∀ j : CoreId, en.get j = false → phaseAllowedWhenDisabled j (.core3 s) →
          phaseAllowedWhenDisabled j ph') := fun hEq => by
    rw [hEq]; exact ⟨hBase, rfl, rfl, .core3 s, hPh, fun _ _ hp => hp⟩
  rcases s with ⟨sv, hsv⟩
  rcases hPh with ⟨hseed, hp0, hp1, hp2, hf1, hf2, hst⟩
  rcases fin4_cases cid with rfl | rfl | rfl | rfl
  · apply hnoop
    exact stepSystem_coreStep_noop
      (bioProg0_step_pc24 _ _ _ (him 0) (hcore 0).1 (hcore 0).2.1 hp0)
  · apply hnoop
    exact stepSystem_coreStep_noop
      (bioProg1_step_pc12 _ _ _ (him 1) (hcore 1).1 (hcore 1).2.1 hp1)
  · apply hnoop
    exact stepSystem_coreStep_noop
      (bioProg2_step_pc20 _ _ _ (him 2) (hcore 2).1 (hcore 2).2.1 hp2)
  · have hdisVac : ∀ (j : CoreId) (ph' : FiveCorePhase), en.get j = false →
        phaseAllowedWhenDisabled j (.core3 ⟨sv, hsv⟩) → phaseAllowedWhenDisabled j ph' :=
      fun j _ hj hall => absurd (Fin.ext hall.1) (hcidNeDis j hj)
    match sv, hsv with
    | 0, _ =>
      rcases hst with ⟨hp3, hf0, hf3, hev, hgo⟩
      have hr3 : (sys.shared.fifos.get 3).readable = true := by
        unfold BioFifo.readable; rw [hf3]; rfl
      have hstep := bioProg3_step_pc0_ok (sys.cores.get 3) sys.shared
        { quantum := false, clkCount := clk } (him 3) (hcore 3).1 (hcore 3).2.1 hp3 hr3
      have hEq : (stepSystem sys (.coreStep 3 clk)).1 =
          { sys with
            cores := sys.cores.set 3
              { sys.cores.get 3 with
                  pc := 4#32
                  regs := (sys.cores.get 3).regs.set .a0
                    (bioCore2Spec (bioCore1Spec (bioCore0Spec x))) }
            shared := { sys.shared with
              fifos := sys.shared.fifos.set 3
                { entries := []
                  lastRead := bioCore2Spec (bioCore1Spec (bioCore0Spec x)) } } } := by
        unfold stepSystem
        simp only [hsysEn, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        dsimp only [BioFifo.pop] at hstep; rw [hf3] at hstep; rw [hstep]
      rw [hEq]
      refine ⟨fiveCoreBaseInvWith_updateCore 3 _ _ hBase rfl (hcore 3).1 (hcore 3).2.1
        (hcore 3).2.2.1 (hcore 3).2.2.2, rfl, rfl, .core3 ⟨1, by decide⟩, ?_,
        fun j hj hall => hdisVac j _ hj hall⟩
      exact ⟨hseed, by simp [Vec4.get_set_of_ne, hp0], by simp [Vec4.get_set_of_ne, hp1],
        by simp [Vec4.get_set_of_ne, hp2], by simp [Vec4.get_set_of_ne, hf1],
        by simp [Vec4.get_set_of_ne, hf2], by rw [Vec4.get_set_same],
        by rw [Vec4.get_set_same]; rfl, by simp [Vec4.get_set_of_ne, hf0],
        by rw [Vec4.get_set_same], hev, hgo⟩
    | 1, _ =>
      rcases hst with ⟨hp3, ha0, hf0, hf3, hev, hgo⟩
      have hstep := bioProg3_step_pc4 (sys.cores.get 3) sys.shared
        { quantum := false, clkCount := clk } (him 3) (hcore 3).1 (hcore 3).2.1 hp3
      have hEq : (stepSystem sys (.coreStep 3 clk)).1 =
          { sys with
            cores := sys.cores.set 3
              { sys.cores.get 3 with
                  pc := 8#32
                  regs := (sys.cores.get 3).regs.set .a1
                    ((3#2 ++ clk).ushiftRight 15) } } := by
        unfold stepSystem
        simp only [hsysEn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hstep]
      rw [hEq]
      refine ⟨fiveCoreBaseInvWith_updateCore 3 _ _ hBase rfl (hcore 3).1 (hcore 3).2.1
        (hcore 3).2.2.1 (hcore 3).2.2.2, rfl, rfl, .core3 ⟨2, by decide⟩, ?_,
        fun j hj hall => hdisVac j _ hj hall⟩
      exact ⟨hseed, by simp [Vec4.get_set_of_ne, hp0], by simp [Vec4.get_set_of_ne, hp1],
        by simp [Vec4.get_set_of_ne, hp2], hf1, hf2,
        by rw [Vec4.get_set_same], by rw [Vec4.get_set_same]; exact ha0,
        by rw [Vec4.get_set_same]; exact cid3_srli15_srli15 clk,
        hf0, hf3, hev, hgo⟩
    | 2, _ =>
      rcases hst with ⟨hp3, ha0, ha1sh, hf0, hf3, hev, hgo⟩
      have hstep := bioProg3_step_pc8 (sys.cores.get 3) sys.shared
        { quantum := false, clkCount := clk } (him 3) (hcore 3).1 (hcore 3).2.1 hp3
      have hEq : (stepSystem sys (.coreStep 3 clk)).1 =
          { sys with
            cores := sys.cores.set 3
              { sys.cores.get 3 with
                  pc := 12#32, regs := (sys.cores.get 3).regs.set .a1 3#32 } } := by
        unfold stepSystem
        simp only [hsysEn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hstep, ha1sh]
      rw [hEq]
      refine ⟨fiveCoreBaseInvWith_updateCore 3 _ _ hBase rfl (hcore 3).1 (hcore 3).2.1
        (hcore 3).2.2.1 (hcore 3).2.2.2, rfl, rfl, .core3 ⟨3, by decide⟩, ?_,
        fun j hj hall => hdisVac j _ hj hall⟩
      exact ⟨hseed, by simp [Vec4.get_set_of_ne, hp0], by simp [Vec4.get_set_of_ne, hp1],
        by simp [Vec4.get_set_of_ne, hp2], hf1, hf2,
        by rw [Vec4.get_set_same], by rw [Vec4.get_set_same]; exact ha0,
        by rw [Vec4.get_set_same]; rfl, hf0, hf3, hev, hgo⟩
    | 3, _ =>
      rcases hst with ⟨hp3, ha0, ha1, hf0, hf3, hev, hgo⟩
      have hstep := bioProg3_step_pc12 (sys.cores.get 3) sys.shared
        { quantum := false, clkCount := clk } (him 3) (hcore 3).1 (hcore 3).2.1 hp3
      have hEq : (stepSystem sys (.coreStep 3 clk)).1 =
          { sys with
            cores := sys.cores.set 3
              { sys.cores.get 3 with
                  pc := 16#32, regs := (sys.cores.get 3).regs.set .a0 (fiveCoreSpec x) } } := by
        unfold stepSystem
        simp only [hsysEn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hstep, ha0, ha1]; rfl
      rw [hEq]
      refine ⟨fiveCoreBaseInvWith_updateCore 3 _ _ hBase rfl (hcore 3).1 (hcore 3).2.1
        (hcore 3).2.2.1 (hcore 3).2.2.2, rfl, rfl, .core3 ⟨4, by decide⟩, ?_,
        fun j hj hall => hdisVac j _ hj hall⟩
      exact ⟨hseed, by simp [Vec4.get_set_of_ne, hp0], by simp [Vec4.get_set_of_ne, hp1],
        by simp [Vec4.get_set_of_ne, hp2], hf1, hf2,
        by rw [Vec4.get_set_same], by rw [Vec4.get_set_same]; rfl,
        hf0, hf3, hev, hgo⟩
    | 4, _ =>
      rcases hst with ⟨hp3, ha0, hf0, hf3, hev, hgo⟩
      have hw0 : (sys.shared.fifos.get 0).writable = true := by
        unfold BioFifo.writable; rw [hf0]; rfl
      have hstep := bioProg3_step_pc16_ok (sys.cores.get 3) sys.shared
        { quantum := false, clkCount := clk } (him 3) (hcore 3).1 (hcore 3).2.1 hp3 hw0
      have hEq : (stepSystem sys (.coreStep 3 clk)).1 =
          { sys with
            cores := sys.cores.set 3 { sys.cores.get 3 with pc := 20#32 }
            shared := { sys.shared with
              fifos := sys.shared.fifos.set 0
                { entries := [fiveCoreSpec x], lastRead := x } } } := by
        unfold stepSystem
        simp only [hsysEn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hstep, ha0]
        simp only [BioFifo.push, hf0]; rfl
      rw [hEq]
      refine ⟨fiveCoreBaseInvWith_updateCore 3 _ _ hBase rfl (hcore 3).1 (hcore 3).2.1
        (hcore 3).2.2.1 (hcore 3).2.2.2, rfl, rfl, .core3 ⟨5, by decide⟩, ?_,
        fun j hj hall => hdisVac j _ hj hall⟩
      exact ⟨hseed, by simp [Vec4.get_set_of_ne, hp0], by simp [Vec4.get_set_of_ne, hp1],
        by simp [Vec4.get_set_of_ne, hp2], by simp [Vec4.get_set_of_ne, hf1],
        by simp [Vec4.get_set_of_ne, hf2], by simp [Vec4.get_set_same],
        by simp [Vec4.get_set_same], by simp [Vec4.get_set_of_ne, hf3], hev, hgo⟩
    | 5, _ =>
      rcases hst with ⟨hp3, hf0, hf3, hev, hgo⟩
      have hstep := bioProg3_step_pc20 (sys.cores.get 3) sys.shared
        { quantum := false, clkCount := clk } (him 3) (hcore 3).1 (hcore 3).2.1 hp3
      have hEq : (stepSystem sys (.coreStep 3 clk)).1 =
          { sys with
            cores := sys.cores.set 3 { sys.cores.get 3 with pc := 24#32 }
            shared := { sys.shared with eventBits := 3#24 } } := by
        unfold stepSystem
        simp only [hsysEn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hstep, hev]; rfl
      rw [hEq]
      refine ⟨fiveCoreBaseInvWith_updateCore 3 _ _ hBase rfl (hcore 3).1 (hcore 3).2.1
        (hcore 3).2.2.1 (hcore 3).2.2.2, rfl, rfl, .core3 ⟨6, by decide⟩, ?_,
        fun j hj hall => hdisVac j _ hj hall⟩
      exact ⟨hseed, by simp [Vec4.get_set_of_ne, hp0], by simp [Vec4.get_set_of_ne, hp1],
        by simp [Vec4.get_set_of_ne, hp2], hf1, hf2,
        by simp [Vec4.get_set_same], hf0, hf3, rfl, hgo⟩
    | 6, _ =>
      rcases hst with ⟨hp3, hf0, hf3, hev, hgo⟩
      have hstep := bioProg3_step_pc24 (sys.cores.get 3) sys.shared
        { quantum := false, clkCount := clk } (him 3) (hcore 3).1 (hcore 3).2.1 hp3
      have hmask1 : (sys.cores.get 3).gpioMask &&& 1#32 = 1#32 := by
        rw [(hcore 3).2.2.1]; rfl
      have hEq : (stepSystem sys (.coreStep 3 clk)).1 =
          { sys with
            cores := sys.cores.set 3 { sys.cores.get 3 with pc := 28#32 }
            shared := { sys.shared with gpio := sys.shared.gpio.withOut 1#32 } } := by
        unfold stepSystem
        simp only [hsysEn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hstep, hmask1, hgo]
        rfl
      rw [hEq]
      have hgo' : (sys.shared.gpio.withOut 1#32).out = 1#32 := by
        unfold GpioState.withOut; cases sys.shared.gpio.snapOut <;> rfl
      refine ⟨fiveCoreBaseInvWith_updateCore 3 _ _ hBase rfl (hcore 3).1 (hcore 3).2.1
        (hcore 3).2.2.1 (hcore 3).2.2.2, rfl, rfl, .core3 ⟨7, by decide⟩, ?_,
        fun j hj hall => hdisVac j _ hj hall⟩
      exact ⟨hseed, by simp [Vec4.get_set_of_ne, hp0], by simp [Vec4.get_set_of_ne, hp1],
        by simp [Vec4.get_set_of_ne, hp2], hf1, hf2,
        by simp [Vec4.get_set_same], hf0, hf3, hev, hgo'⟩
    | 7, _ =>
      apply hnoop
      exact stepSystem_coreStep_noop
        (bioProg3_step_pc28 _ _ _ (him 3) (hcore 3).1 (hcore 3).2.1 hst.1)

private theorem fiveCorePhase_coreStep_preserved {en : Vec4 Bool} {x : BitVec 32}
    {seeded : Bool} {ph : FiveCorePhase} {sys : BioSystem}
    (cid : CoreId) (clk : BitVec 30)
    (hBase : FiveCoreBaseInvWith en sys)
    (hPh : FiveCorePhaseInv x seeded ph sys) :
    let sys' := (stepSystem sys (.coreStep cid clk)).1
    FiveCoreBaseInvWith en sys' ∧
    sys'.shared.imems = sys.shared.imems ∧
    sys'.shared.extMem = sys.shared.extMem ∧
    ∃ ph', FiveCorePhaseInv x seeded ph' sys' ∧
      (∀ j : CoreId, en.get j = false → phaseAllowedWhenDisabled j ph →
        phaseAllowedWhenDisabled j ph') := by
  dsimp only
  by_cases hen : en.get cid = true
  · cases ph with
    | core0 _ => exact fiveCorePhase_coreStep_core0 cid clk hen hBase hPh
    | core1 _ => exact fiveCorePhase_coreStep_core1 cid clk hen hBase hPh
    | core2 _ => exact fiveCorePhase_coreStep_core2 cid clk hen hBase hPh
    | core3 _ => exact fiveCorePhase_coreStep_core3 cid clk hen hBase hPh
  · have hsysDis : sys.coreEnabled.get cid = false := by
      rw [hBase.1]; exact Bool.eq_false_iff.mpr hen
    have hEq : (stepSystem sys (.coreStep cid clk)).1 = sys := by
      unfold stepSystem; simp only [hsysDis, Bool.not_false, ↓reduceIte]
    rw [hEq]; exact ⟨hBase, rfl, rfl, ph, hPh, fun _ _ hp => hp⟩

private theorem fiveCorePhase_env_step_preserved {en : Vec4 Bool} {x : BitVec 32}
    {seeded : Bool} {ph : FiveCorePhase} {b : AmbaBusState} {sys : BioSystem} {ev : BioEvent}
    (hBase : FiveCoreBaseInvWith en sys)
    (hPh : FiveCorePhaseInv x seeded ph sys)
    (hEnv : IsEnvBioEvent b ev) :
    let sys' := (stepSystem sys ev).1
    FiveCoreBaseInvWith en sys' ∧
    sys'.shared.imems = sys.shared.imems ∧
    sys'.shared.extMem = sys.shared.extMem ∧
    ∃ ph', FiveCorePhaseInv x seeded ph' sys' ∧
      (∀ j : CoreId, en.get j = false → phaseAllowedWhenDisabled j ph →
        phaseAllowedWhenDisabled j ph') := by
  cases ev with
  | coreStep cid clk =>
    exact fiveCorePhase_coreStep_preserved cid clk hBase hPh
  | quantumTick mask clkCounts =>
    let sh0 : BioSharedState := { sys.shared with gpio := updateGpioSnap sys.shared.gpio mask }
    let s0 : BioSystem := { sys with shared := sh0 }
    let s4 : BioSystem :=
      releaseQuantumCore (releaseQuantumCore (releaseQuantumCore
        (releaseQuantumCore s0 mask clkCounts ⟨0, by decide⟩)
        mask clkCounts ⟨1, by decide⟩)
        mask clkCounts ⟨2, by decide⟩)
        mask clkCounts ⟨3, by decide⟩
    have hstepEq : (stepSystem sys (.quantumTick mask clkCounts)).1 = s4 := rfl
    rw [hstepEq]
    have hnw : ∀ (s : BioSystem) (c : CoreId),
        s.cores = sys.cores → s.shared = sh0 →
        isWaitingQuantum c (s.cores.get c) s.shared = false := fun s c hc hsh => by
      obtain ⟨idx, hidx, hpc⟩ := fiveCorePhase_valid_pcs hPh c
      rw [hc, hsh]
      exact isWaitingQuantum_false_of_bioProg c (sys.cores.get c) sh0 idx hidx
        (hBase.2.1 c) (hBase.2.2 c).1 (hBase.2.2 c).2.1 hpc
    have r0 := releaseQuantumCore_noop_of_not_waiting s0 mask clkCounts ⟨0, by decide⟩
      (hnw s0 ⟨0, by decide⟩ rfl rfl)
    have r1 := releaseQuantumCore_noop_of_not_waiting _ mask clkCounts ⟨1, by decide⟩
      (hnw _ ⟨1, by decide⟩ r0.1 r0.2.2)
    have r2 := releaseQuantumCore_noop_of_not_waiting _ mask clkCounts ⟨2, by decide⟩
      (hnw _ ⟨2, by decide⟩ (r1.1.trans r0.1) (r1.2.2.trans r0.2.2))
    have r3 := releaseQuantumCore_noop_of_not_waiting _ mask clkCounts ⟨3, by decide⟩
      (hnw _ ⟨3, by decide⟩ (r2.1.trans (r1.1.trans r0.1)) (r2.2.2.trans (r1.2.2.trans r0.2.2)))
    have hcEq : s4.cores = sys.cores := r3.1.trans (r2.1.trans (r1.1.trans r0.1))
    have henEq : s4.coreEnabled = sys.coreEnabled :=
      r3.2.1.trans (r2.2.1.trans (r1.2.1.trans r0.2.1))
    have hshEq : s4.shared = sh0 := r3.2.2.trans (r2.2.2.trans (r1.2.2.trans r0.2.2))
    refine ⟨fiveCoreBaseInvWith_of_proj_eq hcEq henEq (by rw [hshEq]) hBase,
      by rw [hshEq], by rw [hshEq], ph,
      fiveCorePhaseInv_of_proj_eq hcEq (by rw [hshEq]) (by rw [hshEq])
        (by rw [hshEq]; exact updateGpioSnap_out sys.shared.gpio mask) hPh,
      fun _ _ hp => hp⟩
  | pinChange rawPins =>
    dsimp only [stepSystem]
    refine ⟨fiveCoreBaseInvWith_of_proj_eq rfl rfl rfl hBase, rfl, rfl, ph,
      fiveCorePhaseInv_of_proj_eq rfl rfl rfl rfl hPh, fun _ _ hp => hp⟩
  | dmaReqSet _ | host _ =>
    exact False.elim hEnv

private theorem bioCoreNextDecoded_word {cid : CoreId} {sys : BioSystem} {idx : Nat}
    (hen : sys.coreEnabled.get cid = true)
    (hnt : (sys.cores.get cid).trapped = false)
    (hnp : (sys.cores.get cid).pendingWb = none)
    (him : bioProgImemLoaded cid (sys.shared.imems.get cid))
    (hidx : idx < (bioProgWords cid).length)
    (hpc : (sys.cores.get cid).pc = BitVec.ofNat 32 (4 * idx)) :
    let w := (bioProgWords cid)[idx]
    bioCoreNextDecoded cid sys = bioDecode (w.extractLsb' 0 16) w := by
  unfold bioCoreNextDecoded
  simp only [hen, hnt, hnp, Bool.not_true, Option.isSome_none, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]
  have hlt1024 : idx < 1024 := by
    rcases fin4_cases cid with rfl | rfl | rfl | rfl
    · exact Nat.lt_trans hidx (by decide)
    · exact Nat.lt_trans hidx (by decide)
    · exact Nat.lt_trans hidx (by decide)
    · exact Nat.lt_trans hidx (by decide)
  have ⟨hfh, hfw⟩ := fetch_local_word cid sys.shared idx _ hlt1024 (him idx hidx)
  rw [hpc, hfh, hfw]

private def bioProgWordDeviceOk (c : CoreId) (i : Fin 8) : Bool :=
  if hi : i.val < (bioProgWords c).length then
    let w := (bioProgWords c)[i.val]'hi
    match bioDecode (w.extractLsb' 0 16) w with
    | some d =>
      (List.finRange 4).all (fun f => !(bioFifoRdMask d).getLsbD f.val || c.val == f.val) &&
      (List.finRange 4).all (fun f =>
        !(match d.rd with | some r => regToFifo? r == some f | none => false) ||
          (c.val + 1) % 4 == f.val) &&
      (!(d.rd == some .x28) || (c == 0 && i.val == 0) || (c == 3 && i.val == 5)) &&
      !(d.rd == some .x29) &&
      (!(match d.rd with
        | some .x21 | some .x22 | some .x23 | some .x24 | some .x25 => true
        | _ => false) || c == 3)
    | none => false
  else true

private theorem bioProgWords_static_devices :
    ∀ (c : CoreId) (i : Fin 8), bioProgWordDeviceOk c i = true := by
  decide

public section

/-- **Initial Invariant (`fiveCoreBioInv_init`):**
Holds for `seeded = false` immediately after `AmbaBusStep.finishRestart` (`restartActive = 0xF`)
on any 4-IMEM-loaded, all-enabled BIO system with clean `eventBits = 0` and `gpio.out = 0`. -/
theorem fiveCoreBioInv_init (x : BitVec 32) (bio : BioSystem)
    (him : AllBioProgsLoaded bio.shared.imems)
    (hen : bio.coreEnabled = Vec4.replicate true)
    (hev : bio.shared.eventBits = 0#24)
    (hgo : bio.shared.gpio.out = 0#32) :
    FiveCoreBioInv x false
      (applyHostAction bio (.setCoreCtrl (packCoreEn bio.coreEnabled) 0xF#4)) := by
  have hpack : packCoreEn bio.coreEnabled = 0xF#4 := by rw [hen]; rfl
  rw [hpack]
  refine ⟨⟨rfl, him, fun cid => ?_⟩, .core0 ⟨0, by decide⟩, ?_⟩
  · rcases cid with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ => exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hgo, rfl, hev, rfl⟩

/-- **Arbitrary-Interleaving Preservation (`fiveCoreBioInv_env_preserved`):**
Preserved by EVERY `IsEnvBioEvent` step (`coreStep`, `quantumTick`, `pinChange`) for both
`seeded = false` and `seeded = true`, arbitrary core order, and arbitrary `clkCount`s, while
preserving `imems`, `extMem`, and `coreEnabled` verbatim! -/
theorem fiveCoreBioInv_env_preserved {x : BitVec 32} {seeded : Bool}
    {b : AmbaBusState} {sys : BioSystem} {ev : BioEvent}
    (hInv : FiveCoreBioInv x seeded sys) (hEnv : IsEnvBioEvent b ev) :
    let sys' := (stepSystem sys ev).1
    FiveCoreBioInv x seeded sys' ∧
    sys'.shared.imems = sys.shared.imems ∧
    sys'.shared.extMem = sys.shared.extMem ∧
    sys'.coreEnabled = sys.coreEnabled := by
  rcases hInv with ⟨hBase, ph, hPh⟩
  obtain ⟨hBase', him', hext', ph', hPh', _⟩ :=
    fiveCorePhase_env_step_preserved hBase hPh hEnv
  exact ⟨⟨hBase', ph', hPh'⟩, him', hext', hBase'.1.trans hBase.1.symm⟩

/-- Multi-step trace preservation corollary of `fiveCoreBioInv_env_preserved`. -/
theorem fiveCoreBioInv_env_trace_preserved {x : BitVec 32} {seeded : Bool}
    {b : AmbaBusState} {sys : BioSystem} (evts : List BioEvent)
    (hInv : FiveCoreBioInv x seeded sys)
    (hEnv : ∀ ev ∈ evts, IsEnvBioEvent b ev) :
    let sys' := runTrace sys evts
    FiveCoreBioInv x seeded sys' ∧
    sys'.shared.imems = sys.shared.imems ∧
    sys'.shared.extMem = sys.shared.extMem ∧
    sys'.coreEnabled = sys.coreEnabled := by
  induction evts generalizing sys with
  | nil => exact ⟨hInv, rfl, rfl, rfl⟩
  | cons ev rest ih =>
    have ⟨hInv1, him1, hext1, hen1⟩ :=
      fiveCoreBioInv_env_preserved hInv (hEnv ev (List.mem_cons_self ..))
    have ⟨hInv2, him2, hext2, hen2⟩ :=
      ih hInv1 (fun e he => hEnv e (List.mem_cons_of_mem ev he))
    exact ⟨hInv2, him2.trans him1, hext2.trans hext1, hen2.trans hen1⟩

/-- **Pre-Seed Non-Interference (`fiveCoreBioInv_pre_seed_no_done`):**
Before the host pushes seed `x` (`seeded = false`), `event[0]` (DONE) is strictly `false`,
`gpio.out[0]` is strictly `false`, and FIFO 0 is empty (`entries = []`, `entries.length = 0`,
`level = 0#4`, `readable = false`). -/
theorem fiveCoreBioInv_pre_seed_no_done {x : BitVec 32} {sys : BioSystem}
    (hInv : FiveCoreBioInv x false sys) :
    sys.shared.eventBits.getLsbD 0 = false ∧
    sys.shared.gpio.out.getLsbD 0 = false ∧
    (sys.shared.fifos.get 0).entries = [] ∧
    (sys.shared.fifos.get 0).entries.length = 0 ∧
    (sys.shared.fifos.get 0).level = 0#4 ∧
    (sys.shared.fifos.get 0).readable = false := by
  rcases hInv with ⟨_, ph, hPh⟩
  cases ph with
  | core0 s =>
    rcases s with ⟨sv, hsv⟩
    rcases hPh with ⟨_, _, _, _, _, _, hgo, hst⟩
    match sv, hsv with
    | 0, _ =>
      rcases hst with ⟨_, hev, hf0⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hf0
      refine ⟨by rw [hev]; rfl, by rw [hgo]; rfl, hf0, by rw [hf0]; rfl,
        by unfold BioFifo.level; rw [hf0]; rfl, by unfold BioFifo.readable; rw [hf0]; rfl⟩
    | 1, _ =>
      rcases hst with ⟨_, hev, hf0⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hf0
      refine ⟨by rw [hev]; rfl, by rw [hgo]; rfl, hf0, by rw [hf0]; rfl,
        by unfold BioFifo.level; rw [hf0]; rfl, by unfold BioFifo.readable; rw [hf0]; rfl⟩
    | 2, _ | 3, _ | 4, _ | 5, _ => cases hst.1
  | core1 _ | core2 _ | core3 _ => cases hPh.1

/-- **Host Seed Push Transition (`fiveCoreBioInv_push_seed`):**
Pushing seed `x` into FIFO 0 transitions cleanly from `FiveCoreBioInv x false sys` to
`FiveCoreBioInv x true (applyHostAction sys (.pushFifo 0 x))`. -/
theorem fiveCoreBioInv_push_seed {x : BitVec 32} {sys : BioSystem}
    (hInv : FiveCoreBioInv x false sys) :
    FiveCoreBioInv x true (applyHostAction sys (.pushFifo 0 x)) := by
  rcases hInv with ⟨hBase, ph, hPh⟩
  cases ph with
  | core0 s =>
    rcases s with ⟨sv, hsv⟩
    rcases hPh with ⟨hp1, hp2, hp3, hf1, hf2, hf3, hgo, hst⟩
    have hBase' : FiveCoreBaseInvWith (Vec4.replicate true)
        (applyHostAction sys (.pushFifo 0 x)) := hBase
    match sv, hsv with
    | 0, _ =>
      rcases hst with ⟨hp0, hev, hf0⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hf0
      have hw0 : (sys.shared.fifos.get 0).writable = true := by
        unfold BioFifo.writable; rw [hf0]; decide
      refine ⟨hBase', .core0 ⟨0, by decide⟩, ?_⟩
      dsimp only [FiveCorePhaseInv, StageCore0]
      refine ⟨hp1, hp2, hp3,
        by simp [applyHostAction, Vec4.get_set_of_ne, hf1],
        by simp [applyHostAction, Vec4.get_set_of_ne, hf2],
        by simp [applyHostAction, Vec4.get_set_of_ne, hf3],
        hgo, hp0, hev, ?_⟩
      simp only [applyHostAction, Vec4.get_set_same, BioFifo.push, hw0, ↓reduceIte, hf0]; rfl
    | 1, _ =>
      rcases hst with ⟨hp0, hev, hf0⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hf0
      have hw0 : (sys.shared.fifos.get 0).writable = true := by
        unfold BioFifo.writable; rw [hf0]; decide
      refine ⟨hBase', .core0 ⟨1, by decide⟩, ?_⟩
      dsimp only [FiveCorePhaseInv, StageCore0]
      refine ⟨hp1, hp2, hp3,
        by simp [applyHostAction, Vec4.get_set_of_ne, hf1],
        by simp [applyHostAction, Vec4.get_set_of_ne, hf2],
        by simp [applyHostAction, Vec4.get_set_of_ne, hf3],
        hgo, hp0, hev, ?_⟩
      simp only [applyHostAction, Vec4.get_set_same, BioFifo.push, hw0, ↓reduceIte, hf0]; rfl
    | 2, _ | 3, _ | 4, _ | 5, _ => cases hst.1
  | core1 _ | core2 _ | core3 _ => cases hPh.1

/-- **DONE Implies Exact 5-Core Result (`fiveCoreBioInv_done_implies_result`):**
Under `FiveCoreBioInv x true sys`, whenever Core 3 has asserted `event[0] = 1` (DONE):
- `FIFO 0` holds the exact single word `[fiveCoreSpec x]` (with `lastRead = x`, `readable = true`,
  `level = 1#4`, and `hostPeekFifo sys 0 = fiveCoreSpec x`),
- `event[1] = true` (READY was asserted),
- All 4 IMEMs still hold `bioProg0..3Words`, and all 4 cores have `trapped = false` and
  `pendingWb = none` (with Cores 0–2 parked and Core 3 at `24#32` or `28#32`). -/
theorem fiveCoreBioInv_done_implies_result {x : BitVec 32} {sys : BioSystem}
    (hInv : FiveCoreBioInv x true sys)
    (hDone : sys.shared.eventBits.getLsbD 0 = true) :
    sys.shared.fifos.get 0 = { entries := [fiveCoreSpec x], lastRead := x } ∧
    (sys.shared.fifos.get 0).entries = [fiveCoreSpec x] ∧
    (sys.shared.fifos.get 0).readable = true ∧
    (sys.shared.fifos.get 0).level = 1#4 ∧
    hostPeekFifo sys 0 = fiveCoreSpec x ∧
    sys.shared.eventBits.getLsbD 1 = true ∧
    AllBioProgsLoaded sys.shared.imems ∧
    (∀ c : CoreId, (sys.cores.get c).trapped = false ∧ (sys.cores.get c).pendingWb = none) := by
  rcases hInv with ⟨hBase, ph, hPh⟩
  have htr : ∀ c : CoreId, (sys.cores.get c).trapped = false ∧ (sys.cores.get c).pendingWb = none :=
    fun c => ⟨(hBase.2.2 c).1, (hBase.2.2 c).2.1⟩
  cases ph with
  | core0 s =>
    rcases s with ⟨sv, hsv⟩
    rcases hPh with ⟨_, _, _, _, _, _, _, hst⟩
    match sv, hsv with
    | 0, _ => rw [hst.2.1] at hDone; cases hDone
    | 1, _ => rw [hst.2.1] at hDone; cases hDone
    | 2, _ => rw [hst.2.2.2.1] at hDone; cases hDone
    | 3, _ => rw [hst.2.2.2.2.1] at hDone; cases hDone
    | 4, _ => rw [hst.2.2.2.1] at hDone; cases hDone
    | 5, _ => rw [hst.2.2.2.1] at hDone; cases hDone
  | core1 _ => rw [hPh.2.2.2.2.2.2.2.1] at hDone; cases hDone
  | core2 _ => rw [hPh.2.2.2.2.2.2.2.1] at hDone; cases hDone
  | core3 s =>
    rcases s with ⟨sv, hsv⟩
    rcases hPh.2 with ⟨_, _, _, _, _, hst⟩
    match sv, hsv with
    | 0, _ => rw [hst.2.2.2.1] at hDone; cases hDone
    | 1, _ => rw [hst.2.2.2.2.1] at hDone; cases hDone
    | 2, _ => rw [hst.2.2.2.2.2.1] at hDone; cases hDone
    | 3, _ => rw [hst.2.2.2.2.2.1] at hDone; cases hDone
    | 4, _ => rw [hst.2.2.2.2.1] at hDone; cases hDone
    | 5, _ => rw [hst.2.2.2.1] at hDone; cases hDone
    | 6, _ | 7, _ =>
      rcases hst with ⟨_, hf0, _, hev, _⟩
      refine ⟨hf0, by rw [hf0], by unfold BioFifo.readable; rw [hf0]; rfl,
        by unfold BioFifo.level; rw [hf0]; rfl,
        by unfold hostPeekFifo BioFifo.peek; rw [hf0],
        by rw [hev]; rfl, hBase.2.1, htr⟩

/-- **Multi-Core Contention & Race Freedom (`fiveCoreBioInv_race_free`, `A6` / `BioMachine` §4):**
At every reachable state in `FiveCoreBioInv`:
1. No two distinct cores read the same FIFO (`x16..x19`, E9.5).
2. No two distinct cores write the same FIFO (`x16..x19`, E9.1).
3. No two distinct cores simultaneously write `x28` (`event_set`, E10 `priority_demux`);
   in particular Core 0 and Core 3 never simultaneously write `x28`.
4. No core ever writes `x29` (`event_clr`, E10 `scc_ff` tie freedom).
5. No two distinct cores simultaneously write GPIO (`x21..x25`). -/
theorem fiveCoreBioInv_race_free {x : BitVec 32} {seeded : Bool} {sys : BioSystem}
    (hInv : FiveCoreBioInv x seeded sys) :
    (∀ c1 c2 : CoreId, c1 ≠ c2 → ∀ fid : FifoId,
      ¬(coreReadsFifo c1 fid sys = true ∧ coreReadsFifo c2 fid sys = true)) ∧
    (∀ c1 c2 : CoreId, c1 ≠ c2 → ∀ fid : FifoId,
      ¬(coreWritesFifo c1 fid sys = true ∧ coreWritesFifo c2 fid sys = true)) ∧
    (∀ c1 c2 : CoreId, c1 ≠ c2 →
      ¬(coreWritesEventSet c1 sys = true ∧ coreWritesEventSet c2 sys = true)) ∧
    ¬(coreWritesEventSet 0 sys = true ∧ coreWritesEventSet 3 sys = true) ∧
    (∀ c : CoreId, coreWritesEventClr c sys = false) ∧
    (∀ c1 c2 : CoreId, c1 ≠ c2 →
      ¬(coreWritesGpio c1 sys = true ∧ coreWritesGpio c2 sys = true)) := by
  rcases hInv with ⟨hBase, ph, hPh⟩
  have henAll : ∀ c : CoreId, sys.coreEnabled.get c = true := fun c => by
    rw [hBase.1]; rcases fin4_cases c with rfl | rfl | rfl | rfl <;> rfl
  have hLenLe8 : ∀ c : CoreId, (bioProgWords c).length ≤ 8 := by decide
  have hStat : ∀ c : CoreId, ∃ (idx : Fin 8) (d : DecodedBioInstr),
      (sys.cores.get c).pc = BitVec.ofNat 32 (4 * idx.val) ∧
      bioCoreNextDecoded c sys = some d ∧
      (∀ f : FifoId, (bioFifoRdMask d).getLsbD f.val = true → c.val = f.val) ∧
      (∀ f : FifoId,
        (match d.rd with | some r => regToFifo? r == some f | none => false) = true →
        (c.val + 1) % 4 = f.val) ∧
      ((d.rd == some .x28) = true → (c = 0 ∧ idx.val = 0) ∨ (c = 3 ∧ idx.val = 5)) ∧
      (d.rd == some .x29) = false ∧
      ((match d.rd with
        | some .x21 | some .x22 | some .x23 | some .x24 | some .x25 => true
        | _ => false) = true → c = 3) := by
    intro c
    obtain ⟨idx, hidx, hpc⟩ := fiveCorePhase_valid_pcs hPh c
    have hlt8 : idx < 8 := Nat.lt_of_lt_of_le hidx (hLenLe8 c)
    have hdec := bioCoreNextDecoded_word (henAll c) (hBase.2.2 c).1 (hBase.2.2 c).2.1
      (hBase.2.1 c) hidx hpc
    have hdev := bioProgWords_static_devices c ⟨idx, hlt8⟩
    unfold bioProgWordDeviceOk at hdev
    simp only [hidx, ↓reduceDIte] at hdev
    dsimp only at hdec hdev
    cases hd : bioDecode (((bioProgWords c)[idx]).extractLsb' 0 16) (bioProgWords c)[idx] with
    | none => rw [hd] at hdev; cases hdev
    | some d =>
      rw [hd] at hdec hdev
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        beq_iff_eq] at hdev
      rcases hdev with ⟨⟨⟨⟨hrd, hwr⟩, hev⟩, hclr⟩, hgp⟩
      refine ⟨⟨idx, hlt8⟩, d, hpc, hdec, ?_, ?_, ?_, hclr, ?_⟩
      · intro f hf
        rcases hrd f (List.mem_finRange f) with hno | heq
        · rw [hf] at hno; cases hno
        · exact heq
      · intro f hf
        rcases hwr f (List.mem_finRange f) with hno | heq
        · rw [hf] at hno; cases hno
        · exact heq
      · intro hf
        rcases hev with (hno | h0) | h3
        · rw [hf] at hno; cases hno
        · exact Or.inl h0
        · exact Or.inr h3
      · intro hf
        rcases hgp with hno | h3
        · rw [hf] at hno; cases hno
        · exact h3
  have hRdId : ∀ c fid, coreReadsFifo c fid sys = true → c.val = fid.val := by
    intro c fid h
    obtain ⟨_, d, _, hdec, hrd, _, _, _, _⟩ := hStat c
    unfold coreReadsFifo at h; rw [hdec] at h; exact hrd fid h
  have hWrId : ∀ c fid, coreWritesFifo c fid sys = true → (c.val + 1) % 4 = fid.val := by
    intro c fid h
    obtain ⟨_, d, _, hdec, _, hwr, _, _, _⟩ := hStat c
    unfold coreWritesFifo at h; rw [hdec] at h; exact hwr fid h
  have hEvSet : ∀ c, coreWritesEventSet c sys = true →
      (c = 0 ∧ (sys.cores.get 0).pc = 0#32) ∨ (c = 3 ∧ (sys.cores.get 3).pc = 20#32) := by
    intro c h
    obtain ⟨idx, d, hpc, hdec, _, _, hev, _, _⟩ := hStat c
    unfold coreWritesEventSet at h; rw [hdec] at h
    rcases hev h with ⟨rfl, hi0⟩ | ⟨rfl, hi5⟩
    · exact Or.inl ⟨rfl, by rw [hpc, hi0]⟩
    · exact Or.inr ⟨rfl, by rw [hpc, hi5]⟩
  have hNoBothEv : ¬((sys.cores.get 0).pc = 0#32 ∧ (sys.cores.get 3).pc = 20#32) := by
    intro ⟨hp0, hp3⟩
    cases ph with
    | core0 _ => rw [hPh.2.2.1] at hp3; cases hp3
    | core1 _ => rw [hPh.2.1] at hp0; cases hp0
    | core2 _ => rw [hPh.2.1] at hp0; cases hp0
    | core3 _ => rw [hPh.2.1] at hp0; cases hp0
  have hEvClr : ∀ c, coreWritesEventClr c sys = false := by
    intro c
    obtain ⟨_, d, _, hdec, _, _, _, hclr, _⟩ := hStat c
    unfold coreWritesEventClr; rw [hdec]; exact hclr
  have hGpio : ∀ c, coreWritesGpio c sys = true → c = 3 := by
    intro c h
    obtain ⟨_, d, _, hdec, _, _, _, _, hgp⟩ := hStat c
    unfold coreWritesGpio at h; rw [hdec] at h; exact hgp h
  have hEvPair : ∀ c1 c2 : CoreId, c1 ≠ c2 →
      ¬(coreWritesEventSet c1 sys = true ∧ coreWritesEventSet c2 sys = true) := by
    intro c1 c2 hne ⟨h1, h2⟩
    rcases hEvSet c1 h1 with ⟨rfl, hp0⟩ | ⟨rfl, hp3⟩ <;>
      rcases hEvSet c2 h2 with ⟨rfl, hp0'⟩ | ⟨rfl, hp3'⟩
    · exact hne rfl
    · exact hNoBothEv ⟨hp0, hp3'⟩
    · exact hNoBothEv ⟨hp0', hp3⟩
    · exact hne rfl
  refine ⟨fun c1 c2 hne fid ⟨h1, h2⟩ =>
      hne (Fin.ext ((hRdId c1 fid h1).trans (hRdId c2 fid h2).symm)),
    fun c1 c2 hne fid ⟨h1, h2⟩ => ?_,
    hEvPair, hEvPair 0 3 (by decide), hEvClr,
    fun c1 c2 hne ⟨h1, h2⟩ => hne ((hGpio c1 h1).trans (hGpio c2 h2).symm)⟩
  have hmod := (hWrId c1 fid h1).trans (hWrId c2 fid h2).symm
  exact hne (Fin.ext (by have := c1.isLt; have := c2.isLt; omega))

/-! ## 2. Constructive Multi-Core Reachability & 4-Core Necessity -/

/-- Concrete 1-step `BioEvent` schedule reaching Core 0 READY (`event[1] = 1`). -/
@[expose] def fiveCoreReadyEvs : List BioEvent := [.coreStep 0]

/-- Concrete 20-step `BioEvent` schedule driving all 4 BIO cores from READY + seed to DONE:
5 steps Core 0, 3 steps Core 1, 5 steps Core 2, 7 steps Core 3. -/
@[expose] def fiveCoreDoneEvs : List BioEvent :=
  List.replicate 5 (.coreStep 0) ++ List.replicate 3 (.coreStep 1) ++
  List.replicate 5 (.coreStep 2) ++ List.replicate 7 (.coreStep 3)

/-- Every event in `fiveCoreReadyEvs` and `fiveCoreDoneEvs` is a legal `IsEnvBioEvent`
whenever `b.restartActive = 0#4`. -/
theorem fiveCoreEvs_isEnv (b : AmbaBusState) (hrst : b.restartActive = 0#4) :
    (∀ ev ∈ fiveCoreReadyEvs, IsEnvBioEvent b ev) ∧
    (∀ ev ∈ fiveCoreDoneEvs, IsEnvBioEvent b ev) := by
  have hstep : ∀ c : CoreId, IsEnvBioEvent b (.coreStep c 0#30) := fun c => by
    unfold IsEnvBioEvent; rw [hrst]; simp
  refine ⟨fun ev hev => ?_, fun ev hev => ?_⟩
  · simp only [fiveCoreReadyEvs, List.mem_cons, List.not_mem_nil, or_false] at hev
    subst hev; exact hstep 0
  · unfold fiveCoreDoneEvs at hev
    simp only [List.mem_append, List.mem_replicate] at hev
    rcases hev with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩)
    · exact hstep 0
    · exact hstep 1
    · exact hstep 2
    · exact hstep 3

/-- **Constructive Multi-Core Reachability (`fiveCore_bioSystem_reaches_ready_and_done`):**
Starting from ANY 4-IMEM-loaded post-restart `BioSystem` `sys0` (all 4 cores enabled & reset,
empty FIFOs, `eventBits = 0`, `gpio.out = 0`), for ANY symbolic seed `x : BitVec 32`:
1. `fiveCoreReadyEvs` reaches `sysReady` with `event[1] = 1`, `event[0] = 0`, FIFO 0 empty.
2. After `sysSeeded := applyHostAction sysReady (.pushFifo 0 x)`, `fiveCoreDoneEvs` reaches
   `sysDone` with `event[0] = 1`, `event[1] = 1`, `FIFO 0 = [fiveCoreSpec x]` (`lastRead = x`,
   `hostPeekFifo sysDone 0 = fiveCoreSpec x`), `gpio.out[0] = 1`, all 4 cores parked with
   `trapped = false`, and `imems`/`extMem` strictly preserved! -/
theorem fiveCore_bioSystem_reaches_ready_and_done (x : BitVec 32) (bio : BioSystem)
    (him : AllBioProgsLoaded bio.shared.imems)
    (hen : bio.coreEnabled = Vec4.replicate true)
    (hev : bio.shared.eventBits = 0#24)
    (hgo : bio.shared.gpio.out = 0#32) :
    let sys0 := applyHostAction bio (.setCoreCtrl (packCoreEn bio.coreEnabled) 0xF#4)
    let sysReady := runTrace sys0 fiveCoreReadyEvs
    let sysSeeded := applyHostAction sysReady (.pushFifo 0 x)
    let sysDone := runTrace sysSeeded fiveCoreDoneEvs
    BioSystemSteps fiveCoreReadyEvs sys0 sysReady ∧
    BioSystemSteps fiveCoreDoneEvs sysSeeded sysDone ∧
    sysReady.shared.eventBits.getLsbD 1 = true ∧
    sysReady.shared.eventBits.getLsbD 0 = false ∧
    (sysReady.shared.fifos.get 0).entries = [] ∧
    sysDone.shared.eventBits.getLsbD 0 = true ∧
    sysDone.shared.eventBits.getLsbD 1 = true ∧
    sysDone.shared.fifos.get 0 = { entries := [fiveCoreSpec x], lastRead := x } ∧
    (sysDone.shared.fifos.get 0).entries = [fiveCoreSpec x] ∧
    hostPeekFifo sysDone 0 = fiveCoreSpec x ∧
    sysDone.shared.gpio.out.getLsbD 0 = true ∧
    (sysDone.cores.get 0).pc = 24#32 ∧ (sysDone.cores.get 1).pc = 12#32 ∧
    (sysDone.cores.get 2).pc = 20#32 ∧ (sysDone.cores.get 3).pc = 28#32 ∧
    (∀ c : CoreId, (sysDone.cores.get c).trapped = false ∧
      (sysDone.cores.get c).pendingWb = none) ∧
    sysDone.shared.imems = bio.shared.imems ∧
    sysDone.shared.extMem = bio.shared.extMem := by
  dsimp only
  let sys0 := applyHostAction bio (.setCoreCtrl (packCoreEn bio.coreEnabled) 0xF#4)
  have hpack : packCoreEn bio.coreEnabled = 0xF#4 := by rw [hen]; rfl
  have hBase0 : FiveCoreBaseInvWith (Vec4.replicate true) sys0 :=
    (fiveCoreBioInv_init x bio him hen hev hgo).1
  have him0 : sys0.shared.imems = bio.shared.imems := by simp [sys0, hpack, applyHostAction]
  have hext0 : sys0.shared.extMem = bio.shared.extMem := by simp [sys0, hpack, applyHostAction]
  have hcore0 : ∀ c : CoreId,
      (sys0.cores.get c).pc = 0#32 ∧ (sys0.cores.get c).trapped = false ∧
      (sys0.cores.get c).pendingWb = none ∧ (sys0.cores.get c).gpioMask = bioGpioMaskReset ∧
      (sys0.cores.get c).eventMask = 0#32 := fun c => by
    have hb := hBase0.2.2 c
    refine ⟨?_, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2⟩
    rcases c with ⟨n, hn⟩; simp only [sys0, hpack, applyHostAction]
    match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  have hfEmpty0 : ∀ f : FifoId, (sys0.shared.fifos.get f).entries = [] := fun f => by
    rcases f with ⟨n, hn⟩; simp only [sys0, hpack, applyHostAction]
    match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  have hev0 : sys0.shared.eventBits = 0#24 := by simp [sys0, hpack, applyHostAction, hev]
  have hgo0 : sys0.shared.gpio.out = 0#32 := by simp [sys0, hpack, applyHostAction, hgo]
  have henAll : ∀ (s : BioSystem) (c : CoreId), s.coreEnabled = Vec4.replicate true →
      s.coreEnabled.get c = true := fun s c h => by
    rw [h]; rcases c with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  -- Helper: lift `bioCoreRunEnvs` of a single core directly into `runTrace` of `List.replicate`.
  have hRepLift : ∀ (cid : CoreId) (k : Nat) (s : BioSystem) (c' : BioCoreState)
      (sh' : BioSharedState),
      s.coreEnabled.get cid = true →
      bioCoreRunEnvs cid (s.cores.get cid) s.shared (List.replicate k {}) = (c', sh') →
      runTrace s (List.replicate k (.coreStep cid)) =
        { s with cores := s.cores.set cid c', shared := sh' } := by
    intro cid k
    induction k with
    | zero =>
      intro s c' sh' _ hrun
      simp only [List.replicate_zero, bioCoreRunEnvs, Prod.mk.injEq] at hrun
      rcases hrun with ⟨rfl, rfl⟩
      simp only [List.replicate_zero, runTrace, List.foldl_nil, vec4_set_get_self]
    | succ m ih =>
      intro s c' sh' henC hrun
      simp only [List.replicate_succ, runTrace, List.foldl_cons]
      have h1 : (stepSystem s (.coreStep cid)).1 =
          let res := stepCore cid (s.cores.get cid) s.shared {}
          { s with cores := s.cores.set cid res.1, shared := res.2.1 } := by
        unfold stepSystem; simp only [henC, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [h1]
      simp only [List.replicate_succ, bioCoreRunEnvs] at hrun
      rcases hsc : stepCore cid (s.cores.get cid) s.shared {} with ⟨c1, sh1, st1⟩
      rw [hsc] at hrun; dsimp only at hrun ⊢
      have hrec := ih { s with cores := s.cores.set cid c1, shared := sh1 } c' sh' henC
        (by simp only [Vec4.get_set_same]; exact hrun)
      simpa only [runTrace, vec4_set_set_same] using hrec
  -- Step A: READY (`[.coreStep 0]`)
  let sysReady := runTrace sys0 fiveCoreReadyEvs
  have hReadyEq : sysReady =
      { sys0 with
        cores := sys0.cores.set 0 { sys0.cores.get 0 with pc := 4#32 }
        shared := { sys0.shared with eventBits := 2#24 } } := by
    change (stepSystem sys0 (.coreStep 0)).1 = _
    unfold stepSystem
    simp only [henAll sys0 0 hBase0.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [(bioProg0_ready_step _ _ {} (hBase0.2.1 0) (hcore0 0).2.1 (hcore0 0).2.2.1 (hcore0 0).1).1,
        hev0]
    rfl
  -- Step B: Host pushes seed `x`
  let sysSeeded := applyHostAction sysReady (.pushFifo 0 x)
  have hw0 : (sys0.shared.fifos.get 0).writable = true := by
    unfold BioFifo.writable; rw [hfEmpty0 0]; decide
  have hSeedF0 : (sysSeeded.shared.fifos.get 0).entries = [x] := by
    simp only [sysSeeded, hReadyEq, applyHostAction, Vec4.get_set_same, BioFifo.push, hw0,
      ↓reduceIte, hfEmpty0 0]; rfl
  -- Step C: Core 0 computes `y0 = bioCore0Spec x` in 5 steps
  let y0 := bioCore0Spec x
  let y1 := bioCore1Spec y0
  let y2 := bioCore2Spec y1
  let y3 := fiveCoreSpec x
  have hc0Comp := bioProg0_compute_steps x {} {} {} {} {}
    (sysSeeded.cores.get 0) sysSeeded.shared
    (by simp only [sysSeeded, hReadyEq, applyHostAction]; exact hBase0.2.1 0)
    (by simp only [sysSeeded, hReadyEq, applyHostAction, Vec4.get_set_same]; exact (hcore0 0).2.1)
    (by simp only [sysSeeded, hReadyEq, applyHostAction, Vec4.get_set_same]; exact (hcore0 0).2.2.1)
    (by simp only [sysSeeded, hReadyEq, applyHostAction, Vec4.get_set_same])
    hSeedF0
    (by unfold BioFifo.writable; simp only [sysSeeded, hReadyEq, applyHostAction,
          Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 1), hfEmpty0 1]; decide)
  let sA := runTrace sysSeeded (List.replicate 5 (.coreStep 0))
  have hsA : sA =
      { sysSeeded with
        cores := sysSeeded.cores.set 0
          { sysSeeded.cores.get 0 with
              pc := 24#32
              regs := (((sysSeeded.cores.get 0).regs.set .a0 x).set .a1 3#32).set .a0 y0 }
        shared := { sysSeeded.shared with
          fifos := (sysSeeded.shared.fifos.set 0 { entries := [], lastRead := x }).set 1
            ((sysSeeded.shared.fifos.get 1).push y0) } } :=
    hRepLift 0 5 sysSeeded _ _
      (henAll sysSeeded 0 (by simp only [sysSeeded, hReadyEq, applyHostAction]; exact hBase0.1))
      hc0Comp.2.1
  -- Step D: Core 1 computes `y1` in 3 steps
  have hf1A : (sA.shared.fifos.get 1).entries = [y0] := by
    rw [hsA]; dsimp only
    rw [Vec4.get_set_same]
    have hf1e : (sysSeeded.shared.fifos.get 1).entries = [] := by
      simp only [sysSeeded, hReadyEq, applyHostAction,
        Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 1), hfEmpty0 1]
    have hw1 : (sysSeeded.shared.fifos.get 1).writable = true := by
      unfold BioFifo.writable; rw [hf1e]; decide
    simp only [BioFifo.push, hw1, ↓reduceIte, hf1e]; rfl
  have hc1Comp := bioProg1_compute_steps y0 {} {} {} (sA.cores.get 1) sA.shared
    (by rw [hsA]; simp only [sysSeeded, hReadyEq, applyHostAction]; exact hBase0.2.1 1)
    (by rw [hsA]; simp only [Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 1),
          sysSeeded, hReadyEq, applyHostAction]; exact (hcore0 1).2.1)
    (by rw [hsA]; simp only [Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 1),
          sysSeeded, hReadyEq, applyHostAction]; exact (hcore0 1).2.2.1)
    (by rw [hsA]; simp only [Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 1),
          sysSeeded, hReadyEq, applyHostAction]; exact (hcore0 1).1)
    hf1A
    (by unfold BioFifo.writable; rw [hsA]
        simp only [Vec4.get_set_of_ne _ (by decide : (1 : FifoId) ≠ 2),
          Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 2),
          sysSeeded, hReadyEq, applyHostAction, hfEmpty0 2]; decide)
  let sB := runTrace sA (List.replicate 3 (.coreStep 1))
  have hsB : sB =
      { sA with
        cores := sA.cores.set 1
          { sA.cores.get 1 with
              pc := 12#32, regs := ((sA.cores.get 1).regs.set .a0 y0).set .a0 y1 }
        shared := { sA.shared with
          fifos := (sA.shared.fifos.set 1 { entries := [], lastRead := y0 }).set 2
            ((sA.shared.fifos.get 2).push y1) } } :=
    hRepLift 1 3 sA _ _
      (henAll sA 1 (by rw [hsA]; simp only [sysSeeded, hReadyEq, applyHostAction]; exact hBase0.1))
      hc1Comp.2.1
  -- Step E: Core 2 computes `y2` in 5 steps
  have hf2B : (sB.shared.fifos.get 2).entries = [y1] := by
    rw [hsB]; dsimp only; rw [Vec4.get_set_same]
    have hf2e : (sA.shared.fifos.get 2).entries = [] := by
      rw [hsA]; simp only [Vec4.get_set_of_ne _ (by decide : (1 : FifoId) ≠ 2),
        Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 2),
        sysSeeded, hReadyEq, applyHostAction, hfEmpty0 2]
    have hw2 : (sA.shared.fifos.get 2).writable = true := by
      unfold BioFifo.writable; rw [hf2e]; decide
    simp only [BioFifo.push, hw2, ↓reduceIte, hf2e]; rfl
  have hc2Comp := bioProg2_compute_steps y1 {} {} {} {} {} (sB.cores.get 2) sB.shared
    (by rw [hsB, hsA]; simp only [sysSeeded, hReadyEq, applyHostAction]; exact hBase0.2.1 2)
    (by rw [hsB, hsA]; simp only [Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 2),
          Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 2),
          sysSeeded, hReadyEq, applyHostAction]; exact (hcore0 2).2.1)
    (by rw [hsB, hsA]; simp only [Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 2),
          Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 2),
          sysSeeded, hReadyEq, applyHostAction]; exact (hcore0 2).2.2.1)
    (by rw [hsB, hsA]; simp only [Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 2),
          Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 2),
          sysSeeded, hReadyEq, applyHostAction]; exact (hcore0 2).1)
    hf2B
    (by unfold BioFifo.writable; rw [hsB, hsA]
        simp only [Vec4.get_set_of_ne _ (by decide : (2 : FifoId) ≠ 3),
          Vec4.get_set_of_ne _ (by decide : (1 : FifoId) ≠ 3),
          Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 3),
          sysSeeded, hReadyEq, applyHostAction, hfEmpty0 3]; decide)
  let sC := runTrace sB (List.replicate 5 (.coreStep 2))
  have hsC : sC =
      { sB with
        cores := sB.cores.set 2
          { sB.cores.get 2 with
              pc := 20#32
              regs := (((sB.cores.get 2).regs.set .a0 y1).set .a1 5#32).set .a0 y2 }
        shared := { sB.shared with
          fifos := (sB.shared.fifos.set 2 { entries := [], lastRead := y1 }).set 3
            ((sB.shared.fifos.get 3).push y2) } } :=
    hRepLift 2 5 sB _ _
      (henAll sB 2
        (by rw [hsB, hsA]; simp only [sysSeeded, hReadyEq, applyHostAction]; exact hBase0.1))
      hc2Comp.2.1
  -- Step F: Core 3 computes `y3 = fiveCoreSpec x`, pushes FIFO 0, sets event[0] & gpio[0] (7 steps)
  have hf3C : (sC.shared.fifos.get 3).entries = [y2] := by
    rw [hsC]; dsimp only; rw [Vec4.get_set_same]
    have hf3e : (sB.shared.fifos.get 3).entries = [] := by
      rw [hsB, hsA]; simp only [Vec4.get_set_of_ne _ (by decide : (2 : FifoId) ≠ 3),
        Vec4.get_set_of_ne _ (by decide : (1 : FifoId) ≠ 3),
        Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 3),
        sysSeeded, hReadyEq, applyHostAction, hfEmpty0 3]
    have hw3 : (sB.shared.fifos.get 3).writable = true := by
      unfold BioFifo.writable; rw [hf3e]; decide
    simp only [BioFifo.push, hw3, ↓reduceIte, hf3e]; rfl
  have hf0C : sC.shared.fifos.get 0 = { entries := [], lastRead := x } := by
    rw [hsC, hsB, hsA]
    simp only [Vec4.get_set_of_ne _ (by decide : (3 : FifoId) ≠ 0),
      Vec4.get_set_of_ne _ (by decide : (2 : FifoId) ≠ 0),
      Vec4.get_set_of_ne _ (by decide : (1 : FifoId) ≠ 0), Vec4.get_set_same]
  have hc3Comp := bioProg3_compute_steps y2 {} {} {} {} {} {} {} (sC.cores.get 3) sC.shared
    (by rw [hsC, hsB, hsA]; simp only [sysSeeded, hReadyEq, applyHostAction]; exact hBase0.2.1 3)
    (by rw [hsC, hsB, hsA]; simp only [Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 3),
          Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 3),
          Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 3),
          sysSeeded, hReadyEq, applyHostAction]; exact (hcore0 3).2.1)
    (by rw [hsC, hsB, hsA]; simp only [Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 3),
          Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 3),
          Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 3),
          sysSeeded, hReadyEq, applyHostAction]; exact (hcore0 3).2.2.1)
    (by rw [hsC, hsB, hsA]; simp only [Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 3),
          Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 3),
          Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 3),
          sysSeeded, hReadyEq, applyHostAction]; exact (hcore0 3).1)
    (by rw [hsC, hsB, hsA]; simp only [Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 3),
          Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 3),
          Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 3),
          sysSeeded, hReadyEq, applyHostAction]; exact (hcore0 3).2.2.2.1)
    hf3C
    (by unfold BioFifo.writable; rw [hf0C]; rfl)
  let sD := runTrace sC (List.replicate 7 (.coreStep 3))
  have hsD : sD =
      { sC with
        cores := sC.cores.set 3
          { sC.cores.get 3 with
              pc := 28#32
              regs := (((sC.cores.get 3).regs.set .a0 y2).set .a1 3#32).set .a0 y3 }
        shared := { sC.shared with
          fifos := (sC.shared.fifos.set 3 { entries := [], lastRead := y2 }).set 0
            ((sC.shared.fifos.get 0).push y3)
          eventBits := sC.shared.eventBits ||| 1#24
          gpio := sC.shared.gpio.withOut (sC.shared.gpio.out ||| 1#32) } } :=
    hRepLift 3 7 sC _ _
      (henAll sC 3
        (by rw [hsC, hsB, hsA]; simp only [sysSeeded, hReadyEq, applyHostAction]; exact hBase0.1))
      hc3Comp.2.1
  have hDoneEq : runTrace sysSeeded fiveCoreDoneEvs = sD := by
    unfold fiveCoreDoneEvs runTrace; simp only [List.foldl_append]; rfl
  have hf0Done : sD.shared.fifos.get 0 = { entries := [fiveCoreSpec x], lastRead := x } := by
    rw [hsD]; dsimp only; rw [Vec4.get_set_same, hf0C]; rfl
  have hevDone : sD.shared.eventBits = 3#24 := by
    rw [hsD, hsC, hsB, hsA]; simp only [sysSeeded, hReadyEq, applyHostAction]; rfl
  have hgoDone : sD.shared.gpio.out.getLsbD 0 = true := by
    rw [hsD]; dsimp only
    have hw : (sC.shared.gpio.withOut (sC.shared.gpio.out ||| 1#32)).out =
        sC.shared.gpio.out ||| 1#32 := by
      unfold GpioState.withOut; cases sC.shared.gpio.snapOut <;> rfl
    rw [hw, BitVec.getLsbD_or, show (1#32).getLsbD 0 = true from rfl, Bool.or_true]
  -- Derive framing (`pc`, `trapped`, `pendingWb`, `imems`, `extMem`) without `runTrace` whnf.
  have hPc0 : (sD.cores.get 0).pc = 24#32 := by
    rw [hsD, Vec4.get_set_of_ne _ (by decide : (3 : CoreId) ≠ 0),
        hsC, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 0),
        hsB, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 0),
        hsA, Vec4.get_set_same]
  have hPc1 : (sD.cores.get 1).pc = 12#32 := by
    rw [hsD, Vec4.get_set_of_ne _ (by decide : (3 : CoreId) ≠ 1),
        hsC, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 1),
        hsB, Vec4.get_set_same]
  have hPc2 : (sD.cores.get 2).pc = 20#32 := by
    rw [hsD, Vec4.get_set_of_ne _ (by decide : (3 : CoreId) ≠ 2),
        hsC, Vec4.get_set_same]
  have hPc3 : (sD.cores.get 3).pc = 28#32 := by
    rw [hsD, Vec4.get_set_same]
  have hNoTrap : ∀ c : CoreId,
      (sD.cores.get c).trapped = false ∧ (sD.cores.get c).pendingWb = none := by
    intro c
    rcases fin4_cases c with rfl | rfl | rfl | rfl
    · rw [hsD, Vec4.get_set_of_ne _ (by decide : (3 : CoreId) ≠ 0),
          hsC, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 0),
          hsB, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 0),
          hsA, Vec4.get_set_same]
      change (sysReady.cores.get 0).trapped = false ∧ (sysReady.cores.get 0).pendingWb = none
      rw [hReadyEq, Vec4.get_set_same]; exact ⟨(hcore0 0).2.1, (hcore0 0).2.2.1⟩
    · rw [hsD, Vec4.get_set_of_ne _ (by decide : (3 : CoreId) ≠ 1),
          hsC, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 1),
          hsB, Vec4.get_set_same, hsA, Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 1)]
      change (sysReady.cores.get 1).trapped = false ∧ (sysReady.cores.get 1).pendingWb = none
      rw [hReadyEq, Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 1)]
      exact ⟨(hcore0 1).2.1, (hcore0 1).2.2.1⟩
    · rw [hsD, Vec4.get_set_of_ne _ (by decide : (3 : CoreId) ≠ 2),
          hsC, Vec4.get_set_same, hsB, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 2),
          hsA, Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 2)]
      change (sysReady.cores.get 2).trapped = false ∧ (sysReady.cores.get 2).pendingWb = none
      rw [hReadyEq, Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 2)]
      exact ⟨(hcore0 2).2.1, (hcore0 2).2.2.1⟩
    · rw [hsD, Vec4.get_set_same, hsC, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 3),
          hsB, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 3),
          hsA, Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 3)]
      change (sysReady.cores.get 3).trapped = false ∧ (sysReady.cores.get 3).pendingWb = none
      rw [hReadyEq, Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 3)]
      exact ⟨(hcore0 3).2.1, (hcore0 3).2.2.1⟩
  have hImD : sD.shared.imems = bio.shared.imems := by
    rw [hsD, hsC, hsB, hsA]
    change sysReady.shared.imems = bio.shared.imems
    rw [hReadyEq]; exact him0
  have hExtD : sD.shared.extMem = bio.shared.extMem := by
    rw [hsD, hsC, hsB, hsA]
    change sysReady.shared.extMem = bio.shared.extMem
    rw [hReadyEq]; exact hext0
  have hReadyEv1 : sysReady.shared.eventBits.getLsbD 1 = true := by
    rw [hReadyEq]; dsimp only; decide
  have hReadyEv0 : sysReady.shared.eventBits.getLsbD 0 = false := by
    rw [hReadyEq]; dsimp only; decide
  have hReadyF0 : (sysReady.shared.fifos.get 0).entries = [] := by
    rw [hReadyEq]; exact hfEmpty0 0
  change BioSystemSteps fiveCoreReadyEvs sys0 sysReady ∧
    BioSystemSteps fiveCoreDoneEvs sysSeeded (runTrace sysSeeded fiveCoreDoneEvs) ∧
    sysReady.shared.eventBits.getLsbD 1 = true ∧
    sysReady.shared.eventBits.getLsbD 0 = false ∧
    (sysReady.shared.fifos.get 0).entries = [] ∧
    (runTrace sysSeeded fiveCoreDoneEvs).shared.eventBits.getLsbD 0 = true ∧
    (runTrace sysSeeded fiveCoreDoneEvs).shared.eventBits.getLsbD 1 = true ∧
    (runTrace sysSeeded fiveCoreDoneEvs).shared.fifos.get 0 =
      { entries := [fiveCoreSpec x], lastRead := x } ∧
    ((runTrace sysSeeded fiveCoreDoneEvs).shared.fifos.get 0).entries = [fiveCoreSpec x] ∧
    hostPeekFifo (runTrace sysSeeded fiveCoreDoneEvs) 0 = fiveCoreSpec x ∧
    (runTrace sysSeeded fiveCoreDoneEvs).shared.gpio.out.getLsbD 0 = true ∧
    ((runTrace sysSeeded fiveCoreDoneEvs).cores.get 0).pc = 24#32 ∧
    ((runTrace sysSeeded fiveCoreDoneEvs).cores.get 1).pc = 12#32 ∧
    ((runTrace sysSeeded fiveCoreDoneEvs).cores.get 2).pc = 20#32 ∧
    ((runTrace sysSeeded fiveCoreDoneEvs).cores.get 3).pc = 28#32 ∧
    (∀ c : CoreId, ((runTrace sysSeeded fiveCoreDoneEvs).cores.get c).trapped = false ∧
      ((runTrace sysSeeded fiveCoreDoneEvs).cores.get c).pendingWb = none) ∧
    (runTrace sysSeeded fiveCoreDoneEvs).shared.imems = bio.shared.imems ∧
    (runTrace sysSeeded fiveCoreDoneEvs).shared.extMem = bio.shared.extMem
  refine ⟨bioSystemSteps_of_runTrace sys0 fiveCoreReadyEvs,
    bioSystemSteps_of_runTrace sysSeeded fiveCoreDoneEvs,
    hReadyEv1, hReadyEv0, hReadyF0,
    by rw [hDoneEq, hevDone]; rfl, by rw [hDoneEq, hevDone]; rfl,
    by rw [hDoneEq]; exact hf0Done,
    by rw [hDoneEq, hf0Done],
    by unfold hostPeekFifo BioFifo.peek; rw [hDoneEq, hf0Done],
    by rw [hDoneEq]; exact hgoDone,
    by rw [hDoneEq]; exact hPc0, by rw [hDoneEq]; exact hPc1,
    by rw [hDoneEq]; exact hPc2, by rw [hDoneEq]; exact hPc3,
    by rw [hDoneEq]; exact hNoTrap,
    by rw [hDoneEq]; exact hImD,
    by rw [hDoneEq]; exact hExtD⟩

/-- Concrete non-vacuity witness on seed `x = 10#32`: `fiveCoreSpec 10#32 = 435#32`. -/
theorem fiveCore_bioSystem_witness_10 (initRams : Vec4 Imem) :
    let bio : BioSystem :=
      { BioSystem.init with
        coreEnabled := Vec4.replicate true
        shared := { BioSystem.init.shared with imems := loadAllBioProgsImems initRams } }
    let sys0 := applyHostAction bio (.setCoreCtrl (packCoreEn bio.coreEnabled) 0xF#4)
    let sysReady := runTrace sys0 fiveCoreReadyEvs
    let sysDone := runTrace (applyHostAction sysReady (.pushFifo 0 10#32)) fiveCoreDoneEvs
    sysDone.shared.eventBits.getLsbD 0 = true ∧
    sysDone.shared.gpio.out.getLsbD 0 = true ∧
    hostPeekFifo sysDone 0 = 435#32 := by
  intro bio sys0 sysReady sysDone
  obtain ⟨_, _, _, _, _, hev0, _, _, _, hpeek, hgo0, _⟩ :=
    fiveCore_bioSystem_reaches_ready_and_done 10#32 bio
      (allBioProgsLoaded_loadAll initRams) rfl rfl rfl
  exact ⟨hev0, hgo0, hpeek.trans fiveCoreSpec_10⟩

/-- **Necessity of All 4 BIO Cores (`fiveCore_bioSystem_requires_all_4_cores`):**
For EVERY `j : CoreId` (`0, 1, 2, 3`), starting from the loaded post-seed 4-core BIO state
EXCEPT with core `j` disabled (`coreEnabled := (Vec4.replicate true).set j false`), for ANY
arbitrary-length sequence `evts : List BioEvent` of non-host events (`IsEnvBioEvent`):
neither `event[0]` (DONE) nor `gpio.out[0]` can EVER become `true`! -/
theorem fiveCore_bioSystem_requires_all_4_cores (j : CoreId) (x : BitVec 32)
    (b : AmbaBusState) (sys0 : BioSystem) (evts : List BioEvent)
    (hen : sys0.coreEnabled = (Vec4.replicate true).set j false)
    (him : AllBioProgsLoaded sys0.shared.imems)
    (hcores : ∀ c : CoreId,
      (sys0.cores.get c).pc = 0#32 ∧ (sys0.cores.get c).trapped = false ∧
      (sys0.cores.get c).pendingWb = none ∧ (sys0.cores.get c).gpioMask = bioGpioMaskReset ∧
      (sys0.cores.get c).eventMask = 0#32)
    (hf0 : (sys0.shared.fifos.get 0).entries = [x])
    (hf1 : (sys0.shared.fifos.get 1).entries = [])
    (hf2 : (sys0.shared.fifos.get 2).entries = [])
    (hf3 : (sys0.shared.fifos.get 3).entries = [])
    (hev : sys0.shared.eventBits = 0#24)
    (hgo : sys0.shared.gpio.out = 0#32)
    (hEnv : ∀ ev ∈ evts, IsEnvBioEvent b ev) :
    (runTrace sys0 evts).shared.eventBits.getLsbD 0 = false ∧
    (runTrace sys0 evts).shared.gpio.out.getLsbD 0 = false := by
  let en := (Vec4.replicate true).set j false
  have hDisJ : en.get j = false := Vec4.get_set_same _ j false
  have hBase0 : FiveCoreBaseInvWith en sys0 :=
    ⟨hen, him, fun c => ⟨(hcores c).2.1, (hcores c).2.2.1, (hcores c).2.2.2.1, (hcores c).2.2.2.2⟩⟩
  have hPh0 : FiveCorePhaseInv x true (.core0 ⟨0, by decide⟩) sys0 :=
    ⟨(hcores 1).1, (hcores 2).1, (hcores 3).1, hf1, hf2, hf3, hgo, (hcores 0).1, hev, hf0⟩
  have hAll0 : phaseAllowedWhenDisabled j (.core0 ⟨0, by decide⟩) := fun _ => Nat.zero_le 1
  have hTrace : ∀ (es : List BioEvent) (s : BioSystem) (ph : FiveCorePhase),
      FiveCoreBaseInvWith en s → FiveCorePhaseInv x true ph s →
      phaseAllowedWhenDisabled j ph → (∀ ev ∈ es, IsEnvBioEvent b ev) →
      ∃ ph', FiveCorePhaseInv x true ph' (runTrace s es) ∧ phaseAllowedWhenDisabled j ph' := by
    intro es
    induction es with
    | nil => intro s ph _ hP hA _; exact ⟨ph, hP, hA⟩
    | cons ev rest ih =>
      intro s ph hB hP hA hE
      obtain ⟨hB1, _, _, ph1, hP1, hA1⟩ :=
        fiveCorePhase_env_step_preserved hB hP (hE ev (List.mem_cons_self ..))
      exact ih (stepSystem s ev).1 ph1 hB1 hP1 (hA1 j hDisJ hA)
        (fun e he => hE e (List.mem_cons_of_mem ev he))
  obtain ⟨phF, hPhF, hAllF⟩ := hTrace evts sys0 (.core0 ⟨0, by decide⟩) hBase0 hPh0 hAll0 hEnv
  cases phF with
  | core0 s =>
    rcases s with ⟨sv, hsv⟩
    rcases hPhF with ⟨_, _, _, _, _, _, hgoF, hst⟩
    refine ⟨?_, by rw [hgoF]; rfl⟩
    match sv, hsv with
    | 0, _ => rw [hst.2.1]; rfl
    | 1, _ => rw [hst.2.1]; rfl
    | 2, _ => rw [hst.2.2.2.1]; rfl
    | 3, _ => rw [hst.2.2.2.2.1]; rfl
    | 4, _ => rw [hst.2.2.2.1]; rfl
    | 5, _ => rw [hst.2.2.2.1]; rfl
  | core1 _ =>
    rw [hPhF.2.2.2.2.2.2.2.1, hPhF.2.2.2.2.2.2.2.2.1]; exact ⟨rfl, rfl⟩
  | core2 _ =>
    rw [hPhF.2.2.2.2.2.2.2.1, hPhF.2.2.2.2.2.2.2.2.1]; exact ⟨rfl, rfl⟩
  | core3 s =>
    rcases s with ⟨sv, hsv⟩
    have h0 : sv = 0 := hAllF.2
    subst h0
    rcases hPhF.2 with ⟨_, _, _, _, _, hst⟩
    rw [hst.2.2.2.1, hst.2.2.2.2]; exact ⟨rfl, rfl⟩

end


/-! ## 3. Tier-0 Axiom Hygiene Certificates (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCoreBioInv_init'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCoreBioInv_init

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCoreBioInv_env_preserved'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCoreBioInv_env_preserved

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCoreBioInv_pre_seed_no_done'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCoreBioInv_pre_seed_no_done

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCoreBioInv_push_seed'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCoreBioInv_push_seed

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCoreBioInv_done_implies_result'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCoreBioInv_done_implies_result

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCoreBioInv_race_free'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCoreBioInv_race_free

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_bioSystem_reaches_ready_and_done'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_bioSystem_reaches_ready_and_done

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_bioSystem_requires_all_4_cores'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_bioSystem_requires_all_4_cores

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
