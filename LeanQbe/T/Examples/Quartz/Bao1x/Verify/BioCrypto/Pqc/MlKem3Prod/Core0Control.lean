/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0BioLift
import Kraken.RISCV.Regs

/-!
# Core 0 Boot, Dispatch, Halt, Wait-FIFO & 3-Core Barrier (`MlKem3Prod.Core0Control`)

Zero-Kraken-TCB `CoreIoExec` + `CtProfile.bao1x` theorems for the 5 Core 0 control-flow
primitives of `k4_mlkem3_768_prod_c0`:
1. **`c0_boot_exec`**: `_start` (`0x000..0x020`) initializes `Core0RegInv` & `st[0..1] := 0`.
2. **`c0_dispatch_exec`**: `.L_cmd_loop` (`0x020..0x044`) pops `cmd` from `FIFO0`, bounds-checks
   `cmd % 16`, loads `.L_cmd_jtbl` via sign-extended `lh`, and jumps to `c0CmdTarget (cmd % 16)`.
3. **`c0_halt_exec`**: `.L_cmd_halt` (`0x044..0x04a`) zeroes `x13` and traps on `0x0000`.
4. **`c0_wait_fifo_empty_exec`**: `.L_wait_fifo_empty` (`0x04c..0x058`) waits on FIFO0-empty
   event bit 24 (`0x01000000`) and jumps back to `.L_cmd_loop` (`0x020`).
5. **`c0_do_barrier_exec`**: `.L_do_barrier` (`0x060..0x088`) executes the 3-core alternating-phase
   (`phase ∈ {0, 3}`) barrier (`evWait (2 << phase)`, `evClr (7 << (phase^3))`, `evSet (4 <<
   phase)`),
   toggling `st[0] := phase ^ 3` and returning to `ra`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Jump-Table Targets, Pure-Slice Certificates & `byteStepCT` Helpers -/

/-- Target PC of command `cmd ∈ 0..15` in `.L_cmd_jtbl` (fail-closed: `0, 6, 15 → .L_cmd_halt`). -/
def c0CmdTarget : Nat → Nat
  | 1 => 0x6b0
  | 2 => 0x6b8
  | 3 => 0x6bc
  | 4 => 0x6c0
  | 5 => 0x718
  | 7 => 0x73c
  | 8 => 0x7c0
  | 9 => 0x858
  | 10 => 0x894
  | 11 => 0x8ac
  | 12 => 0x8d8
  | 13 => 0x974
  | 14 => 0x9f4
  | _ => 0x044

theorem c0Boot_pure : BioImagePureRv32eScratch (c0Subr 0x000 0x020) 0x000#32 :=
  c0Subr_pure_of_hwCheck 0x000 0x020 (by decide) (by decide) (by decide) (by decide)
theorem c0DispatchA_pure : BioImagePureRv32eScratch (c0Subr 0x024 0x034) 0x024#32 :=
  c0Subr_pure_of_hwCheck 0x024 0x034 (by decide) (by decide) (by decide) (by decide)
theorem c0DispatchB_pure : BioImagePureRv32eScratch (c0Subr 0x034 0x044) 0x034#32 :=
  c0Subr_pure_of_hwCheck 0x034 0x044 (by decide) (by decide) (by decide) (by decide)
theorem c0HaltPre_pure : BioImagePureRv32eScratch (c0Subr 0x044 0x048) 0x044#32 :=
  c0Subr_pure_of_hwCheck 0x044 0x048 (by decide) (by decide) (by decide) (by decide)
theorem c0WaitPre_pure : BioImagePureRv32eScratch (c0Subr 0x04c 0x050) 0x04c#32 :=
  c0Subr_pure_of_hwCheck 0x04c 0x050 (by decide) (by decide) (by decide) (by decide)
theorem c0WaitJmp_pure : BioImagePureRv32eScratch (c0Subr 0x056 0x058) 0x056#32 :=
  c0Subr_pure_of_hwCheck 0x056 0x058 (by decide) (by decide) (by decide) (by decide)
theorem c0BarA_pure : BioImagePureRv32eScratch (c0Subr 0x060 0x068) 0x060#32 :=
  c0Subr_pure_of_hwCheck 0x060 0x068 (by decide) (by decide) (by decide) (by decide)
theorem c0BarB_pure : BioImagePureRv32eScratch (c0Subr 0x06c 0x078) 0x06c#32 :=
  c0Subr_pure_of_hwCheck 0x06c 0x078 (by decide) (by decide) (by decide) (by decide)
theorem c0BarC_pure : BioImagePureRv32eScratch (c0Subr 0x07a 0x080) 0x07a#32 :=
  c0Subr_pure_of_hwCheck 0x07a 0x080 (by decide) (by decide) (by decide) (by decide)
theorem c0BarD_pure : BioImagePureRv32eScratch (c0Subr 0x084 0x088) 0x084#32 :=
  c0Subr_pure_of_hwCheck 0x084 0x088 (by decide) (by decide) (by decide) (by decide)

/-- Fixed `CtProfile.bao1x` leakage trace of `_start` (`0x000..0x020`). -/
def c0BootLeak : LeakTrace 32 :=
  [ .fetch 0x000#32 4, .fetch 0x004#32 4, .fetch 0x008#32 4, .fetch 0x00c#32 4
  , .fetch 0x010#32 4, .load c0RodataBase .W32
  , .fetch 0x014#32 4, .load (c0RodataBase + 4#32) .W32
  , .fetch 0x018#32 2, .fetch 0x01a#32 2
  , .fetch 0x01c#32 2, .store c0StackBase .W32
  , .fetch 0x01e#32 2, .store (c0StackBase + 4#32) .W32 ]

theorem c0_boot_ct (d : MachineData 32) (st polyA vecBuf : List (BitVec 32)) (R : Mem 32 → Prop)
    (hst : st.length = 16) (hp : polyA.length = 128) (hv : vecBuf.length = 128)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr 0x000 0x020) 0x000#32)
      (fun st' =>
        st'.ms.pc = Int64.ofBitVec ((0x020#32 : BitVec 32).zeroExtend 64) ∧
        (∃ st₁ polyA₁ vecBuf₁,
          st₁.length = 16 ∧ polyA₁.length = 128 ∧ vecBuf₁.length = 128 ∧
          (st'.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes st₁).At c0StackBase) ⋆
            Eq ((words32ToBytes polyA₁).At c0PolyABase) ⋆
            Eq ((words32ToBytes vecBuf₁).At c0VecBufBase) ⋆ R) ∧
          st₁ = (st.set 0 0#32).set 1 0#32 ∧ polyA₁ = polyA ∧ vecBuf₁ = vecBuf ∧
          st'.ms.data.regs.get .x2 = c0StackBase ∧ st'.ms.data.regs.get .x3 = c0Q ∧
          st'.ms.data.regs.get .x4 = c0QInv ∧ st'.ms.data.regs.get .x8 = c0RodataBase ∧
          st'.ms.data.regs.get .x9 = c0Mask16) ∧
        st'.leak = [] ++ c0BootLeak)
      ⟨⟨d, Int64.ofNat 0x000⟩, []⟩ := by
  bct_step ⟨.LUI .x2 (.int64 1)⟩
  bct_step ⟨.ADDI .x2 .x2 (.int64 (-1088))⟩
  rw [show (BitVec.setWidth 32 (Int64.toBitVec 1) <<< 12) +
    BitVec.setWidth 32 (Int64.toBitVec (-1088)) = c0StackBase by decide]
  bct_step ⟨.AUIPC .x8 (.int64 1)⟩
  bct_step ⟨.ADDI .x8 .x8 (.int64 (-1540))⟩
  rw [show ((Int64.ofNat 8).toBitVec.setWidth 32 +
    (BitVec.setWidth 32 (Int64.toBitVec 1) <<< 12)) +
    BitVec.setWidth 32 (Int64.toBitVec (-1540)) = c0RodataBase by decide]
  bct_step ⟨.LW .x3 ⟨.x8, .int64 0⟩⟩
  rw [words32_load32_sep (ws := c0RodataWords) (base := c0RodataBase) (i := 0)
    (by rw [c0RodataWords_length]; decide) (by rw [c0RodataWords_length]; decide) (by decide)
    (by decide) (by ecancel), c0Rodata_consts.1]
  bct_step ⟨.LW .x4 ⟨.x8, .int64 4⟩⟩
  rw [words32_load32_sep (ws := c0RodataWords) (base := c0RodataBase) (i := 1)
    (by rw [c0RodataWords_length]; decide) (by rw [c0RodataWords_length]; decide) (by decide)
    (by decide) (by ecancel), c0Rodata_consts.2.1]
  bct_step ⟨.LUI .x9 (.int64 16)⟩
  bct_step ⟨.ADDI .x9 .x9 (.int64 (-1))⟩
  rw [show (BitVec.setWidth 32 (Int64.toBitVec 16) <<< 12) +
    BitVec.setWidth 32 (Int64.toBitVec (-1)) = c0Mask16 by decide]
  bct_step ⟨.SW .x0 ⟨.x2, .int64 0⟩⟩
  refine words32_store32_sep_cont (ws := st) (base := c0StackBase) (i := 0)
    (by omega) (by omega) (by decide) (by decide) (by ecancel) fun dm1 hdm1 => ?_
  bct_step ⟨.SW .x0 ⟨.x2, .int64 4⟩⟩
  refine words32_store32_sep_cont (ws := st.set 0 0#32) (base := c0StackBase) (i := 1)
    (by simp [hst]) (by simp [hst]) (by decide) (by decide) (by ecancel) fun dm2 hdm2 => ?_
  refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x020 (by decide)).symm,
    ⟨(st.set 0 0#32).set 1 0#32, polyA, vecBuf, by simp [hst], hp, hv, by ecancel,
      rfl, rfl, rfl,
      by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true],
      by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true],
      by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true],
      by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true],
      by simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true]⟩,
    by unfold c0BootLeak; rfl⟩

private theorem c0_jtbl_entry (k : Fin 16) :
    let hw := words32GetHalf c0RodataWords (152 + k.val) (by rw [c0RodataWords_length]; omega)
    hw.signExtend 32 + 0x044#32 = BitVec.ofNat 32 (c0CmdTarget k.val) ∧
    (BitVec.ofNat 32 (c0CmdTarget k.val)).getLsbD 0 = false := by
  revert k; decide +kernel

private theorem c0_dispatchA_ct (d : MachineData 32) (st polyA vecBuf : List (BitVec 32))
    (R : Mem 32 → Prop) (cmd : BitVec 32)
    (hst : st.length = 16) (hp : polyA.length = 128) (hv : vecBuf.length = 128)
    (hx10 : d.regs.get .x10 = cmd)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) :
    let k := cmd.toNat % 16
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr 0x024 0x034) 0x024#32)
      (fun st' =>
        st'.ms.pc = Int64.ofBitVec ((0x034#32 : BitVec 32).zeroExtend 64) ∧
        (∃ st₁ polyA₁ vecBuf₁,
          st₁.length = 16 ∧ polyA₁.length = 128 ∧ vecBuf₁.length = 128 ∧
          (st'.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes st₁).At c0StackBase) ⋆
            Eq ((words32ToBytes polyA₁).At c0PolyABase) ⋆
            Eq ((words32ToBytes vecBuf₁).At c0VecBufBase) ⋆ R) ∧
          st₁ = st ∧ polyA₁ = polyA ∧ vecBuf₁ = vecBuf ∧
          st'.ms.data.regs.get .x7 = 0x0b34#32 + BitVec.ofNat 32 (2 * k) ∧
          (∀ r : Reg, r ≠ .x7 → r ≠ .x10 → st'.ms.data.regs.get r = d.regs.get r)) ∧
        st'.leak = [] ++ [.fetch 0x024#32 2, .fetch 0x026#32 2, .fetch 0x028#32 4,
          .fetch 0x02c#32 4, .fetch 0x030#32 4])
      ⟨⟨d, Int64.ofNat 0x024⟩, []⟩ := by
  dsimp only
  let k := cmd.toNat % 16
  have hk : k < 16 := Nat.mod_lt _ (by decide)
  have hAnd : cmd &&& BitVec.setWidth 32 (Int64.toBitVec 15) = BitVec.ofNat 32 k := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (BitVec.setWidth 32 (Int64.toBitVec 15)).toNat = 15 by decide,
      show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)]
  have hShl : BitVec.ofNat 32 k <<< 1 = BitVec.ofNat 32 (2 * k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 32), Nat.mod_eq_of_lt (by omega : 2 * k < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : k * 2 ^ 1 < 2 ^ 32)]
    omega
  bct_step ⟨.ANDI .x10 .x10 (.int64 15)⟩; rw [hx10, hAnd]
  bct_step ⟨.SLLI .x10 .x10 1⟩; rw [hShl]
  bct_step ⟨.AUIPC .x7 (.int64 1)⟩
  bct_step ⟨.ADDI .x7 .x7 (.int64 (-1268))⟩
  rw [show ((Int64.ofNat 40).toBitVec.setWidth 32 +
    (BitVec.setWidth 32 (Int64.toBitVec 1) <<< 12)) +
    BitVec.setWidth 32 (Int64.toBitVec (-1268)) = 0x0b34#32 by decide]
  bct_step ⟨.ADD .x7 .x7 .x10⟩
  refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x034 (by decide)).symm,
    ⟨st, polyA, vecBuf, hst, hp, hv, hmem, rfl, rfl, rfl,
      by dsimp only; rw [RegFile.get_set_same _ (by decide)],
      fun r h7 h10 => by
        dsimp only
        rw [RegFile.get_set_of_ne _ (Ne.symm h7), RegFile.get_set_of_ne _ (Ne.symm h10)]⟩, rfl⟩

private theorem c0_dispatchB_ct (d : MachineData 32) (st polyA vecBuf : List (BitVec 32))
    (R : Mem 32 → Prop) (k : Nat) (hk : k < 16)
    (hst : st.length = 16) (hp : polyA.length = 128) (hv : vecBuf.length = 128)
    (hx7 : d.regs.get .x7 = 0x0b34#32 + BitVec.ofNat 32 (2 * k))
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr 0x034 0x044) 0x034#32)
      (fun st' =>
        st'.ms.pc = Int64.ofBitVec ((BitVec.ofNat 32 (c0CmdTarget k)).zeroExtend 64) ∧
        (∃ st₁ polyA₁ vecBuf₁,
          st₁.length = 16 ∧ polyA₁.length = 128 ∧ vecBuf₁.length = 128 ∧
          (st'.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes st₁).At c0StackBase) ⋆
            Eq ((words32ToBytes polyA₁).At c0PolyABase) ⋆
            Eq ((words32ToBytes vecBuf₁).At c0VecBufBase) ⋆ R) ∧
          st₁ = st ∧ polyA₁ = polyA ∧ vecBuf₁ = vecBuf ∧
          (∀ r : Reg, r ≠ .x7 → r ≠ .x10 → st'.ms.data.regs.get r = d.regs.get r)) ∧
        st'.leak = [] ++ [.fetch 0x034#32 4, .load (0x0b34#32 + BitVec.ofNat 32 (2 * k)) .W16,
          .fetch 0x038#32 4, .fetch 0x03c#32 4, .fetch 0x040#32 2, .fetch 0x042#32 2,
          .jalr (BitVec.ofNat 32 (c0CmdTarget k))])
      ⟨⟨d, Int64.ofNat 0x034⟩, []⟩ := by
  have hAddr : (0x0b34#32 : BitVec 32) + BitVec.ofNat 32 (2 * k) =
      c0RodataBase + BitVec.ofNat 32 (2 * (152 + k)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
      show (0x0b34#32 : BitVec 32).toNat = 0x0b34 by decide,
      show c0RodataBase.toNat = 0x0a04 by decide]; omega
  have hAl : isAligned .W16 (0x0b34#32 + BitVec.ofNat 32 (2 * k)) = true := by
    apply isAligned_W16_of_mod2
    rw [BitVec.toNat_add, show (0x0b34#32 : BitVec 32).toNat = 0x0b34 by decide,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * k < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 0x0b34 + 2 * k < 2 ^ 32)]; omega
  have ⟨hTgt, hEv⟩ := c0_jtbl_entry ⟨k, hk⟩
  bct_step ⟨.LH .x7 ⟨.x7, .int64 0⟩⟩
  rw [hx7, words32_load16_sep (ws := c0RodataWords) (base := c0RodataBase) (j := 152 + k)
    (by rw [c0RodataWords_length]; omega) (by rw [c0RodataWords_length]; decide)
    hAddr hAl (by ecancel)]
  bct_step ⟨.AUIPC .x10 (.int64 0)⟩
  bct_step ⟨.ADDI .x10 .x10 (.int64 12)⟩
  rw [show ((Int64.ofNat 56).toBitVec.setWidth 32 + (0#32 <<< 12)) +
    BitVec.setWidth 32 (Int64.toBitVec 12) = 0x044#32 by decide]
  bct_step ⟨.ADD .x7 .x7 .x10⟩; rw [hTgt]
  bct_step ⟨.JALR .x0 .x7 (.int64 0)⟩
  simp only [even_and_not1 _ hEv, even_jalr_done _ hEv, Kraken.Effects.All]
  refine .done _ ⟨rfl, ⟨st, polyA, vecBuf, hst, hp, hv, hmem, rfl, rfl, rfl,
    fun r h7 h10 => by
      dsimp only
      rw [RegFile.get_set_of_ne _ (Ne.symm h7), RegFile.get_set_of_ne _ (Ne.symm h10),
        RegFile.get_set_of_ne _ (Ne.symm h7)]⟩, rfl⟩

private theorem c0_haltPre_ct (d : MachineData 32) (st polyA vecBuf : List (BitVec 32))
    (R : Mem 32 → Prop) (hst : st.length = 16) (hp : polyA.length = 128) (hv : vecBuf.length = 128)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr 0x044 0x048) 0x044#32)
      (fun st' =>
        st'.ms.pc = Int64.ofBitVec ((0x048#32 : BitVec 32).zeroExtend 64) ∧
        (∃ st₁ polyA₁ vecBuf₁,
          st₁.length = 16 ∧ polyA₁.length = 128 ∧ vecBuf₁.length = 128 ∧
          (st'.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes st₁).At c0StackBase) ⋆
            Eq ((words32ToBytes polyA₁).At c0PolyABase) ⋆
            Eq ((words32ToBytes vecBuf₁).At c0VecBufBase) ⋆ R) ∧
          st'.ms.data.regs.get .x13 = 0#32) ∧
        st'.leak = [] ++ [.fetch 0x044#32 4])
      ⟨⟨d, Int64.ofNat 0x044⟩, []⟩ := by
  bct_step ⟨.ADDI .x13 .x0 (.int64 0)⟩
  refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x048 (by decide)).symm,
    ⟨st, polyA, vecBuf, hst, hp, hv, hmem, by simp [RegFile.get_set_same]⟩, rfl⟩

private theorem c0_waitPre_ct (d : MachineData 32) (st polyA vecBuf : List (BitVec 32))
    (R : Mem 32 → Prop) (hst : st.length = 16) (hp : polyA.length = 128) (hv : vecBuf.length = 128)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr 0x04c 0x050) 0x04c#32)
      (fun st' =>
        st'.ms.pc = Int64.ofBitVec ((0x050#32 : BitVec 32).zeroExtend 64) ∧
        (∃ st₁ polyA₁ vecBuf₁,
          st₁.length = 16 ∧ polyA₁.length = 128 ∧ vecBuf₁.length = 128 ∧
          (st'.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes st₁).At c0StackBase) ⋆
            Eq ((words32ToBytes polyA₁).At c0PolyABase) ⋆
            Eq ((words32ToBytes vecBuf₁).At c0VecBufBase) ⋆ R) ∧
          st₁ = st ∧ polyA₁ = polyA ∧ vecBuf₁ = vecBuf ∧
          st'.ms.data.regs.get .x10 = 0x01000000#32 ∧
          (∀ r : Reg, r ≠ .x10 → st'.ms.data.regs.get r = d.regs.get r)) ∧
        st'.leak = [] ++ [.fetch 0x04c#32 4])
      ⟨⟨d, Int64.ofNat 0x04c⟩, []⟩ := by
  bct_step ⟨.LUI .x10 (.int64 4096)⟩
  rw [show BitVec.setWidth 32 (Int64.toBitVec 4096) <<< 12 = 0x01000000#32 by decide]
  refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x050 (by decide)).symm,
    ⟨st, polyA, vecBuf, hst, hp, hv, hmem, rfl, rfl, rfl,
      by dsimp only; rw [RegFile.get_set_same _ (by decide)],
      fun r hr => RegFile.get_set_of_ne _ (Ne.symm hr) _⟩, rfl⟩

private theorem c0_waitJmp_ct (d : MachineData 32) (st polyA vecBuf : List (BitVec 32))
    (R : Mem 32 → Prop) (hst : st.length = 16) (hp : polyA.length = 128) (hv : vecBuf.length = 128)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr 0x056 0x058) 0x056#32)
      (fun st' =>
        st'.ms.pc = Int64.ofBitVec ((0x020#32 : BitVec 32).zeroExtend 64) ∧
        (∃ st₁ polyA₁ vecBuf₁,
          st₁.length = 16 ∧ polyA₁.length = 128 ∧ vecBuf₁.length = 128 ∧
          (st'.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes st₁).At c0StackBase) ⋆
            Eq ((words32ToBytes polyA₁).At c0PolyABase) ⋆
            Eq ((words32ToBytes vecBuf₁).At c0VecBufBase) ⋆ R) ∧
          st₁ = st ∧ polyA₁ = polyA ∧ vecBuf₁ = vecBuf ∧
          st'.ms.data.regs = d.regs) ∧
        st'.leak = [] ++ [.fetch 0x056#32 2, .jump])
      ⟨⟨d, Int64.ofNat 0x056⟩, []⟩ := by
  bct_step ⟨.JAL .x0 (.int64 (-54))⟩
  bct_jmp 0x056 0x058 (-54) 0x020
  refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x020 (by decide)).symm,
    ⟨st, polyA, vecBuf, hst, hp, hv, hmem, rfl, rfl, rfl, rfl⟩, rfl⟩

private theorem c0_barA_ct (d : MachineData 32) (st polyA vecBuf : List (BitVec 32))
    (R : Mem 32 → Prop) (phase : Nat)
    (hst : st.length = 16) (hp : polyA.length = 128) (hv : vecBuf.length = 128)
    (hph : phase = 0 ∨ phase = 3)
    (hst0 : st[0]'(by omega) = BitVec.ofNat 32 phase) (hx2 : d.regs.get .x2 = c0StackBase)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr 0x060 0x068) 0x060#32)
      (fun st' =>
        st'.ms.pc = Int64.ofBitVec ((0x068#32 : BitVec 32).zeroExtend 64) ∧
        (∃ st₁ polyA₁ vecBuf₁,
          st₁.length = 16 ∧ polyA₁.length = 128 ∧ vecBuf₁.length = 128 ∧
          (st'.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes st₁).At c0StackBase) ⋆
            Eq ((words32ToBytes polyA₁).At c0PolyABase) ⋆
            Eq ((words32ToBytes vecBuf₁).At c0VecBufBase) ⋆ R) ∧
          st₁ = st ∧ polyA₁ = polyA ∧ vecBuf₁ = vecBuf ∧
          st'.ms.data.regs.get .x10 = BitVec.ofNat 32 phase ∧
          st'.ms.data.regs.get .x11 = BitVec.ofNat 32 (2 <<< phase) ∧
          (∀ r : Reg, r ≠ .x10 → r ≠ .x11 → st'.ms.data.regs.get r = d.regs.get r)) ∧
        st'.leak = [] ++ [.fetch 0x060#32 2, .load c0StackBase .W32, .fetch 0x062#32 2,
          .fetch 0x064#32 4])
      ⟨⟨d, Int64.ofNat 0x060⟩, []⟩ := by
  bct_step ⟨.LW .x10 ⟨.x2, .int64 0⟩⟩
  rw [hx2, words32_load32_sep (ws := st) (base := c0StackBase) (i := 0)
    (by omega) (by omega) (by decide) (by decide) (by ecancel), hst0]
  bct_step ⟨.ADDI .x11 .x0 (.int64 2)⟩
  bct_step ⟨.SLL .x11 .x11 .x10⟩
  have hsh : ((0#32 : BitVec 32) + 2#32) <<< ((BitVec.ofNat 32 phase).toNat % 32) =
      BitVec.ofNat 32 (2 <<< phase) := by rcases hph with rfl | rfl <;> decide
  refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x068 (by decide)).symm,
    ⟨st, polyA, vecBuf, hst, hp, hv, hmem, rfl, rfl, rfl,
      by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true],
      by dsimp only; rw [RegFile.get_set_same _ (by decide)]; exact hsh,
      fun r h10 h11 => by
        dsimp only; rw [RegFile.get_set_of_ne _ (Ne.symm h11),
          RegFile.get_set_of_ne _ (Ne.symm h10)]⟩, rfl⟩

private theorem c0_barB_ct (d : MachineData 32) (st polyA vecBuf : List (BitVec 32))
    (R : Mem 32 → Prop) (phase : Nat)
    (hst : st.length = 16) (hp : polyA.length = 128) (hv : vecBuf.length = 128)
    (hph : phase = 0 ∨ phase = 3) (hx10 : d.regs.get .x10 = BitVec.ofNat 32 phase)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr 0x06c 0x078) 0x06c#32)
      (fun st' =>
        st'.ms.pc = Int64.ofBitVec ((0x078#32 : BitVec 32).zeroExtend 64) ∧
        (∃ st₁ polyA₁ vecBuf₁,
          st₁.length = 16 ∧ polyA₁.length = 128 ∧ vecBuf₁.length = 128 ∧
          (st'.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes st₁).At c0StackBase) ⋆
            Eq ((words32ToBytes polyA₁).At c0PolyABase) ⋆
            Eq ((words32ToBytes vecBuf₁).At c0VecBufBase) ⋆ R) ∧
          st₁ = st ∧ polyA₁ = polyA ∧ vecBuf₁ = vecBuf ∧
          st'.ms.data.regs.get .x12 = BitVec.ofNat 32 (phase ^^^ 3) ∧
          st'.ms.data.regs.get .x11 = BitVec.ofNat 32 (7 <<< (phase ^^^ 3)) ∧
          (∀ r : Reg, r ≠ .x11 → r ≠ .x12 → st'.ms.data.regs.get r = d.regs.get r)) ∧
        st'.leak = [] ++ [.fetch 0x06c#32 4, .fetch 0x070#32 4, .fetch 0x074#32 4])
      ⟨⟨d, Int64.ofNat 0x06c⟩, []⟩ := by
  have hXor : BitVec.ofNat 32 phase ^^^ BitVec.setWidth 32 (Int64.toBitVec 3) =
      BitVec.ofNat 32 (phase ^^^ 3) := by rcases hph with rfl | rfl <;> decide
  bct_step ⟨.XORI .x12 .x10 (.int64 3)⟩; rw [hx10, hXor]
  bct_step ⟨.ADDI .x11 .x0 (.int64 7)⟩
  bct_step ⟨.SLL .x11 .x11 .x12⟩
  have hsh : ((0#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec 7)) <<<
      ((BitVec.ofNat 32 (phase ^^^ 3)).toNat % 32) =
      BitVec.ofNat 32 (7 <<< (phase ^^^ 3)) := by rcases hph with rfl | rfl <;> decide
  refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x078 (by decide)).symm,
    ⟨st, polyA, vecBuf, hst, hp, hv, hmem, rfl, rfl, rfl,
      by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true],
      by dsimp only; rw [RegFile.get_set_same _ (by decide)]; exact hsh,
      fun r h11 h12 => by
        dsimp only; rw [RegFile.get_set_of_ne _ (Ne.symm h11),
          RegFile.get_set_of_ne _ (Ne.symm h12)]⟩, rfl⟩

private theorem c0_barC_ct (d : MachineData 32) (st polyA vecBuf : List (BitVec 32))
    (R : Mem 32 → Prop) (phase : Nat)
    (hst : st.length = 16) (hp : polyA.length = 128) (hv : vecBuf.length = 128)
    (hph : phase = 0 ∨ phase = 3) (hx10 : d.regs.get .x10 = BitVec.ofNat 32 phase)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr 0x07a 0x080) 0x07a#32)
      (fun st' =>
        st'.ms.pc = Int64.ofBitVec ((0x080#32 : BitVec 32).zeroExtend 64) ∧
        (∃ st₁ polyA₁ vecBuf₁,
          st₁.length = 16 ∧ polyA₁.length = 128 ∧ vecBuf₁.length = 128 ∧
          (st'.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes st₁).At c0StackBase) ⋆
            Eq ((words32ToBytes polyA₁).At c0PolyABase) ⋆
            Eq ((words32ToBytes vecBuf₁).At c0VecBufBase) ⋆ R) ∧
          st₁ = st ∧ polyA₁ = polyA ∧ vecBuf₁ = vecBuf ∧
          st'.ms.data.regs.get .x11 = BitVec.ofNat 32 (4 <<< phase) ∧
          (∀ r : Reg, r ≠ .x11 → st'.ms.data.regs.get r = d.regs.get r)) ∧
        st'.leak = [] ++ [.fetch 0x07a#32 2, .fetch 0x07c#32 4])
      ⟨⟨d, Int64.ofNat 0x07a⟩, []⟩ := by
  bct_step ⟨.ADDI .x11 .x0 (.int64 4)⟩
  bct_step ⟨.SLL .x11 .x11 .x10⟩; rw [hx10]
  have hsh : ((0#32 : BitVec 32) + 4#32) <<< ((BitVec.ofNat 32 phase).toNat % 32) =
      BitVec.ofNat 32 (4 <<< phase) := by rcases hph with rfl | rfl <;> decide
  refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x080 (by decide)).symm,
    ⟨st, polyA, vecBuf, hst, hp, hv, hmem, rfl, rfl, rfl,
      by dsimp only; rw [RegFile.get_set_same _ (by decide)]; exact hsh,
      fun r h11 => RegFile.get_set_of_ne _ (Ne.symm h11) _⟩, rfl⟩

private theorem c0_barD_ct (d : MachineData 32) (st polyA vecBuf : List (BitVec 32))
    (R : Mem 32 → Prop) (ph' : Nat) (ra : BitVec 32)
    (hst : st.length = 16) (hp : polyA.length = 128) (hv : vecBuf.length = 128)
    (heven : ra.getLsbD 0 = false) (hx1 : d.regs.get .x1 = ra)
    (hx2 : d.regs.get .x2 = c0StackBase) (hx12 : d.regs.get .x12 = BitVec.ofNat 32 ph')
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr 0x084 0x088) 0x084#32)
      (fun st' =>
        st'.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (∃ st₁ polyA₁ vecBuf₁,
          st₁.length = 16 ∧ polyA₁.length = 128 ∧ vecBuf₁.length = 128 ∧
          (st'.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes st₁).At c0StackBase) ⋆
            Eq ((words32ToBytes polyA₁).At c0PolyABase) ⋆
            Eq ((words32ToBytes vecBuf₁).At c0VecBufBase) ⋆ R) ∧
          st₁ = st.set 0 (BitVec.ofNat 32 ph') ∧ polyA₁ = polyA ∧ vecBuf₁ = vecBuf ∧
          st'.ms.data.regs = d.regs) ∧
        st'.leak = [] ++ [.fetch 0x084#32 2, .store c0StackBase .W32, .fetch 0x086#32 2, .jalr ra])
      ⟨⟨d, Int64.ofNat 0x084⟩, []⟩ := by
  bct_step ⟨.SW .x12 ⟨.x2, .int64 0⟩⟩; rw [hx2, hx12]
  refine words32_store32_sep_cont (ws := st) (base := c0StackBase) (i := 0)
    (by omega) (by omega) (by decide) (by decide) (by ecancel) fun dm1 hdm1 => ?_
  bct_step ⟨.JALR .x0 .x1 (.int64 0)⟩; rw [hx1]
  simp only [even_and_not1 ra heven, even_jalr_done ra heven, Kraken.Effects.All]
  refine .done _ ⟨rfl, ⟨st.set 0 (BitVec.ofNat 32 ph'), polyA, vecBuf,
    by simp [hst], hp, hv, by ecancel, rfl, rfl, rfl, rfl⟩, rfl⟩

/-! ## 2. Zero-Kraken-TCB `CoreIoExec` Control-Flow Theorems -/

/-- **Boot Theorem (`c0_boot_exec`):** `_start` (`0x000..0x020`) initializes `Core0RegInv` and
zeros `st[0..1]` (`phase = 0`), landing at `.L_cmd_loop` (`pc = 0x020`) with zero IO ops. -/
theorem c0_boot_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st₀ polyA₀ vecBuf₀ : List (BitVec 32)}
    (hs₀ : Core0SramState c₀ sh₀ st₀ polyA₀ vecBuf₀) (hpc : c₀.pc = 0x000#32) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak c0BootLeak).length →
        CoreIoExec 0 c₀ sh₀ clks c₁ sh₁ [] (fetchPcsOfLeak c0BootLeak)) ∧
      Core0SramState c₁ sh₁ ((st₀.set 0 0#32).set 1 0#32) polyA₀ vecBuf₀ ∧
      Core0RegInv c₁.regs ∧ c₁.pc = 0x020#32 ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  have hstL := hs₀.2.2.2.1; have hpL := hs₀.2.2.2.2.1; have hvL := hs₀.2.2.2.2.2.1
  obtain ⟨c₁, sh₁, st₁, polyA₁, vecBuf₁, rf₁, hExec, hs₁, hpc₁, hregs, _, _,
      ⟨hstEq, hpEq, hvEq, hx2, hx3, hx4, hx8, hx9⟩, hf, he, hfe⟩ :=
    c0_lift_subr (lo := 0x000) (hi := 0x020) (pc₀ := 0x000) (ra := 0x020#32)
      (fun rf st₁ polyA₁ vecBuf₁ =>
        st₁ = (st₀.set 0 0#32).set 1 0#32 ∧ polyA₁ = polyA₀ ∧ vecBuf₁ = vecBuf₀ ∧
        rf.get .x2 = c0StackBase ∧ rf.get .x3 = c0Q ∧
        rf.get .x4 = c0QInv ∧ rf.get .x8 = c0RodataBase ∧ rf.get .x9 = c0Mask16)
      (by decide) (by decide) (by decide) (by decide) c0Boot_pure hs₀ hpc
      (fun d R _ hmem => c0_boot_ct d st₀ polyA₀ vecBuf₀ R hstL hpL hvL hmem)
  subst hstEq; subst hpEq; subst hvEq
  exact ⟨c₁, sh₁, hExec, hs₁,
    ⟨by rw [show c₁.regs.X2 = c₁.regs.get .x2 from rfl, hregs .x2 (by decide), hx2],
     by rw [show c₁.regs.X3 = c₁.regs.get .x3 from rfl, hregs .x3 (by decide), hx3],
     by rw [show c₁.regs.X4 = c₁.regs.get .x4 from rfl, hregs .x4 (by decide), hx4],
     by rw [show c₁.regs.X8 = c₁.regs.get .x8 from rfl, hregs .x8 (by decide), hx8],
     by rw [show c₁.regs.X9 = c₁.regs.get .x9 from rfl, hregs .x9 (by decide), hx9]⟩,
    hpc₁, hf, he, hfe⟩

/-- Fixed PC trace of `.L_cmd_loop` dispatch (`0x020..0x044`), identical for all 16 commands. -/
def c0DispatchPcs : List (BitVec 32) :=
  [ 0x020#32, 0x024#32, 0x026#32, 0x028#32, 0x02c#32, 0x030#32
  , 0x034#32, 0x038#32, 0x03c#32, 0x040#32, 0x042#32 ]

/-- **Command Dispatch Theorem (`c0_dispatch_exec`):**
at `.L_cmd_loop` (`pc = 0x020`), pops `cmd` from `FIFO0`, bounds-checks `cmd % 16`, looks up
`.L_cmd_jtbl` via sign-extended `lh`, preserves `Core0RegInv` and all SRAM regions, and jumps
to `c0CmdTarget (cmd.toNat % 16)` with exact PC trace `c0DispatchPcs`. -/
theorem c0_dispatch_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st polyA vecBuf : List (BitVec 32)} {cmd : BitVec 32} {rest : List (BitVec 32)}
    (hs₀ : Core0SramState c₀ sh₀ st polyA vecBuf) (hreg₀ : Core0RegInv c₀.regs)
    (hpc : c₀.pc = 0x020#32)
    (hf0 : (sh₀.fifos.get ⟨0, by decide⟩).entries = cmd :: rest) :
    let fifosPop := sh₀.fifos.set ⟨0, by decide⟩ (sh₀.fifos.get ⟨0, by decide⟩).pop.2
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = 11 →
        CoreIoExec 0 c₀ sh₀ clks c₁ sh₁ [.fifoPop ⟨0, by decide⟩ cmd] c0DispatchPcs) ∧
      Core0SramState c₁ sh₁ st polyA vecBuf ∧
      Core0RegInv c₁.regs ∧ c₁.pc = BitVec.ofNat 32 (c0CmdTarget (cmd.toNat % 16)) ∧
      sh₁.fifos = fifosPop ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  dsimp only
  have hstL := hs₀.2.2.2.1; have hpL := hs₀.2.2.2.2.1; have hvL := hs₀.2.2.2.2.2.1
  let k := cmd.toNat % 16
  have hk : k < 16 := Nat.mod_lt _ (by decide)
  obtain ⟨d0, hdec0, hsz0, hop0, hwf0⟩ := c0_bioDecode_spec hs₀.2.2.1 0x020 4
    (.ADDI .x10 .x16 (.int64 0)) (Or.inr rfl) (by decide) (by decide) (by decide)
  rw [← hpc] at hdec0
  let cPop : BioCoreState := { setBioScratch c₀ .x10 cmd with pc := 0x024#32 }
  let shPop : BioSharedState :=
    { sh₀ with fifos := sh₀.fifos.set ⟨0, by decide⟩ (sh₀.fifos.get ⟨0, by decide⟩).pop.2 }
  have hPop : ∀ clk : BitVec 30, CoreIoExec 0 c₀ sh₀ [clk] cPop shPop
      [.fifoPop ⟨0, by decide⟩ cmd] [0x020#32] := fun clk => by
    have h := c0_step_fifoPop (fid := ⟨0, by decide⟩) (rd := .x10) (isAdd := false) clk
      hs₀.1 hs₀.2.1 hdec0 hwf0 (by simpa [fifoReg] using hop0) (by decide) (by decide) hf0
    rw [hpc, hsz0, show ((0x020#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 =
      0x024#32 by decide] at h
    exact h
  have hsPop : Core0SramState cPop shPop st polyA vecBuf :=
    ⟨hs₀.1, hs₀.2.1, hs₀.2.2.1, hstL, hpL, hvL,
     hs₀.2.2.2.2.2.2.1, hs₀.2.2.2.2.2.2.2.1, hs₀.2.2.2.2.2.2.2.2⟩
  obtain ⟨cA, shA, stA, polyAA, vecBufA, rfA, hA, hsA, hpcA, hregA, _, _,
      ⟨hstA, hpA, hvA, hAx7, hApres⟩, hfA, heA, hfeA⟩ :=
    c0_lift_subr (lo := 0x024) (hi := 0x034) (pc₀ := 0x024) (ra := 0x034#32)
      (fun rf st₁ polyA₁ vecBuf₁ =>
        st₁ = st ∧ polyA₁ = polyA ∧ vecBuf₁ = vecBuf ∧
        rf.get .x7 = 0x0b34#32 + BitVec.ofNat 32 (2 * k) ∧
        ∀ r : Reg, r ≠ .x7 → r ≠ .x10 → rf.get r = cPop.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide) c0DispatchA_pure hsPop rfl
      (fun d R hregs hmem => by
        rw [← hregs]
        exact c0_dispatchA_ct d st polyA vecBuf R cmd hstL hpL hvL
          (by rw [hregs, cPop.toScratchRegFile_get_lt16 (by decide)]; rfl) hmem)
  rw [hstA, hpA, hvA] at hsA
  obtain ⟨c₁, sh₁, st₁, polyA₁, vecBuf₁, rf₁, hB, hs₁, hpc₁, hreg₁, _, _,
      ⟨hst1, hp1, hv1, hBpres⟩, hf₁, he₁, hfe₁⟩ :=
    c0_lift_subr (lo := 0x034) (hi := 0x044) (pc₀ := 0x034) (ra := BitVec.ofNat 32 (c0CmdTarget k))
      (fun rf st₁ polyA₁ vecBuf₁ =>
        st₁ = st ∧ polyA₁ = polyA ∧ vecBuf₁ = vecBuf ∧
        ∀ r : Reg, r ≠ .x7 → r ≠ .x10 → rf.get r = cA.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide) c0DispatchB_pure hsA hpcA
      (fun d R hregs hmem => by
        rw [← hregs]
        exact c0_dispatchB_ct d st polyA vecBuf R k hk hstL hpL hvL
          (by rw [hregs, cA.toScratchRegFile_get_lt16 (by decide), hregA .x7 (by decide),
            hAx7]) hmem)
  rw [hst1, hp1, hv1] at hs₁
  refine ⟨c₁, sh₁, fun clks hcl => ?_, hs₁, ?_, hpc₁, hf₁.trans hfA, he₁.trans heA, hfe₁.trans hfeA⟩
  · match clks, hcl with
    | [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10], _ =>
      simpa [c0DispatchPcs, fetchPcsOfLeak] using
        ((hPop k0).trans (hA [k1, k2, k3, k4, k5] rfl)).trans (hB [k6, k7, k8, k9, k10] rfl)
  · have hrc : ∀ r : Reg, r.toNat < 16 → r ≠ .x7 → r ≠ .x10 → c₁.regs.get r = c₀.regs.get r :=
      fun r hr h7 h10 => by
        rw [hreg₁ r hr, hBpres r h7 h10, cA.toScratchRegFile_get_lt16 hr, hregA r hr,
          hApres r h7 h10, cPop.toScratchRegFile_get_lt16 hr]
        cases r <;> first | rfl | exact absurd rfl h10 | exact absurd hr (by decide)
    exact ⟨by
      change c₁.regs.get .x2 =
        _; rw [hrc .x2 (by decide) (by decide) (by decide)]; exact hreg₀.1,
     by change c₁.regs.get .x3 =
       _; rw [hrc .x3 (by decide) (by decide) (by decide)]; exact hreg₀.2.1,
     by change c₁.regs.get .x4 =
       _; rw [hrc .x4 (by decide) (by decide) (by decide)]; exact hreg₀.2.2.1,
     by change c₁.regs.get .x8 =
       _; rw [hrc .x8 (by decide) (by decide) (by decide)]; exact hreg₀.2.2.2.1,
     by change c₁.regs.get .x9 =
       _; rw [hrc .x9 (by decide) (by decide) (by decide)]; exact hreg₀.2.2.2.2⟩

/-- **Fail-Closed Halt Theorem (`c0_halt_exec`):**
`.L_cmd_halt` (`0x044..0x04a`, target of `cmd ∈ {0, 6, 15}`) zeroes `a3` (`x13 := 0`) and
traps cleanly on `0x0000`, emitting `[.halt]` and PCs `[0x044#32, 0x048#32]`. -/
theorem c0_halt_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st polyA vecBuf : List (BitVec 32)}
    (hs₀ : Core0SramState c₀ sh₀ st polyA vecBuf) (hpc : c₀.pc = 0x044#32) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = 2 →
        CoreIoExec 0 c₀ sh₀ clks c₁ sh₁ [.halt] [0x044#32, 0x048#32]) ∧
      c₁.trapped = true ∧ c₁.regs.X13 = 0#32 ∧ c₁.pc = 0x048#32 ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  have hstL := hs₀.2.2.2.1; have hpL := hs₀.2.2.2.2.1; have hvL := hs₀.2.2.2.2.2.1
  obtain ⟨cMid, shMid, _, _, _, rfMid, hPre, hsMid, hpcMid, hregs, _, _, hx13, hf, he, hfe⟩ :=
    c0_lift_subr (lo := 0x044) (hi := 0x048) (pc₀ := 0x044) (ra := 0x048#32)
      (fun rf _ _ _ => rf.get .x13 = 0#32)
      (by decide) (by decide) (by decide) (by decide) c0HaltPre_pure hs₀ hpc
      (fun d R _ hmem => c0_haltPre_ct d st polyA vecBuf R hstL hpL hvL hmem)
  have hdecNone : bioDecode (bioFetchHalf 0 shMid (cMid.pc &&& ~~~1#32))
      (bioFetchWord32 0 shMid (cMid.pc &&& ~~~1#32)) = none := by
    rw [hpcMid, c0_bioFetchHalf_eq hsMid.2.2.1 0x048 (by decide) (by decide),
      c0_bioFetchWord32_eq hsMid.2.2.1 0x048 (by decide) (by decide)]
    decide
  refine ⟨{ cMid with trapped := true }, shMid, fun clks hcl => ?_, rfl,
    by rw [show cMid.regs.X13 = cMid.regs.get .x13 from rfl, hregs .x13 (by decide), hx13],
    hpcMid, hf, he, hfe⟩
  match clks, hcl with
  | [clk1, clk2], _ =>
    have h1 := hPre [clk1] rfl
    have h2 := coreIoExec_halt_trap (cid := 0) clk2 hsMid.1 hsMid.2.1 hdecNone
    rw [hpcMid] at h2
    simpa [fetchPcsOfLeak, hpcMid] using h1.trans h2

/-- **FIFO0-Empty Wait Theorem (`c0_wait_fifo_empty_exec`):**
`.L_wait_fifo_empty` (`0x04c..0x058`) sets `eventMask := 0x01000000`, waits on `x30`
(FIFO0 empty event bit 24), and jumps back to `.L_cmd_loop` (`pc = 0x020`). -/
theorem c0_wait_fifo_empty_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st polyA vecBuf : List (BitVec 32)}
    (hs₀ : Core0SramState c₀ sh₀ st polyA vecBuf) (hreg₀ : Core0RegInv c₀.regs)
    (hpc : c₀.pc = 0x04c#32)
    (hready : (0x01000000#32 &&& sh₀.aggregatedEvents) ≠ 0#32) :
    let pcs := [0x04c#32, 0x050#32, 0x054#32, 0x056#32]
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = 4 →
        CoreIoExec 0 c₀ sh₀ clks c₁ sh₁ [.evWait 0x01000000#32 sh₀.aggregatedEvents] pcs) ∧
      Core0SramState c₁ sh₁ st polyA vecBuf ∧
      Core0RegInv c₁.regs ∧ c₁.pc = 0x020#32 ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  dsimp only
  have hstL := hs₀.2.2.2.1; have hpL := hs₀.2.2.2.2.1; have hvL := hs₀.2.2.2.2.2.1
  obtain ⟨c1, sh1, st1, polyA1, vecBuf1, rf1, h1, hs1, hpc1, hreg1, _, _,
      ⟨hst1, hp1, hv1, hx10, hpres1⟩, hf1, he1, hfe1⟩ :=
    c0_lift_subr (lo := 0x04c) (hi := 0x050) (pc₀ := 0x04c) (ra := 0x050#32)
      (fun rf st₁ polyA₁ vecBuf₁ =>
        st₁ = st ∧ polyA₁ = polyA ∧ vecBuf₁ = vecBuf ∧
        rf.get .x10 = 0x01000000#32 ∧ ∀ r : Reg, r ≠ .x10 → rf.get r = c₀.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide) c0WaitPre_pure hs₀ hpc
      (fun d R hregs hmem => by
        rw [← hregs]; exact c0_waitPre_ct d st polyA vecBuf R hstL hpL hvL hmem)
  rw [hst1, hp1, hv1] at hs1
  have hAgg1 : sh1.aggregatedEvents = sh₀.aggregatedEvents := by
    unfold BioSharedState.aggregatedEvents; rw [hf1, he1, hfe1]
  obtain ⟨d2, hdec2, hsz2, hop2, hwf2⟩ := c0_bioDecode_spec hs1.2.2.1 0x050 4
    (.ADDI .x27 .x10 (.int64 0)) (Or.inr rfl) (by decide) (by decide) (by decide)
  rw [← hpc1] at hdec2
  let c2 : BioCoreState := { c1 with pc := 0x054#32, eventMask := 0x01000000#32 }
  have h2 : ∀ clk, CoreIoExec 0 c1 sh1 [clk] c2 sh1 [] [0x050#32] := fun clk => by
    have h := c0_step_setEvMask (rs := .x10) (isAdd := false) clk
      hs1.1 hs1.2.1 hdec2 hwf2 (by simpa using hop2) (by decide)
    have hget : getBioScratch c1 .x10 = 0x01000000#32 := by
      change c1.regs.get .x10 = _; rw [hreg1 .x10 (by decide), hx10]
    rw [hpc1, hsz2, hget, show ((0x050#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 =
      0x054#32 by decide] at h
    exact h
  obtain ⟨d3, hdec3, hsz3, hop3, hwf3⟩ := c0_bioDecode_spec hs1.2.2.1 0x054 2
    (.ADD .x10 .x0 .x30) (Or.inl rfl) (by decide) (by decide) (by decide)
  let c3 : BioCoreState := { setBioScratch c2 .x10 sh₀.aggregatedEvents with pc := 0x056#32 }
  have h3 : ∀ clk, CoreIoExec 0 c2 sh1 [clk] c3 sh1
      [.evWait 0x01000000#32 sh₀.aggregatedEvents] [0x054#32] := fun clk => by
    have h := c0_step_evWait (c := c2) (sh := sh1) (rd := .x10) (isAdd := true) clk
      hs1.1 hs1.2.1 hdec3 hwf3 (by simpa using hop3) (by decide) (by decide)
      (Or.inr (by change (0x01000000#32 &&& sh1.aggregatedEvents) ≠ 0#32; rw [hAgg1]; exact hready))
    dsimp only at h
    rw [hsz3, hAgg1, show ((0x054#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 =
      0x056#32 by decide] at h
    exact h
  have hs3 : Core0SramState c3 sh1 st polyA vecBuf :=
    ⟨hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2.1, hs1.2.2.2.2.1, hs1.2.2.2.2.2.1,
     hs1.2.2.2.2.2.2.1, hs1.2.2.2.2.2.2.2.1, hs1.2.2.2.2.2.2.2.2⟩
  obtain ⟨c4, sh4, st4, polyA4, vecBuf4, rf4, h4, hs4, hpc4, hreg4, _, _,
      ⟨hst4, hp4, hv4, hrf4⟩, hf4, he4, hfe4⟩ :=
    c0_lift_subr (lo := 0x056) (hi := 0x058) (pc₀ := 0x056) (ra := 0x020#32)
      (fun rf st₁ polyA₁ vecBuf₁ =>
        st₁ = st ∧ polyA₁ = polyA ∧ vecBuf₁ = vecBuf ∧ rf = c3.toScratchRegFile)
      (by decide) (by decide) (by decide) (by decide) c0WaitJmp_pure hs3 rfl
      (fun d R hregs hmem => by
        rw [← hregs]; exact c0_waitJmp_ct d st polyA vecBuf R hstL hpL hvL hmem)
  rw [hst4, hp4, hv4] at hs4
  refine ⟨c4, sh4, fun clks hcl => ?_, hs4, ?_, hpc4, hf4.trans hf1, he4.trans he1, hfe4.trans hfe1⟩
  · match clks, hcl with
    | [k1, k2, k3, k4], _ =>
      simpa [fetchPcsOfLeak] using ((h1 [k1] rfl).trans (h2 k2)).trans ((h3 k3).trans (h4 [k4] rfl))
  · have hrc : ∀ r : Reg, r.toNat < 16 → r ≠ .x10 → c4.regs.get r = c₀.regs.get r :=
      fun r hr h10 => by
        rw [hreg4 r hr, hrf4, c3.toScratchRegFile_get_lt16 hr]
        have hc3 : c3.regs.get r = c1.regs.get r := by
          cases r <;> first | rfl | exact absurd rfl h10 | exact absurd hr (by decide)
        rw [hc3, hreg1 r hr, hpres1 r h10, c₀.toScratchRegFile_get_lt16 hr]
    exact ⟨by change c4.regs.get .x2 = _; rw [hrc .x2 (by decide) (by decide)]; exact hreg₀.1,
     by change c4.regs.get .x3 = _; rw [hrc .x3 (by decide) (by decide)]; exact hreg₀.2.1,
     by change c4.regs.get .x4 = _; rw [hrc .x4 (by decide) (by decide)]; exact hreg₀.2.2.1,
     by change c4.regs.get .x8 = _; rw [hrc .x8 (by decide) (by decide)]; exact hreg₀.2.2.2.1,
     by change c4.regs.get .x9 = _; rw [hrc .x9 (by decide) (by decide)]; exact hreg₀.2.2.2.2⟩

/-- Fixed 14-instruction PC trace of `.L_do_barrier` (`0x060..0x088`). -/
def c0BarrierPcs : List (BitVec 32) :=
  [ 0x060#32, 0x062#32, 0x064#32, 0x068#32, 0x06a#32, 0x06c#32, 0x070#32
  , 0x074#32, 0x078#32, 0x07a#32, 0x07c#32, 0x080#32, 0x084#32, 0x086#32 ]

/-- **3-Core Alternating-Phase Barrier Theorem (`c0_do_barrier_exec`):**
`.L_do_barrier` (`0x060..0x088`) reads `phase = st[0] ∈ {0, 3}`, sets `eventMask := 2 << phase`,
waits on `x30`, clears `7 << (phase ^ 3)`, sets `4 << phase`, stores `st[0] := phase ^ 3`,
preserves `Core0RegInv`, `polyA`, `vecBuf`, and returns to `ra`! -/
theorem c0_do_barrier_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st polyA vecBuf : List (BitVec 32)} {phase : Nat} {ra : BitVec 32}
    (hs₀ : Core0SramState c₀ sh₀ st polyA vecBuf) (hreg₀ : Core0RegInv c₀.regs)
    (hpc : c₀.pc = 0x060#32) (hx1 : c₀.regs.X1 = ra) (heven : ra.getLsbD 0 = false)
    (hph : phase = 0 ∨ phase = 3)
    (hst0 : st[0]'(by rw [hs₀.2.2.2.1]; decide) = BitVec.ofNat 32 phase)
    (hready : ((BitVec.ofNat 32 (2 <<< phase)) &&& sh₀.aggregatedEvents) ≠ 0#32) :
    let ph' := phase ^^^ 3
    let mWait := BitVec.ofNat 32 (2 <<< phase)
    let mClr := BitVec.ofNat 24 (7 <<< ph')
    let mSet := BitVec.ofNat 24 (4 <<< phase)
    let ops : List BioIoOp := [.evWait mWait sh₀.aggregatedEvents, .evClr mClr, .evSet mSet]
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = 14 →
        CoreIoExec 0 c₀ sh₀ clks c₁ sh₁ ops c0BarrierPcs) ∧
      Core0SramState c₁ sh₁ (st.set 0 (BitVec.ofNat 32 ph')) polyA vecBuf ∧
      Core0RegInv c₁.regs ∧ c₁.pc = ra ∧
      sh₁.fifos = sh₀.fifos ∧
      sh₁.eventBits = (sh₀.eventBits &&& ~~~mClr) ||| mSet ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  dsimp only
  have hstL := hs₀.2.2.2.1; have hpL := hs₀.2.2.2.2.1; have hvL := hs₀.2.2.2.2.2.1
  have hEx7 : (BitVec.ofNat 32 (7 <<< (phase ^^^ 3))).extractLsb' 0 24 =
      BitVec.ofNat 24 (7 <<< (phase ^^^ 3)) := by rcases hph with rfl | rfl <;> decide
  have hEx4 : (BitVec.ofNat 32 (4 <<< phase)).extractLsb' 0 24 =
      BitVec.ofNat 24 (4 <<< phase) := by rcases hph with rfl | rfl <;> decide
  obtain ⟨cA, shA, stA, polyAA, vecBufA, rfA, hA, hsA, hpcA, hregA, _, _,
      ⟨hstA, hpA, hvA, hAx10, hAx11, hApres⟩, hfA, heA, hfeA⟩ :=
    c0_lift_subr (lo := 0x060) (hi := 0x068) (pc₀ := 0x060) (ra := 0x068#32)
      (fun rf st₁ polyA₁ vecBuf₁ =>
        st₁ = st ∧ polyA₁ = polyA ∧ vecBuf₁ = vecBuf ∧
        rf.get .x10 = BitVec.ofNat 32 phase ∧ rf.get .x11 = BitVec.ofNat 32 (2 <<< phase) ∧
        ∀ r : Reg, r ≠ .x10 → r ≠ .x11 → rf.get r = c₀.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide) c0BarA_pure hs₀ hpc
      (fun d R hregs hmem => by
        rw [← hregs]
        exact c0_barA_ct d st polyA vecBuf R phase hstL hpL hvL hph hst0
          (by rw [hregs, c₀.toScratchRegFile_get_lt16 (by decide)]; exact hreg₀.1) hmem)
  rw [hstA, hpA, hvA] at hsA
  have hAggA : shA.aggregatedEvents = sh₀.aggregatedEvents := by
    unfold BioSharedState.aggregatedEvents; rw [hfA, heA, hfeA]
  obtain ⟨d1, hdec1, hsz1, hop1, hwf1⟩ := c0_bioDecode_spec hsA.2.2.1 0x068 2
    (.ADD .x27 .x0 .x11) (Or.inl rfl) (by decide) (by decide) (by decide)
  rw [← hpcA] at hdec1
  let c1 : BioCoreState := { cA with pc := 0x06a#32, eventMask := BitVec.ofNat 32 (2 <<< phase) }
  have h1 : ∀ clk, CoreIoExec 0 cA shA [clk] c1 shA [] [0x068#32] := fun clk => by
    have h := c0_step_setEvMask (rs := .x11) (isAdd := true) clk
      hsA.1 hsA.2.1 hdec1 hwf1 (by simpa using hop1) (by decide)
    have hg : getBioScratch cA .x11 = BitVec.ofNat 32 (2 <<< phase) := by
      change cA.regs.get .x11 = _; rw [hregA .x11 (by decide), hAx11]
    rw [hpcA, hsz1, hg, show ((0x068#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 =
      0x06a#32 by decide] at h
    exact h
  obtain ⟨d2, hdec2, hsz2, hop2, hwf2⟩ := c0_bioDecode_spec hsA.2.2.1 0x06a 2
    (.ADD .x12 .x0 .x30) (Or.inl rfl) (by decide) (by decide) (by decide)
  let c2 : BioCoreState := { setBioScratch c1 .x12 sh₀.aggregatedEvents with pc := 0x06c#32 }
  have h2 : ∀ clk, CoreIoExec 0 c1 shA [clk] c2 shA
      [.evWait (BitVec.ofNat 32 (2 <<< phase)) sh₀.aggregatedEvents] [0x06a#32] := fun clk => by
    have h := c0_step_evWait (c := c1) (sh := shA) (rd := .x12) (isAdd := true) clk
      hsA.1 hsA.2.1 hdec2 hwf2 (by simpa using hop2) (by decide) (by decide)
      (Or.inr (by change (BitVec.ofNat 32 (2 <<< phase) &&& shA.aggregatedEvents) ≠ 0#32
                  rw [hAggA]; exact hready))
    dsimp only at h
    rw [hsz2, hAggA, show ((0x06a#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 =
      0x06c#32 by decide] at h
    exact h
  have hs2 : Core0SramState c2 shA st polyA vecBuf :=
    ⟨hsA.1, hsA.2.1, hsA.2.2.1, hsA.2.2.2.1, hsA.2.2.2.2.1, hsA.2.2.2.2.2.1,
     hsA.2.2.2.2.2.2.1, hsA.2.2.2.2.2.2.2.1, hsA.2.2.2.2.2.2.2.2⟩
  have h2x10 : c2.toScratchRegFile.get .x10 = BitVec.ofNat 32 phase := by
    rw [c2.toScratchRegFile_get_lt16 (by decide)]
    change cA.regs.get .x10 = _; rw [hregA .x10 (by decide), hAx10]
  obtain ⟨cB, shB, stB, polyAB, vecBufB, rfB, hB, hsB, hpcB, hregB, _, _,
      ⟨hstB, hpB, hvB, hBx12, hBx11, hBpres⟩, hfB, heB, hfeB⟩ :=
    c0_lift_subr (lo := 0x06c) (hi := 0x078) (pc₀ := 0x06c) (ra := 0x078#32)
      (fun rf st₁ polyA₁ vecBuf₁ =>
        st₁ = st ∧ polyA₁ = polyA ∧ vecBuf₁ = vecBuf ∧
        rf.get .x12 = BitVec.ofNat 32 (phase ^^^ 3) ∧
        rf.get .x11 = BitVec.ofNat 32 (7 <<< (phase ^^^ 3)) ∧
        ∀ r : Reg, r ≠ .x11 → r ≠ .x12 → rf.get r = c2.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide) c0BarB_pure hs2 rfl
      (fun d R hregs hmem => by
        rw [← hregs]
        exact c0_barB_ct d st polyA vecBuf R phase hstL hpL hvL hph (hregs ▸ h2x10) hmem)
  rw [hstB, hpB, hvB] at hsB
  obtain ⟨d3, hdec3, hsz3, hop3, hwf3⟩ := c0_bioDecode_spec hsB.2.2.1 0x078 2
    (.ADD .x29 .x0 .x11) (Or.inl rfl) (by decide) (by decide) (by decide)
  rw [← hpcB] at hdec3
  let c3 : BioCoreState := { cB with pc := 0x07a#32 }
  let sh3 : BioSharedState :=
    { shB with eventBits := shB.eventBits &&& ~~~BitVec.ofNat 24 (7 <<< (phase ^^^ 3)) }
  have h3 : ∀ clk, CoreIoExec 0 cB shB [clk] c3 sh3
      [.evClr (BitVec.ofNat 24 (7 <<< (phase ^^^ 3)))] [0x078#32] := fun clk => by
    have h := c0_step_evClr (rs := .x11) (isAdd := true) clk
      hsB.1 hsB.2.1 hdec3 hwf3 (by simpa using hop3) (by decide)
    have hg : (getBioScratch cB .x11).extractLsb' 0 24 = BitVec.ofNat 24 (7 <<< (phase ^^^ 3)) := by
      change (cB.regs.get .x11).extractLsb' 0 24 = _; rw [hregB .x11 (by decide), hBx11, hEx7]
    dsimp only at h
    rw [hpcB, hsz3, hg, show ((0x078#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 =
      0x07a#32 by decide] at h
    exact h
  have hs3 : Core0SramState c3 sh3 st polyA vecBuf :=
    ⟨hsB.1, hsB.2.1, hsB.2.2.1, hsB.2.2.2.1, hsB.2.2.2.2.1, hsB.2.2.2.2.2.1,
     hsB.2.2.2.2.2.2.1, hsB.2.2.2.2.2.2.2.1, hsB.2.2.2.2.2.2.2.2⟩
  have h3x10 : c3.toScratchRegFile.get .x10 = BitVec.ofNat 32 phase := by
    rw [c3.toScratchRegFile_get_lt16 (by decide)]
    change cB.regs.get .x10 = _
    rw [hregB .x10 (by decide), hBpres .x10 (by decide) (by decide), h2x10]
  obtain ⟨cC, shC, stC, polyAC, vecBufC, rfC, hC, hsC, hpcC, hregC, _, _,
      ⟨hstC, hpC, hvC, hCx11, hCpres⟩, hfC, heC, hfeC⟩ :=
    c0_lift_subr (lo := 0x07a) (hi := 0x080) (pc₀ := 0x07a) (ra := 0x080#32)
      (fun rf st₁ polyA₁ vecBuf₁ =>
        st₁ = st ∧ polyA₁ = polyA ∧ vecBuf₁ = vecBuf ∧
        rf.get .x11 = BitVec.ofNat 32 (4 <<< phase) ∧
        ∀ r : Reg, r ≠ .x11 → rf.get r = c3.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide) c0BarC_pure hs3 rfl
      (fun d R hregs hmem => by
        rw [← hregs]
        exact c0_barC_ct d st polyA vecBuf R phase hstL hpL hvL hph (hregs ▸ h3x10) hmem)
  rw [hstC, hpC, hvC] at hsC
  obtain ⟨d4, hdec4, hsz4, hop4, hwf4⟩ := c0_bioDecode_spec hsC.2.2.1 0x080 4
    (.ADDI .x28 .x11 (.int64 0)) (Or.inr rfl) (by decide) (by decide) (by decide)
  rw [← hpcC] at hdec4
  let c4 : BioCoreState := { cC with pc := 0x084#32 }
  let sh4 : BioSharedState :=
    { shC with eventBits := shC.eventBits ||| BitVec.ofNat 24 (4 <<< phase) }
  have h4 : ∀ clk, CoreIoExec 0 cC shC [clk] c4 sh4
      [.evSet (BitVec.ofNat 24 (4 <<< phase))] [0x080#32] := fun clk => by
    have h := c0_step_evSet (rs := .x11) (isAdd := false) clk
      hsC.1 hsC.2.1 hdec4 hwf4 (by simpa using hop4) (by decide)
    have hg : (getBioScratch cC .x11).extractLsb' 0 24 = BitVec.ofNat 24 (4 <<< phase) := by
      change (cC.regs.get .x11).extractLsb' 0 24 = _; rw [hregC .x11 (by decide), hCx11, hEx4]
    dsimp only at h
    rw [hpcC, hsz4, hg, show ((0x080#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 =
      0x084#32 by decide] at h
    exact h
  have hs4 : Core0SramState c4 sh4 st polyA vecBuf :=
    ⟨hsC.1, hsC.2.1, hsC.2.2.1, hsC.2.2.2.1, hsC.2.2.2.2.1, hsC.2.2.2.2.2.1,
     hsC.2.2.2.2.2.2.1, hsC.2.2.2.2.2.2.2.1, hsC.2.2.2.2.2.2.2.2⟩
  have h4pres : ∀ r : Reg, r.toNat < 16 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
      c4.toScratchRegFile.get r = c₀.regs.get r := fun r hr h10 h11 h12 => by
    rw [c4.toScratchRegFile_get_lt16 hr]
    change cC.regs.get r = _
    rw [hregC r hr, hCpres r h11, c3.toScratchRegFile_get_lt16 hr]
    change cB.regs.get r = _
    rw [hregB r hr, hBpres r h11 h12, c2.toScratchRegFile_get_lt16 hr]
    have hc2 : c2.regs.get r = cA.regs.get r := by
      cases r <;> first | rfl | exact absurd rfl h12 | exact absurd hr (by decide)
    rw [hc2, hregA r hr, hApres r h10 h11, c₀.toScratchRegFile_get_lt16 hr]
  have h4x12 : c4.toScratchRegFile.get .x12 = BitVec.ofNat 32 (phase ^^^ 3) := by
    rw [c4.toScratchRegFile_get_lt16 (by decide)]
    change cC.regs.get .x12 = _
    rw [hregC .x12 (by decide), hCpres .x12 (by decide), c3.toScratchRegFile_get_lt16 (by decide)]
    change cB.regs.get .x12 = _; rw [hregB .x12 (by decide), hBx12]
  obtain ⟨cD, shD, stD, polyAD, vecBufD, rfD, hD, hsD, hpcD, hregD, _, _,
      ⟨hstD, hpD, hvD, hrfD⟩, hfD, heD, hfeD⟩ :=
    c0_lift_subr (lo := 0x084) (hi := 0x088) (pc₀ := 0x084) (ra := ra)
      (fun rf st₁ polyA₁ vecBuf₁ =>
        st₁ = st.set 0 (BitVec.ofNat 32 (phase ^^^ 3)) ∧ polyA₁ = polyA ∧ vecBuf₁ = vecBuf ∧
        rf = c4.toScratchRegFile)
      (by decide) (by decide) (by decide) (by decide) c0BarD_pure hs4 rfl
      (fun d R hregs hmem => by
        rw [← hregs]
        exact c0_barD_ct d st polyA vecBuf R (phase ^^^ 3) ra hstL hpL hvL heven
          (by rw [hregs, h4pres .x1 (by decide) (by decide) (by decide) (by decide)]; exact hx1)
          (by rw [hregs, h4pres .x2 (by decide) (by decide) (by decide) (by decide)]; exact hreg₀.1)
          (hregs ▸ h4x12) hmem)
  rw [hstD, hpD, hvD] at hsD
  refine ⟨cD, shD, fun clks hcl => ?_, hsD, ?_, hpcD,
    by rw [hfD, hfC, hfB, hfA],
    by rw [heD]; change (shC.eventBits ||| _) = _; rw [heC]; change ((shB.eventBits &&& _) ||| _) =
      _; rw [heB, heA],
    by rw [hfeD, hfeC, hfeB, hfeA]⟩
  · match clks, hcl with
    | [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13], _ =>
      have s1 := (hA [k0, k1, k2] rfl).trans ((h1 k3).trans (h2 k4))
      have s2 := (hB [k5, k6, k7] rfl).trans (h3 k8)
      have s3 := (hC [k9, k10] rfl).trans ((h4 k11).trans (hD [k12, k13] rfl))
      simpa [c0BarrierPcs, fetchPcsOfLeak] using s1.trans (s2.trans s3)
  · have hrc : ∀ r : Reg, r.toNat < 16 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
        cD.regs.get r = c₀.regs.get r := fun r hr h10 h11 h12 => by
      rw [hregD r hr, hrfD, h4pres r hr h10 h11 h12]
    exact ⟨by
      change cD.regs.get .x2 =
        _; rw [hrc .x2 (by decide) (by decide) (by decide) (by decide)]; exact hreg₀.1,
     by change cD.regs.get .x3 =
       _; rw [hrc .x3 (by decide) (by decide) (by decide) (by decide)]; exact hreg₀.2.1,
     by change cD.regs.get .x4 =
       _; rw [hrc .x4 (by decide) (by decide) (by decide) (by decide)]; exact hreg₀.2.2.1,
     by change cD.regs.get .x8 =
       _; rw [hrc .x8 (by decide) (by decide) (by decide) (by decide)]; exact hreg₀.2.2.2.1,
     by change cD.regs.get .x9 =
       _; rw [hrc .x9 (by decide) (by decide) (by decide) (by decide)]; exact hreg₀.2.2.2.2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
