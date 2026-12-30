/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS.SubrMulCsub
import Kraken.RISCV.Regs

/-!
# `CtReach` Subroutine Spec: `csub_N_9` (`0x04e0..0x0644`, `OnlineS.SubrCsub`)

Proves exact `Kraken.RISCV.CT.byteStepCT` (`CtProfile.bao1x`) functional correctness and
secret-independent straight-line leakage trace for `csub_N_9` (89 words, 0 branches), computing
`csubN (evalWords32 [t0, t1, t2, s0, s1, gp, tp, x26, a5])` in-register (scratch `240..271(sp)`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. `csub_N_9` Word Specs & Linear Certificate (`312..400`, 89 words) -/

noncomputable def csubNMemWordSpecs (idx : Nat) (sreg : Reg) : List WordSpec :=
  [ .w32 ⟨.LW .x14 { base := .x12, offset := .int64 (Int64.ofNat (4 * idx)) }⟩
  , .w32 ⟨.SLTU .x13 sreg .x14⟩
  , .w32 ⟨.SUB .x10 sreg .x14⟩
  , .w32 ⟨.SLTU .x14 .x10 .x27⟩
  , .w32 ⟨.SUB .x10 .x10 .x27⟩
  , .w32 ⟨.ADD .x27 .x13 .x14⟩
  , .w32 ⟨.SW .x10 { base := .x11, offset := .int64 (Int64.ofNat (4 * idx)) }⟩ ]

noncomputable def csubNFfWordSpecs (idx : Nat) (sreg : Reg) : List WordSpec :=
  [ .w32 ⟨.ADDI .x14 .x0 (.int64 (-1))⟩
  , .w32 ⟨.SLTU .x13 sreg .x14⟩
  , .w32 ⟨.SUB .x10 sreg .x14⟩
  , .w32 ⟨.SLTU .x14 .x10 .x27⟩
  , .w32 ⟨.SUB .x10 .x10 .x27⟩
  , .w32 ⟨.ADD .x27 .x13 .x14⟩
  , .w32 ⟨.SW .x10 { base := .x11, offset := .int64 (Int64.ofNat (4 * idx)) }⟩ ]

noncomputable def csubNZeroWordSpecs (idx : Nat) (sreg : Reg) : List WordSpec :=
  [ .w32 ⟨.SLTU .x14 sreg .x27⟩
  , .w32 ⟨.SUB .x10 sreg .x27⟩
  , .w32 ⟨.ADDI .x27 .x14 (.int64 0)⟩
  , .w32 ⟨.SW .x10 { base := .x11, offset := .int64 (Int64.ofNat (4 * idx)) }⟩ ]

noncomputable def cselNRegWordSpecs (idx : Nat) (sreg : Reg) : List WordSpec :=
  [ if idx == 5 then
      .w16 ⟨.LW .x14 { base := .x11, offset := .int64 20 }⟩ ⟨.ADDI .x0 .x0 (.int64 0)⟩
    else
      .w32 ⟨.LW .x14 { base := .x11, offset := .int64 (Int64.ofNat (4 * idx)) }⟩
  , .w32 ⟨.XOR .x14 .x14 sreg⟩
  , .w32 ⟨.AND .x14 .x14 .x27⟩
  , .w32 ⟨.XOR sreg sreg .x14⟩ ]

noncomputable def csub_N_9_specs : List WordSpec :=
  [ .w32 ⟨.LW .x14 { base := .x12, offset := .int64 0 }⟩
  , .w32 ⟨.SLTU .x27 .x5 .x14⟩
  , .w32 ⟨.SUB .x10 .x5 .x14⟩
  , .w32 ⟨.SW .x10 { base := .x11, offset := .int64 0 }⟩ ] ++
  csubNMemWordSpecs 1 .x6 ++
  csubNMemWordSpecs 2 .x7 ++
  csubNMemWordSpecs 3 .x8 ++
  csubNFfWordSpecs 4 .x9 ++
  csubNFfWordSpecs 5 .x3 ++
  csubNZeroWordSpecs 6 .x4 ++
  csubNFfWordSpecs 7 .x26 ++
  [ .w32 ⟨.SUB .x10 .x15 .x27⟩
  , .w32 ⟨.SRAI .x27 .x10 31⟩
  , .w32 ⟨.XORI .x27 .x27 (.int64 (-1))⟩
  , .w32 ⟨.XOR .x10 .x10 .x15⟩
  , .w32 ⟨.AND .x10 .x10 .x27⟩
  , .w32 ⟨.XOR .x15 .x15 .x10⟩ ] ++
  cselNRegWordSpecs 0 .x5 ++
  cselNRegWordSpecs 1 .x6 ++
  cselNRegWordSpecs 2 .x7 ++
  cselNRegWordSpecs 3 .x8 ++
  cselNRegWordSpecs 4 .x9 ++
  cselNRegWordSpecs 5 .x3 ++
  cselNRegWordSpecs 6 .x4 ++
  cselNRegWordSpecs 7 .x26 ++
  [ .w32 ⟨.JALR .x0 .x1 (.int64 0)⟩ ]

theorem csub_N_9_words_ok : checkWordSpecs 312 csub_N_9_specs = true := by decide +kernel

/-! ## 2. Generic Step Lemmas (`CSUB_N_MEM`, `CSUB_N_FF`, `CSEL_N_REG`) -/

noncomputable def csubNMemLeak (sw idx : Nat) : LeakTrace 32 :=
  [ .fetch (BitVec.ofNat 32 (4 * sw)) 4
  , .load (0x0d90#32 + BitVec.ofNat 32 (4 * idx)) .W32
  , .fetch (BitVec.ofNat 32 (4 * (sw + 1))) 4
  , .fetch (BitVec.ofNat 32 (4 * (sw + 2))) 4
  , .fetch (BitVec.ofNat 32 (4 * (sw + 3))) 4
  , .fetch (BitVec.ofNat 32 (4 * (sw + 4))) 4
  , .fetch (BitVec.ofNat 32 (4 * (sw + 5))) 4
  , .fetch (BitVec.ofNat 32 (4 * (sw + 6))) 4
  , .store (0x0ed0#32 + BitVec.ofNat 32 (4 * (60 + idx))) .W32 ]

noncomputable def csubNFfLeak (sw idx : Nat) : LeakTrace 32 :=
  [ .fetch (BitVec.ofNat 32 (4 * sw)) 4
  , .fetch (BitVec.ofNat 32 (4 * (sw + 1))) 4
  , .fetch (BitVec.ofNat 32 (4 * (sw + 2))) 4
  , .fetch (BitVec.ofNat 32 (4 * (sw + 3))) 4
  , .fetch (BitVec.ofNat 32 (4 * (sw + 4))) 4
  , .fetch (BitVec.ofNat 32 (4 * (sw + 5))) 4
  , .fetch (BitVec.ofNat 32 (4 * (sw + 6))) 4
  , .store (0x0ed0#32 + BitVec.ofNat 32 (4 * (60 + idx))) .W32 ]

noncomputable def cselNRegLeak (sw idx : Nat) : LeakTrace 32 :=
  (if idx == 5 then
    [ .fetch (BitVec.ofNat 32 (4 * sw)) 2
    , .load (0x0ed0#32 + BitVec.ofNat 32 (4 * (60 + idx))) .W32
    , .fetch (BitVec.ofNat 32 (4 * sw + 2)) 2 ]
  else
    [ .fetch (BitVec.ofNat 32 (4 * sw)) 4
    , .load (0x0ed0#32 + BitVec.ofNat 32 (4 * (60 + idx))) .W32 ]) ++
  [ .fetch (BitVec.ofNat 32 (4 * (sw + 1))) 4
  , .fetch (BitVec.ofNat 32 (4 * (sw + 2))) 4
  , .fetch (BitVec.ofNat 32 (4 * (sw + 3))) 4 ]

theorem ct_csub_n_mem {sw idx : Nat} {sreg : Reg}
    {regs : RegFile 32} {st : Fin 76 → BitVec 32} {csrs : CsrFile 32}
    (hlo : 2 ≤ sw) (hhi : sw + 7 ≤ 853) (hidx : idx < 8)
    (hsreg : sreg ≠ .x10 ∧ sreg ≠ .x13 ∧ sreg ≠ .x14 ∧ sreg ≠ .x27)
    (hSpecs : checkWordSpecs sw (csubNMemWordSpecs idx sreg) = true)
    (ha1 : regs.get .x11 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 60))
    (ha2 : regs.get .x12 = 0x0d90#32 + BitVec.ofNat 32 (4 * 0))
    (hbin : (regs.get .x27).toNat ≤ 1) :
    let y := onlineSRodataWords[idx]'(by simp [onlineSRodataWords]; exact hidx)
    ∃ (regs' : RegFile 32) (d bout : BitVec 32),
      CtReach onlineSComputeImg 0x0008#32
        ⟨⟨regs, mkOnlineSMem st, csrs⟩, Int64.ofNat (4 * sw)⟩
        ⟨⟨regs', mkOnlineSMem (stackSet st ⟨60 + idx, by omega⟩ d), csrs⟩,
          Int64.ofNat (4 * (sw + 7))⟩
        (csubNMemLeak sw idx) ∧
      (∀ r : Reg, r ≠ .x10 → r ≠ .x13 → r ≠ .x14 → r ≠ .x27 → regs'.get r = regs.get r) ∧
      regs'.get .x27 = bout ∧
      d.toNat + y.toNat + (regs.get .x27).toNat = (regs.get sreg).toNat + 2 ^ 32 * bout.toNat ∧
      bout.toNat ≤ 1 := by
  have hfd : ∀ (i : Nat) (hi : i < 7) (ins : Instr),
      (csubNMemWordSpecs idx sreg)[i]'(by simp [csubNMemWordSpecs]; omega) = .w32 ins →
      fetchDecode Config.rv32imc onlineSComputeImg 0x0008#32 (Int64.ofNat (4 * (sw + i))) =
        some (4, ins) := fun i hi ins hsp =>
    fetchDecode_compute_of_w32 hSpecs (i := i) (by simp [csubNMemWordSpecs]; omega) hsp
      (by omega) (by omega)
  let y := onlineSRodataWords[idx]'(by simp [onlineSRodataWords]; exact hidx)
  let x := regs.get sreg
  let bin := regs.get .x27
  let b1 : BitVec 32 := if x.ult y then 1#32 else 0#32
  let d1 := x - y
  let b2 : BitVec 32 := if d1.ult bin then 1#32 else 0#32
  let d := d1 - bin
  let bout := b1 + b2
  have s0 := ct_step_lw_rodata (regs := regs) (st := st) (csrs := csrs) (pc := 4 * sw) (sz := 4)
    (idx := ⟨idx, hidx⟩) (by omega) (by simpa using hfd 0 (by omega) _ rfl)
    (by rw [ha2]; simpa using rodataAddr_add 0 idx (by omega))
  let r1 := regs.set .x14 y
  have s1 := ct_step_alu3 (d := ⟨r1, mkOnlineSMem st, csrs⟩) (v := b1) (by omega)
    (hfd 1 (by omega) _ rfl)
    (Or.inr (Or.inr (Or.inl ⟨sreg, .x14, rfl, by
      rw [RegFile.get_set_of_ne _ hsreg.2.2.1.symm, RegFile.get_set_same _ (by decide)]⟩)))
  let r2 := r1.set .x13 b1
  have s2 := ct_step_alu3 (d := ⟨r2, mkOnlineSMem st, csrs⟩) (v := d1) (by omega)
    (hfd 2 (by omega) _ rfl)
    (Or.inr (Or.inl ⟨sreg, .x14, rfl, by
      rw [RegFile.get_set_of_ne _ hsreg.2.1.symm, RegFile.get_set_of_ne _ hsreg.2.2.1.symm,
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]⟩))
  let r3 := r2.set .x10 d1
  have s3 := ct_step_alu3 (d := ⟨r3, mkOnlineSMem st, csrs⟩) (v := b2) (by omega)
    (hfd 3 (by omega) _ rfl)
    (Or.inr (Or.inr (Or.inl ⟨.x10, .x27, rfl, by
      rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]⟩)))
  let r4 := r3.set .x14 b2
  have s4 := ct_step_alu3 (d := ⟨r4, mkOnlineSMem st, csrs⟩) (v := d) (by omega)
    (hfd 4 (by omega) _ rfl)
    (Or.inr (Or.inl ⟨.x10, .x27, rfl, by
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]⟩))
  let r5 := r4.set .x10 d
  have s5 := ct_step_alu3 (d := ⟨r5, mkOnlineSMem st, csrs⟩) (v := bout) (by omega)
    (hfd 5 (by omega) _ rfl)
    (Or.inl ⟨.x13, .x14, rfl, by
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]⟩)
  let r6 := r5.set .x27 bout
  have s6 := ct_step_sw_stack (regs := r6) (st := st) (csrs := csrs) (idx := ⟨60 + idx, by omega⟩)
    (by omega) (hfd 6 (by omega) _ rfl)
    (by
      dsimp only [r6, r5, r4, r3, r2, r1]
      repeat (rw [RegFile.get_set_of_ne _ (by decide)])
      rw [ha1]; exact stackAddr_add 60 idx (by omega))
  have hr6_10 : r6.get .x10 = d := by
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
  rw [hr6_10] at s6
  have ⟨hEq, hBle⟩ := u32_sbb_borrow_spec x y bin hbin
  refine ⟨r6, d, bout, ?_, fun r h10 h13 h14 h27 => ?_, RegFile.get_set_same _ (by decide) _,
    hEq, hBle⟩
  · rw [show 4 * sw + 4 = 4 * (sw + 1) by omega] at s0
    rw [show 4 * (sw + 1) + 4 = 4 * (sw + 2) by omega] at s1
    rw [show 4 * (sw + 2) + 4 = 4 * (sw + 3) by omega] at s2
    rw [show 4 * (sw + 3) + 4 = 4 * (sw + 4) by omega] at s3
    rw [show 4 * (sw + 4) + 4 = 4 * (sw + 5) by omega] at s4
    rw [show 4 * (sw + 5) + 4 = 4 * (sw + 6) by omega] at s5
    rw [show 4 * (sw + 6) + 4 = 4 * (sw + 7) by omega] at s6
    simpa [csubNMemLeak, List.append_assoc] using
      (((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6
  · dsimp only [r6, r5, r4, r3, r2, r1]
    rw [RegFile.get_set_of_ne _ h27.symm, RegFile.get_set_of_ne _ h10.symm,
      RegFile.get_set_of_ne _ h14.symm, RegFile.get_set_of_ne _ h10.symm,
      RegFile.get_set_of_ne _ h13.symm, RegFile.get_set_of_ne _ h14.symm]

theorem ct_csub_n_ff {sw idx : Nat} {sreg : Reg}
    {regs : RegFile 32} {st : Fin 76 → BitVec 32} {csrs : CsrFile 32}
    (hlo : 2 ≤ sw) (hhi : sw + 7 ≤ 853) (hidx : idx < 8)
    (hsreg : sreg ≠ .x10 ∧ sreg ≠ .x13 ∧ sreg ≠ .x14 ∧ sreg ≠ .x27)
    (hSpecs : checkWordSpecs sw (csubNFfWordSpecs idx sreg) = true)
    (ha1 : regs.get .x11 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 60))
    (hbin : (regs.get .x27).toNat ≤ 1) :
    ∃ (regs' : RegFile 32) (d bout : BitVec 32),
      CtReach onlineSComputeImg 0x0008#32
        ⟨⟨regs, mkOnlineSMem st, csrs⟩, Int64.ofNat (4 * sw)⟩
        ⟨⟨regs', mkOnlineSMem (stackSet st ⟨60 + idx, by omega⟩ d), csrs⟩,
          Int64.ofNat (4 * (sw + 7))⟩
        (csubNFfLeak sw idx) ∧
      (∀ r : Reg, r ≠ .x10 → r ≠ .x13 → r ≠ .x14 → r ≠ .x27 → regs'.get r = regs.get r) ∧
      regs'.get .x27 = bout ∧
      d.toNat + (0xffffffff#32 : BitVec 32).toNat + (regs.get .x27).toNat =
        (regs.get sreg).toNat + 2 ^ 32 * bout.toNat ∧
      bout.toNat ≤ 1 := by
  have hfd : ∀ (i : Nat) (hi : i < 7) (ins : Instr),
      (csubNFfWordSpecs idx sreg)[i]'(by simp [csubNFfWordSpecs]; omega) = .w32 ins →
      fetchDecode Config.rv32imc onlineSComputeImg 0x0008#32 (Int64.ofNat (4 * (sw + i))) =
        some (4, ins) := fun i hi ins hsp =>
    fetchDecode_compute_of_w32 hSpecs (i := i) (by simp [csubNFfWordSpecs]; omega) hsp
      (by omega) (by omega)
  let y : BitVec 32 := 0xffffffff#32
  let x := regs.get sreg
  let bin := regs.get .x27
  let b1 : BitVec 32 := if x.ult y then 1#32 else 0#32
  let d1 := x - y
  let b2 : BitVec 32 := if d1.ult bin then 1#32 else 0#32
  let d := d1 - bin
  let bout := b1 + b2
  have s0 := ct_step_imm (d := ⟨regs, mkOnlineSMem st, csrs⟩) (pc := 4 * sw) (sz := 4) (v := y)
    (by omega) (by simpa using hfd 0 (by omega) _ rfl)
    (Or.inl ⟨.x0, -1, rfl, by
      rw [show regs.get .x0 = 0#32 from rfl]; decide⟩)
  let r1 := regs.set .x14 y
  have s1 := ct_step_alu3 (d := ⟨r1, mkOnlineSMem st, csrs⟩) (v := b1) (by omega)
    (hfd 1 (by omega) _ rfl)
    (Or.inr (Or.inr (Or.inl ⟨sreg, .x14, rfl, by
      rw [RegFile.get_set_of_ne _ hsreg.2.2.1.symm, RegFile.get_set_same _ (by decide)]⟩)))
  let r2 := r1.set .x13 b1
  have s2 := ct_step_alu3 (d := ⟨r2, mkOnlineSMem st, csrs⟩) (v := d1) (by omega)
    (hfd 2 (by omega) _ rfl)
    (Or.inr (Or.inl ⟨sreg, .x14, rfl, by
      rw [RegFile.get_set_of_ne _ hsreg.2.1.symm, RegFile.get_set_of_ne _ hsreg.2.2.1.symm,
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]⟩))
  let r3 := r2.set .x10 d1
  have s3 := ct_step_alu3 (d := ⟨r3, mkOnlineSMem st, csrs⟩) (v := b2) (by omega)
    (hfd 3 (by omega) _ rfl)
    (Or.inr (Or.inr (Or.inl ⟨.x10, .x27, rfl, by
      rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]⟩)))
  let r4 := r3.set .x14 b2
  have s4 := ct_step_alu3 (d := ⟨r4, mkOnlineSMem st, csrs⟩) (v := d) (by omega)
    (hfd 4 (by omega) _ rfl)
    (Or.inr (Or.inl ⟨.x10, .x27, rfl, by
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]⟩))
  let r5 := r4.set .x10 d
  have s5 := ct_step_alu3 (d := ⟨r5, mkOnlineSMem st, csrs⟩) (v := bout) (by omega)
    (hfd 5 (by omega) _ rfl)
    (Or.inl ⟨.x13, .x14, rfl, by
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]⟩)
  let r6 := r5.set .x27 bout
  have s6 := ct_step_sw_stack (regs := r6) (st := st) (csrs := csrs) (idx := ⟨60 + idx, by omega⟩)
    (by omega) (hfd 6 (by omega) _ rfl)
    (by
      dsimp only [r6, r5, r4, r3, r2, r1]
      repeat (rw [RegFile.get_set_of_ne _ (by decide)])
      rw [ha1]; exact stackAddr_add 60 idx (by omega))
  have hr6_10 : r6.get .x10 = d := by
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
  rw [hr6_10] at s6
  have ⟨hEq, hBle⟩ := u32_sbb_borrow_spec x y bin hbin
  refine ⟨r6, d, bout, ?_, fun r h10 h13 h14 h27 => ?_, RegFile.get_set_same _ (by decide) _,
    hEq, hBle⟩
  · rw [show 4 * sw + 4 = 4 * (sw + 1) by omega] at s0
    rw [show 4 * (sw + 1) + 4 = 4 * (sw + 2) by omega] at s1
    rw [show 4 * (sw + 2) + 4 = 4 * (sw + 3) by omega] at s2
    rw [show 4 * (sw + 3) + 4 = 4 * (sw + 4) by omega] at s3
    rw [show 4 * (sw + 4) + 4 = 4 * (sw + 5) by omega] at s4
    rw [show 4 * (sw + 5) + 4 = 4 * (sw + 6) by omega] at s5
    rw [show 4 * (sw + 6) + 4 = 4 * (sw + 7) by omega] at s6
    simpa [csubNFfLeak, List.append_assoc] using
      (((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6
  · dsimp only [r6, r5, r4, r3, r2, r1]
    rw [RegFile.get_set_of_ne _ h27.symm, RegFile.get_set_of_ne _ h10.symm,
      RegFile.get_set_of_ne _ h14.symm, RegFile.get_set_of_ne _ h10.symm,
      RegFile.get_set_of_ne _ h13.symm, RegFile.get_set_of_ne _ h14.symm]

theorem ct_csel_n_reg {sw idx : Nat} {sreg : Reg}
    {regs : RegFile 32} {st : Fin 76 → BitVec 32} {csrs : CsrFile 32}
    (hlo : 2 ≤ sw) (hhi : sw + 4 ≤ 853) (hidx : idx < 8)
    (hsreg : sreg ≠ .x0 ∧ sreg ≠ .x14 ∧ sreg ≠ .x27)
    (hSpecs : checkWordSpecs sw (cselNRegWordSpecs idx sreg) = true)
    (ha1 : regs.get .x11 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 60)) :
    let t := st ⟨60 + idx, by omega⟩
    let s := regs.get sreg
    let m := regs.get .x27
    ∃ regs' : RegFile 32,
      CtReach onlineSComputeImg 0x0008#32
        ⟨⟨regs, mkOnlineSMem st, csrs⟩, Int64.ofNat (4 * sw)⟩
        ⟨⟨regs', mkOnlineSMem st, csrs⟩, Int64.ofNat (4 * (sw + 4))⟩
        (cselNRegLeak sw idx) ∧
      (∀ r : Reg, r ≠ .x14 → r ≠ sreg → regs'.get r = regs.get r) ∧
      regs'.get sreg = s ^^^ ((t ^^^ s) &&& m) := by
  have hfd : ∀ (i : Nat) (hi : i = 1 ∨ i = 2 ∨ i = 3) (ins : Instr),
      (cselNRegWordSpecs idx sreg)[i]'(by simp [cselNRegWordSpecs]; omega) = .w32 ins →
      fetchDecode Config.rv32imc onlineSComputeImg 0x0008#32 (Int64.ofNat (4 * (sw + i))) =
        some (4, ins) := fun i hi ins hsp =>
    fetchDecode_compute_of_w32 hSpecs (i := i) (by simp [cselNRegWordSpecs]; omega) hsp
      (by omega) (by omega)
  let t := st ⟨60 + idx, by omega⟩
  let s := regs.get sreg
  let m := regs.get .x27
  have s0 : CtReach onlineSComputeImg 0x0008#32
      ⟨⟨regs, mkOnlineSMem st, csrs⟩, Int64.ofNat (4 * sw)⟩
      ⟨⟨regs.set .x14 t, mkOnlineSMem st, csrs⟩, Int64.ofNat (4 * (sw + 1))⟩
      (if idx == 5 then
        [ .fetch (BitVec.ofNat 32 (4 * sw)) 2
        , .load (0x0ed0#32 + BitVec.ofNat 32 (4 * (60 + idx))) .W32
        , .fetch (BitVec.ofNat 32 (4 * sw + 2)) 2 ]
      else
        [ .fetch (BitVec.ofNat 32 (4 * sw)) 4
        , .load (0x0ed0#32 + BitVec.ofNat 32 (4 * (60 + idx))) .W32 ]) := by
    by_cases h5 : idx = 5
    · subst h5
      simp only [beq_self_eq_true, ↓reduceIte]
      have h16 := fetchDecode_compute_of_w16 hSpecs (i := 0) (by simp [cselNRegWordSpecs])
        (loIns := ⟨.LW .x14 { base := .x11, offset := .int64 20 }⟩)
        (hiIns := ⟨.ADDI .x0 .x0 (.int64 0)⟩) rfl (by omega) (by omega)
      have sa := ct_step_lw_stack (regs := regs) (st := st) (csrs := csrs) (pc := 4 * sw) (sz := 2)
        (idx := ⟨60 + 5, by decide⟩) (by omega) (by simpa using h16.1) (by rw [ha1]; decide)
      have sb := ct_step_imm (d := ⟨regs.set .x14 t, mkOnlineSMem st, csrs⟩) (pc := 4 * sw + 2)
        (sz := 2) (v := 0#32) (by omega) (by simpa using h16.2) (Or.inl ⟨.x0, 0, rfl, rfl⟩)
      have hset0 : (regs.set .x14 t).set .x0 0#32 = regs.set .x14 t := rfl
      rw [hset0, show 4 * sw + 2 + 2 = 4 * (sw + 1) by omega] at sb
      simpa [List.append_assoc] using sa.trans sb
    · have hne5 : (idx == 5) = false := beq_false_of_ne h5
      simp only [hne5, Bool.false_eq_true, ↓reduceIte]
      have h32 := fetchDecode_compute_of_w32 hSpecs (i := 0) (by simp [cselNRegWordSpecs])
        (ins := ⟨.LW .x14 { base := .x11, offset := .int64 (Int64.ofNat (4 * idx)) }⟩)
        (by simp [cselNRegWordSpecs, hne5]) (by omega) (by omega)
      have h32' : fetchDecode Config.rv32imc onlineSComputeImg 0x0008#32 (Int64.ofNat (4 * sw)) =
          some (4, ⟨.LW .x14 { base := .x11, offset := .int64 (Int64.ofNat (4 * idx)) }⟩) := by
        rwa [Nat.add_zero] at h32
      have sa := ct_step_lw_stack (regs := regs) (st := st) (csrs := csrs) (pc := 4 * sw) (sz := 4)
        (idx := ⟨60 + idx, by omega⟩) (by omega) h32'
        (by rw [ha1]; exact stackAddr_add 60 idx (by omega))
      simpa [show 4 * sw + 4 = 4 * (sw + 1) by omega] using sa
  let r1 := regs.set .x14 t
  have s1 := ct_step_alu3 (d := ⟨r1, mkOnlineSMem st, csrs⟩) (v := t ^^^ s) (by omega)
    (hfd 1 (Or.inl rfl) _ rfl)
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x14, sreg, rfl, by
      rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ hsreg.2.1.symm]⟩))))
  let r2 := r1.set .x14 (t ^^^ s)
  have s2 := ct_step_alu3 (d := ⟨r2, mkOnlineSMem st, csrs⟩) (v := (t ^^^ s) &&& m) (by omega)
    (hfd 2 (Or.inr (Or.inl rfl)) _ rfl)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x14, .x27, rfl, by
      rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide)]⟩)))))
  let r3 := r2.set .x14 ((t ^^^ s) &&& m)
  have s3 := ct_step_alu3 (d := ⟨r3, mkOnlineSMem st, csrs⟩) (v := s ^^^ ((t ^^^ s) &&& m))
    (by omega) (hfd 3 (Or.inr (Or.inr rfl)) _ rfl)
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨sreg, .x14, rfl, by
      rw [RegFile.get_set_of_ne _ hsreg.2.1.symm, RegFile.get_set_of_ne _ hsreg.2.1.symm,
        RegFile.get_set_of_ne _ hsreg.2.1.symm, RegFile.get_set_same _ (by decide)]⟩))))
  let r4 := r3.set sreg (s ^^^ ((t ^^^ s) &&& m))
  refine ⟨r4, ?_, fun r h14 hs => ?_, RegFile.get_set_same _ hsreg.1 _⟩
  · rw [show 4 * (sw + 1) + 4 = 4 * (sw + 2) by omega] at s1
    rw [show 4 * (sw + 2) + 4 = 4 * (sw + 3) by omega] at s2
    rw [show 4 * (sw + 3) + 4 = 4 * (sw + 4) by omega] at s3
    simpa [cselNRegLeak, List.append_assoc] using ((s0.trans s1).trans s2).trans s3
  · dsimp only [r4, r3, r2, r1]
    rw [RegFile.get_set_of_ne _ hs.symm, RegFile.get_set_of_ne _ h14.symm,
      RegFile.get_set_of_ne _ h14.symm, RegFile.get_set_of_ne _ h14.symm]

/-! ## 3. Full `csub_N_9` (`0x04e0..0x0644`) Specification -/

/-- Exact public straight-line leak trace of `csub_N_9` (`0x04e0..0x0644`, 0 branches). -/
noncomputable def csub_N_9_leak (ra : BitVec 32) : LeakTrace 32 :=
  [ .fetch 0x4e0#32 4, .load 0x0d90#32 .W32
  , .fetch 0x4e4#32 4, .fetch 0x4e8#32 4
  , .fetch 0x4ec#32 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * 60)) .W32 ] ++
  csubNMemLeak 316 1 ++ csubNMemLeak 323 2 ++ csubNMemLeak 330 3 ++
  csubNFfLeak 337 4 ++ csubNFfLeak 344 5 ++
  [ .fetch 0x57c#32 4, .fetch 0x580#32 4, .fetch 0x584#32 4
  , .fetch 0x588#32 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * 66)) .W32 ] ++
  csubNFfLeak 355 7 ++
  [ .fetch 0x5a8#32 4, .fetch 0x5ac#32 4, .fetch 0x5b0#32 4
  , .fetch 0x5b4#32 4, .fetch 0x5b8#32 4, .fetch 0x5bc#32 4 ] ++
  cselNRegLeak 368 0 ++ cselNRegLeak 372 1 ++ cselNRegLeak 376 2 ++ cselNRegLeak 380 3 ++
  cselNRegLeak 384 4 ++ cselNRegLeak 388 5 ++ cselNRegLeak 392 6 ++ cselNRegLeak 396 7 ++
  [ .fetch 0x640#32 4, .jalr ra ]

private theorem csub_N_9_8limb_eq {r0 r1 r2 r3 r4 r5 r6 r7 d0 d1 d2 d3 d4 d5 d6 d7
    b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 32}
    (h0 : d0.toNat + (0xfc632551#32 : BitVec 32).toNat = r0.toNat + 2 ^ 32 * b0.toNat)
    (h1 : d1.toNat + (0xf3b9cac2#32 : BitVec 32).toNat + b0.toNat = r1.toNat + 2 ^ 32 * b1.toNat)
    (h2 : d2.toNat + (0xa7179e84#32 : BitVec 32).toNat + b1.toNat = r2.toNat + 2 ^ 32 * b2.toNat)
    (h3 : d3.toNat + (0xbce6faad#32 : BitVec 32).toNat + b2.toNat = r3.toNat + 2 ^ 32 * b3.toNat)
    (h4 : d4.toNat + (0xffffffff#32 : BitVec 32).toNat + b3.toNat = r4.toNat + 2 ^ 32 * b4.toNat)
    (h5 : d5.toNat + (0xffffffff#32 : BitVec 32).toNat + b4.toNat = r5.toNat + 2 ^ 32 * b5.toNat)
    (h6 : d6.toNat + b5.toNat = r6.toNat + 2 ^ 32 * b6.toNat)
    (h7 : d7.toNat + (0xffffffff#32 : BitVec 32).toNat + b6.toNat = r7.toNat + 2 ^ 32 * b7.toNat) :
    evalWords32 [d0, d1, d2, d3, d4, d5, d6, d7] + n256 =
      evalWords32 [r0, r1, r2, r3, r4, r5, r6, r7] + 2 ^ 256 * b7.toNat := by
  rw [n256_8limbs_formula]
  have hL : evalWords32 [d0, d1, d2, d3] +
      evalWords32 [0xfc632551#32, 0xf3b9cac2#32, 0xa7179e84#32, 0xbce6faad#32] =
      evalWords32 [r0, r1, r2, r3] + 2 ^ 128 * b3.toNat := by
    simp only [evalWords32_cons, evalWords32_nil]; grind
  have hH : evalWords32 [d4, d5, d6, d7] +
      evalWords32 [0xffffffff#32, 0xffffffff#32, 0x00000000#32, 0xffffffff#32] + b3.toNat =
      evalWords32 [r4, r5, r6, r7] + 2 ^ 128 * b7.toNat := by
    simp only [evalWords32_cons, evalWords32_nil]; grind
  rw [evalWords32_split4 d0 d1 d2 d3 d4 d5 d6 d7,
    evalWords32_split4 r0 r1 r2 r3 r4 r5 r6 r7,
    evalWords32_split4 0xfc632551#32 0xf3b9cac2#32 0xa7179e84#32 0xbce6faad#32
      0xffffffff#32 0xffffffff#32 0x00000000#32 0xffffffff#32]
  grind

/-- **Headline (`csub_N_9` Specification, `0x04e0..0x0644`):**
Straight-line constant-time 9-limb conditional subtraction of `n256` on
`(t0, t1, t2, s0, s1, gp, tp, x26, a5)`, using scratch `240..271(sp)` (slots `60..67`),
preserving `ra`, `sp`, `a1`, `a2`, and all stack slots outside `60..67`. -/
theorem csub_N_9_spec {ra : BitVec 32}
    {regs : RegFile 32} {st : Fin 76 → BitVec 32} {csrs : CsrFile 32}
    (hra : regs.get .x1 = ra) (hraEven : ra.toNat % 2 = 0)
    (ha1 : regs.get .x11 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 60))
    (ha2 : regs.get .x12 = 0x0d90#32 + BitVec.ofNat 32 (4 * 0))
    (ha5 : (regs.get .x15).toNat < 2 ^ 31) :
    ∃ (regs' : RegFile 32) (st' : Fin 76 → BitVec 32),
      CtReach onlineSComputeImg 0x0008#32
        ⟨⟨regs, mkOnlineSMem st, csrs⟩, Int64.ofNat 0x04e0⟩
        ⟨⟨regs', mkOnlineSMem st', csrs⟩, Int64.ofBitVec (ra.zeroExtend 64)⟩
        (csub_N_9_leak ra) ∧
      (∀ r : Reg, r ∈ ([.x1, .x2, .x11, .x12] : List Reg) → regs'.get r = regs.get r) ∧
      (∀ i : Fin 76, ¬(60 ≤ i.val ∧ i.val < 68) → st' i = st i) ∧
      evalWords32 [regs'.get .x5, regs'.get .x6, regs'.get .x7, regs'.get .x8,
        regs'.get .x9, regs'.get .x3, regs'.get .x4, regs'.get .x26, regs'.get .x15] =
      csubN (evalWords32 [regs.get .x5, regs.get .x6, regs.get .x7, regs.get .x8,
        regs.get .x9, regs.get .x3, regs.get .x4, regs.get .x26, regs.get .x15]) := by
  have hS := csub_N_9_words_ok
  unfold csub_N_9_specs at hS
  simp only [List.append_assoc] at hS
  -- Split word specs into blocks
  have hB0 := checkWordSpecs_append_left hS
  have hR1 := checkWordSpecs_append_right_eq hS (sw' := 316) rfl
  have hB1 := checkWordSpecs_append_left hR1
  have hR2 := checkWordSpecs_append_right_eq hR1 (sw' := 323) (by simp [csubNMemWordSpecs])
  have hB2 := checkWordSpecs_append_left hR2
  have hR3 := checkWordSpecs_append_right_eq hR2 (sw' := 330) (by simp [csubNMemWordSpecs])
  have hB3 := checkWordSpecs_append_left hR3
  have hR4 := checkWordSpecs_append_right_eq hR3 (sw' := 337) (by simp [csubNMemWordSpecs])
  have hB4 := checkWordSpecs_append_left hR4
  have hR5 := checkWordSpecs_append_right_eq hR4 (sw' := 344) (by simp [csubNFfWordSpecs])
  have hB5 := checkWordSpecs_append_left hR5
  have hR6 := checkWordSpecs_append_right_eq hR5 (sw' := 351) (by simp [csubNFfWordSpecs])
  have hB6 := checkWordSpecs_append_left hR6
  have hR7 := checkWordSpecs_append_right_eq hR6 (sw' := 355) (by simp [csubNZeroWordSpecs])
  have hB7 := checkWordSpecs_append_left hR7
  have hRm := checkWordSpecs_append_right_eq hR7 (sw' := 362) (by simp [csubNFfWordSpecs])
  have hBm := checkWordSpecs_append_left hRm
  have hRc0 := checkWordSpecs_append_right_eq hRm (sw' := 368) rfl
  have hC0 := checkWordSpecs_append_left hRc0
  have hRc1 := checkWordSpecs_append_right_eq hRc0 (sw' := 372) (by simp [cselNRegWordSpecs])
  have hC1 := checkWordSpecs_append_left hRc1
  have hRc2 := checkWordSpecs_append_right_eq hRc1 (sw' := 376) (by simp [cselNRegWordSpecs])
  have hC2 := checkWordSpecs_append_left hRc2
  have hRc3 := checkWordSpecs_append_right_eq hRc2 (sw' := 380) (by simp [cselNRegWordSpecs])
  have hC3 := checkWordSpecs_append_left hRc3
  have hRc4 := checkWordSpecs_append_right_eq hRc3 (sw' := 384) (by simp [cselNRegWordSpecs])
  have hC4 := checkWordSpecs_append_left hRc4
  have hRc5 := checkWordSpecs_append_right_eq hRc4 (sw' := 388) (by simp [cselNRegWordSpecs])
  have hC5 := checkWordSpecs_append_left hRc5
  have hRc6 := checkWordSpecs_append_right_eq hRc5 (sw' := 392) (by simp [cselNRegWordSpecs])
  have hC6 := checkWordSpecs_append_left hRc6
  have hRc7 := checkWordSpecs_append_right_eq hRc6 (sw' := 396) (by simp [cselNRegWordSpecs])
  have hC7 := checkWordSpecs_append_left hRc7
  have hRetS := checkWordSpecs_append_right_eq hRc7 (sw' := 400) (by simp [cselNRegWordSpecs])
  -- Limb 0 (312..315)
  let b0 : BitVec 32 := if (regs.get .x5).ult 0xfc632551#32 then 1#32 else 0#32
  let d0 := regs.get .x5 - 0xfc632551#32
  have s0a := ct_step_lw_rodata (regs := regs) (st := st) (csrs := csrs) (idx := ⟨0, by decide⟩)
    (by omega) (fetchDecode_compute_of_w32 hB0 (i := 0) (by decide) rfl (by omega) (by omega))
    (by rw [ha2]; decide)
  let r0a := regs.set .x14 0xfc632551#32
  have s0b := ct_step_alu3 (d := ⟨r0a, mkOnlineSMem st, csrs⟩) (v := b0) (by omega)
    (fetchDecode_compute_of_w32 hB0 (i := 1) (by decide) rfl (by omega) (by omega))
    (Or.inr (Or.inr (Or.inl ⟨.x5, .x14, rfl, by
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]⟩)))
  let r0b := r0a.set .x27 b0
  have s0c := ct_step_alu3 (d := ⟨r0b, mkOnlineSMem st, csrs⟩) (v := d0) (by omega)
    (fetchDecode_compute_of_w32 hB0 (i := 2) (by decide) rfl (by omega) (by omega))
    (Or.inr (Or.inl ⟨.x5, .x14, rfl, by
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]⟩))
  let r0 := r0b.set .x10 d0
  have s0d := ct_step_sw_stack (regs := r0) (st := st) (csrs := csrs) (idx := ⟨60, by decide⟩)
    (by omega) (fetchDecode_compute_of_w32 hB0 (i := 3) (by decide) rfl (by omega) (by omega))
    (by
      dsimp only [r0, r0b, r0a]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), ha1]
      decide)
  rw [RegFile.get_set_same _ (by decide)] at s0d
  let st0 := stackSet st ⟨60, by decide⟩ d0
  have ⟨hm0, hb0⟩ := u32_sub_borrow_spec (regs.get .x5) 0xfc632551#32
  have hf0 : ∀ r : Reg, r ≠ .x10 → r ≠ .x13 → r ≠ .x14 → r ≠ .x27 → r0.get r = regs.get r :=
    fun r h10 _ h14 h27 => by
      dsimp only [r0, r0b, r0a]
      rw [RegFile.get_set_of_ne _ h10.symm, RegFile.get_set_of_ne _ h27.symm,
        RegFile.get_set_of_ne _ h14.symm]
  have hr0_27 : r0.get .x27 = b0 := by
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
  -- Limbs 1..5 via ct_csub_n_mem / ct_csub_n_ff
  obtain ⟨r1, d1, b1, c1, hf1, hr1_27, hm1, hb1⟩ := ct_csub_n_mem (sw := 316) (idx := 1)
    (sreg := .x6) (regs := r0) (st := st0) (csrs := csrs) (by omega) (by omega) (by decide)
    (by decide) hB1 (by rw [hf0 .x11 (by decide) (by decide) (by decide) (by decide), ha1])
    (by rw [hf0 .x12 (by decide) (by decide) (by decide) (by decide), ha2])
    (by rw [hr0_27]; exact hb0)
  let st1 := stackSet st0 ⟨61, by decide⟩ d1
  obtain ⟨r2, d2, b2, c2, hf2, hr2_27, hm2, hb2⟩ := ct_csub_n_mem (sw := 323) (idx := 2)
    (sreg := .x7) (regs := r1) (st := st1) (csrs := csrs) (by omega) (by omega) (by decide)
    (by decide) hB2 (by rw [hf1 .x11 (by decide) (by decide) (by decide) (by decide),
      hf0 .x11 (by decide) (by decide) (by decide) (by decide), ha1])
    (by rw [hf1 .x12 (by decide) (by decide) (by decide) (by decide),
      hf0 .x12 (by decide) (by decide) (by decide) (by decide), ha2]) (by rw [hr1_27]; exact hb1)
  let st2 := stackSet st1 ⟨62, by decide⟩ d2
  obtain ⟨r3, d3, b3, c3, hf3, hr3_27, hm3, hb3⟩ := ct_csub_n_mem (sw := 330) (idx := 3)
    (sreg := .x8) (regs := r2) (st := st2) (csrs := csrs) (by omega) (by omega) (by decide)
    (by decide) hB3 (by rw [hf2 .x11 (by decide) (by decide) (by decide) (by decide),
      hf1 .x11 (by decide) (by decide) (by decide) (by decide),
      hf0 .x11 (by decide) (by decide) (by decide) (by decide), ha1])
    (by rw [hf2 .x12 (by decide) (by decide) (by decide) (by decide),
      hf1 .x12 (by decide) (by decide) (by decide) (by decide),
      hf0 .x12 (by decide) (by decide) (by decide) (by decide), ha2]) (by rw [hr2_27]; exact hb2)
  let st3 := stackSet st2 ⟨63, by decide⟩ d3
  obtain ⟨r4, d4, b4, c4, hf4, hr4_27, hm4, hb4⟩ := ct_csub_n_ff (sw := 337) (idx := 4)
    (sreg := .x9) (regs := r3) (st := st3) (csrs := csrs) (by omega) (by omega) (by decide)
    (by decide) hB4 (by rw [hf3 .x11 (by decide) (by decide) (by decide) (by decide),
      hf2 .x11 (by decide) (by decide) (by decide) (by decide),
      hf1 .x11 (by decide) (by decide) (by decide) (by decide),
      hf0 .x11 (by decide) (by decide) (by decide) (by decide), ha1]) (by rw [hr3_27]; exact hb3)
  let st4 := stackSet st3 ⟨64, by decide⟩ d4
  obtain ⟨r5, d5, b5, c5, hf5, hr5_27, hm5, hb5⟩ := ct_csub_n_ff (sw := 344) (idx := 5)
    (sreg := .x3) (regs := r4) (st := st4) (csrs := csrs) (by omega) (by omega) (by decide)
    (by decide) hB5 (by rw [hf4 .x11 (by decide) (by decide) (by decide) (by decide),
      hf3 .x11 (by decide) (by decide) (by decide) (by decide),
      hf2 .x11 (by decide) (by decide) (by decide) (by decide),
      hf1 .x11 (by decide) (by decide) (by decide) (by decide),
      hf0 .x11 (by decide) (by decide) (by decide) (by decide), ha1]) (by rw [hr4_27]; exact hb4)
  let st5 := stackSet st4 ⟨65, by decide⟩ d5
  -- Limb 6: CSUB_N_ZERO 6, tp (351..354)
  let b6 : BitVec 32 := if (r5.get .x4).ult b5 then 1#32 else 0#32
  let d6 := r5.get .x4 - b5
  have s6a := ct_step_alu3 (d := ⟨r5, mkOnlineSMem st5, csrs⟩) (v := b6) (by omega)
    (fetchDecode_compute_of_w32 hB6 (i := 0) (by decide) rfl (by omega) (by omega))
    (Or.inr (Or.inr (Or.inl ⟨.x4, .x27, rfl, by rw [hr5_27]⟩)))
  let r6a := r5.set .x14 b6
  have s6b := ct_step_alu3 (d := ⟨r6a, mkOnlineSMem st5, csrs⟩) (v := d6) (by omega)
    (fetchDecode_compute_of_w32 hB6 (i := 1) (by decide) rfl (by omega) (by omega))
    (Or.inr (Or.inl ⟨.x4, .x27, rfl, by
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hr5_27]⟩))
  let r6b := r6a.set .x10 d6
  have s6c := ct_step_imm (d := ⟨r6b, mkOnlineSMem st5, csrs⟩) (v := b6) (by omega)
    (fetchDecode_compute_of_w32 hB6 (i := 2) (by decide) rfl (by omega) (by omega))
    (Or.inl ⟨.x14, 0, rfl, by
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]; simp⟩)
  let r6 := r6b.set .x27 b6
  have hr5_a1 : r5.get .x11 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 60) := by
    rw [hf5 .x11 (by decide) (by decide) (by decide) (by decide),
      hf4 .x11 (by decide) (by decide) (by decide) (by decide),
      hf3 .x11 (by decide) (by decide) (by decide) (by decide),
      hf2 .x11 (by decide) (by decide) (by decide) (by decide),
      hf1 .x11 (by decide) (by decide) (by decide) (by decide),
      hf0 .x11 (by decide) (by decide) (by decide) (by decide), ha1]
  have s6d := ct_step_sw_stack (regs := r6) (st := st5) (csrs := csrs) (idx := ⟨66, by decide⟩)
    (by omega) (fetchDecode_compute_of_w32 hB6 (i := 3) (by decide) rfl (by omega) (by omega))
    (by dsimp only [r6, r6b, r6a]; repeat (rw [RegFile.get_set_of_ne _ (by decide)])
        rw [hr5_a1]; exact stackAddr_add 60 6 (by decide))
  rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)] at s6d
  let st6 := stackSet st5 ⟨66, by decide⟩ d6
  have ⟨hm6, hb6⟩ := u32_sub_borrow_spec (r5.get .x4) b5
  have hf6 : ∀ r : Reg, r ≠ .x10 → r ≠ .x13 → r ≠ .x14 → r ≠ .x27 → r6.get r = r5.get r :=
    fun r h10 _ h14 h27 => by
      dsimp only [r6, r6b, r6a]
      rw [RegFile.get_set_of_ne _ h27.symm, RegFile.get_set_of_ne _ h10.symm,
        RegFile.get_set_of_ne _ h14.symm]
  -- Limb 7: CSUB_N_FF 7, x26 (355..361)
  obtain ⟨r7, d7, b7, c7, hf7, hr7_27, hm7, hb7⟩ := ct_csub_n_ff (sw := 355) (idx := 7)
    (sreg := .x26) (regs := r6) (st := st6) (csrs := csrs) (by omega) (by omega) (by decide)
    (by decide) hB7 (by rw [hf6 .x11 (by decide) (by decide) (by decide) (by decide), hr5_a1])
    (by rw [RegFile.get_set_same _ (by decide)]; exact hb6)
  let st7 := stackSet st6 ⟨67, by decide⟩ d7
  have hFix7 : ∀ r : Reg, r ≠ .x10 → r ≠ .x13 → r ≠ .x14 → r ≠ .x27 → r7.get r = regs.get r :=
    fun r h10 h13 h14 h27 => by
      rw [hf7 r h10 h13 h14 h27, hf6 r h10 h13 h14 h27, hf5 r h10 h13 h14 h27,
        hf4 r h10 h13 h14 h27, hf3 r h10 h13 h14 h27, hf2 r h10 h13 h14 h27,
        hf1 r h10 h13 h14 h27, hf0 r h10 h13 h14 h27]
  -- Mask + a5 select (362..367)
  let a5v := regs.get .x15
  let d8 := a5v - b7
  let mask := ~~~(d8.sshiftRight 31)
  have hr7_15 : r7.get .x15 = a5v := hFix7 .x15 (by decide) (by decide) (by decide) (by decide)
  have sm0 := ct_step_alu3 (d := ⟨r7, mkOnlineSMem st7, csrs⟩) (v := d8) (by omega)
    (fetchDecode_compute_of_w32 hBm (i := 0) (by decide) rfl (by omega) (by omega))
    (Or.inr (Or.inl ⟨.x15, .x27, rfl, by rw [hr7_15, hr7_27]⟩))
  let rm1 := r7.set .x10 d8
  have sm1 := ct_step_imm (d := ⟨rm1, mkOnlineSMem st7, csrs⟩) (v := d8.sshiftRight 31) (by omega)
    (fetchDecode_compute_of_w32 hBm (i := 1) (by decide) rfl (by omega) (by omega))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x10, 31, rfl, by decide,
      by rw [RegFile.get_set_same _ (by decide)]⟩)))))
  let rm2 := rm1.set .x27 (d8.sshiftRight 31)
  have sm2 := ct_step_imm (d := ⟨rm2, mkOnlineSMem st7, csrs⟩) (v := mask) (by omega)
    (fetchDecode_compute_of_w32 hBm (i := 2) (by decide) rfl (by omega) (by omega))
    (Or.inr (Or.inr (Or.inl ⟨.x27, -1, rfl, by
      rw [RegFile.get_set_same _ (by decide)]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hff : ((-1 : Int64).toBitVec.setWidth 32).getLsbD i = true := by
        change (BitVec.allOnes 32).getLsbD i = true
        rw [BitVec.getLsbD_allOnes, decide_eq_true hi]
      simp only [mask, BitVec.getLsbD_not, BitVec.getLsbD_xor, hff, hi, decide_true, Bool.true_and]
      cases (d8.sshiftRight 31).getLsbD i <;> rfl⟩)))
  let rm3 := rm2.set .x27 mask
  have sm3 := ct_step_alu3 (d := ⟨rm3, mkOnlineSMem st7, csrs⟩) (v := d8 ^^^ a5v) (by omega)
    (fetchDecode_compute_of_w32 hBm (i := 3) (by decide) rfl (by omega) (by omega))
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x10, .x15, rfl, by
      dsimp only [rm3, rm2, rm1]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hr7_15]⟩))))
  let rm4 := rm3.set .x10 (d8 ^^^ a5v)
  have sm4 := ct_step_alu3 (d := ⟨rm4, mkOnlineSMem st7, csrs⟩) (v := (d8 ^^^ a5v) &&& mask)
    (by omega) (fetchDecode_compute_of_w32 hBm (i := 4) (by decide) rfl (by omega) (by omega))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x10, .x27, rfl, by
      dsimp only [rm4, rm3]
      rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide)]⟩)))))
  let rm5 := rm4.set .x10 ((d8 ^^^ a5v) &&& mask)
  have sm5 := ct_step_alu3 (d := ⟨rm5, mkOnlineSMem st7, csrs⟩)
    (v := a5v ^^^ ((d8 ^^^ a5v) &&& mask))
    (by omega) (fetchDecode_compute_of_w32 hBm (i := 5) (by decide) rfl (by omega) (by omega))
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x15, .x10, rfl, by
      dsimp only [rm5, rm4, rm3, rm2, rm1]
      repeat (rw [RegFile.get_set_of_ne _ (by decide)])
      rw [hr7_15, RegFile.get_set_same _ (by decide)]⟩))))
  let rm := rm5.set .x15 (a5v ^^^ ((d8 ^^^ a5v) &&& mask))
  have hFixM : ∀ r : Reg, r ≠ .x10 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x27 →
      rm.get r = regs.get r := fun r h10 h13 h14 h15 h27 => by
    dsimp only [rm, rm5, rm4, rm3, rm2, rm1]
    rw [RegFile.get_set_of_ne _ h15.symm, RegFile.get_set_of_ne _ h10.symm,
      RegFile.get_set_of_ne _ h10.symm, RegFile.get_set_of_ne _ h27.symm,
      RegFile.get_set_of_ne _ h27.symm, RegFile.get_set_of_ne _ h10.symm,
      hFix7 r h10 h13 h14 h27]
  have hrm_27 : rm.get .x27 = mask := by
    dsimp only [rm, rm5, rm4, rm3]
    repeat (rw [RegFile.get_set_of_ne _ (by decide)])
    exact RegFile.get_set_same _ (by decide) _
  have hrm_a1 : rm.get .x11 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 60) :=
    (hFixM .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha1
  -- 8× CSEL_N_REG (368..399) + ret (400)
  obtain ⟨rc0, cc0, hfc0, grc0⟩ := ct_csel_n_reg (sw := 368) (idx := 0) (sreg := .x5)
    (regs := rm) (st := st7) (csrs := csrs) (by omega) (by omega) (by decide) (by decide) hC0 hrm_a1
  obtain ⟨rc1, cc1, hfc1, grc1⟩ := ct_csel_n_reg (sw := 372) (idx := 1) (sreg := .x6)
    (regs := rc0) (st := st7) (csrs := csrs) (by omega) (by omega) (by decide) (by decide) hC1
    (by rw [hfc0 .x11 (by decide) (by decide), hrm_a1])
  obtain ⟨rc2, cc2, hfc2, grc2⟩ := ct_csel_n_reg (sw := 376) (idx := 2) (sreg := .x7)
    (regs := rc1) (st := st7) (csrs := csrs) (by omega) (by omega) (by decide) (by decide) hC2
    (by rw [hfc1 .x11 (by decide) (by decide), hfc0 .x11 (by decide) (by decide), hrm_a1])
  obtain ⟨rc3, cc3, hfc3, grc3⟩ := ct_csel_n_reg (sw := 380) (idx := 3) (sreg := .x8)
    (regs := rc2) (st := st7) (csrs := csrs) (by omega) (by omega) (by decide) (by decide) hC3
    (by rw [hfc2 .x11 (by decide) (by decide), hfc1 .x11 (by decide) (by decide),
      hfc0 .x11 (by decide) (by decide), hrm_a1])
  obtain ⟨rc4, cc4, hfc4, grc4⟩ := ct_csel_n_reg (sw := 384) (idx := 4) (sreg := .x9)
    (regs := rc3) (st := st7) (csrs := csrs) (by omega) (by omega) (by decide) (by decide) hC4
    (by rw [hfc3 .x11 (by decide) (by decide), hfc2 .x11 (by decide) (by decide),
      hfc1 .x11 (by decide) (by decide), hfc0 .x11 (by decide) (by decide), hrm_a1])
  obtain ⟨rc5, cc5, hfc5, grc5⟩ := ct_csel_n_reg (sw := 388) (idx := 5) (sreg := .x3)
    (regs := rc4) (st := st7) (csrs := csrs) (by omega) (by omega) (by decide) (by decide) hC5
    (by rw [hfc4 .x11 (by decide) (by decide), hfc3 .x11 (by decide) (by decide),
      hfc2 .x11 (by decide) (by decide), hfc1 .x11 (by decide) (by decide),
      hfc0 .x11 (by decide) (by decide), hrm_a1])
  obtain ⟨rc6, cc6, hfc6, grc6⟩ := ct_csel_n_reg (sw := 392) (idx := 6) (sreg := .x4)
    (regs := rc5) (st := st7) (csrs := csrs) (by omega) (by omega) (by decide) (by decide) hC6
    (by rw [hfc5 .x11 (by decide) (by decide), hfc4 .x11 (by decide) (by decide),
      hfc3 .x11 (by decide) (by decide), hfc2 .x11 (by decide) (by decide),
      hfc1 .x11 (by decide) (by decide), hfc0 .x11 (by decide) (by decide), hrm_a1])
  obtain ⟨rc7, cc7, hfc7, grc7⟩ := ct_csel_n_reg (sw := 396) (idx := 7) (sreg := .x26)
    (regs := rc6) (st := st7) (csrs := csrs) (by omega) (by omega) (by decide) (by decide) hC7
    (by rw [hfc6 .x11 (by decide) (by decide), hfc5 .x11 (by decide) (by decide),
      hfc4 .x11 (by decide) (by decide), hfc3 .x11 (by decide) (by decide),
      hfc2 .x11 (by decide) (by decide), hfc1 .x11 (by decide) (by decide),
      hfc0 .x11 (by decide) (by decide), hrm_a1])
  have hFixC : ∀ r : Reg, r ∈ ([.x1, .x2, .x11, .x12, .x15, .x27] : List Reg) →
      rc7.get r = rm.get r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      rw [hfc7 _ (by decide) (by decide), hfc6 _ (by decide) (by decide),
        hfc5 _ (by decide) (by decide), hfc4 _ (by decide) (by decide),
        hfc3 _ (by decide) (by decide), hfc2 _ (by decide) (by decide),
        hfc1 _ (by decide) (by decide), hfc0 _ (by decide) (by decide)]
  have sRet := ct_step_ret (d := ⟨rc7, mkOnlineSMem st7, csrs⟩) (ra := ra) (by omega) hraEven
    (fetchDecode_compute_of_w32 hRetS (i := 0) (by decide) rfl (by omega) (by omega))
    (by rw [hFixC .x1 (by simp),
      hFixM .x1 (by decide) (by decide) (by decide) (by decide) (by decide), hra])
  refine ⟨rc7, st7, ?_, ?_, ?_, ?_⟩
  · have hP0 := ((s0a.trans s0b).trans s0c).trans s0d
    have hP6 := ((s6a.trans s6b).trans s6c).trans s6d
    have hPm := ((((sm0.trans sm1).trans sm2).trans sm3).trans sm4).trans sm5
    have hPc :=
      ((((((cc0.trans cc1).trans cc2).trans cc3).trans cc4).trans cc5).trans cc6).trans cc7
    simpa [csub_N_9_leak, List.append_assoc] using
      ((((((((hP0.trans c1).trans c2).trans c3).trans c4).trans c5).trans hP6).trans c7).trans
        hPm).trans (hPc.trans sRet)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    all_goals
      rw [hFixC _ (by simp), hFixM _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  · intro i hi
    simp only [st7, st6, st5, st4, st3, st2, st1, st0]
    repeat (rw [stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega)])
  · -- Stitch all 8 limb differences + `csub_N_9_alg`
    have h8 : evalWords32 [d0, d1, d2, d3, d4, d5, d6, d7] + n256 =
        evalWords32 [regs.get .x5, regs.get .x6, regs.get .x7, regs.get .x8,
          regs.get .x9, regs.get .x3, regs.get .x4, regs.get .x26] + 2 ^ 256 * b7.toNat := by
      refine csub_N_9_8limb_eq (b1 := b1) (b2 := b2) (b3 := b3) (b4 := b4) (b5 := b5) (b6 := b6)
        hm0 ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · simpa [hr0_27, hf0 .x6 (by decide) (by decide) (by decide) (by decide),
          onlineSRodataWords] using hm1
      · simpa [hr1_27, hf1 .x7 (by decide) (by decide) (by decide) (by decide),
          hf0 .x7 (by decide) (by decide) (by decide) (by decide), onlineSRodataWords] using hm2
      · simpa [hr2_27, hf2 .x8 (by decide) (by decide) (by decide) (by decide),
          hf1 .x8 (by decide) (by decide) (by decide) (by decide),
          hf0 .x8 (by decide) (by decide) (by decide) (by decide), onlineSRodataWords] using hm3
      · simpa [hr3_27, hf3 .x9 (by decide) (by decide) (by decide) (by decide),
          hf2 .x9 (by decide) (by decide) (by decide) (by decide),
          hf1 .x9 (by decide) (by decide) (by decide) (by decide),
          hf0 .x9 (by decide) (by decide) (by decide) (by decide)] using hm4
      · simpa [hr4_27, hf4 .x3 (by decide) (by decide) (by decide) (by decide),
          hf3 .x3 (by decide) (by decide) (by decide) (by decide),
          hf2 .x3 (by decide) (by decide) (by decide) (by decide),
          hf1 .x3 (by decide) (by decide) (by decide) (by decide),
          hf0 .x3 (by decide) (by decide) (by decide) (by decide)] using hm5
      · simpa only [d6, b6, hf5 .x4 (by decide) (by decide) (by decide) (by decide),
          hf4 .x4 (by decide) (by decide) (by decide) (by decide),
          hf3 .x4 (by decide) (by decide) (by decide) (by decide),
          hf2 .x4 (by decide) (by decide) (by decide) (by decide),
          hf1 .x4 (by decide) (by decide) (by decide) (by decide),
          hf0 .x4 (by decide) (by decide) (by decide) (by decide)] using hm6
      · have hr6_27 : r6.get .x27 = b6 := RegFile.get_set_same r6b (r := .x27) (by decide) b6
        simpa only [hr6_27,
          hf6 .x26 (by decide) (by decide) (by decide) (by decide),
          hf5 .x26 (by decide) (by decide) (by decide) (by decide),
          hf4 .x26 (by decide) (by decide) (by decide) (by decide),
          hf3 .x26 (by decide) (by decide) (by decide) (by decide),
          hf2 .x26 (by decide) (by decide) (by decide) (by decide),
          hf1 .x26 (by decide) (by decide) (by decide) (by decide),
          hf0 .x26 (by decide) (by decide) (by decide) (by decide)] using hm7
    have hst7 : st7 ⟨60, by decide⟩ = d0 ∧ st7 ⟨61, by decide⟩ = d1 ∧
        st7 ⟨62, by decide⟩ = d2 ∧ st7 ⟨63, by decide⟩ = d3 ∧
        st7 ⟨64, by decide⟩ = d4 ∧ st7 ⟨65, by decide⟩ = d5 ∧
        st7 ⟨66, by decide⟩ = d6 ∧ st7 ⟨67, by decide⟩ = d7 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        simp only [st7, st6, st5, st4, st3, st2, st1, st0]
        repeat (rw [stackSet_ne _ (by decide)])
        exact stackSet_same ..
    have hMaskC : rc0.get .x27 = mask ∧ rc1.get .x27 = mask ∧ rc2.get .x27 = mask ∧
        rc3.get .x27 = mask ∧ rc4.get .x27 = mask ∧ rc5.get .x27 = mask ∧ rc6.get .x27 = mask := by
      refine ⟨(hfc0 .x27 (by decide) (by decide)).trans hrm_27, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hfc1 .x27 (by decide) (by decide), hfc0 .x27 (by decide) (by decide), hrm_27]
      · rw [hfc2 .x27 (by decide) (by decide), hfc1 .x27 (by decide) (by decide),
          hfc0 .x27 (by decide) (by decide), hrm_27]
      · rw [hfc3 .x27 (by decide) (by decide), hfc2 .x27 (by decide) (by decide),
          hfc1 .x27 (by decide) (by decide), hfc0 .x27 (by decide) (by decide), hrm_27]
      · rw [hfc4 .x27 (by decide) (by decide), hfc3 .x27 (by decide) (by decide),
          hfc2 .x27 (by decide) (by decide), hfc1 .x27 (by decide) (by decide),
          hfc0 .x27 (by decide) (by decide), hrm_27]
      · rw [hfc5 .x27 (by decide) (by decide), hfc4 .x27 (by decide) (by decide),
          hfc3 .x27 (by decide) (by decide), hfc2 .x27 (by decide) (by decide),
          hfc1 .x27 (by decide) (by decide), hfc0 .x27 (by decide) (by decide), hrm_27]
      · rw [hfc6 .x27 (by decide) (by decide), hfc5 .x27 (by decide) (by decide),
          hfc4 .x27 (by decide) (by decide), hfc3 .x27 (by decide) (by decide),
          hfc2 .x27 (by decide) (by decide), hfc1 .x27 (by decide) (by decide),
          hfc0 .x27 (by decide) (by decide), hrm_27]
    have hg5 : rc7.get .x5 = regs.get .x5 ^^^ ((d0 ^^^ regs.get .x5) &&& mask) := by
      rw [hfc7 .x5 (by decide) (by decide), hfc6 .x5 (by decide) (by decide),
        hfc5 .x5 (by decide) (by decide), hfc4 .x5 (by decide) (by decide),
        hfc3 .x5 (by decide) (by decide), hfc2 .x5 (by decide) (by decide),
        hfc1 .x5 (by decide) (by decide), grc0, hst7.1, hrm_27,
        hFixM .x5 (by decide) (by decide) (by decide) (by decide) (by decide)]
    have hg6 : rc7.get .x6 = regs.get .x6 ^^^ ((d1 ^^^ regs.get .x6) &&& mask) := by
      rw [hfc7 .x6 (by decide) (by decide), hfc6 .x6 (by decide) (by decide),
        hfc5 .x6 (by decide) (by decide), hfc4 .x6 (by decide) (by decide),
        hfc3 .x6 (by decide) (by decide), hfc2 .x6 (by decide) (by decide),
        grc1, hst7.2.1, hMaskC.1, hfc0 .x6 (by decide) (by decide),
        hFixM .x6 (by decide) (by decide) (by decide) (by decide) (by decide)]
    have hg7 : rc7.get .x7 = regs.get .x7 ^^^ ((d2 ^^^ regs.get .x7) &&& mask) := by
      rw [hfc7 .x7 (by decide) (by decide), hfc6 .x7 (by decide) (by decide),
        hfc5 .x7 (by decide) (by decide), hfc4 .x7 (by decide) (by decide),
        hfc3 .x7 (by decide) (by decide), grc2, hst7.2.2.1, hMaskC.2.1,
        hfc1 .x7 (by decide) (by decide), hfc0 .x7 (by decide) (by decide),
        hFixM .x7 (by decide) (by decide) (by decide) (by decide) (by decide)]
    have hg8 : rc7.get .x8 = regs.get .x8 ^^^ ((d3 ^^^ regs.get .x8) &&& mask) := by
      rw [hfc7 .x8 (by decide) (by decide), hfc6 .x8 (by decide) (by decide),
        hfc5 .x8 (by decide) (by decide), hfc4 .x8 (by decide) (by decide),
        grc3, hst7.2.2.2.1, hMaskC.2.2.1, hfc2 .x8 (by decide) (by decide),
        hfc1 .x8 (by decide) (by decide), hfc0 .x8 (by decide) (by decide),
        hFixM .x8 (by decide) (by decide) (by decide) (by decide) (by decide)]
    have hg9 : rc7.get .x9 = regs.get .x9 ^^^ ((d4 ^^^ regs.get .x9) &&& mask) := by
      rw [hfc7 .x9 (by decide) (by decide), hfc6 .x9 (by decide) (by decide),
        hfc5 .x9 (by decide) (by decide), grc4, hst7.2.2.2.2.1, hMaskC.2.2.2.1,
        hfc3 .x9 (by decide) (by decide), hfc2 .x9 (by decide) (by decide),
        hfc1 .x9 (by decide) (by decide), hfc0 .x9 (by decide) (by decide),
        hFixM .x9 (by decide) (by decide) (by decide) (by decide) (by decide)]
    have hg3 : rc7.get .x3 = regs.get .x3 ^^^ ((d5 ^^^ regs.get .x3) &&& mask) := by
      rw [hfc7 .x3 (by decide) (by decide), hfc6 .x3 (by decide) (by decide),
        grc5, hst7.2.2.2.2.2.1, hMaskC.2.2.2.2.1, hfc4 .x3 (by decide) (by decide),
        hfc3 .x3 (by decide) (by decide), hfc2 .x3 (by decide) (by decide),
        hfc1 .x3 (by decide) (by decide), hfc0 .x3 (by decide) (by decide),
        hFixM .x3 (by decide) (by decide) (by decide) (by decide) (by decide)]
    have hg4 : rc7.get .x4 = regs.get .x4 ^^^ ((d6 ^^^ regs.get .x4) &&& mask) := by
      rw [hfc7 .x4 (by decide) (by decide), grc6, hst7.2.2.2.2.2.2.1, hMaskC.2.2.2.2.2.1,
        hfc5 .x4 (by decide) (by decide), hfc4 .x4 (by decide) (by decide),
        hfc3 .x4 (by decide) (by decide), hfc2 .x4 (by decide) (by decide),
        hfc1 .x4 (by decide) (by decide), hfc0 .x4 (by decide) (by decide),
        hFixM .x4 (by decide) (by decide) (by decide) (by decide) (by decide)]
    have hg26 : rc7.get .x26 = regs.get .x26 ^^^ ((d7 ^^^ regs.get .x26) &&& mask) := by
      rw [grc7, hst7.2.2.2.2.2.2.2, hMaskC.2.2.2.2.2.2, hfc6 .x26 (by decide) (by decide),
        hfc5 .x26 (by decide) (by decide), hfc4 .x26 (by decide) (by decide),
        hfc3 .x26 (by decide) (by decide), hfc2 .x26 (by decide) (by decide),
        hfc1 .x26 (by decide) (by decide), hfc0 .x26 (by decide) (by decide),
        hFixM .x26 (by decide) (by decide) (by decide) (by decide) (by decide)]
    have hg15 : rc7.get .x15 = a5v ^^^ ((d8 ^^^ a5v) &&& mask) := by
      rw [hFixC .x15 (by simp)]; exact RegFile.get_set_same _ (by decide) _
    rw [hg5, hg6, hg7, hg8, hg9, hg3, hg4, hg26, hg15]
    exact csub_N_9_alg ha5 hb7 h8

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
