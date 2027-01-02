/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS.SubrCsub
import Kraken.RISCV.Regs

/-!
# `CtReach` Subroutine Spec: `barrett_mod_n` Steps 1–2 (`OnlineS.SubrBarrettA`)

Proves exact `Kraken.RISCV.CT.byteStepCT` (`CtProfile.bao1x`) functional correctness and
secret-independent leakage traces for:
1. Opaque-register `SACC` combinators (`ct_sacc_add_ex`, `ct_sacc_sub_ex`, `ct_sacc_shift_ex`)
   tracking signed 64-bit accumulator `saccVal (regs.get .x8) (regs.get .x9)` and carry bounds.
2. `barrett_mod_n` Step 1 (`0x0644..0x0690`, words `401..419`): 16-mul `M[0..7] = H[4..7] * muNLo4`
   via `p1_4x`.
3. `barrett_mod_n` Step 2 (`0x0690..0x092c`, words `420..586`): 12-column signed 64-bit
   accumulator computing exact `q[0..7] = onlineSBarrettQ T` in stack slots `28..35`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Opaque-Register `SACC` Combinators (`SACC_ADD`, `SACC_SUB`, `mv s0,s1; SACC_INIT`) -/

noncomputable def saccAddWordSpecs (reg : Reg) : List WordSpec :=
  [ .w32 ⟨.ADD .x8 .x8 reg⟩
  , .w32 ⟨.SLTU .x13 .x8 reg⟩
  , .w32 ⟨.ADD .x9 .x9 .x13⟩ ]

noncomputable def saccSubWordSpecs (reg : Reg) : List WordSpec :=
  [ .w32 ⟨.SLTU .x13 .x8 reg⟩
  , .w32 ⟨.SUB .x8 .x8 reg⟩
  , .w32 ⟨.SUB .x9 .x9 .x13⟩ ]

noncomputable def saccShiftWordSpecs : List WordSpec :=
  [ .w32 ⟨.ADDI .x8 .x9 (.int64 0)⟩
  , .w32 ⟨.SRAI .x9 .x8 31⟩ ]

noncomputable def fetch2Leak (pc : Nat) : LeakTrace 32 :=
  [ .fetch (BitVec.ofNat 32 pc) 4, .fetch (BitVec.ofNat 32 (pc + 4)) 4 ]

theorem saccAdd_table_of_wordSpecs {sw : Nat} {reg : Reg}
    (h : checkWordSpecs sw (saccAddWordSpecs reg) = true)
    (hlo : 2 ≤ sw) (hhi : sw + 3 ≤ 853) :
    checkDecodedTable onlineSComputeImg 0x0008#32 (saccAddEntries (4 * sw) reg) = true := by
  refine checkDecodedTable_of_forall fun e he => ?_
  simp only [saccAddEntries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact fetchDecode_compute_of_w32 h (i := 0) (by simp [saccAddWordSpecs]) rfl
      (by omega) (by omega)
  · simpa [Nat.mul_add] using
      fetchDecode_compute_of_w32 h (i := 1) (by simp [saccAddWordSpecs]) rfl (by omega) (by omega)
  · simpa [Nat.mul_add] using
      fetchDecode_compute_of_w32 h (i := 2) (by simp [saccAddWordSpecs]) rfl (by omega) (by omega)

theorem saccSub_table_of_wordSpecs {sw : Nat} {reg : Reg}
    (h : checkWordSpecs sw (saccSubWordSpecs reg) = true)
    (hlo : 2 ≤ sw) (hhi : sw + 3 ≤ 853) :
    checkDecodedTable onlineSComputeImg 0x0008#32 (saccSubEntries (4 * sw) reg) = true := by
  refine checkDecodedTable_of_forall fun e he => ?_
  simp only [saccSubEntries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact fetchDecode_compute_of_w32 h (i := 0) (by simp [saccSubWordSpecs]) rfl
      (by omega) (by omega)
  · simpa [Nat.mul_add] using
      fetchDecode_compute_of_w32 h (i := 1) (by simp [saccSubWordSpecs]) rfl (by omega) (by omega)
  · simpa [Nat.mul_add] using
      fetchDecode_compute_of_w32 h (i := 2) (by simp [saccSubWordSpecs]) rfl (by omega) (by omega)

/-- Opaque-register `SACC_ADD reg`: adds unsigned `regs.get reg` into signed 64-bit `(s1 : s0)`. -/
theorem ct_sacc_add_ex {sw : Nat} {reg : Reg}
    {regs : RegFile 32} {mem : Mem 32} {csrs : CsrFile 32}
    (hlo : 2 ≤ sw) (hhi : sw + 3 ≤ 853) (hne : reg ≠ .x8)
    (hSpecs : checkWordSpecs sw (saccAddWordSpecs reg) = true)
    (hhiS1 : (regs.get .x9).toInt < 2 ^ 31 - 1) :
    ∃ regs' : RegFile 32,
      CtReach onlineSComputeImg 0x0008#32
        ⟨⟨regs, mem, csrs⟩, Int64.ofNat (4 * sw)⟩
        ⟨⟨regs', mem, csrs⟩, Int64.ofNat (4 * (sw + 3))⟩
        (fetch3Leak (4 * sw)) ∧
      (∀ r : Reg, r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → regs'.get r = regs.get r) ∧
      saccVal (regs'.get .x8) (regs'.get .x9) =
        saccVal (regs.get .x8) (regs.get .x9) + ((regs.get reg).toNat : Int) ∧
      (regs.get .x9).toInt ≤ (regs'.get .x9).toInt ∧
      (regs'.get .x9).toInt ≤ (regs.get .x9).toInt + 1 := by
  have hTab := saccAdd_table_of_wordSpecs hSpecs hlo hhi
  have hCt := ct_sacc_add (d := ⟨regs, mem, csrs⟩) (pc := 4 * sw) (by omega) hTab hne
  have ⟨hVal, hS1⟩ := sacc_add_spec (regs.get .x8) (regs.get .x9) (regs.get reg) hhiS1
  have hcy :
      (if (regs.get .x8 + regs.get reg).ult (regs.get reg) then 1#32 else 0#32).toNat ≤ 1 := by
    split <;> decide
  refine ⟨_, by simpa [Nat.mul_add] using hCt, fun r h8 h9 h13 => ?_, ?_, ?_, ?_⟩
  · rw [RegFile.get_set_of_ne _ h9.symm, RegFile.get_set_of_ne _ h13.symm,
      RegFile.get_set_of_ne _ h8.symm]
  · rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_same _ (by decide), RegFile.get_set_same _ (by decide)]
    exact hVal
  · rw [RegFile.get_set_same _ (by decide), hS1]; omega
  · rw [RegFile.get_set_same _ (by decide), hS1]; omega

/-- Opaque-register `SACC_SUB reg`: subtracts unsigned `regs.get reg` from `(s1 : s0)`. -/
theorem ct_sacc_sub_ex {sw : Nat} {reg : Reg}
    {regs : RegFile 32} {mem : Mem 32} {csrs : CsrFile 32}
    (hlo : 2 ≤ sw) (hhi : sw + 3 ≤ 853) (hne : reg ≠ .x13)
    (hSpecs : checkWordSpecs sw (saccSubWordSpecs reg) = true)
    (hloS1 : -(2 ^ 31 : Int) < (regs.get .x9).toInt) :
    ∃ regs' : RegFile 32,
      CtReach onlineSComputeImg 0x0008#32
        ⟨⟨regs, mem, csrs⟩, Int64.ofNat (4 * sw)⟩
        ⟨⟨regs', mem, csrs⟩, Int64.ofNat (4 * (sw + 3))⟩
        (fetch3Leak (4 * sw)) ∧
      (∀ r : Reg, r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → regs'.get r = regs.get r) ∧
      saccVal (regs'.get .x8) (regs'.get .x9) =
        saccVal (regs.get .x8) (regs.get .x9) - ((regs.get reg).toNat : Int) ∧
      (regs.get .x9).toInt - 1 ≤ (regs'.get .x9).toInt ∧
      (regs'.get .x9).toInt ≤ (regs.get .x9).toInt := by
  have hTab := saccSub_table_of_wordSpecs hSpecs hlo hhi
  have hCt := ct_sacc_sub (d := ⟨regs, mem, csrs⟩) (pc := 4 * sw) (by omega) hTab hne
  have ⟨hVal, hS1⟩ := sacc_sub_spec (regs.get .x8) (regs.get .x9) (regs.get reg) hloS1
  have hbor : (if (regs.get .x8).ult (regs.get reg) then 1#32 else 0#32).toNat ≤ 1 := by
    split <;> decide
  refine ⟨_, by simpa [Nat.mul_add] using hCt, fun r h8 h9 h13 => ?_, ?_, ?_, ?_⟩
  · rw [RegFile.get_set_of_ne _ h9.symm, RegFile.get_set_of_ne _ h8.symm,
      RegFile.get_set_of_ne _ h13.symm]
  · rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
      RegFile.get_set_same _ (by decide)]
    exact hVal
  · rw [RegFile.get_set_same _ (by decide), hS1]; omega
  · rw [RegFile.get_set_same _ (by decide), hS1]; omega

/-- Opaque-register `mv s0, s1; srai s1, s0, 31`: carries signed `s1` into `(s1' : s0')`. -/
theorem ct_sacc_shift_ex {sw : Nat}
    {regs : RegFile 32} {mem : Mem 32} {csrs : CsrFile 32}
    (hlo : 2 ≤ sw) (hhi : sw + 2 ≤ 853)
    (hSpecs : checkWordSpecs sw saccShiftWordSpecs = true) :
    ∃ regs' : RegFile 32,
      CtReach onlineSComputeImg 0x0008#32
        ⟨⟨regs, mem, csrs⟩, Int64.ofNat (4 * sw)⟩
        ⟨⟨regs', mem, csrs⟩, Int64.ofNat (4 * (sw + 2))⟩
        (fetch2Leak (4 * sw)) ∧
      (∀ r : Reg, r ≠ .x8 → r ≠ .x9 → regs'.get r = regs.get r) ∧
      saccVal (regs'.get .x8) (regs'.get .x9) = (regs.get .x9).toInt ∧
      -1 ≤ (regs'.get .x9).toInt ∧ (regs'.get .x9).toInt ≤ 0 := by
  let c := regs.get .x9
  have h0 : fetchDecode Config.rv32imc onlineSComputeImg 0x0008#32 (Int64.ofNat (4 * sw)) =
      some (4, ⟨.ADDI .x8 .x9 (.int64 0)⟩) := by
    simpa using fetchDecode_compute_of_w32 hSpecs (i := 0) (by decide) rfl (by omega) (by omega)
  have h1 : fetchDecode Config.rv32imc onlineSComputeImg 0x0008#32 (Int64.ofNat (4 * sw + 4)) =
      some (4, ⟨.SRAI .x9 .x8 31⟩) := by
    simpa [Nat.mul_add] using
      fetchDecode_compute_of_w32 hSpecs (i := 1) (by decide) rfl (by omega) (by omega)
  have s0 := ct_step_imm (d := ⟨regs, mem, csrs⟩) (pc := 4 * sw) (sz := 4) (v := c) (by omega) h0
    (Or.inl ⟨.x9, 0, rfl, by simp [c]⟩)
  let r1 := regs.set .x8 c
  have s1 := ct_step_imm (d := ⟨r1, mem, csrs⟩) (pc := 4 * sw + 4) (sz := 4)
    (v := c.sshiftRight 31) (by omega) h1
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x8, 31, rfl, by decide,
      by rw [RegFile.get_set_same regs (by decide)]⟩)))))
  let r2 := r1.set .x9 (c.sshiftRight 31)
  have hsr : -1 ≤ (c.sshiftRight 31).toInt ∧ (c.sshiftRight 31).toInt ≤ 0 := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    have := BitVec.le_toInt (x := c); have := BitVec.toInt_lt (x := c)
    omega
  refine ⟨r2, ?_, fun r h8 h9 => ?_, ?_, ?_, ?_⟩
  · rw [show 4 * sw + 4 + 4 = 4 * (sw + 2) by omega] at s1
    simpa [fetch2Leak, List.append_assoc] using s0.trans s1
  · dsimp only [r2, r1]
    rw [RegFile.get_set_of_ne _ h9.symm, RegFile.get_set_of_ne _ h8.symm]
  · dsimp only [r2, r1]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
      RegFile.get_set_same _ (by decide)]
    exact sacc_init_spec c
  · rw [RegFile.get_set_same _ (by decide)]; exact hsr.1
  · rw [RegFile.get_set_same _ (by decide)]; exact hsr.2

/-! ## 2. `barrett_mod_n` Step 1 (`0x0644..0x0690`, words `401..419`): `M = H[4..7] * muNLo4` -/

noncomputable def barrettStep1Specs : List WordSpec :=
  [ .w32 ⟨.SW .x1 { base := .x2, offset := .int64 292 }⟩
  , .w32 ⟨.SW .x10 { base := .x2, offset := .int64 296 }⟩
  , .w32 ⟨.LUI .x11 (.int64 1)⟩
  , .w32 ⟨.ADDI .x11 .x11 (.int64 (-608))⟩
  , .w32 ⟨.LW .x8 { base := .x11, offset := .int64 0 }⟩
  , .w32 ⟨.LW .x9 { base := .x11, offset := .int64 4 }⟩
  , .w32 ⟨.LW .x3 { base := .x11, offset := .int64 8 }⟩
  , .w32 ⟨.LW .x4 { base := .x11, offset := .int64 12 }⟩
  , .w32 ⟨.ADDI .x5 .x0 (.int64 0)⟩
  , .w32 ⟨.ADDI .x6 .x0 (.int64 0)⟩
  , .w32 ⟨.ADDI .x7 .x0 (.int64 0)⟩
  , .w32 ⟨.ADDI .x26 .x0 (.int64 0)⟩
  , .w32 ⟨.ADDI .x10 .x2 (.int64 64)⟩
  , .w32 ⟨.ADDI .x12 .x2 (.int64 48)⟩
  , .w32 ⟨.JAL .x1 (.int64 (-1652))⟩
  , .w32 ⟨.SW .x5 { base := .x2, offset := .int64 80 }⟩
  , .w32 ⟨.SW .x6 { base := .x2, offset := .int64 84 }⟩
  , .w32 ⟨.SW .x7 { base := .x2, offset := .int64 88 }⟩
  , .w32 ⟨.SW .x26 { base := .x2, offset := .int64 92 }⟩ ]

theorem barrettStep1_words_ok : checkWordSpecs 401 barrettStep1Specs = true := by decide +kernel

noncomputable def barrettStep1Leak : LeakTrace 32 :=
  [ .fetch 0x644#32 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * 73)) .W32
  , .fetch 0x648#32 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * 74)) .W32
  , .fetch 0x64c#32 4, .fetch 0x650#32 4
  , .fetch 0x654#32 4, .load (0x0d90#32 + BitVec.ofNat 32 (4 * 4)) .W32
  , .fetch 0x658#32 4, .load (0x0d90#32 + BitVec.ofNat 32 (4 * 5)) .W32
  , .fetch 0x65c#32 4, .load (0x0d90#32 + BitVec.ofNat 32 (4 * 6)) .W32
  , .fetch 0x660#32 4, .load (0x0d90#32 + BitVec.ofNat 32 (4 * 7)) .W32
  , .fetch 0x664#32 4, .fetch 0x668#32 4, .fetch 0x66c#32 4, .fetch 0x670#32 4
  , .fetch 0x674#32 4, .fetch 0x678#32 4
  , .fetch 0x67c#32 4, .jump ] ++ p1_4x_leak 16 12 0x680#32 ++
  [ .fetch 0x680#32 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * 20)) .W32
  , .fetch 0x684#32 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * 21)) .W32
  , .fetch 0x688#32 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * 22)) .W32
  , .fetch 0x68c#32 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * 23)) .W32 ]

theorem barrett_step1_spec {ra outPtr : BitVec 32}
    {regs : RegFile 32} {st : Fin 76 → BitVec 32} {csrs : CsrFile 32}
    (hsp : regs.get .x2 = 0x0ed0#32)
    (hra : regs.get .x1 = ra)
    (ha0 : regs.get .x10 = outPtr) :
    ∃ (regs' : RegFile 32) (st' : Fin 76 → BitVec 32),
      CtReach onlineSComputeImg 0x0008#32
        ⟨⟨regs, mkOnlineSMem st, csrs⟩, Int64.ofNat 0x0644⟩
        ⟨⟨regs', mkOnlineSMem st', csrs⟩, Int64.ofNat 0x0690⟩
        barrettStep1Leak ∧
      regs'.get .x2 = 0x0ed0#32 ∧
      st' ⟨73, by decide⟩ = ra ∧ st' ⟨74, by decide⟩ = outPtr ∧
      (∀ i : Fin 76, ¬(16 ≤ i.val ∧ i.val < 24) → i.val ≠ 73 → i.val ≠ 74 → st' i = st i) ∧
      evalWords32 (stackSlice st' 16 8 (by decide)) =
        evalWords32 (stackSlice st 12 4 (by decide)) * muNLo4 := by
  have hS := barrettStep1_words_ok
  have hfd : ∀ (i : Nat) (hi : i < barrettStep1Specs.length) (ins : Instr),
      barrettStep1Specs[i] = .w32 ins →
      fetchDecode Config.rv32imc onlineSComputeImg 0x0008#32 (Int64.ofNat (4 * (401 + i))) =
        some (4, ins) := fun i hi ins hsp =>
    fetchDecode_compute_of_w32 hS hi hsp (by omega) (by simp [barrettStep1Specs] at hi; omega)
  have s0 := ct_step_sw_stack (regs := regs) (st := st) (csrs := csrs) (idx := ⟨73, by decide⟩)
    (by omega) (hfd 0 (by decide) _ rfl) (by rw [hsp]; decide)
  rw [hra] at s0
  let st1 := stackSet st ⟨73, by decide⟩ ra
  have s1 := ct_step_sw_stack (regs := regs) (st := st1) (csrs := csrs) (idx := ⟨74, by decide⟩)
    (by omega) (hfd 1 (by decide) _ rfl) (by rw [hsp]; decide)
  rw [ha0] at s1
  let st2 := stackSet st1 ⟨74, by decide⟩ outPtr
  have s2 := ct_step_imm (d := ⟨regs, mkOnlineSMem st2, csrs⟩) (v := 0x1000#32) (by omega)
    (hfd 2 (by decide) _ rfl) (Or.inr (Or.inl ⟨1, rfl, by decide⟩))
  let r2 := regs.set .x11 0x1000#32
  have s3 := ct_step_imm (d := ⟨r2, mkOnlineSMem st2, csrs⟩) (v := 0x0da0#32) (by omega)
    (hfd 3 (by decide) _ rfl)
    (Or.inl ⟨.x11, -608, rfl, by rw [RegFile.get_set_same _ (by decide)]; decide⟩)
  let r3 := r2.set .x11 0x0da0#32
  have s4 := ct_step_lw_rodata (regs := r3) (st := st2) (csrs := csrs) (idx := ⟨4, by decide⟩)
    (by omega) (hfd 4 (by decide) _ rfl) (by rw [RegFile.get_set_same _ (by decide)]; decide)
  let r4 := r3.set .x8 (onlineSRodataWords[4]'(by decide))
  have s5 := ct_step_lw_rodata (regs := r4) (st := st2) (csrs := csrs) (idx := ⟨5, by decide⟩)
    (by omega) (hfd 5 (by decide) _ rfl)
    (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]; decide)
  let r5 := r4.set .x9 (onlineSRodataWords[5]'(by decide))
  have s6 := ct_step_lw_rodata (regs := r5) (st := st2) (csrs := csrs) (idx := ⟨6, by decide⟩)
    (by omega) (hfd 6 (by decide) _ rfl)
    (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_same _ (by decide)]; decide)
  let r6 := r5.set .x3 (onlineSRodataWords[6]'(by decide))
  have s7 := ct_step_lw_rodata (regs := r6) (st := st2) (csrs := csrs) (idx := ⟨7, by decide⟩)
    (by omega) (hfd 7 (by decide) _ rfl)
    (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]; decide)
  let r7 := r6.set .x4 (onlineSRodataWords[7]'(by decide))
  have s8 := ct_step_imm (d := ⟨r7, mkOnlineSMem st2, csrs⟩) (v := 0#32) (by omega)
    (hfd 8 (by decide) _ rfl) (Or.inl ⟨.x0, 0, rfl, rfl⟩)
  let r8 := r7.set .x5 0#32
  have s9 := ct_step_imm (d := ⟨r8, mkOnlineSMem st2, csrs⟩) (v := 0#32) (by omega)
    (hfd 9 (by decide) _ rfl) (Or.inl ⟨.x0, 0, rfl, rfl⟩)
  let r9 := r8.set .x6 0#32
  have s10 := ct_step_imm (d := ⟨r9, mkOnlineSMem st2, csrs⟩) (v := 0#32) (by omega)
    (hfd 10 (by decide) _ rfl) (Or.inl ⟨.x0, 0, rfl, rfl⟩)
  let r10 := r9.set .x7 0#32
  have s11 := ct_step_imm (d := ⟨r10, mkOnlineSMem st2, csrs⟩) (v := 0#32) (by omega)
    (hfd 11 (by decide) _ rfl) (Or.inl ⟨.x0, 0, rfl, rfl⟩)
  let r11 := r10.set .x26 0#32
  have hr11_sp : r11.get .x2 = 0x0ed0#32 := by
    simp only [r11, r10, r9, r8, r7, r6, r5, r4, r3, r2]
    repeat (rw [RegFile.get_set_of_ne _ (by decide)])
    exact hsp
  have s12 := ct_step_imm (d := ⟨r11, mkOnlineSMem st2, csrs⟩)
    (v := 0x0ed0#32 + BitVec.ofNat 32 (4 * 16)) (by omega) (hfd 12 (by decide) _ rfl)
    (Or.inl ⟨.x2, 64, rfl, by rw [hr11_sp]; decide⟩)
  let r12 := r11.set .x10 (0x0ed0#32 + BitVec.ofNat 32 (4 * 16))
  have s13 := ct_step_imm (d := ⟨r12, mkOnlineSMem st2, csrs⟩)
    (v := 0x0ed0#32 + BitVec.ofNat 32 (4 * 12)) (by omega) (hfd 13 (by decide) _ rfl)
    (Or.inl ⟨.x2, 48, rfl, by rw [RegFile.get_set_of_ne _ (by decide), hr11_sp]; decide⟩)
  let r13 := r12.set .x12 (0x0ed0#32 + BitVec.ofNat 32 (4 * 12))
  have s14 := ct_step_jal (d := ⟨r13, mkOnlineSMem st2, csrs⟩) (tgt := 0x0008)
    (by omega) (by decide) (by decide) (hfd 14 (by decide) _ rfl) (by decide)
  obtain ⟨rP, stP, cP, hfP, _, _, hstP, hmP⟩ :=
    p1_4x_spec (oIdx := 16) (bIdx := 12) (ra := 0x680#32)
      (regs := r13.set .x1 0x680#32) (st := st2) (csrs := csrs)
      (by decide) (by decide) (Or.inr (by decide))
      (RegFile.get_set_same r13 (r := .x1) (by decide) 0x680#32) (by decide)
      (by rw [RegFile.get_set_of_ne r13 (by decide), RegFile.get_set_of_ne r12 (by decide),
          RegFile.get_set_same r11 (r := .x10) (by decide)])
      (by
        rw [RegFile.get_set_of_ne r13 (by decide),
          RegFile.get_set_same r12 (r := .x12) (by decide)])
  have hrP_sp : rP.get .x2 = 0x0ed0#32 := by
    rw [hfP .x2 (by simp), RegFile.get_set_of_ne r13 (by decide),
      RegFile.get_set_of_ne r12 (by decide), RegFile.get_set_of_ne r11 (by decide), hr11_sp]
  have s15 := ct_step_sw_stack (regs := rP) (st := stP) (csrs := csrs) (idx := ⟨20, by decide⟩)
    (by omega) (hfd 15 (by decide) _ rfl) (by rw [hrP_sp]; decide)
  let st3 := stackSet stP ⟨20, by decide⟩ (rP.get .x5)
  have s16 := ct_step_sw_stack (regs := rP) (st := st3) (csrs := csrs) (idx := ⟨21, by decide⟩)
    (by omega) (hfd 16 (by decide) _ rfl) (by rw [hrP_sp]; decide)
  let st4 := stackSet st3 ⟨21, by decide⟩ (rP.get .x6)
  have s17 := ct_step_sw_stack (regs := rP) (st := st4) (csrs := csrs) (idx := ⟨22, by decide⟩)
    (by omega) (hfd 17 (by decide) _ rfl) (by rw [hrP_sp]; decide)
  let st5 := stackSet st4 ⟨22, by decide⟩ (rP.get .x7)
  have s18 := ct_step_sw_stack (regs := rP) (st := st5) (csrs := csrs) (idx := ⟨23, by decide⟩)
    (by omega) (hfd 18 (by decide) _ rfl) (by rw [hrP_sp]; decide)
  let stF := stackSet st5 ⟨23, by decide⟩ (rP.get .x26)
  have hstF_oth : ∀ i : Fin 76, ¬(16 ≤ i.val ∧ i.val < 24) → stF i = st2 i := fun i hi => by
    simp only [stF, st5, st4, st3]
    repeat (rw [stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega)])
    exact hstP i (by omega)
  refine ⟨rP, stF, ?_, hrP_sp, ?_, ?_, fun i hi h73 h74 => ?_, ?_⟩
  · have hPre := (((((((((((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6).trans
      s7).trans s8).trans s9).trans s10).trans s11).trans s12).trans s13).trans s14
    have hPost := ((s15.trans s16).trans s17).trans s18
    simpa [barrettStep1Leak, List.append_assoc, st1, st2, r2, r3, r4, r5, r6, r7, r8, r9, r10,
      r11, r12, r13, st3, st4, st5, stF] using (hPre.trans cP).trans hPost
  · rw [hstF_oth _ (by decide)]; simp only [st2, st1]; rw [stackSet_ne _ (by decide), stackSet_same]
  · rw [hstF_oth _ (by decide)]; exact stackSet_same ..
  · rw [hstF_oth i hi]; simp only [st2, st1]
    rw [stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega),
      stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega)]
  · have hw0 : evalWords32 [(r13.set .x1 0x680#32).get .x5, (r13.set .x1 0x680#32).get .x6,
        (r13.set .x1 0x680#32).get .x7, (r13.set .x1 0x680#32).get .x26] = 0 := by
      have g5 : (r13.set .x1 0x680#32).get .x5 = 0#32 := by
        simp only [r13, r12, r11, r10, r9, r8]; repeat (rw [RegFile.get_set_of_ne _ (by decide)])
        exact RegFile.get_set_same _ (by decide) _
      have g6 : (r13.set .x1 0x680#32).get .x6 = 0#32 := by
        simp only [r13, r12, r11, r10, r9]; repeat (rw [RegFile.get_set_of_ne _ (by decide)])
        exact RegFile.get_set_same _ (by decide) _
      have g7 : (r13.set .x1 0x680#32).get .x7 = 0#32 := by
        simp only [r13, r12, r11, r10]; repeat (rw [RegFile.get_set_of_ne _ (by decide)])
        exact RegFile.get_set_same _ (by decide) _
      have g26 : (r13.set .x1 0x680#32).get .x26 = 0#32 := by
        simp only [r13, r12, r11]; repeat (rw [RegFile.get_set_of_ne _ (by decide)])
        exact RegFile.get_set_same _ (by decide) _
      rw [g5, g6, g7, g26]; decide
    have hmu : evalWords32 [(r13.set .x1 0x680#32).get .x8, (r13.set .x1 0x680#32).get .x9,
        (r13.set .x1 0x680#32).get .x3, (r13.set .x1 0x680#32).get .x4] = muNLo4 := by
      have g8 : (r13.set .x1 0x680#32).get .x8 = 0xeedf9bfe#32 := by
        simp only [r13, r12, r11, r10, r9, r8, r7, r6, r5, r4]
        repeat (rw [RegFile.get_set_of_ne _ (by decide)])
        rw [RegFile.get_set_same _ (by decide)]; rfl
      have g9 : (r13.set .x1 0x680#32).get .x9 = 0x012ffd85#32 := by
        simp only [r13, r12, r11, r10, r9, r8, r7, r6, r5]
        repeat (rw [RegFile.get_set_of_ne _ (by decide)])
        rw [RegFile.get_set_same _ (by decide)]; rfl
      have g3 : (r13.set .x1 0x680#32).get .x3 = 0xdf1a6c21#32 := by
        simp only [r13, r12, r11, r10, r9, r8, r7, r6]
        repeat (rw [RegFile.get_set_of_ne _ (by decide)])
        rw [RegFile.get_set_same _ (by decide)]; rfl
      have g4 : (r13.set .x1 0x680#32).get .x4 = 0x43190552#32 := by
        simp only [r13, r12, r11, r10, r9, r8, r7]
        repeat (rw [RegFile.get_set_of_ne _ (by decide)])
        rw [RegFile.get_set_same _ (by decide)]; rfl
      rw [g8, g9, g3, g4]; exact evalWords32_constMuNLo4
    have hH : stackSlice st2 12 4 (by decide) = stackSlice st 12 4 (by decide) :=
      stackSlice_eq_of_eq _ fun k hk => by
        simp only [st2, st1]
        rw [stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega),
          stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega)]
    have hMlo : stackSlice stF 16 4 (by decide) = stackSlice stP 16 4 (by decide) :=
      stackSlice_eq_of_eq _ fun k hk => by
        simp only [stF, st5, st4, st3]
        repeat (rw [stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega)])
    have hMhi : stackSlice stF 20 4 (by decide) =
        [rP.get .x5, rP.get .x6, rP.get .x7, rP.get .x26] :=
      stackSlice_set4 stP 20 (by decide) _ _ _ _
    simp only [hw0, hmu, hH, Nat.zero_add] at hmP
    rw [stackSlice_split8 stF 16 (by decide), evalWords32_append, stackSlice_length, hMlo, hMhi]
    grind

/-! ## 3. `barrett_mod_n` Step 2 (`0x0690..0x092c`, words `420..586`): `q = onlineSBarrettQ T` -/

noncomputable def barrettStep2K0Specs : List WordSpec :=
  [ .w32 ⟨.ADDI .x11 .x2 (.int64 32)⟩
  , .w32 ⟨.ADDI .x12 .x2 (.int64 64)⟩
  , .w32 ⟨.ADDI .x10 .x2 (.int64 112)⟩
  , .w32 ⟨.LW .x8 { base := .x12, offset := .int64 0 }⟩
  , .w32 ⟨.ADDI .x9 .x0 (.int64 0)⟩
  , .w32 ⟨.LW .x5 { base := .x11, offset := .int64 0 }⟩ ] ++
  saccSubWordSpecs .x5 ++ saccShiftWordSpecs

noncomputable def barrettStep2K1Specs : List WordSpec :=
  [ .w32 ⟨.LW .x14 { base := .x12, offset := .int64 4 }⟩ ] ++ saccAddWordSpecs .x14 ++
  [ .w32 ⟨.LW .x6 { base := .x11, offset := .int64 4 }⟩ ] ++ saccSubWordSpecs .x6 ++
  saccSubWordSpecs .x5 ++ saccShiftWordSpecs

noncomputable def barrettStep2K2Specs : List WordSpec :=
  [ .w32 ⟨.LW .x14 { base := .x12, offset := .int64 8 }⟩ ] ++ saccAddWordSpecs .x14 ++
  [ .w32 ⟨.LW .x7 { base := .x11, offset := .int64 8 }⟩ ] ++ saccSubWordSpecs .x7 ++
  saccSubWordSpecs .x6 ++ saccShiftWordSpecs

noncomputable def barrettStep2K3Specs : List WordSpec :=
  [ .w32 ⟨.LW .x14 { base := .x12, offset := .int64 12 }⟩ ] ++ saccAddWordSpecs .x14 ++
  [ .w32 ⟨.LW .x3 { base := .x11, offset := .int64 12 }⟩ ] ++ saccSubWordSpecs .x3 ++
  saccSubWordSpecs .x7 ++ saccAddWordSpecs .x5 ++ saccShiftWordSpecs

noncomputable def barrettStep2K4Specs : List WordSpec :=
  [ .w32 ⟨.LW .x14 { base := .x12, offset := .int64 16 }⟩ ] ++ saccAddWordSpecs .x14 ++
  saccAddWordSpecs .x5 ++ saccAddWordSpecs .x6 ++
  [ .w32 ⟨.LW .x4 { base := .x11, offset := .int64 16 }⟩ ] ++ saccSubWordSpecs .x4 ++
  saccSubWordSpecs .x3 ++ [ .w32 ⟨.SW .x8 { base := .x10, offset := .int64 0 }⟩ ] ++
  saccShiftWordSpecs

noncomputable def barrettStep2K5Specs : List WordSpec :=
  [ .w16 ⟨.LW .x14 { base := .x12, offset := .int64 20 }⟩
         ⟨.LW .x15 { base := .x11, offset := .int64 20 }⟩
  , .w16 ⟨.ADD .x26 .x0 .x15⟩ ⟨.ADDI .x0 .x0 (.int64 0)⟩ ] ++
  saccAddWordSpecs .x14 ++ saccAddWordSpecs .x6 ++ saccAddWordSpecs .x7 ++
  saccSubWordSpecs .x26 ++ saccSubWordSpecs .x4 ++
  [ .w32 ⟨.SW .x8 { base := .x10, offset := .int64 4 }⟩ ] ++ saccShiftWordSpecs

noncomputable def barrettStep2K6Specs : List WordSpec :=
  [ .w32 ⟨.LW .x14 { base := .x12, offset := .int64 24 }⟩ ] ++ saccAddWordSpecs .x14 ++
  saccAddWordSpecs .x7 ++ saccAddWordSpecs .x3 ++
  [ .w32 ⟨.LW .x27 { base := .x11, offset := .int64 24 }⟩ ] ++ saccSubWordSpecs .x27 ++
  saccSubWordSpecs .x26 ++ [ .w32 ⟨.SW .x8 { base := .x10, offset := .int64 8 }⟩ ] ++
  saccShiftWordSpecs

noncomputable def barrettStep2K7Specs : List WordSpec :=
  [ .w32 ⟨.LW .x14 { base := .x12, offset := .int64 28 }⟩ ] ++ saccAddWordSpecs .x14 ++
  saccAddWordSpecs .x3 ++ saccAddWordSpecs .x4 ++
  [ .w32 ⟨.LW .x5 { base := .x11, offset := .int64 28 }⟩ ] ++ saccSubWordSpecs .x5 ++
  saccSubWordSpecs .x27 ++ [ .w32 ⟨.SW .x8 { base := .x10, offset := .int64 12 }⟩ ] ++
  saccShiftWordSpecs

noncomputable def barrettStep2K8to11Specs : List WordSpec :=
  saccAddWordSpecs .x4 ++ saccAddWordSpecs .x26 ++ saccSubWordSpecs .x5 ++
  [ .w32 ⟨.SW .x8 { base := .x10, offset := .int64 16 }⟩ ] ++ saccShiftWordSpecs ++
  saccAddWordSpecs .x26 ++ saccAddWordSpecs .x27 ++
  [ .w32 ⟨.SW .x8 { base := .x10, offset := .int64 20 }⟩ ] ++ saccShiftWordSpecs ++
  saccAddWordSpecs .x27 ++ saccAddWordSpecs .x5 ++
  [ .w32 ⟨.SW .x8 { base := .x10, offset := .int64 24 }⟩ ] ++ saccShiftWordSpecs ++
  saccAddWordSpecs .x5 ++ [ .w32 ⟨.SW .x8 { base := .x10, offset := .int64 28 }⟩ ]

theorem barrettStep2_words_ok :
    checkWordSpecs 420 barrettStep2K0Specs = true ∧
    checkWordSpecs 431 barrettStep2K1Specs = true ∧
    checkWordSpecs 444 barrettStep2K2Specs = true ∧
    checkWordSpecs 457 barrettStep2K3Specs = true ∧
    checkWordSpecs 473 barrettStep2K4Specs = true ∧
    checkWordSpecs 493 barrettStep2K5Specs = true ∧
    checkWordSpecs 513 barrettStep2K6Specs = true ∧
    checkWordSpecs 533 barrettStep2K7Specs = true ∧
    checkWordSpecs 553 barrettStep2K8to11Specs = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Opaque-register `LW rd, off(base)` helper for stack loads inside `barrett_mod_n`. -/
theorem ct_lw_ex {sw : Nat} {rd base : Reg} {off : Nat} {idx : Fin 76}
    {regs : RegFile 32} {st : Fin 76 → BitVec 32} {csrs : CsrFile 32}
    (hlo : 2 ≤ sw) (hhi : sw + 1 ≤ 853) (hrd : rd ≠ .x0)
    (hSpecs :
      checkWordSpecs sw [.w32 ⟨.LW rd { base := base, offset := .int64 (Int64.ofNat off) }⟩] =
        true)
    (haddr : regs.get base + (Int64.ofNat off).toBitVec.setWidth 32 =
      0x0ed0#32 + BitVec.ofNat 32 (4 * idx.val)) :
    ∃ regs' : RegFile 32,
      CtReach onlineSComputeImg 0x0008#32
        ⟨⟨regs, mkOnlineSMem st, csrs⟩, Int64.ofNat (4 * sw)⟩
        ⟨⟨regs', mkOnlineSMem st, csrs⟩, Int64.ofNat (4 * (sw + 1))⟩
        [ .fetch (BitVec.ofNat 32 (4 * sw)) 4
        , .load (0x0ed0#32 + BitVec.ofNat 32 (4 * idx.val)) .W32 ] ∧
      (∀ r : Reg, r ≠ rd → regs'.get r = regs.get r) ∧
      regs'.get rd = st idx := by
  have hfd : fetchDecode Config.rv32imc onlineSComputeImg 0x0008#32 (Int64.ofNat (4 * sw)) =
      some (4, ⟨.LW rd { base := base, offset := .int64 (Int64.ofNat off) }⟩) := by
    have h0 := fetchDecode_compute_of_w32 hSpecs (i := 0) (by simp) rfl (by omega) (by omega)
    rwa [Nat.add_zero] at h0
  have s0 := ct_step_lw_stack (regs := regs) (st := st) (csrs := csrs) (pc := 4 * sw) (sz := 4)
    (idx := idx) (by omega) hfd haddr
  rw [show 4 * sw + 4 = 4 * (sw + 1) by omega] at s0
  exact ⟨regs.set rd (st idx), s0, fun r hr => RegFile.get_set_of_ne regs hr.symm _,
    RegFile.get_set_same regs hrd _⟩

/-- Opaque-register `SW x8, off(base)` helper for storing `s0` inside `barrett_mod_n`. -/
theorem ct_sw_s0_ex {sw : Nat} {base : Reg} {off : Nat} {idx : Fin 76}
    {regs : RegFile 32} {st : Fin 76 → BitVec 32} {csrs : CsrFile 32}
    (hlo : 2 ≤ sw) (hhi : sw + 1 ≤ 853)
    (hSpecs :
      checkWordSpecs sw [.w32 ⟨.SW .x8 { base := base, offset := .int64 (Int64.ofNat off) }⟩] =
        true)
    (haddr : regs.get base + (Int64.ofNat off).toBitVec.setWidth 32 =
      0x0ed0#32 + BitVec.ofNat 32 (4 * idx.val)) :
    CtReach onlineSComputeImg 0x0008#32
      ⟨⟨regs, mkOnlineSMem st, csrs⟩, Int64.ofNat (4 * sw)⟩
      ⟨⟨regs, mkOnlineSMem (stackSet st idx (regs.get .x8)), csrs⟩, Int64.ofNat (4 * (sw + 1))⟩
      [ .fetch (BitVec.ofNat 32 (4 * sw)) 4
      , .store (0x0ed0#32 + BitVec.ofNat 32 (4 * idx.val)) .W32 ] := by
  have hfd : fetchDecode Config.rv32imc onlineSComputeImg 0x0008#32 (Int64.ofNat (4 * sw)) =
      some (4, ⟨.SW .x8 { base := base, offset := .int64 (Int64.ofNat off) }⟩) := by
    have h0 := fetchDecode_compute_of_w32 hSpecs (i := 0) (by simp) rfl (by omega) (by omega)
    rwa [Nat.add_zero] at h0
  have s0 := ct_step_sw_stack (regs := regs) (st := st) (csrs := csrs) (pc := 4 * sw) (sz := 4)
    (idx := idx) (by omega) hfd haddr
  rwa [show 4 * sw + 4 = 4 * (sw + 1) by omega] at s0

/-- Helper: `saccVal s0 s1 = (s0.toNat : Int) + 2^32 * s1.toInt`. -/
theorem saccVal_eq (s0 s1 : BitVec 32) : saccVal s0 s1 = (s0.toNat : Int) + 2 ^ 32 * s1.toInt :=
  rfl

noncomputable def barrettStep2LoLeak : LeakTrace 32 :=
  [ .fetch 0x690#32 4, .fetch 0x694#32 4, .fetch 0x698#32 4
  , .fetch 0x69c#32 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 16)) .W32
  , .fetch 0x6a0#32 4
  , .fetch 0x6a4#32 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 8)) .W32 ] ++
  fetch3Leak (4 * 426) ++ fetch2Leak (4 * 429) ++
  [ .fetch (BitVec.ofNat 32 (4 * 431)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 17)) .W32 ] ++
  fetch3Leak (4 * 432) ++
  [ .fetch (BitVec.ofNat 32 (4 * 435)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 9)) .W32 ] ++
  fetch3Leak (4 * 436) ++ fetch3Leak (4 * 439) ++ fetch2Leak (4 * 442) ++
  [ .fetch (BitVec.ofNat 32 (4 * 444)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 18)) .W32 ] ++
  fetch3Leak (4 * 445) ++
  [ .fetch (BitVec.ofNat 32 (4 * 448)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 10)) .W32 ] ++
  fetch3Leak (4 * 449) ++ fetch3Leak (4 * 452) ++ fetch2Leak (4 * 455) ++
  [ .fetch (BitVec.ofNat 32 (4 * 457)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 19)) .W32 ] ++
  fetch3Leak (4 * 458) ++
  [ .fetch (BitVec.ofNat 32 (4 * 461)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 11)) .W32 ] ++
  fetch3Leak (4 * 462) ++ fetch3Leak (4 * 465) ++ fetch3Leak (4 * 468) ++ fetch2Leak (4 * 471) ++
  [ .fetch (BitVec.ofNat 32 (4 * 473)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 20)) .W32 ] ++
  fetch3Leak (4 * 474) ++ fetch3Leak (4 * 477) ++ fetch3Leak (4 * 480) ++
  [ .fetch (BitVec.ofNat 32 (4 * 483)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 12)) .W32 ] ++
  fetch3Leak (4 * 484) ++ fetch3Leak (4 * 487) ++
  [ .fetch (BitVec.ofNat 32 (4 * 490)) 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * 28)) .W32 ] ++
  fetch2Leak (4 * 491)

/-- Step 2 first half (`k = 0..4`, words `420..492`, `0x690..0x7b4`): computes columns `0..4`,
stores `q[0]` at slot `28`, and carries `c4` into `(s1 : s0)`. -/
theorem barrett_step2_lo_spec
    {regs : RegFile 32} {st : Fin 76 → BitVec 32} {csrs : CsrFile 32}
    (hsp : regs.get .x2 = 0x0ed0#32) :
    ∃ (regs' : RegFile 32) (u0 u1 u2 u3 q0 : BitVec 32) (c0 c1 c2 c3 c4 : Int),
      CtReach onlineSComputeImg 0x0008#32
        ⟨⟨regs, mkOnlineSMem st, csrs⟩, Int64.ofNat 0x0690⟩
        ⟨⟨regs', mkOnlineSMem (stackSet st ⟨28, by decide⟩ q0), csrs⟩, Int64.ofNat 0x07b4⟩
        barrettStep2LoLeak ∧
      regs'.get .x2 = 0x0ed0#32 ∧
      regs'.get .x11 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 8) ∧
      regs'.get .x12 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 16) ∧
      regs'.get .x10 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 28) ∧
      regs'.get .x6 = st ⟨9, by decide⟩ ∧ regs'.get .x7 = st ⟨10, by decide⟩ ∧
      regs'.get .x3 = st ⟨11, by decide⟩ ∧ regs'.get .x4 = st ⟨12, by decide⟩ ∧
      saccVal (regs'.get .x8) (regs'.get .x9) = c4 ∧
      -1 ≤ (regs'.get .x9).toInt ∧ (regs'.get .x9).toInt ≤ 0 ∧
      (u0.toNat : Int) + 2 ^ 32 * c0 = (st ⟨16, by decide⟩).toNat - (st ⟨8, by decide⟩).toNat ∧
      (u1.toNat : Int) + 2 ^ 32 * c1 =
        c0 + (st ⟨17, by decide⟩).toNat - (st ⟨9, by decide⟩).toNat - (st ⟨8, by decide⟩).toNat ∧
      (u2.toNat : Int) + 2 ^ 32 * c2 =
        c1 + (st ⟨18, by decide⟩).toNat - (st ⟨10, by decide⟩).toNat - (st ⟨9, by decide⟩).toNat ∧
      (u3.toNat : Int) + 2 ^ 32 * c3 =
        c2 + (st ⟨19, by decide⟩).toNat - (st ⟨11, by decide⟩).toNat -
          (st ⟨10, by decide⟩).toNat + (st ⟨8, by decide⟩).toNat ∧
      (q0.toNat : Int) + 2 ^ 32 * c4 =
        c3 + (st ⟨20, by decide⟩).toNat + (st ⟨8, by decide⟩).toNat + (st ⟨9, by decide⟩).toNat -
          (st ⟨12, by decide⟩).toNat - (st ⟨11, by decide⟩).toNat := by
  have ⟨hK0, hK1, hK2, hK3, hK4, _⟩ := barrettStep2_words_ok
  -- k = 0 (420..430)
  unfold barrettStep2K0Specs at hK0; simp only [List.append_assoc] at hK0
  have hK0p := checkWordSpecs_append_left hK0
  have hK0r1 := checkWordSpecs_append_right_eq hK0 (sw' := 426) rfl
  have hK0sub := checkWordSpecs_append_left hK0r1
  have hK0sh := checkWordSpecs_append_right_eq hK0r1 (sw' := 429) (by simp [saccSubWordSpecs])
  have s420 := ct_step_imm (d := ⟨regs, mkOnlineSMem st, csrs⟩)
    (v := 0x0ed0#32 + BitVec.ofNat 32 (4 * 8)) (by omega)
    (fetchDecode_compute_of_w32 hK0p (i := 0) (by decide) rfl (by omega) (by omega))
    (Or.inl ⟨.x2, 32, rfl, by rw [hsp]; decide⟩)
  let p1 := regs.set .x11 (0x0ed0#32 + BitVec.ofNat 32 (4 * 8))
  have s421 := ct_step_imm (d := ⟨p1, mkOnlineSMem st, csrs⟩)
    (v := 0x0ed0#32 + BitVec.ofNat 32 (4 * 16)) (by omega)
    (fetchDecode_compute_of_w32 hK0p (i := 1) (by decide) rfl (by omega) (by omega))
    (Or.inl ⟨.x2, 64, rfl, by rw [RegFile.get_set_of_ne regs (by decide), hsp]; decide⟩)
  let p2 := p1.set .x12 (0x0ed0#32 + BitVec.ofNat 32 (4 * 16))
  have s422 := ct_step_imm (d := ⟨p2, mkOnlineSMem st, csrs⟩)
    (v := 0x0ed0#32 + BitVec.ofNat 32 (4 * 28)) (by omega)
    (fetchDecode_compute_of_w32 hK0p (i := 2) (by decide) rfl (by omega) (by omega))
    (Or.inl ⟨.x2, 112, rfl, by
      rw [RegFile.get_set_of_ne p1 (by decide), RegFile.get_set_of_ne regs (by decide), hsp]
      decide⟩)
  let p3 := p2.set .x10 (0x0ed0#32 + BitVec.ofNat 32 (4 * 28))
  have s423 := ct_step_lw_stack (regs := p3) (st := st) (csrs := csrs) (idx := ⟨16, by decide⟩)
    (by omega) (fetchDecode_compute_of_w32 hK0p (i := 3) (by decide) rfl (by omega) (by omega))
    (by
      rw [RegFile.get_set_of_ne p2 (by decide), RegFile.get_set_same p1 (r := .x12) (by decide)]
      decide)
  let p4 := p3.set .x8 (st ⟨16, by decide⟩)
  have s424 := ct_step_imm (d := ⟨p4, mkOnlineSMem st, csrs⟩) (v := 0#32) (by omega)
    (fetchDecode_compute_of_w32 hK0p (i := 4) (by decide) rfl (by omega) (by omega))
    (Or.inl ⟨.x0, 0, rfl, rfl⟩)
  let p5 := p4.set .x9 0#32
  have s425 := ct_step_lw_stack (regs := p5) (st := st) (csrs := csrs) (idx := ⟨8, by decide⟩)
    (by omega) (fetchDecode_compute_of_w32 hK0p (i := 5) (by decide) rfl (by omega) (by omega))
    (by
      dsimp only [p5, p4, p3, p2, p1]
      repeat (rw [RegFile.get_set_of_ne _ (by decide)])
      rw [RegFile.get_set_same _ (by decide)]; decide)
  let p6 := p5.set .x5 (st ⟨8, by decide⟩)
  have hp6_v : saccVal (p6.get .x8) (p6.get .x9) = (st ⟨16, by decide⟩).toNat ∧
      (p6.get .x9).toInt = 0 ∧ p6.get .x5 = st ⟨8, by decide⟩ ∧
      p6.get .x2 = 0x0ed0#32 ∧ p6.get .x11 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 8) ∧
      p6.get .x12 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 16) ∧
      p6.get .x10 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 28) := by
    refine ⟨?_, ?_, RegFile.get_set_same p5 (r := .x5) (by decide) _, ?_, ?_, ?_, ?_⟩
    · unfold saccVal
      rw [RegFile.get_set_of_ne p5 (by decide), RegFile.get_set_of_ne p4 (by decide),
        RegFile.get_set_same p3 (r := .x8) (by decide),
        RegFile.get_set_of_ne p5 (by decide), RegFile.get_set_same p4 (r := .x9) (by decide)]
      change ((st ⟨16, by decide⟩).toNat : Int) + 2 ^ 32 * 0 = _
      omega
    · rw [RegFile.get_set_of_ne p5 (by decide), RegFile.get_set_same p4 (r := .x9) (by decide)]; rfl
    · dsimp only [p6, p5, p4, p3, p2, p1]
      repeat (rw [RegFile.get_set_of_ne _ (by decide)])
      exact hsp
    · dsimp only [p6, p5, p4, p3, p2, p1]; repeat (rw [RegFile.get_set_of_ne _ (by decide)])
      exact RegFile.get_set_same _ (by decide) _
    · dsimp only [p6, p5, p4, p3, p2]; repeat (rw [RegFile.get_set_of_ne _ (by decide)])
      exact RegFile.get_set_same _ (by decide) _
    · dsimp only [p6, p5, p4, p3]; repeat (rw [RegFile.get_set_of_ne _ (by decide)])
      exact RegFile.get_set_same _ (by decide) _
  obtain ⟨r0a, c0a, f0a, v0a, _, _⟩ := ct_sacc_sub_ex (sw := 426) (reg := .x5)
    (regs := p6) (mem := mkOnlineSMem st) (csrs := csrs) (by omega) (by omega) (by decide) hK0sub
    (by rw [hp6_v.2.1]; decide)
  obtain ⟨r0, c0s, f0s, v0s, b0lo, b0hi⟩ := ct_sacc_shift_ex (sw := 429)
    (regs := r0a) (mem := mkOnlineSMem st) (csrs := csrs) (by omega) (by omega) hK0sh
  -- k = 1 (431..443)
  unfold barrettStep2K1Specs at hK1; simp only [List.append_assoc] at hK1
  have h1a := checkWordSpecs_append_left hK1
  have h1r1 := checkWordSpecs_append_right_eq hK1 (sw' := 432) rfl
  have h1b := checkWordSpecs_append_left h1r1
  have h1r2 := checkWordSpecs_append_right_eq h1r1 (sw' := 435) (by simp [saccAddWordSpecs])
  have h1c := checkWordSpecs_append_left h1r2
  have h1r3 := checkWordSpecs_append_right_eq h1r2 (sw' := 436) rfl
  have h1d := checkWordSpecs_append_left h1r3
  have h1r4 := checkWordSpecs_append_right_eq h1r3 (sw' := 439) (by simp [saccSubWordSpecs])
  have h1e := checkWordSpecs_append_left h1r4
  have h1f := checkWordSpecs_append_right_eq h1r4 (sw' := 442) (by simp [saccSubWordSpecs])
  have hr0_fix : r0.get .x2 = 0x0ed0#32 ∧ r0.get .x11 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 8) ∧
      r0.get .x12 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 16) ∧
      r0.get .x10 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 28) ∧ r0.get .x5 = st ⟨8, by decide⟩ :=
    ⟨by
        rw [f0s .x2 (by decide) (by decide), f0a .x2 (by decide) (by decide) (by decide),
          hp6_v.2.2.2.1],
      by
        rw [f0s .x11 (by decide) (by decide), f0a .x11 (by decide) (by decide) (by decide),
          hp6_v.2.2.2.2.1],
      by
        rw [f0s .x12 (by decide) (by decide), f0a .x12 (by decide) (by decide) (by decide),
          hp6_v.2.2.2.2.2.1],
      by
        rw [f0s .x10 (by decide) (by decide), f0a .x10 (by decide) (by decide) (by decide),
          hp6_v.2.2.2.2.2.2],
      by
        rw [f0s .x5 (by decide) (by decide), f0a .x5 (by decide) (by decide) (by decide),
          hp6_v.2.2.1]⟩
  obtain ⟨r1a, c1a, f1a, g1a⟩ := ct_lw_ex (sw := 431) (idx := ⟨17, by decide⟩)
    (regs := r0) (st := st) (csrs := csrs) (by omega) (by omega) (by decide) h1a
    (by rw [hr0_fix.2.2.1]; decide)
  obtain ⟨r1b, c1b, f1b, v1b, b1blo, b1bhi⟩ := ct_sacc_add_ex (sw := 432) (reg := .x14)
    (regs := r1a) (mem := mkOnlineSMem st) (csrs := csrs) (by omega) (by omega) (by decide) h1b
    (by rw [f1a .x9 (by decide)]; omega)
  rw [f1a .x9 (by decide)] at b1blo b1bhi
  obtain ⟨r1c, c1c, f1c, g1c⟩ := ct_lw_ex (sw := 435) (idx := ⟨9, by decide⟩)
    (regs := r1b) (st := st) (csrs := csrs) (by omega) (by omega) (by decide) h1c
    (by
      rw [f1b .x11 (by decide) (by decide) (by decide), f1a .x11 (by decide), hr0_fix.2.1]
      decide)
  obtain ⟨r1d, c1d, f1d, v1d, b1dlo, b1dhi⟩ := ct_sacc_sub_ex (sw := 436) (reg := .x6)
    (regs := r1c) (mem := mkOnlineSMem st) (csrs := csrs) (by omega) (by omega) (by decide) h1d
    (by rw [f1c .x9 (by decide)]; omega)
  rw [f1c .x9 (by decide)] at b1dlo b1dhi
  obtain ⟨r1e, c1e, f1e, v1e, _, _⟩ := ct_sacc_sub_ex (sw := 439) (reg := .x5)
    (regs := r1d) (mem := mkOnlineSMem st) (csrs := csrs) (by omega) (by omega) (by decide) h1e
    (by omega)
  obtain ⟨r1, c1s, f1s, v1s, b1lo, b1hi⟩ := ct_sacc_shift_ex (sw := 442)
    (regs := r1e) (mem := mkOnlineSMem st) (csrs := csrs) (by omega) (by omega) h1f
  have hr1_fix : r1.get .x2 = 0x0ed0#32 ∧ r1.get .x11 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 8) ∧
      r1.get .x12 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 16) ∧
      r1.get .x10 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 28) ∧
      r1.get .x5 = st ⟨8, by decide⟩ ∧ r1.get .x6 = st ⟨9, by decide⟩ := by
    have hpass : ∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r ≠ .x14 → r ≠ .x6 → r1.get r = r0.get r :=
      fun r h8 h9 h13 h14 h6 => by
        rw [f1s r h8 h9, f1e r h8 h9 h13, f1d r h8 h9 h13, f1c r h6, f1b r h8 h9 h13, f1a r h14]
    exact ⟨(hpass .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr0_fix.1,
      (hpass .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr0_fix.2.1,
      (hpass .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr0_fix.2.2.1,
      (hpass .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        hr0_fix.2.2.2.1,
      (hpass .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr0_fix.2.2.2.2,
      by rw [f1s .x6 (by decide) (by decide), f1e .x6 (by decide) (by decide) (by decide),
        f1d .x6 (by decide) (by decide) (by decide), g1c]⟩
  -- k = 2 (444..456)
  unfold barrettStep2K2Specs at hK2; simp only [List.append_assoc] at hK2
  have h2a := checkWordSpecs_append_left hK2
  have h2r1 := checkWordSpecs_append_right_eq hK2 (sw' := 445) rfl
  have h2b := checkWordSpecs_append_left h2r1
  have h2r2 := checkWordSpecs_append_right_eq h2r1 (sw' := 448) (by simp [saccAddWordSpecs])
  have h2c := checkWordSpecs_append_left h2r2
  have h2r3 := checkWordSpecs_append_right_eq h2r2 (sw' := 449) rfl
  have h2d := checkWordSpecs_append_left h2r3
  have h2r4 := checkWordSpecs_append_right_eq h2r3 (sw' := 452) (by simp [saccSubWordSpecs])
  have h2e := checkWordSpecs_append_left h2r4
  have h2f := checkWordSpecs_append_right_eq h2r4 (sw' := 455) (by simp [saccSubWordSpecs])
  obtain ⟨r2a, c2a, f2a, g2a⟩ := ct_lw_ex (sw := 444) (idx := ⟨18, by decide⟩)
    (regs := r1) (st := st) (csrs := csrs) (by omega) (by omega) (by decide) h2a
    (by rw [hr1_fix.2.2.1]; decide)
  obtain ⟨r2b, c2b, f2b, v2b, b2blo, b2bhi⟩ := ct_sacc_add_ex (sw := 445) (reg := .x14)
    (regs := r2a) (mem := mkOnlineSMem st) (csrs := csrs) (by omega) (by omega) (by decide) h2b
    (by rw [f2a .x9 (by decide)]; omega)
  rw [f2a .x9 (by decide)] at b2blo b2bhi
  obtain ⟨r2c, c2c, f2c, g2c⟩ := ct_lw_ex (sw := 448) (idx := ⟨10, by decide⟩)
    (regs := r2b) (st := st) (csrs := csrs) (by omega) (by omega) (by decide) h2c
    (by
      rw [f2b .x11 (by decide) (by decide) (by decide), f2a .x11 (by decide), hr1_fix.2.1]
      decide)
  obtain ⟨r2d, c2d, f2d, v2d, b2dlo, b2dhi⟩ := ct_sacc_sub_ex (sw := 449) (reg := .x7)
    (regs := r2c) (mem := mkOnlineSMem st) (csrs := csrs) (by omega) (by omega) (by decide) h2d
    (by rw [f2c .x9 (by decide)]; omega)
  rw [f2c .x9 (by decide)] at b2dlo b2dhi
  obtain ⟨r2e, c2e, f2e, v2e, _, _⟩ := ct_sacc_sub_ex (sw := 452) (reg := .x6)
    (regs := r2d) (mem := mkOnlineSMem st) (csrs := csrs) (by omega) (by omega) (by decide) h2e
    (by omega)
  obtain ⟨r2, c2s, f2s, v2s, b2lo, b2hi⟩ := ct_sacc_shift_ex (sw := 455)
    (regs := r2e) (mem := mkOnlineSMem st) (csrs := csrs) (by omega) (by omega) h2f
  have hr2_fix : r2.get .x2 = 0x0ed0#32 ∧ r2.get .x11 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 8) ∧
      r2.get .x12 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 16) ∧
      r2.get .x10 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 28) ∧
      r2.get .x5 = st ⟨8, by decide⟩ ∧ r2.get .x6 = st ⟨9, by decide⟩ ∧
      r2.get .x7 = st ⟨10, by decide⟩ := by
    have hpass : ∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r ≠ .x14 → r ≠ .x7 → r2.get r = r1.get r :=
      fun r h8 h9 h13 h14 h7 => by
        rw [f2s r h8 h9, f2e r h8 h9 h13, f2d r h8 h9 h13, f2c r h7, f2b r h8 h9 h13, f2a r h14]
    exact ⟨(hpass .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr1_fix.1,
      (hpass .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr1_fix.2.1,
      (hpass .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr1_fix.2.2.1,
      (hpass .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        hr1_fix.2.2.2.1,
      (hpass .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        hr1_fix.2.2.2.2.1,
      (hpass .x6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        hr1_fix.2.2.2.2.2,
      by rw [f2s .x7 (by decide) (by decide), f2e .x7 (by decide) (by decide) (by decide),
        f2d .x7 (by decide) (by decide) (by decide), g2c]⟩
  -- k = 3 (457..472)
  unfold barrettStep2K3Specs at hK3; simp only [List.append_assoc] at hK3
  have h3a := checkWordSpecs_append_left hK3
  have h3r1 := checkWordSpecs_append_right_eq hK3 (sw' := 458) rfl
  have h3b := checkWordSpecs_append_left h3r1
  have h3r2 := checkWordSpecs_append_right_eq h3r1 (sw' := 461) (by simp [saccAddWordSpecs])
  have h3c := checkWordSpecs_append_left h3r2
  have h3r3 := checkWordSpecs_append_right_eq h3r2 (sw' := 462) rfl
  have h3d := checkWordSpecs_append_left h3r3
  have h3r4 := checkWordSpecs_append_right_eq h3r3 (sw' := 465) (by simp [saccSubWordSpecs])
  have h3e := checkWordSpecs_append_left h3r4
  have h3r5 := checkWordSpecs_append_right_eq h3r4 (sw' := 468) (by simp [saccSubWordSpecs])
  have h3f := checkWordSpecs_append_left h3r5
  have h3g := checkWordSpecs_append_right_eq h3r5 (sw' := 471) (by simp [saccAddWordSpecs])
  obtain ⟨r3a, c3a, f3a, g3a⟩ := ct_lw_ex (sw := 457) (idx := ⟨19, by decide⟩)
    (regs := r2) (st := st) (csrs := csrs) (by omega) (by omega) (by decide) h3a
    (by rw [hr2_fix.2.2.1]; decide)
  obtain ⟨r3b, c3b, f3b, v3b, b3blo, b3bhi⟩ := ct_sacc_add_ex (sw := 458) (reg := .x14)
    (regs := r3a) (mem := mkOnlineSMem st) (csrs := csrs) (by omega) (by omega) (by decide) h3b
    (by rw [f3a .x9 (by decide)]; omega)
  rw [f3a .x9 (by decide)] at b3blo b3bhi
  obtain ⟨r3c, c3c, f3c, g3c⟩ := ct_lw_ex (sw := 461) (idx := ⟨11, by decide⟩)
    (regs := r3b) (st := st) (csrs := csrs) (by omega) (by omega) (by decide) h3c
    (by
      rw [f3b .x11 (by decide) (by decide) (by decide), f3a .x11 (by decide), hr2_fix.2.1]
      decide)
  obtain ⟨r3d, c3d, f3d, v3d, b3dlo, b3dhi⟩ := ct_sacc_sub_ex (sw := 462) (reg := .x3)
    (regs := r3c) (mem := mkOnlineSMem st) (csrs := csrs) (by omega) (by omega) (by decide) h3d
    (by rw [f3c .x9 (by decide)]; omega)
  rw [f3c .x9 (by decide)] at b3dlo b3dhi
  obtain ⟨r3e, c3e, f3e, v3e, b3elo, b3ehi⟩ := ct_sacc_sub_ex (sw := 465) (reg := .x7)
    (regs := r3d) (mem := mkOnlineSMem st) (csrs := csrs) (by omega) (by omega) (by decide) h3e
    (by omega)
  obtain ⟨r3f, c3f, f3f, v3f, _, _⟩ := ct_sacc_add_ex (sw := 468) (reg := .x5)
    (regs := r3e) (mem := mkOnlineSMem st) (csrs := csrs) (by omega) (by omega) (by decide) h3f
    (by omega)
  obtain ⟨r3, c3s, f3s, v3s, b3lo, b3hi⟩ := ct_sacc_shift_ex (sw := 471)
    (regs := r3f) (mem := mkOnlineSMem st) (csrs := csrs) (by omega) (by omega) h3g
  have hr3_fix : r3.get .x2 = 0x0ed0#32 ∧ r3.get .x11 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 8) ∧
      r3.get .x12 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 16) ∧
      r3.get .x10 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 28) ∧
      r3.get .x5 = st ⟨8, by decide⟩ ∧ r3.get .x6 = st ⟨9, by decide⟩ ∧
      r3.get .x7 = st ⟨10, by decide⟩ ∧ r3.get .x3 = st ⟨11, by decide⟩ := by
    have hpass : ∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r ≠ .x14 → r ≠ .x3 → r3.get r = r2.get r :=
      fun r h8 h9 h13 h14 h3 => by
        rw [f3s r h8 h9, f3f r h8 h9 h13, f3e r h8 h9 h13, f3d r h8 h9 h13,
          f3c r h3, f3b r h8 h9 h13, f3a r h14]
    exact ⟨(hpass .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr2_fix.1,
      (hpass .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr2_fix.2.1,
      (hpass .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr2_fix.2.2.1,
      (hpass .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        hr2_fix.2.2.2.1,
      (hpass .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        hr2_fix.2.2.2.2.1,
      (hpass .x6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        hr2_fix.2.2.2.2.2.1,
      (hpass .x7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        hr2_fix.2.2.2.2.2.2,
      by rw [f3s .x3 (by decide) (by decide), f3f .x3 (by decide) (by decide) (by decide),
        f3e .x3 (by decide) (by decide) (by decide),
        f3d .x3 (by decide) (by decide) (by decide), g3c]⟩
  -- k = 4 (473..492): stores q[0] at slot 28
  unfold barrettStep2K4Specs at hK4; simp only [List.append_assoc] at hK4
  have h4a := checkWordSpecs_append_left hK4
  have h4r1 := checkWordSpecs_append_right_eq hK4 (sw' := 474) rfl
  have h4b := checkWordSpecs_append_left h4r1
  have h4r2 := checkWordSpecs_append_right_eq h4r1 (sw' := 477) (by simp [saccAddWordSpecs])
  have h4c := checkWordSpecs_append_left h4r2
  have h4r3 := checkWordSpecs_append_right_eq h4r2 (sw' := 480) (by simp [saccAddWordSpecs])
  have h4d := checkWordSpecs_append_left h4r3
  have h4r4 := checkWordSpecs_append_right_eq h4r3 (sw' := 483) (by simp [saccAddWordSpecs])
  have h4e := checkWordSpecs_append_left h4r4
  have h4r5 := checkWordSpecs_append_right_eq h4r4 (sw' := 484) rfl
  have h4f := checkWordSpecs_append_left h4r5
  have h4r6 := checkWordSpecs_append_right_eq h4r5 (sw' := 487) (by simp [saccSubWordSpecs])
  have h4g := checkWordSpecs_append_left h4r6
  have h4r7 := checkWordSpecs_append_right_eq h4r6 (sw' := 490) (by simp [saccSubWordSpecs])
  have h4sw := checkWordSpecs_append_left h4r7
  have h4sh := checkWordSpecs_append_right_eq h4r7 (sw' := 491) rfl
  obtain ⟨r4a, c4a, f4a, g4a⟩ := ct_lw_ex (sw := 473) (idx := ⟨20, by decide⟩)
    (regs := r3) (st := st) (csrs := csrs) (by omega) (by omega) (by decide) h4a
    (by rw [hr3_fix.2.2.1]; decide)
  obtain ⟨r4b, c4b, f4b, v4b, b4blo, b4bhi⟩ := ct_sacc_add_ex (sw := 474) (reg := .x14)
    (regs := r4a) (mem := mkOnlineSMem st) (csrs := csrs) (by omega) (by omega) (by decide) h4b
    (by rw [f4a .x9 (by decide)]; omega)
  rw [f4a .x9 (by decide)] at b4blo b4bhi
  obtain ⟨r4c, c4c, f4c, v4c, b4clo, b4chi⟩ := ct_sacc_add_ex (sw := 477) (reg := .x5)
    (regs := r4b) (mem := mkOnlineSMem st) (csrs := csrs) (by omega) (by omega) (by decide) h4c
    (by omega)
  obtain ⟨r4d, c4d, f4d, v4d, b4dlo, b4dhi⟩ := ct_sacc_add_ex (sw := 480) (reg := .x6)
    (regs := r4c) (mem := mkOnlineSMem st) (csrs := csrs) (by omega) (by omega) (by decide) h4d
    (by omega)
  obtain ⟨r4e, c4e, f4e, g4e⟩ := ct_lw_ex (sw := 483) (idx := ⟨12, by decide⟩)
    (regs := r4d) (st := st) (csrs := csrs) (by omega) (by omega) (by decide) h4e
    (by
      rw [f4d .x11 (by decide) (by decide) (by decide),
        f4c .x11 (by decide) (by decide) (by decide),
        f4b .x11 (by decide) (by decide) (by decide), f4a .x11 (by decide), hr3_fix.2.1]
      decide)
  obtain ⟨r4f, c4f, f4f, v4f, b4flo, b4fhi⟩ := ct_sacc_sub_ex (sw := 484) (reg := .x4)
    (regs := r4e) (mem := mkOnlineSMem st) (csrs := csrs) (by omega) (by omega) (by decide) h4f
    (by rw [f4e .x9 (by decide)]; omega)
  rw [f4e .x9 (by decide)] at b4flo b4fhi
  obtain ⟨r4g, c4g, f4g, v4g, _, _⟩ := ct_sacc_sub_ex (sw := 487) (reg := .x3)
    (regs := r4f) (mem := mkOnlineSMem st) (csrs := csrs) (by omega) (by omega) (by decide) h4g
    (by omega)
  have h4pass : ∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r ≠ .x14 → r ≠ .x4 → r4g.get r = r3.get r :=
    fun r h8 h9 h13 h14 h4 => by
      rw [f4g r h8 h9 h13, f4f r h8 h9 h13, f4e r h4, f4d r h8 h9 h13,
        f4c r h8 h9 h13, f4b r h8 h9 h13, f4a r h14]
  have c4sw := ct_sw_s0_ex (sw := 490) (idx := ⟨28, by decide⟩)
    (regs := r4g) (st := st) (csrs := csrs) (by omega) (by omega) h4sw
    (by rw [h4pass .x10 (by decide) (by decide) (by decide) (by decide) (by decide),
      hr3_fix.2.2.2.1]; decide)
  let st1 := stackSet st ⟨28, by decide⟩ (r4g.get .x8)
  obtain ⟨r4, c4s, f4s, v4s, b4lo, b4hi⟩ := ct_sacc_shift_ex (sw := 491)
    (regs := r4g) (mem := mkOnlineSMem st1) (csrs := csrs) (by omega) (by omega) h4sh
  refine ⟨r4, r0a.get .x8, r1e.get .x8, r2e.get .x8, r3f.get .x8, r4g.get .x8,
    (r0a.get .x9).toInt, (r1e.get .x9).toInt, (r2e.get .x9).toInt,
    (r3f.get .x9).toInt, (r4g.get .x9).toInt, ?_,
    (f4s .x2 (by decide) (by decide)).trans
      ((h4pass .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr3_fix.1),
    (f4s .x11 (by decide) (by decide)).trans
      ((h4pass .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr3_fix.2.1),
    (f4s .x12 (by decide) (by decide)).trans
      ((h4pass .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        hr3_fix.2.2.1),
    (f4s .x10 (by decide) (by decide)).trans
      ((h4pass .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        hr3_fix.2.2.2.1),
    (f4s .x6 (by decide) (by decide)).trans
      ((h4pass .x6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        hr3_fix.2.2.2.2.2.1),
    (f4s .x7 (by decide) (by decide)).trans
      ((h4pass .x7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        hr3_fix.2.2.2.2.2.2.1),
    (f4s .x3 (by decide) (by decide)).trans
      ((h4pass .x3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        hr3_fix.2.2.2.2.2.2.2),
    by rw [f4s .x4 (by decide) (by decide), f4g .x4 (by decide) (by decide) (by decide),
      f4f .x4 (by decide) (by decide) (by decide), g4e],
    v4s, b4lo, b4hi, ?_, ?_, ?_, ?_, ?_⟩
  · have hP0 :=
      (((((s420.trans s421).trans s422).trans s423).trans s424).trans s425).trans (c0a.trans c0s)
    have hP1 := ((((c1a.trans c1b).trans c1c).trans c1d).trans c1e).trans c1s
    have hP2 := ((((c2a.trans c2b).trans c2c).trans c2d).trans c2e).trans c2s
    have hP3 := (((((c3a.trans c3b).trans c3c).trans c3d).trans c3e).trans c3f).trans c3s
    have hP4 := (((((((c4a.trans c4b).trans c4c).trans c4d).trans c4e).trans c4f).trans c4g).trans
      c4sw).trans c4s
    simpa [barrettStep2LoLeak, List.append_assoc, p1, p2, p3, p4, p5, p6, st1] using
      (((hP0.trans hP1).trans hP2).trans hP3).trans hP4
  · rw [← saccVal_eq, v0a, hp6_v.1, hp6_v.2.2.1]
  · rw [← saccVal_eq, v1e, v1d, f1c .x8 (by decide), f1c .x9 (by decide), v1b,
      f1a .x8 (by decide), f1a .x9 (by decide), v0s, g1a, g1c,
      f1d .x5 (by decide) (by decide) (by decide), f1c .x5 (by decide),
      f1b .x5 (by decide) (by decide) (by decide), f1a .x5 (by decide), hr0_fix.2.2.2.2]
  · rw [← saccVal_eq, v2e, v2d, f2c .x8 (by decide), f2c .x9 (by decide), v2b,
      f2a .x8 (by decide), f2a .x9 (by decide), v1s, g2a, g2c,
      f2d .x6 (by decide) (by decide) (by decide), f2c .x6 (by decide),
      f2b .x6 (by decide) (by decide) (by decide), f2a .x6 (by decide), hr1_fix.2.2.2.2.2]
  · rw [← saccVal_eq, v3f, v3e, v3d, f3c .x8 (by decide), f3c .x9 (by decide), v3b,
      f3a .x8 (by decide), f3a .x9 (by decide), v2s, g3a, g3c,
      f3e .x5 (by decide) (by decide) (by decide), f3d .x5 (by decide) (by decide) (by decide),
      f3c .x5 (by decide), f3b .x5 (by decide) (by decide) (by decide), f3a .x5 (by decide),
      hr2_fix.2.2.2.2.1, f3d .x7 (by decide) (by decide) (by decide), f3c .x7 (by decide),
      f3b .x7 (by decide) (by decide) (by decide), f3a .x7 (by decide), hr2_fix.2.2.2.2.2.2]
  · rw [← saccVal_eq, v4g, v4f, f4e .x8 (by decide), f4e .x9 (by decide), v4d, v4c, v4b,
      f4a .x8 (by decide), f4a .x9 (by decide), v3s, g4a, g4e,
      f4b .x5 (by decide) (by decide) (by decide), f4a .x5 (by decide), hr3_fix.2.2.2.2.1,
      f4c .x6 (by decide) (by decide) (by decide), f4b .x6 (by decide) (by decide) (by decide),
      f4a .x6 (by decide), hr3_fix.2.2.2.2.2.1,
      f4f .x3 (by decide) (by decide) (by decide), f4e .x3 (by decide),
      f4d .x3 (by decide) (by decide) (by decide), f4c .x3 (by decide) (by decide) (by decide),
      f4b .x3 (by decide) (by decide) (by decide), f4a .x3 (by decide), hr3_fix.2.2.2.2.2.2.2]

noncomputable def barrettStep2HiLeak : LeakTrace 32 :=
  [ .fetch (BitVec.ofNat 32 (4 * 493)) 2, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 21)) .W32
  , .fetch (BitVec.ofNat 32 (4 * 493 + 2)) 2, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 13)) .W32
  , .fetch (BitVec.ofNat 32 (4 * 494)) 2, .fetch (BitVec.ofNat 32 (4 * 494 + 2)) 2 ] ++
  fetch3Leak (4 * 495) ++ fetch3Leak (4 * 498) ++ fetch3Leak (4 * 501) ++
  fetch3Leak (4 * 504) ++ fetch3Leak (4 * 507) ++
  [ .fetch (BitVec.ofNat 32 (4 * 510)) 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * 29)) .W32 ] ++
  fetch2Leak (4 * 511) ++
  [ .fetch (BitVec.ofNat 32 (4 * 513)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 22)) .W32 ] ++
  fetch3Leak (4 * 514) ++ fetch3Leak (4 * 517) ++ fetch3Leak (4 * 520) ++
  [ .fetch (BitVec.ofNat 32 (4 * 523)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 14)) .W32 ] ++
  fetch3Leak (4 * 524) ++ fetch3Leak (4 * 527) ++
  [ .fetch (BitVec.ofNat 32 (4 * 530)) 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * 30)) .W32 ] ++
  fetch2Leak (4 * 531) ++
  [ .fetch (BitVec.ofNat 32 (4 * 533)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 23)) .W32 ] ++
  fetch3Leak (4 * 534) ++ fetch3Leak (4 * 537) ++ fetch3Leak (4 * 540) ++
  [ .fetch (BitVec.ofNat 32 (4 * 543)) 4, .load (0x0ed0#32 + BitVec.ofNat 32 (4 * 15)) .W32 ] ++
  fetch3Leak (4 * 544) ++ fetch3Leak (4 * 547) ++
  [ .fetch (BitVec.ofNat 32 (4 * 550)) 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * 31)) .W32 ] ++
  fetch2Leak (4 * 551) ++
  fetch3Leak (4 * 553) ++ fetch3Leak (4 * 556) ++ fetch3Leak (4 * 559) ++
  [ .fetch (BitVec.ofNat 32 (4 * 562)) 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * 32)) .W32 ] ++
  fetch2Leak (4 * 563) ++
  fetch3Leak (4 * 565) ++ fetch3Leak (4 * 568) ++
  [ .fetch (BitVec.ofNat 32 (4 * 571)) 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * 33)) .W32 ] ++
  fetch2Leak (4 * 572) ++
  fetch3Leak (4 * 574) ++ fetch3Leak (4 * 577) ++
  [ .fetch (BitVec.ofNat 32 (4 * 580)) 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * 34)) .W32 ] ++
  fetch2Leak (4 * 581) ++
  fetch3Leak (4 * 583) ++
  [ .fetch (BitVec.ofNat 32 (4 * 586)) 4, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * 35)) .W32 ]

/-- Step 2 second half (`k = 5..11`, words `493..586`, `0x7b4..0x92c`): stores `q[1..7]` at
slots `29..35` and yields all 7 column equations `hk5..hk11`. -/
theorem barrett_step2_hi_spec {c4 : Int}
    {regs : RegFile 32} {st : Fin 76 → BitVec 32} {csrs : CsrFile 32}
    (hsp : regs.get .x2 = 0x0ed0#32)
    (ha1 : regs.get .x11 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 8))
    (ha2 : regs.get .x12 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 16))
    (ha0 : regs.get .x10 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 28))
    (ht1 : regs.get .x6 = st ⟨9, by decide⟩) (ht2 : regs.get .x7 = st ⟨10, by decide⟩)
    (hgp : regs.get .x3 = st ⟨11, by decide⟩) (htp : regs.get .x4 = st ⟨12, by decide⟩)
    (hsacc : saccVal (regs.get .x8) (regs.get .x9) = c4)
    (hlo4 : -1 ≤ (regs.get .x9).toInt) (hhi4 : (regs.get .x9).toInt ≤ 0) :
    ∃ (regs' : RegFile 32) (q1 q2 q3 q4 q5 q6 q7 : BitVec 32)
      (c5 c6 c7 c8 c9 c10 c11 : Int),
      let st' := stackSet (stackSet (stackSet (stackSet (stackSet (stackSet (stackSet st
        ⟨29, by decide⟩ q1) ⟨30, by decide⟩ q2) ⟨31, by decide⟩ q3) ⟨32, by decide⟩ q4)
        ⟨33, by decide⟩ q5) ⟨34, by decide⟩ q6) ⟨35, by decide⟩ q7
      CtReach onlineSComputeImg 0x0008#32
        ⟨⟨regs, mkOnlineSMem st, csrs⟩, Int64.ofNat 0x07b4⟩
        ⟨⟨regs', mkOnlineSMem st', csrs⟩, Int64.ofNat 0x092c⟩
        barrettStep2HiLeak ∧
      regs'.get .x2 = 0x0ed0#32 ∧
      (q1.toNat : Int) + 2 ^ 32 * c5 =
        c4 + (st ⟨21, by decide⟩).toNat + (st ⟨9, by decide⟩).toNat + (st ⟨10, by decide⟩).toNat -
          (st ⟨13, by decide⟩).toNat - (st ⟨12, by decide⟩).toNat ∧
      (q2.toNat : Int) + 2 ^ 32 * c6 =
        c5 + (st ⟨22, by decide⟩).toNat + (st ⟨10, by decide⟩).toNat + (st ⟨11, by decide⟩).toNat -
          (st ⟨14, by decide⟩).toNat - (st ⟨13, by decide⟩).toNat ∧
      (q3.toNat : Int) + 2 ^ 32 * c7 =
        c6 + (st ⟨23, by decide⟩).toNat + (st ⟨11, by decide⟩).toNat + (st ⟨12, by decide⟩).toNat -
          (st ⟨15, by decide⟩).toNat - (st ⟨14, by decide⟩).toNat ∧
      (q4.toNat : Int) + 2 ^ 32 * c8 =
        c7 + (st ⟨12, by decide⟩).toNat + (st ⟨13, by decide⟩).toNat - (st ⟨15, by decide⟩).toNat ∧
      (q5.toNat : Int) + 2 ^ 32 * c9 =
        c8 + (st ⟨13, by decide⟩).toNat + (st ⟨14, by decide⟩).toNat ∧
      (q6.toNat : Int) + 2 ^ 32 * c10 =
        c9 + (st ⟨14, by decide⟩).toNat + (st ⟨15, by decide⟩).toNat ∧
      (q7.toNat : Int) + 2 ^ 32 * c11 = c10 + (st ⟨15, by decide⟩).toNat := by
  have ⟨_, _, _, _, _, hK5, hK6, hK7, hK8⟩ := barrettStep2_words_ok
  -- k = 5 (493..512)
  unfold barrettStep2K5Specs at hK5; simp only [List.append_assoc] at hK5
  have h5p := checkWordSpecs_append_left hK5
  have h5r1 := checkWordSpecs_append_right_eq hK5 (sw' := 495) rfl
  have h5a := checkWordSpecs_append_left h5r1
  have h5r2 := checkWordSpecs_append_right_eq h5r1 (sw' := 498) (by simp [saccAddWordSpecs])
  have h5b := checkWordSpecs_append_left h5r2
  have h5r3 := checkWordSpecs_append_right_eq h5r2 (sw' := 501) (by simp [saccAddWordSpecs])
  have h5c := checkWordSpecs_append_left h5r3
  have h5r4 := checkWordSpecs_append_right_eq h5r3 (sw' := 504) (by simp [saccAddWordSpecs])
  have h5d := checkWordSpecs_append_left h5r4
  have h5r5 := checkWordSpecs_append_right_eq h5r4 (sw' := 507) (by simp [saccSubWordSpecs])
  have h5e := checkWordSpecs_append_left h5r5
  have h5r6 := checkWordSpecs_append_right_eq h5r5 (sw' := 510) (by simp [saccSubWordSpecs])
  have h5sw := checkWordSpecs_append_left h5r6
  have h5sh := checkWordSpecs_append_right_eq h5r6 (sw' := 511) rfl
  have h5fd0 := fetchDecode_compute_of_w16 h5p (i := 0) (by decide) rfl (by omega) (by omega)
  have h5fd1 := fetchDecode_compute_of_w16 h5p (i := 1) (by decide) rfl (by omega) (by omega)
  have s5p0 := ct_step_lw_stack (regs := regs) (st := st) (csrs := csrs) (pc := 4 * 493) (sz := 2)
    (idx := ⟨21, by decide⟩) (by omega) (by simpa using h5fd0.1) (by rw [ha2]; decide)
  let p5a := regs.set .x14 (st ⟨21, by decide⟩)
  have s5p1 := ct_step_lw_stack (regs := p5a) (st := st) (csrs := csrs) (pc := 4 * 493 + 2)
    (sz := 2) (idx := ⟨13, by decide⟩) (by omega) (by simpa using h5fd0.2)
    (by rw [RegFile.get_set_of_ne regs (by decide), ha1]; decide)
  let p5b := p5a.set .x15 (st ⟨13, by decide⟩)
  have s5p2 := ct_step_alu3 (d := ⟨p5b, mkOnlineSMem st, csrs⟩) (pc := 4 * 494) (sz := 2)
    (v := st ⟨13, by decide⟩) (by omega) (by simpa using h5fd1.1)
    (Or.inl ⟨.x0, .x15, rfl, by
      rw [show p5b.get .x0 = 0#32 from rfl, RegFile.get_set_same p5a (r := .x15) (by decide)]
      simp⟩)
  let p5c := p5b.set .x26 (st ⟨13, by decide⟩)
  have s5p3 := ct_step_imm (d := ⟨p5c, mkOnlineSMem st, csrs⟩) (pc := 4 * 494 + 2) (sz := 2)
    (v := 0#32) (by omega) (by simpa using h5fd1.2) (Or.inl ⟨.x0, 0, rfl, rfl⟩)
  have hset0 : p5c.set .x0 0#32 = p5c := rfl
  rw [hset0, show 4 * 494 + 2 + 2 = 4 * 495 by omega] at s5p3
  have hp5_fix : ∀ r : Reg, r ≠ .x14 → r ≠ .x15 → r ≠ .x26 → p5c.get r = regs.get r :=
    fun r h14 h15 h26 => by
      dsimp only [p5c, p5b, p5a]
      rw [RegFile.get_set_of_ne _ h26.symm, RegFile.get_set_of_ne _ h15.symm,
        RegFile.get_set_of_ne _ h14.symm]
  have hp5_14 : p5c.get .x14 = st ⟨21, by decide⟩ := by
    dsimp only [p5c, p5b, p5a]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_same _ (by decide)]
  have hp5_26 : p5c.get .x26 = st ⟨13, by decide⟩ := RegFile.get_set_same _ (by decide) _
  obtain ⟨r5a, c5a, f5a, v5a, b5alo, b5ahi⟩ := ct_sacc_add_ex (sw := 495) (reg := .x14)
    (regs := p5c) (mem := mkOnlineSMem st) (csrs := csrs) (by omega) (by omega) (by decide) h5a
    (by rw [hp5_fix .x9 (by decide) (by decide) (by decide)]; omega)
  rw [hp5_fix .x9 (by decide) (by decide) (by decide)] at b5alo b5ahi
  obtain ⟨r5b, c5b, f5b, v5b, b5blo, b5bhi⟩ := ct_sacc_add_ex (sw := 498) (reg := .x6)
    (regs := r5a) (mem := mkOnlineSMem st) (csrs := csrs) (by omega) (by omega) (by decide) h5b
    (by omega)
  obtain ⟨r5c, c5c, f5c, v5c, b5clo, b5chi⟩ := ct_sacc_add_ex (sw := 501) (reg := .x7)
    (regs := r5b) (mem := mkOnlineSMem st) (csrs := csrs) (by omega) (by omega) (by decide) h5c
    (by omega)
  obtain ⟨r5d, c5d, f5d, v5d, b5dlo, b5dhi⟩ := ct_sacc_sub_ex (sw := 504) (reg := .x26)
    (regs := r5c) (mem := mkOnlineSMem st) (csrs := csrs) (by omega) (by omega) (by decide) h5d
    (by omega)
  obtain ⟨r5e, c5e, f5e, v5e, _, _⟩ := ct_sacc_sub_ex (sw := 507) (reg := .x4)
    (regs := r5d) (mem := mkOnlineSMem st) (csrs := csrs) (by omega) (by omega) (by decide) h5e
    (by omega)
  have h5pass : ∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r5e.get r = p5c.get r := fun r h8 h9 h13 => by
    rw [f5e r h8 h9 h13, f5d r h8 h9 h13, f5c r h8 h9 h13, f5b r h8 h9 h13, f5a r h8 h9 h13]
  have c5sw := ct_sw_s0_ex (sw := 510) (idx := ⟨29, by decide⟩)
    (regs := r5e) (st := st) (csrs := csrs) (by omega) (by omega) h5sw
    (by rw [h5pass .x10 (by decide) (by decide) (by decide),
      hp5_fix .x10 (by decide) (by decide) (by decide), ha0]; decide)
  let st1 := stackSet st ⟨29, by decide⟩ (r5e.get .x8)
  obtain ⟨r5, c5s, f5s, v5s, b5lo, b5hi⟩ := ct_sacc_shift_ex (sw := 511)
    (regs := r5e) (mem := mkOnlineSMem st1) (csrs := csrs) (by omega) (by omega) h5sh
  have hr5_pass : ∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x26 →
      r5.get r = regs.get r := fun r h8 h9 h13 h14 h15 h26 => by
    rw [f5s r h8 h9, h5pass r h8 h9 h13, hp5_fix r h14 h15 h26]
  have hr5_26 : r5.get .x26 = st ⟨13, by decide⟩ := by
    rw [f5s .x26 (by decide) (by decide), h5pass .x26 (by decide) (by decide) (by decide), hp5_26]
  -- k = 6 (513..532)
  unfold barrettStep2K6Specs at hK6; simp only [List.append_assoc] at hK6
  have h6a := checkWordSpecs_append_left hK6
  have h6r1 := checkWordSpecs_append_right_eq hK6 (sw' := 514) rfl
  have h6b := checkWordSpecs_append_left h6r1
  have h6r2 := checkWordSpecs_append_right_eq h6r1 (sw' := 517) (by simp [saccAddWordSpecs])
  have h6c := checkWordSpecs_append_left h6r2
  have h6r3 := checkWordSpecs_append_right_eq h6r2 (sw' := 520) (by simp [saccAddWordSpecs])
  have h6d := checkWordSpecs_append_left h6r3
  have h6r4 := checkWordSpecs_append_right_eq h6r3 (sw' := 523) (by simp [saccAddWordSpecs])
  have h6e := checkWordSpecs_append_left h6r4
  have h6r5 := checkWordSpecs_append_right_eq h6r4 (sw' := 524) rfl
  have h6f := checkWordSpecs_append_left h6r5
  have h6r6 := checkWordSpecs_append_right_eq h6r5 (sw' := 527) (by simp [saccSubWordSpecs])
  have h6g := checkWordSpecs_append_left h6r6
  have h6r7 := checkWordSpecs_append_right_eq h6r6 (sw' := 530) (by simp [saccSubWordSpecs])
  have h6sw := checkWordSpecs_append_left h6r7
  have h6sh := checkWordSpecs_append_right_eq h6r7 (sw' := 531) rfl
  obtain ⟨r6a, c6a, f6a, g6a⟩ := ct_lw_ex (sw := 513) (idx := ⟨22, by decide⟩)
    (regs := r5) (st := st1) (csrs := csrs) (by omega) (by omega) (by decide) h6a
    (by rw [hr5_pass .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha2]; decide)
  obtain ⟨r6b, c6b, f6b, v6b, b6blo, b6bhi⟩ := ct_sacc_add_ex (sw := 514) (reg := .x14)
    (regs := r6a) (mem := mkOnlineSMem st1) (csrs := csrs) (by omega) (by omega) (by decide) h6b
    (by rw [f6a .x9 (by decide)]; omega)
  rw [f6a .x9 (by decide)] at b6blo b6bhi
  obtain ⟨r6c, c6c, f6c, v6c, b6clo, b6chi⟩ := ct_sacc_add_ex (sw := 517) (reg := .x7)
    (regs := r6b) (mem := mkOnlineSMem st1) (csrs := csrs) (by omega) (by omega) (by decide) h6c
    (by omega)
  obtain ⟨r6d, c6d, f6d, v6d, b6dlo, b6dhi⟩ := ct_sacc_add_ex (sw := 520) (reg := .x3)
    (regs := r6c) (mem := mkOnlineSMem st1) (csrs := csrs) (by omega) (by omega) (by decide) h6d
    (by omega)
  obtain ⟨r6e, c6e, f6e, g6e⟩ := ct_lw_ex (sw := 523) (idx := ⟨14, by decide⟩)
    (regs := r6d) (st := st1) (csrs := csrs) (by omega) (by omega) (by decide) h6e
    (by
      rw [f6d .x11 (by decide) (by decide) (by decide),
        f6c .x11 (by decide) (by decide) (by decide),
        f6b .x11 (by decide) (by decide) (by decide), f6a .x11 (by decide),
      hr5_pass .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha1]; decide)
  obtain ⟨r6f, c6f, f6f, v6f, b6flo, b6fhi⟩ := ct_sacc_sub_ex (sw := 524) (reg := .x27)
    (regs := r6e) (mem := mkOnlineSMem st1) (csrs := csrs) (by omega) (by omega) (by decide) h6f
    (by rw [f6e .x9 (by decide)]; omega)
  rw [f6e .x9 (by decide)] at b6flo b6fhi
  obtain ⟨r6g, c6g, f6g, v6g, _, _⟩ := ct_sacc_sub_ex (sw := 527) (reg := .x26)
    (regs := r6f) (mem := mkOnlineSMem st1) (csrs := csrs) (by omega) (by omega) (by decide) h6g
    (by omega)
  have h6pass : ∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r ≠ .x14 → r ≠ .x27 → r6g.get r = r5.get r :=
    fun r h8 h9 h13 h14 h27 => by
      rw [f6g r h8 h9 h13, f6f r h8 h9 h13, f6e r h27, f6d r h8 h9 h13,
        f6c r h8 h9 h13, f6b r h8 h9 h13, f6a r h14]
  have c6sw := ct_sw_s0_ex (sw := 530) (idx := ⟨30, by decide⟩)
    (regs := r6g) (st := st1) (csrs := csrs) (by omega) (by omega) h6sw
    (by rw [h6pass .x10 (by decide) (by decide) (by decide) (by decide) (by decide),
      hr5_pass .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha0]; decide)
  let st2 := stackSet st1 ⟨30, by decide⟩ (r6g.get .x8)
  obtain ⟨r6, c6s, f6s, v6s, b6lo, b6hi⟩ := ct_sacc_shift_ex (sw := 531)
    (regs := r6g) (mem := mkOnlineSMem st2) (csrs := csrs) (by omega) (by omega) h6sh
  have hr6_pass : ∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r ≠ .x14 → r ≠ .x27 → r6.get r = r5.get r :=
    fun r h8 h9 h13 h14 h27 => (f6s r h8 h9).trans (h6pass r h8 h9 h13 h14 h27)
  have hr6_27 : r6.get .x27 = st ⟨14, by decide⟩ := by
    rw [f6s .x27 (by decide) (by decide), f6g .x27 (by decide) (by decide) (by decide),
      f6f .x27 (by decide) (by decide) (by decide), g6e]
    exact stackSet_ne st (by decide) _
  -- k = 7 (533..552)
  unfold barrettStep2K7Specs at hK7; simp only [List.append_assoc] at hK7
  have h7a := checkWordSpecs_append_left hK7
  have h7r1 := checkWordSpecs_append_right_eq hK7 (sw' := 534) rfl
  have h7b := checkWordSpecs_append_left h7r1
  have h7r2 := checkWordSpecs_append_right_eq h7r1 (sw' := 537) (by simp [saccAddWordSpecs])
  have h7c := checkWordSpecs_append_left h7r2
  have h7r3 := checkWordSpecs_append_right_eq h7r2 (sw' := 540) (by simp [saccAddWordSpecs])
  have h7d := checkWordSpecs_append_left h7r3
  have h7r4 := checkWordSpecs_append_right_eq h7r3 (sw' := 543) (by simp [saccAddWordSpecs])
  have h7e := checkWordSpecs_append_left h7r4
  have h7r5 := checkWordSpecs_append_right_eq h7r4 (sw' := 544) rfl
  have h7f := checkWordSpecs_append_left h7r5
  have h7r6 := checkWordSpecs_append_right_eq h7r5 (sw' := 547) (by simp [saccSubWordSpecs])
  have h7g := checkWordSpecs_append_left h7r6
  have h7r7 := checkWordSpecs_append_right_eq h7r6 (sw' := 550) (by simp [saccSubWordSpecs])
  have h7sw := checkWordSpecs_append_left h7r7
  have h7sh := checkWordSpecs_append_right_eq h7r7 (sw' := 551) rfl
  obtain ⟨r7a, c7a, f7a, g7a⟩ := ct_lw_ex (sw := 533) (idx := ⟨23, by decide⟩)
    (regs := r6) (st := st2) (csrs := csrs) (by omega) (by omega) (by decide) h7a
    (by rw [hr6_pass .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
      hr5_pass .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha2]; decide)
  obtain ⟨r7b, c7b, f7b, v7b, b7blo, b7bhi⟩ := ct_sacc_add_ex (sw := 534) (reg := .x14)
    (regs := r7a) (mem := mkOnlineSMem st2) (csrs := csrs) (by omega) (by omega) (by decide) h7b
    (by rw [f7a .x9 (by decide)]; omega)
  rw [f7a .x9 (by decide)] at b7blo b7bhi
  obtain ⟨r7c, c7c, f7c, v7c, b7clo, b7chi⟩ := ct_sacc_add_ex (sw := 537) (reg := .x3)
    (regs := r7b) (mem := mkOnlineSMem st2) (csrs := csrs) (by omega) (by omega) (by decide) h7c
    (by omega)
  obtain ⟨r7d, c7d, f7d, v7d, b7dlo, b7dhi⟩ := ct_sacc_add_ex (sw := 540) (reg := .x4)
    (regs := r7c) (mem := mkOnlineSMem st2) (csrs := csrs) (by omega) (by omega) (by decide) h7d
    (by omega)
  obtain ⟨r7e, c7e, f7e, g7e⟩ := ct_lw_ex (sw := 543) (idx := ⟨15, by decide⟩)
    (regs := r7d) (st := st2) (csrs := csrs) (by omega) (by omega) (by decide) h7e
    (by
      rw [f7d .x11 (by decide) (by decide) (by decide),
        f7c .x11 (by decide) (by decide) (by decide),
        f7b .x11 (by decide) (by decide) (by decide), f7a .x11 (by decide),
      hr6_pass .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
      hr5_pass .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha1]; decide)
  obtain ⟨r7f, c7f, f7f, v7f, b7flo, b7fhi⟩ := ct_sacc_sub_ex (sw := 544) (reg := .x5)
    (regs := r7e) (mem := mkOnlineSMem st2) (csrs := csrs) (by omega) (by omega) (by decide) h7f
    (by rw [f7e .x9 (by decide)]; omega)
  rw [f7e .x9 (by decide)] at b7flo b7fhi
  obtain ⟨r7g, c7g, f7g, v7g, _, _⟩ := ct_sacc_sub_ex (sw := 547) (reg := .x27)
    (regs := r7f) (mem := mkOnlineSMem st2) (csrs := csrs) (by omega) (by omega) (by decide) h7g
    (by omega)
  have h7pass : ∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r ≠ .x14 → r ≠ .x5 → r7g.get r = r6.get r :=
    fun r h8 h9 h13 h14 h5 => by
      rw [f7g r h8 h9 h13, f7f r h8 h9 h13, f7e r h5, f7d r h8 h9 h13,
        f7c r h8 h9 h13, f7b r h8 h9 h13, f7a r h14]
  have c7sw := ct_sw_s0_ex (sw := 550) (idx := ⟨31, by decide⟩)
    (regs := r7g) (st := st2) (csrs := csrs) (by omega) (by omega) h7sw
    (by rw [h7pass .x10 (by decide) (by decide) (by decide) (by decide) (by decide),
      hr6_pass .x10 (by decide) (by decide) (by decide) (by decide) (by decide),
      hr5_pass .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha0]; decide)
  let st3 := stackSet st2 ⟨31, by decide⟩ (r7g.get .x8)
  obtain ⟨r7, c7s, f7s, v7s, b7lo, b7hi⟩ := ct_sacc_shift_ex (sw := 551)
    (regs := r7g) (mem := mkOnlineSMem st3) (csrs := csrs) (by omega) (by omega) h7sh
  have hr7_pass : ∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r ≠ .x14 → r ≠ .x5 → r7.get r = r6.get r :=
    fun r h8 h9 h13 h14 h5 => (f7s r h8 h9).trans (h7pass r h8 h9 h13 h14 h5)
  have hr7_5 : r7.get .x5 = st ⟨15, by decide⟩ := by
    rw [f7s .x5 (by decide) (by decide), f7g .x5 (by decide) (by decide) (by decide),
      f7f .x5 (by decide) (by decide) (by decide), g7e]
    simp only [st2, st1]
    rw [stackSet_ne _ (by decide), stackSet_ne _ (by decide)]
  -- k = 8..11 (553..586)
  unfold barrettStep2K8to11Specs at hK8; simp only [List.append_assoc] at hK8
  have h8a := checkWordSpecs_append_left hK8
  have h8r1 := checkWordSpecs_append_right_eq hK8 (sw' := 556) (by simp [saccAddWordSpecs])
  have h8b := checkWordSpecs_append_left h8r1
  have h8r2 := checkWordSpecs_append_right_eq h8r1 (sw' := 559) (by simp [saccAddWordSpecs])
  have h8c := checkWordSpecs_append_left h8r2
  have h8r3 := checkWordSpecs_append_right_eq h8r2 (sw' := 562) (by simp [saccSubWordSpecs])
  have h8sw := checkWordSpecs_append_left h8r3
  have h8r4 := checkWordSpecs_append_right_eq h8r3 (sw' := 563) rfl
  have h8sh := checkWordSpecs_append_left h8r4
  have h9r0 := checkWordSpecs_append_right_eq h8r4 (sw' := 565) (by simp [saccShiftWordSpecs])
  have h9a := checkWordSpecs_append_left h9r0
  have h9r1 := checkWordSpecs_append_right_eq h9r0 (sw' := 568) (by simp [saccAddWordSpecs])
  have h9b := checkWordSpecs_append_left h9r1
  have h9r2 := checkWordSpecs_append_right_eq h9r1 (sw' := 571) (by simp [saccAddWordSpecs])
  have h9sw := checkWordSpecs_append_left h9r2
  have h9r3 := checkWordSpecs_append_right_eq h9r2 (sw' := 572) rfl
  have h9sh := checkWordSpecs_append_left h9r3
  have h10r0 := checkWordSpecs_append_right_eq h9r3 (sw' := 574) (by simp [saccShiftWordSpecs])
  have h10a := checkWordSpecs_append_left h10r0
  have h10r1 := checkWordSpecs_append_right_eq h10r0 (sw' := 577) (by simp [saccAddWordSpecs])
  have h10b := checkWordSpecs_append_left h10r1
  have h10r2 := checkWordSpecs_append_right_eq h10r1 (sw' := 580) (by simp [saccAddWordSpecs])
  have h10sw := checkWordSpecs_append_left h10r2
  have h10r3 := checkWordSpecs_append_right_eq h10r2 (sw' := 581) rfl
  have h10sh := checkWordSpecs_append_left h10r3
  have h11r0 := checkWordSpecs_append_right_eq h10r3 (sw' := 583) (by simp [saccShiftWordSpecs])
  have h11a := checkWordSpecs_append_left h11r0
  have h11sw := checkWordSpecs_append_right_eq h11r0 (sw' := 586) (by simp [saccAddWordSpecs])
  have hr7_a0 : r7.get .x10 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 28) := by
    rw [hr7_pass .x10 (by decide) (by decide) (by decide) (by decide) (by decide),
      hr6_pass .x10 (by decide) (by decide) (by decide) (by decide) (by decide),
      hr5_pass .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ha0]
  have hr7_sp : r7.get .x2 = 0x0ed0#32 := by
    rw [hr7_pass .x2 (by decide) (by decide) (by decide) (by decide) (by decide),
      hr6_pass .x2 (by decide) (by decide) (by decide) (by decide) (by decide),
      hr5_pass .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsp]
  have hr7_4 : r7.get .x4 = st ⟨12, by decide⟩ := by
    rw [hr7_pass .x4 (by decide) (by decide) (by decide) (by decide) (by decide),
      hr6_pass .x4 (by decide) (by decide) (by decide) (by decide) (by decide),
      hr5_pass .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), htp]
  have hr7_26 : r7.get .x26 = st ⟨13, by decide⟩ := by
    rw [hr7_pass .x26 (by decide) (by decide) (by decide) (by decide) (by decide),
      hr6_pass .x26 (by decide) (by decide) (by decide) (by decide) (by decide), hr5_26]
  have hr7_27 : r7.get .x27 = st ⟨14, by decide⟩ := by
    rw [hr7_pass .x27 (by decide) (by decide) (by decide) (by decide) (by decide), hr6_27]
  -- k = 8
  obtain ⟨r8a, c8a, f8a, v8a, b8alo, b8ahi⟩ := ct_sacc_add_ex (sw := 553) (reg := .x4)
    (regs := r7) (mem := mkOnlineSMem st3) (csrs := csrs) (by omega) (by omega) (by decide)
    h8a (by omega)
  obtain ⟨r8b, c8b, f8b, v8b, b8blo, b8bhi⟩ := ct_sacc_add_ex (sw := 556) (reg := .x26)
    (regs := r8a) (mem := mkOnlineSMem st3) (csrs := csrs) (by omega) (by omega) (by decide)
    h8b (by omega)
  obtain ⟨r8c, c8c, f8c, v8c, _, _⟩ := ct_sacc_sub_ex (sw := 559) (reg := .x5)
    (regs := r8b) (mem := mkOnlineSMem st3) (csrs := csrs) (by omega) (by omega) (by decide)
    h8c (by omega)
  have h8p : ∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r8c.get r = r7.get r := fun r h8 h9 h13 => by
    rw [f8c r h8 h9 h13, f8b r h8 h9 h13, f8a r h8 h9 h13]
  have c8sw := ct_sw_s0_ex (sw := 562) (idx := ⟨32, by decide⟩)
    (regs := r8c) (st := st3) (csrs := csrs) (by omega) (by omega) h8sw
    (by rw [h8p .x10 (by decide) (by decide) (by decide), hr7_a0]; decide)
  let st4 := stackSet st3 ⟨32, by decide⟩ (r8c.get .x8)
  obtain ⟨r8, c8s, f8s, v8s, b8lo, b8hi⟩ := ct_sacc_shift_ex (sw := 563)
    (regs := r8c) (mem := mkOnlineSMem st4) (csrs := csrs) (by omega) (by omega) h8sh
  have hr8p : ∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r8.get r = r7.get r := fun r h8 h9 h13 =>
    (f8s r h8 h9).trans (h8p r h8 h9 h13)
  -- k = 9
  obtain ⟨r9a, c9a, f9a, v9a, b9alo, b9ahi⟩ := ct_sacc_add_ex (sw := 565) (reg := .x26)
    (regs := r8) (mem := mkOnlineSMem st4) (csrs := csrs) (by omega) (by omega) (by decide)
    h9a (by omega)
  obtain ⟨r9b, c9b, f9b, v9b, _, _⟩ := ct_sacc_add_ex (sw := 568) (reg := .x27)
    (regs := r9a) (mem := mkOnlineSMem st4) (csrs := csrs) (by omega) (by omega) (by decide)
    h9b (by omega)
  have h9p : ∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r9b.get r = r7.get r := fun r h8 h9 h13 => by
    rw [f9b r h8 h9 h13, f9a r h8 h9 h13, hr8p r h8 h9 h13]
  have c9sw := ct_sw_s0_ex (sw := 571) (idx := ⟨33, by decide⟩)
    (regs := r9b) (st := st4) (csrs := csrs) (by omega) (by omega) h9sw
    (by rw [h9p .x10 (by decide) (by decide) (by decide), hr7_a0]; decide)
  let st5 := stackSet st4 ⟨33, by decide⟩ (r9b.get .x8)
  obtain ⟨r9, c9s, f9s, v9s, b9lo, b9hi⟩ := ct_sacc_shift_ex (sw := 572)
    (regs := r9b) (mem := mkOnlineSMem st5) (csrs := csrs) (by omega) (by omega) h9sh
  have hr9p : ∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r9.get r = r7.get r := fun r h8 h9 h13 =>
    (f9s r h8 h9).trans (h9p r h8 h9 h13)
  -- k = 10
  obtain ⟨r10a, c10a, f10a, v10a, b10alo, b10ahi⟩ := ct_sacc_add_ex (sw := 574) (reg := .x27)
    (regs := r9) (mem := mkOnlineSMem st5) (csrs := csrs) (by omega) (by omega) (by decide)
    h10a (by omega)
  obtain ⟨r10b, c10b, f10b, v10b, _, _⟩ := ct_sacc_add_ex (sw := 577) (reg := .x5)
    (regs := r10a) (mem := mkOnlineSMem st5) (csrs := csrs) (by omega) (by omega) (by decide)
    h10b (by omega)
  have h10p : ∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r10b.get r = r7.get r := fun r h8 h9 h13 => by
    rw [f10b r h8 h9 h13, f10a r h8 h9 h13, hr9p r h8 h9 h13]
  have c10sw := ct_sw_s0_ex (sw := 580) (idx := ⟨34, by decide⟩)
    (regs := r10b) (st := st5) (csrs := csrs) (by omega) (by omega) h10sw
    (by rw [h10p .x10 (by decide) (by decide) (by decide), hr7_a0]; decide)
  let st6 := stackSet st5 ⟨34, by decide⟩ (r10b.get .x8)
  obtain ⟨r10, c10s, f10s, v10s, b10lo, b10hi⟩ := ct_sacc_shift_ex (sw := 581)
    (regs := r10b) (mem := mkOnlineSMem st6) (csrs := csrs) (by omega) (by omega) h10sh
  have hr10p : ∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r10.get r = r7.get r := fun r h8 h9 h13 =>
    (f10s r h8 h9).trans (h10p r h8 h9 h13)
  -- k = 11
  obtain ⟨r11, c11a, f11a, v11a, _, _⟩ := ct_sacc_add_ex (sw := 583) (reg := .x5)
    (regs := r10) (mem := mkOnlineSMem st6) (csrs := csrs) (by omega) (by omega) (by decide)
    h11a (by omega)
  have c11sw := ct_sw_s0_ex (sw := 586) (idx := ⟨35, by decide⟩)
    (regs := r11) (st := st6) (csrs := csrs) (by omega) (by omega) h11sw
    (by
      rw [f11a .x10 (by decide) (by decide) (by decide),
        hr10p .x10 (by decide) (by decide) (by decide), hr7_a0]
      decide)
  refine ⟨r11, r5e.get .x8, r6g.get .x8, r7g.get .x8, r8c.get .x8, r9b.get .x8, r10b.get .x8,
    r11.get .x8, (r5e.get .x9).toInt, (r6g.get .x9).toInt, (r7g.get .x9).toInt,
    (r8c.get .x9).toInt, (r9b.get .x9).toInt, (r10b.get .x9).toInt, (r11.get .x9).toInt, ?_,
    (f11a .x2 (by decide) (by decide) (by decide)).trans
      ((hr10p .x2 (by decide) (by decide) (by decide)).trans hr7_sp),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hP5 := (((((((((s5p0.trans s5p1).trans s5p2).trans s5p3).trans c5a).trans c5b).trans
      c5c).trans c5d).trans c5e).trans c5sw).trans c5s
    have hP6 := (((((((c6a.trans c6b).trans c6c).trans c6d).trans c6e).trans c6f).trans c6g).trans
      c6sw).trans c6s
    have hP7 := (((((((c7a.trans c7b).trans c7c).trans c7d).trans c7e).trans c7f).trans c7g).trans
      c7sw).trans c7s
    have hP8 := (((c8a.trans c8b).trans c8c).trans c8sw).trans c8s
    have hP9 := ((c9a.trans c9b).trans c9sw).trans c9s
    have hP10 := ((c10a.trans c10b).trans c10sw).trans c10s
    have hP11 := c11a.trans c11sw
    simpa [barrettStep2HiLeak, List.append_assoc, p5a, p5b, p5c, st1, st2, st3, st4, st5, st6]
      using (((((hP5.trans hP6).trans hP7).trans hP8).trans hP9).trans hP10).trans hP11
  · rw [← saccVal_eq, v5e, v5d, v5c, v5b, v5a, hp5_fix .x8 (by decide) (by decide) (by decide),
      hp5_fix .x9 (by decide) (by decide) (by decide), hsacc, hp5_14,
      f5a .x6 (by decide) (by decide) (by decide),
      hp5_fix .x6 (by decide) (by decide) (by decide), ht1,
      f5b .x7 (by decide) (by decide) (by decide), f5a .x7 (by decide) (by decide) (by decide),
      hp5_fix .x7 (by decide) (by decide) (by decide), ht2,
      f5c .x26 (by decide) (by decide) (by decide), f5b .x26 (by decide) (by decide) (by decide),
      f5a .x26 (by decide) (by decide) (by decide), hp5_26,
      f5d .x4 (by decide) (by decide) (by decide), f5c .x4 (by decide) (by decide) (by decide),
      f5b .x4 (by decide) (by decide) (by decide), f5a .x4 (by decide) (by decide) (by decide),
      hp5_fix .x4 (by decide) (by decide) (by decide), htp]
  · rw [← saccVal_eq, v6g, v6f, f6e .x8 (by decide), f6e .x9 (by decide), v6d, v6c, v6b,
      f6a .x8 (by decide), f6a .x9 (by decide), v5s, g6a, g6e]
    dsimp only [st1]
    rw [stackSet_ne st (by decide), stackSet_ne st (by decide),
      f6b .x7 (by decide) (by decide) (by decide), f6a .x7 (by decide),
      hr5_pass .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ht2,
      f6c .x3 (by decide) (by decide) (by decide), f6b .x3 (by decide) (by decide) (by decide),
      f6a .x3 (by decide),
      hr5_pass .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hgp,
      f6f .x26 (by decide) (by decide) (by decide), f6e .x26 (by decide),
      f6d .x26 (by decide) (by decide) (by decide), f6c .x26 (by decide) (by decide) (by decide),
      f6b .x26 (by decide) (by decide) (by decide), f6a .x26 (by decide), hr5_26]
  · rw [← saccVal_eq, v7g, v7f, f7e .x8 (by decide), f7e .x9 (by decide), v7d, v7c, v7b,
      f7a .x8 (by decide), f7a .x9 (by decide), v6s, g7a, g7e]
    simp only [st2, st1]
    rw [stackSet_ne _ (by decide), stackSet_ne _ (by decide),
      stackSet_ne _ (by decide), stackSet_ne _ (by decide),
      f7b .x3 (by decide) (by decide) (by decide), f7a .x3 (by decide),
      hr6_pass .x3 (by decide) (by decide) (by decide) (by decide) (by decide),
      hr5_pass .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hgp,
      f7c .x4 (by decide) (by decide) (by decide), f7b .x4 (by decide) (by decide) (by decide),
      f7a .x4 (by decide),
      hr6_pass .x4 (by decide) (by decide) (by decide) (by decide) (by decide),
      hr5_pass .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), htp,
      f7f .x27 (by decide) (by decide) (by decide), f7e .x27 (by decide),
      f7d .x27 (by decide) (by decide) (by decide), f7c .x27 (by decide) (by decide) (by decide),
      f7b .x27 (by decide) (by decide) (by decide), f7a .x27 (by decide), hr6_27]
  · rw [← saccVal_eq, v8c, v8b, v8a, v7s, hr7_4,
      f8a .x26 (by decide) (by decide) (by decide), hr7_26,
      f8b .x5 (by decide) (by decide) (by decide),
      f8a .x5 (by decide) (by decide) (by decide), hr7_5]
  · rw [← saccVal_eq, v9b, v9a, v8s, hr8p .x26 (by decide) (by decide) (by decide), hr7_26,
      f9a .x27 (by decide) (by decide) (by decide),
      hr8p .x27 (by decide) (by decide) (by decide), hr7_27]
  · rw [← saccVal_eq, v10b, v10a, v9s, hr9p .x27 (by decide) (by decide) (by decide), hr7_27,
      f10a .x5 (by decide) (by decide) (by decide),
      hr9p .x5 (by decide) (by decide) (by decide), hr7_5]
  · rw [← saccVal_eq, v11a, v10s, hr10p .x5 (by decide) (by decide) (by decide), hr7_5]

noncomputable def barrettStep2Leak : LeakTrace 32 :=
  barrettStep2LoLeak ++ barrettStep2HiLeak

/-- **Headline (`barrett_mod_n` Step 2, `0x0690..0x092c`):**
For `T = evalWords32 (stackSlice st 0 16) < n256 * 2^256` with `M[0..7]` in slots `16..23`,
computes exact `q[0..7] = onlineSBarrettQ T` in stack slots `28..35`, preserving all other slots. -/
theorem barrett_step2_spec {T : Nat} (hT : T < n256 * 2 ^ 256)
    {regs : RegFile 32} {st : Fin 76 → BitVec 32} {csrs : CsrFile 32}
    (hsp : regs.get .x2 = 0x0ed0#32)
    (hH : evalWords32 (stackSlice st 8 8 (by decide)) = T / 2 ^ 256)
    (hM : evalWords32 (stackSlice st 16 8 (by decide)) = (T / 2 ^ 256 / 2 ^ 128) * muNLo4) :
    ∃ (regs' : RegFile 32) (st' : Fin 76 → BitVec 32),
      CtReach onlineSComputeImg 0x0008#32
        ⟨⟨regs, mkOnlineSMem st, csrs⟩, Int64.ofNat 0x0690⟩
        ⟨⟨regs', mkOnlineSMem st', csrs⟩, Int64.ofNat 0x092c⟩
        barrettStep2Leak ∧
      regs'.get .x2 = 0x0ed0#32 ∧
      (∀ i : Fin 76, ¬(28 ≤ i.val ∧ i.val < 36) → st' i = st i) ∧
      evalWords32 (stackSlice st' 28 8 (by decide)) = onlineSBarrettQ T := by
  obtain ⟨rLo, u0, u1, u2, u3, q0, c0, c1, c2, c3, c4, cLo, hspLo, ha1Lo, ha2Lo, ha0Lo,
    ht1, ht2, hgp, htp, hsacc, hlo4, hhi4, hk0, hk1, hk2, hk3, hk4⟩ :=
    barrett_step2_lo_spec (regs := regs) (st := st) (csrs := csrs) hsp
  let st0 := stackSet st ⟨28, by decide⟩ q0
  have hst0_lt : ∀ i : Fin 76, i.val < 28 → st0 i = st i := fun i hi =>
    stackSet_ne st (by simp only [ne_eq, Fin.ext_iff]; omega) q0
  obtain ⟨rHi, q1, q2, q3, q4, q5, q6, q7, c5, c6, c7, c8, c9, c10, c11, cHi, hspHi,
    hk5, hk6, hk7, hk8, hk9, hk10, hk11⟩ :=
    barrett_step2_hi_spec (regs := rLo) (st := st0) (csrs := csrs)
      hspLo ha1Lo ha2Lo ha0Lo
      (by rw [ht1, hst0_lt _ (by decide)]) (by rw [ht2, hst0_lt _ (by decide)])
      (by rw [hgp, hst0_lt _ (by decide)]) (by rw [htp, hst0_lt _ (by decide)])
      hsacc hlo4 hhi4
  let st' := stackSet (stackSet (stackSet (stackSet (stackSet (stackSet (stackSet st0
    ⟨29, by decide⟩ q1) ⟨30, by decide⟩ q2) ⟨31, by decide⟩ q3) ⟨32, by decide⟩ q4)
    ⟨33, by decide⟩ q5) ⟨34, by decide⟩ q6) ⟨35, by decide⟩ q7
  refine ⟨rHi, st', by simpa [barrettStep2Leak, st', st0] using cLo.trans cHi, hspHi, ?_, ?_⟩
  · intro i hi
    simp only [st', st0]
    repeat (rw [stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega)])
  · have hQ : stackSlice st' 28 8 (by decide) = [q0, q1, q2, q3, q4, q5, q6, q7] := by
      have hQlo : stackSlice st' 28 4 (by decide) = [q0, q1, q2, q3] := by
        have hEq : stackSlice st' 28 4 (by decide) =
            stackSlice (stackSet (stackSet (stackSet (stackSet st ⟨28, by decide⟩ q0)
              ⟨29, by decide⟩ q1) ⟨30, by decide⟩ q2) ⟨31, by decide⟩ q3) 28 4 (by decide) :=
          stackSlice_eq_of_eq _ fun k hk => by
            simp only [st', st0]
            repeat (rw [stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega)])
        exact hEq.trans (stackSlice_set4 st 28 (by decide) q0 q1 q2 q3)
      have hQhi : stackSlice st' 32 4 (by decide) = [q4, q5, q6, q7] :=
        stackSlice_set4 _ 32 (by decide) q4 q5 q6 q7
      rw [stackSlice_split8 st' 28 (by decide), hQlo, hQhi]; rfl
    have hH8 : stackSlice st 8 8 (by decide) =
        [st ⟨8, by decide⟩, st ⟨9, by decide⟩, st ⟨10, by decide⟩, st ⟨11, by decide⟩,
         st ⟨12, by decide⟩, st ⟨13, by decide⟩, st ⟨14, by decide⟩, st ⟨15, by decide⟩] := by
      apply List.ext_getElem (by simp [stackSlice_length])
      intro k hk _
      rw [stackSlice_length] at hk; rw [stackSlice_getElem _ _ _ _ hk]
      have h8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hM8 : stackSlice st 16 8 (by decide) =
        [st ⟨16, by decide⟩, st ⟨17, by decide⟩, st ⟨18, by decide⟩, st ⟨19, by decide⟩,
         st ⟨20, by decide⟩, st ⟨21, by decide⟩, st ⟨22, by decide⟩, st ⟨23, by decide⟩] := by
      apply List.ext_getElem (by simp [stackSlice_length])
      intro k hk _
      rw [stackSlice_length] at hk; rw [stackSlice_getElem _ _ _ _ hk]
      have h8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hH8] at hH; rw [hM8] at hM
    have hs9  : st0 ⟨9,  by decide⟩ = st ⟨9,  by decide⟩ := hst0_lt _ (by decide)
    have hs10 : st0 ⟨10, by decide⟩ = st ⟨10, by decide⟩ := hst0_lt _ (by decide)
    have hs11 : st0 ⟨11, by decide⟩ = st ⟨11, by decide⟩ := hst0_lt _ (by decide)
    have hs12 : st0 ⟨12, by decide⟩ = st ⟨12, by decide⟩ := hst0_lt _ (by decide)
    have hs13 : st0 ⟨13, by decide⟩ = st ⟨13, by decide⟩ := hst0_lt _ (by decide)
    have hs14 : st0 ⟨14, by decide⟩ = st ⟨14, by decide⟩ := hst0_lt _ (by decide)
    have hs15 : st0 ⟨15, by decide⟩ = st ⟨15, by decide⟩ := hst0_lt _ (by decide)
    have hs21 : st0 ⟨21, by decide⟩ = st ⟨21, by decide⟩ := hst0_lt _ (by decide)
    have hs22 : st0 ⟨22, by decide⟩ = st ⟨22, by decide⟩ := hst0_lt _ (by decide)
    have hs23 : st0 ⟨23, by decide⟩ = st ⟨23, by decide⟩ := hst0_lt _ (by decide)
    rw [hs21, hs9, hs10, hs13, hs12] at hk5
    rw [hs22, hs10, hs11, hs14, hs13] at hk6
    rw [hs23, hs11, hs12, hs15, hs14] at hk7
    rw [hs12, hs13, hs15] at hk8
    rw [hs13, hs14] at hk9
    rw [hs14, hs15] at hk10
    rw [hs15] at hk11
    rw [hQ]
    exact barrett_step2_q_alg hT hH hM hk0 hk1 hk2 hk3 hk4 hk5 hk6 hk7 hk8 hk9 hk10 hk11

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
