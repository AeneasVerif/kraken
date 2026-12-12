module

public import LeanQbe.T.Rv32.Isel

/-!
# Verified RV32IM Instruction Selection Core Proofs (`LeanQbe.T.Rv32.IselProofCore`)

Core `Kraken.RISCV.Program.wp .rv32im` soundness proofs for foundational helpers in
`LeanQbe.T.Rv32.Isel`:
* Single-instruction `.rv32im` `Program.wp` rules (`wp_*`)
* Pure `BitVec` masking/sign-extension and sub-word arithmetic identities (`<= std3`)
* Core helpers: `emitLi32_wp`, `emitAddSpImm_wp`, `emitLoadSlot_wp`, `emitStoreSlot_wp`,
  `emitLoadArg_wp`, `emitMaskWidth_wp`, `emitSextFrom_wp`, `emitMaskShiftAmt_wp`
* Branchless comparison lowering: `emitCmp_wp`

Higher-level combinators, `emitOp_wp`, heap load/store, and parallel moves live in
`LeanQbe.T.Rv32.IselProof`, which publicly re-exports this module.
All proofs are strictly `<= std3` (zero `sorry`, zero `bv_decide`, zero `native_decide`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Rv32

open Kraken.RISCV
open Kraken.RISCV.Stack
open Std
open Std.ExtHashMap

/-! ## 1. Single-Instruction `.rv32im` `Program.wp` Rules -/

section SingleInstr

variable [Host] {Q : MachineData 32 → Prop} {E : Int64 → MachineData 32 → Prop} {s : MachineData 32}

private theorem wp_reg_instr {op : Operation} {r' : RegFile 32}
    (heval : ∀ k, Host.prog[k]? = some (.instr ⟨op⟩) →
      letI : Kraken.Labels := Host.exe.labels
      Operation.interp .rv32im op ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ s
        (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩) =
      .done ⟨{ s with regs := r' }, Host.addrOf (k + 1)⟩)
    (hQ : Q { s with regs := r' }) :
    Program.wp .rv32im [.instr ⟨op⟩] Q E s := by
  apply Program.wp_singleton
  intro k hk
  change (Operation.interp .rv32im op ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ s _ _).All _
  rw [heval k hk]
  exact Or.inl ⟨rfl, hQ⟩

private theorem wp_addi {rd rs1 : Reg} {imm : Int64}
    (hQ : Q { s with regs := s.regs.set rd (s.regs.get rs1 + imm.toBitVec.setWidth 32) }) :
    Program.wp .rv32im [.instr ⟨.ADDI rd rs1 (.int64 imm)⟩] Q E s :=
  wp_reg_instr (fun _ _ => rfl) hQ

private theorem wp_lui {rd : Reg} {imm : Int64}
    (hQ : Q { s with regs := s.regs.set rd ((imm.toBitVec.setWidth 32) <<< 12) }) :
    Program.wp .rv32im [.instr ⟨.LUI rd (.int64 imm)⟩] Q E s :=
  wp_reg_instr (fun _ _ => by
    dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg]; simp) hQ

private theorem wp_sltiu {rd rs1 : Reg} {imm : Int64}
    (hQ : Q { s with
      regs := s.regs.set rd
        (if (s.regs.get rs1).ult (imm.toBitVec.setWidth 32) then 1#32 else 0#32) }) :
    Program.wp .rv32im [.instr ⟨.SLTIU rd rs1 (.int64 imm)⟩] Q E s :=
  wp_reg_instr (fun _ _ => rfl) hQ

theorem wp_xori {rd rs1 : Reg} {imm : Int64}
    (hQ : Q { s with regs := s.regs.set rd (s.regs.get rs1 ^^^ imm.toBitVec.setWidth 32) }) :
    Program.wp .rv32im [.instr ⟨.XORI rd rs1 (.int64 imm)⟩] Q E s :=
  wp_reg_instr (fun _ _ => rfl) hQ

private theorem wp_andi {rd rs1 : Reg} {imm : Int64}
    (hQ : Q { s with regs := s.regs.set rd (s.regs.get rs1 &&& imm.toBitVec.setWidth 32) }) :
    Program.wp .rv32im [.instr ⟨.ANDI rd rs1 (.int64 imm)⟩] Q E s :=
  wp_reg_instr (fun _ _ => rfl) hQ

theorem wp_slli {rd rs1 : Reg} {shamt : Nat} (hsh : shamt < 32)
    (hQ : Q { s with regs := s.regs.set rd (s.regs.get rs1 <<< shamt) }) :
    Program.wp .rv32im [.instr ⟨.SLLI rd rs1 shamt⟩] Q E s :=
  wp_reg_instr (fun _ _ => by
    dsimp only [Operation.interp, Config.bits, Xlen.bits, MachineData.setReg]
    simp only [decide_eq_true hsh]) hQ

private theorem wp_srli {rd rs1 : Reg} {shamt : Nat} (hsh : shamt < 32)
    (hQ : Q { s with regs := s.regs.set rd ((s.regs.get rs1).ushiftRight shamt) }) :
    Program.wp .rv32im [.instr ⟨.SRLI rd rs1 shamt⟩] Q E s :=
  wp_reg_instr (fun _ _ => by
    dsimp only [Operation.interp, Config.bits, Xlen.bits, MachineData.setReg]
    simp only [decide_eq_true hsh]) hQ

private theorem wp_srai {rd rs1 : Reg} {shamt : Nat} (hsh : shamt < 32)
    (hQ : Q { s with regs := s.regs.set rd ((s.regs.get rs1).sshiftRight shamt) }) :
    Program.wp .rv32im [.instr ⟨.SRAI rd rs1 shamt⟩] Q E s :=
  wp_reg_instr (fun _ _ => by
    dsimp only [Operation.interp, Config.bits, Xlen.bits, MachineData.setReg]
    simp only [decide_eq_true hsh]) hQ

theorem wp_add {rd rs1 rs2 : Reg}
    (hQ : Q { s with regs := s.regs.set rd (s.regs.get rs1 + s.regs.get rs2) }) :
    Program.wp .rv32im [.instr ⟨.ADD rd rs1 rs2⟩] Q E s :=
  wp_reg_instr (fun _ _ => rfl) hQ

theorem wp_sub {rd rs1 rs2 : Reg}
    (hQ : Q { s with regs := s.regs.set rd (s.regs.get rs1 - s.regs.get rs2) }) :
    Program.wp .rv32im [.instr ⟨.SUB rd rs1 rs2⟩] Q E s :=
  wp_reg_instr (fun _ _ => rfl) hQ

theorem wp_mul {rd rs1 rs2 : Reg}
    (hQ : Q { s with regs := s.regs.set rd (s.regs.get rs1 * s.regs.get rs2) }) :
    Program.wp .rv32im [.instr ⟨.MUL rd rs1 rs2⟩] Q E s :=
  wp_reg_instr (fun _ _ => rfl) hQ

theorem wp_and {rd rs1 rs2 : Reg}
    (hQ : Q { s with regs := s.regs.set rd (s.regs.get rs1 &&& s.regs.get rs2) }) :
    Program.wp .rv32im [.instr ⟨.AND rd rs1 rs2⟩] Q E s :=
  wp_reg_instr (fun _ _ => rfl) hQ

theorem wp_or {rd rs1 rs2 : Reg}
    (hQ : Q { s with regs := s.regs.set rd (s.regs.get rs1 ||| s.regs.get rs2) }) :
    Program.wp .rv32im [.instr ⟨.OR rd rs1 rs2⟩] Q E s :=
  wp_reg_instr (fun _ _ => rfl) hQ

theorem wp_xor {rd rs1 rs2 : Reg}
    (hQ : Q { s with regs := s.regs.set rd (s.regs.get rs1 ^^^ s.regs.get rs2) }) :
    Program.wp .rv32im [.instr ⟨.XOR rd rs1 rs2⟩] Q E s :=
  wp_reg_instr (fun _ _ => rfl) hQ

theorem wp_sll {rd rs1 rs2 : Reg}
    (hQ : Q { s with regs := s.regs.set rd (s.regs.get rs1 <<< ((s.regs.get rs2).toNat % 32)) }) :
    Program.wp .rv32im [.instr ⟨.SLL rd rs1 rs2⟩] Q E s :=
  wp_reg_instr (fun _ _ => rfl) hQ

theorem wp_srl {rd rs1 rs2 : Reg}
    (hQ : Q { s with
      regs := s.regs.set rd
        ((s.regs.get rs1).ushiftRight ((s.regs.get rs2).toNat % 32)) }) :
    Program.wp .rv32im [.instr ⟨.SRL rd rs1 rs2⟩] Q E s :=
  wp_reg_instr (fun _ _ => rfl) hQ

theorem wp_sra {rd rs1 rs2 : Reg}
    (hQ : Q { s with
      regs := s.regs.set rd
        ((s.regs.get rs1).sshiftRight ((s.regs.get rs2).toNat % 32)) }) :
    Program.wp .rv32im [.instr ⟨.SRA rd rs1 rs2⟩] Q E s :=
  wp_reg_instr (fun _ _ => rfl) hQ

private theorem wp_slt {rd rs1 rs2 : Reg}
    (hQ : Q { s with
      regs := s.regs.set rd
        (if (s.regs.get rs1).slt (s.regs.get rs2) then 1#32 else 0#32) }) :
    Program.wp .rv32im [.instr ⟨.SLT rd rs1 rs2⟩] Q E s :=
  wp_reg_instr (fun _ _ => rfl) hQ

private theorem wp_sltu {rd rs1 rs2 : Reg}
    (hQ : Q { s with
      regs := s.regs.set rd
        (if (s.regs.get rs1).ult (s.regs.get rs2) then 1#32 else 0#32) }) :
    Program.wp .rv32im [.instr ⟨.SLTU rd rs1 rs2⟩] Q E s :=
  wp_reg_instr (fun _ _ => rfl) hQ

theorem wp_div {rd rs1 rs2 : Reg}
    (hQ : Q { s with regs := s.regs.set rd (rvDiv (s.regs.get rs1) (s.regs.get rs2)) }) :
    Program.wp .rv32im [.instr ⟨.DIV rd rs1 rs2⟩] Q E s :=
  wp_reg_instr (fun _ _ => rfl) hQ

theorem wp_divu {rd rs1 rs2 : Reg}
    (hQ : Q { s with regs := s.regs.set rd (rvDivu (s.regs.get rs1) (s.regs.get rs2)) }) :
    Program.wp .rv32im [.instr ⟨.DIVU rd rs1 rs2⟩] Q E s :=
  wp_reg_instr (fun _ _ => rfl) hQ

theorem wp_rem {rd rs1 rs2 : Reg}
    (hQ : Q { s with regs := s.regs.set rd (rvRem (s.regs.get rs1) (s.regs.get rs2)) }) :
    Program.wp .rv32im [.instr ⟨.REM rd rs1 rs2⟩] Q E s :=
  wp_reg_instr (fun _ _ => rfl) hQ

theorem wp_remu {rd rs1 rs2 : Reg}
    (hQ : Q { s with regs := s.regs.set rd (rvRemu (s.regs.get rs1) (s.regs.get rs2)) }) :
    Program.wp .rv32im [.instr ⟨.REMU rd rs1 rs2⟩] Q E s :=
  wp_reg_instr (fun _ _ => rfl) hQ

private theorem wp_lw {rd base : Reg} {off : Int64} {z : Int}
    (halign : isAligned .W32 (s.regs.get base + off.toBitVec.setWidth 32) = true)
    (hload : s.dmem.loadInt (s.regs.get base + off.toBitVec.setWidth 32) 4 = some z)
    (hQ : Q { s with regs := s.regs.set rd (BitVec.ofInt 32 z) }) :
    Program.wp .rv32im [.instr ⟨.LW rd { base, offset := .int64 off }⟩] Q E s := by
  apply Program.wp_singleton
  intro k _
  dsimp only [Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp, MemExpr.eval,
    ConstExpr.interp!, Config.bits, Xlen.bits, MachineData.load, MemWidth.bytes]
  simp only [halign, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [Kraken.Effects.All_require_read_access, hload]
  simp only [MachineData.setReg, Kraken.Effects.All,
    BitVec.signExtend_eq_setWidth_of_le _ (Nat.le_refl 32), BitVec.setWidth_eq]
  exact Or.inl ⟨trivial, hQ⟩

theorem wp_lbu {rd base : Reg} {off : Int64} {z : Int}
    (hload : s.dmem.loadInt (s.regs.get base + off.toBitVec.setWidth 32) 1 = some z)
    (hQ : Q { s with regs := s.regs.set rd ((BitVec.ofInt 8 z).zeroExtend 32) }) :
    Program.wp .rv32im [.instr ⟨.LBU rd { base, offset := .int64 off }⟩] Q E s := by
  apply Program.wp_singleton
  intro k _
  dsimp only [Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp, MemExpr.eval,
    ConstExpr.interp!, Config.bits, Xlen.bits, MachineData.load, isAligned, MemWidth.bytes]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [Kraken.Effects.All_require_read_access, hload]
  simp only [MachineData.setReg, Kraken.Effects.All]
  exact Or.inl ⟨trivial, hQ⟩

theorem wp_sw {rs2 base : Reg} {off : Int64}
    (halign : isAligned .W32 (s.regs.get base + off.toBitVec.setWidth 32) = true)
    (hload : ∃ z, s.dmem.loadInt (s.regs.get base + off.toBitVec.setWidth 32) 4 = some z)
    (hQ : Q { s with
      dmem := s.dmem.storeInt
        (s.regs.get base + off.toBitVec.setWidth 32) 4 (s.regs.get rs2).toInt }) :
    Program.wp .rv32im [.instr ⟨.SW rs2 { base, offset := .int64 off }⟩] Q E s := by
  obtain ⟨z, hz⟩ := hload
  apply Program.wp_singleton
  intro k _
  dsimp only [Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp, MemExpr.eval,
    ConstExpr.interp!, Config.bits, Xlen.bits, MachineData.store, MemWidth.bytes]
  simp only [halign, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [Kraken.Effects.All_require_write_access, hz]
  simp only [Kraken.Effects.All, BitVec.setWidth_eq]
  exact Or.inl ⟨trivial, hQ⟩

end SingleInstr

/-! ## 2. Pure `BitVec` Arithmetic Helpers (`<= std3`, zero `bv_decide`) -/

private theorem int64_ofInt_setWidth32 (z : Int) :
    (Int64.ofInt z).toBitVec.setWidth 32 = BitVec.ofInt 32 z := by
  apply BitVec.eq_of_toNat_eq
  simp only [Int64.toBitVec_ofInt, BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have hdvd : (2 ^ 32 : Int) ∣ (2 ^ 64 : Int) := ⟨2 ^ 32, by decide⟩
  have hmod : (z % (2 : Int) ^ 64).toNat % 2 ^ 32 = (z % (2 : Int) ^ 32).toNat := by
    have hnn1 : 0 ≤ z % (2 : Int) ^ 64 := Int.emod_nonneg _ (by decide)
    have hnn2 : 0 ≤ z % (2 : Int) ^ 32 := Int.emod_nonneg _ (by decide)
    have heq : (z % (2 : Int) ^ 64) % (2 : Int) ^ 32 = z % (2 : Int) ^ 32 :=
      Int.emod_emod_of_dvd z hdvd
    omega
  exact hmod

private theorem int64_ofNat_setWidth32 (n : Nat) :
    (Int64.ofNat n).toBitVec.setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hdvd : 2 ^ 32 ∣ 2 ^ 64 := ⟨2 ^ 32, by decide⟩
  exact Nat.mod_mod_of_dvd n hdvd

private theorem lui_addi_split_eq (v : BitVec 32) :
    let lo : BitVec 32 := (v.extractLsb' 0 12).signExtend 32
    let hi20 : BitVec 20 := ((v - lo) >>> 12).extractLsb' 0 20
    (((Int64.ofNat hi20.toNat).toBitVec.setWidth 32) <<< 12) +
      (Int64.ofInt lo.toInt).toBitVec.setWidth 32 = v := by
  intro lo hi20
  rw [int64_ofNat_setWidth32, int64_ofInt_setWidth32, BitVec.ofInt_toInt]
  have hlo12 : lo.toNat % 4096 = v.toNat % 4096 := by
    have hsw : lo.setWidth 12 = v.extractLsb' 0 12 := by
      dsimp only [lo]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, decide_true,
        Bool.true_and, show i < 32 by omega, ↓reduceIte]
    have h := congrArg BitVec.toNat hsw
    simpa [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat] using h
  have hd_mod : (v - lo).toNat % 4096 = 0 := by
    rw [BitVec.toNat_sub]
    omega
  have hd_lt : (v - lo).toNat < 2 ^ 32 := (v - lo).isLt
  have hhi_toNat : hi20.toNat = (v - lo).toNat / 4096 := by
    dsimp only [hi20]
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hpow : (v - lo).toNat / 2 ^ 12 / 2 ^ 0 = (v - lo).toNat / 4096 := by omega
    rw [hpow]
    exact Nat.mod_eq_of_lt (by omega)
  have hhi_eq : (BitVec.ofNat 32 hi20.toNat) <<< 12 = v - lo := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, hhi_toNat]
    have hdiv_lt : (v - lo).toNat / 4096 < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hdiv_lt, Nat.shiftLeft_eq]
    have hmul : (v - lo).toNat / 4096 * 2 ^ 12 = (v - lo).toNat := by omega
    rw [hmul, Nat.mod_eq_of_lt hd_lt]
  rw [hhi_eq, BitVec.sub_add_cancel]

private theorem mask8_eq (v : BitVec 32) : v &&& 0xFF#32 = (v.setWidth 8).zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi,
    decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · have hb : (0xFF#32).getLsbD i = true := by
      match i, h8 with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide
    simp [h8, hb]
  · have hb : (0xFF#32).getLsbD i = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat]
      apply Nat.testBit_lt_two_pow
      have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    simp [h8, hb]

private theorem mask16_eq (v : BitVec 32) :
    (v <<< 16).ushiftRight 16 = (v.setWidth 16).zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  change ((v <<< 16) >>> 16).getLsbD i = _
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases h16 : i < 16
  · have hsum : 16 + i < 32 := by omega
    have hge : ¬ (16 + i < 16) := by omega
    have hsub : 16 + i - 16 = i := by omega
    simp [h16, hsum, hge, hsub]
  · have hsum : ¬ (16 + i < 32) := by omega
    simp [h16, hsum]

private theorem sext8_eq (v : BitVec 32) :
    (v <<< 24).sshiftRight 24 = (v.setWidth 8).signExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, hi,
    BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  have hnot : ¬ (32 ≤ i) := by omega
  by_cases h8 : i < 8
  · have hlt : 24 + i < 32 := by omega
    have hsub : 24 + i - 24 = i := by omega
    have hge : ¬ (24 + i < 24) := by omega
    simp [hnot, h8, hlt, hsub, hge]
  · have hlt : ¬ (24 + i < 32) := by omega
    simp [hnot, h8, hlt]

private theorem sext16_eq (v : BitVec 32) :
    (v <<< 16).sshiftRight 16 = (v.setWidth 16).signExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, hi,
    BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  have hnot : ¬ (32 ≤ i) := by omega
  by_cases h16 : i < 16
  · have hlt : 16 + i < 32 := by omega
    have hsub : 16 + i - 16 = i := by omega
    have hge : ¬ (16 + i < 16) := by omega
    simp [hnot, h16, hlt, hsub, hge]
  · have hlt : ¬ (16 + i < 32) := by omega
    simp [hnot, h16, hlt]

/-! ## 3. Core Helper `Program.wp` Proofs -/

section CoreHelpers

variable [Host] {Q : MachineData 32 → Prop} {E : Int64 → MachineData 32 → Prop} {s : MachineData 32}

/-- `emitLi32 rd v` materializes `v` into `rd` for ALL `v : BitVec 32` and `rd : Reg`,
preserving every other register and all of `dmem`. -/
theorem emitLi32_wp (rd : Reg) (v : BitVec 32)
    (hQ : Q { s with regs := s.regs.set rd v }) :
    Program.wp .rv32im (emitLi32 rd v) Q E s := by
  unfold emitLi32
  cases (decide (-2048 ≤ v.toInt) && decide (v.toInt ≤ 2047)) with
  | true =>
    apply wp_addi
    rw [RegFile.get_x0, int64_ofInt_setWidth32, BitVec.ofInt_toInt, BitVec.zero_add]
    exact hQ
  | false =>
    apply Program.wp_cons
    apply wp_lui
    apply wp_addi
    by_cases hrd : rd = .x0
    · subst hrd
      simpa [RegFile.set_x0] using hQ
    · simp only [RegFile.get_set_same _ hrd, RegFile.set_set_same]
      have hsplit := lui_addi_split_eq v
      dsimp only at hsplit
      rwa [hsplit]

/-- `emitAddSpImm rd base off` sets `rd := base + BitVec.ofInt 32 off`, modifying only `{rd, .t3}`
and preserving `dmem` (requires `base ≠ .t3`). -/
theorem emitAddSpImm_wp (rd base : Reg) (off : Int) (hbase : base ≠ .t3)
    (hQ : ∀ r', RegsEqOutside [rd, .t3] s.regs r' →
      r'.get rd = (s.regs.set rd (s.regs.get base + BitVec.ofInt 32 off)).get rd →
      Q { s with regs := r' }) :
    Program.wp .rv32im (emitAddSpImm rd base off) Q E s := by
  unfold emitAddSpImm
  cases (decide (-2048 ≤ off) && decide (off ≤ 2047)) with
  | true =>
    apply wp_addi
    rw [int64_ofInt_setWidth32]
    exact hQ _ (regsEqOutside_set (regsEqOutside_refl _ _) (by simp)) rfl
  | false =>
    apply Program.wp_append
    apply emitLi32_wp
    apply wp_add
    have hbase' : (s.regs.set .t3 (BitVec.ofInt 32 off)).get base = s.regs.get base :=
      RegFile.get_set_of_ne _ hbase.symm _
    have ht3' : (s.regs.set .t3 (BitVec.ofInt 32 off)).get .t3 = BitVec.ofInt 32 off :=
      RegFile.get_set_same _ (by decide) _
    rw [hbase', ht3']
    refine hQ _ (regsEqOutside_set
      (regsEqOutside_set (regsEqOutside_refl _ _) (by simp)) (by simp)) ?_
    by_cases hrd : rd = .x0
    · subst hrd; simp
    · simp [RegFile.get_set_same _ hrd]

/-- `emitLoadSlot rd slotIdx` loads slot `slotIdx` from `SlotMem sp slots` into `rd`,
modifying only `{rd, .t3}` and preserving `dmem`. -/
theorem emitLoadSlot_wp (rd : Reg) (slotIdx : Nat)
    {slots : List (BitVec 32)} {R : Mem 32 → Prop}
    (hsp : (s.regs.get .sp).toNat % 4 = 0)
    (hmem : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ R)
    (hi : slotIdx < slots.length)
    (hQ : ∀ r', RegsEqOutside [rd, .t3] s.regs r' →
      (rd ≠ .x0 → r'.get rd = slots[slotIdx]) →
      Q { s with regs := r' }) :
    Program.wp .rv32im (emitLoadSlot rd slotIdx) Q E s := by
  obtain ⟨z, hz, hval⟩ := slotMem_load hmem hi
  have halign : isAligned .W32 (slotAddr (s.regs.get .sp) slotIdx) = true :=
    isAligned_W32_add_mul4 hsp slotIdx
  unfold emitLoadSlot
  dsimp only
  by_cases hc : 4 * slotIdx < 2048
  · rw [ite_eq_left hc]
    apply wp_lw (z := z)
    · rw [int64_ofNat_setWidth32]; exact halign
    · rw [int64_ofNat_setWidth32]; exact hz
    · rw [hval]
      exact hQ _ (regsEqOutside_set (regsEqOutside_refl _ _) (by simp))
        (fun hrd => RegFile.get_set_same _ hrd _)
  · rw [ite_eq_right hc]
    apply Program.wp_append
    apply emitLi32_wp
    apply Program.wp_cons
    apply wp_add
    have hsp' : (s.regs.set .t3 (BitVec.ofNat 32 (4 * slotIdx))).get .sp = s.regs.get .sp :=
      RegFile.get_set_of_ne _ (by decide) _
    have ht3' : (s.regs.set .t3 (BitVec.ofNat 32 (4 * slotIdx))).get .t3 =
        BitVec.ofNat 32 (4 * slotIdx) :=
      RegFile.get_set_same _ (by decide) _
    rw [hsp', ht3', RegFile.set_set_same]
    apply wp_lw (z := z)
    · simpa [RegFile.get_set_same _ (show Reg.t3 ≠ .x0 by decide), slotAddr] using halign
    · simpa [RegFile.get_set_same _ (show Reg.t3 ≠ .x0 by decide), slotAddr] using hz
    · rw [hval]
      exact hQ _ (regsEqOutside_set
        (regsEqOutside_set (regsEqOutside_refl _ _) (by simp)) (by simp))
        (fun hrd => RegFile.get_set_same _ hrd _)

/-- `emitStoreSlot rs slotIdx` stores `rs` into slot `slotIdx` via `SW`, updating
`SlotMem sp slots` to `SlotMem sp (slots.set slotIdx (s.regs.get rs))` and modifying
at most `.t3` in registers (requires `rs ≠ .t3`). -/
theorem emitStoreSlot_wp (rs : Reg) (slotIdx : Nat) (hrs : rs ≠ .t3)
    {slots : List (BitVec 32)} {R : Mem 32 → Prop}
    (hsp : (s.regs.get .sp).toNat % 4 = 0)
    (hmem : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ R)
    (hi : slotIdx < slots.length)
    (hQ : ∀ r' dmem', RegsEqOutside [.t3] s.regs r' →
      (dmem' =⋆ SlotMem (s.regs.get .sp) (slots.set slotIdx (s.regs.get rs)) ⋆ R) →
      Q { s with regs := r', dmem := dmem' }) :
    Program.wp .rv32im (emitStoreSlot rs slotIdx) Q E s := by
  obtain ⟨hload, hst⟩ := slotMem_store hmem hi (s.regs.get rs)
  have halign : isAligned .W32 (slotAddr (s.regs.get .sp) slotIdx) = true :=
    isAligned_W32_add_mul4 hsp slotIdx
  unfold emitStoreSlot
  dsimp only
  by_cases hc : 4 * slotIdx < 2048
  · rw [ite_eq_left hc]
    apply wp_sw
    · rw [int64_ofNat_setWidth32]; exact halign
    · rw [int64_ofNat_setWidth32]; exact hload
    · rw [int64_ofNat_setWidth32]
      exact hQ s.regs _ (regsEqOutside_refl _ _) hst
  · rw [ite_eq_right hc]
    apply Program.wp_append
    apply emitLi32_wp
    apply Program.wp_cons
    apply wp_add
    have hsp' : (s.regs.set .t3 (BitVec.ofNat 32 (4 * slotIdx))).get .sp = s.regs.get .sp :=
      RegFile.get_set_of_ne _ (by decide) _
    have ht3' : (s.regs.set .t3 (BitVec.ofNat 32 (4 * slotIdx))).get .t3 =
        BitVec.ofNat 32 (4 * slotIdx) :=
      RegFile.get_set_same _ (by decide) _
    rw [hsp', ht3', RegFile.set_set_same]
    apply wp_sw
    · simpa [RegFile.get_set_same _ (show Reg.t3 ≠ .x0 by decide), slotAddr] using halign
    · simpa [RegFile.get_set_same _ (show Reg.t3 ≠ .x0 by decide), slotAddr] using hload
    · have hrs' : (s.regs.set .t3
          (s.regs.get .sp + BitVec.ofNat 32 (4 * slotIdx))).get rs = s.regs.get rs :=
        RegFile.get_set_of_ne _ hrs.symm _
      rw [hrs']
      exact hQ _ _ (regsEqOutside_set (regsEqOutside_refl _ _) (by simp))
        (by simpa [RegFile.get_set_same _ (show Reg.t3 ≠ .x0 by decide), slotAddr] using hst)

/-- `emitLoadArg rd t a slotOf` loads operand `a` into `rd` with `Rv32ValHolds (r'.get rd) t v`,
modifying only `{rd, .t3}` and preserving `dmem`. -/
theorem emitLoadArg_wp (rd : Reg) (hrd : rd ≠ .x0) (t : Ty) (a : Arg K t)
    (slotOf : Nat → Nat) {code : List Directive}
    (hemit : emitLoadArg rd t a slotOf = some code)
    {slots : List (BitVec 32)} {R : Mem 32 → Prop} {v : Val t}
    (hsp : (s.regs.get .sp).toNat % 4 = 0)
    (hmem : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ R)
    (harg : ArgHolds slots slotOf a v)
    (hQ : ∀ r', RegsEqOutside [rd, .t3] s.regs r' →
      Rv32ValHolds (r'.get rd) t v →
      Q { s with regs := r' }) :
    Program.wp .rv32im code Q E s := by
  unfold emitLoadArg at hemit
  cases hleg : rv32LegalTy t with
  | false => rw [hleg] at hemit; cases hemit
  | true =>
    rw [hleg, show (!true) = false from rfl, ite_eq_right Bool.false_ne_true] at hemit
    cases a with
    | var idx =>
      injection hemit with hemit
      subst hemit
      obtain ⟨hi, hholds⟩ := harg
      apply emitLoadSlot_wp rd (slotOf idx) hsp hmem hi
      intro r' heq hget
      exact hQ r' heq (by rw [hget hrd]; exact hholds)
    | imm c =>
      dsimp only at hemit
      cases hw : rv32ValToWord t c with
      | none => rw [hw] at hemit; cases hemit
      | some w =>
        rw [hw] at hemit
        injection hemit with hemit
        subst hemit
        subst harg
        apply emitLi32_wp
        exact hQ _ (regsEqOutside_set (regsEqOutside_refl _ _) (by simp))
          (by rw [RegFile.get_set_same _ hrd]; exact rv32ValToWord_eq_some_iff.mp hw)

/-- `emitMaskWidth rd n` masks `rd` to low `n` bits (`n ∈ {8, 16, 32, 64}`), modifying only `rd`. -/
theorem emitMaskWidth_wp (rd : Reg) (hrd : rd ≠ .x0) {n : Nat}
    (hn : n = 8 ∨ n = 16 ∨ n = 32)
    (hQ : Q { s with regs := s.regs.set rd (((s.regs.get rd).setWidth n).zeroExtend 32) }) :
    Program.wp .rv32im (emitMaskWidth rd n) Q E s := by
  rcases hn with rfl | rfl | rfl
  · unfold emitMaskWidth
    apply wp_andi
    have hff : (0xFF : Int64).toBitVec.setWidth 32 = 0xFF#32 := rfl
    rw [hff, mask8_eq]
    exact hQ
  · unfold emitMaskWidth
    apply Program.wp_cons
    apply wp_slli (by decide)
    apply wp_srli (by decide)
    simp only [RegFile.get_set_same _ hrd, RegFile.set_set_same]
    rwa [mask16_eq]
  · unfold emitMaskWidth
    apply Program.wp_nil
    simpa [BitVec.zeroExtend] using hQ

/-- `emitSextFrom rd n` sign-extends the low `n` bits of `rd` (`n ∈ {8, 16, 32}`),
modifying only `rd`. -/
theorem emitSextFrom_wp (rd : Reg) (hrd : rd ≠ .x0) {n : Nat}
    (hn : n = 8 ∨ n = 16 ∨ n = 32)
    (hQ : Q { s with regs := s.regs.set rd (((s.regs.get rd).setWidth n).signExtend 32) }) :
    Program.wp .rv32im (emitSextFrom rd n) Q E s := by
  rcases hn with rfl | rfl | rfl
  · unfold emitSextFrom
    apply Program.wp_cons
    apply wp_slli (by decide)
    apply wp_srai (by decide)
    simp only [RegFile.get_set_same _ hrd, RegFile.set_set_same]
    rwa [sext8_eq]
  · unfold emitSextFrom
    apply Program.wp_cons
    apply wp_slli (by decide)
    apply wp_srai (by decide)
    simp only [RegFile.get_set_same _ hrd, RegFile.set_set_same]
    rwa [sext16_eq]
  · unfold emitSextFrom
    apply Program.wp_nil
    simpa using hQ

/-- `emitMaskShiftAmt n` masks `.t1` to `[0, n)` for `n ∈ {8, 16}`, modifying only `.t1`. -/
theorem emitMaskShiftAmt_wp {n : Nat} (hn : n = 8 ∨ n = 16) {b : BitVec n}
    (ht1 : s.regs.get .t1 = b.zeroExtend 32)
    (hQ : Q { s with regs := s.regs.set .t1 (BitVec.ofNat 32 (b.toNat % n)) }) :
    Program.wp .rv32im (emitMaskShiftAmt n) Q E s := by
  rcases hn with rfl | rfl
  · unfold emitMaskShiftAmt
    apply wp_andi
    rw [ht1]
    have h7 : (7 : Int64).toBitVec.setWidth 32 = 7#32 := rfl
    have heq : b.zeroExtend 32 &&& 7#32 = BitVec.ofNat 32 (b.toNat % 8) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have hb : b.toNat < 2 ^ 8 := b.isLt
      rw [Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : b.toNat % 8 < 2 ^ 32)]
      have h := Nat.and_two_pow_sub_one_eq_mod b.toNat 3
      exact h
    rwa [h7, heq]
  · unfold emitMaskShiftAmt
    apply wp_andi
    rw [ht1]
    have h15 : (15 : Int64).toBitVec.setWidth 32 = 15#32 := rfl
    have heq : b.zeroExtend 32 &&& 15#32 = BitVec.ofNat 32 (b.toNat % 16) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have hb : b.toNat < 2 ^ 16 := b.isLt
      rw [Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : b.toNat % 16 < 2 ^ 32)]
      have h := Nat.and_two_pow_sub_one_eq_mod b.toNat 4
      exact h
    rwa [h15, heq]

end CoreHelpers

/-! ## 4. Sub-Word `BitVec` Identities (`<= std3`, zero `bv_decide`) -/

section BitVecLemmas

theorem setWidth_zeroExtend_eq {n : Nat} (hn : n ≤ 32) (x : BitVec n) :
    (x.zeroExtend 32).setWidth n = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
  have hlt : x.toNat < 2 ^ 32 := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hn)
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt x.isLt]

theorem add_subword {n : Nat} (hn : n ≤ 32) (a b : BitVec n) :
    ((a.zeroExtend 32 + b.zeroExtend 32).setWidth n) = a + b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add]
  have ha : a.toNat < 2 ^ 32 := Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hn)
  have hb : b.toNat < 2 ^ 32 := Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) hn)
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hn)]

theorem sub_subword {n : Nat} (hn : n ≤ 32) (a b : BitVec n) :
    ((a.zeroExtend 32 - b.zeroExtend 32).setWidth n) = a - b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_sub]
  have ha : a.toNat < 2 ^ 32 := Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hn)
  have hb : b.toNat < 2 ^ 32 := Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) hn)
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hn)]
  obtain ⟨k, hk⟩ := Nat.pow_dvd_pow 2 hn
  have h1 : 2 ^ 32 - b.toNat + a.toNat = (2 ^ n - b.toNat + a.toNat) + 2 ^ n * (k - 1) := by
    have hkpos : 1 ≤ k := by
      cases k with
      | zero => simp at hk
      | succ _ => omega
    have hbn : b.toNat ≤ 2 ^ n := Nat.le_of_lt b.isLt
    have h2 : 2 ^ 32 = 2 ^ n + 2 ^ n * (k - 1) := by
      rw [hk, Nat.mul_sub, Nat.mul_one]
      have : 2 ^ n ≤ 2 ^ n * k := Nat.le_mul_of_pos_right _ (by omega)
      omega
    omega
  rw [h1, Nat.add_mul_mod_self_left]

theorem mul_subword {n : Nat} (hn : n ≤ 32) (a b : BitVec n) :
    ((a.zeroExtend 32 * b.zeroExtend 32).setWidth n) = a * b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_mul]
  have ha : a.toNat < 2 ^ 32 := Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hn)
  have hb : b.toNat < 2 ^ 32 := Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) hn)
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hn)]

theorem neg_subword {n : Nat} (hn : n ≤ 32) (a : BitVec n) :
    ((0#32 - a.zeroExtend 32).setWidth n) = -a := by
  have h0 : (0#n).zeroExtend 32 = 0#32 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend]
  rw [← h0, sub_subword hn, BitVec.zero_sub]

theorem and_zeroExtend {n : Nat} (a b : BitVec n) :
    a.zeroExtend 32 &&& b.zeroExtend 32 = (a &&& b).zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi,
    decide_true, Bool.true_and]

theorem or_zeroExtend {n : Nat} (a b : BitVec n) :
    a.zeroExtend 32 ||| b.zeroExtend 32 = (a ||| b).zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi,
    decide_true, Bool.true_and]

theorem xor_zeroExtend {n : Nat} (a b : BitVec n) :
    a.zeroExtend 32 ^^^ b.zeroExtend 32 = (a ^^^ b).zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi,
    decide_true, Bool.true_and]

theorem not_subword {n : Nat} (hn : n ≤ 32) (a : BitVec n) :
    ((a.zeroExtend 32 ^^^ (-1 : Int64).toBitVec.setWidth 32).setWidth n) = ~~~a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hall : ((-1 : Int64).toBitVec.setWidth 32).getLsbD i = true := by
    have h1 : ((-1 : Int64).toBitVec.setWidth 32) = BitVec.allOnes 32 := by decide
    rw [h1, BitVec.getLsbD_allOnes]
    exact decide_eq_true (Nat.lt_of_lt_of_le hi hn)
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, BitVec.zeroExtend, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and, Nat.lt_of_lt_of_le hi hn, hall, Bool.xor_true]

theorem shl_subword {n : Nat} (hn : n ≤ 32) (a : BitVec n) (k : Nat) :
    ((a.zeroExtend 32 <<< k).setWidth n) = a <<< k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend,
    hi, decide_true, Bool.true_and, Nat.lt_of_lt_of_le hi hn]
  by_cases hk : i < k
  · simp [hk]
  · have hsub : i - k < n := by omega
    have hsub32 : i - k < 32 := by omega
    simp [hk, hsub, hsub32]

theorem lshr_zeroExtend {n : Nat} (hn : n ≤ 32) (a : BitVec n) (k : Nat) :
    (a.zeroExtend 32).ushiftRight k = (a.ushiftRight k).zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change ((a.zeroExtend 32) >>> k).getLsbD i = ((a >>> k).zeroExtend 32).getLsbD i
  simp only [BitVec.getLsbD_ushiftRight, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    hi, decide_true, Bool.true_and]
  by_cases h2 : k + i < n
  · have h3 : k + i < 32 := Nat.lt_of_lt_of_le h2 hn
    simp [h2, h3]
  · have hget : a.getLsbD (k + i) = false :=
      BitVec.getLsbD_of_ge a (k + i) (by omega)
    simp [hget]

theorem ashr_subword {n : Nat} (hn : 0 < n) (hn32 : n ≤ 32) (a : BitVec n) (k : Nat) :
    (((a.signExtend 32).sshiftRight k).setWidth n) = a.sshiftRight k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend,
    hi, decide_true, Bool.true_and, BitVec.msb_eq_getLsbD_last]
  have hi32 : ¬ (32 ≤ i) := by omega
  have hin : ¬ (n ≤ i) := by omega
  simp only [hi32, hin, decide_false, Bool.not_false, Bool.true_and]
  by_cases hk : k + i < n
  · have hk32 : k + i < 32 := Nat.lt_of_lt_of_le hk hn32
    simp [hk, hk32]
  · by_cases hk32 : k + i < 32
    · simp [hk, hk32]
    · simp only [hk, hk32, ↓reduceIte, show (31 : Nat) < 32 by decide, decide_true, Bool.true_and]
      by_cases h31 : 31 < n
      · rw [ite_eq_left h31]
        have hnEq : n = 32 := by omega
        subst hnEq; rfl
      · rw [ite_eq_right h31]

theorem udiv_zeroExtend {n : Nat} (hn : n ≤ 32) (a b : BitVec n) (hb : b ≠ 0#n) :
    rvDivu (a.zeroExtend 32) (b.zeroExtend 32) = (a / b).zeroExtend 32 := by
  have ha32 : (a.zeroExtend 32).toNat = a.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hn))
  have hb32 : (b.zeroExtend 32).toNat = b.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) hn))
  have hne : b.zeroExtend 32 ≠ 0#32 := by
    intro h
    apply hb
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h
    simpa [hb32] using this
  unfold rvDivu
  simp only [beq_iff_eq, hne, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_udiv, BitVec.zeroExtend, BitVec.toNat_setWidth, ha32, hb32]
  have hdivlt : a.toNat / b.toNat < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _)
      (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hn))
  exact (Nat.mod_eq_of_lt hdivlt).symm

theorem urem_zeroExtend {n : Nat} (hn : n ≤ 32) (a b : BitVec n) (hb : b ≠ 0#n) :
    rvRemu (a.zeroExtend 32) (b.zeroExtend 32) = (a % b).zeroExtend 32 := by
  have ha32 : (a.zeroExtend 32).toNat = a.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hn))
  have hb32 : (b.zeroExtend 32).toNat = b.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) hn))
  have hne : b.zeroExtend 32 ≠ 0#32 := by
    intro h
    apply hb
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h
    simpa [hb32] using this
  unfold rvRemu
  simp only [beq_iff_eq, hne, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_umod, BitVec.zeroExtend, BitVec.toNat_setWidth, ha32, hb32]
  have hremlt : a.toNat % b.toNat < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.mod_le _ _)
      (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hn))
  exact (Nat.mod_eq_of_lt hremlt).symm

private theorem ofInt_setWidth_le {n : Nat} (hn : n ≤ 32) (z : Int) :
    (BitVec.ofInt 32 z).setWidth n = BitVec.ofInt n z := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have hdvd : (2 ^ n : Int) ∣ (2 ^ 32 : Int) := by
    obtain ⟨k, hk⟩ := Nat.pow_dvd_pow 2 hn
    refine ⟨k, ?_⟩
    exact_mod_cast hk
  have hnn1 : 0 ≤ z % (2 : Int) ^ 32 := Int.emod_nonneg _ (by decide)
  have hnn2 : 0 ≤ z % (2 : Int) ^ n := Int.emod_nonneg _ (Int.ne_of_gt (Int.pow_pos (by decide)))
  have heq : (z % (2 : Int) ^ 32) % (2 : Int) ^ n = z % (2 : Int) ^ n :=
    Int.emod_emod_of_dvd z hdvd
  have h1 : (((z % (2 : Int) ^ 32).toNat % 2 ^ n : Nat) : Int) =
      ((z % (2 : Int) ^ n).toNat : Int) := by
    rw [Int.natCast_emod, Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2, ← heq]
    simp
  exact Int.ofNat.inj h1

theorem sdiv_subword {n : Nat} (hn : n = 8 ∨ n = 16) (a b : BitVec n)
    (hdef : sdivDefined a b = true) :
    (rvDiv (a.signExtend 32) (b.signExtend 32)).setWidth n = a.sdiv b := by
  have hn32 : n ≤ 32 := by rcases hn with rfl | rfl <;> decide
  have haInt : (a.signExtend 32).toInt = a.toInt := BitVec.toInt_signExtend_of_le hn32
  have hbInt : (b.signExtend 32).toInt = b.toInt := BitVec.toInt_signExtend_of_le hn32
  simp only [sdivDefined, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hdef
  obtain ⟨hbne, _⟩ := hdef
  have hb32ne : b.signExtend 32 ≠ 0#32 := by
    intro h
    apply hbne
    apply BitVec.eq_of_toInt_eq
    have := congrArg BitVec.toInt h
    simpa [hbInt] using this
  have hnotMin : a.signExtend 32 ≠ BitVec.intMin 32 := by
    intro h
    have hi := congrArg BitVec.toInt h
    rw [haInt] at hi
    have hlo : -(2 ^ (n - 1) : Int) ≤ a.toInt := BitVec.le_toInt a
    rcases hn with rfl | rfl
    · simp only [BitVec.toInt_intMin] at hi; omega
    · simp only [BitVec.toInt_intMin] at hi; omega
  unfold rvDiv
  have hcond1 : (b.signExtend 32 == 0#32) = false := beq_eq_false_iff_ne.mpr hb32ne
  have hcond2 :
      (a.signExtend 32 == BitVec.intMin 32 && b.signExtend 32 == BitVec.allOnes 32) = false := by
    simp [beq_eq_false_iff_ne.mpr hnotMin]
  rw [hcond1, hcond2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h1 : (a.signExtend 32).sdiv (b.signExtend 32) = BitVec.ofInt 32 (a.toInt.tdiv b.toInt) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sdiv, haInt, hbInt, BitVec.toInt_ofInt]
  have h2 : a.sdiv b = BitVec.ofInt n (a.toInt.tdiv b.toInt) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sdiv, BitVec.toInt_ofInt]
  rw [h1, h2, ofInt_setWidth_le hn32]

theorem srem_subword {n : Nat} (hn : n = 8 ∨ n = 16) (a b : BitVec n)
    (hdef : sdivDefined a b = true) :
    (rvRem (a.signExtend 32) (b.signExtend 32)).setWidth n = a.srem b := by
  have hn32 : n ≤ 32 := by rcases hn with rfl | rfl <;> decide
  have haInt : (a.signExtend 32).toInt = a.toInt := BitVec.toInt_signExtend_of_le hn32
  have hbInt : (b.signExtend 32).toInt = b.toInt := BitVec.toInt_signExtend_of_le hn32
  simp only [sdivDefined, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hdef
  obtain ⟨hbne, _⟩ := hdef
  have hb32ne : b.signExtend 32 ≠ 0#32 := by
    intro h
    apply hbne
    apply BitVec.eq_of_toInt_eq
    have := congrArg BitVec.toInt h
    simpa [hbInt] using this
  have hnotMin : a.signExtend 32 ≠ BitVec.intMin 32 := by
    intro h
    have hi := congrArg BitVec.toInt h
    rw [haInt] at hi
    have hlo : -(2 ^ (n - 1) : Int) ≤ a.toInt := BitVec.le_toInt a
    rcases hn with rfl | rfl
    · simp only [BitVec.toInt_intMin] at hi; omega
    · simp only [BitVec.toInt_intMin] at hi; omega
  unfold rvRem
  have hcond1 : (b.signExtend 32 == 0#32) = false := beq_eq_false_iff_ne.mpr hb32ne
  have hcond2 :
      (a.signExtend 32 == BitVec.intMin 32 && b.signExtend 32 == BitVec.allOnes 32) = false := by
    simp [beq_eq_false_iff_ne.mpr hnotMin]
  rw [hcond1, hcond2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hr_lo : -(2 ^ (n - 1) : Int) ≤ a.toInt.tmod b.toInt := by
    rw [← BitVec.toInt_srem]; exact BitVec.le_toInt (a.srem b)
  have hr_hi : a.toInt.tmod b.toInt < 2 ^ (n - 1) := by
    rw [← BitVec.toInt_srem]; exact BitVec.toInt_lt (x := a.srem b)
  have h1 : (a.signExtend 32).srem (b.signExtend 32) = BitVec.ofInt 32 (a.toInt.tmod b.toInt) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_srem, haInt, hbInt, BitVec.toInt_ofInt]
    have hlo32 : -(2 ^ 31 : Int) ≤ a.toInt.tmod b.toInt := by rcases hn with rfl | rfl <;> omega
    have hhi32 : a.toInt.tmod b.toInt < 2 ^ 31 := by rcases hn with rfl | rfl <;> omega
    exact (Int.bmod_eq_of_le (by omega) (by omega)).symm
  have h2 : a.srem b = BitVec.ofInt n (a.toInt.tmod b.toInt) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_srem, BitVec.toInt_ofInt]
    rcases hn with rfl | rfl
    · exact (Int.bmod_eq_of_le (by omega) (by omega)).symm
    · exact (Int.bmod_eq_of_le (by omega) (by omega)).symm
  rw [h1, h2, ofInt_setWidth_le hn32]

private theorem ult_zeroExtend {n : Nat} (hn : n ≤ 32) (a b : BitVec n) :
    (a.zeroExtend 32).ult (b.zeroExtend 32) = a.ult b := by
  simp only [BitVec.ult, BitVec.zeroExtend, BitVec.toNat_setWidth]
  have ha : a.toNat < 2 ^ 32 := Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hn)
  have hb : b.toNat < 2 ^ 32 := Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) hn)
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem slt_signExtend {n : Nat} (hn : n ≤ 32) (a b : BitVec n) :
    (a.signExtend 32).slt (b.signExtend 32) = a.slt b := by
  simp only [BitVec.slt, BitVec.toInt_signExtend_of_le hn]

private theorem zeroExtend_eq_iff {n : Nat} (hn : n ≤ 32) (a b : BitVec n) :
    a.zeroExtend 32 = b.zeroExtend 32 ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (BitVec.setWidth n) h
    rwa [setWidth_zeroExtend_eq hn, setWidth_zeroExtend_eq hn] at h1
  · intro h; rw [h]

private theorem ite_bool_toBitVec (b : Bool) :
    (if b then 1#32 else 0#32) = BitVec.ofNat 32 b.toNat := by
  cases b <;> rfl

private theorem xor1_bool_toBitVec (b : Bool) :
    ((if b then 1#32 else 0#32) ^^^ (1 : Int64).toBitVec.setWidth 32) =
      BitVec.ofNat 32 (!b).toNat := by
  cases b <;> decide

private theorem not_ult_eq_ule {n : Nat} (a b : BitVec n) : (!(b.ult a)) = a.ule b := by
  simp only [BitVec.ult, BitVec.ule]
  by_cases h : a.toNat ≤ b.toNat <;> simp [h, show b.toNat < a.toNat ↔ ¬ a.toNat ≤ b.toNat by omega]

private theorem not_slt_eq_sle {n : Nat} (a b : BitVec n) : (!(b.slt a)) = a.sle b := by
  simp only [BitVec.slt, BitVec.sle]
  by_cases h : a.toInt ≤ b.toInt <;> simp [h, show b.toInt < a.toInt ↔ ¬ a.toInt ≤ b.toInt by omega]

theorem signExtend_setWidth_le {m n : Nat} (hn32 : n ≤ 32) (a : BitVec m) :
    (a.signExtend 32).setWidth n = a.signExtend n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and,
    Nat.lt_of_lt_of_le hi hn32]

theorem zeroExtend_setWidth_trans {m n : Nat} (hnm : n ≤ m) (hm : m ≤ 32) (a : BitVec m) :
    (a.zeroExtend 32).setWidth n = a.setWidth n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    Nat.lt_of_lt_of_le hi (Nat.le_trans hnm hm)]

theorem zeroExtend64_setWidth_le {n : Nat} (hn : n ≤ 32) (w : BitVec 32) :
    (w.zeroExtend 64).setWidth n = w.setWidth n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    Nat.lt_of_lt_of_le hi (Nat.le_trans hn (by decide : 32 ≤ 64))]

end BitVecLemmas

/-! ## 5. Branchless Comparison Proof (`emitCmp_wp`) -/

section CmpProof

variable [Host] {Q : MachineData 32 → Prop} {E : Int64 → MachineData 32 → Prop} {s : MachineData 32}

/-- Soundness of branchless comparison snippet `emitCmp o n` for `n ∈ {8, 16, 32}`. -/
theorem emitCmp_wp (o : CmpOp) {n : Nat} (hn : n = 8 ∨ n = 16 ∨ n = 32)
    {a b : BitVec n}
    (ht0 : s.regs.get .t0 = a.zeroExtend 32)
    (ht1 : s.regs.get .t1 = b.zeroExtend 32)
    (hQ : ∀ r', RegsEqOutside [.t0, .t1] s.regs r' →
      r'.get .t0 = BitVec.ofNat 32 (o.evalBits a b).toNat →
      Q { s with regs := r' }) :
    Program.wp .rv32im (emitCmp o n) Q E s := by
  have hn32 : n ≤ 32 := by rcases hn with rfl | rfl | rfl <;> decide
  cases o with
  | eq =>
    unfold emitCmp
    apply Program.wp_cons
    apply wp_sub
    apply wp_sltiu
    rw [ht0, ht1, RegFile.get_set_same _ (by decide), RegFile.set_set_same]
    refine hQ _ (regsEqOutside_set (regsEqOutside_refl _ _) (by simp)) ?_
    rw [RegFile.get_set_same _ (by decide)]
    have h1 : (1 : Int64).toBitVec.setWidth 32 = 1#32 := rfl
    rw [h1]
    have hult : (a.zeroExtend 32 - b.zeroExtend 32).ult 1#32 = decide (a = b) := by
      simp only [BitVec.ult, BitVec.toNat_ofNat]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : a.zeroExtend 32 ≠ b.zeroExtend 32 :=
          fun e => hab ((zeroExtend_eq_iff hn32 a b).mp e)
        have hsub : a.zeroExtend 32 - b.zeroExtend 32 ≠ 0#32 := by
          intro h
          apply hne
          have h1 := congrArg (· + b.zeroExtend 32) h
          simpa [BitVec.sub_add_cancel] using h1
        have hpos : 0 < (a.zeroExtend 32 - b.zeroExtend 32).toNat := by
          cases hz : (a.zeroExtend 32 - b.zeroExtend 32).toNat with
          | zero => exact absurd (BitVec.eq_of_toNat_eq hz) hsub
          | succ _ => omega
        have hnotlt : ¬ (a.zeroExtend 32 - b.zeroExtend 32).toNat < 1 := by omega
        simp only [hnotlt, decide_false, hab]
    rw [hult, ite_bool_toBitVec]; rfl
  | ne =>
    unfold emitCmp
    apply Program.wp_cons
    apply wp_sub
    apply wp_sltu
    rw [ht0, ht1, RegFile.get_x0, RegFile.get_set_same _ (by decide), RegFile.set_set_same]
    refine hQ _ (regsEqOutside_set (regsEqOutside_refl _ _) (by simp)) ?_
    rw [RegFile.get_set_same _ (by decide)]
    have hult : (0#32).ult (a.zeroExtend 32 - b.zeroExtend 32) = decide (a ≠ b) := by
      simp only [BitVec.ult, BitVec.toNat_ofNat]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : a.zeroExtend 32 ≠ b.zeroExtend 32 :=
          fun e => hab ((zeroExtend_eq_iff hn32 a b).mp e)
        have hsub : a.zeroExtend 32 - b.zeroExtend 32 ≠ 0#32 := by
          intro h
          apply hne
          have h1 := congrArg (· + b.zeroExtend 32) h
          simpa [BitVec.sub_add_cancel] using h1
        have hpos : 0 < (a.zeroExtend 32 - b.zeroExtend 32).toNat := by
          cases hz : (a.zeroExtend 32 - b.zeroExtend 32).toNat with
          | zero => exact absurd (BitVec.eq_of_toNat_eq hz) hsub
          | succ _ => omega
        have h0 : 0 % 2 ^ 32 = 0 := rfl
        rw [h0]
        simp only [hpos, decide_true]
        exact (decide_eq_true hab).symm
    rw [hult, ite_bool_toBitVec]; rfl
  | ult =>
    unfold emitCmp
    apply wp_sltu
    rw [ht0, ht1, ult_zeroExtend hn32, ite_bool_toBitVec]
    exact hQ _ (regsEqOutside_set (regsEqOutside_refl _ _) (by simp))
      (RegFile.get_set_same _ (by decide) _)
  | ugt =>
    unfold emitCmp
    apply wp_sltu
    rw [ht0, ht1, ult_zeroExtend hn32, ite_bool_toBitVec]
    exact hQ _ (regsEqOutside_set (regsEqOutside_refl _ _) (by simp))
      (RegFile.get_set_same _ (by decide) _)
  | ule =>
    unfold emitCmp
    apply Program.wp_cons
    apply wp_sltu
    apply wp_xori
    rw [ht0, ht1, RegFile.get_set_same _ (by decide), RegFile.set_set_same,
        ult_zeroExtend hn32, xor1_bool_toBitVec, not_ult_eq_ule]
    exact hQ _ (regsEqOutside_set (regsEqOutside_refl _ _) (by simp))
      (RegFile.get_set_same _ (by decide) _)
  | uge =>
    unfold emitCmp
    apply Program.wp_cons
    apply wp_sltu
    apply wp_xori
    rw [ht0, ht1, RegFile.get_set_same _ (by decide), RegFile.set_set_same,
        ult_zeroExtend hn32, xor1_bool_toBitVec, not_ult_eq_ule]
    exact hQ _ (regsEqOutside_set (regsEqOutside_refl _ _) (by simp))
      (RegFile.get_set_same _ (by decide) _)
  | slt =>
    unfold emitCmp
    apply Program.wp_append; apply Program.wp_append
    apply emitSextFrom_wp .t0 (by decide) hn
    apply emitSextFrom_wp .t1 (by decide) hn
    apply wp_slt
    simp only [ht0, ht1, RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
      not_false_eq_true, setWidth_zeroExtend_eq hn32, slt_signExtend hn32, ite_bool_toBitVec]
    exact hQ _ (regsEqOutside_set (regsEqOutside_set (regsEqOutside_set
      (regsEqOutside_refl _ _) (by simp)) (by simp)) (by simp))
      (RegFile.get_set_same _ (by decide) _)
  | sgt =>
    unfold emitCmp
    apply Program.wp_append; apply Program.wp_append
    apply emitSextFrom_wp .t0 (by decide) hn
    apply emitSextFrom_wp .t1 (by decide) hn
    apply wp_slt
    simp only [ht0, ht1, RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
      not_false_eq_true, setWidth_zeroExtend_eq hn32, slt_signExtend hn32, ite_bool_toBitVec]
    exact hQ _ (regsEqOutside_set (regsEqOutside_set (regsEqOutside_set
      (regsEqOutside_refl _ _) (by simp)) (by simp)) (by simp))
      (RegFile.get_set_same _ (by decide) _)
  | sle =>
    unfold emitCmp
    apply Program.wp_append; apply Program.wp_append
    apply emitSextFrom_wp .t0 (by decide) hn
    apply emitSextFrom_wp .t1 (by decide) hn
    apply Program.wp_cons
    apply wp_slt
    apply wp_xori
    simp only [ht0, ht1, RegFile.get_set_of_ne, RegFile.get_set_same, RegFile.set_set_same,
      ne_eq, reduceCtorEq, not_false_eq_true, setWidth_zeroExtend_eq hn32, slt_signExtend hn32,
      xor1_bool_toBitVec, not_slt_eq_sle]
    exact hQ _ (regsEqOutside_set (regsEqOutside_set (regsEqOutside_set
      (regsEqOutside_refl _ _) (by simp)) (by simp)) (by simp))
      (RegFile.get_set_same _ (by decide) _)
  | sge =>
    unfold emitCmp
    apply Program.wp_append; apply Program.wp_append
    apply emitSextFrom_wp .t0 (by decide) hn
    apply emitSextFrom_wp .t1 (by decide) hn
    apply Program.wp_cons
    apply wp_slt
    apply wp_xori
    simp only [ht0, ht1, RegFile.get_set_of_ne, RegFile.get_set_same, RegFile.set_set_same,
      ne_eq, reduceCtorEq, not_false_eq_true, setWidth_zeroExtend_eq hn32, slt_signExtend hn32,
      xor1_bool_toBitVec, not_slt_eq_sle]
    exact hQ _ (regsEqOutside_set (regsEqOutside_set (regsEqOutside_set
      (regsEqOutside_refl _ _) (by simp)) (by simp)) (by simp))
      (RegFile.get_set_same _ (by decide) _)


end CmpProof

end LeanQbe.T.Rv32
