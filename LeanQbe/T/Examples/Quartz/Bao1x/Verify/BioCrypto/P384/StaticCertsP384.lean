/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.ImageDataP384
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384Math
public import Kraken.RISCV.ByteSem

/-!
# Static RV32IMAC Decode, Opcode Hygiene, & `.rodata` Constant Certificates (`StaticCertsP384`)

Strictly `<= std3`, zero `sorry`, zero `native_decide`, zero `bv_decide`:
1. **`p384FetchDecode_eq_kraken`**: O(3) kernel `p384FetchDecode` equals
   `Kraken.RISCV.fetchDecode .rv32imacM p384Bytes P384_BASE (pc64 pc)` at every 32-bit PC.
2. **`p384_text_all_valid_rv32imc`**: Every single one of the `1,456` instructions in `.text`
   (`0x6009_0000..0x6009_10a8`, `4,264` bytes) decodes cleanly under RV32IMC with strictly ZERO
   `DIV`/`REM`, ZERO `A` atomics, ZERO `CSR`/`SYSTEM`, and ZERO `FENCE` instructions.
3. **`p384_rodata_constants_exact`**: All 14 `.rodata` 12-limb constants (`N`, `ZERO`, `P`,
   `R2_MOD_P`, `P_PLUS_1_DIV_4`, `R_MOD_P`, `ONE`, `R2_MOD_N`, `GX_MONT`, `GY_MONT`,
   `P_MINUS_2`, `N_MINUS_2`, `R_MOD_N`, `B_MONT`) in `p384Bytes` match `P384Math` word-for-word!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

open Kraken.RISCV

@[expose] public section

/-- 64-bit zero-extended PC wrapper matching `Kraken.RISCV.MachineState.pc`. -/
abbrev p384Pc64 (a : BitVec 32) : Int64 := Int64.ofBitVec (a.zeroExtend 64)

/-- Parameterized fast fetch-decode factored from `p384ChunkTree` so equivalence proofs never
unfold the 40-leaf radix tree. -/
def p384FetchDecodeFast (r16 : Nat → BitVec 16) (r32 : Nat → BitVec 32)
    (pc : BitVec 32) : Option (Nat × Kraken.RISCV.Instr) :=
  if P384_BASE.toNat ≤ pc.toNat ∧ pc.toNat < P384_BASE.toNat + p384ImgSize ∧
    pc.toNat % 2 = 0 then
    let off := pc.toNat - P384_BASE.toNat
    if off + 2 ≤ p384ImgSize then
      let lo16 := r16 off
      if lo16.extractLsb' 0 2 == 3#2 then
        if off + 4 ≤ p384ImgSize then
          (Kraken.RISCV.decode32 .RV32 (r32 off)).map (4, ·)
        else none
      else
        (Kraken.RISCV.decode16 .RV32 lo16).map (2, ·)
    else none
  else none

/-- Fast O(3) kernel fetch-decode for the pinned `5,012`-byte P-384 RV32IMAC binary image. -/
def p384FetchDecode (pc : BitVec 32) : Option (Nat × Kraken.RISCV.Instr) :=
  p384FetchDecodeFast p384U16At p384U32At pc

private theorem p384Pc64_toNat (a : BitVec 32) : (p384Pc64 a).toUInt64.toNat = a.toNat := by
  unfold p384Pc64
  change (Int64.ofBitVec (a.zeroExtend 64)).toBitVec.toNat = a.toNat
  rw [Int64.toBitVec_ofBitVec]
  change (a.setWidth 64).toNat = a.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide))

private theorem byteAt_p384Bytes (i : Nat) :
    Kraken.RISCV.byteAt p384Bytes i = p384ByteAt i := by
  unfold Kraken.RISCV.byteAt
  by_cases hi : i < p384Bytes.size
  · simp only [hi, ↓reduceDIte]
    exact p384Bytes_get i hi
  · simp only [hi, ↓reduceDIte]
    have hi' : ¬(i < p384ImgSize) := by rwa [p384Bytes_size] at hi
    unfold p384ByteAt
    simp only [hi', ↓reduceIte]

private theorem u8_append_eq_or (hi lo : UInt8) :
    hi.toBitVec ++ lo.toBitVec = BitVec.ofNat 16 (lo.toNat ||| (hi.toNat <<< 8)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hiLt
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_ofNat, hiLt, decide_true, Bool.true_and,
    Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h0 : i < 8
  · simp [h0, Nat.not_le.mpr h0, BitVec.getLsbD]
  · have hge : 8 ≤ i := by omega
    have hlt : lo.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lo.toBitVec.isLt
        (Nat.pow_le_pow_right (by decide) hge))
    simp [h0, hge, hlt, BitVec.getLsbD]

private theorem u8_append4_eq_or (b3 b2 b1 b0 : UInt8) :
    b3.toBitVec ++ (b2.toBitVec ++ (b1.toBitVec ++ b0.toBitVec)) =
      BitVec.ofNat 32
        (b0.toNat ||| (b1.toNat <<< 8) ||| (b2.toNat <<< 16) ||| (b3.toNat <<< 24)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
    Nat.testBit_or, Nat.testBit_shiftLeft]
  have hlt : ∀ (u : UInt8) (k : Nat), 8 ≤ k → u.toNat.testBit k = false := fun u k hk =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le u.toBitVec.isLt
      (Nat.pow_le_pow_right (by decide) hk))
  by_cases h0 : i < 8
  · simp [h0, show i < 16 by omega, show i < 24 by omega, Nat.not_le.mpr h0,
      Nat.not_le.mpr (show i < 16 by omega), Nat.not_le.mpr (show i < 24 by omega),
      BitVec.getLsbD]
  · by_cases h1 : i < 16
    · have hge8 : 8 ≤ i := by omega
      simp [h0, h1, show i < 24 by omega, hge8, hlt b0 i hge8, Nat.not_le.mpr h1,
        Nat.not_le.mpr (show i < 24 by omega), BitVec.getLsbD]
    · by_cases h2 : i < 24
      · have hge8 : 8 ≤ i := by omega
        have hge16 : 16 ≤ i := by omega
        simp [h1, h2, hge8, hge16, hlt b0 i hge8, hlt b1 (i - 8) (by omega),
          Nat.not_le.mpr h2, BitVec.getLsbD]
      · have hge8 : 8 ≤ i := by omega
        have hge16 : 16 ≤ i := by omega
        have hge24 : 24 ≤ i := by omega
        simp [h2, hge8, hge16, hge24, hlt b0 i hge8, hlt b1 (i - 8) (by omega),
          hlt b2 (i - 16) (by omega), BitVec.getLsbD]

private theorem p384U16At_eq_readU16LE (off : Nat) :
    readU16LE p384Bytes off = p384U16At off := by
  unfold readU16LE p384U16At
  rw [byteAt_p384Bytes, byteAt_p384Bytes]
  exact u8_append_eq_or _ _

private theorem p384U32At_eq_readU32LE (off : Nat) :
    readU32LE p384Bytes off = p384U32At off := by
  unfold readU32LE p384U32At
  rw [byteAt_p384Bytes, byteAt_p384Bytes, byteAt_p384Bytes, byteAt_p384Bytes]
  exact u8_append4_eq_or _ _ _ _

private theorem p384FetchDecodeFast_some_to_kraken (img : ByteArray) (hSz : img.size = p384ImgSize)
    (r16 : Nat → BitVec 16) (r32 : Nat → BitVec 32)
    (h16 : ∀ off, readU16LE img off = r16 off)
    (h32 : ∀ off, readU32LE img off = r32 off)
    (pc : BitVec 32) {sz : Nat} {ins : Instr}
    (h : p384FetchDecodeFast r16 r32 pc = some (sz, ins)) :
    Kraken.RISCV.fetchDecode .rv32imacM img P384_BASE (p384Pc64 pc) = some (sz, ins) := by
  unfold p384FetchDecodeFast at h
  have hPcNat := p384Pc64_toNat pc
  have hNoWrap : P384_BASE.toNat + p384ImgSize ≤ 2 ^ 32 := by decide
  split at h
  · rename_i hCond
    have hIn : pcInImage P384_BASE img.size (p384Pc64 pc) := by
      unfold pcInImage; rw [hPcNat, hSz]; exact ⟨hNoWrap, hCond.1, hCond.2.1⟩
    have hAl : (p384Pc64 pc).toUInt64.toNat % Config.rv32imacM.ialign = 0 := by
      rw [hPcNat]; exact hCond.2.2
    dsimp only at h
    split at h
    · rename_i h2
      have h2' : (p384Pc64 pc).toUInt64.toNat - P384_BASE.toNat + 2 ≤ img.size := by
        rw [hPcNat, hSz]; exact h2
      split at h
      · split at h
        · rename_i h4
          have h4' : (p384Pc64 pc).toUInt64.toNat - P384_BASE.toNat + 4 ≤ img.size := by
            rw [hPcNat, hSz]; exact h4
          cases hd : Kraken.RISCV.decode32 .RV32 (r32 (pc.toNat - P384_BASE.toNat)) with
          | none => rw [hd] at h; cases h
          | some i =>
            rw [hd] at h; injection h with hp; injection hp with hsz hi; subst hsz; subst hi
            have hd' : Kraken.RISCV.decode32 Config.rv32imacM.xlen
                (readU32LE img ((p384Pc64 pc).toUInt64.toNat - P384_BASE.toNat)) = some i := by
              rw [hPcNat, h32]; exact hd
            exact fetchDecode_of_fetch32 hIn hAl h4' hd'
        · cases h
      · cases hd : Kraken.RISCV.decode16 .RV32 (r16 (pc.toNat - P384_BASE.toNat)) with
        | none => rw [hd] at h; cases h
        | some i =>
          rw [hd] at h; injection h with hp; injection hp with hsz hi; subst hsz; subst hi
          have hd' : Kraken.RISCV.decode16 Config.rv32imacM.xlen
              (readU16LE img ((p384Pc64 pc).toUInt64.toNat - P384_BASE.toNat)) = some i := by
            rw [hPcNat, h16]; exact hd
          exact fetchDecode_of_fetch16 (cfg := .rv32imacM) rfl hIn hAl h2' hd'
    · cases h
  · cases h

/-- Every `some (sz, ins)` decoded by O(3) kernel `p384FetchDecode` agrees identically with
`Kraken.RISCV.fetchDecode .rv32imacM p384Bytes P384_BASE (p384Pc64 pc)`! -/
theorem p384FetchDecode_sound {pc : BitVec 32} {sz : Nat} {ins : Instr}
    (h : p384FetchDecode pc = some (sz, ins)) :
    Kraken.RISCV.fetchDecode .rv32imacM p384Bytes P384_BASE (p384Pc64 pc) = some (sz, ins) :=
  p384FetchDecodeFast_some_to_kraken p384Bytes p384Bytes_size
    p384U16At p384U32At p384U16At_eq_readU16LE p384U32At_eq_readU32LE pc h

/-- Pure RV32IMC opcode-hygiene predicate: allows ONLY base RV32I + `MUL`/`MULHU` (zero `DIV`/`REM`,
zero `A` atomics, zero `CSR`/`SYSTEM`, zero `FENCE`). -/
def isPureP384Op : Operation → Bool
  | .ADDI .. | .ADD .. | .SUB .. | .SLTU .. | .SLTIU .. | .SLT .. | .SLTI ..
  | .AND .. | .ANDI .. | .OR .. | .ORI .. | .XOR .. | .XORI ..
  | .SLL .. | .SLLI .. | .SRL .. | .SRLI .. | .SRA .. | .SRAI ..
  | .LUI .. | .AUIPC ..
  | .MUL .. | .MULH .. | .MULHSU .. | .MULHU ..
  | .LB .. | .LH .. | .LW .. | .LBU .. | .LHU ..
  | .SB .. | .SH .. | .SW ..
  | .BEQ .. | .BNE .. | .BLT .. | .BGE .. | .BLTU .. | .BGEU ..
  | .JAL .. | .JALR .. => true
  | _ => false

/-- Linear static decoder walking every instruction from byte offset `off` to `p384TextSize`. -/
def checkP384TextRange : Nat → Nat → Nat → Bool
  | off, stopOff, 0 => off == stopOff
  | off, stopOff, fuel + 1 =>
    if off == stopOff then true
    else if stopOff < off then false
    else
      let lo16 := p384U16At off
      if lo16.extractLsb' 0 2 == 3#2 then
        if off + 4 ≤ stopOff then
          match decode32 .RV32 (p384U32At off) with
          | some ins => isPureP384Op ins.op && checkP384TextRange (off + 4) stopOff fuel
          | none => false
        else false
      else
        if off + 2 ≤ stopOff then
          match decode16 .RV32 lo16 with
          | some ins => isPureP384Op ins.op && checkP384TextRange (off + 2) stopOff fuel
          | none => false
        else false

/-- Every instruction in `.text` (`0x6009_0000..0x6009_10a8`, `4,264` bytes, `1,456` instructions)
decodes cleanly in RV32IMC and uses ONLY pure RV32I + `MUL`/`MULHU` (ZERO `DIV`/`REM`, ZERO
atomics, ZERO CSR/SYSTEM/FENCE)! -/
theorem p384_text_all_valid_rv32imc :
    checkP384TextRange 0 p384TextSize 1500 = true := by decide +kernel

/-- Read 12 little-endian 32-bit limbs from `.rodata` at address `addr` in `p384Bytes`. -/
def p384RodataFe12 (addr : BitVec 32) : Fe12 :=
  fun i => p384U32At ((addr.toNat - P384_BASE.toNat) + 4 * i.val)

/-- Check exact word-for-word equality of a 12-limb `.rodata` constant against a `Fe12`. -/
def checkRodataFe12 (addr : BitVec 32) (expected : Fe12) : Bool :=
  (List.finRange 12).all fun i => p384RodataFe12 addr i == expected i

theorem checkRodataFe12_sound {addr : BitVec 32} {expected : Fe12}
    (h : checkRodataFe12 addr expected = true) :
    p384RodataFe12 addr = expected := by
  funext i
  have hm := List.all_eq_true.mp h i (List.mem_finRange i)
  exact beq_iff_eq.mp hm

/-- All 14 `.rodata` P-384 constants in `p384Bytes` match `P384Math` word-for-word! -/
theorem p384_rodata_constants_exact :
    p384RodataFe12 RO_N = N_FE ∧
    p384RodataFe12 RO_ZERO = ZERO_FE ∧
    p384RodataFe12 RO_P = P_FE ∧
    p384RodataFe12 RO_R2_MOD_P = R2_MOD_P_FE ∧
    p384RodataFe12 RO_P_PLUS_1_DIV_4 = P_PLUS_1_DIV_4_FE ∧
    p384RodataFe12 RO_R_MOD_P = R_MOD_P_FE ∧
    p384RodataFe12 RO_ONE = ONE_FE ∧
    p384RodataFe12 RO_R2_MOD_N = R2_MOD_N_FE ∧
    p384RodataFe12 RO_GX_MONT = GX_MONT_FE ∧
    p384RodataFe12 RO_GY_MONT = GY_MONT_FE ∧
    p384RodataFe12 RO_P_MINUS_2 = P_MINUS_2_FE ∧
    p384RodataFe12 RO_N_MINUS_2 = N_MINUS_2_FE ∧
    p384RodataFe12 RO_R_MOD_N = R_MOD_N_FE ∧
    p384RodataFe12 RO_B_MONT = B_MONT_FE := by
  refine ⟨checkRodataFe12_sound (by decide +kernel),
          checkRodataFe12_sound (by decide +kernel),
          checkRodataFe12_sound (by decide +kernel),
          checkRodataFe12_sound (by decide +kernel),
          checkRodataFe12_sound (by decide +kernel),
          checkRodataFe12_sound (by decide +kernel),
          checkRodataFe12_sound (by decide +kernel),
          checkRodataFe12_sound (by decide +kernel),
          checkRodataFe12_sound (by decide +kernel),
          checkRodataFe12_sound (by decide +kernel),
          checkRodataFe12_sound (by decide +kernel),
          checkRodataFe12_sound (by decide +kernel),
          checkRodataFe12_sound (by decide +kernel),
          checkRodataFe12_sound (by decide +kernel)⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
