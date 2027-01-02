/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.RISCV.Encode
public import Kraken.RISCV.Encode16
public import Kraken.RISCV.Print
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Decode

/-!
# BIO Assembler Helpers & Static Errata Validators (`BioIsa.Asm`)

Reuses `Kraken.RISCV.Encode` (`resolveInstr`, `encode32 .RV32`), `Kraken.RISCV.Print`,
and `BioIsa.Decode` with zero duplicated 32-bit instruction encoding or printing:
- BIO device-register `Reg` aliases (`bioFifo0..3`, `bioQuantum`, `bioGpio*`, `bioEv*`,
  `bioClkId`).
- `bioAssembleWords`: resolves labels and encodes a `Kraken.RISCV.Program` (such as one
  parsed with `Kraken.RISCV.Parser`'s `⸨prog| ...⸩`) into `List (BitVec 32)` via
  `Kraken.RISCV.resolveInstr` + `encode32 .RV32`.
- `bioWordsToBytes` / `bioHalfwordsToWords` / `bioHalfwordsToBytes`: byte/word packers
  for `Imem` loading and `Kraken.RISCV.stepB` images.
- `checkBioWords`, `checkBioRefinableWords`, `checkBioPureRv32eWords`, and
  `checkBioHalfwords`: kernel-decidable static errata validators strictly stronger than
  `bio-sim/sw/bio_errata_check.py` (catching E1 `x20`/`x30`, E2 compressed shifts, E3
  clobbers, E4 `FENCE`, E5 `MUL*` FIFO, E9.2a dual-FIFO, and E9.2b FIFO+`x30`).
- Minimal 16-bit RV32C halfword constructors for compressed-ISA golden tests (verified
  against `Kraken.RISCV.decode16 .RV32`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

open Kraken.RISCV

/-! ## 1. BIO Peripheral Register Aliases (`x16..x31`) -/

abbrev bioFifo0    : Reg := .x16
abbrev bioFifo1    : Reg := .x17
abbrev bioFifo2    : Reg := .x18
abbrev bioFifo3    : Reg := .x19
abbrev bioQuantum  : Reg := .x20
abbrev bioGpio     : Reg := .x21
abbrev bioGpioSet  : Reg := .x22
abbrev bioGpioClrN : Reg := .x23
abbrev bioGpdirSet : Reg := .x24
abbrev bioGpdirClr : Reg := .x25
abbrev bioGpioMask : Reg := .x26
abbrev bioEvMask   : Reg := .x27
abbrev bioEvSet    : Reg := .x28
abbrev bioEvClr    : Reg := .x29
abbrev bioEvWait   : Reg := .x30
abbrev bioClkId    : Reg := .x31

/-! ## 2. 32-Bit Program Assembler (via `Kraken.RISCV.Encode`) -/

/-- Collect label byte addresses for a 32-bit-aligned `Kraken.RISCV.Program` starting at
`baseAddr`. Returns `none` on unsupported non-4-byte data directives. -/
@[expose] def collectBioLabels (baseAddr : BitVec 32) (prog : Kraken.RISCV.Program) :
    Option (List (Kraken.Label × Int64)) :=
  let rec go (pc : Int64) (acc : List (Kraken.Label × Int64)) :
      Kraken.RISCV.Program → Option (List (Kraken.Label × Int64))
    | [] => some acc
    | .label l :: rest => go pc ((l, pc) :: acc) rest
    | .instr _ :: rest => go (pc + 4) acc rest
    | .word 4 _ :: rest => go (pc + 4) acc rest
    | .word 0 _ :: rest => go pc acc rest
    | .byteArray bs :: rest =>
      if bs.isEmpty then go pc acc rest else none
    | .word _ _ :: _ | .align _ _ :: _ | .nop _ :: _ | .nops _ :: _ => none
  go (Int64.ofBitVec (baseAddr.zeroExtend 64)) [] prog

/-- Assemble a `Kraken.RISCV.Program` (32-bit instructions, labels, and `.word 4` entries)
starting at `baseAddr` into 32-bit words via `Kraken.RISCV.resolveInstr` and
`Kraken.RISCV.encode32 .RV32`. -/
@[expose] noncomputable def bioAssembleWords (prog : Kraken.RISCV.Program)
    (baseAddr : BitVec 32 := 0#32) : Option (List (BitVec 32)) := do
  let lbls ← collectBioLabels baseAddr prog
  letI : Kraken.Labels := ⟨fun l => (lbls.find? (fun p => p.1 == l)).map Prod.snd⟩
  let rec go (pc : Int64) (acc : List (BitVec 32)) :
      Kraken.RISCV.Program → Option (List (BitVec 32))
    | [] => some acc.reverse
    | .label _ :: rest => go pc acc rest
    | .instr ins :: rest => do
      let w ← encode32 .RV32 (resolveInstr ⟨pc, pc + 4⟩ ins)
      go (pc + 4) (w :: acc) rest
    | .word 4 c :: rest =>
      let w := (c.interp! ⟨pc, pc + 4⟩).toBitVec.setWidth 32
      go (pc + 4) (w :: acc) rest
    | .word 0 _ :: rest => go pc acc rest
    | .byteArray bs :: rest =>
      if bs.isEmpty then go pc acc rest else none
    | .word _ _ :: _ | .align _ _ :: _ | .nop _ :: _ | .nops _ :: _ => none
  go (Int64.ofBitVec (baseAddr.zeroExtend 64)) [] prog

/-- Unwrap `bioAssembleWords`, defaulting to `[]` on error (use with `isSome` checks). -/
@[expose] noncomputable def bioAssembleWords! (prog : Kraken.RISCV.Program)
    (baseAddr : BitVec 32 := 0#32) : List (BitVec 32) :=
  (bioAssembleWords prog baseAddr).getD []

/-- Append one 32-bit word in little-endian byte order to a `ByteArray`. -/
@[expose] def pushWordLE (ba : ByteArray) (w : BitVec 32) : ByteArray :=
  let b0 := UInt8.ofBitVec (w.extractLsb' 0 8)
  let b1 := UInt8.ofBitVec (w.extractLsb' 8 8)
  let b2 := UInt8.ofBitVec (w.extractLsb' 16 8)
  let b3 := UInt8.ofBitVec (w.extractLsb' 24 8)
  (((ba.push b0).push b1).push b2).push b3

/-- Convert a list of 32-bit instruction words into a little-endian `ByteArray`
suitable for `Kraken.RISCV.stepB`. -/
@[expose] def bioWordsToBytes (words : List (BitVec 32)) : ByteArray :=
  words.foldl pushWordLE ByteArray.empty

/-- Pack a list of 16-bit halfwords (mixed RV32C + 32-bit instructions, little-endian) into
32-bit words for `Imem`. Pads a trailing odd halfword with `c.nop` (`0x0001#16`). -/
@[expose] def bioHalfwordsToWords : List (BitVec 16) → List (BitVec 32)
  | [] => []
  | [lo] => [0x0001#16 ++ lo]
  | lo :: hi :: rest => (hi ++ lo) :: bioHalfwordsToWords rest

/-- Convert a list of 16-bit halfwords into a little-endian `ByteArray`. -/
@[expose] def bioHalfwordsToBytes (hws : List (BitVec 16)) : ByteArray :=
  hws.foldl (fun ba h =>
    let b0 := UInt8.ofBitVec (h.extractLsb' 0 8)
    let b1 := UInt8.ofBitVec (h.extractLsb' 8 8)
    (ba.push b0).push b1) ByteArray.empty

/-- Split a 32-bit instruction word into its two little-endian 16-bit halfwords `[lo, hi]`. -/
@[expose] def wordToHalfwords (w : BitVec 32) : List (BitVec 16) :=
  [w.extractLsb' 0 16, w.extractLsb' 16 16]

/-- Canonical GNU assembly formatting via `Kraken.RISCV.print`. -/
@[expose] def bioPrintProgram (prog : Kraken.RISCV.Program) : String :=
  Kraken.RISCV.print prog

/-! ## 3. Decidable Static Errata & Purity Validators -/

/-- Validate every instruction in a 32-bit word image against a per-instruction predicate `p`.
For words whose low halfword is compressed (`lo16[1:0] ≠ 3#2`), checks both packed 16-bit
halfwords (and rejects a 32-bit instruction starting at the upper halfword). -/
@[expose] def checkBioWordsWith (p : DecodedBioInstr → Bool) (words : List (BitVec 32)) : Bool :=
  words.all fun w =>
    let lo16 := w.extractLsb' 0 16
    if lo16.extractLsb' 0 2 == 3#2 then
      match bioDecode lo16 w with
      | some d => p d
      | none   => false
    else
      let hi16 := w.extractLsb' 16 16
      (match bioDecode lo16 w with | some d => p d | none => false) &&
      (hi16.extractLsb' 0 2 != 3#2) &&
      (match bioDecode hi16 (0#16 ++ hi16) with | some d => p d | none => false)

/-- Tier-1 validator: every instruction in `words` is legal and satisfies `bioRefinableInstr`. -/
@[expose] def checkBioRefinableWords (words : List (BitVec 32)) : Bool :=
  checkBioWordsWith bioRefinableInstr words

/-- Tier-2 validator: every instruction in `words` is legal and satisfies `bioWellFormedInstr`.
Strictly stronger than `bio-sim/sw/bio_errata_check.py`. -/
@[expose] def checkBioWords (words : List (BitVec 32)) : Bool :=
  checkBioWordsWith bioWellFormedInstr words

/-- Tier-3 validator: every instruction in `words` is legal and satisfies `isPureRv32eBioInstr`. -/
@[expose] def checkBioPureRv32eWords (words : List (BitVec 32)) : Bool :=
  checkBioWordsWith isPureRv32eBioInstr words

/-- General halfword-stream validator supporting 32-bit instructions straddling 32-bit word
boundaries (`pc % 4 == 2`) as well as 16-bit RV32C instructions. -/
@[expose] def checkBioHalfwordsWith (p : DecodedBioInstr → Bool) : List (BitVec 16) → Bool
  | [] => true
  | [lo] =>
    if lo.extractLsb' 0 2 == 3#2 then false
    else match bioDecode lo (0#16 ++ lo) with
      | some d => p d
      | none   => false
  | lo :: hi :: rest =>
    if lo.extractLsb' 0 2 == 3#2 then
      let w := hi ++ lo
      (match bioDecode lo w with | some d => p d | none => false) &&
      checkBioHalfwordsWith p rest
    else
      (match bioDecode lo (hi ++ lo) with | some d => p d | none => false) &&
      checkBioHalfwordsWith p (hi :: rest)

/-- Tier-2 halfword-stream errata validator (handles mixed 16/32-bit BIO programs). -/
@[expose] def checkBioHalfwords (hws : List (BitVec 16)) : Bool :=
  checkBioHalfwordsWith bioWellFormedInstr hws

/-! ## 4. Minimal Verified RV32C 16-Bit Constructors (for Compressed-ISA Tests) -/

/-- `c.nop` (`0x0001#16`). -/
@[expose] def cNop : BitVec 16 := 0x0001#16

/-- `c.ebreak` (`0x9002#16`). -/
@[expose] def cEbreak : BitVec 16 := 0x9002#16

/-- `c.li rd, imm6` (`ADDI rd, x0, sext(imm6)`). -/
@[expose] def cLi (rd : Reg) (imm6 : BitVec 6) : BitVec 16 :=
  0b010#3 ++ (imm6.extractLsb' 5 1 ++ (rd.toBitVec5 ++ (imm6.extractLsb' 0 5 ++ 0b01#2)))

/-- `c.addi rd, imm6` (`ADDI rd, rd, sext(imm6)`). -/
@[expose] def cAddi (rd : Reg) (imm6 : BitVec 6) : BitVec 16 :=
  0b000#3 ++ (imm6.extractLsb' 5 1 ++ (rd.toBitVec5 ++ (imm6.extractLsb' 0 5 ++ 0b01#2)))

/-- `c.slli rd, shamt5` (`SLLI rd, rd, shamt5`). -/
@[expose] def cSlli (rd : Reg) (shamt5 : BitVec 5) : BitVec 16 :=
  0b000#3 ++ (0#1 ++ (rd.toBitVec5 ++ (shamt5 ++ 0b10#2)))

/-- `c.mv rd, rs2` (`ADD rd, x0, rs2`, requires `rs2 ≠ x0`). -/
@[expose] def cMv (rd rs2 : Reg) : BitVec 16 :=
  0b100#3 ++ (0#1 ++ (rd.toBitVec5 ++ (rs2.toBitVec5 ++ 0b10#2)))

/-- `c.add rd, rs2` (`ADD rd, rd, rs2`, requires `rs2 ≠ x0`). -/
@[expose] def cAdd (rd rs2 : Reg) : BitVec 16 :=
  0b100#3 ++ (1#1 ++ (rd.toBitVec5 ++ (rs2.toBitVec5 ++ 0b10#2)))

/-- `c.sub rd', rs2'` (`SUB rd', rd', rs2'` for prime registers `r' = 0..7` → `x8..x15`). -/
@[expose] def cSub (rdp rs2p : BitVec 3) : BitVec 16 :=
  0b100011#6 ++ (rdp ++ (0b00#2 ++ (rs2p ++ 0b01#2)))

/-- `c.sw rs2', uimm7(rs1')` (`uimm7` word-aligned offset in `0..124`, multiple of 4). -/
@[expose] def cSw (rs2p rs1p : BitVec 3) (uimm7 : BitVec 7) : BitVec 16 :=
  0b110#3 ++ (uimm7.extractLsb' 3 3 ++ (rs1p ++ (uimm7.extractLsb' 2 1 ++
    (uimm7.extractLsb' 6 1 ++ (rs2p ++ 0b00#2)))))

/-- `c.lw rd', uimm7(rs1')` (`uimm7` word-aligned offset in `0..124`, multiple of 4). -/
@[expose] def cLw (rdp rs1p : BitVec 3) (uimm7 : BitVec 7) : BitVec 16 :=
  0b010#3 ++ (uimm7.extractLsb' 3 3 ++ (rs1p ++ (uimm7.extractLsb' 2 1 ++
    (uimm7.extractLsb' 6 1 ++ (rdp ++ 0b00#2)))))

/-- `c.bnez rs1', imm9` (`BNE rs1', x0, sext(imm9)`, `imm9` even). -/
@[expose] def cBnez (rs1p : BitVec 3) (imm9 : BitVec 9) : BitVec 16 :=
  0b111#3 ++ (imm9.extractLsb' 8 1 ++ (imm9.extractLsb' 3 2 ++ (rs1p ++
    (imm9.extractLsb' 6 2 ++ (imm9.extractLsb' 1 2 ++ (imm9.extractLsb' 5 1 ++ 0b01#2))))))

/-- `c.j imm12` (`JAL x0, sext(imm12)`, `imm12` even). -/
@[expose] def cJ (imm12 : BitVec 12) : BitVec 16 :=
  0b101#3 ++ (imm12.extractLsb' 11 1 ++ (imm12.extractLsb' 4 1 ++ (imm12.extractLsb' 8 2 ++
    (imm12.extractLsb' 10 1 ++ (imm12.extractLsb' 6 1 ++ (imm12.extractLsb' 7 1 ++
      (imm12.extractLsb' 1 3 ++ (imm12.extractLsb' 5 1 ++ 0b01#2))))))))

/-! ## 5. Kernel Self-Checks for RV32C Constructors -/

theorem cNop_decodes :
    decode16 .RV32 cNop = some ⟨.ADDI .x0 .x0 (.int64 0)⟩ := rfl

theorem cLi_decodes_example :
    decode16 .RV32 (cLi .a0 7#6) = some ⟨.ADDI .a0 .x0 (.int64 7)⟩ := rfl

theorem cAddi_decodes_example :
    decode16 .RV32 (cAddi .a0 (BitVec.ofInt 6 (-1))) =
      some ⟨.ADDI .a0 .a0 (.int64 (-1))⟩ := rfl

theorem cSlli_decodes_example :
    decode16 .RV32 (cSlli .a0 20#5) = some ⟨.SLLI .a0 .a0 20⟩ := rfl

theorem cMv_decodes_example :
    decode16 .RV32 (cMv .a1 .a0) = some ⟨.ADD .a1 .x0 .a0⟩ := rfl

theorem cAdd_decodes_example :
    decode16 .RV32 (cAdd .a0 .a1) = some ⟨.ADD .a0 .a0 .a1⟩ := rfl

theorem cSub_decodes_example :
    decode16 .RV32 (cSub 2#3 3#3) = some ⟨.SUB .a0 .a0 .a1⟩ := rfl

theorem cSw_decodes_example :
    decode16 .RV32 (cSw 3#3 2#3 8#7) =
      some ⟨.SW .a1 { base := .a0, offset := .int64 8 }⟩ := rfl

theorem cLw_decodes_example :
    decode16 .RV32 (cLw 4#3 2#3 8#7) =
      some ⟨.LW .a2 { base := .a0, offset := .int64 8 }⟩ := rfl

theorem cBnez_decodes_example :
    decode16 .RV32 (cBnez 2#3 (BitVec.ofInt 9 (-4))) =
      some ⟨.BNE .a0 .x0 (.int64 (-4))⟩ := rfl

theorem cJ_decodes_example :
    decode16 .RV32 (cJ (BitVec.ofInt 12 (-6))) =
      some ⟨.JAL .x0 (.int64 (-6))⟩ := rfl

theorem cEbreak_decodes :
    decode16 .RV32 cEbreak = some ⟨.EBREAK⟩ := rfl

/-! ## 6. Verified `Kraken.RISCV.Encode16` → `BioIsa.bioDecode` Bridge -/

/-- Any BIO-supported instruction compressed by `encode16 .RV32` decodes back via `bioDecode`
as a 2-byte instruction with identical `Kraken.RISCV.Instr`. -/
theorem bioDecode_encode16 (ins : Instr) (h : BitVec 16) (full32 : BitVec 32)
    (he : encode16 .RV32 ins = some h) (hsup : isBioSupportedOp ins.op = true) :
    ∃ d, bioDecode h full32 = some d ∧ d.instr = ins ∧ d.size = 2 := by
  simp [bioDecode, encode16_lo2_ne_three .RV32 ins h he, decode16_encode16 .RV32 ins h he, hsup]

/-- Any BIO-supported instruction encoded by auto-compressing `encodeHalfwords .RV32` decodes
back via `bioDecode` with identical `Kraken.RISCV.Instr` and matching byte length (`2` or `4`). -/
theorem bioDecode_encodeHalfwords (ins : Instr) (hws : List (BitVec 16))
    (he : encodeHalfwords .RV32 ins = some hws) (hsup : isBioSupportedOp ins.op = true) :
    (∃ h, hws = [h] ∧ ∀ full32, ∃ d, bioDecode h full32 = some d ∧ d.instr = ins ∧ d.size = 2) ∨
    (∃ lo hi, hws = [lo, hi] ∧
      ∃ d, bioDecode lo (hi ++ lo) = some d ∧ d.instr = ins ∧ d.size = 4) := by
  unfold encodeHalfwords encodeHalfwordsWithRvc at he
  simp only [↓reduceIte] at he
  cases h16 : encode16 .RV32 ins with
  | some h =>
    simp [h16] at he
    subst he
    exact Or.inl ⟨h, rfl, fun full32 => bioDecode_encode16 ins h full32 h16 hsup⟩
  | none =>
    simp only [h16, Option.map_eq_some_iff] at he
    rcases he with ⟨w, hw, rfl⟩
    have hjoin : w.extractLsb' 16 16 ++ w.extractLsb' 0 16 = w := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
      split <;> simp_all <;> omega
    refine Or.inr ⟨w.extractLsb' 0 16, w.extractLsb' 16 16, rfl, ?_⟩
    simp [bioDecode, encode32_lo2_eq_three .RV32 ins w hw, hjoin,
      decode32_encode32 .RV32 ins w hw, hsup]

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
