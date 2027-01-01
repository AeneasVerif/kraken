/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.RISCV.Syntax
public import Kraken.RISCV.Semantics
public import Kraken.RISCV.LabelSet
public import Kraken.RISCV.Monotonicity
public import Kraken.RISCV.OmniSemantics
public import Kraken.RISCV.Decode
public import Kraken.RISCV.Encode
public import Kraken.RISCV.ByteSem
public import LeanQbe.T.Rv32.Wp
public import LeanQbe.T.Ty

/-!
# RV32IM Assembler, Kernel Image Validator, & Host-to-ByteSem Soundness Bridge

Pure, kernel-reducible (`<= std3`, zero `HashMap`, zero well-founded recursion, zero `bv_decide`,
zero `native_decide`) RV32IM assembler and soundness bridge from directive-level Kraken RISC-V
semantics (`Kraken.RISCV.step1 .rv32im (@Host.exe (hostOfProg ...))`) to host-free Harvard
byte-fetching semantics (`Kraken.RISCV.byteStep1 .rv32im img baseAddr`):

1. **Label-Offset Table & Assembler (`dirByteSize`, `progByteSize`, `progLabelOffsets`,
   `lookupOffset`, `encodeWordLE`, `assembleProg`):**
   Pure structural single-pass label-offset collection and position-independent RV32IM machine-code
   assembly via `Kraken.RISCV.resolveInstr` + `Kraken.RISCV.encode32 .RV32`.
2. **Kernel-Fast Decidable Image & Store Checkers (`checkRv32Image`, `allStoresFullWord`):**
   - `checkRv32Image p img entries` verifies exact byte-for-byte agreement between `p` and `img`
     via `readU32LE` (proved equivalent to `assembleProg p = some (img, entries)`).
   - `allStoresFullWord img` verifies every 32-bit word in `img` decodes to neither `.SB` nor `.SH`
     (guaranteeing every store is a full-word `SW` for Bao1x `SyncRamStep` RDW safety).
3. **Host-to-ByteSem Soundness Bridge (`hostOfProg`, `step1_implies_byteStep1`,
   `host_to_byteSem_of_assemble`, `host_to_byteSem_of_check`):**
   Constructs the uniform 4-byte `Kraken.RISCV.Host` at any 4-byte-aligned `baseAddr : BitVec 32`
   and lifts every terminating `Eventually (step1 .rv32im Host.exe)` derivation to
   `Eventually (byteStep1 .rv32im img baseAddr)` via `Kraken.RISCV.decode32_encode32`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Rv32

open Kraken.RISCV
open LeanQbe.T (listNodup listNodup_iff listNodup_nodup)

@[expose] public section

/-! ## 1. Label-Offset Table & RV32IM Assembler -/

/-- Byte size of a single RISC-V directive under uniform 32-bit RV32IM encoding. -/
def dirByteSize : Directive → Nat
  | .instr _      => 4
  | .label _      => 0
  | .byteArray bs => bs.size
  | .word n _     => n
  | .align _ _    => 0
  | .nop _        => 4
  | .nops n       => n

/-- Total byte size of a RISC-V `Program` under uniform 32-bit RV32IM encoding. -/
def progByteSize : Program → Nat
  | []      => 0
  | d :: ds => dirByteSize d + progByteSize ds

/-- Structural accumulator pass collecting `(label, byteOffset)` for every `.label` directive. -/
def progLabelOffsetsAux (off : Nat) : Program → List (String × Nat)
  | []      => []
  | d :: ds =>
    match d with
    | .label lbl => (lbl, off) :: progLabelOffsetsAux off ds
    | _          => progLabelOffsetsAux (off + dirByteSize d) ds

/-- Collect `(label, byteOffset)` pairs for every `.label` in `p` starting at byte offset `0`. -/
def progLabelOffsets (p : Program) : List (String × Nat) :=
  progLabelOffsetsAux 0 p

/-- Pure structural association-list lookup for label byte offsets. -/
def lookupOffset : List (String × Nat) → String → Option Nat
  | [], _              => none
  | (k, v) :: rest, l  => if k == l then some v else lookupOffset rest l

/-- `Kraken.Labels` instance backed by a pure label-offset table (offset 0 base). -/
@[instance_reducible]
def labelsOfTable (tbl : List (String × Nat)) : Kraken.Labels :=
  ⟨fun l => (lookupOffset tbl l).map Int64.ofNat⟩

/-- Encode a 32-bit word into 4 little-endian bytes `[b0, b1, b2, b3]`. -/
def encodeWordLE (w : BitVec 32) : List UInt8 :=
  [ UInt8.ofBitVec (w.extractLsb' 0 8),
    UInt8.ofBitVec (w.extractLsb' 8 8),
    UInt8.ofBitVec (w.extractLsb' 16 8),
    UInt8.ofBitVec (w.extractLsb' 24 8) ]

/-- Relocation weight of a `ConstExpr` under uniform address shift `addr ↦ base + addr`.
- Weight `some 0`: translation-invariant (constant or difference of labels/PCs, plus `%hi`/`%lo` of
  weight-0 expressions).
- Weight `some 1`: shifts linearly by `+ base` (a label, `.before_current_instruction`,
  `.after_current_instruction`, or such an expression plus/minus a weight-0 offset).
- `none`: non-linear under address translation (e.g. `%hi` or `%lo` of a non-zero-weight expr). -/
def constExprRelocWeight : ConstExpr → Option Int
  | .int64 _                  => some 0
  | .label _                  => some 1
  | .before_current_instruction => some 1
  | .after_current_instruction  => some 1
  | .add a b =>
    match constExprRelocWeight a, constExprRelocWeight b with
    | some wa, some wb => some (wa + wb)
    | _, _             => none
  | .sub a b =>
    match constExprRelocWeight a, constExprRelocWeight b with
    | some wa, some wb => some (wa - wb)
    | _, _             => none
  | .hi20 e =>
    match constExprRelocWeight e with
    | some 0 => some 0
    | _      => none
  | .lo12 e =>
    match constExprRelocWeight e with
    | some 0 => some 0
    | _      => none

/-- Check that a branch/jump target expression is PC-relative (shifts by `+ base` under
relocation). Note `.int64 imm` is always PC-relative in `ConstExpr.evalBranchTarget`. -/
def isPcRelTarget : ConstExpr → Bool
  | .int64 _ => true
  | e        => constExprRelocWeight e == some 1

/-- Check that an `Operation` is position-independent (non-branch immediates have relocation
weight `0`; branch/jump targets are PC-relative). -/
def isPicOp : Operation → Bool
  | .LUI _ imm | .AUIPC _ imm => constExprRelocWeight imm == some 0
  | .JAL _ target => isPcRelTarget target
  | .JALR _ _ offset => constExprRelocWeight offset == some 0
  | .BEQ _ _ target | .BNE _ _ target | .BLT _ _ target | .BGE _ _ target
  | .BLTU _ _ target | .BGEU _ _ target => isPcRelTarget target
  | .LB _ src | .LH _ src | .LW _ src | .LD _ src
  | .LBU _ src | .LHU _ src | .LWU _ src => constExprRelocWeight src.offset == some 0
  | .SB _ dst | .SH _ dst | .SW _ dst | .SD _ dst => constExprRelocWeight dst.offset == some 0
  | .ADDI _ _ imm | .SLTI _ _ imm | .SLTIU _ _ imm | .XORI _ _ imm
  | .ORI _ _ imm | .ANDI _ _ imm | .ADDIW _ _ imm => constExprRelocWeight imm == some 0
  | _ => true

/-- Resolve and encode a single RV32 instruction at relative byte offset `off` under label table
`tbl`. Rejects position-dependent absolute immediates, out-of-range immediates, and RV64-only
instructions. -/
def encodeInstrAt (tbl : List (String × Nat)) (off : Nat) (ins : Instr) : Option (BitVec 32) :=
  if isPicOp ins.op then
    letI : Kraken.Labels := labelsOfTable tbl
    encode32 .RV32 (resolveInstr ⟨Int64.ofNat off, Int64.ofNat (off + 4)⟩ ins)
  else
    none

/-- Pure structural assembly pass over directives tracking byte offset `off`.
Rejects `.byteArray` and `.word` directives (code-only images). -/
def assembleDirs (tbl : List (String × Nat)) (off : Nat) : Program → Option (List UInt8)
  | [] => some []
  | .label _ :: ds => assembleDirs tbl off ds
  | .instr ins :: ds =>
    match encodeInstrAt tbl off ins with
    | none   => none
    | some w =>
      match assembleDirs tbl (off + 4) ds with
      | none      => none
      | some rest => some (encodeWordLE w ++ rest)
  | .byteArray _ :: _ | .word _ _ :: _
  | .align _ _ :: _ | .nop _ :: _ | .nops _ :: _ => none

/-- Assemble a code-only RV32IM `Program` into a little-endian `ByteArray` image and its
`(label, byteOffset)` table. Checks label uniqueness via `listNodup`, rejects data directives,
rejects non-PIC absolute immediates, and rejects any non-encodable or RV64-only instruction. -/
def assembleProg (p : Program) : Option (ByteArray × List (String × Nat)) :=
  let tbl := progLabelOffsets p
  if listNodup (tbl.map Prod.fst) then
    match assembleDirs tbl 0 p with
    | none    => none
    | some bs => some (ByteArray.mk bs.toArray, tbl)
  else
    none

/-- Decidable check verifying every label referenced by `p` is defined in `p`. -/
def checkUsedLabels (p : Program) : Bool :=
  let lbls := Kraken.Program.labels p
  p.usedLabels.all (fun l => lbls.contains l)

end

public section

private theorem checkUsedLabels_sound {p : Program} (h : checkUsedLabels p = true) :
    p.usedLabels ⊆ Kraken.Program.labels p := by
  intro l hl
  unfold checkUsedLabels at h
  rw [List.all_eq_true] at h
  exact List.contains_iff_mem.mp (h l hl)

end

@[expose] public section

/-! ## 2. Kernel-Fast Decidable Image & Store Checkers -/

/-- Structural directive walker verifying `img` matches every instruction in `p` starting at
byte offset `off` and has exact length. -/
def checkRv32Dirs (tbl : List (String × Nat)) (img : ByteArray) (off : Nat) : Program → Bool
  | [] => off == img.size
  | .label _ :: ds => checkRv32Dirs tbl img off ds
  | .instr ins :: ds =>
    decide (off + 4 ≤ img.size) &&
    (match encodeInstrAt tbl off ins with
     | some w => w == readU32LE img off
     | none   => false) &&
    checkRv32Dirs tbl img (off + 4) ds
  | .byteArray _ :: _ | .word _ _ :: _
  | .align _ _ :: _ | .nop _ :: _ | .nops _ :: _ => false

/-- Kernel-fast decidable validator verifying that `(img, entries)` is the exact RV32IM image
assembled from `p` (4-byte aligned size, unique labels, exact `progLabelOffsets p`, and every
`.instr` encodes to `readU32LE img off`). -/
def checkRv32Image (p : Program) (img : ByteArray) (entries : List (String × Nat)) : Bool :=
  let tbl := progLabelOffsets p
  (img.size % 4 == 0) &&
  listNodup (tbl.map Prod.fst) &&
  (entries == tbl) &&
  checkRv32Dirs tbl img 0 p

/-- Returns `false` iff `op` is a sub-word store (`SB` or `SH`). -/
def isNotSubwordStore : Operation → Bool
  | .SB _ _ => false
  | .SH _ _ => false
  | _       => true

/-- Returns `true` iff `w` does not decode under RV32 to a sub-word store (`SB` or `SH`). -/
def wordNotSubwordStore (w : BitVec 32) : Bool :=
  match decode32 .RV32 w with
  | some ins => isNotSubwordStore ins.op
  | none     => true

/-- Structural check over the first `n` 4-byte words of `img`. -/
def allStoresFullWordAux (img : ByteArray) : Nat → Bool
  | 0     => true
  | k + 1 => wordNotSubwordStore (readU32LE img (4 * k)) && allStoresFullWordAux img k

/-- Kernel-fast decidable checker verifying `img.size % 4 = 0` and that no 4-byte word in `img`
decodes under RV32 to `.SB` or `.SH` (so every store in `img` is a full-word `SW`, guaranteeing
Bao1x `SyncRamStep` RDW safety). -/
def allStoresFullWord (img : ByteArray) : Bool :=
  (img.size % 4 == 0) && allStoresFullWordAux img (img.size / 4)

end

public section

private theorem allStoresFullWordAux_sound {img : ByteArray} :
    ∀ {n : Nat}, allStoresFullWordAux img n = true →
      ∀ k, k < n → wordNotSubwordStore (readU32LE img (4 * k)) = true
  | 0, _, _, hk => nomatch hk
  | n + 1, h, k, hk => by
    unfold allStoresFullWordAux at h
    rw [Bool.and_eq_true] at h
    by_cases heq : k = n
    · subst heq; exact h.1
    · exact allStoresFullWordAux_sound h.2 k (by omega)

/-- Soundness of `allStoresFullWord`: every 4-byte-aligned word in `img` that decodes under RV32
is neither `.SB` nor `.SH`. -/
theorem allStoresFullWord_sound {img : ByteArray} (h : allStoresFullWord img = true) :
    img.size % 4 = 0 ∧
    ∀ (off : Nat) (op : Operation),
      off % 4 = 0 → off + 4 ≤ img.size →
      decode32 .RV32 (readU32LE img off) = some ⟨op⟩ →
      (∀ rs2 dst, op ≠ .SB rs2 dst) ∧ (∀ rs2 dst, op ≠ .SH rs2 dst) := by
  unfold allStoresFullWord at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1, fun off op hmod hle hdec => ?_⟩
  have hlt : off / 4 < img.size / 4 := by omega
  have h4 : 4 * (off / 4) = off := by omega
  have hw := allStoresFullWordAux_sound h.2 (off / 4) hlt
  rw [h4] at hw
  unfold wordNotSubwordStore at hw
  rw [hdec] at hw
  dsimp only at hw
  refine ⟨?_, ?_⟩
  · intro rs2 dst heq; subst heq; cases hw
  · intro rs2 dst heq; subst heq; cases hw

/-! ## 3. Little-Endian Word Codec & Image Checker Equivalence Lemmas -/

private theorem recon_u32_extract (w : BitVec 32) :
    w.extractLsb' 24 8 ++ (w.extractLsb' 16 8 ++ (w.extractLsb' 8 8 ++ w.extractLsb' 0 8)) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h24 : i < 24
  · by_cases h16 : i < 16
    · by_cases h8 : i < 8
      · simp [h24, h16, h8]
      · simp [h24, h16, h8, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · simp [h24, h16, show i - 16 < 8 by omega, show 16 + (i - 16) = i by omega]
  · simp [h24, show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega]

private theorem extract_append_byte0 (b3 b2 b1 b0 : BitVec 8) :
    (b3 ++ (b2 ++ (b1 ++ b0))).extractLsb' 0 8 = b0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
    Nat.zero_add, show i < 24 by omega, show i < 16 by omega, ↓reduceIte]

private theorem extract_append_byte1 (b3 b2 b1 b0 : BitVec 8) :
    (b3 ++ (b2 ++ (b1 ++ b0))).extractLsb' 8 8 = b1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
    show 8 + i < 24 by omega, show 8 + i < 16 by omega, show ¬(8 + i < 8) by omega, ↓reduceIte,
    show 8 + i - 8 = i by omega]

private theorem extract_append_byte2 (b3 b2 b1 b0 : BitVec 8) :
    (b3 ++ (b2 ++ (b1 ++ b0))).extractLsb' 16 8 = b2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
    show 16 + i < 24 by omega, show ¬(16 + i < 16) by omega, ↓reduceIte,
    show 16 + i - 16 = i by omega]

private theorem extract_append_byte3 (b3 b2 b1 b0 : BitVec 8) :
    (b3 ++ (b2 ++ (b1 ++ b0))).extractLsb' 24 8 = b3 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
    show ¬(24 + i < 24) by omega, ↓reduceIte, show 24 + i - 24 = i by omega]

private theorem uint8_toBitVec_ofBitVec (b : BitVec 8) : (UInt8.ofBitVec b).toBitVec = b := rfl

private theorem uint8_ofBitVec_toBitVec (u : UInt8) : UInt8.ofBitVec u.toBitVec = u := rfl

private theorem byteAt_of_lt {img : ByteArray} {i : Nat} (h : i < img.size) :
    byteAt img i = img[i]'h := by
  unfold byteAt
  simp only [h, ↓reduceDIte]

private theorem readU32LE_of_bytes {img : ByteArray} {off : Nat} {w : BitVec 32}
    (hle : off + 4 ≤ img.size)
    (h0 : img[off]'(by omega) = UInt8.ofBitVec (w.extractLsb' 0 8))
    (h1 : img[off + 1]'(by omega) = UInt8.ofBitVec (w.extractLsb' 8 8))
    (h2 : img[off + 2]'(by omega) = UInt8.ofBitVec (w.extractLsb' 16 8))
    (h3 : img[off + 3]'(by omega) = UInt8.ofBitVec (w.extractLsb' 24 8)) :
    readU32LE img off = w := by
  unfold readU32LE
  rw [byteAt_of_lt (by omega), byteAt_of_lt (by omega),
      byteAt_of_lt (by omega), byteAt_of_lt (by omega),
      h0, h1, h2, h3,
      uint8_toBitVec_ofBitVec, uint8_toBitVec_ofBitVec,
      uint8_toBitVec_ofBitVec, uint8_toBitVec_ofBitVec]
  exact recon_u32_extract w

private theorem encodeWordLE_readU32LE {img : ByteArray} {off : Nat} (hle : off + 4 ≤ img.size) :
    encodeWordLE (readU32LE img off) =
      [img[off]'(by omega), img[off + 1]'(by omega),
       img[off + 2]'(by omega), img[off + 3]'(by omega)] := by
  unfold encodeWordLE readU32LE
  rw [byteAt_of_lt (by omega), byteAt_of_lt (by omega),
      byteAt_of_lt (by omega), byteAt_of_lt (by omega),
      extract_append_byte0, extract_append_byte1, extract_append_byte2, extract_append_byte3,
      uint8_ofBitVec_toBitVec, uint8_ofBitVec_toBitVec,
      uint8_ofBitVec_toBitVec, uint8_ofBitVec_toBitVec]

private theorem readU16LE_low2_eq_readU32LE_low2 (img : ByteArray) (off : Nat) :
    (readU16LE img off).extractLsb' 0 2 = (readU32LE img off).extractLsb' 0 2 := by
  unfold readU16LE readU32LE
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
    Nat.zero_add, show i < 8 by omega, show i < 16 by omega, show i < 24 by omega, ↓reduceIte]

/-- Every 32-bit word accepted by `decode32` has low 2 bits equal to `0b11` (`3#2`). -/
private theorem decode32_low2_eq_three {x : Xlen} {w : BitVec 32} {ins : Instr}
    (h : decode32 x w = some ins) : w.extractLsb' 0 2 = 3#2 := by
  have h2 : w.extractLsb' 0 2 = (rvOpcode w).extractLsb' 0 2 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [rvOpcode, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add,
      show i < 7 by omega]
  rw [h2]
  unfold decode32 at h
  generalize hop : rvOpcode w = op at h ⊢
  by_cases h1 : op = opLui; · subst h1; rfl
  simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h2 : op = opAuipc; · subst h2; rfl
  simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h3 : op = opJal; · subst h3; rfl
  simp only [beq_false_of_ne h3, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h4 : op = opJalr; · subst h4; rfl
  simp only [beq_false_of_ne h4, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h5 : op = opBranch; · subst h5; rfl
  simp only [beq_false_of_ne h5, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h6 : op = opLoad; · subst h6; rfl
  simp only [beq_false_of_ne h6, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h7 : op = opStore; · subst h7; rfl
  simp only [beq_false_of_ne h7, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h8 : op = opImm; · subst h8; rfl
  simp only [beq_false_of_ne h8, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h9 : op = opImm32; · subst h9; rfl
  simp only [beq_false_of_ne h9, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h10 : op = opReg; · subst h10; rfl
  simp only [beq_false_of_ne h10, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h11 : op = opReg32; · subst h11; rfl
  simp only [beq_false_of_ne h11, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h12 : op = opMiscMem; · subst h12; rfl
  simp only [beq_false_of_ne h12, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h13 : op = opAmo; · subst h13; rfl
  simp only [beq_false_of_ne h13, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h14 : op = opSystem; · subst h14; rfl
  simp only [beq_false_of_ne h14, Bool.false_eq_true, ↓reduceIte] at h
  cases h

private theorem encodeWordLE_length (w : BitVec 32) : (encodeWordLE w).length = 4 := rfl

private theorem assembleDirs_props {tbl : List (String × Nat)} :
    ∀ {p : Program} {off : Nat} {bs : List UInt8},
      assembleDirs tbl off p = some bs →
      bs.length = progByteSize p ∧
      progByteSize p % 4 = 0 ∧
      (∀ d ∈ p, (∃ ins, d = .instr ins) ∨ (∃ lbl, d = .label lbl)) ∧
      (∀ k ins, p[k]? = some (.instr ins) →
        let relOff := progByteSize (p.take k)
        ∃ w : BitVec 32,
          encodeInstrAt tbl (off + relOff) ins = some w ∧
          relOff % 4 = 0 ∧
          ∃ hle : relOff + 4 ≤ bs.length,
            bs[relOff]'(by omega) = UInt8.ofBitVec (w.extractLsb' 0 8) ∧
            bs[relOff + 1]'(by omega) = UInt8.ofBitVec (w.extractLsb' 8 8) ∧
            bs[relOff + 2]'(by omega) = UInt8.ofBitVec (w.extractLsb' 16 8) ∧
            bs[relOff + 3]'(by omega) = UInt8.ofBitVec (w.extractLsb' 24 8)) := by
  intro p
  induction p with
  | nil =>
    intro off bs h
    unfold assembleDirs at h
    cases h
    exact ⟨rfl, rfl, (fun _ hm => nomatch hm), (fun _ _ hk => by cases hk)⟩
  | cons d ds ih =>
    intro off bs h
    cases d with
    | label l =>
      unfold assembleDirs at h
      obtain ⟨hlen, hmod, hcode, hinstr⟩ := ih h
      refine ⟨by simpa [progByteSize, dirByteSize] using hlen,
        by simpa [progByteSize, dirByteSize] using hmod, ?_, ?_⟩
      · intro d' hd
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact Or.inr ⟨l, rfl⟩
        · exact hcode d' hd'
      · intro k ins hk
        cases k with
        | zero => simp at hk
        | succ k' =>
          simp only [List.getElem?_cons_succ] at hk
          dsimp only [List.take_succ_cons, progByteSize, dirByteSize]
          simpa using hinstr k' ins hk
    | instr ins₀ =>
      unfold assembleDirs at h
      cases henc : encodeInstrAt tbl off ins₀ with
      | none => rw [henc] at h; cases h
      | some w₀ =>
        rw [henc] at h
        cases hrest : assembleDirs tbl (off + 4) ds with
        | none => rw [hrest] at h; cases h
        | some rest =>
          rw [hrest] at h
          cases h
          obtain ⟨hlen, hmod, hcode, hinstr⟩ := ih hrest
          have hlenEq : (encodeWordLE w₀ ++ rest).length = progByteSize (.instr ins₀ :: ds) := by
            rw [List.length_append, encodeWordLE_length, hlen]; rfl
          refine ⟨hlenEq, by dsimp only [progByteSize, dirByteSize]; omega, ?_, ?_⟩
          · intro d' hd
            rcases List.mem_cons.mp hd with rfl | hd'
            · exact Or.inl ⟨ins₀, rfl⟩
            · exact hcode d' hd'
          · intro k ins hk
            cases k with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
              cases hk
              refine ⟨w₀, by dsimp only [List.take_zero, progByteSize]; simpa using henc, rfl,
                ⟨by rw [List.length_append, encodeWordLE_length]
                    dsimp only [List.take_zero, progByteSize]; omega,
                 rfl, rfl, rfl, rfl⟩⟩
            | succ k' =>
              simp only [List.getElem?_cons_succ] at hk
              obtain ⟨w, hw, hrmod, hrle, hb0, hb1, hb2, hb3⟩ := hinstr k' ins hk
              have hrel : progByteSize ((.instr ins₀ :: ds).take (k' + 1)) =
                  4 + progByteSize (ds.take k') := rfl
              have hlen4 : (encodeWordLE w₀).length = 4 := rfl
              have hadd : off + (4 + progByteSize (ds.take k')) =
                  off + 4 + progByteSize (ds.take k') := by omega
              have hle' : 4 + progByteSize (ds.take k') + 4 ≤ (encodeWordLE w₀ ++ rest).length := by
                rw [List.length_append, encodeWordLE_length]; omega
              refine ⟨w, by rw [hrel, hadd]; exact hw, by rw [hrel]; omega,
                ⟨by rw [hrel]; exact hle', ?_, ?_, ?_, ?_⟩⟩
              · simp only [hrel]
                rw [List.getElem_append_right (by omega)]
                simpa [hlen4] using hb0
              · simp only [hrel]
                rw [List.getElem_append_right (by omega)]
                have hidx : 4 + progByteSize (ds.take k') + 1 - 4 =
                    progByteSize (ds.take k') + 1 := by omega
                simpa [hlen4, hidx] using hb1
              · simp only [hrel]
                rw [List.getElem_append_right (by omega)]
                have hidx : 4 + progByteSize (ds.take k') + 2 - 4 =
                    progByteSize (ds.take k') + 2 := by omega
                simpa [hlen4, hidx] using hb2
              · simp only [hrel]
                rw [List.getElem_append_right (by omega)]
                have hidx : 4 + progByteSize (ds.take k') + 3 - 4 =
                    progByteSize (ds.take k') + 3 := by omega
                simpa [hlen4, hidx] using hb3
    | byteArray _ | word _ _ | align _ _ | nop _ | nops _ =>
      unfold assembleDirs at h; cases h

private theorem checkRv32Dirs_of_assembleDirs {tbl : List (String × Nat)} {img : ByteArray} :
    ∀ {p : Program} {off : Nat} {bs : List UInt8},
      assembleDirs tbl off p = some bs →
      (hsz : off + bs.length = img.size) →
      (∀ i (hi : i < bs.length), img[off + i]'(by omega) = bs[i]'hi) →
      checkRv32Dirs tbl img off p = true := by
  intro p
  induction p with
  | nil =>
    intro off bs h hsz _
    unfold assembleDirs at h; cases h
    unfold checkRv32Dirs
    simp only [beq_iff_eq]; simp at hsz; omega
  | cons d ds ih =>
    intro off bs h hsz hget
    cases d with
    | label _ =>
      unfold assembleDirs at h
      unfold checkRv32Dirs
      exact ih h hsz hget
    | instr ins =>
      unfold assembleDirs at h
      cases henc : encodeInstrAt tbl off ins with
      | none => rw [henc] at h; cases h
      | some w =>
        rw [henc] at h
        cases hrest : assembleDirs tbl (off + 4) ds with
        | none => rw [hrest] at h; cases h
        | some rest =>
          rw [hrest] at h; cases h
          have hlen4 : (encodeWordLE w ++ rest).length = 4 + rest.length := by
            rw [List.length_append, encodeWordLE_length]
          have hle4 : off + 4 ≤ img.size := by omega
          have h0 : img[off]'(by omega) = UInt8.ofBitVec (w.extractLsb' 0 8) := by
            have := hget 0 (by omega); simpa [encodeWordLE] using this
          have h1 : img[off + 1]'(by omega) = UInt8.ofBitVec (w.extractLsb' 8 8) := by
            have := hget 1 (by omega); simpa [encodeWordLE] using this
          have h2 : img[off + 2]'(by omega) = UInt8.ofBitVec (w.extractLsb' 16 8) := by
            have := hget 2 (by omega); simpa [encodeWordLE] using this
          have h3 : img[off + 3]'(by omega) = UInt8.ofBitVec (w.extractLsb' 24 8) := by
            have := hget 3 (by omega); simpa [encodeWordLE] using this
          have hread : readU32LE img off = w := readU32LE_of_bytes hle4 h0 h1 h2 h3
          unfold checkRv32Dirs
          rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, henc]
          refine ⟨⟨hle4, by simp [hread]⟩, ?_⟩
          refine ih hrest (by omega) ?_
          intro i hi
          have hg := hget (4 + i) (by omega)
          have hidx : off + 4 + i = off + (4 + i) := by omega
          have hr : (encodeWordLE w ++ rest)[4 + i]'(by omega) = rest[i]'hi := by
            rw [List.getElem_append_right (by rw [encodeWordLE_length]; omega)]
            simp [encodeWordLE_length]
          simpa [hidx, hr] using hg
    | byteArray _ | word _ _ | align _ _ | nop _ | nops _ =>
      unfold assembleDirs at h; cases h

private theorem assembleDirs_of_checkRv32Dirs {tbl : List (String × Nat)} {img : ByteArray} :
    ∀ {p : Program} {off : Nat},
      checkRv32Dirs tbl img off p = true →
      off ≤ img.size ∧
      ∃ bs : List UInt8,
        assembleDirs tbl off p = some bs ∧
        ∃ hsz : off + bs.length = img.size,
          ∀ i (hi : i < bs.length), bs[i]'hi = img[off + i]'(by omega) := by
  intro p
  induction p with
  | nil =>
    intro off h
    unfold checkRv32Dirs at h
    rw [beq_iff_eq] at h
    exact ⟨by omega, [], rfl, ⟨by simpa using h, fun _ hi => nomatch hi⟩⟩
  | cons d ds ih =>
    intro off h
    cases d with
    | label _ =>
      unfold checkRv32Dirs at h
      exact ih h
    | instr ins =>
      unfold checkRv32Dirs at h
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨hle4, hmatch⟩, htail⟩
      cases henc : encodeInstrAt tbl off ins with
      | none => rw [henc] at hmatch; cases hmatch
      | some w =>
        rw [henc] at hmatch
        have hw : w = readU32LE img off := beq_iff_eq.mp hmatch
        obtain ⟨_, rest, hrest, hsz, hget⟩ := ih htail
        have hbytes : encodeWordLE w =
            [img[off]'(by omega), img[off + 1]'(by omega),
             img[off + 2]'(by omega), img[off + 3]'(by omega)] := by
          rw [hw]; exact encodeWordLE_readU32LE hle4
        have hsz' : off + (encodeWordLE w ++ rest).length = img.size := by
          rw [List.length_append, encodeWordLE_length]; omega
        refine ⟨by omega, encodeWordLE w ++ rest, ?_, ⟨hsz', ?_⟩⟩
        · unfold assembleDirs; rw [henc, hrest]
        · intro i hi
          have hlen4 : (encodeWordLE w).length = 4 := rfl
          by_cases h4 : i < 4
          · rw [List.getElem_append_left (by omega)]
            have hq : (encodeWordLE w)[i]? =
                ([img[off]'(by omega), img[off + 1]'(by omega),
                  img[off + 2]'(by omega), img[off + 3]'(by omega)])[i]? :=
              congrArg (·[i]?) hbytes
            rw [List.getElem?_eq_getElem (by omega)] at hq
            match i, h4, hq with
            | 0, _, hq => exact Option.some.inj hq
            | 1, _, hq => exact Option.some.inj hq
            | 2, _, hq => exact Option.some.inj hq
            | 3, _, hq => exact Option.some.inj hq
          · rw [List.getElem_append_right (by omega)]
            have hgi := hget (i - 4) (by rw [List.length_append, encodeWordLE_length] at hi; omega)
            have hidx : off + 4 + (i - 4) = off + i := by omega
            simpa [hlen4, hidx] using hgi
    | byteArray _ | word _ _ | align _ _ | nop _ | nops _ =>
      unfold checkRv32Dirs at h; cases h

private theorem checkRv32Image_of_assembleProg {p : Program} {img : ByteArray}
    {entries : List (String × Nat)} (h : assembleProg p = some (img, entries)) :
    checkRv32Image p img entries = true := by
  unfold assembleProg at h
  dsimp only at h
  cases hnd : listNodup ((progLabelOffsets p).map Prod.fst) with
  | false => rw [hnd] at h; cases h
  | true =>
    rw [hnd] at h
    simp only [↓reduceIte] at h
    cases hasm : assembleDirs (progLabelOffsets p) 0 p with
    | none => rw [hasm] at h; cases h
    | some bs =>
      rw [hasm] at h
      cases h
      obtain ⟨hlen, hmod, _, _⟩ := assembleDirs_props hasm
      have hsize : (ByteArray.mk bs.toArray).size = bs.length := by
        simp [ByteArray.size]
      unfold checkRv32Image
      simp only [Bool.and_eq_true, beq_iff_eq, hnd, hsize, hlen, hmod, true_and]
      refine checkRv32Dirs_of_assembleDirs hasm (by omega) ?_
      intro i hi
      simp [ByteArray.getElem_eq_getElem_data]

theorem assembleProg_of_checkRv32Image {p : Program} {img : ByteArray}
    {entries : List (String × Nat)} (h : checkRv32Image p img entries = true) :
    assembleProg p = some (img, entries) := by
  unfold checkRv32Image at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨_, hnd⟩, hent⟩, hdirs⟩
  obtain ⟨_, bs, hasm, hsz, hget⟩ := assembleDirs_of_checkRv32Dirs hdirs
  subst hent
  unfold assembleProg
  dsimp only
  rw [hnd]
  simp only [↓reduceIte]
  rw [hasm]
  dsimp only
  congr 2
  apply ByteArray.ext
  apply Array.ext
  · rw [List.size_toArray]
    exact (Nat.zero_add _).symm.trans hsz
  · intro i hiL hiR
    have hi : i < bs.length := by rwa [List.size_toArray] at hiL
    have hg := hget i hi
    rw [List.getElem_toArray]
    rw [ByteArray.getElem_eq_getElem_data] at hg
    simpa only [Nat.zero_add] using hg

/-- Exact equivalence between the kernel-fast image validator `checkRv32Image` and
`assembleProg`. -/
theorem checkRv32Image_iff_assembleProg (p : Program) (img : ByteArray)
    (entries : List (String × Nat)) :
    checkRv32Image p img entries = true ↔ assembleProg p = some (img, entries) :=
  ⟨assembleProg_of_checkRv32Image, checkRv32Image_of_assembleProg⟩

/-! ## 4. Label-Table Lemmas & Concrete `Host` Construction (`hostOfProg`) -/

private theorem progLabelOffsetsAux_map_fst (off : Nat) (p : Program) :
    (progLabelOffsetsAux off p).map Prod.fst = Kraken.Program.labels p := by
  induction p generalizing off with
  | nil => rfl
  | cons d ds ih =>
    cases d with
    | label _ =>
      dsimp only [progLabelOffsetsAux, Kraken.Program.labels]
      rw [List.map_cons, List.filterMap_cons, ih]; rfl
    | instr _ | byteArray _ | word _ _ | align _ _ | nop _ | nops _ =>
      dsimp only [progLabelOffsetsAux, Kraken.Program.labels]
      rw [List.filterMap_cons, ih]; rfl

private theorem progLabelOffsets_map_fst (p : Program) :
    (progLabelOffsets p).map Prod.fst = Kraken.Program.labels p :=
  progLabelOffsetsAux_map_fst 0 p

private theorem lookupOffset_progLabelOffsetsAux_of_getElem? :
    ∀ {p : Program} {off k : Nat} {l : String},
      (Kraken.Program.labels p).Nodup →
      p[k]? = some (.label l) →
      lookupOffset (progLabelOffsetsAux off p) l = some (off + progByteSize (p.take k))
  | [], _, _, _, _, hk => by simp at hk
  | d :: ds, off, k, l, hnd, hk => by
    cases d with
    | label l' =>
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        cases hk
        dsimp only [progLabelOffsetsAux, lookupOffset, List.take_zero, progByteSize]
        rw [beq_self_eq_true, ite_eq_left rfl, Nat.add_zero]
      | succ k' =>
        simp only [List.getElem?_cons_succ] at hk
        dsimp only [Kraken.Program.labels] at hnd
        simp only [List.filterMap_cons, List.nodup_cons] at hnd
        have hmem : l ∈ Kraken.Program.labels ds :=
          List.mem_filterMap.mpr ⟨.label l, List.mem_of_getElem? hk, rfl⟩
        have hne : l' ≠ l := fun heq => hnd.1 (heq ▸ hmem)
        have hbeq : (l' == l) = false := beq_false_of_ne hne
        dsimp only [progLabelOffsetsAux, lookupOffset, List.take_succ_cons, progByteSize,
          dirByteSize]
        rw [hbeq, ite_eq_right Bool.false_ne_true, Nat.zero_add]
        exact lookupOffset_progLabelOffsetsAux_of_getElem? hnd.2 hk
    | instr ins =>
      cases k with
      | zero => simp at hk
      | succ k' =>
        simp only [List.getElem?_cons_succ] at hk
        dsimp only [Kraken.Program.labels] at hnd
        rw [List.filterMap_cons] at hnd
        have ih := lookupOffset_progLabelOffsetsAux_of_getElem? (off := off + 4) hnd hk
        dsimp only [progLabelOffsetsAux, List.take_succ_cons, progByteSize, dirByteSize]
        rwa [Nat.add_assoc] at ih
    | byteArray bs =>
      cases k with
      | zero => simp at hk
      | succ k' =>
        simp only [List.getElem?_cons_succ] at hk
        dsimp only [Kraken.Program.labels] at hnd
        rw [List.filterMap_cons] at hnd
        have ih := lookupOffset_progLabelOffsetsAux_of_getElem? (off := off + bs.size) hnd hk
        dsimp only [progLabelOffsetsAux, List.take_succ_cons, progByteSize, dirByteSize]
        rwa [Nat.add_assoc] at ih
    | word n e =>
      cases k with
      | zero => simp at hk
      | succ k' =>
        simp only [List.getElem?_cons_succ] at hk
        dsimp only [Kraken.Program.labels] at hnd
        rw [List.filterMap_cons] at hnd
        have ih := lookupOffset_progLabelOffsetsAux_of_getElem? (off := off + n) hnd hk
        dsimp only [progLabelOffsetsAux, List.take_succ_cons, progByteSize, dirByteSize]
        rwa [Nat.add_assoc] at ih
    | align _ _ =>
      cases k with
      | zero => simp at hk
      | succ k' =>
        simp only [List.getElem?_cons_succ] at hk
        dsimp only [Kraken.Program.labels] at hnd
        rw [List.filterMap_cons] at hnd
        have ih := lookupOffset_progLabelOffsetsAux_of_getElem? (off := off + 0) hnd hk
        dsimp only [progLabelOffsetsAux, List.take_succ_cons, progByteSize, dirByteSize]
        rwa [Nat.add_assoc] at ih
    | nop _ =>
      cases k with
      | zero => simp at hk
      | succ k' =>
        simp only [List.getElem?_cons_succ] at hk
        dsimp only [Kraken.Program.labels] at hnd
        rw [List.filterMap_cons] at hnd
        have ih := lookupOffset_progLabelOffsetsAux_of_getElem? (off := off + 4) hnd hk
        dsimp only [progLabelOffsetsAux, List.take_succ_cons, progByteSize, dirByteSize]
        rwa [Nat.add_assoc] at ih
    | nops n =>
      cases k with
      | zero => simp at hk
      | succ k' =>
        simp only [List.getElem?_cons_succ] at hk
        dsimp only [Kraken.Program.labels] at hnd
        rw [List.filterMap_cons] at hnd
        have ih := lookupOffset_progLabelOffsetsAux_of_getElem? (off := off + n) hnd hk
        dsimp only [progLabelOffsetsAux, List.take_succ_cons, progByteSize, dirByteSize]
        rwa [Nat.add_assoc] at ih

theorem lookupOffset_progLabelOffsets_of_getElem? {p : Program} {k : Nat} {l : String}
    (hnd : (Kraken.Program.labels p).Nodup) (hk : p[k]? = some (.label l)) :
    lookupOffset (progLabelOffsets p) l = some (progByteSize (p.take k)) := by
  simpa [progLabelOffsets] using lookupOffset_progLabelOffsetsAux_of_getElem? (off := 0) hnd hk

private theorem exists_getElem?_of_lookupOffset_progLabelOffsetsAux :
    ∀ {p : Program} {off v : Nat} {l : String},
      lookupOffset (progLabelOffsetsAux off p) l = some v →
      ∃ k, p[k]? = some (.label l) ∧ v = off + progByteSize (p.take k)
  | [], _, _, _, h => by cases h
  | d :: ds, off, v, l, h => by
    cases d with
    | label l' =>
      dsimp only [progLabelOffsetsAux, lookupOffset] at h
      by_cases heq : l' = l
      · subst heq
        rw [beq_self_eq_true, ite_eq_left rfl] at h
        injection h with h
        exact ⟨0, rfl, by dsimp only [List.take_zero, progByteSize]; omega⟩
      · rw [beq_false_of_ne heq, ite_eq_right Bool.false_ne_true] at h
        obtain ⟨k', hk', hv⟩ := exists_getElem?_of_lookupOffset_progLabelOffsetsAux h
        exact ⟨k' + 1, hk',
          by dsimp only [List.take_succ_cons, progByteSize, dirByteSize]; omega⟩
    | instr _ | byteArray _ | word _ _ | align _ _ | nop _ | nops _ =>
      dsimp only [progLabelOffsetsAux] at h
      obtain ⟨k', hk', hv⟩ := exists_getElem?_of_lookupOffset_progLabelOffsetsAux h
      exact ⟨k' + 1, hk',
        by dsimp only [List.take_succ_cons, progByteSize, dirByteSize] at hv ⊢; omega⟩

theorem exists_getElem?_of_lookupOffset_progLabelOffsets {p : Program} {v : Nat} {l : String}
    (h : lookupOffset (progLabelOffsets p) l = some v) :
    ∃ k, p[k]? = some (.label l) ∧ v = progByteSize (p.take k) := by
  simpa [progLabelOffsets] using exists_getElem?_of_lookupOffset_progLabelOffsetsAux (off := 0) h

/-- Structural properties extracted from `assembleProg p = some (img, tbl)`. -/
theorem assembleProg_props {p : Program} {img : ByteArray} {tbl : List (String × Nat)}
    (h : assembleProg p = some (img, tbl)) :
    tbl = progLabelOffsets p ∧
    (Kraken.Program.labels p).Nodup ∧
    img.size = progByteSize p ∧
    img.size % 4 = 0 ∧
    (∀ d ∈ p, (∃ ins, d = .instr ins) ∨ (∃ lbl, d = .label lbl)) ∧
    (∀ k ins, p[k]? = some (.instr ins) →
      let off := progByteSize (p.take k)
      ∃ w : BitVec 32,
        encodeInstrAt tbl off ins = some w ∧
        off % 4 = 0 ∧
        off + 4 ≤ img.size ∧
        readU32LE img off = w) := by
  unfold assembleProg at h
  dsimp only at h
  cases hnd : listNodup ((progLabelOffsets p).map Prod.fst) with
  | false => rw [hnd] at h; cases h
  | true =>
    rw [hnd] at h
    simp only [↓reduceIte] at h
    cases hasm : assembleDirs (progLabelOffsets p) 0 p with
    | none => rw [hasm] at h; cases h
    | some bs =>
      rw [hasm] at h
      cases h
      obtain ⟨hlen, hmod, hcode, hinstr⟩ := assembleDirs_props hasm
      have hnodup : (Kraken.Program.labels p).Nodup := by
        rw [← progLabelOffsets_map_fst]
        exact listNodup_nodup hnd
      have hsize : (ByteArray.mk bs.toArray).size = progByteSize p := by
        simp [ByteArray.size, hlen]
      refine ⟨rfl, hnodup, hsize, by omega, hcode, fun k ins hk => ?_⟩
      obtain ⟨w, hw, hrmod, hrle, hb0, hb1, hb2, hb3⟩ := hinstr k ins hk
      refine ⟨w, by simpa using hw, hrmod, by simpa [ByteArray.size] using hrle, ?_⟩
      apply readU32LE_of_bytes (by simpa [ByteArray.size] using hrle)
      · simpa [ByteArray.getElem_eq_getElem_data] using hb0
      · simpa [ByteArray.getElem_eq_getElem_data] using hb1
      · simpa [ByteArray.getElem_eq_getElem_data] using hb2
      · simpa [ByteArray.getElem_eq_getElem_data] using hb3

/-- Return address `ra` lies outside the 32-bit code image `[baseAddr, baseAddr + imgSize)`. -/
@[expose] def RaOutside32 (baseAddr : BitVec 32) (imgSize : Nat) (ra : BitVec 32) : Prop :=
  ra.toNat < baseAddr.toNat ∨ baseAddr.toNat + imgSize ≤ ra.toNat

instance (baseAddr : BitVec 32) (imgSize : Nat) (ra : BitVec 32) :
    Decidable (RaOutside32 baseAddr imgSize ra) :=
  inferInstanceAs (Decidable (_ ∨ _))

private theorem int64_ofBitVec_zeroExtend32_toNat (x : BitVec 32) :
    (Int64.ofBitVec (x.zeroExtend 64)).toUInt64.toNat = x.toNat := by
  change (Int64.ofBitVec (x.zeroExtend 64)).toBitVec.toNat = x.toNat
  rw [Int64.toBitVec_ofBitVec, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))

theorem RaOutside32.not_pcInImage {baseAddr ra : BitVec 32} {imgSize : Nat}
    (hra : RaOutside32 baseAddr imgSize ra) :
    ¬ pcInImage baseAddr imgSize (Int64.ofBitVec (ra.zeroExtend 64)) := by
  unfold pcInImage
  dsimp only
  rw [int64_ofBitVec_zeroExtend32_toNat]
  rcases hra with hlt | hge <;> omega

/-- Uniform 4-byte-instruction `Kraken.Layout` for `p` starting at `baseAddr`. -/
@[expose, instance_reducible]
def layoutOfProg (p : Program) (baseAddr : BitVec 32) : Kraken.Layout p where
  start := Int64.ofBitVec (baseAddr.zeroExtend 64)
  instrSize _ := 4
  instrSize_pos _ := by decide
  alignSize _ := 0

private theorem layoutOfProg_size_eq_dirByteSize (p : Program) (baseAddr : BitVec 32) (i : Nat) :
    (layoutOfProg p baseAddr).size i = match p[i]? with | some d => dirByteSize d | none => 0 := by
  unfold Kraken.Layout.size
  cases hpi : p[i]? with
  | none => rfl
  | some d => cases d <;> rfl

private theorem list_sum_map_dirByteSize (p : Program) :
    (p.map dirByteSize).sum = progByteSize p := by
  induction p with
  | nil => rfl
  | cons d ds ih => rw [List.map_cons, List.sum_cons, ih]; rfl

private theorem layoutOfProg_size_eq (p : Program) (baseAddr : BitVec 32) :
    @Kraken.Program.size Instr ConstExpr p (layoutOfProg p baseAddr) = progByteSize p := by
  unfold Kraken.Program.size
  have hmap : p.mapIdx (fun idx _ => (layoutOfProg p baseAddr).size idx) = p.map dirByteSize := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_mapIdx, List.getElem?_map, layoutOfProg_size_eq_dirByteSize]
    cases p[i]? <;> rfl
  rw [hmap, list_sum_map_dirByteSize]

/-- Well-formed uniform 4-byte-instruction layout for `p` starting at `baseAddr`. -/
@[expose, instance_reducible]
def wfLayoutOfProg (p : Program) (baseAddr : BitVec 32)
    (hsize : baseAddr.toNat + progByteSize p < 2 ^ 32)
    (hnodup : (Kraken.Program.labels p).Nodup) : Kraken.WellFormedLayout p :=
  { layoutOfProg p baseAddr with
    no_overflow := by
      rw [layoutOfProg_size_eq]
      omega
    unique_labels := hnodup }

/-- Concrete `Kraken.RISCV.Host` with uniform 4-byte RV32IM instruction layout starting at
`Int64.ofBitVec (baseAddr.zeroExtend 64)`. -/
@[expose, instance_reducible]
def hostOfProg (p : Program) (baseAddr : BitVec 32)
    (hsize : baseAddr.toNat + progByteSize p < 2 ^ 32)
    (hnodup : (Kraken.Program.labels p).Nodup) : Kraken.RISCV.Host where
  prog := p
  layout := wfLayoutOfProg p baseAddr hsize hnodup

private theorem hostOfProg_sizeBefore {p : Program} {baseAddr : BitVec 32}
    {hsize : baseAddr.toNat + progByteSize p < 2 ^ 32}
    {hnodup : (Kraken.Program.labels p).Nodup} (k : Nat) :
    (@Host.exe (hostOfProg p baseAddr hsize hnodup)).sizeBefore k = progByteSize (p.take k) := by
  unfold Kraken.Executable.sizeBefore Host.exe Kraken.Program.toExecutable Kraken.Layout.apply
  rw [← list_sum_map_dirByteSize]
  congr 1
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map, List.getElem?_take, List.getElem?_mapIdx, List.getElem?_map,
    List.getElem?_take]
  by_cases hi : i < k
  · simp only [hi, ↓reduceIte]
    change Option.map (fun x : Kraken.Sized Directive => x.size)
        (Option.map (fun directive =>
          ({ directive := directive, size := (layoutOfProg p baseAddr).size i } :
            Kraken.Sized Directive)) p[i]?) =
      Option.map dirByteSize p[i]?
    rw [layoutOfProg_size_eq_dirByteSize]
    cases p[i]? <;> rfl
  · simp only [hi, ↓reduceIte, Option.map_none]

theorem hostOfProg_addrOf {p : Program} {baseAddr : BitVec 32}
    {hsize : baseAddr.toNat + progByteSize p < 2 ^ 32}
    {hnodup : (Kraken.Program.labels p).Nodup} (k : Nat) :
    @Host.addrOf (hostOfProg p baseAddr hsize hnodup) k =
      Int64.ofBitVec (baseAddr.zeroExtend 64) + Int64.ofNat (progByteSize (p.take k)) := by
  unfold Host.addrOf Kraken.Executable.addrOf
  rw [hostOfProg_sizeBefore]
  rfl

theorem hostOfProg_label!_eq {p : Program} {baseAddr : BitVec 32}
    {hsize : baseAddr.toNat + progByteSize p < 2 ^ 32}
    {hnodup : (Kraken.Program.labels p).Nodup} {l : String}
    (hl : l ∈ Kraken.Program.labels p) :
    @Kraken.label! (Kraken.Executable.labels (@Host.exe (hostOfProg p baseAddr hsize hnodup))) l =
      Int64.ofBitVec (baseAddr.zeroExtend 64) +
        @Kraken.label! (labelsOfTable (progLabelOffsets p)) l := by
  letI : Kraken.RISCV.Host := hostOfProg p baseAddr hsize hnodup
  rw [Kraken.Program.labels, List.mem_filterMap] at hl
  obtain ⟨d, hdMem, hdLbl⟩ := hl
  cases d with
  | label l' =>
    simp only [Option.some.injEq] at hdLbl
    cases hdLbl
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hdMem
    have hpk : Host.prog[k]? = some (.label l) := by
      change p[k]? = some (.label l)
      rw [List.getElem?_eq_getElem hk, hget]
    have hhost := Host.label!_eq_addrOf hpk
    have hlook := lookupOffset_progLabelOffsets_of_getElem? hnodup hpk
    have hL0 : @Kraken.label! (labelsOfTable (progLabelOffsets p)) l =
        Int64.ofNat (progByteSize (p.take k)) := by
      apply Kraken.Labels.label!_of_label?
      change (lookupOffset (progLabelOffsets p) l).map Int64.ofNat = _
      rw [hlook]
      rfl
    rw [hhost, hL0, hostOfProg_addrOf]
  | instr _ | byteArray _ | word _ _ | align _ _ | nop _ | nops _ => cases hdLbl

/-! ## 5. Resolution Equivalence & `Operation.interp` Monotonicity -/

private theorem int64_eq_of_toBitVec {a b : Int64} (h : a.toBitVec = b.toBitVec) : a = b :=
  Int64.toBitVec_inj.mp h

private theorem int64_ofInt_add (a b : Int) :
    Int64.ofInt (a + b) = Int64.ofInt a + Int64.ofInt b := by
  apply int64_eq_of_toBitVec
  simp [Int64.toBitVec_ofInt, Int64.toBitVec_add]

private theorem int64_ofInt_sub (a b : Int) :
    Int64.ofInt (a - b) = Int64.ofInt a - Int64.ofInt b := by
  apply int64_eq_of_toBitVec
  simp only [Int64.toBitVec_ofInt, Int64.toBitVec_sub, Int.sub_eq_add_neg,
    BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

private theorem int64_add_mul (a b c : Int64) : (a + b) * c = a * c + b * c := by
  apply int64_eq_of_toBitVec
  simp [Int64.toBitVec_add, Int64.toBitVec_mul, BitVec.add_mul]

private theorem int64_sub_mul (a b c : Int64) : (a - b) * c = a * c - b * c := by
  apply int64_eq_of_toBitVec
  simp only [Int64.toBitVec_sub, Int64.toBitVec_mul, BitVec.sub_eq_add_neg,
    BitVec.add_mul, BitVec.neg_mul]

private theorem int64_zero_mul (a : Int64) : Int64.ofInt 0 * a = 0 := by
  apply int64_eq_of_toBitVec
  simp

private theorem int64_one_mul (a : Int64) : Int64.ofInt 1 * a = a := by
  apply int64_eq_of_toBitVec
  simp

private theorem int64_add_comm_assoc_pair (a b c d : Int64) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  apply int64_eq_of_toBitVec
  simp only [Int64.toBitVec_add]
  ac_rfl

private theorem int64_sub_pair (a b c d : Int64) :
    (a + b) - (c + d) = (a - c) + (b - d) := by
  apply int64_eq_of_toBitVec
  simp only [Int64.toBitVec_add, Int64.toBitVec_sub, BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_rfl

private theorem int64_add_sub_cancel_shift (base x y : Int64) :
    (base + x) + (y - x) = base + y := by
  apply int64_eq_of_toBitVec
  simp only [Int64.toBitVec_add, Int64.toBitVec_sub, BitVec.sub_eq_add_neg]
  have hrearr : (base.toBitVec + x.toBitVec) + (y.toBitVec + -x.toBitVec) =
      (base.toBitVec + y.toBitVec) + (x.toBitVec + -x.toBitVec) := by ac_rfl
  rw [hrearr, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero]

private theorem constExpr_interp_shift {Lhost L0 : Kraken.Labels} {base64 : Int64}
    {span0 spanBase : Std.Rco Int64}
    (hlo : spanBase.lower = base64 + span0.lower)
    (hhi : spanBase.upper = base64 + span0.upper) :
    ∀ (e : ConstExpr) (w : Int),
      constExprRelocWeight e = some w →
      (∀ l ∈ e.usedLabels, @Kraken.label! Lhost l = base64 + @Kraken.label! L0 l) →
      @ConstExpr.interp! Lhost e spanBase =
        @ConstExpr.interp! L0 e span0 + Int64.ofInt w * base64
  | .int64 i, w, hw, _ => by
    dsimp only [constExprRelocWeight] at hw
    injection hw with hw; subst hw
    simp [ConstExpr.interp!]
  | .label l, w, hw, hlbls => by
    dsimp only [constExprRelocWeight] at hw
    injection hw with hw; subst hw
    have hl := hlbls l List.mem_cons_self
    simp only [ConstExpr.interp!, hl, int64_one_mul]
    apply int64_eq_of_toBitVec
    simp [Int64.toBitVec_add, BitVec.add_comm]
  | .before_current_instruction, w, hw, _ => by
    dsimp only [constExprRelocWeight] at hw
    injection hw with hw; subst hw
    simp only [ConstExpr.interp!, hlo, int64_one_mul]
    apply int64_eq_of_toBitVec
    simp [Int64.toBitVec_add, BitVec.add_comm]
  | .after_current_instruction, w, hw, _ => by
    dsimp only [constExprRelocWeight] at hw
    injection hw with hw; subst hw
    simp only [ConstExpr.interp!, hhi, int64_one_mul]
    apply int64_eq_of_toBitVec
    simp [Int64.toBitVec_add, BitVec.add_comm]
  | .add a b, w, hw, hlbls => by
    unfold constExprRelocWeight at hw
    cases ha : constExprRelocWeight a with
    | none => rw [ha] at hw; cases hw
    | some wa =>
      rw [ha] at hw
      cases hb : constExprRelocWeight b with
      | none => rw [hb] at hw; cases hw
      | some wb =>
        rw [hb] at hw
        cases hw
        simp only [ConstExpr.usedLabels, List.mem_append] at hlbls
        have iha := constExpr_interp_shift hlo hhi a wa ha (fun l hl => hlbls l (.inl hl))
        have ihb := constExpr_interp_shift hlo hhi b wb hb (fun l hl => hlbls l (.inr hl))
        simp only [ConstExpr.interp!, iha, ihb, int64_ofInt_add, int64_add_mul]
        exact int64_add_comm_assoc_pair _ _ _ _
  | .sub a b, w, hw, hlbls => by
    unfold constExprRelocWeight at hw
    cases ha : constExprRelocWeight a with
    | none => rw [ha] at hw; cases hw
    | some wa =>
      rw [ha] at hw
      cases hb : constExprRelocWeight b with
      | none => rw [hb] at hw; cases hw
      | some wb =>
        rw [hb] at hw
        cases hw
        simp only [ConstExpr.usedLabels, List.mem_append] at hlbls
        have iha := constExpr_interp_shift hlo hhi a wa ha (fun l hl => hlbls l (.inl hl))
        have ihb := constExpr_interp_shift hlo hhi b wb hb (fun l hl => hlbls l (.inr hl))
        simp only [ConstExpr.interp!, iha, ihb, int64_ofInt_sub, int64_sub_mul]
        exact int64_sub_pair _ _ _ _
  | .hi20 e, w, hw, hlbls => by
    unfold constExprRelocWeight at hw
    cases he : constExprRelocWeight e with
    | none => rw [he] at hw; cases hw
    | some we =>
      rw [he] at hw
      cases we with
      | ofNat n =>
        cases n with
        | zero =>
          cases hw
          have ihe := constExpr_interp_shift hlo hhi e 0 he hlbls
          simp only [int64_zero_mul, Int64.add_zero] at ihe
          simp [ConstExpr.interp!, ihe]
        | succ _ => cases hw
      | negSucc _ => cases hw
  | .lo12 e, w, hw, hlbls => by
    unfold constExprRelocWeight at hw
    cases he : constExprRelocWeight e with
    | none => rw [he] at hw; cases hw
    | some we =>
      rw [he] at hw
      cases we with
      | ofNat n =>
        cases n with
        | zero =>
          cases hw
          have ihe := constExpr_interp_shift hlo hhi e 0 he hlbls
          simp only [int64_zero_mul, Int64.add_zero] at ihe
          simp [ConstExpr.interp!, ihe]
        | succ _ => cases hw
      | negSucc _ => cases hw

private theorem constExpr_interp_eq_of_weight0 {Lhost L0 : Kraken.Labels} {base64 : Int64}
    {span0 spanBase : Std.Rco Int64}
    (hlo : spanBase.lower = base64 + span0.lower)
    (hhi : spanBase.upper = base64 + span0.upper)
    {e : ConstExpr} (hw : (constExprRelocWeight e == some 0) = true)
    (hlbls : ∀ l ∈ e.usedLabels, @Kraken.label! Lhost l = base64 + @Kraken.label! L0 l) :
    @ConstExpr.interp! Lhost e spanBase = @ConstExpr.interp! L0 e span0 := by
  have h := constExpr_interp_shift hlo hhi e 0 (beq_iff_eq.mp hw) hlbls
  simpa [int64_zero_mul] using h

private theorem evalBranchTarget_eq_of_isPcRel {Lhost L0 Lempty : Kraken.Labels} {base64 : Int64}
    {span0 spanBase : Std.Rco Int64}
    (hlo : spanBase.lower = base64 + span0.lower)
    (hhi : spanBase.upper = base64 + span0.upper)
    {target : ConstExpr} (hpic : isPcRelTarget target = true)
    (hlbls : ∀ l ∈ target.usedLabels, @Kraken.label! Lhost l = base64 + @Kraken.label! L0 l) :
    @ConstExpr.evalBranchTarget Lhost target spanBase =
      @ConstExpr.evalBranchTarget Lempty (.int64 (@resolveBranchOffset L0 span0 target))
        spanBase := by
  unfold resolveBranchOffset
  dsimp only [ConstExpr.evalBranchTarget]
  rw [hlo, int64_add_sub_cancel_shift]
  cases target with
  | int64 imm =>
    dsimp only [ConstExpr.evalBranchTarget]
    apply int64_eq_of_toBitVec
    simp [Int64.toBitVec_add, BitVec.add_assoc]
  | label l =>
    have hw : constExprRelocWeight (.label l) = some 1 := rfl
    have h := constExpr_interp_shift hlo hhi (.label l) 1 hw hlbls
    dsimp only [ConstExpr.evalBranchTarget]
    rw [h, int64_one_mul]
    apply int64_eq_of_toBitVec
    simp [Int64.toBitVec_add, BitVec.add_comm]
  | before_current_instruction =>
    dsimp only [ConstExpr.evalBranchTarget, ConstExpr.interp!]
    exact hlo
  | after_current_instruction =>
    dsimp only [ConstExpr.evalBranchTarget, ConstExpr.interp!]
    exact hhi
  | add a b =>
    have hw : constExprRelocWeight (.add a b) = some 1 := beq_iff_eq.mp hpic
    have h := constExpr_interp_shift hlo hhi (.add a b) 1 hw hlbls
    dsimp only [ConstExpr.evalBranchTarget]
    rw [h, int64_one_mul]
    apply int64_eq_of_toBitVec
    simp [Int64.toBitVec_add, BitVec.add_comm]
  | sub a b =>
    have hw : constExprRelocWeight (.sub a b) = some 1 := beq_iff_eq.mp hpic
    have h := constExpr_interp_shift hlo hhi (.sub a b) 1 hw hlbls
    dsimp only [ConstExpr.evalBranchTarget]
    rw [h, int64_one_mul]
    apply int64_eq_of_toBitVec
    simp [Int64.toBitVec_add, BitVec.add_comm]
  | hi20 e =>
    have hw : constExprRelocWeight (.hi20 e) = some 1 := beq_iff_eq.mp hpic
    have h := constExpr_interp_shift hlo hhi (.hi20 e) 1 hw hlbls
    dsimp only [ConstExpr.evalBranchTarget]
    rw [h, int64_one_mul]
    apply int64_eq_of_toBitVec
    simp [Int64.toBitVec_add, BitVec.add_comm]
  | lo12 e =>
    have hw : constExprRelocWeight (.lo12 e) = some 1 := beq_iff_eq.mp hpic
    have h := constExpr_interp_shift hlo hhi (.lo12 e) 1 hw hlbls
    dsimp only [ConstExpr.evalBranchTarget]
    rw [h, int64_one_mul]
    apply int64_eq_of_toBitVec
    simp [Int64.toBitVec_add, BitVec.add_comm]

private theorem operation_interp_resolve_eq
    {Lhost L0 Lempty : Kraken.Labels} {base64 : Int64}
    {span0 spanBase : Std.Rco Int64}
    (hlo : spanBase.lower = base64 + span0.lower)
    (hhi : spanBase.upper = base64 + span0.upper)
    (op : Operation)
    (hpic : isPicOp op = true)
    (hlbls : ∀ l ∈ op.usedLabels, @Kraken.label! Lhost l = base64 + @Kraken.label! L0 l)
    (s : MachineData 32)
    (next : MachineData 32 → Effects 32)
    (jmp : Int64 → MachineData 32 → Effects 32) :
    @Operation.interp Lhost .rv32im op spanBase s next jmp =
      @Operation.interp Lempty .rv32im (@resolveOp L0 span0 op) spanBase s next jmp := by
  cases op with
  | LUI rd imm =>
    have heq := constExpr_interp_eq_of_weight0 hlo hhi hpic hlbls
    dsimp only [Operation.interp, resolveOp, resolveConst, ConstExpr.interp!]
    rw [heq]
  | AUIPC rd imm =>
    have heq := constExpr_interp_eq_of_weight0 hlo hhi hpic hlbls
    dsimp only [Operation.interp, resolveOp, resolveConst, ConstExpr.interp!]
    rw [heq]
  | JAL rd target | BEQ _ _ target | BNE _ _ target | BLT _ _ target
  | BGE _ _ target | BLTU _ _ target | BGEU _ _ target =>
    have heq := evalBranchTarget_eq_of_isPcRel (Lempty := Lempty) hlo hhi hpic hlbls
    dsimp only [Operation.interp, resolveOp]
    rw [heq]
  | JALR _ _ offset
  | ADDI _ _ offset | SLTI _ _ offset | SLTIU _ _ offset | XORI _ _ offset
  | ORI _ _ offset | ANDI _ _ offset =>
    have heq := constExpr_interp_eq_of_weight0 hlo hhi hpic hlbls
    dsimp only [Operation.interp, resolveOp, resolveConst, ConstExpr.interp!]
    rw [heq]
    try rfl
  | LB _ src | LH _ src | LW _ src | LBU _ src | LHU _ src
  | SB _ src | SH _ src | SW _ src =>
    have heq := constExpr_interp_eq_of_weight0 hlo hhi hpic hlbls
    dsimp only [Operation.interp, resolveOp, resolveMemExpr, resolveConst, MemExpr.eval,
      ConstExpr.interp!]
    rw [heq]
  | LD _ _ | LWU _ _ | SD _ _ | ADDIW _ _ _
  | SLLI _ _ _ | SRLI _ _ _ | SRAI _ _ _
  | SLLIW _ _ _ | SRLIW _ _ _ | SRAIW _ _ _
  | ADD _ _ _ | SUB _ _ _ | SLL _ _ _ | SLT _ _ _ | SLTU _ _ _
  | XOR _ _ _ | SRL _ _ _ | SRA _ _ _ | OR _ _ _ | AND _ _ _
  | ADDW _ _ _ | SUBW _ _ _ | SLLW _ _ _ | SRLW _ _ _ | SRAW _ _ _
  | MUL _ _ _ | MULH _ _ _ | MULHSU _ _ _ | MULHU _ _ _
  | DIV _ _ _ | DIVU _ _ _ | REM _ _ _ | REMU _ _ _
  | MULW _ _ _ | DIVW _ _ _ | DIVUW _ _ _ | REMW _ _ _ | REMUW _ _ _
  | ANDN _ _ _ | ORN _ _ _ | XNOR _ _ _
  | CLZ _ _ | CTZ _ _ | CPOP _ _
  | MAX _ _ _ | MAXU _ _ _ | MIN _ _ _ | MINU _ _ _
  | SEXT_B _ _ | SEXT_H _ _ | ZEXT_H _ _
  | ROL _ _ _ | ROR _ _ _ | RORI _ _ _ | ORC_B _ _ | REV8 _ _
  | SH1ADD _ _ _ | SH2ADD _ _ _ | SH3ADD _ _ _
  | BCLR _ _ _ | BEXT _ _ _ | BINV _ _ _ | BSET _ _ _
  | BCLRI _ _ _ | BEXTI _ _ _ | BINVI _ _ _ | BSETI _ _ _
  | BREV8 _ _ | ZIP _ _ | UNZIP _ _ | PACK _ _ _ | PACKH _ _ _
  | CLMUL _ _ _ | CLMULH _ _ _
  | CZERO_EQZ _ _ _ | CZERO_NEZ _ _ _
  | FENCE _ _ | FENCE_I | ECALL | EBREAK
  | LR_W _ _ | SC_W _ _ _ | AMO_W _ _ _ _
  | CSRRW _ _ _ | CSRRS _ _ _ | CSRRC _ _ _
  | CSRRWI _ _ _ | CSRRSI _ _ _ | CSRRCI _ _ _
  | MRET | WFI | CFLUSH_D_L1 =>
    rfl

private theorem ite_all_mono {w : Nat} {c : Prop} [Decidable c]
    {a₁ a₂ b₁ b₂ : Effects w} {post : MachineState w → Prop}
    (h : (if c then a₁ else b₁).All post)
    (ha : c → a₁.All post → a₂.All post) (hb : ¬ c → b₁.All post → b₂.All post) :
    (if c then a₂ else b₂).All post := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h ⊢; exact ha hc h
  · simp only [hc, ↓reduceIte] at h ⊢; exact hb hc h

theorem operation_interp_all_mono [Kraken.Labels] (op : Operation)
    (p : Std.Rco Int64) (s : MachineData 32)
    {next : MachineData 32 → Effects 32}
    {jmp₁ jmp₂ : Int64 → MachineData 32 → Effects 32}
    {post : MachineState 32 → Prop}
    (hjmp : ∀ a s', (jmp₁ a s').All post → (jmp₂ a s').All post)
    (h : (op.interp .rv32im p s next jmp₁).All post) :
    (op.interp .rv32im p s next jmp₂).All post := by
  cases op with
  | JAL _ _ =>
    exact hjmp _ _ h
  | JALR _ _ _ =>
    dsimp only [Operation.interp] at h ⊢
    exact ite_all_mono h (fun _ => id) (fun _ => hjmp _ _)
  | BEQ _ _ _ | BNE _ _ _ | BLT _ _ _ | BGE _ _ _ | BLTU _ _ _ | BGEU _ _ _ =>
    dsimp only [Operation.interp] at h ⊢
    exact ite_all_mono h (fun _ => hjmp _ _) (fun _ => id)
  | LUI _ _ | AUIPC _ _
  | LB _ _ | LH _ _ | LW _ _ | LD _ _ | LBU _ _ | LHU _ _ | LWU _ _
  | SB _ _ | SH _ _ | SW _ _ | SD _ _
  | ADDI _ _ _ | SLTI _ _ _ | SLTIU _ _ _ | XORI _ _ _ | ORI _ _ _ | ANDI _ _ _
  | SLLI _ _ _ | SRLI _ _ _ | SRAI _ _ _
  | ADDIW _ _ _ | SLLIW _ _ _ | SRLIW _ _ _ | SRAIW _ _ _
  | ADD _ _ _ | SUB _ _ _ | SLL _ _ _ | SLT _ _ _ | SLTU _ _ _
  | XOR _ _ _ | SRL _ _ _ | SRA _ _ _ | OR _ _ _ | AND _ _ _
  | ADDW _ _ _ | SUBW _ _ _ | SLLW _ _ _ | SRLW _ _ _ | SRAW _ _ _
  | MUL _ _ _ | MULH _ _ _ | MULHSU _ _ _ | MULHU _ _ _
  | DIV _ _ _ | DIVU _ _ _ | REM _ _ _ | REMU _ _ _
  | MULW _ _ _ | DIVW _ _ _ | DIVUW _ _ _ | REMW _ _ _ | REMUW _ _ _
  | ANDN _ _ _ | ORN _ _ _ | XNOR _ _ _
  | CLZ _ _ | CTZ _ _ | CPOP _ _
  | MAX _ _ _ | MAXU _ _ _ | MIN _ _ _ | MINU _ _ _
  | SEXT_B _ _ | SEXT_H _ _ | ZEXT_H _ _
  | ROL _ _ _ | ROR _ _ _ | RORI _ _ _ | ORC_B _ _ | REV8 _ _
  | SH1ADD _ _ _ | SH2ADD _ _ _ | SH3ADD _ _ _
  | BCLR _ _ _ | BEXT _ _ _ | BINV _ _ _ | BSET _ _ _
  | BCLRI _ _ _ | BEXTI _ _ _ | BINVI _ _ _ | BSETI _ _ _
  | BREV8 _ _ | ZIP _ _ | UNZIP _ _ | PACK _ _ _ | PACKH _ _ _
  | CLMUL _ _ _ | CLMULH _ _ _
  | CZERO_EQZ _ _ _ | CZERO_NEZ _ _ _
  | FENCE _ _ | FENCE_I | ECALL | EBREAK
  | LR_W _ _ | SC_W _ _ _ | AMO_W _ _ _ _
  | CSRRW _ _ _ | CSRRS _ _ _ | CSRRC _ _ _
  | CSRRWI _ _ _ | CSRRSI _ _ _ | CSRRCI _ _ _
  | MRET | WFI | CFLUSH_D_L1 =>
    exact h

/-! ## 6. Host-to-ByteSem Soundness Bridge (`step1_implies_byteStep1`) -/

private theorem step_done_implies_pc_eq_ra {cfg : Config} {e : Executable} {ra64 : Int64}
    {P : MachineState cfg.bits → Prop} {st : MachineState cfg.bits}
    (hev : Eventually (step1 cfg e) (fun s => s.pc = ra64 ∧ P s) st)
    (hstutter : Executable.step cfg e st .done = .done st) :
    st.pc = ra64 := by
  induction hev with
  | done s hp => exact hp.1
  | step s mid_p hstep _ ih =>
    unfold step1 at hstep
    rw [hstutter] at hstep
    exact ih s hstep hstutter

theorem executable_step_stutter_of_no_instr_at {p : Program} {baseAddr : BitVec 32}
    {hsize : baseAddr.toNat + progByteSize p < 2 ^ 32}
    {hnodup : (Kraken.Program.labels p).Nodup}
    (hcode : ∀ d ∈ p, (∃ ins, d = .instr ins) ∨ (∃ lbl, d = .label lbl))
    {st : MachineState 32}
    (hno : ∀ k ins, p[k]? = some (.instr ins) →
      st.pc ≠ @Host.addrOf (hostOfProg p baseAddr hsize hnodup) k) :
    Executable.step .rv32im (@Host.exe (hostOfProg p baseAddr hsize hnodup)) st .done =
      .done st := by
  letI h : Kraken.RISCV.Host := hostOfProg p baseAddr hsize hnodup
  letI : Kraken.Layout p := h.layout.toLayout
  have hall0 : Kraken.ZeroSizePrefix ((@Host.exe h).directivesAtAddress st.pc) [] := by
    refine ⟨(@Host.exe h).directivesAtAddress st.pc, by simp, fun c hc => ?_⟩
    obtain ⟨i, rfl, hiAddr⟩ := Kraken.Program.mem_directivesAtAddress p hc
    rcases hcode p[i] (List.getElem_mem i.isLt) with ⟨ins, hins⟩ | ⟨lbl, hlbl⟩
    · exfalso
      have hins' : p[i.val] = .instr ins := hins
      exact hno i.val ins (by rw [List.getElem?_eq_getElem i.isLt, hins']) hiAddr.symm
    · change (layoutOfProg p baseAddr).size i.val = 0
      have hlbl' : p[i.val] = .label lbl := hlbl
      rw [layoutOfProg_size_eq_dirByteSize, List.getElem?_eq_getElem i.isLt, hlbl']
      rfl
  unfold Executable.step
  dsimp only
  letI := (@Host.exe h).labels
  change Directives.interp .rv32im ((p.toExecutable).directivesAtAddress st.pc) st.data st.pc _ = _
  rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := p) (l := h.layout.toLayout)
    .rv32im hall0]
  rfl

private theorem validPc_of_eventually {p : Program} {baseAddr : BitVec 32}
    {hsize : baseAddr.toNat + progByteSize p < 2 ^ 32}
    {hnodup : (Kraken.Program.labels p).Nodup}
    (hcode : ∀ d ∈ p, (∃ ins, d = .instr ins) ∨ (∃ lbl, d = .label lbl))
    {ra64 : Int64} {P : MachineState 32 → Prop} {st : MachineState 32}
    (hev : Eventually (step1 .rv32im (@Host.exe (hostOfProg p baseAddr hsize hnodup)))
      (fun s => s.pc = ra64 ∧ P s) st) :
    st.pc = ra64 ∨
      ∃ k ins, p[k]? = some (.instr ins) ∧
        st.pc = @Host.addrOf (hostOfProg p baseAddr hsize hnodup) k := by
  by_cases hpc : ∃ k ins, p[k]? = some (.instr ins) ∧
      st.pc = @Host.addrOf (hostOfProg p baseAddr hsize hnodup) k
  · exact Or.inr hpc
  · left
    have hno : ∀ k ins, p[k]? = some (.instr ins) →
        st.pc ≠ @Host.addrOf (hostOfProg p baseAddr hsize hnodup) k :=
      fun k ins hk heq => hpc ⟨k, ins, hk, heq⟩
    exact step_done_implies_pc_eq_ra hev
      (executable_step_stutter_of_no_instr_at hcode hno)

theorem base_add_off_toUInt64_toNat (baseAddr : BitVec 32) {off : Nat}
    (hlt : baseAddr.toNat + off < 2 ^ 32) :
    (Int64.ofBitVec (baseAddr.zeroExtend 64) + Int64.ofNat off).toUInt64.toNat =
      baseAddr.toNat + off := by
  change (Int64.ofBitVec (baseAddr.zeroExtend 64) + Int64.ofNat off).toBitVec.toNat = _
  rw [Int64.toBitVec_add, Int64.toBitVec_ofBitVec, Int64.toBitVec_ofNat',
    BitVec.toNat_add, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hbase : baseAddr.toNat < 2 ^ 32 := baseAddr.isLt
  rw [Nat.mod_eq_of_lt (by omega : baseAddr.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : baseAddr.toNat + off < 2 ^ 64)]

theorem nextPc_eq_addr_add4 (baseAddr : BitVec 32) {off : Nat}
    (hlt : baseAddr.toNat + (off + 4) < 2 ^ 32) :
    let pc := Int64.ofBitVec (baseAddr.zeroExtend 64) + Int64.ofNat off
    Int64.ofBitVec (((pc.toBitVec.setWidth 32) + BitVec.ofNat 32 4).zeroExtend 64) =
      Int64.ofBitVec (baseAddr.zeroExtend 64) + Int64.ofNat (off + 4) := by
  intro pc
  apply int64_eq_of_toBitVec
  apply BitVec.eq_of_toNat_eq
  have hpcNat : pc.toBitVec.toNat = baseAddr.toNat + off :=
    base_add_off_toUInt64_toNat baseAddr (by omega)
  have hrhsNat : (Int64.ofBitVec (baseAddr.zeroExtend 64) + Int64.ofNat (off + 4)).toBitVec.toNat =
      baseAddr.toNat + (off + 4) :=
    base_add_off_toUInt64_toNat baseAddr hlt
  rw [Int64.toBitVec_ofBitVec, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hpcNat, hrhsNat]
  rw [Nat.mod_eq_of_lt (by omega : baseAddr.toNat + off < 2 ^ 32),
    Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : baseAddr.toNat + off + 4 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : baseAddr.toNat + off + 4 < 2 ^ 64)]
  omega

theorem base_add_off_eq_ofBitVec32 (baseAddr : BitVec 32) {off : Nat}
    (hlt : baseAddr.toNat + off < 2 ^ 32) :
    Int64.ofBitVec (baseAddr.zeroExtend 64) + Int64.ofNat off =
      Int64.ofBitVec ((baseAddr + BitVec.ofNat 32 off).zeroExtend 64) := by
  apply int64_eq_of_toBitVec
  apply BitVec.eq_of_toNat_eq
  have hlhs : (Int64.ofBitVec (baseAddr.zeroExtend 64) + Int64.ofNat off).toBitVec.toNat =
      baseAddr.toNat + off :=
    base_add_off_toUInt64_toNat baseAddr hlt
  have hrhs : (Int64.ofBitVec ((baseAddr + BitVec.ofNat 32 off).zeroExtend 64)).toBitVec.toNat =
      (baseAddr + BitVec.ofNat 32 off).toNat :=
    int64_ofBitVec_zeroExtend32_toNat (baseAddr + BitVec.ofNat 32 off)
  rw [hlhs, hrhs, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 32),
    Nat.mod_eq_of_lt hlt]

theorem progByteSize_take_le (p : Program) (k : Nat) :
    progByteSize (p.take k) ≤ progByteSize p := by
  induction p generalizing k with
  | nil => rw [List.take_nil]; exact Nat.le_refl _
  | cons d ds ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k' =>
      dsimp only [List.take_succ_cons, progByteSize]
      exact Nat.add_le_add_left (ih k') _

/-- **Directive-Step to Byte-Step Coupling (`step1_implies_byteStep1`, `<= std3`):**
For any RV32IM program `p` assembled into `(img, tbl)` mapped at a 4-byte-aligned non-wrapping
`baseAddr : BitVec 32`, with 4-byte-aligned return address `ra` outside
`[baseAddr, baseAddr + img.size)` and all used labels defined in `p`: every terminating
`Eventually (step1 .rv32im (@Host.exe (hostOfProg ...)))` derivation lifts unconditionally to
`Eventually (byteStep1 .rv32im img baseAddr)`. -/
theorem step1_implies_byteStep1
    {p : Program} {img : ByteArray} {tbl : List (String × Nat)}
    {baseAddr ra : BitVec 32} {P : MachineState 32 → Prop}
    {st₀ : MachineState 32}
    (hasm : assembleProg p = some (img, tbl))
    (halign : baseAddr.toNat % 4 = 0)
    (hfit : baseAddr.toNat + img.size < 2 ^ 32)
    (hraAlign : ra.toNat % 4 = 0)
    (hraOut : RaOutside32 baseAddr img.size ra)
    (hbound : p.usedLabels ⊆ Kraken.Program.labels p)
    {hsize : baseAddr.toNat + progByteSize p < 2 ^ 32}
    {hnodup : (Kraken.Program.labels p).Nodup}
    (hev : Eventually (step1 .rv32im (@Host.exe (hostOfProg p baseAddr hsize hnodup)))
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st) st₀) :
    Eventually (byteStep1 .rv32im img baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st) st₀ := by
  obtain ⟨htbl, _, hszEq, _, hcode, hinstr⟩ := assembleProg_props hasm
  subst htbl
  let h : Kraken.RISCV.Host := hostOfProg p baseAddr hsize hnodup
  let ra64 : Int64 := Int64.ofBitVec (ra.zeroExtend 64)
  let base64 : Int64 := Int64.ofBitVec (baseAddr.zeroExtend 64)
  have hvalidBounds : ∀ tgt : Int64,
      (tgt = ra64 ∨ ∃ j ins', p[j]? = some (.instr ins') ∧ tgt = @Host.addrOf h j) →
      tgt.toUInt64.toNat < 2 ^ 32 ∧ tgt.toUInt64.toNat % 4 = 0 := by
    intro tgt hv
    rcases hv with rfl | ⟨j, ins', hpj, rfl⟩
    · rw [int64_ofBitVec_zeroExtend32_toNat]
      exact ⟨ra.isLt, hraAlign⟩
    · obtain ⟨_, _, hjmod, hjle, _⟩ := hinstr j ins' hpj
      rw [hostOfProg_addrOf, base_add_off_toUInt64_toNat baseAddr (by omega)]
      exact ⟨by omega, by omega⟩
  induction hev with
  | done s hp => exact .done s hp
  | step s mid_p hstep hcont ih =>
    have hvalidS := validPc_of_eventually hcode (.step s mid_p hstep hcont)
    rcases hvalidS with hpcRa | ⟨k, ins, hpk, hpcK⟩
    · have hno : ∀ j ins', p[j]? = some (.instr ins') → s.pc ≠ @Host.addrOf h j := by
        intro j ins' hpj heq
        obtain ⟨_, _, _, hjle, _⟩ := hinstr j ins' hpj
        have hnat : s.pc.toUInt64.toNat = baseAddr.toNat + progByteSize (p.take j) := by
          rw [heq, hostOfProg_addrOf, base_add_off_toUInt64_toNat baseAddr (by omega)]
        have hraNat : s.pc.toUInt64.toNat = ra.toNat := by
          rw [hpcRa, int64_ofBitVec_zeroExtend32_toNat]
        rcases hraOut with hlt | hge <;> omega
      have hstut := executable_step_stutter_of_no_instr_at hcode hno
      unfold step1 at hstep
      rw [hstut] at hstep
      exact ih s hstep
    · refine .step s mid_p ?_ ih
      let off := progByteSize (p.take k)
      obtain ⟨w, hencAt, hoffMod, hoffLe, hreadW⟩ := hinstr k ins hpk
      unfold encodeInstrAt at hencAt
      cases hpic : isPicOp ins.op with
      | false => rw [hpic] at hencAt; cases hencAt
      | true =>
        rw [hpic] at hencAt
        simp only [↓reduceIte] at hencAt
        let span0 : Std.Rco Int64 := ⟨Int64.ofNat off, Int64.ofNat (off + 4)⟩
        let ins' : Instr := @resolveInstr (labelsOfTable (progLabelOffsets p)) span0 ins
        have hdecW : decode32 .RV32 w = some ins' := decode32_encode32 .RV32 ins' w hencAt
        have hlow2 : (readU16LE img off).extractLsb' 0 2 = 3#2 := by
          rw [readU16LE_low2_eq_readU32LE_low2, hreadW]
          exact decode32_low2_eq_three hdecW
        have hpcBase : s.pc = base64 + Int64.ofNat off := by
          rw [hpcK, hostOfProg_addrOf]
        have hpcNat : s.pc.toUInt64.toNat = baseAddr.toNat + off := by
          rw [hpcBase]
          exact base_add_off_toUInt64_toNat baseAddr (by omega)
        have hinImg : pcInImage baseAddr img.size s.pc := by
          unfold pcInImage
          dsimp only
          rw [hpcNat]
          exact ⟨Nat.le_of_lt hfit, by omega, by omega⟩
        have hpcAlign : s.pc.toUInt64.toNat % Config.rv32im.ialign = 0 := by
          simp only [Config.ialign, Bool.false_eq_true, ↓reduceIte]
          rw [hpcNat]
          omega
        have hoffSub : s.pc.toUInt64.toNat - baseAddr.toNat = off := by omega
        have hsz4 : h.layout.size k = 4 := by
          change (layoutOfProg p baseAddr).size k = 4
          rw [layoutOfProg_size_eq_dirByteSize, hpk]
          rfl
        have haddrK : @Host.addrOf h k = base64 + Int64.ofNat off := hostOfProg_addrOf k
        have haddrSucc : @Host.addrOf h (k + 1) = base64 + Int64.ofNat (off + 4) := by
          rw [@Host.addrOf_succ h k (.instr ins) hpk, hsz4, hostOfProg_addrOf]
          apply int64_eq_of_toBitVec
          simp only [Int64.toBitVec_add, Int64.toBitVec_ofNat', BitVec.add_assoc]
          congr 1
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        have hnextPc :
            Int64.ofBitVec (((s.pc.toBitVec.setWidth 32) + BitVec.ofNat 32 4).zeroExtend 64) =
              @Host.addrOf h (k + 1) := by
          rw [hpcBase, haddrSucc]
          exact nextPc_eq_addr_add4 baseAddr (by omega)
        have hstepHost :
            (@Operation.interp (Kraken.Executable.labels (@Host.exe h)) .rv32im ins.op
              ⟨base64 + Int64.ofNat off, base64 + Int64.ofNat (off + 4)⟩
              s.data
              (fun d' => .done ⟨d', base64 + Int64.ofNat (off + 4)⟩)
              (fun a d' => .done ⟨d', a⟩)).All mid_p := by
          have hsEq : s = ⟨s.data, @Host.addrOf h k⟩ := by
            cases s; dsimp only at hpcK ⊢; rw [hpcK]
          rw [hsEq, @Host.step1_iff_interp h .rv32im k (.instr ins) hpk (by omega)] at hstep
          rw [haddrK, haddrSucc] at hstep
          exact hstep
        have hlbls : ∀ l ∈ ins.op.usedLabels,
            @Kraken.label! (Kraken.Executable.labels (@Host.exe h)) l =
              base64 + @Kraken.label! (labelsOfTable (progLabelOffsets p)) l := by
          intro l hl
          have hmem : l ∈ p.usedLabels :=
            List.mem_flatMap.mpr ⟨.instr ins, List.mem_of_getElem? hpk, hl⟩
          exact hostOfProg_label!_eq (hbound hmem)
        have hresEq := operation_interp_resolve_eq
          (Lhost := Kraken.Executable.labels (@Host.exe h))
          (L0 := labelsOfTable (progLabelOffsets p))
          (Lempty := ⟨fun _ => none⟩)
          (base64 := base64)
          (span0 := span0)
          (spanBase := ⟨base64 + Int64.ofNat off, base64 + Int64.ofNat (off + 4)⟩)
          rfl rfl ins.op hpic hlbls s.data
          (fun d' => .done ⟨d', base64 + Int64.ofNat (off + 4)⟩)
          (fun a d' => .done ⟨d', a⟩)
        rw [hresEq] at hstepHost
        have hstepB :
            byteStep1 .rv32im img baseAddr s mid_p ↔
            (@Operation.interp ⟨fun _ => none⟩ .rv32im ins'.op
              ⟨base64 + Int64.ofNat off, base64 + Int64.ofNat (off + 4)⟩
              s.data
              (fun d' => .done ⟨d', base64 + Int64.ofNat (off + 4)⟩)
              (fun tgt d' =>
                if (tgt.toBitVec.setWidth 32).toNat % 4 = 0 then
                  .done ⟨d', Int64.ofBitVec (BitVec.zeroExtend 64 (tgt.toBitVec.setWidth 32))⟩
                else
                  .gp_unaligned (tgt.toBitVec.setWidth 32) 4)).All mid_p := by
          unfold byteStep1 stepB
          simp only [hinImg, ↓reduceIte, hpcAlign, hoffSub, show off + 2 ≤ img.size by omega,
            hlow2, beq_self_eq_true]
          have hoffLe' : off + 4 ≤ img.size := hoffLe
          simp only [hoffLe', Config.rv32im, Config.hasExt32, ↓reduceIte]
          rw [hreadW, hdecW]
          unfold execDecoded
          simp only [Config.ialign, Config.bits, Xlen.bits,
            Bool.false_eq_true, ↓reduceIte]
          rw [hnextPc, hpcBase, haddrSucc]
          exact Iff.rfl
        rw [hstepB]
        refine @operation_interp_all_mono ⟨fun _ => none⟩ ins'.op _ s.data _ _ _ mid_p ?_ hstepHost
        intro tgt d' hmid
        have hvt := validPc_of_eventually hcode (hcont ⟨d', tgt⟩ hmid)
        obtain ⟨hlt32, hmod4⟩ := hvalidBounds tgt hvt
        have htoNat : (tgt.toBitVec.setWidth 32).toNat = tgt.toUInt64.toNat := by
          simp only [BitVec.toNat_setWidth, Int64.toBitVec]
          exact Nat.mod_eq_of_lt hlt32
        have hpcWrap :
            Int64.ofBitVec (BitVec.zeroExtend 64 (tgt.toBitVec.setWidth 32)) = tgt := by
          apply int64_eq_of_toBitVec
          apply BitVec.eq_of_toNat_eq
          simp only [Int64.toBitVec_ofBitVec, BitVec.zeroExtend,
            BitVec.toNat_setWidth]
          change (tgt.toUInt64.toNat % 2 ^ 32) % 2 ^ 64 = tgt.toUInt64.toNat
          rw [Nat.mod_eq_of_lt hlt32, Nat.mod_eq_of_lt (by omega)]
        rw [htoNat, hmod4, ite_eq_left rfl, hpcWrap]
        exact hmid

/-- **Entry-Label Host-to-ByteSem Soundness Bridge (`host_to_byteSem_of_assemble`, `<= std3`):**
Given any assembled RV32IM image `assembleProg p = some (img, tbl)` with entry label `entryLbl` at
byte offset `entryOff`, any `Host`-parametric directive-level `Eventually` proof for `p` starting
at `Kraken.label! entryLbl` lifts directly to `Eventually (byteStep1 .rv32im img baseAddr)`
starting at `baseAddr + entryOff`. -/
theorem host_to_byteSem_of_assemble
    {p : Program} {img : ByteArray} {tbl : List (String × Nat)}
    {entryLbl : String} {entryOff : Nat}
    {baseAddr ra : BitVec 32} {P : MachineState 32 → Prop}
    {s : MachineData 32}
    (hasm : assembleProg p = some (img, tbl))
    (hentry : lookupOffset tbl entryLbl = some entryOff)
    (halign : baseAddr.toNat % 4 = 0)
    (hfit : baseAddr.toNat + img.size < 2 ^ 32)
    (hraAlign : ra.toNat % 4 = 0)
    (hraOut : RaOutside32 baseAddr img.size ra)
    (hbound : p.usedLabels ⊆ Kraken.Program.labels p)
    (hhost : ∀ [h : Kraken.RISCV.Host], h.prog = p →
      Eventually (step1 .rv32im (@Host.exe h))
        (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st)
        ⟨s, Kraken.label! entryLbl⟩) :
    Eventually (byteStep1 .rv32im img baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st)
      ⟨s, Int64.ofBitVec ((baseAddr + BitVec.ofNat 32 entryOff).zeroExtend 64)⟩ := by
  obtain ⟨htbl, hnodup, hszEq, _, _, _⟩ := assembleProg_props hasm
  have hsize : baseAddr.toNat + progByteSize p < 2 ^ 32 := by omega
  let h : Kraken.RISCV.Host := hostOfProg p baseAddr hsize hnodup
  rw [htbl] at hentry
  obtain ⟨k, hpk, hoffEq⟩ := exists_getElem?_of_lookupOffset_progLabelOffsets hentry
  have hoffLe : entryOff ≤ progByteSize p := by
    rw [hoffEq]; exact progByteSize_take_le p k
  have hpcEq : @Kraken.label! (Kraken.Executable.labels (@Host.exe h)) entryLbl =
      Int64.ofBitVec ((baseAddr + BitVec.ofNat 32 entryOff).zeroExtend 64) := by
    have hl := @Host.label!_eq_addrOf h entryLbl k hpk
    rw [hl, hostOfProg_addrOf, ← hoffEq]
    exact base_add_off_eq_ofBitVec32 baseAddr (by omega)
  have hev := @hhost h rfl
  rw [hpcEq] at hev
  exact step1_implies_byteStep1 hasm halign hfit hraAlign hraOut hbound hev

/-- **Validated-Image Host-to-ByteSem Soundness Bridge (`host_to_byteSem_of_check`, `<= std3`):**
Lifts any `Host`-parametric directive-level `Eventually` proof directly from the kernel-fast
image validation witness `checkRv32Image p img entries = true`. -/
theorem host_to_byteSem_of_check
    {p : Program} {img : ByteArray} {entries : List (String × Nat)}
    {entryLbl : String} {entryOff : Nat}
    {baseAddr ra : BitVec 32} {P : MachineState 32 → Prop}
    {s : MachineData 32}
    (hchk : checkRv32Image p img entries = true)
    (hentry : lookupOffset entries entryLbl = some entryOff)
    (halign : baseAddr.toNat % 4 = 0)
    (hfit : baseAddr.toNat + img.size < 2 ^ 32)
    (hraAlign : ra.toNat % 4 = 0)
    (hraOut : RaOutside32 baseAddr img.size ra)
    (hbound : p.usedLabels ⊆ Kraken.Program.labels p)
    (hhost : ∀ [h : Kraken.RISCV.Host], h.prog = p →
      Eventually (step1 .rv32im (@Host.exe h))
        (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st)
        ⟨s, Kraken.label! entryLbl⟩) :
    Eventually (byteStep1 .rv32im img baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st)
      ⟨s, Int64.ofBitVec ((baseAddr + BitVec.ofNat 32 entryOff).zeroExtend 64)⟩ :=
  host_to_byteSem_of_assemble (assembleProg_of_checkRv32Image hchk) hentry
    halign hfit hraAlign hraOut hbound hhost

/-! ## 7. Kernel Smoke Checks & Axiom Hygiene Audit (`<= std3`) -/

private def sampleProg : Program :=
  [ .label "entry",
    .instr ⟨.ADDI .a0 .x0 (.int64 41)⟩,
    .instr ⟨.BEQ .a0 .x0 (.label "done")⟩,
    .instr ⟨.ADDI .a0 .a0 (.int64 1)⟩,
    .label "done",
    .instr ⟨.SW .a0 { base := .sp, offset := .int64 0 }⟩,
    .instr ⟨.JALR .x0 .ra (.int64 0)⟩ ]

example :
    (match assembleProg sampleProg with
     | some (img, tbl) =>
       checkRv32Image sampleProg img tbl &&
       allStoresFullWord img &&
       (lookupOffset tbl "entry" == some 0) &&
       (lookupOffset tbl "done" == some 12) &&
       (img.size == 20)
     | none => false) = true := rfl

-- Rejects RV64-only instructions (`LD`, `ADDW`, `MULW`)
example : assembleProg [.instr ⟨.LD .a0 { base := .sp, offset := 0 }⟩] = none := rfl
example : assembleProg [.instr ⟨.ADDW .a0 .a1 .a2⟩] = none := rfl
example : assembleProg [.instr ⟨.MULW .a0 .a1 .a2⟩] = none := rfl

-- Rejects duplicate labels and data directives
example : assembleProg [.label "L", .label "L"] = none := rfl
example : assembleProg [.byteArray (ByteArray.mk #[0, 1, 2, 3])] = none := rfl
example : assembleProg [.word 4 (.int64 0)] = none := rfl

-- `allStoresFullWord` rejects `SB` and `SH`
example :
    (match assembleProg [.instr ⟨.SB .a0 { base := .sp, offset := 0 }⟩] with
     | some (img, _) => allStoresFullWord img
     | none => true) = false := rfl

example :
    (match assembleProg [.instr ⟨.SH .a0 { base := .sp, offset := 0 }⟩] with
     | some (img, _) => allStoresFullWord img
     | none => true) = false := rfl

/-- info: 'LeanQbe.T.Rv32.step1_implies_byteStep1' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.step1_implies_byteStep1

/-- info: 'LeanQbe.T.Rv32.host_to_byteSem_of_assemble' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.host_to_byteSem_of_assemble

/-- info: 'LeanQbe.T.Rv32.host_to_byteSem_of_check' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.host_to_byteSem_of_check

/-- info: 'LeanQbe.T.Rv32.checkRv32Image_iff_assembleProg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.checkRv32Image_iff_assembleProg

/-- info: 'LeanQbe.T.Rv32.allStoresFullWord_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.allStoresFullWord_sound

end

end LeanQbe.T.Rv32
