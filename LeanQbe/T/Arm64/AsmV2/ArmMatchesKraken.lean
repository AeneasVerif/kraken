module

public import LeanQbe.T.Arm64.AsmV2.ArmXmlSpec

/-!
# Audited `ArmMatchesKraken` Relation (`ArmMatchesKraken`)

Directly relates an `ArmXmlSpec` decoded 32-bit instruction (`ArmXmlDecoded`) to a
`Kraken.AArch64.Instr` at byte offset `pc` with label map `labels` and optional literal-pool
address map `poolAddr` — with **zero** `ResolvedInstr` middle AST.

Explicitly audits all 5 documented AArch64 hardware/AST traps:
1. **`TBZ`/`TBNZ` width erasure**: hardware encodes bit index `b5:b40` without a separate width
   bit (`b5 = 0` matches bits `0..31` for `.W32` or `.W64`; `b5 = 1` matches bits `32..63` for
   `.W64`).
2. **`LDRB`/`STRB`/`LDRSB` `S`-bit**: byte-scaled register-offset ops treat both `S = 0`
   (`_32B_ldst_regoff`) and `S = 1` (`_32BL_ldst_regoff`) as shift `#0` (`.E0`).
3. **Logical bitmask `DecodeBitMasks` + `.W32` masking**: negative 32-bit masks normalize via
   `u32` truncation before matching `decodeBitMask`.
4. **`SP`/`XZR` register-31 disambiguation**: `RegOrSp` vs `RegOrZr` enforced per Arm XML operand
   role (`ADD`/`SUB` imm/ext, `AND`/`ORR`/`EOR` imm, memory bases).
5. **Width constraints & `_e`/`_s` dispatch**: `ADD_e`/`.imm` vs `.ext`, extended index width
   (`expectedExtRegWidth` / `expectedMemRegWidth`), `ROR` exclusion on `ADD_s`/`SUB_s`, and
   `w.bits` bounds on shifts/bitfields/move-wide.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Arm64.AsmV2

/-! ## 1. Architectural Operand Code Maps -/

def xRegCode : XReg → Nat
  | .X0 => 0   | .X1 => 1   | .X2 => 2   | .X3 => 3
  | .X4 => 4   | .X5 => 5   | .X6 => 6   | .X7 => 7
  | .X8 => 8   | .X9 => 9   | .X10 => 10 | .X11 => 11
  | .X12 => 12 | .X13 => 13 | .X14 => 14 | .X15 => 15
  | .X16 => 16 | .X17 => 17 | .X18 => 18 | .X19 => 19
  | .X20 => 20 | .X21 => 21 | .X22 => 22 | .X23 => 23
  | .X24 => 24 | .X25 => 25 | .X26 => 26 | .X27 => 27
  | .X28 => 28 | .X29 => 29 | .X30 => 30

def xRegOrSpCode : XRegOrSp → Nat
  | .reg r => xRegCode r
  | .SP => 31

def xRegOrZrCode : XRegOrXzr → Nat
  | .reg r => xRegCode r
  | .XZR => 31

def regSpCode {w : RegWidth} : RegOrSp w → Nat
  | .low r _ => xRegOrSpCode r

def regZrCode {w : RegWidth} : RegOrZr w → Nat
  | .low r _ => xRegOrZrCode r

def condCode : CondCode → Nat
  | .EQ => 0  | .NE => 1  | .CS => 2  | .CC => 3
  | .MI => 4  | .PL => 5  | .VS => 6  | .VC => 7
  | .HI => 8  | .LS => 9  | .GE => 10 | .LT => 11
  | .GT => 12 | .LE => 13 | .AL => 14 | .NV => 15

def immShiftCode : ImmShift → Nat
  | .S0 => 0
  | .S12 => 1

def movShiftCode {w : RegWidth} : MovShift w → Nat
  | .LSL0 => 0
  | .LSL16 => 1
  | .LSL32 => 2
  | .LSL48 => 3

def shiftTypeCode : ShiftType → Nat
  | .LSL => 0
  | .LSR => 1
  | .ASR => 2
  | .ROR => 3

def extendTypeCode : ExtendType → Nat
  | .UXTB => 0 | .UXTH => 1 | .UXTW => 2 | .UXTX => 3
  | .SXTB => 4 | .SXTH => 5 | .SXTW => 6 | .SXTX => 7

def extendAmtCode : ExtendAmount → Nat
  | .E0 => 0 | .E1 => 1 | .E2 => 2 | .E3 => 3 | .E4 => 4

def memExtendTypeCode : MemExtendType → Nat
  | .UXTW => 2 | .UXTX => 3 | .SXTW => 6 | .SXTX => 7

/-- Trap #2: `S` bit semantics for register-offset loads/stores at access byte scale `1, 2, 4, 8`.
Byte accesses (`scale = 1`) accept both `S = 0` (`_32B`) and `S = 1` (`_32BL`) for `.E0`. -/
def memExtendSBitMatches (scale sBit : Nat) (amt : MemExtendAmount) : Prop :=
  match scale, amt with
  | 1, .E0 => sBit = 0 ∨ sBit = 1
  | 2, .E0 => sBit = 0
  | 2, .E1 => sBit = 1
  | 4, .E0 => sBit = 0
  | 4, .E2 => sBit = 1
  | 8, .E0 => sBit = 0
  | 8, .E3 => sBit = 1
  | _, _ => False

/-- Trap #5: expected index register width for arithmetic `_e` extended-register operands. -/
def expectedExtRegWidth (w : RegWidth) (t : ExtendType) : RegWidth :=
  match w, t with
  | .W64, .UXTX | .W64, .SXTX => .W64
  | _, _ => .W32

/-- Trap #5: expected index register width for register-offset memory operands. -/
def expectedMemRegWidth : MemExtendType → RegWidth
  | .UXTW | .SXTW => .W32
  | .UXTX | .SXTX => .W64

/-! ## 2. Constant-Expression & Operand-Class Matchers -/

/-- Evaluate a pure integer `ConstExpr` (no labels or PC symbols). -/
def evalConstInt : ConstExpr → Except String Int
  | .int64 i => .ok i.toInt
  | .add a b => do .ok ((← evalConstInt a) + (← evalConstInt b))
  | .sub a b => do .ok ((← evalConstInt a) - (← evalConstInt b))
  | .lo12 e => do
    let v ← evalConstInt e
    .ok (Int.ofNat (BitVec.ofInt 64 v &&& 0xFFF#64).toNat)
  | _ => .error "expected constant integer expression"

/-- Signed 21-bit immediate decoded from `ADR`/`ADRP` `(immhi, immlo)` fields. -/
def signedAdrDelta (immhi immlo : Nat) : Int :=
  ((BitVec.ofNat 21 (immhi * 4 + immlo)).signExtend 64).toInt

/-- PC-relative `ADR` byte-offset target matcher. -/
def adrTargetMatches (immhi immlo pc : Nat) (labels : String → Option Nat) : ConstExpr → Prop
  | .label l =>
    ∃ tgtPc : Nat, labels l = some tgtPc ∧ (pc : Int) + signedAdrDelta immhi immlo = (tgtPc : Int)
  | .int64 i => signedAdrDelta immhi immlo = i.toInt
  | _ => False

/-- PC-relative `ADRP` 4KB-page target matcher (non-page-relative: rejects `.label` targets,
which are only hardware-sound when `baseAddr % 4096 = 0` under `adrpTargetPageMatches` /
`ArmMatchesKrakenPage` / `ArmXmlKrakenPageDecodeRel`). -/
def adrpTargetMatches (immhi immlo _pc : Nat) (_labels : String → Option Nat) : ConstExpr → Prop
  | .int64 i => signedAdrDelta immhi immlo * 4096 = i.toInt
  | _ => False

/-- 4 KiB page-aligned (`baseAddr % 4096 = 0`) `ADRP` target matcher accepting both page-aligned
`.int64` offsets and `.label l` targets resolved relative to a 4 KiB-aligned image base. -/
def adrpTargetPageMatches (immhi immlo pc : Nat) (labels : String → Option Nat) : ConstExpr → Prop
  | .int64 i => signedAdrDelta immhi immlo * 4096 = i.toInt
  | .label l =>
    ∃ tgtPc : Nat, labels l = some tgtPc ∧
      signedAdrDelta immhi immlo = Int.ofNat (tgtPc / 4096) - Int.ofNat (pc / 4096)
  | _ => False

/-- Signed word-scaled byte delta decoded from a `bits`-wide PC-relative field
(`imm26`/`19`/`14`). -/
def signedWordDelta (bits raw : Nat) : Int :=
  ((BitVec.ofNat bits raw).signExtend 64).toInt * 4

/-- Signed byte delta decoded from a 7-bit pair-offset field (`imm7`) scaled by `scale`. -/
def signedPairDelta (scale raw : Nat) : Int :=
  ((BitVec.ofNat 7 raw).signExtend 64).toInt * Int.ofNat scale

/-- Signed byte offset decoded from a 9-bit unscaled-offset field (`imm9`, `[-256, 255]`). -/
def signedUnscaledImm (raw : Nat) : Int :=
  ((BitVec.ofNat 9 raw).signExtend 64).toInt

/-- PC-relative branch/literal label target matcher. -/
def pcRelTargetMatches (bits raw pc : Nat) (labels : String → Option Nat) : ConstExpr → Prop
  | .label l =>
    ∃ tgtPc : Nat, labels l = some tgtPc ∧ (pc : Int) + signedWordDelta bits raw = (tgtPc : Int)
  | .int64 i => signedWordDelta bits raw = i.toInt
  | _ => False

/-- Literal-pool load (`LDR`/`LDRSW` `.lit`) matcher. -/
def litTargetMatches (raw pc : Nat) (labels : String → Option Nat)
    (poolAddr : UInt64 → Option Nat) : Literal → Prop
  | .addr { label } =>
    ∃ tgtPc : Nat, labels label = some tgtPc ∧ (pc : Int) + signedWordDelta 19 raw = (tgtPc : Int)
  | .pool { expr } =>
    ∃ v : Int, evalConstInt expr = .ok v ∧
      ∃ addr : Nat, poolAddr (UInt64.ofBitVec (BitVec.ofInt 64 v)) = some addr ∧
        (pc : Int) + signedWordDelta 19 raw = (addr : Int)

/-- Trap #3: logical bitmask immediate matcher (normalizing `.W32` via `u32` truncation). -/
def logImmMatches (w : RegWidth) (dec : ArmXmlDecoded) (c : ConstExpr) : Prop :=
  let nBit : BitVec 1 := match w with | .W32 => 0#1 | .W64 => BitVec.ofNat 1 (dec.vals.fget .n)
  ∃ v : Int, evalConstInt c = .ok v ∧
    let bv := match w with
      | .W32 => ((BitVec.ofInt 64 v).setWidth 32).setWidth 64
      | .W64 => BitVec.ofInt 64 v
    decodeBitMask w nBit (BitVec.ofNat 6 (dec.vals.fget .immr))
      (BitVec.ofNat 6 (dec.vals.fget .imms)) = some bv

/-- Unsigned-offset (`ldst_pos`) memory address matcher. -/
def memPosMatches (scale : Nat) (dec : ArmXmlDecoded) (a : AddrExpr) : Prop :=
  dec.vals.fget .rn = regSpCode a.base ∧
  ∃ imm off, a.off = .imm { imm, index := none } ∧
    evalConstInt imm = .ok off ∧ off = Int.ofNat (dec.vals.fget .imm12 * scale)

/-- Register-offset (`ldst_regoff`) memory address matcher (Traps #2 & #5). -/
def memRegMatches (scale : Nat) (dec : ArmXmlDecoded) (a : AddrExpr) : Prop :=
  dec.vals.fget .rn = regSpCode a.base ∧
  ∃ reg ext, a.off = .reg { reg, ext } ∧
    reg.w = expectedMemRegWidth ext.type ∧
    dec.vals.fget .rm = regZrCode reg.reg ∧
    dec.vals.fget .option = memExtendTypeCode ext.type ∧
    memExtendSBitMatches scale (dec.vals.fget .sBit) ext.amount

/-- 5-bit architectural `prfop` encoding in `PRFM`'s `Rt` field
(`pldl1keep = 0`, `pldl2keep = 2`). -/
def prefetchOpCode : PrefetchOp → Nat
  | .pldl1keep => 0  | .pldl1strm => 1
  | .pldl2keep => 2  | .pldl2strm => 3
  | .pldl3keep => 4  | .pldl3strm => 5
  | .plil1keep => 8  | .plil1strm => 9
  | .plil2keep => 10 | .plil2strm => 11
  | .plil3keep => 12 | .plil3strm => 13
  | .pstl1keep => 16 | .pstl1strm => 17
  | .pstl2keep => 18 | .pstl2strm => 19
  | .pstl3keep => 20 | .pstl3strm => 21

/-- Scalar memory instruction matcher dispatching `.imm` (`posOp`) vs `.reg` (`regOp`). -/
def memScalarMatches (posOp regOp : ArmXmlOp) (w : RegWidth) (scale : Nat)
    (rtCode : Nat) (a : AddrExpr) (dec : ArmXmlDecoded) : Prop :=
  dec.width = w ∧ dec.vals.fget .rt = rtCode ∧
  ((dec.op = posOp ∧ memPosMatches scale dec a) ∨
   (dec.op = regOp ∧ memRegMatches scale dec a))

/-- Unscaled-offset (`ldst_unscaled`: `LDUR`/`STUR`/etc.) memory instruction matcher. -/
def memUnscaledMatches (op : ArmXmlOp) (w : RegWidth) (rtCode : Nat)
    (u : UnscaledAddrExpr) (dec : ArmXmlDecoded) : Prop :=
  dec.op = op ∧ dec.width = w ∧ dec.vals.fget .rt = rtCode ∧
  dec.vals.fget .rn = regSpCode u.base ∧
  ∃ off, evalConstInt u.imm = .ok off ∧ off = signedUnscaledImm (dec.vals.fget .imm9)

/-- Select the `ArmXmlOp` for `LDP`/`STP` addressing mode (`none`, `.Pre`, `.Post`). -/
def pairMemOpForIndex (offOp preOp postOp : ArmXmlOp) : Option Index → ArmXmlOp
  | none => offOp
  | some .Pre => preOp
  | some .Post => postOp

/-- Pair load/store (`LDP`/`STP` signed-offset, pre-index, and post-index) matcher, rejecting
Arm ARM CONSTRAINED UNPREDICTABLE `LDP` `Rt == Rt2` (`Unpredictable_LDPOVERLAP`) and writeback
base/transfer register aliasing (`Unpredictable_WBOVERLAPLD`/`Unpredictable_WBOVERLAPST`). -/
def pairMemMatches (isLoad : Bool) (offOp preOp postOp : ArmXmlOp) (w : RegWidth)
    (rt1 rt2 : RegOrZr w) (a : AddrExpr) (dec : ArmXmlDecoded) : Prop :=
  dec.width = w ∧
  dec.vals.fget .rt = regZrCode rt1 ∧ dec.vals.fget .rt2 = regZrCode rt2 ∧
  dec.vals.fget .rn = regSpCode a.base ∧
  (isLoad = true → regZrCode rt1 ≠ regZrCode rt2) ∧
  ∃ imm idx off, a.off = .imm { imm, index := idx } ∧
    (idx.isSome = true → regSpCode a.base ≠ 31 →
      regZrCode rt1 ≠ regSpCode a.base ∧ regZrCode rt2 ≠ regSpCode a.base) ∧
    dec.op = pairMemOpForIndex offOp preOp postOp idx ∧
    evalConstInt imm = .ok off ∧
    off = signedPairDelta (if w == .W64 then 8 else 4) (dec.vals.fget .imm7)

/-- Add/Sub `_e` matcher dispatching `.imm` vs `.ext` (Traps #4 & #5, non-page-relative:
rejects `:lo12:(.label _)`, which is only hardware-sound under `addSubEPageMatches` /
`ArmMatchesKrakenPage` / `ArmXmlKrakenPageDecodeRel`). -/
def addSubEMatches (immOp extOp : ArmXmlOp) (w : RegWidth) (rdCode rnCode : Nat)
    (rhs : ExtOrImmReg) (dec : ArmXmlDecoded) : Prop :=
  dec.width = w ∧ dec.vals.fget .rd = rdCode ∧ dec.vals.fget .rn = rnCode ∧
  match rhs with
  | .imm { imm, shift } =>
    dec.op = immOp ∧ dec.vals.fget .sh = immShiftCode shift ∧
    ∃ v, evalConstInt imm = .ok v ∧ v = Int.ofNat (dec.vals.fget .imm12)
  | .ext { reg, ext } =>
    dec.op = extOp ∧
    reg.w = expectedExtRegWidth w ext.type ∧
    dec.vals.fget .rm = regZrCode reg.reg ∧
    dec.vals.fget .option = extendTypeCode ext.type ∧
    dec.vals.fget .imm3 = extendAmtCode ext.amount

/-- 4 KiB page-aligned (`baseAddr % 4096 = 0`) Add/Sub `_e` matcher extending `addSubEMatches`
with `:lo12:(.label l)` (`.S0`) resolution against `labels`. -/
def addSubEPageMatches (immOp extOp : ArmXmlOp) (w : RegWidth) (rdCode rnCode : Nat)
    (rhs : ExtOrImmReg) (dec : ArmXmlDecoded)
    (labels : String → Option Nat := fun _ => none) : Prop :=
  dec.width = w ∧ dec.vals.fget .rd = rdCode ∧ dec.vals.fget .rn = rnCode ∧
  match rhs with
  | .imm { imm, shift } =>
    dec.op = immOp ∧ dec.vals.fget .sh = immShiftCode shift ∧
    ((∃ v, evalConstInt imm = .ok v ∧ v = Int.ofNat (dec.vals.fget .imm12)) ∨
     (shift = .S0 ∧ ∃ l tgtPc, imm = .lo12 (.label l) ∧ labels l = some tgtPc ∧
       dec.vals.fget .imm12 = tgtPc % 4096))
  | .ext { reg, ext } =>
    dec.op = extOp ∧
    reg.w = expectedExtRegWidth w ext.type ∧
    dec.vals.fget .rm = regZrCode reg.reg ∧
    dec.vals.fget .option = extendTypeCode ext.type ∧
    dec.vals.fget .imm3 = extendAmtCode ext.amount

/-- Shifted-register operand matcher (`ADD_s`/`SUB_s` disallow `ROR`; logical allows `ROR`). -/
def shiftRegMatches (op : ArmXmlOp) (allowRor : Bool) {w : RegWidth}
    (rd rn : RegOrZr w) (sr : ShiftRegExpr w) (dec : ArmXmlDecoded) : Prop :=
  dec.op = op ∧ dec.width = w ∧
  (allowRor = false → sr.shift ≠ .ROR) ∧
  dec.vals.fget .rd = regZrCode rd ∧ dec.vals.fget .rn = regZrCode rn ∧
  dec.vals.fget .rm = regZrCode sr.reg ∧
  dec.vals.fget .shift = shiftTypeCode sr.shift ∧
  dec.vals.fget .imm6 < w.bits ∧
  sr.amount.toInt = Int.ofNat (dec.vals.fget .imm6)

/-! ## 3. Direct Audited `ArmMatchesKraken` Relation -/

/-- Audited semantic correspondence between an `ArmXmlSpec`-decoded 32-bit machine word and a
`Kraken.AArch64.Instr` at byte offset `pc` with label map `labels` and pool map `poolAddr`. -/
def ArmMatchesKraken (dec : ArmXmlDecoded) (ins : Instr) (pc : Nat)
    (labels : String → Option Nat) (poolAddr : UInt64 → Option Nat := fun _ => none) : Prop :=
  match ins with
  -- Class 1 & Class 4 (`_e` imm/ext)
  | ⟨w, .ADD_e rd rn rhs⟩ =>
    addSubEMatches .addImm .addExt w (regSpCode rd) (regSpCode rn) rhs dec
  | ⟨w, .ADDS_e rd rn rhs⟩ =>
    addSubEMatches .addsImm .addsExt w (regZrCode rd) (regSpCode rn) rhs dec
  | ⟨w, .SUB_e rd rn rhs⟩ => addSubEMatches .subImm .subExt w (regSpCode rd) (regSpCode rn) rhs dec
  | ⟨w, .SUBS_e rd rn rhs⟩ =>
    addSubEMatches .subsImm .subsExt w (regZrCode rd) (regSpCode rn) rhs dec
  | ⟨w, .AND_i rd rn c⟩ =>
    dec.op = .andImm ∧ dec.width = w ∧
    dec.vals.fget .rd = regSpCode rd ∧ dec.vals.fget .rn = regZrCode rn ∧ logImmMatches w dec c
  | ⟨w, .ORR_i rd rn c⟩ =>
    dec.op = .orrImm ∧ dec.width = w ∧
    dec.vals.fget .rd = regSpCode rd ∧ dec.vals.fget .rn = regZrCode rn ∧ logImmMatches w dec c
  | ⟨w, .EOR_i rd rn c⟩ =>
    dec.op = .eorImm ∧ dec.width = w ∧
    dec.vals.fget .rd = regSpCode rd ∧ dec.vals.fget .rn = regZrCode rn ∧ logImmMatches w dec c
  | ⟨w, .ANDS_i rd rn c⟩ =>
    dec.op = .andsImm ∧ dec.width = w ∧
    dec.vals.fget .rd = regZrCode rd ∧ dec.vals.fget .rn = regZrCode rn ∧ logImmMatches w dec c
  | ⟨w, .MOVN rd c sh⟩ =>
    dec.op = .movn ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
    dec.vals.fget .hw = movShiftCode sh ∧
    ∃ v, evalConstInt c = .ok v ∧ v = Int.ofNat (dec.vals.fget .imm16)
  | ⟨w, .MOVZ rd c sh⟩ =>
    dec.op = .movz ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
    dec.vals.fget .hw = movShiftCode sh ∧
    ∃ v, evalConstInt c = .ok v ∧ v = Int.ofNat (dec.vals.fget .imm16)
  | ⟨w, .MOVK rd c sh⟩ =>
    dec.op = .movk ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
    dec.vals.fget .hw = movShiftCode sh ∧
    ∃ v, evalConstInt c = .ok v ∧ v = Int.ofNat (dec.vals.fget .imm16)
  | ⟨w, .SBFM rd rn immr imms⟩ =>
    dec.op = .sbfm ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
    dec.vals.fget .rn = regZrCode rn ∧
    dec.vals.fget .immr = immr ∧ dec.vals.fget .imms = imms ∧ immr < w.bits ∧ imms < w.bits
  | ⟨w, .UBFM rd rn immr imms⟩ =>
    dec.op = .ubfm ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
    dec.vals.fget .rn = regZrCode rn ∧
    dec.vals.fget .immr = immr ∧ dec.vals.fget .imms = imms ∧ immr < w.bits ∧ imms < w.bits
  | ⟨w, .EXTR rd rn rm lsb⟩ =>
    dec.op = .extr ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
    dec.vals.fget .rn = regZrCode rn ∧ dec.vals.fget .rm = regZrCode rm ∧
    dec.vals.fget .imms = lsb ∧ lsb < w.bits
  | ⟨_, .ADR dst tgt⟩ =>
    dec.op = .adr ∧ dec.width = .W64 ∧ dec.vals.fget .rd = regZrCode dst ∧
    adrTargetMatches (dec.vals.fget .immhi) (dec.vals.fget .immlo) pc labels tgt
  | ⟨_, .ADRP dst tgt⟩ =>
    dec.op = .adrp ∧ dec.width = .W64 ∧ dec.vals.fget .rd = regZrCode dst ∧
    adrpTargetMatches (dec.vals.fget .immhi) (dec.vals.fget .immlo) pc labels tgt
  -- Class 2: Branches & system
  | ⟨_, .B tgt⟩ => dec.op = .b ∧ pcRelTargetMatches 26 (dec.vals.fget .imm26) pc labels tgt
  | ⟨_, .BL tgt⟩ => dec.op = .bl ∧ pcRelTargetMatches 26 (dec.vals.fget .imm26) pc labels tgt
  | ⟨_, .B_cond cc tgt⟩ =>
    dec.op = .bCond ∧ dec.vals.fget .cond = condCode cc ∧
    pcRelTargetMatches 19 (dec.vals.fget .imm19) pc labels tgt
  | ⟨w, .CBZ rt tgt⟩ =>
    dec.op = .cbz ∧ dec.width = w ∧ dec.vals.fget .rt = regZrCode rt ∧
    pcRelTargetMatches 19 (dec.vals.fget .imm19) pc labels tgt
  | ⟨w, .CBNZ rt tgt⟩ =>
    dec.op = .cbnz ∧ dec.width = w ∧ dec.vals.fget .rt = regZrCode rt ∧
    pcRelTargetMatches 19 (dec.vals.fget .imm19) pc labels tgt
  | ⟨w, .TBZ rt bit tgt⟩ =>
    dec.op = .tbz ∧ bit < 64 ∧ (w = .W32 → bit < 32) ∧
    dec.vals.fget .b5 * 32 + dec.vals.fget .b40 = bit ∧
    dec.vals.fget .rt = regZrCode rt ∧
    pcRelTargetMatches 14 (dec.vals.fget .imm14) pc labels tgt
  | ⟨w, .TBNZ rt bit tgt⟩ =>
    dec.op = .tbnz ∧ bit < 64 ∧ (w = .W32 → bit < 32) ∧
    dec.vals.fget .b5 * 32 + dec.vals.fget .b40 = bit ∧
    dec.vals.fget .rt = regZrCode rt ∧
    pcRelTargetMatches 14 (dec.vals.fget .imm14) pc labels tgt
  | ⟨_, .BR rn⟩ => dec.op = .br ∧ dec.vals.fget .rn = regZrCode rn
  | ⟨_, .BLR rn⟩ => dec.op = .blr ∧ dec.vals.fget .rn = regZrCode rn
  | ⟨_, .RET rn⟩ => dec.op = .ret ∧ dec.vals.fget .rn = regZrCode rn
  | ⟨_, .NOP⟩ => dec.op = .nop
  -- Class 3: Loads & stores
  | ⟨w, .LDR rt (.addr a)⟩ => memScalarMatches .ldrPos .ldrReg w w.bytes (regZrCode rt) a dec
  | ⟨w, .LDR rt (.lit l)⟩ =>
    dec.op = .ldrLit ∧ dec.width = w ∧ dec.vals.fget .rt = regZrCode rt ∧
    litTargetMatches (dec.vals.fget .imm19) pc labels poolAddr l
  | ⟨w, .STR rt a⟩ => memScalarMatches .strPos .strReg w w.bytes (regZrCode rt) a dec
  | ⟨w, .LDP rt1 rt2 a⟩ => pairMemMatches true .ldp .ldpPre .ldpPost w rt1 rt2 a dec
  | ⟨w, .STP rt1 rt2 a⟩ => pairMemMatches false .stp .stpPre .stpPost w rt1 rt2 a dec
  | ⟨_, .LDRB rt a⟩ => memScalarMatches .ldrbPos .ldrbReg .W32 1 (regZrCode rt) a dec
  | ⟨_, .STRB rt a⟩ => memScalarMatches .strbPos .strbReg .W32 1 (regZrCode rt) a dec
  | ⟨w, .LDRSB rt a⟩ => memScalarMatches .ldrsbPos .ldrsbReg w 1 (regZrCode rt) a dec
  | ⟨_, .LDRH rt a⟩ => memScalarMatches .ldrhPos .ldrhReg .W32 2 (regZrCode rt) a dec
  | ⟨_, .STRH rt a⟩ => memScalarMatches .strhPos .strhReg .W32 2 (regZrCode rt) a dec
  | ⟨w, .LDRSH rt a⟩ => memScalarMatches .ldrshPos .ldrshReg w 2 (regZrCode rt) a dec
  | ⟨_, .LDRSW rt (.addr a)⟩ => memScalarMatches .ldrswPos .ldrswReg .W64 4 (regZrCode rt) a dec
  | ⟨_, .LDRSW rt (.lit l)⟩ =>
    dec.op = .ldrswLit ∧ dec.width = .W64 ∧ dec.vals.fget .rt = regZrCode rt ∧
    litTargetMatches (dec.vals.fget .imm19) pc labels poolAddr l
  | ⟨w, .LDUR rt u⟩ => memUnscaledMatches .ldur w (regZrCode rt) u dec
  | ⟨w, .STUR rt u⟩ => memUnscaledMatches .stur w (regZrCode rt) u dec
  | ⟨_, .LDURB rt u⟩ => memUnscaledMatches .ldurb .W32 (regZrCode rt) u dec
  | ⟨_, .STURB rt u⟩ => memUnscaledMatches .sturb .W32 (regZrCode rt) u dec
  | ⟨w, .LDURSB rt u⟩ => memUnscaledMatches .ldursb w (regZrCode rt) u dec
  | ⟨_, .LDURH rt u⟩ => memUnscaledMatches .ldurh .W32 (regZrCode rt) u dec
  | ⟨_, .STURH rt u⟩ => memUnscaledMatches .sturh .W32 (regZrCode rt) u dec
  | ⟨w, .LDURSH rt u⟩ => memUnscaledMatches .ldursh w (regZrCode rt) u dec
  | ⟨_, .LDURSW rt u⟩ => memUnscaledMatches .ldursw .W64 (regZrCode rt) u dec
  -- Class 4 (`_s`) & Class 5 (logical shifted)
  | ⟨_, .ADD_s rd rn sr⟩ => shiftRegMatches .addSh false rd rn sr dec
  | ⟨_, .ADDS_s rd rn sr⟩ => shiftRegMatches .addsSh false rd rn sr dec
  | ⟨_, .SUB_s rd rn sr⟩ => shiftRegMatches .subSh false rd rn sr dec
  | ⟨_, .SUBS_s rd rn sr⟩ => shiftRegMatches .subsSh false rd rn sr dec
  | ⟨_, .AND_s rd rn sr⟩ => shiftRegMatches .andSh true rd rn sr dec
  | ⟨_, .ORR_s rd rn sr⟩ => shiftRegMatches .orrSh true rd rn sr dec
  | ⟨_, .ORN_s rd rn sr⟩ => shiftRegMatches .ornSh true rd rn sr dec
  | ⟨_, .EOR_s rd rn sr⟩ => shiftRegMatches .eorSh true rd rn sr dec
  | ⟨_, .ANDS_s rd rn sr⟩ => shiftRegMatches .andsSh true rd rn sr dec
  -- Class 6: Carry, conditional compare, conditional select
  | ⟨w, .ADCS rd rn rm⟩ =>
    dec.op = .adcs ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
    dec.vals.fget .rn = regZrCode rn ∧ dec.vals.fget .rm = regZrCode rm
  | ⟨w, .SBCS rd rn rm⟩ =>
    dec.op = .sbcs ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
    dec.vals.fget .rn = regZrCode rn ∧ dec.vals.fget .rm = regZrCode rm
  | ⟨w, .CCMP_reg rn rm nzcv cc⟩ =>
    dec.op = .ccmpReg ∧ dec.width = w ∧ dec.vals.fget .rn = regZrCode rn ∧
    dec.vals.fget .rm = regZrCode rm ∧ dec.vals.fget .cond = condCode cc ∧
    dec.vals.fget .nzcv = nzcv ∧ nzcv < 16
  | ⟨w, .CCMP_imm rn imm5 nzcv cc⟩ =>
    dec.op = .ccmpImm ∧ dec.width = w ∧ dec.vals.fget .rn = regZrCode rn ∧
    dec.vals.fget .imm5 = imm5 ∧ dec.vals.fget .cond = condCode cc ∧
    dec.vals.fget .nzcv = nzcv ∧ imm5 < 32 ∧ nzcv < 16
  | ⟨w, .CCMN_imm rn imm5 nzcv cc⟩ =>
    dec.op = .ccmnImm ∧ dec.width = w ∧ dec.vals.fget .rn = regZrCode rn ∧
    dec.vals.fget .imm5 = imm5 ∧ dec.vals.fget .cond = condCode cc ∧
    dec.vals.fget .nzcv = nzcv ∧ imm5 < 32 ∧ nzcv < 16
  | ⟨w, .CSEL rd rn rm cc⟩ =>
    dec.op = .csel ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
    dec.vals.fget .rn = regZrCode rn ∧ dec.vals.fget .rm = regZrCode rm ∧
    dec.vals.fget .cond = condCode cc
  | ⟨w, .CSINC rd rn rm cc⟩ =>
    dec.op = .csinc ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
    dec.vals.fget .rn = regZrCode rn ∧ dec.vals.fget .rm = regZrCode rm ∧
    dec.vals.fget .cond = condCode cc
  | ⟨w, .CSINV rd rn rm cc⟩ =>
    dec.op = .csinv ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
    dec.vals.fget .rn = regZrCode rn ∧ dec.vals.fget .rm = regZrCode rm ∧
    dec.vals.fget .cond = condCode cc
  | ⟨w, .CSNEG rd rn rm cc⟩ =>
    dec.op = .csneg ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
    dec.vals.fget .rn = regZrCode rn ∧ dec.vals.fget .rm = regZrCode rm ∧
    dec.vals.fget .cond = condCode cc
  -- Class 7: 2-src & 1-src
  | ⟨w, .UDIV rd rn rm⟩ =>
    dec.op = .udiv ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
    dec.vals.fget .rn = regZrCode rn ∧ dec.vals.fget .rm = regZrCode rm
  | ⟨w, .SDIV rd rn rm⟩ =>
    dec.op = .sdiv ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
    dec.vals.fget .rn = regZrCode rn ∧ dec.vals.fget .rm = regZrCode rm
  | ⟨w, .LSLV rd rn rm⟩ =>
    dec.op = .lslv ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
    dec.vals.fget .rn = regZrCode rn ∧ dec.vals.fget .rm = regZrCode rm
  | ⟨w, .LSRV rd rn rm⟩ =>
    dec.op = .lsrv ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
    dec.vals.fget .rn = regZrCode rn ∧ dec.vals.fget .rm = regZrCode rm
  | ⟨w, .ASRV rd rn rm⟩ =>
    dec.op = .asrv ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
    dec.vals.fget .rn = regZrCode rn ∧ dec.vals.fget .rm = regZrCode rm
  | ⟨w, .RORV rd rn rm⟩ =>
    dec.op = .rorv ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
    dec.vals.fget .rn = regZrCode rn ∧ dec.vals.fget .rm = regZrCode rm
  | ⟨w, .RBIT rd rn⟩ =>
    dec.op = .rbit ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
    dec.vals.fget .rn = regZrCode rn
  | ⟨w, .REV16 rd rn⟩ =>
    dec.op = .rev16 ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
    dec.vals.fget .rn = regZrCode rn
  | ⟨w, .REV rd rn⟩ =>
    dec.op = .rev ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
    dec.vals.fget .rn = regZrCode rn
  | ⟨w, .CLZ rd rn⟩ =>
    dec.op = .clz ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
    dec.vals.fget .rn = regZrCode rn
  | ⟨w, .CLS rd rn⟩ =>
    dec.op = .cls ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
    dec.vals.fget .rn = regZrCode rn
  -- Class 8: 3-src multiply
  | ⟨w, .MADD rd rn rm ra⟩ =>
    dec.op = .madd ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
    dec.vals.fget .rn = regZrCode rn ∧ dec.vals.fget .rm = regZrCode rm ∧
    dec.vals.fget .ra = regZrCode ra
  | ⟨w, .MSUB rd rn rm ra⟩ =>
    dec.op = .msub ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
    dec.vals.fget .rn = regZrCode rn ∧ dec.vals.fget .rm = regZrCode rm ∧
    dec.vals.fget .ra = regZrCode ra
  | ⟨_, .SMADDL rd rn rm ra⟩ =>
    dec.op = .smaddl ∧ dec.width = .W64 ∧ dec.vals.fget .rd = regZrCode rd ∧
    dec.vals.fget .rn = regZrCode rn ∧ dec.vals.fget .rm = regZrCode rm ∧
    dec.vals.fget .ra = regZrCode ra
  | ⟨_, .UMADDL rd rn rm ra⟩ =>
    dec.op = .umaddl ∧ dec.width = .W64 ∧ dec.vals.fget .rd = regZrCode rd ∧
    dec.vals.fget .rn = regZrCode rn ∧ dec.vals.fget .rm = regZrCode rm ∧
    dec.vals.fget .ra = regZrCode ra
  | ⟨_, .SMULH rd rn rm⟩ =>
    dec.op = .smulh ∧ dec.width = .W64 ∧ dec.vals.fget .rd = regZrCode rd ∧
    dec.vals.fget .rn = regZrCode rn ∧ dec.vals.fget .rm = regZrCode rm
  | ⟨_, .UMULH rd rn rm⟩ =>
    dec.op = .umulh ∧ dec.width = .W64 ∧ dec.vals.fget .rd = regZrCode rd ∧
    dec.vals.fget .rn = regZrCode rn ∧ dec.vals.fget .rm = regZrCode rm
  | ⟨_, .PRFM prfop a⟩ =>
    memScalarMatches .prfmPos .prfmReg .W64 8 (prefetchOpCode prfop) a dec
  | _ => False

/-- True iff `ins` does not use 4 KiB page-relative label resolution (`ADRP (.label _)` or
`ADD :lo12:(.label _)`), which is only hardware-sound when `baseAddr % 4096 = 0`. -/
def noPageRelInstr : Instr → Bool
  | ⟨_, .ADRP _ (.label _)⟩ => false
  | ⟨_, .ADD_e _ _ (.imm ⟨.lo12 (.label _), _⟩)⟩ => false
  | _ => true

/-- True iff directive `d` avoids 4 KiB page-relative label instructions. -/
def noPageRelDir : Directive → Bool
  | .instr ins => noPageRelInstr ins
  | _ => true

/-- True iff every directive in `prog` avoids 4 KiB page-relative label instructions. -/
def noPageRelProg (prog : Program) : Bool :=
  prog.all noPageRelDir

/-- Non-page-relative subset of `ArmMatchesKraken`, hardware-sound at every 4-byte-aligned
load address (`ADRP (.label _)` and `ADD :lo12:(.label _)` are rejected). -/
def ArmMatchesKrakenNoPage (dec : ArmXmlDecoded) (ins : Instr) (pc : Nat)
    (labels : String → Option Nat) (poolAddr : UInt64 → Option Nat := fun _ => none) : Prop :=
  noPageRelInstr ins = true ∧ ArmMatchesKraken dec ins pc labels poolAddr

/-- 4 KiB page-aligned (`baseAddr % 4096 = 0`) extension of `ArmMatchesKraken` admitting
`ADRP (.label l)` and `ADD :lo12:(.label l)` (`.S0`). Only hardware-sound under
`ArmXmlKrakenPageDecodeRel` / `Arm64V2PageCodeLoaded` / `Arm64V2RoCodeLoaded`. -/
def ArmMatchesKrakenPage (dec : ArmXmlDecoded) (ins : Instr) (pc : Nat)
    (labels : String → Option Nat) (poolAddr : UInt64 → Option Nat := fun _ => none) : Prop :=
  match ins with
  | ⟨w, .ADD_e rd rn rhs⟩ =>
    addSubEPageMatches .addImm .addExt w (regSpCode rd) (regSpCode rn) rhs dec labels
  | ⟨_, .ADRP dst tgt⟩ =>
    dec.op = .adrp ∧ dec.width = .W64 ∧ dec.vals.fget .rd = regZrCode dst ∧
    adrpTargetPageMatches (dec.vals.fget .immhi) (dec.vals.fget .immlo) pc labels tgt
  | _ => ArmMatchesKraken dec ins pc labels poolAddr

theorem armMatchesKraken_to_page {dec : ArmXmlDecoded} {ins : Instr} {pc : Nat}
    {labels : String → Option Nat} {poolAddr : UInt64 → Option Nat}
    (h : ArmMatchesKraken dec ins pc labels poolAddr) :
    ArmMatchesKrakenPage dec ins pc labels poolAddr := by
  rcases ins with ⟨w, op⟩
  cases op with
  | ADD_e rd rn rhs =>
    rcases h with ⟨hw, hrd, hrn, h⟩
    cases rhs with
    | imm im => rcases h with ⟨hop, hsh, h⟩; exact ⟨hw, hrd, hrn, hop, hsh, Or.inl h⟩
    | ext er => exact ⟨hw, hrd, hrn, h⟩
  | ADRP dst tgt =>
    rcases h with ⟨hop, hw, hrd, htgt⟩
    cases tgt with
    | int64 _ => exact ⟨hop, hw, hrd, htgt⟩
    | _ => exact False.elim htgt
  | _ => exact h

theorem armMatchesKrakenPage_to_plain {dec : ArmXmlDecoded} {ins : Instr} {pc : Nat}
    {labels : String → Option Nat} {poolAddr : UInt64 → Option Nat}
    (hno : noPageRelInstr ins = true)
    (h : ArmMatchesKrakenPage dec ins pc labels poolAddr) :
    ArmMatchesKraken dec ins pc labels poolAddr := by
  rcases ins with ⟨w, op⟩
  cases op with
  | ADD_e rd rn rhs =>
    rcases h with ⟨hw, hrd, hrn, h⟩
    cases rhs with
    | imm im =>
      rcases im with ⟨imm, sh⟩
      rcases h with ⟨hop, hsh, h | ⟨_, l, _, himm, _, _⟩⟩
      · exact ⟨hw, hrd, hrn, hop, hsh, h⟩
      · subst himm; simp [noPageRelInstr] at hno
    | ext er => exact ⟨hw, hrd, hrn, h⟩
  | ADRP dst tgt =>
    rcases h with ⟨hop, hw, hrd, htgt⟩
    cases tgt with
    | label _ => simp [noPageRelInstr] at hno
    | int64 _ => exact ⟨hop, hw, hrd, htgt⟩
    | _ => exact False.elim htgt
  | _ => exact h

end LeanQbe.T.Arm64.AsmV2
