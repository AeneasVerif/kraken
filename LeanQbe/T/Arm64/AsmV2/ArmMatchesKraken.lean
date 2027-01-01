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

open Kraken.AArch64

/-! ## 1. Architectural Operand Code Maps -/

def xRegCode : XReg → Nat := XReg.ctorIdx

def xRegOrSpCode : XRegOrSp → Nat := fun x => XRegOrSp.casesOn x xRegCode 31

def xRegOrZrCode : XRegOrXzr → Nat := fun x => XRegOrXzr.casesOn x xRegCode 31

def regSpCode {w : RegWidth} : RegOrSp w → Nat :=
  fun r => RegOrSp.casesOn (motive := fun _ _ => Nat) r (fun x _ => xRegOrSpCode x)

def regZrCode {w : RegWidth} : RegOrZr w → Nat :=
  fun r => RegOrZr.casesOn (motive := fun _ _ => Nat) r (fun x _ => xRegOrZrCode x)

def condCode : CondCode → Nat := CondCode.ctorIdx

def immShiftCode : ImmShift → Nat := ImmShift.ctorIdx

def movShiftCode {w : RegWidth} : MovShift w → Nat :=
  fun s => MovShift.casesOn (motive := fun _ _ => Nat) s 0 1 2 3

def shiftTypeCode : ShiftType → Nat := ShiftType.ctorIdx

def extendTypeCode : ExtendType → Nat := fun t => ExtendType.casesOn t 0 4 1 5 2 6 3 7

def extendAmtCode : ExtendAmount → Nat := ExtendAmount.ctorIdx

def memExtendTypeCode : MemExtendType → Nat := fun t => MemExtendType.casesOn t 2 6 3 7

/-- Trap #2: `S` bit semantics for register-offset loads/stores at access byte scale `1, 2, 4, 8`.
Byte accesses (`scale = 1`) accept both `S = 0` (`_32B`) and `S = 1` (`_32BL`) for `.E0`. -/
def memExtendSBitMatches (scale sBit : Nat) (amt : MemExtendAmount) : Prop :=
  MemExtendAmount.casesOn amt
    (if scale == 1 then sBit = 0 ∨ sBit = 1
     else if scale == 2 || scale == 4 || scale == 8 then sBit = 0 else False)
    (if scale == 2 then sBit = 1 else False)
    (if scale == 4 then sBit = 1 else False)
    (if scale == 8 then sBit = 1 else False)

/-- Trap #5: expected index register width for arithmetic `_e` extended-register operands. -/
def expectedExtRegWidth (w : RegWidth) (t : ExtendType) : RegWidth :=
  RegWidth.casesOn w .W32 (ExtendType.casesOn t .W32 .W32 .W32 .W32 .W32 .W32 .W64 .W64)

/-- Trap #5: expected index register width for register-offset memory operands. -/
def expectedMemRegWidth : MemExtendType → RegWidth :=
  fun t => MemExtendType.casesOn t .W32 .W32 .W64 .W64

/-! ## 2. Constant-Expression & Operand-Class Matchers -/

/-- Evaluate a pure integer `ConstExpr` (no labels or PC symbols). -/
def evalConstInt (e : ConstExpr) : Except String Int :=
  let err : Except String Int := .error "expected constant integer expression"
  ConstExpr.casesOn e
    (fun _ => err) (fun i => .ok i.toInt) err
    (fun a b => do .ok ((← evalConstInt a) + (← evalConstInt b)))
    (fun a b => do .ok ((← evalConstInt a) - (← evalConstInt b)))
    (fun _ => err)
    (fun e => do let v ← evalConstInt e; .ok (Int.ofNat (BitVec.ofInt 64 v &&& 0xFFF#64).toNat))

/-- Signed 21-bit immediate decoded from `ADR`/`ADRP` `(immhi, immlo)` fields. -/
def signedAdrDelta (immhi immlo : Nat) : Int :=
  ((BitVec.ofNat 21 (immhi * 4 + immlo)).signExtend 64).toInt

/-- PC-relative `ADR` byte-offset target matcher. -/
def adrTargetMatches (immhi immlo pc : Nat) (labels : String → Option Nat) : ConstExpr → Prop :=
  fun e => ConstExpr.casesOn e
    (fun l => ∃ tgtPc : Nat, labels l = some tgtPc ∧
      (pc : Int) + signedAdrDelta immhi immlo = (tgtPc : Int))
    (fun i => signedAdrDelta immhi immlo = i.toInt)
    False (fun _ _ => False) (fun _ _ => False) (fun _ => False) (fun _ => False)

/-- PC-relative `ADRP` 4KB-page target matcher (non-page-relative: rejects `.label` targets,
which are only hardware-sound when `baseAddr % 4096 = 0` under `adrpTargetPageMatches` /
`ArmMatchesKrakenPage` / `ArmXmlKrakenPageDecodeRel`). -/
def adrpTargetMatches (immhi immlo _pc : Nat) (_labels : String → Option Nat) : ConstExpr → Prop :=
  fun e => ConstExpr.casesOn e
    (fun _ => False) (fun i => signedAdrDelta immhi immlo * 4096 = i.toInt)
    False (fun _ _ => False) (fun _ _ => False) (fun _ => False) (fun _ => False)

/-- 4 KiB page-aligned (`baseAddr % 4096 = 0`) `ADRP` target matcher accepting both page-aligned
`.int64` offsets and `.label l` targets resolved relative to a 4 KiB-aligned image base. -/
def adrpTargetPageMatches (immhi immlo pc : Nat) (labels : String → Option Nat) :
    ConstExpr → Prop :=
  fun e => ConstExpr.casesOn e
    (fun l => ∃ tgtPc : Nat, labels l = some tgtPc ∧
      signedAdrDelta immhi immlo = Int.ofNat (tgtPc / 4096) - Int.ofNat (pc / 4096))
    (fun i => signedAdrDelta immhi immlo * 4096 = i.toInt)
    False (fun _ _ => False) (fun _ _ => False) (fun _ => False) (fun _ => False)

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
def pcRelTargetMatches (bits raw pc : Nat) (labels : String → Option Nat) : ConstExpr → Prop :=
  fun e => ConstExpr.casesOn e
    (fun l => ∃ tgtPc : Nat, labels l = some tgtPc ∧
      (pc : Int) + signedWordDelta bits raw = (tgtPc : Int))
    (fun i => signedWordDelta bits raw = i.toInt)
    False (fun _ _ => False) (fun _ _ => False) (fun _ => False) (fun _ => False)

/-- Literal-pool load (`LDR`/`LDRSW` `.lit`) matcher. -/
def litTargetMatches (raw pc : Nat) (labels : String → Option Nat)
    (poolAddr : UInt64 → Option Nat) : Literal → Prop :=
  fun lit => Literal.casesOn lit
    (fun a => ∃ tgtPc : Nat, labels a.label = some tgtPc ∧
      (pc : Int) + signedWordDelta 19 raw = (tgtPc : Int))
    (fun p => ∃ v : Int, evalConstInt p.expr = .ok v ∧
      ∃ addr : Nat, poolAddr (UInt64.ofBitVec (BitVec.ofInt 64 v)) = some addr ∧
        (pc : Int) + signedWordDelta 19 raw = (addr : Int))

/-- Trap #3: logical bitmask immediate matcher (normalizing `.W32` via `u32` truncation). -/
def logImmMatches (w : RegWidth) (dec : ArmXmlDecoded) (c : ConstExpr) : Prop :=
  let nBit : BitVec 1 := RegWidth.casesOn w 0#1 (BitVec.ofNat 1 (dec.vals.fget .n))
  ∃ v : Int, evalConstInt c = .ok v ∧
    let bv := RegWidth.casesOn w (((BitVec.ofInt 64 v).setWidth 32).setWidth 64) (BitVec.ofInt 64 v)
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
def prefetchOpCode (p : PrefetchOp) : Nat :=
  let i := p.ctorIdx
  (i / 6) * 8 + i % 6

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
def pairMemOpForIndex (offOp preOp postOp : ArmXmlOp) : Option Index → ArmXmlOp :=
  fun idx => Option.casesOn idx offOp (fun i => Index.casesOn i preOp postOp)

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
  ExtOrImmReg.casesOn rhs
    (fun e => dec.op = extOp ∧ e.reg.w = expectedExtRegWidth w e.ext.type ∧
      dec.vals.fget .rm = regZrCode e.reg.reg ∧
      dec.vals.fget .option = extendTypeCode e.ext.type ∧
      dec.vals.fget .imm3 = extendAmtCode e.ext.amount)
    (fun i => dec.op = immOp ∧ dec.vals.fget .sh = immShiftCode i.shift ∧
      ∃ v, evalConstInt i.imm = .ok v ∧ v = Int.ofNat (dec.vals.fget .imm12))

/-- 4 KiB page-aligned (`baseAddr % 4096 = 0`) Add/Sub `_e` matcher extending `addSubEMatches`
with `:lo12:(.label l)` (`.S0`) resolution against `labels`. -/
def addSubEPageMatches (immOp extOp : ArmXmlOp) (w : RegWidth) (rdCode rnCode : Nat)
    (rhs : ExtOrImmReg) (dec : ArmXmlDecoded)
    (labels : String → Option Nat := fun _ => none) : Prop :=
  dec.width = w ∧ dec.vals.fget .rd = rdCode ∧ dec.vals.fget .rn = rnCode ∧
  ExtOrImmReg.casesOn rhs
    (fun e => dec.op = extOp ∧ e.reg.w = expectedExtRegWidth w e.ext.type ∧
      dec.vals.fget .rm = regZrCode e.reg.reg ∧
      dec.vals.fget .option = extendTypeCode e.ext.type ∧
      dec.vals.fget .imm3 = extendAmtCode e.ext.amount)
    (fun i => dec.op = immOp ∧ dec.vals.fget .sh = immShiftCode i.shift ∧
      ((∃ v, evalConstInt i.imm = .ok v ∧ v = Int.ofNat (dec.vals.fget .imm12)) ∨
       (i.shift = .S0 ∧ ∃ l tgtPc, i.imm = .lo12 (.label l) ∧ labels l = some tgtPc ∧
         dec.vals.fget .imm12 = tgtPc % 4096)))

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
  let bin3 (op : ArmXmlOp) (w : RegWidth) (rd rn rm : Nat) : Prop :=
    dec.op = op ∧ dec.width = w ∧ dec.vals.fget .rd = rd ∧
    dec.vals.fget .rn = rn ∧ dec.vals.fget .rm = rm
  let un2 (op : ArmXmlOp) {w : RegWidth} (rd rn : RegOrZr w) : Prop :=
    dec.op = op ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
    dec.vals.fget .rn = regZrCode rn
  let mul4 (op : ArmXmlOp) (w : RegWidth) (rd rn rm ra : Nat) : Prop :=
    dec.op = op ∧ dec.width = w ∧ dec.vals.fget .rd = rd ∧
    dec.vals.fget .rn = rn ∧ dec.vals.fget .rm = rm ∧ dec.vals.fget .ra = ra
  let logI (op : ArmXmlOp) (w : RegWidth) (rd rn : Nat) (c : ConstExpr) : Prop :=
    dec.op = op ∧ dec.width = w ∧ dec.vals.fget .rd = rd ∧
    dec.vals.fget .rn = rn ∧ logImmMatches w dec c
  let movW (op : ArmXmlOp) {w : RegWidth} (rd : RegOrZr w) (c : ConstExpr) (sh : MovShift w) :
      Prop :=
    dec.op = op ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
    dec.vals.fget .hw = movShiftCode sh ∧
    ∃ v, evalConstInt c = .ok v ∧ v = Int.ofNat (dec.vals.fget .imm16)
  let bfm (op : ArmXmlOp) {w : RegWidth} (rd rn : RegOrZr w) (immr imms : Nat) : Prop :=
    dec.op = op ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
    dec.vals.fget .rn = regZrCode rn ∧
    dec.vals.fget .immr = immr ∧ dec.vals.fget .imms = imms ∧ immr < w.bits ∧ imms < w.bits
  let csel4 (op : ArmXmlOp) {w : RegWidth} (rd rn rm : RegOrZr w) (cc : CondCode) : Prop :=
    dec.op = op ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
    dec.vals.fget .rn = regZrCode rn ∧ dec.vals.fget .rm = regZrCode rm ∧
    dec.vals.fget .cond = condCode cc
  let ccmpI (op : ArmXmlOp) {w : RegWidth} (rn : RegOrZr w) (imm5 nzcv : Nat) (cc : CondCode) :
      Prop :=
    dec.op = op ∧ dec.width = w ∧ dec.vals.fget .rn = regZrCode rn ∧
    dec.vals.fget .imm5 = imm5 ∧ dec.vals.fget .cond = condCode cc ∧
    dec.vals.fget .nzcv = nzcv ∧ imm5 < 32 ∧ nzcv < 16
  let cbz (op : ArmXmlOp) {w : RegWidth} (rt : RegOrZr w) (tgt : ConstExpr) : Prop :=
    dec.op = op ∧ dec.width = w ∧ dec.vals.fget .rt = regZrCode rt ∧
    pcRelTargetMatches 19 (dec.vals.fget .imm19) pc labels tgt
  let tbz (op : ArmXmlOp) {w : RegWidth} (rt : RegOrZr w) (bit : Nat) (tgt : ConstExpr) : Prop :=
    dec.op = op ∧ bit < 64 ∧ (w = .W32 → bit < 32) ∧
    dec.vals.fget .b5 * 32 + dec.vals.fget .b40 = bit ∧
    dec.vals.fget .rt = regZrCode rt ∧
    pcRelTargetMatches 14 (dec.vals.fget .imm14) pc labels tgt
  @Operation.casesOn (fun _ _ => Prop) ins.operation_size ins.operation
    (fun {w} rt src => AddrOrLit.casesOn src
      (fun a => memScalarMatches .ldrPos .ldrReg w w.bytes (regZrCode rt) a dec)
      (fun l => dec.op = .ldrLit ∧ dec.width = w ∧ dec.vals.fget .rt = regZrCode rt ∧
        litTargetMatches (dec.vals.fget .imm19) pc labels poolAddr l))
    (fun {w} rt a => memScalarMatches .strPos .strReg w w.bytes (regZrCode rt) a dec)
    (fun {w} rt u => memUnscaledMatches .ldur w (regZrCode rt) u dec)
    (fun {w} rt u => memUnscaledMatches .stur w (regZrCode rt) u dec)
    (fun {w} rt1 rt2 a => pairMemMatches true .ldp .ldpPre .ldpPost w rt1 rt2 a dec)
    (fun {w} rt1 rt2 a => pairMemMatches false .stp .stpPre .stpPost w rt1 rt2 a dec)
    (fun rt a => memScalarMatches .ldrbPos .ldrbReg .W32 1 (regZrCode rt) a dec)
    (fun rt u => memUnscaledMatches .ldurb .W32 (regZrCode rt) u dec)
    (fun rt a => memScalarMatches .strbPos .strbReg .W32 1 (regZrCode rt) a dec)
    (fun rt u => memUnscaledMatches .sturb .W32 (regZrCode rt) u dec)
    (fun {w} rt a => memScalarMatches .ldrsbPos .ldrsbReg w 1 (regZrCode rt) a dec)
    (fun {w} rt u => memUnscaledMatches .ldursb w (regZrCode rt) u dec)
    (fun rt a => memScalarMatches .ldrhPos .ldrhReg .W32 2 (regZrCode rt) a dec)
    (fun rt u => memUnscaledMatches .ldurh .W32 (regZrCode rt) u dec)
    (fun rt a => memScalarMatches .strhPos .strhReg .W32 2 (regZrCode rt) a dec)
    (fun rt u => memUnscaledMatches .sturh .W32 (regZrCode rt) u dec)
    (fun {w} rt a => memScalarMatches .ldrshPos .ldrshReg w 2 (regZrCode rt) a dec)
    (fun {w} rt u => memUnscaledMatches .ldursh w (regZrCode rt) u dec)
    (fun rt src => AddrOrLit.casesOn src
      (fun a => memScalarMatches .ldrswPos .ldrswReg .W64 4 (regZrCode rt) a dec)
      (fun l => dec.op = .ldrswLit ∧ dec.width = .W64 ∧ dec.vals.fget .rt = regZrCode rt ∧
        litTargetMatches (dec.vals.fget .imm19) pc labels poolAddr l))
    (fun rt u => memUnscaledMatches .ldursw .W64 (regZrCode rt) u dec)
    (fun _ _ _ => False)
    (fun {w} rd rn rhs => addSubEMatches .addImm .addExt w (regSpCode rd) (regSpCode rn) rhs dec)
    (fun rd rn sr => shiftRegMatches .addSh false rd rn sr dec)
    (fun {w} rd rn rhs => addSubEMatches .addsImm .addsExt w (regZrCode rd) (regSpCode rn) rhs dec)
    (fun rd rn sr => shiftRegMatches .addsSh false rd rn sr dec)
    (fun {w} rd rn rhs => addSubEMatches .subImm .subExt w (regSpCode rd) (regSpCode rn) rhs dec)
    (fun rd rn sr => shiftRegMatches .subSh false rd rn sr dec)
    (fun {w} rd rn rhs => addSubEMatches .subsImm .subsExt w (regZrCode rd) (regSpCode rn) rhs dec)
    (fun rd rn sr => shiftRegMatches .subsSh false rd rn sr dec)
    (fun _ _ _ => False)
    (fun {w} rd rn rm => bin3 .adcs w (regZrCode rd) (regZrCode rn) (regZrCode rm))
    (fun _ _ _ => False)
    (fun {w} rd rn rm => bin3 .sbcs w (regZrCode rd) (regZrCode rn) (regZrCode rm))
    (fun {w} rd rn rm => bin3 .sdiv w (regZrCode rd) (regZrCode rn) (regZrCode rm))
    (fun {w} rd rn rm => bin3 .udiv w (regZrCode rd) (regZrCode rn) (regZrCode rm))
    (fun {w} rd rn rm ra =>
      mul4 .madd w (regZrCode rd) (regZrCode rn) (regZrCode rm) (regZrCode ra))
    (fun {w} rd rn rm ra =>
      mul4 .msub w (regZrCode rd) (regZrCode rn) (regZrCode rm) (regZrCode ra))
    (fun rd rn rm => bin3 .smulh .W64 (regZrCode rd) (regZrCode rn) (regZrCode rm))
    (fun rd rn rm => bin3 .umulh .W64 (regZrCode rd) (regZrCode rn) (regZrCode rm))
    (fun rd rn rm ra =>
      mul4 .smaddl .W64 (regZrCode rd) (regZrCode rn) (regZrCode rm) (regZrCode ra))
    (fun rd rn rm ra =>
      mul4 .umaddl .W64 (regZrCode rd) (regZrCode rn) (regZrCode rm) (regZrCode ra))
    (fun _ _ _ _ => False) (fun _ _ _ _ => False)
    (fun {w} rd rn c => logI .andImm w (regSpCode rd) (regZrCode rn) c)
    (fun rd rn sr => shiftRegMatches .andSh true rd rn sr dec)
    (fun {w} rd rn c => logI .andsImm w (regZrCode rd) (regZrCode rn) c)
    (fun rd rn sr => shiftRegMatches .andsSh true rd rn sr dec)
    (fun {w} rd rn c => logI .orrImm w (regSpCode rd) (regZrCode rn) c)
    (fun rd rn sr => shiftRegMatches .orrSh true rd rn sr dec)
    (fun rd rn sr => shiftRegMatches .ornSh true rd rn sr dec)
    (fun {w} rd rn c => logI .eorImm w (regSpCode rd) (regZrCode rn) c)
    (fun rd rn sr => shiftRegMatches .eorSh true rd rn sr dec)
    (fun _ _ _ => False) (fun _ _ _ => False) (fun _ _ _ => False) (fun _ _ _ _ => False)
    (fun rd rn immr imms => bfm .sbfm rd rn immr imms)
    (fun rd rn immr imms => bfm .ubfm rd rn immr imms)
    (fun rd rn => un2 .clz rd rn) (fun rd rn => un2 .cls rd rn)
    (fun rd rn => un2 .rbit rd rn) (fun rd rn => un2 .rev rd rn)
    (fun rd rn => un2 .rev16 rd rn) (fun _ _ => False)
    (fun {w} rd rn rm lsb =>
      dec.op = .extr ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
      dec.vals.fget .rn = regZrCode rn ∧ dec.vals.fget .rm = regZrCode rm ∧
      dec.vals.fget .imms = lsb ∧ lsb < w.bits)
    (fun rd c sh => movW .movz rd c sh) (fun rd c sh => movW .movk rd c sh)
    (fun rd c sh => movW .movn rd c sh)
    (fun {w} rd rn rm => bin3 .lslv w (regZrCode rd) (regZrCode rn) (regZrCode rm))
    (fun {w} rd rn rm => bin3 .lsrv w (regZrCode rd) (regZrCode rn) (regZrCode rm))
    (fun {w} rd rn rm => bin3 .asrv w (regZrCode rd) (regZrCode rn) (regZrCode rm))
    (fun {w} rd rn rm => bin3 .rorv w (regZrCode rd) (regZrCode rn) (regZrCode rm))
    (fun rd rn rm cc => csel4 .csel rd rn rm cc) (fun rd rn rm cc => csel4 .csinc rd rn rm cc)
    (fun rd rn rm cc => csel4 .csinv rd rn rm cc) (fun rd rn rm cc => csel4 .csneg rd rn rm cc)
    (fun {w} rn rm nzcv cc =>
      dec.op = .ccmpReg ∧ dec.width = w ∧ dec.vals.fget .rn = regZrCode rn ∧
      dec.vals.fget .rm = regZrCode rm ∧ dec.vals.fget .cond = condCode cc ∧
      dec.vals.fget .nzcv = nzcv ∧ nzcv < 16)
    (fun rn imm5 nzcv cc => ccmpI .ccmpImm rn imm5 nzcv cc)
    (fun _ _ _ _ => False)
    (fun rn imm5 nzcv cc => ccmpI .ccmnImm rn imm5 nzcv cc)
    (fun dst tgt => dec.op = .adr ∧ dec.width = .W64 ∧ dec.vals.fget .rd = regZrCode dst ∧
      adrTargetMatches (dec.vals.fget .immhi) (dec.vals.fget .immlo) pc labels tgt)
    (fun dst tgt => dec.op = .adrp ∧ dec.width = .W64 ∧ dec.vals.fget .rd = regZrCode dst ∧
      adrpTargetMatches (dec.vals.fget .immhi) (dec.vals.fget .immlo) pc labels tgt)
    (fun tgt => dec.op = .b ∧ pcRelTargetMatches 26 (dec.vals.fget .imm26) pc labels tgt)
    (fun cc tgt => dec.op = .bCond ∧ dec.vals.fget .cond = condCode cc ∧
      pcRelTargetMatches 19 (dec.vals.fget .imm19) pc labels tgt)
    (fun tgt => dec.op = .bl ∧ pcRelTargetMatches 26 (dec.vals.fget .imm26) pc labels tgt)
    (fun rn => dec.op = .blr ∧ dec.vals.fget .rn = regZrCode rn)
    (fun rn => dec.op = .br ∧ dec.vals.fget .rn = regZrCode rn)
    (fun rn => dec.op = .ret ∧ dec.vals.fget .rn = regZrCode rn)
    (fun rt tgt => cbz .cbz rt tgt) (fun rt tgt => cbz .cbnz rt tgt)
    (fun rt bit tgt => tbz .tbz rt bit tgt) (fun rt bit tgt => tbz .tbnz rt bit tgt)
    (dec.op = .nop)
    (fun prfop a => memScalarMatches .prfmPos .prfmReg .W64 8 (prefetchOpCode prfop) a dec)
    (fun _ => False) (fun _ => False) False

/-- True iff `ins` does not use 4 KiB page-relative label resolution (`ADRP (.label _)` or
`ADD :lo12:(.label _)`), which is only hardware-sound when `baseAddr % 4096 = 0`. -/
def noPageRelInstr (ins : Instr) : Bool :=
  let isLbl (e : ConstExpr) : Bool :=
    ConstExpr.casesOn e (fun _ => true) (fun _ => false) false
      (fun _ _ => false) (fun _ _ => false) (fun _ => false) (fun _ => false)
  let addOk (rhs : ExtOrImmReg) : Bool :=
    ExtOrImmReg.casesOn rhs (fun _ => true) fun im =>
      ConstExpr.casesOn im.imm (fun _ => true) (fun _ => true) true
        (fun _ _ => true) (fun _ _ => true) (fun _ => true) (fun inner => !isLbl inner)
  @Operation.casesOn (fun _ _ => Bool) ins.operation_size ins.operation
    (fun _ _ => true) (fun _ _ => true) (fun _ _ => true) (fun _ _ => true)
    (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ => true) (fun _ _ => true)
    (fun _ _ => true) (fun _ _ => true) (fun _ _ => true) (fun _ _ => true)
    (fun _ _ => true) (fun _ _ => true) (fun _ _ => true) (fun _ _ => true)
    (fun _ _ => true) (fun _ _ => true) (fun _ _ => true) (fun _ _ => true)
    (fun _ _ _ => true) (fun _ _ rhs => addOk rhs) (fun _ _ _ => true) (fun _ _ _ => true)
    (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ => true)
    (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ => true)
    (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ _ => true)
    (fun _ _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ _ => true)
    (fun _ _ _ _ => true) (fun _ _ _ _ => true) (fun _ _ _ _ => true) (fun _ _ _ => true)
    (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ => true)
    (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ => true)
    (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ _ => true)
    (fun _ _ _ _ => true) (fun _ _ _ _ => true) (fun _ _ => true) (fun _ _ => true)
    (fun _ _ => true) (fun _ _ => true) (fun _ _ => true) (fun _ _ => true)
    (fun _ _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ => true)
    (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ => true)
    (fun _ _ _ _ => true) (fun _ _ _ _ => true) (fun _ _ _ _ => true) (fun _ _ _ _ => true)
    (fun _ _ _ _ => true) (fun _ _ _ _ => true) (fun _ _ _ _ => true) (fun _ _ _ _ => true)
    (fun _ _ => true) (fun _ tgt => !isLbl tgt) (fun _ => true) (fun _ _ => true)
    (fun _ => true) (fun _ => true) (fun _ => true) (fun _ => true)
    (fun _ _ => true) (fun _ _ => true) (fun _ _ _ => true) (fun _ _ _ => true)
    true (fun _ _ => true) (fun _ => true) (fun _ => true) true

/-- True iff directive `d` avoids 4 KiB page-relative label instructions. -/
def noPageRelDir : Directive → Bool :=
  fun d => Kraken.Directive.casesOn d noPageRelInstr (fun _ => true) (fun _ => true)
    (fun _ _ => true) (fun _ _ => true) (fun _ => true) (fun _ => true)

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
  let d := ArmMatchesKraken dec ins pc labels poolAddr
  @Operation.casesOn (fun _ _ => Prop) ins.operation_size ins.operation
    (fun _ _ => d) (fun _ _ => d) (fun _ _ => d) (fun _ _ => d)
    (fun _ _ _ => d) (fun _ _ _ => d) (fun _ _ => d) (fun _ _ => d)
    (fun _ _ => d) (fun _ _ => d) (fun _ _ => d) (fun _ _ => d)
    (fun _ _ => d) (fun _ _ => d) (fun _ _ => d) (fun _ _ => d)
    (fun _ _ => d) (fun _ _ => d) (fun _ _ => d) (fun _ _ => d)
    (fun _ _ _ => d)
    (fun {w} rd rn rhs =>
      addSubEPageMatches .addImm .addExt w (regSpCode rd) (regSpCode rn) rhs dec labels)
    (fun _ _ _ => d) (fun _ _ _ => d) (fun _ _ _ => d) (fun _ _ _ => d)
    (fun _ _ _ => d) (fun _ _ _ => d) (fun _ _ _ => d) (fun _ _ _ => d)
    (fun _ _ _ => d) (fun _ _ _ => d) (fun _ _ _ => d) (fun _ _ _ => d)
    (fun _ _ _ => d) (fun _ _ _ _ => d) (fun _ _ _ _ => d) (fun _ _ _ => d)
    (fun _ _ _ => d) (fun _ _ _ _ => d) (fun _ _ _ _ => d) (fun _ _ _ _ => d)
    (fun _ _ _ _ => d) (fun _ _ _ => d) (fun _ _ _ => d) (fun _ _ _ => d)
    (fun _ _ _ => d) (fun _ _ _ => d) (fun _ _ _ => d) (fun _ _ _ => d)
    (fun _ _ _ => d) (fun _ _ _ => d) (fun _ _ _ => d) (fun _ _ _ => d)
    (fun _ _ _ => d) (fun _ _ _ _ => d) (fun _ _ _ _ => d) (fun _ _ _ _ => d)
    (fun _ _ => d) (fun _ _ => d) (fun _ _ => d) (fun _ _ => d)
    (fun _ _ => d) (fun _ _ => d) (fun _ _ _ _ => d) (fun _ _ _ => d)
    (fun _ _ _ => d) (fun _ _ _ => d) (fun _ _ _ => d) (fun _ _ _ => d)
    (fun _ _ _ => d) (fun _ _ _ => d) (fun _ _ _ _ => d) (fun _ _ _ _ => d)
    (fun _ _ _ _ => d) (fun _ _ _ _ => d) (fun _ _ _ _ => d) (fun _ _ _ _ => d)
    (fun _ _ _ _ => d) (fun _ _ _ _ => d) (fun _ _ => d)
    (fun dst tgt => dec.op = .adrp ∧ dec.width = .W64 ∧ dec.vals.fget .rd = regZrCode dst ∧
      adrpTargetPageMatches (dec.vals.fget .immhi) (dec.vals.fget .immlo) pc labels tgt)
    (fun _ => d) (fun _ _ => d) (fun _ => d) (fun _ => d) (fun _ => d) (fun _ => d)
    (fun _ _ => d) (fun _ _ => d) (fun _ _ _ => d) (fun _ _ _ => d)
    d (fun _ _ => d) (fun _ => d) (fun _ => d) d

theorem armMatchesKraken_to_page {dec : ArmXmlDecoded} {ins : Instr} {pc : Nat}
    {labels : String → Option Nat} {poolAddr : UInt64 → Option Nat}
    (h : ArmMatchesKraken dec ins pc labels poolAddr) :
    ArmMatchesKrakenPage dec ins pc labels poolAddr :=
  @Operation.casesOn
    (fun w op => ArmMatchesKraken dec ⟨w, op⟩ pc labels poolAddr →
      ArmMatchesKrakenPage dec ⟨w, op⟩ pc labels poolAddr)
    ins.operation_size ins.operation
    (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
    (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
    (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
    (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
    (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
    (fun _ _ _ h => h)
    (fun _ _ rhs h => ⟨h.1, h.2.1, h.2.2.1, by
      have h' := h.2.2.2
      cases rhs with
      | ext _ => exact h'
      | imm _ => exact ⟨h'.1, h'.2.1, Or.inl h'.2.2⟩⟩)
    (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
    (fun _ _ h => h) (fun _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ h => h)
    (fun _ tgt h => ⟨h.1, h.2.1, h.2.2.1, by
      have ht := h.2.2.2
      cases tgt with | int64 _ => exact ht | _ => exact False.elim ht⟩)
    (fun _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
    (fun _ _ h => h) (fun _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
    (fun h => h) (fun _ _ h => h) (fun _ h => h) (fun _ h => h) (fun h => h) h

theorem armMatchesKrakenPage_to_plain {dec : ArmXmlDecoded} {ins : Instr} {pc : Nat}
    {labels : String → Option Nat} {poolAddr : UInt64 → Option Nat}
    (hno : noPageRelInstr ins = true)
    (h : ArmMatchesKrakenPage dec ins pc labels poolAddr) :
    ArmMatchesKraken dec ins pc labels poolAddr :=
  @Operation.casesOn
    (fun w op => noPageRelInstr ⟨w, op⟩ = true →
      ArmMatchesKrakenPage dec ⟨w, op⟩ pc labels poolAddr →
      ArmMatchesKraken dec ⟨w, op⟩ pc labels poolAddr)
    ins.operation_size ins.operation
    (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ _ _ h => h)
    (fun _ _ rhs hno h => ⟨h.1, h.2.1, h.2.2.1, by
      have h' := h.2.2.2
      cases rhs with
      | ext _ => exact h'
      | imm im =>
        exact ⟨h'.1, h'.2.1, h'.2.2.elim id fun h2 => False.elim (by
          rcases im with ⟨imm, sh⟩; rcases h2 with ⟨_, _, _, himm, _, _⟩
          dsimp only at himm; rw [himm] at hno; cases hno)⟩⟩)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ tgt hno h => ⟨h.1, h.2.1, h.2.2.1, by
      have ht := h.2.2.2
      cases tgt with | label _ => cases hno | int64 _ => exact ht | _ => exact False.elim ht⟩)
    (fun _ _ h => h) (fun _ _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
    (fun _ _ h => h) (fun _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ h => h) (fun _ _ _ h => h)
    (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h) hno h

end LeanQbe.T.Arm64.AsmV2
