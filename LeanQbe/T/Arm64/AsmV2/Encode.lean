module

public import LeanQbe.T.Asm.CodeBlob
public import LeanQbe.T.Rodata
public import LeanQbe.T.Arm64.AsmV2.ArmMatchesKraken
import Std.Data.HashMap

/-!
# Table-Driven AArch64 Encoder & Minimal 2-Pass Assembler (`Encode`)

Implements:
1. Direct `Kraken.AArch64.Instr` → `(ArmXmlRow, FieldEnv)` selection (`selectEncoding`) and
   table-driven 32-bit packing via `ArmXmlSpec.packWord` (zero `ResolvedInstr` middle AST, zero
   duplicated bit-packing formulas).
2. Local `Arm64CodeBlob` mirror (entry @ byte offset `0`, `0` relocations) and `RelaxChoices`
   layout-hint seam (default = fixed 2-pass layout with `0` NOP insertion; future alignment or
   relaxation passes can supply `padNopsBeforeLabel` without rewriting encoder or proofs).
3. Minimal 2-pass `assembleArm64` / `assembleArm64Fns` with deduplicated 8-byte aligned inline
   literal pools and pure little-endian `ByteArray` emission.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.AsmV2

open Kraken.AArch64

/-! ## 1. Local `Arm64CodeBlob` & `RelaxChoices` Seam -/

/-- AArch64 assembler blob wrapping shared `LeanQbe.T.Asm.CodeBlob` (`entry = offset 0`,
`0` relocs) with literal-pool and label metadata. -/
public structure Arm64CodeBlob where
  core : LeanQbe.T.Asm.CodeBlob
  codeEnd : Nat
  poolStart : Nat
  needPadWord : Bool
  poolEntries : List UInt64
  labels : List (String × Nat)
  deriving Repr, BEq

/-- Underlying assembled bytes of `blob`. -/
public abbrev Arm64CodeBlob.bytes (blob : Arm64CodeBlob) : ByteArray :=
  blob.core.bytes

/-- Domain-separated FNV-1a digest committing to `blob.bytes`. -/
public abbrev Arm64CodeBlob.digest (blob : Arm64CodeBlob) : UInt64 :=
  blob.core.digest

/-- Optional layout/relaxation hint seam (Locked Decision §5.2):
default (`{}`) performs simple fixed 2-pass assembly with `0` NOP padding and `0` relocs. -/
public structure RelaxChoices where
  padNopsBeforeLabel : String → Nat := fun _ => 0

@[expose] public section

/-! ## 2. Little-Endian `ByteArray` Helpers -/

def pushU32LE (bs : ByteArray) (w : BitVec 32) : ByteArray :=
  let n := w.toNat
  let b0 := UInt8.ofNat (n &&& 0xff)
  let b1 := UInt8.ofNat ((n >>> 8) &&& 0xff)
  let b2 := UInt8.ofNat ((n >>> 16) &&& 0xff)
  let b3 := UInt8.ofNat ((n >>> 24) &&& 0xff)
  (((bs.push b0).push b1).push b2).push b3

def pushU64LE (bs : ByteArray) (v : UInt64) : ByteArray :=
  let lo : BitVec 32 := BitVec.ofNat 32 (v.toNat &&& 0xffffffff)
  let hi : BitVec 32 := BitVec.ofNat 32 (v.toNat >>> 32)
  pushU32LE (pushU32LE bs lo) hi

def byteAt (bs : ByteArray) (i : Nat) : Nat :=
  if h : i < bs.size then bs[i].toNat else 0

def readU32LE (bs : ByteArray) (off : Nat) : BitVec 32 :=
  let b0 := byteAt bs off
  let b1 := byteAt bs (off + 1)
  let b2 := byteAt bs (off + 2)
  let b3 := byteAt bs (off + 3)
  BitVec.ofNat 32 (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24))

def readU64LE (bs : ByteArray) (off : Nat) : UInt64 :=
  let lo := readU32LE bs off
  let hi := readU32LE bs (off + 4)
  UInt64.ofNat (lo.toNat ||| (hi.toNat <<< 32))

/-! ## 3. O(1) Arm XML Row Lookup & Operand Checkers -/

def groupForOp : ArmXmlOp → ArmXmlGroup
  | .addImm | .addsImm | .subImm | .subsImm => grpAddSubImm
  | .andImm | .orrImm | .eorImm | .andsImm => grpLogImm
  | .movn | .movz | .movk => grpMoveWide
  | .sbfm | .ubfm | .extr => grpBitfieldExtr
  | .adr | .adrp => grpPcRel
  | .b | .bl | .bCond | .cbz | .cbnz | .tbz | .tbnz | .br | .blr | .ret | .nop => grpBranchSys
  | .ldrLit | .ldrswLit => grpLoadLit
  | .ldp | .ldpPre | .ldpPost | .stp | .stpPre | .stpPost => grpLdStPair
  | .strbPos | .ldrbPos | .ldrsbPos | .strhPos | .ldrhPos | .ldrshPos
  | .strPos | .ldrPos | .ldrswPos | .prfmPos => grpLdStPos
  | .strbReg | .ldrbReg | .ldrsbReg | .strhReg | .ldrhReg | .ldrshReg
  | .strReg | .ldrReg | .ldrswReg | .prfmReg => grpLdStReg
  | .sturb | .ldurb | .ldursb | .sturh | .ldurh | .ldursh | .stur | .ldur | .ldursw =>
    grpLdStUnscaled
  | .addExt | .addsExt | .subExt | .subsExt | .addSh | .addsSh | .subSh | .subsSh => grpAddSubReg
  | .andSh | .orrSh | .ornSh | .eorSh | .andsSh => grpLogShift
  | .adcs | .sbcs => grpAddSubCarry
  | .ccmpReg | .ccmpImm | .ccmnImm => grpCondCmp
  | .csel | .csinc | .csinv | .csneg => grpCondSel
  | .udiv | .sdiv | .lslv | .lsrv | .asrv | .rorv => grpDp2Src
  | .rbit | .rev16 | .rev | .clz | .cls => grpDp1Src
  | .madd | .msub | .smaddl | .umaddl | .smulh | .umulh => grpDp3Src

def findRow (op : ArmXmlOp) (w : RegWidth) : Option ArmXmlRow :=
  (groupForOp op).rows.find? fun r => r.op == op && r.width == w

def emitRow (op : ArmXmlOp) (w : RegWidth) (env : FieldEnv) :
    Except String (ArmXmlRow × FieldEnv) :=
  match findRow op w with
  | some row => .ok (row, env)
  | none => .error "internal error: missing ArmXmlSpec row"

def checkSignedBits (name : String) (bits : Nat) (val : Int) : Except String Nat :=
  let lo : Int := -(Int.ofNat (1 <<< (bits - 1)))
  let hi : Int := Int.ofNat ((1 <<< (bits - 1)) - 1)
  if val < lo || val > hi then
    .error s!"{name}: signed offset {val} out of {bits}-bit range [{lo}, {hi}]"
  else
    .ok (BitVec.ofInt bits val).toNat

def checkWordOffset (name : String) (bits : Nat) (byteDelta : Int) : Except String Nat := do
  if byteDelta % 4 != 0 then
    throw s!"{name}: unaligned byte offset {byteDelta}"
  checkSignedBits name bits (byteDelta / 4)

def resolveTarget (name : String) (bits : Nat)
    (resolveLabel : String → Except String Int) : ConstExpr → Except String Nat
  | .label l => do checkWordOffset name bits (← resolveLabel l)
  | .int64 i => checkWordOffset name bits i.toInt
  | _ => .error s!"{name}: unsupported target ConstExpr"

def resolveAdrTarget (resolveLabel : String → Except String Int) :
    ConstExpr → Except String Nat
  | .label l => do checkSignedBits "ADR" 21 (← resolveLabel l)
  | .int64 i => checkSignedBits "ADR" 21 i.toInt
  | _ => .error "ADR: unsupported target ConstExpr"

def resolveAdrpTarget (resolvePage? : Option (String → Except String (Int × Nat)) := none) :
    ConstExpr → Except String Nat
  | .int64 i => do
    if i.toInt % 4096 != 0 then
      throw s!"ADRP: unaligned page offset {i.toInt}"
    checkSignedBits "ADRP" 21 (i.toInt / 4096)
  | .label l =>
    match resolvePage? with
    | some rp => do
      let (pgDelta, _) ← rp l
      checkSignedBits "ADRP" 21 pgDelta
    | none => .error "ADRP: non-relocated target requires ELF relocation"
  | _ => .error "ADRP: non-relocated target requires ELF relocation"

def resolveUImm (name : String) (lim : Nat) (c : ConstExpr) : Except String Nat := do
  let v ← evalConstInt c
  if v < 0 || v >= Int.ofNat lim then
    throw s!"{name}: immediate {v} out of range [0, {lim - 1}]"
  .ok v.toNat

def resolveAddSubImm12 (resolvePage? : Option (String → Except String (Int × Nat)) := none)
    (shift : ImmShift) : ConstExpr → Except String Nat
  | .lo12 (.label l) =>
    match resolvePage?, shift with
    | some rp, .S0 => do
      let (_, lo12) ← rp l
      if lo12 < 4096 then .ok lo12
      else .error s!"add/sub :lo12: out of range {lo12}"
    | _, _ => resolveUImm "add/sub imm12" 4096 (.lo12 (.label l))
  | c => resolveUImm "add/sub imm12" 4096 c

def resolveLitTarget (resolveLabel : String → Except String Int)
    (resolvePool : ConstExpr → Except String Int) : Literal → Except String Nat
  | .addr { label } => do checkWordOffset "LDR lit" 19 (← resolveLabel label)
  | .pool { expr } => do checkWordOffset "LDR pool" 19 (← resolvePool expr)

/-- Encode Trap #2 `S`-bit for register-offset memory ops (`scale = 1` sets `S = 1` to match
GAS/`llvm-mc` on explicit `#0`). -/
def encodeMemSBit (scale : Nat) (amt : MemExtendAmount) : Except String Nat :=
  match scale, amt with
  | 1, .E0 => .ok 1
  | 2, .E0 => .ok 0
  | 2, .E1 => .ok 1
  | 4, .E0 => .ok 0
  | 4, .E2 => .ok 1
  | 8, .E0 => .ok 0
  | 8, .E3 => .ok 1
  | _, _ => .error s!"mem reg extend amount invalid for scale {scale}"

def selectAddSubE (immOp extOp : ArmXmlOp) (w : RegWidth) (rdCode rnCode : Nat)
    (rhs : ExtOrImmReg)
    (resolvePage? : Option (String → Except String (Int × Nat)) := none) :
    Except String (ArmXmlRow × FieldEnv) :=
  match rhs with
  | .imm { imm, shift } => do
    let imm12 ← resolveAddSubImm12 resolvePage? shift imm
    emitRow immOp w [(.sh, immShiftCode shift), (.imm12, imm12), (.rn, rnCode), (.rd, rdCode)]
  | .ext { reg, ext } => do
    if reg.w != expectedExtRegWidth w ext.type then
      throw "extended register width mismatch"
    emitRow extOp w
      [(.rm, regZrCode reg.reg), (.option, extendTypeCode ext.type),
       (.imm3, extendAmtCode ext.amount), (.rn, rnCode), (.rd, rdCode)]

def selectLogImm (op : ArmXmlOp) (w : RegWidth) (rdCode rnCode : Nat)
    (c : ConstExpr) : Except String (ArmXmlRow × FieldEnv) := do
  let v ← evalConstInt c
  let bv64 := BitVec.ofInt 64 v
  let norm := match w with
    | .W32 => (bv64.setWidth 32).setWidth 64
    | .W64 => bv64
  match encodeLogicalImm w norm with
  | none => throw s!"invalid logical bitmask immediate {norm.toNat}"
  | some (n, immr, imms) =>
    match w with
    | .W32 => emitRow op .W32 [(.immr, immr.toNat), (.imms, imms.toNat),
        (.rn, rnCode), (.rd, rdCode)]
    | .W64 => emitRow op .W64 [(.n, n.toNat), (.immr, immr.toNat), (.imms, imms.toNat),
        (.rn, rnCode), (.rd, rdCode)]

def selectShiftReg (op : ArmXmlOp) (allowRor : Bool) {w : RegWidth}
    (rd rn : RegOrZr w) (sr : ShiftRegExpr w) : Except String (ArmXmlRow × FieldEnv) := do
  if !allowRor && sr.shift == .ROR then
    throw "ROR shift not allowed on Add/Sub"
  let v := sr.amount.toInt
  if v < 0 || v >= Int.ofNat w.bits then
    throw s!"shift amount {v} out of range [0, {w.bits - 1}]"
  emitRow op w [(.shift, shiftTypeCode sr.shift), (.rm, regZrCode sr.reg),
    (.imm6, v.toNat), (.rn, regZrCode rn), (.rd, regZrCode rd)]

def selectMemScalar (posOp regOp : ArmXmlOp) (w : RegWidth) (scale rtCode : Nat)
    (a : AddrExpr) : Except String (ArmXmlRow × FieldEnv) :=
  match a.off with
  | .imm { imm, index := none } => do
    let off ← evalConstInt imm
    let maxOff : Int := Int.ofNat (4095 * scale)
    if off < 0 || off > maxOff || off % Int.ofNat scale != 0 then
      throw s!"mem uimm12 offset {off} invalid for scale {scale}"
    emitRow posOp w [(.imm12, off.toNat / scale), (.rn, regSpCode a.base), (.rt, rtCode)]
  | .imm { index := some _, .. } =>
    .error "pre/post-index addressing not supported"
  | .reg { reg, ext } => do
    if reg.w != expectedMemRegWidth ext.type then
      throw "mem reg index width mismatch for extend type"
    let sBit ← encodeMemSBit scale ext.amount
    emitRow regOp w [(.rm, regZrCode reg.reg), (.option, memExtendTypeCode ext.type),
      (.sBit, sBit), (.rn, regSpCode a.base), (.rt, rtCode)]

def selectMemUnscaled (op : ArmXmlOp) (w : RegWidth) (rtCode : Nat)
    (u : UnscaledAddrExpr) : Except String (ArmXmlRow × FieldEnv) := do
  let off ← evalConstInt u.imm
  let imm9 ← checkSignedBits "unscaled mem offset" 9 off
  emitRow op w [(.imm9, imm9), (.rn, regSpCode u.base), (.rt, rtCode)]

def selectPairMem (isLoad : Bool) (offOp preOp postOp : ArmXmlOp) (w : RegWidth)
    (rt1 rt2 : RegOrZr w) (a : AddrExpr) : Except String (ArmXmlRow × FieldEnv) :=
  match a.off with
  | .imm { imm, index } => do
    let t1 := regZrCode rt1
    let t2 := regZrCode rt2
    let rn := regSpCode a.base
    if isLoad && t1 == t2 then
      throw "LDP: CONSTRAINED UNPREDICTABLE Rt == Rt2"
    if index.isSome && rn != 31 && (t1 == rn || t2 == rn) then
      throw "LDP/STP: CONSTRAINED UNPREDICTABLE writeback base/transfer overlap"
    let off ← evalConstInt imm
    let sc : Nat := if w == .W64 then 8 else 4
    if off % Int.ofNat sc != 0 then
      throw s!"pair offset {off} not aligned to {sc}"
    let imm7 ← checkSignedBits "pair offset" 7 (off / Int.ofNat sc)
    emitRow (pairMemOpForIndex offOp preOp postOp index) w [(.imm7, imm7), (.rt2, t2),
      (.rn, rn), (.rt, t1)]
  | .reg _ => .error "LDP/STP only supports immediate offsets"

/-! ## 4. Direct `Kraken.AArch64.Instr` Table-Driven Encoder -/

/-- Select the exact Arm XML `<regdiagram>` row and field values for `ins`. -/
def selectEncoding (resolveLabel : String → Except String Int)
    (resolvePool : ConstExpr → Except String Int) (ins : Instr)
    (resolvePage? : Option (String → Except String (Int × Nat)) := none) :
    Except String (ArmXmlRow × FieldEnv) :=
  match ins with
  -- Class 1 & Class 4 (`_e`)
  | ⟨w, .ADD_e rd rn rhs⟩ =>
    selectAddSubE .addImm .addExt w (regSpCode rd) (regSpCode rn) rhs resolvePage?
  | ⟨w, .ADDS_e rd rn rhs⟩ => selectAddSubE .addsImm .addsExt w (regZrCode rd) (regSpCode rn) rhs
  | ⟨w, .SUB_e rd rn rhs⟩ => selectAddSubE .subImm .subExt w (regSpCode rd) (regSpCode rn) rhs
  | ⟨w, .SUBS_e rd rn rhs⟩ => selectAddSubE .subsImm .subsExt w (regZrCode rd) (regSpCode rn) rhs
  | ⟨w, .AND_i rd rn c⟩ => selectLogImm .andImm w (regSpCode rd) (regZrCode rn) c
  | ⟨w, .ORR_i rd rn c⟩ => selectLogImm .orrImm w (regSpCode rd) (regZrCode rn) c
  | ⟨w, .EOR_i rd rn c⟩ => selectLogImm .eorImm w (regSpCode rd) (regZrCode rn) c
  | ⟨w, .ANDS_i rd rn c⟩ => selectLogImm .andsImm w (regZrCode rd) (regZrCode rn) c
  | ⟨w, .MOVN rd c sh⟩ => do
    let imm16 ← resolveUImm "MOVN" 65536 c
    emitRow .movn w [(.hw, movShiftCode sh), (.imm16, imm16), (.rd, regZrCode rd)]
  | ⟨w, .MOVZ rd c sh⟩ => do
    let imm16 ← resolveUImm "MOVZ" 65536 c
    emitRow .movz w [(.hw, movShiftCode sh), (.imm16, imm16), (.rd, regZrCode rd)]
  | ⟨w, .MOVK rd c sh⟩ => do
    let imm16 ← resolveUImm "MOVK" 65536 c
    emitRow .movk w [(.hw, movShiftCode sh), (.imm16, imm16), (.rd, regZrCode rd)]
  | ⟨w, .SBFM rd rn immr imms⟩ => do
    if immr >= w.bits || imms >= w.bits then throw "SBFM immr/imms out of range"
    emitRow .sbfm w [(.immr, immr), (.imms, imms), (.rn, regZrCode rn), (.rd, regZrCode rd)]
  | ⟨w, .UBFM rd rn immr imms⟩ => do
    if immr >= w.bits || imms >= w.bits then throw "UBFM immr/imms out of range"
    emitRow .ubfm w [(.immr, immr), (.imms, imms), (.rn, regZrCode rn), (.rd, regZrCode rd)]
  | ⟨w, .EXTR rd rn rm lsb⟩ => do
    if lsb >= w.bits then throw "EXTR lsb out of range"
    emitRow .extr w [(.rm, regZrCode rm), (.imms, lsb), (.rn, regZrCode rn), (.rd, regZrCode rd)]
  | ⟨_, .ADR dst tgt⟩ => do
    let raw ← resolveAdrTarget resolveLabel tgt
    emitRow .adr .W64 [(.immlo, raw % 4), (.immhi, raw / 4), (.rd, regZrCode dst)]
  | ⟨_, .ADRP dst tgt⟩ => do
    let raw ← resolveAdrpTarget resolvePage? tgt
    emitRow .adrp .W64 [(.immlo, raw % 4), (.immhi, raw / 4), (.rd, regZrCode dst)]
  -- Class 2: Branches & system
  | ⟨_, .B tgt⟩ => do emitRow .b .W64 [(.imm26, ← resolveTarget "B" 26 resolveLabel tgt)]
  | ⟨_, .BL tgt⟩ => do emitRow .bl .W64 [(.imm26, ← resolveTarget "BL" 26 resolveLabel tgt)]
  | ⟨_, .B_cond cc tgt⟩ => do
    let imm19 ← resolveTarget "B_cond" 19 resolveLabel tgt
    emitRow .bCond .W64 [(.imm19, imm19), (.cond, condCode cc)]
  | ⟨w, .CBZ rt tgt⟩ => do
    let imm19 ← resolveTarget "CBZ" 19 resolveLabel tgt
    emitRow .cbz w [(.imm19, imm19), (.rt, regZrCode rt)]
  | ⟨w, .CBNZ rt tgt⟩ => do
    let imm19 ← resolveTarget "CBNZ" 19 resolveLabel tgt
    emitRow .cbnz w [(.imm19, imm19), (.rt, regZrCode rt)]
  | ⟨w, .TBZ rt bit tgt⟩ => do
    if bit >= w.bits then throw s!"TBZ bit {bit} >= {w.bits}"
    let imm14 ← resolveTarget "TBZ" 14 resolveLabel tgt
    emitRow .tbz .W64 [(.b5, bit / 32), (.b40, bit % 32), (.imm14, imm14), (.rt, regZrCode rt)]
  | ⟨w, .TBNZ rt bit tgt⟩ => do
    if bit >= w.bits then throw s!"TBNZ bit {bit} >= {w.bits}"
    let imm14 ← resolveTarget "TBNZ" 14 resolveLabel tgt
    emitRow .tbnz .W64 [(.b5, bit / 32), (.b40, bit % 32), (.imm14, imm14), (.rt, regZrCode rt)]
  | ⟨_, .BR rn⟩ => emitRow .br .W64 [(.rn, regZrCode rn)]
  | ⟨_, .BLR rn⟩ => emitRow .blr .W64 [(.rn, regZrCode rn)]
  | ⟨_, .RET rn⟩ => emitRow .ret .W64 [(.rn, regZrCode rn)]
  | ⟨_, .NOP⟩ => emitRow .nop .W64 []
  -- Class 3: Loads & stores
  | ⟨w, .LDR rt (.addr a)⟩ => selectMemScalar .ldrPos .ldrReg w w.bytes (regZrCode rt) a
  | ⟨w, .LDR rt (.lit l)⟩ => do
    let imm19 ← resolveLitTarget resolveLabel resolvePool l
    emitRow .ldrLit w [(.imm19, imm19), (.rt, regZrCode rt)]
  | ⟨w, .STR rt a⟩ => selectMemScalar .strPos .strReg w w.bytes (regZrCode rt) a
  | ⟨w, .LDP rt1 rt2 a⟩ => selectPairMem true .ldp .ldpPre .ldpPost w rt1 rt2 a
  | ⟨w, .STP rt1 rt2 a⟩ => selectPairMem false .stp .stpPre .stpPost w rt1 rt2 a
  | ⟨_, .LDRB rt a⟩ => selectMemScalar .ldrbPos .ldrbReg .W32 1 (regZrCode rt) a
  | ⟨_, .STRB rt a⟩ => selectMemScalar .strbPos .strbReg .W32 1 (regZrCode rt) a
  | ⟨w, .LDRSB rt a⟩ => selectMemScalar .ldrsbPos .ldrsbReg w 1 (regZrCode rt) a
  | ⟨_, .LDRH rt a⟩ => selectMemScalar .ldrhPos .ldrhReg .W32 2 (regZrCode rt) a
  | ⟨_, .STRH rt a⟩ => selectMemScalar .strhPos .strhReg .W32 2 (regZrCode rt) a
  | ⟨w, .LDRSH rt a⟩ => selectMemScalar .ldrshPos .ldrshReg w 2 (regZrCode rt) a
  | ⟨_, .LDRSW rt (.addr a)⟩ => selectMemScalar .ldrswPos .ldrswReg .W64 4 (regZrCode rt) a
  | ⟨_, .LDRSW rt (.lit l)⟩ => do
    let imm19 ← resolveLitTarget resolveLabel resolvePool l
    emitRow .ldrswLit .W64 [(.imm19, imm19), (.rt, regZrCode rt)]
  | ⟨w, .LDUR rt u⟩ => selectMemUnscaled .ldur w (regZrCode rt) u
  | ⟨w, .STUR rt u⟩ => selectMemUnscaled .stur w (regZrCode rt) u
  | ⟨_, .LDURB rt u⟩ => selectMemUnscaled .ldurb .W32 (regZrCode rt) u
  | ⟨_, .STURB rt u⟩ => selectMemUnscaled .sturb .W32 (regZrCode rt) u
  | ⟨w, .LDURSB rt u⟩ => selectMemUnscaled .ldursb w (regZrCode rt) u
  | ⟨_, .LDURH rt u⟩ => selectMemUnscaled .ldurh .W32 (regZrCode rt) u
  | ⟨_, .STURH rt u⟩ => selectMemUnscaled .sturh .W32 (regZrCode rt) u
  | ⟨w, .LDURSH rt u⟩ => selectMemUnscaled .ldursh w (regZrCode rt) u
  | ⟨_, .LDURSW rt u⟩ => selectMemUnscaled .ldursw .W64 (regZrCode rt) u
  -- Class 4 (`_s`) & Class 5 (logical shifted)
  | ⟨_, .ADD_s rd rn sr⟩ => selectShiftReg .addSh false rd rn sr
  | ⟨_, .ADDS_s rd rn sr⟩ => selectShiftReg .addsSh false rd rn sr
  | ⟨_, .SUB_s rd rn sr⟩ => selectShiftReg .subSh false rd rn sr
  | ⟨_, .SUBS_s rd rn sr⟩ => selectShiftReg .subsSh false rd rn sr
  | ⟨_, .AND_s rd rn sr⟩ => selectShiftReg .andSh true rd rn sr
  | ⟨_, .ORR_s rd rn sr⟩ => selectShiftReg .orrSh true rd rn sr
  | ⟨_, .ORN_s rd rn sr⟩ => selectShiftReg .ornSh true rd rn sr
  | ⟨_, .EOR_s rd rn sr⟩ => selectShiftReg .eorSh true rd rn sr
  | ⟨_, .ANDS_s rd rn sr⟩ => selectShiftReg .andsSh true rd rn sr
  -- Class 6: Carry, conditional compare, conditional select
  | ⟨w, .ADCS rd rn rm⟩ =>
    emitRow .adcs w [(.rm, regZrCode rm), (.rn, regZrCode rn), (.rd, regZrCode rd)]
  | ⟨w, .SBCS rd rn rm⟩ =>
    emitRow .sbcs w [(.rm, regZrCode rm), (.rn, regZrCode rn), (.rd, regZrCode rd)]
  | ⟨w, .CCMP_reg rn rm nzcv cc⟩ => do
    if nzcv >= 16 then throw "CCMP_reg nzcv out of range"
    emitRow .ccmpReg w
      [(.rm, regZrCode rm), (.cond, condCode cc), (.rn, regZrCode rn), (.nzcv, nzcv)]
  | ⟨w, .CCMP_imm rn imm5 nzcv cc⟩ => do
    if imm5 >= 32 || nzcv >= 16 then throw "CCMP_imm out of range"
    emitRow .ccmpImm w [(.imm5, imm5), (.cond, condCode cc), (.rn, regZrCode rn), (.nzcv, nzcv)]
  | ⟨w, .CCMN_imm rn imm5 nzcv cc⟩ => do
    if imm5 >= 32 || nzcv >= 16 then throw "CCMN_imm out of range"
    emitRow .ccmnImm w [(.imm5, imm5), (.cond, condCode cc), (.rn, regZrCode rn), (.nzcv, nzcv)]
  | ⟨w, .CSEL rd rn rm cc⟩ =>
    emitRow .csel w
      [(.rm, regZrCode rm), (.cond, condCode cc), (.rn, regZrCode rn), (.rd, regZrCode rd)]
  | ⟨w, .CSINC rd rn rm cc⟩ =>
    emitRow .csinc w
      [(.rm, regZrCode rm), (.cond, condCode cc), (.rn, regZrCode rn), (.rd, regZrCode rd)]
  | ⟨w, .CSINV rd rn rm cc⟩ =>
    emitRow .csinv w
      [(.rm, regZrCode rm), (.cond, condCode cc), (.rn, regZrCode rn), (.rd, regZrCode rd)]
  | ⟨w, .CSNEG rd rn rm cc⟩ =>
    emitRow .csneg w
      [(.rm, regZrCode rm), (.cond, condCode cc), (.rn, regZrCode rn), (.rd, regZrCode rd)]
  -- Class 7: 2-src & 1-src
  | ⟨w, .UDIV rd rn rm⟩ =>
    emitRow .udiv w [(.rm, regZrCode rm), (.rn, regZrCode rn), (.rd, regZrCode rd)]
  | ⟨w, .SDIV rd rn rm⟩ =>
    emitRow .sdiv w [(.rm, regZrCode rm), (.rn, regZrCode rn), (.rd, regZrCode rd)]
  | ⟨w, .LSLV rd rn rm⟩ =>
    emitRow .lslv w [(.rm, regZrCode rm), (.rn, regZrCode rn), (.rd, regZrCode rd)]
  | ⟨w, .LSRV rd rn rm⟩ =>
    emitRow .lsrv w [(.rm, regZrCode rm), (.rn, regZrCode rn), (.rd, regZrCode rd)]
  | ⟨w, .ASRV rd rn rm⟩ =>
    emitRow .asrv w [(.rm, regZrCode rm), (.rn, regZrCode rn), (.rd, regZrCode rd)]
  | ⟨w, .RORV rd rn rm⟩ =>
    emitRow .rorv w [(.rm, regZrCode rm), (.rn, regZrCode rn), (.rd, regZrCode rd)]
  | ⟨w, .RBIT rd rn⟩ => emitRow .rbit w [(.rn, regZrCode rn), (.rd, regZrCode rd)]
  | ⟨w, .REV16 rd rn⟩ => emitRow .rev16 w [(.rn, regZrCode rn), (.rd, regZrCode rd)]
  | ⟨w, .REV rd rn⟩ => emitRow .rev w [(.rn, regZrCode rn), (.rd, regZrCode rd)]
  | ⟨w, .CLZ rd rn⟩ => emitRow .clz w [(.rn, regZrCode rn), (.rd, regZrCode rd)]
  | ⟨w, .CLS rd rn⟩ => emitRow .cls w [(.rn, regZrCode rn), (.rd, regZrCode rd)]
  -- Class 8: 3-src multiply
  | ⟨w, .MADD rd rn rm ra⟩ =>
    emitRow .madd w
      [(.rm, regZrCode rm), (.ra, regZrCode ra), (.rn, regZrCode rn), (.rd, regZrCode rd)]
  | ⟨w, .MSUB rd rn rm ra⟩ =>
    emitRow .msub w
      [(.rm, regZrCode rm), (.ra, regZrCode ra), (.rn, regZrCode rn), (.rd, regZrCode rd)]
  | ⟨_, .SMADDL rd rn rm ra⟩ =>
    emitRow .smaddl .W64
      [(.rm, regZrCode rm), (.ra, regZrCode ra), (.rn, regZrCode rn), (.rd, regZrCode rd)]
  | ⟨_, .UMADDL rd rn rm ra⟩ =>
    emitRow .umaddl .W64
      [(.rm, regZrCode rm), (.ra, regZrCode ra), (.rn, regZrCode rn), (.rd, regZrCode rd)]
  | ⟨_, .SMULH rd rn rm⟩ =>
    emitRow .smulh .W64 [(.rm, regZrCode rm), (.rn, regZrCode rn), (.rd, regZrCode rd)]
  | ⟨_, .UMULH rd rn rm⟩ =>
    emitRow .umulh .W64 [(.rm, regZrCode rm), (.rn, regZrCode rn), (.rd, regZrCode rd)]
  | ⟨_, .PRFM prfop a⟩ =>
    selectMemScalar .prfmPos .prfmReg .W64 8 (prefetchOpCode prfop) a
  | _ => .error "unsupported Kraken.AArch64 operation in Arm64 AsmV2"

/-- Encode one `Kraken.AArch64.Instr` directly into its 32-bit machine word via `ArmXmlSpec`. -/
def encodeInstr (resolveLabel : String → Except String Int)
    (resolvePool : ConstExpr → Except String Int) (ins : Instr)
    (resolvePage? : Option (String → Except String (Int × Nat)) := none) :
    Except String (BitVec 32) := do
  let (row, env) ← selectEncoding resolveLabel resolvePool ins resolvePage?
  .ok (packWord row env)

/-! ## 5. Minimal 2-Pass Assembler (`assembleArm64`) -/

def isPoolLoad : Instr → Option ConstExpr
  | ⟨_, .LDR _ (.lit (.pool { expr }))⟩ => some expr
  | ⟨_, .LDRSW _ (.lit (.pool { expr }))⟩ => some expr
  | _ => none

def nopWord : BitVec 32 := 0xd503201f#32

def pushNops (n : Nat) (buf : ByteArray) : ByteArray :=
  match n with
  | 0 => buf
  | k + 1 => pushNops k (pushU32LE buf nopWord)

def emitPool (vals : List UInt64) (buf : ByteArray) : ByteArray :=
  match vals with
  | [] => buf
  | v :: rest => emitPool rest (pushU64LE buf v)

structure Pass1State where
  pc : Nat := 0
  labelsMap : Std.HashMap String Nat := {}
  labelsRev : List (String × Nat) := []
  poolMap : Std.HashMap UInt64 Nat := {}
  poolVals : Array UInt64 := #[]

def pass1Aux (choices : RelaxChoices) :
    List Directive → Pass1State → Except String Pass1State
  | [], st => .ok st
  | d :: rest, st =>
    match d with
    | .label l =>
      if l.isEmpty then .error "assembleArm64: empty label name"
      else if st.labelsMap.contains l then .error s!"assembleArm64: duplicate label '{l}'"
      else
        let pad := choices.padNopsBeforeLabel l
        let pc' := st.pc + 4 * pad
        pass1Aux choices rest {
          st with
          pc := pc'
          labelsMap := st.labelsMap.insert l pc'
          labelsRev := (l, pc') :: st.labelsRev
        }
    | .instr ins =>
      match isPoolLoad ins with
      | some expr => do
        let v ← evalConstInt expr
        let u := UInt64.ofBitVec (BitVec.ofInt 64 v)
        let st' :=
          if st.poolMap.contains u then { st with pc := st.pc + 4 }
          else
            let idx := st.poolVals.size
            { st with
              pc := st.pc + 4
              poolMap := st.poolMap.insert u idx
              poolVals := st.poolVals.push u }
        pass1Aux choices rest st'
      | none => pass1Aux choices rest { st with pc := st.pc + 4 }
    | .byteArray _ => .error "assembleArm64: .byteArray directive not supported"
    | .word _ _ => .error "assembleArm64: .word directive not supported"
    | .align _ _ | .nop _ | .nops _ =>
      .error "assembleArm64: pseudo directive not supported"

def pass2Aux (choices : RelaxChoices)
    (resolveLabelAt : Nat → String → Except String Int)
    (resolvePoolAt : Nat → ConstExpr → Except String Int)
    (dirs : List Directive) (curPc : Nat) (buf : ByteArray)
    (resolvePageAt? : Option (Nat → String → Except String (Int × Nat)) := none) :
    Except String (Nat × ByteArray) :=
  match dirs with
  | [] => .ok (curPc, buf)
  | d :: rest =>
    match d with
    | .label l =>
      let pad := choices.padNopsBeforeLabel l
      pass2Aux choices resolveLabelAt resolvePoolAt rest (curPc + 4 * pad) (pushNops pad buf)
        resolvePageAt?
    | .instr ins => do
      let word ← encodeInstr (resolveLabelAt curPc) (resolvePoolAt curPc) ins
        (resolvePageAt?.map fun f => f curPc)
      pass2Aux choices resolveLabelAt resolvePoolAt rest (curPc + 4) (pushU32LE buf word)
        resolvePageAt?
    | .byteArray _ => .error "assembleArm64: .byteArray directive not supported"
    | .word _ _ => .error "assembleArm64: .word directive not supported"
    | .align _ _ | .nop _ | .nops _ =>
      .error "assembleArm64: pseudo directive not supported"

/-- Minimal 2-pass AArch64 assembler producing a relocation-free `Arm64CodeBlob` (entry @ offset
`0`, deduplicated 8-byte aligned literal pool, parameterized by `RelaxChoices`). -/
def assembleArm64 (dirs : List Directive) (choices : RelaxChoices := {}) :
    Except String Arm64CodeBlob := do
  let st ← pass1Aux choices dirs {}
  let codeEnd := st.pc
  let hasPool := !st.poolVals.isEmpty
  let needPadWord := hasPool && (codeEnd % 8 != 0)
  let poolStart := if needPadWord then codeEnd + 4 else codeEnd
  let resolveLabelAt : Nat → String → Except String Int := fun insPc sym =>
    match st.labelsMap.get? sym with
    | some tgtPc => .ok ((tgtPc : Int) - (insPc : Int))
    | none => .error s!"assembleArm64: undefined branch target '{sym}'"
  let resolvePoolAt : Nat → ConstExpr → Except String Int := fun insPc expr => do
    let v ← evalConstInt expr
    let u := UInt64.ofBitVec (BitVec.ofInt 64 v)
    match st.poolMap.get? u with
    | none => throw "assembleArm64: internal missing literal pool entry"
    | some slot =>
      if h : slot < st.poolVals.size then
        if st.poolVals[slot] == u then
          .ok ((Int.ofNat (poolStart + slot * 8)) - (Int.ofNat insPc))
        else throw "assembleArm64: internal literal pool value mismatch"
      else throw "assembleArm64: internal literal pool slot out of bounds"
  let (endPc, codeBuf) ← pass2Aux choices resolveLabelAt resolvePoolAt dirs 0 ByteArray.empty
  if endPc != codeEnd || codeBuf.size != codeEnd then
    throw "assembleArm64: internal Pass 1 / Pass 2 size mismatch"
  let padBuf := if needPadWord then pushU32LE codeBuf 0#32 else codeBuf
  let bytes := emitPool st.poolVals.toList padBuf
  .ok {
    core := LeanQbe.T.Asm.CodeBlob.mkChecked .aarch64 bytes
    codeEnd
    poolStart
    needPadWord
    poolEntries := st.poolVals.toList
    labels := st.labelsRev.reverse
  }

/-- Flatten named function directive lists with the first function placed at byte offset `0`. -/
def flattenFnDirs (fns : List (String × List Directive)) : List Directive :=
  fns.foldr (init := []) fun (nm, ds) acc =>
    let body := match ds with
      | .label l :: _ => if l == nm then ds else .label nm :: ds
      | _ => .label nm :: ds
    body ++ acc

/-- Assemble a closed module of named AArch64 functions into an `Arm64CodeBlob` (first function
at offset `0`, `0` relocations). -/
def assembleArm64Fns (fns : List (String × List Directive)) (choices : RelaxChoices := {}) :
    Except String Arm64CodeBlob :=
  assembleArm64 (flattenFnDirs fns) choices

/-- Assembled AArch64 NX `[code | pool | pad | .rodata]` blob with 4 KiB page-relative
`ADRP + ADD :lo12:` resolution and optional `.data.rel.ro` relocations in `roRelocs`. -/
structure Arm64RoBlob where
  core : LeanQbe.T.Asm.CodeBlob
  codeEnd : Nat
  poolStart : Nat
  needPadWord : Bool
  poolEntries : List UInt64
  roStart : Nat
  roBytes : ByteArray
  codeLabels : List (String × Nat)
  roEntries : List (String × Nat × Nat × Nat)
  allLabels : List (String × Nat)
  roRelocs : List LeanQbe.T.RoReloc := []

def Arm64RoBlob.bytes (b : Arm64RoBlob) : ByteArray := b.core.bytes

/-- Minimal 2-pass AArch64 assembler with contiguous `.rodata` tail (`ADRP + ADD :lo12:` resolved
against `baseAddr % 4096 = 0`). When `allowRelocs = false`, rejects `.fnPtr`/`.roPtr` entries. -/
def assembleArm64RoCore (allowRelocs : Bool) (dirs : List Directive)
    (rodata : List LeanQbe.T.RodataDef) (choices : RelaxChoices := {}) :
    Except String Arm64RoBlob := do
  let packed ←
    if allowRelocs then LeanQbe.T.packRodataImage rodata
    else LeanQbe.T.packRodataImageNoRelocs rodata
  let st ← pass1Aux choices dirs {}
  let codeEnd := st.pc
  let hasPool := !st.poolVals.isEmpty
  let needPadWord := hasPool && (codeEnd % 8 != 0)
  let poolStart := if needPadWord then codeEnd + 4 else codeEnd
  let poolEnd := poolStart + 8 * st.poolVals.size
  let roAlign := max 8 packed.maxAlign
  let roStart := LeanQbe.T.alignUp poolEnd roAlign
  let roEntries := packed.entries.map fun e => (e.name, roStart + e.offset, e.size, e.align)
  let roLabels := packed.entries.map fun e => (e.name, roStart + e.offset)
  if roLabels.any (fun p => st.labelsMap.contains p.1) then
    throw "assembleArm64Ro: .rodata label collides with .text label"
  let allLabelsMap := roLabels.foldl (fun m p => m.insert p.1 p.2) st.labelsMap
  let allLabels := st.labelsRev.reverse ++ roLabels
  let resolveLabelAt : Nat → String → Except String Int := fun insPc sym =>
    match allLabelsMap.get? sym with
    | some tgtPc => .ok ((tgtPc : Int) - (insPc : Int))
    | none => .error s!"assembleArm64Ro: undefined branch target '{sym}'"
  let resolvePoolAt : Nat → ConstExpr → Except String Int := fun insPc expr => do
    let v ← evalConstInt expr
    let u := UInt64.ofBitVec (BitVec.ofInt 64 v)
    match st.poolMap.get? u with
    | none => throw "assembleArm64Ro: internal missing literal pool entry"
    | some slot =>
      if h : slot < st.poolVals.size then
        if st.poolVals[slot] == u then
          .ok ((Int.ofNat (poolStart + slot * 8)) - (Int.ofNat insPc))
        else throw "assembleArm64Ro: internal literal pool value mismatch"
      else throw "assembleArm64Ro: internal literal pool slot out of bounds"
  let resolvePageAt : Nat → String → Except String (Int × Nat) := fun insPc sym =>
    match allLabelsMap.get? sym with
    | some tgtPc => .ok (Int.ofNat (tgtPc / 4096) - Int.ofNat (insPc / 4096), tgtPc % 4096)
    | none => .error s!"assembleArm64Ro: undefined page target '{sym}'"
  let (endPc, codeBuf) ← pass2Aux choices resolveLabelAt resolvePoolAt dirs 0 ByteArray.empty
    (some resolvePageAt)
  if endPc != codeEnd || codeBuf.size != codeEnd then
    throw "assembleArm64Ro: internal Pass 1 / Pass 2 size mismatch"
  let padBuf := if needPadWord then pushU32LE codeBuf 0#32 else codeBuf
  let poolBuf := emitPool st.poolVals.toList padBuf
  let roPad := roStart - poolEnd
  let bytes := LeanQbe.T.appendZeroBytes poolBuf roPad ++ packed.bytes
  .ok {
    core := LeanQbe.T.Asm.CodeBlob.mkChecked .aarch64 bytes
    codeEnd
    poolStart
    needPadWord
    poolEntries := st.poolVals.toList
    roStart
    roBytes := packed.bytes
    codeLabels := st.labelsRev.reverse
    roEntries
    allLabels
    roRelocs := packed.relocs
  }

/-- Minimal 2-pass AArch64 assembler with contiguous relocation-free `.rodata` tail
(`ADRP + ADD :lo12:` resolved against `baseAddr % 4096 = 0`). Fails closed on relocations. -/
def assembleArm64Ro (dirs : List Directive) (rodata : List LeanQbe.T.RodataDef)
    (choices : RelaxChoices := {}) : Except String Arm64RoBlob :=
  assembleArm64RoCore false dirs rodata choices

/-- Minimal 2-pass AArch64 assembler with contiguous `.rodata`/`.data.rel.ro` tail
(`ADRP + ADD :lo12:` resolved against `baseAddr % 4096 = 0`). -/
def assembleArm64RoReloc (dirs : List Directive) (rodata : List LeanQbe.T.RodataDef)
    (choices : RelaxChoices := {}) : Except String Arm64RoBlob :=
  assembleArm64RoCore true dirs rodata choices

theorem assembleArm64Ro_rejects_relocs (dirs : List Directive)
    (rodata : List LeanQbe.T.RodataDef) (choices : RelaxChoices := {})
    (h : rodata.any LeanQbe.T.RodataDef.hasRelocs = true) :
    (assembleArm64Ro dirs rodata choices).isOk = false := by
  unfold assembleArm64Ro assembleArm64RoCore LeanQbe.T.packRodataImageNoRelocs
  simp only [h, ↓reduceIte, bind, Except.bind]; rfl

end

end LeanQbe.T.Arm64.AsmV2
