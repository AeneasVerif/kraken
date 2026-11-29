module

public import LeanQbe.T.Arm64.Asm.Resolved

/-!
# AArch64 M0 Structured 8-Class 32-Bit Decoder

Decodes a 32-bit little-endian AArch64 machine word (`BitVec 32`) into `Option ResolvedInstr`
across the 8 disjoint top-level encoding families covering all 68 codegen-reachable plus 3
frame/align (`BLR`, `BR`, `NOP`) constructors.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Arm64.Asm

@[inline] def field (word : BitVec 32) (lo len : Nat) : BitVec len :=
  word.extractLsb' lo len

/-! ## Class 1: Data Processing — Immediate (`[28:26] = 100`) -/

def decodeClass1 (word : BitVec 32) : Option ResolvedInstr :=
  let w := decWidth (field word 31 1)
  let rd5 := field word 0 5
  let rn5 := field word 5 5
  match (field word 23 6).toNat with
  | 0b100010 =>
    let op := field word 30 1
    let s := field word 29 1
    let sh := decImmShift (field word 22 1)
    let imm12 := field word 10 12
    match op.toNat, s.toNat with
    | 0, 0 => some (.addImm w (decRegOrSp w rd5) (decRegOrSp w rn5) imm12 sh)
    | 0, 1 => some (.addsImm w (decRegOrZr w rd5) (decRegOrSp w rn5) imm12 sh)
    | 1, 0 => some (.subImm w (decRegOrSp w rd5) (decRegOrSp w rn5) imm12 sh)
    | 1, 1 => some (.subsImm w (decRegOrZr w rd5) (decRegOrSp w rn5) imm12 sh)
    | _, _ => none
  | 0b100100 =>
    let opc := field word 29 2
    let n := field word 22 1
    let immr := field word 16 6
    let imms := field word 10 6
    match decodeBitMask w n immr imms with
    | none => none
    | some imm =>
      match opc.toNat with
      | 0 => some (.andImm w (decRegOrSp w rd5) (decRegOrZr w rn5) imm)
      | 1 => some (.orrImm w (decRegOrSp w rd5) (decRegOrZr w rn5) imm)
      | 2 => some (.eorImm w (decRegOrSp w rd5) (decRegOrZr w rn5) imm)
      | 3 => some (.andsImm w (decRegOrZr w rd5) (decRegOrZr w rn5) imm)
      | _ => none
  | 0b100101 =>
    let opc := field word 29 2
    let hw := field word 21 2
    let imm16 := field word 5 16
    match decMovShift w hw with
    | none => none
    | some sh =>
      match opc.toNat with
      | 0 => some (.movn w (decRegOrZr w rd5) imm16 sh)
      | 2 => some (.movz w (decRegOrZr w rd5) imm16 sh)
      | 3 => some (.movk w (decRegOrZr w rd5) imm16 sh)
      | _ => none
  | 0b100110 =>
    let opc := field word 29 2
    let n := field word 22 1
    let immr := field word 16 6
    let imms := field word 10 6
    if n != field word 31 1 then none
    else if w == .W32 && (immr.toNat >= 32 || imms.toNat >= 32) then none
    else match opc.toNat with
      | 0 => some (.sbfm w (decRegOrZr w rd5) (decRegOrZr w rn5) immr imms)
      | 2 => some (.ubfm w (decRegOrZr w rd5) (decRegOrZr w rn5) immr imms)
      | _ => none
  | 0b100111 =>
    let opc := field word 29 2
    let n := field word 22 1
    let o0 := field word 21 1
    let rm5 := field word 16 5
    let lsb := field word 10 6
    if opc != 0#2 || n != field word 31 1 || o0 != 0#1 then none
    else if w == .W32 && lsb.toNat >= 32 then none
    else some (.extr w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5) lsb)
  | _ => none

/-! ## Class 2: Branches & System (`[28:26] = 101`) -/

def decodeClass2 (word : BitVec 32) : Option ResolvedInstr :=
  match (field word 29 2).toNat with
  | 0 =>
    let imm26 := field word 0 26
    if field word 31 1 == 0#1 then some (.b imm26) else some (.bl imm26)
  | 1 =>
    let rt5 := field word 0 5
    if field word 25 1 == 0#1 then
      let w := decWidth (field word 31 1)
      let imm19 := field word 5 19
      if field word 24 1 == 0#1 then some (.cbz w (decRegOrZr w rt5) imm19)
      else some (.cbnz w (decRegOrZr w rt5) imm19)
    else
      let b5 := field word 31 1
      let b40 := field word 19 5
      let bit : BitVec 6 := b5 ++ b40
      let w := decWidth b5
      let imm14 := field word 5 14
      if field word 24 1 == 0#1 then some (.tbz w (decRegOrZr w rt5) bit imm14)
      else some (.tbnz w (decRegOrZr w rt5) bit imm14)
  | 2 =>
    if field word 31 1 == 0#1 then
      if field word 24 2 != 0#2 || field word 4 1 != 0#1 then none
      else some (.bCond (decCond (field word 0 4)) (field word 5 19))
    else if word == 0xd503201f#32 then
      some .nop
    else if field word 25 1 == 1#1 && field word 10 11 == 0b11111000000#11 &&
        field word 0 5 == 0#5 then
      let rn := decRegOrZr .W64 (field word 5 5)
      match (field word 21 4).toNat with
      | 0 => some (.br rn)
      | 1 => some (.blr rn)
      | 2 => some (.ret rn)
      | _ => none
    else none
  | _ => none

/-! ## Class 3: Loads / Stores (`[27] = 1, [25] = 0`) -/

def decodeScalarMem (size opc : BitVec 2) (rt5 : BitVec 5)
    (addr : ResolvedMemAddr) : Option ResolvedInstr :=
  match size.toNat, opc.toNat with
  | 0, 0 => some (.strb (decRegOrZr .W32 rt5) addr)
  | 0, 1 => some (.ldrb (decRegOrZr .W32 rt5) addr)
  | 0, 2 => some (.ldrsb .W64 (decRegOrZr .W64 rt5) addr)
  | 0, 3 => some (.ldrsb .W32 (decRegOrZr .W32 rt5) addr)
  | 1, 0 => some (.strh (decRegOrZr .W32 rt5) addr)
  | 1, 1 => some (.ldrh (decRegOrZr .W32 rt5) addr)
  | 1, 2 => some (.ldrsh .W64 (decRegOrZr .W64 rt5) addr)
  | 1, 3 => some (.ldrsh .W32 (decRegOrZr .W32 rt5) addr)
  | 2, 0 => some (.str .W32 (decRegOrZr .W32 rt5) addr)
  | 2, 1 => some (.ldr .W32 (decRegOrZr .W32 rt5) (.addr addr))
  | 2, 2 => some (.ldrsw (decRegOrZr .W64 rt5) (.addr addr))
  | 3, 0 => some (.str .W64 (decRegOrZr .W64 rt5) addr)
  | 3, 1 => some (.ldr .W64 (decRegOrZr .W64 rt5) (.addr addr))
  | _, _ => none

def scaleOfMemSize (size : BitVec 2) : Nat :=
  match size.toNat with
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | _ => 8

def decodeClass3 (word : BitVec 32) : Option ResolvedInstr :=
  let rt5 := field word 0 5
  let rn5 := field word 5 5
  match (field word 24 6).toNat with
  | 0b011000 =>
    let opc := field word 30 2
    let imm19 := field word 5 19
    match opc.toNat with
    | 0 => some (.ldr .W32 (decRegOrZr .W32 rt5) (.lit imm19))
    | 1 => some (.ldr .W64 (decRegOrZr .W64 rt5) (.lit imm19))
    | 2 => some (.ldrsw (decRegOrZr .W64 rt5) (.lit imm19))
    | _ => none
  | 0b101001 =>
    if field word 23 1 != 0#1 then none
    else
      let opc := field word 30 2
      let l := field word 22 1
      let imm7 := field word 15 7
      let rt2 := field word 10 5
      let wOpt : Option RegWidth := match opc.toNat with
        | 0 => some .W32 | 2 => some .W64 | _ => none
      match wOpt with
      | none => none
      | some w =>
        let r1 := decRegOrZr w rt5
        let r2 := decRegOrZr w rt2
        let base := decRegOrSp .W64 rn5
        if l == 1#1 then some (.ldp w r1 r2 base imm7) else some (.stp w r1 r2 base imm7)
  | 0b111001 =>
    let size := field word 30 2
    let opc := field word 22 2
    let imm12 := field word 10 12
    decodeScalarMem size opc rt5 { base := decRegOrSp .W64 rn5, off := .uimm12 imm12 }
  | 0b111000 =>
    if field word 21 1 != 1#1 || field word 10 2 != 0b10#2 then none
    else
      let size := field word 30 2
      let opc := field word 22 2
      let rm5 := field word 16 5
      match decMemExtendType (field word 13 3) with
      | none => none
      | some extTy =>
        let amt := decMemExtendAmount (scaleOfMemSize size) (field word 12 1)
        let addr : ResolvedMemAddr :=
          { base := decRegOrSp .W64 rn5
            off := .reg (decXRegOrZr rm5) { type := extTy, amount := amt } }
        decodeScalarMem size opc rt5 addr
  | _ => none

/-! ## Class 4: Data Processing — Register Add/Sub (`[28:24] = 01011`) -/

def decodeClass4 (word : BitVec 32) : Option ResolvedInstr :=
  let w := decWidth (field word 31 1)
  let op := field word 30 1
  let s := field word 29 1
  let rm5 := field word 16 5
  let rn5 := field word 5 5
  let rd5 := field word 0 5
  if field word 21 1 == 1#1 then
    if field word 22 2 != 0#2 then none
    else match decExtendAmount (field word 10 3) with
      | none => none
      | some amt =>
        let ext : Extend := { type := decExtendType (field word 13 3), amount := amt }
        let rm := decXRegOrZr rm5
        match op.toNat, s.toNat with
        | 0, 0 => some (.addExt w (decRegOrSp w rd5) (decRegOrSp w rn5) rm ext)
        | 0, 1 => some (.addsExt w (decRegOrZr w rd5) (decRegOrSp w rn5) rm ext)
        | 1, 0 => some (.subExt w (decRegOrSp w rd5) (decRegOrSp w rn5) rm ext)
        | 1, 1 => some (.subsExt w (decRegOrZr w rd5) (decRegOrSp w rn5) rm ext)
        | _, _ => none
  else
    let shBits := field word 22 2
    let amt := field word 10 6
    if shBits == 3#2 then none
    else if w == .W32 && amt.toNat >= 32 then none
    else
      let sh := decShiftType shBits
      let rd := decRegOrZr w rd5
      let rn := decRegOrZr w rn5
      let rm := decRegOrZr w rm5
      match op.toNat, s.toNat with
      | 0, 0 => some (.addSh w rd rn rm sh amt)
      | 0, 1 => some (.addsSh w rd rn rm sh amt)
      | 1, 0 => some (.subSh w rd rn rm sh amt)
      | 1, 1 => some (.subsSh w rd rn rm sh amt)
      | _, _ => none

/-! ## Class 5: Data Processing — Register Logical (`[28:24] = 01010`) -/

def decodeClass5 (word : BitVec 32) : Option ResolvedInstr :=
  let w := decWidth (field word 31 1)
  let opc := field word 29 2
  let sh := decShiftType (field word 22 2)
  let n := field word 21 1
  let rm := decRegOrZr w (field word 16 5)
  let amt := field word 10 6
  let rn := decRegOrZr w (field word 5 5)
  let rd := decRegOrZr w (field word 0 5)
  if w == .W32 && amt.toNat >= 32 then none
  else match opc.toNat, n.toNat with
    | 0, 0 => some (.andSh w rd rn rm sh amt)
    | 1, 0 => some (.orrSh w rd rn rm sh amt)
    | 1, 1 => some (.ornSh w rd rn rm sh amt)
    | 2, 0 => some (.eorSh w rd rn rm sh amt)
    | 3, 0 => some (.andsSh w rd rn rm sh amt)
    | _, _ => none

/-! ## Class 6: Carry, Conditional Compare, Conditional Select (`[28:24] = 11010`) -/

def decodeClass6 (word : BitVec 32) : Option ResolvedInstr :=
  let w := decWidth (field word 31 1)
  let op := field word 30 1
  let s := field word 29 1
  let rm5 := field word 16 5
  let rn5 := field word 5 5
  let rd5 := field word 0 5
  match (field word 21 3).toNat with
  | 0 =>
    if s != 1#1 || field word 10 6 != 0#6 then none
    else
      let rd := decRegOrZr w rd5
      let rn := decRegOrZr w rn5
      let rm := decRegOrZr w rm5
      if op == 0#1 then some (.adcs w rd rn rm) else some (.sbcs w rd rn rm)
  | 2 =>
    if s != 1#1 || field word 10 1 != 0#1 || field word 4 1 != 0#1 then none
    else
      let isImm := field word 11 1
      let cc := decCond (field word 12 4)
      let rn := decRegOrZr w rn5
      let nzcv := field word 0 4
      if isImm == 0#1 then
        if op == 1#1 then some (.ccmpReg w rn (decRegOrZr w rm5) nzcv cc) else none
      else
        if op == 1#1 then some (.ccmpImm w rn rm5 nzcv cc)
        else some (.ccmnImm w rn rm5 nzcv cc)
  | 4 =>
    if s != 0#1 || field word 11 1 != 0#1 then none
    else
      let o2 := field word 10 1
      let cc := decCond (field word 12 4)
      let rd := decRegOrZr w rd5
      let rn := decRegOrZr w rn5
      let rm := decRegOrZr w rm5
      match op.toNat, o2.toNat with
      | 0, 0 => some (.csel w rd rn rm cc)
      | 0, 1 => some (.csinc w rd rn rm cc)
      | 1, 0 => some (.csinv w rd rn rm cc)
      | 1, 1 => some (.csneg w rd rn rm cc)
      | _, _ => none
  | _ => none

/-! ## Class 7: Data Processing 2-Source & 1-Source (`[28:21] = 11010110`) -/

def decodeClass7 (word : BitVec 32) : Option ResolvedInstr :=
  let w := decWidth (field word 31 1)
  let s2 := field word 29 2
  let rm5 := field word 16 5
  let opcode := field word 10 6
  let rn5 := field word 5 5
  let rd5 := field word 0 5
  let rn := decRegOrZr w rn5
  let rd := decRegOrZr w rd5
  match s2.toNat with
  | 0 =>
    let rm := decRegOrZr w rm5
    match opcode.toNat with
    | 2 => some (.udiv w rd rn rm)
    | 3 => some (.sdiv w rd rn rm)
    | 8 => some (.lslv w rd rn rm)
    | 9 => some (.lsrv w rd rn rm)
    | 10 => some (.asrv w rd rn rm)
    | 11 => some (.rorv w rd rn rm)
    | _ => none
  | 2 =>
    if rm5 != 0#5 then none
    else match opcode.toNat with
      | 0 => some (.rbit w rd rn)
      | 1 => some (.rev16 w rd rn)
      | 2 =>
        if w == .W32 then some (.rev .W32 (decRegOrZr .W32 rd5) (decRegOrZr .W32 rn5)) else none
      | 3 =>
        if w == .W64 then some (.rev .W64 (decRegOrZr .W64 rd5) (decRegOrZr .W64 rn5)) else none
      | 4 => some (.clz w rd rn)
      | 5 => some (.cls w rd rn)
      | _ => none
  | _ => none

/-! ## Class 8: Data Processing 3-Source Multiply (`[28:24] = 11011`) -/

def decodeClass8 (word : BitVec 32) : Option ResolvedInstr :=
  if field word 29 2 != 0#2 then none
  else
    let sf := field word 31 1
    let w := decWidth sf
    let op31 := field word 21 3
    let rm5 := field word 16 5
    let o0 := field word 15 1
    let ra5 := field word 10 5
    let rn5 := field word 5 5
    let rd5 := field word 0 5
    match sf.toNat, op31.toNat, o0.toNat with
    | _, 0, 0 =>
      some (.madd w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5) (decRegOrZr w ra5))
    | _, 0, 1 =>
      some (.msub w (decRegOrZr w rd5) (decRegOrZr w rn5) (decRegOrZr w rm5) (decRegOrZr w ra5))
    | 1, 1, 0 =>
      some (.smaddl (decRegOrZr .W64 rd5) (decRegOrZr .W32 rn5)
        (decRegOrZr .W32 rm5) (decRegOrZr .W64 ra5))
    | 1, 5, 0 =>
      some (.umaddl (decRegOrZr .W64 rd5) (decRegOrZr .W32 rn5)
        (decRegOrZr .W32 rm5) (decRegOrZr .W64 ra5))
    | 1, 2, 0 =>
      if ra5 == 31#5 then
        some (.smulh (decRegOrZr .W64 rd5) (decRegOrZr .W64 rn5) (decRegOrZr .W64 rm5))
      else none
    | 1, 6, 0 =>
      if ra5 == 31#5 then
        some (.umulh (decRegOrZr .W64 rd5) (decRegOrZr .W64 rn5) (decRegOrZr .W64 rm5))
      else none
    | _, _, _ => none

/-- Top-level 8-class decoder from a 32-bit little-endian AArch64 machine word. -/
def decode (word : BitVec 32) : Option ResolvedInstr :=
  match (field word 25 4).toNat with
  | 0b1000 | 0b1001 => decodeClass1 word
  | 0b1010 | 0b1011 => decodeClass2 word
  | 0b0100 | 0b1100 | 0b0110 | 0b1110 => decodeClass3 word
  | 0b0101 =>
    if field word 24 1 == 1#1 then decodeClass4 word else decodeClass5 word
  | 0b1101 =>
    if field word 24 1 == 1#1 then decodeClass8 word
    else if field word 21 3 == 0b110#3 then decodeClass7 word
    else decodeClass6 word
  | _ => none

end LeanQbe.T.Arm64.Asm
