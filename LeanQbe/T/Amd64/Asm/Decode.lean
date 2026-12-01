module

public import LeanQbe.T.Amd64.Asm.Resolved
public import LeanQbe.T.Amd64.Asm.Encode

/-!
# x86-64 M0 Structured Byte Decoder

Decodes a variable-length x86-64 machine byte stream (`List UInt8`) into
`Option (ResolvedInstr × List UInt8)`, enforcing canonical prefix, REX/VEX3,
ModR/M, SIB, displacement, and immediate encoding rules so
`decode (encodeResolved i ++ rest) = some (i, rest)`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Amd64.Asm

/-! ## 1. Little-Endian Primitive & Immediate Readers -/

def readU8 : List UInt8 → Option (BitVec 8 × List UInt8)
  | b :: rest => some (BitVec.ofNat 8 b.toNat, rest)
  | [] => none

def readU16LE : List UInt8 → Option (BitVec 16 × List UInt8)
  | b0 :: b1 :: rest =>
    let v := b0.toNat ||| (b1.toNat <<< 8)
    some (BitVec.ofNat 16 v, rest)
  | _ => none

def readU32LE : List UInt8 → Option (BitVec 32 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    let v := b0.toNat ||| (b1.toNat <<< 8) ||| (b2.toNat <<< 16) ||| (b3.toNat <<< 24)
    some (BitVec.ofNat 32 v, rest)
  | _ => none

def readU64LE : List UInt8 → Option (BitVec 64 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    let lo := b0.toNat ||| (b1.toNat <<< 8) ||| (b2.toNat <<< 16) ||| (b3.toNat <<< 24)
    let hi := b4.toNat ||| (b5.toNat <<< 8) ||| (b6.toNat <<< 16) ||| (b7.toNat <<< 24)
    some (BitVec.ofNat 64 (lo ||| (hi <<< 32)), rest)
  | _ => none

def readImmWidth (w : Width) (bs : List UInt8) : Option (BitVec 32 × List UInt8) :=
  match w with
  | .W8 => do let (b, r) ← readU8 bs; pure (b.zeroExtend 32, r)
  | .W16 => do let (u, r) ← readU16LE bs; pure (u.zeroExtend 32, r)
  | .W32 | .W64 => readU32LE bs

def readImm8SignExt (w : Width) (bs : List UInt8) : Option (BitVec 32 × List UInt8) := do
  let (b, r) ← readU8 bs
  match w with
  | .W8 => none
  | .W16 => pure ((b.signExtend 16).zeroExtend 32, r)
  | .W32 | .W64 => pure (b.signExtend 32, r)

/-! ## 2. ModR/M, SIB & Displacement Decoders -/

def decodeDisp (mod : BitVec 2) (bs : List UInt8) : Option (ResolvedDisp × List UInt8) :=
  match mod.toNat with
  | 0 => some (.none, bs)
  | 1 => do let (d, r) ← readU8 bs; pure (.disp8 d, r)
  | 2 => do let (d, r) ← readU32LE bs; pure (.disp32 d, r)
  | _ => none

def decodeRm (rexX rexB : Bool) : List UInt8 → Option (BitVec 3 × ResolvedRm × List UInt8)
  | [] => none
  | mrmByte :: rest => do
    let mrm := BitVec.ofNat 8 mrmByte.toNat
    let mod := mrm.extractLsb' 6 2
    let reg3 := mrm.extractLsb' 3 3
    let rm3 := mrm.extractLsb' 0 3
    if mod == 3#2 then
      pure (reg3, .reg (regOfBit3 rexB rm3), rest)
    else if rm3 == 4#3 then
      match rest with
      | [] => none
      | sibByte :: rest1 => do
        let sib := BitVec.ofNat 8 sibByte.toNat
        let ss := sib.extractLsb' 6 2
        let idx3 := sib.extractLsb' 3 3
        let base3 := sib.extractLsb' 0 3
        if mod == 0#2 && base3 == 5#3 then
          if !rexX && idx3 == 4#3 then none
          else do
            let (d32, rest2) ← readU32LE rest1
            pure (reg3, .mem (.idxOnly (regOfBit3 rexX idx3) (decScale ss) d32), rest2)
        else
          let base := regOfBit3 rexB base3
          if !rexX && idx3 == 4#3 then
            if ss == 0#2 && (base == .rsp || base == .r12) then do
              let (disp, rest2) ← decodeDisp mod rest1
              pure (reg3, .mem (.baseDisp base disp), rest2)
            else none
          else do
            let (disp, rest2) ← decodeDisp mod rest1
            pure (reg3, .mem (.sib base (regOfBit3 rexX idx3) (decScale ss) disp), rest2)
    else if mod == 0#2 && rm3 == 5#3 then do
      let (d32, rest1) ← readU32LE rest
      pure (reg3, .mem (.ripRel d32), rest1)
    else do
      let (disp, rest1) ← decodeDisp mod rest
      pure (reg3, .mem (.baseDisp (regOfBit3 rexB rm3) disp), rest1)

def decodeMemAddr (rexX rexB : Bool) (bs : List UInt8) :
    Option (BitVec 3 × ResolvedMemAddr × List UInt8) := do
  let (reg3, rm, rest) ← decodeRm rexX rexB bs
  match rm with
  | .mem a => pure (reg3, a, rest)
  | .reg _ => none

/-! ## 3. NOP & VEX3 Decoders -/

def decodeNop2eTail : Nat → List UInt8 → Option (ResolvedInstr × List UInt8)
  | 1, 0x2e :: 0x0f :: 0x1f :: 0x84 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: rest =>
    some (.nop .n10, rest)
  | 2, 0x2e :: 0x0f :: 0x1f :: 0x84 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: rest =>
    some (.nop .n11, rest)
  | 3, 0x2e :: 0x0f :: 0x1f :: 0x84 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: rest =>
    some (.nop .n12, rest)
  | 4, 0x2e :: 0x0f :: 0x1f :: 0x84 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: rest =>
    some (.nop .n13, rest)
  | 5, 0x2e :: 0x0f :: 0x1f :: 0x84 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: rest =>
    some (.nop .n14, rest)
  | 6, 0x2e :: 0x0f :: 0x1f :: 0x84 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: rest =>
    some (.nop .n15, rest)
  | k, 0x66 :: rest => if k < 6 then decodeNop2eTail (k + 1) rest else none
  | _, _ => none

def decodeNop : List UInt8 → Option (ResolvedInstr × List UInt8)
  | 0x90 :: rest => some (.nop .n1, rest)
  | 0x0f :: 0x1f :: rest =>
    match rest with
    | 0x00 :: r => some (.nop .n3, r)
    | 0x40 :: 0x00 :: r => some (.nop .n4, r)
    | 0x44 :: 0x00 :: 0x00 :: r => some (.nop .n5, r)
    | 0x80 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: r => some (.nop .n7, r)
    | 0x84 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: r => some (.nop .n8, r)
    | _ => none
  | 0x66 :: rest =>
    match rest with
    | 0x90 :: r => some (.nop .n2, r)
    | 0x0f :: 0x1f :: 0x44 :: 0x00 :: 0x00 :: r => some (.nop .n6, r)
    | 0x0f :: 0x1f :: 0x84 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: r => some (.nop .n9, r)
    | 0x2e :: _ => decodeNop2eTail 1 rest
    | 0x66 :: r => decodeNop2eTail 2 r
    | _ => none
  | _ => none

def decodeVex3 : List UInt8 → Option (ResolvedInstr × List UInt8)
  | 0xC4 :: b1Byte :: b2Byte :: op :: rest => do
    let b1 := BitVec.ofNat 8 b1Byte.toNat
    let b2 := BitVec.ofNat 8 b2Byte.toNat
    let rBit := !b1.getLsbD 7
    let xBit := !b1.getLsbD 6
    let bBit := !b1.getLsbD 5
    let mmmmm := b1.extractLsb' 0 5
    let wBit := b2.getLsbD 7
    let vvvv := ~~~(b2.extractLsb' 3 4)
    let lBit := b2.getLsbD 2
    let pp := b2.extractLsb' 0 2
    if lBit then none
    else
      let w : Width := if wBit then .W64 else .W32
      match mmmmm.toNat, op with
      | 2, 0xF7 =>
        let k? : Option Bmi2ShiftKind := match pp.toNat with
          | 1 => some .shlx | 2 => some .sarx | 3 => some .shrx | _ => none
        let k ← k?
        let (reg3, src1, rest1) ← decodeRm xBit bBit rest
        if rmRexXB src1 != (xBit, bBit) then none
        else pure (.bmi2Shift k w (regOfBit3 rBit reg3) src1 (decReg64 vvvv), rest1)
      | 2, 0xF6 =>
        if pp != 3#2 then none
        else do
          let (reg3, src, rest1) ← decodeRm xBit bBit rest
          if rmRexXB src != (xBit, bBit) then none
          else pure (.mulx w (regOfBit3 rBit reg3) (decReg64 vvvv) src, rest1)
      | 3, 0xF0 =>
        if pp != 3#2 || vvvv != 0#4 then none
        else do
          let (reg3, src, rest1) ← decodeRm xBit bBit rest
          if rmRexXB src != (xBit, bBit) then none
          else do
            let (imm, rest2) ← readU8 rest1
            pure (.rorx w (regOfBit3 rBit reg3) src imm, rest2)
      | _, _ => none
  | _ => none

/-! ## 4. Legacy Prefix Parser & Structured Body Decoders -/

def parsePrefixes (bs : List UInt8) : Bool × Bool × Option UInt8 × List UInt8 :=
  let (h66, bs1) := match bs with | 0x66 :: r => (true, r) | _ => (false, bs)
  let (hF3, bs2) := match bs1 with | 0xF3 :: r => (true, r) | _ => (false, bs1)
  let (rex?, bs3) := match bs2 with
    | b :: r => if (b &&& 0xF0) == 0x40 then (some b, r) else (none, bs2)
    | [] => (none, [])
  (h66, hF3, rex?, bs3)

def decodeTwoByte (h66 hF3 rexW rexR rexX rexB : Bool) :
    List UInt8 → Option (ResolvedInstr × List UInt8)
  | [] => none
  | op2 :: rest =>
    let w : Width := if h66 then .W16 else if rexW then .W64 else .W32
    if op2 == 0x38 then
      match rest with
      | 0xF6 :: r1 => do
        let wCarry : Width := if rexW then .W64 else .W32
        let k ← if h66 && !hF3 then some AdcxKind.adcx
                else if !h66 && hF3 then some AdcxKind.adox
                else none
        let (reg3, src, r2) ← decodeRm rexX rexB r1
        pure (.adcCarry k wCarry (regOfBit3 rexR reg3) src, r2)
      | _ => none
    else if op2 == 0xB8 || op2 == 0xBC || op2 == 0xBD then
      if !hF3 then none
      else do
        let k : BitcntKind :=
          if op2 == 0xB8 then .popcnt else if op2 == 0xBC then .tzcnt else .lzcnt
        let (reg3, src, r2) ← decodeRm rexX rexB rest
        pure (.bitcnt k w (regOfBit3 rexR reg3) src, r2)
    else if op2 == 0xA4 || op2 == 0xA5 || op2 == 0xAC || op2 == 0xAD then do
      let k : DoubleShiftKind := if op2 == 0xA4 || op2 == 0xA5 then .shld else .shrd
      let (reg3, dst, r2) ← decodeRm rexX rexB rest
      let src := regOfBit3 rexR reg3
      if op2 == 0xA4 || op2 == 0xAC then do
        let (c, r3) ← readU8 r2
        pure (.doubleShift k w dst src (.imm8 c), r3)
      else
        pure (.doubleShift k w dst src .cl, r2)
    else if op2 == 0xAF then do
      let (reg3, src, r2) ← decodeRm rexX rexB rest
      let opd := match src with | .reg r => ResolvedOperand.reg r | .mem a => .mem a
      pure (.imul2 w (regOfBit3 rexR reg3) opd, r2)
    else if op2 == 0xB6 || op2 == 0xB7 || op2 == 0xBE || op2 == 0xBF then do
      let wSrc : Width := if op2 == 0xB6 || op2 == 0xBE then .W8 else .W16
      let isSx := op2 == 0xBE || op2 == 0xBF
      let validPair := (wSrc == .W8 && w != .W8) || (wSrc == .W16 && (w == .W32 || w == .W64))
      if !validPair then none
      else do
        let (reg3, src, r2) ← decodeRm rexX rexB rest
        let dst := regOfBit3 rexR reg3
        pure (if isSx then .movsx w wSrc dst src else .movzx w wSrc dst src, r2)
    else if 0x40 <= op2 && op2 <= 0x4F then do
      let cc := decCond (BitVec.ofNat 4 (op2.toNat - 0x40))
      let (reg3, src, r2) ← decodeRm rexX rexB rest
      pure (.cmovcc w cc (regOfBit3 rexR reg3) src, r2)
    else if 0x80 <= op2 && op2 <= 0x8F then do
      let cc := decCond (BitVec.ofNat 4 (op2.toNat - 0x80))
      let (d32, r2) ← readU32LE rest
      pure (.jcc32 cc d32, r2)
    else if 0x90 <= op2 && op2 <= 0x9F then do
      let cc := decCond (BitVec.ofNat 4 (op2.toNat - 0x90))
      let (reg3, dst, r2) ← decodeRm rexX rexB rest
      if reg3 != 0#3 then none
      else pure (.setcc cc dst, r2)
    else if 0xC8 <= op2 && op2 <= 0xCF then
      let wBswap : Width := if rexW then .W64 else .W32
      let dst := regOfBit3 rexB (BitVec.ofNat 3 (op2.toNat - 0xC8))
      pure (.bswap wBswap dst, rest)
    else none

def decodeAluOp (w : Width) (rexR rexX rexB : Bool) (op : UInt8) (rest : List UInt8) :
    Option (ResolvedInstr × List UInt8) := do
  let k := decAluKind (BitVec.ofNat 3 (op.toNat >>> 3))
  let sub := op.toNat &&& 7
  let w' : Width := if sub == 0 || sub == 2 || sub == 4 then .W8 else w
  match sub with
  | 0 | 1 =>
    let (reg3, dst, r2) ← decodeRm rexX rexB rest
    pure (.alu k w' dst (.reg (regOfBit3 rexR reg3)), r2)
  | 2 | 3 =>
    let (reg3, a, r2) ← decodeMemAddr rexX rexB rest
    pure (.alu k w' (.reg (regOfBit3 rexR reg3)) (.mem a), r2)
  | 4 =>
    let (b, r2) ← readU8 rest
    pure (.alu k .W8 (.reg .rax) (.imm (b.zeroExtend 32)), r2)
  | 5 =>
    let (v, r2) ← readImmWidth w rest
    if fitsImm8 w v then none
    else pure (.alu k w (.reg .rax) (.imm v), r2)
  | _ => none

def decodeLegacyBody (h66 hF3 rexW rexR rexX rexB : Bool) :
    List UInt8 → Option (ResolvedInstr × List UInt8)
  | [] => none
  | op :: rest =>
    let w : Width := if h66 then .W16 else if rexW then .W64 else .W32
    if op == 0x0F then
      decodeTwoByte h66 hF3 rexW rexR rexX rexB rest
    else if op <= 0x3D && (op.toNat &&& 7) <= 5 then
      decodeAluOp w rexR rexX rexB op rest
    else if 0x50 <= op && op <= 0x57 then
      pure (.push (regOfBit3 rexB (BitVec.ofNat 3 (op.toNat - 0x50))), rest)
    else if 0x58 <= op && op <= 0x5F then
      pure (.pop (regOfBit3 rexB (BitVec.ofNat 3 (op.toNat - 0x58))), rest)
    else if op == 0x63 then
      if !rexW then none
      else do
        let (reg3, src, r2) ← decodeRm rexX rexB rest
        pure (.movsx .W64 .W32 (regOfBit3 rexR reg3) src, r2)
    else if op == 0x69 || op == 0x6B then do
      let (reg3, rm, r2) ← decodeRm rexX rexB rest
      let dst := regOfBit3 rexR reg3
      if rm != .reg dst then none
      else if op == 0x6B then do
        let (v, r3) ← readImm8SignExt w r2
        pure (.imul2 w dst (.imm v), r3)
      else do
        let (v, r3) ← readImmWidth w r2
        if fitsImm8 w v then none else pure (.imul2 w dst (.imm v), r3)
    else if 0x70 <= op && op <= 0x7F then do
      let (d8, r2) ← readU8 rest
      pure (.jcc8 (decCond (BitVec.ofNat 4 (op.toNat - 0x70))) d8, r2)
    else if op == 0x80 || op == 0x81 || op == 0x83 then do
      let (reg3, dst, r2) ← decodeRm rexX rexB rest
      let k := decAluKind reg3
      if op == 0x80 then
        if dst == .reg .rax then none
        else do
          let (b, r3) ← readU8 r2
          pure (.alu k .W8 dst (.imm (b.zeroExtend 32)), r3)
      else if op == 0x83 then do
        let (v, r3) ← readImm8SignExt w r2
        pure (.alu k w dst (.imm v), r3)
      else do
        let (v, r3) ← readImmWidth w r2
        if fitsImm8 w v || dst == .reg .rax then none
        else pure (.alu k w dst (.imm v), r3)
    else if op == 0x84 || op == 0x85 then do
      let w' := if op == 0x84 then .W8 else w
      let (reg3, a, r2) ← decodeRm rexX rexB rest
      pure (.test w' a (.reg (regOfBit3 rexR reg3)), r2)
    else if op == 0x88 || op == 0x89 then do
      let w' := if op == 0x88 then .W8 else w
      let (reg3, dst, r2) ← decodeRm rexX rexB rest
      pure (.mov w' dst (.reg (regOfBit3 rexR reg3)), r2)
    else if op == 0x8A || op == 0x8B then do
      let w' := if op == 0x8A then .W8 else w
      let (reg3, a, r2) ← decodeMemAddr rexX rexB rest
      pure (.mov w' (.reg (regOfBit3 rexR reg3)) (.mem a), r2)
    else if op == 0x8D then do
      let (reg3, a, r2) ← decodeMemAddr rexX rexB rest
      pure (.lea w (regOfBit3 rexR reg3) a, r2)
    else if op == 0xA8 || op == 0xA9 then do
      let w' := if op == 0xA8 then .W8 else w
      let (v, r2) ← readImmWidth w' rest
      pure (.test w' (.reg .rax) (.imm v), r2)
    else if 0xB0 <= op && op <= 0xB7 then do
      let r := regOfBit3 rexB (BitVec.ofNat 3 (op.toNat - 0xB0))
      let (b, r2) ← readU8 rest
      pure (.mov .W8 (.reg r) (.imm (b.zeroExtend 32)), r2)
    else if 0xB8 <= op && op <= 0xBF then
      let r := regOfBit3 rexB (BitVec.ofNat 3 (op.toNat - 0xB8))
      if rexW then do
        let (imm, r2) ← readU64LE rest
        if fitsImm32 imm then none else pure (.movAbs r imm, r2)
      else do
        let (v, r2) ← readImmWidth w rest
        pure (.mov w (.reg r) (.imm v), r2)
    else if op == 0xC0 || op == 0xC1 || op == 0xD0 || op == 0xD1 ||
            op == 0xD2 || op == 0xD3 then do
      let w' := if op == 0xC0 || op == 0xD0 || op == 0xD2 then .W8 else w
      let (reg3, dst, r2) ← decodeRm rexX rexB rest
      let k ← decShiftKind? reg3
      if op == 0xC0 || op == 0xC1 then do
        let (c, r3) ← readU8 r2
        if c == 1#8 then none else pure (.shift k w' dst (.imm8 c), r3)
      else if op == 0xD0 || op == 0xD1 then
        pure (.shift k w' dst (.imm8 1#8), r2)
      else
        pure (.shift k w' dst .cl, r2)
    else if op == 0xC3 then
      pure (.ret, rest)
    else if op == 0xC6 || op == 0xC7 then do
      let w' := if op == 0xC6 then .W8 else w
      let (reg3, dst, r2) ← decodeRm rexX rexB rest
      if reg3 != 0#3 then none
      else if w' != .W64 && !dst.isMem then none
      else do
        let (v, r3) ← readImmWidth w' r2
        pure (.mov w' dst (.imm v), r3)
    else if op == 0xE8 then do
      let (d32, r2) ← readU32LE rest
      pure (.call32 d32, r2)
    else if op == 0xE9 then do
      let (d32, r2) ← readU32LE rest
      pure (.jmp32 d32, r2)
    else if op == 0xEB then do
      let (d8, r2) ← readU8 rest
      pure (.jmp8 d8, r2)
    else if op == 0xF6 || op == 0xF7 then do
      let w' := if op == 0xF6 then .W8 else w
      let (reg3, dst, r2) ← decodeRm rexX rexB rest
      if reg3 == 0#3 then
        if dst == .reg .rax then none
        else do
          let (v, r3) ← readImmWidth w' r2
          pure (.test w' dst (.imm v), r3)
      else do
        let uk ← decUnaryKind? reg3
        pure (.unary uk w' dst, r2)
    else if op == 0xFE || op == 0xFF then do
      let (reg3, dst, r2) ← decodeRm rexX rexB rest
      if op == 0xFE then do
        let ik ← decIncDecKind? reg3
        pure (.incDec ik .W8 dst, r2)
      else if reg3 == 0#3 || reg3 == 1#3 then do
        let ik ← decIncDecKind? reg3
        pure (.incDec ik w dst, r2)
      else if reg3 == 2#3 then
        pure (.callInd dst, r2)
      else if reg3 == 4#3 then
        pure (.jmpInd dst, r2)
      else none
    else none

/-- Top-level x86-64 M0 decoder on a byte stream, returning the decoded instruction
and unconsumed tail bytes. -/
def decode (bs : List UInt8) : Option (ResolvedInstr × List UInt8) :=
  match decodeNop bs with
  | some res => some res
  | none =>
    match bs with
    | 0xC4 :: _ => decodeVex3 bs
    | _ =>
      let (h66, hF3, rex?, body) := parsePrefixes bs
      let rexB := match rex? with | some r => (r &&& 1) != 0 | none => false
      let rexX := match rex? with | some r => (r &&& 2) != 0 | none => false
      let rexR := match rex? with | some r => (r &&& 4) != 0 | none => false
      let rexW := match rex? with | some r => (r &&& 8) != 0 | none => false
      match decodeLegacyBody h66 hF3 rexW rexR rexX rexB body with
      | none => none
      | some (i, rest) =>
        if has66 i == h66 && hasF3 i == hF3 && expectedRex? i == rex? then
          some (i, rest)
        else none

/-- Decode an entire `.text` byte stream into a list of `ResolvedInstr`s. -/
def decodeAll (bs : List UInt8) : Option (List ResolvedInstr) :=
  if bs.isEmpty then some []
  else
    match decode bs with
    | none => none
    | some (i, rest) =>
      if rest.length < bs.length then
        (decodeAll rest).map (i :: ·)
      else none
termination_by bs.length

end LeanQbe.T.Amd64.Asm