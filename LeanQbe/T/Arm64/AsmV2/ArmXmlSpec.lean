module

public import Kraken.AArch64.Syntax

/-!
# Official Arm `ISA_A64_xml` `<regdiagram>` Specification (`ArmXmlSpec`)

Declarative 32-bit `<regdiagram>` bit-pattern specification for the AArch64 instruction subset
emitted by LeanQbe (all 68 codegen-reachable plus 3 frame/align `Kraken.AArch64.Operation`
constructors = 148 official Arm `ISA_A64_xml` `<encoding name="...">` rows across 17 disjoint
encoding groups).

Provides:
1. Generic `~40`-line `packWord` / `extractFields` / `matchRow` / `decodeWord` bitfield engine.
2. Exact ARMv8-A `DecodeBitMasks` logical-immediate decoder (`decodeBitMask`) and canonical
   encoder (`encodeLogicalImm`).
3. 100% pure-data `<regdiagram>` table (`armXmlGroups`, `armXmlTable`) grounded in official Arm
   `ISA_A64_xml` encoding IDs.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.AsmV2

/-! ## 1. Bitfield Schema & Generic `packWord` / `matchWord` Engine -/

/-- Named `<box>` field identifiers from Arm `ISA_A64_xml` `<regdiagram>` tables. -/
inductive FieldName where
  | rd | rn | rm | ra | rt | rt2
  | imm12 | sh | n | immr | imms | imm16 | hw
  | imm26 | imm19 | imm14 | imm9 | imm7 | imm6 | imm5 | imm4 | imm3 | idx2
  | immlo | immhi
  | b5 | b40 | cond | nzcv | shift | option | sBit

@[expose] section
deriving instance BEq, DecidableEq for FieldName
end

/-- A single `<box hibit="lo+len-1" width="len" name="name"/>` slot inside a 32-bit word. -/
structure FieldSlot where
  name : FieldName
  lo : Nat
  len : Nat

/-- Extracted or supplied field values for a 32-bit AArch64 instruction word. -/
abbrev FieldEnv := List (FieldName × Nat)

/-- Lookup a field value in `FieldEnv` (defaulting to `0` when absent). -/
@[expose] def FieldEnv.fget : FieldEnv → FieldName → Nat
  | [], _ => 0
  | (k, v) :: rest, f => if k = f then v else FieldEnv.fget rest f

/-- Structural `<regdiagram>` / ASL encoding side-conditions. -/
inductive ArmXmlCond where
  | none
  | logImm32
  | logImm64
  | immrImmsLt32
  | immsLt32
  | memExtOpt
  | imm3Le4
  | shiftNoRor (w : RegWidth)
  | imm6Lt32
  | ldpNoOverlap
  | ldpWbNoOverlap
  | stpWbNoOverlap

/-- Semantic operation identifier corresponding to each Arm `ISA_A64_xml` encoding family. -/
inductive ArmXmlOp where
  -- Class 1: Data processing — immediate
  | addImm | addsImm | subImm | subsImm
  | andImm | orrImm | eorImm | andsImm
  | movn | movz | movk
  | sbfm | ubfm | extr
  | adr | adrp
  -- Class 2: Branches & system
  | b | bl | bCond | cbz | cbnz | tbz | tbnz | br | blr | ret | nop
  -- Class 3: Loads & stores
  | ldrLit | ldrswLit | ldp | ldpPre | ldpPost | stp | stpPre | stpPost
  | strbPos | ldrbPos | ldrsbPos | strhPos | ldrhPos | ldrshPos
  | strPos | ldrPos | ldrswPos | prfmPos
  | strbReg | ldrbReg | ldrsbReg | strhReg | ldrhReg | ldrshReg
  | strReg | ldrReg | ldrswReg | prfmReg
  | sturb | ldurb | ldursb | sturh | ldurh | ldursh | stur | ldur | ldursw
  -- Class 4: Data processing — register add/sub
  | addExt | addsExt | subExt | subsExt
  | addSh | addsSh | subSh | subsSh
  -- Class 5: Data processing — register logical
  | andSh | orrSh | ornSh | eorSh | andsSh
  -- Class 6: Carry, conditional compare, conditional select
  | adcs | sbcs | ccmpReg | ccmpImm | ccmnImm
  | csel | csinc | csinv | csneg
  -- Class 7: Data processing 2-source & 1-source
  | udiv | sdiv | lslv | lsrv | asrv | rorv
  | rbit | rev16 | rev | clz | cls
  -- Class 8: Data processing 3-source multiply
  | madd | msub | smaddl | umaddl | smulh | umulh
  -- Class 9: Advanced SIMD (NEON) & FP-GPR transfers (32 official encodings across 6 groups)
  | vldr64Pos | vldr64Reg | vldr128Pos | vldr128Reg
  | vstr64Pos | vstr64Reg | vstr128Pos | vstr128Reg
  | vldur64 | vldur128 | vstur64 | vstur128
  | vadd4s | vadd2d | vsub4s | vsub2d
  | vand16b | vorr16b | veor16b | bsl16b | vmvn16b | zip12d | ext16b
  | vshl4s | vshl2d | vushr4s | vushr2d
  | insD1X | umovWS | umovXD1 | fmovDX | fmovXD

@[expose] section
deriving instance BEq for ArmXmlOp
end

/-- One declarative Arm `ISA_A64_xml` `<regdiagram>` encoding row. -/
structure ArmXmlRow where
  encId : String
  op : ArmXmlOp
  width : RegWidth
  fixedMask : BitVec 32
  fixedVal : BitVec 32
  fields : List FieldSlot
  cond : ArmXmlCond := .none

/-- Decoded 32-bit AArch64 instruction under `ArmXmlSpec`. -/
structure ArmXmlDecoded where
  encId : String
  op : ArmXmlOp
  width : RegWidth
  vals : FieldEnv

/-! ## 2. ARMv8-A `DecodeBitMasks` Logical Bitmask Immediate Spec -/

@[expose] def rorNat (val e r : Nat) : Nat :=
  if e == 0 then 0
  else
    let r' := r % e
    let mask := (1 <<< e) - 1
    let v := val &&& mask
    ((v >>> r') ||| ((v <<< (e - r')) &&& mask)) &&& mask

@[expose] def repeatElemNat (wBits e pat : Nat) : Nat :=
  match wBits, e with
  | 64, 64 => pat
  | 64, 32 => pat * 0x0000000100000001
  | 64, 16 => pat * 0x0001000100010001
  | 64, 8  => pat * 0x0101010101010101
  | 64, 4  => pat * 0x1111111111111111
  | 64, 2  => pat * 0x5555555555555555
  | 32, 32 => pat
  | 32, 16 => pat * 0x00010001
  | 32, 8  => pat * 0x01010101
  | 32, 4  => pat * 0x11111111
  | 32, 2  => pat * 0x55555555
  | _, _ => 0

/-- Official ARMv8-A `DecodeBitMasks` for `(N, immr, imms)` at register width `w`. -/
@[expose] def decodeBitMask (w : RegWidth) (n : BitVec 1) (immr imms : BitVec 6) :
    Option (BitVec 64) :=
  if w == .W32 && n == 1#1 then none
  else
    let notImms := (~~~imms).toNat
    let elemInfo : Option (Nat × Nat) :=
      if n == 1#1 then some (64, 63)
      else if (notImms &&& 0x20) != 0 then some (32, 31)
      else if (notImms &&& 0x10) != 0 then some (16, 15)
      else if (notImms &&& 0x08) != 0 then some (8, 7)
      else if (notImms &&& 0x04) != 0 then some (4, 3)
      else if (notImms &&& 0x02) != 0 then some (2, 1)
      else none
    match elemInfo with
    | none => none
    | some (e, levels) =>
      let s := imms.toNat &&& levels
      let r := immr.toNat
      if s >= levels then none
      else
        let welem := (1 <<< (s + 1)) - 1
        let elem := rorNat welem e r
        some (BitVec.ofNat 64 (repeatElemNat w.bits e elem))

@[expose] def ctzStep (x : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 => if (x &&& 1) != 0 then 0 else 1 + ctzStep (x >>> 1) fuel

@[expose] def bitLenStep (x : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 => if x == 0 then 0 else 1 + bitLenStep (x >>> 1) fuel

@[expose] def encodeLogicalElem (w : RegWidth) (vNat : Nat) :
    List Nat → Option (BitVec 1 × BitVec 6 × BitVec 6)
  | [] => none
  | e :: rest =>
    let maskE := (1 <<< e) - 1
    let pat := vNat &&& maskE
    if vNat != repeatElemNat w.bits e pat || pat == 0 || pat == maskE then
      encodeLogicalElem w vNat rest
    else
      let r :=
        if (pat &&& 1) == 0 then e - ctzStep pat e
        else e - bitLenStep (maskE ^^^ pat) e
      let rMod := r % e
      let rot := rorNat pat e ((e - rMod) % e)
      let s := bitLenStep rot e - 1
      let n : BitVec 1 := if e == 64 then 1#1 else 0#1
      let immr := BitVec.ofNat 6 rMod
      let imms := BitVec.ofNat 6 ((0x3f ^^^ (((2 * e) - 1) &&& 0x3f)) ||| s)
      if decodeBitMask w n immr imms == some (BitVec.ofNat 64 vNat) then
        some (n, immr, imms)
      else
        encodeLogicalElem w vNat rest

/-- Canonical encoder for ARMv8-A bitmask immediates into `(N, immr, imms)`. -/
@[expose] def encodeLogicalImm (w : RegWidth) (v : BitVec 64) :
    Option (BitVec 1 × BitVec 6 × BitVec 6) :=
  let vNat := v.toNat
  if w == .W32 && vNat >= 2 ^ 32 then none
  else
    let full := (1 <<< w.bits) - 1
    if vNat == 0 || vNat == full then none
    else
      let sizes := match w with | .W32 => [2, 4, 8, 16, 32] | .W64 => [2, 4, 8, 16, 32, 64]
      encodeLogicalElem w vNat sizes

/-! ## 3. Generic `packWord` / `extractFields` / `matchRow` / `decodeWord` -/

/-- Evaluate an `ArmXmlCond` side-condition against extracted field values. -/
@[expose] def evalCond (c : ArmXmlCond) (env : FieldEnv) : Bool :=
  match c with
  | .none => true
  | .logImm32 =>
    (decodeBitMask .W32 0#1 (BitVec.ofNat 6 (env.fget .immr))
      (BitVec.ofNat 6 (env.fget .imms))).isSome
  | .logImm64 =>
    (decodeBitMask .W64 (BitVec.ofNat 1 (env.fget .n)) (BitVec.ofNat 6 (env.fget .immr))
      (BitVec.ofNat 6 (env.fget .imms))).isSome
  | .immrImmsLt32 => env.fget .immr < 32 && env.fget .imms < 32
  | .immsLt32 => env.fget .imms < 32
  | .memExtOpt =>
    let o := env.fget .option
    o == 2 || o == 3 || o == 6 || o == 7
  | .imm3Le4 => env.fget .imm3 ≤ 4
  | .shiftNoRor w =>
    env.fget .shift != 3 && (w == .W64 || env.fget .imm6 < 32)
  | .imm6Lt32 => env.fget .imm6 < 32
  | .ldpNoOverlap => env.fget .rt != env.fget .rt2
  | .ldpWbNoOverlap =>
    let rt := env.fget .rt
    let rt2 := env.fget .rt2
    let rn := env.fget .rn
    rt != rt2 && (rn == 31 || (rt != rn && rt2 != rn))
  | .stpWbNoOverlap =>
    let rt := env.fget .rt
    let rt2 := env.fget .rt2
    let rn := env.fget .rn
    rn == 31 || (rt != rn && rt2 != rn)

/-- Pack `fields` from `env` into a 32-bit word initialized to `acc`. -/
@[expose] def packFields : List FieldSlot → FieldEnv → BitVec 32 → BitVec 32
  | [], _, acc => acc
  | s :: rest, env, acc =>
    let masked := BitVec.ofNat 32 (env.fget s.name % 2 ^ s.len) <<< s.lo
    packFields rest env (acc ||| masked)

/-- Pack a 32-bit AArch64 machine word from an Arm XML `<regdiagram>` row and field values. -/
@[expose] def packWord (row : ArmXmlRow) (env : FieldEnv) : BitVec 32 :=
  packFields row.fields env row.fixedVal

/-- Extract all named `<box>` fields from a 32-bit machine word according to `row`. -/
@[expose] def extractFields (row : ArmXmlRow) (word : BitVec 32) : FieldEnv :=
  row.fields.map fun s => (s.name, (word.extractLsb' s.lo s.len).toNat)

/-- Check whether `word` matches `row`'s fixed `<regdiagram>` bits. -/
@[expose] def matchFixed (row : ArmXmlRow) (word : BitVec 32) : Bool :=
  (word &&& row.fixedMask) == row.fixedVal

/-- Check whether `word` matches `row`'s fixed bits and structural side-condition. -/
@[expose] def matchRow (row : ArmXmlRow) (word : BitVec 32) : Bool :=
  matchFixed row word && evalCond row.cond (extractFields row word)

/-- Construct the `ArmXmlDecoded` record from a matching `row` and `word`. -/
@[expose] def mkDecoded (row : ArmXmlRow) (word : BitVec 32) : ArmXmlDecoded :=
  { encId := row.encId, op := row.op, width := row.width, vals := extractFields row word }

/-! ## 4. Width-Checked `<regdiagram>` Bit-Pattern Builders -/

/-- Kernel-fast bitvector concatenation via pure `Nat` multiply-add (`bcat a b = a ++ b`). -/
@[expose] def bcat {n m : Nat} (a : BitVec n) (b : BitVec m) : BitVec (n + m) :=
  BitVec.ofNat (n + m) (a.toNat * 2 ^ m + b.toNat)

infixl:65 " ⧺ " => bcat

/-- A named group of Arm `ISA_A64_xml` rows sharing a common top-level fixed bit prefix. -/
structure ArmXmlGroup where
  name : String
  grpMask : BitVec 32
  grpVal : BitVec 32
  rows : List ArmXmlRow

@[expose] def mkAddSubImm (id : String) (op : ArmXmlOp) (w : RegWidth)
    (sf opB sB : BitVec 1) : ArmXmlRow :=
  { encId := id, op, width := w
    fixedMask := 1#1 ⧺ 1#1 ⧺ 1#1 ⧺ 0b111111#6 ⧺ 0#1 ⧺ 0#12 ⧺ 0#5 ⧺ 0#5
    fixedVal  := sf  ⧺ opB ⧺ sB  ⧺ 0b100010#6 ⧺ 0#1 ⧺ 0#12 ⧺ 0#5 ⧺ 0#5
    fields := [⟨.sh, 22, 1⟩, ⟨.imm12, 10, 12⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] }

@[expose] def mkLogImm32 (id : String) (op : ArmXmlOp) (opc : BitVec 2) : ArmXmlRow :=
  { encId := id, op, width := .W32
    fixedMask := 1#1 ⧺ 0b11#2 ⧺ 0b111111#6 ⧺ 1#1 ⧺ 0#6 ⧺ 0#6 ⧺ 0#5 ⧺ 0#5
    fixedVal  := 0#1 ⧺ opc    ⧺ 0b100100#6 ⧺ 0#1 ⧺ 0#6 ⧺ 0#6 ⧺ 0#5 ⧺ 0#5
    fields := [⟨.immr, 16, 6⟩, ⟨.imms, 10, 6⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩]
    cond := .logImm32 }

@[expose] def mkLogImm64 (id : String) (op : ArmXmlOp) (opc : BitVec 2) : ArmXmlRow :=
  { encId := id, op, width := .W64
    fixedMask := 1#1 ⧺ 0b11#2 ⧺ 0b111111#6 ⧺ 0#1 ⧺ 0#6 ⧺ 0#6 ⧺ 0#5 ⧺ 0#5
    fixedVal  := 1#1 ⧺ opc    ⧺ 0b100100#6 ⧺ 0#1 ⧺ 0#6 ⧺ 0#6 ⧺ 0#5 ⧺ 0#5
    fields := [⟨.n, 22, 1⟩, ⟨.immr, 16, 6⟩, ⟨.imms, 10, 6⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩]
    cond := .logImm64 }

@[expose] def mkMovWide32 (id : String) (op : ArmXmlOp) (opc : BitVec 2) : ArmXmlRow :=
  { encId := id, op, width := .W32
    fixedMask := 1#1 ⧺ 0b11#2 ⧺ 0b111111#6 ⧺ 1#1 ⧺ 0#1 ⧺ 0#16 ⧺ 0#5
    fixedVal  := 0#1 ⧺ opc    ⧺ 0b100101#6 ⧺ 0#1 ⧺ 0#1 ⧺ 0#16 ⧺ 0#5
    fields := [⟨.hw, 21, 1⟩, ⟨.imm16, 5, 16⟩, ⟨.rd, 0, 5⟩] }

@[expose] def mkMovWide64 (id : String) (op : ArmXmlOp) (opc : BitVec 2) : ArmXmlRow :=
  { encId := id, op, width := .W64
    fixedMask := 1#1 ⧺ 0b11#2 ⧺ 0b111111#6 ⧺ 0#2 ⧺ 0#16 ⧺ 0#5
    fixedVal  := 1#1 ⧺ opc    ⧺ 0b100101#6 ⧺ 0#2 ⧺ 0#16 ⧺ 0#5
    fields := [⟨.hw, 21, 2⟩, ⟨.imm16, 5, 16⟩, ⟨.rd, 0, 5⟩] }

@[expose] def mkBitfield (id : String) (op : ArmXmlOp) (w : RegWidth)
    (sf : BitVec 1) (opc : BitVec 2) : ArmXmlRow :=
  { encId := id, op, width := w
    fixedMask := 1#1 ⧺ 0b11#2 ⧺ 0b111111#6 ⧺ 1#1 ⧺ 0#6 ⧺ 0#6 ⧺ 0#5 ⧺ 0#5
    fixedVal  := sf  ⧺ opc    ⧺ 0b100110#6 ⧺ sf  ⧺ 0#6 ⧺ 0#6 ⧺ 0#5 ⧺ 0#5
    fields := [⟨.immr, 16, 6⟩, ⟨.imms, 10, 6⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩]
    cond := if w == .W32 then .immrImmsLt32 else .none }

@[expose] def mkExtr (id : String) (w : RegWidth) (sf : BitVec 1) : ArmXmlRow :=
  { encId := id, op := .extr, width := w
    fixedMask := 1#1 ⧺ 0b11111111#8 ⧺ 1#1 ⧺ 1#1 ⧺ 0#5 ⧺ 0#6 ⧺ 0#5 ⧺ 0#5
    fixedVal  := sf  ⧺ 0b00100111#8 ⧺ sf  ⧺ 0#1 ⧺ 0#5 ⧺ 0#6 ⧺ 0#5 ⧺ 0#5
    fields := [⟨.rm, 16, 5⟩, ⟨.imms, 10, 6⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩]
    cond := if w == .W32 then .immsLt32 else .none }

@[expose] def mkLdStPos (id : String) (op : ArmXmlOp) (w : RegWidth)
    (sz opc : BitVec 2) : ArmXmlRow :=
  { encId := id, op, width := w
    fixedMask := 0b11#2 ⧺ 0b111111#6 ⧺ 0b11#2 ⧺ 0#12 ⧺ 0#5 ⧺ 0#5
    fixedVal  := sz     ⧺ 0b111001#6 ⧺ opc    ⧺ 0#12 ⧺ 0#5 ⧺ 0#5
    fields := [⟨.imm12, 10, 12⟩, ⟨.rn, 5, 5⟩, ⟨.rt, 0, 5⟩] }

@[expose] def mkLdStReg (id : String) (op : ArmXmlOp) (w : RegWidth)
    (sz opc : BitVec 2) : ArmXmlRow :=
  { encId := id, op, width := w
    fixedMask := 0b11#2 ⧺ 0b111111#6 ⧺ 0b11#2 ⧺ 1#1 ⧺ 0#5 ⧺ 0#3 ⧺ 0#1 ⧺ 0b11#2 ⧺ 0#5 ⧺ 0#5
    fixedVal  := sz     ⧺ 0b111000#6 ⧺ opc    ⧺ 1#1 ⧺ 0#5 ⧺ 0#3 ⧺ 0#1 ⧺ 0b10#2 ⧺ 0#5 ⧺ 0#5
    fields := [⟨.rm, 16, 5⟩, ⟨.option, 13, 3⟩, ⟨.sBit, 12, 1⟩, ⟨.rn, 5, 5⟩, ⟨.rt, 0, 5⟩]
    cond := .memExtOpt }

@[expose] def mkLdStUnscaled (id : String) (op : ArmXmlOp) (w : RegWidth)
    (sz opc : BitVec 2) : ArmXmlRow :=
  { encId := id, op, width := w
    fixedMask := 0b11#2 ⧺ 0b111111#6 ⧺ 0b11#2 ⧺ 1#1 ⧺ 0#9 ⧺ 0b11#2 ⧺ 0#5 ⧺ 0#5
    fixedVal  := sz     ⧺ 0b111000#6 ⧺ opc    ⧺ 0#1 ⧺ 0#9 ⧺ 0b00#2 ⧺ 0#5 ⧺ 0#5
    fields := [⟨.imm9, 12, 9⟩, ⟨.rn, 5, 5⟩, ⟨.rt, 0, 5⟩] }

@[expose] def mkAddSubExt (id : String) (op : ArmXmlOp) (w : RegWidth)
    (sf opB sB : BitVec 1) : ArmXmlRow :=
  { encId := id, op, width := w
    fixedMask := 1#1 ⧺ 1#1 ⧺ 1#1 ⧺ 0b11111111#8 ⧺ 0#5 ⧺ 0#3 ⧺ 0#3 ⧺ 0#5 ⧺ 0#5
    fixedVal  := sf  ⧺ opB ⧺ sB  ⧺ 0b01011001#8 ⧺ 0#5 ⧺ 0#3 ⧺ 0#3 ⧺ 0#5 ⧺ 0#5
    fields := [⟨.rm, 16, 5⟩, ⟨.option, 13, 3⟩, ⟨.imm3, 10, 3⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩]
    cond := .imm3Le4 }

@[expose] def mkAddSubSh (id : String) (op : ArmXmlOp) (w : RegWidth)
    (sf opB sB : BitVec 1) : ArmXmlRow :=
  { encId := id, op, width := w
    fixedMask := 1#1 ⧺ 1#1 ⧺ 1#1 ⧺ 0b11111#5 ⧺ 0#2 ⧺ 1#1 ⧺ 0#5 ⧺ 0#6 ⧺ 0#5 ⧺ 0#5
    fixedVal  := sf  ⧺ opB ⧺ sB  ⧺ 0b01011#5 ⧺ 0#2 ⧺ 0#1 ⧺ 0#5 ⧺ 0#6 ⧺ 0#5 ⧺ 0#5
    fields := [⟨.shift, 22, 2⟩, ⟨.rm, 16, 5⟩, ⟨.imm6, 10, 6⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩]
    cond := .shiftNoRor w }

@[expose] def mkLogSh (id : String) (op : ArmXmlOp) (w : RegWidth)
    (sf : BitVec 1) (opc : BitVec 2) (nB : BitVec 1) : ArmXmlRow :=
  { encId := id, op, width := w
    fixedMask := 1#1 ⧺ 0b11#2 ⧺ 0b11111#5 ⧺ 0#2 ⧺ 1#1 ⧺ 0#5 ⧺ 0#6 ⧺ 0#5 ⧺ 0#5
    fixedVal  := sf  ⧺ opc    ⧺ 0b01010#5 ⧺ 0#2 ⧺ nB  ⧺ 0#5 ⧺ 0#6 ⧺ 0#5 ⧺ 0#5
    fields := [⟨.shift, 22, 2⟩, ⟨.rm, 16, 5⟩, ⟨.imm6, 10, 6⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩]
    cond := if w == .W32 then .imm6Lt32 else .none }

@[expose] def mkCondSel (id : String) (op : ArmXmlOp) (w : RegWidth)
    (sf opB o2 : BitVec 1) : ArmXmlRow :=
  { encId := id, op, width := w
    fixedMask := 1#1 ⧺ 1#1 ⧺ 0b111111111#9 ⧺ 0#5 ⧺ 0#4 ⧺ 1#1 ⧺ 1#1 ⧺ 0#5 ⧺ 0#5
    fixedVal  := sf  ⧺ opB ⧺ 0b011010100#9 ⧺ 0#5 ⧺ 0#4 ⧺ 0#1 ⧺ o2  ⧺ 0#5 ⧺ 0#5
    fields := [⟨.rm, 16, 5⟩, ⟨.cond, 12, 4⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] }

@[expose] def mkDp2 (id : String) (op : ArmXmlOp) (w : RegWidth)
    (sf : BitVec 1) (opc : BitVec 6) : ArmXmlRow :=
  { encId := id, op, width := w
    fixedMask := 1#1 ⧺ 0b1111111111#10 ⧺ 0#5 ⧺ 0b111111#6 ⧺ 0#5 ⧺ 0#5
    fixedVal  := sf  ⧺ 0b0011010110#10 ⧺ 0#5 ⧺ opc        ⧺ 0#5 ⧺ 0#5
    fields := [⟨.rm, 16, 5⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] }

@[expose] def mkDp1 (id : String) (op : ArmXmlOp) (w : RegWidth)
    (sf : BitVec 1) (opc : BitVec 6) : ArmXmlRow :=
  { encId := id, op, width := w
    fixedMask := 1#1 ⧺ 0b111111111111111#15 ⧺ 0b111111#6 ⧺ 0#5 ⧺ 0#5
    fixedVal  := sf  ⧺ 0b101101011000000#15 ⧺ opc        ⧺ 0#5 ⧺ 0#5
    fields := [⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] }

@[expose] def mkDp3 (id : String) (op : ArmXmlOp) (w : RegWidth)
    (sf : BitVec 1) (op31 : BitVec 3) (o0 : BitVec 1) : ArmXmlRow :=
  { encId := id, op, width := w
    fixedMask := 1#1 ⧺ 0b1111111#7 ⧺ 0b111#3 ⧺ 0#5 ⧺ 1#1 ⧺ 0#5 ⧺ 0#5 ⧺ 0#5
    fixedVal  := sf  ⧺ 0b0011011#7 ⧺ op31    ⧺ 0#5 ⧺ o0  ⧺ 0#5 ⧺ 0#5 ⧺ 0#5
    fields := [⟨.rm, 16, 5⟩, ⟨.ra, 10, 5⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] }

@[expose] def mkMulh (id : String) (op : ArmXmlOp) (op31 : BitVec 3) : ArmXmlRow :=
  { encId := id, op, width := .W64
    fixedMask := 1#1 ⧺ 0b1111111#7 ⧺ 0b111#3 ⧺ 0#5 ⧺ 1#1 ⧺ 0b11111#5 ⧺ 0#5 ⧺ 0#5
    fixedVal  := 1#1 ⧺ 0b0011011#7 ⧺ op31    ⧺ 0#5 ⧺ 0#1 ⧺ 0b11111#5 ⧺ 0#5 ⧺ 0#5
    fields := [⟨.rm, 16, 5⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] }

/-! ## 5. Declarative Official Arm `ISA_A64_xml` Encoding Table (17 Disjoint Groups, 148 Rows) -/

@[expose] def grpAddSubImm : ArmXmlGroup :=
  { name := "addsub_imm"
    grpMask := 0#3 ⧺ 0b111111#6 ⧺ 0#23
    grpVal  := 0#3 ⧺ 0b100010#6 ⧺ 0#23
    rows := [
      mkAddSubImm "ADD_32_addsub_imm"  .addImm  .W32 0#1 0#1 0#1,
      mkAddSubImm "ADD_64_addsub_imm"  .addImm  .W64 1#1 0#1 0#1,
      mkAddSubImm "ADDS_32_addsub_imm" .addsImm .W32 0#1 0#1 1#1,
      mkAddSubImm "ADDS_64_addsub_imm" .addsImm .W64 1#1 0#1 1#1,
      mkAddSubImm "SUB_32_addsub_imm"  .subImm  .W32 0#1 1#1 0#1,
      mkAddSubImm "SUB_64_addsub_imm"  .subImm  .W64 1#1 1#1 0#1,
      mkAddSubImm "SUBS_32_addsub_imm" .subsImm .W32 0#1 1#1 1#1,
      mkAddSubImm "SUBS_64_addsub_imm" .subsImm .W64 1#1 1#1 1#1
    ] }

@[expose] def grpLogImm : ArmXmlGroup :=
  { name := "log_imm"
    grpMask := 0#3 ⧺ 0b111111#6 ⧺ 0#23
    grpVal  := 0#3 ⧺ 0b100100#6 ⧺ 0#23
    rows := [
      mkLogImm32 "AND_32_log_imm"  .andImm  0#2,
      mkLogImm64 "AND_64_log_imm"  .andImm  0#2,
      mkLogImm32 "ORR_32_log_imm"  .orrImm  1#2,
      mkLogImm64 "ORR_64_log_imm"  .orrImm  1#2,
      mkLogImm32 "EOR_32_log_imm"  .eorImm  2#2,
      mkLogImm64 "EOR_64_log_imm"  .eorImm  2#2,
      mkLogImm32 "ANDS_32_log_imm" .andsImm 3#2,
      mkLogImm64 "ANDS_64_log_imm" .andsImm 3#2
    ] }

@[expose] def grpMoveWide : ArmXmlGroup :=
  { name := "movewide"
    grpMask := 0#3 ⧺ 0b111111#6 ⧺ 0#23
    grpVal  := 0#3 ⧺ 0b100101#6 ⧺ 0#23
    rows := [
      mkMovWide32 "MOVN_32_movewide" .movn 0#2,
      mkMovWide64 "MOVN_64_movewide" .movn 0#2,
      mkMovWide32 "MOVZ_32_movewide" .movz 2#2,
      mkMovWide64 "MOVZ_64_movewide" .movz 2#2,
      mkMovWide32 "MOVK_32_movewide" .movk 3#2,
      mkMovWide64 "MOVK_64_movewide" .movk 3#2
    ] }

@[expose] def grpBitfieldExtr : ArmXmlGroup :=
  { name := "bitfield_extract"
    grpMask := 0#3 ⧺ 0b11111#5 ⧺ 0#24
    grpVal  := 0#3 ⧺ 0b10011#5 ⧺ 0#24
    rows := [
      mkBitfield "SBFM_32M_bitfield" .sbfm .W32 0#1 0#2,
      mkBitfield "SBFM_64M_bitfield" .sbfm .W64 1#1 0#2,
      mkBitfield "UBFM_32M_bitfield" .ubfm .W32 0#1 2#2,
      mkBitfield "UBFM_64M_bitfield" .ubfm .W64 1#1 2#2,
      mkExtr     "EXTR_32_extract"   .W32 0#1,
      mkExtr     "EXTR_64_extract"   .W64 1#1
    ] }

@[expose] def grpBranchSys : ArmXmlGroup :=
  { name := "branch_sys"
    grpMask := 0#3 ⧺ 0b111#3 ⧺ 0#26
    grpVal  := 0#3 ⧺ 0b101#3 ⧺ 0#26
    rows := [
      { encId := "B_only_branch_imm", op := .b, width := .W64
        fixedMask := 0b111111#6 ⧺ 0#26, fixedVal := 0b000101#6 ⧺ 0#26
        fields := [⟨.imm26, 0, 26⟩] },
      { encId := "BL_only_branch_imm", op := .bl, width := .W64
        fixedMask := 0b111111#6 ⧺ 0#26, fixedVal := 0b100101#6 ⧺ 0#26
        fields := [⟨.imm26, 0, 26⟩] },
      { encId := "B_only_condbranch", op := .bCond, width := .W64
        fixedMask := 0b11111111#8 ⧺ 0#19 ⧺ 1#1 ⧺ 0#4
        fixedVal  := 0b01010100#8 ⧺ 0#19 ⧺ 0#1 ⧺ 0#4
        fields := [⟨.imm19, 5, 19⟩, ⟨.cond, 0, 4⟩] },
      { encId := "CBZ_32_compbranch", op := .cbz, width := .W32
        fixedMask := 1#1 ⧺ 0b111111#6 ⧺ 1#1 ⧺ 0#19 ⧺ 0#5
        fixedVal  := 0#1 ⧺ 0b011010#6 ⧺ 0#1 ⧺ 0#19 ⧺ 0#5
        fields := [⟨.imm19, 5, 19⟩, ⟨.rt, 0, 5⟩] },
      { encId := "CBZ_64_compbranch", op := .cbz, width := .W64
        fixedMask := 1#1 ⧺ 0b111111#6 ⧺ 1#1 ⧺ 0#19 ⧺ 0#5
        fixedVal  := 1#1 ⧺ 0b011010#6 ⧺ 0#1 ⧺ 0#19 ⧺ 0#5
        fields := [⟨.imm19, 5, 19⟩, ⟨.rt, 0, 5⟩] },
      { encId := "CBNZ_32_compbranch", op := .cbnz, width := .W32
        fixedMask := 1#1 ⧺ 0b111111#6 ⧺ 1#1 ⧺ 0#19 ⧺ 0#5
        fixedVal  := 0#1 ⧺ 0b011010#6 ⧺ 1#1 ⧺ 0#19 ⧺ 0#5
        fields := [⟨.imm19, 5, 19⟩, ⟨.rt, 0, 5⟩] },
      { encId := "CBNZ_64_compbranch", op := .cbnz, width := .W64
        fixedMask := 1#1 ⧺ 0b111111#6 ⧺ 1#1 ⧺ 0#19 ⧺ 0#5
        fixedVal  := 1#1 ⧺ 0b011010#6 ⧺ 1#1 ⧺ 0#19 ⧺ 0#5
        fields := [⟨.imm19, 5, 19⟩, ⟨.rt, 0, 5⟩] },
      { encId := "TBZ_only_testbranch", op := .tbz, width := .W64
        fixedMask := 0#1 ⧺ 0b111111#6 ⧺ 1#1 ⧺ 0#5 ⧺ 0#14 ⧺ 0#5
        fixedVal  := 0#1 ⧺ 0b011011#6 ⧺ 0#1 ⧺ 0#5 ⧺ 0#14 ⧺ 0#5
        fields := [⟨.b5, 31, 1⟩, ⟨.b40, 19, 5⟩, ⟨.imm14, 5, 14⟩, ⟨.rt, 0, 5⟩] },
      { encId := "TBNZ_only_testbranch", op := .tbnz, width := .W64
        fixedMask := 0#1 ⧺ 0b111111#6 ⧺ 1#1 ⧺ 0#5 ⧺ 0#14 ⧺ 0#5
        fixedVal  := 0#1 ⧺ 0b011011#6 ⧺ 1#1 ⧺ 0#5 ⧺ 0#14 ⧺ 0#5
        fields := [⟨.b5, 31, 1⟩, ⟨.b40, 19, 5⟩, ⟨.imm14, 5, 14⟩, ⟨.rt, 0, 5⟩] },
      { encId := "BR_64_branch_reg", op := .br, width := .W64
        fixedMask := 0b1111111#7 ⧺ 0b1111#4 ⧺ 0b11111111111#11 ⧺ 0#5 ⧺ 0b11111#5
        fixedVal  := 0b1101011#7 ⧺ 0b0000#4 ⧺ 0b11111000000#11 ⧺ 0#5 ⧺ 0b00000#5
        fields := [⟨.rn, 5, 5⟩] },
      { encId := "BLR_64_branch_reg", op := .blr, width := .W64
        fixedMask := 0b1111111#7 ⧺ 0b1111#4 ⧺ 0b11111111111#11 ⧺ 0#5 ⧺ 0b11111#5
        fixedVal  := 0b1101011#7 ⧺ 0b0001#4 ⧺ 0b11111000000#11 ⧺ 0#5 ⧺ 0b00000#5
        fields := [⟨.rn, 5, 5⟩] },
      { encId := "RET_64R_branch_reg", op := .ret, width := .W64
        fixedMask := 0b1111111#7 ⧺ 0b1111#4 ⧺ 0b11111111111#11 ⧺ 0#5 ⧺ 0b11111#5
        fixedVal  := 0b1101011#7 ⧺ 0b0010#4 ⧺ 0b11111000000#11 ⧺ 0#5 ⧺ 0b00000#5
        fields := [⟨.rn, 5, 5⟩] },
      { encId := "NOP_HI_hints", op := .nop, width := .W64
        fixedMask := 0xffffffff#32, fixedVal := 0xd503201f#32
        fields := [] }
    ] }

@[expose] def grpLoadLit : ArmXmlGroup :=
  { name := "loadlit"
    grpMask := 0#2 ⧺ 0b111111#6 ⧺ 0#24
    grpVal  := 0#2 ⧺ 0b011000#6 ⧺ 0#24
    rows := [
      { encId := "LDR_32_loadlit", op := .ldrLit, width := .W32
        fixedMask := 0b11#2 ⧺ 0b111111#6 ⧺ 0#19 ⧺ 0#5
        fixedVal  := 0b00#2 ⧺ 0b011000#6 ⧺ 0#19 ⧺ 0#5
        fields := [⟨.imm19, 5, 19⟩, ⟨.rt, 0, 5⟩] },
      { encId := "LDR_64_loadlit", op := .ldrLit, width := .W64
        fixedMask := 0b11#2 ⧺ 0b111111#6 ⧺ 0#19 ⧺ 0#5
        fixedVal  := 0b01#2 ⧺ 0b011000#6 ⧺ 0#19 ⧺ 0#5
        fields := [⟨.imm19, 5, 19⟩, ⟨.rt, 0, 5⟩] },
      { encId := "LDRSW_64_loadlit", op := .ldrswLit, width := .W64
        fixedMask := 0b11#2 ⧺ 0b111111#6 ⧺ 0#19 ⧺ 0#5
        fixedVal  := 0b10#2 ⧺ 0b011000#6 ⧺ 0#19 ⧺ 0#5
        fields := [⟨.imm19, 5, 19⟩, ⟨.rt, 0, 5⟩] }
    ] }

@[expose] def grpLdStPair : ArmXmlGroup :=
  { name := "ldstpair"
    grpMask := 0#2 ⧺ 0b11111#5 ⧺ 0#25
    grpVal  := 0#2 ⧺ 0b10100#5 ⧺ 0#25
    rows := [
      { encId := "LDP_32_ldstpair_off", op := .ldp, width := .W32
        fixedMask := 0b11#2 ⧺ 0b1111111#7 ⧺ 1#1 ⧺ 0#7 ⧺ 0#5 ⧺ 0#5 ⧺ 0#5
        fixedVal  := 0b00#2 ⧺ 0b1010010#7 ⧺ 1#1 ⧺ 0#7 ⧺ 0#5 ⧺ 0#5 ⧺ 0#5
        fields := [⟨.imm7, 15, 7⟩, ⟨.rt2, 10, 5⟩, ⟨.rn, 5, 5⟩, ⟨.rt, 0, 5⟩]
        cond := .ldpNoOverlap },
      { encId := "LDP_64_ldstpair_off", op := .ldp, width := .W64
        fixedMask := 0b11#2 ⧺ 0b1111111#7 ⧺ 1#1 ⧺ 0#7 ⧺ 0#5 ⧺ 0#5 ⧺ 0#5
        fixedVal  := 0b10#2 ⧺ 0b1010010#7 ⧺ 1#1 ⧺ 0#7 ⧺ 0#5 ⧺ 0#5 ⧺ 0#5
        fields := [⟨.imm7, 15, 7⟩, ⟨.rt2, 10, 5⟩, ⟨.rn, 5, 5⟩, ⟨.rt, 0, 5⟩]
        cond := .ldpNoOverlap },
      { encId := "STP_32_ldstpair_off", op := .stp, width := .W32
        fixedMask := 0b11#2 ⧺ 0b1111111#7 ⧺ 1#1 ⧺ 0#7 ⧺ 0#5 ⧺ 0#5 ⧺ 0#5
        fixedVal  := 0b00#2 ⧺ 0b1010010#7 ⧺ 0#1 ⧺ 0#7 ⧺ 0#5 ⧺ 0#5 ⧺ 0#5
        fields := [⟨.imm7, 15, 7⟩, ⟨.rt2, 10, 5⟩, ⟨.rn, 5, 5⟩, ⟨.rt, 0, 5⟩] },
      { encId := "STP_64_ldstpair_off", op := .stp, width := .W64
        fixedMask := 0b11#2 ⧺ 0b1111111#7 ⧺ 1#1 ⧺ 0#7 ⧺ 0#5 ⧺ 0#5 ⧺ 0#5
        fixedVal  := 0b10#2 ⧺ 0b1010010#7 ⧺ 0#1 ⧺ 0#7 ⧺ 0#5 ⧺ 0#5 ⧺ 0#5
        fields := [⟨.imm7, 15, 7⟩, ⟨.rt2, 10, 5⟩, ⟨.rn, 5, 5⟩, ⟨.rt, 0, 5⟩] },
      { encId := "LDP_32_ldstpair_post", op := .ldpPost, width := .W32
        fixedMask := 0b11#2 ⧺ 0b1111111#7 ⧺ 1#1 ⧺ 0#7 ⧺ 0#5 ⧺ 0#5 ⧺ 0#5
        fixedVal  := 0b00#2 ⧺ 0b1010001#7 ⧺ 1#1 ⧺ 0#7 ⧺ 0#5 ⧺ 0#5 ⧺ 0#5
        fields := [⟨.imm7, 15, 7⟩, ⟨.rt2, 10, 5⟩, ⟨.rn, 5, 5⟩, ⟨.rt, 0, 5⟩]
        cond := .ldpWbNoOverlap },
      { encId := "LDP_64_ldstpair_post", op := .ldpPost, width := .W64
        fixedMask := 0b11#2 ⧺ 0b1111111#7 ⧺ 1#1 ⧺ 0#7 ⧺ 0#5 ⧺ 0#5 ⧺ 0#5
        fixedVal  := 0b10#2 ⧺ 0b1010001#7 ⧺ 1#1 ⧺ 0#7 ⧺ 0#5 ⧺ 0#5 ⧺ 0#5
        fields := [⟨.imm7, 15, 7⟩, ⟨.rt2, 10, 5⟩, ⟨.rn, 5, 5⟩, ⟨.rt, 0, 5⟩]
        cond := .ldpWbNoOverlap },
      { encId := "STP_32_ldstpair_post", op := .stpPost, width := .W32
        fixedMask := 0b11#2 ⧺ 0b1111111#7 ⧺ 1#1 ⧺ 0#7 ⧺ 0#5 ⧺ 0#5 ⧺ 0#5
        fixedVal  := 0b00#2 ⧺ 0b1010001#7 ⧺ 0#1 ⧺ 0#7 ⧺ 0#5 ⧺ 0#5 ⧺ 0#5
        fields := [⟨.imm7, 15, 7⟩, ⟨.rt2, 10, 5⟩, ⟨.rn, 5, 5⟩, ⟨.rt, 0, 5⟩]
        cond := .stpWbNoOverlap },
      { encId := "STP_64_ldstpair_post", op := .stpPost, width := .W64
        fixedMask := 0b11#2 ⧺ 0b1111111#7 ⧺ 1#1 ⧺ 0#7 ⧺ 0#5 ⧺ 0#5 ⧺ 0#5
        fixedVal  := 0b10#2 ⧺ 0b1010001#7 ⧺ 0#1 ⧺ 0#7 ⧺ 0#5 ⧺ 0#5 ⧺ 0#5
        fields := [⟨.imm7, 15, 7⟩, ⟨.rt2, 10, 5⟩, ⟨.rn, 5, 5⟩, ⟨.rt, 0, 5⟩]
        cond := .stpWbNoOverlap },
      { encId := "LDP_32_ldstpair_pre", op := .ldpPre, width := .W32
        fixedMask := 0b11#2 ⧺ 0b1111111#7 ⧺ 1#1 ⧺ 0#7 ⧺ 0#5 ⧺ 0#5 ⧺ 0#5
        fixedVal  := 0b00#2 ⧺ 0b1010011#7 ⧺ 1#1 ⧺ 0#7 ⧺ 0#5 ⧺ 0#5 ⧺ 0#5
        fields := [⟨.imm7, 15, 7⟩, ⟨.rt2, 10, 5⟩, ⟨.rn, 5, 5⟩, ⟨.rt, 0, 5⟩]
        cond := .ldpWbNoOverlap },
      { encId := "LDP_64_ldstpair_pre", op := .ldpPre, width := .W64
        fixedMask := 0b11#2 ⧺ 0b1111111#7 ⧺ 1#1 ⧺ 0#7 ⧺ 0#5 ⧺ 0#5 ⧺ 0#5
        fixedVal  := 0b10#2 ⧺ 0b1010011#7 ⧺ 1#1 ⧺ 0#7 ⧺ 0#5 ⧺ 0#5 ⧺ 0#5
        fields := [⟨.imm7, 15, 7⟩, ⟨.rt2, 10, 5⟩, ⟨.rn, 5, 5⟩, ⟨.rt, 0, 5⟩]
        cond := .ldpWbNoOverlap },
      { encId := "STP_32_ldstpair_pre", op := .stpPre, width := .W32
        fixedMask := 0b11#2 ⧺ 0b1111111#7 ⧺ 1#1 ⧺ 0#7 ⧺ 0#5 ⧺ 0#5 ⧺ 0#5
        fixedVal  := 0b00#2 ⧺ 0b1010011#7 ⧺ 0#1 ⧺ 0#7 ⧺ 0#5 ⧺ 0#5 ⧺ 0#5
        fields := [⟨.imm7, 15, 7⟩, ⟨.rt2, 10, 5⟩, ⟨.rn, 5, 5⟩, ⟨.rt, 0, 5⟩]
        cond := .stpWbNoOverlap },
      { encId := "STP_64_ldstpair_pre", op := .stpPre, width := .W64
        fixedMask := 0b11#2 ⧺ 0b1111111#7 ⧺ 1#1 ⧺ 0#7 ⧺ 0#5 ⧺ 0#5 ⧺ 0#5
        fixedVal  := 0b10#2 ⧺ 0b1010011#7 ⧺ 0#1 ⧺ 0#7 ⧺ 0#5 ⧺ 0#5 ⧺ 0#5
        fields := [⟨.imm7, 15, 7⟩, ⟨.rt2, 10, 5⟩, ⟨.rn, 5, 5⟩, ⟨.rt, 0, 5⟩]
        cond := .stpWbNoOverlap }
    ] }

@[expose] def grpPcRel : ArmXmlGroup :=
  { name := "pcreladdr"
    grpMask := 0#3 ⧺ 0b11111#5 ⧺ 0#24
    grpVal  := 0#3 ⧺ 0b10000#5 ⧺ 0#24
    rows := [
      { encId := "ADR_only_pcreladdr", op := .adr, width := .W64
        fixedMask := 1#1 ⧺ 0#2 ⧺ 0b11111#5 ⧺ 0#19 ⧺ 0#5
        fixedVal  := 0#1 ⧺ 0#2 ⧺ 0b10000#5 ⧺ 0#19 ⧺ 0#5
        fields := [⟨.immlo, 29, 2⟩, ⟨.immhi, 5, 19⟩, ⟨.rd, 0, 5⟩] },
      { encId := "ADRP_only_pcreladdr", op := .adrp, width := .W64
        fixedMask := 1#1 ⧺ 0#2 ⧺ 0b11111#5 ⧺ 0#19 ⧺ 0#5
        fixedVal  := 1#1 ⧺ 0#2 ⧺ 0b10000#5 ⧺ 0#19 ⧺ 0#5
        fields := [⟨.immlo, 29, 2⟩, ⟨.immhi, 5, 19⟩, ⟨.rd, 0, 5⟩] }
    ] }

@[expose] def grpLdStPos : ArmXmlGroup :=
  { name := "ldst_pos"
    grpMask := 0#2 ⧺ 0b111111#6 ⧺ 0#24
    grpVal  := 0#2 ⧺ 0b111001#6 ⧺ 0#24
    rows := [
      mkLdStPos "STRB_32_ldst_pos"  .strbPos  .W32 0#2 0#2,
      mkLdStPos "LDRB_32_ldst_pos"  .ldrbPos  .W32 0#2 1#2,
      mkLdStPos "LDRSB_64_ldst_pos" .ldrsbPos .W64 0#2 2#2,
      mkLdStPos "LDRSB_32_ldst_pos" .ldrsbPos .W32 0#2 3#2,
      mkLdStPos "STRH_32_ldst_pos"  .strhPos  .W32 1#2 0#2,
      mkLdStPos "LDRH_32_ldst_pos"  .ldrhPos  .W32 1#2 1#2,
      mkLdStPos "LDRSH_64_ldst_pos" .ldrshPos .W64 1#2 2#2,
      mkLdStPos "LDRSH_32_ldst_pos" .ldrshPos .W32 1#2 3#2,
      mkLdStPos "STR_32_ldst_pos"   .strPos   .W32 2#2 0#2,
      mkLdStPos "LDR_32_ldst_pos"   .ldrPos   .W32 2#2 1#2,
      mkLdStPos "LDRSW_64_ldst_pos" .ldrswPos .W64 2#2 2#2,
      mkLdStPos "STR_64_ldst_pos"   .strPos   .W64 3#2 0#2,
      mkLdStPos "LDR_64_ldst_pos"   .ldrPos   .W64 3#2 1#2,
      mkLdStPos "PRFM_P_ldst_pos"   .prfmPos  .W64 3#2 2#2
    ] }

@[expose] def grpLdStReg : ArmXmlGroup :=
  { name := "ldst_regoff"
    grpMask := 0#2 ⧺ 0b111111#6 ⧺ 0#2 ⧺ 1#1 ⧺ 0#21
    grpVal  := 0#2 ⧺ 0b111000#6 ⧺ 0#2 ⧺ 1#1 ⧺ 0#21
    rows := [
      mkLdStReg "STRB_32BL_ldst_regoff"  .strbReg  .W32 0#2 0#2,
      mkLdStReg "LDRB_32BL_ldst_regoff"  .ldrbReg  .W32 0#2 1#2,
      mkLdStReg "LDRSB_64BL_ldst_regoff" .ldrsbReg .W64 0#2 2#2,
      mkLdStReg "LDRSB_32BL_ldst_regoff" .ldrsbReg .W32 0#2 3#2,
      mkLdStReg "STRH_32_ldst_regoff"    .strhReg  .W32 1#2 0#2,
      mkLdStReg "LDRH_32_ldst_regoff"    .ldrhReg  .W32 1#2 1#2,
      mkLdStReg "LDRSH_64_ldst_regoff"   .ldrshReg .W64 1#2 2#2,
      mkLdStReg "LDRSH_32_ldst_regoff"   .ldrshReg .W32 1#2 3#2,
      mkLdStReg "STR_32_ldst_regoff"     .strReg   .W32 2#2 0#2,
      mkLdStReg "LDR_32_ldst_regoff"     .ldrReg   .W32 2#2 1#2,
      mkLdStReg "LDRSW_64_ldst_regoff"   .ldrswReg .W64 2#2 2#2,
      mkLdStReg "STR_64_ldst_regoff"     .strReg   .W64 3#2 0#2,
      mkLdStReg "LDR_64_ldst_regoff"     .ldrReg   .W64 3#2 1#2,
      mkLdStReg "PRFM_P_ldst_regoff"     .prfmReg  .W64 3#2 2#2
    ] }

@[expose] def grpLdStUnscaled : ArmXmlGroup :=
  { name := "ldst_unscaled"
    grpMask := 0#2 ⧺ 0b111111#6 ⧺ 0#2 ⧺ 1#1 ⧺ 0#9 ⧺ 0b11#2 ⧺ 0#10
    grpVal  := 0#2 ⧺ 0b111000#6 ⧺ 0#2 ⧺ 0#1 ⧺ 0#9 ⧺ 0b00#2 ⧺ 0#10
    rows := [
      mkLdStUnscaled "STURB_32_ldst_unscaled"  .sturb  .W32 0#2 0#2,
      mkLdStUnscaled "LDURB_32_ldst_unscaled"  .ldurb  .W32 0#2 1#2,
      mkLdStUnscaled "LDURSB_64_ldst_unscaled" .ldursb .W64 0#2 2#2,
      mkLdStUnscaled "LDURSB_32_ldst_unscaled" .ldursb .W32 0#2 3#2,
      mkLdStUnscaled "STURH_32_ldst_unscaled"  .sturh  .W32 1#2 0#2,
      mkLdStUnscaled "LDURH_32_ldst_unscaled"  .ldurh  .W32 1#2 1#2,
      mkLdStUnscaled "LDURSH_64_ldst_unscaled" .ldursh .W64 1#2 2#2,
      mkLdStUnscaled "LDURSH_32_ldst_unscaled" .ldursh .W32 1#2 3#2,
      mkLdStUnscaled "STUR_32_ldst_unscaled"   .stur   .W32 2#2 0#2,
      mkLdStUnscaled "LDUR_32_ldst_unscaled"   .ldur   .W32 2#2 1#2,
      mkLdStUnscaled "LDURSW_64_ldst_unscaled" .ldursw .W64 2#2 2#2,
      mkLdStUnscaled "STUR_64_ldst_unscaled"   .stur   .W64 3#2 0#2,
      mkLdStUnscaled "LDUR_64_ldst_unscaled"   .ldur   .W64 3#2 1#2
    ] }

@[expose] def grpAddSubReg : ArmXmlGroup :=
  { name := "addsub_reg"
    grpMask := 0#3 ⧺ 0b11111#5 ⧺ 0#24
    grpVal  := 0#3 ⧺ 0b01011#5 ⧺ 0#24
    rows := [
      mkAddSubExt "ADD_32_addsub_ext"    .addExt  .W32 0#1 0#1 0#1,
      mkAddSubExt "ADD_64_addsub_ext"    .addExt  .W64 1#1 0#1 0#1,
      mkAddSubExt "ADDS_32_addsub_ext"   .addsExt .W32 0#1 0#1 1#1,
      mkAddSubExt "ADDS_64_addsub_ext"   .addsExt .W64 1#1 0#1 1#1,
      mkAddSubExt "SUB_32_addsub_ext"    .subExt  .W32 0#1 1#1 0#1,
      mkAddSubExt "SUB_64_addsub_ext"    .subExt  .W64 1#1 1#1 0#1,
      mkAddSubExt "SUBS_32_addsub_ext"   .subsExt .W32 0#1 1#1 1#1,
      mkAddSubExt "SUBS_64_addsub_ext"   .subsExt .W64 1#1 1#1 1#1,
      mkAddSubSh  "ADD_32_addsub_shift"  .addSh   .W32 0#1 0#1 0#1,
      mkAddSubSh  "ADD_64_addsub_shift"  .addSh   .W64 1#1 0#1 0#1,
      mkAddSubSh  "ADDS_32_addsub_shift" .addsSh  .W32 0#1 0#1 1#1,
      mkAddSubSh  "ADDS_64_addsub_shift" .addsSh  .W64 1#1 0#1 1#1,
      mkAddSubSh  "SUB_32_addsub_shift"  .subSh   .W32 0#1 1#1 0#1,
      mkAddSubSh  "SUB_64_addsub_shift"  .subSh   .W64 1#1 1#1 0#1,
      mkAddSubSh  "SUBS_32_addsub_shift" .subsSh  .W32 0#1 1#1 1#1,
      mkAddSubSh  "SUBS_64_addsub_shift" .subsSh  .W64 1#1 1#1 1#1
    ] }

@[expose] def grpLogShift : ArmXmlGroup :=
  { name := "log_shift"
    grpMask := 0#3 ⧺ 0b11111#5 ⧺ 0#24
    grpVal  := 0#3 ⧺ 0b01010#5 ⧺ 0#24
    rows := [
      mkLogSh "AND_32_log_shift"  .andSh  .W32 0#1 0#2 0#1,
      mkLogSh "AND_64_log_shift"  .andSh  .W64 1#1 0#2 0#1,
      mkLogSh "ORR_32_log_shift"  .orrSh  .W32 0#1 1#2 0#1,
      mkLogSh "ORR_64_log_shift"  .orrSh  .W64 1#1 1#2 0#1,
      mkLogSh "ORN_32_log_shift"  .ornSh  .W32 0#1 1#2 1#1,
      mkLogSh "ORN_64_log_shift"  .ornSh  .W64 1#1 1#2 1#1,
      mkLogSh "EOR_32_log_shift"  .eorSh  .W32 0#1 2#2 0#1,
      mkLogSh "EOR_64_log_shift"  .eorSh  .W64 1#1 2#2 0#1,
      mkLogSh "ANDS_32_log_shift" .andsSh .W32 0#1 3#2 0#1,
      mkLogSh "ANDS_64_log_shift" .andsSh .W64 1#1 3#2 0#1
    ] }

@[expose] def grpAddSubCarry : ArmXmlGroup :=
  { name := "addsub_carry"
    grpMask := 0#3 ⧺ 0b11111111#8 ⧺ 0#21
    grpVal  := 0#3 ⧺ 0b11010000#8 ⧺ 0#21
    rows := [
      { encId := "ADCS_32_addsub_carry", op := .adcs, width := .W32
        fixedMask := 1#1 ⧺ 1#1 ⧺ 0b111111111#9 ⧺ 0#5 ⧺ 0b111111#6 ⧺ 0#5 ⧺ 0#5
        fixedVal  := 0#1 ⧺ 0#1 ⧺ 0b111010000#9 ⧺ 0#5 ⧺ 0b000000#6 ⧺ 0#5 ⧺ 0#5
        fields := [⟨.rm, 16, 5⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] },
      { encId := "ADCS_64_addsub_carry", op := .adcs, width := .W64
        fixedMask := 1#1 ⧺ 1#1 ⧺ 0b111111111#9 ⧺ 0#5 ⧺ 0b111111#6 ⧺ 0#5 ⧺ 0#5
        fixedVal  := 1#1 ⧺ 0#1 ⧺ 0b111010000#9 ⧺ 0#5 ⧺ 0b000000#6 ⧺ 0#5 ⧺ 0#5
        fields := [⟨.rm, 16, 5⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] },
      { encId := "SBCS_32_addsub_carry", op := .sbcs, width := .W32
        fixedMask := 1#1 ⧺ 1#1 ⧺ 0b111111111#9 ⧺ 0#5 ⧺ 0b111111#6 ⧺ 0#5 ⧺ 0#5
        fixedVal  := 0#1 ⧺ 1#1 ⧺ 0b111010000#9 ⧺ 0#5 ⧺ 0b000000#6 ⧺ 0#5 ⧺ 0#5
        fields := [⟨.rm, 16, 5⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] },
      { encId := "SBCS_64_addsub_carry", op := .sbcs, width := .W64
        fixedMask := 1#1 ⧺ 1#1 ⧺ 0b111111111#9 ⧺ 0#5 ⧺ 0b111111#6 ⧺ 0#5 ⧺ 0#5
        fixedVal  := 1#1 ⧺ 1#1 ⧺ 0b111010000#9 ⧺ 0#5 ⧺ 0b000000#6 ⧺ 0#5 ⧺ 0#5
        fields := [⟨.rm, 16, 5⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] }
    ] }

@[expose] def grpCondCmp : ArmXmlGroup :=
  { name := "condcmp"
    grpMask := 0#3 ⧺ 0b11111111#8 ⧺ 0#21
    grpVal  := 0#3 ⧺ 0b11010010#8 ⧺ 0#21
    rows := [
      { encId := "CCMP_32_condcmp_reg", op := .ccmpReg, width := .W32
        fixedMask := 1#1 ⧺ 0b1111111111#10 ⧺ 0#5 ⧺ 0#4 ⧺ 0b11#2 ⧺ 0#5 ⧺ 1#1 ⧺ 0#4
        fixedVal  := 0#1 ⧺ 0b1111010010#10 ⧺ 0#5 ⧺ 0#4 ⧺ 0b00#2 ⧺ 0#5 ⧺ 0#1 ⧺ 0#4
        fields := [⟨.rm, 16, 5⟩, ⟨.cond, 12, 4⟩, ⟨.rn, 5, 5⟩, ⟨.nzcv, 0, 4⟩] },
      { encId := "CCMP_64_condcmp_reg", op := .ccmpReg, width := .W64
        fixedMask := 1#1 ⧺ 0b1111111111#10 ⧺ 0#5 ⧺ 0#4 ⧺ 0b11#2 ⧺ 0#5 ⧺ 1#1 ⧺ 0#4
        fixedVal  := 1#1 ⧺ 0b1111010010#10 ⧺ 0#5 ⧺ 0#4 ⧺ 0b00#2 ⧺ 0#5 ⧺ 0#1 ⧺ 0#4
        fields := [⟨.rm, 16, 5⟩, ⟨.cond, 12, 4⟩, ⟨.rn, 5, 5⟩, ⟨.nzcv, 0, 4⟩] },
      { encId := "CCMP_32_condcmp_imm", op := .ccmpImm, width := .W32
        fixedMask := 1#1 ⧺ 1#1 ⧺ 0b111111111#9 ⧺ 0#5 ⧺ 0#4 ⧺ 0b11#2 ⧺ 0#5 ⧺ 1#1 ⧺ 0#4
        fixedVal  := 0#1 ⧺ 1#1 ⧺ 0b111010010#9 ⧺ 0#5 ⧺ 0#4 ⧺ 0b10#2 ⧺ 0#5 ⧺ 0#1 ⧺ 0#4
        fields := [⟨.imm5, 16, 5⟩, ⟨.cond, 12, 4⟩, ⟨.rn, 5, 5⟩, ⟨.nzcv, 0, 4⟩] },
      { encId := "CCMP_64_condcmp_imm", op := .ccmpImm, width := .W64
        fixedMask := 1#1 ⧺ 1#1 ⧺ 0b111111111#9 ⧺ 0#5 ⧺ 0#4 ⧺ 0b11#2 ⧺ 0#5 ⧺ 1#1 ⧺ 0#4
        fixedVal  := 1#1 ⧺ 1#1 ⧺ 0b111010010#9 ⧺ 0#5 ⧺ 0#4 ⧺ 0b10#2 ⧺ 0#5 ⧺ 0#1 ⧺ 0#4
        fields := [⟨.imm5, 16, 5⟩, ⟨.cond, 12, 4⟩, ⟨.rn, 5, 5⟩, ⟨.nzcv, 0, 4⟩] },
      { encId := "CCMN_32_condcmp_imm", op := .ccmnImm, width := .W32
        fixedMask := 1#1 ⧺ 1#1 ⧺ 0b111111111#9 ⧺ 0#5 ⧺ 0#4 ⧺ 0b11#2 ⧺ 0#5 ⧺ 1#1 ⧺ 0#4
        fixedVal  := 0#1 ⧺ 0#1 ⧺ 0b111010010#9 ⧺ 0#5 ⧺ 0#4 ⧺ 0b10#2 ⧺ 0#5 ⧺ 0#1 ⧺ 0#4
        fields := [⟨.imm5, 16, 5⟩, ⟨.cond, 12, 4⟩, ⟨.rn, 5, 5⟩, ⟨.nzcv, 0, 4⟩] },
      { encId := "CCMN_64_condcmp_imm", op := .ccmnImm, width := .W64
        fixedMask := 1#1 ⧺ 1#1 ⧺ 0b111111111#9 ⧺ 0#5 ⧺ 0#4 ⧺ 0b11#2 ⧺ 0#5 ⧺ 1#1 ⧺ 0#4
        fixedVal  := 1#1 ⧺ 0#1 ⧺ 0b111010010#9 ⧺ 0#5 ⧺ 0#4 ⧺ 0b10#2 ⧺ 0#5 ⧺ 0#1 ⧺ 0#4
        fields := [⟨.imm5, 16, 5⟩, ⟨.cond, 12, 4⟩, ⟨.rn, 5, 5⟩, ⟨.nzcv, 0, 4⟩] }
    ] }

@[expose] def grpCondSel : ArmXmlGroup :=
  { name := "condsel"
    grpMask := 0#3 ⧺ 0b11111111#8 ⧺ 0#21
    grpVal  := 0#3 ⧺ 0b11010100#8 ⧺ 0#21
    rows := [
      mkCondSel "CSEL_32_condsel"  .csel  .W32 0#1 0#1 0#1,
      mkCondSel "CSEL_64_condsel"  .csel  .W64 1#1 0#1 0#1,
      mkCondSel "CSINC_32_condsel" .csinc .W32 0#1 0#1 1#1,
      mkCondSel "CSINC_64_condsel" .csinc .W64 1#1 0#1 1#1,
      mkCondSel "CSINV_32_condsel" .csinv .W32 0#1 1#1 0#1,
      mkCondSel "CSINV_64_condsel" .csinv .W64 1#1 1#1 0#1,
      mkCondSel "CSNEG_32_condsel" .csneg .W32 0#1 1#1 1#1,
      mkCondSel "CSNEG_64_condsel" .csneg .W64 1#1 1#1 1#1
    ] }

@[expose] def grpDp2Src : ArmXmlGroup :=
  { name := "dp_2src"
    grpMask := 0#1 ⧺ 0b1111111111#10 ⧺ 0#21
    grpVal  := 0#1 ⧺ 0b0011010110#10 ⧺ 0#21
    rows := [
      mkDp2 "UDIV_32_dp_2src" .udiv .W32 0#1 2#6,
      mkDp2 "UDIV_64_dp_2src" .udiv .W64 1#1 2#6,
      mkDp2 "SDIV_32_dp_2src" .sdiv .W32 0#1 3#6,
      mkDp2 "SDIV_64_dp_2src" .sdiv .W64 1#1 3#6,
      mkDp2 "LSLV_32_dp_2src" .lslv .W32 0#1 8#6,
      mkDp2 "LSLV_64_dp_2src" .lslv .W64 1#1 8#6,
      mkDp2 "LSRV_32_dp_2src" .lsrv .W32 0#1 9#6,
      mkDp2 "LSRV_64_dp_2src" .lsrv .W64 1#1 9#6,
      mkDp2 "ASRV_32_dp_2src" .asrv .W32 0#1 10#6,
      mkDp2 "ASRV_64_dp_2src" .asrv .W64 1#1 10#6,
      mkDp2 "RORV_32_dp_2src" .rorv .W32 0#1 11#6,
      mkDp2 "RORV_64_dp_2src" .rorv .W64 1#1 11#6
    ] }

@[expose] def grpDp1Src : ArmXmlGroup :=
  { name := "dp_1src"
    grpMask := 0#1 ⧺ 0b1111111111#10 ⧺ 0#21
    grpVal  := 0#1 ⧺ 0b1011010110#10 ⧺ 0#21
    rows := [
      mkDp1 "RBIT_32_dp_1src"  .rbit  .W32 0#1 0#6,
      mkDp1 "RBIT_64_dp_1src"  .rbit  .W64 1#1 0#6,
      mkDp1 "REV16_32_dp_1src" .rev16 .W32 0#1 1#6,
      mkDp1 "REV16_64_dp_1src" .rev16 .W64 1#1 1#6,
      mkDp1 "REV_32_dp_1src"   .rev   .W32 0#1 2#6,
      mkDp1 "REV_64_dp_1src"   .rev   .W64 1#1 3#6,
      mkDp1 "CLZ_32_dp_1src"   .clz   .W32 0#1 4#6,
      mkDp1 "CLZ_64_dp_1src"   .clz   .W64 1#1 4#6,
      mkDp1 "CLS_32_dp_1src"   .cls   .W32 0#1 5#6,
      mkDp1 "CLS_64_dp_1src"   .cls   .W64 1#1 5#6
    ] }

@[expose] def grpDp3Src : ArmXmlGroup :=
  { name := "dp_3src"
    grpMask := 0#3 ⧺ 0b11111#5 ⧺ 0#24
    grpVal  := 0#3 ⧺ 0b11011#5 ⧺ 0#24
    rows := [
      mkDp3  "MADD_32A_dp_3src"    .madd   .W32 0#1 0#3 0#1,
      mkDp3  "MADD_64A_dp_3src"    .madd   .W64 1#1 0#3 0#1,
      mkDp3  "MSUB_32A_dp_3src"    .msub   .W32 0#1 0#3 1#1,
      mkDp3  "MSUB_64A_dp_3src"    .msub   .W64 1#1 0#3 1#1,
      mkDp3  "SMADDL_64WA_dp_3src" .smaddl .W64 1#1 1#3 0#1,
      mkDp3  "UMADDL_64WA_dp_3src" .umaddl .W64 1#1 5#3 0#1,
      mkMulh "SMULH_64_dp_3src"    .smulh  2#3,
      mkMulh "UMULH_64_dp_3src"    .umulh  6#3
    ] }

/-- All 19 disjoint official scalar Arm `ISA_A64_xml` encoding groups (`173` rows). -/
@[expose] def armXmlGroups : List ArmXmlGroup :=
  [ grpAddSubImm, grpLogImm, grpMoveWide, grpBitfieldExtr, grpPcRel, grpBranchSys
  , grpLoadLit, grpLdStPair, grpLdStPos, grpLdStReg, grpLdStUnscaled
  , grpAddSubReg, grpLogShift, grpAddSubCarry, grpCondCmp, grpCondSel
  , grpDp2Src, grpDp1Src, grpDp3Src ]

/-- Flat table of all 173 official scalar Arm `ISA_A64_xml` `<regdiagram>` rows. -/
@[expose] def armXmlTable : List ArmXmlRow :=
  armXmlGroups.flatMap (·.rows)

/-! ## 6. Official Arm `ISA_A64_xml` Advanced SIMD / NEON & FP-GPR Groups (6 Groups, 32 Rows) -/

@[expose] def mkSimdLdStPos (id : String) (op : ArmXmlOp) (sz opc : BitVec 2) : ArmXmlRow :=
  { encId := id, op, width := .W64
    fixedMask := 0b11#2 ⧺ 0b111111#6 ⧺ 0b11#2 ⧺ 0#12 ⧺ 0#5 ⧺ 0#5
    fixedVal  := sz     ⧺ 0b111101#6 ⧺ opc    ⧺ 0#12 ⧺ 0#5 ⧺ 0#5
    fields := [⟨.imm12, 10, 12⟩, ⟨.rn, 5, 5⟩, ⟨.rt, 0, 5⟩] }

@[expose] def mkSimdLdStReg (id : String) (op : ArmXmlOp) (sz opc : BitVec 2) : ArmXmlRow :=
  { encId := id, op, width := .W64
    fixedMask := 0b11#2 ⧺ 0b111111#6 ⧺ 0b11#2 ⧺ 1#1 ⧺ 0#5 ⧺ 0#3 ⧺ 0#1 ⧺ 0b11#2 ⧺ 0#5 ⧺ 0#5
    fixedVal  := sz     ⧺ 0b111100#6 ⧺ opc    ⧺ 1#1 ⧺ 0#5 ⧺ 0#3 ⧺ 0#1 ⧺ 0b10#2 ⧺ 0#5 ⧺ 0#5
    fields := [⟨.rm, 16, 5⟩, ⟨.option, 13, 3⟩, ⟨.sBit, 12, 1⟩, ⟨.rn, 5, 5⟩, ⟨.rt, 0, 5⟩]
    cond := .memExtOpt }

@[expose] def mkSimdLdStUnscaled (id : String) (op : ArmXmlOp) (sz opc : BitVec 2) : ArmXmlRow :=
  { encId := id, op, width := .W64
    fixedMask := 0b11#2 ⧺ 0b111111#6 ⧺ 0b11#2 ⧺ 1#1 ⧺ 0#9 ⧺ 0b11#2 ⧺ 0#5 ⧺ 0#5
    fixedVal  := sz     ⧺ 0b111100#6 ⧺ opc    ⧺ 0#1 ⧺ 0#9 ⧺ 0b00#2 ⧺ 0#5 ⧺ 0#5
    fields := [⟨.imm9, 12, 9⟩, ⟨.rn, 5, 5⟩, ⟨.rt, 0, 5⟩] }

@[expose] def mkSimdSame (id : String) (op : ArmXmlOp) (u : BitVec 1) (sz : BitVec 2)
    (opc5 : BitVec 5) : ArmXmlRow :=
  { encId := id, op, width := .W64
    fixedMask := 0b111#3 ⧺ 0b11111#5 ⧺ 0b11#2 ⧺ 1#1 ⧺ 0#5 ⧺ 0b11111#5 ⧺ 1#1 ⧺ 0#5 ⧺ 0#5
    fixedVal  := 0#1 ⧺ 1#1 ⧺ u ⧺ 0b01110#5 ⧺ sz ⧺ 1#1 ⧺ 0#5 ⧺ opc5 ⧺ 1#1 ⧺ 0#5 ⧺ 0#5
    fields := [⟨.rm, 16, 5⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] }

@[expose] def grpSimdLdStPos : ArmXmlGroup :=
  { name := "simd_ldst_pos"
    grpMask := 0#2 ⧺ 0b111111#6 ⧺ 0#24
    grpVal  := 0#2 ⧺ 0b111101#6 ⧺ 0#24
    rows := [
      mkSimdLdStPos "STR_D_ldst_pos" .vstr64Pos  3#2 0#2,
      mkSimdLdStPos "LDR_D_ldst_pos" .vldr64Pos  3#2 1#2,
      mkSimdLdStPos "STR_Q_ldst_pos" .vstr128Pos 0#2 2#2,
      mkSimdLdStPos "LDR_Q_ldst_pos" .vldr128Pos 0#2 3#2
    ] }

@[expose] def grpSimdLdStReg : ArmXmlGroup :=
  { name := "simd_ldst_regoff"
    grpMask := 0#2 ⧺ 0b111111#6 ⧺ 0#2 ⧺ 1#1 ⧺ 0#21
    grpVal  := 0#2 ⧺ 0b111100#6 ⧺ 0#2 ⧺ 1#1 ⧺ 0#21
    rows := [
      mkSimdLdStReg "STR_D_ldst_regoff" .vstr64Reg  3#2 0#2,
      mkSimdLdStReg "LDR_D_ldst_regoff" .vldr64Reg  3#2 1#2,
      mkSimdLdStReg "STR_Q_ldst_regoff" .vstr128Reg 0#2 2#2,
      mkSimdLdStReg "LDR_Q_ldst_regoff" .vldr128Reg 0#2 3#2
    ] }

@[expose] def grpSimdLdStUnscaled : ArmXmlGroup :=
  { name := "simd_ldst_unscaled"
    grpMask := 0#2 ⧺ 0b111111#6 ⧺ 0#2 ⧺ 1#1 ⧺ 0#9 ⧺ 0b11#2 ⧺ 0#10
    grpVal  := 0#2 ⧺ 0b111100#6 ⧺ 0#2 ⧺ 0#1 ⧺ 0#9 ⧺ 0b00#2 ⧺ 0#10
    rows := [
      mkSimdLdStUnscaled "STUR_D_ldst_unscaled" .vstur64  3#2 0#2,
      mkSimdLdStUnscaled "LDUR_D_ldst_unscaled" .vldur64  3#2 1#2,
      mkSimdLdStUnscaled "STUR_Q_ldst_unscaled" .vstur128 0#2 2#2,
      mkSimdLdStUnscaled "LDUR_Q_ldst_unscaled" .vldur128 0#2 3#2
    ] }

@[expose] def grpSimdReg : ArmXmlGroup :=
  { name := "simd_reg"
    grpMask := 1#1 ⧺ 0#2 ⧺ 0b11111#5 ⧺ 0#24
    grpVal  := 0#1 ⧺ 0#2 ⧺ 0b01110#5 ⧺ 0#24
    rows := [
      mkSimdSame "ADD_4S_asimdsame"  .vadd4s  0#1 2#2 0b10000#5,
      mkSimdSame "ADD_2D_asimdsame"  .vadd2d  0#1 3#2 0b10000#5,
      mkSimdSame "SUB_4S_asimdsame"  .vsub4s  1#1 2#2 0b10000#5,
      mkSimdSame "SUB_2D_asimdsame"  .vsub2d  1#1 3#2 0b10000#5,
      mkSimdSame "AND_16B_asimdsame" .vand16b 0#1 0#2 0b00011#5,
      mkSimdSame "ORR_16B_asimdsame" .vorr16b 0#1 2#2 0b00011#5,
      mkSimdSame "EOR_16B_asimdsame" .veor16b 1#1 0#2 0b00011#5,
      mkSimdSame "BSL_16B_asimdsame" .bsl16b  1#1 1#2 0b00011#5,
      { encId := "NOT_16B_asimdmisc", op := .vmvn16b, width := .W64
        fixedMask := 0xfffffc00#32, fixedVal := 0x6e205800#32
        fields := [⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] },
      { encId := "ZIP1_2D_asimdperm", op := .zip12d, width := .W64
        fixedMask := 0xffe0fc00#32, fixedVal := 0x4ec03800#32
        fields := [⟨.rm, 16, 5⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] },
      { encId := "EXT_16B_asimdext", op := .ext16b, width := .W64
        fixedMask := 0xffe08400#32, fixedVal := 0x6e000000#32
        fields := [⟨.rm, 16, 5⟩, ⟨.imm4, 11, 4⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] },
      { encId := "INS_D1_asimdins", op := .insD1X, width := .W64
        fixedMask := 0xfffffc00#32, fixedVal := 0x4e181c00#32
        fields := [⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] },
      { encId := "UMOV_32S_asimdins", op := .umovWS, width := .W64
        fixedMask := 0xffe7fc00#32, fixedVal := 0x0e043c00#32
        fields := [⟨.idx2, 19, 2⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] },
      { encId := "UMOV_64D1_asimdins", op := .umovXD1, width := .W64
        fixedMask := 0xfffffc00#32, fixedVal := 0x4e183c00#32
        fields := [⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] }
    ] }

@[expose] def grpSimdShift : ArmXmlGroup :=
  { name := "simd_shift"
    grpMask := 0b11#2 ⧺ 0#1 ⧺ 0b11111#5 ⧺ 0#24
    grpVal  := 0b01#2 ⧺ 0#1 ⧺ 0b01111#5 ⧺ 0#24
    rows := [
      { encId := "SHL_4S_asimdshf", op := .vshl4s, width := .W64
        fixedMask := 0xffe0fc00#32, fixedVal := 0x4f205400#32
        fields := [⟨.imm5, 16, 5⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] },
      { encId := "SHL_2D_asimdshf", op := .vshl2d, width := .W64
        fixedMask := 0xffc0fc00#32, fixedVal := 0x4f405400#32
        fields := [⟨.imm6, 16, 6⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] },
      { encId := "USHR_4S_asimdshf", op := .vushr4s, width := .W64
        fixedMask := 0xffe0fc00#32, fixedVal := 0x6f200400#32
        fields := [⟨.imm5, 16, 5⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] },
      { encId := "USHR_2D_asimdshf", op := .vushr2d, width := .W64
        fixedMask := 0xffc0fc00#32, fixedVal := 0x6f400400#32
        fields := [⟨.imm6, 16, 6⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] }
    ] }

@[expose] def grpFloat2Int : ArmXmlGroup :=
  { name := "float2int"
    grpMask := 0b11111111#8 ⧺ 0#24
    grpVal  := 0b10011110#8 ⧺ 0#24
    rows := [
      { encId := "FMOV_D64_float2int", op := .fmovDX, width := .W64
        fixedMask := 0xfffffc00#32, fixedVal := 0x9e670000#32
        fields := [⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] },
      { encId := "FMOV_64D_float2int", op := .fmovXD, width := .W64
        fixedMask := 0xfffffc00#32, fixedVal := 0x9e660000#32
        fields := [⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] }
    ] }

/-- All 6 disjoint official Arm `ISA_A64_xml` Advanced SIMD / NEON & FP-GPR groups (`32` rows). -/
@[expose] def armXmlNeonGroups : List ArmXmlGroup :=
  [ grpSimdLdStPos, grpSimdLdStReg, grpSimdLdStUnscaled
  , grpSimdReg, grpSimdShift, grpFloat2Int ]

/-- Flat table of all 32 official Arm `ISA_A64_xml` NEON & FP-GPR `<regdiagram>` rows. -/
@[expose] def armXmlNeonTable : List ArmXmlRow :=
  armXmlNeonGroups.flatMap (·.rows)

/-- Combined list of all 25 disjoint Arm `ISA_A64_xml` groups (`173` scalar + `32` NEON = `205`). -/
@[expose] def armXmlAllGroups : List ArmXmlGroup :=
  armXmlGroups ++ armXmlNeonGroups

/-- Combined flat table of all 205 official Arm `ISA_A64_xml` `<regdiagram>` rows. -/
@[expose] def armXmlAllTable : List ArmXmlRow :=
  armXmlAllGroups.flatMap (·.rows)

/-- Declarative AArch64 word decoder grounded directly in `armXmlAllTable` (`205` rows). -/
@[expose] def decodeWord (word : BitVec 32) : Option ArmXmlDecoded :=
  (armXmlAllTable.find? (matchRow · word)).map (mkDecoded · word)

end LeanQbe.T.Arm64.AsmV2
