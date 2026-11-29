module

public import Kraken.AArch64.Syntax

/-!
# AArch64 M0 Resolved Instructions, Bitfield Codecs & Logical Bitmask Inverse

Defines `ResolvedInstr` covering all 68 codegen-reachable plus 3 frame/align (`BLR`, `BR`, `NOP`)
`Kraken.AArch64.Operation` constructors with resolved PC-relative offsets and bit-exact
fields, together with bijective/checked register, condition, extension, shift, and ARMv8-A
`DecodeBitMasks` logical-immediate pack/unpack helpers.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Arm64.Asm

/-- Resolved memory offset for single-register AArch64 loads/stores. -/
inductive ResolvedMemOff where
  | uimm12 (imm12 : BitVec 12)
  | reg (rm : XRegOrXzr) (ext : MemExtend)
  deriving Repr, BEq, DecidableEq

/-- Resolved memory operand `[base, off]` for single-register AArch64 loads/stores. -/
structure ResolvedMemAddr where
  base : RegOrSp .W64
  off : ResolvedMemOff
  deriving Repr, BEq, DecidableEq

/-- Resolved load source: either memory address or PC-relative literal pool/label `imm19`. -/
inductive ResolvedAddrOrLit where
  | addr (a : ResolvedMemAddr)
  | lit (imm19 : BitVec 19)
  deriving Repr, BEq, DecidableEq

/-- Resolved 32-bit AArch64 instruction covering all 68 reachable + 3 frame/align ctors. -/
inductive ResolvedInstr where
  -- Class 1 (imm part)
  | addImm (w : RegWidth) (rd rn : RegOrSp w) (imm12 : BitVec 12) (sh : ImmShift)
  | addsImm (w : RegWidth) (rd : RegOrZr w) (rn : RegOrSp w) (imm12 : BitVec 12) (sh : ImmShift)
  | subImm (w : RegWidth) (rd rn : RegOrSp w) (imm12 : BitVec 12) (sh : ImmShift)
  | subsImm (w : RegWidth) (rd : RegOrZr w) (rn : RegOrSp w) (imm12 : BitVec 12) (sh : ImmShift)
  | andImm (w : RegWidth) (rd : RegOrSp w) (rn : RegOrZr w) (imm : BitVec 64)
  | orrImm (w : RegWidth) (rd : RegOrSp w) (rn : RegOrZr w) (imm : BitVec 64)
  | eorImm (w : RegWidth) (rd : RegOrSp w) (rn : RegOrZr w) (imm : BitVec 64)
  | andsImm (w : RegWidth) (rd rn : RegOrZr w) (imm : BitVec 64)
  | movn (w : RegWidth) (rd : RegOrZr w) (imm16 : BitVec 16) (sh : MovShift w)
  | movz (w : RegWidth) (rd : RegOrZr w) (imm16 : BitVec 16) (sh : MovShift w)
  | movk (w : RegWidth) (rd : RegOrZr w) (imm16 : BitVec 16) (sh : MovShift w)
  | sbfm (w : RegWidth) (rd rn : RegOrZr w) (immr imms : BitVec 6)
  | ubfm (w : RegWidth) (rd rn : RegOrZr w) (immr imms : BitVec 6)
  | extr (w : RegWidth) (rd rn rm : RegOrZr w) (lsb : BitVec 6)
  -- Class 2: Branches & System
  | b (imm26 : BitVec 26)
  | bl (imm26 : BitVec 26)
  | bCond (cond : CondCode) (imm19 : BitVec 19)
  | cbz (w : RegWidth) (rt : RegOrZr w) (imm19 : BitVec 19)
  | cbnz (w : RegWidth) (rt : RegOrZr w) (imm19 : BitVec 19)
  | tbz (w : RegWidth) (rt : RegOrZr w) (bit : BitVec 6) (imm14 : BitVec 14)
  | tbnz (w : RegWidth) (rt : RegOrZr w) (bit : BitVec 6) (imm14 : BitVec 14)
  | blr (rn : RegOrZr .W64)
  | br (rn : RegOrZr .W64)
  | ret (rn : RegOrZr .W64)
  | nop
  -- Class 3: Loads / Stores
  | ldr (w : RegWidth) (rt : RegOrZr w) (src : ResolvedAddrOrLit)
  | str (w : RegWidth) (rt : RegOrZr w) (dst : ResolvedMemAddr)
  | ldp (w : RegWidth) (rt1 rt2 : RegOrZr w) (rn : RegOrSp .W64) (imm7 : BitVec 7)
  | stp (w : RegWidth) (rt1 rt2 : RegOrZr w) (rn : RegOrSp .W64) (imm7 : BitVec 7)
  | ldrb (rt : RegOrZr .W32) (src : ResolvedMemAddr)
  | strb (rt : RegOrZr .W32) (dst : ResolvedMemAddr)
  | ldrsb (w : RegWidth) (rt : RegOrZr w) (src : ResolvedMemAddr)
  | ldrh (rt : RegOrZr .W32) (src : ResolvedMemAddr)
  | strh (rt : RegOrZr .W32) (dst : ResolvedMemAddr)
  | ldrsh (w : RegWidth) (rt : RegOrZr w) (src : ResolvedMemAddr)
  | ldrsw (rt : RegOrZr .W64) (src : ResolvedAddrOrLit)
  -- Class 4: Data Proc Reg (Add/Sub ext & shifted)
  | addExt (w : RegWidth) (rd rn : RegOrSp w) (rm : XRegOrXzr) (ext : Extend)
  | addsExt (w : RegWidth) (rd : RegOrZr w) (rn : RegOrSp w) (rm : XRegOrXzr) (ext : Extend)
  | subExt (w : RegWidth) (rd rn : RegOrSp w) (rm : XRegOrXzr) (ext : Extend)
  | subsExt (w : RegWidth) (rd : RegOrZr w) (rn : RegOrSp w) (rm : XRegOrXzr) (ext : Extend)
  | addSh (w : RegWidth) (rd rn rm : RegOrZr w) (sh : ShiftType) (amt : BitVec 6)
  | addsSh (w : RegWidth) (rd rn rm : RegOrZr w) (sh : ShiftType) (amt : BitVec 6)
  | subSh (w : RegWidth) (rd rn rm : RegOrZr w) (sh : ShiftType) (amt : BitVec 6)
  | subsSh (w : RegWidth) (rd rn rm : RegOrZr w) (sh : ShiftType) (amt : BitVec 6)
  -- Class 5: Data Proc Reg (Logical)
  | andSh (w : RegWidth) (rd rn rm : RegOrZr w) (sh : ShiftType) (amt : BitVec 6)
  | orrSh (w : RegWidth) (rd rn rm : RegOrZr w) (sh : ShiftType) (amt : BitVec 6)
  | ornSh (w : RegWidth) (rd rn rm : RegOrZr w) (sh : ShiftType) (amt : BitVec 6)
  | eorSh (w : RegWidth) (rd rn rm : RegOrZr w) (sh : ShiftType) (amt : BitVec 6)
  | andsSh (w : RegWidth) (rd rn rm : RegOrZr w) (sh : ShiftType) (amt : BitVec 6)
  -- Class 6: Add/Sub w/ Carry, Conditional Compare, Conditional Select
  | adcs (w : RegWidth) (rd rn rm : RegOrZr w)
  | sbcs (w : RegWidth) (rd rn rm : RegOrZr w)
  | ccmpReg (w : RegWidth) (rn rm : RegOrZr w) (nzcv : BitVec 4) (cond : CondCode)
  | ccmpImm (w : RegWidth) (rn : RegOrZr w) (imm5 : BitVec 5) (nzcv : BitVec 4) (cond : CondCode)
  | ccmnImm (w : RegWidth) (rn : RegOrZr w) (imm5 : BitVec 5) (nzcv : BitVec 4) (cond : CondCode)
  | csel (w : RegWidth) (rd rn rm : RegOrZr w) (cond : CondCode)
  | csinc (w : RegWidth) (rd rn rm : RegOrZr w) (cond : CondCode)
  | csinv (w : RegWidth) (rd rn rm : RegOrZr w) (cond : CondCode)
  | csneg (w : RegWidth) (rd rn rm : RegOrZr w) (cond : CondCode)
  -- Class 7: 2-src & 1-src
  | udiv (w : RegWidth) (rd rn rm : RegOrZr w)
  | sdiv (w : RegWidth) (rd rn rm : RegOrZr w)
  | lslv (w : RegWidth) (rd rn rm : RegOrZr w)
  | lsrv (w : RegWidth) (rd rn rm : RegOrZr w)
  | asrv (w : RegWidth) (rd rn rm : RegOrZr w)
  | rorv (w : RegWidth) (rd rn rm : RegOrZr w)
  | rbit (w : RegWidth) (rd rn : RegOrZr w)
  | rev16 (w : RegWidth) (rd rn : RegOrZr w)
  | rev (w : RegWidth) (rd rn : RegOrZr w)
  | clz (w : RegWidth) (rd rn : RegOrZr w)
  | cls (w : RegWidth) (rd rn : RegOrZr w)
  -- Class 8: 3-src Multiply
  | madd (w : RegWidth) (rd rn rm ra : RegOrZr w)
  | msub (w : RegWidth) (rd rn rm ra : RegOrZr w)
  | smaddl (rd : RegOrZr .W64) (rn rm : RegOrZr .W32) (ra : RegOrZr .W64)
  | umaddl (rd : RegOrZr .W64) (rn rm : RegOrZr .W32) (ra : RegOrZr .W64)
  | smulh (rd rn rm : RegOrZr .W64)
  | umulh (rd rn rm : RegOrZr .W64)
  deriving Repr, DecidableEq

instance : BEq ResolvedInstr := ⟨fun a b => decide (a = b)⟩

/-! ## Bitfield Enum Encoders / Decoders -/

def encWidth : RegWidth → BitVec 1
  | .W32 => 0#1
  | .W64 => 1#1

def decWidth (b : BitVec 1) : RegWidth :=
  if b == 0#1 then .W32 else .W64

def encXReg : XReg → BitVec 5
  | .X0 => 0#5 | .X1 => 1#5 | .X2 => 2#5 | .X3 => 3#5
  | .X4 => 4#5 | .X5 => 5#5 | .X6 => 6#5 | .X7 => 7#5
  | .X8 => 8#5 | .X9 => 9#5 | .X10 => 10#5 | .X11 => 11#5
  | .X12 => 12#5 | .X13 => 13#5 | .X14 => 14#5 | .X15 => 15#5
  | .X16 => 16#5 | .X17 => 17#5 | .X18 => 18#5 | .X19 => 19#5
  | .X20 => 20#5 | .X21 => 21#5 | .X22 => 22#5 | .X23 => 23#5
  | .X24 => 24#5 | .X25 => 25#5 | .X26 => 26#5 | .X27 => 27#5
  | .X28 => 28#5 | .X29 => 29#5 | .X30 => 30#5

def encXRegOrSp : XRegOrSp → BitVec 5
  | .reg r => encXReg r
  | .SP => 31#5

def encXRegOrZr : XRegOrXzr → BitVec 5
  | .reg r => encXReg r
  | .XZR => 31#5

def encRegOrSp {w} : RegOrSp w → BitVec 5
  | .low r _ => encXRegOrSp r

def encRegOrZr {w} : RegOrZr w → BitVec 5
  | .low r _ => encXRegOrZr r

def decXRegOrSp (v : BitVec 5) : XRegOrSp :=
  match v.toNat with
  | 0 => .reg .X0 | 1 => .reg .X1 | 2 => .reg .X2 | 3 => .reg .X3
  | 4 => .reg .X4 | 5 => .reg .X5 | 6 => .reg .X6 | 7 => .reg .X7
  | 8 => .reg .X8 | 9 => .reg .X9 | 10 => .reg .X10 | 11 => .reg .X11
  | 12 => .reg .X12 | 13 => .reg .X13 | 14 => .reg .X14 | 15 => .reg .X15
  | 16 => .reg .X16 | 17 => .reg .X17 | 18 => .reg .X18 | 19 => .reg .X19
  | 20 => .reg .X20 | 21 => .reg .X21 | 22 => .reg .X22 | 23 => .reg .X23
  | 24 => .reg .X24 | 25 => .reg .X25 | 26 => .reg .X26 | 27 => .reg .X27
  | 28 => .reg .X28 | 29 => .reg .X29 | 30 => .reg .X30 | _ => .SP

def decXRegOrZr (v : BitVec 5) : XRegOrXzr :=
  match decXRegOrSp v with
  | .reg r => .reg r
  | .SP => .XZR

def decRegOrSp (w : RegWidth) (v : BitVec 5) : RegOrSp w :=
  .low (decXRegOrSp v) w

def decRegOrZr (w : RegWidth) (v : BitVec 5) : RegOrZr w :=
  .low (decXRegOrZr v) w

def encCond : CondCode → BitVec 4
  | .EQ => 0#4 | .NE => 1#4 | .CS => 2#4 | .CC => 3#4
  | .MI => 4#4 | .PL => 5#4 | .VS => 6#4 | .VC => 7#4
  | .HI => 8#4 | .LS => 9#4 | .GE => 10#4 | .LT => 11#4
  | .GT => 12#4 | .LE => 13#4 | .AL => 14#4 | .NV => 15#4

def decCond (v : BitVec 4) : CondCode :=
  match v.toNat with
  | 0 => .EQ | 1 => .NE | 2 => .CS | 3 => .CC
  | 4 => .MI | 5 => .PL | 6 => .VS | 7 => .VC
  | 8 => .HI | 9 => .LS | 10 => .GE | 11 => .LT
  | 12 => .GT | 13 => .LE | 14 => .AL | _ => .NV

def encImmShift : ImmShift → BitVec 1
  | .S0 => 0#1
  | .S12 => 1#1

def decImmShift (b : BitVec 1) : ImmShift :=
  if b == 0#1 then .S0 else .S12

def encMovShift {w} : MovShift w → BitVec 2
  | .LSL0 => 0#2
  | .LSL16 => 1#2
  | .LSL32 => 2#2
  | .LSL48 => 3#2

def decMovShift (w : RegWidth) (hw : BitVec 2) : Option (MovShift w) :=
  match w, hw.toNat with
  | .W32, 0 => some .LSL0
  | .W32, 1 => some .LSL16
  | .W64, 0 => some .LSL0
  | .W64, 1 => some .LSL16
  | .W64, 2 => some .LSL32
  | .W64, 3 => some .LSL48
  | _, _ => none

def encShiftType : ShiftType → BitVec 2
  | .LSL => 0#2
  | .LSR => 1#2
  | .ASR => 2#2
  | .ROR => 3#2

def decShiftType (v : BitVec 2) : ShiftType :=
  match v.toNat with
  | 0 => .LSL
  | 1 => .LSR
  | 2 => .ASR
  | _ => .ROR

def encExtendType : ExtendType → BitVec 3
  | .UXTB => 0#3 | .SXTB => 4#3
  | .UXTH => 1#3 | .SXTH => 5#3
  | .UXTW => 2#3 | .SXTW => 6#3
  | .UXTX => 3#3 | .SXTX => 7#3

def decExtendType (v : BitVec 3) : ExtendType :=
  match v.toNat with
  | 0 => .UXTB | 1 => .UXTH | 2 => .UXTW | 3 => .UXTX
  | 4 => .SXTB | 5 => .SXTH | 6 => .SXTW | _ => .SXTX

def encExtendAmount : ExtendAmount → BitVec 3
  | .E0 => 0#3 | .E1 => 1#3 | .E2 => 2#3 | .E3 => 3#3 | .E4 => 4#3

def decExtendAmount (v : BitVec 3) : Option ExtendAmount :=
  match v.toNat with
  | 0 => some .E0 | 1 => some .E1 | 2 => some .E2 | 3 => some .E3 | 4 => some .E4
  | _ => none

def encMemExtendType : MemExtendType → BitVec 3
  | .UXTW => 2#3
  | .UXTX => 3#3
  | .SXTW => 6#3
  | .SXTX => 7#3

def decMemExtendType (v : BitVec 3) : Option MemExtendType :=
  match v.toNat with
  | 2 => some .UXTW
  | 3 => some .UXTX
  | 6 => some .SXTW
  | 7 => some .SXTX
  | _ => none

/-- Encode `MemExtendAmount` as `S` bit for access byte scale `1`, `2`, `4`, or `8`.
Byte accesses (`scale = 1`) always set `S = 1` to match GAS/`llvm-mc` on explicit `#0`. -/
def encMemExtendS (scale : Nat) (amt : MemExtendAmount) : BitVec 1 :=
  match scale, amt with
  | 1, _ => 1#1
  | 2, .E1 => 1#1
  | 4, .E2 => 1#1
  | 8, .E3 => 1#1
  | _, _ => 0#1

def decMemExtendAmount (scale : Nat) (s : BitVec 1) : MemExtendAmount :=
  if s == 0#1 then .E0
  else match scale with
    | 2 => .E1
    | 4 => .E2
    | 8 => .E3
    | _ => .E0

/-- Expected index register width for arithmetic `_e` extended-register operand. -/
def expectedExtRegWidth (w : RegWidth) (t : ExtendType) : RegWidth :=
  match w, t with
  | .W64, .UXTX | .W64, .SXTX => .W64
  | _, _ => .W32

/-- Expected index register width for memory register-offset operand. -/
def expectedMemRegWidth : MemExtendType → RegWidth
  | .UXTW | .SXTW => .W32
  | .UXTX | .SXTX => .W64

/-! ## ARMv8-A Logical Bitmask Immediate Codec (`DecodeBitMasks`) -/

def rorNat (val e r : Nat) : Nat :=
  if e == 0 then 0
  else
    let r' := r % e
    let mask := (1 <<< e) - 1
    let v := val &&& mask
    ((v >>> r') ||| ((v <<< (e - r')) &&& mask)) &&& mask

def repeatElemNat (wBits e pat : Nat) : Nat :=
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

/-- Decode ARMv8-A logical immediate `(N, immr, imms)` at width `w` (`none` if reserved/invalid). -/
def decodeBitMask (w : RegWidth) (n : BitVec 1) (immr imms : BitVec 6) : Option (BitVec 64) :=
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
      if s >= levels || r >= e then none
      else
        let welem := (1 <<< (s + 1)) - 1
        let elem := rorNat welem e r
        some (BitVec.ofNat 64 (repeatElemNat w.bits e elem))

def ctzStep (x : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 => if (x &&& 1) != 0 then 0 else 1 + ctzStep (x >>> 1) fuel

def bitLenStep (x : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 => if x == 0 then 0 else 1 + bitLenStep (x >>> 1) fuel

def encodeLogicalElem (w : RegWidth) (vNat : Nat) :
    List Nat → Option (BitVec 1 × BitVec 6 × BitVec 6)
  | [] => none
  | e :: rest =>
    let maskE := (1 <<< e) - 1
    let pat := vNat &&& maskE
    if vNat != repeatElemNat w.bits e pat || pat == 0 || pat == maskE then
      encodeLogicalElem w vNat rest
    else
      let r :=
        if (pat &&& 1) == 0 then
          e - ctzStep pat e
        else
          let inv := maskE ^^^ pat
          e - bitLenStep inv e
      let rMod := r % e
      let rot := rorNat pat e ((e - rMod) % e)
      let onesLen := bitLenStep rot e
      let s := onesLen - 1
      let n : BitVec 1 := if e == 64 then 1#1 else 0#1
      let immr := BitVec.ofNat 6 rMod
      let imms := BitVec.ofNat 6 ((0x3f ^^^ (((2 * e) - 1) &&& 0x3f)) ||| s)
      if decodeBitMask w n immr imms == some (BitVec.ofNat 64 vNat) then
        some (n, immr, imms)
      else
        encodeLogicalElem w vNat rest

/-- Encode a 64-bit bitmask immediate into canonical ARMv8-A `(N, immr, imms)`.
For `.W32`, requires `v.toNat < 2^32`. -/
def encodeLogicalImm (w : RegWidth) (v : BitVec 64) :
    Option (BitVec 1 × BitVec 6 × BitVec 6) :=
  let vNat := v.toNat
  if w == .W32 && vNat >= 2 ^ 32 then none
  else
    let full := (1 <<< w.bits) - 1
    if vNat == 0 || vNat == full then none
    else
      let sizes := match w with | .W32 => [2, 4, 8, 16, 32] | .W64 => [2, 4, 8, 16, 32, 64]
      encodeLogicalElem w vNat sizes

/-! ## Well-Formedness Predicate `WfM0` -/

/-- Well-formedness invariant on `ResolvedInstr` guaranteeing `decode (encode i) = some i`. -/
def WfM0 : ResolvedInstr → Prop
  | .addImm .. | .addsImm .. | .subImm .. | .subsImm .. => True
  | .andImm w _ _ imm | .orrImm w _ _ imm | .eorImm w _ _ imm | .andsImm w _ _ imm =>
    (w = .W32 → imm.toNat < 2 ^ 32) ∧ (encodeLogicalImm w imm).isSome = true
  | .movn .. | .movz .. | .movk .. => True
  | .sbfm w _ _ immr imms | .ubfm w _ _ immr imms =>
    w = .W32 → immr.toNat < 32 ∧ imms.toNat < 32
  | .extr w _ _ _ lsb => w = .W32 → lsb.toNat < 32
  | .b .. | .bl .. | .bCond .. | .cbz .. | .cbnz .. => True
  | .tbz w _ bit _ | .tbnz w _ bit _ =>
    if w == .W32 then bit.toNat < 32 else 32 ≤ bit.toNat
  | .blr .. | .br .. | .ret .. | .nop => True
  | .ldr w _ (.addr a) =>
    match a.off with
    | .uimm12 _ => True
    | .reg _ ext => ext.amount = .E0 ∨ ext.amount = match w with | .W32 => .E2 | .W64 => .E3
  | .ldr _ _ (.lit _) => True
  | .str w _ a =>
    match a.off with
    | .uimm12 _ => True
    | .reg _ ext => ext.amount = .E0 ∨ ext.amount = match w with | .W32 => .E2 | .W64 => .E3
  | .ldp .. | .stp .. => True
  | .ldrb _ a | .strb _ a | .ldrsb _ _ a =>
    match a.off with
    | .uimm12 _ => True
    | .reg _ ext => ext.amount = .E0
  | .ldrh _ a | .strh _ a | .ldrsh _ _ a =>
    match a.off with
    | .uimm12 _ => True
    | .reg _ ext => ext.amount = .E0 ∨ ext.amount = .E1
  | .ldrsw _ (.addr a) =>
    match a.off with
    | .uimm12 _ => True
    | .reg _ ext => ext.amount = .E0 ∨ ext.amount = .E2
  | .ldrsw _ (.lit _) => True
  | .addExt .. | .addsExt .. | .subExt .. | .subsExt .. => True
  | .addSh w _ _ _ sh amt | .addsSh w _ _ _ sh amt
  | .subSh w _ _ _ sh amt | .subsSh w _ _ _ sh amt =>
    sh ≠ .ROR ∧ (w = .W32 → amt.toNat < 32)
  | .andSh w _ _ _ _ amt | .orrSh w _ _ _ _ amt | .ornSh w _ _ _ _ amt
  | .eorSh w _ _ _ _ amt | .andsSh w _ _ _ _ amt =>
    w = .W32 → amt.toNat < 32
  | .adcs .. | .sbcs .. | .ccmpReg .. | .ccmpImm .. | .ccmnImm ..
  | .csel .. | .csinc .. | .csinv .. | .csneg .. => True
  | .udiv .. | .sdiv .. | .lslv .. | .lsrv .. | .asrv .. | .rorv ..
  | .rbit .. | .rev16 .. | .rev .. | .clz .. | .cls .. => True
  | .madd .. | .msub .. | .smaddl .. | .umaddl .. | .smulh .. | .umulh .. => True

/-- Convert a `ResolvedInstr` back into a `Kraken.AArch64.Instr`
(PC-relative offsets as `int64`). -/
def ResolvedInstr.toKraken : ResolvedInstr → Instr
  | .addImm w rd rn imm12 sh =>
    ⟨w, .ADD_e rd rn (.imm { imm := .int64 (Int64.ofNat imm12.toNat), shift := sh })⟩
  | .addsImm w rd rn imm12 sh =>
    ⟨w, .ADDS_e rd rn (.imm { imm := .int64 (Int64.ofNat imm12.toNat), shift := sh })⟩
  | .subImm w rd rn imm12 sh =>
    ⟨w, .SUB_e rd rn (.imm { imm := .int64 (Int64.ofNat imm12.toNat), shift := sh })⟩
  | .subsImm w rd rn imm12 sh =>
    ⟨w, .SUBS_e rd rn (.imm { imm := .int64 (Int64.ofNat imm12.toNat), shift := sh })⟩
  | .andImm w rd rn imm => ⟨w, .AND_i rd rn (.int64 (Int64.ofBitVec imm))⟩
  | .orrImm w rd rn imm => ⟨w, .ORR_i rd rn (.int64 (Int64.ofBitVec imm))⟩
  | .eorImm w rd rn imm => ⟨w, .EOR_i rd rn (.int64 (Int64.ofBitVec imm))⟩
  | .andsImm w rd rn imm => ⟨w, .ANDS_i rd rn (.int64 (Int64.ofBitVec imm))⟩
  | .movn w rd imm16 sh => ⟨w, .MOVN rd (.int64 (Int64.ofNat imm16.toNat)) sh⟩
  | .movz w rd imm16 sh => ⟨w, .MOVZ rd (.int64 (Int64.ofNat imm16.toNat)) sh⟩
  | .movk w rd imm16 sh => ⟨w, .MOVK rd (.int64 (Int64.ofNat imm16.toNat)) sh⟩
  | .sbfm w rd rn immr imms => ⟨w, .SBFM rd rn immr.toNat imms.toNat⟩
  | .ubfm w rd rn immr imms => ⟨w, .UBFM rd rn immr.toNat imms.toNat⟩
  | .extr w rd rn rm lsb => ⟨w, .EXTR rd rn rm lsb.toNat⟩
  | .b imm26 => ⟨.W64, .B (.int64 (Int64.ofBitVec (imm26.signExtend 64 <<< 2)))⟩
  | .bl imm26 => ⟨.W64, .BL (.int64 (Int64.ofBitVec (imm26.signExtend 64 <<< 2)))⟩
  | .bCond cc imm19 => ⟨.W64, .B_cond cc (.int64 (Int64.ofBitVec (imm19.signExtend 64 <<< 2)))⟩
  | .cbz w rt imm19 => ⟨w, .CBZ rt (.int64 (Int64.ofBitVec (imm19.signExtend 64 <<< 2)))⟩
  | .cbnz w rt imm19 => ⟨w, .CBNZ rt (.int64 (Int64.ofBitVec (imm19.signExtend 64 <<< 2)))⟩
  | .tbz w rt bit imm14 =>
    ⟨w, .TBZ rt bit.toNat (.int64 (Int64.ofBitVec (imm14.signExtend 64 <<< 2)))⟩
  | .tbnz w rt bit imm14 =>
    ⟨w, .TBNZ rt bit.toNat (.int64 (Int64.ofBitVec (imm14.signExtend 64 <<< 2)))⟩
  | .blr rn => ⟨.W64, .BLR rn⟩
  | .br rn => ⟨.W64, .BR rn⟩
  | .ret rn => ⟨.W64, .RET rn⟩
  | .nop => ⟨.W64, .NOP⟩
  | .ldr w rt (.addr a) =>
    let sc := w.bytes
    let off := match a.off with
      | .uimm12 u => .imm { imm := .int64 (Int64.ofNat (u.toNat * sc)), index := none }
      | .reg rm ext =>
        let rw := expectedMemRegWidth ext.type
        .reg { reg := ⟨rw, .low rm rw⟩, ext }
    ⟨w, .LDR rt (.addr { base := a.base, off })⟩
  | .ldr w rt (.lit imm19) =>
    ⟨w, .LDR rt (.lit (.pool { expr := .int64 (Int64.ofBitVec (imm19.signExtend 64 <<< 2)) }))⟩
  | .str w rt a =>
    let sc := w.bytes
    let off := match a.off with
      | .uimm12 u => .imm { imm := .int64 (Int64.ofNat (u.toNat * sc)), index := none }
      | .reg rm ext =>
        let rw := expectedMemRegWidth ext.type
        .reg { reg := ⟨rw, .low rm rw⟩, ext }
    ⟨w, .STR rt { base := a.base, off }⟩
  | .ldp w rt1 rt2 rn imm7 =>
    let off := imm7.signExtend 64 <<< (if w == .W64 then 3 else 2)
    let mem :=
      { base := rn, off := .imm { imm := .int64 (Int64.ofBitVec off), index := none } }
    ⟨w, .LDP rt1 rt2 mem⟩
  | .stp w rt1 rt2 rn imm7 =>
    let off := imm7.signExtend 64 <<< (if w == .W64 then 3 else 2)
    let mem :=
      { base := rn, off := .imm { imm := .int64 (Int64.ofBitVec off), index := none } }
    ⟨w, .STP rt1 rt2 mem⟩
  | .ldrb rt a =>
    let off := match a.off with
      | .uimm12 u => .imm { imm := .int64 (Int64.ofNat u.toNat), index := none }
      | .reg rm ext =>
        let rw := expectedMemRegWidth ext.type
        .reg { reg := ⟨rw, .low rm rw⟩, ext }
    ⟨.W32, .LDRB rt { base := a.base, off }⟩
  | .strb rt a =>
    let off := match a.off with
      | .uimm12 u => .imm { imm := .int64 (Int64.ofNat u.toNat), index := none }
      | .reg rm ext =>
        let rw := expectedMemRegWidth ext.type
        .reg { reg := ⟨rw, .low rm rw⟩, ext }
    ⟨.W32, .STRB rt { base := a.base, off }⟩
  | .ldrsb w rt a =>
    let off := match a.off with
      | .uimm12 u => .imm { imm := .int64 (Int64.ofNat u.toNat), index := none }
      | .reg rm ext =>
        let rw := expectedMemRegWidth ext.type
        .reg { reg := ⟨rw, .low rm rw⟩, ext }
    ⟨w, .LDRSB rt { base := a.base, off }⟩
  | .ldrh rt a =>
    let off := match a.off with
      | .uimm12 u => .imm { imm := .int64 (Int64.ofNat (u.toNat * 2)), index := none }
      | .reg rm ext =>
        let rw := expectedMemRegWidth ext.type
        .reg { reg := ⟨rw, .low rm rw⟩, ext }
    ⟨.W32, .LDRH rt { base := a.base, off }⟩
  | .strh rt a =>
    let off := match a.off with
      | .uimm12 u => .imm { imm := .int64 (Int64.ofNat (u.toNat * 2)), index := none }
      | .reg rm ext =>
        let rw := expectedMemRegWidth ext.type
        .reg { reg := ⟨rw, .low rm rw⟩, ext }
    ⟨.W32, .STRH rt { base := a.base, off }⟩
  | .ldrsh w rt a =>
    let off := match a.off with
      | .uimm12 u => .imm { imm := .int64 (Int64.ofNat (u.toNat * 2)), index := none }
      | .reg rm ext =>
        let rw := expectedMemRegWidth ext.type
        .reg { reg := ⟨rw, .low rm rw⟩, ext }
    ⟨w, .LDRSH rt { base := a.base, off }⟩
  | .ldrsw rt (.addr a) =>
    let off := match a.off with
      | .uimm12 u => .imm { imm := .int64 (Int64.ofNat (u.toNat * 4)), index := none }
      | .reg rm ext =>
        let rw := expectedMemRegWidth ext.type
        .reg { reg := ⟨rw, .low rm rw⟩, ext }
    ⟨.W64, .LDRSW rt (.addr { base := a.base, off })⟩
  | .ldrsw rt (.lit imm19) =>
    ⟨.W64, .LDRSW rt (.lit (.pool { expr := .int64 (Int64.ofBitVec (imm19.signExtend 64 <<< 2)) }))⟩
  | .addExt w rd rn rm ext =>
    let rw := expectedExtRegWidth w ext.type
    ⟨w, .ADD_e rd rn (.ext { reg := ⟨rw, .low rm rw⟩, ext })⟩
  | .addsExt w rd rn rm ext =>
    let rw := expectedExtRegWidth w ext.type
    ⟨w, .ADDS_e rd rn (.ext { reg := ⟨rw, .low rm rw⟩, ext })⟩
  | .subExt w rd rn rm ext =>
    let rw := expectedExtRegWidth w ext.type
    ⟨w, .SUB_e rd rn (.ext { reg := ⟨rw, .low rm rw⟩, ext })⟩
  | .subsExt w rd rn rm ext =>
    let rw := expectedExtRegWidth w ext.type
    ⟨w, .SUBS_e rd rn (.ext { reg := ⟨rw, .low rm rw⟩, ext })⟩
  | .addSh w rd rn rm sh amt =>
    ⟨w, .ADD_s rd rn { reg := rm, amount := Int64.ofNat amt.toNat, shift := sh }⟩
  | .addsSh w rd rn rm sh amt =>
    ⟨w, .ADDS_s rd rn { reg := rm, amount := Int64.ofNat amt.toNat, shift := sh }⟩
  | .subSh w rd rn rm sh amt =>
    ⟨w, .SUB_s rd rn { reg := rm, amount := Int64.ofNat amt.toNat, shift := sh }⟩
  | .subsSh w rd rn rm sh amt =>
    ⟨w, .SUBS_s rd rn { reg := rm, amount := Int64.ofNat amt.toNat, shift := sh }⟩
  | .andSh w rd rn rm sh amt =>
    ⟨w, .AND_s rd rn { reg := rm, amount := Int64.ofNat amt.toNat, shift := sh }⟩
  | .orrSh w rd rn rm sh amt =>
    ⟨w, .ORR_s rd rn { reg := rm, amount := Int64.ofNat amt.toNat, shift := sh }⟩
  | .ornSh w rd rn rm sh amt =>
    ⟨w, .ORN_s rd rn { reg := rm, amount := Int64.ofNat amt.toNat, shift := sh }⟩
  | .eorSh w rd rn rm sh amt =>
    ⟨w, .EOR_s rd rn { reg := rm, amount := Int64.ofNat amt.toNat, shift := sh }⟩
  | .andsSh w rd rn rm sh amt =>
    ⟨w, .ANDS_s rd rn { reg := rm, amount := Int64.ofNat amt.toNat, shift := sh }⟩
  | .adcs w rd rn rm => ⟨w, .ADCS rd rn rm⟩
  | .sbcs w rd rn rm => ⟨w, .SBCS rd rn rm⟩
  | .ccmpReg w rn rm nzcv cc => ⟨w, .CCMP_reg rn rm nzcv.toNat cc⟩
  | .ccmpImm w rn imm5 nzcv cc => ⟨w, .CCMP_imm rn imm5.toNat nzcv.toNat cc⟩
  | .ccmnImm w rn imm5 nzcv cc => ⟨w, .CCMN_imm rn imm5.toNat nzcv.toNat cc⟩
  | .csel w rd rn rm cc => ⟨w, .CSEL rd rn rm cc⟩
  | .csinc w rd rn rm cc => ⟨w, .CSINC rd rn rm cc⟩
  | .csinv w rd rn rm cc => ⟨w, .CSINV rd rn rm cc⟩
  | .csneg w rd rn rm cc => ⟨w, .CSNEG rd rn rm cc⟩
  | .udiv w rd rn rm => ⟨w, .UDIV rd rn rm⟩
  | .sdiv w rd rn rm => ⟨w, .SDIV rd rn rm⟩
  | .lslv w rd rn rm => ⟨w, .LSLV rd rn rm⟩
  | .lsrv w rd rn rm => ⟨w, .LSRV rd rn rm⟩
  | .asrv w rd rn rm => ⟨w, .ASRV rd rn rm⟩
  | .rorv w rd rn rm => ⟨w, .RORV rd rn rm⟩
  | .rbit w rd rn => ⟨w, .RBIT rd rn⟩
  | .rev16 w rd rn => ⟨w, .REV16 rd rn⟩
  | .rev w rd rn => ⟨w, .REV rd rn⟩
  | .clz w rd rn => ⟨w, .CLZ rd rn⟩
  | .cls w rd rn => ⟨w, .CLS rd rn⟩
  | .madd w rd rn rm ra => ⟨w, .MADD rd rn rm ra⟩
  | .msub w rd rn rm ra => ⟨w, .MSUB rd rn rm ra⟩
  | .smaddl rd rn rm ra => ⟨.W64, .SMADDL rd rn rm ra⟩
  | .umaddl rd rn rm ra => ⟨.W64, .UMADDL rd rn rm ra⟩
  | .smulh rd rn rm => ⟨.W64, .SMULH rd rn rm⟩
  | .umulh rd rn rm => ⟨.W64, .UMULH rd rn rm⟩

end LeanQbe.T.Arm64.Asm
