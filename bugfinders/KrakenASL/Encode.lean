module

public import KrakenASL.Step
public import Kraken.AArch64.Semantics

/-!
# The encoder

Hand-written and trusted (`bugfinders/KrakenASL/TRUST.md`). Arm's spec is defined on instruction words, Kraken
on syntax. `encode i val` lists the encodings of `i` the encoder knows: each a word and the
instruction class (`Cls`) of Arm's decode tables it belongs to. `val` gives the value of each
constant in `i` (in the theorems, Kraken's own evaluation `ConstExpr.interp!`).

An instruction outside the encoder's scope, or with a constant out of range for its field, has no
encoding, and the theorems hold for it vacuously (`Statement.lean`). The scope is the first match
of `encode`.

`decode_covered` (`Statement.lean`) checks the encoder against Arm's XML: every encoding that
matches a word the encoder produces is of a class the encoder gives that instruction with that word
(one class for every instruction but `NOP`, `decode_unique_of_ne_nop`).
-/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL

open Spec

/-- A register's number in an instruction word (`X0` is 0). -/
def _root_.Kraken.AArch64.XReg.num : XReg → Nat
  |  .X0 =>  0 |  .X1 =>  1 |  .X2 =>  2 |  .X3 =>  3 |  .X4 =>  4 |  .X5 =>  5 |  .X6 =>  6
  |  .X7 =>  7 |  .X8 =>  8 |  .X9 =>  9 | .X10 => 10 | .X11 => 11 | .X12 => 12 | .X13 => 13
  | .X14 => 14 | .X15 => 15 | .X16 => 16 | .X17 => 17 | .X18 => 18 | .X19 => 19 | .X20 => 20
  | .X21 => 21 | .X22 => 22 | .X23 => 23 | .X24 => 24 | .X25 => 25 | .X26 => 26 | .X27 => 27
  | .X28 => 28 | .X29 => 29 | .X30 => 30

/-- A register-or-`SP` operand's number in an instruction word: `SP` is 31. -/
def _root_.Kraken.AArch64.XRegOrSp.num : XRegOrSp → Nat
  | .reg r => r.num
  | .SP => 31

/-- The register field of an operand. -/
def regField {w} : RegOrSp w → BitVec 5
  | .low r _ => BitVec.ofNat 5 r.num

/-- The `sf` bit of an operation size: 1 for 64 bits. -/
def sfBit : RegWidth → BitVec 1
  | .W32 => 0
  | .W64 => 1

/-- `ADD (immediate)`: `sf 0 0 100010 sh imm12 Rn Rd`. -/
def addImmWord (sf : BitVec 1) (sh : BitVec 1) (imm12 : BitVec 12) (rn rd : BitVec 5) :
    BitVec 32 :=
  sf ++ 0b00100010#8 ++ sh ++ imm12 ++ rn ++ rd

/-- `ADD`, `ADDS`, `SUB`, `SUBS` (immediate): `sf op S 100010 sh imm12 Rn Rd`. `addImmWord` is the case
`op = S = 0`. -/
def addSubImmWord (sf op s sh : BitVec 1) (imm12 : BitVec 12) (rn rd : BitVec 5) : BitVec 32 :=
  sf ++ op ++ s ++ 0b100010#6 ++ sh ++ imm12 ++ rn ++ rd

/-- The shift bit of an immediate. -/
def _root_.Kraken.AArch64.ImmShift.bit : ImmShift → BitVec 1
  | .S0 => 0
  | .S12 => 1

/-! ## Branches -/

/-- A register-or-`XZR` operand's register field: `XZR` is 31. -/
def zrField {w} : RegOrZr w → BitVec 5
  | .low (.reg r) _ => BitVec.ofNat 5 r.num
  | .low .XZR _ => 31

/-- A condition's number in an instruction word (`EQ` is 0, `NV` is 15). -/
def _root_.Kraken.AArch64.CondCode.num : CondCode → Nat
  | .EQ => 0 | .NE => 1 | .CS => 2 | .CC => 3 | .MI => 4 | .PL => 5 | .VS => 6 | .VC => 7
  | .HI => 8 | .LS => 9 | .GE => 10 | .LT => 11 | .GT => 12 | .LE => 13 | .AL => 14 | .NV => 15

/-- The offset of a branch target from the branch, as Kraken computes the target
(`ConstExpr.evalBranchTarget`): a literal is the offset itself, as an assembler reads `b #8`; any
other target is an address, from which the address of the branch (`.` minus 4, in a 4-byte
instruction) is subtracted. -/
def branchOffset (val : ConstExpr → Int64) : ConstExpr → Int64
  | .int64 imm => imm
  | t => val (.sub t (.sub .after_current_instruction (.int64 4)))

/-- An offset fits a branch's `bits`-bit word-offset field: a multiple of 4 within
`±2 ^ (bits + 1)` bytes. -/
def offsetFits (bits : Nat) (off : Int64) : Bool :=
  decide (off.toInt % 4 = 0 ∧ -(2 ^ (bits + 1) : Int) ≤ off.toInt ∧ off.toInt < 2 ^ (bits + 1))

/-- The word-offset field of a branch. -/
def offsetField (bits : Nat) (off : Int64) : BitVec bits := BitVec.ofInt bits (off.toInt / 4)

/-- `B`, `BL`: `op 00101 imm26`. -/
def bImmWord (op : BitVec 1) (imm26 : BitVec 26) : BitVec 32 := op ++ 0b00101#5 ++ imm26

/-- `B.cond`: `0101010 0 imm19 0 cond`. -/
def bCondWord (imm19 : BitVec 19) (cond : BitVec 4) : BitVec 32 :=
  0b01010100#8 ++ imm19 ++ 0#1 ++ cond

/-- `CBZ`, `CBNZ`: `sf 011010 op imm19 Rt`. -/
def cbWord (sf op : BitVec 1) (imm19 : BitVec 19) (rt : BitVec 5) : BitVec 32 :=
  sf ++ 0b011010#6 ++ op ++ imm19 ++ rt

/-- `TBZ`, `TBNZ`: `b5 011011 op b40 imm14 Rt`. -/
def tbWord (b5 op : BitVec 1) (b40 : BitVec 5) (imm14 : BitVec 14) (rt : BitVec 5) : BitVec 32 :=
  b5 ++ 0b011011#6 ++ op ++ b40 ++ imm14 ++ rt

/-- `BR`, `BLR`, `RET`: `1101011 0 0 opc 11111 000000 Rn 00000`. -/
def brRegWord (opc : BitVec 2) (rn : BitVec 5) : BitVec 32 :=
  0b110101100#9 ++ opc ++ 0b11111#5 ++ 0#6 ++ rn ++ 0#5

/-! ## Add and subtract (extended register) -/

/-- `ADD`, `ADDS`, `SUB`, `SUBS` (extended register): `sf op S 01011 00 1 Rm option imm3 Rn Rd`. -/
def addSubExtWord (sf op s : BitVec 1) (rm : BitVec 5) (option imm3 : BitVec 3) (rn rd : BitVec 5) :
    BitVec 32 :=
  sf ++ op ++ s ++ 0b01011001#8 ++ rm ++ option ++ imm3 ++ rn ++ rd

/-- The `option` field of an extension (`UXTB` is 0, `SXTX` is 7). -/
def _root_.Kraken.AArch64.ExtendType.option : Kraken.AArch64.ExtendType → BitVec 3
  | .UXTB => 0 | .UXTH => 1 | .UXTW => 2 | .UXTX => 3
  | .SXTB => 4 | .SXTH => 5 | .SXTW => 6 | .SXTX => 7

/-- The `imm3` field of an extension's left shift (`#0` to `#4`). -/
def _root_.Kraken.AArch64.ExtendAmount.imm3 : ExtendAmount → BitVec 3
  | .E0 => 0 | .E1 => 1 | .E2 => 2 | .E3 => 3 | .E4 => 4

/-- The extended register's width is one GNU as accepts: at 32 bits a `W` register; at 64 bits
either, with any extension. The encoding does not depend on it (the word has no field for it; the
extension alone says how many bits of the register are read). `clang` is stricter at 64 bits: an
`X` register for `UXTX` and `SXTX` (and their `LSL` alias), and a `W` register for the other
extensions; it rejects `add x0, x1, x2, uxtb` and `add x0, x1, w2, uxtx`, which GNU as encodes as
`add x0, x1, w2, uxtb` and `add x0, x1, x2, uxtx`. -/
def extRegFits (w : RegWidth) (er : ExtRegExpr) : Bool :=
  match w with
  | .W32 => decide (er.reg.w = .W32)
  | .W64 => true

/-- The encoding of an add/subtract (extended register) of class `cls`, opcode `op` and flag bit `s`,
with destination field `rd` and first source field `rn`. -/
def addSubExtEnc (w : RegWidth) (cls : Cls) (op s : BitVec 1) (rd rn : BitVec 5) (er : ExtRegExpr) :
    List Enc :=
  if extRegFits w er then
    [⟨cls, addSubExtWord (sfBit w) op s (zrField er.reg.reg) er.ext.type.option er.ext.amount.imm3 rn rd⟩]
  else []

/-! ## Move wide -/

/-- `MOVN`, `MOVZ`, `MOVK`: `sf opc 100101 hw imm16 Rd` (`opc` 00, 10, 11). -/
def movWideWord (sf : BitVec 1) (opc : BitVec 2) (hw : BitVec 2) (imm16 : BitVec 16) (rd : BitVec 5) :
    BitVec 32 :=
  sf ++ opc ++ 0b100101#6 ++ hw ++ imm16 ++ rd

/-- The `hw` field of a move-wide shift: the shift in units of 16 bits. -/
def _root_.Kraken.AArch64.MovShift.hw {w} : MovShift w → BitVec 2
  | .LSL0 => 0
  | .LSL16 => 1
  | .LSL32 => 2
  | .LSL48 => 3

/-- A move-wide immediate fits its 16-bit field, as assemblers require (`#0` to `#65535`). -/
def imm16Fits (v : Int64) : Bool := decide (0 ≤ v.toInt ∧ v.toInt < 65536)

/-! ## Conditional select -/

/-- `CSEL`, `CSINC`, `CSINV`, `CSNEG`: `sf op 0 11010100 Rm cond 0 o2 Rn Rd`. -/
def csWord (sf op o2 : BitVec 1) (rm : BitVec 5) (cond : BitVec 4) (rn rd : BitVec 5) : BitVec 32 :=
  sf ++ op ++ 0b011010100#9 ++ rm ++ cond ++ 0#1 ++ o2 ++ rn ++ rd

/-! ## Add/subtract with carry, conditional compare -/

/-- `ADC`, `ADCS`, `SBC`, `SBCS`: `sf op S 11010000 Rm 000000 Rn Rd`. -/
def carryWord (sf op s : BitVec 1) (rm rn rd : BitVec 5) : BitVec 32 :=
  sf ++ op ++ s ++ 0b11010000#8 ++ rm ++ 0#6 ++ rn ++ rd

/-- `CCMN`, `CCMP` (register and immediate): `sf op 1 11010010 Rm/imm5 cond i 0 Rn 0 nzcv`, where
`i` is 1 for the immediate forms. -/
def ccWord (sf op i : BitVec 1) (rm : BitVec 5) (cond : BitVec 4) (rn : BitVec 5) (nzcv : BitVec 4) :
    BitVec 32 :=
  sf ++ op ++ 0b111010010#9 ++ rm ++ cond ++ i ++ 0#1 ++ rn ++ 0#1 ++ nzcv

/-! ## PC-relative addresses -/

/-- `ADR`, `ADRP`: `op immlo 10000 immhi Rd`, where `imm21 = immhi:immlo`. -/
def adrWord (op : BitVec 1) (imm21 : BitVec 21) (rd : BitVec 5) : BitVec 32 :=
  op ++ imm21.extractLsb' 0 2 ++ 0b10000#5 ++ imm21.extractLsb' 2 19 ++ rd

/-- An offset fits `ADR`'s field: within `±2 ^ 20` bytes. As for branches, the offset of a literal
target is the literal (`adr x0, #8`), and of any other target the address minus the instruction's
(`branchOffset`). -/
def adrFits (off : Int64) : Bool :=
  decide (-(2 ^ 20 : Int) ≤ off.toInt ∧ off.toInt < 2 ^ 20)

/-- The 4 KiB page of an address: its low 12 bits cleared. -/
def pageOf (a : Int64) : Int64 := Int64.ofBitVec (a.toBitVec &&& ~~~0xFFF#64)

/-- The offset of an `ADRP` target's page from the instruction's page, as Kraken computes the
result (the page of the target): a literal is the offset itself, as `clang` reads `adrp x0, #4096`;
any other target is an address, whose page the instruction's page (that of `.` minus 4) is
subtracted from. -/
def adrpOffset (val : ConstExpr → Int64) : ConstExpr → Int64
  | .int64 imm => imm
  | t => pageOf (val t) - pageOf (val (.sub .after_current_instruction (.int64 4)))

/-- An offset fits `ADRP`'s field: a multiple of 4 KiB within `±2 ^ 32` bytes. -/
def adrpFits (off : Int64) : Bool :=
  decide (off.toInt % 4096 = 0 ∧ -(2 ^ 32 : Int) ≤ off.toInt ∧ off.toInt < 2 ^ 32)

/-! ## Logical (immediate) -/

/-- `AND`, `ORR`, `EOR`, `ANDS` (immediate): `sf opc 100100 N immr imms Rn Rd`. -/
def logImmWord (sf : BitVec 1) (opc : BitVec 2) (n : BitVec 1) (immr imms : BitVec 6) (rn rd : BitVec 5) :
    BitVec 32 :=
  sf ++ opc ++ 0b100100#6 ++ n ++ immr ++ imms ++ rn ++ rd

/-- The value at width `M` (32 or 64) that the fields `N`, `immr`, `imms` of a logical immediate
stand for, or none if they are reserved. The element size is `e = 2 ^ len`, where `len` is the
position of the highest set bit of `N` followed by the complement of `imms`; it must be at least 1,
with `e ≤ M`. The element is `s + 1` ones, where `s` is the low `len` bits of `imms` and must not
be `e - 1`, rotated right by the low `len` bits of `immr`. The value is the element repeated
`M / e` times. -/
def bitmaskImm (M : Nat) (n : BitVec 1) (immr imms : BitVec 6) : Option (BitVec M) :=
  let len := Nat.log2 (n ++ ~~~imms).toNat
  let e := 2 ^ len
  let s := imms.toNat % e
  let r := immr.toNat % e
  if 1 ≤ len ∧ e ≤ M ∧ s + 1 < e then
    some ((((BitVec.allOnes (s + 1)).setWidth e).rotateRight r).replicate (M / e) |>.setWidth M)
  else none

/-- The fields `(N, immr, imms)` encoding `v` as a logical immediate at width `M`, if it is one:
the first found trying `N`, then `imms`, then `immr` in increasing order, so `immr` is the smallest
(below the element size, as assemblers emit it). -/
def bitmaskFields (M : Nat) (v : BitVec M) : Option (BitVec 1 × BitVec 6 × BitVec 6) :=
  let cands := (List.range 2).flatMap fun n => (List.range 64).flatMap fun s => (List.range 64).map fun r =>
    (BitVec.ofNat 1 n, BitVec.ofNat 6 r, BitVec.ofNat 6 s)
  cands.find? fun (n, immr, imms) => bitmaskImm M n immr imms == some v

/-- The fields of a logical immediate `c` at width `w`. Kraken takes the low `w` bits of `c`
(`BitVec.ofInt`); assemblers accept a 32-bit immediate only if its upper 32 bits are all zeros or
all ones. -/
def logImmFields (w : RegWidth) (c : Int64) : Option (BitVec 1 × BitVec 6 × BitVec 6) :=
  if w = .W64 ∨ (-2 ^ 32 ≤ c.toInt ∧ c.toInt < 2 ^ 32) then bitmaskFields w.bits (BitVec.ofInt w.bits c.toInt)
  else none

/-- The encoding of a logical (immediate) instruction of class `cls` and opcode `opc`, if `c` is a
logical immediate at width `w`. -/
def logImmEnc (w : RegWidth) (cls : Cls) (opc : BitVec 2) (rd rn : BitVec 5) (c : Int64) : List Enc :=
  match logImmFields w c with
  | some (n, immr, imms) => [⟨cls, logImmWord (sfBit w) opc n immr imms rn rd⟩]
  | none => []

/-! ## Multiply and divide -/

/-- Data-processing (3 source): `sf 00 11011 op31 Rm o0 Ra Rn Rd`. `MADD` and `MSUB` are `op31 = 000`,
`SMADDL` and `SMSUBL` `001`, `SMULH` `010`, `UMADDL` and `UMSUBL` `101`, `UMULH` `110`; `o0` picks
the subtracting form. `SMULH` and `UMULH` have `o0 = 0` and `Ra = 11111`. -/
def dp3Word (sf : BitVec 1) (op31 : BitVec 3) (rm : BitVec 5) (o0 : BitVec 1) (ra rn rd : BitVec 5) :
    BitVec 32 :=
  sf ++ 0b0011011#7 ++ op31 ++ rm ++ o0 ++ ra ++ rn ++ rd

/-- Data-processing (2 source): `sf 0 0 11010110 Rm opcode Rn Rd`. `UDIV` is `opcode = 000010`, `SDIV`
`000011`; `LSLV`, `LSRV`, `ASRV`, `RORV` are `0010 op2`, with `op2` the shift type (`001000` to
`001011`). -/
def dp2Word (sf : BitVec 1) (rm : BitVec 5) (opcode : BitVec 6) (rn rd : BitVec 5) : BitVec 32 :=
  sf ++ 0b0011010110#10 ++ rm ++ opcode ++ rn ++ rd

/-! ## Logical (shifted register) -/

/-- `AND`, `BIC`, `ORR`, `ORN`, `EOR`, `EON`, `ANDS`, `BICS` (shifted register):
`sf opc 01010 shift N Rm imm6 Rn Rd`. -/
def logShiftWord (sf : BitVec 1) (opc shift : BitVec 2) (n : BitVec 1) (rm : BitVec 5) (imm6 : BitVec 6)
    (rn rd : BitVec 5) : BitVec 32 :=
  sf ++ opc ++ 0b01010#5 ++ shift ++ n ++ rm ++ imm6 ++ rn ++ rd

/-- The `shift` field of a shifted-register operand (`LSL` is 0, `ROR` is 3). -/
def _root_.Kraken.AArch64.ShiftType.field : Kraken.AArch64.ShiftType → BitVec 2
  | .LSL => 0
  | .LSR => 1
  | .ASR => 2
  | .ROR => 3

/-- A shift amount fits a shifted-register operand at width `w`, as assemblers require (`#0` to
`#31` at 32 bits, `#0` to `#63` at 64 bits). -/
def shiftFits (w : RegWidth) (a : Int64) : Bool := decide (0 ≤ a.toInt ∧ a.toInt < w.bits)

/-- The encoding of a logical (shifted register) instruction of class `cls`, opcode `opc` and
operand-inversion bit `n`, if the shift amount fits. Every register operand is a register or `XZR`. -/
def logShiftEnc {w : RegWidth} (cls : Cls) (opc : BitVec 2) (n : BitVec 1) (dst src1 : RegOrZr w)
    (src2 : ShiftRegExpr w) : List Enc :=
  if shiftFits w src2.amount then
    [⟨cls, logShiftWord (sfBit w) opc src2.shift.field n (zrField src2.reg) (BitVec.ofInt 6 src2.amount.toInt)
      (zrField src1) (zrField dst)⟩]
  else []

/-! ## Bitfield and extract -/

/-- `SBFM`, `BFM`, `UBFM`: `sf opc 100110 N immr imms Rn Rd` (`opc` 00, 01, 10), with `N = sf`. -/
def bfmWord (sf : BitVec 1) (opc : BitVec 2) (immr imms : BitVec 6) (rn rd : BitVec 5) : BitVec 32 :=
  sf ++ opc ++ 0b100110#6 ++ sf ++ immr ++ imms ++ rn ++ rd

/-- `EXTR`: `sf 00 100111 N 0 Rm imms Rn Rd`, with `N = sf`. -/
def extrWord (sf : BitVec 1) (rm : BitVec 5) (imms : BitVec 6) (rn rd : BitVec 5) : BitVec 32 :=
  sf ++ 0b00100111#8 ++ sf ++ 0#1 ++ rm ++ imms ++ rn ++ rd

/-- The encoding of a bitfield move of class `cls` and opcode `opc`: assemblers accept `immr` and
`imms` below the operation size. -/
def bfmEnc (w : RegWidth) (cls : Cls) (opc : BitVec 2) (rd rn : BitVec 5) (immr imms : Nat) : List Enc :=
  if immr < w.bits ∧ imms < w.bits then
    [⟨cls, bfmWord (sfBit w) opc (BitVec.ofNat 6 immr) (BitVec.ofNat 6 imms) rn rd⟩]
  else []

/-! ## Data processing (one source) -/

/-- `RBIT`, `REV16`, `REV32`, `REV`, `CLZ`, `CLS`: `sf 1 0 11010110 00000 opcode Rn Rd`. -/
def dp1Word (sf : BitVec 1) (opc : BitVec 6) (rn rd : BitVec 5) : BitVec 32 :=
  sf ++ 0b1011010110#10 ++ 0#5 ++ opc ++ rn ++ rd

/-- The opcode of `REV` (reverse the bytes of the whole register): `000010` at 32 bits, `000011` at
64 (`000010` at 64 bits is `REV32`). -/
def revOpc : RegWidth → BitVec 6
  | .W32 => 0b000010
  | .W64 => 0b000011

/-! ## Add and subtract (shifted register) -/

/-- `ADD`, `ADDS`, `SUB`, `SUBS` (shifted register): `sf op S 01011 shift 0 Rm imm6 Rn Rd`. -/
def addSubShiftWord (sf op s : BitVec 1) (shift : BitVec 2) (rm : BitVec 5) (imm6 : BitVec 6) (rn rd : BitVec 5) :
    BitVec 32 :=
  sf ++ op ++ s ++ 0b01011#5 ++ shift ++ 0#1 ++ rm ++ imm6 ++ rn ++ rd

/-- The `shift` field of an add/subtract (shifted register) operand: `LSL` 00, `LSR` 01, `ASR` 10.
`ROR` (11) is reserved for these instructions, so it is never emitted (`addSubShiftFits`). -/
def addSubShiftType : Kraken.AArch64.ShiftType → BitVec 2
  | .LSL => 0
  | .LSR => 1
  | .ASR => 2
  | .ROR => 3

/-- A shifted-register operand of an add/subtract fits its fields, as assemblers require: the shift
is `LSL`, `LSR` or `ASR` (not `ROR`), by `#0` to `#31` at 32 bits or `#0` to `#63` at 64 bits. -/
def addSubShiftFits {w : RegWidth} (e : ShiftRegExpr w) : Bool :=
  e.shift != .ROR && decide (0 ≤ e.amount.toInt ∧ e.amount.toInt < w.bits)

/-- The encoding of an add/subtract (shifted register) of class `cls`, if its operand fits. -/
def addSubShiftEnc {w : RegWidth} (cls : Cls) (op s : BitVec 1) (dst src1 : RegOrZr w) (src2 : ShiftRegExpr w) :
    List Enc :=
  if addSubShiftFits src2 then
    [⟨cls, addSubShiftWord (sfBit w) op s (addSubShiftType src2.shift) (zrField src2.reg)
      (BitVec.ofInt 6 src2.amount.toInt) (zrField src1) (zrField dst)⟩]
  else []

/-! ## Loads and stores -/

/-- The `size` field of a load or store: the base-2 logarithm of its byte count. -/
def _root_.Kraken.AArch64.MemWidth.sizeField : MemWidth → BitVec 2
  | .W8 => 0
  | .W16 => 1
  | .W32 => 2
  | .W64 => 3

/-- Load or store (unsigned offset), general registers: `size 111 0 01 opc imm12 Rn Rt`. -/
def ldStUoffWord (size opc : BitVec 2) (imm12 : BitVec 12) (rn rt : BitVec 5) : BitVec 32 :=
  size ++ 0b111001#6 ++ opc ++ imm12 ++ rn ++ rt

/-- An offset fits the scaled unsigned 12-bit field of an access of `bytes` bytes. -/
def uoffFits (bytes : Nat) (off : Int64) : Bool :=
  decide (0 ≤ off.toInt ∧ off.toInt % bytes = 0 ∧ off.toInt < 4096 * bytes)

/-- The encoding of a load or store (unsigned offset) of `mw`, if its offset fits. -/
def ldStUoffEnc (mw : MemWidth) (cls : Cls) (opc : BitVec 2) (rt : BitVec 5) (base : RegOrSp .W64)
    (off : Int64) : List Enc :=
  if uoffFits mw.bytes off then
    [⟨cls, ldStUoffWord mw.sizeField opc (BitVec.ofInt 12 (off.toInt / mw.bytes)) (regField base) rt⟩]
  else []

/-- Load or store (immediate, pre- or post-indexed), general registers:
`size 111 0 00 opc 0 imm9 pre 1 Rn Rt` (`pre` is 1 for pre-index, 0 for post-index). -/
def ldStIdxWord (size opc : BitVec 2) (imm9 : BitVec 9) (pre : BitVec 1) (rn rt : BitVec 5) : BitVec 32 :=
  size ++ 0b111000#6 ++ opc ++ 0#1 ++ imm9 ++ pre ++ 1#1 ++ rn ++ rt

/-- An offset fits a signed 9-bit field. -/
def simm9Fits (off : Int64) : Bool :=
  decide (-256 ≤ off.toInt ∧ off.toInt < 256)

/-- The encoding of a load or store (immediate, pre- or post-indexed) of `mw`, if its offset fits. -/
def ldStIdxEnc (mw : MemWidth) (cls : Cls) (opc : BitVec 2) (rt : BitVec 5) (base : RegOrSp .W64)
    (pre : BitVec 1) (off : Int64) : List Enc :=
  if simm9Fits off then
    [⟨cls, ldStIdxWord mw.sizeField opc (BitVec.ofInt 9 off.toInt) pre (regField base) rt⟩]
  else []

/-- Load or store (unscaled immediate), general registers: `size 111 0 00 opc 0 imm9 00 Rn Rt`. -/
def ldStUrWord (size opc : BitVec 2) (imm9 : BitVec 9) (rn rt : BitVec 5) : BitVec 32 :=
  size ++ 0b111000#6 ++ opc ++ 0#1 ++ imm9 ++ 0#2 ++ rn ++ rt

/-- The `opc` field of a sign-extending byte or halfword load into a register of width `w`. -/
def sxOpc : RegWidth → BitVec 2
  | .W64 => 2
  | .W32 => 3

/-- The encoding of an unscaled load or store, if its offset fits. -/
def ldStUrEnc (cls : Cls) (size opc : BitVec 2) (rt : BitVec 5) (base : RegOrSp .W64) (off : Int64) :
    List Enc :=
  if simm9Fits off then [⟨cls, ldStUrWord size opc (BitVec.ofInt 9 off.toInt) (regField base) rt⟩]
  else []

/-- Load or store (register offset), general registers:
`size 111 0 00 opc 1 Rm option S 10 Rn Rt` (`S` set: the index is shifted by the access size's log2). -/
def ldStRegWord (size opc : BitVec 2) (rm : BitVec 5) (option : BitVec 3) (sh : BitVec 1) (rn rt : BitVec 5) :
    BitVec 32 :=
  size ++ 0b111000#6 ++ opc ++ 1#1 ++ rm ++ option ++ sh ++ 0b10#2 ++ rn ++ rt

/-- The `option` field of an index extension (`UXTW` 010, `LSL`/`UXTX` 011, `SXTW` 110, `SXTX` 111). -/
def _root_.Kraken.AArch64.MemExtendType.option : MemExtendType → BitVec 3
  | .UXTW => 2 | .UXTX => 3 | .SXTW => 6 | .SXTX => 7

/-- The width of the index register an extension reads, as assemblers require it (`W` for `UXTW` and
`SXTW`, `X` for `LSL`/`UXTX` and `SXTX`). Kraken's parser requires the same. -/
def _root_.Kraken.AArch64.MemExtendType.regWidth : MemExtendType → RegWidth
  | .UXTW | .SXTW => .W32 | .UXTX | .SXTX => .W64

/-- The `S` bit of an index shift for an access of `mw`: 0 for no shift, 1 for the access size's log2;
other shifts have no encoding. -/
def memShiftS : MemWidth → MemExtendAmount → Option (BitVec 1)
  | .W8, .E0 | .W16, .E0 | .W32, .E0 | .W64, .E0 => some 0
  | .W16, .E1 | .W32, .E2 | .W64, .E3 => some 1
  | .W8, .E1 | .W8, .E2 | .W8, .E3 | .W16, .E2 | .W16, .E3 | .W32, .E1 | .W32, .E3 | .W64, .E1
  | .W64, .E2 => none

/-- A register index an assembler accepts for an access of `mw`. -/
def memExtRegFits (mw : MemWidth) (er : MemExtRegExpr) : Bool :=
  (memShiftS mw er.ext.amount).isSome && decide (er.reg.w = er.ext.type.regWidth)

/-- The encoding of a load or store (register offset) of `mw`, if the index fits. -/
def ldStRegEnc (mw : MemWidth) (cls : Cls) (opc : BitVec 2) (rt : BitVec 5) (base : RegOrSp .W64)
    (er : MemExtRegExpr) : List Enc :=
  if memExtRegFits mw er then
    [⟨cls, ldStRegWord mw.sizeField opc (zrField er.reg.reg) er.ext.type.option
      ((memShiftS mw er.ext.amount).getD 0) (regField base) rt⟩]
  else []

/-- The encoding of a byte, halfword or sign-extending load or store of `mw` with an immediate
offset: unsigned offset (`clsU`), pre-index (`clsPre`) or post-index (`clsPost`). -/
def ldStImmEnc (mw : MemWidth) (clsU clsPre clsPost : Cls) (opc : BitVec 2) (rt : BitVec 5)
    (base : RegOrSp .W64) : Option Index → Int64 → List Enc
  | none, off => ldStUoffEnc mw clsU opc rt base off
  | some .Pre, off => ldStIdxEnc mw clsPre opc rt base 1 off
  | some .Post, off => ldStIdxEnc mw clsPost opc rt base 0 off

/-- An immediate offset of an access of `mw` fits: the scaled unsigned field without writeback,
the signed 9-bit field with it. -/
def ldStImmFits (mw : MemWidth) : Option Index → Int64 → Bool
  | none, off => uoffFits mw.bytes off
  | some _, off => simm9Fits off

/-- Load register (literal), general registers: `opc 011 0 00 imm19 Rt`. -/
def litWord (opc : BitVec 2) (imm19 : BitVec 19) (rt : BitVec 5) : BitVec 32 :=
  opc ++ 0b011000#6 ++ imm19 ++ rt

/-- The `opc` field of `LDR` (literal) into a register of width `w`. -/
def litOpc : RegWidth → BitVec 2
  | .W32 => 0
  | .W64 => 1

/-- The encoding of a load (literal) from label `l`, if the label is a multiple of 4 from the
instruction and within `±1 MiB`. Kraken loads from the label's address (`Literal.interpLoad`), as
an assembler reads `ldr x0, l`; the offset is that address minus the instruction's, as for a branch
(`branchOffset`). -/
def litEnc (cls : Cls) (opc : BitVec 2) (rt : BitVec 5) (val : ConstExpr → Int64) (l : Label) :
    List Enc :=
  if offsetFits 19 (branchOffset val (.label l)) then
    [⟨cls, litWord opc (offsetField 19 (branchOffset val (.label l))) rt⟩]
  else []

/-- The `S` bit of an index shift for a byte, halfword or word access of `mw` (register offset). A
byte access has only the shift `#0`, which Kraken always prints and assemblers then encode with `S`
set (the spec ignores `S` there); otherwise as `memShiftS`. -/
def narrowShiftS (mw : MemWidth) (a : MemExtendAmount) : Option (BitVec 1) :=
  match mw with
  | .W8 => match a with
    | .E0 => some 1
    | .E1 | .E2 | .E3 => none
  | .W16 | .W32 | .W64 => memShiftS mw a

/-- A register index an assembler accepts for a byte, halfword or word access of `mw`. -/
def narrowRegFits (mw : MemWidth) (er : MemExtRegExpr) : Bool :=
  (narrowShiftS mw er.ext.amount).isSome && decide (er.reg.w = er.ext.type.regWidth)

/-- The encoding of a byte, halfword or sign-extending load or store (register offset) of `mw`, if
the index fits. -/
def ldStRegNEnc (mw : MemWidth) (cls : Cls) (opc : BitVec 2) (rt : BitVec 5) (base : RegOrSp .W64)
    (er : MemExtRegExpr) : List Enc :=
  if narrowRegFits mw er then
    [⟨cls, ldStRegWord mw.sizeField opc (zrField er.reg.reg) er.ext.type.option
      ((narrowShiftS mw er.ext.amount).getD 0) (regField base) rt⟩]
  else []

/-- The `Rt` field of a prefetch operation: the type (`PLD` 00, `PLI` 01, `PST` 10), the target
cache level less one, and the policy (`KEEP` 0, `STRM` 1). -/
def prfopField : PrefetchOp → BitVec 5
  | .pldl1keep => 0 | .pldl1strm => 1 | .pldl2keep => 2 | .pldl2strm => 3
  | .pldl3keep => 4 | .pldl3strm => 5
  | .plil1keep => 8 | .plil1strm => 9 | .plil2keep => 10 | .plil2strm => 11
  | .plil3keep => 12 | .plil3strm => 13
  | .pstl1keep => 16 | .pstl1strm => 17 | .pstl2keep => 18 | .pstl2strm => 19
  | .pstl3keep => 20 | .pstl3strm => 21

/-- `DMB`, `DSB`, `ISB`: `1101010100 0 00 011 0011 CRm op2 11111` (`op2` is 100 for `DSB`, 101 for
`DMB`, 110 for `ISB`). -/
def barrierWord (crm : BitVec 4) (op2 : BitVec 3) : BitVec 32 :=
  0b11010101000000110011#20 ++ crm ++ op2 ++ 0b11111#5

/-- The `CRm` field of a `DMB` or `DSB` option: the shareability domain in the top two bits (outer
00, non 01, inner 10, full system 11) and the accesses in the bottom two (loads 01, stores 10, all
11). -/
def barrierField : BarrierOp → BitVec 4
  | .oshld => 1 | .oshst => 2 | .osh => 3
  | .nshld => 5 | .nshst => 6 | .nsh => 7
  | .ishld => 9 | .ishst => 10 | .ish => 11
  | .ld => 13 | .st => 14 | .sy => 15

/-- Load or store pair, general registers: `opc 101 0 idx L imm7 Rt2 Rn Rt` (`idx` is 001 for
post-index, 010 for signed offset, 011 for pre-index; `L` is 1 for a load). -/
def ldStPairWord (opc : BitVec 2) (idx : BitVec 3) (l : BitVec 1) (imm7 : BitVec 7) (rt2 rn rt : BitVec 5) :
    BitVec 32 :=
  opc ++ 0b101#3 ++ 0#1 ++ idx ++ l ++ imm7 ++ rt2 ++ rn ++ rt

/-- An offset fits the scaled signed 7-bit field of a pair of `bytes`-byte registers (the parser's
`checkPairOffset`). -/
def pairFits (bytes : Nat) (off : Int64) : Bool :=
  decide (-64 * (bytes : Int) ≤ off.toInt ∧ off.toInt % bytes = 0 ∧ off.toInt < 64 * bytes)

/-- The `opc` field of `LDP` and `STP` of width `w`. -/
def pairOpc : RegWidth → BitVec 2
  | .W32 => 0
  | .W64 => 2

/-- The encoding of a load or store pair of registers of `bytes` bytes, if its offset fits. -/
def ldStPairEnc (bytes : Nat) (cls : Cls) (opc : BitVec 2) (idx : BitVec 3) (l : BitVec 1)
    (rt rt2 : BitVec 5) (base : RegOrSp .W64) (off : Int64) : List Enc :=
  if pairFits bytes off then
    [⟨cls, ldStPairWord opc idx l (BitVec.ofInt 7 (off.toInt / bytes)) rt2 (regField base) rt⟩]
  else []

/-- `NOP`: the hint `1101010100 0 00 011 0010 0000 000 11111`. -/
def nopWord : BitVec 32 := 0xd503201f#32

/-- The barriers in the encoder's scope (part of `Instr.inScope`): `DMB` and `DSB` with every
option, and `ISB`; and `NOP`. Kraken models the barriers as no-ops pending its memory model (Kraken issue #353);
that is sound here because the theorems are about one instruction run by a single agent (`GAPS.md`,
GAP-14), where the order in which other observers see accesses, and the refetch of instructions,
are invisible. -/
def _root_.Kraken.AArch64.Instr.inScopeBarrier (i : Instr) : Bool :=
  match i with
  | ⟨_, .DMB _⟩ | ⟨_, .DSB _⟩ | ⟨_, .ISB⟩ | ⟨_, .NOP⟩ => true
  | _ => false

/-- An assembler accepts every barrier in scope, and `NOP` (part of `Instr.isEncodable`): they have
no constants. -/
def _root_.Kraken.AArch64.Instr.isEncodableBarrier (i : Instr) : Bool :=
  match i with
  | ⟨_, .DMB _⟩ | ⟨_, .DSB _⟩ | ⟨_, .ISB⟩ | ⟨_, .NOP⟩ => true
  | _ => false

/-- The encodings of a barrier: `DMB` and `DSB` with the option in `CRm` (never 0000 or 0100,
which are `SSBB` and `PSSBB`, as every option has an access type), and `ISB` with `CRm` 1111 (`SY`,
the only option an assembler writes as plain `isb`). `NOP` has one word under two classes: Arm's
XML gives the word both to `NOP` and to the generic hint `HINT #0`, whose encoding leaves the hint
number free (the encoding index resolves the generic row to the specific one). Both are encodings
here, so the theorems cover the word whichever class decodes it (`DecodeCovered`). -/
def encodeBarrier (i : Instr) : List Enc :=
  match i with
  | ⟨_, .DMB op⟩ => [⟨.instr_dmb, barrierWord (barrierField op) 0b101⟩]
  | ⟨_, .DSB op⟩ => [⟨.instr_dsb_iclass_memory_barrier, barrierWord (barrierField op) 0b100⟩]
  | ⟨_, .ISB⟩ => [⟨.instr_isb, barrierWord 0b1111 0b110⟩]
  | ⟨_, .NOP⟩ => [⟨.instr_nop, nopWord⟩, ⟨.instr_hint, nopWord⟩]
  | _ => []

/-- The load and store pairs in the encoder's scope (part of `Instr.inScope`): `LDP`, `STP` and
`LDPSW` with an immediate offset, signed offset, pre-index or post-index; otherwise the barriers
(`Instr.inScopeBarrier`). -/
def _root_.Kraken.AArch64.Instr.inScopePair (i : Instr) : Bool :=
  match i with
  | ⟨_, .LDP _ _ ⟨_, .imm _⟩⟩ | ⟨_, .STP _ _ ⟨_, .imm _⟩⟩ | ⟨_, .LDPSW _ _ ⟨_, .imm _⟩⟩ => true
  | i => i.inScopeBarrier

/-- An assembler accepts the offset of a load or store pair (part of `Instr.isEncodable`): a
multiple of the size, `-64` to `63` times it; otherwise as `Instr.isEncodableBarrier`. -/
def _root_.Kraken.AArch64.Instr.isEncodablePair (i : Instr) (val : ConstExpr → Int64) : Bool :=
  match i with
  | ⟨w, .LDP _ _ ⟨_, .imm ⟨c, _⟩⟩⟩ | ⟨w, .STP _ _ ⟨_, .imm ⟨c, _⟩⟩⟩ => pairFits (w : MemWidth).bytes (val c)
  | ⟨_, .LDPSW _ _ ⟨_, .imm ⟨c, _⟩⟩⟩ => pairFits 4 (val c)
  | i => i.isEncodableBarrier

/-- The encodings of a load or store pair; otherwise those of a barrier or `NOP` (`encodeBarrier`). -/
def encodePair (i : Instr) (val : ConstExpr → Int64) : List Enc :=
  match i with
  | ⟨w, .LDP d1 d2 ⟨base, .imm ⟨c, none⟩⟩⟩ =>
    ldStPairEnc (w : MemWidth).bytes .instr_ldp_gen_iclass_signed_offset (pairOpc w) 2 1 (zrField d1) (zrField d2)
      base (val c)
  | ⟨w, .STP s1 s2 ⟨base, .imm ⟨c, none⟩⟩⟩ =>
    ldStPairEnc (w : MemWidth).bytes .instr_stp_gen_iclass_signed_offset (pairOpc w) 2 0 (zrField s1) (zrField s2)
      base (val c)
  | ⟨_, .LDPSW d1 d2 ⟨base, .imm ⟨c, none⟩⟩⟩ =>
    ldStPairEnc 4 .instr_ldpsw_iclass_signed_offset 1 2 1 (zrField d1) (zrField d2) base (val c)
  | ⟨w, .LDP d1 d2 ⟨base, .imm ⟨c, some .Pre⟩⟩⟩ =>
    ldStPairEnc (w : MemWidth).bytes .instr_ldp_gen_iclass_pre_index (pairOpc w) 3 1 (zrField d1) (zrField d2)
      base (val c)
  | ⟨w, .STP s1 s2 ⟨base, .imm ⟨c, some .Pre⟩⟩⟩ =>
    ldStPairEnc (w : MemWidth).bytes .instr_stp_gen_iclass_pre_index (pairOpc w) 3 0 (zrField s1) (zrField s2)
      base (val c)
  | ⟨_, .LDPSW d1 d2 ⟨base, .imm ⟨c, some .Pre⟩⟩⟩ =>
    ldStPairEnc 4 .instr_ldpsw_iclass_pre_index 1 3 1 (zrField d1) (zrField d2) base (val c)
  | ⟨w, .LDP d1 d2 ⟨base, .imm ⟨c, some .Post⟩⟩⟩ =>
    ldStPairEnc (w : MemWidth).bytes .instr_ldp_gen_iclass_post_index (pairOpc w) 1 1 (zrField d1) (zrField d2)
      base (val c)
  | ⟨w, .STP s1 s2 ⟨base, .imm ⟨c, some .Post⟩⟩⟩ =>
    ldStPairEnc (w : MemWidth).bytes .instr_stp_gen_iclass_post_index (pairOpc w) 1 0 (zrField s1) (zrField s2)
      base (val c)
  | ⟨_, .LDPSW d1 d2 ⟨base, .imm ⟨c, some .Post⟩⟩⟩ =>
    ldStPairEnc 4 .instr_ldpsw_iclass_post_index 1 1 1 (zrField d1) (zrField d2) base (val c)
  | i => encodeBarrier i

/-- The prefetches in the encoder's scope (part of `Instr.inScope`): `PRFM` with an unsigned
offset or a register offset; otherwise the pairs (`Instr.inScopePair`). -/
def _root_.Kraken.AArch64.Instr.inScopePrfm (i : Instr) : Bool :=
  match i with
  | ⟨_, .PRFM _ ⟨_, .imm ⟨_, none⟩⟩⟩ | ⟨_, .PRFM _ ⟨_, .reg _⟩⟩ => true
  | i => i.inScopePair

/-- An assembler accepts the offset or index of a prefetch (part of `Instr.isEncodable`): as for an
8-byte load; otherwise as `Instr.isEncodablePair`. -/
def _root_.Kraken.AArch64.Instr.isEncodablePrfm (i : Instr) (val : ConstExpr → Int64) : Bool :=
  match i with
  | ⟨_, .PRFM _ ⟨_, .imm ⟨c, none⟩⟩⟩ => uoffFits 8 (val c)
  | ⟨_, .PRFM _ ⟨_, .reg er⟩⟩ => memExtRegFits .W64 er
  | i => i.isEncodablePair val

/-- The encodings of a prefetch: the words of an 8-byte load with `opc` 10 and the prefetch
operation in `Rt`; otherwise those of a pair (`encodePair`). -/
def encodePrfm (i : Instr) (val : ConstExpr → Int64) : List Enc :=
  match i with
  | ⟨_, .PRFM op ⟨base, .imm ⟨c, none⟩⟩⟩ =>
    ldStUoffEnc .W64 .instr_prfm_imm 2 (prfopField op) base (val c)
  | ⟨_, .PRFM op ⟨base, .reg er⟩⟩ => ldStRegEnc .W64 .instr_prfm_reg 2 (prfopField op) base er
  | i => encodePair i val

/-- The byte, halfword and sign-extending loads and stores (register offset) in the encoder's
scope (part of `Instr.inScope`); otherwise the prefetches (`Instr.inScopePrfm`). -/
def _root_.Kraken.AArch64.Instr.inScopeRegN (i : Instr) : Bool :=
  match i with
  | ⟨_, .LDRB _ ⟨_, .reg _⟩⟩ | ⟨_, .STRB _ ⟨_, .reg _⟩⟩ | ⟨_, .LDRH _ ⟨_, .reg _⟩⟩ => true
  | ⟨_, .STRH _ ⟨_, .reg _⟩⟩ | ⟨_, .LDRSB _ ⟨_, .reg _⟩⟩ | ⟨_, .LDRSH _ ⟨_, .reg _⟩⟩ => true
  | ⟨_, .LDRSW _ (.addr ⟨_, .reg _⟩)⟩ => true
  | i => i.inScopePrfm

/-- An assembler accepts the index of a byte, halfword or sign-extending load or store (register
offset) (part of `Instr.isEncodable`); otherwise as `Instr.isEncodablePrfm`. -/
def _root_.Kraken.AArch64.Instr.isEncodableRegN (i : Instr) (val : ConstExpr → Int64) : Bool :=
  match i with
  | ⟨_, .LDRB _ ⟨_, .reg er⟩⟩ | ⟨_, .STRB _ ⟨_, .reg er⟩⟩ | ⟨_, .LDRSB _ ⟨_, .reg er⟩⟩ =>
    narrowRegFits .W8 er
  | ⟨_, .LDRH _ ⟨_, .reg er⟩⟩ | ⟨_, .STRH _ ⟨_, .reg er⟩⟩ | ⟨_, .LDRSH _ ⟨_, .reg er⟩⟩ =>
    narrowRegFits .W16 er
  | ⟨_, .LDRSW _ (.addr ⟨_, .reg er⟩)⟩ => narrowRegFits .W32 er
  | i => i.isEncodablePrfm val

/-- The instructions in the encoder's scope: the shapes it has an encoder for, whatever the values of
their constants. Read this to know what the headline covers; everything else holds vacuously
(`Statement.lean`). `Proofs/Headline.lean` proves that `encode` produces an encoding exactly when
`i.inScope` holds and every constant fits its field (`encode_ne_nil_iff`). -/
def _root_.Kraken.AArch64.Instr.inScope (i : Instr) : Bool :=
  match i with
  | ⟨_, .ADD_e _ _ (.imm _)⟩ | ⟨_, .ADDS_e _ _ (.imm _)⟩ => true
  | ⟨_, .SUB_e _ _ (.imm _)⟩ | ⟨_, .SUBS_e _ _ (.imm _)⟩ => true
  | ⟨_, .ADD_e _ _ (.ext _)⟩ | ⟨_, .ADDS_e _ _ (.ext _)⟩ => true
  | ⟨_, .SUB_e _ _ (.ext _)⟩ | ⟨_, .SUBS_e _ _ (.ext _)⟩ => true
  | ⟨_, .B _⟩ | ⟨_, .BL _⟩ | ⟨_, .B_cond _ _⟩ | ⟨_, .CBZ _ _⟩ | ⟨_, .CBNZ _ _⟩ => true
  | ⟨_, .TBZ _ _ _⟩ | ⟨_, .TBNZ _ _ _⟩ => true
  | ⟨_, .BR _⟩ | ⟨_, .BLR _⟩ | ⟨_, .RET _⟩ => true
  | ⟨_, .MOVZ _ _ _⟩ | ⟨_, .MOVN _ _ _⟩ | ⟨_, .MOVK _ _ _⟩ => true
  | ⟨_, .CSEL _ _ _ _⟩ | ⟨_, .CSINC _ _ _ _⟩ | ⟨_, .CSINV _ _ _ _⟩ | ⟨_, .CSNEG _ _ _ _⟩ => true
  | ⟨_, .ADR _ _⟩ | ⟨_, .ADRP _ _⟩ => true
  | ⟨_, .AND_i _ _ _⟩ | ⟨_, .ORR_i _ _ _⟩ | ⟨_, .EOR_i _ _ _⟩ | ⟨_, .ANDS_i _ _ _⟩ => true
  | ⟨_, .ADC _ _ _⟩ | ⟨_, .ADCS _ _ _⟩ | ⟨_, .SBC _ _ _⟩ | ⟨_, .SBCS _ _ _⟩ => true
  | ⟨_, .CCMP_reg _ _ _ _⟩ | ⟨_, .CCMP_imm _ _ _ _⟩ | ⟨_, .CCMN_reg _ _ _ _⟩ | ⟨_, .CCMN_imm _ _ _ _⟩ => true
  | ⟨_, .MADD _ _ _ _⟩ | ⟨_, .MSUB _ _ _ _⟩ | ⟨_, .SMULH _ _ _⟩ | ⟨_, .UMULH _ _ _⟩ => true
  | ⟨_, .SMADDL _ _ _ _⟩ | ⟨_, .UMADDL _ _ _ _⟩ | ⟨_, .SMSUBL _ _ _ _⟩ | ⟨_, .UMSUBL _ _ _ _⟩ => true
  | ⟨_, .SDIV _ _ _⟩ | ⟨_, .UDIV _ _ _⟩ => true
  | ⟨_, .AND_s _ _ _⟩ | ⟨_, .BIC_s _ _ _⟩ | ⟨_, .ORR_s _ _ _⟩ | ⟨_, .ORN_s _ _ _⟩ => true
  | ⟨_, .EOR_s _ _ _⟩ | ⟨_, .EON_s _ _ _⟩ | ⟨_, .ANDS_s _ _ _⟩ | ⟨_, .BICS_s _ _ _⟩ => true
  | ⟨_, .SBFM _ _ _ _⟩ | ⟨_, .BFM _ _ _ _⟩ | ⟨_, .UBFM _ _ _ _⟩ | ⟨_, .EXTR _ _ _ _⟩ => true
  | ⟨_, .LSLV _ _ _⟩ | ⟨_, .LSRV _ _ _⟩ | ⟨_, .ASRV _ _ _⟩ | ⟨_, .RORV _ _ _⟩ => true
  | ⟨_, .CLZ _ _⟩ | ⟨_, .CLS _ _⟩ | ⟨_, .RBIT _ _⟩ | ⟨_, .REV _ _⟩ | ⟨_, .REV16 _ _⟩ => true
  | ⟨_, .REV32 _ _⟩ => true
  | ⟨_, .ADD_s _ _ _⟩ | ⟨_, .ADDS_s _ _ _⟩ | ⟨_, .SUB_s _ _ _⟩ | ⟨_, .SUBS_s _ _ _⟩ => true
  | ⟨_, .LDR _ (.addr ⟨_, .imm ⟨_, _⟩⟩)⟩ | ⟨_, .STR _ ⟨_, .imm ⟨_, _⟩⟩⟩ => true
  | ⟨_, .LDUR _ _⟩ | ⟨_, .STUR _ _⟩ | ⟨_, .LDURB _ _⟩ | ⟨_, .STURB _ _⟩ | ⟨_, .LDURH _ _⟩ => true
  | ⟨_, .STURH _ _⟩ | ⟨_, .LDURSB _ _⟩ | ⟨_, .LDURSH _ _⟩ | ⟨_, .LDURSW _ _⟩ => true
  | ⟨_, .LDR _ (.addr ⟨_, .reg _⟩)⟩ | ⟨_, .STR _ ⟨_, .reg _⟩⟩ => true
  | ⟨_, .LDRB _ ⟨_, .imm _⟩⟩ | ⟨_, .STRB _ ⟨_, .imm _⟩⟩ | ⟨_, .LDRH _ ⟨_, .imm _⟩⟩ => true
  | ⟨_, .STRH _ ⟨_, .imm _⟩⟩ | ⟨_, .LDRSB _ ⟨_, .imm _⟩⟩ | ⟨_, .LDRSH _ ⟨_, .imm _⟩⟩ => true
  | ⟨_, .LDRSW _ (.addr ⟨_, .imm _⟩)⟩ => true
  | ⟨_, .LDR _ (.lit (.addr _))⟩ | ⟨_, .LDRSW _ (.lit (.addr _))⟩ => true
  -- LDRB, STRB, LDRH, STRH, LDRSB, LDRSH and LDRSW with a register offset (`.reg`), PRFM with an
  -- unsigned or register offset, LDP, STP and LDPSW with an immediate offset (`.imm`), and DMB and
  -- ISB, in helpers so that case splits over this match stay small:
  | i => i.inScopeRegN

/-- The constants of `i` fit their fields under `val`: an assembler accepts it. -/
def _root_.Kraken.AArch64.Instr.isEncodable (i : Instr) (val : ConstExpr → Int64) : Bool :=
  match i with
  | ⟨_, .ADD_e _ _ (.imm ⟨c, _⟩)⟩ | ⟨_, .ADDS_e _ _ (.imm ⟨c, _⟩)⟩ | ⟨_, .SUB_e _ _ (.imm ⟨c, _⟩)⟩
  | ⟨_, .SUBS_e _ _ (.imm ⟨c, _⟩)⟩ => decide (0 ≤ (val c).toInt ∧ (val c).toInt < 4096)
  | ⟨w, .ADD_e _ _ (.ext er)⟩ | ⟨w, .ADDS_e _ _ (.ext er)⟩ | ⟨w, .SUB_e _ _ (.ext er)⟩
  | ⟨w, .SUBS_e _ _ (.ext er)⟩ => extRegFits w er
  | ⟨_, .B t⟩ | ⟨_, .BL t⟩ => offsetFits 26 (branchOffset val t)
  | ⟨_, .B_cond _ t⟩ | ⟨_, .CBZ _ t⟩ | ⟨_, .CBNZ _ t⟩ => offsetFits 19 (branchOffset val t)
  | ⟨w, .TBZ _ bit t⟩ | ⟨w, .TBNZ _ bit t⟩ => decide (bit < w.bits) && offsetFits 14 (branchOffset val t)
  | ⟨_, .BR _⟩ | ⟨_, .BLR _⟩ | ⟨_, .RET _⟩ => true
  | ⟨_, .MOVZ _ c _⟩ | ⟨_, .MOVN _ c _⟩ | ⟨_, .MOVK _ c _⟩ => imm16Fits (val c)
  | ⟨_, .CSEL _ _ _ _⟩ | ⟨_, .CSINC _ _ _ _⟩ | ⟨_, .CSINV _ _ _ _⟩ | ⟨_, .CSNEG _ _ _ _⟩ => true
  | ⟨_, .ADR _ t⟩ => adrFits (branchOffset val t)
  | ⟨_, .ADRP _ t⟩ => adrpFits (adrpOffset val t)
  | ⟨w, .AND_i _ _ c⟩ | ⟨w, .ORR_i _ _ c⟩ | ⟨w, .EOR_i _ _ c⟩ | ⟨w, .ANDS_i _ _ c⟩ =>
    (logImmFields w (val c)).isSome
  | ⟨_, .ADC _ _ _⟩ | ⟨_, .ADCS _ _ _⟩ | ⟨_, .SBC _ _ _⟩ | ⟨_, .SBCS _ _ _⟩ => true
  | ⟨_, .CCMP_reg _ _ nzcv _⟩ | ⟨_, .CCMN_reg _ _ nzcv _⟩ => decide (nzcv < 16)
  | ⟨_, .CCMP_imm _ imm nzcv _⟩ | ⟨_, .CCMN_imm _ imm nzcv _⟩ => decide (imm < 32 ∧ nzcv < 16)
  | ⟨_, .MADD _ _ _ _⟩ | ⟨_, .MSUB _ _ _ _⟩ | ⟨_, .SMULH _ _ _⟩ | ⟨_, .UMULH _ _ _⟩ => true
  | ⟨_, .SMADDL _ _ _ _⟩ | ⟨_, .UMADDL _ _ _ _⟩ | ⟨_, .SMSUBL _ _ _ _⟩ | ⟨_, .UMSUBL _ _ _ _⟩ => true
  | ⟨_, .SDIV _ _ _⟩ | ⟨_, .UDIV _ _ _⟩ => true
  | ⟨w, .AND_s _ _ src2⟩ | ⟨w, .BIC_s _ _ src2⟩ | ⟨w, .ORR_s _ _ src2⟩ | ⟨w, .ORN_s _ _ src2⟩
  | ⟨w, .EOR_s _ _ src2⟩ | ⟨w, .EON_s _ _ src2⟩ | ⟨w, .ANDS_s _ _ src2⟩ | ⟨w, .BICS_s _ _ src2⟩ =>
    shiftFits w src2.amount
  | ⟨w, .SBFM _ _ immr imms⟩ | ⟨w, .BFM _ _ immr imms⟩ | ⟨w, .UBFM _ _ immr imms⟩ =>
    decide (immr < w.bits ∧ imms < w.bits)
  | ⟨w, .EXTR _ _ _ lsb⟩ => decide (lsb < w.bits)
  | ⟨_, .LSLV _ _ _⟩ | ⟨_, .LSRV _ _ _⟩ | ⟨_, .ASRV _ _ _⟩ | ⟨_, .RORV _ _ _⟩ => true
  | ⟨_, .CLZ _ _⟩ | ⟨_, .CLS _ _⟩ | ⟨_, .RBIT _ _⟩ | ⟨_, .REV _ _⟩ | ⟨_, .REV16 _ _⟩ => true
  | ⟨_, .REV32 _ _⟩ => true
  | ⟨_, .ADD_s _ _ e⟩ | ⟨_, .ADDS_s _ _ e⟩ | ⟨_, .SUB_s _ _ e⟩ | ⟨_, .SUBS_s _ _ e⟩ => addSubShiftFits e
  | ⟨w, .LDR _ (.addr ⟨_, .imm ⟨c, none⟩⟩)⟩ | ⟨w, .STR _ ⟨_, .imm ⟨c, none⟩⟩⟩ =>
    uoffFits (w : MemWidth).bytes (val c)
  | ⟨_, .LDR _ (.addr ⟨_, .imm ⟨c, some _⟩⟩)⟩ | ⟨_, .STR _ ⟨_, .imm ⟨c, some _⟩⟩⟩ => simm9Fits (val c)
  | ⟨_, .LDUR _ ⟨_, c⟩⟩ | ⟨_, .STUR _ ⟨_, c⟩⟩ | ⟨_, .LDURB _ ⟨_, c⟩⟩ | ⟨_, .STURB _ ⟨_, c⟩⟩
  | ⟨_, .LDURH _ ⟨_, c⟩⟩ | ⟨_, .STURH _ ⟨_, c⟩⟩ | ⟨_, .LDURSB _ ⟨_, c⟩⟩ | ⟨_, .LDURSH _ ⟨_, c⟩⟩
  | ⟨_, .LDURSW _ ⟨_, c⟩⟩ => simm9Fits (val c)
  | ⟨w, .LDR _ (.addr ⟨_, .reg er⟩)⟩ | ⟨w, .STR _ ⟨_, .reg er⟩⟩ => memExtRegFits w er
  | ⟨_, .LDRB _ ⟨_, .imm ⟨c, ix⟩⟩⟩ | ⟨_, .STRB _ ⟨_, .imm ⟨c, ix⟩⟩⟩ => ldStImmFits .W8 ix (val c)
  | ⟨_, .LDRH _ ⟨_, .imm ⟨c, ix⟩⟩⟩ | ⟨_, .STRH _ ⟨_, .imm ⟨c, ix⟩⟩⟩ => ldStImmFits .W16 ix (val c)
  | ⟨_, .LDRSB _ ⟨_, .imm ⟨c, ix⟩⟩⟩ => ldStImmFits .W8 ix (val c)
  | ⟨_, .LDRSH _ ⟨_, .imm ⟨c, ix⟩⟩⟩ => ldStImmFits .W16 ix (val c)
  | ⟨_, .LDRSW _ (.addr ⟨_, .imm ⟨c, ix⟩⟩)⟩ => ldStImmFits .W32 ix (val c)
  | ⟨_, .LDR _ (.lit (.addr ⟨l⟩))⟩ | ⟨_, .LDRSW _ (.lit (.addr ⟨l⟩))⟩ =>
    offsetFits 19 (branchOffset val (.label l))
  -- LDRB, STRB, LDRH, STRH, LDRSB, LDRSH and LDRSW with a register offset, PRFM, LDP, STP and
  -- LDPSW, DMB, DSB, ISB and NOP:
  | i => i.isEncodableRegN val

/-- The encodings of a byte, halfword or sign-extending load or store (register offset), otherwise
of a prefetch (`encodePrfm`); kept out of `encode`'s match so that case splits on it stay small. -/
def encodeRegN (i : Instr) (val : ConstExpr → Int64) : List Enc :=
  match i with
  | ⟨_, .LDRB dst ⟨base, .reg er⟩⟩ => ldStRegNEnc .W8 .instr_ldrb_reg 1 (zrField dst) base er
  | ⟨_, .STRB src ⟨base, .reg er⟩⟩ => ldStRegNEnc .W8 .instr_strb_reg 0 (zrField src) base er
  | ⟨_, .LDRH dst ⟨base, .reg er⟩⟩ => ldStRegNEnc .W16 .instr_ldrh_reg 1 (zrField dst) base er
  | ⟨_, .STRH src ⟨base, .reg er⟩⟩ => ldStRegNEnc .W16 .instr_strh_reg 0 (zrField src) base er
  | ⟨w, .LDRSB dst ⟨base, .reg er⟩⟩ =>
    ldStRegNEnc .W8 .instr_ldrsb_reg (sxOpc w) (zrField dst) base er
  | ⟨w, .LDRSH dst ⟨base, .reg er⟩⟩ =>
    ldStRegNEnc .W16 .instr_ldrsh_reg (sxOpc w) (zrField dst) base er
  | ⟨_, .LDRSW dst (.addr ⟨base, .reg er⟩)⟩ =>
    ldStRegNEnc .W32 .instr_ldrsw_reg 2 (zrField dst) base er
  | i => encodePrfm i val

/-- The encodings of `i`, with each constant `c` valued `val c`. -/
def encode (i : Instr) (val : ConstExpr → Int64) : List Enc :=
  match i with
  | ⟨w, .ADD_e dst src1 (.imm ⟨c, sh⟩)⟩ =>
    let v := (val c).toInt
    if 0 ≤ v ∧ v < 4096 then
      [⟨.instr_add_addsub_imm,
        addImmWord (sfBit w) (ImmShift.bit sh) (BitVec.ofInt 12 v) (regField src1) (regField dst)⟩]
    else []
  | ⟨w, .ADDS_e dst src1 (.imm ⟨c, sh⟩)⟩ =>
    let v := (val c).toInt
    if 0 ≤ v ∧ v < 4096 then
      [⟨.instr_adds_addsub_imm,
        addSubImmWord (sfBit w) 0 1 (ImmShift.bit sh) (BitVec.ofInt 12 v) (regField src1) (zrField dst)⟩]
    else []
  | ⟨w, .SUB_e dst src1 (.imm ⟨c, sh⟩)⟩ =>
    let v := (val c).toInt
    if 0 ≤ v ∧ v < 4096 then
      [⟨.instr_sub_addsub_imm,
        addSubImmWord (sfBit w) 1 0 (ImmShift.bit sh) (BitVec.ofInt 12 v) (regField src1) (regField dst)⟩]
    else []
  | ⟨w, .SUBS_e dst src1 (.imm ⟨c, sh⟩)⟩ =>
    let v := (val c).toInt
    if 0 ≤ v ∧ v < 4096 then
      [⟨.instr_subs_addsub_imm,
        addSubImmWord (sfBit w) 1 1 (ImmShift.bit sh) (BitVec.ofInt 12 v) (regField src1) (zrField dst)⟩]
    else []
  | ⟨w, .ADD_e dst src1 (.ext er)⟩ => addSubExtEnc w .instr_add_addsub_ext 0 0 (regField dst) (regField src1) er
  | ⟨w, .ADDS_e dst src1 (.ext er)⟩ => addSubExtEnc w .instr_adds_addsub_ext 0 1 (zrField dst) (regField src1) er
  | ⟨w, .SUB_e dst src1 (.ext er)⟩ => addSubExtEnc w .instr_sub_addsub_ext 1 0 (regField dst) (regField src1) er
  | ⟨w, .SUBS_e dst src1 (.ext er)⟩ => addSubExtEnc w .instr_subs_addsub_ext 1 1 (zrField dst) (regField src1) er
  | ⟨_, .B t⟩ =>
    let off := branchOffset val t
    if offsetFits 26 off then [⟨.instr_b_uncond, bImmWord 0 (offsetField 26 off)⟩] else []
  | ⟨_, .BL t⟩ =>
    let off := branchOffset val t
    if offsetFits 26 off then [⟨.instr_bl, bImmWord 1 (offsetField 26 off)⟩] else []
  | ⟨_, .B_cond cc t⟩ =>
    let off := branchOffset val t
    if offsetFits 19 off then
      [⟨.instr_b_cond, bCondWord (offsetField 19 off) (BitVec.ofNat 4 cc.num)⟩]
    else []
  | ⟨w, .CBZ r t⟩ =>
    let off := branchOffset val t
    if offsetFits 19 off then [⟨.instr_cbz, cbWord (sfBit w) 0 (offsetField 19 off) (zrField r)⟩]
    else []
  | ⟨w, .CBNZ r t⟩ =>
    let off := branchOffset val t
    if offsetFits 19 off then [⟨.instr_cbnz, cbWord (sfBit w) 1 (offsetField 19 off) (zrField r)⟩]
    else []
  | ⟨w, .TBZ r bit t⟩ =>
    let off := branchOffset val t
    if bit < w.bits ∧ offsetFits 14 off = true then
      [⟨.instr_tbz, tbWord (BitVec.ofNat 1 (bit / 32)) 0 (BitVec.ofNat 5 bit) (offsetField 14 off)
        (zrField r)⟩]
    else []
  | ⟨w, .TBNZ r bit t⟩ =>
    let off := branchOffset val t
    if bit < w.bits ∧ offsetFits 14 off = true then
      [⟨.instr_tbnz, tbWord (BitVec.ofNat 1 (bit / 32)) 1 (BitVec.ofNat 5 bit) (offsetField 14 off)
        (zrField r)⟩]
    else []
  | ⟨_, .BR r⟩ => [⟨.instr_br, brRegWord 0 (zrField r)⟩]
  | ⟨_, .BLR r⟩ => [⟨.instr_blr, brRegWord 1 (zrField r)⟩]
  | ⟨_, .RET r⟩ => [⟨.instr_ret, brRegWord 2 (zrField r)⟩]
  | ⟨w, .MOVZ r c sh⟩ =>
    if imm16Fits (val c) then
      [⟨.instr_movz, movWideWord (sfBit w) 2 sh.hw (BitVec.ofInt 16 (val c).toInt) (zrField r)⟩]
    else []
  | ⟨w, .MOVN r c sh⟩ =>
    if imm16Fits (val c) then
      [⟨.instr_movn, movWideWord (sfBit w) 0 sh.hw (BitVec.ofInt 16 (val c).toInt) (zrField r)⟩]
    else []
  | ⟨w, .MOVK r c sh⟩ =>
    if imm16Fits (val c) then
      [⟨.instr_movk, movWideWord (sfBit w) 3 sh.hw (BitVec.ofInt 16 (val c).toInt) (zrField r)⟩]
    else []
  | ⟨w, .CSEL d n m cc⟩ =>
    [⟨.instr_csel, csWord (sfBit w) 0 0 (zrField m) (BitVec.ofNat 4 cc.num) (zrField n) (zrField d)⟩]
  | ⟨w, .CSINC d n m cc⟩ =>
    [⟨.instr_csinc, csWord (sfBit w) 0 1 (zrField m) (BitVec.ofNat 4 cc.num) (zrField n) (zrField d)⟩]
  | ⟨w, .CSINV d n m cc⟩ =>
    [⟨.instr_csinv, csWord (sfBit w) 1 0 (zrField m) (BitVec.ofNat 4 cc.num) (zrField n) (zrField d)⟩]
  | ⟨w, .CSNEG d n m cc⟩ =>
    [⟨.instr_csneg, csWord (sfBit w) 1 1 (zrField m) (BitVec.ofNat 4 cc.num) (zrField n) (zrField d)⟩]
  | ⟨_, .ADR r t⟩ =>
    let off := branchOffset val t
    if adrFits off then [⟨.instr_adr, adrWord 0 (BitVec.ofInt 21 off.toInt) (zrField r)⟩] else []
  | ⟨_, .ADRP r t⟩ =>
    let off := adrpOffset val t
    if adrpFits off then
      [⟨.instr_adrp, adrWord 1 (BitVec.ofInt 21 (off.toInt / 4096)) (zrField r)⟩]
    else []
  | ⟨w, .AND_i dst src c⟩ => logImmEnc w .instr_and_log_imm 0 (regField dst) (zrField src) (val c)
  | ⟨w, .ORR_i dst src c⟩ => logImmEnc w .instr_orr_log_imm 1 (regField dst) (zrField src) (val c)
  | ⟨w, .EOR_i dst src c⟩ => logImmEnc w .instr_eor_log_imm 2 (regField dst) (zrField src) (val c)
  | ⟨w, .ANDS_i dst src c⟩ => logImmEnc w .instr_ands_log_imm 3 (zrField dst) (zrField src) (val c)
  | ⟨w, .ADC d n m⟩ => [⟨.instr_adc, carryWord (sfBit w) 0 0 (zrField m) (zrField n) (zrField d)⟩]
  | ⟨w, .ADCS d n m⟩ => [⟨.instr_adcs, carryWord (sfBit w) 0 1 (zrField m) (zrField n) (zrField d)⟩]
  | ⟨w, .SBC d n m⟩ => [⟨.instr_sbc, carryWord (sfBit w) 1 0 (zrField m) (zrField n) (zrField d)⟩]
  | ⟨w, .SBCS d n m⟩ => [⟨.instr_sbcs, carryWord (sfBit w) 1 1 (zrField m) (zrField n) (zrField d)⟩]
  | ⟨w, .CCMP_reg n m nzcv cc⟩ =>
    if nzcv < 16 then
      [⟨.instr_ccmp_reg,
        ccWord (sfBit w) 1 0 (zrField m) (BitVec.ofNat 4 cc.num) (zrField n) (BitVec.ofNat 4 nzcv)⟩]
    else []
  | ⟨w, .CCMP_imm n imm nzcv cc⟩ =>
    if imm < 32 ∧ nzcv < 16 then
      [⟨.instr_ccmp_imm,
        ccWord (sfBit w) 1 1 (BitVec.ofNat 5 imm) (BitVec.ofNat 4 cc.num) (zrField n) (BitVec.ofNat 4 nzcv)⟩]
    else []
  | ⟨w, .CCMN_reg n m nzcv cc⟩ =>
    if nzcv < 16 then
      [⟨.instr_ccmn_reg,
        ccWord (sfBit w) 0 0 (zrField m) (BitVec.ofNat 4 cc.num) (zrField n) (BitVec.ofNat 4 nzcv)⟩]
    else []
  | ⟨w, .CCMN_imm n imm nzcv cc⟩ =>
    if imm < 32 ∧ nzcv < 16 then
      [⟨.instr_ccmn_imm,
        ccWord (sfBit w) 0 1 (BitVec.ofNat 5 imm) (BitVec.ofNat 4 cc.num) (zrField n) (BitVec.ofNat 4 nzcv)⟩]
    else []
  | ⟨w, .MADD d n m a⟩ =>
    [⟨.instr_madd, dp3Word (sfBit w) 0 (zrField m) 0 (zrField a) (zrField n) (zrField d)⟩]
  | ⟨w, .MSUB d n m a⟩ =>
    [⟨.instr_msub, dp3Word (sfBit w) 0 (zrField m) 1 (zrField a) (zrField n) (zrField d)⟩]
  | ⟨_, .SMULH d n m⟩ => [⟨.instr_smulh, dp3Word 1 2 (zrField m) 0 31 (zrField n) (zrField d)⟩]
  | ⟨_, .UMULH d n m⟩ => [⟨.instr_umulh, dp3Word 1 6 (zrField m) 0 31 (zrField n) (zrField d)⟩]
  | ⟨_, .SMADDL d n m a⟩ =>
    [⟨.instr_smaddl, dp3Word 1 1 (zrField m) 0 (zrField a) (zrField n) (zrField d)⟩]
  | ⟨_, .SMSUBL d n m a⟩ =>
    [⟨.instr_smsubl, dp3Word 1 1 (zrField m) 1 (zrField a) (zrField n) (zrField d)⟩]
  | ⟨_, .UMADDL d n m a⟩ =>
    [⟨.instr_umaddl, dp3Word 1 5 (zrField m) 0 (zrField a) (zrField n) (zrField d)⟩]
  | ⟨_, .UMSUBL d n m a⟩ =>
    [⟨.instr_umsubl, dp3Word 1 5 (zrField m) 1 (zrField a) (zrField n) (zrField d)⟩]
  | ⟨w, .UDIV d n m⟩ => [⟨.instr_udiv, dp2Word (sfBit w) (zrField m) 2 (zrField n) (zrField d)⟩]
  | ⟨w, .SDIV d n m⟩ => [⟨.instr_sdiv, dp2Word (sfBit w) (zrField m) 3 (zrField n) (zrField d)⟩]
  | ⟨_, .AND_s dst src1 src2⟩ => logShiftEnc .instr_and_log_shift 0 0 dst src1 src2
  | ⟨_, .BIC_s dst src1 src2⟩ => logShiftEnc .instr_bic_log_shift 0 1 dst src1 src2
  | ⟨_, .ORR_s dst src1 src2⟩ => logShiftEnc .instr_orr_log_shift 1 0 dst src1 src2
  | ⟨_, .ORN_s dst src1 src2⟩ => logShiftEnc .instr_orn_log_shift 1 1 dst src1 src2
  | ⟨_, .EOR_s dst src1 src2⟩ => logShiftEnc .instr_eor_log_shift 2 0 dst src1 src2
  | ⟨_, .EON_s dst src1 src2⟩ => logShiftEnc .instr_eon 2 1 dst src1 src2
  | ⟨_, .ANDS_s dst src1 src2⟩ => logShiftEnc .instr_ands_log_shift 3 0 dst src1 src2
  | ⟨_, .BICS_s dst src1 src2⟩ => logShiftEnc .instr_bics 3 1 dst src1 src2
  | ⟨w, .SBFM dst src immr imms⟩ => bfmEnc w .instr_sbfm 0 (zrField dst) (zrField src) immr imms
  | ⟨w, .BFM dst src immr imms⟩ => bfmEnc w .instr_bfm 1 (zrField dst) (zrField src) immr imms
  | ⟨w, .UBFM dst src immr imms⟩ => bfmEnc w .instr_ubfm 2 (zrField dst) (zrField src) immr imms
  | ⟨w, .EXTR dst src1 src2 lsb⟩ =>
    if lsb < w.bits then
      [⟨.instr_extr, extrWord (sfBit w) (zrField src2) (BitVec.ofNat 6 lsb) (zrField src1) (zrField dst)⟩]
    else []
  | ⟨w, .LSLV d n m⟩ => [⟨.instr_lslv, dp2Word (sfBit w) (zrField m) 8 (zrField n) (zrField d)⟩]
  | ⟨w, .LSRV d n m⟩ => [⟨.instr_lsrv, dp2Word (sfBit w) (zrField m) 9 (zrField n) (zrField d)⟩]
  | ⟨w, .ASRV d n m⟩ => [⟨.instr_asrv, dp2Word (sfBit w) (zrField m) 10 (zrField n) (zrField d)⟩]
  | ⟨w, .RORV d n m⟩ => [⟨.instr_rorv, dp2Word (sfBit w) (zrField m) 11 (zrField n) (zrField d)⟩]
  | ⟨w, .CLZ d n⟩ => [⟨.instr_clz_int, dp1Word (sfBit w) 0b000100 (zrField n) (zrField d)⟩]
  | ⟨w, .CLS d n⟩ => [⟨.instr_cls_int, dp1Word (sfBit w) 0b000101 (zrField n) (zrField d)⟩]
  | ⟨w, .RBIT d n⟩ => [⟨.instr_rbit_int, dp1Word (sfBit w) 0b000000 (zrField n) (zrField d)⟩]
  | ⟨w, .REV16 d n⟩ => [⟨.instr_rev16_int, dp1Word (sfBit w) 0b000001 (zrField n) (zrField d)⟩]
  | ⟨_, .REV32 d n⟩ => [⟨.instr_rev32_int, dp1Word 1 0b000010 (zrField n) (zrField d)⟩]
  | ⟨w, .REV d n⟩ => [⟨.instr_rev, dp1Word (sfBit w) (revOpc w) (zrField n) (zrField d)⟩]
  | ⟨_, .ADD_s dst src1 src2⟩ => addSubShiftEnc .instr_add_addsub_shift 0 0 dst src1 src2
  | ⟨_, .ADDS_s dst src1 src2⟩ => addSubShiftEnc .instr_adds_addsub_shift 0 1 dst src1 src2
  | ⟨_, .SUB_s dst src1 src2⟩ => addSubShiftEnc .instr_sub_addsub_shift 1 0 dst src1 src2
  | ⟨_, .SUBS_s dst src1 src2⟩ => addSubShiftEnc .instr_subs_addsub_shift 1 1 dst src1 src2
  | ⟨w, .LDR dst (.addr ⟨base, .imm ⟨c, none⟩⟩)⟩ =>
    ldStUoffEnc w .instr_ldr_imm_gen_iclass_unsigned_offset 1 (zrField dst) base (val c)
  | ⟨w, .STR src ⟨base, .imm ⟨c, none⟩⟩⟩ =>
    ldStUoffEnc w .instr_str_imm_gen_iclass_unsigned_offset 0 (zrField src) base (val c)
  | ⟨w, .LDR dst (.addr ⟨base, .imm ⟨c, some .Pre⟩⟩)⟩ =>
    ldStIdxEnc w .instr_ldr_imm_gen_iclass_pre_index 1 (zrField dst) base 1 (val c)
  | ⟨w, .LDR dst (.addr ⟨base, .imm ⟨c, some .Post⟩⟩)⟩ =>
    ldStIdxEnc w .instr_ldr_imm_gen_iclass_post_index 1 (zrField dst) base 0 (val c)
  | ⟨w, .STR src ⟨base, .imm ⟨c, some .Pre⟩⟩⟩ =>
    ldStIdxEnc w .instr_str_imm_gen_iclass_pre_index 0 (zrField src) base 1 (val c)
  | ⟨w, .STR src ⟨base, .imm ⟨c, some .Post⟩⟩⟩ =>
    ldStIdxEnc w .instr_str_imm_gen_iclass_post_index 0 (zrField src) base 0 (val c)
  | ⟨w, .LDUR dst ⟨base, c⟩⟩ =>
    ldStUrEnc .instr_ldur_gen (w : MemWidth).sizeField 1 (zrField dst) base (val c)
  | ⟨w, .STUR src ⟨base, c⟩⟩ =>
    ldStUrEnc .instr_stur_gen (w : MemWidth).sizeField 0 (zrField src) base (val c)
  | ⟨_, .LDURB dst ⟨base, c⟩⟩ => ldStUrEnc .instr_ldurb 0 1 (zrField dst) base (val c)
  | ⟨_, .STURB src ⟨base, c⟩⟩ => ldStUrEnc .instr_sturb 0 0 (zrField src) base (val c)
  | ⟨_, .LDURH dst ⟨base, c⟩⟩ => ldStUrEnc .instr_ldurh 1 1 (zrField dst) base (val c)
  | ⟨_, .STURH src ⟨base, c⟩⟩ => ldStUrEnc .instr_sturh 1 0 (zrField src) base (val c)
  | ⟨w, .LDURSB dst ⟨base, c⟩⟩ => ldStUrEnc .instr_ldursb 0 (sxOpc w) (zrField dst) base (val c)
  | ⟨w, .LDURSH dst ⟨base, c⟩⟩ => ldStUrEnc .instr_ldursh 1 (sxOpc w) (zrField dst) base (val c)
  | ⟨_, .LDURSW dst ⟨base, c⟩⟩ => ldStUrEnc .instr_ldursw 2 2 (zrField dst) base (val c)
  | ⟨w, .LDR dst (.addr ⟨base, .reg er⟩)⟩ => ldStRegEnc w .instr_ldr_reg_gen 1 (zrField dst) base er
  | ⟨w, .STR src ⟨base, .reg er⟩⟩ => ldStRegEnc w .instr_str_reg_gen 0 (zrField src) base er
  | ⟨_, .LDRB dst ⟨base, .imm ⟨c, ix⟩⟩⟩ =>
    ldStImmEnc .W8 .instr_ldrb_imm_iclass_unsigned_offset .instr_ldrb_imm_iclass_pre_index
      .instr_ldrb_imm_iclass_post_index 1 (zrField dst) base ix (val c)
  | ⟨_, .STRB src ⟨base, .imm ⟨c, ix⟩⟩⟩ =>
    ldStImmEnc .W8 .instr_strb_imm_iclass_unsigned_offset .instr_strb_imm_iclass_pre_index
      .instr_strb_imm_iclass_post_index 0 (zrField src) base ix (val c)
  | ⟨_, .LDRH dst ⟨base, .imm ⟨c, ix⟩⟩⟩ =>
    ldStImmEnc .W16 .instr_ldrh_imm_iclass_unsigned_offset .instr_ldrh_imm_iclass_pre_index
      .instr_ldrh_imm_iclass_post_index 1 (zrField dst) base ix (val c)
  | ⟨_, .STRH src ⟨base, .imm ⟨c, ix⟩⟩⟩ =>
    ldStImmEnc .W16 .instr_strh_imm_iclass_unsigned_offset .instr_strh_imm_iclass_pre_index
      .instr_strh_imm_iclass_post_index 0 (zrField src) base ix (val c)
  | ⟨w, .LDRSB dst ⟨base, .imm ⟨c, ix⟩⟩⟩ =>
    ldStImmEnc .W8 .instr_ldrsb_imm_iclass_unsigned_offset .instr_ldrsb_imm_iclass_pre_index
      .instr_ldrsb_imm_iclass_post_index (sxOpc w) (zrField dst) base ix (val c)
  | ⟨w, .LDRSH dst ⟨base, .imm ⟨c, ix⟩⟩⟩ =>
    ldStImmEnc .W16 .instr_ldrsh_imm_iclass_unsigned_offset .instr_ldrsh_imm_iclass_pre_index
      .instr_ldrsh_imm_iclass_post_index (sxOpc w) (zrField dst) base ix (val c)
  | ⟨_, .LDRSW dst (.addr ⟨base, .imm ⟨c, ix⟩⟩)⟩ =>
    ldStImmEnc .W32 .instr_ldrsw_imm_iclass_unsigned_offset .instr_ldrsw_imm_iclass_pre_index
      .instr_ldrsw_imm_iclass_post_index 2 (zrField dst) base ix (val c)
  | ⟨w, .LDR dst (.lit (.addr ⟨l⟩))⟩ => litEnc .instr_ldr_lit_gen (litOpc w) (zrField dst) val l
  | ⟨_, .LDRSW dst (.lit (.addr ⟨l⟩))⟩ => litEnc .instr_ldrsw_lit 2 (zrField dst) val l
  -- LDRB, STRB, LDRH, STRH, LDRSB, LDRSH and LDRSW with a register offset, PRFM, LDP, STP and
  -- LDPSW, DMB, DSB, ISB and NOP:
  | i => encodeRegN i val

/-- The instruction classes the encoder emits. `roots.txt` must contain each (the slice is cut at its
entries); `Proofs/Decode.lean` checks this list against `encode` (`encode_classes`), and
`translate/prepare.py` checks it against `roots.txt`. -/
def encoderClasses : List String :=
  ["instr_add_addsub_imm", "instr_b_uncond", "instr_bl", "instr_b_cond", "instr_cbz", "instr_cbnz",
    "instr_tbz", "instr_tbnz", "instr_br", "instr_blr", "instr_ret", "instr_movz", "instr_movn",
    "instr_movk", "instr_csel", "instr_csinc", "instr_csinv", "instr_csneg",
    "instr_adr", "instr_adrp",
    "instr_adds_addsub_imm", "instr_sub_addsub_imm", "instr_subs_addsub_imm",
    "instr_and_log_imm", "instr_orr_log_imm", "instr_eor_log_imm", "instr_ands_log_imm",
    "instr_adc", "instr_adcs", "instr_sbc", "instr_sbcs", "instr_ccmp_reg", "instr_ccmp_imm",
    "instr_ccmn_reg", "instr_ccmn_imm", "instr_madd", "instr_msub", "instr_smulh", "instr_umulh",
    "instr_smaddl", "instr_smsubl", "instr_umaddl", "instr_umsubl", "instr_udiv", "instr_sdiv",
    "instr_and_log_shift", "instr_bic_log_shift", "instr_orr_log_shift", "instr_orn_log_shift",
    "instr_eor_log_shift", "instr_eon", "instr_ands_log_shift", "instr_bics", "instr_sbfm",
    "instr_bfm", "instr_ubfm", "instr_extr", "instr_add_addsub_ext", "instr_adds_addsub_ext",
    "instr_sub_addsub_ext", "instr_subs_addsub_ext", "instr_lslv", "instr_lsrv", "instr_asrv",
    "instr_rorv", "instr_clz_int", "instr_cls_int", "instr_rbit_int", "instr_rev16_int",
    "instr_rev32_int", "instr_rev", "instr_add_addsub_shift", "instr_adds_addsub_shift",
    "instr_sub_addsub_shift", "instr_subs_addsub_shift",
    "instr_ldr_imm_gen_iclass_unsigned_offset", "instr_str_imm_gen_iclass_unsigned_offset",
    "instr_ldr_imm_gen_iclass_pre_index", "instr_ldr_imm_gen_iclass_post_index",
    "instr_str_imm_gen_iclass_pre_index", "instr_str_imm_gen_iclass_post_index",
    "instr_ldur_gen", "instr_stur_gen", "instr_ldurb", "instr_sturb", "instr_ldurh", "instr_sturh",
    "instr_ldursb", "instr_ldursh", "instr_ldursw", "instr_ldr_reg_gen", "instr_str_reg_gen",
    "instr_ldrb_imm_iclass_unsigned_offset", "instr_ldrb_imm_iclass_pre_index",
    "instr_ldrb_imm_iclass_post_index", "instr_strb_imm_iclass_unsigned_offset",
    "instr_strb_imm_iclass_pre_index", "instr_strb_imm_iclass_post_index",
    "instr_ldrh_imm_iclass_unsigned_offset", "instr_ldrh_imm_iclass_pre_index",
    "instr_ldrh_imm_iclass_post_index", "instr_strh_imm_iclass_unsigned_offset",
    "instr_strh_imm_iclass_pre_index", "instr_strh_imm_iclass_post_index",
    "instr_ldrsb_imm_iclass_unsigned_offset", "instr_ldrsb_imm_iclass_pre_index",
    "instr_ldrsb_imm_iclass_post_index", "instr_ldrsh_imm_iclass_unsigned_offset",
    "instr_ldrsh_imm_iclass_pre_index", "instr_ldrsh_imm_iclass_post_index",
    "instr_ldrsw_imm_iclass_unsigned_offset", "instr_ldrsw_imm_iclass_pre_index",
    "instr_ldrsw_imm_iclass_post_index", "instr_ldr_lit_gen", "instr_ldrsw_lit",
    "instr_ldrb_reg", "instr_strb_reg", "instr_ldrh_reg", "instr_strh_reg", "instr_ldrsb_reg",
    "instr_ldrsh_reg", "instr_ldrsw_reg", "instr_prfm_imm", "instr_prfm_reg",
    "instr_ldp_gen_iclass_signed_offset", "instr_stp_gen_iclass_signed_offset",
    "instr_ldpsw_iclass_signed_offset", "instr_ldp_gen_iclass_pre_index",
    "instr_stp_gen_iclass_pre_index", "instr_ldpsw_iclass_pre_index",
    "instr_ldp_gen_iclass_post_index", "instr_stp_gen_iclass_post_index",
    "instr_ldpsw_iclass_post_index", "instr_dmb", "instr_isb", "instr_nop", "instr_hint",
    "instr_dsb_iclass_memory_barrier"]

end KrakenASL
