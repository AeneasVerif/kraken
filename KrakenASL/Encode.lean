module

public import KrakenASL.Step
public import Kraken.AArch64.Semantics

/-!
# The encoder

Hand-written and trusted (`KrakenASL/TRUST.md`). Arm's spec is defined on instruction words, Kraken
on syntax. `encode i val` lists the encodings of `i` the encoder knows: each a word and the
instruction class (`Cls`) of Arm's decode tables it belongs to. `val` gives the value of each
constant in `i` (in the theorems, Kraken's own evaluation `ConstExpr.interp!`).

An instruction outside the encoder's scope, or with a constant out of range for its field, has no
encoding, and the theorems hold for it vacuously (`Statement.lean`). The scope is the first match
of `encode`.

`decode_unique` (`Statement.lean`) checks the encoder against Arm's XML: no encoding of another
instruction matches a word the encoder produces.
-/

@[expose] public section

namespace KrakenASL

open Spec

/-- A register's number in an instruction word (`X0` is 0). -/
def _root_.XReg.num : XReg → Nat
  |  .X0 =>  0 |  .X1 =>  1 |  .X2 =>  2 |  .X3 =>  3 |  .X4 =>  4 |  .X5 =>  5 |  .X6 =>  6
  |  .X7 =>  7 |  .X8 =>  8 |  .X9 =>  9 | .X10 => 10 | .X11 => 11 | .X12 => 12 | .X13 => 13
  | .X14 => 14 | .X15 => 15 | .X16 => 16 | .X17 => 17 | .X18 => 18 | .X19 => 19 | .X20 => 20
  | .X21 => 21 | .X22 => 22 | .X23 => 23 | .X24 => 24 | .X25 => 25 | .X26 => 26 | .X27 => 27
  | .X28 => 28 | .X29 => 29 | .X30 => 30

/-- A register-or-`SP` operand's number in an instruction word: `SP` is 31. -/
def _root_.XRegOrSp.num : XRegOrSp → Nat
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

/-- The shift bit of an immediate. -/
def ImmShift.bit : ImmShift → BitVec 1
  | .S0 => 0
  | .S12 => 1

/-! ## Branches -/

/-- A register-or-`XZR` operand's register field: `XZR` is 31. -/
def zrField {w} : RegOrZr w → BitVec 5
  | .low (.reg r) _ => BitVec.ofNat 5 r.num
  | .low .XZR _ => 31

/-- A condition's number in an instruction word (`EQ` is 0, `NV` is 15). -/
def _root_.CondCode.num : CondCode → Nat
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

/-- The instructions in the encoder's scope: the shapes it has an encoder for, whatever the values of
their constants. Read this to know what the headline covers; everything else holds vacuously
(`Statement.lean`). `Proofs/Headline.lean` proves that `encode` produces an encoding exactly when
`i.inScope` holds and every constant fits its field (`encode_ne_nil_iff`). -/
def _root_.Instr.inScope (i : Instr) : Bool :=
  match i with
  | ⟨_, .ADD_e _ _ (.imm _)⟩ => true
  | ⟨_, .B _⟩ | ⟨_, .BL _⟩ | ⟨_, .B_cond _ _⟩ | ⟨_, .CBZ _ _⟩ | ⟨_, .CBNZ _ _⟩ => true
  | ⟨_, .TBZ _ _ _⟩ | ⟨_, .TBNZ _ _ _⟩ => true
  | ⟨_, .BR _⟩ | ⟨_, .BLR _⟩ | ⟨_, .RET _⟩ => true
  | ⟨_, .AND_i _ _ _⟩ | ⟨_, .ORR_i _ _ _⟩ | ⟨_, .EOR_i _ _ _⟩ | ⟨_, .ANDS_i _ _ _⟩ => true
  | _ => false

/-- The constants of `i` fit their fields under `val`: an assembler accepts it. -/
def _root_.Instr.isEncodable (i : Instr) (val : ConstExpr → Int64) : Bool :=
  match i with
  | ⟨_, .ADD_e _ _ (.imm ⟨c, _⟩)⟩ => decide (0 ≤ (val c).toInt ∧ (val c).toInt < 4096)
  | ⟨_, .B t⟩ | ⟨_, .BL t⟩ => offsetFits 26 (branchOffset val t)
  | ⟨_, .B_cond _ t⟩ | ⟨_, .CBZ _ t⟩ | ⟨_, .CBNZ _ t⟩ => offsetFits 19 (branchOffset val t)
  | ⟨w, .TBZ _ bit t⟩ | ⟨w, .TBNZ _ bit t⟩ => decide (bit < w.bits) && offsetFits 14 (branchOffset val t)
  | ⟨_, .BR _⟩ | ⟨_, .BLR _⟩ | ⟨_, .RET _⟩ => true
  | ⟨w, .AND_i _ _ c⟩ | ⟨w, .ORR_i _ _ c⟩ | ⟨w, .EOR_i _ _ c⟩ | ⟨w, .ANDS_i _ _ c⟩ =>
    (logImmFields w (val c)).isSome
  | _ => false

/-- The encodings of `i`, with each constant `c` valued `val c`. -/
def encode (i : Instr) (val : ConstExpr → Int64) : List Enc :=
  match i with
  | ⟨w, .ADD_e dst src1 (.imm ⟨c, sh⟩)⟩ =>
    let v := (val c).toInt
    if 0 ≤ v ∧ v < 4096 then
      [⟨.instr_add_addsub_imm,
        addImmWord (sfBit w) (ImmShift.bit sh) (BitVec.ofInt 12 v) (regField src1) (regField dst)⟩]
    else []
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
  | ⟨w, .AND_i dst src c⟩ => logImmEnc w .instr_and_log_imm 0 (regField dst) (zrField src) (val c)
  | ⟨w, .ORR_i dst src c⟩ => logImmEnc w .instr_orr_log_imm 1 (regField dst) (zrField src) (val c)
  | ⟨w, .EOR_i dst src c⟩ => logImmEnc w .instr_eor_log_imm 2 (regField dst) (zrField src) (val c)
  | ⟨w, .ANDS_i dst src c⟩ => logImmEnc w .instr_ands_log_imm 3 (zrField dst) (zrField src) (val c)
  | _ => []

/-- The instruction classes the encoder emits. `roots.txt` must contain each (the slice is cut at its
entries); `Proofs/Decode.lean` checks this list against `encode` (`encode_classes`), and
`translate/prepare.py` checks it against `roots.txt`. -/
def encoderClasses : List String :=
  ["instr_add_addsub_imm", "instr_b_uncond", "instr_bl", "instr_b_cond", "instr_cbz", "instr_cbnz",
    "instr_tbz", "instr_tbnz", "instr_br", "instr_blr", "instr_ret", "instr_and_log_imm",
    "instr_orr_log_imm", "instr_eor_log_imm", "instr_ands_log_imm"]

end KrakenASL
