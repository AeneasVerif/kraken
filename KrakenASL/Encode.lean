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

/-- The instructions in the encoder's scope: the shapes it has an encoder for, whatever the values of
their constants. Read this to know what the headline covers; everything else holds vacuously
(`Statement.lean`). `Proofs/Headline.lean` proves that `encode` produces an encoding exactly when
`i.inScope` holds and every constant fits its field (`encode_ne_nil_iff`). -/
def _root_.Instr.inScope (i : Instr) : Bool :=
  match i with
  | ⟨_, .ADD_e _ _ (.imm _)⟩ => true
  | _ => false

/-- The constants of `i` fit their fields under `val`: an assembler accepts it. -/
def _root_.Instr.isEncodable (i : Instr) (val : ConstExpr → Int64) : Bool :=
  match i with
  | ⟨_, .ADD_e _ _ (.imm ⟨c, _⟩)⟩ => decide (0 ≤ (val c).toInt ∧ (val c).toInt < 4096)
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
  | _ => []

/-- The instruction classes the encoder emits. `roots.txt` must contain each (the slice is cut at its
entries); `Proofs/Decode.lean` checks this list against `encode` (`encode_classes`), and
`translate/prepare.py` checks it against `roots.txt`. -/
def encoderClasses : List String := ["instr_add_addsub_imm"]

end KrakenASL
