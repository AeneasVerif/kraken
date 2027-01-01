module

import Kraken.Attribute
public import Kraken.Layout
meta import Lean.Elab.Deriving.ToExpr

set_option genSizeOf false
set_option genSizeOfSpec false

namespace Kraken.AArch64

public section

/--
Memory access width.
-/
inductive MemWidth | W8 | W16 | W32 | W64
  deriving Repr, Hashable

instance : ToString MemWidth where
  toString | .W8 => "w8" | .W16 => "w16" | .W32 => "w32" | .W64 => "w64"

namespace MemWidth
@[expose, kstep, simp, reducible] def bits : MemWidth → Nat
  | W8 => 8 | W16 => 16 | W32 => 32 | W64 => 64
@[expose, kstep, simp, reducible] def bytes : MemWidth → Nat
  | W8 => 1 | W16 => 2 | W32 => 4 | W64 => 8
@[kstep] abbrev bytesv (w : MemWidth) {n} : BitVec n := BitVec.ofNat n w.bytes
@[kstep] abbrev type (w : MemWidth) : Type := BitVec w.bits
instance {w : MemWidth} : Coe Bool w.type where coe := fun b : Bool => BitVec.ofNat _ b.toNat
end MemWidth

unif_hint (w : MemWidth) where
  w =?= MemWidth.W8 |- MemWidth.type w =?= BitVec 8

unif_hint (w : MemWidth) where
  w =?= MemWidth.W16 |- MemWidth.type w =?= BitVec 16

unif_hint (w : MemWidth) where
  w =?= MemWidth.W32 |- MemWidth.type w =?= BitVec 32

unif_hint (w : MemWidth) where
  w =?= MemWidth.W64 |- MemWidth.type w =?= BitVec 64

/--
Architectural operand and register width for AArch64 instructions.
- `W32`: 32-bit register (`W0`-`W30`, `WSP`, `WZR`) or 32-bit operation.
- `W64`: 64-bit register (`X0`-`X30`, `SP`, `XZR`) or 64-bit operation.
-/
inductive RegWidth | W32 | W64 deriving Repr, Hashable

instance : ToString RegWidth where
  toString | .W32 => "w32" | .W64 => "w64"

namespace RegWidth
instance : Coe RegWidth MemWidth where coe := fun w : RegWidth =>
  match w with
  | .W32 => .W32
  | .W64 => .W64
@[expose, kstep, simp, reducible] def bits (w : RegWidth) : Nat := (w : MemWidth).bits
@[expose, kstep, simp, reducible] def bytes (w : RegWidth) : Nat := (w : MemWidth).bytes
@[kstep] abbrev bytesv (w : RegWidth) {n} : BitVec n := (w : MemWidth).bytesv
@[kstep] abbrev type (w : RegWidth) : Type := (w : MemWidth).type
instance {w : RegWidth} : Coe Bool w.type where coe := fun b : Bool => BitVec.ofNat _ b.toNat
end RegWidth

unif_hint (w : RegWidth) where
  w =?= RegWidth.W32 |- RegWidth.type w =?= BitVec 32

unif_hint (w : RegWidth) where
  w =?= RegWidth.W64 |- RegWidth.type w =?= BitVec 64

/--
AArch64 General Purpose Registers (GPRs) `X0` through `X30`.
-/
inductive XReg
  |  X0 |  X1 |  X2 |  X3 |  X4 |  X5 |  X6 |  X7
  |  X8 |  X9 | X10 | X11 | X12 | X13 | X14 | X15
  | X16 | X17 | X18 | X19 | X20 | X21 | X22 | X23
  | X24 | X25 | X26 | X27 | X28 | X29 | X30
  deriving Repr, Hashable

/--
GPR or Stack Pointer (`SP`/`WSP`), used in contexts where index 31 means SP.
-/
inductive XRegOrSp
  | reg (_ : XReg)
  | SP
  deriving Repr, Hashable

/--
GPR or Zero Register (`XZR`/`WZR`), used in contexts where index 31 means ZR.
-/
inductive XRegOrXzr
  | reg (_ : XReg)
  | XZR
  deriving Repr, Hashable

inductive RegOrSp : RegWidth → Type
  | low (_ : XRegOrSp) (w : RegWidth) : RegOrSp w
  deriving Repr, Hashable

inductive RegOrZr : RegWidth → Type
  | low (_ : XRegOrXzr) (w : RegWidth) : RegOrZr w
  deriving Repr, Hashable

@[expose] section
deriving instance DecidableEq for
  MemWidth, RegWidth, XReg, XRegOrSp, XRegOrXzr, RegOrSp, RegOrZr
end

instance {w} : Coe XRegOrSp (RegOrSp w) where coe := fun r => .low r w
instance {w} : Coe XRegOrXzr (RegOrZr w) where coe := fun r => .low r w
instance {w} : Coe XReg (RegOrSp w) where coe := fun r => .low (.reg r) w
instance {w} : Coe XReg (RegOrZr w) where coe := fun r => .low (.reg r) w
attribute [coe] XRegOrSp.reg
attribute [coe] XRegOrXzr.reg
attribute [coe] RegOrSp.low
attribute [coe] RegOrZr.low

abbrev Label := String

inductive ConstExpr
  | label (_ : Label)
  | int64 (_ : Int64)
  | after_current_instruction
  | add (_ _ : ConstExpr) | sub (_ _ : ConstExpr)
  | pg_hi21 (_ : ConstExpr)
  | lo12 (_ : ConstExpr)
  -- Careful adding operations here! Need to match overflow behavior of all
  -- assemblers we want compatibility with. We assume oversized literals error;
  -- clang and gcc seem to always use 64-bit arithmetic (MCValue has an int64).
  deriving Repr, Hashable
instance : Coe Label ConstExpr where coe := .label
instance : Coe Int64 ConstExpr where coe := .int64
instance {n} [OfNat Int64 n] : OfNat ConstExpr n where ofNat := .int64 (OfNat.ofNat n)
attribute [coe] ConstExpr.label
attribute [coe] ConstExpr.int64

structure RegOrSpW where (w : RegWidth) (reg : RegOrSp w)
  deriving Repr, Hashable

structure RegOrZrW where (w : RegWidth) (reg : RegOrZr w)
  deriving Repr, Hashable

/--
Architectural extension types for arithmetic instructions.
- Supports unsigned/signed byte (`UXTB`, `SXTB`), halfword (`UXTH`, `SXTH`),
  word (`UXTW`, `SXTW`), and doubleword (`UXTX`, `SXTX`). `UXTW` and `UXTX` are
  also aliased as `LSL`, respectively, depending on operand width.
-/
inductive ExtendType | UXTB | SXTB | UXTH | SXTH | UXTW | SXTW | UXTX | SXTX
  deriving Repr, Hashable

/--
Architectural extension types for memory addressing index registers.
- Supports `UXTW`, `SXTW`, `UXTX`, `SXTX`, `LSL` alias.
- `UXTW`/`SXTW` require a 32-bit index register `Wn`.
- `SXTX`/`UXTX` require a 64-bit index register `Xn`.
-/
inductive MemExtendType | UXTW | SXTW | UXTX | SXTX
  deriving Repr, Hashable

/--
Shift amount applied after extension in arithmetic instructions.
-/
inductive ExtendAmount | E0 | E1 | E2 | E3 | E4
  deriving Repr, Hashable

/--
Shift amount applied to index registers in memory addressing.
- Restricted to either unshifted (`E0`, shift `#0` / omitted)
  or scaled by log2 of the access size in bytes:
  - `E1` (`#1`) for 16-bit memory access.
  - `E2` (`#2`) for 32-bit (`.W32`, 4-byte) operations.
  - `E3` (`#3`) for 64-bit (`.W64`, 8-byte) operations.
-/
inductive MemExtendAmount | E0 | E1 | E2 | E3
  deriving Repr, Hashable

/--
Shift types for shifted-register operands.
- `LSL`, `LSR`, `ASR` are allowed in both logical and arithmetic instructions.
- `ROR` (rotate right) is only valid in logical instructions.
-/
inductive ShiftType | LSL | LSR | ASR | ROR
  deriving Repr, Hashable

/--
Optional shift for immediate operands in arithmetic instructions.
- Immediate values can only be unshifted (`S0`, `LSL #0` / omitted)
  or shifted left by 12 bits (`S12`, `LSL #12`).
-/
inductive ImmShift | S0 | S12
  deriving Repr, Hashable

/--
Allowed shift amounts for move wide immediate instructions.
- For 32-bit registers (`.W32`): Can shift by `#0` (`LSL0`) or `#16` (`LSL16`).
- For 64-bit registers (`.W64`): Can shift by `#0` (`LSL0`), `#16` (`LSL16`),
  `#32` (`LSL32`), or `#48` (`LSL48`).
-/
inductive MovShift : RegWidth → Type
  | LSL0 {w}  : MovShift w
  | LSL16 {w} : MovShift w
  | LSL32     : MovShift .W64
  | LSL48     : MovShift .W64
  deriving Repr, Hashable

@[expose, kstep, simp, reducible] def MovShift.toNat {w} : MovShift w → Nat
  | .LSL0  => 0
  | .LSL16 => 16
  | .LSL32 => 32
  | .LSL48 => 48

/--
Addressing indexing mode for immediate memory offsets.
- `Pre`: Pre-indexed writeback (`[Xn, #imm]!`). Base updated before access.
- `Post`: Post-indexed writeback (`[Xn], #imm`). Base updated after access.
- `none` (Option.none): Offset addressing (`[Xn, #imm]`) without base writeback.
-/
inductive Index | Pre | Post
  deriving Repr, Hashable

/-- Combined extension type and shift amount for arithmetic instructions. -/
structure Extend where
  type : ExtendType
  amount : ExtendAmount
  deriving Repr, Hashable

/-- Combined extension type and shift amount for memory index registers. -/
structure MemExtend where
  type : MemExtendType
  amount : MemExtendAmount
  deriving Repr, Hashable

/-- Register operand with extension and shift for arithmetic instructions (`Xm, <extend> #<amount>`). -/
structure ExtRegExpr where
  reg : RegOrZrW
  ext : Extend
  deriving Repr, Hashable

/-- Register operand with extension and shift for memory addressing (`[Xn, Xm, <extend> #<amount>]`). -/
structure MemExtRegExpr where
  reg : RegOrZrW
  ext : MemExtend
  deriving Repr, Hashable

/--
12-bit unsigned immediate operand with optional `LSL #0` or `LSL #12` shift for arithmetic instructions.
- The unsigned immediate `imm` must be in range $[0, 4095]$.
-/
structure ImmExpr where
  imm : ConstExpr -- 12-bit unsigned immediate value, must be in [0, 4095] when evaluated.
  shift : ImmShift
  deriving Repr, Hashable

/--
Shifted register operand for logical and arithmetic instructions (`Xm, <shift> #<amount>`).
- Shift amount `amount` must be in $[0, 31]$ for 32-bit (`.W32`) operations
  and $[0, 63]$ for 64-bit (`.W64`) operations.
-/
structure ShiftRegExpr (w : RegWidth) where
  reg : RegOrZr w
  amount : Int64 -- Must be in the range $[0, 31]$ for 32-bit instructions and [0, 63] for 64-bit instructions.
  shift : ShiftType
  deriving Repr, Hashable

/--
Memory access byte offset. Valid architectural ranges depend on the addressing mode and access size:
- **Unsigned scaled offset (`index = none`)**: A multiple of 4 in [0, 16380]
  for 32-bit operations and a multiple of 8 in [0, 32760] for 64-bit operations.
- **Signed unscaled / pre / post-indexed offset**: A 9-bit signed integer in
  $[-256, 255]$ (`index = some .Pre | some .Post` or unscaled `LDUR/STUR`).
- **Load/Store Pair (`LDP/STP`)**: A 7-bit signed integer scaled by instruction
  size, giving $[-256, 252]$ (multiples of 4) for 32-bit and $[-512, 504]$
  (multiples of 8) for 64-bit.
-/
structure ImmAddrExpr where
  imm : ConstExpr
  index : Option Index
  deriving Repr, Hashable

-- Address given by label (PC relative).
structure LitAddrExpr where
  label : Label
  deriving Repr, Hashable

-- Value held in literal pool (PC relative).
structure LitPoolExpr where
  expr : ConstExpr
  deriving Repr, Hashable

inductive CondCode | EQ | NE | CS | CC | MI | PL | VS | VC | HI | LS | GE | LT | GT | LE | AL | NV
  deriving Repr, Hashable
@[expose] section
deriving instance DecidableEq for CondCode
end
abbrev CondCode.HS := CondCode.CS
abbrev CondCode.LO := CondCode.CC

@[expose] def CondCode.invert : CondCode → CondCode
  | .EQ => .NE | .NE => .EQ
  | .CS => .CC | .CC => .CS
  | .MI => .PL | .PL => .MI
  | .VS => .VC | .VC => .VS
  | .HI => .LS | .LS => .HI
  | .GE => .LT | .LT => .GE
  | .GT => .LE | .LE => .GT
  | .AL => .NV | .NV => .AL

inductive AddrOff | imm (_ : ImmAddrExpr) | reg (_ : MemExtRegExpr)
  deriving Repr, Hashable
instance : Coe ImmAddrExpr AddrOff where coe := .imm
instance : Coe MemExtRegExpr AddrOff where coe := .reg
instance : Coe ConstExpr ImmAddrExpr where coe := fun e => { imm := e, index := none }
instance : Coe ConstExpr AddrOff where coe := fun e => .imm { imm := e, index := none }
instance : Coe Int64 ImmAddrExpr where coe := fun i => { imm := .int64 i, index := none }
instance : Coe Int64 AddrOff where coe := fun i => .imm { imm := .int64 i, index := none }
instance {n} [OfNat Int64 n] : OfNat ImmAddrExpr n where
  ofNat := { imm := .int64 (OfNat.ofNat n), index := none }
instance {n} [OfNat Int64 n] : OfNat AddrOff n where
  ofNat := .imm { imm := .int64 (OfNat.ofNat n), index := none }
attribute [coe] AddrOff.imm
attribute [coe] AddrOff.reg

inductive Literal | addr (_ : LitAddrExpr) | pool (_ : LitPoolExpr)
  deriving Repr, Hashable
instance : Coe LitAddrExpr Literal where coe := .addr
instance : Coe LitPoolExpr Literal where coe := .pool
attribute [coe] Literal.addr
attribute [coe] Literal.pool

structure AddrExpr where
  base : RegOrSp .W64 -- Memory base register is always Xn|SP.
  off : AddrOff
  deriving Repr, Hashable

structure UnscaledAddrExpr where
  base : RegOrSp .W64 -- Memory base register is always Xn|SP.
  imm : ConstExpr -- Literal `imm` must be a 9-bit signed unscaled integer in [-256, 255].
  deriving Repr, Hashable

inductive AddrOrLit | addr (_ : AddrExpr) | lit (_ : Literal)
  deriving Repr, Hashable
instance : Coe AddrExpr AddrOrLit where coe := .addr
instance : Coe Literal AddrOrLit where coe := .lit
attribute [coe] AddrOrLit.addr
attribute [coe] AddrOrLit.lit

inductive ExtOrImmReg | ext (_ : ExtRegExpr) | imm (_ : ImmExpr)
  deriving Repr, Hashable
instance : Coe ExtRegExpr ExtOrImmReg where coe := .ext
instance : Coe ImmExpr ExtOrImmReg where coe := .imm
instance : Coe ConstExpr ImmExpr where coe := fun e => { imm := e, shift := .S0 }
instance : Coe ConstExpr ExtOrImmReg where coe := fun e => .imm { imm := e, shift := .S0 }
instance : Coe Int64 ImmExpr where coe := fun i => { imm := .int64 i, shift := .S0 }
instance : Coe Int64 ExtOrImmReg where coe := fun i => .imm { imm := .int64 i, shift := .S0 }
instance {n} [OfNat Int64 n] : OfNat ImmExpr n where
  ofNat := { imm := .int64 (OfNat.ofNat n), shift := .S0 }
instance {n} [OfNat Int64 n] : OfNat ExtOrImmReg n where
  ofNat := .imm { imm := .int64 (OfNat.ofNat n), shift := .S0 }
attribute [coe] ExtOrImmReg.ext
attribute [coe] ExtOrImmReg.imm

instance {w} : Coe (RegOrZr w) (ShiftRegExpr w) where coe := fun r => { reg := r, amount := 0, shift := .LSL }

inductive PrefetchOp
  | pldl1keep | pldl1strm | pldl2keep | pldl2strm | pldl3keep | pldl3strm
  | plil1keep | plil1strm | plil2keep | plil2strm | plil3keep | plil3strm
  | pstl1keep | pstl1strm | pstl2keep | pstl2strm | pstl3keep | pstl3strm
  deriving Repr, Hashable

instance : ToString PrefetchOp where
  toString
    | .pldl1keep => "pldl1keep" | .pldl1strm => "pldl1strm"
    | .pldl2keep => "pldl2keep" | .pldl2strm => "pldl2strm"
    | .pldl3keep => "pldl3keep" | .pldl3strm => "pldl3strm"
    | .plil1keep => "plil1keep" | .plil1strm => "plil1strm"
    | .plil2keep => "plil2keep" | .plil2strm => "plil2strm"
    | .plil3keep => "plil3keep" | .plil3strm => "plil3strm"
    | .pstl1keep => "pstl1keep" | .pstl1strm => "pstl1strm"
    | .pstl2keep => "pstl2keep" | .pstl2strm => "pstl2strm"
    | .pstl3keep => "pstl3keep" | .pstl3strm => "pstl3strm"

/-- The option of `DMB` and `DSB`: a shareability domain (full system, inner, non- or outer
shareable) and the accesses ordered (all, stores, loads). -/
inductive BarrierOp
  | sy | st | ld | ish | ishst | ishld | nsh | nshst | nshld | osh | oshst | oshld
  deriving Repr, Hashable

instance : ToString BarrierOp where
  toString
    | .sy => "sy"
    | .st => "st"
    | .ld => "ld"
    | .ish => "ish"
    | .ishst => "ishst"
    | .ishld => "ishld"
    | .nsh => "nsh"
    | .nshst => "nshst"
    | .nshld => "nshld"
    | .osh => "osh"
    | .oshst => "oshst"
    | .oshld => "oshld"

@[expose] section
deriving instance DecidableEq for
  ConstExpr, RegOrSpW, RegOrZrW, ExtendType, MemExtendType, ExtendAmount,
  MemExtendAmount, ShiftType, ImmShift, MovShift, Index, Extend, MemExtend,
  ExtRegExpr, MemExtRegExpr, ImmExpr, ShiftRegExpr, ImmAddrExpr, LitAddrExpr,
  LitPoolExpr, AddrOff, Literal, AddrExpr, UnscaledAddrExpr, AddrOrLit,
  ExtOrImmReg, PrefetchOp, BarrierOp
deriving instance BEq for
  MemWidth, RegWidth, XReg, XRegOrSp, XRegOrXzr, RegOrSp, RegOrZr, ConstExpr,
  ExtendType, MemExtendType, ExtendAmount, MemExtendAmount, ShiftType, ImmShift,
  MovShift, Index, Extend, MemExtend, ExtRegExpr, MemExtRegExpr, ImmExpr,
  ShiftRegExpr, ImmAddrExpr, LitAddrExpr, LitPoolExpr, CondCode, AddrOff,
  Literal, AddrExpr, UnscaledAddrExpr, AddrOrLit, ExtOrImmReg, PrefetchOp,
  BarrierOp
end

set_option genInjectivity false

inductive Operation : RegWidth → Type
  -- Loads and Stores.
  | LDR {w} (dst : RegOrZr w) (src : AddrOrLit) : Operation w
  | STR {w} (src : RegOrZr w) (dst : AddrExpr) : Operation w
  | LDUR {w} (dst : RegOrZr w) (src : UnscaledAddrExpr) : Operation w
  | STUR {w} (src : RegOrZr w) (dst : UnscaledAddrExpr) : Operation w
  | LDP {w} (dst1 : RegOrZr w) (dst2 : RegOrZr w) (src : AddrExpr) : Operation w
  | STP {w} (src1 : RegOrZr w) (src2 : RegOrZr w) (dst : AddrExpr) : Operation w
  | LDRB (dst : RegOrZr .W32) (src : AddrExpr) : Operation .W32
  | LDURB (dst : RegOrZr .W32) (src : UnscaledAddrExpr) : Operation .W32
  | STRB (src : RegOrZr .W32) (dst : AddrExpr) : Operation .W32
  | STURB (src : RegOrZr .W32) (dst : UnscaledAddrExpr) : Operation .W32
  | LDRSB {w} (dst : RegOrZr w) (src : AddrExpr) : Operation w
  | LDURSB {w} (dst : RegOrZr w) (src : UnscaledAddrExpr) : Operation w
  | LDRH (dst : RegOrZr .W32) (src : AddrExpr) : Operation .W32
  | LDURH (dst : RegOrZr .W32) (src : UnscaledAddrExpr) : Operation .W32
  | STRH (src : RegOrZr .W32) (dst : AddrExpr) : Operation .W32
  | STURH (src : RegOrZr .W32) (dst : UnscaledAddrExpr) : Operation .W32
  | LDRSH {w} (dst : RegOrZr w) (src : AddrExpr) : Operation w
  | LDURSH {w} (dst : RegOrZr w) (src : UnscaledAddrExpr) : Operation w
  | LDRSW (dst : RegOrZr .W64) (src : AddrOrLit) : Operation .W64
  | LDURSW (dst : RegOrZr .W64) (src : UnscaledAddrExpr) : Operation .W64
  | LDPSW (dst1 : RegOrZr .W64) (dst2 : RegOrZr .W64) (src : AddrExpr) : Operation .W64
  --
  -- Arithmetic (instructions have an extended (_e) and shifted reg (_s) form).
  | ADD_e {w} (dst : RegOrSp w) (src1 : RegOrSp w) (src2 : ExtOrImmReg) : Operation w
  | ADD_s {w} (dst : RegOrZr w) (src1 : RegOrZr w) (src2 : ShiftRegExpr w) : Operation w
  | ADDS_e {w} (dst : RegOrZr w) (src1 : RegOrSp w) (src2 : ExtOrImmReg) : Operation w
  | ADDS_s {w} (dst : RegOrZr w) (src1 : RegOrZr w) (src2 : ShiftRegExpr w) : Operation w
  | SUB_e {w} (dst : RegOrSp w) (src1 : RegOrSp w) (src2 : ExtOrImmReg) : Operation w
  | SUB_s {w} (dst : RegOrZr w) (src1 : RegOrZr w) (src2 : ShiftRegExpr w) : Operation w
  | SUBS_e {w} (dst : RegOrZr w) (src1 : RegOrSp w) (src2 : ExtOrImmReg) : Operation w
  | SUBS_s {w} (dst : RegOrZr w) (src1 : RegOrZr w) (src2 : ShiftRegExpr w) : Operation w
  --
  -- Carry Arithmetic.
  | ADC {w} (dst : RegOrZr w) (src1 : RegOrZr w) (src2 : RegOrZr w) : Operation w
  | ADCS {w} (dst : RegOrZr w) (src1 : RegOrZr w) (src2 : RegOrZr w) : Operation w
  | SBC {w} (dst : RegOrZr w) (src1 : RegOrZr w) (src2 : RegOrZr w) : Operation w
  | SBCS {w} (dst : RegOrZr w) (src1 : RegOrZr w) (src2 : RegOrZr w) : Operation w
  --
  -- Division.
  | SDIV {w} (dst : RegOrZr w) (src1 : RegOrZr w) (src2 : RegOrZr w) : Operation w
  | UDIV {w} (dst : RegOrZr w) (src1 : RegOrZr w) (src2 : RegOrZr w) : Operation w
  --
  -- Multiply.
  | MADD {w} (dst : RegOrZr w) (src1 : RegOrZr w) (src2 : RegOrZr w) (src3 : RegOrZr w) : Operation w
  | MSUB {w} (dst : RegOrZr w) (src1 : RegOrZr w) (src2 : RegOrZr w) (src3 : RegOrZr w) : Operation w
  | SMULH (dst : RegOrZr .W64) (src1 : RegOrZr .W64) (src2 : RegOrZr .W64) : Operation .W64
  | UMULH (dst : RegOrZr .W64) (src1 : RegOrZr .W64) (src2 : RegOrZr .W64) : Operation .W64
  | SMADDL (dst : RegOrZr .W64) (src1 : RegOrZr .W32) (src2 : RegOrZr .W32) (src3 : RegOrZr .W64) : Operation .W64
  | UMADDL (dst : RegOrZr .W64) (src1 : RegOrZr .W32) (src2 : RegOrZr .W32) (src3 : RegOrZr .W64) : Operation .W64
  | SMSUBL (dst : RegOrZr .W64) (src1 : RegOrZr .W32) (src2 : RegOrZr .W32) (src3 : RegOrZr .W64) : Operation .W64
  | UMSUBL (dst : RegOrZr .W64) (src1 : RegOrZr .W32) (src2 : RegOrZr .W32) (src3 : RegOrZr .W64) : Operation .W64
  --
  -- Logic (instructions have an immediate (_i) and shifted reg (_s) form).
  | AND_i  {w} (dst : RegOrSp w) (src1 : RegOrZr w) (imm : ConstExpr) : Operation w
  | AND_s  {w} (dst : RegOrZr w) (src1 : RegOrZr w) (src2 : ShiftRegExpr w) : Operation w
  | ANDS_i {w} (dst : RegOrZr w) (src1 : RegOrZr w) (imm : ConstExpr) : Operation w
  | ANDS_s {w} (dst : RegOrZr w) (src1 : RegOrZr w) (src2 : ShiftRegExpr w) : Operation w
  | ORR_i  {w} (dst : RegOrSp w) (src1 : RegOrZr w) (imm : ConstExpr) : Operation w
  | ORR_s  {w} (dst : RegOrZr w) (src1 : RegOrZr w) (src2 : ShiftRegExpr w) : Operation w
  | ORN_s  {w} (dst : RegOrZr w) (src1 : RegOrZr w) (src2 : ShiftRegExpr w) : Operation w
  | EOR_i  {w} (dst : RegOrSp w) (src1 : RegOrZr w) (imm : ConstExpr) : Operation w
  | EOR_s  {w} (dst : RegOrZr w) (src1 : RegOrZr w) (src2 : ShiftRegExpr w) : Operation w
  | EON_s  {w} (dst : RegOrZr w) (src1 : RegOrZr w) (src2 : ShiftRegExpr w) : Operation w
  | BIC_s  {w} (dst : RegOrZr w) (src1 : RegOrZr w) (src2 : ShiftRegExpr w) : Operation w
  | BICS_s {w} (dst : RegOrZr w) (src1 : RegOrZr w) (src2 : ShiftRegExpr w) : Operation w
  --
  -- Bitfield & Bit Manipulation.
  | BFM  {w} (dst : RegOrZr w) (src : RegOrZr w) (immr : Nat) (imms : Nat) : Operation w
  | SBFM {w} (dst : RegOrZr w) (src : RegOrZr w) (immr : Nat) (imms : Nat) : Operation w
  | UBFM {w} (dst : RegOrZr w) (src : RegOrZr w) (immr : Nat) (imms : Nat) : Operation w
  | CLZ  {w} (dst : RegOrZr w) (src : RegOrZr w) : Operation w
  | CLS  {w} (dst : RegOrZr w) (src : RegOrZr w) : Operation w
  | RBIT {w} (dst : RegOrZr w) (src : RegOrZr w) : Operation w
  | REV  {w} (dst : RegOrZr w) (src : RegOrZr w) : Operation w
  | REV16 {w} (dst : RegOrZr w) (src : RegOrZr w) : Operation w
  | REV32 (dst : RegOrZr .W64) (src : RegOrZr .W64) : Operation .W64
  | EXTR {w} (dst : RegOrZr w) (src1 : RegOrZr w) (src2 : RegOrZr w) (lsb : Nat) : Operation w
  --
  -- Move Wide Immediates.
  | MOVZ {w} (dst : RegOrZr w) (imm : ConstExpr) (shift : MovShift w) : Operation w
  | MOVK {w} (dst : RegOrZr w) (imm : ConstExpr) (shift : MovShift w) : Operation w
  | MOVN {w} (dst : RegOrZr w) (imm : ConstExpr) (shift : MovShift w) : Operation w
  --
  -- Variable Shifts / Rotates.
  | LSLV {w} (dst : RegOrZr w) (src1 : RegOrZr w) (src2 : RegOrZr w) : Operation w
  | LSRV {w} (dst : RegOrZr w) (src1 : RegOrZr w) (src2 : RegOrZr w) : Operation w
  | ASRV {w} (dst : RegOrZr w) (src1 : RegOrZr w) (src2 : RegOrZr w) : Operation w
  | RORV {w} (dst : RegOrZr w) (src1 : RegOrZr w) (src2 : RegOrZr w) : Operation w
  --
  -- Conditional Select.
  | CSEL {w} (dst : RegOrZr w) (src1 src2 : RegOrZr w) (cond : CondCode) : Operation w
  | CSINC {w} (dst : RegOrZr w) (src1 src2 : RegOrZr w) (cond : CondCode) : Operation w
  | CSINV {w} (dst : RegOrZr w) (src1 src2 : RegOrZr w) (cond : CondCode) : Operation w
  | CSNEG {w} (dst : RegOrZr w) (src1 src2 : RegOrZr w) (cond : CondCode) : Operation w
  --
  -- Conditional Compare (instructions have a reg (_r) and immediate (_i) form).
  | CCMP_reg {w} (src1 : RegOrZr w) (src2 : RegOrZr w) (nzcv : Nat) (cond : CondCode) : Operation w
  | CCMP_imm {w} (src1 : RegOrZr w) (imm : Nat) (nzcv : Nat) (cond : CondCode) : Operation w
  | CCMN_reg {w} (src1 : RegOrZr w) (src2 : RegOrZr w) (nzcv : Nat) (cond : CondCode) : Operation w
  | CCMN_imm {w} (src1 : RegOrZr w) (imm : Nat) (nzcv : Nat) (cond : CondCode) : Operation w
  --
  -- Addressing.
  | ADR (dst : RegOrZr .W64) (target : ConstExpr) : Operation .W64
  | ADRP (dst : RegOrZr .W64) (target : ConstExpr) : Operation .W64
  --
  -- Control flow.
  | B (target : ConstExpr) : Operation .W64
  | B_cond (cond : CondCode) (target : ConstExpr) : Operation .W64
  | BL (target : ConstExpr) : Operation .W64
  | BLR (target : RegOrZr .W64) : Operation .W64
  | BR (target : RegOrZr .W64) : Operation .W64
  | RET (target : RegOrZr .W64) : Operation .W64
  | CBZ {w} (reg : RegOrZr w) (target : ConstExpr) : Operation w
  | CBNZ {w} (reg : RegOrZr w) (target : ConstExpr) : Operation w
  | TBZ {w} (reg : RegOrZr w) (bit : Nat) (target : ConstExpr) : Operation w
  | TBNZ {w} (reg : RegOrZr w) (bit : Nat) (target : ConstExpr) : Operation w
  --
  -- Misc.
  | NOP {w} : Operation w
  | PRFM (prfop : PrefetchOp) (addr : AddrExpr) : Operation .W64
  -- Barriers: no-ops on a single thread
  | DMB (op : BarrierOp) : Operation .W64
  | DSB (op : BarrierOp) : Operation .W64
  | ISB : Operation .W64
  deriving Repr, Hashable

inductive OpField (w : RegWidth) where
  | regZr (_ : RegOrZr w) | regSp (_ : RegOrSp w)
  | regZr32 (_ : RegOrZr .W32) | regZr64 (_ : RegOrZr .W64)
  | addr (_ : AddrExpr) | unscaled (_ : UnscaledAddrExpr) | addrLit (_ : AddrOrLit)
  | extImm (_ : ExtOrImmReg) | shiftReg (_ : ShiftRegExpr w) | const (_ : ConstExpr)
  | nat (_ : Nat) | movShift (_ : MovShift w) | cc (_ : CondCode) | prf (_ : PrefetchOp)
  | barrier (_ : BarrierOp)

@[expose] section
deriving instance DecidableEq for OpField
end

@[expose] def Operation.encode {w : RegWidth} : Operation w → Nat × List (OpField w)
  | .LDR a b => (0, [.regZr a, .addrLit b])
  | .STR a b => (1, [.regZr a, .addr b])
  | .LDUR a b => (2, [.regZr a, .unscaled b])
  | .STUR a b => (3, [.regZr a, .unscaled b])
  | .LDP a b c => (4, [.regZr a, .regZr b, .addr c])
  | .STP a b c => (5, [.regZr a, .regZr b, .addr c])
  | .LDRB a b => (6, [.regZr32 a, .addr b])
  | .LDURB a b => (7, [.regZr32 a, .unscaled b])
  | .STRB a b => (8, [.regZr32 a, .addr b])
  | .STURB a b => (9, [.regZr32 a, .unscaled b])
  | .LDRSB a b => (10, [.regZr a, .addr b])
  | .LDURSB a b => (11, [.regZr a, .unscaled b])
  | .LDRH a b => (12, [.regZr32 a, .addr b])
  | .LDURH a b => (13, [.regZr32 a, .unscaled b])
  | .STRH a b => (14, [.regZr32 a, .addr b])
  | .STURH a b => (15, [.regZr32 a, .unscaled b])
  | .LDRSH a b => (16, [.regZr a, .addr b])
  | .LDURSH a b => (17, [.regZr a, .unscaled b])
  | .LDRSW a b => (18, [.regZr64 a, .addrLit b])
  | .LDURSW a b => (19, [.regZr64 a, .unscaled b])
  | .LDPSW a b c => (20, [.regZr64 a, .regZr64 b, .addr c])
  | .ADD_e a b c => (21, [.regSp a, .regSp b, .extImm c])
  | .ADD_s a b c => (22, [.regZr a, .regZr b, .shiftReg c])
  | .ADDS_e a b c => (23, [.regZr a, .regSp b, .extImm c])
  | .ADDS_s a b c => (24, [.regZr a, .regZr b, .shiftReg c])
  | .SUB_e a b c => (25, [.regSp a, .regSp b, .extImm c])
  | .SUB_s a b c => (26, [.regZr a, .regZr b, .shiftReg c])
  | .SUBS_e a b c => (27, [.regZr a, .regSp b, .extImm c])
  | .SUBS_s a b c => (28, [.regZr a, .regZr b, .shiftReg c])
  | .ADC a b c => (29, [.regZr a, .regZr b, .regZr c])
  | .ADCS a b c => (30, [.regZr a, .regZr b, .regZr c])
  | .SBC a b c => (31, [.regZr a, .regZr b, .regZr c])
  | .SBCS a b c => (32, [.regZr a, .regZr b, .regZr c])
  | .SDIV a b c => (33, [.regZr a, .regZr b, .regZr c])
  | .UDIV a b c => (34, [.regZr a, .regZr b, .regZr c])
  | .MADD a b c d => (35, [.regZr a, .regZr b, .regZr c, .regZr d])
  | .MSUB a b c d => (36, [.regZr a, .regZr b, .regZr c, .regZr d])
  | .SMULH a b c => (37, [.regZr64 a, .regZr64 b, .regZr64 c])
  | .UMULH a b c => (38, [.regZr64 a, .regZr64 b, .regZr64 c])
  | .SMADDL a b c d => (39, [.regZr64 a, .regZr32 b, .regZr32 c, .regZr64 d])
  | .UMADDL a b c d => (40, [.regZr64 a, .regZr32 b, .regZr32 c, .regZr64 d])
  | .SMSUBL a b c d => (41, [.regZr64 a, .regZr32 b, .regZr32 c, .regZr64 d])
  | .UMSUBL a b c d => (42, [.regZr64 a, .regZr32 b, .regZr32 c, .regZr64 d])
  | .AND_i a b c => (43, [.regSp a, .regZr b, .const c])
  | .AND_s a b c => (44, [.regZr a, .regZr b, .shiftReg c])
  | .ANDS_i a b c => (45, [.regZr a, .regZr b, .const c])
  | .ANDS_s a b c => (46, [.regZr a, .regZr b, .shiftReg c])
  | .ORR_i a b c => (47, [.regSp a, .regZr b, .const c])
  | .ORR_s a b c => (48, [.regZr a, .regZr b, .shiftReg c])
  | .ORN_s a b c => (49, [.regZr a, .regZr b, .shiftReg c])
  | .EOR_i a b c => (50, [.regSp a, .regZr b, .const c])
  | .EOR_s a b c => (51, [.regZr a, .regZr b, .shiftReg c])
  | .EON_s a b c => (52, [.regZr a, .regZr b, .shiftReg c])
  | .BIC_s a b c => (53, [.regZr a, .regZr b, .shiftReg c])
  | .BICS_s a b c => (54, [.regZr a, .regZr b, .shiftReg c])
  | .BFM a b c d => (55, [.regZr a, .regZr b, .nat c, .nat d])
  | .SBFM a b c d => (56, [.regZr a, .regZr b, .nat c, .nat d])
  | .UBFM a b c d => (57, [.regZr a, .regZr b, .nat c, .nat d])
  | .CLZ a b => (58, [.regZr a, .regZr b])
  | .CLS a b => (59, [.regZr a, .regZr b])
  | .RBIT a b => (60, [.regZr a, .regZr b])
  | .REV a b => (61, [.regZr a, .regZr b])
  | .REV16 a b => (62, [.regZr a, .regZr b])
  | .REV32 a b => (63, [.regZr64 a, .regZr64 b])
  | .EXTR a b c d => (64, [.regZr a, .regZr b, .regZr c, .nat d])
  | .MOVZ a b c => (65, [.regZr a, .const b, .movShift c])
  | .MOVK a b c => (66, [.regZr a, .const b, .movShift c])
  | .MOVN a b c => (67, [.regZr a, .const b, .movShift c])
  | .LSLV a b c => (68, [.regZr a, .regZr b, .regZr c])
  | .LSRV a b c => (69, [.regZr a, .regZr b, .regZr c])
  | .ASRV a b c => (70, [.regZr a, .regZr b, .regZr c])
  | .RORV a b c => (71, [.regZr a, .regZr b, .regZr c])
  | .CSEL a b c d => (72, [.regZr a, .regZr b, .regZr c, .cc d])
  | .CSINC a b c d => (73, [.regZr a, .regZr b, .regZr c, .cc d])
  | .CSINV a b c d => (74, [.regZr a, .regZr b, .regZr c, .cc d])
  | .CSNEG a b c d => (75, [.regZr a, .regZr b, .regZr c, .cc d])
  | .CCMP_reg a b c d => (76, [.regZr a, .regZr b, .nat c, .cc d])
  | .CCMP_imm a b c d => (77, [.regZr a, .nat b, .nat c, .cc d])
  | .CCMN_reg a b c d => (78, [.regZr a, .regZr b, .nat c, .cc d])
  | .CCMN_imm a b c d => (79, [.regZr a, .nat b, .nat c, .cc d])
  | .ADR a b => (80, [.regZr64 a, .const b])
  | .ADRP a b => (81, [.regZr64 a, .const b])
  | .B a => (82, [.const a])
  | .B_cond a b => (83, [.cc a, .const b])
  | .BL a => (84, [.const a])
  | .BLR a => (85, [.regZr64 a])
  | .BR a => (86, [.regZr64 a])
  | .RET a => (87, [.regZr64 a])
  | .CBZ a b => (88, [.regZr a, .const b])
  | .CBNZ a b => (89, [.regZr a, .const b])
  | .TBZ a b c => (90, [.regZr a, .nat b, .const c])
  | .TBNZ a b c => (91, [.regZr a, .nat b, .const c])
  | .NOP => (92, [])
  | .PRFM a b => (93, [.prf a, .addr b])
  | .DMB a => (94, [.barrier a])
  | .DSB a => (95, [.barrier a])
  | .ISB => (96, [])

private noncomputable def Operation.onW32 (w : RegWidth)
    (f : List (OpField .W32) → Option (Operation .W32)) :
    List (OpField w) → Option (Operation w) :=
  match w with | .W32 => f | .W64 => fun _ => none

private noncomputable def Operation.onW64 (w : RegWidth)
    (f : List (OpField .W64) → Option (Operation .W64)) :
    List (OpField w) → Option (Operation w) :=
  match w with | .W64 => f | .W32 => fun _ => none

private noncomputable def Operation.decoders (w : RegWidth) :
    List (List (OpField w) → Option (Operation w)) := [
  fun | [.regZr a, .addrLit b] => some (.LDR a b) | _ => none,
  fun | [.regZr a, .addr b] => some (.STR a b) | _ => none,
  fun | [.regZr a, .unscaled b] => some (.LDUR a b) | _ => none,
  fun | [.regZr a, .unscaled b] => some (.STUR a b) | _ => none,
  fun | [.regZr a, .regZr b, .addr c] => some (.LDP a b c) | _ => none,
  fun | [.regZr a, .regZr b, .addr c] => some (.STP a b c) | _ => none,
  Operation.onW32 w (fun | [.regZr32 a, .addr b] => some (.LDRB a b) | _ => none),
  Operation.onW32 w (fun | [.regZr32 a, .unscaled b] => some (.LDURB a b) | _ => none),
  Operation.onW32 w (fun | [.regZr32 a, .addr b] => some (.STRB a b) | _ => none),
  Operation.onW32 w (fun | [.regZr32 a, .unscaled b] => some (.STURB a b) | _ => none),
  fun | [.regZr a, .addr b] => some (.LDRSB a b) | _ => none,
  fun | [.regZr a, .unscaled b] => some (.LDURSB a b) | _ => none,
  Operation.onW32 w (fun | [.regZr32 a, .addr b] => some (.LDRH a b) | _ => none),
  Operation.onW32 w (fun | [.regZr32 a, .unscaled b] => some (.LDURH a b) | _ => none),
  Operation.onW32 w (fun | [.regZr32 a, .addr b] => some (.STRH a b) | _ => none),
  Operation.onW32 w (fun | [.regZr32 a, .unscaled b] => some (.STURH a b) | _ => none),
  fun | [.regZr a, .addr b] => some (.LDRSH a b) | _ => none,
  fun | [.regZr a, .unscaled b] => some (.LDURSH a b) | _ => none,
  Operation.onW64 w (fun | [.regZr64 a, .addrLit b] => some (.LDRSW a b) | _ => none),
  Operation.onW64 w (fun | [.regZr64 a, .unscaled b] => some (.LDURSW a b) | _ => none),
  Operation.onW64 w (fun | [.regZr64 a, .regZr64 b, .addr c] => some (.LDPSW a b c) | _ => none),
  fun | [.regSp a, .regSp b, .extImm c] => some (.ADD_e a b c) | _ => none,
  fun | [.regZr a, .regZr b, .shiftReg c] => some (.ADD_s a b c) | _ => none,
  fun | [.regZr a, .regSp b, .extImm c] => some (.ADDS_e a b c) | _ => none,
  fun | [.regZr a, .regZr b, .shiftReg c] => some (.ADDS_s a b c) | _ => none,
  fun | [.regSp a, .regSp b, .extImm c] => some (.SUB_e a b c) | _ => none,
  fun | [.regZr a, .regZr b, .shiftReg c] => some (.SUB_s a b c) | _ => none,
  fun | [.regZr a, .regSp b, .extImm c] => some (.SUBS_e a b c) | _ => none,
  fun | [.regZr a, .regZr b, .shiftReg c] => some (.SUBS_s a b c) | _ => none,
  fun | [.regZr a, .regZr b, .regZr c] => some (.ADC a b c) | _ => none,
  fun | [.regZr a, .regZr b, .regZr c] => some (.ADCS a b c) | _ => none,
  fun | [.regZr a, .regZr b, .regZr c] => some (.SBC a b c) | _ => none,
  fun | [.regZr a, .regZr b, .regZr c] => some (.SBCS a b c) | _ => none,
  fun | [.regZr a, .regZr b, .regZr c] => some (.SDIV a b c) | _ => none,
  fun | [.regZr a, .regZr b, .regZr c] => some (.UDIV a b c) | _ => none,
  fun | [.regZr a, .regZr b, .regZr c, .regZr d] => some (.MADD a b c d) | _ => none,
  fun | [.regZr a, .regZr b, .regZr c, .regZr d] => some (.MSUB a b c d) | _ => none,
  Operation.onW64 w (fun | [.regZr64 a, .regZr64 b, .regZr64 c] => some (.SMULH a b c) | _ => none),
  Operation.onW64 w (fun | [.regZr64 a, .regZr64 b, .regZr64 c] => some (.UMULH a b c) | _ => none),
  Operation.onW64 w fun
    | [.regZr64 a, .regZr32 b, .regZr32 c, .regZr64 d] => some (.SMADDL a b c d)
    | _ => none,
  Operation.onW64 w fun
    | [.regZr64 a, .regZr32 b, .regZr32 c, .regZr64 d] => some (.UMADDL a b c d)
    | _ => none,
  Operation.onW64 w fun
    | [.regZr64 a, .regZr32 b, .regZr32 c, .regZr64 d] => some (.SMSUBL a b c d)
    | _ => none,
  Operation.onW64 w fun
    | [.regZr64 a, .regZr32 b, .regZr32 c, .regZr64 d] => some (.UMSUBL a b c d)
    | _ => none,
  fun | [.regSp a, .regZr b, .const c] => some (.AND_i a b c) | _ => none,
  fun | [.regZr a, .regZr b, .shiftReg c] => some (.AND_s a b c) | _ => none,
  fun | [.regZr a, .regZr b, .const c] => some (.ANDS_i a b c) | _ => none,
  fun | [.regZr a, .regZr b, .shiftReg c] => some (.ANDS_s a b c) | _ => none,
  fun | [.regSp a, .regZr b, .const c] => some (.ORR_i a b c) | _ => none,
  fun | [.regZr a, .regZr b, .shiftReg c] => some (.ORR_s a b c) | _ => none,
  fun | [.regZr a, .regZr b, .shiftReg c] => some (.ORN_s a b c) | _ => none,
  fun | [.regSp a, .regZr b, .const c] => some (.EOR_i a b c) | _ => none,
  fun | [.regZr a, .regZr b, .shiftReg c] => some (.EOR_s a b c) | _ => none,
  fun | [.regZr a, .regZr b, .shiftReg c] => some (.EON_s a b c) | _ => none,
  fun | [.regZr a, .regZr b, .shiftReg c] => some (.BIC_s a b c) | _ => none,
  fun | [.regZr a, .regZr b, .shiftReg c] => some (.BICS_s a b c) | _ => none,
  fun | [.regZr a, .regZr b, .nat c, .nat d] => some (.BFM a b c d) | _ => none,
  fun | [.regZr a, .regZr b, .nat c, .nat d] => some (.SBFM a b c d) | _ => none,
  fun | [.regZr a, .regZr b, .nat c, .nat d] => some (.UBFM a b c d) | _ => none,
  fun | [.regZr a, .regZr b] => some (.CLZ a b) | _ => none,
  fun | [.regZr a, .regZr b] => some (.CLS a b) | _ => none,
  fun | [.regZr a, .regZr b] => some (.RBIT a b) | _ => none,
  fun | [.regZr a, .regZr b] => some (.REV a b) | _ => none,
  fun | [.regZr a, .regZr b] => some (.REV16 a b) | _ => none,
  Operation.onW64 w (fun | [.regZr64 a, .regZr64 b] => some (.REV32 a b) | _ => none),
  fun | [.regZr a, .regZr b, .regZr c, .nat d] => some (.EXTR a b c d) | _ => none,
  fun | [.regZr a, .const b, .movShift c] => some (.MOVZ a b c) | _ => none,
  fun | [.regZr a, .const b, .movShift c] => some (.MOVK a b c) | _ => none,
  fun | [.regZr a, .const b, .movShift c] => some (.MOVN a b c) | _ => none,
  fun | [.regZr a, .regZr b, .regZr c] => some (.LSLV a b c) | _ => none,
  fun | [.regZr a, .regZr b, .regZr c] => some (.LSRV a b c) | _ => none,
  fun | [.regZr a, .regZr b, .regZr c] => some (.ASRV a b c) | _ => none,
  fun | [.regZr a, .regZr b, .regZr c] => some (.RORV a b c) | _ => none,
  fun | [.regZr a, .regZr b, .regZr c, .cc d] => some (.CSEL a b c d) | _ => none,
  fun | [.regZr a, .regZr b, .regZr c, .cc d] => some (.CSINC a b c d) | _ => none,
  fun | [.regZr a, .regZr b, .regZr c, .cc d] => some (.CSINV a b c d) | _ => none,
  fun | [.regZr a, .regZr b, .regZr c, .cc d] => some (.CSNEG a b c d) | _ => none,
  fun | [.regZr a, .regZr b, .nat c, .cc d] => some (.CCMP_reg a b c d) | _ => none,
  fun | [.regZr a, .nat b, .nat c, .cc d] => some (.CCMP_imm a b c d) | _ => none,
  fun | [.regZr a, .regZr b, .nat c, .cc d] => some (.CCMN_reg a b c d) | _ => none,
  fun | [.regZr a, .nat b, .nat c, .cc d] => some (.CCMN_imm a b c d) | _ => none,
  Operation.onW64 w (fun | [.regZr64 a, .const b] => some (.ADR a b) | _ => none),
  Operation.onW64 w (fun | [.regZr64 a, .const b] => some (.ADRP a b) | _ => none),
  Operation.onW64 w (fun | [.const a] => some (.B a) | _ => none),
  Operation.onW64 w (fun | [.cc a, .const b] => some (.B_cond a b) | _ => none),
  Operation.onW64 w (fun | [.const a] => some (.BL a) | _ => none),
  Operation.onW64 w (fun | [.regZr64 a] => some (.BLR a) | _ => none),
  Operation.onW64 w (fun | [.regZr64 a] => some (.BR a) | _ => none),
  Operation.onW64 w (fun | [.regZr64 a] => some (.RET a) | _ => none),
  fun | [.regZr a, .const b] => some (.CBZ a b) | _ => none,
  fun | [.regZr a, .const b] => some (.CBNZ a b) | _ => none,
  fun | [.regZr a, .nat b, .const c] => some (.TBZ a b c) | _ => none,
  fun | [.regZr a, .nat b, .const c] => some (.TBNZ a b c) | _ => none,
  fun | [] => some (.NOP) | _ => none,
  Operation.onW64 w (fun | [.prf a, .addr b] => some (.PRFM a b) | _ => none),
  Operation.onW64 w (fun | [.barrier a] => some (.DMB a) | _ => none),
  Operation.onW64 w (fun | [.barrier a] => some (.DSB a) | _ => none),
  Operation.onW64 w (fun | [] => some (.ISB) | _ => none)
]

private noncomputable def Operation.decode (w : RegWidth) (p : Nat × List (OpField w)) :
    Option (Operation w) :=
  match (Operation.decoders w)[p.1]? with | some f => f p.2 | none => none

private theorem Operation.decode_encode {w : RegWidth} (op : Operation w) :
    Operation.decode w (Operation.encode op) = some op := by
  cases op <;> rfl

theorem Operation.encode_injective {w : RegWidth} {a b : Operation w}
    (h : Operation.encode a = Operation.encode b) : a = b := by
  have h' := congrArg (Operation.decode w) h
  rw [Operation.decode_encode, Operation.decode_encode] at h'
  exact Option.some.inj h'

@[expose] def Operation.decEq {w : RegWidth} : DecidableEq (Operation w) := fun a b =>
  if h : Operation.encode a = Operation.encode b then
    isTrue (Operation.encode_injective h)
  else
    isFalse (fun hab => h (congrArg Operation.encode hab))

instance {w : RegWidth} : DecidableEq (Operation w) := Operation.decEq

structure Instr where
  operation_size : RegWidth
  operation : Operation operation_size
  deriving Repr, Hashable

@[expose] section
deriving instance DecidableEq for Instr
end

abbrev Directive := Kraken.Directive Instr ConstExpr

abbrev Program := List Directive

abbrev Executable := Kraken.Executable Instr ConstExpr

namespace RegOrSp
@[match_pattern] abbrev X0 := low (.reg .X0) .W64
@[match_pattern] abbrev X1 := low (.reg .X1) .W64
@[match_pattern] abbrev X2 := low (.reg .X2) .W64
@[match_pattern] abbrev X3 := low (.reg .X3) .W64
@[match_pattern] abbrev X4 := low (.reg .X4) .W64
@[match_pattern] abbrev X5 := low (.reg .X5) .W64
@[match_pattern] abbrev X6 := low (.reg .X6) .W64
@[match_pattern] abbrev X7 := low (.reg .X7) .W64
@[match_pattern] abbrev X8 := low (.reg .X8) .W64
@[match_pattern] abbrev X9 := low (.reg .X9) .W64
@[match_pattern] abbrev X10 := low (.reg .X10) .W64
@[match_pattern] abbrev X11 := low (.reg .X11) .W64
@[match_pattern] abbrev X12 := low (.reg .X12) .W64
@[match_pattern] abbrev X13 := low (.reg .X13) .W64
@[match_pattern] abbrev X14 := low (.reg .X14) .W64
@[match_pattern] abbrev X15 := low (.reg .X15) .W64
@[match_pattern] abbrev X16 := low (.reg .X16) .W64
@[match_pattern] abbrev X17 := low (.reg .X17) .W64
@[match_pattern] abbrev X18 := low (.reg .X18) .W64
@[match_pattern] abbrev X19 := low (.reg .X19) .W64
@[match_pattern] abbrev X20 := low (.reg .X20) .W64
@[match_pattern] abbrev X21 := low (.reg .X21) .W64
@[match_pattern] abbrev X22 := low (.reg .X22) .W64
@[match_pattern] abbrev X23 := low (.reg .X23) .W64
@[match_pattern] abbrev X24 := low (.reg .X24) .W64
@[match_pattern] abbrev X25 := low (.reg .X25) .W64
@[match_pattern] abbrev X26 := low (.reg .X26) .W64
@[match_pattern] abbrev X27 := low (.reg .X27) .W64
@[match_pattern] abbrev X28 := low (.reg .X28) .W64
@[match_pattern] abbrev X29 := low (.reg .X29) .W64
@[match_pattern] abbrev X30 := low (.reg .X30) .W64
@[match_pattern] abbrev SP := low .SP .W64

@[match_pattern] abbrev W0 := low (.reg .X0) .W32
@[match_pattern] abbrev W1 := low (.reg .X1) .W32
@[match_pattern] abbrev W2 := low (.reg .X2) .W32
@[match_pattern] abbrev W3 := low (.reg .X3) .W32
@[match_pattern] abbrev W4 := low (.reg .X4) .W32
@[match_pattern] abbrev W5 := low (.reg .X5) .W32
@[match_pattern] abbrev W6 := low (.reg .X6) .W32
@[match_pattern] abbrev W7 := low (.reg .X7) .W32
@[match_pattern] abbrev W8 := low (.reg .X8) .W32
@[match_pattern] abbrev W9 := low (.reg .X9) .W32
@[match_pattern] abbrev W10 := low (.reg .X10) .W32
@[match_pattern] abbrev W11 := low (.reg .X11) .W32
@[match_pattern] abbrev W12 := low (.reg .X12) .W32
@[match_pattern] abbrev W13 := low (.reg .X13) .W32
@[match_pattern] abbrev W14 := low (.reg .X14) .W32
@[match_pattern] abbrev W15 := low (.reg .X15) .W32
@[match_pattern] abbrev W16 := low (.reg .X16) .W32
@[match_pattern] abbrev W17 := low (.reg .X17) .W32
@[match_pattern] abbrev W18 := low (.reg .X18) .W32
@[match_pattern] abbrev W19 := low (.reg .X19) .W32
@[match_pattern] abbrev W20 := low (.reg .X20) .W32
@[match_pattern] abbrev W21 := low (.reg .X21) .W32
@[match_pattern] abbrev W22 := low (.reg .X22) .W32
@[match_pattern] abbrev W23 := low (.reg .X23) .W32
@[match_pattern] abbrev W24 := low (.reg .X24) .W32
@[match_pattern] abbrev W25 := low (.reg .X25) .W32
@[match_pattern] abbrev W26 := low (.reg .X26) .W32
@[match_pattern] abbrev W27 := low (.reg .X27) .W32
@[match_pattern] abbrev W28 := low (.reg .X28) .W32
@[match_pattern] abbrev W29 := low (.reg .X29) .W32
@[match_pattern] abbrev W30 := low (.reg .X30) .W32
@[match_pattern] abbrev WSP := low .SP .W32
end RegOrSp

namespace RegOrZr
@[match_pattern] abbrev X0 := low (.reg .X0) .W64
@[match_pattern] abbrev X1 := low (.reg .X1) .W64
@[match_pattern] abbrev X2 := low (.reg .X2) .W64
@[match_pattern] abbrev X3 := low (.reg .X3) .W64
@[match_pattern] abbrev X4 := low (.reg .X4) .W64
@[match_pattern] abbrev X5 := low (.reg .X5) .W64
@[match_pattern] abbrev X6 := low (.reg .X6) .W64
@[match_pattern] abbrev X7 := low (.reg .X7) .W64
@[match_pattern] abbrev X8 := low (.reg .X8) .W64
@[match_pattern] abbrev X9 := low (.reg .X9) .W64
@[match_pattern] abbrev X10 := low (.reg .X10) .W64
@[match_pattern] abbrev X11 := low (.reg .X11) .W64
@[match_pattern] abbrev X12 := low (.reg .X12) .W64
@[match_pattern] abbrev X13 := low (.reg .X13) .W64
@[match_pattern] abbrev X14 := low (.reg .X14) .W64
@[match_pattern] abbrev X15 := low (.reg .X15) .W64
@[match_pattern] abbrev X16 := low (.reg .X16) .W64
@[match_pattern] abbrev X17 := low (.reg .X17) .W64
@[match_pattern] abbrev X18 := low (.reg .X18) .W64
@[match_pattern] abbrev X19 := low (.reg .X19) .W64
@[match_pattern] abbrev X20 := low (.reg .X20) .W64
@[match_pattern] abbrev X21 := low (.reg .X21) .W64
@[match_pattern] abbrev X22 := low (.reg .X22) .W64
@[match_pattern] abbrev X23 := low (.reg .X23) .W64
@[match_pattern] abbrev X24 := low (.reg .X24) .W64
@[match_pattern] abbrev X25 := low (.reg .X25) .W64
@[match_pattern] abbrev X26 := low (.reg .X26) .W64
@[match_pattern] abbrev X27 := low (.reg .X27) .W64
@[match_pattern] abbrev X28 := low (.reg .X28) .W64
@[match_pattern] abbrev X29 := low (.reg .X29) .W64
@[match_pattern] abbrev X30 := low (.reg .X30) .W64
@[match_pattern] abbrev XZR := low .XZR .W64

@[match_pattern] abbrev W0 := low (.reg .X0) .W32
@[match_pattern] abbrev W1 := low (.reg .X1) .W32
@[match_pattern] abbrev W2 := low (.reg .X2) .W32
@[match_pattern] abbrev W3 := low (.reg .X3) .W32
@[match_pattern] abbrev W4 := low (.reg .X4) .W32
@[match_pattern] abbrev W5 := low (.reg .X5) .W32
@[match_pattern] abbrev W6 := low (.reg .X6) .W32
@[match_pattern] abbrev W7 := low (.reg .X7) .W32
@[match_pattern] abbrev W8 := low (.reg .X8) .W32
@[match_pattern] abbrev W9 := low (.reg .X9) .W32
@[match_pattern] abbrev W10 := low (.reg .X10) .W32
@[match_pattern] abbrev W11 := low (.reg .X11) .W32
@[match_pattern] abbrev W12 := low (.reg .X12) .W32
@[match_pattern] abbrev W13 := low (.reg .X13) .W32
@[match_pattern] abbrev W14 := low (.reg .X14) .W32
@[match_pattern] abbrev W15 := low (.reg .X15) .W32
@[match_pattern] abbrev W16 := low (.reg .X16) .W32
@[match_pattern] abbrev W17 := low (.reg .X17) .W32
@[match_pattern] abbrev W18 := low (.reg .X18) .W32
@[match_pattern] abbrev W19 := low (.reg .X19) .W32
@[match_pattern] abbrev W20 := low (.reg .X20) .W32
@[match_pattern] abbrev W21 := low (.reg .X21) .W32
@[match_pattern] abbrev W22 := low (.reg .X22) .W32
@[match_pattern] abbrev W23 := low (.reg .X23) .W32
@[match_pattern] abbrev W24 := low (.reg .X24) .W32
@[match_pattern] abbrev W25 := low (.reg .X25) .W32
@[match_pattern] abbrev W26 := low (.reg .X26) .W32
@[match_pattern] abbrev W27 := low (.reg .X27) .W32
@[match_pattern] abbrev W28 := low (.reg .X28) .W32
@[match_pattern] abbrev W29 := low (.reg .X29) .W32
@[match_pattern] abbrev W30 := low (.reg .X30) .W32
@[match_pattern] abbrev WZR := low .XZR .W32
end RegOrZr

end

public meta section

deriving instance Lean.ToExpr for MemWidth
deriving instance Lean.ToExpr for RegWidth
deriving instance Lean.ToExpr for XReg
deriving instance Lean.ToExpr for XRegOrSp
deriving instance Lean.ToExpr for XRegOrXzr
deriving instance Lean.ToExpr for RegOrSp
deriving instance Lean.ToExpr for RegOrZr
deriving instance Lean.ToExpr for ConstExpr
deriving instance Lean.ToExpr for RegOrSpW
deriving instance Lean.ToExpr for RegOrZrW
deriving instance Lean.ToExpr for ExtendType
deriving instance Lean.ToExpr for MemExtendType
deriving instance Lean.ToExpr for ExtendAmount
deriving instance Lean.ToExpr for MemExtendAmount
deriving instance Lean.ToExpr for ShiftType
deriving instance Lean.ToExpr for ImmShift
deriving instance Lean.ToExpr for MovShift
deriving instance Lean.ToExpr for Index
deriving instance Lean.ToExpr for Extend
deriving instance Lean.ToExpr for MemExtend
deriving instance Lean.ToExpr for ExtRegExpr
deriving instance Lean.ToExpr for MemExtRegExpr
deriving instance Lean.ToExpr for ImmExpr
deriving instance Lean.ToExpr for ShiftRegExpr
deriving instance Lean.ToExpr for ImmAddrExpr
deriving instance Lean.ToExpr for LitAddrExpr
deriving instance Lean.ToExpr for LitPoolExpr
deriving instance Lean.ToExpr for CondCode
deriving instance Lean.ToExpr for AddrOff
deriving instance Lean.ToExpr for Literal
deriving instance Lean.ToExpr for AddrExpr
deriving instance Lean.ToExpr for UnscaledAddrExpr
deriving instance Lean.ToExpr for AddrOrLit
deriving instance Lean.ToExpr for ExtOrImmReg
deriving instance Lean.ToExpr for PrefetchOp
deriving instance Lean.ToExpr for BarrierOp
deriving instance Lean.ToExpr for Operation
deriving instance Lean.ToExpr for Instr

end

end Kraken.AArch64
