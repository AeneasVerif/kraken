module

public import LeanQbe.T.Arm64.Base
public import LeanQbe.T.CleanCode
public import LeanQbe.T.Arm64.IselFlagHooks
public import LeanQbe.T.Arm64.IselShift

/-!
# AArch64 Scalar Instruction Selection (`GprIsa`)

Defines `LeanQbe.T.Arm64.armGpr : GprIsa Reg Empty ArmCond Directive` over `LeanQbe.T.Arm64.Base`:
* Move-class snippets (`armMov`, `armMovi`, `armSetcc`), `armClearFlags` (`ADDS xzr, xzr, xzr`),
  `armJmp`, `armJcc`, and bit-0 `armJnzGpr` (`TBNZ w_r, #0, l`), all handling `.SP` cleanly.
* `armLoad` and `armStore` routing `.baseDisp .SP` through `.X16` to avoid Kraken's
  `checkSPAlignment` fault, supporting arbitrary 64-bit displacements, `.SP` destinations/sources,
  and `.flag`/`.imm` boolean stores.
* Scalar `armOp` and `armSupportsScalarOp`:
  - `[8, 16, 32, 64]`: `copy`, `add`, `sub`, `mul`, `neg`, `and`, `or`, `xor`, `not`, `shl`, `lshr`,
    `ashr`, `rotl`, `rotr`, `ofBool`, `udiv`, `sdiv`, `urem`, `srem`, `udiv0`, `sdiv0`, `cmp`
    (`.gpr` and `.flag`), `select` (`CSEL`), `zext`, `sext`, `trunc`, `bitcast`, plus `.bool`
    `copy`/`and`/`or`/`xor`/`not`.
  - `[16, 32, 64]`: `bswap`.
  - `[32, 64]`: `clz`, `cls`, `rbit`, `ctz`, `addc`, `subb`, `umulw`, `smulw`, `fshl`, `fshr`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Arm64

open LeanQbe.T

/-! ## 1. Low-level instruction builders and operand helpers -/

/-- Load 64-bit literal pool constant `c` into GP register `d` (`Instr`). -/
abbrev armIselLdrPoolBvI (d : XReg) (c : BitVec 64) : Instr :=
  armIselInsI (w := .W64) (.LDR (zr d .W64) (.lit (.pool { expr := .int64 (Int64.ofBitVec c) })))

/-- Move `s : XReg` to `.SP` (`Instr`). -/
abbrev armIselMovToSpI (s : XReg) : Instr :=
  armIselInsI (.ADD_e (.low .SP .W64) (.low (.reg s) .W64) imm0)

/-- Materialize architectural condition `c` as `0/1` into `x_d` without clobbering flags. -/
abbrev armCset64 (d : XReg) (c : ArmCond) : Directive :=
  .instr (armCset64I d c)

/-- Memory operand `[rb, #disp]`. -/
abbrev armAtDisp (rb : XReg) (disp : Int64) : AddrExpr :=
  { base := .low (.reg rb) .W64, off := .imm { imm := .int64 disp, index := none } }

/-- Memory operand `[rb, idx]`. -/
abbrev armAtIdx (rb idx : XReg) : AddrExpr :=
  { base := .low (.reg rb) .W64,
    off := .reg { reg := ⟨.W64, zr idx .W64⟩, ext := { type := .UXTX, amount := .E0 } } }

/-- Memory extension shift amount for `AddrScale` at byte access size `scale`. -/
def armMemExtendAmount (scale : Nat) : AddrScale → Option MemExtendAmount
  | .s1 => some .E0
  | .s2 => if scale == 2 then some .E1 else none
  | .s4 => if scale == 4 then some .E2 else none
  | .s8 => if scale == 8 then some .E3 else none

/-- Arithmetic extension shift amount (`E0..E4`) for shift `sh ≤ 4`. -/
def armExtendAmount? : Nat → Option ExtendAmount
  | 0 => some .E0
  | 1 => some .E1
  | 2 => some .E2
  | 3 => some .E3
  | 4 => some .E4
  | _ => none

/-- Arithmetic extension shift amount (`E0..E3`) for `AddrScale`. -/
def armExtendAmount : AddrScale → ExtendAmount
  | .s1 => .E0 | .s2 => .E1 | .s4 => .E2 | .s8 => .E3

/-- Memory operand `[rb, ri, lsl #amt]` (`zextIdx = false`) or
`[rb, w_ri, uxtw #amt]` (`zextIdx = true`). -/
abbrev armAtIdxExtScale (zextIdx : Bool) (rb ri : XReg) (amt : MemExtendAmount) : AddrExpr :=
  { base := .low (.reg rb) .W64,
    off := .reg
      { reg := if zextIdx then ⟨.W32, zr ri .W32⟩ else ⟨.W64, zr ri .W64⟩,
        ext := { type := if zextIdx then .UXTW else .UXTX, amount := amt } } }

/-- Memory operand `[rb, ri, lsl #amt]`. -/
abbrev armAtIdxScale (rb ri : XReg) (amt : MemExtendAmount) : AddrExpr :=
  armAtIdxExtScale false rb ri amt

/-- Memory operand `[rb, w_ri, uxtw #amt]`. -/
abbrev armAtIdxZextScale (rb ri : XReg) (amt : MemExtendAmount) : AddrExpr :=
  armAtIdxExtScale true rb ri amt

/-- 64-bit extended-register add `ADD rd, rb, w_ri, uxtw #amt` (`Instr`). -/
abbrev armAddUxtwI (d rb : Reg) (ri : XReg) (amt : ExtendAmount) : Instr :=
  armIselInsI (w := .W64)
    (.ADD_e (.low d .W64) (.low rb .W64)
      (.ext { reg := ⟨.W32, zr ri .W32⟩, ext := { type := .UXTW, amount := amt } }))

/-- Compute `xd := xb + ((zext 32 64 or full) ri <<< sc.shift)` (`Instr`). -/
def armAddIdxShiftI (zextIdx : Bool) (d rb ri : XReg) (sc : AddrScale) : Instr :=
  if zextIdx then armAddUxtwI (.reg d) (.reg rb) ri (armExtendAmount sc)
  else armIselInsI (.ADD_s (zr d .W64) (zr rb .W64)
    { reg := zr ri .W64, amount := Int64.ofNat sc.shift, shift := .LSL })

/-- `MOVZ x_d, #k, lsl #sh` (`Instr`). -/
abbrev armMovzI (d : XReg) (k : Nat) (sh : MovShift .W64) : Instr :=
  armIselInsI (w := .W64) (.MOVZ (zr d .W64) (.int64 (Int64.ofNat k)) sh)

/-- `MOVN x_d, #k, lsl #sh` (`Instr`). -/
abbrev armMovnI (d : XReg) (k : Nat) (sh : MovShift .W64) : Instr :=
  armIselInsI (w := .W64) (.MOVN (zr d .W64) (.int64 (Int64.ofNat k)) sh)

/-- `MOVK x_d, #k, lsl #sh` (`Instr`). -/
abbrev armMovkI (d : XReg) (k : Nat) (sh : MovShift .W64) : Instr :=
  armIselInsI (w := .W64) (.MOVK (zr d .W64) (.int64 (Int64.ofNat k)) sh)

/-- Non-zero `(chunk16, shift)` pairs of a 64-bit constant. -/
def armNonZeroChunks (v : BitVec 64) : List (Nat × MovShift .W64) :=
  let n := v.toNat
  ([(n &&& 0xFFFF, .LSL0),
    ((n >>> 16) &&& 0xFFFF, .LSL16),
    ((n >>> 32) &&& 0xFFFF, .LSL32),
    ((n >>> 48) &&& 0xFFFF, .LSL48)]).filter fun p => p.1 != 0

def armIsContiguousOnes (v E : Nat) : Bool :=
  v > 0 && v < ((1 <<< E) - 1) && ((v + 1) &&& v) == 0

def armIsRotatedRunOfOnesAux (elem E : Nat) : Nat → Bool
  | 0 => false
  | n + 1 =>
    if armIsContiguousOnes elem E then true
    else
      let nextElem := (elem >>> 1) ||| ((elem &&& 1) <<< (E - 1))
      armIsRotatedRunOfOnesAux nextElem E n

def armRepeatElement (pattern wBits E : Nat) : Nat :=
  match wBits, E with
  | 64, 64 => pattern
  | 64, 32 => pattern * 0x0000000100000001
  | 64, 16 => pattern * 0x0001000100010001
  | 64, 8  => pattern * 0x0101010101010101
  | 64, 4  => pattern * 0x1111111111111111
  | 64, 2  => pattern * 0x5555555555555555
  | 32, 32 => pattern
  | 32, 16 => pattern * 0x00010001
  | 32, 8  => pattern * 0x01010101
  | 32, 4  => pattern * 0x11111111
  | 32, 2  => pattern * 0x55555555
  | _, _ => 0

/-- True iff `v` encodes a valid ARMv8-A logical bitmask immediate at width `w`. -/
def armIsValidLogicalImm (w : RegWidth) (v : BitVec 64) : Bool :=
  let vNat := match w with
    | .W32 => v.toNat &&& 0xFFFFFFFF
    | .W64 => v.toNat
  let wBits := w.bits
  let maxVal := (1 <<< wBits) - 1
  if vNat == 0 || vNat == maxVal then false
  else
    let sizes := match w with
      | .W32 => [2, 4, 8, 16, 32]
      | .W64 => [2, 4, 8, 16, 32, 64]
    sizes.any fun E =>
      let pat := vNat &&& ((1 <<< E) - 1)
      vNat == armRepeatElement pat wBits E && armIsRotatedRunOfOnesAux pat E E

/-- `ORR x_d, xzr, #c` (`Instr`, for valid 64-bit ARMv8-A logical bitmask `c`). -/
abbrev armOrrImm64I (d : XReg) (c : BitVec 64) : Instr :=
  armIselInsI (.ORR_i (.low (.reg d) .W64) (xzr .W64) (.int64 (Int64.ofBitVec c)))

/-- Replace the 16-bit lane at `sh` in `c` with `repl`. -/
def armSetChunk16 (c : BitVec 64) (sh : MovShift .W64) (repl : Nat) : BitVec 64 :=
  (c &&& ~~~(0xFFFF#64 <<< sh.toNat)) ||| (BitVec.ofNat 64 repl <<< sh.toNat)

/-- Test whether `ORR x_d, xzr, #base; MOVK x_d, #k, sh` materializes `c` cleanly. -/
def armTryOrrMovk1? (d : XReg) (c base : BitVec 64) (sh : MovShift .W64) :
    Option (List Instr) :=
  let k := (c.toNat >>> sh.toNat) &&& 0xFFFF
  if armIsValidLogicalImm .W64 base &&
      (((base &&& ~~~(0xFFFF#64 <<< sh.toNat)) ||| (BitVec.ofNat 64 k <<< sh.toNat)) == c) then
    some [armOrrImm64I d base, armMovkI d k sh]
  else none

/-- Find a 2-instruction `ORR_i + MOVK` sequence for `c` (complete across `E ∈ {2..64}`).
Pre-filters by opposite-lane equality (`E ≤ 32`) and presence of a `0`/`0xFFFF` lane (`E = 64`)
so non-bitmask 4-chunk constants reject in `O(1)` without calling `armIsValidLogicalImm`. -/
def armMovImmOrrMovk1? (d : XReg) (c : BitVec 64) : Option (List Instr) :=
  let n := c.toNat
  let c0 := n &&& 0xFFFF
  let c1 := (n >>> 16) &&& 0xFFFF
  let c2 := (n >>> 32) &&& 0xFFFF
  let c3 := (n >>> 48) &&& 0xFFFF
  let hasZOrF (a b e : Nat) : Bool :=
    a == 0 || a == 0xFFFF || b == 0 || b == 0xFFFF || e == 0 || e == 0xFFFF
  let tryLane (sh : MovShift .W64) (opp : Nat) (pairEq zf : Bool) : Option (List Instr) :=
    (if pairEq then armTryOrrMovk1? d c (armSetChunk16 c sh opp) sh else none) <|>
    (if zf then
      armTryOrrMovk1? d c (armSetChunk16 c sh 0) sh <|>
      armTryOrrMovk1? d c (armSetChunk16 c sh 0xFFFF) sh
     else none)
  tryLane .LSL0 c2 (c1 == c3) (hasZOrF c1 c2 c3) <|>
  tryLane .LSL16 c3 (c0 == c2) (hasZOrF c0 c2 c3) <|>
  tryLane .LSL32 c0 (c1 == c3) (hasZOrF c0 c1 c3) <|>
  tryLane .LSL48 c1 (c0 == c2) (hasZOrF c0 c1 c2)

/-- 3-chunk 64-bit constant materialization (`MOVZ+MOVK+MOVK` or `MOVN+MOVK+MOVK`),
avoiding literal-pool `LDR` when `c` or `~~~c` has 3 non-zero 16-bit chunks. -/
def armMovImm3Chunk? (d : XReg) (c : BitVec 64) : Option (List Instr) :=
  match armNonZeroChunks c with
  | [(k1, sh1), (k2, sh2), (k3, sh3)] =>
    some [armMovzI d k1 sh1, armMovkI d k2 sh2, armMovkI d k3 sh3]
  | _ => match armNonZeroChunks (~~~c) with
    | [(k1, sh1), (k2, sh2), (k3, sh3)] =>
      some [armMovnI d k1 sh1, armMovkI d (k2 ^^^ 0xFFFF) sh2, armMovkI d (k3 ^^^ 0xFFFF) sh3]
    | _ => none

/-- Test whether `ORR x_d, xzr, #base; MOVK #k1, sh1; MOVK #k2, sh2` materializes `c`. -/
def armTryOrrMovk2? (d : XReg) (c base : BitVec 64) (sh1 sh2 : MovShift .W64) :
    Option (List Instr) :=
  let k1 := (c.toNat >>> sh1.toNat) &&& 0xFFFF
  let k2 := (c.toNat >>> sh2.toNat) &&& 0xFFFF
  let r1 := (base &&& ~~~(0xFFFF#64 <<< sh1.toNat)) ||| (BitVec.ofNat 64 k1 <<< sh1.toNat)
  let r2 := (r1 &&& ~~~(0xFFFF#64 <<< sh2.toNat)) ||| (BitVec.ofNat 64 k2 <<< sh2.toNat)
  if armIsValidLogicalImm .W64 base && (r2 == c) then
    some [armOrrImm64I d base, armMovkI d k1 sh1, armMovkI d k2 sh2]
  else none

/-- Find a 3-instruction `ORR_i + 2×MOVK` sequence for `c` when two 16-bit chunks share a
valid repeating 16-bit logical bitmask pattern `p` (e.g., `0x3ff199999999999a`). -/
def armMovImmOrrMovk2? (d : XReg) (c : BitVec 64) : Option (List Instr) :=
  let n := c.toNat
  let c0 := n &&& 0xFFFF
  let c1 := (n >>> 16) &&& 0xFFFF
  let c2 := (n >>> 32) &&& 0xFFFF
  let c3 := (n >>> 48) &&& 0xFFFF
  let rep16 (p : Nat) : BitVec 64 := BitVec.ofNat 64 (p * 0x0001000100010001)
  (if c1 == c2 then armTryOrrMovk2? d c (rep16 c1) .LSL0 .LSL48 else none) <|>
  (if c0 == c1 then armTryOrrMovk2? d c (rep16 c0) .LSL32 .LSL48 else none) <|>
  (if c2 == c3 then armTryOrrMovk2? d c (rep16 c2) .LSL0 .LSL16 else none) <|>
  (if c0 == c2 then armTryOrrMovk2? d c (rep16 c0) .LSL16 .LSL48 else none) <|>
  (if c0 == c3 then armTryOrrMovk2? d c (rep16 c0) .LSL16 .LSL32 else none) <|>
  (if c1 == c3 then armTryOrrMovk2? d c (rep16 c1) .LSL0 .LSL32 else none)

/-- Unconditional 4-instruction `MOVZ + 3×MOVK` 64-bit constant materialization (zero pools). -/
def armMovImm4I (d : XReg) (c : BitVec 64) : List Instr :=
  let n := c.toNat
  [armMovzI d (n &&& 0xFFFF) .LSL0,
   armMovkI d ((n >>> 16) &&& 0xFFFF) .LSL16,
   armMovkI d ((n >>> 32) &&& 0xFFFF) .LSL32,
   armMovkI d ((n >>> 48) &&& 0xFFFF) .LSL48]

/-- Materialize 64-bit constant `c` into `x_d` strictly inline (`1..4` pure ALU instructions,
zero literal-pool `LDR`, keeping every emitted function relocatable by `BlockLayout`):
1 insn: `MOVZ`/`MOVN` (0, -1, 1-chunk), or `ORR_i` (bitmask);
2 insns: `MOVZ+MOVK`, `MOVN+MOVK`, or `ORR_i+MOVK` (bitmask ± 1 chunk);
3 insns: `MOVZ+2×MOVK`, `MOVN+2×MOVK`, or `ORR_i+2×MOVK` (repeating-chunk bitmask ± 2 chunks);
4 insns: `MOVZ+3×MOVK`. -/
def armMovImmI (d : XReg) (c : BitVec 64) : List Instr :=
  if c == 0#64 then [armMovzI d 0 .LSL0]
  else if c == ~~~0#64 then [armMovnI d 0 .LSL0]
  else match armNonZeroChunks c with
    | [(k, sh)] => [armMovzI d k sh]
    | _ => match armNonZeroChunks (~~~c) with
      | [(k, sh)] => [armMovnI d k sh]
      | _ =>
        if armIsValidLogicalImm .W64 c then
          [armOrrImm64I d c]
        else match armNonZeroChunks c with
          | [(k1, sh1), (k2, sh2)] => [armMovzI d k1 sh1, armMovkI d k2 sh2]
          | _ => match armNonZeroChunks (~~~c) with
            | [(k1, sh1), (k2, sh2)] =>
              [armMovnI d k1 sh1, armMovkI d (k2 ^^^ 0xFFFF) sh2]
            | _ => match armMovImmOrrMovk1? d c with
              | some is => is
              | none => match armMovImm3Chunk? d c with
                | some is => is
                | none => match armMovImmOrrMovk2? d c with
                  | some is => is
                  | none => armMovImm4I d c

/-- Extended 64-bit constant materialization (`armMovImmI` + 3-chunk `MOVZ/MOVN+MOVK+MOVK`),
falling back to literal-pool `LDR` only for 4-chunk non-bitmask constants. -/
def armMovImm3I (d : XReg) (c : BitVec 64) : List Instr :=
  if c == 0#64 then [armMovzI d 0 .LSL0]
  else if c == ~~~0#64 then [armMovnI d 0 .LSL0]
  else match armNonZeroChunks c with
    | [(k, sh)] => [armMovzI d k sh]
    | _ => match armNonZeroChunks (~~~c) with
      | [(k, sh)] => [armMovnI d k sh]
      | _ =>
        if armIsValidLogicalImm .W64 c then
          [armIselInsI
            (.ORR_i (.low (.reg d) .W64) (xzr .W64) (.int64 (Int64.ofBitVec c)))]
        else match armNonZeroChunks c with
          | [(k1, sh1), (k2, sh2)] => [armMovzI d k1 sh1, armMovkI d k2 sh2]
          | [(k1, sh1), (k2, sh2), (k3, sh3)] =>
            [armMovzI d k1 sh1, armMovkI d k2 sh2, armMovkI d k3 sh3]
          | _ => match armNonZeroChunks (~~~c) with
            | [(k1, sh1), (k2, sh2)] =>
              [armMovnI d k1 sh1, armMovkI d (k2 ^^^ 0xFFFF) sh2]
            | [(k1, sh1), (k2, sh2), (k3, sh3)] =>
              [armMovnI d k1 sh1, armMovkI d (k2 ^^^ 0xFFFF) sh2, armMovkI d (k3 ^^^ 0xFFFF) sh3]
            | _ => [armIselLdrPoolBvI d c]

/-- Drop scratch-constant cache entries whose register appears in `gClob`. -/
def armKillScr (gClob : List Reg) (scr : List (Reg × BitVec 64)) : List (Reg × BitVec 64) :=
  scr.filter fun (r, _) => !gClob.contains r

/-- `true` iff `scr` currently maps `.reg tmp` to exact 64-bit constant `c64`. -/
def armHasScr (scr : List (Reg × BitVec 64)) (tmp : XReg) (c64 : BitVec 64) : Bool :=
  scr.any fun (r, v) => r == .reg tmp && v == c64

/-- Record `.reg tmp ↦ c64` in `scr`, dropping any prior entry for `.reg tmp`. -/
def armSetScr (scr : List (Reg × BitVec 64)) (tmp : XReg) (c64 : BitVec 64) :
    List (Reg × BitVec 64) :=
  (.reg tmp, c64) :: armKillScr [.reg tmp] scr

/-- Materialize `c64` into `tmp`, emitting `[]` when `scr` already holds `.reg tmp ↦ c64`. -/
def armMovImmScr (scr : List (Reg × BitVec 64)) (tmp : XReg) (c64 : BitVec 64) :
    List Instr × List (Reg × BitVec 64) :=
  if armHasScr scr tmp c64 then ([], scr)
  else (armMovImmI tmp c64, armSetScr scr tmp c64)

/-- Scratch-aware `armArgInIns`, reusing `tmp` if already holding `c.setWidth 64`. -/
def armArgInScr (scr : List (Reg × BitVec 64)) (tmp : XReg) {n : Nat} :
    PArg Reg Empty ArmCond (.bits n) → Option (List Instr × XReg × List (Reg × BitVec 64))
  | .gpr (.reg r) => some ([], r, scr)
  | .gpr .SP => none
  | .imm c =>
    let (ins, scr') := armMovImmScr scr tmp (c.setWidth 64)
    some (ins, tmp, scr')

/-- Load unsigned `n`-bit operand into `tmp` if immediate, or return its GP `XReg` (`Instr`). -/
def armArgInIns {n : Nat} (tmp : XReg) (pa : PArg Reg Empty ArmCond (.bits n)) :
    Option (List Instr × XReg) :=
  (armArgInScr [] tmp pa).map fun (c, r, _) => (c, r)

/-- Load a `.bool` operand into `tmp` if immediate/flag, or return its GP `XReg` (`Instr`). -/
def armBoolArgInIns (tmp : XReg) : PArg Reg Empty ArmCond .bool → Option (List Instr × XReg)
  | .gpr (.reg r) => some ([], r)
  | .gpr .SP => none
  | .imm b => some (armMovImmI tmp (BitVec.ofNat 64 b.toNat), tmp)
  | .flag c => some ([armCset64I tmp c], tmp)

/-- 12-bit immediate add/sub instruction, flipping sign via `ADD_e`/`SUB_e` for negative imms. -/
def armAddSubImmI? {n : Nat} (isSub : Bool) (w : RegWidth) (d rx : XReg) (c : BitVec n) :
    Option Instr :=
  match armImm12? c with
  | some ei =>
    some (armIselInsI (if isSub then .SUB_e (.low (.reg d) w) (.low (.reg rx) w) ei
      else .ADD_e (.low (.reg d) w) (.low (.reg rx) w) ei))
  | none =>
    match armImm12? (-c) with
    | some ei =>
      some (armIselInsI (if isSub then .ADD_e (.low (.reg d) w) (.low (.reg rx) w) ei
        else .SUB_e (.low (.reg d) w) (.low (.reg rx) w) ei))
    | none => none

/-- Logical immediate `n - 1` (`7`, `15`, `31`, or `63`) for shift/bit masks. -/
def armShiftMaskConst (n : Nat) : ConstExpr :=
  .int64 (Int64.ofNat (n - 1))

/-! ## 2. Moves, branches, flag clearing, loads, and stores -/

/-- Flags guaranteed false immediately after `armClearFlags`. -/
def armZeroFlags : List ArmCond := [.cs, .vs]

/-- `adds xzr, xzr, xzr` (`Instr` builder). -/
def armClearFlagsIns : List Instr :=
  [armIselInsI (w := .W64)
    (.ADDS_s (xzr .W64) (xzr .W64) { reg := xzr .W64, amount := 0, shift := .LSL })]

/-- `adds xzr, xzr, xzr`: clears `C` and `V` (and sets `N = 0, Z = 1`) without touching any GPR. -/
def armClearFlags : List Directive :=
  emitClean armClearFlagsIns

/-- `orr xd, xzr, xs` (`mov xd, xs`, zero-cycle register rename) for GP-to-GP moves;
`add rd, rs, #0` when either operand is `.SP` (`Instr` builder). -/
def armMovIns (rd rs : Reg) : List Instr :=
  match rd, rs with
  | .reg d, .reg s => [armIselInsI (w := .W64) (.ORR_s (zr d .W64) (xzr .W64) (sh s))]
  | _, _ => [armIselInsI (w := .W64) (.ADD_e (.low rd .W64) (.low rs .W64) imm0)]

/-- Move `rs` into `rd` (`orr`/`mov` for GP-to-GP, `add #0` for `.SP`), preserving all flags. -/
def armMov (rd rs : Reg) : List Directive :=
  emitClean (armMovIns rd rs)

/-- Load 64-bit constant `c` into `rd` (`Instr` builder). -/
def armMoviIns (rd : Reg) (c : BitVec 64) : List Instr :=
  match rd with
  | .reg d => armMovImmI d c
  | .SP => armMovImmI .X16 c ++ [armIselMovToSpI .X16]

/-- Load 64-bit constant `c` into `rd` (routing `.SP` via `.X16`), preserving all flags. -/
def armMovi (rd : Reg) (c : BitVec 64) : List Directive :=
  emitClean (armMoviIns rd c)

/-- Materialize flag condition `c` into `rd` (`Instr` builder). -/
def armSetccIns (rd : Reg) (c : ArmCond) : List Instr :=
  match rd with
  | .reg d => [armCset64I d c]
  | .SP => [armCset64I .X16 c, armIselMovToSpI .X16]

/-- Materialize flag condition `c` into `rd` (`0/1`, routing `.SP` via `.X16`), preserving flags. -/
def armSetcc (rd : Reg) (c : ArmCond) : List Directive :=
  emitClean (armSetccIns rd c)

/-- Unconditional branch `b l` (`Instr` builder). -/
def armJmpIns (l : Sym) : List Instr :=
  [armIselInsI (w := .W64) (.B (.label l))]

/-- Unconditional branch `b l`. -/
def armJmp (l : Sym) : List Directive :=
  emitClean (armJmpIns l)

/-- Conditional branch `b.<c> l` (`Instr` builder). -/
def armJccIns (c : ArmCond) (l : Sym) : List Instr :=
  [armIselInsI (w := .W64) (.B_cond c.toKraken (.label l))]

/-- Conditional branch `b.<c> l`. -/
def armJcc (c : ArmCond) (l : Sym) : List Directive :=
  emitClean (armJccIns c l)

/-- True iff `disp` fits as a scaled unsigned offset `[xb, #disp]` for access size `scale`. -/
def armFitsScaledOff (scale : Nat) (disp : Int64) : Bool :=
  Nat.ble disp.toBitVec.toNat (4095 * scale) && (disp.toBitVec.toNat % scale == 0)

/-- True iff `disp` fits as a 9-bit signed unscaled offset (`[-256, 255]`) for `LDUR`/`STUR`. -/
def armFitsUnscaledOff (disp : Int64) : Bool :=
  decide (-256 ≤ disp.toInt ∧ disp.toInt ≤ 255)

/-- Return an `UnscaledAddrExpr` when `addr` is an unindexed immediate offset that does not fit
a scaled unsigned offset at `scale` but fits `LDUR`/`STUR` (`[-256, 255]`). -/
def armUnscaledAddr? (scale : Nat) (addr : AddrExpr) : Option UnscaledAddrExpr :=
  match addr.off with
  | .imm { imm := .int64 disp, index := none } =>
    if !armFitsScaledOff scale disp && armFitsUnscaledOff disp then
      some { base := addr.base, imm := .int64 disp }
    else none
  | _ => none

/-- True iff `[rb, ri, sc, disp]` lowers via `armSetupAddrIns` using at most `.X16`. -/
def armAddrIdxValid (scale : Nat) (sc : AddrScale) (disp : Int64) : Bool :=
  (disp != 0 && armFitsScaledOff scale disp) ||
  ((armMemExtendAmount scale sc).isSome &&
    (disp == 0 || (armImm12? disp.toBitVec).isSome || (armImm12? (-disp.toBitVec)).isSome))

/-- Parametric `[rb, ri, lsl/uxtw #sh, #disp]` lowering with `(scr, sa)` caching (`Instr`). -/
def armSetupIdxDispAddrScr (scr : List (Reg × BitVec 64)) (sa : Option (ScrAddr Reg))
    (zextIdx : Bool) (scale : Nat) (rb ri : XReg) (sc : AddrScale) (disp : Int64) :
    List Instr × AddrExpr × List (Reg × BitVec 64) × Option (ScrAddr Reg) :=
  let key : ScrAddr Reg := .idxShift zextIdx (.reg rb) (.reg ri) sc
  if disp == 0 && sa == some key then
    ([], armAtDisp .X16 0, scr, some key)
  else
    match (if disp == 0 then armMemExtendAmount scale sc else none) with
    | some amt => ([], armAtIdxExtScale zextIdx rb ri amt, scr, sa)
    | none =>
      if armFitsScaledOff scale disp then
        if sa == some key then ([], armAtDisp .X16 disp, scr, some key)
        else ([armAddIdxShiftI zextIdx .X16 rb ri sc], armAtDisp .X16 disp,
              armKillScr [.reg .X16] scr, some key)
      else
        match armMemExtendAmount scale sc, armAddSubImmI? false .W64 .X16 rb disp.toBitVec with
        | some amt, some addIns =>
          let key : ScrAddr Reg := .baseDisp (.reg rb) disp.toBitVec
          if sa == some key then ([], armAtIdxExtScale zextIdx .X16 ri amt, scr, some key)
          else ([addIns], armAtIdxExtScale zextIdx .X16 ri amt,
                armKillScr [.reg .X16] scr, some key)
        | _, _ => ([], atReg .X16, armKillScr [.reg .X16] scr, none)

/-- Shared `[rb, ri, lsl/uxtw #sh, #disp]` lowering using at most `.X16` (`Instr` builder). -/
def armSetupIdxDispIns (zextIdx : Bool) (scale : Nat) (rb ri : XReg)
    (sc : AddrScale) (disp : Int64) : List Instr × AddrExpr :=
  let r := armSetupIdxDispAddrScr [] none zextIdx scale rb ri sc disp
  (r.1, r.2.1)

/-- Split an out-of-range `scale`-aligned 64-bit displacement `disp` into a 4 KiB page-aligned
anchor `hi` (`±k * 4096`, `1 ≤ k ≤ 4095`, encodable by a single `ADD_e`/`SUB_e #k, lsl #12`)
plus a scaled unsigned offset `lo ∈ [0, 4095]` (`lo % scale = 0`) with `hi + lo = disp`. -/
def armPageAnchor? (scale : Nat) (disp : Int64) : Option (BitVec 64 × Int64) :=
  if scale == 0 then none
  else
    let d := disp.toBitVec
    let dn := d.toNat
    if Nat.blt 0 dn && Nat.blt dn 16777216 then
      let hiNat := (dn / 4096) * 4096
      let loNat := dn % 4096
      if Nat.blt 0 hiNat && loNat % scale == 0 then
        some (BitVec.ofNat 64 hiNat, Int64.ofNat loNat)
      else none
    else
      let nd := (-d).toNat
      if Nat.blt 0 nd && Nat.ble nd 16773120 then
        let hiNegNat := ((nd + 4095) / 4096) * 4096
        let loNat := hiNegNat - nd
        if loNat % scale == 0 then
          some (-(BitVec.ofNat 64 hiNegNat), Int64.ofNat loNat)
        else none
      else none

/-- Scratch-constant + scratch-address aware `armSetupAddr` (`Instr` builder). -/
def armSetupAddrScr2 (scr : List (Reg × BitVec 64)) (sa : Option (ScrAddr Reg)) (scale : Nat) :
    AddrArg Reg → List Instr × AddrExpr × List (Reg × BitVec 64) × Option (ScrAddr Reg)
  | .imm addr =>
    let (c, scr') := armMovImmScr scr .X16 addr
    (c, atReg .X16, scr', none)
  | .baseDisp (.reg rb) disp =>
    if disp == 0 then ([], atReg rb, scr, sa)
    else if armFitsScaledOff scale disp || armFitsUnscaledOff disp then
      ([], armAtDisp rb disp, scr, sa)
    else
      match armPageAnchor? scale disp with
      | some (hi, lo) =>
        match armAddSubImmI? false .W64 .X16 rb hi with
        | some addIns =>
          let key : ScrAddr Reg := .baseDisp (.reg rb) hi
          if sa == some key then ([], armAtDisp .X16 lo, scr, some key)
          else ([addIns], armAtDisp .X16 lo, armKillScr [.reg .X16] scr, some key)
        | none =>
          let (c, scr') := armMovImmScr scr .X16 disp.toBitVec
          (c, armAtIdx rb .X16, scr', none)
      | none =>
        let (c, scr') := armMovImmScr scr .X16 disp.toBitVec
        (c, armAtIdx rb .X16, scr', none)
  | .baseDisp .SP disp =>
    let setup :=
      if disp == 0 then [armIselMovToXI .X16 .SP]
      else if Nat.blt disp.toBitVec.toNat 4096 then
        [armIselInsI (w := .W64) (.ADD_e (.low (.reg .X16) .W64) (.low .SP .W64)
          (.imm { imm := .int64 disp, shift := .S0 }))]
      else
        armMovImmI .X16 disp.toBitVec ++
          [armIselInsI (w := .W64) (.ADD_e (.low (.reg .X16) .W64) (.low .SP .W64)
            (.ext { reg := ⟨.W64, zr .X16 .W64⟩, ext := { type := .UXTX, amount := .E0 } }))]
    (setup, atReg .X16, armKillScr [.reg .X16] scr, none)
  | .baseIdxDisp (.reg rb) (.reg ri) sc disp =>
    armSetupIdxDispAddrScr scr sa false scale rb ri sc disp
  | .baseIdxDisp .. => ([], atReg .X16, scr, sa)

/-- Scratch-constant aware `armSetupAddr` (`sa = none`). -/
def armSetupAddrScr (scr : List (Reg × BitVec 64)) (scale : Nat) (a : AddrArg Reg) :
    List Instr × AddrExpr × List (Reg × BitVec 64) :=
  let r := armSetupAddrScr2 scr none scale a
  (r.1, r.2.1, r.2.2.1)

/-- Scratch-constant + scratch-address aware `armSetupAddrZext` (`Instr` builder). -/
def armSetupAddrZextScr2 (scr : List (Reg × BitVec 64)) (sa : Option (ScrAddr Reg)) (scale : Nat)
    (base idx : Reg) (sc : AddrScale) (disp : Int64) :
    Option (List Instr × AddrExpr × List (Reg × BitVec 64) × Option (ScrAddr Reg)) :=
  match base, idx with
  | .reg rb, .reg ri =>
    if armAddrIdxValid scale sc disp then
      some (armSetupIdxDispAddrScr scr sa true scale rb ri sc disp)
    else none
  | _, _ => none

/-- Compute effective `AddrExpr` for `base + ((zext 32 64 idx) <<< sc.shift) + disp` (`Instr`). -/
def armSetupAddrZextIns (scale : Nat) (base idx : Reg) (sc : AddrScale) (disp : Int64) :
    Option (List Instr × AddrExpr) :=
  (armSetupAddrZextScr2 [] none scale base idx sc disp).map fun (c, e, _) => (c, e)

/-- Compute effective `AddrExpr` using scratch `.X16` only (`Instr` builder). -/
def armSetupAddrIns (scale : Nat) (a : AddrArg Reg) : List Instr × AddrExpr :=
  let r := armSetupAddrScr2 [] none scale a
  (r.1, r.2.1)

/-- Byte scale of a scalar memory access type, or `none` if unsupported. -/
def armMemScale : Ty → Option Nat
  | .bool | .bits 8 => some 1
  | .bits 16 => some 2
  | .bits 32 => some 4
  | .bits 64 => some 8
  | _ => none

/-- Single load `Instr` from effective address `addr` into `x_d`/`w_d` (selecting `LDUR*` for
unscaled signed offsets in `[-256, 255]`). -/
def armLoadDirI (t : Ty) (d : XReg) (addr : AddrExpr) : Option Instr :=
  match t with
  | .bool | .bits 8 =>
    match armUnscaledAddr? 1 addr with
    | some u => some (armIselInsI (.LDURB (zr d .W32) u))
    | none => some (armIselInsI (.LDRB (zr d .W32) addr))
  | .bits 16 =>
    match armUnscaledAddr? 2 addr with
    | some u => some (armIselInsI (.LDURH (zr d .W32) u))
    | none => some (armIselInsI (.LDRH (zr d .W32) addr))
  | .bits 32 =>
    match armUnscaledAddr? 4 addr with
    | some u => some (armIselInsI (w := .W32) (.LDUR (zr d .W32) u))
    | none => some (armIselInsI (w := .W32) (.LDR (zr d .W32) (.addr addr)))
  | .bits 64 =>
    match armUnscaledAddr? 8 addr with
    | some u => some (armIselInsI (w := .W64) (.LDUR (zr d .W64) u))
    | none => some (armIselInsI (w := .W64) (.LDR (zr d .W64) (.addr addr)))
  | _ => none

/-- Single store `Instr` from `x_s`/`w_s` (or `xzr`/`wzr`) to effective address `addr` (selecting
`STUR*` for unscaled signed offsets in `[-256, 255]`). -/
def armStoreDirI (t : Ty) (s : XRegOrXzr) (addr : AddrExpr) : Option Instr :=
  match t with
  | .bool | .bits 8 =>
    match armUnscaledAddr? 1 addr with
    | some u => some (armIselInsI (.STURB (.low s .W32) u))
    | none => some (armIselInsI (.STRB (.low s .W32) addr))
  | .bits 16 =>
    match armUnscaledAddr? 2 addr with
    | some u => some (armIselInsI (.STURH (.low s .W32) u))
    | none => some (armIselInsI (.STRH (.low s .W32) addr))
  | .bits 32 =>
    match armUnscaledAddr? 4 addr with
    | some u => some (armIselInsI (w := .W32) (.STUR (.low s .W32) u))
    | none => some (armIselInsI (w := .W32) (.STR (.low s .W32) addr))
  | .bits 64 =>
    match armUnscaledAddr? 8 addr with
    | some u => some (armIselInsI (w := .W64) (.STUR (.low s .W64) u))
    | none => some (armIselInsI (w := .W64) (.STR (.low s .W64) addr))
  | _ => none

/-- Address validity gate for AArch64 scalar loads/stores at byte access size `scale`. -/
def armAddrValid (scale : Nat) : AddrArg Reg → Bool
  | .baseIdxDisp (.reg _) (.reg _) sc disp => armAddrIdxValid scale sc disp
  | .baseIdxDisp .. => false
  | _ => true

/-- Single sign-extending load `Instr` (`ldrsb`/`ldrsh`/`ldrsw`, or `ldursb`/`ldursh`/`ldursw`
for unscaled signed offsets in `[-256, 255]`) into 64-bit `x_d`. -/
def armLoadSextDirI (m : Nat) (d : XReg) (addr : AddrExpr) : Option Instr :=
  match m with
  | 8 =>
    match armUnscaledAddr? 1 addr with
    | some u => some (armIselInsI (w := .W64) (.LDURSB (zr d .W64) u))
    | none => some (armIselInsI (w := .W64) (.LDRSB (zr d .W64) addr))
  | 16 =>
    match armUnscaledAddr? 2 addr with
    | some u => some (armIselInsI (w := .W64) (.LDURSH (zr d .W64) u))
    | none => some (armIselInsI (w := .W64) (.LDRSH (zr d .W64) addr))
  | 32 =>
    match armUnscaledAddr? 4 addr with
    | some u => some (armIselInsI (w := .W64) (.LDURSW (zr d .W64) u))
    | none => some (armIselInsI (w := .W64) (.LDRSW (zr d .W64) (.addr addr)))
  | _ => none

/-- Shared tail builder for `armLoadSextIns` and `armLoadSextZextIdxIns`. -/
def armLoadSextTailIns (m : Nat) (rd : Reg) (setup : List Instr) (addr : AddrExpr) :
    Option (List Instr × FlagMask) := do
  match rd with
  | .reg d =>
    let dir ← armLoadSextDirI m d addr
    some (setup ++ [dir], maskNone)
  | .SP =>
    let dir ← armLoadSextDirI m .X16 addr
    some (setup ++ [dir, armIselMovToSpI .X16], maskNone)

/-- Scratch-constant + scratch-address aware `armLoadSext` (`Instr` builder). -/
def armLoadSextAddrScrIns (scr : List (Reg × BitVec 64)) (sa : Option (ScrAddr Reg))
    (m n : Nat) (rd : Reg) (a : AddrArg Reg) :
    Option (List Instr × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg)) := do
  if !(m == 8 || m == 16 || m == 32) || !Nat.blt m n || !Nat.ble n 64 then none
  else
    let scale ← armMemScale (.bits m)
    if !armAddrValid scale a then none
    else
      let (setup, addr, scr1, sa1) := armSetupAddrScr2 scr sa scale a
      let (ci, cl) ← armLoadSextTailIns m rd setup addr
      let (scrOut, saOut) := match rd with
        | .reg _ => (scr1, sa1)
        | .SP => (armKillScr [.reg .X16] scr1, none)
      some (ci, cl, scrOut, saOut)

/-- Scratch-constant + scratch-address aware `armLoadSext`. -/
def armLoadSextAddrScr (scr : List (Reg × BitVec 64)) (sa : Option (ScrAddr Reg))
    (m n : Nat) (rd : Reg) (a : AddrArg Reg) :
    Option (List Directive × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg)) :=
  (armLoadSextAddrScrIns scr sa m n rd a).map fun (ci, cl, s', sa') => (emitClean ci, cl, s', sa')

/-- Scratch-constant + scratch-address aware `armLoadSextZextIdx` (`Instr` builder). -/
def armLoadSextZextIdxAddrScrIns (scr : List (Reg × BitVec 64)) (sa : Option (ScrAddr Reg))
    (m n : Nat) (rd base idx : Reg) (sc : AddrScale) (disp : Int64) :
    Option (List Instr × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg)) := do
  if !(m == 8 || m == 16 || m == 32) || !Nat.blt m n || !Nat.ble n 64 then none
  else
    let scale ← armMemScale (.bits m)
    let (setup, addr, scr1, sa1) ← armSetupAddrZextScr2 scr sa scale base idx sc disp
    let (ci, cl) ← armLoadSextTailIns m rd setup addr
    let (scrOut, saOut) := match rd with
      | .reg _ => (scr1, sa1)
      | .SP => (armKillScr [.reg .X16] scr1, none)
    some (ci, cl, scrOut, saOut)

/-- Scratch-constant + scratch-address aware `armLoadSextZextIdx`. -/
def armLoadSextZextIdxAddrScr (scr : List (Reg × BitVec 64)) (sa : Option (ScrAddr Reg))
    (m n : Nat) (rd base idx : Reg) (sc : AddrScale) (disp : Int64) :
    Option (List Directive × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg)) :=
  (armLoadSextZextIdxAddrScrIns scr sa m n rd base idx sc disp).map fun (ci, cl, s', sa') =>
    (emitClean ci, cl, s', sa')

/-- Fused sign-extending load of `m ∈ {8, 16, 32}` bits (`m < n ≤ 64`) from `a` into `rd`
(`Instr` builder). -/
def armLoadSextIns (m n : Nat) (rd : Reg) (a : AddrArg Reg) : Option (List Instr × FlagMask) :=
  (armLoadSextAddrScrIns [] none m n rd a).map fun (c, cl, _) => (c, cl)

/-- Fused sign-extending load (`ldrsb`/`ldrsh`/`ldrsw`) with `zext 32 64` scaled index (`Instr`). -/
def armLoadSextZextIdxIns (m n : Nat) (rd base idx : Reg) (sc : AddrScale) (disp : Int64) :
    Option (List Instr × FlagMask) :=
  (armLoadSextZextIdxAddrScrIns [] none m n rd base idx sc disp).map fun (c, cl, _) => (c, cl)

/-- Fused sign-extending load (`ldrsb`/`ldrsh`/`ldrsw`) into `rd`, preserving all flags. -/
def armLoadSext (m n : Nat) (rd : Reg) (a : AddrArg Reg) : Option (List Directive × FlagMask) :=
  emitCleanPair (armLoadSextIns m n rd a)

/-- Fused sign-extending load (`ldrsb`/`ldrsh`) with `zext 32 64` scaled index, preserving flags. -/
def armLoadSextZextIdx (m n : Nat) (rd base idx : Reg) (sc : AddrScale) (disp : Int64) :
    Option (List Directive × FlagMask) :=
  emitCleanPair (armLoadSextZextIdxIns m n rd base idx sc disp)

/-- Shared tail builder for `armLoadIns` and `armLoadZextIdxIns`. -/
def armLoadTailIns (t : Ty) (rd : Reg) (setup : List Instr) (addr : AddrExpr) :
    Option (List Instr × FlagMask) := do
  match rd with
  | .reg d =>
    let dir ← armLoadDirI t d addr
    some (setup ++ [dir], maskNone)
  | .SP =>
    let dir ← armLoadDirI t .X16 addr
    some (setup ++ [dir, armIselMovToSpI .X16], maskNone)

/-- Scratch-constant + scratch-address aware `armLoad` (`Instr` builder). -/
def armLoadAddrScrIns (scr : List (Reg × BitVec 64)) (sa : Option (ScrAddr Reg)) (t : Ty)
    (rd : Reg) (a : AddrArg Reg) :
    Option (List Instr × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg)) := do
  let scale ← armMemScale t
  if !armAddrValid scale a then none
  else
    let (setup, addr, scr1, sa1) := armSetupAddrScr2 scr sa scale a
    let (ci, cl) ← armLoadTailIns t rd setup addr
    let (scrOut, saOut) := match rd with
      | .reg _ => (scr1, sa1)
      | .SP => (armKillScr [.reg .X16] scr1, none)
    some (ci, cl, scrOut, saOut)

/-- Scratch-constant + scratch-address aware `armLoad`. -/
def armLoadAddrScr (scr : List (Reg × BitVec 64)) (sa : Option (ScrAddr Reg)) (t : Ty)
    (rd : Reg) (a : AddrArg Reg) :
    Option (List Directive × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg)) :=
  (armLoadAddrScrIns scr sa t rd a).map fun (ci, cl, s', sa') => (emitClean ci, cl, s', sa')

/-- Scratch-constant + scratch-address aware `armLoadZextIdx` (`Instr` builder). -/
def armLoadZextIdxAddrScrIns (scr : List (Reg × BitVec 64)) (sa : Option (ScrAddr Reg)) (t : Ty)
    (rd base idx : Reg) (sc : AddrScale) (disp : Int64) :
    Option (List Instr × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg)) := do
  let scale ← armMemScale t
  let (setup, addr, scr1, sa1) ← armSetupAddrZextScr2 scr sa scale base idx sc disp
  let (ci, cl) ← armLoadTailIns t rd setup addr
  let (scrOut, saOut) := match rd with
    | .reg _ => (scr1, sa1)
    | .SP => (armKillScr [.reg .X16] scr1, none)
  some (ci, cl, scrOut, saOut)

/-- Scratch-constant + scratch-address aware `armLoadZextIdx`. -/
def armLoadZextIdxAddrScr (scr : List (Reg × BitVec 64)) (sa : Option (ScrAddr Reg)) (t : Ty)
    (rd base idx : Reg) (sc : AddrScale) (disp : Int64) :
    Option (List Directive × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg)) :=
  (armLoadZextIdxAddrScrIns scr sa t rd base idx sc disp).map fun (ci, cl, s', sa') =>
    (emitClean ci, cl, s', sa')

/-- Scratch-aware `armLoad` (`Instr` builder). -/
def armLoadScrIns (scr : List (Reg × BitVec 64)) (t : Ty) (rd : Reg) (a : AddrArg Reg) :
    Option (List Instr × FlagMask × List (Reg × BitVec 64)) :=
  (armLoadAddrScrIns scr none t rd a).map fun (ci, cl, s', _) => (ci, cl, s')

/-- Scratch-aware `armLoad`. -/
def armLoadScr (scr : List (Reg × BitVec 64)) (t : Ty) (rd : Reg) (a : AddrArg Reg) :
    Option (List Directive × FlagMask × List (Reg × BitVec 64)) :=
  (armLoadScrIns scr t rd a).map fun (c, cl, scr') => (emitClean c, cl, scr')

/-- Scratch-aware `armLoadZextIdx` (`Instr` builder). -/
def armLoadZextIdxScrIns (scr : List (Reg × BitVec 64)) (t : Ty) (rd base idx : Reg)
    (sc : AddrScale) (disp : Int64) : Option (List Instr × FlagMask × List (Reg × BitVec 64)) :=
  (armLoadZextIdxAddrScrIns scr none t rd base idx sc disp).map fun (ci, cl, s', _) =>
    (ci, cl, s')

/-- Scratch-aware `armLoadZextIdx`. -/
def armLoadZextIdxScr (scr : List (Reg × BitVec 64)) (t : Ty) (rd base idx : Reg)
    (sc : AddrScale) (disp : Int64) :
    Option (List Directive × FlagMask × List (Reg × BitVec 64)) :=
  (armLoadZextIdxScrIns scr t rd base idx sc disp).map fun (c, cl, scr') => (emitClean c, cl, scr')

/-- Load scalar `t` from `a` into `rd` (`Instr` builder). -/
def armLoadIns (t : Ty) (rd : Reg) (a : AddrArg Reg) : Option (List Instr × FlagMask) :=
  (armLoadAddrScrIns [] none t rd a).map fun (ci, cl, _) => (ci, cl)

/-- Load scalar `t` from `base + ((zext 32 64 idx) <<< sc.shift) + disp` (`Instr` builder). -/
def armLoadZextIdxIns (t : Ty) (rd base idx : Reg) (sc : AddrScale) (disp : Int64) :
    Option (List Instr × FlagMask) :=
  (armLoadZextIdxAddrScrIns [] none t rd base idx sc disp).map fun (ci, cl, _) => (ci, cl)

/-- Load scalar `t` from `a` into `rd` (handling `.SP` base/destination), preserving all flags. -/
def armLoad (t : Ty) (rd : Reg) (a : AddrArg Reg) : Option (List Directive × FlagMask) :=
  emitCleanPair (armLoadIns t rd a)

/-- Load scalar `t` from `base + ((zext 32 64 idx) <<< sc.shift) + disp`, preserving flags. -/
def armLoadZextIdx (t : Ty) (rd base idx : Reg) (sc : AddrScale) (disp : Int64) :
    Option (List Directive × FlagMask) :=
  emitCleanPair (armLoadZextIdxIns t rd base idx sc disp)

/-- Scratch-aware `armStoreValInIns`, reusing `.X17` across consecutive constant stores. -/
def armStoreValInScr (scr : List (Reg × BitVec 64)) :
    (t : Ty) → PArg Reg Empty ArmCond t → Option (List Instr × XRegOrXzr × List (Reg × BitVec 64))
  | .bool, .gpr (.reg r) => some ([], .reg r, scr)
  | .bool, .gpr .SP => some ([armIselMovToXI .X17 .SP], .reg .X17, armKillScr [.reg .X17] scr)
  | .bool, .imm false => some ([], .XZR, scr)
  | .bool, .imm true =>
    let (c, scr') := armMovImmScr scr .X17 1#64
    some (c, .reg .X17, scr')
  | .bool, .flag c => some ([armCset64I .X17 c], .reg .X17, armKillScr [.reg .X17] scr)
  | .bits _, .gpr (.reg r) => some ([], .reg r, scr)
  | .bits _, .gpr .SP => some ([armIselMovToXI .X17 .SP], .reg .X17, armKillScr [.reg .X17] scr)
  | .bits n, .imm c =>
    if c == 0#n then some ([], .XZR, scr)
    else
      let (ci, scr') := armMovImmScr scr .X17 (c.setWidth 64)
      some (ci, .reg .X17, scr')
  | _, _ => none

/-- Materialize stored operand `pa` into `.X17` (or return its `XReg`/`.XZR`) (`Instr` builder). -/
def armStoreValInIns (t : Ty) (pa : PArg Reg Empty ArmCond t) : Option (List Instr × XRegOrXzr) :=
  (armStoreValInScr [] t pa).map fun (c, rx, _) => (c, rx)

/-- Scratch-constant + scratch-address aware `armStore` (`Instr` builder). -/
def armStoreAddrScrIns (scr : List (Reg × BitVec 64)) (sa : Option (ScrAddr Reg)) (t : Ty)
    (pa : PArg Reg Empty ArmCond t) (a : AddrArg Reg) :
    Option (List Instr × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg)) := do
  let scale ← armMemScale t
  if !armAddrValid scale a then none
  else
    let (valSetup, rx, scr1) ← armStoreValInScr scr t pa
    let (addrSetup, addr, scr2, sa2) := armSetupAddrScr2 scr1 sa scale a
    let dir ← armStoreDirI t rx addr
    some (valSetup ++ addrSetup ++ [dir], maskNone, scr2, sa2)

/-- Scratch-constant + scratch-address aware `armStore`. -/
def armStoreAddrScr (scr : List (Reg × BitVec 64)) (sa : Option (ScrAddr Reg)) (t : Ty)
    (pa : PArg Reg Empty ArmCond t) (a : AddrArg Reg) :
    Option (List Directive × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg)) :=
  (armStoreAddrScrIns scr sa t pa a).map fun (c, cl, s', sa') => (emitClean c, cl, s', sa')

/-- Scratch-constant + scratch-address aware `armStoreZextIdx` (`Instr` builder). -/
def armStoreZextIdxAddrScrIns (scr : List (Reg × BitVec 64)) (sa : Option (ScrAddr Reg)) (t : Ty)
    (pa : PArg Reg Empty ArmCond t) (base idx : Reg) (sc : AddrScale) (disp : Int64) :
    Option (List Instr × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg)) := do
  let scale ← armMemScale t
  let (addrSetup, addr, scr1, sa1) ← armSetupAddrZextScr2 scr sa scale base idx sc disp
  let (valSetup, rx, scr2) ← armStoreValInScr scr1 t pa
  let dir ← armStoreDirI t rx addr
  some (valSetup ++ addrSetup ++ [dir], maskNone, scr2, sa1)

/-- Scratch-constant + scratch-address aware `armStoreZextIdx`. -/
def armStoreZextIdxAddrScr (scr : List (Reg × BitVec 64)) (sa : Option (ScrAddr Reg)) (t : Ty)
    (pa : PArg Reg Empty ArmCond t) (base idx : Reg) (sc : AddrScale) (disp : Int64) :
    Option (List Directive × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg)) :=
  (armStoreZextIdxAddrScrIns scr sa t pa base idx sc disp).map fun (c, cl, s', sa') =>
    (emitClean c, cl, s', sa')

/-- Scratch-aware `armStore` (`Instr` builder). -/
def armStoreScrIns (scr : List (Reg × BitVec 64)) (t : Ty) (pa : PArg Reg Empty ArmCond t)
    (a : AddrArg Reg) : Option (List Instr × FlagMask × List (Reg × BitVec 64)) :=
  (armStoreAddrScrIns scr none t pa a).map fun (c, cl, s', _) => (c, cl, s')

/-- Scratch-aware `armStore` returning clean directives, flags, and updated scratch cache. -/
def armStoreScr (scr : List (Reg × BitVec 64)) (t : Ty) (pa : PArg Reg Empty ArmCond t)
    (a : AddrArg Reg) : Option (List Directive × FlagMask × List (Reg × BitVec 64)) :=
  (armStoreScrIns scr t pa a).map fun (c, cl, scr') => (emitClean c, cl, scr')

/-- Scratch-aware `armStoreZextIdx` (`Instr` builder). -/
def armStoreZextIdxScrIns (scr : List (Reg × BitVec 64)) (t : Ty) (pa : PArg Reg Empty ArmCond t)
    (base idx : Reg) (sc : AddrScale) (disp : Int64) :
    Option (List Instr × FlagMask × List (Reg × BitVec 64)) :=
  (armStoreZextIdxAddrScrIns scr none t pa base idx sc disp).map fun (c, cl, s', _) => (c, cl, s')

/-- Scratch-aware `armStoreZextIdx`. -/
def armStoreZextIdxScr (scr : List (Reg × BitVec 64)) (t : Ty) (pa : PArg Reg Empty ArmCond t)
    (base idx : Reg) (sc : AddrScale) (disp : Int64) :
    Option (List Directive × FlagMask × List (Reg × BitVec 64)) :=
  (armStoreZextIdxScrIns scr t pa base idx sc disp).map fun (c, cl, scr') => (emitClean c, cl, scr')

/-- Store scalar `pa` of type `t` to `a` (`Instr` builder). -/
def armStoreIns (t : Ty) (pa : PArg Reg Empty ArmCond t) (a : AddrArg Reg) :
    Option (List Instr × FlagMask) :=
  (armStoreAddrScrIns [] none t pa a).map fun (c, cl, _) => (c, cl)

/-- Store scalar `pa` to `base + ((zext 32 64 idx) <<< sc.shift) + disp` (`Instr` builder). -/
def armStoreZextIdxIns (t : Ty) (pa : PArg Reg Empty ArmCond t) (base idx : Reg)
    (sc : AddrScale) (disp : Int64) : Option (List Instr × FlagMask) :=
  (armStoreZextIdxAddrScrIns [] none t pa base idx sc disp).map fun (c, cl, _) => (c, cl)

/-- Store scalar `pa` of type `t` to `a`, preserving all flags. -/
def armStore (t : Ty) (pa : PArg Reg Empty ArmCond t) (a : AddrArg Reg) :
    Option (List Directive × FlagMask) :=
  emitCleanPair (armStoreIns t pa a)

/-- Store scalar `pa` to `base + ((zext 32 64 idx) <<< sc.shift) + disp`, preserving flags. -/
def armStoreZextIdx (t : Ty) (pa : PArg Reg Empty ArmCond t) (base idx : Reg)
    (sc : AddrScale) (disp : Int64) : Option (List Directive × FlagMask) :=
  emitCleanPair (armStoreZextIdxIns t pa base idx sc disp)

/-! ## 3. Scalar `armOp` helpers (`[8, 16, 32, 64]`, `bswap`, `[32, 64]` bit/carry/mulw/fsh) -/

/-- Extend low `n` bits (`8` or `16`) into `.W32` (`UBFM` or `SBFM`) (`Instr`). -/
abbrev armExt32I (signed : Bool) (n : Nat) (d s : XReg) : Instr :=
  if signed then armIselInsI (.SBFM (zr d .W32) (zr s .W32) 0 (n - 1))
  else armIselInsI (.UBFM (zr d .W32) (zr s .W32) 0 (n - 1))

/-- Extend low `n` bits (`8` or `16`) into `.W32` (`UBFM` or `SBFM`). -/
abbrev armExt32 (signed : Bool) (n : Nat) (d s : XReg) : Directive :=
  .instr (armExt32I signed n d s)

/-- Shared builder for boolean `.and`/`.or` into GP register `d` (`Instr` builder). -/
def armBoolAndOrIns (isOr : Bool) (pa pb : PArg Reg Empty ArmCond .bool) (d : XReg) :
    Option (List Instr × FlagMask) :=
  let binBool (op : Operation .W32) := armIselInsI op
  let andOrFlagGpr (c : ArmCond) (r : XReg) : List Instr :=
    if isOr then [binBool (.CSINC (zr d .W32) (zr r .W32) (xzr .W32) (armNegCond c).toKraken)]
    else [binBool (.CSEL (zr d .W32) (zr r .W32) (xzr .W32) c.toKraken)]
  let andOrFlags (c1 c2 : ArmCond) : List Instr :=
    if c1 == c2 then [armCset64I d c1]
    else if c1 == armNegCond c2 then armMovImmI d (BitVec.ofNat 64 isOr.toNat)
    else armCset64I .X16 c1 :: andOrFlagGpr c2 .X16
  let fallback : Option (List Instr × FlagMask) := do
    let (ca, ra) ← armBoolArgInIns .X16 pa
    let (cb, rb) ← armBoolArgInIns .X17 pb
    let insDir := if isOr then binBool (.ORR_s (zr d .W32) (zr ra .W32) (sh rb))
      else binBool (.AND_s (zr d .W32) (zr ra .W32) (sh rb))
    some (ca ++ cb ++ [insDir], maskNone)
  match pa with
  | .gpr (.reg r) =>
    match pb with
    | .flag c => some (andOrFlagGpr c r, maskNone)
    | .imm b =>
      if b == isOr then some (armMovImmI d (BitVec.ofNat 64 isOr.toNat), maskNone)
      else some ([binBool (.ORR_s (zr d .W32) (xzr .W32) (sh r))], maskNone)
    | _ => fallback
  | .flag c1 =>
    match pb with
    | .gpr (.reg r) => some (andOrFlagGpr c1 r, maskNone)
    | .flag c2 => some (andOrFlags c1 c2, maskNone)
    | .imm b =>
      if b == isOr then some (armMovImmI d (BitVec.ofNat 64 isOr.toNat), maskNone)
      else some ([armCset64I d c1], maskNone)
    | _ => fallback
  | .imm b =>
    match pb with
    | .gpr (.reg r) =>
      if b == isOr then some (armMovImmI d (BitVec.ofNat 64 isOr.toNat), maskNone)
      else some ([binBool (.ORR_s (zr d .W32) (xzr .W32) (sh r))], maskNone)
    | .flag c =>
      if b == isOr then some (armMovImmI d (BitVec.ofNat 64 isOr.toNat), maskNone)
      else some ([armCset64I d c], maskNone)
    | _ => fallback
  | _ => fallback

/-- Builder for boolean `.xor` into GP register `d` (`Instr` builder). -/
def armBoolXorIns (pa pb : PArg Reg Empty ArmCond .bool) (d : XReg) :
    Option (List Instr × FlagMask) :=
  let binBool (op : Operation .W32) := armIselInsI op
  let xorRegImm (r : XReg) (b : Bool) : List Instr :=
    if b then [binBool (.EOR_i (.low (.reg d) .W32) (zr r .W32) (.int64 1))]
    else [binBool (.ORR_s (zr d .W32) (xzr .W32) (sh r))]
  let fallback : Option (List Instr × FlagMask) := do
    let (ca, ra) ← armBoolArgInIns .X16 pa
    let (cb, rb) ← armBoolArgInIns .X17 pb
    some (ca ++ cb ++ [binBool (.EOR_s (zr d .W32) (zr ra .W32) (sh rb))], maskNone)
  match pa with
  | .gpr (.reg r) => match pb with | .imm b => some (xorRegImm r b, maskNone) | _ => fallback
  | .flag c => match pb with
    | .imm b => some ([armCset64I d (if b then armNegCond c else c)], maskNone)
    | _ => fallback
  | .imm b => match pb with
    | .gpr (.reg r) => some (xorRegImm r b, maskNone)
    | .flag c => some ([armCset64I d (if b then armNegCond c else c)], maskNone)
    | _ => fallback
  | _ => fallback

/-- Emit boolean `copy`, `and`, `or`, `xor`, or `not` into GP register `d` (`Instr` builder). -/
def armBoolOpIns {sig : List Ty} (code : OpCode sig [.bool])
    (pas : Tup (PArg Reg Empty ArmCond) sig) (d : XReg) : Option (List Instr × FlagMask) :=
  let binBool (op : Operation .W32) := armIselInsI op
  match code with
  | .copy .bool => match pas.1 with
    | .gpr (.reg r) => some ([binBool (.ORR_s (zr d .W32) (xzr .W32) (sh r))], maskNone)
    | .imm b => some (armMovImmI d (BitVec.ofNat 64 b.toNat), maskNone)
    | .flag c => some ([armCset64I d c], maskNone)
    | _ => none
  | .not .bool => match pas.1 with
    | .imm b => some (armMovImmI d (BitVec.ofNat 64 (!b).toNat), maskNone)
    | .flag c => some ([armCset64I d (armNegCond c)], maskNone)
    | .gpr (.reg r) =>
      some ([binBool (.EOR_i (.low (.reg d) .W32) (zr r .W32) (.int64 1))], maskNone)
    | _ => none
  | .and .bool => armBoolAndOrIns false pas.1 pas.2.1 d
  | .or .bool => armBoolAndOrIns true pas.1 pas.2.1 d
  | .xor .bool => armBoolXorIns pas.1 pas.2.1 d
  | _ => none

/-- Copy `n`-bit value (`n ∈ {8, 16, 32, 64}`) from `pa` into GP register `d` (`Instr` builder). -/
def armCopyBitsIns (n : Nat) (pa : PArg Reg Empty ArmCond (.bits n)) (d : XReg) :
    Option (List Instr × FlagMask) :=
  let w := armWidthOf n
  match pa with
  | .gpr (.reg r) => some ([armIselInsI (.ORR_s (zr d w) (xzr w) (sh r))], maskNone)
  | .gpr .SP => none
  | .imm c => some (armMovImmI d (c.setWidth 64), maskNone)

/-- Zero-extension `zext m n` (`Instr` builder). -/
def armZextOpIns (m n : Nat) (pa : PArg Reg Empty ArmCond (.bits m)) (d : XReg) :
    Option (List Instr × FlagMask) :=
  if !([8, 16, 32, 64].contains m && [8, 16, 32, 64].contains n && Nat.ble m n) then none
  else match pa with
    | .imm c => some (armMovImmI d ((c.setWidth n).setWidth 64), maskNone)
    | .gpr .SP => none
    | .gpr (.reg r) =>
      if m == 8 then some ([armIselInsI (.UBFM (zr d .W64) (zr r .W64) 0 7)], maskNone)
      else if m == 16 then some ([armIselInsI (.UBFM (zr d .W64) (zr r .W64) 0 15)], maskNone)
      else if m == 32 then some ([armIselInsI (.ORR_s (zr d .W32) (xzr .W32) (sh r))], maskNone)
      else some ([armIselInsI (.ORR_s (zr d .W64) (xzr .W64) (sh r))], maskNone)

/-- Sign-extension `sext m n` (`Instr` builder). -/
def armSextOpIns (m n : Nat) (pa : PArg Reg Empty ArmCond (.bits m)) (d : XReg) :
    Option (List Instr × FlagMask) :=
  if !([8, 16, 32, 64].contains m && [8, 16, 32, 64].contains n && Nat.ble m n) then none
  else match pa with
    | .imm c => some (armMovImmI d ((c.signExtend n).setWidth 64), maskNone)
    | .gpr .SP => none
    | .gpr (.reg r) =>
      let w := armWidthOf n
      if m == 8 then some ([armIselInsI (.SBFM (zr d w) (zr r w) 0 7)], maskNone)
      else if m == 16 then some ([armIselInsI (.SBFM (zr d w) (zr r w) 0 15)], maskNone)
      else if m == 32 then some ([armIselInsI (.SBFM (zr d w) (zr r w) 0 31)], maskNone)
      else some ([armIselInsI (.ORR_s (zr d .W64) (xzr .W64) (sh r))], maskNone)

/-- Truncation `trunc m n` (`Instr` builder). -/
def armTruncOpIns (m n : Nat) (pa : PArg Reg Empty ArmCond (.bits m)) (d : XReg) :
    Option (List Instr × FlagMask) :=
  if !([8, 16, 32, 64].contains m && [8, 16, 32, 64].contains n && Nat.ble n m) then none
  else match pa with
    | .imm c => some (armMovImmI d ((c.setWidth n).setWidth 64), maskNone)
    | .gpr .SP => none
    | .gpr (.reg r) =>
      let w := armWidthOf n
      some ([armIselInsI (.ORR_s (zr d w) (xzr w) (sh r))], maskNone)

/-- Materialize `.bool` operand as `0/1` in `n`-bit register `d` (`Instr` builder). -/
def armOfBoolOpIns (n : Nat) (pa : PArg Reg Empty ArmCond .bool) (d : XReg) :
    Option (List Instr × FlagMask) :=
  if ![8, 16, 32, 64].contains n then none
  else match pa with
    | .gpr (.reg r) => some ([armIselInsI (.UBFM (zr d .W64) (zr r .W64) 0 7)], maskNone)
    | .gpr .SP => none
    | .imm b => some (armMovImmI d (BitVec.ofNat 64 b.toNat), maskNone)
    | .flag c => some ([armCset64I d c], maskNone)

/-- Wrapping binary ALU ops (`add`, `sub`, `mul`, `and`, `or`, `xor`) at `[8, 16, 32, 64]`. -/
inductive ArmBinK | add | sub | mul | and | or | xor

abbrev armBinDirI (k : ArmBinK) (w : RegWidth) (d ra rb : XReg) : Instr :=
  match k with
  | .add => armIselInsI (.ADD_s (zr d w) (zr ra w) (sh rb))
  | .sub => armIselInsI (.SUB_s (zr d w) (zr ra w) (sh rb))
  | .mul => armIselInsI (.MADD (zr d w) (zr ra w) (zr rb w) (xzr w))
  | .and => armIselInsI (.AND_s (zr d w) (zr ra w) (sh rb))
  | .or => armIselInsI (.ORR_s (zr d w) (zr ra w) (sh rb))
  | .xor => armIselInsI (.EOR_s (zr d w) (zr ra w) (sh rb))

abbrev armBinDir (k : ArmBinK) (w : RegWidth) (d ra rb : XReg) : Directive :=
  .instr (armBinDirI k w d ra rb)

abbrev armLogicImmDirI (k : ArmBinK) (w : RegWidth) (d ra : XReg) (imm : Int64) : Option Instr :=
  match k with
  | .and => some (armIselInsI (.AND_i (.low (.reg d) w) (zr ra w) (.int64 imm)))
  | .or => some (armIselInsI (.ORR_i (.low (.reg d) w) (zr ra w) (.int64 imm)))
  | .xor => some (armIselInsI (.EOR_i (.low (.reg d) w) (zr ra w) (.int64 imm)))
  | _ => none

/-- Shift amount `k < n` if `c == 1#n <<< k`. -/
def armPow2Shift? {n : Nat} (c : BitVec n) : Option Nat :=
  (List.range n).find? fun k => c == 1#n <<< k

/-- Shift amount `1 ≤ k < n` if `c == (1#n <<< k) + 1#n`. -/
def armPow2Plus1Shift? {n : Nat} (c : BitVec n) : Option Nat :=
  (List.range n).tail.find? fun k => c == (1#n <<< k) + 1#n

/-- Shift amount `1 ≤ k < n` if `c == -(1#n <<< k)` (lowering `r * (-2^k)` to 1-insn `SUB_s`). -/
def armMulNegPow2? {n : Nat} (c : BitVec n) : Option Nat :=
  (List.range n).tail.find? fun k => c == -(1#n <<< k)

/-- Shift amount `1 ≤ k < n` if `c == 1#n - (1#n <<< k)` (lowering `r * (1 - 2^k)` to 1-insn
`SUB_s rd, r, r, lsl #k`). -/
def armMulOneMinusPow2? {n : Nat} (c : BitVec n) : Option Nat :=
  (List.range n).tail.find? fun k => c == 1#n - (1#n <<< k)

/-- Shift amount `2 ≤ k < n` if `c == (1#n <<< k) - 1#n` (lowering `r * (2^k - 1)` to 2-insn
`SUB_s + NEG`, avoiding `MOV + MADD` latency and `.X17` clobber). -/
def armMulPow2Minus1? {n : Nat} (c : BitVec n) : Option Nat :=
  (List.range n).tail.find? fun k => Nat.ble 2 k && c == (1#n <<< k) - 1#n

/-- Shift-add pair `(kAdd, kShl)` (`1 ≤ kAdd`, `1 ≤ kShl`, `kAdd + kShl < n`) for any popcount-2
even multiplier `c == ((1#n <<< kAdd) + 1#n) <<< kShl` (e.g. `6, 10, 12, 18, 20, 24, 36, 40, 48`),
lowering `r * c` to `add d, r, r, lsl #kAdd; lsl d, d, #kShl` with zero scratch clobber. -/
def armMulShiftAdd? {n : Nat} (c : BitVec n) : Option (Nat × Nat) :=
  if c == 0#n then none
  else
    match (List.range n).find? fun k => c.getLsbD k with
    | some kShl =>
      if kShl == 0 then none
      else
        match armPow2Plus1Shift? (c >>> kShl) with
        | some kAdd =>
          if Nat.blt (kAdd + kShl) n && ((((1#n <<< kAdd) + 1#n) <<< kShl) == c) then
            some (kAdd, kShl)
          else none
        | none => none
    | none => none

/-- Scratch-aware `armMulRegImmIns` avoiding `MADD` for `0`, `-1`, `±2^k`, `2^k ± 1`, `1 - 2^k`,
and popcount-2 shift-add constants `((1 <<< kAdd) + 1) <<< kShl`. -/
def armMulRegImmScrIns (scr : List (Reg × BitVec 64)) {n : Nat} (w : RegWidth) (d r : XReg)
    (imm : BitVec n) : List Instr × List (Reg × BitVec 64) :=
  if imm == 0#n then (armMovImmI d 0#64, scr)
  else if imm == ~~~0#n then ([armIselInsI (.SUB_s (zr d w) (xzr w) (sh r))], scr)
  else match armPow2Shift? imm with
    | some k =>
      let ins := if k == 0 then armIselInsI (.ORR_s (zr d w) (xzr w) (sh r))
        else armIselInsI (.UBFM (zr d w) (zr r w) ((w.bits - k) % w.bits) (w.bits - 1 - k))
      ([ins], scr)
    | none => match armPow2Plus1Shift? imm with
      | some k =>
        ([armIselInsI (.ADD_s (zr d w) (zr r w)
            { reg := zr r w, amount := Int64.ofNat k, shift := .LSL })], scr)
      | none => match armMulNegPow2? imm with
        | some k =>
          ([armIselInsI (.SUB_s (zr d w) (xzr w)
              { reg := zr r w, amount := Int64.ofNat k, shift := .LSL })], scr)
        | none => match armMulOneMinusPow2? imm with
          | some k =>
            ([armIselInsI (.SUB_s (zr d w) (zr r w)
                { reg := zr r w, amount := Int64.ofNat k, shift := .LSL })], scr)
          | none => match armMulShiftAdd? imm with
            | some (kAdd, kShl) =>
              ([armIselInsI (.ADD_s (zr d w) (zr r w)
                  { reg := zr r w, amount := Int64.ofNat kAdd, shift := .LSL }),
                armIselInsI (.UBFM (zr d w) (zr d w)
                  ((w.bits - kShl) % w.bits) (w.bits - 1 - kShl))], scr)
            | none => match armMulPow2Minus1? imm with
              | some k =>
                ([armIselInsI (.SUB_s (zr d w) (zr r w)
                    { reg := zr r w, amount := Int64.ofNat k, shift := .LSL }),
                  armIselInsI (.SUB_s (zr d w) (xzr w) (sh d))], scr)
              | none =>
                let (ci, scr') := armMovImmScr scr .X17 (imm.setWidth 64)
                (ci ++ [armBinDirI .mul w d r .X17], scr')

def armMulRegImmIns {n : Nat} (w : RegWidth) (d r : XReg) (imm : BitVec n) : List Instr :=
  (armMulRegImmScrIns [] w d r imm).1

/-- Scratch-aware `armBinOpIns`. -/
def armBinOpScrIns (scr : List (Reg × BitVec 64)) (k : ArmBinK) (n : Nat)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg) :
    Option (List Instr × FlagMask × List (Reg × BitVec 64)) := do
  if ![8, 16, 32, 64].contains n then none
  else
    let w := armWidthOf n
    match k, pa, pb with
    | .add, .gpr (.reg ra), .imm cb =>
      match armAddSubImmI? false w d ra cb with
      | some dir => some ([dir], maskNone, scr)
      | none =>
        let (cb', rb, scr') ← armArgInScr scr .X17 pb
        some (cb' ++ [armBinDirI k w d ra rb], maskNone, scr')
    | .add, .imm ca, .gpr (.reg rb) =>
      match armAddSubImmI? false w d rb ca with
      | some dir => some ([dir], maskNone, scr)
      | none =>
        let (ca', ra, scr') ← armArgInScr scr .X16 pa
        some (ca' ++ [armBinDirI k w d ra rb], maskNone, scr')
    | .sub, .gpr (.reg ra), .imm cb =>
      match armAddSubImmI? true w d ra cb with
      | some dir => some ([dir], maskNone, scr)
      | none =>
        let (cb', rb, scr') ← armArgInScr scr .X17 pb
        some (cb' ++ [armBinDirI k w d ra rb], maskNone, scr')
    | .sub, .imm ca, .gpr (.reg rb) =>
      if ca == 0#n then
        some ([armIselInsI (.SUB_s (zr d w) (xzr w) (sh rb))], maskNone, scr)
      else if ca == ~~~0#n then
        some ([armIselInsI (.ORN_s (zr d w) (xzr w) (sh rb))], maskNone, scr)
      else
        let (ca', ra, scr') ← armArgInScr scr .X16 pa
        some (ca' ++ [armBinDirI k w d ra rb], maskNone, scr')
    | .mul, .gpr (.reg ra), .imm cb =>
      let (ci, scr') := armMulRegImmScrIns scr w d ra cb
      some (ci, maskNone, scr')
    | .mul, .imm ca, .gpr (.reg rb) =>
      let (ci, scr') := armMulRegImmScrIns scr w d rb ca
      some (ci, maskNone, scr')
    | .and, .gpr (.reg ra), .imm cb
    | .or, .gpr (.reg ra), .imm cb
    | .xor, .gpr (.reg ra), .imm cb =>
      let c64 := cb.setWidth 64
      if cb == 0#n then
        match k with
        | .and => some (armMovImmI d 0#64, maskNone, scr)
        | _ => some ([armIselInsI (.ORR_s (zr d w) (xzr w) (sh ra))], maskNone, scr)
      else if cb == ~~~0#n then
        match k with
        | .and => some ([armIselInsI (.ORR_s (zr d w) (xzr w) (sh ra))], maskNone, scr)
        | .or => some (armMovImmI d c64, maskNone, scr)
        | _ => some ([armIselInsI (.ORN_s (zr d w) (xzr w) (sh ra))], maskNone, scr)
      else if armIsValidLogicalImm w c64 then
        let dir ← armLogicImmDirI k w d ra (Int64.ofBitVec c64)
        some ([dir], maskNone, scr)
      else if (n == 8 || n == 16) && armIsValidLogicalImm .W32 (cb.signExtend 64) then
        let dir ← armLogicImmDirI k .W32 d ra (Int64.ofBitVec (cb.signExtend 64))
        some ([dir], maskNone, scr)
      else if (n == 8 || n == 16) &&
          armIsValidLogicalImm .W32 (BitVec.ofNat 64 (armRepeatElement cb.toNat 32 n)) then
        let dir ← armLogicImmDirI k .W32 d ra
          (Int64.ofBitVec (BitVec.ofNat 64 (armRepeatElement cb.toNat 32 n)))
        some ([dir], maskNone, scr)
      else
        let (cb', rb, scr') ← armArgInScr scr .X17 pb
        some (cb' ++ [armBinDirI k w d ra rb], maskNone, scr')
    | .and, .imm ca, .gpr (.reg rb)
    | .or, .imm ca, .gpr (.reg rb)
    | .xor, .imm ca, .gpr (.reg rb) =>
      let c64 := ca.setWidth 64
      if ca == 0#n then
        match k with
        | .and => some (armMovImmI d 0#64, maskNone, scr)
        | _ => some ([armIselInsI (.ORR_s (zr d w) (xzr w) (sh rb))], maskNone, scr)
      else if ca == ~~~0#n then
        match k with
        | .and => some ([armIselInsI (.ORR_s (zr d w) (xzr w) (sh rb))], maskNone, scr)
        | .or => some (armMovImmI d c64, maskNone, scr)
        | _ => some ([armIselInsI (.ORN_s (zr d w) (xzr w) (sh rb))], maskNone, scr)
      else if armIsValidLogicalImm w c64 then
        let dir ← armLogicImmDirI k w d rb (Int64.ofBitVec c64)
        some ([dir], maskNone, scr)
      else if (n == 8 || n == 16) && armIsValidLogicalImm .W32 (ca.signExtend 64) then
        let dir ← armLogicImmDirI k .W32 d rb (Int64.ofBitVec (ca.signExtend 64))
        some ([dir], maskNone, scr)
      else if (n == 8 || n == 16) &&
          armIsValidLogicalImm .W32 (BitVec.ofNat 64 (armRepeatElement ca.toNat 32 n)) then
        let dir ← armLogicImmDirI k .W32 d rb
          (Int64.ofBitVec (BitVec.ofNat 64 (armRepeatElement ca.toNat 32 n)))
        some ([dir], maskNone, scr)
      else
        let (ca', ra, scr') ← armArgInScr scr .X16 pa
        some (ca' ++ [armBinDirI k w d ra rb], maskNone, scr')
    | _, _, _ =>
      let (ca, ra, scr1) ← armArgInScr scr .X16 pa
      let (cb, rb, scr2) ← armArgInScr scr1 .X17 pb
      some (ca ++ cb ++ [armBinDirI k w d ra rb], maskNone, scr2)

def armBinOpIns (k : ArmBinK) (n : Nat) (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg) :
    Option (List Instr × FlagMask) :=
  (armBinOpScrIns [] k n pa pb d).map fun (c, cl, _) => (c, cl)

/-- Shifts (`shl`, `lshr`, `ashr`) at `[8, 16, 32, 64]`. -/
inductive ArmShiftK | shl | lshr | ashr

def armShiftOpIns (k : ArmShiftK) (n : Nat) (pa pb : PArg Reg Empty ArmCond (.bits n))
    (d : XReg) : Option (List Instr × FlagMask) := do
  if ![8, 16, 32, 64].contains n then none
  else if n == 32 || n == 64 then
    let w := armWidthOf n
    match pa, pb with
    | .gpr (.reg ra), .imm cb =>
      let amt := cb.toNat % n
      let dir :=
        if amt == 0 then armIselInsI (.ORR_s (zr d w) (xzr w) (sh ra))
        else match k with
          | .shl =>
            armIselInsI (.UBFM (zr d w) (zr ra w) ((w.bits - amt) % w.bits) (w.bits - 1 - amt))
          | .lshr => armIselInsI (.UBFM (zr d w) (zr ra w) amt (w.bits - 1))
          | .ashr => armIselInsI (.SBFM (zr d w) (zr ra w) amt (w.bits - 1))
      some ([dir], maskNone)
    | _, _ =>
      let (ca, ra) ← armArgInIns .X16 pa
      let (cb, rb) ← armArgInIns .X17 pb
      let dir := match k with
        | .shl => armIselInsI (.LSLV (zr d w) (zr ra w) (zr rb w))
        | .lshr => armIselInsI (.LSRV (zr d w) (zr ra w) (zr rb w))
        | .ashr => armIselInsI (.ASRV (zr d w) (zr ra w) (zr rb w))
      some (ca ++ cb ++ [dir], maskNone)
  else
    match pa, pb with
    | .gpr (.reg ra), .imm cb =>
      let amt := cb.toNat % n
      let dir := match k with
        | .shl =>
          if amt == 0 then armIselInsI (.ORR_s (zr d .W32) (xzr .W32) (sh ra))
          else armIselInsI (.UBFM (zr d .W32) (zr ra .W32) (32 - amt) (31 - amt))
        | .lshr => armIselInsI (.UBFM (zr d .W32) (zr ra .W32) amt (n - 1))
        | .ashr => armIselInsI (.SBFM (zr d .W32) (zr ra .W32) amt (n - 1))
      some ([dir], maskNone)
    | _, _ =>
      let (ca, ra) ← armArgInIns .X16 pa
      let (cb, rb) ← armArgInIns .X17 pb
      let prepA : List Instr := match k with
        | .shl => []
        | .lshr => [armExt32I false n .X16 ra]
        | .ashr => [armExt32I true n .X16 ra]
      let ra' : XReg := match k with | .shl => ra | .lshr | .ashr => .X16
      let prepB : List Instr :=
        [armIselInsI (.AND_i (.low (.reg .X17) .W32) (zr rb .W32) (armShiftMaskConst n))]
      let dir := match k with
        | .shl => armIselInsI (.LSLV (zr d .W32) (zr ra' .W32) (zr .X17 .W32))
        | .lshr => armIselInsI (.LSRV (zr d .W32) (zr ra' .W32) (zr .X17 .W32))
        | .ashr => armIselInsI (.ASRV (zr d .W32) (zr ra' .W32) (zr .X17 .W32))
      some (ca ++ cb ++ prepA ++ prepB ++ [dir], maskNone)

/-- Rotates (`rotl`, `rotr`) at `[8, 16, 32, 64]` (`Instr` builder). -/
def armRotOpIns (isLeft : Bool) (n : Nat) (pa pb : PArg Reg Empty ArmCond (.bits n))
    (d : XReg) : Option (List Instr × FlagMask) := do
  if ![8, 16, 32, 64].contains n then none
  else if n == 32 || n == 64 then
    let w := armWidthOf n
    match pa, pb with
    | .gpr (.reg ra), .imm cb =>
      let k := if isLeft then (n - cb.toNat % n) % n else cb.toNat % n
      some ([armIselInsI (.EXTR (zr d w) (zr ra w) (zr ra w) k)], maskNone)
    | _, _ =>
      let (ca, ra) ← armArgInIns .X16 pa
      let (cb, rb) ← armArgInIns .X17 pb
      if isLeft then
        some (ca ++ cb ++
          [armIselInsI (.SUB_s (zr .X17 w) (xzr w) (sh rb)),
           armIselInsI (.RORV (zr d w) (zr ra w) (zr .X17 w))], maskNone)
      else
        some (ca ++ cb ++ [armIselInsI (.RORV (zr d w) (zr ra w) (zr rb w))], maskNone)
  else
    match pa, pb with
    | .gpr (.reg ra), .imm cb =>
      let k := if isLeft then (n - cb.toNat % n) % n else cb.toNat % n
      if k == 0 then
        some ([armIselInsI (.ORR_s (zr d .W32) (xzr .W32) (sh ra))], maskNone)
      else
        some ([armExt32I false n .X16 ra,
               armIselInsI (.ORR_s (zr .X16 .W32) (zr .X16 .W32)
                 { reg := zr .X16 .W32, amount := Int64.ofNat n, shift := .LSL }),
               armIselInsI (.UBFM (zr d .W32) (zr .X16 .W32) k (k + n - 1))], maskNone)
    | _, _ =>
      let (ca, ra) ← armArgInIns .X16 pa
      let (cb, rb) ← armArgInIns .X17 pb
      let repA : List Instr :=
        [armExt32I false n .X16 ra,
         armIselInsI (.ORR_s (zr .X16 .W32) (zr .X16 .W32)
           { reg := zr .X16 .W32, amount := Int64.ofNat n, shift := .LSL })]
      let cntB : List Instr :=
        if isLeft then
          [armIselInsI (.SUB_s (zr .X17 .W32) (xzr .W32) (sh rb)),
           armIselInsI (.AND_i (.low (.reg .X17) .W32) (zr .X17 .W32) (armShiftMaskConst n))]
        else
          [armIselInsI (.AND_i (.low (.reg .X17) .W32) (zr rb .W32) (armShiftMaskConst n))]
      some (ca ++ cb ++ repA ++ cntB ++
        [armIselInsI (.LSRV (zr d .W32) (zr .X16 .W32) (zr .X17 .W32))], maskNone)

/-- Division/remainder (`udiv`, `sdiv`, `urem`, `srem`, `udiv0`, `sdiv0`) at `[8, 16, 32, 64]`. -/
inductive ArmDivK | udiv | sdiv | urem | srem

def armDivRemOpIns (k : ArmDivK) (n : Nat) (pa pb : PArg Reg Empty ArmCond (.bits n))
    (d : XReg) : Option (List Instr × FlagMask) := do
  if ![8, 16, 32, 64].contains n then none
  else
    let isSigned := match k with | .sdiv | .srem => true | .udiv | .urem => false
    let isRem := match k with | .urem | .srem => true | .udiv | .sdiv => false
    if n == 32 || n == 64 then
      let w := armWidthOf n
      match pa, pb with
      | .imm ca, .imm cb =>
        let res := if isRem then (if isSigned then ca.srem cb else ca % cb)
                   else if cb == 0 then 0
                   else if isSigned then ca.sdiv cb else ca / cb
        some (armMovImmI d (res.setWidth 64), maskNone)
      | _, _ =>
        let (ca, ra) ← armArgInIns .X16 pa
        let (cb, rb) ← armArgInIns .X17 pb
        if isRem then
          let t : XReg := match pb with | .gpr _ => .X17 | .imm _ => .X16
          let divD := if isSigned then armIselInsI (.SDIV (zr t w) (zr ra w) (zr rb w))
                      else armIselInsI (.UDIV (zr t w) (zr ra w) (zr rb w))
          some (ca ++ cb ++ [divD, armIselInsI (.MSUB (zr d w) (zr t w) (zr rb w) (zr ra w))],
            maskNone)
        else
          let divD := if isSigned then armIselInsI (.SDIV (zr d w) (zr ra w) (zr rb w))
                      else armIselInsI (.UDIV (zr d w) (zr ra w) (zr rb w))
          some (ca ++ cb ++ [divD], maskNone)
    else
      let (ca, ra) ← armArgInIns .X16 pa
      let (cb, rb) ← armArgInIns .X17 pb
      let prep := [armExt32I isSigned n .X16 ra, armExt32I isSigned n .X17 rb]
      let divD := if isSigned then armIselInsI (.SDIV (zr d .W32) (zr .X16 .W32) (zr .X17 .W32))
                  else armIselInsI (.UDIV (zr d .W32) (zr .X16 .W32) (zr .X17 .W32))
      if isRem then
        some (ca ++ cb ++ prep ++
          [divD, armIselInsI (.MSUB (zr d .W32) (zr d .W32) (zr .X17 .W32) (zr .X16 .W32))],
          maskNone)
      else
        some (ca ++ cb ++ prep ++ [divD], maskNone)

/-- Narrow `8`/`16`-bit `ArmExtType` selector (`UXTB`/`SXTB`/`UXTH`/`SXTH`). -/
def armExtOfNarrow (sgn : Bool) (n : Nat) : ArmExtType :=
  if n == 8 then (if sgn then .sxtb else .uxtb)
  else (if sgn then .sxth else .uxth)

/-- Scratch-aware `armCmpOpIns`. -/
def armCmpOpScrIns (scr : List (Reg × BitVec 64)) (o : CmpOp) (n : Nat)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (dst : PDst Reg Empty ArmCond .bool) :
    Option (List Instr × FlagMask × List (Reg × BitVec 64)) := do
  if ![8, 16, 32, 64].contains n then none
  else
    let finish (cmpCode : List Instr) (cond : ArmCond) (scrOut : List (Reg × BitVec 64)) :
        Option (List Instr × FlagMask × List (Reg × BitVec 64)) :=
      match dst with
      | .flag c => if c == cond then some (cmpCode, maskNZCV, scrOut) else none
      | .gpr (.reg d) => some (cmpCode ++ [armCset64I d cond], maskNZCV, scrOut)
      | .gpr .SP | .vec _ => none
    match pa, pb with
    | .gpr (.reg ra), .imm cb =>
      if cb == 0#n then
        match armZeroCmpIns? o n ra dst with
        | some (ci, cl) => some (ci, cl, scr)
        | none =>
          if n == 32 || n == 64 then
            match armCmpImmIns? (armWidthOf n) ra cb with
            | some cmp => finish cmp (armCmpCond o) scr
            | none => none
          else if armIsSignedCmp o then
            let cmn := armIselInsI (.ADDS_s (xzr .W32) (xzr .W32)
              { reg := zr ra .W32, amount := Int64.ofNat (32 - n), shift := .LSL })
            finish [cmn] (armCmpCond o) scr
          else
            let ext := armExt32I (armIsSignedCmp o) n .X16 ra
            match armCmpImmIns? .W32 .X16 0#32 with
            | some cmp => finish (ext :: cmp) (armCmpCond o) (armKillScr [.reg .X16] scr)
            | none => none
      else if n == 32 || n == 64 then
        let w := armWidthOf n
        match armCmpImmIns? w ra cb with
        | some cmp => finish cmp (armCmpCond o) scr
        | none =>
          if (o == .ult || o == .uge) && cb == (1#n <<< (n - 1)) then
            match o, dst with
            | .uge, .gpr (.reg d) =>
              some ([armIselInsI (.UBFM (zr d w) (zr ra w) (n - 1) (n - 1))], maskNone, scr)
            | _, _ =>
              finish [armIselInsI (.ADDS_s (xzr w) (zr ra w) (sh ra))] (armCmpCond o) scr
          else
            match dst, armCmpRangeMask? o cb with
            | .gpr (.reg d), some (k, wantZero) =>
              let hiMask := (~~~((1#n <<< k) - 1#n)).setWidth 64
              some ([armIselInsI (.ANDS_i (xzr w) (zr ra w) (.int64 (Int64.ofBitVec hiMask))),
                     armCset64I d (if wantZero then .eq else .ne)], maskNZCV, scr)
            | _, _ =>
              let (cb', rb, scr') ← armArgInScr scr .X17 pb
              finish (cb' ++ [armIselInsI (.SUBS_s (xzr w) (zr ra w) (sh rb))])
                (armCmpCond o) scr'
      else
        let sgn := armIsSignedCmp o
        let c32 := if sgn then cb.signExtend 32 else cb.setWidth 32
        let ext := armExt32I sgn n .X16 ra
        let scr1 := armKillScr [.reg .X16] scr
        match armCmpImmIns? .W32 .X16 c32 with
        | some cmp => finish (ext :: cmp) (armCmpCond o) scr1
        | none =>
          let (ci17, scr2) := armMovImmScr scr1 .X17 (c32.setWidth 64)
          finish (ext :: ci17 ++ [armIselInsI (.SUBS_s (xzr .W32) (zr .X16 .W32) (sh .X17))])
            (armCmpCond o) scr2
    | .imm ca, .gpr (.reg rb) =>
      if ca == 0#n then
        match armZeroCmpIns? o.swap n rb dst with
        | some (ci, cl) => some (ci, cl, scr)
        | none =>
          if n == 32 || n == 64 then
            match armCmpImmIns? (armWidthOf n) rb ca with
            | some cmp => finish cmp (armCmpCond o.swap) scr
            | none => none
          else if armIsSignedCmp o then
            let cmn := armIselInsI (.ADDS_s (xzr .W32) (xzr .W32)
              { reg := zr rb .W32, amount := Int64.ofNat (32 - n), shift := .LSL })
            finish [cmn] (armCmpCond o.swap) scr
          else
            let ext := armExt32I (armIsSignedCmp o) n .X16 rb
            match armCmpImmIns? .W32 .X16 0#32 with
            | some cmp => finish (ext :: cmp) (armCmpCond o.swap) (armKillScr [.reg .X16] scr)
            | none => none
      else if n == 32 || n == 64 then
        let w := armWidthOf n
        match armCmpImmIns? w rb ca with
        | some cmp => finish cmp (armCmpCond o.swap) scr
        | none =>
          let (ca', ra, scr') ← armArgInScr scr .X16 pa
          finish (ca' ++ [armIselInsI (.SUBS_s (xzr w) (zr ra w) (sh rb))]) (armCmpCond o) scr'
      else
        let sgn := armIsSignedCmp o
        let c32 := if sgn then ca.signExtend 32 else ca.setWidth 32
        let ext := armExt32I sgn n .X16 rb
        let scr1 := armKillScr [.reg .X16] scr
        match armCmpImmIns? .W32 .X16 c32 with
        | some cmp => finish (ext :: cmp) (armCmpCond o.swap) scr1
        | none =>
          let (ci17, scr2) := armMovImmScr scr1 .X17 (c32.setWidth 64)
          finish (ext :: ci17 ++ [armIselInsI (.SUBS_s (xzr .W32) (zr .X16 .W32) (sh .X17))])
            (armCmpCond o.swap) scr2
    | _, _ =>
      let (ca, ra, scr1) ← armArgInScr scr .X16 pa
      let (cb, rb, scr2) ← armArgInScr scr1 .X17 pb
      if n == 32 || n == 64 then
        let w := armWidthOf n
        finish (ca ++ cb ++ [armIselInsI (.SUBS_s (xzr w) (zr ra w) (sh rb))]) (armCmpCond o) scr2
      else
        let sgn := armIsSignedCmp o
        finish (ca ++ cb ++ [armExt32I sgn n .X16 ra,
          armExtCmpInstrI .W32 .X16 rb (armExtOfNarrow sgn n) .E0])
          (armCmpCond o) (armKillScr [.reg .X16] scr2)

/-- Integer comparisons `cmp o (.bits n)` targeting `.flag c` or `.gpr d` (`Instr` builder). -/
def armCmpOpIns (o : CmpOp) (n : Nat) (pa pb : PArg Reg Empty ArmCond (.bits n))
    (dst : PDst Reg Empty ArmCond .bool) : Option (List Instr × FlagMask) :=
  (armCmpOpScrIns [] o n pa pb dst).map fun (c, cl, _) => (c, cl)

/-- Scratch-aware `armSelectCondIns`. -/
def armSelectCondScrIns (scr : List (Reg × BitVec 64)) (n : Nat) (cond : ArmCond)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg) :
    Option (List Instr × List (Reg × BitVec 64)) :=
  let w := armWidthOf n
  let mkSel (ra rb : XRegOrXzr) (op : Nat) (cnd : ArmCond) : Instr :=
    match op with
    | 0 => armIselInsI (.CSEL (zr d w) (.low ra w) (.low rb w) cnd.toKraken)
    | 1 => armIselInsI (.CSINC (zr d w) (.low ra w) (.low rb w) cnd.toKraken)
    | _ => armIselInsI (.CSINV (zr d w) (.low ra w) (.low rb w) cnd.toKraken)
  let mkNeg (rx : XReg) (cnd : ArmCond) : Instr :=
    armIselInsI (.CSNEG (zr d w) (zr rx w) (zr rx w) cnd.toKraken)
  match pa, pb with
  | .imm ca, .imm cb =>
    if ca == cb then some (armMovImmI d (ca.setWidth 64), scr)
    else if ca == 1#n && cb == 0#n then some ([mkSel .XZR .XZR 1 (armNegCond cond)], scr)
    else if ca == 0#n && cb == 1#n then some ([mkSel .XZR .XZR 1 cond], scr)
    else if ca == ~~~0#n && cb == 0#n then some ([mkSel .XZR .XZR 2 (armNegCond cond)], scr)
    else if ca == 0#n && cb == ~~~0#n then some ([mkSel .XZR .XZR 2 cond], scr)
    else if ca == -cb then
      if Nat.ble cb.toNat ca.toNat then do
        let (cb', rb, scr') ← armArgInScr scr .X17 pb
        some (cb' ++ [mkNeg rb (armNegCond cond)], scr')
      else do
        let (ca', ra, scr') ← armArgInScr scr .X16 pa
        some (ca' ++ [mkNeg ra cond], scr')
    else if cb == 0#n then do
      let (ca', ra, scr') ← armArgInScr scr .X16 pa
      some (ca' ++ [mkSel (.reg ra) .XZR 0 cond], scr')
    else if cb == 1#n then do
      let (ca', ra, scr') ← armArgInScr scr .X16 pa
      some (ca' ++ [mkSel (.reg ra) .XZR 1 cond], scr')
    else if cb == ~~~0#n then do
      let (ca', ra, scr') ← armArgInScr scr .X16 pa
      some (ca' ++ [mkSel (.reg ra) .XZR 2 cond], scr')
    else if ca == 0#n then do
      let (cb', rb, scr') ← armArgInScr scr .X17 pb
      some (cb' ++ [mkSel (.reg rb) .XZR 0 (armNegCond cond)], scr')
    else if ca == 1#n then do
      let (cb', rb, scr') ← armArgInScr scr .X17 pb
      some (cb' ++ [mkSel (.reg rb) .XZR 1 (armNegCond cond)], scr')
    else if ca == ~~~0#n then do
      let (cb', rb, scr') ← armArgInScr scr .X17 pb
      some (cb' ++ [mkSel (.reg rb) .XZR 2 (armNegCond cond)], scr')
    else if cb == ca + 1#n then do
      let (ca', ra, scr') ← armArgInScr scr .X16 pa
      some (ca' ++ [mkSel (.reg ra) (.reg ra) 1 cond], scr')
    else if ca == cb + 1#n then do
      let (cb', rb, scr') ← armArgInScr scr .X17 pb
      some (cb' ++ [mkSel (.reg rb) (.reg rb) 1 (armNegCond cond)], scr')
    else if cb == ~~~ca then
      if Nat.ble cb.toNat ca.toNat then do
        let (cb', rb, scr') ← armArgInScr scr .X17 pb
        some (cb' ++ [mkSel (.reg rb) (.reg rb) 2 (armNegCond cond)], scr')
      else do
        let (ca', ra, scr') ← armArgInScr scr .X16 pa
        some (ca' ++ [mkSel (.reg ra) (.reg ra) 2 cond], scr')
    else do
      let (ca', ra, scr1) ← armArgInScr scr .X16 pa
      let (cb', rb, scr2) ← armArgInScr scr1 .X17 pb
      some (ca' ++ cb' ++ [mkSel (.reg ra) (.reg rb) 0 cond], scr2)
  | .gpr (.reg ra), .imm cb =>
    if cb == 0#n then some ([mkSel (.reg ra) .XZR 0 cond], scr)
    else if cb == 1#n then some ([mkSel (.reg ra) .XZR 1 cond], scr)
    else if cb == ~~~0#n then some ([mkSel (.reg ra) .XZR 2 cond], scr)
    else do
      let (cb', rb, scr') ← armArgInScr scr .X17 pb
      some (cb' ++ [mkSel (.reg ra) (.reg rb) 0 cond], scr')
  | .imm ca, .gpr (.reg rb) =>
    if ca == 0#n then some ([mkSel (.reg rb) .XZR 0 (armNegCond cond)], scr)
    else if ca == 1#n then some ([mkSel (.reg rb) .XZR 1 (armNegCond cond)], scr)
    else if ca == ~~~0#n then some ([mkSel (.reg rb) .XZR 2 (armNegCond cond)], scr)
    else do
      let (ca', ra, scr') ← armArgInScr scr .X16 pa
      some (ca' ++ [mkSel (.reg ra) (.reg rb) 0 cond], scr')
  | _, _ => do
    let (ca, ra, scr1) ← armArgInScr scr .X16 pa
    let (cb, rb, scr2) ← armArgInScr scr1 .X17 pb
    some (ca ++ cb ++ [mkSel (.reg ra) (.reg rb) 0 cond], scr2)

/-- Conditional select lowering given live architectural `cond`. -/
def armSelectCondIns (n : Nat) (cond : ArmCond) (pa pb : PArg Reg Empty ArmCond (.bits n))
    (d : XReg) : Option (List Instr) :=
  (armSelectCondScrIns [] n cond pa pb d).map Prod.fst

/-- Bitfield lowering (`UBFM`/`SBFM` = `UBFX`/`SBFX`/`UBFIZ`/`SBFIZ`) for `select (.bits n)`
on a `.gpr` boolean condition selecting `(±2^k, 0)` or `(0, ±2^k)` (`k > 0`), preserving NZCV
flags (`maskNone`) and `.X16` (`ScrAddr`). -/
def armSelectBoolGprFast? (scr : List (Reg × BitVec 64)) (n : Nat) (rc : XReg)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg) :
    Option (List Instr × FlagMask × List (Reg × BitVec 64)) :=
  let w := armWidthOf n
  match pa, pb with
  | .imm ca, .imm cb =>
    if cb == 0#n then
      match armPow2Shift? ca with
      | some k =>
        some ([armIselInsI (.UBFM (zr d w) (zr rc w) ((w.bits - k) % w.bits) 0)], maskNone, scr)
      | none =>
        match armPow2Shift? (-ca) with
        | some k =>
          some ([armIselInsI (.SBFM (zr d w) (zr rc w) ((w.bits - k) % w.bits) 0)], maskNone, scr)
        | none => none
    else if ca == 0#n then
      match armPow2Shift? cb with
      | some k =>
        if k == 0 then none
        else
          some ([armIselInsI (.EOR_i (.low (.reg .X17) .W32) (zr rc .W32) (.int64 1)),
                 armIselInsI (.UBFM (zr d w) (zr .X17 w) ((w.bits - k) % w.bits) 0)],
                maskNone, armKillScr [.reg .X17] scr)
      | none =>
        match armPow2Shift? (-cb) with
        | some k =>
          if k == 0 then none
          else
            some ([armIselInsI (.EOR_i (.low (.reg .X17) .W32) (zr rc .W32) (.int64 1)),
                   armIselInsI (.SBFM (zr d w) (zr .X17 w) ((w.bits - k) % w.bits) 0)],
                  maskNone, armKillScr [.reg .X17] scr)
        | none => none
    else none
  | _, _ => none

/-- Scratch-aware `armSelectOpIns`. -/
def armSelectOpScrIns (scr : List (Reg × BitVec 64)) (n : Nat)
    (pc : PArg Reg Empty ArmCond .bool) (pa pb : PArg Reg Empty ArmCond (.bits n))
    (d : XReg) : Option (List Instr × FlagMask × List (Reg × BitVec 64)) := do
  if ![8, 16, 32, 64].contains n then none
  else match pc with
    | .imm true => (armCopyBitsIns n pa d).map fun (c, cl) => (c, cl, scr)
    | .imm false => (armCopyBitsIns n pb d).map fun (c, cl) => (c, cl, scr)
    | .flag cond =>
      let (sel, scr') ← armSelectCondScrIns scr n cond pa pb d
      some (sel, maskNone, scr')
    | .gpr (.reg rc) =>
      match armSelectBoolGprFast? scr n rc pa pb d with
      | some res => some res
      | none =>
        let (sel, scr') ← armSelectCondScrIns scr n .ne pa pb d
        some (armIselInsI (.ANDS_i (xzr .W32) (zr rc .W32) (.int64 1)) :: sel, maskNZCV, scr')
    | .gpr .SP => none

/-- Branchless `CSEL`/`CSINC`/`CSINV` conditional select at `[8, 16, 32, 64]` (`Instr` builder). -/
def armSelectOpIns (n : Nat) (pc : PArg Reg Empty ArmCond .bool)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg) :
    Option (List Instr × FlagMask) :=
  (armSelectOpScrIns [] n pc pa pb d).map fun (c, cl, _) => (c, cl)

/-- Materialize `pa` into `RegOrZr w`, using `xzr w` directly for `0#n` without scratch loads. -/
def armArgInZrIns {n : Nat} (tmp : XReg) (w : RegWidth) :
    PArg Reg Empty ArmCond (.bits n) → Option (List Instr × RegOrZr w)
  | .gpr (.reg r) => some ([], zr r w)
  | .gpr .SP => none
  | .imm c =>
    if c == 0#n then some ([], xzr w)
    else some (armMovImmI tmp (c.setWidth 64), zr tmp w)

/-- Carry addition `addc n` at `[32, 64]` (`Instr` builder). -/
def armAddcOpIns (n : Nat) (pa pb : PArg Reg Empty ArmCond (.bits n))
    (cin : PArg Reg Empty ArmCond .bool) (d : XReg) (cout : PDst Reg Empty ArmCond .bool)
    (vh : VariantHint) : Option (List Instr × FlagMask) := do
  if !(n == 32 || n == 64) || vh != .default then none
  else
    let w := armWidthOf n
    let post : Option (List Instr) := match cout with
      | .flag .cs => some []
      | .gpr (.reg dc) => if dc == d then none else some [armCset64I dc .cs]
      | _ => none
    let p ← post
    let main : Option (List Instr) := match cin with
      | .flag .cs => do
        let (ca, ra) ← armArgInZrIns .X16 w pa
        let (cb, rb) ← armArgInZrIns .X17 w pb
        some (ca ++ cb ++ [armIselInsI (.ADCS (zr d w) ra rb)])
      | .imm false =>
        match pa, pb with
        | .gpr (.reg ra), .imm cb =>
          match armImm12? cb with
          | some ei => some [armIselInsI (.ADDS_e (zr d w) (.low (.reg ra) w) ei)]
          | none => do
            let (cb', rb) ← armArgInZrIns .X17 w pb
            some (cb' ++ [armIselInsI (.ADDS_s (zr d w) (zr ra w)
              { reg := rb, amount := 0, shift := .LSL })])
        | .imm ca, .gpr (.reg rb) =>
          match armImm12? ca with
          | some ei => some [armIselInsI (.ADDS_e (zr d w) (.low (.reg rb) w) ei)]
          | none => do
            let (ca', ra) ← armArgInZrIns .X16 w pa
            some (ca' ++ [armIselInsI (.ADDS_s (zr d w) ra (sh rb))])
        | _, _ => do
          let (ca, ra) ← armArgInZrIns .X16 w pa
          let (cb, rb) ← armArgInZrIns .X17 w pb
          some (ca ++ cb ++ [armIselInsI (.ADDS_s (zr d w) ra
            { reg := rb, amount := 0, shift := .LSL })])
      | .imm true =>
        match pa, pb with
        | .gpr (.reg ra), .imm cb =>
          if cb == 0#n then
            some [armIselInsI (.ADDS_e (zr d w) (.low (.reg ra) w)
              (.imm { imm := .int64 1, shift := .S0 }))]
          else do
            let (cb', rb) ← armArgInZrIns .X17 w pb
            some ([armIselInsI (.SUBS_s (xzr .W32) (xzr .W32)
                    { reg := xzr .W32, amount := 0, shift := .LSL })] ++
              cb' ++ [armIselInsI (.ADCS (zr d w) (zr ra w) rb)])
        | .imm ca, .gpr (.reg rb) =>
          if ca == 0#n then
            some [armIselInsI (.ADDS_e (zr d w) (.low (.reg rb) w)
              (.imm { imm := .int64 1, shift := .S0 }))]
          else do
            let (ca', ra) ← armArgInZrIns .X16 w pa
            some ([armIselInsI (.SUBS_s (xzr .W32) (xzr .W32)
                    { reg := xzr .W32, amount := 0, shift := .LSL })] ++
              ca' ++ [armIselInsI (.ADCS (zr d w) ra (zr rb w))])
        | _, _ => do
          let (ca, ra) ← armArgInZrIns .X16 w pa
          let (cb, rb) ← armArgInZrIns .X17 w pb
          some ([armIselInsI (.SUBS_s (xzr .W32) (xzr .W32)
                  { reg := xzr .W32, amount := 0, shift := .LSL })] ++
            ca ++ cb ++ [armIselInsI (.ADCS (zr d w) ra rb)])
      | .gpr (.reg rc) =>
        match pa, pb with
        | .gpr (.reg ra), .imm cb =>
          if cb == 0#n then
            some [armIselInsI (.AND_i (.low (.reg .X16) .W32) (zr rc .W32) (.int64 1)),
                  armIselInsI (.ADDS_s (zr d w) (zr ra w) (sh .X16))]
          else do
            let (cb', rb) ← armArgInZrIns .X17 w pb
            some ([armIselInsI (.AND_i (.low (.reg .X16) .W32) (zr rc .W32) (.int64 1)),
                   armIselInsI (.SUBS_e (xzr .W32) (.low (.reg .X16) .W32)
                     (.imm { imm := .int64 1, shift := .S0 }))] ++
              cb' ++ [armIselInsI (.ADCS (zr d w) (zr ra w) rb)])
        | .imm ca, .gpr (.reg rb) =>
          if ca == 0#n then
            some [armIselInsI (.AND_i (.low (.reg .X16) .W32) (zr rc .W32) (.int64 1)),
                  armIselInsI (.ADDS_s (zr d w) (zr rb w) (sh .X16))]
          else do
            let (ca', ra) ← armArgInZrIns .X16 w pa
            some ([armIselInsI (.AND_i (.low (.reg .X16) .W32) (zr rc .W32) (.int64 1)),
                   armIselInsI (.SUBS_e (xzr .W32) (.low (.reg .X16) .W32)
                     (.imm { imm := .int64 1, shift := .S0 }))] ++
              ca' ++ [armIselInsI (.ADCS (zr d w) ra (zr rb w))])
        | _, _ => do
          let (ca, ra) ← armArgInZrIns .X16 w pa
          let (cb, rb) ← armArgInZrIns .X17 w pb
          some ([armIselInsI (.AND_i (.low (.reg .X16) .W32) (zr rc .W32) (.int64 1)),
                 armIselInsI (.SUBS_e (xzr .W32) (.low (.reg .X16) .W32)
                   (.imm { imm := .int64 1, shift := .S0 }))] ++
            ca ++ cb ++ [armIselInsI (.ADCS (zr d w) ra rb)])
      | _ => none
    let m ← main
    some (m ++ p, maskNZCV)

/-- Borrow subtraction `subb n` at `[32, 64]` (`Instr` builder). -/
def armSubbOpIns (n : Nat) (pa pb : PArg Reg Empty ArmCond (.bits n))
    (bin : PArg Reg Empty ArmCond .bool) (d : XReg) (bout : PDst Reg Empty ArmCond .bool)
    (vh : VariantHint) : Option (List Instr × FlagMask) := do
  if !(n == 32 || n == 64) || vh != .default then none
  else
    let w := armWidthOf n
    let post : Option (List Instr) := match bout with
      | .flag .cc => some []
      | .gpr (.reg dc) => if dc == d then none else some [armCset64I dc .cc]
      | _ => none
    let p ← post
    let main : Option (List Instr) := match bin with
      | .flag .cc => do
        let (ca, ra) ← armArgInZrIns .X16 w pa
        let (cb, rb) ← armArgInZrIns .X17 w pb
        some (ca ++ cb ++ [armIselInsI (.SBCS (zr d w) ra rb)])
      | .imm false =>
        match pa, pb with
        | .gpr (.reg ra), .imm cb =>
          match armImm12? cb with
          | some ei => some [armIselInsI (.SUBS_e (zr d w) (.low (.reg ra) w) ei)]
          | none => do
            let (cb', rb) ← armArgInZrIns .X17 w pb
            some (cb' ++ [armIselInsI (.SUBS_s (zr d w) (zr ra w)
              { reg := rb, amount := 0, shift := .LSL })])
        | _, _ => do
          let (ca, ra) ← armArgInZrIns .X16 w pa
          let (cb, rb) ← armArgInZrIns .X17 w pb
          some (ca ++ cb ++ [armIselInsI (.SUBS_s (zr d w) ra
            { reg := rb, amount := 0, shift := .LSL })])
      | .imm true =>
        match pa, pb with
        | .gpr (.reg ra), .imm cb =>
          if cb == 0#n then
            some [armIselInsI (.SUBS_e (zr d w) (.low (.reg ra) w)
              (.imm { imm := .int64 1, shift := .S0 }))]
          else do
            let (cb', rb) ← armArgInZrIns .X17 w pb
            some ([armIselInsI (.ADDS_s (xzr .W32) (xzr .W32)
                    { reg := xzr .W32, amount := 0, shift := .LSL })] ++
              cb' ++ [armIselInsI (.SBCS (zr d w) (zr ra w) rb)])
        | _, _ => do
          let (ca, ra) ← armArgInZrIns .X16 w pa
          let (cb, rb) ← armArgInZrIns .X17 w pb
          some ([armIselInsI (.ADDS_s (xzr .W32) (xzr .W32)
                  { reg := xzr .W32, amount := 0, shift := .LSL })] ++
            ca ++ cb ++ [armIselInsI (.SBCS (zr d w) ra rb)])
      | .gpr (.reg rc) =>
        match pa, pb with
        | .gpr (.reg ra), .imm cb =>
          if cb == 0#n then
            some [armIselInsI (.AND_i (.low (.reg .X16) .W32) (zr rc .W32) (.int64 1)),
                  armIselInsI (.SUBS_s (zr d w) (zr ra w) (sh .X16))]
          else do
            let (cb', rb) ← armArgInZrIns .X17 w pb
            some ([armIselInsI (.SUBS_s (xzr .W32) (xzr .W32)
                    { reg := zr rc .W32, amount := Int64.ofNat 31, shift := .LSL })] ++
              cb' ++ [armIselInsI (.SBCS (zr d w) (zr ra w) rb)])
        | _, _ => do
          let (ca, ra) ← armArgInZrIns .X16 w pa
          let (cb, rb) ← armArgInZrIns .X17 w pb
          some ([armIselInsI (.SUBS_s (xzr .W32) (xzr .W32)
                  { reg := zr rc .W32, amount := Int64.ofNat 31, shift := .LSL })] ++
            ca ++ cb ++ [armIselInsI (.SBCS (zr d w) ra rb)])
      | _ => none
    let m ← main
    some (m ++ p, maskNZCV)

/-- Full double-width multiplication `umulw` / `smulw` at `[32, 64]` (`Instr` builder). -/
def armMulwOpIns (isSigned : Bool) (n : Nat) (pa pb : PArg Reg Empty ArmCond (.bits n))
    (dlo dhi : XReg) : Option (List Instr × FlagMask) := do
  if !(n == 32 || n == 64) || dlo == dhi then none
  else
    let (ca, ra) ← armArgInIns .X16 pa
    let (cb, rb) ← armArgInIns .X17 pb
    if n == 32 then
      let mul64 :=
        if isSigned then armIselInsI (.SMADDL (zr dlo .W64) (zr ra .W32) (zr rb .W32) (xzr .W64))
        else armIselInsI (.UMADDL (zr dlo .W64) (zr ra .W32) (zr rb .W32) (xzr .W64))
      some (ca ++ cb ++ [mul64, armIselInsI (.UBFM (zr dhi .W64) (zr dlo .W64) 32 63)], maskNone)
    else
      let mulH (dst : XReg) :=
        if isSigned then armIselInsI (.SMULH (zr dst .W64) (zr ra .W64) (zr rb .W64))
        else armIselInsI (.UMULH (zr dst .W64) (zr ra .W64) (zr rb .W64))
      let mulL := armIselInsI (.MADD (zr dlo .W64) (zr ra .W64) (zr rb .W64) (xzr .W64))
      if dhi != ra && dhi != rb then
        some (ca ++ cb ++ [mulH dhi, mulL], maskNone)
      else if dlo != ra && dlo != rb then
        some (ca ++ cb ++ [mulL, mulH dhi], maskNone)
      else
        some (ca ++ cb ++
          [mulH .X16, mulL, armIselInsI (.ORR_s (zr dhi .W64) (xzr .W64) (sh .X16))],
          maskNone)

/-- Funnel shifts `fshl` / `fshr` at `[32, 64]` (`Instr` builder). -/
def armFunnelOpIns (isLeft : Bool) (n : Nat) (pa pb pc : PArg Reg Empty ArmCond (.bits n))
    (d : XReg) : Option (List Instr × FlagMask) := do
  if !(n == 32 || n == 64) then none
  else
    let w := armWidthOf n
    let (ca, ra) ← armArgInIns .X16 pa
    let (cb, rb) ← armArgInIns .X17 pb
    match pc with
    | .imm cc =>
      let k := cc.toNat % n
      if isLeft then
        if k == 0 then
          some (ca ++ [armIselInsI (.ORR_s (zr d w) (xzr w) (sh ra))], maskNone)
        else
          some (ca ++ cb ++ [armIselInsI (.EXTR (zr d w) (zr ra w) (zr rb w) (n - k))], maskNone)
      else
        some (ca ++ cb ++ [armIselInsI (.EXTR (zr d w) (zr ra w) (zr rb w) k)], maskNone)
    | .gpr (.reg rc) =>
      let tst := armIselInsI (.ANDS_i (xzr w) (zr rc w) (armShiftMaskConst n))
      let body : List Instr := match pa, pb with
        | .imm _, .imm _ =>
          if isLeft then
            [tst,
             armIselInsI (.LSLV (zr .X16 w) (zr .X16 w) (zr rc w)),
             armIselInsI (.SUB_s (zr d w) (xzr w) (sh rc)),
             armIselInsI (.LSRV (zr .X17 w) (zr .X17 w) (zr d w)),
             armIselInsI (.ORR_s (zr d w) (zr .X16 w) (sh .X17)),
             armIselInsI (.CSEL (zr d w) (zr .X16 w) (zr d w) .EQ)]
          else
            [tst,
             armIselInsI (.LSRV (zr .X17 w) (zr .X17 w) (zr rc w)),
             armIselInsI (.SUB_s (zr d w) (xzr w) (sh rc)),
             armIselInsI (.LSLV (zr .X16 w) (zr .X16 w) (zr d w)),
             armIselInsI (.ORR_s (zr d w) (zr .X17 w) (sh .X16)),
             armIselInsI (.CSEL (zr d w) (zr .X17 w) (zr d w) .EQ)]
        | _, .gpr _ =>
          if isLeft then
            [tst,
             armIselInsI (.SUB_s (zr .X17 w) (xzr w) (sh rc)),
             armIselInsI (.LSRV (zr .X17 w) (zr rb w) (zr .X17 w)),
             armIselInsI (.LSLV (zr .X16 w) (zr ra w) (zr rc w)),
             armIselInsI (.ORR_s (zr .X17 w) (zr .X16 w) (sh .X17)),
             armIselInsI (.CSEL (zr d w) (zr .X16 w) (zr .X17 w) .EQ)]
          else
            [tst,
             armIselInsI (.SUB_s (zr .X17 w) (xzr w) (sh rc)),
             armIselInsI (.LSLV (zr .X17 w) (zr ra w) (zr .X17 w)),
             armIselInsI (.LSRV (zr .X16 w) (zr rb w) (zr rc w)),
             armIselInsI (.ORR_s (zr .X17 w) (zr .X16 w) (sh .X17)),
             armIselInsI (.CSEL (zr d w) (zr .X16 w) (zr .X17 w) .EQ)]
        | _, .imm _ =>
          if isLeft then
            [tst,
             armIselInsI (.SUB_s (zr .X16 w) (xzr w) (sh rc)),
             armIselInsI (.LSRV (zr .X17 w) (zr .X17 w) (zr .X16 w)),
             armIselInsI (.LSLV (zr .X16 w) (zr ra w) (zr rc w)),
             armIselInsI (.ORR_s (zr .X17 w) (zr .X16 w) (sh .X17)),
             armIselInsI (.CSEL (zr d w) (zr .X16 w) (zr .X17 w) .EQ)]
          else
            [tst,
             armIselInsI (.SUB_s (zr .X16 w) (xzr w) (sh rc)),
             armIselInsI (.LSLV (zr .X16 w) (zr ra w) (zr .X16 w)),
             armIselInsI (.LSRV (zr .X17 w) (zr .X17 w) (zr rc w)),
             armIselInsI (.ORR_s (zr .X16 w) (zr .X17 w) (sh .X16)),
             armIselInsI (.CSEL (zr d w) (zr .X17 w) (zr .X16 w) .EQ)]
      some (ca ++ cb ++ body, maskNZCV)
    | .gpr .SP => none

/-- Emit `ANDS` setting flags for `va &&& vb` at `[8, 16, 32, 64]` without clobbering GPRs
other than `.X16`/`.X17`. -/
def armTestDirectIns (n : Nat) (pa pb : PArg Reg Empty ArmCond (.bits n)) :
    Option (List Instr) :=
  if n == 32 || n == 64 then
    let w := armWidthOf n
    let regImm (rx : XReg) (cy : BitVec n) : Option (List Instr) :=
      let c64 := cy.setWidth 64
      if armIsValidLogicalImm w c64 then
        some [armIselInsI (.ANDS_i (xzr w) (zr rx w) (.int64 (Int64.ofBitVec c64)))]
      else if cy == ~~~0#n then
        some [armIselInsI (.ANDS_s (xzr w) (zr rx w) (sh rx))]
      else if cy == 0#n then
        some [armIselInsI (.ANDS_s (xzr w) (xzr w)
          { reg := xzr w, amount := 0, shift := .LSL })]
      else do
        let (cb, ry) ← armArgInIns .X17 (.imm cy)
        some (cb ++ [armIselInsI (.ANDS_s (xzr w) (zr rx w) (sh ry))])
    match pa, pb with
    | .gpr (.reg rx), .gpr (.reg ry) =>
      some [armIselInsI (.ANDS_s (xzr w) (zr rx w) (sh ry))]
    | .gpr (.reg rx), .imm cy => regImm rx cy
    | .imm cx, .gpr (.reg ry) => regImm ry cx
    | .imm _, .imm _ => do
      let (ca, rx) ← armArgInIns .X16 pa
      let (cb, ry) ← armArgInIns .X17 pb
      some (ca ++ cb ++ [armIselInsI (.ANDS_s (xzr w) (zr rx w) (sh ry))])
    | _, _ => none
  else
    let regImm816 (rx : XReg) (cy : BitVec n) : Option (List Instr) :=
      let c64 := cy.setWidth 64
      if armIsValidLogicalImm .W32 c64 then
        some [armIselInsI (.ANDS_i (xzr .W32) (zr rx .W32) (.int64 (Int64.ofBitVec c64)))]
      else if cy == 0#n then
        some [armIselInsI (.ANDS_s (xzr .W32) (xzr .W32)
          { reg := xzr .W32, amount := 0, shift := .LSL })]
      else
        some (armMovImmI .X17 c64 ++
          [armIselInsI (.ANDS_s (xzr .W32) (zr rx .W32) (sh .X17))])
    match pa, pb with
    | .gpr (.reg rx), .gpr (.reg ry) =>
      some [armExt32I false n .X16 rx,
        armIselInsI (.ANDS_s (xzr .W32) (zr .X16 .W32) (sh ry))]
    | .gpr (.reg rx), .imm cy => regImm816 rx cy
    | .imm cx, .gpr (.reg ry) => regImm816 ry cx
    | .imm cx, .imm cy =>
      some (armMovImmI .X16 (cx.setWidth 64) ++ armMovImmI .X17 (cy.setWidth 64) ++
        [armIselInsI (.ANDS_s (xzr .W32) (zr .X16 .W32) (sh .X17))])
    | _, _ => none

/-- Return bit index `k < n` iff `mask == 1#n <<< k`. -/
def armSingleBit? (n : Nat) (mask : BitVec n) : Option Nat :=
  (List.range n).find? fun k => mask == (1#n <<< k)

/-- Lower fused `(pa &&& pb) ==/!= 0` bit-test (`neg = false` -> `== 0`, `true` -> `!= 0`).
Uses single-instruction flag-free `UBFM` (`UBFX`) when `neg = true`, `pd = .gpr (.reg d)`,
and one operand is a single-bit mask `1#n <<< k`. -/
def armTestOpIns (n : Nat) (neg : Bool) (pa pb : PArg Reg Empty ArmCond (.bits n))
    (pd : PDst Reg Empty ArmCond .bool) : Option (List Instr × FlagMask) :=
  if ![8, 16, 32, 64].contains n then none
  else
    let wantCond : ArmCond := if neg then .ne else .eq
    let w := armWidthOf n
    match pd with
    | .gpr (.reg d) =>
      match pa, pb with
      | .imm cx, .imm cy =>
        let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (cx &&& cy) 0#n
        some (armMovImmI d (BitVec.ofNat 64 res.toNat), maskNone)
      | .gpr (.reg rx), .imm cy =>
        match if neg then armSingleBit? n cy else none with
        | some 0 => some ([armIselInsI (.ANDS_i (zr d w) (zr rx w) (.int64 1))], maskNZCV)
        | some k => some ([armIselInsI (.UBFM (zr d w) (zr rx w) k k)], maskNone)
        | none => do
          let tst ← armTestDirectIns n pa pb
          some (tst ++ [armCset64I d wantCond], maskNZCV)
      | .imm cx, .gpr (.reg ry) =>
        match if neg then armSingleBit? n cx else none with
        | some 0 => some ([armIselInsI (.ANDS_i (zr d w) (zr ry w) (.int64 1))], maskNZCV)
        | some k => some ([armIselInsI (.UBFM (zr d w) (zr ry w) k k)], maskNone)
        | none => do
          let tst ← armTestDirectIns n pa pb
          some (tst ++ [armCset64I d wantCond], maskNZCV)
      | _, _ => do
        let tst ← armTestDirectIns n pa pb
        some (tst ++ [armCset64I d wantCond], maskNZCV)
    | .flag c =>
      if c == wantCond then do
        let tst ← armTestDirectIns n pa pb
        some (tst, maskNZCV)
      else none
    | .gpr .SP | .vec _ => none

/-- Lower fused `(pa &&& pb) ==/!= 0` bit-test into AArch64 directives. -/
def armTestOp (n : Nat) (neg : Bool) (pa pb : PArg Reg Empty ArmCond (.bits n))
    (pd : PDst Reg Empty ArmCond .bool) : Option (List Directive × FlagMask) :=
  emitCleanPair (armTestOpIns n neg pa pb pd)

/-- Emit `CBZ`/`CBNZ` sequence for `n ∈ {8, 16, 32, 64}` (zero-extending `8`/`16` via `.X16`). -/
def armCmpZeroCbIns (isNz : Bool) (n : Nat) (x : XReg) (l : Sym) : List Instr :=
  let w := armWidthOf n
  let op : Operation w := if isNz then .CBNZ (zr x w) (.label l) else .CBZ (zr x w) (.label l)
  if n == 32 || n == 64 then [armIselInsI (w := w) op]
  else
    let op32 : Operation .W32 :=
      if isNz then .CBNZ (zr .X16 .W32) (.label l) else .CBZ (zr .X16 .W32) (.label l)
    [armExt32I false n .X16 x, armIselInsI (w := .W32) op32]

/-- Fused compare-against-zero branch (`CBZ`/`CBNZ` for `== 0`/`!= 0`, `TBZ`/`TBNZ`
for signed `< 0`/`>= 0`). -/
def armCmpZeroJccIns (co : CmpOp) (n : Nat) (r : Reg) (l : Sym) :
    Option (List Instr × FlagMask) :=
  if ![8, 16, 32, 64].contains n then none
  else match r with
    | .SP => none
    | .reg x =>
      let w := armWidthOf n
      match co with
      | .eq | .ule => some (armCmpZeroCbIns false n x l, maskNone)
      | .ne | .ugt => some (armCmpZeroCbIns true n x l, maskNone)
      | .slt => some ([armIselInsI (w := w) (.TBNZ (zr x w) (n - 1) (.label l))], maskNone)
      | .sge => some ([armIselInsI (w := w) (.TBZ (zr x w) (n - 1) (.label l))], maskNone)
      | _ => none

/-- Lower fused compare-against-zero branch into AArch64 directives. -/
def armCmpZeroJcc (co : CmpOp) (n : Nat) (r : Reg) (l : Sym) :
    Option (List Directive × FlagMask) :=
  emitCleanPair (armCmpZeroJccIns co n r l)

/-- Fused `(r &&& mask) ==/!= 0` branch: `TBZ`/`TBNZ` for single-bit masks `1 <<< k`,
`CBZ`/`CBNZ w_x` for 64-bit low-32 mask `0xFFFFFFFF`, and `CBZ`/`CBNZ` for full-width `~~~0#n`
at `32`/`64` bits. -/
def armTestJccIns (neg : Bool) (n : Nat) (r : Reg) (mask : BitVec n) (l : Sym) :
    Option (List Instr × FlagMask) :=
  if ![8, 16, 32, 64].contains n then none
  else match r with
    | .SP => none
    | .reg x =>
      match armSingleBit? n mask with
      | some k =>
        let w := armWidthOf n
        let op : Operation w :=
          if neg then .TBNZ (zr x w) k (.label l) else .TBZ (zr x w) k (.label l)
        some ([armIselInsI (w := w) op], maskNone)
      | none =>
        if n == 64 && mask == BitVec.ofNat n 0xFFFFFFFF then
          let op : Operation .W32 :=
            if neg then .CBNZ (zr x .W32) (.label l) else .CBZ (zr x .W32) (.label l)
          some ([armIselInsI (w := .W32) op], maskNone)
        else if (n == 32 || n == 64) && mask == ~~~0#n then
          let w := armWidthOf n
          let op : Operation w :=
            if neg then .CBNZ (zr x w) (.label l) else .CBZ (zr x w) (.label l)
          some ([armIselInsI (w := w) op], maskNone)
        else none

/-- Lower fused single-bit `(r &&& mask) ==/!= 0` branch into AArch64 directives. -/
def armTestJcc (neg : Bool) (n : Nat) (r : Reg) (mask : BitVec n) (l : Sym) :
    Option (List Directive × FlagMask) :=
  emitCleanPair (armTestJccIns neg n r mask l)

/-! ## 4. Dead-Low Multiply-High (`armMulHi`), Zero-Ext & Immediate Oracles -/

/-- Emit only the high product of `umulw`/`smulw` when `lo` is dead (`Instr` builder). -/
def armMulHiIns (isSigned : Bool) (n : Nat) (pa pb : PArg Reg Empty ArmCond (.bits n))
    (rd : Reg) : Option (List Instr × FlagMask) := do
  if !(n == 32 || n == 64) then none
  else
    let dhi ← match rd with | .reg d => some d | .SP => none
    let (ca, ra) ← armArgInIns .X16 pa
    let (cb, rb) ← armArgInIns .X17 pb
    if n == 32 then
      let mul64 :=
        if isSigned then armIselInsI (.SMADDL (zr .X16 .W64) (zr ra .W32) (zr rb .W32) (xzr .W64))
        else armIselInsI (.UMADDL (zr .X16 .W64) (zr ra .W32) (zr rb .W32) (xzr .W64))
      some (ca ++ cb ++ [mul64, armIselInsI (.UBFM (zr dhi .W64) (zr .X16 .W64) 32 63)], maskNone)
    else
      let mulH :=
        if isSigned then armIselInsI (.SMULH (zr dhi .W64) (zr ra .W64) (zr rb .W64))
        else armIselInsI (.UMULH (zr dhi .W64) (zr ra .W64) (zr rb .W64))
      some (ca ++ cb ++ [mulH], maskNone)

/-- High-half multiply (`umulh`/`smulh`, or `umaddl`/`smaddl .X16` + `lsr #32`). -/
def armMulHi (isSigned : Bool) (n : Nat) (pa pb : PArg Reg Empty ArmCond (.bits n))
    (rd : Reg) : Option (List Directive × FlagMask) :=
  emitCleanPair (armMulHiIns isSigned n pa pb rd)

/-- `true` when `pas` contains no `.gpr _` argument. -/
def armHasNoGprArg : {sig : List Ty} → Tup (PArg Reg Empty ArmCond) sig → Bool
  | [], () => true
  | _ :: _, (.gpr _, _) => false
  | _ :: _, (_, pas) => armHasNoGprArg pas

/-- Canonical 64-bit `AbiGprHolds` guarantee on `armGpr.op` outputs (`OPT-10a`). -/
def armZeroExtOp {sig rs : List Ty} (code : OpCode sig rs)
    (pas : Tup (PArg Reg Empty ArmCond) sig) (dsts : Tup (PDst Reg Empty ArmCond) rs) : Bool :=
  let dstOk : Bool := match rs, dsts with
    | [_], (.gpr (.reg _), ()) => true
    | _, _ => false
  if !dstOk then false
  else match code with
    | .zext _ n => [8, 16, 32, 64].contains n
    | .ofBool n => [8, 16, 32, 64].contains n
    | .cmp _ (.bits _) .bool _ => true
    | .copy .bool | .not .bool | .xor .bool => armHasNoGprArg pas
    | .and .bool =>
      armHasNoGprArg pas ||
      match pas with | (.imm false, _, ()) | (_, .imm false, ()) => true | _ => false
    | .or .bool =>
      armHasNoGprArg pas ||
      match pas with | (.imm true, _, ()) | (_, .imm true, ()) => true | _ => false
    | .copy (.bits n) => n == 32 || ((n == 8 || n == 16) && armHasNoGprArg pas)
    | .trunc _ n => n == 32 || ((n == 8 || n == 16) && armHasNoGprArg pas)
    | .lshr (.bits n) => [8, 16, 32].contains n
    | .and (.bits n) =>
      n == 32 ||
      ((n == 8 || n == 16) && match pas with
        | (.gpr (.reg _), .imm cb, ()) =>
          cb == 0#n || (cb != ~~~0#n && armIsValidLogicalImm .W32 (cb.setWidth 64))
        | (.imm ca, .gpr (.reg _), ()) =>
          ca == 0#n || (ca != ~~~0#n && armIsValidLogicalImm .W32 (ca.setWidth 64))
        | _ => false)
    | _ => match rs with
      | [.bits n] => n == 32
      | _ => false

/-- `true` when immediate `c64` at width `n` forces scratch literal load in `code` (`OPT-7c`). -/
def armPreferRegImm : {sig rs : List Ty} → OpCode sig rs → Nat → BitVec 64 → Bool
  | _, _, .add (.bits _), n, c64 =>
    if ![8, 16, 32, 64].contains n then false
    else (armAddSubImmI? false (armWidthOf n) .X16 .X16 (c64.setWidth n)).isNone
  | _, _, .sub (.bits _), n, c64 =>
    if ![8, 16, 32, 64].contains n then false
    else
      let cw : BitVec n := c64.setWidth n
      cw != 0#n && cw != ~~~0#n && (armAddSubImmI? true (armWidthOf n) .X16 .X16 cw).isNone
  | _, _, .cmp o (.bits _), n, c64 =>
    if n == 8 || n == 16 then
      let sgn := armIsSignedCmp o
      let cb : BitVec n := c64.setWidth n
      let c32 := if sgn then cb.signExtend 32 else cb.setWidth 32
      c32 != 0#32 && (armCmpImmIns? .W32 .X16 c32).isNone
    else if n == 32 || n == 64 then
      let cw : BitVec n := c64.setWidth n
      cw != 0#n && (armCmpImmIns? (armWidthOf n) .X16 cw).isNone &&
        !((o == .ult || o == .uge) && cw == (1#n <<< (n - 1)))
    else false
  | _, _, .and (.bits _), n, c64
  | _, _, .or (.bits _), n, c64
  | _, _, .xor (.bits _), n, c64 =>
    let w := armWidthOf n
    let cw : BitVec n := c64.setWidth n
    let c64' := cw.setWidth 64
    cw != 0#n && cw != ~~~0#n &&
      !armIsValidLogicalImm w c64' &&
      !((n == 8 || n == 16) && armIsValidLogicalImm .W32 (cw.signExtend 64)) &&
      !((n == 8 || n == 16) &&
        armIsValidLogicalImm .W32 (BitVec.ofNat 64 (armRepeatElement cw.toNat 32 n)))
  | _, _, .select (.bits _), n, c64 =>
    let cw : BitVec n := c64.setWidth n
    cw != 0#n && cw != 1#n && cw != ~~~0#n
  | _, _, .mul (.bits _), n, c64 =>
    let cw : BitVec n := c64.setWidth n
    let isLea61012 : Bool := !Nat.blt n 4 && (cw == 6#n || cw == 10#n || cw == 12#n)
    cw != 0#n && cw != ~~~0#n && (armPow2Shift? cw).isNone && (armPow2Plus1Shift? cw).isNone &&
      (armMulNegPow2? cw).isNone && (armMulOneMinusPow2? cw).isNone && !isLea61012
  | _, _, .udiv _, _, _ | _, _, .sdiv _, _, _ | _, _, .urem _, _, _ | _, _, .srem _, _, _
  | _, _, .udiv0 _, _, _ | _, _, .sdiv0 _, _, _ | _, _, .urem0 _, _, _ | _, _, .srem0 _, _, _ =>
    true
  | _, _, _, _, _ => false

/-- Prefer live GPR over materializing non-zero immediate in `.X17` for stores (`OPT-7c`). -/
def armPreferStoreRegImm (n : Nat) (c64 : BitVec 64) : Bool :=
  c64.setWidth n != 0#n

/-- Operand-position-aware `armPreferRegImm`: additionally prefers a live GPR for a constant
shift LHS (argument `0`, e.g. `1 <<< x`, which otherwise needs a `MOV` into `.X16` before
`LSLV`/`LSRV`/`ASRV`) and for the `select` constant `1` (`select c 1 (-1)` otherwise `MOV`s
`1` into a scratch register for `CSNEG`). -/
def armPreferRegImmArg {sig rs : List Ty} (code : OpCode sig rs) (idx n : Nat)
    (c64 : BitVec 64) : Bool :=
  armPreferRegImm code n c64 ||
    match sig, rs, code with
    | _, _, .shl (.bits _) | _, _, .lshr (.bits _) | _, _, .ashr (.bits _) => idx == 0
    | _, _, .select (.bits _) => c64.setWidth n == 1#n
    | _, _, _ => false

end LeanQbe.T.Arm64
