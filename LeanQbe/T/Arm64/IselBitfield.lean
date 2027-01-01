module

public import LeanQbe.T.Arm64.Base
public import LeanQbe.T.CleanCode
public import LeanQbe.T.Arm64.IselFlagHooks

/-!
# Arm64 Bitfield Instruction Selection (`UBFX`/`SBFX`/`UBFIZ`/`BFI`/`BFXIL`)

Standalone pure instruction selection for AArch64 32-bit and 64-bit bitfield operations via
Kraken's `UBFM`, `SBFM`, and `BFM` instructions:
* `UBFX`:  `(x >>> lsb) &&& lowMask width` (`UBFM rd, rn, #lsb, #(lsb + width - 1)`)
* `SBFX`:  `((x >>> lsb).setWidth width).signExtend w` / `(x <<< shl).sshiftRight ashr`
           (`SBFM rd, rn, #lsb, #(lsb + width - 1)`)
* `UBFIZ`: `(x &&& lowMask width) <<< lsb`
           (`UBFM rd, rn, #((w - lsb) % w), #(width - 1)`)
* `BFI`:   `(dst &&& ~~~(lowMask width <<< lsb)) ||| ((src &&& lowMask width) <<< lsb)`
           (`BFM rd, rsrc, #((w - lsb) % w), #(width - 1)`, with automatic non-aliasing move when
           `rd ≠ rdst`)
* `BFXIL`: `(dst &&& ~~~lowMask width) ||| ((src >>> lsb) &&& lowMask width)`
           (`BFM rd, rsrc, #lsb, #(lsb + width - 1)`, with automatic non-aliasing move when
           `rd ≠ rdst`)

Kept free of `*Lemmas*`, `Arm64.Isel`, and `Arm64.AsmV2` imports so `Arm64.Isel` / `Target` /
`Rega` can wire these hooks cleanly in `A6-WIRE` without import cycles.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false

public section

namespace LeanQbe.T.Arm64

open Kraken.AArch64

open LeanQbe.T

/-! ## 1. Width, Register, Mask, and Bounds Helpers -/

/-- Arm64 hardware register widths accepted by bitfield instruction selection (`32` or `64`). -/
@[expose]
def armBfWidth? : Nat → Option RegWidth
  | 32 => some .W32
  | 64 => some .W64
  | _  => none

/-- Explicit GPR guard rejecting `.SP` (while `zr` guarantees `.XZR` is never selected). -/
@[expose] def armBfRegX? (r : Reg) : Option XReg := XRegOrSp.casesOn r some none

/-- Low `width`-bit mask at bitvector width `w` (matching Kraken `maskOfLen` at `w = rw.bits`). -/
@[expose]
def armLowMask (w width : Nat) : BitVec w :=
  if width ≥ w then ~~~0#w else (1#w <<< width) - 1#w

/-- Exact ARMv8-A bitfield extract/insert bounds check: `w ∈ {32, 64}`, `1 ≤ width`, and
`lsb + width ≤ w` (matching `Kraken.AArch64.Parser.checkBitfieldBounds`). -/
@[expose]
def armBitfieldBoundsOk (w lsb width : Nat) : Bool :=
  (w == 32 || w == 64) && Nat.blt 0 width && Nat.ble (lsb + width) w

/-- Flag indicating 32-bit bitfield emitters zero bits `32..63` of `rd` (mirroring
`zeroUpper32MulAdd` / `zeroUpper32SelectNeg` / `zeroUpper32ShiftAlu`). -/
@[expose]
def armZeroUpper32Bitfield : Bool := true

/-! ## 2. Unary Bitfield Ops (`UBFX`, `SBFX`, `UBFIZ`) -/

/-- Unary AArch64 bitfield operations lowered to single-instruction `UBFM`/`SBFM`. -/
inductive ArmBitfieldOp | ubfx | sbfx | ubfiz

/-- Pure bitvector semantics of `ArmBitfieldOp` at width `w`. -/
@[expose] def ArmBitfieldOp.eval {w : Nat} (op : ArmBitfieldOp) (x : BitVec w)
    (lsb width : Nat) : BitVec w :=
  ArmBitfieldOp.casesOn op
    ((x >>> lsb) &&& armLowMask w width)
    (((x >>> lsb).setWidth width).signExtend w)
    ((x &&& armLowMask w width) <<< lsb)

/-- Emit `UBFX rd, rn, #lsb, #width` as `UBFM rd, rn, #lsb, #(lsb + width - 1)`. -/
@[expose] def armUbfxInstrI (rw : RegWidth) (rd rn : XReg) (lsb width : Nat) : Instr :=
  armIselInsI (.UBFM (zr rd rw) (zr rn rw) lsb (lsb + width - 1))

/-- Emit `SBFX rd, rn, #lsb, #width` as `SBFM rd, rn, #lsb, #(lsb + width - 1)`. -/
@[expose] def armSbfxInstrI (rw : RegWidth) (rd rn : XReg) (lsb width : Nat) : Instr :=
  armIselInsI (.SBFM (zr rd rw) (zr rn rw) lsb (lsb + width - 1))

/-- Emit `UBFIZ rd, rn, #lsb, #width` as
`UBFM rd, rn, #((rw.bits - lsb) % rw.bits), #(width - 1)`. -/
@[expose] def armUbfizInstrI (rw : RegWidth) (rd rn : XReg) (lsb width : Nat) : Instr :=
  armIselInsI (.UBFM (zr rd rw) (zr rn rw) ((rw.bits - lsb) % rw.bits) (width - 1))

/-- Emit the single Kraken `Instr` for `ArmBitfieldOp`. -/
@[expose] def armBitfieldInstrI (op : ArmBitfieldOp) (rw : RegWidth) (rd rn : XReg)
    (lsb width : Nat) : Instr :=
  ArmBitfieldOp.casesOn op (armUbfxInstrI rw rd rn lsb width)
    (armSbfxInstrI rw rd rn lsb width) (armUbfizInstrI rw rd rn lsb width)

/-- Directive wrapper for `armBitfieldInstrI`. -/
@[expose] def armBitfieldDirI (op : ArmBitfieldOp) (rw : RegWidth) (rd rn : XReg)
    (lsb width : Nat) : Directive :=
  .instr (armBitfieldInstrI op rw rd rn lsb width)

/-- Lower a unary bitfield op (`UBFX`/`SBFX`/`UBFIZ`) into a 1-instruction `Instr` list with
`maskNone` when `armBitfieldBoundsOk w lsb width` holds and `rn`, `rd` are GPRs. -/
@[expose] def armBitfieldIns (op : ArmBitfieldOp) (w : Nat) (rn : Reg) (lsb width : Nat)
    (rd : Reg) : Option (List Instr × FlagMask) :=
  if !armBitfieldBoundsOk w lsb width then none
  else
    Option.casesOn (armBfWidth? w) none fun rw =>
      Option.casesOn (armBfRegX? rn) none fun n =>
        Option.casesOn (armBfRegX? rd) none fun d =>
          some ([armBitfieldInstrI op rw d n lsb width], maskNone)

/-- Unified unary bitfield `GprIsa`-style hook returning clean directives and `maskNone`. -/
@[expose]
def armBitfield? (op : ArmBitfieldOp) (w : Nat) (rn : Reg) (lsb width : Nat) (rd : Reg) :
    Option (List Directive × FlagMask) :=
  emitCleanPair (armBitfieldIns op w rn lsb width rd)

/-- Direct `UBFX` hook: `rd := (rn >>> lsb) &&& armLowMask w width`. -/
@[expose]
def armUbfx? (w : Nat) (rn : Reg) (lsb width : Nat) (rd : Reg) :
    Option (List Directive × FlagMask) :=
  armBitfield? .ubfx w rn lsb width rd

/-- Direct `SBFX` hook: `rd := ((rn >>> lsb).setWidth width).signExtend w`. -/
@[expose]
def armSbfx? (w : Nat) (rn : Reg) (lsb width : Nat) (rd : Reg) :
    Option (List Directive × FlagMask) :=
  armBitfield? .sbfx w rn lsb width rd

/-- Direct `UBFIZ` hook: `rd := (rn &&& armLowMask w width) <<< lsb`. -/
@[expose]
def armUbfiz? (w : Nat) (rn : Reg) (lsb width : Nat) (rd : Reg) :
    Option (List Directive × FlagMask) :=
  armBitfield? .ubfiz w rn lsb width rd

/-! ## 3. Two-Operand Bitfield Insert Ops (`BFI`, `BFXIL`) -/

/-- Two-operand AArch64 bitfield insert operations lowered via `BFM`. -/
inductive ArmBitfieldInsertOp | bfi | bfxil

/-- Pure bitvector semantics of `ArmBitfieldInsertOp` at width `w`. -/
@[expose] def ArmBitfieldInsertOp.eval {w : Nat} (op : ArmBitfieldInsertOp)
    (dst src : BitVec w) (lsb width : Nat) : BitVec w :=
  let lowMask := armLowMask w width
  ArmBitfieldInsertOp.casesOn op
    (let mask := lowMask <<< lsb; (dst &&& ~~~mask) ||| ((src &&& lowMask) <<< lsb))
    ((dst &&& ~~~lowMask) ||| ((src >>> lsb) &&& lowMask))

/-- Emit `BFI rd, rn, #lsb, #width` as `BFM rd, rn, #((rw.bits - lsb) % rw.bits), #(width - 1)`. -/
@[expose] def armBfiInstrI (rw : RegWidth) (rd rn : XReg) (lsb width : Nat) : Instr :=
  armIselInsI (.BFM (zr rd rw) (zr rn rw) ((rw.bits - lsb) % rw.bits) (width - 1))

/-- Emit `BFXIL rd, rn, #lsb, #width` as `BFM rd, rn, #lsb, #(lsb + width - 1)`. -/
@[expose] def armBfxilInstrI (rw : RegWidth) (rd rn : XReg) (lsb width : Nat) : Instr :=
  armIselInsI (.BFM (zr rd rw) (zr rn rw) lsb (lsb + width - 1))

/-- Emit the single Kraken `BFM` `Instr` for `ArmBitfieldInsertOp`. -/
@[expose] def armBitfieldInsertInstrI (op : ArmBitfieldInsertOp) (rw : RegWidth) (rd rn : XReg)
    (lsb width : Nat) : Instr :=
  ArmBitfieldInsertOp.casesOn op (armBfiInstrI rw rd rn lsb width)
    (armBfxilInstrI rw rd rn lsb width)

/-- Directive wrapper for `armBitfieldInsertInstrI`. -/
@[expose] def armBitfieldInsertDirI (op : ArmBitfieldInsertOp) (rw : RegWidth) (rd rn : XReg)
    (lsb width : Nat) : Directive :=
  .instr (armBitfieldInsertInstrI op rw rd rn lsb width)

/-- Register-to-register move `ORR_s rd, xzr, rs` at width `rw`. -/
@[expose] def armBfMovInstrI (rw : RegWidth) (rd rs : XReg) : Instr :=
  armIselInsI (.ORR_s (zr rd rw) (xzr rw) (sh rs))

/-- Lower a two-operand bitfield insert op (`BFI`/`BFXIL`) into `Instr`s with `maskNone`:
* `rd = rdst`: 1-instruction in-place `BFM rd, rsrc, ...` (no scratch touched).
* `rd ≠ rdst ∧ rd ≠ rsrc`: 2-instruction `MOV rd, rdst; BFM rd, rsrc, ...` (no scratch touched).
* `rd ≠ rdst ∧ rd = rsrc`: 3-instruction `MOV x17, rsrc; MOV rd, rdst; BFM rd, x17, ...`
  (uses only `.X17`, preserving `.X16` `ScrAddr`; returns `none` if `rdst`/`rsrc` is `.X17`). -/
@[expose] def armBitfieldInsertIns (op : ArmBitfieldInsertOp) (w : Nat) (rdst rsrc : Reg)
    (lsb width : Nat) (rd : Reg) : Option (List Instr × FlagMask) :=
  if !armBitfieldBoundsOk w lsb width then none
  else
    Option.casesOn (armBfWidth? w) none fun rw =>
      Option.casesOn (armBfRegX? rdst) none fun dst =>
        Option.casesOn (armBfRegX? rsrc) none fun src =>
          Option.casesOn (armBfRegX? rd) none fun d =>
            if d == dst then
              some ([armBitfieldInsertInstrI op rw d src lsb width], maskNone)
            else if d != src then
              some ([armBfMovInstrI rw d dst,
                armBitfieldInsertInstrI op rw d src lsb width], maskNone)
            else if dst == .X17 || src == .X17 then none
            else
              some ([armBfMovInstrI rw .X17 src, armBfMovInstrI rw d dst,
                armBitfieldInsertInstrI op rw d .X17 lsb width], maskNone)

/-- Unified two-operand bitfield insert `GprIsa`-style hook returning clean directives and
`maskNone`. -/
@[expose]
def armBitfieldInsert? (op : ArmBitfieldInsertOp) (w : Nat) (rdst rsrc : Reg)
    (lsb width : Nat) (rd : Reg) : Option (List Directive × FlagMask) :=
  emitCleanPair (armBitfieldInsertIns op w rdst rsrc lsb width rd)

/-- Direct `BFI` hook:
`rd := (rdst &&& ~~~(armLowMask w width <<< lsb)) ||| ((rsrc &&& armLowMask w width) <<< lsb)`. -/
@[expose]
def armBfi? (w : Nat) (rdst rsrc : Reg) (lsb width : Nat) (rd : Reg) :
    Option (List Directive × FlagMask) :=
  armBitfieldInsert? .bfi w rdst rsrc lsb width rd

/-- Direct `BFXIL` hook:
`rd := (rdst &&& ~~~armLowMask w width) ||| ((rsrc >>> lsb) &&& armLowMask w width)`. -/
@[expose]
def armBfxil? (w : Nat) (rdst rsrc : Reg) (lsb width : Nat) (rd : Reg) :
    Option (List Directive × FlagMask) :=
  armBitfieldInsert? .bfxil w rdst rsrc lsb width rd

/-! ## 4. Mask Recognition & IR Pattern Matchers (for `A6-WIRE`) -/

/-- Recognize a contiguous low-bit mask `armLowMask w width` (`1 ≤ width ≤ w`). -/
@[expose]
def armLowMaskWidth? {w : Nat} (mask : BitVec w) : Option Nat :=
  if mask == 0#w then none
  else if mask == ~~~0#w then
    if Nat.blt 0 w then some w else none
  else
    let k := Nat.log2 (mask.toNat + 1)
    if Nat.blt 0 k && Nat.ble k w && (armLowMask w k == mask) then some k else none

/-- Fuel-bounded trailing-zero count on a positive `Nat`. -/
@[expose] def armCtzNat (n fuel : Nat) : Nat :=
  Nat.rec (fun _ => 0) (fun _ ih m => if m % 2 == 0 then 1 + ih (m / 2) else 0) fuel n

/-- Recognize a contiguous shifted field mask `armLowMask w width <<< lsb`
(`w ∈ {32, 64}`, `1 ≤ width`, `lsb + width ≤ w`), returning `(lsb, width)`. -/
@[expose] def armShiftedMask? {w : Nat} (fieldMask : BitVec w) : Option (Nat × Nat) :=
  if fieldMask == 0#w then none
  else
    let lsb := armCtzNat fieldMask.toNat w
    Option.casesOn (armLowMaskWidth? (fieldMask >>> lsb)) none fun width =>
      if armBitfieldBoundsOk w lsb width && ((armLowMask w width <<< lsb) == fieldMask) then
        some (lsb, width)
      else none

/-- Match `(x >>> lsb) &&& mask` and lower to `UBFX` (clamping `width` to `w - lsb` when
`lsb < w`). -/
@[expose] def armMatchUbfx? (w lsb : Nat) (mask : BitVec w) (rn rd : Reg) :
    Option (List Directive × FlagMask) :=
  if !Nat.blt lsb w then none
  else Option.casesOn (armLowMaskWidth? mask) none fun width =>
    armUbfx? w rn lsb (min width (w - lsb)) rd

/-- Match `sext srcW w (trunc w srcW (x >>> lsb))` and lower to `SBFX`. -/
@[expose] def armMatchSbfxExt? (w srcW lsb : Nat) (rn rd : Reg) :
    Option (List Directive × FlagMask) :=
  armSbfx? w rn lsb srcW rd

/-- Match `(x <<< shlAmt).sshiftRight ashrAmt` (`shlAmt ≤ ashrAmt < w`) and lower to `SBFX` with
`width = w - ashrAmt` and `lsb = ashrAmt - shlAmt`. -/
@[expose] def armMatchSbfxShift? (w shlAmt ashrAmt : Nat) (rn rd : Reg) :
    Option (List Directive × FlagMask) :=
  if Nat.ble shlAmt ashrAmt && Nat.blt ashrAmt w then
    armSbfx? w rn (ashrAmt - shlAmt) (w - ashrAmt) rd
  else none

/-- Match `(x &&& mask) <<< lsb` and lower to `UBFIZ` (clamping `width` to `w - lsb` when
`lsb < w`). -/
@[expose] def armMatchUbfiz? (w : Nat) (mask : BitVec w) (lsb : Nat) (rn rd : Reg) :
    Option (List Directive × FlagMask) :=
  if !Nat.blt lsb w then none
  else Option.casesOn (armLowMaskWidth? mask) none fun width =>
    armUbfiz? w rn lsb (min width (w - lsb)) rd

/-- Match `(dst &&& clearMask) ||| ((src &&& lowMask) <<< lsb)` and lower to `BFI`. -/
@[expose] def armMatchBfi? (w : Nat) (clearMask lowMask : BitVec w) (lsb : Nat)
    (rdst rsrc rd : Reg) : Option (List Directive × FlagMask) :=
  if !Nat.blt lsb w then none
  else Option.casesOn (armLowMaskWidth? lowMask) none fun width =>
    let effWidth := min width (w - lsb)
    if clearMask == ~~~(armLowMask w effWidth <<< lsb) then
      armBfi? w rdst rsrc lsb effWidth rd
    else none

/-- Match `(dst &&& clearMask) ||| ((src >>> lsb) &&& lowMask)` and lower to `BFXIL`. -/
@[expose] def armMatchBfxil? (w : Nat) (clearMask lowMask : BitVec w) (lsb : Nat)
    (rdst rsrc rd : Reg) : Option (List Directive × FlagMask) :=
  if !Nat.blt lsb w then none
  else Option.casesOn (armLowMaskWidth? lowMask) none fun width =>
    if clearMask == ~~~lowMask then armBfxil? w rdst rsrc lsb width rd else none

end LeanQbe.T.Arm64
