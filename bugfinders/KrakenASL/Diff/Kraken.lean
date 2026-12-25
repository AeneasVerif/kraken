module

public import KrakenASL.Proofs.Headline
public import Kraken.AArch64.Print

/-!
# Differential testing: Kraken against the translated spec

`lake exe kraken_asl_diff SEED COUNT` runs random instructions in the encoder's scope
(`Instr.inScope`) from random states through Kraken's `Instr.interp` and, encoded, through the
spec's `KrakenASL.step` from the proved witness state (`witness`, `witness_ok`), and compares
general-purpose registers, SP, NZCV, the PC and data memory.

Each side runs twice where it is nondeterministic (Kraken's `undefined`, the spec's `ARBITRARY`),
with all-zeros and all-ones choices; a component is *determined* on a side when both runs agree.
Verdicts:

- `UNSOUND`: Kraken determines a component the spec determines differently, or completes where the
  spec faults or fails.
- `INCOMPLETE`: the spec determines a component Kraken does not, or Kraken faults where the spec
  completes. An error unless the instruction is listed in `imprecise` (`RATCHET.md`).

`lake exe kraken_asl_diff hw SEED COUNT` prints tests as JSON lines (class, word, address, branch
target, initial state, and both sides' outcomes) for `translate/hw-diff.py`, which runs each word on
an AArch64 processor or under QEMU and compares. They cycle through the classes and keep every
address in a window the harness can map (`rndHwTest`). `lake exe kraken_asl_diff hwtag SEED N`
prints `N` such tests of each of a few loads and stores with the base register's top byte set to a
tag, for the harness's check of the known difference on tagged data addresses (GAP-2).
`lake exe kraken_asl_diff hwkind KIND SEED N` prints more such tests (tagged branches, misaligned
SP, pairs straddling an unmapped chunk, CONSTRAINED UNPREDICTABLE shapes) for
`translate/hw-session.py`, which checks in their inputs and judges hardware results.
`lake exe kraken_asl_diff hwcfg CFG SEED N` prints tests with the spec's outcomes in other EL1
configurations, for the session's `kvm` step (`hwCfgMain`).

`lake exe kraken_asl_diff asm SEED COUNT` prints random instructions as Kraken's printer writes
them, each with its address and the encoder's word, for `translate/check-encodings.py`, which
assembles the text with GNU as and clang and compares the words. After the `COUNT` random ones it
prints, with encodings, every prefetch operation in both `PRFM` forms (36 more lines).

This is a test, not a proof: two oracle choices can miss a value that happens to agree under both.
-/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Diff

open KrakenASL KrakenASL.Spec

abbrev R := StateM StdGen

def rnd (n : Nat) : R Nat := modifyGet fun g => randNat g 0 (n - 1)

/-- A 64-bit value, biased towards edge cases. -/
def rnd64 : R (BitVec 64) := do
  match ← rnd 9 with
  | 0 => return 0
  | 1 => return BitVec.allOnes 64
  | 2 => return BitVec.ofNat 64 (← rnd 256)
  -- Small values often: shift amounts around the widths (31, 32, 63, 64).
  | 3 => return BitVec.ofNat 64 (← rnd 66)
  | 4 => return BitVec.ofNat 64 (2 ^ (← rnd 64))
  | 5 => return -(BitVec.ofNat 64 (2 ^ (← rnd 64)))
  | _ => return BitVec.ofNat 64 ((← rnd (2 ^ 32)) * 2 ^ 32 + (← rnd (2 ^ 32)))

def rndBool : R Bool := return (← rnd 2) == 1

def memBase : BitVec 64 := 0x100000
def memSize : Nat := 256
def codeBase : Nat := 0x400000

def xregs : Array XReg := #[.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7, .X8, .X9, .X10, .X11, .X12, .X13,
  .X14, .X15, .X16, .X17, .X18, .X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29, .X30]

def rndState : R MachineData := do
  let mut regs : Reg64s := {}
  for r in xregs do regs := regs.setXReg r (← rnd64)
  -- SP is 16-byte aligned, as the procedure call standard keeps it.
  regs := { regs with SP := UInt64.ofBitVec ((← rnd64) &&& ~~~0xF) }
  let mut m : Mem 64 := ∅
  for i in [0:memSize] do m := m.insert (memBase + BitVec.ofNat 64 i) (UInt8.ofNat (← rnd 256))
  return { regs, status := ⟨← rndBool, ← rndBool, ← rndBool, ← rndBool⟩, dmem := m }

def rndRegOrSp (w : RegWidth) : R (RegOrSp w) := do
  let k ← rnd 32
  return if h : k < 31 then .low (.reg xregs[k]) w else .low .SP w

def rndRegOrZr (w : RegWidth) : R (RegOrZr w) := do
  let k ← rnd 32
  return if h : k < 31 then .low (.reg xregs[k]) w else .low .XZR w

def condCodes : Array CondCode :=
  #[.EQ, .NE, .CS, .CC, .MI, .PL, .VS, .VC, .HI, .LS, .GE, .LT, .GT, .LE, .AL, .NV]

/-- The label of the address `a`: `Lx` and the address in hexadecimal. -/
def labelAt (a : Int64) : Label := "Lx" ++ String.ofList (Nat.toDigits 16 a.toBitVec.toNat)

/-- The address `a` as a target: usually a label at it (as a program would write it and Kraken's
parser reads it); otherwise a label plus a constant, the constant expression `pc + (a - pc)`, `.`
plus a constant, or a difference of labels. Kraken reads all of them as the address `a`
(`evalBranchTarget`). Only the label is in `ConstExpr.parserForm`; the others are excluded
(`Instr.excluded`), and `translate/check-encodings.py` reports what assemblers make of them
(`ASL_FINDINGS.md`, finding 16). -/
def rndAddr (pc : Int64) (a : Int64) : R ConstExpr := do
  let lbl (x : Int64) : ConstExpr := .label (labelAt x)
  let k := Int64.ofInt (4 * (((← rnd 16) : Int) - 8))
  match ← rnd 8 with
  | 0 => return .add (.int64 pc) (.int64 (a - pc))
  | 1 => return .add (lbl (a - k)) (.int64 k)
  | 2 => return .add .after_current_instruction (.int64 (a - pc - 4))
  | 3 => return .sub (lbl (a + pc)) (lbl pc)
  | _ => return lbl a

/-- A branch target within reach of a `bits`-bit word-offset field: a literal offset (`b #off`),
or an address (`rndAddr`: usually a label), so both forms of `evalBranchTarget` are tested.
One in 16 is misaligned and possibly out of range, which the encoder must reject. -/
def rndTarget (bits : Nat) (pc : Int64) : R ConstExpr := do
  let reach : Int := 2 ^ (bits + 1)
  let off : Int := 4 * ((← rnd (2 ^ bits)) : Int) - reach
  let off := if (← rnd 16) == 0 then off * 2 + 1 else off
  let off64 := Int64.ofInt off
  if ← rndBool then return .int64 off64 else rndAddr pc (pc + off64)

/-- A move-wide shift valid at width `w`. -/
def rndMovShift : (w : RegWidth) → R (MovShift w)
  | .W32 => return if (← rnd 2) == 0 then .LSL0 else .LSL16
  | .W64 => return match (← rnd 4) with | 0 => .LSL0 | 1 => .LSL16 | 2 => .LSL32 | _ => .LSL48

/-- An `ADR` target: a literal offset (`adr x0, #off`) or an address (`pc + off`), within the
21-bit byte-offset field's reach; one in 16 possibly out of range, which the encoder must reject. -/
def rndAdrTarget (pc : Int64) : R ConstExpr := do
  let off : Int := ((← rnd (2 ^ 21)) : Int) - 2 ^ 20
  let off := if (← rnd 16) == 0 then off * 4 else off
  let off64 := Int64.ofInt off
  if ← rndBool then return .int64 off64 else rndAddr pc (pc + off64)

/-- An `ADRP` target: a literal page offset (`adrp x0, #off`, a multiple of 4096, one in 16 not), an
address (`pc + off`, any alignment), or the page of one (`:pg_hi21:`), within reach of the 21-bit
page-offset field; one in 16 possibly out of range. One in 4 is in the instruction's page or a
neighbour, where an address near the page boundary tells the page arithmetic from plain
`pc + off`. -/
def rndAdrpTarget (pc : Int64) : R ConstExpr := do
  let pages : Int := ((← rnd (2 ^ 21)) : Int) - 2 ^ 20
  let pages := if (← rnd 16) == 0 then pages * 4 else pages
  let near ← rnd 4
  let nearPage ← rnd 3
  let pages := if near == 0 then (nearPage : Int) - 1 else pages
  let lit := pages * 4096 + (if (← rnd 16) == 0 then 2048 else 0)
  let addr : Int := pages * 4096 + ((← rnd 4096) : Int) - 2048
  match ← rnd 3 with
  | 0 => return .int64 (Int64.ofInt lit)
  | 1 => rndAddr pc (pc + Int64.ofInt addr)
  | _ => return .pg_hi21 (← rndAddr pc (pc + Int64.ofInt addr))

/-- A logical immediate at width `w`: usually the value of random fields (one in 8 is a random
64-bit constant, which the encoder must reject unless it is a logical immediate). At 32 bits the
upper half is all zeros or, one time in 4, all ones, as assemblers accept. -/
def rndLogImm (w : RegWidth) : R ConstExpr := do
  let n0 ← rnd 2
  let n := if w = .W64 then BitVec.ofNat 1 n0 else 0
  let immr := BitVec.ofNat 6 (← rnd 64)
  let imms := BitVec.ofNat 6 (← rnd 64)
  let any := Int64.ofNat (← rnd (2 ^ 64))
  let upper ← rnd 4
  if (← rnd 8) == 0 then return .int64 any
  match bitmaskImm w.bits n immr imms with
  | some m =>
    let hi : Nat := if w = .W32 ∧ upper == 0 then 0xffffffff00000000 else 0
    return .int64 (Int64.ofNat (m.toNat + hi))
  | none => return .int64 any

/-- A shifted-register operand at width `w`: any shift type; the amount is usually in range, often
at its ends (0, `w - 1`), and one in 16 out of range (`w`, 64 or -1), which the encoder must
reject. -/
def rndShiftReg (w : RegWidth) : R (ShiftRegExpr w) := do
  let reg ← rndRegOrZr w
  let shift := match ← rnd 4 with | 0 => ShiftType.LSL | 1 => .LSR | 2 => .ASR | _ => .ROR
  let kind ← rnd 16
  let bad ← rnd 3
  let ok ← rnd w.bits
  let amount : Int := match kind with
    | 0 => match bad with | 0 => (w.bits : Int) | 1 => 64 | _ => -1
    | 1 => 0
    | 2 => (w.bits : Int) - 1
    | _ => (ok : Int)
  return ⟨reg, Int64.ofInt amount, shift⟩
def extTypes : Array Kraken.AArch64.ExtendType := #[.UXTB, .UXTH, .UXTW, .UXTX, .SXTB, .SXTH, .SXTW, .SXTX]
def extAmounts : Array ExtendAmount := #[.E0, .E1, .E2, .E3, .E4]

/-- An extended-register operand at width `w`. The register's width is usually the one clang
requires; at 64 bits one in 4 is the other width, which only GNU as accepts (`extRegFits`); one in
8 is random, which the encoder must reject unless it fits. -/
def rndExtReg (w : RegWidth) : R ExtRegExpr := do
  let t := extTypes[← rnd 8]?.getD .UXTB
  let a := extAmounts[← rnd 5]?.getD .E0
  let fit : RegWidth := if w = .W64 ∧ (t = .UXTX ∨ t = .SXTX) then .W64 else .W32
  let fit := if w = .W64 ∧ (← rnd 4) == 0 then (if fit = .W64 then .W32 else .W64) else fit
  let odd := (← rnd 8) == 0
  let any := if ← rndBool then RegWidth.W64 else .W32
  let rw : RegWidth := if odd then any else fit
  return ⟨⟨rw, ← rndRegOrZr rw⟩, ⟨t, a⟩⟩
/-- A shifted-register operand of an add/subtract at width `w`: `LSL`, `LSR` or `ASR` by `#0` to
`#w-1`, with 0 and `w-1` each one time in 16; one in 16 is out of range (`ROR`, or an amount of `w`,
64 or -1), which the encoder must reject. -/
def rndAddShiftReg (w : RegWidth) : R (ShiftRegExpr w) := do
  let r ← rndRegOrZr w
  let st := match ← rnd 3 with | 0 => Kraken.AArch64.ShiftType.LSL | 1 => .LSR | _ => .ASR
  let kind ← rnd 16
  let bad ← rnd 4
  let mid ← rnd w.bits
  let (st, amt) : Kraken.AArch64.ShiftType × Int := if kind == 0 then (st, 0) else if kind == 1 then (st, w.bits - 1)
    else if kind == 2 then (match bad with | 0 => (.ROR, mid) | 1 => (st, w.bits) | 2 => (st, 64) | _ => (st, -1))
    else (st, mid)
  return ⟨r, Int64.ofInt amt, st⟩

/-- A general register that is neither `b` nor `r`. -/
def pickOther {w} (b : RegOrSp .W64) (r : RegOrZr w) : RegOrZr w :=
  match xregs.toList.find? (fun x => !sameReg b (RegOrZr.low (.reg x) w) && r.base != .reg x) with
  | some x => .low (.reg x) w
  | none => .low .XZR w

/-- Every prefetch operation Kraken has. -/
def prefetchOps : Array PrefetchOp := #[.pldl1keep, .pldl1strm, .pldl2keep, .pldl2strm, .pldl3keep,
  .pldl3strm, .plil1keep, .plil1strm, .plil2keep, .plil2strm, .plil3keep, .plil3strm, .pstl1keep,
  .pstl1strm, .pstl2keep, .pstl2strm, .pstl3keep, .pstl3strm]

/-- Every barrier option Kraken has (`DMB`, `DSB`). -/
def barrierOps : Array BarrierOp := #[.sy, .st, .ld, .ish, .ishst, .ishld, .nsh, .nshst, .nshld,
  .osh, .oshst, .oshld]

/-- The classes a test is of: those of `encoderClasses`, but the generic hint, whose one word in
scope is `NOP`'s (`encodeBarrier`). A test of an instruction is of its first encoding, so a word is
tested once (on hardware, and against assemblers); the main mode also runs the spec on the other
encodings. -/
def testClasses : List String := encoderClasses.filter (· != "instr_hint")

/-- A random instruction in scope, at `pc`. Grows with `Instr.inScope`. Each case `k` is one class of
`encoderClasses`; `cls?` forces it (the hardware mode cycles through them so that each runs). -/
def rndInstr (pc : Int64) (cls? : Option Nat := none) : R Instr := do
  let w := if ← rndBool then RegWidth.W64 else .W32
  let k ← rnd 137
  let k := cls?.getD k
  match k with
  | 57 => return ⟨w, .ADD_e (← rndRegOrSp w) (← rndRegOrSp w) (.ext (← rndExtReg w))⟩
  | 58 => return ⟨w, .ADDS_e (← rndRegOrZr w) (← rndRegOrSp w) (.ext (← rndExtReg w))⟩
  | 59 => return ⟨w, .SUB_e (← rndRegOrSp w) (← rndRegOrSp w) (.ext (← rndExtReg w))⟩
  | 60 => return ⟨w, .SUBS_e (← rndRegOrZr w) (← rndRegOrSp w) (.ext (← rndExtReg w))⟩
  | 11 | 12 | 13 =>
    -- Move wide; one in 16 immediates is out of range, which the encoder must reject.
    let bad := (← rnd 16) == 0
    let edge : Int := (← rnd 3) * 65536 - 1
    let ok : Int := ← rnd 65536
    let v := if bad then edge else ok
    let c : ConstExpr := .int64 (Int64.ofInt v)
    let r ← rndRegOrZr w
    let sh ← rndMovShift w
    return match k with
      | 11 => ⟨w, .MOVZ r c sh⟩
      | 12 => ⟨w, .MOVN r c sh⟩
      | _ => ⟨w, .MOVK r c sh⟩
  | 1 => return ⟨.W64, .B (← rndTarget 26 pc)⟩
  | 2 => return ⟨.W64, .BL (← rndTarget 26 pc)⟩
  | 3 => return ⟨.W64, .B_cond (condCodes[← rnd 16]?.getD .AL) (← rndTarget 19 pc)⟩
  | 4 => return ⟨w, .CBZ (← rndRegOrZr w) (← rndTarget 19 pc)⟩
  | 5 => return ⟨w, .CBNZ (← rndRegOrZr w) (← rndTarget 19 pc)⟩
  | 6 => return ⟨w, .TBZ (← rndRegOrZr w) (← rnd 64) (← rndTarget 14 pc)⟩
  | 7 => return ⟨w, .TBNZ (← rndRegOrZr w) (← rnd 64) (← rndTarget 14 pc)⟩
  | 8 => return ⟨.W64, .BR (← rndRegOrZr .W64)⟩
  | 9 => return ⟨.W64, .BLR (← rndRegOrZr .W64)⟩
  | 10 => return ⟨.W64, .RET (← rndRegOrZr .W64)⟩
  | 14 => return ⟨w, .CSEL (← rndRegOrZr w) (← rndRegOrZr w) (← rndRegOrZr w) (condCodes[← rnd 16]?.getD .AL)⟩
  | 15 => return ⟨w, .CSINC (← rndRegOrZr w) (← rndRegOrZr w) (← rndRegOrZr w) (condCodes[← rnd 16]?.getD .AL)⟩
  | 16 => return ⟨w, .CSINV (← rndRegOrZr w) (← rndRegOrZr w) (← rndRegOrZr w) (condCodes[← rnd 16]?.getD .AL)⟩
  | 17 => return ⟨w, .CSNEG (← rndRegOrZr w) (← rndRegOrZr w) (← rndRegOrZr w) (condCodes[← rnd 16]?.getD .AL)⟩
  | 18 => return ⟨.W64, .ADR (← rndRegOrZr .W64) (← rndAdrTarget pc)⟩
  | 19 => return ⟨.W64, .ADRP (← rndRegOrZr .W64) (← rndAdrpTarget pc)⟩
  | 23 => return ⟨w, .AND_i (← rndRegOrSp w) (← rndRegOrZr w) (← rndLogImm w)⟩
  | 24 => return ⟨w, .ORR_i (← rndRegOrSp w) (← rndRegOrZr w) (← rndLogImm w)⟩
  | 25 => return ⟨w, .EOR_i (← rndRegOrSp w) (← rndRegOrZr w) (← rndLogImm w)⟩
  | 26 => return ⟨w, .ANDS_i (← rndRegOrZr w) (← rndRegOrZr w) (← rndLogImm w)⟩
  | 27 => return ⟨w, .ADC (← rndRegOrZr w) (← rndRegOrZr w) (← rndRegOrZr w)⟩
  | 28 => return ⟨w, .ADCS (← rndRegOrZr w) (← rndRegOrZr w) (← rndRegOrZr w)⟩
  | 29 => return ⟨w, .SBC (← rndRegOrZr w) (← rndRegOrZr w) (← rndRegOrZr w)⟩
  | 30 => return ⟨w, .SBCS (← rndRegOrZr w) (← rndRegOrZr w) (← rndRegOrZr w)⟩
  | 31 | 32 | 33 | 34 =>
    -- Conditional compare; an immediate of 32 or 33, or an `nzcv` of 16, is out of range, which the
    -- encoder must reject.
    let n ← rndRegOrZr w
    let m ← rndRegOrZr w
    let imm ← rnd 34
    let nzcv ← rnd 17
    let cc := condCodes[← rnd 16]?.getD .AL
    return match k with
      | 31 => ⟨w, .CCMP_reg n m nzcv cc⟩
      | 32 => ⟨w, .CCMP_imm n imm nzcv cc⟩
      | 33 => ⟨w, .CCMN_reg n m nzcv cc⟩
      | _ => ⟨w, .CCMN_imm n imm nzcv cc⟩
  | 35 => return ⟨w, .MADD (← rndRegOrZr w) (← rndRegOrZr w) (← rndRegOrZr w) (← rndRegOrZr w)⟩
  | 36 => return ⟨w, .MSUB (← rndRegOrZr w) (← rndRegOrZr w) (← rndRegOrZr w) (← rndRegOrZr w)⟩
  | 37 => return ⟨.W64, .SMULH (← rndRegOrZr .W64) (← rndRegOrZr .W64) (← rndRegOrZr .W64)⟩
  | 38 => return ⟨.W64, .UMULH (← rndRegOrZr .W64) (← rndRegOrZr .W64) (← rndRegOrZr .W64)⟩
  | 39 => return ⟨.W64, .SMADDL (← rndRegOrZr .W64) (← rndRegOrZr .W32) (← rndRegOrZr .W32) (← rndRegOrZr .W64)⟩
  | 40 => return ⟨.W64, .UMADDL (← rndRegOrZr .W64) (← rndRegOrZr .W32) (← rndRegOrZr .W32) (← rndRegOrZr .W64)⟩
  | 41 => return ⟨.W64, .SMSUBL (← rndRegOrZr .W64) (← rndRegOrZr .W32) (← rndRegOrZr .W32) (← rndRegOrZr .W64)⟩
  | 42 => return ⟨.W64, .UMSUBL (← rndRegOrZr .W64) (← rndRegOrZr .W32) (← rndRegOrZr .W32) (← rndRegOrZr .W64)⟩
  | 43 => return ⟨w, .UDIV (← rndRegOrZr w) (← rndRegOrZr w) (← rndRegOrZr w)⟩
  | 44 => return ⟨w, .SDIV (← rndRegOrZr w) (← rndRegOrZr w) (← rndRegOrZr w)⟩
  | 45 => return ⟨w, .AND_s (← rndRegOrZr w) (← rndRegOrZr w) (← rndShiftReg w)⟩
  | 46 => return ⟨w, .BIC_s (← rndRegOrZr w) (← rndRegOrZr w) (← rndShiftReg w)⟩
  | 47 => return ⟨w, .ORR_s (← rndRegOrZr w) (← rndRegOrZr w) (← rndShiftReg w)⟩
  | 48 => return ⟨w, .ORN_s (← rndRegOrZr w) (← rndRegOrZr w) (← rndShiftReg w)⟩
  | 49 => return ⟨w, .EOR_s (← rndRegOrZr w) (← rndRegOrZr w) (← rndShiftReg w)⟩
  | 50 => return ⟨w, .EON_s (← rndRegOrZr w) (← rndRegOrZr w) (← rndShiftReg w)⟩
  | 51 => return ⟨w, .ANDS_s (← rndRegOrZr w) (← rndRegOrZr w) (← rndShiftReg w)⟩
  | 52 => return ⟨w, .BICS_s (← rndRegOrZr w) (← rndRegOrZr w) (← rndShiftReg w)⟩
  | 53 | 54 | 55 =>
    -- Bitfield moves; `immr`, `imms` usually below the width, one in 16 up to 64 (rejected at 32
    -- bits) and one in 32 up to 128 (always rejected).
    let fld : R Nat := do
      match ← rnd 32 with
      | 0 => rnd 128
      | 1 | 2 => rnd 64
      | _ => rnd w.bits
    let d ← rndRegOrZr w
    let n ← rndRegOrZr w
    let immr ← fld
    let imms ← fld
    return match k with
      | 53 => ⟨w, .SBFM d n immr imms⟩
      | 54 => ⟨w, .BFM d n immr imms⟩
      | _ => ⟨w, .UBFM d n immr imms⟩
  | 56 =>
    let lsb ← if (← rnd 16) == 0 then rnd 128 else rnd w.bits
    return ⟨w, .EXTR (← rndRegOrZr w) (← rndRegOrZr w) (← rndRegOrZr w) lsb⟩
  | 61 => return ⟨w, .LSLV (← rndRegOrZr w) (← rndRegOrZr w) (← rndRegOrZr w)⟩
  | 62 => return ⟨w, .LSRV (← rndRegOrZr w) (← rndRegOrZr w) (← rndRegOrZr w)⟩
  | 63 => return ⟨w, .ASRV (← rndRegOrZr w) (← rndRegOrZr w) (← rndRegOrZr w)⟩
  | 64 => return ⟨w, .RORV (← rndRegOrZr w) (← rndRegOrZr w) (← rndRegOrZr w)⟩
  | 65 => return ⟨w, .CLZ (← rndRegOrZr w) (← rndRegOrZr w)⟩
  | 66 => return ⟨w, .CLS (← rndRegOrZr w) (← rndRegOrZr w)⟩
  | 67 => return ⟨w, .RBIT (← rndRegOrZr w) (← rndRegOrZr w)⟩
  | 68 => return ⟨w, .REV (← rndRegOrZr w) (← rndRegOrZr w)⟩
  | 69 => return ⟨w, .REV16 (← rndRegOrZr w) (← rndRegOrZr w)⟩
  | 70 => return ⟨.W64, .REV32 (← rndRegOrZr .W64) (← rndRegOrZr .W64)⟩
  | 71 => return ⟨w, .ADD_s (← rndRegOrZr w) (← rndRegOrZr w) (← rndAddShiftReg w)⟩
  | 72 => return ⟨w, .ADDS_s (← rndRegOrZr w) (← rndRegOrZr w) (← rndAddShiftReg w)⟩
  | 73 => return ⟨w, .SUB_s (← rndRegOrZr w) (← rndRegOrZr w) (← rndAddShiftReg w)⟩
  | 74 => return ⟨w, .SUBS_s (← rndRegOrZr w) (← rndRegOrZr w) (← rndAddShiftReg w)⟩
  | 75 | 76 =>
    -- The offset: zero, small, anywhere in the field, or one the field cannot hold (no encoding).
    -- `memFix` points the base at the data memory.
    let bytes := (w : MemWidth).bytes
    let kind ← rnd 4
    let small ← rnd 32
    let any ← rnd 4096
    let odd ← rnd 512
    let off : Int := match kind with
      | 0 => 0
      | 1 => bytes * small
      | 2 => bytes * any
      | _ => (odd : Int) - 256
    let a : AddrExpr := ⟨← rndRegOrSp .W64, .imm ⟨.int64 (Int64.ofInt off), none⟩⟩
    if k == 75 then return ⟨w, .LDR (← rndRegOrZr w) (.addr a)⟩
    else return ⟨w, .STR (← rndRegOrZr w) a⟩
  | 77 | 78 | 79 | 80 =>
    -- Pre- and post-indexed: an offset anywhere in the signed 9-bit field, or one it cannot hold
    -- (no encoding). A transfer register that is also the base (not SP) is excluded
    -- (`Instr.unpredictable`), so the transfer register is then the zero register.
    let wide ← rnd 8
    let r1 ← rnd 1024
    let r2 ← rnd 512
    let off : Int := if wide == 0 then (r1 : Int) - 512 else (r2 : Int) - 256
    let ix : Index := if k == 77 || k == 79 then .Pre else .Post
    let base ← rndRegOrSp .W64
    let r ← rndRegOrZr w
    let r := if sameReg base r then RegOrZr.low .XZR w else r
    let a : AddrExpr := ⟨base, .imm ⟨.int64 (Int64.ofInt off), some ix⟩⟩
    if k ≤ 78 then return ⟨w, .LDR r (.addr a)⟩
    else return ⟨w, .STR r a⟩
  | 81 | 82 | 83 | 84 | 85 | 86 | 87 | 88 | 89 =>
    -- Unscaled: the offset is anywhere in `-256` to `255` (negative ones, and ones that are not a
    -- multiple of the size, included), its ends, or (one time in 8) out of range (no encoding).
    -- `memFix` points the base at the data memory.
    let kind ← rnd 8
    let o ← rnd 512
    let big ← rnd 4096
    let lo ← rndBool
    let off : Int := match kind with
      | 0 => (big : Int) - 2048
      | 1 => if lo then -256 else 255
      | _ => (o : Int) - 256
    let a : UnscaledAddrExpr := ⟨← rndRegOrSp .W64, .int64 (Int64.ofInt off)⟩
    match k with
    | 81 => return ⟨w, .LDUR (← rndRegOrZr w) a⟩
    | 82 => return ⟨w, .STUR (← rndRegOrZr w) a⟩
    | 83 => return ⟨.W32, .LDURB (← rndRegOrZr .W32) a⟩
    | 84 => return ⟨.W32, .STURB (← rndRegOrZr .W32) a⟩
    | 85 => return ⟨.W32, .LDURH (← rndRegOrZr .W32) a⟩
    | 86 => return ⟨.W32, .STURH (← rndRegOrZr .W32) a⟩
    | 87 => return ⟨w, .LDURSB (← rndRegOrZr w) a⟩
    | 88 => return ⟨w, .LDURSH (← rndRegOrZr w) a⟩
    | _ => return ⟨.W64, .LDURSW (← rndRegOrZr .W64) a⟩
  | 90 | 91 =>
    -- Register offset: any extension (with the index register width assemblers require), a shift
    -- of 0 or the access size's log2, or (rarely) another shift, which has no encoding.
    let t : MemExtendType := match ← rnd 4 with
      | 0 => .UXTW | 1 => .SXTW | 2 => .UXTX | _ => .SXTX
    let amt : MemExtendAmount := match ← rnd 8 with
      | 0 => .E1 | 1 | 2 | 3 => .E0 | _ => if w == .W64 then .E3 else .E2
    let rw := t.regWidth
    let base ← rndRegOrSp .W64
    let rr ← rndRegOrZr rw
    -- (an index that is also the base would defeat `memFix`; use the zero register then)
    let rr := if sameReg base rr then RegOrZr.low .XZR rw else rr
    let er : MemExtRegExpr := ⟨⟨rw, rr⟩, ⟨t, amt⟩⟩
    let a : AddrExpr := ⟨base, .reg er⟩
    if k == 90 then return ⟨w, .LDR (← rndRegOrZr w) (.addr a)⟩
    else return ⟨w, .STR (← rndRegOrZr w) a⟩
  | 92 | 93 | 94 | 95 | 96 | 97 | 98 | 99 | 100 | 101 | 102 | 103 | 104 | 105 | 106 | 107 | 108 | 109
  | 110 | 111 | 112 =>
    -- Byte, halfword and sign-extending, immediate offset: unsigned offset (zero, small, anywhere in
    -- the scaled field, or one it cannot hold), pre- or post-index (anywhere in the signed 9-bit
    -- field, or out of it). A transfer register that is also the base (not SP) of a writeback form
    -- is excluded (`Instr.unpredictable`), so the transfer register is then the zero register.
    -- (cases 92-112: operation `(k - 92) / 3`, addressing mode `(k - 92) % 3`)
    let op := (k - 92) / 3
    let bytes : Int := match op with
      | 0 | 1 | 4 => 1
      | 2 | 3 | 5 => 2
      | _ => 4
    let ix : Option Index := match (k - 92) % 3 with
      | 0 => none
      | 1 => some .Pre
      | _ => some .Post
    let kind ← rnd 4
    let small ← rnd 32
    let any ← rnd 4096
    let odd ← rnd 512
    let wide ← rnd 8
    let r1 ← rnd 1024
    let off : Int := match ix with
      | none => match kind with
        | 0 => 0
        | 1 => bytes * small
        | 2 => bytes * any
        | _ => (odd : Int) - 256
      | some _ => if wide == 0 then (r1 : Int) - 512 else (odd : Int) - 256
    let base ← rndRegOrSp .W64
    let a : AddrExpr := ⟨base, .imm ⟨.int64 (Int64.ofInt off), ix⟩⟩
    let fix {w} (r : RegOrZr w) : RegOrZr w :=
      if ix.isSome && sameReg base r then RegOrZr.low .XZR w else r
    match op with
    | 0 => return ⟨.W32, .LDRB (fix (← rndRegOrZr .W32)) a⟩
    | 1 => return ⟨.W32, .STRB (fix (← rndRegOrZr .W32)) a⟩
    | 2 => return ⟨.W32, .LDRH (fix (← rndRegOrZr .W32)) a⟩
    | 3 => return ⟨.W32, .STRH (fix (← rndRegOrZr .W32)) a⟩
    | 4 => return ⟨w, .LDRSB (fix (← rndRegOrZr w)) a⟩
    | 5 => return ⟨w, .LDRSH (fix (← rndRegOrZr w)) a⟩
    | _ => return ⟨.W64, .LDRSW (fix (← rndRegOrZr .W64)) (.addr a)⟩
  | 113 | 114 =>
    -- Load (literal) from a label: a multiple of 4 from the instruction within the 19-bit field's
    -- reach (anywhere, or at an end), just out of reach, or misaligned (no encoding). `rndTest`
    -- usually moves the instruction so that the label is in or next to the data memory, and
    -- `rndHwTest` moves it next to the data memory.
    let kind ← rnd 8
    let r ← rnd (2 ^ 18)
    let m ← rnd 3
    let off : Int := match kind with
      | 0 => 2 ^ 20 - 4
      | 1 => 2 ^ 20
      | 2 => -(2 ^ 20)
      | 3 => -(2 ^ 20) - 4
      | 4 => 4 * ((r : Int) - 2 ^ 17) + 1 + m
      | _ => 4 * ((r : Int) - 2 ^ 17)
    let l : LitAddrExpr := ⟨labelAt (pc + Int64.ofInt off)⟩
    if k == 113 then return ⟨w, .LDR (← rndRegOrZr w) (.lit (.addr l))⟩
    else return ⟨.W64, .LDRSW (← rndRegOrZr .W64) (.lit (.addr l))⟩
  | 115 | 116 | 117 | 118 | 119 | 120 | 121 =>
    -- Byte, halfword and sign-extending, register offset: any extension (with the index register
    -- width assemblers require), a shift of 0 or the access size's log2 (bytes have only 0), or
    -- (rarely) another shift, which has no encoding.
    let t : MemExtendType := match ← rnd 4 with
      | 0 => .UXTW | 1 => .SXTW | 2 => .UXTX | _ => .SXTX
    let r ← rnd 8
    let amt : MemExtendAmount := match k with
      | 115 | 116 | 119 => if r == 0 then .E1 else .E0
      | 121 => match r with | 0 => .E1 | 1 | 2 | 3 => .E0 | _ => .E2
      | _ => match r with | 0 => .E2 | 1 | 2 | 3 => .E0 | _ => .E1
    let rw := t.regWidth
    let base ← rndRegOrSp .W64
    let rr ← rndRegOrZr rw
    let rr := if sameReg base rr then RegOrZr.low .XZR rw else rr
    let a : AddrExpr := ⟨base, .reg ⟨⟨rw, rr⟩, ⟨t, amt⟩⟩⟩
    match k with
    | 115 => return ⟨.W32, .LDRB (← rndRegOrZr .W32) a⟩
    | 116 => return ⟨.W32, .STRB (← rndRegOrZr .W32) a⟩
    | 117 => return ⟨.W32, .LDRH (← rndRegOrZr .W32) a⟩
    | 118 => return ⟨.W32, .STRH (← rndRegOrZr .W32) a⟩
    | 119 => return ⟨w, .LDRSB (← rndRegOrZr w) a⟩
    | 120 => return ⟨w, .LDRSH (← rndRegOrZr w) a⟩
    | _ => return ⟨.W64, .LDRSW (← rndRegOrZr .W64) (.addr a)⟩
  | 122 | 123 =>
    -- Prefetch, any operation: unsigned offset (anywhere in the scaled field, or (rarely) one it
    -- cannot hold), or register offset as for an 8-byte load. The base is any register; a prefetch
    -- reads nothing, so the address need not be mapped, and SP is misaligned one time in 4 (normal
    -- mode only).
    let op := prefetchOps.getD (← rnd prefetchOps.size) .pldl1keep
    let base ← rndRegOrSp .W64
    if k == 122 then
      let kind ← rnd 8
      let o ← rnd 4096
      let off : Int := match kind with
        | 0 => 0
        | 1 => 8 * 4095
        | 2 => 8 * (o : Int) + 1 + (o % 7 : Nat)
        | 3 => -8
        | _ => 8 * (o : Int)
      return ⟨.W64, .PRFM op ⟨base, .imm ⟨.int64 (Int64.ofInt off), none⟩⟩⟩
    else
      let t : MemExtendType := match ← rnd 4 with
        | 0 => .UXTW | 1 => .SXTW | 2 => .UXTX | _ => .SXTX
      let amt : MemExtendAmount := match ← rnd 8 with
        | 0 => .E2 | 1 | 2 | 3 => .E0 | _ => .E3
      let rw := t.regWidth
      return ⟨.W64, .PRFM op ⟨base, .reg ⟨⟨rw, ← rndRegOrZr rw⟩, ⟨t, amt⟩⟩⟩⟩
  | 124 | 125 | 126 | 127 | 128 | 129 | 130 | 131 | 132 =>
    -- Pairs: LDP, STP, LDPSW with a signed offset (124-126), pre-indexed (127-129) and
    -- post-indexed (130-132). The offset is a multiple of the size anywhere in the field, its ends,
    -- or (one time in 8) one the field cannot hold (no encoding). The excluded overlaps
    -- (`Instr.unpredictable`) are avoided: a load's two registers differ (`XZR` twice included),
    -- and a writeback's base is neither transfer register.
    let j := k - 124
    let ix : Option Index := match j / 3 with | 0 => none | 1 => some .Pre | _ => some .Post
    let w := if j % 3 == 2 then RegWidth.W64 else w
    let bytes : Int := if j % 3 == 2 then 4 else (w : MemWidth).bytes
    let kind ← rnd 8
    let n ← rnd 128
    let lo ← rndBool
    let bad ← rnd 4
    let off : Int := match kind with
      | 0 => if lo then -64 * bytes else 63 * bytes
      | 1 => match bad with
        | 0 => 64 * bytes
        | 1 => -65 * bytes
        | _ => bytes * ((n : Int) - 64) + 1 + (bad : Int)
      | _ => bytes * ((n : Int) - 64)
    let base ← rndRegOrSp .W64
    let r1 ← rndRegOrZr w
    let r2 ← rndRegOrZr w
    let wb := ix.isSome
    let r1 := if wb && sameReg base r1 then RegOrZr.low .XZR w else r1
    let r2 := if wb && sameReg base r2 then RegOrZr.low .XZR w else r2
    let r2 := if j % 3 != 1 && sameZr r1 r2 then pickOther base r1 else r2
    let a : AddrExpr := ⟨base, .imm ⟨.int64 (Int64.ofInt off), ix⟩⟩
    match j % 3 with
    | 0 => return ⟨w, .LDP r1 r2 a⟩
    | 1 => return ⟨w, .STP r1 r2 a⟩
    | _ => return ⟨.W64, .LDPSW (RegOrZr.low r1.base .W64) (RegOrZr.low r2.base .W64) a⟩
  | 133 =>
    -- DMB with any option.
    return ⟨.W64, .DMB (barrierOps.getD (← rnd barrierOps.size) .sy)⟩
  | 134 => return ⟨.W64, .ISB⟩
  | 135 => return ⟨w, .NOP⟩
  | 136 =>
    -- DSB with any option.
    return ⟨.W64, .DSB (barrierOps.getD (← rnd barrierOps.size) .sy)⟩
  | 20 | 21 | 22 =>
    let c : ConstExpr := .int64 (Int64.ofNat (← rnd 4096))
    let sh := if ← rndBool then ImmShift.S12 else .S0
    let src ← rndRegOrSp w
    match k with
    | 20 => return ⟨w, .ADDS_e (← rndRegOrZr w) src (.imm ⟨c, sh⟩)⟩
    | 21 => return ⟨w, .SUB_e (← rndRegOrSp w) src (.imm ⟨c, sh⟩)⟩
    | _ => return ⟨w, .SUBS_e (← rndRegOrZr w) src (.imm ⟨c, sh⟩)⟩
  | _ =>
    let c : ConstExpr := .int64 (Int64.ofNat (← rnd 4096))
    let sh := if ← rndBool then ImmShift.S12 else .S0
    return ⟨w, .ADD_e (← rndRegOrSp w) (← rndRegOrSp w) (.imm ⟨c, sh⟩)⟩

/-- A writeback whose transfer register (here `w1`) is also its base (`x1`) is excluded; the
generator never makes one. -/
example : Instr.excluded ⟨.W32, .LDR (.low (.reg .X1) .W32)
    (.addr ⟨.low (.reg .X1) .W64, .imm ⟨.int64 4, some .Post⟩⟩)⟩ = true := by decide
example : Instr.excluded ⟨.W64, .STR (.low (.reg .X3) .W64)
    ⟨.low (.reg .X3) .W64, .imm ⟨.int64 (-8), some .Pre⟩⟩⟩ = true := by decide
example : Instr.excluded ⟨.W64, .LDR (.low (.reg .X3) .W64)
    (.addr ⟨.low .SP .W64, .imm ⟨.int64 16, some .Pre⟩⟩)⟩ = false := by decide

/-! ## Running both sides -/

inductive Result
  | ok (comps : List (String × String))
  | fault (why : String)
  /-- The spec model failed: a translator or environment problem, or something out of scope. -/
  | specFail (why : String)
  deriving Inhabited

def hex {n} (v : BitVec n) : String := s!"0x{String.ofList (Nat.toDigits 16 v.toNat)}"

def memComps (m : Mem 64) (base : BitVec 64 := memBase) : List (String × String) :=
  (List.range memSize).map fun i =>
    (s!"mem[{i}]", match m.get? (base + BitVec.ofNat 64 i) with
      | some b => toString b.toNat
      | none => "-")

def b01 (b : Bool) : String := if b then "1" else "0"

def krakenComps (st : MachineState) (base : BitVec 64 := memBase) : List (String × String) :=
  (xregs.toList.map fun r => (s!"x{r.num}", hex (st.data.regs.getXReg r).toBitVec)) ++
  [("sp", hex st.data.regs.SP.toBitVec),
   ("nzcv", b01 st.data.status.n ++ b01 st.data.status.z ++ b01 st.data.status.c ++ b01 st.data.status.v),
   ("pc", hex st.pc.toBitVec)] ++ memComps st.data.dmem base

def specComps (σ : St) (base : BitVec 64 := memBase) : List (String × String) :=
  (xregs.toList.map fun r => (s!"x{r.num}", hex ((σ.«_R» r.num).v.setWidth 64))) ++
  [("sp", hex (σ.«_SP_EL0».v.setWidth 64)),
   ("nzcv", b01 (σ.PSTATE.N.v == 1) ++ b01 (σ.PSTATE.Z.v == 1) ++ b01 (σ.PSTATE.C.v == 1) ++
      b01 (σ.PSTATE.V.v == 1)),
   ("pc", hex (σ.«_PC».v.setWidth 64))] ++ memComps σ.mem base

/-- Kraken's outcome, with every `undefined` value chosen by `pick`. -/
def runKraken [Kraken.Labels] (i : Instr) (s : MachineData) (p : Std.Rco Int64) (allOnes : Bool)
    (base : BitVec 64 := memBase) : Result :=
  match (KrakenASL.Kraken.run i s p).run (if allOnes then UInt64.ofNat (2 ^ 64 - 1) else 0) with
  | .ok st => .ok (krakenComps st base)
  | .error e => .fault e

/-- The spec's outcome, with every `ARBITRARY` all zeros or all ones. -/
def runSpec (e : Enc) (σ : St) (allOnes : Bool) (base : BitVec 64 := memBase) : Result :=
  let pick := fun w => if allOnes then BitVec.allOnes w else 0
  match (Arm.run e σ).eval pick (if allOnes then 1 else 0) with
  | .ok (.ok ((), σ')) => .ok (specComps σ' base)
  | .ok (.error (Exn.KrakenException x, _)) => .fault s!"exception {repr x.exc.exceptype}"
  | .ok (.error (_, _)) => .fault "other exception"
  | .error m => .specFail m

/-- The witness with top-byte-ignore on for user addresses (`tbiTCR`), as Linux runs user space:
the state of `witness_tbi_ok`. The tagged hardware tests (`hwtag`, `hwkind tagbr`) predict the
spec's outcome from it. -/
def witnessTbi (s : MachineData) (pc : Int64) : St := witnessCU witnessOracle s pc tbiTCR

/-- The components both runs of a side agree on. -/
def determined : Result → Result → Option (List (String × Option String))
  | .ok a, .ok b => some (a.zipWith (fun (n, x) (_, y) => (n, if x == y then some x else none)) b)
  | _, _ => none

inductive Verdict | agree | unsound (why : String) | incomplete (why : String) | specFail (why : String)

def compare (k0 k1 s0 s1 : Result) : Verdict :=
  match s0, s1 with
  | .specFail m, _ | _, .specFail m => .specFail m
  | _, _ =>
  match determined k0 k1, determined s0 s1 with
  | some kc, some sc =>
    match (kc.zip sc).find? (fun ((_, kv), (_, sv)) => kv.isSome && kv != sv) with
    | some ((n, kv), (_, sv)) => .unsound s!"{n}: kraken {kv} spec {sv}"
    | none =>
      match (kc.zip sc).find? (fun ((_, kv), (_, sv)) => kv.isNone && sv.isSome) with
      | some ((n, _), (_, sv)) => .incomplete s!"{n}: kraken undetermined, spec {sv}"
      | none => .agree
  | some _, none => .unsound "kraken completes, spec faults"
  | none, some _ => .incomplete "kraken faults, spec completes"
  | none, none => .agree

/-- The labels of the tests: `Lx<hex>` is at address `<hex>` (`labelAt`), so a random target can be
written as a label, which is how a program names an address and what Kraken's parser produces. -/
def hexDigit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none

instance : Kraken.Labels := ⟨fun l =>
  if l.startsWith "Lx" then
    ((l.toList.drop 2).foldlM (init := (0 : Nat)) fun acc c => (hexDigit c).map (acc * 16 + ·)).map
      fun n => Int64.ofInt (BitVec.ofNat 64 n).toInt
  else none⟩

/-- The base and the offset of the access from it, of a load or store with an immediate offset:
the offset when there is no writeback or it is pre-indexed, zero when post-indexed. -/
def ldstImm? : Instr → Option (RegOrSp .W64 × Int64)
  | ⟨_, .LDR _ (.addr ⟨b, .imm ⟨.int64 o, ix⟩⟩)⟩ | ⟨_, .STR _ ⟨b, .imm ⟨.int64 o, ix⟩⟩⟩ =>
    some (b, if ix == some .Post then 0 else o)
  | ⟨_, .LDP _ _ ⟨b, .imm ⟨.int64 o, ix⟩⟩⟩ | ⟨_, .STP _ _ ⟨b, .imm ⟨.int64 o, ix⟩⟩⟩
  | ⟨_, .LDPSW _ _ ⟨b, .imm ⟨.int64 o, ix⟩⟩⟩ =>
    some (b, if ix == some .Post then 0 else o)
  | ⟨_, .LDUR _ ⟨b, .int64 o⟩⟩ | ⟨_, .STUR _ ⟨b, .int64 o⟩⟩ | ⟨_, .LDURB _ ⟨b, .int64 o⟩⟩
  | ⟨_, .STURB _ ⟨b, .int64 o⟩⟩ | ⟨_, .LDURH _ ⟨b, .int64 o⟩⟩ | ⟨_, .STURH _ ⟨b, .int64 o⟩⟩
  | ⟨_, .LDURSB _ ⟨b, .int64 o⟩⟩ | ⟨_, .LDURSH _ ⟨b, .int64 o⟩⟩ | ⟨_, .LDURSW _ ⟨b, .int64 o⟩⟩ =>
    some (b, o)
  | ⟨_, .LDRB _ ⟨b, .imm ⟨.int64 o, ix⟩⟩⟩ | ⟨_, .STRB _ ⟨b, .imm ⟨.int64 o, ix⟩⟩⟩
  | ⟨_, .LDRH _ ⟨b, .imm ⟨.int64 o, ix⟩⟩⟩ | ⟨_, .STRH _ ⟨b, .imm ⟨.int64 o, ix⟩⟩⟩
  | ⟨_, .LDRSB _ ⟨b, .imm ⟨.int64 o, ix⟩⟩⟩ | ⟨_, .LDRSH _ ⟨b, .imm ⟨.int64 o, ix⟩⟩⟩
  | ⟨_, .LDRSW _ (.addr ⟨b, .imm ⟨.int64 o, ix⟩⟩)⟩ =>
    some (b, if ix == some .Post then 0 else o)
  | _ => none

/-- The base and index of a load or store with a register offset. -/
def ldstReg? : Instr → Option (RegOrSp .W64 × MemExtRegExpr)
  | ⟨_, .LDR _ (.addr ⟨b, .reg er⟩)⟩ | ⟨_, .STR _ ⟨b, .reg er⟩⟩ => some (b, er)
  | ⟨_, .LDRB _ ⟨b, .reg er⟩⟩ | ⟨_, .STRB _ ⟨b, .reg er⟩⟩ | ⟨_, .LDRH _ ⟨b, .reg er⟩⟩ => some (b, er)
  | ⟨_, .STRH _ ⟨b, .reg er⟩⟩ | ⟨_, .LDRSB _ ⟨b, .reg er⟩⟩ | ⟨_, .LDRSH _ ⟨b, .reg er⟩⟩ => some (b, er)
  | ⟨_, .LDRSW _ (.addr ⟨b, .reg er⟩)⟩ => some (b, er)
  | _ => none

/-- The size of one half of a pair. -/
def pairBytes? : Instr → Option Nat
  | ⟨w, .LDP _ _ _⟩ | ⟨w, .STP _ _ _⟩ => some (w : MemWidth).bytes
  | ⟨_, .LDPSW _ _ _⟩ => some 4
  | _ => none

/-- For a load or store, sets the base register so that the address is in or next to the data
memory: any byte from 8 before it to 8 after its end, so that accesses are unaligned, and some
straddle an end of the memory (both models fault there). SP stays 16-byte aligned, except one time
in 8 (both models fault: `Inv` lets the OS check stack alignment, and the witness does). For the
hardware harness (`hw`), every access is within the data memory and SP is aligned: the harness maps
whole pages around it, and QEMU does not check stack alignment. -/
def memFix (hw : Bool) (i : Instr) (s : MachineData) : R MachineData := do
  -- A register offset: give the index register a small value (-32 to 31), so that the address
  -- can be aimed like an immediate offset's.
  let v ← rnd 64
  let (ldst, s) := match ldstReg? i with
    | some (base, er) =>
      let s := match er.reg.reg.base with
        | .reg x => { s with regs := s.regs.setXReg x (BitVec.ofInt 64 ((v : Int) - 32)) }
        | .XZR => s
      let off : Int := (s.regs.getRegOrZr64 er.reg.reg.base).apply_mem_extend er.ext
      (some (base, Int64.ofInt off), s)
    | none => (ldstImm? i, s)
  let some (base, off) := ldst | return s
  -- (for the harness, 16 bytes clear of the start: aligning SP moves the address down by up to 15;
  -- and 16 clear of the end, for a pair of doublewords)
  let r1 ← rnd (memSize - 32)
  let r2 ← rnd (memSize + 16)
  let a : Int := if hw then (memBase.toNat + 16 + r1 : Nat) else (memBase.toNat + r2 : Nat) - 8
  -- A pair, one time in 4 (not for the harness): straddling an end of the memory between its
  -- halves, so that one half is mapped and the other not.
  let str ← rnd 8
  let a : Int := match pairBytes? i with
    | some b =>
      if hw then a else match str with
        | 0 => (memBase.toNat + memSize : Nat) - b
        | 1 => (memBase.toNat : Int) - b
        | _ => a
    | none => a
  let mis ← rnd 8
  let by_ ← rnd 15
  match base.base with
  | .SP =>
    let sp := BitVec.ofInt 64 (a - off.toInt) &&& ~~~0xF
    let sp := if !hw && mis == 0 then sp + BitVec.ofNat 64 (1 + by_) else sp
    return { s with regs := { s.regs with SP := UInt64.ofBitVec sp } }
  | .reg x =>
    match ldstReg? i with
    | some (_, er) =>
      if er.reg.reg.base == .reg x then
        -- The base register is the index register too (`[x30, w30, uxtw]`), so one value sets
        -- both: for `v` in `[0, 2^31)` every extension of `v` is `v`, and the address is
        -- `v * (1 + 2^shift)`, at most `2^shift` (8) below `a`.
        let sh : Nat := match er.ext.amount with | .E0 => 0 | .E1 => 1 | .E2 => 2 | .E3 => 3
        let k : Nat := 1 + 2 ^ sh
        return { s with regs := s.regs.setXReg x (BitVec.ofInt 64 (a / k)) }
      else return { s with regs := s.regs.setXReg x (BitVec.ofInt 64 (a - off.toInt)) }
    | none => return { s with regs := s.regs.setXReg x (BitVec.ofInt 64 (a - off.toInt)) }

structure Test where
  i : Instr
  s : MachineData
  pc : Int64
  e : Enc

/-- The label of a load (literal). -/
def litLabel? : Instr → Option Label
  | ⟨_, .LDR _ (.lit (.addr ⟨l⟩))⟩ | ⟨_, .LDRSW _ (.lit (.addr ⟨l⟩))⟩ => some l
  | _ => none

/-- A load (literal) with its label replaced by `l`. -/
def setLit (i : Instr) (l : Label) : Instr :=
  match i with
  | ⟨w, .LDR d (.lit (.addr _))⟩ => ⟨w, .LDR d (.lit (.addr ⟨l⟩))⟩
  | ⟨_, .LDRSW d (.lit (.addr _))⟩ => ⟨.W64, .LDRSW d (.lit (.addr ⟨l⟩))⟩
  | i => i

def rndTest : R (Option Test) := do
  let pc := Int64.ofNat (codeBase + 4 * (← rnd 1024))
  let i ← rndInstr pc
  -- A load (literal), seven times in 8: the instruction moved, keeping the label's offset from it,
  -- so that the label is any byte from 8 before the data memory to 8 after its end (unaligned
  -- loads, and some straddling an end); otherwise the label is in the code, which is not mapped.
  let a0 : Int := ((memBase.toNat + (← rnd (memSize + 16)) : Nat) : Int) - 8
  let stay ← rnd 8
  let (pc, i) := match litLabel? i with
    | some l =>
      let off : Int := (Kraken.label! l - pc).toInt
      let pc' : Int := a0 - off
      let pc' := pc' - pc' % 4
      if stay == 0 || pc' < 0 then (pc, i)
      else (Int64.ofInt pc', setLit i (labelAt (Int64.ofInt (pc' + off))))
    | none => (pc, i)
  let s ← memFix false i (← rndState)
  -- A prefetch reads nothing, so neither side checks SP's alignment: misalign it one time in 4.
  let mis ← rnd 4
  let by_ ← rnd 15
  let s := match i with
    | ⟨_, .PRFM _ _⟩ =>
      if mis == 0 then { s with regs := { s.regs with SP := s.regs.SP + UInt64.ofNat (1 + by_) } }
      else s
    | _ => s
  let p : Std.Rco Int64 := ⟨pc, pc + 4⟩
  return (encode i (·.interp! p)).head?.map fun e => ⟨i, s, pc, e⟩

/-! ## Tests for the hardware harness

`translate/hw-diff.py` runs each test's word at the test's address in a Linux process and places a
trapping landing pad at the address after it and at a branch's target. The tests keep every
address it maps in `[hwLow, hwHigh)` (a load (literal), in `[hwLitLow, hwLitHigh)`), clear of the
harness's own code and data (from `0x20000000`, where it is linked) and of the data memory
(`memBase`): the word is within 64 KiB above
`hwCodeBase`, a direct branch reaches at most 128 MiB either way, and a register-indirect branch's
register holds a landing address in the same window. -/

def hwCodeBase : Nat := 0x10000000
def hwLow : Nat := 0x08000000
def hwHigh : Nat := 0x18010000
/-- Where a load (literal) runs instead: above the data memory's 64 KiB chunk (with room for the
harness's words before it), and within `1 MiB` of it. -/
def hwLitLow : Nat := 0x110010
def hwLitHigh : Nat := 0x1F0000

/-- The target of a direct branch (`B`, `BL`, `B.cond`, `CBZ`, `CBNZ`, `TBZ`, `TBNZ`) at `pc`,
read from its word. -/
def directTarget (e : Enc) (pc : Int64) : Option Int64 :=
  let w := e.word.toNat
  let sx (v bits : Nat) : Int := if v ≥ 2 ^ (bits - 1) then (v : Int) - 2 ^ bits else v
  let at_ (v bits : Nat) := some (pc + Int64.ofInt (4 * sx (v % 2 ^ bits) bits))
  match e.cls.name with
  | "instr_b_uncond" | "instr_bl" => at_ w 26
  | "instr_b_cond" | "instr_cbz" | "instr_cbnz" => at_ (w / 2 ^ 5) 19
  | "instr_tbz" | "instr_tbnz" => at_ (w / 2 ^ 5) 14
  | _ => none

/-- The target register of a register-indirect branch (`BR`, `BLR`, `RET`), read from its word;
31 is `XZR`. -/
def indirectReg (e : Enc) : Option Nat :=
  if e.cls.name ∈ ["instr_br", "instr_blr", "instr_ret"] then some (e.word.toNat / 2 ^ 5 % 32)
  else none

/-- A test of the class of case `k` of `rndInstr` for the hardware harness. The address is usually
any word in the 64 KiB above `hwCodeBase`, one in 8 the first word of a page and one in 8 the last,
so that `ADRP`'s page arithmetic and branches across a page boundary are exercised. A
register-indirect branch's register is set to a landing address, near the word one time in 2. None
when there is no encoding, when the target would land on the harness's words before the test's
(`pc - 12` to `pc`: a literal, a load, the word itself) or a branch goes through `XZR` (to address
0, which Linux does not map). -/
def rndHwTest (k : Nat) : R (Option Test) := do
  let kind ← rnd 8
  let page ← rnd 16
  let word ← rnd 16384
  let off := match kind with
    | 0 => 4096 * page
    | 1 => 4096 * page + 4092
    | _ => 4 * word
  let pc := Int64.ofNat (hwCodeBase + off)
  let i ← rndInstr pc k
  -- A load (literal) reaches only `±1 MiB`, so it runs above the data memory's chunk instead
  -- (`hwLitLow` to `hwLitHigh`), with its label on a word of the data memory seven times in 8 (the
  -- load completes) and otherwise on an unmapped word just below that chunk (every side faults).
  let lpc ← rnd ((hwLitHigh - hwLitLow) / 4)
  let lj ← rnd ((memSize - 8) / 4 + 1)
  let lbelow ← rnd 1024
  let lin ← rnd 8
  let (pc, i) := match litLabel? i with
    | some _ =>
      let l : Nat := if lin == 0 then memBase.toNat - 4 * (1 + lbelow) else memBase.toNat + 4 * lj
      (Int64.ofNat (hwLitLow + 4 * lpc), setLit i (labelAt (Int64.ofNat l)))
    | none => (pc, i)
  let s ← memFix true i (← rndState)
  let near ← rndBool
  let nearOff : Int := 4 * (((← rnd 2048) : Int) - 1024)
  let far ← rnd (2 ^ 26)
  let land : Int64 := if near then pc + Int64.ofInt nearOff else Int64.ofNat (hwLow + 4 * far)
  let p : Std.Rco Int64 := ⟨pc, pc + 4⟩
  let bad (t : Int64) : Bool := decide (pc.toInt - 12 ≤ t.toInt ∧ t.toInt ≤ pc.toInt)
  let some e := (encode i (·.interp! p)).head? | return none
  if (directTarget e pc).any bad then return none
  match indirectReg e with
  | some 31 => return none
  | some n =>
    if bad land then return none
    return some ⟨i, { s with regs := s.regs.setXReg (xregs[n]?.getD .X0) land.toBitVec }, pc, e⟩
  | none => return some ⟨i, s, pc, e⟩

/-- Where a branch test's branch goes if taken (the harness's second landing pad): the direct
target, or the target register's initial value. -/
def hwTarget (t : Test) : Option Int64 :=
  (directTarget t.e t.pc).orElse fun _ =>
    (indirectReg t.e).map fun n => Int64.ofBitVec (t.s.regs.getXReg (xregs[n]?.getD .X0)).toBitVec

def jsonStr (s : String) : String := "\"" ++ s ++ "\""

def jsonComps (r : Result) : String :=
  match r with
  | .ok cs => "{" ++ ",".intercalate (cs.map fun (n, v) => s!"{jsonStr n}:{jsonStr v}") ++ "}"
  | .fault w => "{\"fault\":" ++ jsonStr w ++ "}"
  | .specFail w => "{\"specFail\":" ++ jsonStr (w.replace "\"" "'") ++ "}"

/-- The `hw` mode's line for `t`, with both sides' outcomes, and `extra` (fields) at the end:
Kraken's printed text of the instruction (`asm`), the data memory's address (`membase`, `base`)
and where the harness puts a branch's landing pad (`target`, by default `hwTarget`). -/
def hwJson (t : Test) (k0 k1 s0 s1 : Result) (extra : String := "")
    (base : BitVec 64 := memBase) (target : Option Int64 := hwTarget t) : String :=
  "{" ++ s!"\"cls\":{jsonStr t.e.cls.name}," ++
    s!"\"asm\":{jsonStr ((Kraken.AArch64.Print.instr t.i).replace "\"" "'")}," ++
    s!"\"word\":{t.e.word.toNat},\"pc\":{t.pc.toBitVec.toNat},\"membase\":{base.toNat}," ++
    s!"\"target\":{target.elim "null" (toString ·.toBitVec.toNat)}," ++
    s!"\"init\":{jsonComps (.ok (krakenComps ⟨t.s, t.pc⟩ base))}," ++
    s!"\"kraken\":[{jsonComps k0},{jsonComps k1}],\"spec\":[{jsonComps s0},{jsonComps s1}]" ++
    extra ++ "}"

/-! ## Tagged data addresses (`hwtag`)

Linux runs user space with top-byte-ignore on (`TCR_EL1.TBI0`), so a load or store through an
address whose top byte is a tag accesses the untagged address; Kraken faults on such an address
(GAP-2, Kraken issue #399). `lake exe kraken_asl_diff hwtag SEED N` prints `N` hardware tests for
each case of `hwTagCases`, as `hw` does, with the base register tagged with `hwTag` and the fields
`tag`, `tagReg` (the base register's number) and `untagged` (Kraken's outcomes from the state with
the base untagged). `translate/hw-diff.py` checks that the processor completes as Kraken does for
the untagged address, the tag kept in the base register, while Kraken faults. -/

/-- `LDR X`, `STR X` (unsigned offset), `LDR X` pre-indexed, `LDRB` (unsigned offset), `LDP X` and
`STP X` (signed offset). -/
def hwTagCases : List Nat := [75, 76, 77, 92, 124, 125]
def hwTag : Nat := 0x5A

/-- Whether a transfer register of `i` is the base `b`. -/
def xferIsBase (b : RegOrSp .W64) : Instr → Bool
  | ⟨_, .LDR r _⟩ => sameReg b r
  | ⟨_, .STR r _⟩ => sameReg b r
  | ⟨_, .LDRB r _⟩ => sameReg b r
  | ⟨_, .LDP r1 r2 _⟩ => sameReg b r1 || sameReg b r2
  | ⟨_, .STP r1 r2 _⟩ => sameReg b r1 || sameReg b r2
  | _ => true

/-- The base register to tag in a test of `hwTagCases`: a general register (not SP) that is no
transfer register, so that only the base register's value shows the tag; `X` accesses only (and
`LDRB`). -/
def hwTagReg? (t : Test) : Option XReg :=
  let wide := match t.i with
    | ⟨.W64, _⟩ => true
    | ⟨_, .LDRB _ _⟩ => true
    | _ => false
  match ldstImm? t.i with
  | some (b, _) =>
    match b.base with
    | .reg x => if wide && !xferIsBase b t.i then some x else none
    | _ => none
  | none => none

/-- Instructions of each "no encoding" row of the ledger (`Instr.knownGap`, `Scope.lean`), for
`translate/check-encodings.py` to check that no assembler accepts Kraken's printed text of them:
`LDP` and `STP` (both widths) and `LDPSW` with a register offset (with and without a shift, and an
extended `W` index), and `PRFM` pre- and post-indexed. -/
def noEncodingProbes : List Instr :=
  let base : RegOrSp .W64 := .low (.reg .X2) .W64
  let idx (rw : RegWidth) (t : MemExtendType) (a : MemExtendAmount) : AddrExpr :=
    ⟨base, .reg ⟨⟨rw, .low (.reg .X3) rw⟩, ⟨t, a⟩⟩⟩
  let idxs := [idx .W64 .UXTX .E0, idx .W64 .UXTX .E3, idx .W32 .SXTW .E0]
  let r (w : RegWidth) (x : XReg) : RegOrZr w := .low (.reg x) w
  idxs.flatMap (fun a =>
    [⟨.W64, .LDP (r .W64 .X0) (r .W64 .X1) a⟩, ⟨.W32, .LDP (r .W32 .X0) (r .W32 .X1) a⟩,
     ⟨.W64, .STP (r .W64 .X0) (r .W64 .X1) a⟩, ⟨.W32, .STP (r .W32 .X0) (r .W32 .X1) a⟩,
     ⟨.W64, .LDPSW (r .W64 .X0) (r .W64 .X1) a⟩]) ++
  [⟨.W64, .PRFM .pldl1keep ⟨base, .imm ⟨.int64 8, some .Pre⟩⟩⟩,
   ⟨.W64, .PRFM .pstl2strm ⟨base, .imm ⟨.int64 8, some .Post⟩⟩⟩]

/-- Every probe is in the ledger. -/
example : noEncodingProbes.all (·.knownGap) = true := by decide

/-- Why the encoder gives `i` no word, as a category `translate/check-encodings.py` knows: the
clause of `Instr.inScope` or `Instr.isEncodable` that fails, read from the instruction (its
constructor and operands), not from its printed mnemonic. -/
def unencodedWhy (i : Instr) : String :=
  if !i.inScope then "out of scope" else
  match i with
  | ⟨_, .ADD_e _ _ (.imm _)⟩ | ⟨_, .ADDS_e _ _ (.imm _)⟩ | ⟨_, .SUB_e _ _ (.imm _)⟩
  | ⟨_, .SUBS_e _ _ (.imm _)⟩ => "add/sub immediate out of range"
  | ⟨_, .ADD_e _ _ (.ext _)⟩ | ⟨_, .ADDS_e _ _ (.ext _)⟩ | ⟨_, .SUB_e _ _ (.ext _)⟩
  | ⟨_, .SUBS_e _ _ (.ext _)⟩ => "extended register of the wrong width"
  | ⟨_, .B _⟩ | ⟨_, .BL _⟩ | ⟨_, .B_cond _ _⟩ | ⟨_, .CBZ _ _⟩ | ⟨_, .CBNZ _ _⟩
  | ⟨_, .LDR _ (.lit _)⟩ | ⟨_, .LDRSW _ (.lit _)⟩ => "branch target misaligned or out of reach"
  | ⟨w, .TBZ _ bit _⟩ | ⟨w, .TBNZ _ bit _⟩ =>
    if bit < w.bits then "branch target misaligned or out of reach" else "test bit out of range"
  | ⟨_, .MOVZ ..⟩ | ⟨_, .MOVN ..⟩ | ⟨_, .MOVK ..⟩ => "move-wide immediate out of range"
  | ⟨_, .ADR ..⟩ | ⟨_, .ADRP ..⟩ => "address target misaligned or out of reach"
  | ⟨_, .AND_i ..⟩ | ⟨_, .ORR_i ..⟩ | ⟨_, .EOR_i ..⟩ | ⟨_, .ANDS_i ..⟩ => "not a logical immediate"
  | ⟨_, .CCMP_reg ..⟩ | ⟨_, .CCMN_reg ..⟩ | ⟨_, .CCMP_imm ..⟩ | ⟨_, .CCMN_imm ..⟩ =>
    "conditional-compare immediate or flags out of range"
  | ⟨_, .ADD_s _ _ e⟩ | ⟨_, .ADDS_s _ _ e⟩ | ⟨_, .SUB_s _ _ e⟩ | ⟨_, .SUBS_s _ _ e⟩ =>
    if e.shift == .ROR then "add/sub shifted by ROR" else "shift amount out of range"
  | ⟨_, .AND_s ..⟩ | ⟨_, .BIC_s ..⟩ | ⟨_, .ORR_s ..⟩ | ⟨_, .ORN_s ..⟩ | ⟨_, .EOR_s ..⟩
  | ⟨_, .EON_s ..⟩ | ⟨_, .ANDS_s ..⟩ | ⟨_, .BICS_s ..⟩ => "shift amount out of range"
  | ⟨_, .SBFM ..⟩ | ⟨_, .BFM ..⟩ | ⟨_, .UBFM ..⟩ | ⟨_, .EXTR ..⟩ => "bitfield position out of range"
  | ⟨_, .LDUR ..⟩ | ⟨_, .STUR ..⟩ | ⟨_, .LDURB ..⟩ | ⟨_, .STURB ..⟩ | ⟨_, .LDURH ..⟩
  | ⟨_, .STURH ..⟩ | ⟨_, .LDURSB ..⟩ | ⟨_, .LDURSH ..⟩ | ⟨_, .LDURSW ..⟩ => "signed offset out of range"
  | ⟨_, .LDP ..⟩ | ⟨_, .STP ..⟩ | ⟨_, .LDPSW ..⟩ => "pair offset out of range"
  | ⟨_, .LDR _ (.addr a)⟩ | ⟨_, .STR _ a⟩ | ⟨_, .LDRB _ a⟩ | ⟨_, .STRB _ a⟩ | ⟨_, .LDRH _ a⟩
  | ⟨_, .STRH _ a⟩ | ⟨_, .LDRSB _ a⟩ | ⟨_, .LDRSH _ a⟩ | ⟨_, .LDRSW _ (.addr a)⟩
  | ⟨_, .PRFM _ a⟩ =>
    match a.off with
    | .imm ⟨_, none⟩ => "unsigned offset negative, unaligned or too large"
    | .imm ⟨_, some _⟩ => "signed offset out of range"
    | .reg _ => "index register of the wrong width, or shift"
  | _ => "unknown"

/-- The `asm` mode's line for `i` at `pc`: its address, Kraken's printed text, the encoder's word
(or none) and class, whether it is excluded, and, with no word, why (`unencodedWhy`). An excluded
target is read differently by assemblers (`ASL_FINDINGS.md`, finding 16): the checker reports it
apart and does not fail on it. -/
def asmLine (pc : Int64) (i : Instr) : String :=
  let p : Std.Rco Int64 := ⟨pc, pc + 4⟩
  -- `NOP` has one word under two classes (`encodeBarrier`): it is checked once, as its first.
  let (word, cls) := match encode i (·.interp! p) with
    | [] => ("null", "null")
    | e :: es =>
      if es.all (·.word == e.word) then (s!"{e.word.toNat}", jsonStr e.cls.name)
      else ("\"many\"", "null")
  let text := Kraken.AArch64.Print.instr i
  "{" ++ s!"\"pc\":{pc.toBitVec.toNat},\"asm\":{jsonStr text}," ++
    s!"\"word\":{word},\"cls\":{cls},\"excluded\":{i.excluded}," ++
    s!"\"why\":{jsonStr (if word == "null" then unencodedWhy i else "")}" ++ "}"

/-! ## More hardware tests (`hwkind`)

`lake exe kraken_asl_diff hwkind KIND SEED N` prints `N` hardware tests (as `hw` does, with
`kind` and kind-specific fields) for each case of the kind, for `translate/hw-session.py`:

- `tagbr`: `BR`, `BLR`, `RET` through a register whose top byte is `hwTag`, the rest a landing
  address. With top-byte-ignore on, the processor branches to the untagged address; Kraken's PC
  keeps the tag (not `Low`: the theorems are silent). The spec's outcome is from `witnessTbi`
  (top-byte-ignore on, as Linux), so it lands at the untagged address too. `target` is the
  untagged address and `tagReg` the register.
- `missp`: loads and stores (and pairs) with SP as the base and SP not a multiple of 16, the access
  otherwise within the data memory. `specSa0Clear` is the spec's outcome from the witness with
  `SCTLR_EL1.SA0` clear (the witness sets it); the test is redrawn unless the access completes
  there in both runs.
- `straddle`: pairs where one element is in the data memory and the other in the 64 KiB chunk next
  to it, which the harness checks is unmapped: the data memory is the last 256 bytes of the chunk
  at `hwStraddleUpper` (`edge` `upper`) or the first 256 of the chunk at `hwStraddleLower`
  (`lower`); the base is a general register or SP (16-byte aligned; not post-indexed).
- `unpred`: the CONSTRAINED UNPREDICTABLE shapes of `Instr.unpredictable` (`shape`), in the data
  memory, for recording what a processor does. -/

def hwStraddleUpper : Nat := 0x210000 - memSize
def hwStraddleLower : Nat := 0x300000

/-- The cases of `rndInstr` for a kind of `hwkind`. -/
def hwKindCases : String → List Nat
  | "tagbr" => [8, 9, 10]
  | "missp" => (List.range 133).filter fun k =>
      75 ≤ k ∧ k ≤ 132 ∧ k ∉ ([113, 114, 122, 123] : List Nat)
  | "straddle" => (List.range 9).map (124 + ·)
  | "unpred" => [77, 78, 79, 80] ++ ((List.range 21).filter (· % 3 != 0)).map (92 + ·) ++
      [124, 126, 127, 128, 129, 130, 131, 132]
  | _ => []

/-- The base register of a load or store with an immediate or register offset. -/
def ldstBase? (i : Instr) : Option (RegOrSp .W64) :=
  ((ldstImm? i).map (·.1)).orElse fun _ => (ldstReg? i).map (·.1)

/-- The data memory moved to `base`. -/
def relocMem (m : Mem 64) (base : BitVec 64) : Mem 64 :=
  (List.range memSize).foldl (fun acc i =>
    match m.get? (memBase + BitVec.ofNat 64 i) with
    | some b => acc.insert (base + BitVec.ofNat 64 i) b
    | none => acc) ∅

/-- `r` renamed to `x`, at its width. -/
def setXferReg {w} (x : XReg) : RegOrZr w → RegOrZr w
  | .low _ w' => .low (.reg x) w'

/-- A CONSTRAINED UNPREDICTABLE variant of `i` and its shape name: a writeback whose base (not SP)
becomes a transfer register (for a pair, the first if `sel % 3 = 0`, else the second), or for a
load pair with `sel % 3 = 2` (or without writeback), its second destination the first. -/
def unpredOf (sel : Nat) : Instr → Option (Instr × String)
  | ⟨w, .LDR r (.addr a)⟩ => wb a fun x => (⟨w, .LDR (setXferReg x r) (.addr a)⟩, "load wb Rn=Rt")
  | ⟨w, .STR r a⟩ => wb a fun x => (⟨w, .STR (setXferReg x r) a⟩, "store wb Rn=Rt")
  | ⟨_, .LDRB r a⟩ => wb a fun x => (⟨.W32, .LDRB (setXferReg x r) a⟩, "load wb Rn=Rt")
  | ⟨_, .STRB r a⟩ => wb a fun x => (⟨.W32, .STRB (setXferReg x r) a⟩, "store wb Rn=Rt")
  | ⟨_, .LDRH r a⟩ => wb a fun x => (⟨.W32, .LDRH (setXferReg x r) a⟩, "load wb Rn=Rt")
  | ⟨_, .STRH r a⟩ => wb a fun x => (⟨.W32, .STRH (setXferReg x r) a⟩, "store wb Rn=Rt")
  | ⟨w, .LDRSB r a⟩ => wb a fun x => (⟨w, .LDRSB (setXferReg x r) a⟩, "load wb Rn=Rt")
  | ⟨w, .LDRSH r a⟩ => wb a fun x => (⟨w, .LDRSH (setXferReg x r) a⟩, "load wb Rn=Rt")
  | ⟨_, .LDRSW r (.addr a)⟩ =>
    wb a fun x => (⟨.W64, .LDRSW (setXferReg x r) (.addr a)⟩, "load wb Rn=Rt")
  | ⟨w, .STP r1 r2 a⟩ => wb a fun x =>
    if sel % 3 == 0 then (⟨w, .STP (setXferReg x r1) r2 a⟩, "store pair wb Rn=Rt1")
    else (⟨w, .STP r1 (setXferReg x r2) a⟩, "store pair wb Rn=Rt2")
  | ⟨w, .LDP r1 r2 a⟩ =>
    if sel % 3 == 2 || !a.wback then
      match r1.base with
      | .reg x => some (⟨w, .LDP r1 (setXferReg x r2) a⟩, "load pair Rt1=Rt2")
      | .XZR => none
    else wb a fun x =>
      if sel % 3 == 0 then (⟨w, .LDP (setXferReg x r1) r2 a⟩, "load pair wb Rn=Rt1")
      else (⟨w, .LDP r1 (setXferReg x r2) a⟩, "load pair wb Rn=Rt2")
  | ⟨_, .LDPSW r1 r2 a⟩ =>
    if sel % 3 == 2 || !a.wback then
      match r1.base with
      | .reg x => some (⟨.W64, .LDPSW r1 (setXferReg x r2) a⟩, "load pair Rt1=Rt2")
      | .XZR => none
    else wb a fun x =>
      if sel % 3 == 0 then (⟨.W64, .LDPSW (setXferReg x r1) r2 a⟩, "load pair wb Rn=Rt1")
      else (⟨.W64, .LDPSW r1 (setXferReg x r2) a⟩, "load pair wb Rn=Rt2")
  | _ => none
where
  wb (a : AddrExpr) (f : XReg → Instr × String) : Option (Instr × String) :=
    if a.wback then
      match a.base.base with
      | .reg x => some (f x)
      | .SP => none
    else none

/-- A `hwkind` test of kind `kind`, case `k`, draw `sel`: the test, its data memory's address, the
harness's landing address for a branch, and the kind's extra fields (without the spec's outcome
under `SA0` clear, which `hwKindMain` adds). -/
def rndHwKindTest (kind : String) (k sel : Nat) :
    R (Option (Test × BitVec 64 × Option Int64 × String)) := do
  let some t ← rndHwTest k | return none
  let p : Std.Rco Int64 := ⟨t.pc, t.pc + 4⟩
  match kind with
  | "tagbr" =>
    let some n := indirectReg t.e | return none
    let some x := xregs[n]? | return none
    let land := (t.s.regs.getXReg x).toBitVec
    let v := land ||| BitVec.ofNat 64 (hwTag * 2 ^ 56)
    let t := { t with s := { t.s with regs := t.s.regs.setXReg x v } }
    return some (t, memBase, some (Int64.ofBitVec land),
      s!",\"kind\":\"tagbr\",\"tag\":{hwTag},\"tagReg\":{n}")
  | "missp" =>
    let some b := ldstBase? t.i | return none
    unless b.base == .SP do return none
    let up ← rndBool
    let by_ ← rnd 15
    let sp := t.s.regs.SP
    let sp := if up then sp + UInt64.ofNat (1 + by_) else sp - UInt64.ofNat (1 + by_)
    let t := { t with s := { t.s with regs := { t.s.regs with SP := sp } } }
    return some (t, memBase, hwTarget t, ",\"kind\":\"missp\"")
  | "straddle" =>
    let some (b, off) := ldstImm? t.i | return none
    let some bytes := pairBytes? t.i | return none
    let upper := sel % 2 == 0
    -- (post-indexed, the first element is at SP, a multiple of 16: it cannot straddle a chunk
    -- boundary, so the base is always a general register)
    let useSp := sel / 2 % 2 == 1 && k < 130
    unless (b.base == .SP) == useSp do return none
    let base : Nat := if upper then hwStraddleUpper else hwStraddleLower
    let a : Int := if upper then ((base + memSize : Nat) : Int) - bytes else (base : Int) - bytes
    let v := BitVec.ofInt 64 (a - off.toInt)
    let s := { t.s with dmem := relocMem t.s.dmem (BitVec.ofNat 64 base) }
    if useSp && v.toNat % 16 != 0 then return none
    let s := match b.base with
      | .SP => { s with regs := { s.regs with SP := UInt64.ofBitVec v } }
      | .reg x => { s with regs := s.regs.setXReg x v }
    let t := { t with s }
    return some (t, BitVec.ofNat 64 base, none,
      s!",\"kind\":\"straddle\",\"edge\":\"{if upper then "upper" else "lower"}\"")
  | "unpred" =>
    let some (i, shape) := unpredOf sel t.i | return none
    unless i.unpredictable do return none
    let s ← memFix true i t.s
    let some e := (encode i (·.interp! p)).head? | return none
    return some (⟨i, s, t.pc, e⟩, memBase, none,
      s!",\"kind\":\"unpred\",\"shape\":{jsonStr shape}")
  | _ => return none

/-- The `hwkind` mode: `n` tests for each case of `kind`, each case's draw `sel` counting up. -/
def hwKindMain (kind : String) (seed n : Nat) : IO UInt32 := do
  let cases := hwKindCases kind
  if cases.isEmpty then
    IO.eprintln s!"hwkind: unknown kind {kind} (tagbr, missp, straddle, unpred)"
    return 2
  let mut g := mkStdGen seed
  for k in cases do
    let mut found := 0
    let mut tries := 0
    while found < n && tries < 100000 do
      tries := tries + 1
      let (v?, g') := (rndHwKindTest kind k found).run g
      g := g'
      let some (t, base, target, extra) := v? | continue
      let p : Std.Rco Int64 := ⟨t.pc, t.pc + 4⟩
      -- (tagged branches: the spec under Linux's configuration, top-byte-ignore on)
      let σ := if kind == "tagbr" then witnessTbi t.s t.pc else witness t.s t.pc
      let s0 := runSpec t.e σ false base
      let s1 := runSpec t.e σ true base
      let extra ← if kind == "missp" then do
          -- the spec with `SA0` clear: the access must complete there
          let σ' := { σ with «_SCTLR_EL1» := 0#64 }
          let c0 := runSpec t.e σ' false base
          let c1 := runSpec t.e σ' true base
          match c0, c1 with
          | .ok _, .ok _ =>
            pure (some (extra ++ s!",\"specSa0Clear\":[{jsonComps c0},{jsonComps c1}]"))
          | _, _ => pure none
        else pure (some extra)
      let some extra := extra | continue
      found := found + 1
      IO.println (hwJson t (runKraken t.i t.s p false base) (runKraken t.i t.s p true base) s0 s1
        extra base target)
    if found < n then
      IO.eprintln s!"hwkind {kind}: case {k}: only {found} tests"
      return 1
  return 0

/-! ## Hardware tests under other EL1 configurations (`hwcfg`)

`lake exe kraken_asl_diff hwcfg CFG SEED N` prints hardware tests for the `kvm` step of
`translate/hw-session.py`, which runs them at EL0 in a small virtual machine whose EL1
configuration is Linux's (`cal`) or differs from it in one control bit. Each line is as `hw`'s,
with `spec` the spec's outcome from the witness in that configuration (`hwCfgState`), `specLinux`
its outcome in Linux's (`witnessTbi`), and `cfg`. A spec fault names the exception and its
syndrome's ISS (`runSpecIss`), so that an alignment fault can be told from a translation fault.

- `cal`: Linux's configuration (`SCTLR_EL1.SA0` set, `TCR_EL1.TBI0` set): the first `N` tests of
  `hw SEED`, which are the first `N` lines of the user-mode `main` data.
- `align`: `SCTLR_EL1.A` set (outside `Inv.noAlignCheck`): `N` loads and stores per case of
  `missp`, at any byte of the data memory, so most are misaligned.
- `sa0`: `SCTLR_EL1.SA0` clear (outside `StackOK`): the `missp` tests (SP misaligned), each redrawn
  unless the spec completes in this configuration.
- `e0e`: `SCTLR_EL1.E0E` set (outside `Inv.littleEndian`): as `align`.
- `tbi`: `TCR_EL1.TBI0` clear: the tagged loads and stores of `hwtag` and the tagged branches of
  `hwkind tagbr`, with `addrTop`, the spec's `AddrTop` of the tagged address (the base register's
  value or the branch target) in this configuration: 63, so the tag is part of the address. -/

/-- `SCTLR_EL1` and `TCR_EL1` of the spec state of a configuration of `hwcfg`. -/
def hwCfgRegs : String → Option (BitVec 64 × BitVec 64)
  | "cal" => some (0x10, tbiTCR)
  | "align" => some (0x12, tbiTCR)
  | "sa0" => some (0x0, tbiTCR)
  | "e0e" => some (0x1000010, tbiTCR)
  | "tbi" => some (0x10, 0)
  | _ => none

/-- The witness with the given `SCTLR_EL1` and `TCR_EL1`. Test-only: no theorem is about it. -/
def hwCfgState (sctlr tcr : BitVec 64) (s : MachineData) (pc : Int64) : St :=
  { witnessCU witnessOracle s pc tcr with «_SCTLR_EL1» := sctlr }

/-- `runSpec`, with the exception's syndrome (ISS) in a fault. -/
def runSpecIss (e : Enc) (σ : St) (allOnes : Bool) (base : BitVec 64 := memBase) : Result :=
  let pick := fun w => if allOnes then BitVec.allOnes w else 0
  match (Arm.run e σ).eval pick (if allOnes then 1 else 0) with
  | .ok (.ok ((), σ')) => .ok (specComps σ' base)
  | .ok (.error (Exn.KrakenException x, _)) =>
    .fault s!"exception {repr x.exc.exceptype} iss {hex x.exc.syndrome.iss.v}"
  | .ok (.error (_, _)) => .fault "other exception"
  | .error m => .specFail m

/-- The spec's `AddrTop` of the EL0 address `a` in `σ`. -/
def specAddrTop (σ : St) (a : BitVec 64) (instr : Bool) : String :=
  match ((AddrTop ⟨64, a⟩ instr ⟨2, 0⟩).run σ).eval (fun w => (0 : BitVec w)) 0 with
  | .ok (.ok (n, _)) => toString n
  | _ => "?"

/-- The `hwcfg` line of `t` in the configuration `cfg`. -/
def hwCfgLine (cfg : String) (sctlr tcr : BitVec 64) (t : Test) (base : BitVec 64)
    (target : Option Int64) (extra : String := "") : String :=
  let p : Std.Rco Int64 := ⟨t.pc, t.pc + 4⟩
  let σ := hwCfgState sctlr tcr t.s t.pc
  let σl := witnessTbi t.s t.pc
  let linux := s!"[{jsonComps (runSpecIss t.e σl false base)},{jsonComps (runSpecIss t.e σl true base)}]"
  hwJson t (runKraken t.i t.s p false base) (runKraken t.i t.s p true base)
    (runSpecIss t.e σ false base) (runSpecIss t.e σ true base)
    (s!",\"kind\":\"kvm{cfg}\",\"cfg\":\"{cfg}\",\"specLinux\":{linux}" ++ extra) base target

/-- The `hwcfg` mode. -/
def hwCfgMain (cfg : String) (seed n : Nat) : IO UInt32 := do
  let some (sctlr, tcr) := hwCfgRegs cfg
    | IO.eprintln s!"hwcfg: unknown configuration {cfg} (cal, align, sa0, e0e, tbi)"
      return 2
  let mut g := mkStdGen seed
  if cfg == "cal" then
    -- as `hw`: the cases in turn, each retried until it has an encoding
    let mut found := 0
    while found < n do
      let (t?, g') := (rndHwTest (found % 137)).run g
      g := g'
      let some t := t? | continue
      found := found + 1
      IO.println (hwCfgLine cfg sctlr tcr t memBase (hwTarget t))
    return 0
  -- (case, kind of draw): `rndHwTest`, `missp`, a tagged load or store, a tagged branch
  let cases : List (Nat × String) := match cfg with
    | "tbi" => hwTagCases.map (·, "tagdata") ++ (hwKindCases "tagbr").map (·, "tagbr")
    | "sa0" => (hwKindCases "missp").map (·, "missp")
    | _ => (hwKindCases "missp").map (·, "plain")
  for (k, how) in cases do
    let mut found := 0
    let mut tries := 0
    while found < n && tries < 100000 do
      tries := tries + 1
      let line? ← match how with
        | "plain" => do
          let (t?, g') := (rndHwTest k).run g
          g := g'
          pure (t?.map fun t => hwCfgLine cfg sctlr tcr t memBase (hwTarget t))
        | "missp" => do
          let (v?, g') := (rndHwKindTest "missp" k found).run g
          g := g'
          let some (t, base, target, _) := v? | pure none
          let σ := hwCfgState sctlr tcr t.s t.pc
          match runSpecIss t.e σ false base, runSpecIss t.e σ true base with
          | .ok _, .ok _ => pure (some (hwCfgLine cfg sctlr tcr t base target))
          | _, _ => pure none
        | "tagdata" => do
          let (t?, g') := (rndHwTest k).run g
          g := g'
          let some t := t? | pure none
          let some x := hwTagReg? t | pure none
          let v := (t.s.regs.getXReg x).toBitVec ||| BitVec.ofNat 64 (hwTag * 2 ^ 56)
          let t := { t with s := { t.s with regs := t.s.regs.setXReg x v } }
          let top := specAddrTop (hwCfgState sctlr tcr t.s t.pc) v false
          pure (some (hwCfgLine cfg sctlr tcr t memBase (hwTarget t)
            s!",\"tag\":{hwTag},\"tagReg\":{x.num},\"addrTop\":\"{top}\""))
        | _ => do
          let (v?, g') := (rndHwKindTest "tagbr" k found).run g
          g := g'
          let some (t, base, target, _) := v? | pure none
          let some n := indirectReg t.e | pure none
          let some x := xregs[n]? | pure none
          let v := (t.s.regs.getXReg x).toBitVec
          let top := specAddrTop (hwCfgState sctlr tcr t.s t.pc) v true
          pure (some (hwCfgLine cfg sctlr tcr t base target
            s!",\"tag\":{hwTag},\"tagReg\":{n},\"addrTop\":\"{top}\""))
      let some line := line? | continue
      found := found + 1
      IO.println line
    if found < n then
      IO.eprintln s!"hwcfg {cfg}: case {k}: only {found} tests"
      return 1
  return 0

end KrakenASL.Diff

open KrakenASL KrakenASL.Diff in
public def main (args : List String) : IO UInt32 := do
  if let "hwkind" :: kind :: r := args then
    return ← hwKindMain kind (r.getD 0 "1").toNat! (r.getD 1 "2").toNat!
  if let "hwcfg" :: cfg :: r := args then
    return ← hwCfgMain cfg (r.getD 0 "1").toNat! (r.getD 1 "2").toNat!
  let (hw, asm, rest) := match args with
    | "hw" :: r => (true, false, r)
    | "asm" :: r => (false, true, r)
    | r => (false, false, r)
  let (hwtag, rest) := match rest with
    | "hwtag" :: r => (true, r)
    | r => (false, r)
  let seed := (rest.getD 0 "1").toNat!
  let count := (rest.getD 1 (if hwtag then "2" else "1000")).toNat!
  let mut g := mkStdGen seed
  if hwtag then
    -- `count` tests per case, each retried until it has an encoding and a taggable base.
    for k in hwTagCases do
      let mut found := 0
      let mut tries := 0
      while found < count && tries < 10000 do
        tries := tries + 1
        let (t?, g') := (rndHwTest k).run g
        g := g'
        let some t := t? | continue
        let some x := hwTagReg? t | continue
        found := found + 1
        let p : Std.Rco Int64 := ⟨t.pc, t.pc + 4⟩
        let u0 := runKraken t.i t.s p false
        let u1 := runKraken t.i t.s p true
        let v := (t.s.regs.getXReg x).toBitVec ||| BitVec.ofNat 64 (hwTag * 2 ^ 56)
        let t := { t with s := { t.s with regs := t.s.regs.setXReg x v } }
        let σ := witnessTbi t.s t.pc
        IO.println (hwJson t (runKraken t.i t.s p false) (runKraken t.i t.s p true)
          (runSpec t.e σ false) (runSpec t.e σ true)
          s!",\"tag\":{hwTag},\"tagReg\":{x.num},\"untagged\":[{jsonComps u0},{jsonComps u1}]")
      if found < count then
        IO.eprintln s!"hwtag: case {k}: only {found} tests"
        return 1
    return 0
  if asm then
    -- Each random instruction as Kraken prints it, with the encoder's word (or none). First, the
    -- encoder's classes, so the checker can tell that each was compared.
    IO.println ("{\"classes\":[" ++ ",".intercalate (testClasses.map jsonStr) ++ "]}")
    for _ in [0:count] do
      let (v, g') := (do
        let pc := Int64.ofNat (codeBase + 4 * (← rnd 1024))
        let i ← rndInstr pc
        return (pc, i)).run g
      g := g'
      let (pc, i) := v
      IO.println (asmLine pc i)
    -- Then every prefetch operation in both forms (unsigned and register offset), each with an
    -- encoding, so that every seed compares every operation's `Rt` field with the assemblers. The
    -- proofs cannot catch a wrong one: the spec makes every allocated prefetch operation a no-op.
    -- The rest of each instruction is random; a draw without an encoding is retried.
    for op in prefetchOps do
      for k in ([122, 123] : List Nat) do
        let mut found := false
        let mut tries := 0
        while !found && tries < 100 do
          tries := tries + 1
          let (v, g') := (do
            let pc := Int64.ofNat (codeBase + 4 * (← rnd 1024))
            let i ← rndInstr pc k
            return (pc, i)).run g
          g := g'
          let (pc, i) := v
          let i : Instr := match i with
            | ⟨_, .PRFM _ a⟩ => ⟨.W64, .PRFM op a⟩
            | i => i
          let p : Std.Rco Int64 := ⟨pc, pc + 4⟩
          if (encode i (·.interp! p)).length == 1 then
            found := true
            IO.println (asmLine pc i)
    -- Last, the ledger's instructions without an encoding, which no assembler may accept.
    for (i, k) in noEncodingProbes.zipIdx do
      let pc := Int64.ofNat (codeBase + 4 * k)
      IO.println ("{" ++ s!"\"ledger\":\"no encoding\",\"pc\":{pc.toBitVec.toNat}," ++
        s!"\"asm\":{jsonStr (Kraken.AArch64.Print.instr i)}" ++ "}")
    return 0
  let mut n := 0
  let mut bad := 0
  let mut counts : Std.HashMap String Nat := {}
  if hw then
    IO.println ("{\"classes\":[" ++ ",".intercalate (testClasses.map jsonStr) ++ "]}")
  while n < count do
    -- The hardware tests cycle through the 137 cases of `rndInstr`, one class each, so that every
    -- class runs; a case retries until it has an encoding.
    let (t?, g') := (if hw then rndHwTest (n % 137) else rndTest).run g
    g := g'
    let some t := t? | continue
    n := n + 1
    let p : Std.Rco Int64 := ⟨t.pc, t.pc + 4⟩
    let σ := witness t.s t.pc
    let k0 := runKraken t.i t.s p false
    let k1 := runKraken t.i t.s p true
    let s0 := runSpec t.e σ false
    let s1 := runSpec t.e σ true
    if hw then
      IO.println (hwJson t k0 k1 s0 s1)
      continue
    -- A test is of the encoder's first encoding; the others of the same instruction (only `NOP`'s
    -- word, under the generic hint too) are compared from the same states as well.
    let runs := (t.e, s0, s1) :: ((encode t.i (·.interp! p)).drop 1).map fun e =>
      (e, runSpec e σ false, runSpec e σ true)
    for (e, s0, s1) in runs do
      let name := e.cls.name
      let (tag, msg) := match compare k0 k1 s0 s1 with
        | .agree => ("agree", "")
        | .unsound w => ("UNSOUND", w)
        | .incomplete w => (if imprecise t.i then "imprecise" else "INCOMPLETE", w)
        | .specFail w => ("SPECFAIL", w)
      counts := counts.insert tag (counts.getD tag 0 + 1)
      if tag ∈ ["UNSOUND", "INCOMPLETE", "SPECFAIL"] then
        bad := bad + 1
        if bad ≤ 10 then
          IO.println s!"{tag} {name} word=0x{String.ofList (Nat.toDigits 16 e.word.toNat)}: {msg}"
  unless hw do
    IO.println s!"tests {n}; {counts.toList}"
  return if bad == 0 then 0 else 1
