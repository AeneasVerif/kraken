module

public import Kraken.AArch64.Syntax
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.MainFlat
public import LeanQbeTest.T.AsmLiftCommon
import Kraken.AArch64.Parser
import Kraken.AArch64.Print
import LeanQbe.T.Arm64.PrintAlign
import LeanQbe.T.Arm64.AsmV2.ElfLower
import LeanQbe.T.Driver

/-!
# Tier-0 (+ Simple CFG) AArch64 Assembly -> `TFlat` SSA Lifter (`AsmLiftArm64`)

Lifts `Kraken.AArch64.Program`s into verified-`wfCheck` `LeanQbe.T.TFlatFn` IR + untrusted
`[H1]` `LiftHintsRaw` metadata (`0` x86-64 imports):

* Lazy symbolic `NZCV` flag tracking with direct `SUBS`/`ADDS`/`ANDS` relational fusion and
  backward carry-chain liveness (`ADDS`/`ADCS`, `SUBS`/`SBCS` with inverted Arm64 borrow `!C`).
* Adjacent `MUL` (`MADD .. XZR`) + `UMULH`/`SMULH` pair fusion (in either order!) into `.umulw` /
  `.smulw`, preserving Oracle-1 idempotence on LeanQbe's own Arm64 bignum/crypto output.
* Constant-folding `MOVZ`/`MOVN`/`MOVK` and literal-pool (`LDR =imm`) materialization.
* Non-escaping `[sp + off]` / `[x29 + off]` stack-to-SSA `mem2reg` promotion (including pre/post
  writeback `stp .. [sp, #-sz]!` and `ldp .. [sp], #sz`, plus 4B/8B sub-slot tracking).
* Straight-line and multi-block `TFlat.group` CFG lowering (`B`, `B.cond`, `CBZ`, `CBNZ`, `TBZ`,
  `TBNZ`, `RET`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.AsmLiftArm64

open LeanQbe.T LeanQbeTest.T.AsmLift

public section

/-- Default `Instr` instance (`NOP`) for array indexing. -/
instance : Inhabited Instr := ⟨⟨.W64, .NOP⟩⟩

/-- Map `XReg` (`X0..X30`) to canonical index `0..30`. -/
def xregIdx : XReg → Nat
  | .X0  => 0  | .X1  => 1  | .X2  => 2  | .X3  => 3
  | .X4  => 4  | .X5  => 5  | .X6  => 6  | .X7  => 7
  | .X8  => 8  | .X9  => 9  | .X10 => 10 | .X11 => 11
  | .X12 => 12 | .X13 => 13 | .X14 => 14 | .X15 => 15
  | .X16 => 16 | .X17 => 17 | .X18 => 18 | .X19 => 19
  | .X20 => 20 | .X21 => 21 | .X22 => 22 | .X23 => 23
  | .X24 => 24 | .X25 => 25 | .X26 => 26 | .X27 => 27
  | .X28 => 28 | .X29 => 29 | .X30 => 30

/-- Map canonical index `0..30` back to `XReg`. -/
def idxToXReg : Nat → XReg
  | 0  => .X0  | 1  => .X1  | 2  => .X2  | 3  => .X3
  | 4  => .X4  | 5  => .X5  | 6  => .X6  | 7  => .X7
  | 8  => .X8  | 9  => .X9  | 10 => .X10 | 11 => .X11
  | 12 => .X12 | 13 => .X13 | 14 => .X14 | 15 => .X15
  | 16 => .X16 | 17 => .X17 | 18 => .X18 | 19 => .X19
  | 20 => .X20 | 21 => .X21 | 22 => .X22 | 23 => .X23
  | 24 => .X24 | 25 => .X25 | 26 => .X26 | 27 => .X27
  | 28 => .X28 | 29 => .X29 | _  => .X30

/-- Canonical lowercase name of an `XReg` for `[H1]` `LiftHintsRaw`. -/
def xregName (r : XReg) : String :=
  s!"x{xregIdx r}"

/-- AAPCS64 integer argument registers (`x0..x7`). -/
def aapcsArgRegs : List XReg :=
  [.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7]

/-- Build an explicit positional AAPCS64 integer `AbiSpec` (`nArgs <= 8`, optional `x0` ret). -/
def mkArmPositionalAbi (fnName : String) (nArgs : Nat) (hasRet : Bool) : AbiSpec :=
  let usedArgs := aapcsArgRegs.take nArgs
  { fnName := fnName
    argRegs := usedArgs.map xregIdx
    argTys := usedArgs.map (fun _ => i64)
    retReg? := if hasRet then some (xregIdx .X0) else none
    retTys := if hasRet then [i64] else [] }

/-- Lazy symbolic state of one 64-bit AArch64 GPR (`W32` writes always zero-extend). -/
structure ArmRegSlot where
  val64 : SsaVal 64 := .imm 0#64
  pending32 : Option (SsaVal 32) := none
  deriving Inhabited

/-- Promoted stack-slot entry (`4`-byte or `8`-byte value stored at constant SP offset). -/
inductive StackCell where
  | b32 (v : SsaVal 32)
  | b64 (v : SsaVal 64)
  deriving Inhabited

/-- Symbolic boolean flag expression tracked lazily until consumed. -/
inductive ArmFlagVal where
  | const (b : Bool)
  | var (lvl : Nat)
  | not (f : ArmFlagVal)
  | cmp {w : Nat} (o : CmpOp) (a b : SsaVal w)
  | addV {w : Nat} (a b res : SsaVal w)
  | subV {w : Nat} (a b res : SsaVal w)

/-- Negate an `ArmFlagVal` without double-negation bloat. -/
def ArmFlagVal.neg : ArmFlagVal → ArmFlagVal
  | .const b => .const (!b)
  | .not f => f
  | .cmp o a b => .cmp o.neg a b
  | f => .not f

/-- Last arithmetic / logical flag producer for direct relational condition fusion. -/
inductive ArmCmpInfo where
  | none
  | sub {w : Nat} (a b : SsaVal w)
  | test {w : Nat} (a b : SsaVal w)
  | val {w : Nat} (v : SsaVal w)

/-- Lazy AArch64 `NZCV` status flags (`C = 1` means carry on `ADDS`, NO borrow on `SUBS`!). -/
structure ArmFlags where
  n : ArmFlagVal := .const false
  z : ArmFlagVal := .const false
  c : ArmFlagVal := .const false
  v : ArmFlagVal := .const false
  cmpInfo : ArmCmpInfo := .none

/-- Per-block symbolic machine state during AArch64 -> `TFlat` lifting. -/
structure ArmState where
  b : BlockBuilder := {}
  regs : Array ArmRegSlot := Array.replicate 31 {}
  spOff : Int64 := 0
  fpOff? : Option Int64 := none
  stackSlots : List (Int64 × StackCell) := []
  flags : ArmFlags := {}
  liftedCount : Nat := 0
  stackPromoted : Nat := 0
  touchedRegs : Array Bool := Array.replicate 31 false
  warnings : List String := []

/-- Evaluate a constant `Kraken.AArch64.ConstExpr` (rejecting symbolic labels). -/
def evalConstExpr? : ConstExpr → Option Int64
  | .int64 v => some v
  | .add a b => do pure ((← evalConstExpr? a) + (← evalConstExpr? b))
  | .sub a b => do pure ((← evalConstExpr? a) - (← evalConstExpr? b))
  | _ => none

/-- Materialize an `ArmFlagVal` into an SSA `SsaBool`. -/
def evalFlagVal (b : BlockBuilder) : ArmFlagVal → BlockBuilder × SsaBool
  | .const v => (b, .imm v)
  | .var lvl => (b, .var lvl)
  | .not f =>
    let (b, x) := evalFlagVal b f
    b.mkBoolNot x
  | .cmp o x y => b.mkCmp o x y
  | .addV (w := w) x y res =>
    let (b, xr) := b.mkXor x res
    let (b, yr) := b.mkXor y res
    let (b, both) := b.mkAnd xr yr
    b.mkCmp .slt both (.imm 0#w)
  | .subV (w := w) x y res =>
    let (b, xy) := b.mkXor x y
    let (b, xr) := b.mkXor x res
    let (b, both) := b.mkAnd xy xr
    b.mkCmp .slt both (.imm 0#w)

/-- Materialize an AArch64 `CondCode` from lazy `ArmFlags` with direct `SUBS`/`ANDS` fusion. -/
def evalCondCode (b : BlockBuilder) (fl : ArmFlags) (cc : CondCode) : BlockBuilder × SsaBool :=
  match cc with
  | .AL | .NV => (b, .imm true)
  | .CS =>
    match fl.cmpInfo with
    | .sub x y => b.mkCmp .uge x y
    | _ => evalFlagVal b fl.c
  | .CC =>
    match fl.cmpInfo with
    | .sub x y => b.mkCmp .ult x y
    | _ => evalFlagVal b fl.c.neg
  | .VS => evalFlagVal b fl.v
  | .VC => evalFlagVal b fl.v.neg
  | .EQ =>
    match fl.cmpInfo with
    | .sub x y => b.mkCmp .eq x y
    | .test (w := w) x y =>
      if x == y then b.mkCmp .eq x (.imm 0#w)
      else
        let (b, t) := b.mkAnd x y
        b.mkCmp .eq t (.imm 0#w)
    | .val (w := w) v => b.mkCmp .eq v (.imm 0#w)
    | .none => evalFlagVal b fl.z
  | .NE =>
    match fl.cmpInfo with
    | .sub x y => b.mkCmp .ne x y
    | .test (w := w) x y =>
      if x == y then b.mkCmp .ne x (.imm 0#w)
      else
        let (b, t) := b.mkAnd x y
        b.mkCmp .ne t (.imm 0#w)
    | .val (w := w) v => b.mkCmp .ne v (.imm 0#w)
    | .none => evalFlagVal b fl.z.neg
  | .HI =>
    match fl.cmpInfo with
    | .sub x y => b.mkCmp .ugt x y
    | _ =>
      let (b, vc) := evalFlagVal b fl.c
      let (b, vz) := evalFlagVal b fl.z.neg
      b.mkBoolAnd vc vz
  | .LS =>
    match fl.cmpInfo with
    | .sub x y => b.mkCmp .ule x y
    | _ =>
      let (b, nvc) := evalFlagVal b fl.c.neg
      let (b, vz) := evalFlagVal b fl.z
      b.mkBoolOr nvc vz
  | .MI =>
    match fl.cmpInfo with
    | .test (w := w) x y =>
      if x == y then b.mkCmp .slt x (.imm 0#w)
      else
        let (b, t) := b.mkAnd x y
        b.mkCmp .slt t (.imm 0#w)
    | .val (w := w) v => b.mkCmp .slt v (.imm 0#w)
    | _ => evalFlagVal b fl.n
  | .PL =>
    match fl.cmpInfo with
    | .test (w := w) x y =>
      if x == y then b.mkCmp .sge x (.imm 0#w)
      else
        let (b, t) := b.mkAnd x y
        b.mkCmp .sge t (.imm 0#w)
    | .val (w := w) v => b.mkCmp .sge v (.imm 0#w)
    | _ => evalFlagVal b fl.n.neg
  | .GE =>
    match fl.cmpInfo with
    | .sub x y => b.mkCmp .sge x y
    | _ =>
      let (b, vn) := evalFlagVal b fl.n
      let (b, vv) := evalFlagVal b fl.v
      let (b, xr) := b.mkBoolXor vn vv
      b.mkBoolNot xr
  | .LT =>
    match fl.cmpInfo with
    | .sub x y => b.mkCmp .slt x y
    | _ =>
      let (b, vn) := evalFlagVal b fl.n
      let (b, vv) := evalFlagVal b fl.v
      b.mkBoolXor vn vv
  | .GT =>
    match fl.cmpInfo with
    | .sub x y => b.mkCmp .sgt x y
    | _ =>
      let (b, nz) := evalFlagVal b fl.z.neg
      let (b, vn) := evalFlagVal b fl.n
      let (b, vv) := evalFlagVal b fl.v
      let (b, xr) := b.mkBoolXor vn vv
      let (b, eqnv) := b.mkBoolNot xr
      b.mkBoolAnd nz eqnv
  | .LE =>
    match fl.cmpInfo with
    | .sub x y => b.mkCmp .sle x y
    | _ =>
      let (b, vz) := evalFlagVal b fl.z
      let (b, vn) := evalFlagVal b fl.n
      let (b, vv) := evalFlagVal b fl.v
      let (b, xr) := b.mkBoolXor vn vv
      b.mkBoolOr vz xr

/-- Read full 64-bit SSA value of `XReg`, flushing any pending `.W32` zero-extension. -/
def readXReg64 (st : ArmState) (r : XReg) : ArmState × SsaVal 64 :=
  let idx := xregIdx r
  let slot : ArmRegSlot := st.regs[idx]!
  let touched := st.touchedRegs.set! idx true
  match slot.pending32 with
  | none => ({ st with touchedRegs := touched }, slot.val64)
  | some v32 =>
    let (b, v64) := st.b.mkZext 32 64 v32 (some (xregName r))
    let regs := st.regs.set! idx { val64 := v64, pending32 := none }
    ({ st with b := b, regs := regs, touchedRegs := touched }, v64)

/-- Read `XReg` at width `w` (`.W32` or `.W64`). -/
def readXReg (st : ArmState) (w : RegWidth) (r : XReg) : ArmState × SsaVal w.bits :=
  let idx := xregIdx r
  let slot : ArmRegSlot := st.regs[idx]!
  let touched := st.touchedRegs.set! idx true
  match w with
  | .W64 => readXReg64 st r
  | .W32 =>
    match slot.pending32 with
    | some v32 => ({ st with touchedRegs := touched }, v32)
    | none =>
      let (b, v32) := st.b.mkTrunc 64 32 slot.val64
      ({ st with b := b, touchedRegs := touched }, v32)

/-- Write `XReg` at width `w` (`.W32` always zero-extends to 64 bits on AArch64). -/
def writeXReg (st : ArmState) (w : RegWidth) (r : XReg) (v : SsaVal w.bits) : ArmState :=
  let idx := xregIdx r
  let touched := st.touchedRegs.set! idx true
  match w with
  | .W64 =>
    { st with regs := st.regs.set! idx { val64 := v, pending32 := none }, touchedRegs := touched }
  | .W32 =>
    match v with
    | .imm c =>
      { st with
        regs := st.regs.set! idx { val64 := .imm (c.setWidth 64), pending32 := some v }
        touchedRegs := touched }
    | _ =>
      { st with
        regs := st.regs.set! idx { val64 := .imm 0#64, pending32 := some v }
        touchedRegs := touched }

/-- Read a `RegOrZr w` (`XZR`/`WZR` returns `0`). -/
def readRegOrZr {w : RegWidth} (st : ArmState) (r : RegOrZr w) : ArmState × SsaVal w.bits :=
  match r with
  | .low .XZR _ => (st, .imm 0#w.bits)
  | .low (.reg xr) _ => readXReg st w xr

/-- Write a `RegOrZr w` (writes to `XZR`/`WZR` are discarded). -/
def writeRegOrZr {w : RegWidth} (st : ArmState) (r : RegOrZr w) (v : SsaVal w.bits) : ArmState :=
  match r with
  | .low .XZR _ => st
  | .low (.reg xr) _ => writeXReg st w xr v

/-- Hint name for a destination `RegOrZr w`. -/
def zrHint? {w : RegWidth} : RegOrZr w → Option String
  | .low .XZR _ => none
  | .low (.reg xr) _ => some (xregName xr)

/-- Hint name for a destination `RegOrSp w`. -/
def spHint? {w : RegWidth} : RegOrSp w → Option String
  | .low .SP _ => none
  | .low (.reg xr) _ => some (xregName xr)

/-- Read a non-SP `RegOrSp w`. -/
def readRegOrSpNonSp {w : RegWidth} (st : ArmState) (r : RegOrSp w) :
    Except String (ArmState × SsaVal w.bits) :=
  match r with
  | .low .SP _ => .error "escaping SP read into general ALU expression"
  | .low (.reg xr) _ => .ok (readXReg st w xr)

/-- Write a non-SP `RegOrSp w`. -/
def writeRegOrSpNonSp {w : RegWidth} (st : ArmState) (r : RegOrSp w) (v : SsaVal w.bits) :
    Except String ArmState :=
  match r with
  | .low .SP _ => .error "non-constant write to SP"
  | .low (.reg xr) _ => .ok (writeXReg st w xr v)

/-! ## Operand, Extension, Shift & Stack/Heap Address Evaluation -/

/-- Evaluate an `ExtRegExpr` into `SsaVal w.bits` matching `BitVec.apply_extend`. -/
def evalExtReg (st : ArmState) (w : RegWidth) (er : ExtRegExpr) : ArmState × SsaVal w.bits :=
  let (st, v64) :=
    match er.reg.reg with
    | .low .XZR _ => (st, Arg.imm 0#64)
    | .low (.reg xr) _ => readXReg64 st xr
  let (b, ext64) :=
    match er.ext.type with
    | .UXTB =>
      let (b, lo) := st.b.mkTrunc 64 8 v64
      b.mkZext 8 64 lo
    | .SXTB =>
      let (b, lo) := st.b.mkTrunc 64 8 v64
      b.mkSext 8 64 lo
    | .UXTH =>
      let (b, lo) := st.b.mkTrunc 64 16 v64
      b.mkZext 16 64 lo
    | .SXTH =>
      let (b, lo) := st.b.mkTrunc 64 16 v64
      b.mkSext 16 64 lo
    | .UXTW =>
      let (b, lo) := st.b.mkTrunc 64 32 v64
      b.mkZext 32 64 lo
    | .SXTW =>
      let (b, lo) := st.b.mkTrunc 64 32 v64
      b.mkSext 32 64 lo
    | .UXTX | .SXTX => (st.b, v64)
  let shAmt : Nat :=
    match er.ext.amount with
    | .E0 => 0 | .E1 => 1 | .E2 => 2 | .E3 => 3 | .E4 => 4
  let (b, shifted64) :=
    if shAmt == 0 then (b, ext64)
    else b.mkShl ext64 (Arg.imm (BitVec.ofNat 64 shAmt))
  let (b, out) := b.mkTrunc 64 w.bits shifted64
  ({ st with b := b }, out)

/-- Evaluate an `ExtOrImmReg` at width `w`. -/
def evalExtOrImm (st : ArmState) (w : RegWidth) (e : ExtOrImmReg) :
    Except String (ArmState × SsaVal w.bits) :=
  match e with
  | .ext er => .ok (evalExtReg st w er)
  | .imm ie =>
    match evalConstExpr? ie.imm with
    | some imm =>
      let v : Int := match ie.shift with | .S0 => imm.toInt | .S12 => imm.toInt <<< 12
      .ok (st, .imm (BitVec.ofInt w.bits v))
    | none => .error s!"unresolved symbolic immediate: {repr ie.imm}"

/-- Evaluate a `ShiftRegExpr w` matching `ShiftRegExpr.interp`. -/
def evalShiftReg {w : RegWidth} (st : ArmState) (sr : ShiftRegExpr w) :
    ArmState × SsaVal w.bits :=
  let (st, base) := readRegOrZr st sr.reg
  let amt := sr.amount.toInt.toNat % w.bits
  if amt == 0 then (st, base)
  else
    let amtImm : SsaVal w.bits := .imm (BitVec.ofNat w.bits amt)
    let (b, res) :=
      match sr.shift with
      | .LSL => st.b.mkShl base amtImm
      | .LSR => st.b.mkLshr base amtImm
      | .ASR => st.b.mkAshr base amtImm
      | .ROR => st.b.mkRotr base amtImm
    ({ st with b := b }, res)

/-- Read `bytes` (`4` or `8`) from promoted stack slots at constant SP offset `off`. -/
def readStackCell (st : ArmState) (off : Int64) (w : RegWidth) : ArmState × SsaVal w.bits :=
  match w with
  | .W64 =>
    match st.stackSlots.lookup off with
    | some (.b64 v64) => ({ st with stackPromoted := st.stackPromoted + 1 }, v64)
    | some (.b32 v32) =>
      let (b, v64) := st.b.mkZext 32 64 v32
      ({ st with b := b, stackPromoted := st.stackPromoted + 1 }, v64)
    | none => ({ st with stackPromoted := st.stackPromoted + 1 }, .imm 0#64)
  | .W32 =>
    match st.stackSlots.lookup off with
    | some (.b32 v32) => ({ st with stackPromoted := st.stackPromoted + 1 }, v32)
    | some (.b64 v64) =>
      let (b, v32) := st.b.mkTrunc 64 32 v64
      ({ st with b := b, stackPromoted := st.stackPromoted + 1 }, v32)
    | none =>
      match st.stackSlots.lookup (off - 4) with
      | some (.b64 v64) =>
        let (b, hi) := st.b.mkLshr v64 (.imm 32#64)
        let (b, v32) := b.mkTrunc 64 32 hi
        ({ st with b := b, stackPromoted := st.stackPromoted + 1 }, v32)
      | _ => ({ st with stackPromoted := st.stackPromoted + 1 }, .imm 0#32)

/-- Write `w` (`4` or `8` bytes) to promoted stack slots at constant SP offset `off`. -/
def writeStackCell (st : ArmState) (off : Int64) (w : RegWidth) (v : SsaVal w.bits) : ArmState :=
  match w with
  | .W64 =>
    let rest := st.stackSlots.filter fun p => p.1 != off && p.1 != off + 4
    { st with stackSlots := (off, .b64 v) :: rest, stackPromoted := st.stackPromoted + 1 }
  | .W32 =>
    let rest := st.stackSlots.filter fun p => p.1 != off
    { st with stackSlots := (off, .b32 v) :: rest, stackPromoted := st.stackPromoted + 1 }

/-- Resolve an `AddrExpr`: returns either `Sum.inl (effStackOff, updatedSt)` for non-escaping
stack slots (`SP` or frame-pointer `X29`) or `Sum.inr (addr64, updatedSt)` for heap memory
(handling `Pre` and `Post` base writeback automatically!). -/
def resolveAddrExpr (st : ArmState) (a : AddrExpr) :
    Except String ((Int64 × ArmState) ⊕ (SsaVal 64 × ArmState)) := do
  match a.base, a.off with
  | .low .SP .W64, .imm ia =>
    let off ← match evalConstExpr? ia.imm with
      | some d => .ok d
      | none => .error "symbolic SP immediate offset"
    match ia.index with
    | none => .ok (.inl (st.spOff + off, st))
    | some .Pre =>
      let sp' := st.spOff + off
      .ok (.inl (sp', { st with spOff := sp' }))
    | some .Post =>
      let cur := st.spOff
      .ok (.inl (cur, { st with spOff := cur + off }))
  | .low .SP .W64, .reg _ => .error "indexed SP address (escaping stack buffer)"
  | .low (.reg .X29) .W64, .imm ia =>
    match st.fpOff?, ia.index, evalConstExpr? ia.imm with
    | some fp, none, some off => .ok (.inl (fp + off, st))
    | none, _, _ => do
      let off ← match evalConstExpr? ia.imm with
        | some d => .ok d
        | none => .error "unresolved symbolic offset"
      let (st, base) := readXReg64 st .X29
      let offBv := BitVec.ofInt 64 off.toInt
      let (b, sum) := st.b.mkAdd base (.imm offBv)
      let st1 := { st with b := b }
      match ia.index with
      | none => .ok (.inr (sum, st1))
      | some .Pre => .ok (.inr (sum, writeXReg st1 .W64 .X29 sum))
      | some .Post => .ok (.inr (base, writeXReg st1 .W64 .X29 sum))
    | _, _, _ => .error "unsupported pre/post writeback on active frame pointer X29"
  | .low (.reg xr) .W64, .imm ia =>
    let off ← match evalConstExpr? ia.imm with
      | some d => .ok d
      | none => .error s!"unresolved symbolic memory offset: {repr ia.imm}"
    let (st, base) := readXReg64 st xr
    let offBv := BitVec.ofInt 64 off.toInt
    let (b, sum) := st.b.mkAdd base (.imm offBv)
    let st1 := { st with b := b }
    match ia.index with
    | none => .ok (.inr (sum, st1))
    | some .Pre => .ok (.inr (sum, writeXReg st1 .W64 xr sum))
    | some .Post => .ok (.inr (base, writeXReg st1 .W64 xr sum))
  | .low (.reg xr) .W64, .reg mr =>
    let (st, base) := readXReg64 st xr
    let (st, idx64) :=
      match mr.reg.reg with
      | .low .XZR _ => (st, Arg.imm 0#64)
      | .low (.reg ir) _ => readXReg64 st ir
    let (b, extIdx) :=
      match mr.ext.type with
      | .UXTW =>
        let (b, lo) := st.b.mkTrunc 64 32 idx64
        b.mkZext 32 64 lo
      | .SXTW =>
        let (b, lo) := st.b.mkTrunc 64 32 idx64
        b.mkSext 32 64 lo
      | .UXTX | .SXTX => (st.b, idx64)
    let shAmt : Nat :=
      match mr.ext.amount with | .E0 => 0 | .E1 => 1 | .E2 => 2 | .E3 => 3
    let (b, scaled) :=
      if shAmt == 0 then (b, extIdx)
      else b.mkShl extIdx (Arg.imm (BitVec.ofNat 64 shAmt))
    let (b, addr) := b.mkAdd base scaled
    .ok (.inr (addr, { st with b := b }))

/-- Convert an `UnscaledAddrExpr` into an equivalent `AddrExpr` (`index := none`). -/
def unscaledToAddr (u : UnscaledAddrExpr) : AddrExpr :=
  { base := u.base, off := .imm { imm := u.imm, index := none } }

/-! ## Memory Load / Store Lifting -/

/-- Helper for sub-word loads (`W8`/`W16`/`W32`) with zero or sign extension into `w`. -/
def loadSubWord (st : ArmState) (w : RegWidth) (a : AddrExpr) (mw : MemWidth) (signed : Bool)
    (dst : RegOrZr w) : Except String ArmState := do
  match ← resolveAddrExpr st a with
  | .inl (off, st1) =>
    let (st2, v32) := readStackCell st1 off .W32
    let (b, truncV) := st2.b.mkTrunc 32 mw.bits v32
    let (b, extV) :=
      if signed then b.mkSext mw.bits w.bits truncV (zrHint? dst)
      else b.mkZext mw.bits w.bits truncV (zrHint? dst)
    .ok (writeRegOrZr { st2 with b := b } dst extV)
  | .inr (addr, st1) =>
    let (b, raw) := st1.b.emitLoad (.bits mw.bits) addr
    let (b, extV) :=
      if signed then b.mkSext mw.bits w.bits raw (zrHint? dst)
      else b.mkZext mw.bits w.bits raw (zrHint? dst)
    .ok (writeRegOrZr { st1 with b := b } dst extV)

/-- Helper for sub-word stores (`W8`/`W16`) from a 32-bit `RegOrZr .W32`. -/
def storeSubWord (st : ArmState) (a : AddrExpr) (mw : MemWidth) (src : RegOrZr .W32) :
    Except String ArmState := do
  let (st0, v32) := readRegOrZr st src
  match ← resolveAddrExpr st0 a with
  | .inl (off, st1) =>
    if mw == .W32 then .ok (writeStackCell st1 off .W32 v32)
    else
      let (b, tr) := st1.b.mkTrunc 32 mw.bits v32
      let (b, z32) := b.mkZext mw.bits 32 tr
      .ok (writeStackCell { st1 with b := b } off .W32 z32)
  | .inr (addr, st1) =>
    let (b, tr) := st1.b.mkTrunc 32 mw.bits v32
    .ok { st1 with b := b.emitStore tr addr }

/-- Helper for full-width (`W32`/`W64`) load from `AddrExpr`. -/
def loadFullWord (st : ArmState) (w : RegWidth) (a : AddrExpr) (dst : RegOrZr w) :
    Except String ArmState := do
  match ← resolveAddrExpr st a with
  | .inl (off, st1) =>
    let (st2, v) := readStackCell st1 off w
    .ok (writeRegOrZr st2 dst v)
  | .inr (addr, st1) =>
    let (b, v) := st1.b.emitLoad (.bits w.bits) addr (zrHint? dst)
    .ok (writeRegOrZr { st1 with b := b } dst v)

/-- Helper for full-width (`W32`/`W64`) store to `AddrExpr`. -/
def storeFullWord (st : ArmState) (w : RegWidth) (a : AddrExpr) (src : RegOrZr w) :
    Except String ArmState := do
  let (st0, v) := readRegOrZr st src
  match ← resolveAddrExpr st0 a with
  | .inl (off, st1) => .ok (writeStackCell st1 off w v)
  | .inr (addr, st1) => .ok { st1 with b := st1.b.emitStore v addr }

/-- Lift a single/pair memory instruction (`LDR*`, `STR*`, `LDUR*`, `STUR*`, `LDP*`, `STP`). -/
def liftMemOp (st : ArmState) (w : RegWidth) (op : Operation w) : Except String ArmState := do
  match w, op with
  | w, .LDR dst (.lit (.pool lp)) =>
    match evalConstExpr? lp.expr with
    | some imm => .ok (writeRegOrZr st dst (Arg.imm (BitVec.ofInt w.bits imm.toInt)))
    | none => .error "unresolved symbolic literal-pool load"
  | _, .LDR _ (.lit (.addr _)) => .error "unsupported opcode: ldr-label"
  | w, .LDR dst (.addr a) => loadFullWord st w a dst
  | w, .LDUR dst u => loadFullWord st w (unscaledToAddr u) dst
  | w, .STR src a => storeFullWord st w a src
  | w, .STUR src u => storeFullWord st w (unscaledToAddr u) src
  | w, .LDP d1 d2 a =>
    let step : Int64 := Int64.ofNat w.bytes
    match ← resolveAddrExpr st a with
    | .inl (off, st1) =>
      let (st2, v1) := readStackCell st1 off w
      let (st3, v2) := readStackCell st2 (off + step) w
      .ok (writeRegOrZr (writeRegOrZr st3 d1 v1) d2 v2)
    | .inr (addr, st1) =>
      let (b, v1) := st1.b.emitLoad (.bits w.bits) addr (zrHint? d1)
      let (b, addr2) := b.mkAdd addr (Arg.imm (BitVec.ofNat 64 w.bytes))
      let (b, v2) := b.emitLoad (.bits w.bits) addr2 (zrHint? d2)
      .ok (writeRegOrZr (writeRegOrZr { st1 with b := b } d1 v1) d2 v2)
  | w, .STP s1 s2 a =>
    let step : Int64 := Int64.ofNat w.bytes
    let (st0, v1) := readRegOrZr st s1
    let (st0, v2) := readRegOrZr st0 s2
    match ← resolveAddrExpr st0 a with
    | .inl (off, st1) =>
      let st2 := writeStackCell st1 off w v1
      .ok (writeStackCell st2 (off + step) w v2)
    | .inr (addr, st1) =>
      let b := st1.b.emitStore v1 addr
      let (b, addr2) := b.mkAdd addr (Arg.imm (BitVec.ofNat 64 w.bytes))
      let b := b.emitStore v2 addr2
      .ok { st1 with b := b }
  | .W32, .LDRB dst a => loadSubWord st .W32 a .W8 false dst
  | .W32, .LDURB dst u => loadSubWord st .W32 (unscaledToAddr u) .W8 false dst
  | w, .LDRSB dst a => loadSubWord st w a .W8 true dst
  | w, .LDURSB dst u => loadSubWord st w (unscaledToAddr u) .W8 true dst
  | .W32, .LDRH dst a => loadSubWord st .W32 a .W16 false dst
  | .W32, .LDURH dst u => loadSubWord st .W32 (unscaledToAddr u) .W16 false dst
  | w, .LDRSH dst a => loadSubWord st w a .W16 true dst
  | w, .LDURSH dst u => loadSubWord st w (unscaledToAddr u) .W16 true dst
  | .W64, .LDRSW dst (.addr a) => loadSubWord st .W64 a .W32 true dst
  | .W64, .LDRSW dst (.lit (.pool lp)) =>
    match evalConstExpr? lp.expr with
    | some imm => .ok (writeRegOrZr st dst (Arg.imm (BitVec.ofInt 64 imm.toInt)))
    | none => .error "unresolved symbolic literal-pool ldrsw"
  | .W64, .LDRSW _ (.lit (.addr _)) => .error "unsupported opcode: ldrsw-label"
  | .W64, .LDURSW dst u => loadSubWord st .W64 (unscaledToAddr u) .W32 true dst
  | .W64, .LDPSW d1 d2 a =>
    match ← resolveAddrExpr st a with
    | .inl (off, st1) =>
      let (st2, v1) := readStackCell st1 off .W32
      let (st3, v2) := readStackCell st2 (off + 4) .W32
      let (b, s1) := st3.b.mkSext 32 64 v1 (zrHint? d1)
      let (b, s2) := b.mkSext 32 64 v2 (zrHint? d2)
      .ok (writeRegOrZr (writeRegOrZr { st3 with b := b } d1 s1) d2 s2)
    | .inr (addr, st1) =>
      let (b, v1) := st1.b.emitLoad (.bits 32) addr
      let (b, addr2) := b.mkAdd addr (Arg.imm 4#64)
      let (b, v2) := b.emitLoad (.bits 32) addr2
      let (b, s1) := b.mkSext 32 64 v1 (zrHint? d1)
      let (b, s2) := b.mkSext 32 64 v2 (zrHint? d2)
      .ok (writeRegOrZr (writeRegOrZr { st1 with b := b } d1 s1) d2 s2)
  | .W32, .STRB src a => storeSubWord st a .W8 src
  | .W32, .STURB src u => storeSubWord st (unscaledToAddr u) .W8 src
  | .W32, .STRH src a => storeSubWord st a .W16 src
  | .W32, .STURH src u => storeSubWord st (unscaledToAddr u) .W16 src
  | _, _ => .error "internal: non-mem op dispatched to liftMemOp"

/-! ## Arithmetic, Carry, Multiply, Logic, Bitfield & Select Lifting -/

/-- Backward liveness `(readsCarryChain, writesC)` for `ADC`/`ADCS`/`SBC`/`SBCS` carry chains. -/
def instrCarryInfo (ins : Instr) : Bool × Bool :=
  match ins.operation with
  | .ADC _ _ _ | .SBC _ _ _ => (true, false)
  | .ADCS _ _ _ | .SBCS _ _ _ => (true, true)
  | .ADDS_e _ _ _ | .ADDS_s _ _ _ | .SUBS_e _ _ _ | .SUBS_s _ _ _
  | .ANDS_i _ _ _ | .ANDS_s _ _ _ | .BICS_s _ _ _
  | .CCMP_reg _ _ _ _ | .CCMP_imm _ _ _ _ | .CCMN_reg _ _ _ _ | .CCMN_imm _ _ _ _ =>
    (false, true)
  | _ => (false, false)

/-- Compute `carryLiveAfter[i]` (whether `C` feeds a downstream `ADC*`/`SBC*` in this block). -/
def computeCarryLiveAfter (insns : Array Instr) : Array Bool :=
  Id.run do
    let n := insns.size
    let mut out := Array.replicate n false
    let mut live := false
    for k in [0:n] do
      let idx := n - 1 - k
      out := out.set! idx live
      let (rd, wr) := instrCarryInfo insns[idx]!
      live := rd || (live && !wr)
    return out

/-- Lift AArch64 arithmetic and carry instructions (`ADD*`, `SUB*`, `ADC*`, `SBC*`). -/
def liftArithCarryOp {w : RegWidth} (st : ArmState) (carryLive : Bool) (op : Operation w) :
    Except String ArmState := do
  let doAdd (st0 : ArmState) (a bArg : SsaVal w.bits) (setFl : Bool) (hint? : Option String) :
      ArmState × SsaVal w.bits :=
    if setFl && carryLive then
      let (b, sum, cout) := st0.b.emit2 (.addc w.bits) (a, bArg, .imm false, ()) hint? (some "C")
      let fl : ArmFlags :=
        { n := .cmp .slt sum (.imm 0#w.bits)
          z := .cmp .eq sum (.imm 0#w.bits)
          c := match cout with | .var l => .var l | .imm v => .const v
          v := .addV a bArg sum
          cmpInfo := .val sum }
      ({ st0 with b := b, flags := fl }, sum)
    else
      let (b, sum) := st0.b.mkAdd a bArg hint?
      let fl : ArmFlags :=
        if setFl then
          { n := .cmp .slt sum (.imm 0#w.bits)
            z := .cmp .eq sum (.imm 0#w.bits)
            c := .cmp .ult sum a
            v := .addV a bArg sum
            cmpInfo := .val sum }
        else st0.flags
      ({ st0 with b := b, flags := fl }, sum)
  let doSub (st0 : ArmState) (a bArg : SsaVal w.bits) (setFl : Bool) (hint? : Option String) :
      ArmState × SsaVal w.bits :=
    if setFl && carryLive then
      let (b, diff, bout) := st0.b.emit2 (.subb w.bits) (a, bArg, .imm false, ()) hint? (some "C")
      let cFlag : ArmFlagVal :=
        match bout with | .var l => .not (.var l) | .imm v => .const (!v)
      let fl : ArmFlags :=
        { n := .cmp .slt diff (.imm 0#w.bits)
          z := .cmp .eq diff (.imm 0#w.bits)
          c := cFlag
          v := .subV a bArg diff
          cmpInfo := .sub a bArg }
      ({ st0 with b := b, flags := fl }, diff)
    else
      let (b, diff) := st0.b.mkSub a bArg hint?
      let fl : ArmFlags :=
        if setFl then
          { n := .cmp .slt diff (.imm 0#w.bits)
            z := .cmp .eq diff (.imm 0#w.bits)
            c := .cmp .uge a bArg
            v := .subV a bArg diff
            cmpInfo := .sub a bArg }
        else st0.flags
      ({ st0 with b := b, flags := fl }, diff)
  match op with
  | .ADD_e dst src1 src2 =>
    if w == .W64 && dst == .low .SP w && src1 == .low .SP w then
      match src2 with
      | .imm ie =>
        match evalConstExpr? ie.imm with
        | some d =>
          let delta : Int64 := match ie.shift with | .S0 => d | .S12 => d <<< 12
          .ok { st with spOff := st.spOff + delta }
        | none => .error "symbolic add to sp"
      | .ext _ => .error "register add to sp"
    else if w == .W64 && dst == .low (.reg .X29) w && src1 == .low .SP w then
      match src2 with
      | .imm ie =>
        match evalConstExpr? ie.imm with
        | some d =>
          let delta : Int64 := match ie.shift with | .S0 => d | .S12 => d <<< 12
          .ok { st with fpOff? := some (st.spOff + delta) }
        | none => .error "symbolic add sp to x29"
      | .ext _ => .error "escaping sp add into x29"
    else
      let (st1, a) ← readRegOrSpNonSp st src1
      let (st2, bArg) ← evalExtOrImm st1 w src2
      let (st3, sum) := doAdd st2 a bArg false (spHint? dst)
      writeRegOrSpNonSp st3 dst sum
  | .SUB_e dst src1 src2 =>
    if w == .W64 && dst == .low .SP w && src1 == .low .SP w then
      match src2 with
      | .imm ie =>
        match evalConstExpr? ie.imm with
        | some d =>
          let delta : Int64 := match ie.shift with | .S0 => d | .S12 => d <<< 12
          .ok { st with spOff := st.spOff - delta }
        | none => .error "symbolic sub from sp"
      | .ext _ => .error "register sub from sp"
    else
      let (st1, a) ← readRegOrSpNonSp st src1
      let (st2, bArg) ← evalExtOrImm st1 w src2
      let (st3, diff) := doSub st2 a bArg false (spHint? dst)
      writeRegOrSpNonSp st3 dst diff
  | .ADD_s dst src1 src2 =>
    let (st1, a) := readRegOrZr st src1
    let (st2, bArg) := evalShiftReg st1 src2
    let (st3, sum) := doAdd st2 a bArg false (zrHint? dst)
    .ok (writeRegOrZr st3 dst sum)
  | .SUB_s dst src1 src2 =>
    let (st1, a) := readRegOrZr st src1
    let (st2, bArg) := evalShiftReg st1 src2
    let (st3, diff) := doSub st2 a bArg false (zrHint? dst)
    .ok (writeRegOrZr st3 dst diff)
  | .ADDS_e dst src1 src2 =>
    let (st1, a) ← readRegOrSpNonSp st src1
    let (st2, bArg) ← evalExtOrImm st1 w src2
    let (st3, sum) := doAdd st2 a bArg true (zrHint? dst)
    .ok (writeRegOrZr st3 dst sum)
  | .ADDS_s dst src1 src2 =>
    let (st1, a) := readRegOrZr st src1
    let (st2, bArg) := evalShiftReg st1 src2
    let (st3, sum) := doAdd st2 a bArg true (zrHint? dst)
    .ok (writeRegOrZr st3 dst sum)
  | .SUBS_e dst src1 src2 =>
    let (st1, a) ← readRegOrSpNonSp st src1
    let (st2, bArg) ← evalExtOrImm st1 w src2
    let (st3, diff) := doSub st2 a bArg true (zrHint? dst)
    .ok (writeRegOrZr st3 dst diff)
  | .SUBS_s dst src1 src2 =>
    let (st1, a) := readRegOrZr st src1
    let (st2, bArg) := evalShiftReg st1 src2
    let (st3, diff) := doSub st2 a bArg true (zrHint? dst)
    .ok (writeRegOrZr st3 dst diff)
  | .ADC dst src1 src2 =>
    let (st, a) := readRegOrZr st src1
    let (st, bArg) := readRegOrZr st src2
    let (b, cin) := evalFlagVal st.b st.flags.c
    let (b, sum, _) := b.emit2 (.addc w.bits) (a, bArg, cin, ()) (zrHint? dst)
    .ok (writeRegOrZr { st with b := b } dst sum)
  | .ADCS dst src1 src2 =>
    let (st, a) := readRegOrZr st src1
    let (st, bArg) := readRegOrZr st src2
    let (b, cin) := evalFlagVal st.b st.flags.c
    let (b, sum, cout) := b.emit2 (.addc w.bits) (a, bArg, cin, ()) (zrHint? dst) (some "C")
    let fl : ArmFlags :=
      { n := .cmp .slt sum (.imm 0#w.bits)
        z := .cmp .eq sum (.imm 0#w.bits)
        c := match cout with | .var l => .var l | .imm v => .const v
        v := .addV a bArg sum
        cmpInfo := .val sum }
    .ok (writeRegOrZr { st with b := b, flags := fl } dst sum)
  | .SBC dst src1 src2 =>
    let (st, a) := readRegOrZr st src1
    let (st, bArg) := readRegOrZr st src2
    let (b, bin) := evalFlagVal st.b st.flags.c.neg
    let (b, diff, _) := b.emit2 (.subb w.bits) (a, bArg, bin, ()) (zrHint? dst)
    .ok (writeRegOrZr { st with b := b } dst diff)
  | .SBCS dst src1 src2 =>
    let (st, a) := readRegOrZr st src1
    let (st, bArg) := readRegOrZr st src2
    let (b, bin) := evalFlagVal st.b st.flags.c.neg
    let (b, diff, bout) := b.emit2 (.subb w.bits) (a, bArg, bin, ()) (zrHint? dst) (some "C")
    let cFlag : ArmFlagVal :=
      match bout with | .var l => .not (.var l) | .imm v => .const (!v)
    let fl : ArmFlags :=
      { n := .cmp .slt diff (.imm 0#w.bits)
        z := .cmp .eq diff (.imm 0#w.bits)
        c := cFlag
        v := .subV a bArg diff
        cmpInfo := .val diff }
    .ok (writeRegOrZr { st with b := b, flags := fl } dst diff)
  | _ => .error "internal: non-arith op dispatched to liftArithCarryOp"

/-- Set `ArmFlags` after a flag-setting bitwise op (`ANDS_i`, `ANDS_s`, `BICS_s`). -/
def setLogicFlags {w : RegWidth} (res : SsaVal w.bits) (info : ArmCmpInfo) : ArmFlags :=
  { n := .cmp .slt res (.imm 0#w.bits)
    z := .cmp .eq res (.imm 0#w.bits)
    c := .const false
    v := .const false
    cmpInfo := info }

/-- Lift multiply, divide, and bitwise logic instructions (`MADD`, `MSUB`, `UMULH`, `SMULH`,
`SMADDL`, `UMADDL`, `SMSUBL`, `UMSUBL`, `UDIV`, `SDIV`, `AND*`, `ORR*`, `ORN`, `EOR*`, `EON`,
`BIC*`). -/
def liftMulDivLogicOp (st : ArmState) (w : RegWidth) (op : Operation w) :
    Except String ArmState := do
  match w, op with
  | _, .MADD dst s1 s2 s3 =>
    let (st, a) := readRegOrZr st s1
    let (st, bArg) := readRegOrZr st s2
    let (st, c) := readRegOrZr st s3
    let (b, prod) := st.b.mkMul a bArg (zrHint? dst)
    let (b, sum) := b.mkAdd prod c (zrHint? dst)
    .ok (writeRegOrZr { st with b := b } dst sum)
  | _, .MSUB dst s1 s2 s3 =>
    let (st, a) := readRegOrZr st s1
    let (st, bArg) := readRegOrZr st s2
    let (st, c) := readRegOrZr st s3
    let (b, prod) := st.b.mkMul a bArg
    let (b, diff) := b.mkSub c prod (zrHint? dst)
    .ok (writeRegOrZr { st with b := b } dst diff)
  | .W64, .UMULH dst s1 s2 =>
    let (st, a) := readRegOrZr st s1
    let (st, bArg) := readRegOrZr st s2
    let (b, _, hi) := st.b.emit2 (.umulw 64) (a, bArg, ()) none (zrHint? dst)
    .ok (writeRegOrZr { st with b := b } dst hi)
  | .W64, .SMULH dst s1 s2 =>
    let (st, a) := readRegOrZr st s1
    let (st, bArg) := readRegOrZr st s2
    let (b, _, hi) := st.b.emit2 (.smulw 64) (a, bArg, ()) none (zrHint? dst)
    .ok (writeRegOrZr { st with b := b } dst hi)
  | .W64, .SMADDL dst s1 s2 s3 =>
    let (st, a32) := readRegOrZr st s1
    let (st, b32) := readRegOrZr st s2
    let (st, c64) := readRegOrZr st s3
    let (b, a64) := st.b.mkSext 32 64 a32
    let (b, b64) := b.mkSext 32 64 b32
    let (b, prod) := b.mkMul a64 b64
    let (b, sum) := b.mkAdd prod c64 (zrHint? dst)
    .ok (writeRegOrZr { st with b := b } dst sum)
  | .W64, .UMADDL dst s1 s2 s3 =>
    let (st, a32) := readRegOrZr st s1
    let (st, b32) := readRegOrZr st s2
    let (st, c64) := readRegOrZr st s3
    let (b, a64) := st.b.mkZext 32 64 a32
    let (b, b64) := b.mkZext 32 64 b32
    let (b, prod) := b.mkMul a64 b64
    let (b, sum) := b.mkAdd prod c64 (zrHint? dst)
    .ok (writeRegOrZr { st with b := b } dst sum)
  | .W64, .SMSUBL dst s1 s2 s3 =>
    let (st, a32) := readRegOrZr st s1
    let (st, b32) := readRegOrZr st s2
    let (st, c64) := readRegOrZr st s3
    let (b, a64) := st.b.mkSext 32 64 a32
    let (b, b64) := b.mkSext 32 64 b32
    let (b, prod) := b.mkMul a64 b64
    let (b, diff) := b.mkSub c64 prod (zrHint? dst)
    .ok (writeRegOrZr { st with b := b } dst diff)
  | .W64, .UMSUBL dst s1 s2 s3 =>
    let (st, a32) := readRegOrZr st s1
    let (st, b32) := readRegOrZr st s2
    let (st, c64) := readRegOrZr st s3
    let (b, a64) := st.b.mkZext 32 64 a32
    let (b, b64) := b.mkZext 32 64 b32
    let (b, prod) := b.mkMul a64 b64
    let (b, diff) := b.mkSub c64 prod (zrHint? dst)
    .ok (writeRegOrZr { st with b := b } dst diff)
  | w, .UDIV dst s1 s2 =>
    let (st, a) := readRegOrZr st s1
    let (st, bArg) := readRegOrZr st s2
    let (b, q) := st.b.emit1 (.udiv0 w.bits) (a, bArg, ()) (zrHint? dst)
    .ok (writeRegOrZr { st with b := b } dst q)
  | w, .SDIV dst s1 s2 =>
    let (st, a) := readRegOrZr st s1
    let (st, bArg) := readRegOrZr st s2
    let (b, q) := st.b.emit1 (.sdiv0 w.bits) (a, bArg, ()) (zrHint? dst)
    .ok (writeRegOrZr { st with b := b } dst q)
  | w, .AND_i dst s1 ce =>
    let imm ← match evalConstExpr? ce with
      | some v => .ok (BitVec.ofInt w.bits v.toInt)
      | none => .error "symbolic AND_i immediate"
    let (st, a) := readRegOrZr st s1
    let (b, res) := st.b.mkAnd a (Arg.imm imm) (spHint? dst)
    writeRegOrSpNonSp { st with b := b } dst res
  | _, .AND_s dst s1 sr =>
    let (st, a) := readRegOrZr st s1
    let (st, bArg) := evalShiftReg st sr
    let (b, res) := st.b.mkAnd a bArg (zrHint? dst)
    .ok (writeRegOrZr { st with b := b } dst res)
  | w, .ANDS_i dst s1 ce =>
    let imm ← match evalConstExpr? ce with
      | some v => .ok (BitVec.ofInt w.bits v.toInt)
      | none => .error "symbolic ANDS_i immediate"
    let (st, a) := readRegOrZr st s1
    let bArg : SsaVal w.bits := Arg.imm imm
    let (b, res) := st.b.mkAnd a bArg (zrHint? dst)
    .ok (writeRegOrZr { st with b := b, flags := setLogicFlags res (.test a bArg) } dst res)
  | _, .ANDS_s dst s1 sr =>
    let (st, a) := readRegOrZr st s1
    let (st, bArg) := evalShiftReg st sr
    let (b, res) := if a == bArg then (st.b, a) else st.b.mkAnd a bArg (zrHint? dst)
    .ok (writeRegOrZr { st with b := b, flags := setLogicFlags res (.test a bArg) } dst res)
  | w, .ORR_i dst s1 ce =>
    let imm ← match evalConstExpr? ce with
      | some v => .ok (BitVec.ofInt w.bits v.toInt)
      | none => .error "symbolic ORR_i immediate"
    let (st, a) := readRegOrZr st s1
    let (b, res) := st.b.mkOr a (Arg.imm imm) (spHint? dst)
    writeRegOrSpNonSp { st with b := b } dst res
  | _, .ORR_s dst s1 sr =>
    let (st, a) := readRegOrZr st s1
    let (st, bArg) := evalShiftReg st sr
    let (b, res) := st.b.mkOr a bArg (zrHint? dst)
    .ok (writeRegOrZr { st with b := b } dst res)
  | _, .ORN_s dst s1 sr =>
    let (st, a) := readRegOrZr st s1
    let (st, bArg) := evalShiftReg st sr
    let (b, nb) := st.b.mkNot bArg
    let (b, res) := b.mkOr a nb (zrHint? dst)
    .ok (writeRegOrZr { st with b := b } dst res)
  | w, .EOR_i dst s1 ce =>
    let imm ← match evalConstExpr? ce with
      | some v => .ok (BitVec.ofInt w.bits v.toInt)
      | none => .error "symbolic EOR_i immediate"
    let (st, a) := readRegOrZr st s1
    let (b, res) := st.b.mkXor a (Arg.imm imm) (spHint? dst)
    writeRegOrSpNonSp { st with b := b } dst res
  | _, .EOR_s dst s1 sr =>
    let (st, a) := readRegOrZr st s1
    let (st, bArg) := evalShiftReg st sr
    let (b, res) := st.b.mkXor a bArg (zrHint? dst)
    .ok (writeRegOrZr { st with b := b } dst res)
  | _, .EON_s dst s1 sr =>
    let (st, a) := readRegOrZr st s1
    let (st, bArg) := evalShiftReg st sr
    let (b, nb) := st.b.mkNot bArg
    let (b, res) := b.mkXor a nb (zrHint? dst)
    .ok (writeRegOrZr { st with b := b } dst res)
  | _, .BIC_s dst s1 sr =>
    let (st, a) := readRegOrZr st s1
    let (st, bArg) := evalShiftReg st sr
    let (b, nb) := st.b.mkNot bArg
    let (b, res) := b.mkAnd a nb (zrHint? dst)
    .ok (writeRegOrZr { st with b := b } dst res)
  | _, .BICS_s dst s1 sr =>
    let (st, a) := readRegOrZr st s1
    let (st, bArg) := evalShiftReg st sr
    let (b, nb) := st.b.mkNot bArg
    let (b, res) := b.mkAnd a nb (zrHint? dst)
    .ok (writeRegOrZr { st with b := b, flags := setLogicFlags res (.val res) } dst res)
  | _, _ => .error "internal: non-mul/logic op dispatched to liftMulDivLogicOp"

/-- Helper: bitmask of `len` ones in `BitVec n`. -/
def mkLowMask (n len : Nat) : BitVec n :=
  if len >= n then BitVec.allOnes n else (BitVec.ofNat n 1 <<< len) - BitVec.ofNat n 1

/-- Lift bitfield, bit-manipulation, wide-move, variable-shift, `CSEL*`, and `CCMP*` ops. -/
def liftBitMoveSelOp (st : ArmState) (w : RegWidth) (op : Operation w) :
    Except String ArmState := do
  let hint? := match w, op with
    | _, .BFM d _ _ _ | _, .SBFM d _ _ _ | _, .UBFM d _ _ _ | _, .CLZ d _ | _, .CLS d _
    | _, .RBIT d _ | _, .REV d _ | _, .REV16 d _ | _, .EXTR d _ _ _ | _, .MOVZ d _ _
    | _, .MOVK d _ _ | _, .MOVN d _ _ | _, .LSLV d _ _ | _, .LSRV d _ _ | _, .ASRV d _ _
    | _, .RORV d _ _ | _, .CSEL d _ _ _ | _, .CSINC d _ _ _ | _, .CSINV d _ _ _
    | _, .CSNEG d _ _ _ => zrHint? d
    | .W64, .REV32 d _ => zrHint? d
    | _, _ => none
  match w, op with
  | w, .UBFM dst src immr imms =>
    let (st, v) := readRegOrZr st src
    let r := immr % w.bits
    let s := imms % w.bits
    if r == 0 && s == 7 then
      let (b, t) := st.b.mkTrunc w.bits 8 v
      let (b, res) := b.mkZext 8 w.bits t hint?
      .ok (writeRegOrZr { st with b := b } dst res)
    else if r == 0 && s == 15 then
      let (b, t) := st.b.mkTrunc w.bits 16 v
      let (b, res) := b.mkZext 16 w.bits t hint?
      .ok (writeRegOrZr { st with b := b } dst res)
    else if s + 1 == w.bits then
      let (b, res) := st.b.mkLshr v (.imm (BitVec.ofNat w.bits r)) hint?
      .ok (writeRegOrZr { st with b := b } dst res)
    else if s >= r then
      let len := s - r + 1
      let (b, sh) := st.b.mkLshr v (.imm (BitVec.ofNat w.bits r))
      let (b, res) := b.mkAnd sh (.imm (mkLowMask w.bits len)) hint?
      .ok (writeRegOrZr { st with b := b } dst res)
    else
      let len := s + 1
      let pos := w.bits - r
      let (b, masked) := st.b.mkAnd v (.imm (mkLowMask w.bits len))
      let (b, res) := b.mkShl masked (.imm (BitVec.ofNat w.bits pos)) hint?
      .ok (writeRegOrZr { st with b := b } dst res)
  | w, .SBFM dst src immr imms =>
    let (st, v) := readRegOrZr st src
    let r := immr % w.bits
    let s := imms % w.bits
    if r == 0 && s == 7 then
      let (b, t) := st.b.mkTrunc w.bits 8 v
      let (b, res) := b.mkSext 8 w.bits t hint?
      .ok (writeRegOrZr { st with b := b } dst res)
    else if r == 0 && s == 15 then
      let (b, t) := st.b.mkTrunc w.bits 16 v
      let (b, res) := b.mkSext 16 w.bits t hint?
      .ok (writeRegOrZr { st with b := b } dst res)
    else if w == .W64 && r == 0 && s == 31 then
      let (b, t) := st.b.mkTrunc w.bits 32 v
      let (b, res) := b.mkSext 32 w.bits t hint?
      .ok (writeRegOrZr { st with b := b } dst res)
    else if s + 1 == w.bits then
      let (b, res) := st.b.mkAshr v (.imm (BitVec.ofNat w.bits r)) hint?
      .ok (writeRegOrZr { st with b := b } dst res)
    else if s >= r then
      let shL := w.bits - 1 - s
      let shR := w.bits - 1 - s + r
      let (b, l) := st.b.mkShl v (.imm (BitVec.ofNat w.bits shL))
      let (b, res) := b.mkAshr l (.imm (BitVec.ofNat w.bits shR)) hint?
      .ok (writeRegOrZr { st with b := b } dst res)
    else
      let pos := w.bits - r
      let shL := w.bits - 1 - s
      let shR := r - 1 - s
      let (b, l) := st.b.mkShl v (.imm (BitVec.ofNat w.bits shL))
      let (b, a) := b.mkAshr l (.imm (BitVec.ofNat w.bits shR))
      let (b, res) := b.mkAnd a (.imm (~~~(mkLowMask w.bits pos))) hint?
      .ok (writeRegOrZr { st with b := b } dst res)
  | w, .BFM dst src immr imms =>
    let (st, vd) := readRegOrZr st dst
    let (st, vs) := readRegOrZr st src
    let r := immr % w.bits
    let s := imms % w.bits
    if s >= r then
      let len := s - r + 1
      let mask := mkLowMask w.bits len
      let (b, sh) := st.b.mkLshr vs (.imm (BitVec.ofNat w.bits r))
      let (b, fld) := b.mkAnd sh (.imm mask)
      let (b, kept) := b.mkAnd vd (.imm (~~~mask))
      let (b, res) := b.mkOr kept fld hint?
      .ok (writeRegOrZr { st with b := b } dst res)
    else
      let len := s + 1
      let pos := w.bits - r
      let lowMask := mkLowMask w.bits len
      let hiMask := lowMask <<< pos
      let (b, m0) := st.b.mkAnd vs (.imm lowMask)
      let (b, fld) := b.mkShl m0 (.imm (BitVec.ofNat w.bits pos))
      let (b, kept) := b.mkAnd vd (.imm (~~~hiMask))
      let (b, res) := b.mkOr kept fld hint?
      .ok (writeRegOrZr { st with b := b } dst res)
  | w, .CLZ dst src =>
    let (st, v) := readRegOrZr st src
    let (b, res) := st.b.emit1 (.clz w.bits) (v, ()) hint?
    .ok (writeRegOrZr { st with b := b } dst res)
  | w, .CLS dst src =>
    let (st, v) := readRegOrZr st src
    let (b, res) := st.b.emit1 (.cls w.bits) (v, ()) hint?
    .ok (writeRegOrZr { st with b := b } dst res)
  | w, .RBIT dst src =>
    let (st, v) := readRegOrZr st src
    let (b, res) := st.b.emit1 (.rbit w.bits) (v, ()) hint?
    .ok (writeRegOrZr { st with b := b } dst res)
  | w, .REV dst src =>
    let (st, v) := readRegOrZr st src
    let (b, res) := st.b.emit1 (.bswap (.bits w.bits)) (v, ()) hint?
    .ok (writeRegOrZr { st with b := b } dst res)
  | w, .REV16 dst src =>
    let (st, v) := readRegOrZr st src
    let mLo : BitVec w.bits := BitVec.ofNat w.bits 0x00FF00FF00FF00FF
    let mHi : BitVec w.bits := BitVec.ofNat w.bits 0xFF00FF00FF00FF00
    let (b, lo) := st.b.mkAnd v (Arg.imm mLo)
    let (b, hi) := b.mkAnd v (Arg.imm mHi)
    let (b, sLo) := b.mkShl lo (Arg.imm (BitVec.ofNat w.bits 8))
    let (b, sHi) := b.mkLshr hi (Arg.imm (BitVec.ofNat w.bits 8))
    let (b, res) := b.mkOr sLo sHi hint?
    .ok (writeRegOrZr { st with b := b } dst res)
  | .W64, .REV32 dst src =>
    let (st, v) := readRegOrZr st src
    let (b, a1) := st.b.mkAnd v (Arg.imm 0x00FF00FF00FF00FF#64)
    let (b, a2) := b.mkAnd v (Arg.imm 0xFF00FF00FF00FF00#64)
    let (b, s1) := b.mkShl a1 (Arg.imm 8#64)
    let (b, s2) := b.mkLshr a2 (Arg.imm 8#64)
    let (b, stp1) := b.mkOr s1 s2
    let (b, b1) := b.mkAnd stp1 (Arg.imm 0x0000FFFF0000FFFF#64)
    let (b, b2) := b.mkAnd stp1 (Arg.imm 0xFFFF0000FFFF0000#64)
    let (b, t1) := b.mkShl b1 (Arg.imm 16#64)
    let (b, t2) := b.mkLshr b2 (Arg.imm 16#64)
    let (b, res) := b.mkOr t1 t2 hint?
    .ok (writeRegOrZr { st with b := b } dst res)
  | w, .EXTR dst s1 s2 lsb =>
    let (st, hi) := readRegOrZr st s1
    let (st, lo) := readRegOrZr st s2
    let k := lsb % w.bits
    if k == 0 then
      .ok (writeRegOrZr st dst lo)
    else if s1 == s2 then
      let (b, res) := st.b.mkRotr lo (Arg.imm (BitVec.ofNat w.bits k)) hint?
      .ok (writeRegOrZr { st with b := b } dst res)
    else
      let (b, res) :=
        st.b.emit1 (.fshr w.bits) (hi, lo, Arg.imm (BitVec.ofNat w.bits k), ()) hint?
      .ok (writeRegOrZr { st with b := b } dst res)
  | w, .MOVZ dst ce sh =>
    let imm ← match evalConstExpr? ce with
      | some v => .ok v
      | none => .error "symbolic MOVZ immediate"
    let val16 : BitVec w.bits := (BitVec.ofInt w.bits imm.toInt) &&& (BitVec.ofNat w.bits 0xFFFF)
    .ok (writeRegOrZr st dst (Arg.imm (val16 <<< sh.toNat)))
  | w, .MOVN dst ce sh =>
    let imm ← match evalConstExpr? ce with
      | some v => .ok v
      | none => .error "symbolic MOVN immediate"
    let val16 : BitVec w.bits := (BitVec.ofInt w.bits imm.toInt) &&& (BitVec.ofNat w.bits 0xFFFF)
    .ok (writeRegOrZr st dst (Arg.imm (~~~(val16 <<< sh.toNat))))
  | w, .MOVK dst ce sh =>
    let imm ← match evalConstExpr? ce with
      | some v => .ok v
      | none => .error "symbolic MOVK immediate"
    let (st, oldV) := readRegOrZr st dst
    let mask : BitVec w.bits := ~~~((BitVec.ofNat w.bits 0xFFFF) <<< sh.toNat)
    let val16 : BitVec w.bits := (BitVec.ofInt w.bits imm.toInt) &&& (BitVec.ofNat w.bits 0xFFFF)
    let (b, kept) := st.b.mkAnd oldV (Arg.imm mask)
    let (b, res) := b.mkOr kept (Arg.imm (val16 <<< sh.toNat)) hint?
    .ok (writeRegOrZr { st with b := b } dst res)
  | _, .LSLV dst s1 s2 =>
    let (st, a) := readRegOrZr st s1
    let (st, cnt) := readRegOrZr st s2
    let (b, res) := st.b.mkShl a cnt hint?
    .ok (writeRegOrZr { st with b := b } dst res)
  | _, .LSRV dst s1 s2 =>
    let (st, a) := readRegOrZr st s1
    let (st, cnt) := readRegOrZr st s2
    let (b, res) := st.b.mkLshr a cnt hint?
    .ok (writeRegOrZr { st with b := b } dst res)
  | _, .ASRV dst s1 s2 =>
    let (st, a) := readRegOrZr st s1
    let (st, cnt) := readRegOrZr st s2
    let (b, res) := st.b.mkAshr a cnt hint?
    .ok (writeRegOrZr { st with b := b } dst res)
  | _, .RORV dst s1 s2 =>
    let (st, a) := readRegOrZr st s1
    let (st, cnt) := readRegOrZr st s2
    let (b, res) := st.b.mkRotr a cnt hint?
    .ok (writeRegOrZr { st with b := b } dst res)
  | _, .CSEL dst s1 s2 cc =>
    let (st, v1) := readRegOrZr st s1
    let (st, v2) := readRegOrZr st s2
    let (b, cond) := evalCondCode st.b st.flags cc
    let (b, res) := b.mkSelect cond v1 v2 hint?
    .ok (writeRegOrZr { st with b := b } dst res)
  | w, .CSINC dst s1 s2 cc =>
    if s1 == .low .XZR w && s2 == .low .XZR w then
      let (b, invCond) := evalCondCode st.b st.flags cc.invert
      let (b, res) := b.mkOfBool w.bits invCond hint?
      .ok (writeRegOrZr { st with b := b } dst res)
    else
      let (st, v1) := readRegOrZr st s1
      let (st, v2) := readRegOrZr st s2
      let (b, cond) := evalCondCode st.b st.flags cc
      let (b, inc2) := b.mkAdd v2 (Arg.imm 1#w.bits)
      let (b, res) := b.mkSelect cond v1 inc2 hint?
      .ok (writeRegOrZr { st with b := b } dst res)
  | _, .CSINV dst s1 s2 cc =>
    let (st, v1) := readRegOrZr st s1
    let (st, v2) := readRegOrZr st s2
    let (b, cond) := evalCondCode st.b st.flags cc
    let (b, inv2) := b.mkNot v2
    let (b, res) := b.mkSelect cond v1 inv2 hint?
    .ok (writeRegOrZr { st with b := b } dst res)
  | _, .CSNEG dst s1 s2 cc =>
    let (st, v1) := readRegOrZr st s1
    let (st, v2) := readRegOrZr st s2
    let (b, cond) := evalCondCode st.b st.flags cc
    let (b, neg2) := b.mkNeg v2
    let (b, res) := b.mkSelect cond v1 neg2 hint?
    .ok (writeRegOrZr { st with b := b } dst res)
  | w, .CCMP_reg s1 s2 nzcv cc =>
    let (st, a) := readRegOrZr st s1
    let (st, bArg) := readRegOrZr st s2
    let (b, gate) := evalCondCode st.b st.flags cc
    let (b, diff) := b.mkSub a bArg
    let selectFlag (cmpB : SsaBool) (fb : Bool) (b0 : BlockBuilder) : BlockBuilder × ArmFlagVal :=
      match fb with
      | true =>
        let (b1, ng) := b0.mkBoolNot gate
        let (b2, r) := b1.mkBoolOr ng cmpB
        (b2, match r with | .var l => .var l | .imm v => .const v)
      | false =>
        let (b1, r) := b0.mkBoolAnd gate cmpB
        (b1, match r with | .var l => .var l | .imm v => .const v)
    let (b, nCmp) := b.mkCmp .slt diff (Arg.imm 0#w.bits)
    let (b, zCmp) := b.mkCmp .eq a bArg
    let (b, cCmp) := b.mkCmp .uge a bArg
    let (b, vCmp) := evalFlagVal b (.subV a bArg diff)
    let (b, fn) := selectFlag nCmp ((nzcv &&& 8) != 0) b
    let (b, fz) := selectFlag zCmp ((nzcv &&& 4) != 0) b
    let (b, fc) := selectFlag cCmp ((nzcv &&& 2) != 0) b
    let (b, fv) := selectFlag vCmp ((nzcv &&& 1) != 0) b
    .ok { st with b := b, flags := { n := fn, z := fz, c := fc, v := fv, cmpInfo := .none } }
  | w, .CCMP_imm s1 imm nzcv cc =>
    let (st, a) := readRegOrZr st s1
    let bArg : SsaVal w.bits := Arg.imm (BitVec.ofNat w.bits imm)
    let (b, gate) := evalCondCode st.b st.flags cc
    let (b, diff) := b.mkSub a bArg
    let selectFlag (cmpB : SsaBool) (fb : Bool) (b0 : BlockBuilder) : BlockBuilder × ArmFlagVal :=
      match fb with
      | true =>
        let (b1, ng) := b0.mkBoolNot gate
        let (b2, r) := b1.mkBoolOr ng cmpB
        (b2, match r with | .var l => .var l | .imm v => .const v)
      | false =>
        let (b1, r) := b0.mkBoolAnd gate cmpB
        (b1, match r with | .var l => .var l | .imm v => .const v)
    let (b, nCmp) := b.mkCmp .slt diff (Arg.imm 0#w.bits)
    let (b, zCmp) := b.mkCmp .eq a bArg
    let (b, cCmp) := b.mkCmp .uge a bArg
    let (b, vCmp) := evalFlagVal b (.subV a bArg diff)
    let (b, fn) := selectFlag nCmp ((nzcv &&& 8) != 0) b
    let (b, fz) := selectFlag zCmp ((nzcv &&& 4) != 0) b
    let (b, fc) := selectFlag cCmp ((nzcv &&& 2) != 0) b
    let (b, fv) := selectFlag vCmp ((nzcv &&& 1) != 0) b
    .ok { st with b := b, flags := { n := fn, z := fz, c := fc, v := fv, cmpInfo := .none } }
  | w, .CCMN_reg s1 s2 nzcv cc =>
    let (st, a) := readRegOrZr st s1
    let (st, bArg) := readRegOrZr st s2
    let (b, gate) := evalCondCode st.b st.flags cc
    let (b, sum) := b.mkAdd a bArg
    let selectFlag (cmpB : SsaBool) (fb : Bool) (b0 : BlockBuilder) : BlockBuilder × ArmFlagVal :=
      match fb with
      | true =>
        let (b1, ng) := b0.mkBoolNot gate
        let (b2, r) := b1.mkBoolOr ng cmpB
        (b2, match r with | .var l => .var l | .imm v => .const v)
      | false =>
        let (b1, r) := b0.mkBoolAnd gate cmpB
        (b1, match r with | .var l => .var l | .imm v => .const v)
    let (b, nCmp) := b.mkCmp .slt sum (Arg.imm 0#w.bits)
    let (b, zCmp) := b.mkCmp .eq sum (Arg.imm 0#w.bits)
    let (b, cCmp) := b.mkCmp .ult sum a
    let (b, vCmp) := evalFlagVal b (.addV a bArg sum)
    let (b, fn) := selectFlag nCmp ((nzcv &&& 8) != 0) b
    let (b, fz) := selectFlag zCmp ((nzcv &&& 4) != 0) b
    let (b, fc) := selectFlag cCmp ((nzcv &&& 2) != 0) b
    let (b, fv) := selectFlag vCmp ((nzcv &&& 1) != 0) b
    .ok { st with b := b, flags := { n := fn, z := fz, c := fc, v := fv, cmpInfo := .none } }
  | w, .CCMN_imm s1 imm nzcv cc =>
    let (st, a) := readRegOrZr st s1
    let bArg : SsaVal w.bits := Arg.imm (BitVec.ofNat w.bits imm)
    let (b, gate) := evalCondCode st.b st.flags cc
    let (b, sum) := b.mkAdd a bArg
    let selectFlag (cmpB : SsaBool) (fb : Bool) (b0 : BlockBuilder) : BlockBuilder × ArmFlagVal :=
      match fb with
      | true =>
        let (b1, ng) := b0.mkBoolNot gate
        let (b2, r) := b1.mkBoolOr ng cmpB
        (b2, match r with | .var l => .var l | .imm v => .const v)
      | false =>
        let (b1, r) := b0.mkBoolAnd gate cmpB
        (b1, match r with | .var l => .var l | .imm v => .const v)
    let (b, nCmp) := b.mkCmp .slt sum (Arg.imm 0#w.bits)
    let (b, zCmp) := b.mkCmp .eq sum (Arg.imm 0#w.bits)
    let (b, cCmp) := b.mkCmp .ult sum a
    let (b, vCmp) := evalFlagVal b (.addV a bArg sum)
    let (b, fn) := selectFlag nCmp ((nzcv &&& 8) != 0) b
    let (b, fz) := selectFlag zCmp ((nzcv &&& 4) != 0) b
    let (b, fc) := selectFlag cCmp ((nzcv &&& 2) != 0) b
    let (b, fv) := selectFlag vCmp ((nzcv &&& 1) != 0) b
    .ok { st with b := b, flags := { n := fn, z := fz, c := fc, v := fv, cmpInfo := .none } }
  | _, .NOP | .W64, .PRFM _ _ => .ok st
  | .W64, .BL _ => .error "unsupported opcode: bl"
  | .W64, .BLR _ => .error "unsupported opcode: blr"
  | .W64, .BR _ => .error "unsupported opcode: br"
  | .W64, .ADR _ _ | .W64, .ADRP _ _ => .error "unsupported opcode: adr/adrp"
  | _, _ => .error "unsupported opcode: aarch64 control/other"

/-- Classify memory load/store operations for `liftStepInstr`. -/
def isMemOp (w : RegWidth) (op : Operation w) : Bool :=
  match w, op with
  | _, .LDR _ _ | _, .STR _ _ | _, .LDUR _ _ | _, .STUR _ _ | _, .LDP _ _ _ | _, .STP _ _ _
  | _, .LDRSB _ _ | _, .LDURSB _ _ | _, .LDRSH _ _ | _, .LDURSH _ _
  | .W32, .LDRB _ _ | .W32, .LDURB _ _ | .W32, .STRB _ _ | .W32, .STURB _ _
  | .W32, .LDRH _ _ | .W32, .LDURH _ _ | .W32, .STRH _ _ | .W32, .STURH _ _
  | .W64, .LDRSW _ _ | .W64, .LDURSW _ _ | .W64, .LDPSW _ _ _ => true
  | _, _ => false

/-- Classify arithmetic and carry operations for `liftStepInstr`. -/
def isArithCarryOp (w : RegWidth) (op : Operation w) : Bool :=
  match w, op with
  | _, .ADD_e _ _ _ | _, .ADD_s _ _ _ | _, .ADDS_e _ _ _ | _, .ADDS_s _ _ _
  | _, .SUB_e _ _ _ | _, .SUB_s _ _ _ | _, .SUBS_e _ _ _ | _, .SUBS_s _ _ _
  | _, .ADC _ _ _ | _, .ADCS _ _ _ | _, .SBC _ _ _ | _, .SBCS _ _ _ => true
  | _, _ => false

/-- Classify multiply, divide, and bitwise logic operations for `liftStepInstr`. -/
def isMulDivLogicOp (w : RegWidth) (op : Operation w) : Bool :=
  match w, op with
  | _, .MADD _ _ _ _ | _, .MSUB _ _ _ _
  | .W64, .UMULH _ _ _ | .W64, .SMULH _ _ _
  | .W64, .SMADDL _ _ _ _ | .W64, .UMADDL _ _ _ _
  | .W64, .SMSUBL _ _ _ _ | .W64, .UMSUBL _ _ _ _
  | _, .UDIV _ _ _ | _, .SDIV _ _ _
  | _, .AND_i _ _ _ | _, .AND_s _ _ _ | _, .ANDS_i _ _ _ | _, .ANDS_s _ _ _
  | _, .ORR_i _ _ _ | _, .ORR_s _ _ _ | _, .ORN_s _ _ _ | _, .EOR_i _ _ _ | _, .EOR_s _ _ _
  | _, .EON_s _ _ _ | _, .BIC_s _ _ _ | _, .BICS_s _ _ _ => true
  | _, _ => false

/-- Lift one non-terminator `Instr` into `ArmState`. -/
def liftStepInstr (st : ArmState) (carryLive : Bool) (ins : Instr) : Except String ArmState := do
  let ⟨w, op⟩ := ins
  let st' ←
    if isMemOp w op then liftMemOp st w op
    else if isArithCarryOp w op then liftArithCarryOp st carryLive op
    else if isMulDivLogicOp w op then liftMulDivLogicOp st w op
    else liftBitMoveSelOp st w op
  .ok { st' with liftedCount := st'.liftedCount + 1 }

/-- Check if two 64-bit `(MUL, UMULH/SMULH)` instructions form an adjacent widening-mul pair
(in either `[MUL; UMULH]` or LeanQbe's `[UMULH; MUL]` order!) without clobbering their inputs. -/
def fuseAdjacentWideMul? (i0 i1 : Instr) :
    Option (Bool × RegOrZr .W64 × RegOrZr .W64 × RegOrZr .W64 × RegOrZr .W64) :=
  let sameInputs (a1 b1 a2 b2 : RegOrZr .W64) : Bool :=
    (a1 == a2 && b1 == b2) || (a1 == b2 && b1 == a2)
  match i0, i1 with
  | ⟨.W64, .MADD dLo a1 b1 (.low .XZR .W64)⟩, ⟨.W64, .UMULH dHi a2 b2⟩ =>
    if dLo != a2 && dLo != b2 && sameInputs a1 b1 a2 b2 then some (false, dLo, dHi, a1, b1)
    else none
  | ⟨.W64, .UMULH dHi a1 b1⟩, ⟨.W64, .MADD dLo a2 b2 (.low .XZR .W64)⟩ =>
    if dHi != a2 && dHi != b2 && sameInputs a1 b1 a2 b2 then some (false, dLo, dHi, a1, b1)
    else none
  | ⟨.W64, .MADD dLo a1 b1 (.low .XZR .W64)⟩, ⟨.W64, .SMULH dHi a2 b2⟩ =>
    if dLo != a2 && dLo != b2 && sameInputs a1 b1 a2 b2 then some (true, dLo, dHi, a1, b1)
    else none
  | ⟨.W64, .SMULH dHi a1 b1⟩, ⟨.W64, .MADD dLo a2 b2 (.low .XZR .W64)⟩ =>
    if dHi != a2 && dHi != b2 && sameInputs a1 b1 a2 b2 then some (true, dLo, dHi, a1, b1)
    else none
  | _, _ => none

/-- Lift an array of basic-block body instructions (fusing adjacent 64×64 `MUL+UMULH` pairs). -/
def liftBlockInsns (st0 : ArmState) (body : Array Instr) : Except String ArmState := do
  let carryLive := computeCarryLiveAfter body
  let mut st := st0
  let mut i : Nat := 0
  while i < body.size do
    if i + 1 < body.size then
      match fuseAdjacentWideMul? body[i]! body[i + 1]! with
      | some (isSigned, dLo, dHi, s1, s2) =>
        let (st1, va) := readRegOrZr st s1
        let (st2, vb) := readRegOrZr st1 s2
        let code : OpCode [i64, i64] [i64, i64] := if isSigned then .smulw 64 else .umulw 64
        let (b, lo, hi) := st2.b.emit2 code (va, vb, ()) (zrHint? dLo) (zrHint? dHi)
        let st3 := writeRegOrZr (writeRegOrZr { st2 with b := b } dLo lo) dHi hi
        st := { st3 with liftedCount := st3.liftedCount + 2 }
        i := i + 2
      | none =>
        st ← liftStepInstr st carryLive[i]! body[i]!
        i := i + 1
    else
      st ← liftStepInstr st carryLive[i]! body[i]!
      i := i + 1
  return st

/-! ## Basic-Block Splitting, AAPCS64 ABI Inference & CFG Lowering -/

/-- Normalized AArch64 block terminator. -/
inductive ArmTerm where
  | ret
  | b (lbl : String)
  | bCond (cc : CondCode) (lbl : String)
  | cbz (w : RegWidth) (reg : RegOrZr w) (isNz : Bool) (lbl : String)
  | tbz (w : RegWidth) (reg : RegOrZr w) (bit : Nat) (isNz : Bool) (lbl : String)
  | indirectBr
  deriving Inhabited

/-- A basic block extracted from a `Kraken.AArch64.Program`. -/
structure ArmBlock where
  label : String
  body : Array Instr := #[]
  term? : Option ArmTerm := none
  fallthrough? : Option Nat := none
  deriving Inhabited

/-- Recognize whether an AArch64 `Instr` is a control-flow terminator. -/
def asArmTerm? (ins : Instr) : Option ArmTerm :=
  match ins.operation_size, ins.operation with
  | .W64, .RET _ => some .ret
  | .W64, .B (.label lbl) => some (.b lbl)
  | .W64, .B_cond cc (.label lbl) => some (.bCond cc lbl)
  | w, .CBZ r (.label lbl) => some (.cbz w r false lbl)
  | w, .CBNZ r (.label lbl) => some (.cbz w r true lbl)
  | w, .TBZ r bit (.label lbl) => some (.tbz w r bit false lbl)
  | w, .TBNZ r bit (.label lbl) => some (.tbz w r bit true lbl)
  | .W64, .BR _ => some .indirectBr
  | _, _ => none

/-- Split a `Kraken.AArch64.Program` into basic blocks with fallthrough edges. -/
def splitArmBlocks (fnName : String) (prog : Program) : List ArmBlock :=
  Id.run do
    let mut blocks : Array ArmBlock := #[]
    let mut curLbl : String := fnName
    let mut curBody : Array Instr := #[]
    let mut started : Bool := false
    for dir in prog do
      match dir with
      | .label lbl =>
        if !started && curBody.isEmpty then
          curLbl := lbl
          started := true
        else
          blocks := blocks.push { label := curLbl, body := curBody, term? := none }
          curLbl := lbl
          curBody := #[]
          started := true
      | .instr ins =>
        started := true
        match asArmTerm? ins with
        | some t =>
          blocks := blocks.push { label := curLbl, body := curBody, term? := some t }
          curLbl := s!"__fall_{blocks.size}"
          curBody := #[]
        | none =>
          curBody := curBody.push ins
      | _ => pure ()
    if !curBody.isEmpty || blocks.isEmpty then
      blocks := blocks.push { label := curLbl, body := curBody, term? := none }
    let n := blocks.size
    let mut wired : Array ArmBlock := #[]
    for i in [0:n] do
      let blk : ArmBlock := blocks[i]!
      let ft :=
        match blk.term? with
        | some ArmTerm.ret | some (ArmTerm.b _) | some ArmTerm.indirectBr => none
        | _ => if i + 1 < n then some (i + 1) else none
      wired := wired.push { blk with fallthrough? := ft }
    return wired.toList

/-- Compute `(usedBeforeDef, fullDefined)` across a `Kraken.AArch64.Program`. -/
def scanArmUseDef (prog : Program) : Array Bool × Array Bool :=
  Id.run do
    let mut written : Array Bool := Array.replicate 31 false
    let mut liveIn : Array Bool := Array.replicate 31 false
    let markRdX (r : XReg) (w l : Array Bool) : Array Bool :=
      let i := xregIdx r
      if !w[i]! then l.set! i true else l
    let markRdZr {rw : RegWidth} (r : RegOrZr rw) (w l : Array Bool) : Array Bool :=
      match r with | .low (.reg xr) _ => markRdX xr w l | .low .XZR _ => l
    let markRdSp {rw : RegWidth} (r : RegOrSp rw) (w l : Array Bool) : Array Bool :=
      match r with | .low (.reg xr) _ => markRdX xr w l | .low .SP _ => l
    let markWrZr {rw : RegWidth} (r : RegOrZr rw) (w : Array Bool) : Array Bool :=
      match r with | .low (.reg xr) _ => w.set! (xregIdx xr) true | .low .XZR _ => w
    let markWrSp {rw : RegWidth} (r : RegOrSp rw) (w : Array Bool) : Array Bool :=
      match r with | .low (.reg xr) _ => w.set! (xregIdx xr) true | .low .SP _ => w
    let markAddr (a : AddrExpr) (w l : Array Bool) : Array Bool :=
      let l := markRdSp a.base w l
      match a.off with
      | .imm _ => l
      | .reg mr => markRdZr mr.reg.reg w l
    let markAddrWb (a : AddrExpr) (w : Array Bool) : Array Bool :=
      match a.off with
      | .imm ia => if ia.index.isSome then markWrSp a.base w else w
      | .reg _ => w
    let markExt (e : ExtOrImmReg) (w l : Array Bool) : Array Bool :=
      match e with | .imm _ => l | .ext er => markRdZr er.reg.reg w l
    for dir in prog do
      match dir with
      | .instr ⟨rw, op⟩ =>
        match rw, op with
        | _, .LDR d (.addr a) | _, .LDRSB d a | _, .LDRSH d a | .W64, .LDRSW d (.addr a) =>
          liveIn := markAddr a written liveIn
          written := markWrZr d (markAddrWb a written)
        | _, .LDR d (.lit _) | .W64, .LDRSW d (.lit _) | _, .MOVZ d _ _ | _, .MOVN d _ _ =>
          written := markWrZr d written
        | _, .MOVK d _ _ =>
          liveIn := markRdZr d written liveIn; written := markWrZr d written
        | _, .LDUR d u | _, .LDURSB d u | _, .LDURSH d u | .W64, .LDURSW d u =>
          liveIn := markRdSp u.base written liveIn; written := markWrZr d written
        | .W32, .LDRB d a | .W32, .LDRH d a =>
          liveIn := markAddr a written liveIn
          written := markWrZr d (markAddrWb a written)
        | .W32, .LDURB d u | .W32, .LDURH d u =>
          liveIn := markRdSp u.base written liveIn; written := markWrZr d written
        | _, .STR s a =>
          liveIn := markRdZr s written liveIn; liveIn := markAddr a written liveIn
          written := markAddrWb a written
        | .W32, .STRB s a | .W32, .STRH s a =>
          liveIn := markRdZr s written liveIn; liveIn := markAddr a written liveIn
          written := markAddrWb a written
        | _, .STUR s u =>
          liveIn := markRdZr s written liveIn; liveIn := markRdSp u.base written liveIn
        | .W32, .STURB s u | .W32, .STURH s u =>
          liveIn := markRdZr s written liveIn; liveIn := markRdSp u.base written liveIn
        | _, .LDP d1 d2 a | .W64, .LDPSW d1 d2 a =>
          liveIn := markAddr a written liveIn
          written := markWrZr d2 (markWrZr d1 (markAddrWb a written))
        | _, .STP s1 s2 a =>
          liveIn := markRdZr s1 written liveIn
          liveIn := markRdZr s2 written liveIn
          liveIn := markAddr a written liveIn
          written := markAddrWb a written
        | _, .ADD_e d s1 e | _, .SUB_e d s1 e =>
          liveIn := markRdSp s1 written liveIn
          liveIn := markExt e written liveIn
          written := markWrSp d written
        | _, .ADDS_e d s1 e | _, .SUBS_e d s1 e =>
          liveIn := markRdSp s1 written liveIn
          liveIn := markExt e written liveIn
          written := markWrZr d written
        | _, .ADD_s d s1 sr | _, .ADDS_s d s1 sr | _, .SUB_s d s1 sr | _, .SUBS_s d s1 sr
        | _, .AND_s d s1 sr | _, .ANDS_s d s1 sr | _, .ORR_s d s1 sr | _, .ORN_s d s1 sr
        | _, .EOR_s d s1 sr | _, .EON_s d s1 sr | _, .BIC_s d s1 sr | _, .BICS_s d s1 sr =>
          if (match op with | .EOR_s _ a b => a == b.reg && b.amount == 0 | _ => false) then
            written := markWrZr d written
          else
            liveIn := markRdZr s1 written liveIn
            liveIn := markRdZr sr.reg written liveIn
            written := markWrZr d written
        | _, .AND_i d s1 _ | _, .ORR_i d s1 _ | _, .EOR_i d s1 _ =>
          liveIn := markRdZr s1 written liveIn; written := markWrSp d written
        | _, .ANDS_i d s1 _ =>
          liveIn := markRdZr s1 written liveIn; written := markWrZr d written
        | _, .ADC d s1 s2 | _, .ADCS d s1 s2 | _, .SBC d s1 s2 | _, .SBCS d s1 s2
        | _, .UDIV d s1 s2 | _, .SDIV d s1 s2
        | _, .LSLV d s1 s2 | _, .LSRV d s1 s2 | _, .ASRV d s1 s2 | _, .RORV d s1 s2
        | _, .EXTR d s1 s2 _
        | _, .CSEL d s1 s2 _ | _, .CSINC d s1 s2 _ | _, .CSINV d s1 s2 _ | _, .CSNEG d s1 s2 _ =>
          liveIn := markRdZr s1 written liveIn
          liveIn := markRdZr s2 written liveIn
          written := markWrZr d written
        | .W64, .UMULH d s1 s2 | .W64, .SMULH d s1 s2 =>
          liveIn := markRdZr s1 written liveIn
          liveIn := markRdZr s2 written liveIn
          written := markWrZr d written
        | _, .MADD d s1 s2 s3 | _, .MSUB d s1 s2 s3 =>
          liveIn := markRdZr s1 written liveIn
          liveIn := markRdZr s2 written liveIn
          liveIn := markRdZr s3 written liveIn
          written := markWrZr d written
        | .W64, .SMADDL d s1 s2 s3 | .W64, .UMADDL d s1 s2 s3
        | .W64, .SMSUBL d s1 s2 s3 | .W64, .UMSUBL d s1 s2 s3 =>
          liveIn := markRdZr s1 written liveIn
          liveIn := markRdZr s2 written liveIn
          liveIn := markRdZr s3 written liveIn
          written := markWrZr d written
        | _, .UBFM d s _ _ | _, .SBFM d s _ _ | _, .CLZ d s | _, .CLS d s | _, .RBIT d s
        | _, .REV d s | _, .REV16 d s =>
          liveIn := markRdZr s written liveIn; written := markWrZr d written
        | .W64, .REV32 d s =>
          liveIn := markRdZr s written liveIn; written := markWrZr d written
        | _, .BFM d s _ _ =>
          liveIn := markRdZr d written liveIn
          liveIn := markRdZr s written liveIn
          written := markWrZr d written
        | _, .CCMP_reg s1 s2 _ _ | _, .CCMN_reg s1 s2 _ _ =>
          liveIn := markRdZr s1 written liveIn; liveIn := markRdZr s2 written liveIn
        | _, .CCMP_imm s1 _ _ _ | _, .CCMN_imm s1 _ _ _
        | _, .CBZ s1 _ | _, .CBNZ s1 _ | _, .TBZ s1 _ _ | _, .TBNZ s1 _ _ =>
          liveIn := markRdZr s1 written liveIn
        | _, _ => pure ()
      | _ => pure ()
    return (liveIn, written)

/-- Infer read-before-written AAPCS64 argument registers (`x0..x7`) and `x0` return. -/
def inferArmAbi (fnName : String) (prog : Program) : AbiSpec :=
  Id.run do
    let (liveIn, written) := scanArmUseDef prog
    let mut argCount : Nat := 0
    for (r, idx) in aapcsArgRegs.zipIdx do
      if liveIn[xregIdx r]! then argCount := idx + 1
    let usedArgs := aapcsArgRegs.take argCount
    let hasRet := written[xregIdx .X0]! || liveIn[xregIdx .X0]!
    { fnName := fnName
      argRegs := usedArgs.map xregIdx
      argTys := usedArgs.map (fun _ => i64)
      retReg? := if hasRet then some (xregIdx .X0) else none
      retTys := if hasRet then [i64] else [] }

/-- Initialize `ArmState` for block entry with `argRegs` bound at levels `nv0 .. nv0 + k - 1`. -/
def initArmEntryState (argRegs : List Nat) (nv0 : Nat := 0) : ArmState :=
  Id.run do
    let mut regs : Array ArmRegSlot := Array.replicate 31 {}
    let mut lvl := nv0
    let mut regHints : Array (Nat × String) := #[]
    for rIdx in argRegs do
      regs := regs.set! rIdx { val64 := .var lvl, pending32 := none }
      regHints := regHints.push (lvl, xregName (idxToXReg rIdx))
      lvl := lvl + 1
    return { b := { nv := lvl, origRegs := regHints }, regs := regs }

/-- Count active non-label instructions in a `Kraken.AArch64.Program`. -/
def countArmInsns (prog : Program) : Nat :=
  prog.foldl (fun acc d => match d with | .instr _ => acc + 1 | _ => acc) 0

/-- Build return terminator for `rs` (`[]` or `[i64]` in `x0`). -/
def mkArmRetTerm (st : ArmState) (rs : List Ty) : ArmState × LvlTerm rs :=
  match rs with
  | [] => (st, .ret ())
  | [t] =>
    if h : t = i64 then
      let (st, rv) := readXReg64 st .X0
      (st, h ▸ LvlTerm.ret (rv, ()))
    else (st, .hlt)
  | _ => (st, .hlt)

/-- Lift a single straight-line `ArmBlock` into `LiftResult`. -/
def liftStraightLineArm (abi : AbiSpec) (blk : ArmBlock) (inInsns : Nat) :
    Except String LiftResult := do
  let st0 := initArmEntryState abi.argRegs 0
  let st1 ← liftBlockInsns st0 blk.body
  let (stEnd, term) := mkArmRetTerm st1 abi.retTys
  let body := stmtsToTFlat abi.argTys.length 0 stEnd.b.stmts.toList term
  let peakRegs := stEnd.touchedRegs.foldl (fun acc b => if b then acc + 1 else acc) 0
  let hints : LiftHintsRaw :=
    { origRegs := stEnd.b.origRegs.toList
      origFlags := stEnd.b.origFlags.toList
      origOrder := List.range stEnd.liftedCount
      origBlockOrder := [blk.label]
      peakLiveRegs := peakRegs
      stackSlotsPromoted := stEnd.stackPromoted }
  let res := mkStraightLineResult abi.fnName abi.argTys abi.retTys body hints inInsns
    (stEnd.liftedCount + if blk.term?.isSome then 1 else 0) stEnd.warnings
  if !res.wfOk then .error s!"{abi.fnName}: lifted Arm64 TFlat failed wfCheck"
  else if !res.noHltOk then .error s!"{abi.fnName}: lifted Arm64 TFlat contains .hlt"
  else .ok res

/-- Canonical ordered list of AArch64 GPRs eligible as CFG block parameters (`X0..X30`). -/
def cfgCarriedArmRegs : List XReg :=
  (List.range 31).map idxToXReg

/-- Materialize a chosen ordered list of `XReg`s as `List (SsaVal 64)` for a `TFlat.jump` edge. -/
def snapshotArmRegsList (st : ArmState) (regs : List XReg) : ArmState × List (SsaVal 64) :=
  regs.foldr (fun r (st, acc) =>
    let (st, v) := readXReg64 st r
    (st, v :: acc)) (st, [])

/-- Compute exact per-block live-in GPR lists (`Array (List XReg)`) via backward fixed-point
dataflow so loop headers and join points carry ONLY genuinely live physical registers! -/
def computeCfgLiveInArm (blocks : List ArmBlock) (lblMap : List (String × Nat))
    (hasRet : Bool) : Array (List XReg) :=
  Id.run do
    let blkArr := blocks.toArray
    let n := blkArr.size
    let mut uses : Array (Array Bool) := Array.replicate n (Array.replicate 31 false)
    let mut defs : Array (Array Bool) := Array.replicate n (Array.replicate 31 false)
    let mut succs : Array (List Nat) := Array.replicate n []
    for i in [0:n] do
      let blk : ArmBlock := blkArr[i]!
      let (u0, d0) := scanArmUseDef (blk.body.toList.map fun ins => Kraken.Directive.instr ins)
      let markRdIfUndef (r : XReg) (uArr : Array Bool) : Array Bool :=
        if !d0[xregIdx r]! then uArr.set! (xregIdx r) true else uArr
      let markRet (uArr : Array Bool) : Array Bool :=
        if hasRet then markRdIfUndef .X0 uArr else uArr
      let (u, sc) : Array Bool × List Nat :=
        match blk.term? with
        | some ArmTerm.ret => (markRet u0, [])
        | some ArmTerm.indirectBr => (u0, [])
        | some (ArmTerm.b tgt) =>
          match lblMap.lookup tgt with | some tIdx => (u0, [tIdx]) | none => (u0, [])
        | some (ArmTerm.bCond _ tgt) =>
          let tList := match lblMap.lookup tgt with | some tIdx => [tIdx] | none => []
          match blk.fallthrough? with
          | some fIdx => (u0, tList ++ [fIdx])
          | none => (markRet u0, tList)
        | some (ArmTerm.cbz _ reg _ tgt) =>
          let u1 := match reg with | .low (.reg xr) _ => markRdIfUndef xr u0 | .low .XZR _ => u0
          let tList := match lblMap.lookup tgt with | some tIdx => [tIdx] | none => []
          match blk.fallthrough? with
          | some fIdx => (u1, tList ++ [fIdx])
          | none => (markRet u1, tList)
        | some (ArmTerm.tbz _ reg _ _ tgt) =>
          let u1 := match reg with | .low (.reg xr) _ => markRdIfUndef xr u0 | .low .XZR _ => u0
          let tList := match lblMap.lookup tgt with | some tIdx => [tIdx] | none => []
          match blk.fallthrough? with
          | some fIdx => (u1, tList ++ [fIdx])
          | none => (markRet u1, tList)
        | none =>
          match blk.fallthrough? with
          | some fIdx => (u0, [fIdx])
          | none => (markRet u0, [])
      uses := uses.set! i u
      defs := defs.set! i d0
      succs := succs.set! i sc
    let mut liveIn : Array (Array Bool) := uses
    for _ in [0 : n + 1] do
      for k in [0:n] do
        let i := n - 1 - k
        let mut cur := uses[i]!
        let d := defs[i]!
        for sIdx in succs[i]! do
          let sLive := liveIn[sIdx]!
          for r in cfgCarriedArmRegs do
            let ri := xregIdx r
            if sLive[ri]! && !d[ri]! then
              cur := cur.set! ri true
        liveIn := liveIn.set! i cur
    let mut out : Array (List XReg) := #[]
    for i in [0:n] do
      let li := liveIn[i]!
      out := out.push (cfgCarriedArmRegs.filter fun r => li[xregIdx r]!)
    return out

/-- Lift a multi-block AArch64 CFG (`N >= 2` blocks) into `TFlat.group`. -/
def liftCfgArm (abi : AbiSpec) (blocks : List ArmBlock) (inInsns : Nat) :
    Except String LiftResult := do
  let lblMap : List (String × Nat) := blocks.zipIdx.map fun (blk, idx) => (blk.label, idx)
  let nBlocks := blocks.length
  let liveRegsPerBlk := computeCfgLiveInArm blocks lblMap (!abi.retTys.isEmpty)
  let resolveTarget (lbl : String) : Except String Nat :=
    match lblMap.lookup lbl with
    | some idx => .ok idx
    | none => .error s!"unknown AArch64 branch target label '{lbl}'"
  let mkCondJump (st : ArmState) (cond : SsaBool) (lbl : String) (ft? : Option Nat) :
      Except String (ArmState × LvlTerm abi.retTys) := do
    let tIdx ← resolveTarget lbl
    let (st1, takenSnap) := snapshotArmRegsList st liveRegsPerBlk[tIdx]!
    let takenTerm : LvlTerm abi.retTys := LvlTerm.jump tIdx (mkI64Tup takenSnap)
    let (stSnap, fallTerm) ← match ft? with
      | some fIdx =>
        let (st2, fallSnap) := snapshotArmRegsList st1 liveRegsPerBlk[fIdx]!
        .ok (st2, LvlTerm.jump fIdx (mkI64Tup fallSnap))
      | none => .ok (mkArmRetTerm st1 abi.retTys)
    .ok (stSnap, LvlTerm.jnz cond takenTerm fallTerm)
  let liftOneBlock (blk : ArmBlock) (initRegs : List Nat) (nvBase : Nat) :
      Except String (TFlat abi.retTys × Nat × Nat × List (Nat × String) × List (Nat × String)) := do
    let st0 := initArmEntryState initRegs nvBase
    let st ← liftBlockInsns st0 blk.body
    let (stEnd, term) ← match blk.term? with
      | some .ret => .ok (mkArmRetTerm st abi.retTys)
      | some .indirectBr => .error "unsupported opcode: br"
      | some (.b tgt) => do
        let tIdx ← resolveTarget tgt
        let (stSnap, snap) := snapshotArmRegsList st liveRegsPerBlk[tIdx]!
        .ok (stSnap, LvlTerm.jump tIdx (mkI64Tup snap))
      | some (.bCond cc tgt) =>
        let (b, cond) := evalCondCode st.b st.flags cc
        mkCondJump { st with b := b } cond tgt blk.fallthrough?
      | some (.cbz w reg isNz tgt) =>
        let (st1, v) := readRegOrZr st reg
        let op : CmpOp := if isNz then .ne else .eq
        let (b, cond) := st1.b.mkCmp op v (.imm 0#w.bits)
        mkCondJump { st1 with b := b } cond tgt blk.fallthrough?
      | some (.tbz w reg bit isNz tgt) =>
        let (st1, v) := readRegOrZr st reg
        let mask : BitVec w.bits := BitVec.ofNat w.bits 1 <<< (bit % w.bits)
        let (b, masked) := st1.b.mkAnd v (.imm mask)
        let op : CmpOp := if isNz then .ne else .eq
        let (b, cond) := b.mkCmp op masked (.imm 0#w.bits)
        mkCondJump { st1 with b := b } cond tgt blk.fallthrough?
      | none =>
        match blk.fallthrough? with
        | some fIdx =>
          let (stSnap, snap) := snapshotArmRegsList st liveRegsPerBlk[fIdx]!
          .ok (stSnap, LvlTerm.jump fIdx (mkI64Tup snap))
        | none => .ok (mkArmRetTerm st abi.retTys)
    let tf := stmtsToTFlat (nvBase + initRegs.length) nBlocks stEnd.b.stmts.toList term
    .ok (tf, stEnd.liftedCount + if blk.term?.isSome then 1 else 0, stEnd.stackPromoted,
      stEnd.b.origRegs.toList, stEnd.b.origFlags.toList)
  let initEntry := initArmEntryState abi.argRegs 0
  let (initEntry, entrySnap) := snapshotArmRegsList initEntry liveRegsPerBlk[0]!
  let entryTerm : LvlTerm abi.retTys := LvlTerm.jump 0 (mkI64Tup entrySnap)
  let entryBody := stmtsToTFlat abi.argTys.length nBlocks initEntry.b.stmts.toList entryTerm
  let mut blockDefs : List (Nat × TFlat abi.retTys) := []
  let mut totalLifted : Nat := 0
  let mut totalStack : Nat := 0
  let mut maxLive : Nat := abi.argRegs.length
  let mut allRegs : List (Nat × String) := []
  let mut allFlags : List (Nat × String) := []
  for (blk, bIdx) in blocks.zipIdx do
    let blkLive := liveRegsPerBlk[bIdx]!
    if blkLive.length > maxLive then maxLive := blkLive.length
    let (tf, cnt, sp, rh, fh) ← liftOneBlock blk (blkLive.map xregIdx) abi.argTys.length
    blockDefs := blockDefs ++ [(blkLive.length, tf)]
    totalLifted := totalLifted + cnt
    totalStack := totalStack + sp
    allRegs := allRegs ++ rh
    allFlags := allFlags ++ fh
  let hints : LiftHintsRaw :=
    { origRegs := allRegs
      origFlags := allFlags
      origOrder := List.range totalLifted
      origBlockOrder := blocks.map (·.label)
      peakLiveRegs := maxLive
      stackSlotsPromoted := totalStack }
  let res := mkCfgResult abi.fnName abi.argTys abi.retTys blockDefs entryBody hints
    inInsns totalLifted
  if !res.wfOk then .error s!"{abi.fnName}: lifted Arm64 CFG TFlat failed wfCheck"
  else if !res.noHltOk then .error s!"{abi.fnName}: lifted Arm64 CFG TFlat contains .hlt"
  else .ok res

/-- Lift a `Kraken.AArch64.Program` into a verified-`wfCheck` `TFlatFn` + `LiftHintsRaw`. -/
def liftArmProgram (fnName : String) (prog : Program) (abi? : Option AbiSpec := none) :
    Except String LiftResult := do
  let abi := abi?.getD (inferArmAbi fnName prog)
  let blocks := splitArmBlocks fnName prog
  let inInsns := countArmInsns prog
  match blocks with
  | [] => .error s!"{fnName}: empty AArch64 assembly function"
  | [blk] =>
    match blk.term? with
    | none | some .ret => liftStraightLineArm abi blk inInsns
    | some _ => liftCfgArm abi blocks inInsns
  | _ => liftCfgArm abi blocks inInsns

/-- Parse a raw AArch64 assembly string via `Kraken.AArch64.Parser.parse` (after
`Kraken.Parser.stripDirectives`). -/
def parseArmAsm (asmText : String) : IO (Except String Program) := do
  let cleaned := Kraken.Parser.stripDirectives (asmText.replace "\t" " ")
  try
    let prog ← Kraken.AArch64.Parser.parse cleaned
    pure (.ok prog)
  catch e =>
    pure (.error (toString e))

/-- Compile a `TFlatFn` through LeanQbe's `armIsa` backend under `OptConfig`, returning
`(directives, asmText, elf64ObjBytes?)`. -/
def compileArmFlat (cfg : OptConfig) (ff : TFlatFn) :
    Except String (List Directive × String × Except String ByteArray) := do
  let fn := ff.toFn
  let dirs ← Driver.compileFnFlatWith cfg LeanQbe.T.Arm64.armIsa LeanQbe.T.Arm64.armLegalTarget fn
  let asmText :=
    ".p2align 2\n" ++ Driver.emitAsm LeanQbe.T.Arm64.toAsmAligned [fn] dirs ++ "\n"
  let elfRes := LeanQbe.T.Arm64.AsmV2.assembleDirectivesToElf64 [fn.name] dirs true true
  .ok (dirs, asmText, elfRes)

/-- Compile an arbitrary `Fn` directly to AArch64 `Kraken.AArch64.Program` (for Oracle 1). -/
def compileArmFn (cfg : OptConfig) (fn : Fn) : Except String (List Directive × String) := do
  let dirs ← Driver.compileFnFlatWith cfg LeanQbe.T.Arm64.armIsa LeanQbe.T.Arm64.armLegalTarget fn
  let asmText :=
    ".p2align 2\n" ++ Driver.emitAsm LeanQbe.T.Arm64.toAsmAligned [fn] dirs ++ "\n"
  .ok (dirs, asmText)

end

end LeanQbeTest.T.AsmLiftArm64
