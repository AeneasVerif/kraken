module

public import Kraken.X64.Syntax
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.MainFlat
public import LeanQbeTest.T.AsmLiftCommon
import Kraken.X64.Parser
import Kraken.X64.PrintATT
import LeanQbe.T.Amd64.PrintATTAlign
import LeanQbe.T.Amd64.AsmV2.ElfLower
import LeanQbe.T.Driver

/-!
# Tier-0 (+ Simple CFG) x86-64 Assembly -> `TFlat` SSA Lifter (`AsmLiftX64`)

Lifts `Kraken.X64` assembly `Program`s (plus optional crypto extension items `clc`/`bzhi`
for `fiat-amd64` kernels while keeping raw Kraken parse census honest) into well-typed
`LeanQbe.T.TFlatFn` IR + untrusted `[H1]` `LiftHintsRaw` metadata:

* Independent lazy symbolic flag tracking (`CF`, `OF`, `ZF`, `SF`, `CmpKind`) with
  backward `CF`/`OF` liveness so `add`/`sub`/`adc`/`sbb`/`adcx`/`adox` lift cleanly to
  `.addc`/`.subb` only when carry/borrow is live, and `inc`/`dec`/`clc` preserve `CF`/`OF`.
* Lazy sub-register tracking (`W8`/`W16`/`W32`/`W64` + `ah`..`dh`) avoiding dead bit-splicing.
* Non-escaping constant `[rsp + k]` (and `[rbp + k]` frame-pointer) stack-to-SSA `mem2reg`
  promotion with automatic callee-saved register save/restore elision.
* Single-block straight-line and multi-block `TFlat.group` CFG lowering (`cmp`/`test`/`jcc`/`jmp`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.AsmLiftX64

open LeanQbe.T LeanQbeTest.T.AsmLift

public section

/-- An x86-64 lifter input item: either a parsed `Kraken.X64.Directive` or an explicit
non-Kraken crypto opcode (`clc` / `bzhi`) tracked separately from raw Kraken parse census. -/
inductive X64Item where
  | kraken (d : Directive)
  | extClc
  | extBzhi (dst src cnt : Reg64)
  deriving Repr, BEq, Inhabited

/-- Map `Reg64` to canonical index `0..15`. -/
def reg64Idx : Reg64 → Nat
  | .rax => 0  | .rbx => 1  | .rcx => 2  | .rdx => 3
  | .rsi => 4  | .rdi => 5  | .rsp => 6  | .rbp => 7
  | .r8  => 8  | .r9  => 9  | .r10 => 10 | .r11 => 11
  | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15

/-- Canonical name of a `Reg64` for `[H1]` `LiftHintsRaw`. -/
def reg64Name : Reg64 → String
  | .rax => "rax" | .rbx => "rbx" | .rcx => "rcx" | .rdx => "rdx"
  | .rsi => "rsi" | .rdi => "rdi" | .rsp => "rsp" | .rbp => "rbp"
  | .r8  => "r8"  | .r9  => "r9"  | .r10 => "r10" | .r11 => "r11"
  | .r12 => "r12" | .r13 => "r13" | .r14 => "r14" | .r15 => "r15"

/-- Map canonical index `0..15` back to `Reg64`. -/
def idxToReg64 : Nat → Reg64
  | 0  => .rax | 1  => .rbx | 2  => .rcx | 3  => .rdx
  | 4  => .rsi | 5  => .rdi | 6  => .rsp | 7  => .rbp
  | 8  => .r8  | 9  => .r9  | 10 => .r10 | 11 => .r11
  | 12 => .r12 | 13 => .r13 | 14 => .r14 | _  => .r15

/-- SysV AMD64 integer argument registers in ABI order (`rdi, rsi, rdx, rcx, r8, r9`). -/
def sysvArgRegs : List Reg64 := [.rdi, .rsi, .rdx, .rcx, .r8, .r9]

/-- Whether `r` is a SysV callee-saved GPR. -/
def isSysvCsr : Reg64 → Bool
  | .rbx | .rbp | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

/-- Extract underlying `Reg64` from any `Reg w`. -/
def regBase {w : Width} : Reg w → Reg64
  | .low r _ => r
  | .ah => .rax | .bh => .rbx | .ch => .rcx | .dh => .rdx

/-- Whether a `Reg w` is a high-byte (`ah`/`bh`/`ch`/`dh`) sub-register. -/
def isHighByte {w : Width} : Reg w → Bool
  | .ah | .bh | .ch | .dh => true
  | .low _ _ => false

/-- Convert `Width` to bit width. -/
def widthBits : Width → Nat
  | .W8 => 8 | .W16 => 16 | .W32 => 32 | .W64 => 64

/-- Pending narrow sub-register write not yet merged into the full 64-bit register value. -/
inductive PartialWrite where
  | w8  (v : SsaVal 8)
  | w16 (v : SsaVal 16)
  | w32 (v : SsaVal 32)
  | h8  (v : SsaVal 8)

/-- Lazy symbolic state of one 64-bit x86-64 GPR. -/
structure X64RegSlot where
  val64 : SsaVal 64 := .imm 0#64
  pending : Option PartialWrite := none
  deriving Inhabited

/-- Symbolic boolean flag expression tracked lazily until a consumer reads it. -/
inductive FlagVal where
  | const (b : Bool)
  | var (lvl : Nat)
  | not (f : FlagVal)
  | cmp {w : Nat} (o : CmpOp) (a b : SsaVal w)
  | addOf {w : Nat} (a b res : SsaVal w)
  | subOf {w : Nat} (a b res : SsaVal w)

/-- Negate a symbolic `FlagVal` without double-negation bloat. -/
def FlagVal.neg : FlagVal → FlagVal
  | .const b => .const (!b)
  | .not f => f
  | .cmp o a b => .cmp o.neg a b
  | f => .not f

/-- Last comparison / arithmetic flag producer for direct relational condition fusion. -/
inductive CmpInfo where
  | none
  | sub {w : Nat} (a b : SsaVal w)
  | test {w : Nat} (a b : SsaVal w)
  | val {w : Nat} (v : SsaVal w)

/-- Independent x86-64 condition flag state (`CF`, `OF`, `ZF`, `SF`, `cmpInfo`). -/
structure X64Flags where
  cf : FlagVal := .const false
  of : FlagVal := .const false
  zf : FlagVal := .const false
  sf : FlagVal := .const false
  cmpInfo : CmpInfo := .none

/-- Per-block symbolic machine state during x86-64 -> `TFlat` lifting. -/
structure X64State where
  b : BlockBuilder := {}
  regs : Array X64RegSlot := Array.replicate 16 {}
  rspOff : Int64 := 0
  rbpFrameOff? : Option Int64 := none
  stackSlots : List (Int64 × SsaVal 64) := []
  flags : X64Flags := {}
  liftedCount : Nat := 0
  stackPromoted : Nat := 0
  touchedRegs : Array Bool := Array.replicate 16 false
  warnings : List String := []

/-- Evaluate a constant `ConstExpr` (rejecting unresolved symbolic labels). -/
def evalConstExpr? : ConstExpr → Option Int64
  | .int64 v => some v
  | .add a b => do pure ((← evalConstExpr? a) + (← evalConstExpr? b))
  | .sub a b => do pure ((← evalConstExpr? a) - (← evalConstExpr? b))
  | _ => none

/-- Materialize a `FlagVal` into an SSA `SsaBool` (`Arg K .bool`). -/
def evalFlagVal (b : BlockBuilder) : FlagVal → BlockBuilder × SsaBool
  | .const v => (b, .imm v)
  | .var lvl => (b, .var lvl)
  | .not f =>
    let (b, v) := evalFlagVal b f
    b.mkBoolNot v
  | .cmp o a bArg => b.mkCmp o a bArg
  | .addOf (w := w) x y res =>
    -- Signed overflow of `x + y = res`: `((x ^ res) & (y ^ res)) <s 0`.
    let (b, xr) := b.mkXor x res
    let (b, yr) := b.mkXor y res
    let (b, both) := b.mkAnd xr yr
    b.mkCmp .slt both (.imm 0#w)
  | .subOf (w := w) x y res =>
    -- Signed overflow of `x - y = res`: `((x ^ y) & (x ^ res)) <s 0`.
    let (b, xy) := b.mkXor x y
    let (b, xr) := b.mkXor x res
    let (b, both) := b.mkAnd xy xr
    b.mkCmp .slt both (.imm 0#w)

/-- Materialize a `CondCode` from lazy `X64Flags` with direct `cmp`/`test` fusion. -/
def evalCondCode (b : BlockBuilder) (fl : X64Flags) (cc : CondCode) :
    Except String (BlockBuilder × SsaBool) :=
  match cc with
  | .c  => .ok (evalFlagVal b fl.cf)
  | .nc => .ok (evalFlagVal b fl.cf.neg)
  | .o  => .ok (evalFlagVal b fl.of)
  | .no => .ok (evalFlagVal b fl.of.neg)
  | .z  =>
    match fl.cmpInfo with
    | .sub x y => .ok (b.mkCmp .eq x y)
    | .test (w := w) x y =>
      if x == y then .ok (b.mkCmp .eq x (.imm 0#w))
      else
        let (b, t) := b.mkAnd x y
        .ok (b.mkCmp .eq t (.imm 0#w))
    | .val (w := w) v => .ok (b.mkCmp .eq v (.imm 0#w))
    | .none => .ok (evalFlagVal b fl.zf)
  | .nz =>
    match fl.cmpInfo with
    | .sub x y => .ok (b.mkCmp .ne x y)
    | .test (w := w) x y =>
      if x == y then .ok (b.mkCmp .ne x (.imm 0#w))
      else
        let (b, t) := b.mkAnd x y
        .ok (b.mkCmp .ne t (.imm 0#w))
    | .val (w := w) v => .ok (b.mkCmp .ne v (.imm 0#w))
    | .none => .ok (evalFlagVal b fl.zf.neg)
  | .be =>
    match fl.cmpInfo with
    | .sub x y => .ok (b.mkCmp .ule x y)
    | _ =>
      let (b, c) := evalFlagVal b fl.cf
      let (b, z) := evalFlagVal b fl.zf
      .ok (b.mkBoolOr c z)
  | .a =>
    match fl.cmpInfo with
    | .sub x y => .ok (b.mkCmp .ugt x y)
    | _ =>
      let (b, c) := evalFlagVal b fl.cf
      let (b, z) := evalFlagVal b fl.zf
      let (b, cz) := b.mkBoolOr c z
      .ok (b.mkBoolNot cz)
  | .s =>
    match fl.cmpInfo with
    | .test (w := w) x y =>
      if x == y then .ok (b.mkCmp .slt x (.imm 0#w))
      else
        let (b, t) := b.mkAnd x y
        .ok (b.mkCmp .slt t (.imm 0#w))
    | .val (w := w) v => .ok (b.mkCmp .slt v (.imm 0#w))
    | _ => .ok (evalFlagVal b fl.sf)
  | .ns =>
    match fl.cmpInfo with
    | .test (w := w) x y =>
      if x == y then .ok (b.mkCmp .sge x (.imm 0#w))
      else
        let (b, t) := b.mkAnd x y
        .ok (b.mkCmp .sge t (.imm 0#w))
    | .val (w := w) v => .ok (b.mkCmp .sge v (.imm 0#w))
    | _ => .ok (evalFlagVal b fl.sf.neg)
  | .l =>
    match fl.cmpInfo with
    | .sub x y => .ok (b.mkCmp .slt x y)
    | _ =>
      let (b, s) := evalFlagVal b fl.sf
      let (b, o) := evalFlagVal b fl.of
      .ok (b.mkBoolXor s o)
  | .ge =>
    match fl.cmpInfo with
    | .sub x y => .ok (b.mkCmp .sge x y)
    | _ =>
      let (b, s) := evalFlagVal b fl.sf
      let (b, o) := evalFlagVal b fl.of
      let (b, x) := b.mkBoolXor s o
      .ok (b.mkBoolNot x)
  | .le =>
    match fl.cmpInfo with
    | .sub x y => .ok (b.mkCmp .sle x y)
    | _ =>
      let (b, z) := evalFlagVal b fl.zf
      let (b, s) := evalFlagVal b fl.sf
      let (b, o) := evalFlagVal b fl.of
      let (b, x) := b.mkBoolXor s o
      .ok (b.mkBoolOr z x)
  | .g =>
    match fl.cmpInfo with
    | .sub x y => .ok (b.mkCmp .sgt x y)
    | _ =>
      let (b, z) := evalFlagVal b fl.zf
      let (b, s) := evalFlagVal b fl.sf
      let (b, o) := evalFlagVal b fl.of
      let (b, x) := b.mkBoolXor s o
      let (b, zo) := b.mkBoolOr z x
      .ok (b.mkBoolNot zo)
  | .p | .np => .error "unsupported x86-64 parity condition code (p/np)"

/-- Materialize the full 64-bit SSA value of register `r`, flushing any pending partial write. -/
def readReg64 (st : X64State) (r : Reg64) : X64State × SsaVal 64 :=
  let idx := reg64Idx r
  let slot : X64RegSlot := st.regs[idx]!
  let touched := st.touchedRegs.set! idx true
  match slot.pending with
  | none => ({ st with touchedRegs := touched }, slot.val64)
  | some (PartialWrite.w32 v32) =>
    let (b, v64) := st.b.mkZext 32 64 v32 (some (reg64Name r))
    let regs := st.regs.set! idx { val64 := v64, pending := none }
    ({ st with b := b, regs := regs, touchedRegs := touched }, v64)
  | some (PartialWrite.w16 v16) =>
    let (b, hi) := st.b.mkAnd slot.val64 (.imm 0xffffffffffff0000#64)
    let (b, lo) := b.mkZext 16 64 v16
    let (b, v64) := b.mkOr hi lo (some (reg64Name r))
    let regs := st.regs.set! idx { val64 := v64, pending := none }
    ({ st with b := b, regs := regs, touchedRegs := touched }, v64)
  | some (PartialWrite.w8 v8) =>
    let (b, hi) := st.b.mkAnd slot.val64 (.imm 0xffffffffffffff00#64)
    let (b, lo) := b.mkZext 8 64 v8
    let (b, v64) := b.mkOr hi lo (some (reg64Name r))
    let regs := st.regs.set! idx { val64 := v64, pending := none }
    ({ st with b := b, regs := regs, touchedRegs := touched }, v64)
  | some (PartialWrite.h8 v8) =>
    let (b, hi) := st.b.mkAnd slot.val64 (.imm 0xffffffffffff00ff#64)
    let (b, lo) := b.mkZext 8 64 v8
    let (b, sh) := b.mkShl lo (.imm 8#64)
    let (b, v64) := b.mkOr hi sh (some (reg64Name r))
    let regs := st.regs.set! idx { val64 := v64, pending := none }
    ({ st with b := b, regs := regs, touchedRegs := touched }, v64)

/-- Read a register `Reg w` at its exact bit width `w.bits`. -/
def readReg {w : Width} (st : X64State) (r : Reg w) : X64State × SsaVal w.bits :=
  let base := regBase r
  let idx := reg64Idx base
  let slot : X64RegSlot := st.regs[idx]!
  let touched := st.touchedRegs.set! idx true
  match w, r with
  | .W64, .low r64 .W64 => readReg64 st r64
  | .W32, .low r64 .W32 =>
    match slot.pending with
    | some (PartialWrite.w32 v32) => ({ st with touchedRegs := touched }, v32)
    | _ =>
      let (st, v64) := readReg64 st r64
      let (b, v32) := st.b.mkTrunc 64 32 v64
      ({ st with b := b }, v32)
  | .W16, .low r64 .W16 =>
    match slot.pending with
    | some (PartialWrite.w16 v16) => ({ st with touchedRegs := touched }, v16)
    | _ =>
      let (st, v64) := readReg64 st r64
      let (b, v16) := st.b.mkTrunc 64 16 v64
      ({ st with b := b }, v16)
  | .W8, .low r64 .W8 =>
    match slot.pending with
    | some (PartialWrite.w8 v8) => ({ st with touchedRegs := touched }, v8)
    | _ =>
      let (st, v64) := readReg64 st r64
      let (b, v8) := st.b.mkTrunc 64 8 v64
      ({ st with b := b }, v8)
  | .W8, .ah | .W8, .bh | .W8, .ch | .W8, .dh =>
    match slot.pending with
    | some (PartialWrite.h8 v8) => ({ st with touchedRegs := touched }, v8)
    | _ =>
      let (st, v64) := readReg64 st base
      let (b, sh) := st.b.mkLshr v64 (.imm 8#64)
      let (b, v8) := b.mkTrunc 64 8 sh
      ({ st with b := b }, v8)

/-- Write an SSA value to a `Reg w` (`W32` zero-extends; `W8`/`W16` stay lazy). -/
def writeReg {w : Width} (st : X64State) (r : Reg w) (v : SsaVal w.bits) : X64State :=
  let base := regBase r
  let idx := reg64Idx base
  let slot : X64RegSlot := st.regs[idx]!
  let touched := st.touchedRegs.set! idx true
  match w, r with
  | .W64, .low _ .W64 =>
    { st with regs := st.regs.set! idx { val64 := v, pending := none }, touchedRegs := touched }
  | .W32, .low _ .W32 =>
    match v with
    | .imm c =>
      { st with
        regs := st.regs.set! idx { val64 := .imm (c.setWidth 64), pending := some (.w32 v) }
        touchedRegs := touched }
    | _ =>
      { st with
        regs := st.regs.set! idx { val64 := .imm 0#64, pending := some (.w32 v) }
        touchedRegs := touched }
  | .W16, .low r64 .W16 =>
    let (st, base64) :=
      match slot.pending with
      | none | some (PartialWrite.w16 _) => (st, slot.val64)
      | _ => readReg64 st r64
    { st with
      regs := st.regs.set! idx { val64 := base64, pending := some (.w16 v) }
      touchedRegs := touched }
  | .W8, .low r64 .W8 =>
    let (st, base64) :=
      match slot.pending with
      | none | some (PartialWrite.w8 _) => (st, slot.val64)
      | _ => readReg64 st r64
    { st with
      regs := st.regs.set! idx { val64 := base64, pending := some (.w8 v) }
      touchedRegs := touched }
  | .W8, .ah | .W8, .bh | .W8, .ch | .W8, .dh =>
    let (st, base64) :=
      match slot.pending with
      | none | some (PartialWrite.h8 _) => (st, slot.val64)
      | _ => readReg64 st base
    { st with
      regs := st.regs.set! idx { val64 := base64, pending := some (.h8 v) }
      touchedRegs := touched }

/-- Check if an `AddrExpr` accesses a constant stack slot `[rsp + disp]` or `[rbp + disp]`
(eligible for non-escaping stack-to-SSA `mem2reg`). -/
def stackSlotOff? (st : X64State) (a : AddrExpr) : Option Int64 :=
  match a.base, a.idx, evalConstExpr? a.disp with
  | some (.reg .rsp), none, some disp => some (st.rspOff + disp)
  | some (.reg .rbp), none, some disp =>
    st.rbpFrameOff?.map fun fpOff => fpOff + disp
  | _, _, _ => none

/-- Compute effective 64-bit address SSA value for a non-stack `AddrExpr`. -/
def evalAddr (st : X64State) (a : AddrExpr) : Except String (X64State × SsaVal 64) := do
  let disp ← match evalConstExpr? a.disp with
    | some d => .ok d
    | none => .error s!"unresolved symbolic displacement in AddrExpr: {repr a.disp}"
  let (st, baseVal) ← match a.base with
    | none => .ok (st, .imm 0#64)
    | some (.reg .rsp) => .error "escaping %rsp address expression"
    | some (.reg r) => .ok (readReg64 st r)
    | some .rip => .error "unsupported RIP-relative address in Tier-0 lifter"
  let (st, withIdx) :=
    match a.idx with
    | none => (st, baseVal)
    | some ⟨ir, scale⟩ =>
      let (st, iv) := readReg64 st ir
      let shiftAmt : Nat :=
        match scale with | .W8 => 0 | .W16 => 1 | .W32 => 2 | .W64 => 3
      let (b, scaled) :=
        if shiftAmt == 0 then (st.b, iv)
        else st.b.mkShl iv (.imm (BitVec.ofNat 64 shiftAmt))
      let (b, sum) := b.mkAdd baseVal scaled
      ({ st with b := b }, sum)
  let dispBv : BitVec 64 := BitVec.ofInt 64 disp.toInt
  let (b, finalAddr) := st.b.mkAdd withIdx (.imm dispBv)
  .ok ({ st with b := b }, finalAddr)

/-- Read a `RegOrMem w`, promoting constant stack slots to SSA (`mem2reg`). -/
def readRegOrMem {w : Width} (st : X64State) (rm : RegOrMem w) :
    Except String (X64State × SsaVal w.bits) :=
  match rm with
  | .reg r => .ok (readReg st r)
  | .mem a =>
    match stackSlotOff? st a with
    | some off =>
      let v64 := (st.stackSlots.lookup off).getD (.imm 0#64)
      let (b, v) := st.b.mkTrunc 64 w.bits v64
      .ok ({ st with b := b, stackPromoted := st.stackPromoted + 1 }, v)
    | none => do
      let (st, addr) ← evalAddr st a
      let (b, v) := st.b.emitLoad (.bits w.bits) addr
      .ok ({ st with b := b }, v)

/-- Write a `RegOrMem w`, promoting constant stack slots to SSA (`mem2reg`). -/
def writeRegOrMem {w : Width} (st : X64State) (rm : RegOrMem w) (v : SsaVal w.bits) :
    Except String X64State :=
  match rm with
  | .reg r => .ok (writeReg st r v)
  | .mem a =>
    match stackSlotOff? st a with
    | some off =>
      let (b, v64) := st.b.mkZext w.bits 64 v
      let slots := (off, v64) :: (st.stackSlots.filter fun p => p.1 != off)
      .ok { st with b := b, stackSlots := slots, stackPromoted := st.stackPromoted + 1 }
    | none => do
      let (st, addr) ← evalAddr st a
      .ok { st with b := st.b.emitStore v addr }

/-- Read an `Operand w` (`regOrMem` or immediate `ConstExpr`). -/
def readOperand {w : Width} (st : X64State) (op : Operand w) :
    Except String (X64State × SsaVal w.bits) :=
  match op with
  | .regOrMem rm => readRegOrMem st rm
  | .imm ce =>
    match evalConstExpr? ce with
    | some v => .ok (st, .imm (BitVec.ofInt w.bits v.toInt))
    | none => .error s!"unresolved symbolic immediate: {repr ce}"

/-- Read a `ShiftCountExpr` (`%cl` or `imm8`) as `SsaVal w.bits`. -/
def readShiftCount (st : X64State) (w : Width) (sc : ShiftCountExpr) :
    Except String (X64State × SsaVal w.bits) :=
  match sc with
  | .cl =>
    let (st, c8) := readReg st Reg.cl
    let (b, cw) := st.b.mkZext 8 w.bits c8
    .ok ({ st with b := b }, cw)
  | .imm8 ce =>
    match evalConstExpr? ce with
    | some v => .ok (st, .imm (BitVec.ofNat w.bits (v.toInt.toNat % 64)))
    | none => .error s!"unresolved shift immediate: {repr ce}"

/-- Hint name for a destination `RegOrMem w`. -/
def dstHint? {w : Width} : RegOrMem w → Option String
  | .reg r => some (reg64Name (regBase r))
  | .mem _ => none

/-- Update `zf`/`sf`/`cf`/`of` after a pure logic op (`and`/`or`/`xor`). -/
def setLogicFlags {w : Width} (res : SsaVal w.bits) : X64Flags :=
  { cf := .const false
    of := .const false
    zf := .cmp .eq res (.imm 0#w.bits)
    sf := .cmp .slt res (.imm 0#w.bits)
    cmpInfo := .val res }

/-- Whether an `X64Item` reads `CF` directly or via a `CF`-dependent `CondCode`. -/
def condReadsCf : CondCode → Bool
  | .c | .nc | .be | .a => true
  | _ => false

/-- Whether an `X64Item` reads `OF` directly or via an `OF`-dependent `CondCode`. -/
def condReadsOf : CondCode → Bool
  | .o | .no | .l | .ge | .le | .g => true
  | _ => false

/-- Backward liveness transfer `(readsCf, writesCf)` for a single `X64Item`. -/
def itemCfInfo : X64Item → Bool × Bool
  | .extClc => (false, true)
  | .extBzhi _ _ _ => (false, true)
  | .kraken (.instr (.regular _ _ op)) =>
    match op with
    | .adc _ _ | .adcx _ _ | .sbb _ _ | .rcl _ _ | .rcr _ _ => (true, true)
    | .cmovcc cc _ _ | .setcc cc _ | .jcc cc _ => (condReadsCf cc, false)
    | .add _ _ | .sub _ _ | .cmp _ _ | .neg _ | .mul _ | .imul1 _ | .imul _ _ _
    | .and _ _ | .or _ _ | .xor _ _ | .test _ _ | .shl _ _ | .shr _ _ | .sar _ _
    | .shld _ _ _ | .shrd _ _ _ | .rol _ _ | .ror _ _ | .lzcnt _ _ | .tzcnt _ _
    | .popcnt _ _ | .div _ | .idiv _ => (false, true)
    | _ => (false, false)
  | _ => (false, false)

/-- Compute `cfLiveAfter[i]` (whether `CF` may be read after item `i` in a basic block). -/
def computeCfLiveAfter (items : Array X64Item) (cfLiveOut : Bool := false) : Array Bool :=
  Id.run do
    let n := items.size
    let mut out := Array.replicate n false
    let mut live := cfLiveOut
    for k in [0:n] do
      let idx := n - 1 - k
      out := out.set! idx live
      let (rd, wr) := itemCfInfo items[idx]!
      live := rd || (live && !wr)
    return out

/-- Emit width-safe carry addition: `.addc 32|64` directly, or exact 32-bit widening for `8|16`. -/
def emitAddcW (b : BlockBuilder) (w : Width) (a bArg : SsaVal w.bits) (cin : SsaBool)
    (hint? : Option String) (flagHint? : Option String := some "CF") :
    BlockBuilder × SsaVal w.bits × SsaBool :=
  if w == .W32 || w == .W64 then
    b.emit2 (.addc w.bits) (a, bArg, cin, ()) hint? flagHint?
  else
    let (b, a32) := b.mkZext w.bits 32 a
    let (b, b32) := b.mkZext w.bits 32 bArg
    let (b, c32) := b.mkOfBool 32 cin
    let (b, s0) := b.mkAdd a32 b32
    let (b, full) := b.mkAdd s0 c32
    let (b, sum) := b.mkTrunc 32 w.bits full hint?
    let (b, hi) := b.mkLshr full (.imm (BitVec.ofNat 32 w.bits))
    let (b, cout) := b.mkCmp .ne hi (.imm 0#32) flagHint?
    (b, sum, cout)

/-- Emit width-safe borrow subtraction: `.subb 32|64`, or exact 32-bit widening for `8|16`. -/
def emitSubbW (b : BlockBuilder) (w : Width) (a bArg : SsaVal w.bits) (bin : SsaBool)
    (hint? : Option String) (flagHint? : Option String := some "CF") :
    BlockBuilder × SsaVal w.bits × SsaBool :=
  if w == .W32 || w == .W64 then
    b.emit2 (.subb w.bits) (a, bArg, bin, ()) hint? flagHint?
  else
    let (b, a32) := b.mkZext w.bits 32 a
    let (b, b32) := b.mkZext w.bits 32 bArg
    let (b, c32) := b.mkOfBool 32 bin
    let (b, d0) := b.mkSub a32 b32
    let (b, full) := b.mkSub d0 c32
    let (b, diff) := b.mkTrunc 32 w.bits full hint?
    let (b, bout) := b.mkCmp .slt full (.imm 0#32) flagHint?
    (b, diff, bout)

/-- Lift one x86-64 arithmetic/carry instruction (`add`, `adc`, `adcx`, `adox`, `sub`, `sbb`,
`inc`, `dec`, `neg`, `cmp`, `mul`, `mulx`, `imul1`, `imul`, `div`, `idiv`). -/
def liftArithOp {w : Width} (st : X64State) (cfLiveAfter : Bool) (op : Operation w) :
    Except String X64State := do
  let hint? := match op with
    | .add d _ | .adc d _ | .sub d _ | .sbb d _ | .inc d | .dec d | .neg d => dstHint? d
    | .adcx d _ | .adox d _ => some (reg64Name (regBase d))
    | _ => none
  match op with
  | .add dst src =>
    if w == .W64 && (match dst with | .reg r => regBase r == .rsp | _ => false) then
      match src with
      | .imm ce =>
        match evalConstExpr? ce with
        | some d => .ok { st with rspOff := st.rspOff + d }
        | none => .error "symbolic add to %rsp"
      | _ => .error "non-immediate add to %rsp"
    else
      let (st, a) ← readRegOrMem st dst
      let (st, bArg) ← readOperand st src
      if cfLiveAfter && (w == .W32 || w == .W64) then
        let (b, sum, cout) := emitAddcW st.b w a bArg (.imm false) hint? (some "CF")
        let fl : X64Flags :=
          { cf := match cout with | .var l => .var l | .imm v => .const v
            of := .addOf a bArg sum
            zf := .cmp .eq sum (.imm 0#w.bits)
            sf := .cmp .slt sum (.imm 0#w.bits)
            cmpInfo := .val sum }
        writeRegOrMem { st with b := b, flags := fl } dst sum
      else
        let (b, sum) := st.b.mkAdd a bArg hint?
        let fl : X64Flags :=
          { cf := .cmp .ult sum a
            of := .addOf a bArg sum
            zf := .cmp .eq sum (.imm 0#w.bits)
            sf := .cmp .slt sum (.imm 0#w.bits)
            cmpInfo := .val sum }
        writeRegOrMem { st with b := b, flags := fl } dst sum
  | .adc dst src =>
    let (st, a) ← readRegOrMem st dst
    let (st, bArg) ← readOperand st src
    let (b, cin) := evalFlagVal st.b st.flags.cf
    let (b, sum, cout) := emitAddcW b w a bArg cin hint? (some "CF")
    let fl : X64Flags :=
      { cf := match cout with | .var l => .var l | .imm v => .const v
        of := .addOf a bArg sum
        zf := .cmp .eq sum (.imm 0#w.bits)
        sf := .cmp .slt sum (.imm 0#w.bits)
        cmpInfo := .val sum }
    writeRegOrMem { st with b := b, flags := fl } dst sum
  | .adcx dst src =>
    let (st, a) := readReg st dst
    let (st, bArg) ← readRegOrMem st src
    let (b, cin) := evalFlagVal st.b st.flags.cf
    let (b, sum, cout) := b.emit2 (.addc w.bits) (a, bArg, cin, ()) hint? (some "CF")
    let cf' := match cout with | .var l => .var l | .imm v => .const v
    .ok (writeReg { st with b := b, flags := { st.flags with cf := cf' } } dst sum)
  | .adox dst src =>
    let (st, a) := readReg st dst
    let (st, bArg) ← readRegOrMem st src
    let (b, oin) := evalFlagVal st.b st.flags.of
    let (b, sum, oout) := b.emit2 (.addc w.bits) (a, bArg, oin, ()) hint? (some "OF")
    let of' := match oout with | .var l => .var l | .imm v => .const v
    .ok (writeReg { st with b := b, flags := { st.flags with of := of' } } dst sum)
  | .sub dst src =>
    if w == .W64 && (match dst with | .reg r => regBase r == .rsp | _ => false) then
      match src with
      | .imm ce =>
        match evalConstExpr? ce with
        | some d => .ok { st with rspOff := st.rspOff - d }
        | none => .error "symbolic sub from %rsp"
      | _ => .error "non-immediate sub from %rsp"
    else
      let (st, a) ← readRegOrMem st dst
      let (st, bArg) ← readOperand st src
      if cfLiveAfter && (w == .W32 || w == .W64) then
        let (b, diff, bout) := emitSubbW st.b w a bArg (.imm false) hint? (some "CF")
        let fl : X64Flags :=
          { cf := match bout with | .var l => .var l | .imm v => .const v
            of := .subOf a bArg diff
            zf := .cmp .eq diff (.imm 0#w.bits)
            sf := .cmp .slt diff (.imm 0#w.bits)
            cmpInfo := .sub a bArg }
        writeRegOrMem { st with b := b, flags := fl } dst diff
      else
        let (b, diff) := st.b.mkSub a bArg hint?
        let fl : X64Flags :=
          { cf := .cmp .ult a bArg
            of := .subOf a bArg diff
            zf := .cmp .eq diff (.imm 0#w.bits)
            sf := .cmp .slt diff (.imm 0#w.bits)
            cmpInfo := .sub a bArg }
        writeRegOrMem { st with b := b, flags := fl } dst diff
  | .sbb dst src =>
    let (st, a) ← readRegOrMem st dst
    let (st, bArg) ← readOperand st src
    let (b, bin) := evalFlagVal st.b st.flags.cf
    let (b, diff, bout) := emitSubbW b w a bArg bin hint? (some "CF")
    let fl : X64Flags :=
      { cf := match bout with | .var l => .var l | .imm v => .const v
        of := .subOf a bArg diff
        zf := .cmp .eq diff (.imm 0#w.bits)
        sf := .cmp .slt diff (.imm 0#w.bits)
        cmpInfo := .val diff }
    writeRegOrMem { st with b := b, flags := fl } dst diff
  | .inc dst =>
    let (st, a) ← readRegOrMem st dst
    let (b, sum) := st.b.mkAdd a (.imm 1#w.bits) hint?
    let intMax : BitVec w.bits := BitVec.ofNat w.bits (2 ^ (w.bits - 1) - 1)
    let ofVal : FlagVal :=
      match a with
      | .imm c => .const (c == intMax)
      | _ => .cmp .eq a (.imm intMax)
    -- `inc` preserves `CF`!
    let fl : X64Flags :=
      { cf := st.flags.cf
        of := ofVal
        zf := .cmp .eq sum (.imm 0#w.bits)
        sf := .cmp .slt sum (.imm 0#w.bits)
        cmpInfo := .val sum }
    writeRegOrMem { st with b := b, flags := fl } dst sum
  | .dec dst =>
    let (st, a) ← readRegOrMem st dst
    let (b, diff) := st.b.mkSub a (.imm 1#w.bits) hint?
    let intMin : BitVec w.bits := BitVec.intMin w.bits
    let ofVal : FlagVal :=
      match a with
      | .imm c => .const (c == intMin)
      | _ => .cmp .eq a (.imm intMin)
    -- `dec` preserves `CF`!
    let fl : X64Flags :=
      { cf := st.flags.cf
        of := ofVal
        zf := .cmp .eq diff (.imm 0#w.bits)
        sf := .cmp .slt diff (.imm 0#w.bits)
        cmpInfo := .val diff }
    writeRegOrMem { st with b := b, flags := fl } dst diff
  | .neg dst =>
    let (st, a) ← readRegOrMem st dst
    let (b, res) := st.b.mkNeg a hint?
    let fl : X64Flags :=
      { cf := .cmp .ne a (.imm 0#w.bits)
        of := .cmp .eq a (.imm (BitVec.intMin w.bits))
        zf := .cmp .eq res (.imm 0#w.bits)
        sf := .cmp .slt res (.imm 0#w.bits)
        cmpInfo := .val res }
    writeRegOrMem { st with b := b, flags := fl } dst res
  | .cmp a bOp =>
    let (st, va) ← readRegOrMem st a
    let (st, vb) ← readOperand st bOp
    let (b, diff) := st.b.mkSub va vb
    let fl : X64Flags :=
      { cf := .cmp .ult va vb
        of := .subOf va vb diff
        zf := .cmp .eq va vb
        sf := .cmp .slt diff (.imm 0#w.bits)
        cmpInfo := .sub va vb }
    .ok { st with b := b, flags := fl }
  | .mul src =>
    let (st, a) := readReg st (.low .rax w)
    let (st, bArg) ← readRegOrMem st src
    let (b, lo, hi) := st.b.emit2 (.umulw w.bits) (a, bArg, ()) (some "rax") (some "rdx")
    let st := writeReg { st with b := b } (.low .rax w) lo
    let st := writeReg st (.low .rdx w) hi
    let fl : X64Flags := { st.flags with cf := .cmp .ne hi (.imm 0#w.bits),
                                         of := .cmp .ne hi (.imm 0#w.bits) }
    .ok { st with flags := fl }
  | .mulx rHi rLo src =>
    let (st, a) := readReg st (.low .rdx w)
    let (st, bArg) ← readRegOrMem st src
    let (b, lo, hi) :=
      st.b.emit2 (.umulw w.bits) (a, bArg, ()) (some (reg64Name (regBase rLo)))
        (some (reg64Name (regBase rHi)))
    let st := writeReg { st with b := b } rLo lo
    .ok (writeReg st rHi hi)
  | .imul1 src =>
    let (st, a) := readReg st (.low .rax w)
    let (st, bArg) ← readRegOrMem st src
    let (b, lo, hi) := st.b.emit2 (.smulw w.bits) (a, bArg, ()) (some "rax") (some "rdx")
    let st := writeReg { st with b := b } (.low .rax w) lo
    .ok (writeReg st (.low .rdx w) hi)
  | .imul dst? src1 src2 =>
    let (st, a) ← readRegOrMem st src1
    let (st, bArg) ← readOperand st src2
    let target := dst?.getD src1
    let (b, prod) := st.b.mkMul a bArg (dstHint? target)
    writeRegOrMem { st with b := b } target prod
  | .div src =>
    let (st, a) := readReg st (.low .rax w)
    let (st, bArg) ← readRegOrMem st src
    let (b, q) := st.b.emit1 (.udiv w.bits) (a, bArg, ()) (some "rax")
    let (b, r) := b.emit1 (.urem w.bits) (a, bArg, ()) (some "rdx")
    let st := writeReg { st with b := b } (.low .rax w) q
    .ok (writeReg st (.low .rdx w) r)
  | .idiv src =>
    let (st, a) := readReg st (.low .rax w)
    let (st, bArg) ← readRegOrMem st src
    let (b, q) := st.b.emit1 (.sdiv w.bits) (a, bArg, ()) (some "rax")
    let (b, r) := b.emit1 (.srem w.bits) (a, bArg, ()) (some "rdx")
    let st := writeReg { st with b := b } (.low .rax w) q
    .ok (writeReg st (.low .rdx w) r)
  | _ => .error "internal: non-arith op dispatched to liftArithOp"

/-- Lift one x86-64 bitwise / shift / rotate / bitcount instruction. -/
def liftBitShiftOp {w : Width} (st : X64State) (op : Operation w) : Except String X64State := do
  match op with
  | .test a bOp =>
    let (st, va) ← readRegOrMem st a
    let (st, vb) ← readOperand st bOp
    let (b, res) := if va == vb then (st.b, va) else st.b.mkAnd va vb
    let fl : X64Flags :=
      { cf := .const false
        of := .const false
        zf := .cmp .eq res (.imm 0#w.bits)
        sf := .cmp .slt res (.imm 0#w.bits)
        cmpInfo := .test va vb }
    .ok { st with b := b, flags := fl }
  | .and dst src =>
    let (st, a) ← readRegOrMem st dst
    let (st, bArg) ← readOperand st src
    let (b, res) := st.b.mkAnd a bArg (dstHint? dst)
    writeRegOrMem { st with b := b, flags := setLogicFlags res } dst res
  | .or dst src =>
    let (st, a) ← readRegOrMem st dst
    let (st, bArg) ← readOperand st src
    let (b, res) := st.b.mkOr a bArg (dstHint? dst)
    writeRegOrMem { st with b := b, flags := setLogicFlags res } dst res
  | .xor dst src =>
    let (st, a) ← readRegOrMem st dst
    let (st, bArg) ← readOperand st src
    let (b, res) := st.b.mkXor a bArg (dstHint? dst)
    writeRegOrMem { st with b := b, flags := setLogicFlags res } dst res
  | .not dst =>
    let (st, a) ← readRegOrMem st dst
    let (b, res) := st.b.mkNot a (dstHint? dst)
    writeRegOrMem { st with b := b } dst res
  | .shl dst sc =>
    let (st, a) ← readRegOrMem st dst
    let (st, cnt) ← readShiftCount st w sc
    let (b, res) := st.b.mkShl a cnt (dstHint? dst)
    writeRegOrMem { st with b := b, flags := setLogicFlags res } dst res
  | .shr dst sc =>
    let (st, a) ← readRegOrMem st dst
    let (st, cnt) ← readShiftCount st w sc
    let (b, res) := st.b.mkLshr a cnt (dstHint? dst)
    writeRegOrMem { st with b := b, flags := setLogicFlags res } dst res
  | .sar dst sc =>
    let (st, a) ← readRegOrMem st dst
    let (st, cnt) ← readShiftCount st w sc
    let (b, res) := st.b.mkAshr a cnt (dstHint? dst)
    writeRegOrMem { st with b := b, flags := setLogicFlags res } dst res
  | .shrd dst src sc =>
    let (st, lo) ← readRegOrMem st dst
    let (st, hi) := readReg st src
    let (st, cnt) ← readShiftCount st w sc
    let (b, res) := st.b.emit1 (.fshr w.bits) (hi, lo, cnt, ()) (dstHint? dst)
    writeRegOrMem { st with b := b, flags := setLogicFlags res } dst res
  | .shld dst src sc =>
    let (st, hi) ← readRegOrMem st dst
    let (st, lo) := readReg st src
    let (st, cnt) ← readShiftCount st w sc
    let (b, res) := st.b.emit1 (.fshl w.bits) (hi, lo, cnt, ()) (dstHint? dst)
    writeRegOrMem { st with b := b, flags := setLogicFlags res } dst res
  | .rol dst sc =>
    let (st, a) ← readRegOrMem st dst
    let (st, cnt) ← readShiftCount st w sc
    let (b, res) := st.b.mkRotl a cnt (dstHint? dst)
    writeRegOrMem { st with b := b } dst res
  | .ror dst sc =>
    let (st, a) ← readRegOrMem st dst
    let (st, cnt) ← readShiftCount st w sc
    let (b, res) := st.b.mkRotr a cnt (dstHint? dst)
    writeRegOrMem { st with b := b } dst res
  | .shlx dst src1 src2 =>
    let (st, a) ← readRegOrMem st src1
    let (st, cnt) := readReg st src2
    let (b, res) := st.b.mkShl a cnt (some (reg64Name (regBase dst)))
    .ok (writeReg { st with b := b } dst res)
  | .shrx dst src1 src2 =>
    let (st, a) ← readRegOrMem st src1
    let (st, cnt) := readReg st src2
    let (b, res) := st.b.mkLshr a cnt (some (reg64Name (regBase dst)))
    .ok (writeReg { st with b := b } dst res)
  | .sarx dst src1 src2 =>
    let (st, a) ← readRegOrMem st src1
    let (st, cnt) := readReg st src2
    let (b, res) := st.b.mkAshr a cnt (some (reg64Name (regBase dst)))
    .ok (writeReg { st with b := b } dst res)
  | .rorx dst src ce =>
    let (st, a) ← readRegOrMem st src
    match evalConstExpr? ce with
    | some v =>
      let cnt : SsaVal w.bits := .imm (BitVec.ofNat w.bits (v.toInt.toNat % w.bits))
      let (b, res) := st.b.mkRotr a cnt (some (reg64Name (regBase dst)))
      .ok (writeReg { st with b := b } dst res)
    | none => .error "unresolved rorx immediate"
  | .bswap dst =>
    let (st, a) := readReg st dst
    let (b, res) := st.b.emit1 (.bswap (.bits w.bits)) (a, ()) (some (reg64Name (regBase dst)))
    .ok (writeReg { st with b := b } dst res)
  | .lzcnt dst src =>
    let (st, a) ← readRegOrMem st src
    let (b, res) := st.b.emit1 (.clz w.bits) (a, ()) (some (reg64Name (regBase dst)))
    .ok (writeReg { st with b := b } dst res)
  | .tzcnt dst src =>
    let (st, a) ← readRegOrMem st src
    let (b, res) := st.b.emit1 (.ctz w.bits) (a, ()) (some (reg64Name (regBase dst)))
    .ok (writeReg { st with b := b } dst res)
  | .popcnt dst src =>
    let (st, a) ← readRegOrMem st src
    let (b, res) := st.b.emit1 (.popcnt w.bits) (a, ()) (some (reg64Name (regBase dst)))
    .ok (writeReg { st with b := b } dst res)
  | _ => .error "internal: non-bitshift op dispatched to liftBitShiftOp"

/-- Lift one x86-64 data-movement instruction (`mov`, `movzx`, `movsx`, `lea`, `push`, `pop`,
`cmovcc`, `setcc`, `nop`, `nopalign`, `prefetch`). -/
def liftDataOp {w : Width} (st : X64State) (op : Operation w) : Except String X64State := do
  match op with
  | .mov dst src =>
    if w == .W64 && (match dst, src with
        | .reg rd, .regOrMem (.reg rs) => regBase rd == .rbp && regBase rs == .rsp
        | _, _ => false) then
      .ok { st with rbpFrameOff? := some st.rspOff }
    else if w == .W64 && (match dst, src with
        | .reg rd, .regOrMem (.reg rs) => regBase rd == .rsp && regBase rs == .rbp
        | _, _ => false) then
      match st.rbpFrameOff? with
      | some fp => .ok { st with rspOff := fp }
      | none => .error "mov %rbp, %rsp without active frame pointer"
    else
      let (st, v) ← readOperand st src
      writeRegOrMem st dst v
  | .movzx (w' := w') dst src =>
    let (st, v) ← readRegOrMem st src
    let (b, ext) := st.b.mkZext w'.bits w.bits v (dstHint? dst)
    writeRegOrMem { st with b := b } dst ext
  | .movsx (w' := w') dst src =>
    let (st, v) ← readRegOrMem st src
    let (b, ext) := st.b.mkSext w'.bits w.bits v (dstHint? dst)
    writeRegOrMem { st with b := b } dst ext
  | .lea dst a =>
    match w, dst with
    | .W64, .low .rsp .W64 =>
      match stackSlotOff? st a with
      | some newOff => .ok { st with rspOff := newOff }
      | none => .error "non-constant lea into %rsp"
    | _, _ =>
      let (st, addr64) ← evalAddr st a
      let (b, res) := st.b.mkTrunc 64 w.bits addr64 (some (reg64Name (regBase dst)))
      .ok (writeReg { st with b := b } dst res)
  | .push src =>
    let (st, v) ← readOperand st src
    let (b, v64) := st.b.mkZext w.bits 64 v
    let newOff := st.rspOff - 8
    let slots := (newOff, v64) :: (st.stackSlots.filter fun p => p.1 != newOff)
    .ok { st with b := b, rspOff := newOff, stackSlots := slots,
                  stackPromoted := st.stackPromoted + 1 }
  | .pop dst =>
    let v64 := (st.stackSlots.lookup st.rspOff).getD (.imm 0#64)
    let (b, v) := st.b.mkTrunc 64 w.bits v64
    let st' := { st with b := b, rspOff := st.rspOff + 8,
                         stackPromoted := st.stackPromoted + 1 }
    writeRegOrMem st' dst v
  | .cmovcc cc dst src =>
    let (st, oldV) := readReg st dst
    let (st, newV) ← readRegOrMem st src
    let (b, cond) ← evalCondCode st.b st.flags cc
    let (b, res) := b.mkSelect cond newV oldV (some (reg64Name (regBase dst)))
    .ok (writeReg { st with b := b } dst res)
  | .setcc cc dst =>
    let (b, cond) ← evalCondCode st.b st.flags cc
    let (b, byteV) := b.mkOfBool w.bits cond (dstHint? dst)
    writeRegOrMem { st with b := b } dst byteV
  | .nop _ | .nopalign _ _ | .prefetch _ _ | .cld => .ok st
  | .call _ => .error "unsupported opcode: call"
  | .movs _ | .stos _ => .error "unsupported opcode: movs/stos"
  | .rcl _ _ | .rcr _ _ => .error "unsupported opcode: rcl/rcr"
  | .std => .error "unsupported opcode: std"
  | _ => .error "unsupported opcode: x86-64 control/other"

/-- Lift one non-control-flow `X64Item` into `X64State`. -/
def liftStepItem (st : X64State) (cfLiveAfter : Bool) (item : X64Item) :
    Except String X64State := do
  match item with
  | .extClc =>
    .ok { st with flags := { st.flags with cf := .const false }, liftedCount := st.liftedCount + 1 }
  | .extBzhi dst src cnt =>
    let (st, vSrc) := readReg64 st src
    let (st, vCnt) := readReg64 st cnt
    let (st, res, cfFlag) :=
      match vCnt with
      | .imm c =>
        let k := c.toNat % 256
        let mask : BitVec 64 := if k >= 64 then BitVec.allOnes 64 else (1#64 <<< k) - 1#64
        let (b, r) := st.b.mkAnd vSrc (.imm mask) (some (reg64Name dst))
        ({ st with b := b }, r, FlagVal.const (k >= 64))
      | _ =>
        let (b, k8) := st.b.mkAnd vCnt (.imm 0xff#64)
        let (b, ge64) := b.mkCmp .uge k8 (.imm 64#64)
        let (b, sh) := b.mkShl (.imm 1#64) k8
        let (b, m0) := b.mkSub sh (.imm 1#64)
        let (b, mask) := b.mkSelect ge64 (.imm (BitVec.allOnes 64)) m0
        let (b, r) := b.mkAnd vSrc mask (some (reg64Name dst))
        let cfF := match ge64 with | .var l => FlagVal.var l | .imm v => FlagVal.const v
        ({ st with b := b }, r, cfF)
    -- Intel SDM: `BZHI` sets `CF := (INDEX >= OperandSize)`, clears `OF := 0`, updates `ZF`/`SF`.
    let fl : X64Flags :=
      { cf := cfFlag
        of := .const false
        zf := .cmp .eq res (.imm 0#64)
        sf := .cmp .slt res (.imm 0#64)
        cmpInfo := .val res }
    let st := writeReg { st with flags := fl } (.low dst .W64) res
    .ok { st with liftedCount := st.liftedCount + 1 }
  | .kraken (.label _) => .ok st
  | .kraken (.instr (.avx _ _ _)) => .error "unsupported AVX/SIMD instruction in Tier-0 lifter"
  | .kraken (.instr (.regular _ _ op)) =>
    let st' ← match op with
      | .add _ _ | .adc _ _ | .adcx _ _ | .adox _ _ | .sub _ _ | .sbb _ _
      | .inc _ | .dec _ | .neg _ | .cmp _ _ | .mul _ | .mulx _ _ _
      | .imul1 _ | .imul _ _ _ | .div _ | .idiv _ =>
        liftArithOp st cfLiveAfter op
      | .test _ _ | .and _ _ | .or _ _ | .xor _ _ | .not _
      | .shl _ _ | .shr _ _ | .sar _ _ | .shrd _ _ _ | .shld _ _ _
      | .rol _ _ | .ror _ _ | .shlx _ _ _ | .shrx _ _ _ | .sarx _ _ _
      | .rorx _ _ _ | .bswap _ | .lzcnt _ _ | .tzcnt _ _ | .popcnt _ _ =>
        liftBitShiftOp st op
      | _ => liftDataOp st op
    .ok { st' with liftedCount := st'.liftedCount + 1 }
  | .kraken _ => .ok st

/-! ## Basic-Block Splitting & Simple CFG Lifting -/

/-- A basic block extracted from a linear sequence of `X64Item`s. -/
structure X64Block where
  label : String
  body : Array X64Item := #[]
  term : Option (Operation .W64) := none
  fallthrough? : Option Nat := none
  deriving Inhabited

/-- Check whether an `X64Item` is a control-flow terminator. -/
def asX64Term? : X64Item → Option (Operation .W64)
  | .kraken (.instr (.regular _ .W64 (.ret))) => some .ret
  | .kraken (.instr (.regular _ .W64 (.jmp t))) => some (.jmp t)
  | .kraken (.instr (.regular _ .W64 (.jcc cc lbl))) => some (.jcc cc lbl)
  | _ => none

/-- Split a function's `X64Item` list into basic blocks (handling labels, `jcc`, `jmp`, `ret`). -/
def splitX64Blocks (fnName : String) (items : List X64Item) : List X64Block :=
  Id.run do
    let mut blocks : Array X64Block := #[]
    let mut curLbl : String := fnName
    let mut curBody : Array X64Item := #[]
    let mut started : Bool := false
    for it in items do
      match it with
      | .kraken (.label lbl) =>
        if !started && curBody.isEmpty then
          curLbl := lbl
          started := true
        else
          blocks := blocks.push { label := curLbl, body := curBody, term := none }
          curLbl := lbl
          curBody := #[]
          started := true
      | _ =>
        started := true
        match asX64Term? it with
        | some termOp =>
          blocks := blocks.push { label := curLbl, body := curBody, term := some termOp }
          curLbl := s!"__fall_{blocks.size}"
          curBody := #[]
        | none =>
          curBody := curBody.push it
    if !curBody.isEmpty || blocks.isEmpty then
      blocks := blocks.push { label := curLbl, body := curBody, term := none }
    -- Wire sequential fallthrough edges for non-`jmp`/non-`ret` blocks.
    let n := blocks.size
    let mut wired : Array X64Block := #[]
    for i in [0:n] do
      let blk : X64Block := blocks[i]!
      let ft :=
        match blk.term with
        | some Operation.ret | some (Operation.jmp _) => none
        | _ => if i + 1 < n then some (i + 1) else none
      wired := wired.push { blk with fallthrough? := ft }
    return wired.toList

/-- Compute `(usedBeforeFullDef, fullDefined)` across a sequence of `X64Item`s. -/
def scanX64UseDef (items : List X64Item) : Array Bool × Array Bool :=
  Id.run do
    let mut written : Array Bool := Array.replicate 16 false
    let mut liveIn : Array Bool := Array.replicate 16 false
    let markRead (r : Reg64) (w l : Array Bool) : Array Bool :=
      let i := reg64Idx r
      if !w[i]! then l.set! i true else l
    let markAddr (a : AddrExpr) (w l : Array Bool) : Array Bool :=
      let l := match a.base with | some (.reg r) => markRead r w l | _ => l
      match a.idx with | some ⟨r, _⟩ => markRead r w l | none => l
    let markRm {w' : Width} (rm : RegOrMem w') (w l : Array Bool) : Array Bool :=
      match rm with | .reg r => markRead (regBase r) w l | .mem a => markAddr a w l
    let markOp {w' : Width} (o : Operand w') (w l : Array Bool) : Array Bool :=
      match o with | .regOrMem rm => markRm rm w l | .imm _ => l
    let markWr {w' : Width} (rm : RegOrMem w') (w : Array Bool) : Array Bool :=
      match rm with
      | .reg r => if w' == .W64 || w' == .W32 then w.set! (reg64Idx (regBase r)) true else w
      | .mem _ => w
    let markWrPre {w' : Width} (rm : RegOrMem w') (w l : Array Bool) : Array Bool :=
      match rm with
      | .mem a => markAddr a w l
      | .reg r =>
        if w' == .W8 || w' == .W16 then markRead (regBase r) w l else l
    for it in items do
      match it with
      | .extBzhi dst src cnt =>
        liveIn := markRead src written liveIn
        liveIn := markRead cnt written liveIn
        written := written.set! (reg64Idx dst) true
      | .kraken (.instr (.regular _ opW op)) =>
        match op with
        | .mov d s =>
          liveIn := markOp s written liveIn
          liveIn := markWrPre d written liveIn
          written := markWr d written
        | .movzx d s | .movsx d s =>
          liveIn := markRm s written liveIn
          liveIn := markWrPre d written liveIn
          written := markWr d written
        | .lea d a =>
          liveIn := markAddr a written liveIn
          if opW == .W16 then liveIn := markRead (regBase d) written liveIn
          else written := written.set! (reg64Idx (regBase d)) true
        | .mulx hi lo s =>
          liveIn := markRead .rdx written liveIn
          liveIn := markRm s written liveIn
          written := written.set! (reg64Idx (regBase lo)) true
          written := written.set! (reg64Idx (regBase hi)) true
        | .mul s | .imul1 s | .div s | .idiv s =>
          liveIn := markRead .rax written liveIn
          if opW == .W8 || opW == .W16 then liveIn := markRead .rdx written liveIn
          liveIn := markRm s written liveIn
          if opW == .W64 || opW == .W32 then
            written := written.set! (reg64Idx .rax) true
            written := written.set! (reg64Idx .rdx) true
        | .imul d? s1 s2 =>
          liveIn := markRm s1 written liveIn
          liveIn := markOp s2 written liveIn
          match d? with
          | some d =>
            liveIn := markWrPre d written liveIn
            written := markWr d written
          | none => written := markWr s1 written
        | .xor (.reg (.low r1 _)) (.regOrMem (.reg (.low r2 _))) =>
          if r1 == r2 && (opW == .W64 || opW == .W32) then
            written := written.set! (reg64Idx r1) true
          else
            liveIn := markRead r1 written liveIn
            liveIn := markRead r2 written liveIn
            if opW == .W64 || opW == .W32 then written := written.set! (reg64Idx r1) true
        | .add d s | .adc d s | .sub d s | .sbb d s | .and d s | .or d s | .xor d s =>
          liveIn := markRm d written liveIn
          liveIn := markOp s written liveIn
          written := markWr d written
        | .adcx d s | .adox d s | .cmovcc _ d s =>
          liveIn := markRead (regBase d) written liveIn
          liveIn := markRm s written liveIn
          if opW == .W64 || opW == .W32 then
            written := written.set! (reg64Idx (regBase d)) true
        | .cmp a b | .test a b =>
          liveIn := markRm a written liveIn
          liveIn := markOp b written liveIn
        | .inc d | .dec d | .neg d | .not d =>
          liveIn := markRm d written liveIn
          written := markWr d written
        | .shl d sc | .shr d sc | .sar d sc | .rol d sc | .ror d sc =>
          liveIn := markRm d written liveIn
          if sc == .cl then liveIn := markRead .rcx written liveIn
          written := markWr d written
        | .shrd d s sc | .shld d s sc =>
          liveIn := markRm d written liveIn
          liveIn := markRead (regBase s) written liveIn
          if sc == .cl then liveIn := markRead .rcx written liveIn
          written := markWr d written
        | .shlx d s1 s2 | .shrx d s1 s2 | .sarx d s1 s2 =>
          liveIn := markRm s1 written liveIn
          liveIn := markRead (regBase s2) written liveIn
          written := written.set! (reg64Idx (regBase d)) true
        | .rorx d s _ | .lzcnt d s | .tzcnt d s | .popcnt d s =>
          liveIn := markRm s written liveIn
          if opW == .W16 then liveIn := markRead (regBase d) written liveIn
          else written := written.set! (reg64Idx (regBase d)) true
        | .bswap d =>
          liveIn := markRead (regBase d) written liveIn
          written := written.set! (reg64Idx (regBase d)) true
        | .setcc _ d =>
          liveIn := markWrPre d written liveIn
        | .push s => liveIn := markOp s written liveIn
        | .pop d =>
          liveIn := markWrPre d written liveIn
          written := markWr d written
        | _ => pure ()
      | _ => pure ()
    return (liveIn, written)

/-- Infer read-before-written SysV argument registers and whether `rax` is written. -/
def inferX64Abi (fnName : String) (items : List X64Item) : AbiSpec :=
  Id.run do
    let (liveIn, written) := scanX64UseDef items
    -- Determine highest used SysV arg position (`0..5`) so positional C ABI matches.
    let mut argCount : Nat := 0
    for (r, idx) in sysvArgRegs.zipIdx do
      if liveIn[reg64Idx r]! then argCount := idx + 1
    let usedArgs := sysvArgRegs.take argCount
    let retTys := if written[reg64Idx .rax]! then [i64] else []
    { fnName := fnName
      argRegs := usedArgs.map reg64Idx
      argTys := usedArgs.map (fun _ => i64)
      retReg? := if retTys.isEmpty then none else some (reg64Idx .rax)
      retTys := retTys }

/-- Build an explicit positional SysV integer `AbiSpec` (`nArgs <= 6`, optional `rax` return). -/
def mkX64PositionalAbi (fnName : String) (nArgs : Nat) (hasRet : Bool) : AbiSpec :=
  let usedArgs := sysvArgRegs.take nArgs
  { fnName := fnName
    argRegs := usedArgs.map reg64Idx
    argTys := usedArgs.map (fun _ => i64)
    retReg? := if hasRet then some (reg64Idx .rax) else none
    retTys := if hasRet then [i64] else [] }

/-- Initialize `X64State` for block entry with `argRegs` bound at levels `nv0 .. nv0 + k - 1`. -/
def initX64EntryState (argRegs : List Nat) (nv0 : Nat := 0) : X64State :=
  Id.run do
    let mut regs : Array X64RegSlot := Array.replicate 16 {}
    let mut lvl := nv0
    let mut regHints : Array (Nat × String) := #[]
    for rIdx in argRegs do
      regs := regs.set! rIdx { val64 := .var lvl, pending := none }
      regHints := regHints.push (lvl, reg64Name (idxToReg64 rIdx))
      lvl := lvl + 1
    return { b := { nv := lvl, origRegs := regHints }, regs := regs }

/-- Count active non-label instructions in `items`. -/
def countX64Insns (items : List X64Item) : Nat :=
  items.foldl (fun acc it =>
    match it with
    | .kraken (.instr _) | .extClc | .extBzhi _ _ _ => acc + 1
    | _ => acc) 0

/-- Build return terminator for `rs` (`[]` or `[i64]`). -/
def mkX64RetTerm (st : X64State) (rs : List Ty) : X64State × LvlTerm rs :=
  match rs with
  | [] => (st, .ret ())
  | [t] =>
    if h : t = i64 then
      let (st, rv) := readReg64 st .rax
      (st, h ▸ LvlTerm.ret (rv, ()))
    else (st, .hlt)
  | _ => (st, .hlt)

/-- Lift a single straight-line `X64Block` (no internal branches). -/
def liftStraightLineX64 (abi : AbiSpec) (blk : X64Block) (inInsns : Nat) :
    Except String LiftResult := do
  let cfLive := computeCfLiveAfter blk.body false
  let mut st := initX64EntryState abi.argRegs 0
  for i in [0:blk.body.size] do
    st ← liftStepItem st cfLive[i]! blk.body[i]!
  let (stEnd, term) := mkX64RetTerm st abi.retTys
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
    (stEnd.liftedCount + if blk.term.isSome then 1 else 0) stEnd.warnings
  if !res.wfOk then .error s!"{abi.fnName}: lifted TFlat failed wfCheck"
  else if !res.noHltOk then .error s!"{abi.fnName}: lifted TFlat contains .hlt"
  else .ok res

/-- Canonical ordered list of non-RSP GPRs eligible as CFG block parameters. -/
def cfgCarriedRegs : List Reg64 :=
  [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

/-- Materialize a chosen ordered list of `Reg64`s as `List (SsaVal 64)` for a `TFlat.jump` edge. -/
def snapshotRegsX64 (st : X64State) (regs : List Reg64) : X64State × List (SsaVal 64) :=
  regs.foldr (fun r (st, acc) =>
    let (st, v) := readReg64 st r
    (st, v :: acc)) (st, [])

/-- Extract static target label from `RelRegOrMem` (`jmp lbl` parses as `lbl - after_cur_insn`). -/
def extractRelLabel? : RelRegOrMem → Option String
  | .rel (.label tgt) => some tgt
  | .rel (.sub (.label tgt) .after_current_instruction) => some tgt
  | .rel (.sub (.label tgt) .before_current_instruction) => some tgt
  | _ => none

/-- Compute exact per-block live-in GPR lists (`Array (List Reg64)`) via backward fixed-point
dataflow so loop headers and join points carry ONLY genuinely live physical registers! -/
def computeCfgLiveInX64 (blocks : List X64Block) (lblMap : List (String × Nat))
    (hasRet : Bool) : Array (List Reg64) :=
  Id.run do
    let blkArr := blocks.toArray
    let n := blkArr.size
    let mut uses : Array (Array Bool) := Array.replicate n (Array.replicate 16 false)
    let mut defs : Array (Array Bool) := Array.replicate n (Array.replicate 16 false)
    let mut succs : Array (List Nat) := Array.replicate n []
    for i in [0:n] do
      let blk : X64Block := blkArr[i]!
      let (u0, d0) := scanX64UseDef blk.body.toList
      let markRet (uArr : Array Bool) : Array Bool :=
        if hasRet && !d0[reg64Idx .rax]! then uArr.set! (reg64Idx .rax) true else uArr
      let (u, sc) : Array Bool × List Nat :=
        match blk.term with
        | some Operation.ret => (markRet u0, [])
        | some (Operation.jmp relTgt) =>
          match (extractRelLabel? relTgt).bind (fun lbl => lblMap.lookup lbl) with
          | some tIdx => (u0, [tIdx])
          | none => (u0, [])
        | some (Operation.jcc _ tgt) =>
          let tList := match lblMap.lookup tgt with | some tIdx => [tIdx] | none => []
          match blk.fallthrough? with
          | some fIdx => (u0, tList ++ [fIdx])
          | none => (markRet u0, tList)
        | none =>
          match blk.fallthrough? with
          | some fIdx => (u0, [fIdx])
          | none => (markRet u0, [])
        | some _ => (u0, [])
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
          for r in cfgCarriedRegs do
            let ri := reg64Idx r
            if sLive[ri]! && !d[ri]! then
              cur := cur.set! ri true
        liveIn := liveIn.set! i cur
    let mut out : Array (List Reg64) := #[]
    for i in [0:n] do
      let li := liveIn[i]!
      out := out.push (cfgCarriedRegs.filter fun r => li[reg64Idx r]!)
    return out

/-- Lift a multi-block x86-64 CFG (`N >= 2` blocks with `jcc`/`jmp`/`ret`) into `TFlat.group`. -/
def liftCfgX64 (abi : AbiSpec) (blocks : List X64Block) (inInsns : Nat) :
    Except String LiftResult := do
  let lblMap : List (String × Nat) :=
    blocks.zipIdx.map fun (blk, idx) => (blk.label, idx)
  let nBlocks := blocks.length
  let liveRegsPerBlk := computeCfgLiveInX64 blocks lblMap (!abi.retTys.isEmpty)
  let resolveTarget (lbl : String) : Except String Nat :=
    match lblMap.lookup lbl with
    | some idx => .ok idx
    | none => .error s!"unknown x86-64 branch target label '{lbl}'"
  let liftOneBlock (blk : X64Block) (initRegs : List Nat) (nvBase : Nat) :
      Except String (TFlat abi.retTys × Nat × Nat × List (Nat × String) × List (Nat × String)) := do
    let cfLive := computeCfLiveAfter blk.body false
    let mut st := initX64EntryState initRegs nvBase
    for i in [0:blk.body.size] do
      st ← liftStepItem st cfLive[i]! blk.body[i]!
    let (stEnd, term) ← match blk.term with
      | some .ret => .ok (mkX64RetTerm st abi.retTys)
      | some (.jmp relTgt) => do
        match extractRelLabel? relTgt with
        | some tgt =>
          let tIdx ← resolveTarget tgt
          let (stSnap, snap) := snapshotRegsX64 st liveRegsPerBlk[tIdx]!
          .ok (stSnap, LvlTerm.jump tIdx (mkI64Tup snap))
        | none => .error "unsupported opcode: indirect-jmp"
      | some (.jcc cc tgt) => do
        let tIdx ← resolveTarget tgt
        let (b, cond) ← evalCondCode st.b st.flags cc
        let st1 := { st with b := b }
        let (st2, takenSnap) := snapshotRegsX64 st1 liveRegsPerBlk[tIdx]!
        let takenTerm : LvlTerm abi.retTys := LvlTerm.jump tIdx (mkI64Tup takenSnap)
        let (stSnap, fallTerm) ← match blk.fallthrough? with
          | some fIdx =>
            let (st3, fallSnap) := snapshotRegsX64 st2 liveRegsPerBlk[fIdx]!
            .ok (st3, LvlTerm.jump fIdx (mkI64Tup fallSnap))
          | none => .ok (mkX64RetTerm st2 abi.retTys)
        .ok (stSnap, LvlTerm.jnz cond takenTerm fallTerm)
      | none =>
        match blk.fallthrough? with
        | some fIdx =>
          let (stSnap, snap) := snapshotRegsX64 st liveRegsPerBlk[fIdx]!
          .ok (stSnap, LvlTerm.jump fIdx (mkI64Tup snap))
        | none => .ok (mkX64RetTerm st abi.retTys)
      | some _ => .error "unsupported terminator in x86-64 CFG lifter"
    let tf := stmtsToTFlat (nvBase + initRegs.length) nBlocks stEnd.b.stmts.toList term
    .ok (tf, stEnd.liftedCount + if blk.term.isSome then 1 else 0, stEnd.stackPromoted,
      stEnd.b.origRegs.toList, stEnd.b.origFlags.toList)
  -- Entry jumps into block 0 passing ONLY block 0's live-in GPRs!
  let initEntry := initX64EntryState abi.argRegs 0
  let (initEntry, entrySnap) := snapshotRegsX64 initEntry liveRegsPerBlk[0]!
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
    let (tf, cnt, sp, rh, fh) ← liftOneBlock blk (blkLive.map reg64Idx) abi.argTys.length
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
  if !res.wfOk then .error s!"{abi.fnName}: lifted CFG TFlat failed wfCheck"
  else if !res.noHltOk then .error s!"{abi.fnName}: lifted CFG TFlat contains .hlt"
  else .ok res

/-- Lift a sequence of `X64Item`s into a verified-`wfCheck` `TFlatFn` + `LiftHintsRaw`. -/
def liftX64Items (fnName : String) (items : List X64Item) (abi? : Option AbiSpec := none) :
    Except String LiftResult := do
  let abi := abi?.getD (inferX64Abi fnName items)
  let blocks := splitX64Blocks fnName items
  let inInsns := countX64Insns items
  match blocks with
  | [] => .error s!"{fnName}: empty assembly function"
  | [blk] =>
    match blk.term with
    | none | some .ret => liftStraightLineX64 abi blk inInsns
    | some _ => liftCfgX64 abi blocks inInsns
  | _ => liftCfgX64 abi blocks inInsns

/-- Lift a pure `Kraken.X64.Program` into a verified-`wfCheck` `TFlatFn` + `LiftHintsRaw`. -/
def liftX64Program (fnName : String) (prog : Program) (abi? : Option AbiSpec := none) :
    Except String LiftResult :=
  liftX64Items fnName (prog.map X64Item.kraken) abi?

/-- Parse a raw AT&T x86-64 assembly string via `Kraken.X64.Parser.parse` (after
`Kraken.Parser.stripDirectives`). -/
def parseX64Asm (asmText : String) : IO (Except String Program) := do
  let cleaned := Kraken.Parser.stripDirectives (asmText.replace "\t" " ")
  try
    let prog ← Kraken.X64.Parser.parse cleaned
    pure (.ok prog)
  catch e =>
    pure (.error (toString e))

/-- Compile a `TFlatFn` through LeanQbe's `x64Isa` backend under `OptConfig`, returning
`(directives, attAsmText, elf64ObjBytes?)`. -/
def compileX64Flat (cfg : OptConfig) (ff : TFlatFn) :
    Except String (List Directive × String × Except String ByteArray) := do
  let fn := ff.toFn
  let dirs ← Driver.compileFnFlatWith cfg LeanQbe.T.Amd64.x64Isa LeanQbe.T.Amd64.x64LegalTarget fn
  let asmText := Driver.emitAsm LeanQbe.T.Amd64.toATTAligned [fn] dirs
  let elfRes := LeanQbe.T.Amd64.AsmV2.assembleDirectivesToElf64 [fn.name] dirs true true
  .ok (dirs, asmText, elfRes)

/-- Compile an arbitrary `Fn` directly to x86-64 `Kraken.X64.Program` (for Oracle 1 idempotence). -/
def compileX64Fn (cfg : OptConfig) (fn : Fn) : Except String (List Directive × String) := do
  let dirs ← Driver.compileFnFlatWith cfg LeanQbe.T.Amd64.x64Isa LeanQbe.T.Amd64.x64LegalTarget fn
  .ok (dirs, Driver.emitAsm LeanQbe.T.Amd64.toATTAligned [fn] dirs)

/-- Parse a register name (`rax`..`r15`) for crypto extension lines (`bzhi`). -/
def parseReg64Name? : String → Option Reg64
  | "rax" => some .rax | "rbx" => some .rbx | "rcx" => some .rcx | "rdx" => some .rdx
  | "rsi" => some .rsi | "rdi" => some .rdi | "rsp" => some .rsp | "rbp" => some .rbp
  | "r8"  => some .r8  | "r9"  => some .r9  | "r10" => some .r10 | "r11" => some .r11
  | "r12" => some .r12 | "r13" => some .r13 | "r14" => some .r14 | "r15" => some .r15
  | _ => none

/-- Parse AT&T x86-64 assembly that may also contain `__LQBE_EXT_CLC__` or
`__LQBE_EXT_BZHI__ dst src cnt` marker lines (emitted only when `--allow-crypto-ext` is enabled),
parsing all ordinary chunks via `Kraken.X64.Parser.parse`. -/
def parseX64WithExt (asmText : String) : IO (Except String (List X64Item × Nat)) := do
  let lines := asmText.splitOn "\n"
  let mut chunkLines : Array String := #[]
  let mut items : Array X64Item := #[]
  let mut extCount : Nat := 0
  let flushChunk (cl : Array String) (acc : Array X64Item) : IO (Except String (Array X64Item)) :=
    do
      let body := "\n".intercalate cl.toList
      if body.trimAscii.toString.isEmpty then
        pure (.ok acc)
      else
        match ← parseX64Asm body with
        | .error e => pure (.error e)
        | .ok prog => pure (.ok (prog.foldl (fun a d => a.push (.kraken d)) acc))
  for rawLine in lines do
    let s := rawLine.trimAscii.toString
    if s == "__LQBE_EXT_CLC__" then
      match ← flushChunk chunkLines items with
      | .error e => return .error e
      | .ok acc =>
        chunkLines := #[]
        items := acc.push .extClc
        extCount := extCount + 1
    else if s.startsWith "__LQBE_EXT_BZHI__ " then
      match ← flushChunk chunkLines items with
      | .error e => return .error e
      | .ok acc =>
        chunkLines := #[]
        let parts := (s.splitOn " ").filter (fun t => !t.isEmpty)
        match parts with
        | [_, dStr, sStr, cStr] =>
          match parseReg64Name? dStr, parseReg64Name? sStr, parseReg64Name? cStr with
          | some d, some src, some c =>
            items := acc.push (.extBzhi d src c)
            extCount := extCount + 1
          | _, _, _ => return .error s!"bad extBzhi register in: {s}"
        | _ => return .error s!"malformed extBzhi marker: {s}"
    else
      chunkLines := chunkLines.push rawLine
  match ← flushChunk chunkLines items with
  | .error e => return .error e
  | .ok acc => return .ok (acc.toList, extCount)

end

end LeanQbeTest.T.AsmLiftX64
