module

public import LeanQbe.T.Arm64.Base
public import LeanQbe.T.CleanCode
public import LeanQbe.T.Arm64.IselFlagHooks

/-!
# Arm64 Shifted-Register & Extended-Register ALU/CMP Instruction Selection

Pure instruction selection for AArch64 32-bit and 64-bit:
* Shifted-register ALU (`ADD_s`, `SUB_s`, `AND_s`, `ORR_s`, `EOR_s` with `LSL`/`LSR`/`ASR`).
* Shifted-register compare (`SUBS_s` with `LSL`/`LSR`/`ASR` on either LHS or RHS, targeting
  `.flag c` or `.gpr d` via `CSET`).
* Extended-register ALU & compare (`ADD_e`, `SUB_e`, `SUBS_e` with `UXTB`/`SXTB`/`UXTH`/`SXTH`/
  `UXTW`/`SXTW` and shift `0..4`).

Kept free of `*Lemmas*` and `Arm64.Isel` imports so `Arm64.Isel` / `Target` / `Rega` can wire
these hooks cleanly without import cycles.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false

public section

namespace LeanQbe.T.Arm64

open LeanQbe.T Kraken.AArch64

/-! ## 1. Shifted-Register ALU (`ADD_s`/`SUB_s`/`AND_s`/`ORR_s`/`EOR_s`) -/

/-- Supported barrel-shifter operations on the second GPR operand in Arm64 shifted ops. -/
inductive ArmShiftOp | lsl | lsr | asr

/-- Map `ArmShiftOp` to the corresponding Kraken AArch64 `ShiftType`. -/
@[expose] def ArmShiftOp.toKraken (s : ArmShiftOp) : ShiftType :=
  ArmShiftOp.casesOn s .LSL .LSR .ASR

/-- Pure bitvector semantics of `ArmShiftOp` at width `w` with non-negative shift count `k`. -/
@[expose] def ArmShiftOp.eval {w : Nat} (s : ArmShiftOp) (v : BitVec w) (k : Nat) : BitVec w :=
  ArmShiftOp.casesOn s (v <<< k) (v >>> k) (v.sshiftRight k)

/-- ALU opcodes supported by Arm64 shifted-register instruction selection. -/
inductive ArmShiftAluOp | add | sub | and | or | xor

/-- Pure bitvector evaluation of `ArmShiftAluOp` at width `w`. -/
@[expose] def ArmShiftAluOp.eval {w : Nat} (op : ArmShiftAluOp) (a b : BitVec w) : BitVec w :=
  ArmShiftAluOp.casesOn op (a + b) (a - b) (a &&& b) (a ||| b) (a ^^^ b)

/-- Reconstruct the `OpCode` corresponding to an `ArmShiftAluOp` at width `w`. -/
@[expose] def ArmShiftAluOp.toOpCode (w : Nat) (op : ArmShiftAluOp) :
    OpCode [.bits w, .bits w] [.bits w] :=
  ArmShiftAluOp.casesOn op (.add (.bits w)) (.sub (.bits w)) (.and (.bits w))
    (.or (.bits w)) (.xor (.bits w))

/-- Arm64 hardware register widths accepted by shifted/extended ALU and CMP lowering. -/
@[expose] def armShiftWidth? : Nat → Option RegWidth
  | 32 => some .W32
  | 64 => some .W64
  | _  => none

/-- Explicit GPR guard rejecting `.SP` (while `zr` guarantees `.XZR` is never selected). -/
@[expose] def armRegX? (r : Reg) : Option XReg := XRegOrSp.casesOn r some none

/-- Match binary bitvector `OpCode` into `ArmShiftAluOp`. -/
@[expose] def armShiftAluOfOpCode? {w : Nat}
    (c : OpCode [.bits w, .bits w] [.bits w]) : Option ArmShiftAluOp :=
  let n : Option ArmShiftAluOp := none
  let f1 {α : Type} (_ : α) := n; let f2 {α β : Type} (_ : α) (_ : β) := n
  let f3 {α β γ : Type} (_ : α) (_ : β) (_ : γ) := n
  @OpCode.casesOn (fun _ _ _ => Option ArmShiftAluOp) _ _ c
    f1 (fun _ => some .add) (fun _ => some .sub) f1 f1
    (fun _ => some .and) (fun _ => some .or) (fun _ => some .xor) f1 f2
    f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 (fun _ _ _ _ => n) f1 (fun _ _ _ => n)
    f2 f2 f2 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f2 f2 (fun _ _ _ => n)
    f2 f1 f2 f2 n n n f2 f1 f2 f3 f3 f2 f2 f1 f1 f1 f1 f1 f1 f1 f1
    (fun _ _ _ _ => n) f2 f2 f2 f2 f2 f2 f1 f1

/-- Build a shifted non-XZR `ShiftRegExpr` for operand `rb` shifted by `k`. -/
@[expose] def armShiftRegExpr (rw : RegWidth) (rb : XReg) (sh : ArmShiftOp) (k : Nat) :
    ShiftRegExpr rw :=
  { reg := zr rb rw, amount := Int64.ofNat k, shift := sh.toKraken }

/-- Emit the single Kraken `Instr` for `rd := ra <op> (rb <sh> #k)`. -/
@[expose] def armShiftedAluInstrI (op : ArmShiftAluOp) (rw : RegWidth)
    (rd ra rb : XReg) (sh : ArmShiftOp) (k : Nat) : Instr :=
  let src2 := armShiftRegExpr rw rb sh k
  let oper : Operation rw := ArmShiftAluOp.casesOn op
    (.ADD_s (zr rd rw) (zr ra rw) src2) (.SUB_s (zr rd rw) (zr ra rw) src2)
    (.AND_s (zr rd rw) (zr ra rw) src2) (.ORR_s (zr rd rw) (zr ra rw) src2)
    (.EOR_s (zr rd rw) (zr ra rw) src2)
  { operation_size := rw, operation := oper }

/-- Directive wrapper for `armShiftedAluInstrI`. -/
@[expose] def armShiftedAluDirI (op : ArmShiftAluOp) (rw : RegWidth)
    (rd ra rb : XReg) (sh : ArmShiftOp) (k : Nat) : Directive :=
  .instr (armShiftedAluInstrI op rw rd ra rb sh k)

/-- Lower a shifted-register ALU operation when `w ∈ {32, 64}`, `k < w`, and regs are GPRs. -/
@[expose] def armShiftedAluIns (w : Nat) (c : OpCode [.bits w, .bits w] [.bits w])
    (ra rb : Reg) (sh : ArmShiftOp) (k : Nat) (rd : Reg) : Option (List Instr) :=
  if !Nat.blt k w then none
  else
    Option.casesOn (armShiftWidth? w) none fun rw =>
      Option.casesOn (armShiftAluOfOpCode? c) none fun op =>
        Option.casesOn (armRegX? rd) none fun d =>
          Option.casesOn (armRegX? ra) none fun a =>
            Option.casesOn (armRegX? rb) none fun b =>
              some [armShiftedAluInstrI op rw d a b sh k]

/-- Pure shifted-register ALU selection entry point returning clean directives and `maskNone`. -/
@[expose] def armShiftedAlu? (w : Nat) (c : OpCode [.bits w, .bits w] [.bits w])
    (ra rb : Reg) (sh : ArmShiftOp) (k : Nat) (rd : Reg) :
    Option (List Directive × FlagMask) :=
  emitCleanPair ((armShiftedAluIns w c ra rb sh k rd).map (·, maskNone))

/-- Flag indicating 32-bit `armShiftedAlu?` zeroes upper 32 bits of `rd`. -/
@[expose] def armZeroUpper32ShiftedAlu : Bool := true

/-- Generic `AluShift` as the Arm64 barrel-shifter operation. -/
@[expose] def armAluShift (s : AluShift) : ArmShiftOp :=
  AluShift.casesOn s .lsl .lsr .asr

/-- `GprIsa.shiftAlu` adapter onto `armShiftedAlu?`. -/
@[expose] def armShiftAlu (w : Nat) (c : OpCode [.bits w, .bits w] [.bits w]) (ra rb : Reg)
    (sh : AluShift) (k : Nat) (rd : Reg) : Option (List Directive × FlagMask) :=
  armShiftedAlu? w c ra rb (armAluShift sh) k rd

/-! ## 2. Shifted-Register `CMP` (`SUBS_s`) -/

/-- Shared destination finalizer for NZCV-setting comparisons (`SUBS_s`/`SUBS_e`). -/
@[expose] def armCmpFinish (cmpIns : Instr) (cond : ArmCond)
    (dst : PDst Reg Empty ArmCond .bool) : Option (List Instr × FlagMask) :=
  PDst.casesOn (motive := fun _ _ => Option (List Instr × FlagMask)) dst
    (fun r => XRegOrSp.casesOn r (fun d => some ([cmpIns, armCset64I d cond], maskNZCV)) none)
    (fun _ => none)
    (fun c => if c == cond then some ([cmpIns], maskNZCV) else none)

/-- Emit `SUBS_s xzr/wzr, lhs, rhs, <sh> #k` (using `o.swap` when `lhsShift = true`). -/
@[expose] def armShiftedCmpInstrI (rw : RegWidth) (baseR shiftR : XReg) (sh : ArmShiftOp)
    (k : Nat) : Instr :=
  armIselInsI (.SUBS_s (xzr rw) (zr baseR rw) (armShiftRegExpr rw shiftR sh k))

/-- Lower shifted comparison `lhs <o> rhs` into `SUBS_s` (+ optional `CSET`) when `w ∈ {32, 64}`
and `k < w`. When `lhsShift = true`, compares `(ra <sh> #k)` against `rb` using `o.swap`; when
`lhsShift = false`, compares `ra` against `(rb <sh> #k)` using `o`. -/
@[expose] def armShiftedCmpIns (o : CmpOp) (w : Nat) (ra rb : Reg) (sh : ArmShiftOp) (k : Nat)
    (lhsShift : Bool) (dst : PDst Reg Empty ArmCond .bool) : Option (List Instr × FlagMask) :=
  if !Nat.blt k w then none
  else
    Option.casesOn (armShiftWidth? w) none fun rw =>
      Option.casesOn (armRegX? ra) none fun a =>
        Option.casesOn (armRegX? rb) none fun b =>
          let (baseR, shiftR, effOp) := if lhsShift then (b, a, o.swap) else (a, b, o)
          armCmpFinish (armShiftedCmpInstrI rw baseR shiftR sh k) (armCmpCond effOp) dst

/-- Pure shifted-register `CMP` selection entry point returning clean directives and `maskNZCV`. -/
@[expose] def armShiftedCmp? (o : CmpOp) (w : Nat) (ra rb : Reg) (sh : ArmShiftOp) (k : Nat)
    (lhsShift : Bool) (dst : PDst Reg Empty ArmCond .bool) :
    Option (List Directive × FlagMask) :=
  emitCleanPair (armShiftedCmpIns o w ra rb sh k lhsShift dst)

/-- `GprIsa.shiftCmp` adapter onto `armShiftedCmp?`. -/
@[expose] def armShiftCmp (o : CmpOp) (w : Nat) (ra rb : Reg) (sh : AluShift) (k : Nat)
    (lhsShift : Bool) (dst : PDst Reg Empty ArmCond .bool) : Option (List Directive × FlagMask) :=
  armShiftedCmp? o w ra rb (armAluShift sh) k lhsShift dst

/-- Operand-order flag-reuse oracle (`some (!lhsShift)`) for `armShiftedCmp?`. -/
@[expose] def armShiftedCmpFlagsOut (o : CmpOp) (w : Nat) (lhsShift : Bool)
    (dst : PDst Reg Empty ArmCond .bool) : Option Bool :=
  if !(w == 32 || w == 64) then none
  else
    let effOp := if lhsShift then o.swap else o
    PDst.casesOn (motive := fun _ _ => Option Bool) dst
      (fun r => XRegOrSp.casesOn r (fun _ => some (!lhsShift)) none)
      (fun _ => none)
      (fun cf => if cf == armCmpCond effOp then some (!lhsShift) else none)

/-! ## 3. Extended-Register ALU & `CMP` (`UXTB`..`SXTW`, Shift `0..4`) -/

/-- Supported AArch64 register-extension modes for `ADD_e`/`SUB_e`/`SUBS_e`. -/
inductive ArmExtType | uxtb | sxtb | uxth | sxth | uxtw | sxtw

/-- Map `ArmExtType` to Kraken's `ExtendType`. -/
@[expose] def ArmExtType.toKraken (e : ArmExtType) : ExtendType :=
  ArmExtType.casesOn e .UXTB .SXTB .UXTH .SXTH .UXTW .SXTW

/-- Source sub-word bit width (`8`, `16`, or `32`) read by `ArmExtType`. -/
@[expose] def ArmExtType.srcBits (e : ArmExtType) : Nat :=
  ArmExtType.casesOn e 8 8 16 16 32 32

/-- Whether `ArmExtType` sign-extends (true) or zero-extends (false) bits `0..<srcBits>`. -/
@[expose] def ArmExtType.isSigned (e : ArmExtType) : Bool :=
  ArmExtType.casesOn e false true false true false true

/-- Pure bitvector semantics of extending `vb : BitVec e.srcBits` to width `w` and shifting left
by `k ≤ 4`. -/
@[expose] def ArmExtType.eval {w : Nat} (e : ArmExtType) (vb : BitVec e.srcBits) (k : Nat) :
    BitVec w :=
  (if e.isSigned then vb.signExtend w else vb.zeroExtend w) <<< k

/-- Arithmetic opcodes supported by extended-register instruction selection (`add`, `sub`). -/
inductive ArmExtAluOp | add | sub

/-- Pure bitvector evaluation of `ArmExtAluOp` at width `w`. -/
@[expose] def ArmExtAluOp.eval {w : Nat} (op : ArmExtAluOp) (a b : BitVec w) : BitVec w :=
  ArmExtAluOp.casesOn op (a + b) (a - b)

/-- Match binary `OpCode` into `ArmExtAluOp`. -/
@[expose] def armExtAluOfOpCode? {w : Nat}
    (c : OpCode [.bits w, .bits w] [.bits w]) : Option ArmExtAluOp :=
  Option.casesOn (armShiftAluOfOpCode? c) none fun op =>
    ArmShiftAluOp.casesOn op (some .add) (some .sub) none none none

/-- Shift amount `0..4` encoded as `ExtendAmount`. -/
@[expose] def armExtShiftAmount? : Nat → Option ExtendAmount
  | 0 => some .E0 | 1 => some .E1 | 2 => some .E2 | 3 => some .E3 | 4 => some .E4
  | _ => none

/-- Build a 32-bit-source `ExtRegExpr` for `w_rb, <ext> #amt`. -/
@[expose] def armExtRegExpr (rb : XReg) (e : ArmExtType) (amt : ExtendAmount) : ExtRegExpr :=
  { reg := ⟨.W32, zr rb .W32⟩, ext := { type := e.toKraken, amount := amt } }

/-- Emit `ADD_e` or `SUB_e` instruction `rd := ra <op> (rb <e> #amt)`. -/
@[expose] def armExtAluInstrI (op : ArmExtAluOp) (rw : RegWidth) (rd ra rb : XReg)
    (e : ArmExtType) (amt : ExtendAmount) : Instr :=
  let src2 := ExtOrImmReg.ext (armExtRegExpr rb e amt)
  let oper : Operation rw := ArmExtAluOp.casesOn op
    (.ADD_e (.low (.reg rd) rw) (.low (.reg ra) rw) src2)
    (.SUB_e (.low (.reg rd) rw) (.low (.reg ra) rw) src2)
  { operation_size := rw, operation := oper }

/-- Directive wrapper for `armExtAluInstrI`. -/
@[expose] def armExtAluDirI (op : ArmExtAluOp) (rw : RegWidth) (rd ra rb : XReg)
    (e : ArmExtType) (amt : ExtendAmount) : Directive :=
  .instr (armExtAluInstrI op rw rd ra rb e amt)

/-- Lower an extended-register ALU op when `w ∈ {32, 64}`, `k ≤ 4`, and regs are GPRs. -/
@[expose] def armExtAluIns (w : Nat) (c : OpCode [.bits w, .bits w] [.bits w])
    (ra rb : Reg) (e : ArmExtType) (k : Nat) (rd : Reg) : Option (List Instr) :=
  Option.casesOn (armShiftWidth? w) none fun rw =>
    Option.casesOn (armExtAluOfOpCode? c) none fun op =>
      Option.casesOn (armExtShiftAmount? k) none fun amt =>
        Option.casesOn (armRegX? rd) none fun d =>
          Option.casesOn (armRegX? ra) none fun a =>
            Option.casesOn (armRegX? rb) none fun b =>
              some [armExtAluInstrI op rw d a b e amt]

/-- Pure extended-register ALU selection returning clean directives and `maskNone`. -/
@[expose] def armExtAlu? (w : Nat) (c : OpCode [.bits w, .bits w] [.bits w])
    (ra rb : Reg) (e : ArmExtType) (k : Nat) (rd : Reg) :
    Option (List Directive × FlagMask) :=
  emitCleanPair ((armExtAluIns w c ra rb e k rd).map (·, maskNone))

/-- Flag indicating 32-bit `armExtAlu?` zeroes upper 32 bits of `rd`. -/
@[expose] def armZeroUpper32ExtAlu : Bool := true

/-- Emit `SUBS_e xzr/wzr, baseR, extR, <e> #amt`. -/
@[expose] def armExtCmpInstrI (rw : RegWidth) (baseR extR : XReg) (e : ArmExtType)
    (amt : ExtendAmount) : Instr :=
  armIselInsI (.SUBS_e (xzr rw) (.low (.reg baseR) rw) (.ext (armExtRegExpr extR e amt)))

/-- Lower extended-register comparison into `SUBS_e` (+ optional `CSET`) when `w ∈ {32, 64}`
and `k ≤ 4`. When `lhsExt = true`, compares `(ra <e> #k)` against `rb` using `o.swap`. -/
@[expose] def armExtCmpIns (o : CmpOp) (w : Nat) (ra rb : Reg) (e : ArmExtType) (k : Nat)
    (lhsExt : Bool) (dst : PDst Reg Empty ArmCond .bool) : Option (List Instr × FlagMask) :=
  Option.casesOn (armShiftWidth? w) none fun rw =>
    Option.casesOn (armExtShiftAmount? k) none fun amt =>
      Option.casesOn (armRegX? ra) none fun a =>
        Option.casesOn (armRegX? rb) none fun b =>
          let (baseR, extR, effOp) := if lhsExt then (b, a, o.swap) else (a, b, o)
          armCmpFinish (armExtCmpInstrI rw baseR extR e amt) (armCmpCond effOp) dst

/-- Pure extended-register `CMP` selection returning clean directives and `maskNZCV`. -/
@[expose]
def armExtCmp? (o : CmpOp) (w : Nat) (ra rb : Reg) (e : ArmExtType) (k : Nat)
    (lhsExt : Bool) (dst : PDst Reg Empty ArmCond .bool) :
    Option (List Directive × FlagMask) :=
  emitCleanPair (armExtCmpIns o w ra rb e k lhsExt dst)

/-- Operand-order flag-reuse oracle (`some (!lhsExt)`) for `armExtCmp?`. -/
@[expose]
def armExtCmpFlagsOut (o : CmpOp) (w : Nat) (lhsExt : Bool)
    (dst : PDst Reg Empty ArmCond .bool) : Option Bool :=
  armShiftedCmpFlagsOut o w lhsExt dst

end LeanQbe.T.Arm64
