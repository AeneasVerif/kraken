module

public import LeanQbe.T.Arm64.IselShift

/-!
# Arm64 Extended Ops Instruction Selection (`IselExtOps`)

Standalone verified AArch64 instruction selection for `A3-EXT`:
1. Dynamic conditional increment / invert / select (`CINC`, `CINV`, `CSINC`, `CSINV`) —
   `select pc (rb + 1) ra`, `select pc ra (rb + 1)`, `select pc (~rb) ra`, `select pc ra (~rb)`
   at widths `[8, 16, 32, 64]`, with 32-bit upper-half zeroing (`armZeroUpper32SelectExt = true`),
   supporting `.imm`, `.flag`, and `.gpr` boolean conditions (mirroring `selectNeg?`).
2. Inverted-operand bitwise ops (`BIC`, `ORN`, `EON`) — `ra &&& ~~~(rb <sh> #k)`,
   `ra ||| ~~~(rb <sh> #k)`, `ra ^^^ ~~~(rb <sh> #k)` (both unshifted and shifted at `{32, 64}`,
   with 32-bit upper-half zeroing).
3. Shifted compare / test:
   * Shifted `TST` (`ANDS_s xzr/wzr, base, shift, <sh> #k`) for `(lhs &&& rhs) ==/!= 0`
   * Shifted & negated `CMN` (`ADDS_s xzr/wzr, base, shift, <sh> #k` and `ADDS_e xzr/wzr, rx, #c`)
     for sum-against-zero `(lhs + rhs) <o> 0` and negated-operand `lhs <o> (-rhs)`.

Kept free of `*Lemmas*` and `Arm64.Isel` imports so `Arm64.Isel` / `Target` / `Rega` can wire
these hooks cleanly without import cycles.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

open LeanQbe.T

/-! ## 1. Dynamic Conditional Increment / Invert / Select (`CINC`/`CINV`/`CSINC`/`CSINV`) -/

/-- Transform applied to the second operand of `CSINC` (`rm + 1`) or `CSINV` (`~~~rm`). -/
inductive ArmCondSelExtOp where
  | inc
  | inv
  deriving DecidableEq, Repr, BEq

/-- Pure bitvector semantics of `ArmCondSelExtOp` at width `n`. -/
@[expose]
def ArmCondSelExtOp.eval {n : Nat} : ArmCondSelExtOp → BitVec n → BitVec n
  | .inc, v => v + 1#n
  | .inv, v => ~~~v

/-- Accepted operand widths (`[8, 16, 32, 64]`) for `armSelectExt?`. -/
@[expose]
def armSelectExtWidthOk (n : Nat) : Bool :=
  [8, 16, 32, 64].contains n

/-- Emit `CSINC` or `CSINV`: `rd := if cond then rx else op(ry)`. -/
@[expose]
def armSelectExtInstrI (op : ArmCondSelExtOp) (rw : RegWidth) (d x y : XReg)
    (cond : ArmCond) : Instr :=
  match op with
  | .inc => armIselInsI (.CSINC (zr d rw) (zr x rw) (zr y rw) cond.toKraken)
  | .inv => armIselInsI (.CSINV (zr d rw) (zr x rw) (zr y rw) cond.toKraken)

/-- Emit constant-true fallback for `armSelectExtIns`: `ADD_e wd, wy, #1` or `ORN_s wd, wzr, wy`. -/
@[expose]
def armSelectExtConstTrueInstrI (op : ArmCondSelExtOp) (rw : RegWidth) (d y : XReg) : Instr :=
  match op with
  | .inc =>
      armIselInsI (.ADD_e (.low (.reg d) rw) (.low (.reg y) rw)
        (.imm { imm := .int64 1, shift := .S0 }))
  | .inv => armIselInsI (.ORN_s (zr d rw) (xzr rw) (sh y))

/-- Lower dynamic `select pc (op rb) ra` (`opFirst = true`) or `select pc ra (op rb)`
(`opFirst = false`) using `CSINC`/`CSINV` (`CINC`/`CINV` when `ra = rb`) at `[8, 16, 32, 64]`. -/
@[expose]
def armSelectExtIns (op : ArmCondSelExtOp) (n : Nat) (pc : PArg Reg Empty ArmCond .bool)
    (ra rb : Reg) (opFirst : Bool) (rd : Reg) : Option (List Instr × FlagMask) :=
  if !armSelectExtWidthOk n then none
  else
    match armRegX? ra, armRegX? rb, armRegX? rd with
    | some x, some y, some d =>
      let rw := armWidthOf n
      match pc with
      | .imm b =>
        if (if b then opFirst else !opFirst) then
          some ([armSelectExtConstTrueInstrI op rw d y], maskNone)
        else
          some ([armIselInsI (.ORR_s (zr d rw) (xzr rw) (sh x))], maskNone)
      | .flag cond =>
        let c := if opFirst then armNegCond cond else cond
        some ([armSelectExtInstrI op rw d x y c], maskNone)
      | .gpr (.reg rc) =>
        let c := if opFirst then armNegCond .ne else .ne
        some ([armIselInsI (.ANDS_i (xzr .W32) (zr rc .W32) (.int64 1)),
          armSelectExtInstrI op rw d x y c], maskNZCV)
      | .gpr .SP | .vec _ => none
    | _, _, _ => none

/-- Clean-directive entry point for dynamic `CSINC`/`CSINV` (`CINC`/`CINV` when `ra = rb`). -/
@[expose]
def armSelectExt? (op : ArmCondSelExtOp) (n : Nat) (pc : PArg Reg Empty ArmCond .bool)
    (ra rb : Reg) (opFirst : Bool) (rd : Reg) : Option (List Directive × FlagMask) :=
  emitCleanPair (armSelectExtIns op n pc ra rb opFirst rd)

/-- `CSINC` hook matching `Target.lean` `selectNeg?`-style signature (`ra` vs `rb + 1`). -/
@[expose]
def armSelectInc? (n : Nat) (pc : PArg Reg Empty ArmCond .bool) (ra rb : Reg)
    (incFirst : Bool) (rd : Reg) : Option (List Directive × FlagMask) :=
  armSelectExt? .inc n pc ra rb incFirst rd

/-- `CSINV` hook matching `Target.lean` `selectNeg?`-style signature (`ra` vs `~~~rb`). -/
@[expose]
def armSelectInv? (n : Nat) (pc : PArg Reg Empty ArmCond .bool) (ra rb : Reg)
    (invFirst : Bool) (rd : Reg) : Option (List Directive × FlagMask) :=
  armSelectExt? .inv n pc ra rb invFirst rd

/-- `CINC` specialization (`ra = rb = rx`), matching `GprIsa.selectNeg?` signature 1-for-1. -/
@[expose]
def armCinc? (n : Nat) (pc : PArg Reg Empty ArmCond .bool) (rx : Reg)
    (incFirst : Bool) (rd : Reg) : Option (List Directive × FlagMask) :=
  armSelectExt? .inc n pc rx rx incFirst rd

/-- `CINV` specialization (`ra = rb = rx`), matching `GprIsa.selectNeg?` signature 1-for-1. -/
@[expose]
def armCinv? (n : Nat) (pc : PArg Reg Empty ArmCond .bool) (rx : Reg)
    (invFirst : Bool) (rd : Reg) : Option (List Directive × FlagMask) :=
  armSelectExt? .inv n pc rx rx invFirst rd

/-- Flag indicating 32-bit `armSelectExt?` zeroes upper 32 bits of `rd`. -/
@[expose]
def armZeroUpper32SelectExt : Bool := true

/-! ## 2. Inverted-Operand Bitwise Ops (`BIC`, `ORN`, `EON`) -/

/-- Supported inverted-second-operand bitwise AArch64 operations. -/
inductive ArmInvBitwiseOp where
  | bic
  | orn
  | eon
  deriving DecidableEq, Repr, BEq

/-- Pure bitvector semantics of `ArmInvBitwiseOp` at width `w`. -/
@[expose]
def ArmInvBitwiseOp.eval {w : Nat} : ArmInvBitwiseOp → BitVec w → BitVec w → BitVec w
  | .bic, a, b => a &&& ~~~b
  | .orn, a, b => a ||| ~~~b
  | .eon, a, b => a ^^^ ~~~b

/-- Match binary bitwise `OpCode` (`and`/`or`/`xor`) into `ArmInvBitwiseOp`. -/
@[expose]
def armInvBitwiseOfOpCode? :
    {w : Nat} → OpCode [.bits w, .bits w] [.bits w] → Option ArmInvBitwiseOp
  | _, .and _ => some .bic
  | _, .or  _ => some .orn
  | _, .xor _ => some .eon
  | _, _      => none

/-- Emit single Kraken `Instr` for `rd := ra <op> ~~~(rb <sh> #k)`. -/
@[expose]
def armInvBitwiseInstrI (op : ArmInvBitwiseOp) (rw : RegWidth)
    (rd ra rb : XReg) (sh : ArmShiftOp) (k : Nat) : Instr :=
  let src2 := armShiftRegExpr rw rb sh k
  let oper : Operation rw :=
    match op with
    | .bic => .BIC_s (zr rd rw) (zr ra rw) src2
    | .orn => .ORN_s (zr rd rw) (zr ra rw) src2
    | .eon => .EON_s (zr rd rw) (zr ra rw) src2
  { operation_size := rw, operation := oper }

/-- Directive wrapper for `armInvBitwiseInstrI`. -/
@[expose]
def armInvBitwiseDirI (op : ArmInvBitwiseOp) (rw : RegWidth)
    (rd ra rb : XReg) (sh : ArmShiftOp) (k : Nat) : Directive :=
  .instr (armInvBitwiseInstrI op rw rd ra rb sh k)

/-- Lower `ra <op> ~~~(rb <sh> #k)` when `w ∈ {32, 64}`, `k < w`, and regs are GPRs. -/
@[expose]
def armShiftedInvBitwiseIns (w : Nat) (c : OpCode [.bits w, .bits w] [.bits w])
    (ra rb : Reg) (sh : ArmShiftOp) (k : Nat) (rd : Reg) : Option (List Instr) :=
  if !Nat.blt k w then none
  else
    match armShiftWidth? w, armInvBitwiseOfOpCode? c,
        armRegX? rd, armRegX? ra, armRegX? rb with
    | some rw, some op, some d, some a, some b =>
        some [armInvBitwiseInstrI op rw d a b sh k]
    | _, _, _, _, _ => none

/-- Clean-directive entry point for shifted `BIC`/`ORN`/`EON` (`maskNone`). -/
@[expose]
def armShiftedInvBitwise? (w : Nat) (c : OpCode [.bits w, .bits w] [.bits w])
    (ra rb : Reg) (sh : ArmShiftOp) (k : Nat) (rd : Reg) :
    Option (List Directive × FlagMask) :=
  emitCleanPair ((armShiftedInvBitwiseIns w c ra rb sh k rd).map (·, maskNone))

/-- `AluShift` adapter onto `armShiftedInvBitwise?`. -/
@[expose]
def armShiftInvBitwise (w : Nat) (c : OpCode [.bits w, .bits w] [.bits w])
    (ra rb : Reg) (sh : AluShift) (k : Nat) (rd : Reg) :
    Option (List Directive × FlagMask) :=
  armShiftedInvBitwise? w c ra rb (armAluShift sh) k rd

/-- Unshifted `BIC`/`ORN`/`EON` (`k = 0`) for `w ∈ {32, 64}`. -/
@[expose]
def armInvBitwise? (w : Nat) (c : OpCode [.bits w, .bits w] [.bits w])
    (ra rb rd : Reg) : Option (List Directive × FlagMask) :=
  armShiftedInvBitwise? w c ra rb .lsl 0 rd

/-- Flag indicating 32-bit `armShiftedInvBitwise?` / `armInvBitwise?` zeroes upper 32 bits. -/
@[expose]
def armZeroUpper32InvBitwise : Bool := true

/-! ## 3. Shifted `TST` (`ANDS_s`) & Shifted / Negated `CMN` (`ADDS_s` / `ADDS_e`) -/

/-- Emit `ANDS_s xzr/wzr, baseR, shiftR, <sh> #k` (`TST`). -/
@[expose]
def armShiftedTestInstrI (rw : RegWidth) (baseR shiftR : XReg)
    (sh : ArmShiftOp) (k : Nat) : Instr :=
  armIselInsI (.ANDS_s (xzr rw) (zr baseR rw) (armShiftRegExpr rw shiftR sh k))

/-- Lower shifted bit-test `(lhs &&& rhs) ==/!= 0` (`neg = false` -> `== 0`, `true` -> `!= 0`)
via `ANDS_s` (+ optional `CSET`) when `w ∈ {32, 64}` and `k < w`. -/
@[expose]
def armShiftedTestIns (neg : Bool) (w : Nat) (ra rb : Reg) (sh : ArmShiftOp) (k : Nat)
    (lhsShift : Bool) (dst : PDst Reg Empty ArmCond .bool) : Option (List Instr × FlagMask) :=
  if !Nat.blt k w then none
  else
    match armShiftWidth? w, armRegX? ra, armRegX? rb with
    | some rw, some a, some b =>
      let (baseR, shiftR) := if lhsShift then (b, a) else (a, b)
      let wantCond : ArmCond := if neg then .ne else .eq
      armCmpFinish (armShiftedTestInstrI rw baseR shiftR sh k) wantCond dst
    | _, _, _ => none

/-- Clean-directive entry point for shifted `TST` (`ANDS_s`), returning `maskNZCV`. -/
@[expose]
def armShiftedTest? (neg : Bool) (w : Nat) (ra rb : Reg) (sh : ArmShiftOp) (k : Nat)
    (lhsShift : Bool) (dst : PDst Reg Empty ArmCond .bool) :
    Option (List Directive × FlagMask) :=
  emitCleanPair (armShiftedTestIns neg w ra rb sh k lhsShift dst)

/-- `AluShift` adapter onto `armShiftedTest?`. -/
@[expose]
def armShiftTest (neg : Bool) (w : Nat) (ra rb : Reg) (sh : AluShift) (k : Nat)
    (lhsShift : Bool) (dst : PDst Reg Empty ArmCond .bool) :
    Option (List Directive × FlagMask) :=
  armShiftedTest? neg w ra rb (armAluShift sh) k lhsShift dst

/-- Condition oracle for shifted `TST`: `Z`-flag condition (`eq`/`ne`) matching the test. -/
@[expose]
def armShiftedTestCondOut (neg : Bool) (w : Nat) (dst : PDst Reg Empty ArmCond .bool) :
    Option ArmCond :=
  if !(w == 32 || w == 64) then none
  else
    let wantCond : ArmCond := if neg then .ne else .eq
    match dst with
    | .gpr (.reg _) => some wantCond
    | .flag cf => if cf == wantCond then some wantCond else none
    | .gpr .SP | .vec _ => none

/-- Condition code after `ADDS` representing `(a + b) <o> 0#w` exactly (`==`, `!=`, `<=u`,
`>u`, `<s`, `>=s` via `Z`/`N`). -/
@[expose]
def armCmnZeroCond? : CmpOp → Option ArmCond
  | .eq | .ule => some .eq
  | .ne | .ugt => some .ne
  | .slt => some .mi
  | .sge => some .pl
  | _ => none

/-- Emit `ADDS_s xzr/wzr, baseR, shiftR, <sh> #k` (`CMN` shifted). -/
@[expose]
def armShiftedCmnInstrI (rw : RegWidth) (baseR shiftR : XReg)
    (sh : ArmShiftOp) (k : Nat) : Instr :=
  armIselInsI (.ADDS_s (xzr rw) (zr baseR rw) (armShiftRegExpr rw shiftR sh k))

/-- Lower `(lhs + rhs) <o> 0#w` where one operand is shifted via `CMN` (`ADDS_s`) when
`w ∈ {32, 64}`, `k < w`, and `armCmnZeroCond? o = some cond`. -/
@[expose]
def armShiftedCmnZeroIns (o : CmpOp) (w : Nat) (ra rb : Reg) (sh : ArmShiftOp) (k : Nat)
    (lhsShift : Bool) (dst : PDst Reg Empty ArmCond .bool) : Option (List Instr × FlagMask) :=
  if !Nat.blt k w then none
  else
    match armShiftWidth? w, armCmnZeroCond? o, armRegX? ra, armRegX? rb with
    | some rw, some cond, some a, some b =>
      let (baseR, shiftR) := if lhsShift then (b, a) else (a, b)
      armCmpFinish (armShiftedCmnInstrI rw baseR shiftR sh k) cond dst
    | _, _, _, _ => none

/-- Clean-directive entry point for shifted `CMN` sum-against-zero compare. -/
@[expose]
def armShiftedCmnZero? (o : CmpOp) (w : Nat) (ra rb : Reg) (sh : ArmShiftOp) (k : Nat)
    (lhsShift : Bool) (dst : PDst Reg Empty ArmCond .bool) :
    Option (List Directive × FlagMask) :=
  emitCleanPair (armShiftedCmnZeroIns o w ra rb sh k lhsShift dst)

/-- `AluShift` adapter onto `armShiftedCmnZero?`. -/
@[expose]
def armShiftCmnZero (o : CmpOp) (w : Nat) (ra rb : Reg) (sh : AluShift) (k : Nat)
    (lhsShift : Bool) (dst : PDst Reg Empty ArmCond .bool) :
    Option (List Directive × FlagMask) :=
  armShiftedCmnZero? o w ra rb (armAluShift sh) k lhsShift dst

/-- Lower negated-operand compare `lhs <o> rhs` via `CMN` (`ADDS_s`):
* `lhsShiftNeg = false`: `ra <o> -(rb <sh> #k)`
* `lhsShiftNeg = true`:  `-(ra <sh> #k) <o> rb` (compares `rb <o.swap> -(ra <sh> #k)`).
Exact unconditionally for `o ∈ {.eq, .ne}`, and for all `o` when the shifted value is
neither `0` nor `intMin w`. -/
@[expose]
def armShiftedCmnNegIns (o : CmpOp) (w : Nat) (ra rb : Reg) (sh : ArmShiftOp) (k : Nat)
    (lhsShiftNeg : Bool) (dst : PDst Reg Empty ArmCond .bool) : Option (List Instr × FlagMask) :=
  if !Nat.blt k w then none
  else
    match armShiftWidth? w, armRegX? ra, armRegX? rb with
    | some rw, some a, some b =>
      let (baseR, shiftR, effOp) := if lhsShiftNeg then (b, a, o.swap) else (a, b, o)
      armCmpFinish (armShiftedCmnInstrI rw baseR shiftR sh k) (armCmpCond effOp) dst
    | _, _, _ => none

/-- Clean-directive entry point for shifted negated-operand `CMN`. -/
@[expose]
def armShiftedCmnNeg? (o : CmpOp) (w : Nat) (ra rb : Reg) (sh : ArmShiftOp) (k : Nat)
    (lhsShiftNeg : Bool) (dst : PDst Reg Empty ArmCond .bool) :
    Option (List Directive × FlagMask) :=
  emitCleanPair (armShiftedCmnNegIns o w ra rb sh k lhsShiftNeg dst)

/-- Unshifted negated-operand `CMN` (`k = 0`) for `ra <o> -rb` / `-ra <o> rb`. -/
@[expose]
def armCmnNeg? (o : CmpOp) (w : Nat) (ra rb : Reg) (lhsNeg : Bool)
    (dst : PDst Reg Empty ArmCond .bool) : Option (List Directive × FlagMask) :=
  armShiftedCmnNeg? o w ra rb .lsl 0 lhsNeg dst

/-- Operand-order flag-reuse oracle (`some (!lhsShiftNeg)`) for `armShiftedCmnNeg?`. -/
@[expose]
def armShiftedCmnNegFlagsOut (o : CmpOp) (w : Nat) (lhsShiftNeg : Bool)
    (dst : PDst Reg Empty ArmCond .bool) : Option Bool :=
  armShiftedCmpFlagsOut o w lhsShiftNeg dst

/-- Emit `ADDS_e xzr/wzr, rx, #imm` (`CMN` immediate). -/
@[expose]
def armCmnImmInstrI (rw : RegWidth) (rx : XReg) (ei : ExtOrImmReg) : Instr :=
  armIselInsI (.ADDS_e (xzr rw) (.low (.reg rx) rw) ei)

/-- Lower `(ra + c) <o> 0#w` for 12-bit `c` (`armImm12? c = some ei`) via `CMN` (`ADDS_e`). -/
@[expose]
def armCmnImmZeroIns (o : CmpOp) (w : Nat) (ra : Reg) (c : BitVec w)
    (dst : PDst Reg Empty ArmCond .bool) : Option (List Instr × FlagMask) :=
  match armShiftWidth? w, armCmnZeroCond? o, armRegX? ra, armImm12? c with
  | some rw, some cond, some a, some ei => armCmpFinish (armCmnImmInstrI rw a ei) cond dst
  | _, _, _, _ => none

/-- Clean-directive entry point for immediate `CMN` sum-against-zero compare. -/
@[expose]
def armCmnImmZero? (o : CmpOp) (w : Nat) (ra : Reg) (c : BitVec w)
    (dst : PDst Reg Empty ArmCond .bool) : Option (List Directive × FlagMask) :=
  emitCleanPair (armCmnImmZeroIns o w ra c dst)

/-- Lower `ra <o> (-c)` (or `(-c) <o> ra` when `immFirst = true`) for 12-bit `c` via `CMN`
(`ADDS_e`). Exact unconditionally for `o ∈ {.eq, .ne}` and for all `o` when `c ≠ 0#w`. -/
@[expose]
def armCmnImmNegIns (o : CmpOp) (w : Nat) (ra : Reg) (c : BitVec w) (immFirst : Bool)
    (dst : PDst Reg Empty ArmCond .bool) : Option (List Instr × FlagMask) :=
  match armShiftWidth? w, armRegX? ra, armImm12? c with
  | some rw, some a, some ei =>
    let effOp := if immFirst then o.swap else o
    armCmpFinish (armCmnImmInstrI rw a ei) (armCmpCond effOp) dst
  | _, _, _ => none

/-- Clean-directive entry point for immediate `CMN` negated-operand compare. -/
@[expose]
def armCmnImmNeg? (o : CmpOp) (w : Nat) (ra : Reg) (c : BitVec w) (immFirst : Bool)
    (dst : PDst Reg Empty ArmCond .bool) : Option (List Directive × FlagMask) :=
  emitCleanPair (armCmnImmNegIns o w ra c immFirst dst)

end LeanQbe.T.Arm64
