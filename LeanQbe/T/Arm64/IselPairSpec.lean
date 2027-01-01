/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.AArch64.Syntax

/-!
# AArch64 Post-ISel Adjacent `STR`/`LDR` → `STP`/`LDP` Pairing Pass (`IselPairSpec`)

Pure syntax peephole over `List Directive` (`Kraken.Directive Instr ConstExpr`) combining:
1. Adjacent `2 -> 1` unindexed base+offset `STR`/`LDR` instructions (`.W64` `X` and `.W32` `W`,
   with `Xn` or `SP` bases) into `.STP`/`.LDP`.
2. Three-instruction `3 -> 2` peepholes (`pairStep3?`):
   - Indexed `STR`/`LDR t1, [rb, ri, lsl/uxtw #k]; ADD X16, rb, ri, lsl/uxtw #k;
     STR/LDR t2, [X16, #±sc]` into `[ADD X16, rb, ri, lsl/uxtw #k, STP/LDP t1, t2, [X16, #loOff]]`.
   - Adjacent `STR` pair separated by a non-conflicting 1-instruction constant materialization
     (`MOVZ`/`MOVN`/`ORR_i` into `.W64` `Xd`), hoisted ahead of the fused `STP`.
   - Adjacent `LDR` pair separated by 1 non-conflicting unindexed `LDR`, or adjacent `STR` pair
     separated by 1 disjoint same-base unindexed `STR`, hoisted ahead of the fused `LDP`/`STP`.
   - `ADD rd, rb, #imm; STR/LDR t1, [rd]; STR/LDR t2, [rb, #o3]` (`rd ≠ rb`) into
     `[ADD rd, rb, #imm, STP/LDP t1, t2, [rb, #lo]]`, rebasing the first access to `[rb, #imm]`.

Constraints enforced symmetrically with `Arm64.Asm.Encode.resolvePairOffset` and AArch64 hardware
semantics:
- Unindexed immediate address offset
  `{ base := b, off := .imm { imm := .int64 off, index := none } }`.
- Offset alignment and signed 7-bit scaled range:
  - `.W64`: scale `8`, offset in `[-512, 504]`, `off % 8 = 0`.
  - `.W32`: scale `4`, offset in `[-256, 252]`, `off % 4 = 0`.
- Reordered pairs (`[base, #lo + sc]` followed by `[base, #lo]`) are combined into `STP`/`LDP`
  at `#lo` with swapped transfer registers.
- `LDP` destination hazard guards: distinct destination registers (`dst1 ≠ dst2`, rejecting
  UNPREDICTABLE `ldp x, x` / `ldp xzr, xzr`) and first load does not overwrite the base register
  (`dst1 ≠ base`).
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false

@[expose] public section

namespace LeanQbe.T.Arm64

open Kraken.AArch64

/-- Byte scale of a register-width memory access (`4` for `.W32`, `8` for `.W64`). -/
def regWidthScale (w : RegWidth) : Int := RegWidth.casesOn w 4 8

/-- Signed 7-bit scaled-offset check matching `Arm64.Asm.Encode.resolvePairOffset`. -/
def pairOffsetOk (w : RegWidth) (off : Int) : Bool :=
  let sc := regWidthScale w
  decide (off % sc = 0) && decide (-64 * sc ≤ off) && decide (off ≤ 63 * sc)

/-- Extract `Int64` from `.int64 v` (kernel-reducible helper). -/
def constInt64? (e : ConstExpr) : Option Int64 :=
  ConstExpr.casesOn e (fun _ => none) some none (fun _ _ => none) (fun _ _ => none)
    (fun _ => none) (fun _ => none)

/-- Extract `Option XReg` from a `RegOrZr` (`none` for `XZR`/`WZR`). -/
def regOrZrXReg? {w : RegWidth} (r : RegOrZr w) : Option XReg :=
  RegOrZr.casesOn (motive := fun _ _ => Option XReg) r fun x _ => XRegOrXzr.casesOn x some none

/-- Extract optional `XReg` destination from a `RegOrSp`, rejecting `SP` writes (`none`). -/
def regOrSpNonSpDst? {w : RegWidth} (r : RegOrSp w) : Option XReg :=
  RegOrSp.casesOn (motive := fun _ _ => Option XReg) r fun b _ => XRegOrSp.casesOn b some none

/-- Dispatch on equal `RegWidth`s for two `RegOrZr` operands without generating a `match_` aux. -/
def sameWidthOrZr {α : Type} (w1 w2 : RegWidth) (r1 : RegOrZr w1) (r2 : RegOrZr w2) (fb : α)
    (f : (w : RegWidth) → RegOrZr w → RegOrZr w → α) : α :=
  RegWidth.casesOn (motive := fun w1 => RegOrZr w1 → α) w1
    (fun r1 => RegWidth.casesOn (motive := fun w2 => RegOrZr w2 → α) w2 (f .W32 r1)
      (fun _ => fb) r2)
    (fun r1 => RegWidth.casesOn (motive := fun w2 => RegOrZr w2 → α) w2 (fun _ => fb)
      (f .W64 r1) r2) r1

/-- Extract `(base, off)` when `a` is an unindexed `Int64`-offset immediate memory operand. -/
def unindexedImm? (a : AddrExpr) : Option (RegOrSp .W64 × Int64) :=
  AddrOff.casesOn a.off
    (fun im => Option.casesOn (constInt64? im.imm) none fun off =>
      Option.casesOn im.index (some (a.base, off)) (fun _ => none))
    (fun _ => none)

/-- Construct an unindexed `Int64`-offset immediate memory operand `[base, #off]`. -/
def mkUnindexedImm (base : RegOrSp .W64) (off : Int64) : AddrExpr :=
  { base := base, off := .imm { imm := .int64 off, index := none } }

/-- Check if two offsets at width `w` are adjacent and fit `STP`/`LDP`, returning `(lo, inOrder)`.
When `inOrder = true`, `off2 = off1 + sc`; when `false`, `off1 = off2 + sc`. -/
def pairOffsets? (w : RegWidth) (off1 off2 : Int64) : Option (Int64 × Bool) :=
  let sc := regWidthScale w
  let o1 := off1.toInt
  let o2 := off2.toInt
  if o2 = o1 + sc ∧ pairOffsetOk w o1 = true then some (off1, true)
  else if o1 = o2 + sc ∧ pairOffsetOk w o2 = true then some (off2, false)
  else none

/-- Return `true` when writing `dst` clobbers the 64-bit base register `base`. -/
def regOrZrConflictsBase {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64) : Bool :=
  RegOrZr.casesOn (motive := fun _ _ => Bool) dst fun rx _ =>
    XRegOrXzr.casesOn rx (fun x =>
      RegOrSp.casesOn (motive := fun _ _ => Bool) base fun rb _ =>
        XRegOrSp.casesOn rb (fun y => decide (x = y)) false) false

/-- Return `true` when two `RegOrZr` operands (possibly different widths) write the same GP reg. -/
def regOrZrConflictsReg {w1 w2 : RegWidth} (r1 : RegOrZr w1) (r2 : RegOrZr w2) : Bool :=
  RegOrZr.casesOn (motive := fun _ _ => Bool) r1 fun rx1 _ =>
    XRegOrXzr.casesOn rx1 (fun x =>
      RegOrZr.casesOn (motive := fun _ _ => Bool) r2 fun rx2 _ =>
        XRegOrXzr.casesOn rx2 (fun y => decide (x = y)) false) false

/-- Return `true` when two same-width `RegOrZr` operands name the same register (or both `XZR`). -/
def sameRegOrZr {w : RegWidth} (r1 r2 : RegOrZr w) : Bool := decide (r1 = r2)

/-- Return `true` when `[o1, o1 + s1)` and `[o2, o2 + s2)` are disjoint mod `2^64`. -/
def offDisjointBytes (o1 : Int64) (s1 : Nat) (o2 : Int64) (s2 : Nat) : Bool :=
  let diff := (o2.toBitVec - o1.toBitVec).toNat
  decide (s1 ≤ diff ∧ diff + s2 ≤ 2 ^ 64)

/-- Return `true` when `[o1, o1 + bytes w1)` and `[o2, o2 + bytes w2)` are disjoint mod `2^64`. -/
def offDisjoint (o1 : Int64) (w1 : RegWidth) (o2 : Int64) (w2 : RegWidth) : Bool :=
  offDisjointBytes o1 (regWidthScale w1).toNat o2 (regWidthScale w2).toNat

/-- Normalized view of a pairable base+offset `STR` or `LDR` directive. -/
inductive PairCand where
  | store (w : RegWidth) (src : RegOrZr w) (base : RegOrSp .W64) (off : Int64)
  | load (w : RegWidth) (dst : RegOrZr w) (base : RegOrSp .W64) (off : Int64)

/-- Reconstruct the original `Directive` represented by a `PairCand`. -/
def PairCand.toDir (c : PairCand) : Directive :=
  PairCand.casesOn c
    (fun w src base off => .instr ⟨w, .STR src (mkUnindexedImm base off)⟩)
    (fun w dst base off => .instr ⟨w, .LDR dst (.addr (mkUnindexedImm base off))⟩)

/-- Extract a `PairCand` when `d` is an unindexed base+`Int64`-offset `STR` or `LDR`. -/
def pairCand? (d : Directive) : Option PairCand :=
  Kraken.Directive.casesOn d
    (fun ins =>
      let n : Option PairCand := none
      let f1 {α : Type} (_ : α) := n; let f2 {α β : Type} (_ : α) (_ : β) := n
      let f3 {α β γ : Type} (_ : α) (_ : β) (_ : γ) := n
      let f4 {α β γ δ : Type} (_ : α) (_ : β) (_ : γ) (_ : δ) := n
      @Operation.casesOn (fun _ _ => Option PairCand) ins.operation_size ins.operation
        (fun {w} r src => AddrOrLit.casesOn src
          (fun a => match unindexedImm? a with | some (b, o) => some (.load w r b o) | none => n)
          (fun _ => n))
        (fun {w} s a =>
          match unindexedImm? a with | some (b, o) => some (.store w s b o) | none => n)
        f2 f2 f3 f3 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f3
        f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f4 f4 f3 f3 f4 f4 f4 f4
        f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f4 f4 f4 f2 f2 f2 f2 f2 f2 f4
        f3 f3 f3 f3 f3 f3 f3 f4 f4 f4 f4 f4 f4 f4 f4 f2 f2 f1 f2 f1 f1 f1 f1 f2 f2 f3 f3
        n f2 f1 f1 n)
    (fun _ => none) (fun _ => none) (fun _ _ => none)
    (fun _ _ => none) (fun _ => none) (fun _ => none)

/-- Try to fuse two adjacent `STR` candidates into one `STP` directive. -/
def pairStoreAux? (w : RegWidth) (s1 : RegOrZr w) (b1 : RegOrSp .W64) (o1 : Int64)
    (s2 : RegOrZr w) (b2 : RegOrSp .W64) (o2 : Int64) : Option Directive :=
  if b1 = b2 then
    Option.casesOn (pairOffsets? w o1 o2) none fun p =>
      let t1 := if p.2 then s1 else s2
      let t2 := if p.2 then s2 else s1
      some (.instr ⟨w, .STP t1 t2 (mkUnindexedImm b1 p.1)⟩)
  else none

/-- Try to fuse two adjacent `LDR` candidates into one `LDP` directive, with AArch64 hazards. -/
def pairLoadAux? (w : RegWidth) (r1 : RegOrZr w) (b1 : RegOrSp .W64) (o1 : Int64)
    (r2 : RegOrZr w) (b2 : RegOrSp .W64) (o2 : Int64) : Option Directive :=
  if b1 = b2 ∧ sameRegOrZr r1 r2 = false ∧ regOrZrConflictsBase r1 b1 = false then
    Option.casesOn (pairOffsets? w o1 o2) none fun p =>
      let t1 := if p.2 then r1 else r2
      let t2 := if p.2 then r2 else r1
      some (.instr ⟨w, .LDP t1 t2 (mkUnindexedImm b1 p.1)⟩)
  else none

/-- Exact flag-free 32-bit self-move `ORR wd, wzr, wd` (`mov wd, wd`). -/
def mkSelfMov32 (d : XReg) : Directive :=
  .instr ⟨.W32, .ORR_s (.low (.reg d) .W32) (.low .XZR .W32)
    { reg := .low (.reg d) .W32, amount := 0, shift := .LSL }⟩

/-- Narrow a 64-bit `RegOrZr` operand to its 32-bit `W` view (`XZR -> WZR`, `Xr -> Wr`). -/
def regOrZr32 (r : RegOrZr .W64) : RegOrZr .W32 :=
  RegOrZr.casesOn (motive := fun _ _ => RegOrZr .W32) r fun x _ => .low x .W32

/-- Convert an arithmetic `ExtendAmount` (`E0..E4`) to its `Int64` shift count (`0..4`). -/
def extAmtToInt64 (a : ExtendAmount) : Int64 := ExtendAmount.casesOn a 0 1 2 3 4

/-- CPS helper matching 32-bit `ORR wd1, wzr, wd2, lsl #amt` (`mkSelfMov32`). -/
def orr32XzrLsl (dir : Directive) (f : XReg → XReg → Int64 → Bool) : Bool :=
  Kraken.Directive.casesOn dir
    (fun ins =>
      let f1 {α : Type} (_ : α) := false; let f2 {α β : Type} (_ : α) (_ : β) := false
      let f3 {α β γ : Type} (_ : α) (_ : β) (_ : γ) := false
      let f4 {α β γ δ : Type} (_ : α) (_ : β) (_ : γ) (_ : δ) := false
      @Operation.casesOn (fun _ _ => Bool) ins.operation_size ins.operation
        f2 f2 f2 f2 f3 f3 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f3
        f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f4 f4 f3 f3 f4 f4 f4 f4 f3 f3 f3 f3 f3
        (fun {w} dst rn sr => RegWidth.casesOn (motive := fun w => RegOrZr w → RegOrZr w →
            ShiftRegExpr w → Bool) w
          (fun dst rn sr => Option.casesOn (regOrZrXReg? dst) false fun d1 =>
            RegOrZr.casesOn (motive := fun _ _ => Bool) rn fun rx _ =>
              XRegOrXzr.casesOn rx (fun _ => false) (ShiftType.casesOn sr.shift
                (Option.casesOn (regOrZrXReg? sr.reg) false fun d2 => f d1 d2 sr.amount)
                false false false))
          (fun _ _ _ => false) dst rn sr)
        f3 f3 f3 f3 f3 f3 f4 f4 f4 f2 f2 f2 f2 f2 f2 f4
        f3 f3 f3 f3 f3 f3 f3 f4 f4 f4 f4 f4 f4 f4 f4 f2 f2 f1 f2 f1 f1 f1 f1 f2 f2 f3 f3
        false f2 f1 f1 false)
    (fun _ => false) (fun _ => false) (fun _ _ => false)
    (fun _ _ => false) (fun _ => false) (fun _ => false)

/-- True iff `dir` is `ORR wd, wzr, wd` (`mov wd, wd`) for `d`. -/
def isSelfMov32Reg (d : XReg) (dir : Directive) : Bool :=
  orr32XzrLsl dir fun d1 d2 amt => decide (d1 = d ∧ d2 = d ∧ amt = 0)

/-- True iff `dir` is `ORR wd, wzr, wd` for some `d : XReg`. -/
def isSelfMov32 (dir : Directive) : Bool :=
  orr32XzrLsl dir fun d1 d2 amt => decide (d1 = d2 ∧ amt = 0)

/-- CPS helper dispatching on `.UBFM` without duplicating the 94-arm `@Operation.casesOn`. -/
def ubfmOp {α : Type} (d : Directive) (n : α)
    (f : (w : RegWidth) → RegOrZr w → RegOrZr w → Nat → Nat → α) : α :=
  Kraken.Directive.casesOn d
    (fun ins =>
      let f1 {β : Type} (_ : β) := n; let f2 {β γ : Type} (_ : β) (_ : γ) := n
      let f3 {β γ δ : Type} (_ : β) (_ : γ) (_ : δ) := n
      let f4 {β γ δ ε : Type} (_ : β) (_ : γ) (_ : δ) (_ : ε) := n
      @Operation.casesOn (fun _ _ => α) ins.operation_size ins.operation
        f2 f2 f2 f2 f3 f3 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f3
        f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f4 f4 f3 f3 f4 f4 f4 f4
        f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f4 f4 (fun {w} => f w)
        f2 f2 f2 f2 f2 f2 f4 f3 f3 f3 f3 f3 f3 f3 f4 f4 f4 f4 f4 f4 f4 f4
        f2 f2 f1 f2 f1 f1 f1 f1 f2 f2 f3 f3 n f2 f1 f1 n)
    (fun _ => n) (fun _ => n) (fun _ _ => n)
    (fun _ _ => n) (fun _ => n) (fun _ => n)

/-- Extract `(w, rd, rn, immr, imms)` when `d` is `UBFM rd, rn, #immr, #imms` on GPRs. -/
def ubfmReg? (d : Directive) : Option (RegWidth × XReg × XReg × Nat × Nat) :=
  ubfmOp d none fun w dst rn immr imms => Option.casesOn (regOrZrXReg? dst) none fun rdX =>
    Option.casesOn (regOrZrXReg? rn) none fun rnX => some (w, rdX, rnX, immr, imms)

/-- Construct `UBFM xd, xd, #0, #imms` (`ubfx xd, xd, #0, #(imms+1)`). -/
def mkSelfUbfm64 (d : XReg) (imms : Nat) : Directive :=
  .instr ⟨.W64, .UBFM (.low (.reg d) .W64) (.low (.reg d) .W64) 0 imms⟩

/-- Extract `imms` (`imms ≤ 63`) when `dir` is `UBFM xd, xd, #0, #imms` for `d`. -/
def selfUbfm64Imms? (d : XReg) (dir : Directive) : Option Nat :=
  ubfmOp dir none fun w dst rn immr imms =>
    RegWidth.casesOn (motive := fun w => RegOrZr w → RegOrZr w → Option Nat) w (fun _ _ => none)
      (fun dst rn => if immr == 0 then
        Option.casesOn (regOrZrXReg? dst) none fun d1 =>
          Option.casesOn (regOrZrXReg? rn) none fun d2 =>
            if d1 = d ∧ d2 = d ∧ imms ≤ 63 then some imms else none
       else none) dst rn

/-- True iff `dir` is `UBFM xd, xd, #0, #imms` (`imms ≤ 63`) for some `d : XReg`. -/
def isSelfUbfm64 (dir : Directive) : Bool :=
  ubfmOp dir false fun w dst rn immr imms =>
    RegWidth.casesOn (motive := fun w => RegOrZr w → RegOrZr w → Bool) w (fun _ _ => false)
      (fun dst rn => if immr == 0 then
        Option.casesOn (regOrZrXReg? dst) false fun d1 =>
          Option.casesOn (regOrZrXReg? rn) false fun d2 => decide (d1 = d2 ∧ imms ≤ 63)
       else false) dst rn

/-- Check that an `AddrExpr` uses a pure unindexed immediate or register offset. -/
def isPureUnindexedAddr (a : AddrExpr) : Bool :=
  AddrOff.casesOn a.off
    (fun im => Option.casesOn (constInt64? im.imm) false fun _ => Option.casesOn im.index true
      (fun _ => false))
    (fun _ => true)

/-- Elide or narrow trailing `ORR wd, wzr, wd` (`mov wd, wd`) and redundant `UBFM xd, xd, #0, #imms`
(`ubfx xd, xd, #0, #(imms+1)`) pairs (`2 -> 1`, 100% `Arm64.AsmV2`-encodable). -/
def selfOrrStep? (d1 d2 : Directive) : Option Directive :=
  Kraken.Directive.casesOn d1
    (fun ins =>
      let n : Option Directive := none
      let onSpX {w : RegWidth} (r : RegOrSp w) (f : XReg → Option Directive) :=
        Option.casesOn (regOrSpNonSpDst? r) n f
      let onZrX {w : RegWidth} (r : RegOrZr w) (f : XReg → Option Directive) :=
        Option.casesOn (regOrZrXReg? r) n f
      let onInt64 (e : ConstExpr) (f : Int64 → Option Directive) :=
        Option.casesOn (constInt64? e) n f
      let onSh32 (mk : RegOrZr .W32 → RegOrZr .W32 → ShiftRegExpr .W32 → Operation .W32)
          {w : RegWidth} (dst rn : RegOrZr w) (sr : ShiftRegExpr w) : Option Directive :=
        RegWidth.casesOn (motive := fun w => RegOrZr w → RegOrZr w → ShiftRegExpr w →
            Option Directive) w (fun _ _ _ => n)
          (fun dst rn sr => onZrX dst fun d => ShiftType.casesOn sr.shift
            (if 0 ≤ sr.amount.toInt ∧ sr.amount.toInt < 32 ∧ isSelfMov32Reg d d2 = true then
              some (.instr ⟨.W32, mk (.low (.reg d) .W32) (regOrZr32 rn)
                { reg := regOrZr32 sr.reg, amount := sr.amount, shift := .LSL }⟩)
             else n) n n n) dst rn sr
      let onCsel (mk : RegOrZr .W32 → RegOrZr .W32 → RegOrZr .W32 → CondCode → Operation .W32)
          {w : RegWidth} (dst rn rm : RegOrZr w) (cc : CondCode) : Option Directive :=
        RegWidth.casesOn (motive := fun w => RegOrZr w → RegOrZr w → RegOrZr w → Option Directive) w
          (fun _ _ _ => n)
          (fun dst rn rm => onZrX dst fun d =>
            if isSelfMov32Reg d d2 = true then
              some (.instr ⟨.W32, mk (.low (.reg d) .W32) (regOrZr32 rn) (regOrZr32 rm) cc⟩)
            else n) dst rn rm
      let onLdrNarrow (minImms : Nat) (mk : RegOrZr .W32 → AddrExpr → Operation .W32)
          (dst : RegOrZr .W32) (a : AddrExpr) : Option Directive :=
        onZrX dst fun d =>
          if isPureUnindexedAddr a = true then
            match selfUbfm64Imms? d d2 with
            | some imms => if minImms ≤ imms then some (.instr ⟨.W32, mk dst a⟩) else n
            | none => n
          else n
      let f1 {α : Type} (_ : α) := n; let f2 {α β : Type} (_ : α) (_ : β) := n
      let f3 {α β γ : Type} (_ : α) (_ : β) (_ : γ) := n
      let f4 {α β γ δ : Type} (_ : α) (_ : β) (_ : γ) (_ : δ) := n
      @Operation.casesOn (fun _ _ => Option Directive) ins.operation_size ins.operation
        f2 f2 f2 f2 f3 f3 (onLdrNarrow 7 .LDRB) f2 f2 f2 f2 f2 (onLdrNarrow 15 .LDRH)
        f2 f2 f2 f2 f2 f2 f2 f3
        (fun {w} dst rn rhs => RegWidth.casesOn (motive := fun w => RegOrSp w → RegOrSp w →
            Option Directive) w (fun _ _ => n)
          (fun dst rn => onSpX dst fun d => onSpX rn fun rnX =>
            ExtOrImmReg.casesOn rhs
              (fun er => RegWidth.casesOn (motive := fun w => RegOrZr w → Option Directive) er.reg.1
                (fun rm => ExtendType.casesOn er.ext.type n n n n
                  (if isSelfMov32Reg d d2 = true then
                    some (.instr ⟨.W32, .ADD_s (.low (.reg d) .W32) (.low (.reg rnX) .W32)
                      { reg := rm, amount := extAmtToInt64 er.ext.amount, shift := .LSL }⟩) else n)
                  n n n)
                (fun _ => n) er.reg.2)
              (fun im => onInt64 im.imm fun imv =>
                if isSelfMov32Reg d d2 = true then
                  some (.instr ⟨.W32, .ADD_e (.low (.reg d) .W32) (.low (.reg rnX) .W32)
                    (.imm { imm := .int64 imv, shift := im.shift })⟩) else n)) dst rn)
        (onSh32 .ADD_s) f3 f3
        (fun {w} dst rn rhs => RegWidth.casesOn (motive := fun w => RegOrSp w → RegOrSp w →
            Option Directive) w (fun _ _ => n)
          (fun dst rn => onSpX dst fun d => onSpX rn fun rnX =>
            ExtOrImmReg.casesOn rhs (fun _ => n) fun im => onInt64 im.imm fun imv =>
              if isSelfMov32Reg d d2 = true then
                some (.instr ⟨.W32, .SUB_e (.low (.reg d) .W32) (.low (.reg rnX) .W32)
                  (.imm { imm := .int64 imv, shift := im.shift })⟩) else n) dst rn)
        (onSh32 .SUB_s) f3 f3 f3 f3 f3 f3 f3 f3 f4 f4 f3 f3 f4 f4 f4 f4
        (fun {w} dst rn e => RegWidth.casesOn (motive := fun w => RegOrSp w → RegOrZr w →
            Option Directive) w (fun _ _ => n)
          (fun dst rn => onSpX dst fun d => onInt64 e fun imm =>
            if 0 ≤ imm.toInt ∧ imm.toInt < 2 ^ 32 ∧ isSelfMov32Reg d d2 = true then
              some (.instr ⟨.W64, .AND_i dst rn e⟩) else n) dst rn)
        (onSh32 .AND_s) f3 f3
        (fun {w} dst rn e => RegWidth.casesOn (motive := fun w => RegOrSp w → RegOrZr w →
            Option Directive) w (fun _ _ => n)
          (fun dst rn => onSpX dst fun d => onInt64 e fun imm =>
            if imm.toInt = 1 ∧ isSelfMov32Reg d d2 = true then
              some (.instr ⟨.W32, .ORR_i (.low (.reg d) .W32) (regOrZr32 rn) (.int64 1)⟩) else n)
          dst rn)
        (fun {w} dst rn sr => RegWidth.casesOn (motive := fun w => RegOrZr w → RegOrZr w →
            ShiftRegExpr w → Option Directive) w (fun _ _ _ => n)
          (fun dst rn sr => onZrX dst fun d => ShiftType.casesOn sr.shift
            (if 0 ≤ sr.amount.toInt ∧ sr.amount.toInt < 32 ∧ isSelfMov32Reg d d2 = true then
              some (.instr ⟨.W32, .ORR_s (.low (.reg d) .W32) (regOrZr32 rn)
                { reg := regOrZr32 sr.reg, amount := sr.amount, shift := .LSL }⟩)
            else if rn = .low .XZR .W64 ∧ sr.amount = 0 then
              Option.casesOn (selfUbfm64Imms? d d2) n fun imms =>
                some (.instr ⟨.W64, .UBFM (.low (.reg d) .W64) sr.reg 0 imms⟩)
            else n) n n n) dst rn sr)
        f3 f3 (onSh32 .EOR_s) f3 f3 f3 f4 f4
        (fun {w} dst rn immr imms => RegWidth.casesOn (motive := fun w => RegOrZr w → RegOrZr w →
            Option Directive) w (fun _ _ => n)
          (fun dst rn => onZrX dst fun d =>
            if immr ≤ imms ∧ imms ≤ 63 ∧ imms < immr + 32 ∧ isSelfMov32Reg d d2 = true then
              some (.instr ⟨.W64, .UBFM dst rn immr imms⟩)
            else if 33 ≤ immr ∧ immr ≤ 63 ∧ imms + 1 = immr ∧ isSelfMov32Reg d d2 = true then
              some (.instr ⟨.W32, .UBFM (.low (.reg d) .W32) (regOrZr32 rn)
                (immr - 32) (imms - 32)⟩)
            else if 1 ≤ immr ∧ immr ≤ 31 ∧ imms = 63 ∧ isSelfMov32Reg d d2 = true then
              some (.instr ⟨.W64, .UBFM (.low (.reg d) .W64) rn immr (immr + 31)⟩)
            else n) dst rn)
        f2 f2 f2 f2 f2 f2 f4
        (fun {w} dst e sh => RegWidth.casesOn (motive := fun w => RegOrZr w → MovShift w →
            Option Directive) w (fun _ _ => n)
          (fun dst sh => onZrX dst fun d => onInt64 e fun imm =>
            MovShift.casesOn (motive := fun _ _ => Option Directive) sh
              (if 0 ≤ imm.toInt ∧ imm.toInt < 65536 then
                if isSelfMov32Reg d d2 = true then some (.instr ⟨.W64, .MOVZ dst e .LSL0⟩)
                else Option.casesOn (selfUbfm64Imms? d d2) n fun imms =>
                  if imm.toInt < 2 ^ (imms + 1) then some (.instr ⟨.W64, .MOVZ dst e .LSL0⟩) else n
               else n) n n n) dst sh)
        f3 f3 f3 f3 f3 f3 (onCsel .CSEL)
        (fun {w} dst rn rm cc => RegWidth.casesOn (motive := fun w => RegOrZr w → RegOrZr w →
            RegOrZr w → Option Directive) w (fun _ _ _ => n)
          (fun dst rn rm => onZrX dst fun d =>
            if isSelfMov32Reg d d2 = true then
              some (.instr ⟨.W32, .CSINC (.low (.reg d) .W32) (regOrZr32 rn) (regOrZr32 rm) cc⟩)
            else if rn = .low .XZR .W64 ∧ rm = .low .XZR .W64 ∧ (selfUbfm64Imms? d d2).isSome then
              some (.instr ⟨.W64, .CSINC dst rn rm cc⟩)
            else n) dst rn rm)
        (onCsel .CSINV) (onCsel .CSNEG)
        f4 f4 f4 f4 f2 f2 f1 f2 f1 f1 f1 f1 f2 f2 f3 f3 n f2 f1 f1 n)
    (fun _ => none) (fun _ => none) (fun _ _ => none)
    (fun _ _ => none) (fun _ => none) (fun _ => none)

/-- Single-step adjacency matcher combining two `STR`s into `STP`, two `LDR`s into `LDP`, or
eliding a redundant 32-bit self-`ORR` after a upper-32-zeroing 64-bit `AND_i`/`UBFM`. -/
def pairStep? (d1 d2 : Directive) : Option Directive :=
  let fb (_ : Unit) := selfOrrStep? d1 d2
  Option.casesOn (pairCand? d1) (fb ()) fun c1 =>
    Option.casesOn (pairCand? d2) (fb ()) fun c2 =>
      PairCand.casesOn c1
        (fun w1 s1 b1 o1 => PairCand.casesOn c2
          (fun w2 s2 b2 o2 =>
            RegWidth.casesOn (motive := fun w1 => RegOrZr w1 → Option Directive) w1
              (fun s1 => RegWidth.casesOn (motive := fun w2 => RegOrZr w2 → Option Directive) w2
                (fun s2 => pairStoreAux? .W32 s1 b1 o1 s2 b2 o2) (fun _ => fb ()) s2)
              (fun s1 => RegWidth.casesOn (motive := fun w2 => RegOrZr w2 → Option Directive) w2
                (fun _ => fb ()) (fun s2 => pairStoreAux? .W64 s1 b1 o1 s2 b2 o2) s2) s1)
          (fun _ _ _ _ => fb ()))
        (fun w1 r1 b1 o1 => PairCand.casesOn c2 (fun _ _ _ _ => fb ())
          (fun w2 r2 b2 o2 =>
            RegWidth.casesOn (motive := fun w1 => RegOrZr w1 → Option Directive) w1
              (fun r1 => RegWidth.casesOn (motive := fun w2 => RegOrZr w2 → Option Directive) w2
                (fun r2 => pairLoadAux? .W32 r1 b1 o1 r2 b2 o2) (fun _ => fb ()) r2)
              (fun r1 => RegWidth.casesOn (motive := fun w2 => RegOrZr w2 → Option Directive) w2
                (fun _ => fb ()) (fun r2 => pairLoadAux? .W64 r1 b1 o1 r2 b2 o2) r2) r1))

/-- Convert a memory-extend shift amount (`E0..E3`) to the matching arithmetic `ExtendAmount`. -/
def memExtToExt (a : MemExtendAmount) : ExtendAmount := MemExtendAmount.casesOn a .E0 .E1 .E2 .E3

/-- Convert a memory-extend shift amount (`E0..E3`) to its `Int64` shift count (`0..3`). -/
def memExtToInt64 (a : MemExtendAmount) : Int64 := MemExtendAmount.casesOn a 0 1 2 3

/-- Construct an indexed memory operand `[rb, ri, lsl #amt]` (`zext = false`) or
`[rb, w_ri, uxtw #amt]` (`zext = true`). -/
def mkIndexedAddr (rb ri : XReg) (zext : Bool) (amt : MemExtendAmount) : AddrExpr :=
  { base := .low (.reg rb) .W64
    off := .reg
      { reg := if zext then ⟨.W32, .low (.reg ri) .W32⟩ else ⟨.W64, .low (.reg ri) .W64⟩
        ext := { type := if zext then .UXTW else .UXTX, amount := amt } } }

/-- Extract `(rb, ri, zext, amt)` from an indexed register-offset `AddrExpr`. -/
def indexedAddr? (a : AddrExpr) : Option (XReg × XReg × Bool × MemExtendAmount) :=
  Option.casesOn (regOrSpNonSpDst? a.base) none fun rb =>
    AddrOff.casesOn a.off (fun _ => none) fun er =>
      Option.casesOn (regOrZrXReg? er.reg.2) none fun ri =>
        RegWidth.casesOn er.reg.1
          (MemExtendType.casesOn er.ext.type (some (rb, ri, true, er.ext.amount)) none none none)
          (MemExtendType.casesOn er.ext.type none none (some (rb, ri, false, er.ext.amount)) none)

/-- Exact flag-free `ADD X16, rb, ri, lsl/uxtw #amt` directive matching `armAddIdxShiftI`. -/
def mkAddIdxX16 (rb ri : XReg) (zext : Bool) (amt : MemExtendAmount) : Directive :=
  if zext then
    .instr ⟨.W64, .ADD_e (.low (.reg .X16) .W64) (.low (.reg rb) .W64)
      (.ext { reg := ⟨.W32, .low (.reg ri) .W32⟩
              ext := { type := .UXTW, amount := memExtToExt amt } })⟩
  else
    .instr ⟨.W64, .ADD_s (.low (.reg .X16) .W64) (.low (.reg rb) .W64)
      { reg := .low (.reg ri) .W64, amount := memExtToInt64 amt, shift := .LSL }⟩

/-- Extract destination `XReg` when `d` is a pure 1-insn 64-bit immediate materialization
(`MOVZ`, `MOVN`, or `ORR_i` from `XZR` with an `.int64` immediate). -/
def movImmDst? (d : Directive) : Option XReg :=
  Kraken.Directive.casesOn d
    (fun ins => RegWidth.casesOn (motive := fun w => Operation w → Option XReg) ins.operation_size
      (fun _ => none) (fun op =>
        let n : Option XReg := none
        let onInt (e : ConstExpr) (r : Option XReg) := Option.casesOn (constInt64? e) n fun _ => r
        let onMov {w : RegWidth} (dst : RegOrZr w) (e : ConstExpr) (_ : MovShift w) : Option XReg :=
          RegWidth.casesOn (motive := fun w => RegOrZr w → Option XReg) w (fun _ => n)
            (fun dst => onInt e (regOrZrXReg? dst)) dst
        let f1 {α : Type} (_ : α) := n; let f2 {α β : Type} (_ : α) (_ : β) := n
        let f3 {α β γ : Type} (_ : α) (_ : β) (_ : γ) := n
        let f4 {α β γ δ : Type} (_ : α) (_ : β) (_ : γ) (_ : δ) := n
        @Operation.casesOn (fun _ _ => Option XReg) .W64 op
          f2 f2 f2 f2 f3 f3 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f3
          f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f4 f4 f3 f3 f4 f4 f4 f4 f3 f3 f3 f3
          (fun {w} dst rn e => RegWidth.casesOn (motive := fun w => RegOrSp w → RegOrZr w →
              Option XReg) w (fun _ _ => n)
            (fun dst rn => RegOrZr.casesOn (motive := fun _ _ => Option XReg) rn fun rx _ =>
              XRegOrXzr.casesOn rx (fun _ => n) (onInt e (regOrSpNonSpDst? dst))) dst rn)
          f3 f3 f3 f3 f3 f3 f3 f4 f4 f4 f2 f2 f2 f2 f2 f2 f4 onMov f3 onMov
          f3 f3 f3 f3 f4 f4 f4 f4 f4 f4 f4 f4 f2 f2 f1 f2 f1 f1 f1 f1 f2 f2 f3 f3 n f2 f1 f1 n)
      ins.operation)
    (fun _ => none) (fun _ => none) (fun _ _ => none)
    (fun _ _ => none) (fun _ => none) (fun _ => none)

/-- Indexed `3 -> 2` matcher helper for `STR`/`LDR [rb, ri, ext]; ADD X16; STR/LDR [X16, #±sc]`. -/
def pairStep3IdxAux? (isStore : Bool) (w : RegWidth) (t1 : RegOrZr w) (a1 : AddrExpr)
    (d2 d3 : Directive) : Option (Directive × Directive) :=
  Option.casesOn (indexedAddr? a1) none fun p => Option.casesOn (pairCand? d3) none fun c3 =>
    let (rb, ri, zext, amt) := p
    let b16 : RegOrSp .W64 := .low (.reg .X16) .W64
    if d2 = mkAddIdxX16 rb ri zext amt ∧ rb ≠ .X16 ∧ ri ≠ .X16 ∧
       regOrZrConflictsBase t1 b16 = false then
      Bool.casesOn isStore
        (PairCand.casesOn c3 (fun _ _ _ _ => none) fun w3 t2 b3 o3 =>
          sameWidthOrZr w w3 t1 t2 none fun ww t1 t2 =>
            if b3 = b16 ∧ regOrZrConflictsBase t1 (.low (.reg rb) .W64) = false ∧
                regOrZrConflictsBase t1 (.low (.reg ri) .W64) = false then
              (pairLoadAux? ww t1 b16 0 t2 b16 o3).map (d2, ·) else none)
        (PairCand.casesOn c3 (fun w3 t2 b3 o3 =>
          sameWidthOrZr w w3 t1 t2 none fun ww t1 t2 =>
            if b3 = b16 then (pairStoreAux? ww t1 b16 0 t2 b16 o3).map (d2, ·) else none)
          (fun _ _ _ _ => none))
    else none

/-- Match indexed `STR/LDR [rb, ri, ext]; ADD X16, rb, ri, ext; STR/LDR [X16, #±sc]`. -/
def pairStep3Idx? (d1 d2 d3 : Directive) : Option (Directive × Directive) :=
  Kraken.Directive.casesOn d1
    (fun ins =>
      let n : Option (Directive × Directive) := none
      let f1 {α : Type} (_ : α) := n; let f2 {α β : Type} (_ : α) (_ : β) := n
      let f3 {α β γ : Type} (_ : α) (_ : β) (_ : γ) := n
      let f4 {α β γ δ : Type} (_ : α) (_ : β) (_ : γ) (_ : δ) := n
      @Operation.casesOn (fun _ _ => Option (Directive × Directive))
        ins.operation_size ins.operation
        (fun {w} t1 src => AddrOrLit.casesOn src (fun a1 => pairStep3IdxAux? false w t1 a1 d2 d3)
          (fun _ => n))
        (fun {w} t1 a1 => pairStep3IdxAux? true w t1 a1 d2 d3)
        f2 f2 f3 f3 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f3
        f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f4 f4 f3 f3 f4 f4 f4 f4
        f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f4 f4 f4 f2 f2 f2 f2 f2 f2 f4
        f3 f3 f3 f3 f3 f3 f3 f4 f4 f4 f4 f4 f4 f4 f4 f2 f2 f1 f2 f1 f1 f1 f1 f2 f2 f3 f3
        n f2 f1 f1 n)
    (fun _ => none) (fun _ => none) (fun _ _ => none)
    (fun _ _ => none) (fun _ => none) (fun _ => none)

/-- Match `STR [b, #o1]; MOVZ/MOVN/ORR_i d, #c; STR [b, #o2]` -> `[d2, STP [b, #lo]]`. -/
def pairStep3Mov? (d1 d2 d3 : Directive) : Option (Directive × Directive) :=
  Option.casesOn (pairCand? d1) none fun c1 =>
    Option.casesOn (movImmDst? d2) none fun d =>
      Option.casesOn (pairCand? d3) none fun c3 =>
        PairCand.casesOn c1
          (fun w1 s1 b1 o1 => PairCand.casesOn c3
            (fun w3 s2 b2 o2 => sameWidthOrZr w1 w3 s1 s2 none fun w s1 s2 =>
              if b1 ≠ .low (.reg d) .W64 ∧ regOrZrConflictsBase s1 (.low (.reg d) .W64) = false
              then (pairStoreAux? w s1 b1 o1 s2 b2 o2).map (d2, ·) else none)
            (fun _ _ _ _ => none))
          (fun _ _ _ _ => none)

/-- Match non-contiguous `LDR; LDR; LDR` -> `[d2, LDP]` or disjoint same-base
`STR; STR; STR` -> `[d2, STP]`. -/
def pairStep3Mem? (d1 d2 d3 : Directive) : Option (Directive × Directive) :=
  Option.casesOn (pairCand? d1) none fun c1 =>
    Option.casesOn (pairCand? d2) none fun c2 =>
      Option.casesOn (pairCand? d3) none fun c3 =>
        PairCand.casesOn c1
          (fun w1 s1 b1 o1 => PairCand.casesOn c2
            (fun w2 _ b2 o2 => PairCand.casesOn c3
              (fun w3 s3 b3 o3 => sameWidthOrZr w1 w3 s1 s3 none fun w s1 s3 =>
                if b1 = b2 ∧ offDisjoint o1 w o2 w2 = true then
                  (pairStoreAux? w s1 b1 o1 s3 b3 o3).map (d2, ·) else none)
              (fun _ _ _ _ => none))
            (fun _ _ _ _ => none))
          (fun w1 r1 b1 o1 => PairCand.casesOn c2 (fun _ _ _ _ => none)
            (fun _ r2 b2 _ => PairCand.casesOn c3 (fun _ _ _ _ => none)
              (fun w3 r3 b3 o3 => sameWidthOrZr w1 w3 r1 r3 none fun w r1 r3 =>
                if regOrZrConflictsBase r1 b2 = false ∧ regOrZrConflictsBase r2 b1 = false ∧
                    regOrZrConflictsReg r1 r2 = false then
                  (pairLoadAux? w r1 b1 o1 r3 b3 o3).map (d2, ·) else none)))

/-- CPS helper dispatching on `.ADD_e` without duplicating the 94-arm `@Operation.casesOn`. -/
def addEOp {α : Type} (d : Directive) (n : α)
    (f : (w : RegWidth) → RegOrSp w → RegOrSp w → ExtOrImmReg → α) : α :=
  Kraken.Directive.casesOn d
    (fun ins =>
      let f1 {β : Type} (_ : β) := n; let f2 {β γ : Type} (_ : β) (_ : γ) := n
      let f3 {β γ δ : Type} (_ : β) (_ : γ) (_ : δ) := n
      let f4 {β γ δ ε : Type} (_ : β) (_ : γ) (_ : δ) (_ : ε) := n
      @Operation.casesOn (fun _ _ => α) ins.operation_size ins.operation
        f2 f2 f2 f2 f3 f3 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f3 (fun {w} => f w)
        f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f4 f4 f3 f3 f4 f4 f4 f4
        f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f4 f4 f4 f2 f2 f2 f2 f2 f2 f4
        f3 f3 f3 f3 f3 f3 f3 f4 f4 f4 f4 f4 f4 f4 f4 f2 f2 f1 f2 f1 f1 f1 f1 f2 f2 f3 f3
        n f2 f1 f1 n)
    (fun _ => n) (fun _ => n) (fun _ _ => n)
    (fun _ _ => n) (fun _ => n) (fun _ => n)

/-- Extract `(w, rd, rn, imv, sh)` when `d` is `ADD_e rd, rn, #imv, sh` on GPRs. -/
def addImmShiftReg? (d : Directive) : Option (RegWidth × XReg × XReg × Int64 × ImmShift) :=
  addEOp d none fun w dst rn rhs => Option.casesOn (regOrSpNonSpDst? dst) none fun rdX =>
    Option.casesOn (regOrSpNonSpDst? rn) none fun rnX =>
      ExtOrImmReg.casesOn rhs (fun _ => none) fun im =>
        Option.casesOn (constInt64? im.imm) none fun imv => some (w, rdX, rnX, imv, im.shift)

/-- Extract `(rd, rn, imm)` when `d` is the flag-free `ADD rd, rn, #imm` built by `mkAddImm64`. -/
def addImm64? (d : Directive) : Option (XReg × XReg × Int64) :=
  addEOp d none fun w dst rn rhs =>
    RegWidth.casesOn (motive := fun w => RegOrSp w → RegOrSp w → Option (XReg × XReg × Int64)) w
      (fun _ _ => none)
      (fun dst rn => Option.casesOn (regOrSpNonSpDst? dst) none fun rdX =>
        Option.casesOn (regOrSpNonSpDst? rn) none fun rnX =>
          ExtOrImmReg.casesOn rhs (fun _ => none) fun im =>
            ImmShift.casesOn im.shift
              (Option.casesOn (constInt64? im.imm) none fun imm => some (rdX, rnX, imm)) none)
      dst rn

/-- Match `ADD rd, rb, #imm` (`rd ≠ rb`) followed by two `STR`/`LDR` ops where one uses `[rd, #o]`
and the other uses `[rb, #o']` (in either order), rebasing `[rd, #o]` onto `[rb, #(imm + o)]`
into `[d1, STP/LDP [rb, #lo]]`. -/
def pairStep3Add? (d1 d2 d3 : Directive) : Option (Directive × Directive) :=
  Option.casesOn (addImm64? d1) none fun p =>
    Option.casesOn (pairCand? d2) none fun c2 =>
      Option.casesOn (pairCand? d3) none fun c3 =>
        let (rd, rb, imm) := p
        if rd ≠ rb then
          let brd : RegOrSp .W64 := .low (.reg rd) .W64
          let brb : RegOrSp .W64 := .low (.reg rb) .W64
          PairCand.casesOn c2
            (fun w t1 b2 o2 => PairCand.casesOn c3
              (fun w3 t3 b3 o3 =>
                if b2 = brd then
                  (pairStep? (PairCand.store w t1 brb (imm + o2)).toDir d3).map (d1, ·)
                else if b3 = brd then
                  (pairStep? d2 (PairCand.store w3 t3 brb (imm + o3)).toDir).map (d1, ·)
                else none) (fun _ _ _ _ => none))
            (fun w t1 b2 o2 => PairCand.casesOn c3 (fun _ _ _ _ => none)
              (fun w3 t3 b3 o3 =>
                if b2 = brd then
                  (pairStep? (PairCand.load w t1 brb (imm + o2)).toDir d3).map (d1, ·)
                else if b3 = brd ∧ regOrZrConflictsBase t1 brd = false ∧
                    regOrZrConflictsBase t1 brb = false then
                  (pairStep? d2 (PairCand.load w3 t3 brb (imm + o3)).toDir).map (d1, ·)
                else none))
        else none

/-- Combined `3 -> 2` peephole matcher (`indexed`, `movImm` hoist, commuting `LDR`/`STR`, and
`ADD`-rebased pairs). -/
def pairStep3? (d1 d2 d3 : Directive) : Option (Directive × Directive) :=
  Option.casesOn (pairStep3Idx? d1 d2 d3)
    (Option.casesOn (pairStep3Mov? d1 d2 d3)
      (Option.casesOn (pairStep3Mem? d1 d2 d3) (pairStep3Add? d1 d2 d3) some) some) some

/-! ## Generalized Commuting Scan (`k ≤ 6`), Indexed-Addr CSE, and Struct-Cluster Anchoring -/

/-- Exact flag-free 64-bit `ADD rd, rn, #imm` (`0 ≤ imm < 4096`) matching `Arm64.AsmV2`. -/
def mkAddImm64 (rd rn : XReg) (imm : Int64) : Directive :=
  .instr ⟨.W64, .ADD_e (.low (.reg rd) .W64) (.low (.reg rn) .W64)
    (.imm { imm := .int64 imm, shift := .S0 })⟩

/-- Exact flag-free 64-bit `SUB rd, rn, #imm` (`0 ≤ imm < 4096`) matching `Arm64.AsmV2`. -/
def mkSubImm64 (rd rn : XReg) (imm : Int64) : Directive :=
  .instr ⟨.W64, .SUB_e (.low (.reg rd) .W64) (.low (.reg rn) .W64)
    (.imm { imm := .int64 imm, shift := .S0 })⟩

/-- Exact flag-free 64-bit register move `ORR rd, xzr, rs` (`mov rd, rs`). -/
def mkMov64 (rd rs : XReg) : Directive :=
  .instr ⟨.W64, .ORR_s (.low (.reg rd) .W64) (.low .XZR .W64)
    { reg := .low (.reg rs) .W64, amount := 0, shift := .LSL }⟩

/-- Extract read-register list (`0` or `1` element) from a `RegOrZr`. -/
def regOrZrReads {w : RegWidth} (r : RegOrZr w) : List XRegOrSp :=
  Option.casesOn (regOrZrXReg? r) [] fun x => [.reg x]

/-- Extract read-register list from a `RegOrSp`. -/
def regOrSpReads {w : RegWidth} (r : RegOrSp w) : List XRegOrSp :=
  RegOrSp.casesOn (motive := fun _ _ => List XRegOrSp) r fun b _ => [b]

/-- Extract pure read registers from an `ExtOrImmReg` (`none` if non-`int64` immediate). -/
def extOrImmReads? (rhs : ExtOrImmReg) : Option (List XRegOrSp) :=
  ExtOrImmReg.casesOn rhs (fun er => some (regOrZrReads er.reg.2)) fun im =>
    Option.casesOn (constInt64? im.imm) none fun _ => some []

/-- Extract `(reads, write?)` for pure non-memory, non-`SP`-writing ALU (and pool-literal)
instructions whose immediates are `.int64 _`. Never modifies `dmem` or `SP`. -/
def aluRW? (d : Directive) : Option (List XRegOrSp × Option XReg) :=
  Kraken.Directive.casesOn d
    (fun ins =>
      let n : Option (List XRegOrSp × Option XReg) := none
      let onInt64 (e : ConstExpr) (r : Option (List XRegOrSp × Option XReg)) :=
        Option.casesOn (constInt64? e) n fun _ => r
      let onE {w} (dst rn : RegOrSp w) (rhs : ExtOrImmReg) :=
        Option.casesOn (regOrSpNonSpDst? dst) n fun rd =>
          Option.casesOn (extOrImmReads? rhs) n fun r2 => some (regOrSpReads rn ++ r2, some rd)
      let onEs {w} (dst : RegOrZr w) (rn : RegOrSp w) (rhs : ExtOrImmReg) :=
        Option.casesOn (extOrImmReads? rhs) n fun r2 =>
          some (regOrSpReads rn ++ r2, regOrZrXReg? dst)
      let onS {w} (dst rn : RegOrZr w) (sr : ShiftRegExpr w) :=
        some (regOrZrReads rn ++ regOrZrReads sr.reg, regOrZrXReg? dst)
      let onI {w} (dst : RegOrSp w) (rn : RegOrZr w) (e : ConstExpr) :=
        onInt64 e (Option.casesOn (regOrSpNonSpDst? dst) n fun rd =>
          some (regOrZrReads rn, some rd))
      let onUn {w} (dst src : RegOrZr w) := some (regOrZrReads src, regOrZrXReg? dst)
      let onBin {w} (dst s1 s2 : RegOrZr w) :=
        some (regOrZrReads s1 ++ regOrZrReads s2, regOrZrXReg? dst)
      let onBin1 {w} {α : Type} (dst s1 s2 : RegOrZr w) (_ : α) :=
        some (regOrZrReads s1 ++ regOrZrReads s2, regOrZrXReg? dst)
      let onTer {w1 w2} (dst : RegOrZr w1) (s1 s2 : RegOrZr w2) (s3 : RegOrZr w1) :=
        some (regOrZrReads s1 ++ regOrZrReads s2 ++ regOrZrReads s3, regOrZrXReg? dst)
      let onMov {w} (dst : RegOrZr w) (e : ConstExpr) (_ : MovShift w) :=
        onInt64 e (some ([], regOrZrXReg? dst))
      let f1 {α : Type} (_ : α) := n; let f2 {α β : Type} (_ : α) (_ : β) := n
      let f3 {α β γ : Type} (_ : α) (_ : β) (_ : γ) := n
      let f4 {α β γ δ : Type} (_ : α) (_ : β) (_ : γ) (_ : δ) := n
      @Operation.casesOn (fun _ _ => Option (List XRegOrSp × Option XReg))
        ins.operation_size ins.operation
        (fun {_} dst src => AddrOrLit.casesOn src (fun _ => n) fun l =>
          Literal.casesOn l (fun _ => n) fun p => onInt64 p.expr (some ([], regOrZrXReg? dst)))
        f2 f2 f2 f3 f3 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f3
        onE onS onEs onS onE onS onEs onS onBin onBin onBin onBin onBin onBin
        onTer onTer onBin onBin onTer onTer onTer onTer
        onI onS (fun {_} dst rn e => onInt64 e (some (regOrZrReads rn, regOrZrXReg? dst))) onS
        onI onS onS onI onS onS onS onS
        f4 (fun {_} d s _ _ => onUn d s) (fun {_} d s _ _ => onUn d s)
        onUn onUn onUn onUn onUn onUn onBin1
        onMov (fun {_} dst e _ => onInt64 e (some (regOrZrReads dst, regOrZrXReg? dst))) onMov
        onBin onBin onBin onBin onBin1 onBin1 onBin1 onBin1
        (fun {_} s1 s2 _ _ => some (regOrZrReads s1 ++ regOrZrReads s2, none))
        (fun {_} s1 _ _ _ => some (regOrZrReads s1, none))
        (fun {_} s1 s2 _ _ => some (regOrZrReads s1 ++ regOrZrReads s2, none))
        (fun {_} s1 _ _ _ => some (regOrZrReads s1, none))
        f2 f2 f1 f2 f1 f1 f1 f1 f2 f2 f3 f3 n f2 f1 f1 n)
    (fun _ => none) (fun _ => none) (fun _ _ => none)
    (fun _ _ => none) (fun _ => none) (fun _ => none)

/-- Normalized view of an unindexed `LDP`/`STP` directive for commuting scans. -/
inductive PairMemPair where
  | stp (w : RegWidth) (s1 s2 : RegOrZr w) (base : RegOrSp .W64) (off : Int64)
  | ldp (w : RegWidth) (r1 r2 : RegOrZr w) (base : RegOrSp .W64) (off : Int64)

/-- Extract an unindexed `LDP`/`STP` pair memory op. -/
def pairMemPair? (d : Directive) : Option PairMemPair :=
  Kraken.Directive.casesOn d
    (fun ins =>
      let n : Option PairMemPair := none
      let f1 {α : Type} (_ : α) := n; let f2 {α β : Type} (_ : α) (_ : β) := n
      let f3 {α β γ : Type} (_ : α) (_ : β) (_ : γ) := n
      let f4 {α β γ δ : Type} (_ : α) (_ : β) (_ : γ) (_ : δ) := n
      @Operation.casesOn (fun _ _ => Option PairMemPair) ins.operation_size ins.operation
        f2 f2 f2 f2
        (fun {w} r1 r2 a => (unindexedImm? a).map fun p => .ldp w r1 r2 p.1 p.2)
        (fun {w} s1 s2 a => (unindexedImm? a).map fun p => .stp w s1 s2 p.1 p.2)
        f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f3
        f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f4 f4 f3 f3 f4 f4 f4 f4
        f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f4 f4 f4 f2 f2 f2 f2 f2 f2 f4
        f3 f3 f3 f3 f3 f3 f3 f4 f4 f4 f4 f4 f4 f4 f4 f2 f2 f1 f2 f1 f1 f1 f1 f2 f2 f3 f3
        n f2 f1 f1 n)
    (fun _ => none) (fun _ => none) (fun _ _ => none)
    (fun _ _ => none) (fun _ => none) (fun _ => none)

/-- Extract pure read registers of an `AddrExpr` (`none` if non-`int64` immediate or Pre/Post). -/
def pureAddrReads? (a : AddrExpr) : Option (List XRegOrSp) :=
  AddrOff.casesOn a.off
    (fun im => Option.casesOn (constInt64? im.imm) none fun _ =>
      Option.casesOn im.index (some (regOrSpReads a.base)) (fun _ => none))
    (fun er => some (regOrSpReads a.base ++ regOrZrReads er.reg.2))

/-- Extract `(reads, dst?)` for pure non-pair loads (`LDRB`, `LDRSB`, `LDRH`, `LDRSH`, `LDRSW`,
and register-indexed `LDR`) that never write memory and always commute with register-disjoint
`LDR` instructions. -/
def otherLoadRW? (d : Directive) : Option (List XRegOrSp × Option XReg) :=
  Kraken.Directive.casesOn d
    (fun ins =>
      let n : Option (List XRegOrSp × Option XReg) := none
      let f1 {α : Type} (_ : α) := n; let f2 {α β : Type} (_ : α) (_ : β) := n
      let f3 {α β γ : Type} (_ : α) (_ : β) (_ : γ) := n
      let f4 {α β γ δ : Type} (_ : α) (_ : β) (_ : γ) (_ : δ) := n
      let onLd {w} (dst : RegOrZr w) (a : AddrExpr) :=
        (pureAddrReads? a).map fun rds => (rds, regOrZrXReg? dst)
      @Operation.casesOn (fun _ _ => Option (List XRegOrSp × Option XReg))
        ins.operation_size ins.operation
        (fun {_} dst src => AddrOrLit.casesOn src
          (fun a => AddrOff.casesOn a.off (fun _ => n) fun er =>
            some (regOrSpReads a.base ++ regOrZrReads er.reg.2, regOrZrXReg? dst))
          (fun _ => n))
        f2 f2 f2 f3 f3 onLd f2 f2 f2 onLd f2 onLd f2 f2 f2 onLd f2
        (fun dst src => AddrOrLit.casesOn src (onLd dst) (fun _ => n)) f2 f3
        f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f4 f4 f3 f3 f4 f4 f4 f4
        f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f4 f4 f4 f2 f2 f2 f2 f2 f2 f4
        f3 f3 f3 f3 f3 f3 f3 f4 f4 f4 f4 f4 f4 f4 f4 f2 f2 f1 f2 f1 f1 f1 f1 f2 f2 f3 f3
        n f2 f1 f1 n)
    (fun _ => none) (fun _ => none) (fun _ _ => none)
    (fun _ _ => none) (fun _ => none) (fun _ => none)

/-- Check whether `ox : Option XReg` conflicts with 64-bit base register `b`. -/
def optXRegConflictsBase (ox : Option XReg) (b : RegOrSp .W64) : Bool :=
  Option.casesOn ox false fun r =>
    RegOrSp.casesOn (motive := fun _ _ => Bool) b fun rb _ =>
      XRegOrSp.casesOn rb (fun y => decide (r = y)) false

/-- Check whether `ox : Option XReg` conflicts with `r : RegOrZr w`. -/
def optXRegConflictsZr {w : RegWidth} (ox : Option XReg) (r : RegOrZr w) : Bool :=
  Option.casesOn ox false fun x =>
    RegOrZr.casesOn (motive := fun _ _ => Bool) r fun rx _ =>
      XRegOrXzr.casesOn rx (fun y => decide (x = y)) false

/-- Check whether `r : RegOrZr w` names a GP register present in `rds`. -/
def zrInReads {w : RegWidth} (r : RegOrZr w) (rds : List XRegOrSp) : Bool :=
  RegOrZr.casesOn (motive := fun _ _ => Bool) r fun rx _ =>
    XRegOrXzr.casesOn rx (fun x => rds.contains (.reg x)) false

/-- Check whether `x : XReg` is NOT read by `d` (for pure mid-chunk instructions). -/
def dirNoReadReg (d : Directive) (x : XReg) : Bool :=
  Option.casesOn (aluRW? d)
    (Option.casesOn (pairCand? d)
      (Option.casesOn (pairMemPair? d)
        (Option.casesOn (otherLoadRW? d) false fun p => !(p.1.contains (.reg x)))
        fun pm => PairMemPair.casesOn pm
          (fun _ s1 s2 b _ =>
            !regOrZrConflictsBase s1 (.low (.reg x) .W64) &&
            !regOrZrConflictsBase s2 (.low (.reg x) .W64) && b != .low (.reg x) .W64)
          (fun _ _ _ b _ => b != .low (.reg x) .W64))
      fun c => PairCand.casesOn c
        (fun _ src b _ => !regOrZrConflictsBase src (.low (.reg x) .W64) && b != .low (.reg x) .W64)
        (fun _ _ b _ => b != .low (.reg x) .W64))
    fun p => !(p.1.contains (.reg x))

/-- Check whether `x : XReg` is NOT written by `d` (for pure mid-chunk instructions). -/
def dirNoWriteReg (d : Directive) (x : XReg) : Bool :=
  Option.casesOn (aluRW? d)
    (Option.casesOn (pairCand? d)
      (Option.casesOn (pairMemPair? d)
        (Option.casesOn (otherLoadRW? d) false fun p => p.2 != some x)
        fun pm => PairMemPair.casesOn pm (fun _ _ _ _ _ => true)
          (fun _ r1 r2 _ _ =>
            !regOrZrConflictsBase r1 (.low (.reg x) .W64) &&
            !regOrZrConflictsBase r2 (.low (.reg x) .W64)))
      fun c => PairCand.casesOn c (fun _ _ _ _ => true)
        (fun _ dst _ _ => !regOrZrConflictsBase dst (.low (.reg x) .W64)))
    fun p => p.2 != some x

/-- Check whether `d` neither reads nor writes `x : XReg` (and is a recognized pure mid op). -/
def dirNoTouchReg (d : Directive) (x : XReg) : Bool :=
  dirNoReadReg d x && dirNoWriteReg d x

/-- Check whether `d` unconditionally overwrites all 64 bits of `x : XReg` without reading `x`
(and is a pure non-faulting ALU or unindexed/other load). -/
def dirKillsReg (d : Directive) (x : XReg) : Bool :=
  match aluRW? d with
  | some (rds, some wr) => decide (wr = x) && !(rds.contains (.reg x))
  | _ =>
    match pairCand? d with
    | some (.load _ dst b _) =>
      regOrZrConflictsBase dst (.low (.reg x) .W64) && b != .low (.reg x) .W64
    | _ =>
      match otherLoadRW? d with
      | some (rds, some wr) => decide (wr = x) && !(rds.contains (.reg x))
      | _ => false

/-- True iff `c.toDir` and `d` provably commute (`[c.toDir, d] ↔ [d, c.toDir]`) in `armMach`. -/
def dirCommutesWithCand (c : PairCand) (d : Directive) : Bool :=
  match aluRW? d with
  | some (rds, wr?) =>
    match c with
    | .store _ src base _ => !optXRegConflictsBase wr? base && !optXRegConflictsZr wr? src
    | .load _ dst base _ =>
      !optXRegConflictsBase wr? base && !optXRegConflictsZr wr? dst && !zrInReads dst rds
  | none =>
    match pairCand? d with
    | some c2 =>
      match c, c2 with
      | .load _ r1 b1 _, .load _ r2 b2 _ =>
        !regOrZrConflictsBase r1 b2 && !regOrZrConflictsBase r2 b1 && !regOrZrConflictsReg r1 r2
      | .store w1 _ b1 o1, .store w2 _ b2 o2 => decide (b1 = b2) && offDisjoint o1 w1 o2 w2
      | .store w1 s1 b1 o1, .load w2 r2 b2 o2 =>
        decide (b1 = b2) && offDisjoint o1 w1 o2 w2 &&
          !regOrZrConflictsBase r2 b1 && !regOrZrConflictsReg r2 s1
      | .load w1 r1 b1 o1, .store w2 s2 b2 o2 =>
        decide (b1 = b2) && offDisjoint o1 w1 o2 w2 &&
          !regOrZrConflictsBase r1 b2 && !regOrZrConflictsReg r1 s2
    | none =>
      match pairMemPair? d with
      | some p2 =>
        match c, p2 with
        | .load _ r1 b1 _, .ldp _ t1 t2 b2 _ =>
          !regOrZrConflictsBase r1 b2 && !regOrZrConflictsBase t1 b1 &&
          !regOrZrConflictsBase t2 b1 && !regOrZrConflictsReg r1 t1 && !regOrZrConflictsReg r1 t2
        | .store w1 _ b1 o1, .stp w2 _ _ b2 o2 =>
          decide (b1 = b2) &&
            offDisjointBytes o1 (regWidthScale w1).toNat o2 (2 * (regWidthScale w2).toNat)
        | .store w1 s1 b1 o1, .ldp w2 t1 t2 b2 o2 =>
          decide (b1 = b2) &&
            offDisjointBytes o1 (regWidthScale w1).toNat o2 (2 * (regWidthScale w2).toNat) &&
            !regOrZrConflictsBase t1 b1 && !regOrZrConflictsBase t2 b1 &&
            !regOrZrConflictsReg t1 s1 && !regOrZrConflictsReg t2 s1
        | .load w1 r1 b1 o1, .stp w2 s1 s2 b2 o2 =>
          decide (b1 = b2) &&
            offDisjointBytes o1 (regWidthScale w1).toNat o2 (2 * (regWidthScale w2).toNat) &&
            !regOrZrConflictsBase r1 b2 && !regOrZrConflictsReg r1 s1 && !regOrZrConflictsReg r1 s2
      | none =>
        match c, otherLoadRW? d with
        | .load _ r1 b1 _, some (rds, wr?) =>
          !zrInReads r1 rds && !optXRegConflictsBase wr? b1 && !optXRegConflictsZr wr? r1
        | _, _ => false

/-- True iff `d` is a pure instruction recognized by `pairWindow?` (ALU, `PairCand`, `LDP`/`STP`,
or non-pair load). Always implies `(∃ i, d = .instr i) ∧ isPairMidDir d = true`. -/
def isPureMidElem (d : Directive) : Bool :=
  (aluRW? d).isSome || (pairCand? d).isSome || (pairMemPair? d).isSome || (otherLoadRW? d).isSome

/-- Bounded `k ≤ 6` commuting split matcher (`3 ≤ orig.length ≤ 8`): returns `(sinkMid, dp, mid)`
where `orig = d1 :: mid ++ [d2]`, `pairStep? d1 d2 = some dp`, and `sinkMid = true` means `c2`
commutes left across `mid` (`dp :: mid`, preferred so `mid` can keep pairing with following ops)
while `sinkMid = false` means `c1` commutes right across `mid` (`mid ++ [dp]`). -/
def pairGapSplit? (orig : List Directive) : Option (Bool × Directive × List Directive) :=
  if 3 ≤ orig.length ∧ orig.length ≤ 8 then
    List.casesOn orig none fun d1 tail =>
      List.casesOn tail.reverse none fun d2 midRev =>
        let mid := midRev.reverse
        Option.casesOn (pairCand? d1) none fun c1 =>
          Option.casesOn (pairCand? d2) none fun c2 =>
            Option.casesOn (pairStep? d1 d2) none fun dp =>
              if mid.all (dirCommutesWithCand c2) then some (true, dp, mid)
              else if mid.all (dirCommutesWithCand c1) then some (false, dp, mid)
              else none
  else none

/-- O(min n ds.length) check for `n ≤ ds.length` without traversing the full directive list. -/
def hasLenAtLeast {α : Type} : Nat → List α → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | n + 1, _ :: rest => hasLenAtLeast n rest

/-- Fast O(k) pre-filter: true iff `c0` has a same-kind, same-width, same-base `PairCand`
within the next `n` instructions of `rest` that satisfies `pairStep?`. -/
def hasGapPartner (d0 : Directive) (c0 : PairCand) : Nat → List Directive → Bool
  | 0, _ | _, [] => false
  | n + 1, d :: rest =>
    let hit := Option.casesOn (pairCand? d) false fun c1 =>
      PairCand.casesOn c0
        (fun w1 _ b1 _ => PairCand.casesOn c1
          (fun w2 _ b2 _ => w1 == w2 && b1 == b2 && (pairStep? d0 d).isSome) (fun _ _ _ _ => false))
        (fun w1 _ b1 _ => PairCand.casesOn c1 (fun _ _ _ _ => false)
          (fun w2 _ b2 _ => w1 == w2 && b1 == b2 && (pairStep? d0 d).isSome))
    hit || hasGapPartner d0 c0 n rest

/-- True iff `pairGapSplit? orig` succeeds and its paired offset is `2 * scale`-aligned
(e.g. `#0/#8` for `.W64` or `#0/#4` for `.W32`), avoiding stranding adjacent offsets. -/
def pairGapAligned (orig : List Directive) : Bool :=
  Option.casesOn (pairGapSplit? orig) false fun p =>
    Option.casesOn (pairMemPair? p.2.1) false fun pm =>
      PairMemPair.casesOn pm
        (fun w _ _ _ lo => decide (lo.toInt % (2 * regWidthScale w) = 0))
        (fun w _ _ _ lo => decide (lo.toInt % (2 * regWidthScale w) = 0))

/-- Scan `ds` for the shortest gap `k ∈ [1, 6]` matching `pairGapSplit?`,
preferring `2 * scale`-aligned pairs first to avoid stranding adjacent offsets. -/
def findGapLen? (ds : List Directive) : Option Nat :=
  List.casesOn ds none fun d0 t1 => List.casesOn t1 none fun d1 rest =>
    Option.casesOn (pairCand? d0) none fun c0 =>
      if !hasGapPartner d0 c0 6 rest then none
      else
        let ds8 := d0 :: d1 :: rest.take 6
        let n := ds8.length
        let rec go (alignedOnly : Bool) : Nat → Option Nat
          | 0 => none
          | k + 1 =>
            let len := 8 - k
            if len ≤ n &&
               (if alignedOnly then pairGapAligned (ds8.take len)
                else (pairGapSplit? (ds8.take len)).isSome) then some len
            else go alignedOnly k
        Option.casesOn (go true 6) (go false 6) some

/-- Fuel-bounded structurally recursive worker for `pairLocal` (kernel-reducible). -/
def pairLocalAux : Nat → List Directive → List Directive
  | 0, ds => ds
  | _, [] => []
  | _, [d] => [d]
  | fuel + 1, d1 :: d2 :: rest =>
    Option.casesOn (pairStep? d1 d2)
      (let ds := d1 :: d2 :: rest
       Option.casesOn (findGapLen? ds) (d1 :: pairLocalAux fuel (d2 :: rest)) fun len =>
         if 3 ≤ len ∧ len ≤ ds.length then
           Option.casesOn (pairGapSplit? (ds.take len)) (d1 :: pairLocalAux fuel (d2 :: rest))
             fun p => Bool.casesOn p.1
               (pairLocalAux fuel p.2.2 ++ [p.2.1] ++ pairLocalAux fuel (ds.drop len))
               (p.2.1 :: pairLocalAux fuel (p.2.2 ++ ds.drop len))
         else d1 :: pairLocalAux fuel (d2 :: rest))
      fun dp => dp :: pairLocalAux fuel rest

/-- Local pairing pass (`pairStep?` + commuting `pairGapSplit?` with sinking into `rest` and
recursive pairing of hoisted `mid`), used inside windows and shifted struct-anchor clusters. -/
def pairLocal (ds : List Directive) : List Directive :=
  pairLocalAux ds.length ds

/-- Two-pass local pairing so pairs exposed after a first commuting hoist/sink also fuse. -/
def pairLocal2 (ds : List Directive) : List Directive :=
  pairLocal (pairLocal ds)

/-- Windowed multi-pair commuting matcher (`3 ≤ orig.length ≤ 16`): runs `pairLocal2` over a
pure window starting and ending at `PairCand`s whenever it strictly reduces instruction count. -/
def pairWindow? (orig : List Directive) : Option (List Directive) :=
  if 3 ≤ orig.length ∧ orig.length ≤ 16 then
    List.casesOn orig none fun d0 _ =>
      List.casesOn orig.reverse none fun dLast _ =>
        if (pairCand? d0).isSome && (pairCand? dLast).isSome && orig.all isPureMidElem then
          let out := pairLocal2 orig
          if 1 ≤ out.length && out.length < orig.length then some out else none
        else none
  else none

/-- Convert an `ExtendAmount` in `E0..E3` to `MemExtendAmount`. -/
def extToMemExt? (a : ExtendAmount) : Option MemExtendAmount :=
  ExtendAmount.casesOn a (some .E0) (some .E1) (some .E2) (some .E3) none

/-- Convert an `Int64` shift in `0..3` to `MemExtendAmount`. -/
def int64ToMemExt? (i : Int64) : Option MemExtendAmount :=
  if i == 0 then some .E0
  else if i == 1 then some .E1
  else if i == 2 then some .E2
  else if i == 3 then some .E3
  else none

/-- Extract `(rd, rb, ri, zext, amt)` from a flag-free 64-bit indexed address computation
`ADD rd, rb, ri, lsl #amt` or `ADD rd, rb, wi, uxtw #amt`. -/
def addIdxExpr? (d : Directive) : Option (XReg × XReg × XReg × Bool × MemExtendAmount) :=
  let R := Option (XReg × XReg × XReg × Bool × MemExtendAmount)
  Kraken.Directive.casesOn d
    (fun ins => RegWidth.casesOn (motive := fun w => Operation w → R) ins.operation_size
      (fun _ => none) (fun op =>
        let n : R := none
        let f1 {α : Type} (_ : α) := n; let f2 {α β : Type} (_ : α) (_ : β) := n
        let f3 {α β γ : Type} (_ : α) (_ : β) (_ : γ) := n
        let f4 {α β γ δ : Type} (_ : α) (_ : β) (_ : γ) (_ : δ) := n
        @Operation.casesOn (fun _ _ => R) .W64 op
          f2 f2 f2 f2 f3 f3 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f3
          (fun {w} dst rn rhs => RegWidth.casesOn (motive := fun w => RegOrSp w → RegOrSp w → R) w
            (fun _ _ => n) (fun dst rn => Option.casesOn (regOrSpNonSpDst? dst) n fun rdX =>
              Option.casesOn (regOrSpNonSpDst? rn) n fun rbX =>
                ExtOrImmReg.casesOn rhs (fun er => RegWidth.casesOn er.reg.1
                  (Option.casesOn (regOrZrXReg? er.reg.2) n fun riX =>
                    ExtendType.casesOn er.ext.type n n n n
                      ((extToMemExt? er.ext.amount).map fun amt => (rdX, rbX, riX, true, amt))
                      n n n) n) (fun _ => n)) dst rn)
          (fun {w} dst rn sr => RegWidth.casesOn (motive := fun w => RegOrZr w → RegOrZr w →
              ShiftRegExpr w → R) w (fun _ _ _ => n)
            (fun dst rn sr => Option.casesOn (regOrZrXReg? dst) n fun rdX =>
              Option.casesOn (regOrZrXReg? rn) n fun rbX =>
                Option.casesOn (regOrZrXReg? sr.reg) n fun riX => ShiftType.casesOn sr.shift
                  ((int64ToMemExt? sr.amount).map fun amt => (rdX, rbX, riX, false, amt)) n n n)
            dst rn sr)
          f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f4 f4 f3 f3 f4 f4 f4 f4
          f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f4 f4 f4 f2 f2 f2 f2 f2 f2 f4
          f3 f3 f3 f3 f3 f3 f3 f4 f4 f4 f4 f4 f4 f4 f4 f2 f2 f1 f2 f1 f1 f1 f1 f2 f2 f3 f3
          n f2 f1 f1 n)
      ins.operation)
    (fun _ => none) (fun _ => none) (fun _ _ => none)
    (fun _ _ => none) (fun _ => none) (fun _ => none)

/-- Rebase a `PairCand` directive to base `newBase` (preserving width, transfer reg, offset). -/
def rebaseCandDir (newBase : RegOrSp .W64) (c : PairCand) : Directive :=
  PairCand.casesOn c
    (fun w src _ off => .instr ⟨w, .STR src (mkUnindexedImm newBase off)⟩)
    (fun w dst _ off => .instr ⟨w, .LDR dst (.addr (mkUnindexedImm newBase off))⟩)

/-- Duplicate `ADD rd, rb, ri, lsl/uxtw #amt` CSE + `LDP`/`STP` pairing (e.g.
`kissat_search_propagate` `ad20..ad30`): matches `d_add1 :: pre ++ [d_mem1, d_add2, d_mem2]`
(`4 ≤ orig.length ≤ 8`) where `d_add2` recomputes the identical address into `rd2`, rebases
`d_mem2` onto `rd1`, pairs `[d_mem1, d_mem2']`, and replaces `d_add2` with `mov rd2, rd1`
(or drops it entirely when `d_mem2` overwrites `rd2`). -/
def pairDupAddIdx? (orig : List Directive) : Option (List Directive) :=
  if 4 ≤ orig.length ∧ orig.length ≤ 8 then
    match orig with
    | dAdd1 :: rest =>
      match rest.reverse with
      | dMem2 :: dAdd2 :: dMem1 :: preRev =>
        let pre := preRev.reverse
        match addIdxExpr? dAdd1, addIdxExpr? dAdd2, pairCand? dMem1, pairCand? dMem2 with
        | some (rd1, rb1, ri1, z1, a1), some (rd2, rb2, ri2, z2, a2), some c1, some c2 =>
          if rd1 != rb1 && rd1 != ri1 && rd2 != rd1 &&
             rb1 == rb2 && ri1 == ri2 && z1 == z2 && a1 == a2 &&
             pre.all (fun d => dirNoWriteReg d rd1 && dirNoWriteReg d rb1 && dirNoWriteReg d ri1) &&
             dirNoWriteReg dMem1 rd1 && dirNoWriteReg dMem1 rb1 && dirNoWriteReg dMem1 ri1 then
            let b1 : RegOrSp .W64 := .low (.reg rd1) .W64
            let b2 : RegOrSp .W64 := .low (.reg rd2) .W64
            let baseOk := match c1, c2 with
              | .store _ _ cb1 _, .store _ _ cb2 _ => decide (cb1 = b1 ∧ cb2 = b2)
              | .load _ _ cb1 _, .load _ _ cb2 _ => decide (cb1 = b1 ∧ cb2 = b2)
              | _, _ => false
            if baseOk then
              match pairStep? dMem1 (rebaseCandDir b1 c2) with
              | some dp =>
                match c1, c2 with
                | .load _ r1 _ _, .load _ r2 _ _ =>
                  if regOrZrConflictsBase r2 b2 then
                    some (dAdd1 :: (pre ++ [dp]))
                  else if !regOrZrConflictsBase r1 b1 && !regOrZrConflictsBase r2 b1 then
                    some (dAdd1 :: (pre ++ [dp, mkMov64 rd2 rd1]))
                  else if !regOrZrConflictsBase r1 b2 then
                    some (dAdd1 :: (pre ++ [mkMov64 rd2 rd1, dp]))
                  else none
                | .store _ s1 _ _, .store _ s2 _ _ =>
                  if !regOrZrConflictsBase s2 b2 then
                    some (dAdd1 :: (pre ++ [dp, mkMov64 rd2 rd1]))
                  else if !regOrZrConflictsBase s1 b2 then
                    some (dAdd1 :: (pre ++ [mkMov64 rd2 rd1, dp]))
                  else none
                | _, _ => none
              | none => none
            else none
          else none
        | _, _, _, _ => none
      | _ => none
    | [] => none
  else none

/-- True iff `o` exceeds the direct 7-bit scaled `LDP`/`STP` upper limit for width `w` and fits in
an unshifted 12-bit `ADD` immediate (`< 4096`). -/
def isOobAnchorOff (w : RegWidth) (o : Int64) : Bool :=
  let hi : Int := if w == .W32 then 252 else 504
  decide (hi < o.toInt ∧ o.toInt < 4096)

/-- Check that shifting offset `o` by `-anchor` yields a non-negative, width-aligned offset
within the signed 7-bit pair limit (`≤ 252` for `.W32`, `≤ 504` for `.W64`). -/
def shiftedOffOk (anchor : Int64) (w : RegWidth) (o : Int64) : Bool :=
  let d := o.toInt - anchor.toInt
  let sc := regWidthScale w
  let hi : Int := if w == .W32 then 252 else 504
  decide (0 ≤ d ∧ d ≤ hi ∧ d % sc = 0)

/-- Rewrite a `PairCand` on `xb` to `[ra, #(o - anchor)]`, leaving pure ALU ops untouched. -/
def shiftAnchorDir (ra xb : XReg) (anchor : Int64) (d : Directive) : Directive :=
  Option.casesOn (pairCand? d) d fun c => PairCand.casesOn c
    (fun w src b o => if b == .low (.reg xb) .W64 then
      .instr ⟨w, .STR src (mkUnindexedImm (.low (.reg ra) .W64) (o - anchor))⟩ else d)
    (fun w dst b o => if b == .low (.reg xb) .W64 then
      .instr ⟨w, .LDR dst (.addr (mkUnindexedImm (.low (.reg ra) .W64) (o - anchor)))⟩ else d)

/-- Compute a valid anchor offset (`0 < anchor < 4096`, aligned to 8 if any `.W64` op is present)
from a cluster of directives on base `xb`. -/
def clusterAnchorOff? (xb : XReg) (cl : List Directive) : Option Int64 :=
  let info := cl.foldl (fun (acc : Option Int × Bool) d =>
    Option.casesOn (pairCand? d) acc fun c =>
      let onC (w : RegWidth) (b : RegOrSp .W64) (o : Int64) :=
        if b == .low (.reg xb) .W64 then
          (Option.casesOn acc.1 (some o.toInt) fun cur => some (min cur o.toInt),
           acc.2 || (w == .W64))
        else acc
      PairCand.casesOn c (fun w _ b o => onC w b o) (fun w _ b o => onC w b o)) (none, false)
  Option.casesOn info.1 none fun minO =>
    let align : Int := if info.2 then 8 else 4
    let a := minO - (minO % align)
    if 0 < a ∧ a < 4096 then some (Int64.ofInt a) else none

/-- Check whether every directive `d` in `cl` is either a valid shifted `PairCand` on `xb` or a
pure ALU op (`aluRW?`) not writing `xb`. -/
def validAnchorElem (xb : XReg) (anchor : Int64) (d : Directive) : Bool :=
  Option.casesOn (pairCand? d)
    (Option.casesOn (aluRW? d) false fun p => p.2 != some xb)
    fun c => PairCand.casesOn c
      (fun w _ b o => decide (b = .low (.reg xb) .W64) && shiftedOffOk anchor w o)
      (fun w dst b o => decide (b = .low (.reg xb) .W64) && shiftedOffOk anchor w o &&
        !regOrZrConflictsBase dst (.low (.reg xb) .W64))

/-- Check whether every directive `d` in `cl` is either a valid shifted `PairCand` on `xb`
whose value/dest does not touch `xb`, or a pure ALU op neither reading nor writing `xb`. -/
def validAnchorSelfElem (xb : XReg) (anchor : Int64) (d : Directive) : Bool :=
  Option.casesOn (pairCand? d)
    (Option.casesOn (aluRW? d) false fun p => !(p.1.contains (.reg xb)) && p.2 != some xb)
    fun c => PairCand.casesOn c
      (fun w src b o => decide (b = .low (.reg xb) .W64) && shiftedOffOk anchor w o &&
        !regOrZrConflictsBase src (.low (.reg xb) .W64))
      (fun w dst b o => decide (b = .low (.reg xb) .W64) && shiftedOffOk anchor w o &&
        !regOrZrConflictsBase dst (.low (.reg xb) .W64))

/-- Extract `(xb, o0)` when `d` is an out-of-range `PairCand` on GPR base `xb` (`< 4096`). -/
def oobCandBaseOff? (d : Directive) : Option (XReg × Int64) :=
  let onC (w : RegWidth) (b : RegOrSp .W64) (o0 : Int64) : Option (XReg × Int64) :=
    RegOrSp.casesOn (motive := fun _ _ => Option (XReg × Int64)) b fun rb _ =>
      XRegOrSp.casesOn rb (fun xb => if isOobAnchorOff w o0 then some (xb, o0) else none) none
  Option.casesOn (pairCand? d) none fun c =>
    PairCand.casesOn c (fun w _ b o0 => onC w b o0) (fun w _ b o0 => onC w b o0)

/-- Check the `init` prefix of Mode 3A (self-anchored `LDR` cluster). -/
def pairAnchorSelfInitOk (ra xb : XReg) (anchor : Int64) (init : List Directive) : Bool :=
  if ra == xb then init.all (validAnchorSelfElem xb anchor)
  else init.all (fun d => validAnchorElem xb anchor d && dirNoTouchReg d ra)

/-- Check Mode 3A (self-anchored `LDR` cluster): `orig` starts with an OOB `PairCand` on `xb`,
ends with `LDR ra, [xb, #oLast]` (either `ra ≠ xb` untouched in `init`, or `ra = xb` used only
as base in `init`), and shifting to `ra` + `pairLocal2` strictly saves insns
(`1 + paired.length < orig.length`). -/
def pairAnchorSelf? (orig : List Directive) : Option (List Directive) :=
  if 3 ≤ orig.length ∧ orig.length ≤ 32 then
    match orig, orig.reverse with
    | d0 :: _, dLast :: initRev =>
      match oobCandBaseOff? d0, pairCand? dLast with
      | some (xb0, _), some (.load wLast (.low (.reg ra) _) (.low (.reg xb) .W64) oLast) =>
        if xb0 == xb then
          match clusterAnchorOff? xb orig with
          | none => none
          | some anchor =>
            if shiftedOffOk anchor wLast oLast &&
                pairAnchorSelfInitOk ra xb anchor initRev.reverse then
              let paired := pairLocal2 (orig.map (shiftAnchorDir ra xb anchor))
              if 1 + paired.length < orig.length then
                some (mkAddImm64 ra xb anchor :: paired) else none
            else none
        else none
      | _, _ => none
    | _, _ => none
  else none

/-- Candidate anchor registers for Mode 3B killed-register anchoring (preferring scratch `X16`,
then `X17`, then caller-saved GPRs). -/
def anchorKillCands : List XReg :=
  [.X16, .X17, .X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7, .X8, .X9, .X10, .X11, .X12, .X13, .X14, .X15]

/-- Split a prefix before `kill_ra` into `(cluster, mid)` where `cluster` is the maximal prefix of
`validAnchorElem xb anchor` directives trimmed to end at a `PairCand`. -/
def splitClusterMid (xb : XReg) (anchor : Int64) (ds : List Directive) :
    List Directive × List Directive :=
  let rec takeValid : List Directive → List Directive → List Directive × List Directive
    | [], acc => (acc.reverse, [])
    | d :: rest, acc =>
      if validAnchorElem xb anchor d then takeValid rest (d :: acc)
      else (acc.reverse, d :: rest)
  let (cand, rest) := takeValid ds []
  let rec trimRev : List Directive → List Directive → List Directive × List Directive
    | [], midAcc => ([], midAcc)
    | d :: revRest, midAcc =>
      if (pairCand? d).isSome then ((d :: revRest).reverse, midAcc)
      else trimRev revRest (d :: midAcc)
  let (cl, trail) := trimRev cand.reverse []
  (cl, trail ++ rest)

/-- Helper for Mode 3B given explicit `(prefix, killDir, tail)` decomposition. -/
def pairAnchorKilledAux? (pref : List Directive) (killDir : Directive) (tail : List Directive) :
    Option (List Directive) :=
  match pref with
  | [] => none
  | d0 :: _ =>
    match oobCandBaseOff? d0 with
    | none => none
    | some (xb, o0) =>
      match clusterAnchorOff? xb (pref.takeWhile fun d =>
          match pairCand? d with
          | some (.store _ _ b o) | some (.load _ _ b o) =>
            decide (b = .low (.reg xb) .W64) &&
            decide (o0.toInt - 252 ≤ o.toInt ∧ o.toInt ≤ o0.toInt + 504)
          | none => (aluRW? d).isSome) with
      | none => none
      | some anchor =>
        let (cl, mid) := splitClusterMid xb anchor pref
        if 3 ≤ cl.length && cl.length ≤ 32 && mid.length ≤ 16 then
          match anchorKillCands.find? fun ra =>
            ra != xb && dirKillsReg killDir ra && cl.all (dirNoTouchReg · ra) &&
            mid.all (dirNoReadReg · ra) with
          | none => none
          | some ra =>
            let paired := pairLocal2 (cl.map (shiftAnchorDir ra xb anchor))
            if 1 + paired.length < cl.length then
              some (mkAddImm64 ra xb anchor :: (paired ++ mid ++ [killDir] ++ tail)) else none
        else none

/-- Check Mode 3B (killed-register anchoring): `orig` is `cl ++ mid ++ [killDir, dLast]` (preferred
when `killDir` precedes `dLast`) or `cl ++ mid ++ [killDir]` (when `killDir` is `pairCand?`). -/
def pairAnchorKilled? (orig : List Directive) : Option (List Directive) :=
  if 4 ≤ orig.length ∧ orig.length ≤ 50 then
    match orig.reverse with
    | dLast :: pref1Rev =>
      if (pairCand? dLast).isSome then
        let tryPrev := match pref1Rev with
          | dKill :: pref2Rev => pairAnchorKilledAux? pref2Rev.reverse dKill [dLast]
          | [] => none
        match tryPrev with
        | some out => some out
        | none => pairAnchorKilledAux? pref1Rev.reverse dLast []
      else none
    | [] => none
  else none

/-- Check Mode 3C (reversible base-shift anchoring): `orig` starts with an OOB `PairCand` on `xb`,
ends with a `PairCand` on `xb`, no instruction in `orig` touches `xb` except as base `[xb, #o]`,
and `ADD xb, xb, #anchor; pairLocal2 shifted; SUB xb, xb, #anchor` strictly saves instructions
(`2 + paired.length < orig.length`, i.e., `≥ 3` pairs). -/
def pairAnchorRev? (orig : List Directive) : Option (List Directive) :=
  if 5 ≤ orig.length ∧ orig.length ≤ 32 then
    match orig, orig.reverse with
    | d0 :: _, dLast :: _ =>
      match oobCandBaseOff? d0, pairCand? dLast with
      | some (xb, _), some _ =>
        match clusterAnchorOff? xb orig with
        | none => none
        | some anchor =>
          if orig.all (validAnchorSelfElem xb anchor) then
            let paired := pairLocal2 (orig.map (shiftAnchorDir xb xb anchor))
            if 2 + paired.length < orig.length then
              some (mkAddImm64 xb xb anchor :: (paired ++ [mkSubImm64 xb xb anchor])) else none
          else none
      | _, _ => none
    | _, _ => none
  else none

/-- Combined out-of-range struct-cluster anchoring matcher (Modes 3A, 3B, 3C). -/
def pairAnchorCluster? (orig : List Directive) : Option (List Directive) :=
  Option.casesOn (pairAnchorSelf? orig)
    (Option.casesOn (pairAnchorKilled? orig) (pairAnchorRev? orig) some) some

/-- True iff `d` is a pure 32/64-bit `LDR`/`STR` with unindexed immediate or register offset. -/
def isPurePairMem (d : Directive) : Bool :=
  Kraken.Directive.casesOn d
    (fun ins =>
      let f1 {α : Type} (_ : α) := false; let f2 {α β : Type} (_ : α) (_ : β) := false
      let f3 {α β γ : Type} (_ : α) (_ : β) (_ : γ) := false
      let f4 {α β γ δ : Type} (_ : α) (_ : β) (_ : γ) (_ : δ) := false
      @Operation.casesOn (fun _ _ => Bool) ins.operation_size ins.operation
        (fun _ src => AddrOrLit.casesOn src isPureUnindexedAddr (fun _ => false))
        (fun _ a => isPureUnindexedAddr a)
        f2 f2 f3 f3 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f3
        f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f4 f4 f3 f3 f4 f4 f4 f4
        f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f4 f4 f4 f2 f2 f2 f2 f2 f2 f4
        f3 f3 f3 f3 f3 f3 f3 f4 f4 f4 f4 f4 f4 f4 f4 f2 f2 f1 f2 f1 f1 f1 f1 f2 f2 f3 f3
        false f2 f1 f1 false)
    (fun _ => false) (fun _ => false) (fun _ _ => false)
    (fun _ _ => false) (fun _ => false) (fun _ => false)

/-- Match `[UBFM rd1, rn, immr, imms; mid; UBFM rd2, rn, immr, imms; ADD_e rd2, rd2, #imm; dMem]`
(where `rd1 ≠ rn`, `mid` does not write `rd1` or `rn`, and `dMem` is a pure memory op) ->
`[UBFM rd1, rn, immr, imms; mid; ADD_e rd2, rd1, #imm; dMem]`. Eliminates duplicate `lsl` before
`add #1` in `kitten_propagate` / `kitten_flip_literal`. -/
def pairDupUbfmAdd? (orig : List Directive) : Option (List Directive) :=
  List.casesOn orig none fun d1 r1 => List.casesOn r1 none fun dMid r2 =>
    List.casesOn r2 none fun d3 r3 => List.casesOn r3 none fun d4 r4 =>
      List.casesOn r4 none fun d5 r5 => List.casesOn r5
        (Option.casesOn (ubfmReg? d1) none fun p1 =>
          Option.casesOn (ubfmReg? d3) none fun p3 =>
            Option.casesOn (addImmShiftReg? d4) none fun p4 =>
              let (w1, rd1, rn1, immr1, imms1) := p1
              let (w3, rd2, rn3, immr3, imms3) := p3
              let (w4, rd4, rn4, imv, sh) := p4
              if w1 = w3 ∧ w1 = w4 ∧ rn1 = rn3 ∧ rd1 ≠ rn1 ∧ immr1 = immr3 ∧ imms1 = imms3 ∧
                 rd4 = rd2 ∧ rn4 = rd2 ∧
                 dirNoWriteReg dMid rd1 = true ∧ dirNoWriteReg dMid rn1 = true ∧
                 isPurePairMem d5 = true then
                some [d1, dMid,
                  .instr ⟨w1, .ADD_e (.low (.reg rd2) w1) (.low (.reg rd1) w1)
                    (.imm { imm := .int64 imv, shift := sh })⟩, d5]
              else none)
        (fun _ _ => none)

/-- Match `[ADD rd1, rb, ri, ext; LDR t1, [rd1, #o1]; ADD rd2, rb, ri, ext; LDR t2, [rd2, #o2]]`
where `t1` overwrites `rd1` (`rd1 ≠ rb, ri, rd2`, while `rd2` may equal `rb` or `ri`) and
rebased `[rd2, #o1]` pairs with `[rd2, #o2]` into `LDP` (`4 -> 2`, zero `mov`). -/
def pairDupAddIdxClob? (orig : List Directive) : Option (List Directive) :=
  List.casesOn orig none fun dAdd1 r1 => List.casesOn r1 none fun dMem1 r2 =>
    List.casesOn r2 none fun dAdd2 r3 => List.casesOn r3 none fun dMem2 r4 =>
      List.casesOn r4
        (Option.casesOn (addIdxExpr? dAdd1) none fun p1 =>
          Option.casesOn (addIdxExpr? dAdd2) none fun p2 =>
            Option.casesOn (pairCand? dMem1) none fun c1 =>
              Option.casesOn (pairCand? dMem2) none fun c2 =>
                PairCand.casesOn c1 (fun _ _ _ _ => none) fun w1 t1 cb1 o1 =>
                  PairCand.casesOn c2 (fun _ _ _ _ => none) fun _ _ cb2 _ =>
                    let (rd1, rb1, ri1, z1, a1) := p1
                    let (rd2, rb2, ri2, z2, a2) := p2
                    let b1 : RegOrSp .W64 := .low (.reg rd1) .W64
                    let b2 : RegOrSp .W64 := .low (.reg rd2) .W64
                    if rd1 != rb1 && rd1 != ri1 && rd2 != rd1 &&
                       rb1 == rb2 && ri1 == ri2 && z1 == z2 && a1 == a2 &&
                       cb1 == b1 && cb2 == b2 && regOrZrConflictsBase t1 b1 then
                      (pairStep? (PairCand.load w1 t1 b2 o1).toDir dMem2).map fun dp => [dAdd2, dp]
                    else none)
        (fun _ _ => none)

/-- Match `dAdd1 :: mid ++ [dAdd2, dLast]` (`4 ≤ orig.length ≤ 8`) where `dAdd1` and `dAdd2`
compute the identical `ADD rd1, rb1, ri1, ext` (`rd1 ≠ rb1, ri1`), no directive in `mid` writes
`rd1`, `rb1`, or `ri1`, and `dLast` is a pure memory op (`isPurePairMem dLast = true`). Elides
the redundant `dAdd2`, and fuses `[dMem1, dLast]` into `[dp]` when `mid` ends in a pairable op. -/
def pairDupAddIdxSame? (orig : List Directive) : Option (List Directive) :=
  if 4 ≤ orig.length ∧ orig.length ≤ 8 then
    List.casesOn orig none fun dAdd1 rest =>
      List.casesOn rest.reverse none fun dLast r1 => List.casesOn r1 none fun dAdd2 midRev =>
        let mid := midRev.reverse
        Option.casesOn (addIdxExpr? dAdd1) none fun p1 =>
          Option.casesOn (addIdxExpr? dAdd2) none fun p2 =>
            let (rd1, rb1, ri1, z1, a1) := p1
            let (rd2, rb2, ri2, z2, a2) := p2
            if rd1 != rb1 && rd1 != ri1 && rd1 == rd2 &&
               rb1 == rb2 && ri1 == ri2 && z1 == z2 && a1 == a2 &&
               isPurePairMem dLast &&
               mid.all (fun d => dirNoWriteReg d rd1 && dirNoWriteReg d rb1 &&
                 dirNoWriteReg d ri1) then
              List.casesOn midRev (some (dAdd1 :: (mid ++ [dLast]))) fun dMem1 preRev =>
                Option.casesOn (pairStep? dMem1 dLast) (some (dAdd1 :: (mid ++ [dLast])))
                  fun dp => some (dAdd1 :: (preRev.reverse ++ [dp]))
            else none
  else none

/-- Unified multi-directive block peephole (`OOB anchor`, `dup ADD_idx CSE`/`clob`/`same`,
`dup UBFM+ADD`, or `k ≤ 6` window). -/
def pairBlock? (orig : List Directive) : Option (List Directive) :=
  Option.casesOn (pairAnchorCluster? orig)
    (Option.casesOn (pairDupAddIdx? orig)
      (Option.casesOn (pairDupAddIdxClob? orig)
        (Option.casesOn (pairDupAddIdxSame? orig)
          (Option.casesOn (pairDupUbfmAdd? orig) (pairWindow? orig) some)
          some) some) some) some

def trimCandRevLen : List Directive → Nat
  | [] => 0
  | d :: rev => if (pairCand? d).isSome then rev.length + 1 else trimCandRevLen rev

def findKillAnchorLen (ds : List Directive) (clLen : Nat) : Nat → Option Nat :=
  let ds50 := ds.take 50; let n := ds50.length
  let rec go : Nat → Option Nat
    | 0 => none
    | rem + 1 =>
      let kIdx := clLen + (16 - rem)
      if kIdx < n then
        let len1 := kIdx + 1; let len2 := kIdx + 2
        if len1 ≤ n && (pairAnchorKilled? (ds50.take len1)).isSome then some len1
        else if len2 ≤ n && (pairAnchorKilled? (ds50.take len2)).isSome then some len2
        else go rem
      else none
  go

def findDupAddLen (ds : List Directive) : Nat → Option Nat :=
  let ds8 := ds.take 8; let n := ds8.length
  if !((ds8.drop 2).any fun d => (addIdxExpr? d).isSome) then fun _ => none
  else let rec go : Nat → Option Nat
    | 0 => none
    | k + 1 => let len := 8 - k
      let sl := ds8.take len
      if len ≤ n &&
         ((pairDupAddIdx? sl).isSome || (pairDupAddIdxClob? sl).isSome ||
          (pairDupAddIdxSame? sl).isSome) then some len else go k
    go

def findWindowLen? (ds : List Directive) : Option Nat :=
  Option.casesOn (findGapLen? ds) none fun gLen =>
    let winLen := trimCandRevLen ((ds.take 12).takeWhile isPureMidElem).reverse
    if gLen < winLen && (pairWindow? (ds.take winLen)).isSome then some winLen else some gLen

/-- Fast O(1)-lookahead block length finder returning `some len` (`2 ≤ len ≤ ds.length`) when
`pairBlock? (ds.take len)` succeeds. -/
def findBlockLen? (ds : List Directive) : Option Nat :=
  List.casesOn ds none fun d0 _ =>
    Option.casesOn (oobCandBaseOff? d0)
      (if (pairCand? d0).isSome then findWindowLen? ds
       else if (addIdxExpr? d0).isSome then findDupAddLen ds 5
       else if (pairDupUbfmAdd? (ds.take 5)).isSome then some 5
       else none)
      fun p =>
        let (xb, o0) := p
        let raw := (ds.take 32).takeWhile fun d =>
          Option.casesOn (pairCand? d)
            (Option.casesOn (aluRW? d) false fun q => q.2 != some xb)
            fun c =>
              let ok (w' : RegWidth) (b : RegOrSp .W64) (o : Int64) :=
                decide (b = .low (.reg xb) .W64) &&
                decide (o0.toInt - 252 ≤ o.toInt ∧ o.toInt ≤ o0.toInt + 504) &&
                decide (0 < o.toInt ∧ o.toInt < 4096) && decide (o.toInt % regWidthScale w' = 0)
              PairCand.casesOn c (fun w' _ b o => ok w' b o) (fun w' _ b o => ok w' b o)
        let clLen := trimCandRevLen raw.reverse
        if 3 ≤ clLen then
          if (pairAnchorSelf? (ds.take clLen)).isSome then some clLen
          else Option.casesOn (findKillAnchorLen ds clLen 17)
            (if 5 ≤ clLen && (pairAnchorRev? (ds.take clLen)).isSome then some clLen
             else findWindowLen? ds) some
        else findWindowLen? ds

/-- Check whether `ds` has a multi-pair block saving `≥ 2` insns (preferred over `3 -> 2`). -/
def findMultiBlockLen? (ds : List Directive) : Option Nat :=
  Option.casesOn (findBlockLen? ds) none fun len =>
    if 4 ≤ len && hasLenAtLeast len ds then
      Option.casesOn (pairBlock? (ds.take len)) none fun out =>
        if out.length + 2 ≤ len then some len else none
    else none

/-- Fuel-bounded worker for `pairDirs` (structurally recursive on `fuel`). -/
def pairDirsAux : Nat → List Directive → List Directive
  | 0, ds => ds
  | _, [] => []
  | _, [d] => [d]
  | _, [d1, d2] => match pairStep? d1 d2 with | some dp => [dp] | none => [d1, d2]
  | fuel + 1, d1 :: d2 :: d3 :: rest =>
    match pairStep? d1 d2 with
    | some dp => dp :: pairDirsAux fuel (d3 :: rest)
    | none =>
      let ds := d1 :: d2 :: d3 :: rest
      match pairStep3? d1 d2 d3 with
      | some (dp1, dp2) =>
        match findMultiBlockLen? ds with
        | some len => match pairBlock? (ds.take len) with
          | some out => out ++ pairDirsAux fuel (ds.drop len)
          | none => dp1 :: dp2 :: pairDirsAux fuel rest
        | none => dp1 :: dp2 :: pairDirsAux fuel rest
      | none =>
        match findBlockLen? ds with
        | some len => match pairBlock? (ds.take len) with
          | some out => out ++ pairDirsAux fuel (ds.drop len)
          | none => d1 :: pairDirsAux fuel (d2 :: d3 :: rest)
        | none => d1 :: pairDirsAux fuel (d2 :: d3 :: rest)

/-- Linear pass replacing pairable `2 -> 1`, `3 -> 2`, and generalized `m -> n` (`k ≤ 6` window,
duplicate `ADD_idx` CSE, and OOB struct-cluster anchor) windows with `STP`/`LDP`. -/
def pairDirs : List Directive → List Directive | [] => [] | ds => pairDirsAux ds.length ds

/-- Chunk witnessing whether directives stayed `.single`, fused `2 -> 1` (`.paired`),
fused `3 -> 2` (`.paired3`), or fused `m -> n` via `pairBlock?` (`.block`). -/
inductive PairChunk where
  | single (d : Directive)
  | paired (d1 d2 dp : Directive) (h : pairStep? d1 d2 = some dp)
  | paired3 (d1 d2 d3 dp1 dp2 : Directive) (h : pairStep3? d1 d2 d3 = some (dp1, dp2))
  | block (orig out : List Directive) (h : pairBlock? orig = some out)

/-- Original directive slice represented by a `PairChunk`. -/
def PairChunk.orig (c : PairChunk) : List Directive :=
  PairChunk.casesOn c (fun d => [d]) (fun d1 d2 _ _ => [d1, d2])
    (fun d1 d2 d3 _ _ _ => [d1, d2, d3]) (fun orig _ _ => orig)

/-- Output directive slice produced by a `PairChunk`. -/
def PairChunk.out (c : PairChunk) : List Directive :=
  PairChunk.casesOn c (fun d => [d]) (fun _ _ dp _ => [dp])
    (fun _ _ _ dp1 dp2 _ => [dp1, dp2]) (fun _ out _ => out)

/-- Fuel-bounded worker for `pairChunks` (structurally recursive on `fuel`). -/
def pairChunksAux : Nat → List Directive → List PairChunk
  | 0, ds => ds.map .single
  | _, [] => []
  | _, [d] => [.single d]
  | _, [d1, d2] => match h : pairStep? d1 d2 with
    | some dp => [.paired d1 d2 dp h] | none => [.single d1, .single d2]
  | fuel + 1, d1 :: d2 :: d3 :: rest =>
    match h : pairStep? d1 d2 with
    | some dp => .paired d1 d2 dp h :: pairChunksAux fuel (d3 :: rest)
    | none =>
      let ds := d1 :: d2 :: d3 :: rest
      match h3 : pairStep3? d1 d2 d3 with
      | some (dp1, dp2) => match findMultiBlockLen? ds with
        | some len => match hb : pairBlock? (ds.take len) with
          | some out => .block (ds.take len) out hb :: pairChunksAux fuel (ds.drop len)
          | none => .paired3 d1 d2 d3 dp1 dp2 h3 :: pairChunksAux fuel rest
        | none => .paired3 d1 d2 d3 dp1 dp2 h3 :: pairChunksAux fuel rest
      | none => match findBlockLen? ds with
        | some len => match hb : pairBlock? (ds.take len) with
          | some out => .block (ds.take len) out hb :: pairChunksAux fuel (ds.drop len)
          | none => .single d1 :: pairChunksAux fuel (d2 :: d3 :: rest)
        | none => .single d1 :: pairChunksAux fuel (d2 :: d3 :: rest)

/-- Decompose `ds` into chunks tracking exact alignment with `pairDirs ds`. -/
def pairChunks : List Directive → List PairChunk | [] => [] | ds => pairChunksAux ds.length ds

/-- True iff `d` can be a memory operand (`d1`/`d2` of `pairStep?`, `d1`/`d3` of `pairStep3?` or
`d2` after an `ADD` in `pairStep3Add?`, or the final directive of `pairBlock?`) or the elided
`ORR wd, wzr, wd` second operand of `selfOrrStep?`. -/
def isPairMemDir (d : Directive) : Bool :=
  let fb (_ : Unit) := isSelfMov32 d || isSelfUbfm64 d
  Kraken.Directive.casesOn d
    (fun ins =>
      let f1 {α : Type} (_ : α) := fb (); let f2 {α β : Type} (_ : α) (_ : β) := fb ()
      let f3 {α β γ : Type} (_ : α) (_ : β) (_ : γ) := fb ()
      let f4 {α β γ δ : Type} (_ : α) (_ : β) (_ : γ) (_ : δ) := fb ()
      @Operation.casesOn (fun _ _ => Bool) ins.operation_size ins.operation
        (fun _ src => AddrOrLit.casesOn src (fun _ => true) (fun _ => fb ())) (fun _ _ => true)
        f2 f2 f3 f3 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f2 f3
        f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f4 f4 f3 f3 f4 f4 f4 f4
        f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f3 f4 f4 f4 f2 f2 f2 f2 f2 f2 f4
        f3 f3 f3 f3 f3 f3 f3 f4 f4 f4 f4 f4 f4 f4 f4 f2 f2 f1 f2 f1 f1 f1 f1
        f2 f2 f3 f3 (fb ()) f2 f1 f1 (fb ()))
    (fun _ => false) (fun _ => false) (fun _ _ => false)
    (fun _ _ => false) (fun _ => false) (fun _ => false)

/-- True iff `d` can appear inside a multi-directive pairing chunk (never a label, NOP,
branch, call, return, or PC-relative op). -/
def isPairMidDir (d : Directive) : Bool :=
  Kraken.Directive.casesOn d
    (fun ins =>
      let f1 {α : Type} (_ : α) := false; let f2 {α β : Type} (_ : α) (_ : β) := false
      let f3 {α β γ : Type} (_ : α) (_ : β) (_ : γ) := false
      let f4 {α β γ δ : Type} (_ : α) (_ : β) (_ : γ) (_ : δ) := false
      let t2 {α β : Type} (_ : α) (_ : β) := true
      let t3 {α β γ : Type} (_ : α) (_ : β) (_ : γ) := true
      let t4 {α β γ δ : Type} (_ : α) (_ : β) (_ : γ) (_ : δ) := true
      @Operation.casesOn (fun _ _ => Bool) ins.operation_size ins.operation
        (fun _ src => AddrOrLit.casesOn src (fun _ => true) fun l =>
          Literal.casesOn l (fun _ => false) (fun _ => true))
        t2 f2 f2 t3 t3 t2 f2 f2 f2 t2 f2 t2 f2 f2 f2 t2 f2 t2 f2 f3
        (fun _ _ rhs => ExtOrImmReg.casesOn rhs (fun _ => true) fun im =>
          ConstExpr.casesOn im.imm (fun _ => true) (fun _ => true) true
            (fun _ _ => true) (fun _ _ => true) (fun _ => true) (fun _ => false))
        t3 t3 t3 t3 t3 t3 t3 t3 t3 t3 t3 t3 t3 t4 t4 t3 t3 t4 t4 t4 t4
        t3 t3 t3 t3 t3 t3 t3 t3 t3 t3 t3 t3 f4 t4 t4 t2 t2 t2 t2 t2 t2 t4
        t3 t3 t3 t3 t3 t3 t3 t4 t4 t4 t4 t4 t4 t4 t4 f2 f2 f1 f2 f1 f1 f1 f1 f2 f2 f3 f3
        false f2 f1 f1 false)
    (fun _ => false) (fun _ => false) (fun _ _ => false)
    (fun _ _ => false) (fun _ => false) (fun _ => false)

end LeanQbe.T.Arm64
end
