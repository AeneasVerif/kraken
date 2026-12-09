/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Quartz.Syntax
import LeanQbe.T.Examples.Quartz.Transform
import LeanQbe.T.Examples.Quartz.Wf
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
import LeanQbe.T.Examples.Quartz.Elab.EnumElab
import LeanQbe.T.Examples.Quartz.Elab.StructElab
import LeanQbe.T.Examples.Quartz.Elab.PackageElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Lean-like Quartz Surface Syntax, Diagnostics, Delaboration & Quasi-Quoting Tests

End-to-end verification of `(quartz| ...)` covering:
1. Core Lean-like syntax for `QExpr`, `QEExpr`, `QFnExpr`, `QFnEExpr`, and `QFn`
   (`let` with `;`/newline/`: T`, `if`/`else if`, `match` for sums/bools/bits/enums,
   tuples & projections, structs/updates/literals, arrays, bit slices/extracts, operators, calls).
2. Quasi-quoting `$e` and `$(e)` splicing (including nested `(quartz| ... $(...) ...)`).
3. Non-trivial RV32I-style ALU circuit written in `(quartz| ...)` with `quartz_package!`,
   `QFns.Wf`, and `<= std3` denotational verification.
4. Delaboration (`#guard_msgs in #check`), `pp.quartz` toggle, opaque-term `$e`/`$(e)` fallback,
   and programmatic `ppExpr` → parse → re-elaborate → `isDefEq` round-trip verification.
5. Localized source-span negative diagnostics (`#guard_msgs` + exact column-span assertions).
6. Kernel `<= std3` axiom audit on all theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Quartz.QuartzTermSyntaxTest

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab

/-! ## 1. Hardware Types (`quartz_enum!`, `quartz_struct!`) -/

quartz_enum! (width := 3) MiniAluOp where
  | add := 0
  | sub := 1
  | bitAnd := 2
  | bitOr := 3
  | bitXor := 4
  | shl := 5
  | shr := 6
  | slt := 7

quartz_struct! Pixel where
  valid : BitVec 1
  red : BitVec 8
  green : BitVec 8
  blue : BitVec 8

quartz_struct! PktHdr where
  tag : BitVec 4
  src : BitVec 8
  dst : BitVec 8

quartz_struct! Pkt where
  hdr : PktHdr
  words : QVec (BitVec 8) 2

/-! ## 2. Pure & Extended Expressions (`let`, `if`/`else if`, Operators, Slices, `++`) -/

private def exprOpsDemo {var fn} (a b : var (.bits 8)) : QExpr var fn (.bits 8) :=
  (quartz| ((a + b) - (a &&& b)) ^^^ ((a ||| 0x0f#8) >>> 1#8))

example : (exprOpsDemo (var := QType.interp) (fn := QType.interpFn) 0x35#8 0x12#8).interp =
    (((0x35#8 + 0x12#8) - (0x35#8 &&& 0x12#8)) ^^^ ((0x35#8 ||| 0x0f#8) >>> 1)) := rfl

-- BitVec MSB-first concatenation `++`, bit slice `e[hi:lo]`, and single-bit extract `e[i]`
private def catAndSliceDemo {var fn} (x : var (.bits 16)) : QExpr var fn (.bits 16) :=
  (quartz| x[7:0] ++ x[15:8])

example : (catAndSliceDemo (var := QType.interp) (fn := QType.interpFn) 0x1234#16).interp =
    0x3412#16 := rfl

private def bitExtractDemo {var fn} (x : var (.bits 8)) : QExpr var fn .bool :=
  (quartz| x[7] && !x[0])

example : (bitExtractDemo (var := QType.interp) (fn := QType.interpFn) 0x80#8).interp = 1#1 := rfl
example : (bitExtractDemo (var := QType.interp) (fn := QType.interpFn) 0x81#8).interp = 0#1 := rfl

-- Dynamic bit index splice `e[$k]` and parametric width literal `1#w`
private def dynBitDemo {var fn} (k : Nat) (x : var (.bits 8)) : QExpr var fn .bool :=
  (quartz| x[$k])

example : (dynBitDemo (var := QType.interp) (fn := QType.interpFn) 3 0x08#8).interp = 1#1 := rfl

private def paramAddOne {var fn} (w : Nat) (x : var (.bits w)) : QExpr var fn (.bits w) :=
  (quartz| x + 1#w)

example : (paramAddOne (var := QType.interp) (fn := QType.interpFn) 8 41#8).interp = 42#8 := rfl

-- Comparisons (`==`, `!=`, `<`, `<=`, `>`, `>=`, signed `.<`, `.<=`, `.>`, `.>=`) & `zext`/`sext`
private def cmpDemo {var fn} (a b : var (.bits 8)) : QExpr var fn .bool :=
  (quartz| (a != b) && ((a .< b) || (a >= 100#8)))

example : (cmpDemo (var := QType.interp) (fn := QType.interpFn) 0xff#8 1#8).interp = 1#1 := rfl
example : (cmpDemo (var := QType.interp) (fn := QType.interpFn) 1#8 1#8).interp = 0#1 := rfl

private def resizeMulDemo {var fn} (a b : var (.bits 4)) : QExpr var fn (.bits 8) :=
  (quartz| mul(8, a, b) + sext(8, a) + zext(8, b))

example : (resizeMulDemo (var := QType.interp) (fn := QType.interpFn) 0xf#4 0x2#4).interp =
    (BitVec.ofNat 8 (15 * 2) + (0xf#4).signExtend 8 + (0x2#4).setWidth 8) := rfl

-- `let` with `;`, layout/newline `let`, optional type annotation, and `else if` chains
private def letLayoutDemo {var fn} (a b : var (.bits 32)) : QEExpr var fn (.bits 32) :=
  (quartz|
    let sum : .bits 32 := a + b
    let diff := a - b;
    let isEq := a == b
    if isEq then 0#32
    else if a < b then diff
    else sum)

example : (letLayoutDemo (var := QType.interp) (fn := QType.interpFn) 10#32 10#32).interp =
    0#32 := rfl
example : (letLayoutDemo (var := QType.interp) (fn := QType.interpFn) 5#32 12#32).interp =
    (5#32 - 12#32) := rfl
example : (letLayoutDemo (var := QType.interp) (fn := QType.interpFn) 20#32 12#32).interp =
    32#32 := rfl

-- No-space `(quartz|let ...)` matching user directive verbatim
private def noSpaceLetDemo {var fn} (x : var (.bits 8)) : QEExpr var fn (.bits 8) :=
  (quartz|let y := x + 1#8 ; y * 2#8)

example : (noSpaceLetDemo (var := QType.interp) (fn := QType.interpFn) 20#8).interp = 42#8 := rfl

/-! ## 3. Tuples, Projections, Structs, Struct Literals, Arrays & `match` -/

private def tupleProjDemo {var fn}
    (t : var (.pair (.bits 8) (.pair (.bits 8) (.bits 8)))) :
    QEExpr var fn (.pair (.bits 8) (.bits 8)) :=
  (quartz|
    let a := t.1
    let b := t.2.1
    let c := t.2.2
    (a + b, b ^^^ c))

example : (tupleProjDemo (var := QType.interp) (fn := QType.interpFn) (3#8, (4#8, 1#8))).interp =
    (7#8, 5#8) := rfl

-- Struct field access `pkt.hdr.src`, multi-field update `{ pkt with ... }`, array index & update
private def pktProcessDemo {var fn} (pkt : var Pkt.qtype) : QEExpr var fn Pkt.qtype :=
  (quartz|
    let s := pkt.hdr.src
    let d := pkt.hdr.dst
    let w0 := pkt.words[0#1]
    let w1 := pkt.words[1#1]
    let ws := pkt.words[0#1 := w0 + w1]
    let pkt1 := { pkt with hdr.src := d, hdr.dst := s, words := ws }
    pkt1)

private def samplePkt : Pkt :=
  { hdr := { tag := 0x5#4, src := 0x11#8, dst := 0x22#8 }
    words := .cons 0x10#8 (.cons 0x05#8 .nil) }

example :
    let out := Pkt.ofQ ((pktProcessDemo (var := QType.interp) (fn := QType.interpFn)
      (Pkt.toQ samplePkt)).interp)
    out.hdr.src = 0x22#8 ∧ out.hdr.dst = 0x11#8 ∧ out.words.getD 0#8 0 = 0x15#8 :=
  ⟨rfl, rfl, rfl⟩

-- Struct literal `{ valid := ..., red := ..., ... }`
private def mkPixelDemo {var fn} (r g b : var (.bits 8)) : QEExpr var fn Pixel.qtype :=
  (quartz|
    let px : Pixel.qtype := { valid := true, red := r, green := g, blue := b }
    px)

example :
    Pixel.ofQ ((mkPixelDemo (var := QType.interp) (fn := QType.interpFn) 1#8 2#8 3#8).interp) =
    ⟨1#1, 1#8, 2#8, 3#8⟩ := rfl

-- `match` on `QType.either` (`inl`/`inr`)
private def eitherMatchDemo {var fn} (s : var (.either (.bits 8) (.bits 16))) :
    QEExpr var fn (.bits 16) :=
  (quartz|
    match s with
    | inl x => zext(16, x) + 1#16
    | inr y => y ^^^ 0x00ff#16)

example : (eitherMatchDemo (var := QType.interp) (fn := QType.interpFn) (Sum.inl 41#8)).interp =
    42#16 := rfl
example :
    (eitherMatchDemo (var := QType.interp) (fn := QType.interpFn) (Sum.inr 0x1200#16)).interp =
    0x12ff#16 := rfl

-- `match` on bit-patterns & booleans & `quartz_enum!` variants
private def bitMatchDemo {var fn} (sel : var (.bits 2)) (a b : var (.bits 8)) :
    QExpr var fn (.bits 8) :=
  (quartz|
    match sel with
    | 0#2 => a + b
    | 1#2 => a - b
    | 2#2 => a &&& b
    | _ => ~~~a)

example : (bitMatchDemo (var := QType.interp) (fn := QType.interpFn) 0#2 10#8 3#8).interp =
    13#8 := rfl
example : (bitMatchDemo (var := QType.interp) (fn := QType.interpFn) 3#2 0x0f#8 0#8).interp =
    0xf0#8 := rfl

private def boolMatchDemo {var fn} (c : var .bool) (a b : var (.bits 8)) :
    QExpr var fn (.bits 8) :=
  (quartz|
    match c with
    | true => a
    | false => b)

example : (boolMatchDemo (var := QType.interp) (fn := QType.interpFn) 1#1 7#8 9#8).interp =
    7#8 := rfl

private def enumMatchDemo {var fn} (op : var MiniAluOp.qtype) (a b : var (.bits 32)) :
    QExpr var fn (.bits 32) :=
  (quartz|
    match op with
    | MiniAluOp.add => a + b
    | MiniAluOp.sub => a - b
    | MiniAluOp.bitAnd => a &&& b
    | MiniAluOp.bitOr => a ||| b
    | MiniAluOp.bitXor => a ^^^ b
    | MiniAluOp.shl => a <<< (b &&& 31#32)
    | MiniAluOp.shr => a >>> (b &&& 31#32)
    | _ => zext(32, a .< b))

example : (enumMatchDemo (var := QType.interp) (fn := QType.interpFn)
    (MiniAluOp.toQ .add) 10#32 32#32).interp = 42#32 := rfl
example : (enumMatchDemo (var := QType.interp) (fn := QType.interpFn)
    (MiniAluOp.toQ .slt) 0xffffffff#32 1#32).interp = 1#32 := rfl

/-! ## 4. Quasi-Quoting Splicing (`$e`, `$(e)`, Nested `(quartz| ... $(...) ...)`) -/

-- Combinator written using `$e` splicing
private def qMux32 {var fn} (c : QExpr var fn .bool)
    (t f : QExpr var fn (.bits 32)) : QExpr var fn (.bits 32) :=
  (quartz| if $c then $t else $f)

-- Splicing Lean `QExpr` variables, compound calls, `QEExpr` bodies, and nested `(quartz| ...)`
private def spliceDemo {var fn} (x y : QExpr var fn (.bits 32))
    (extra : QEExpr var fn (.bits 32)) : QEExpr var fn (.bits 32) :=
  (quartz|
    let lo := $x + $y
    let nested := $((quartz| $x ^^^ 0xff#32))
    let fromExt := $extra
    let picked := $(qMux32 (quartz| lo == 0#32) (quartz| nested) (quartz| fromExt))
    picked + 1#32)

example :
    (spliceDemo (var := QType.interp) (fn := QType.interpFn)
      (.const 0#32) (.const 0#32) (.ret (.const 99#32))).interp = 0x100#32 := rfl
example :
    (spliceDemo (var := QType.interp) (fn := QType.interpFn)
      (.const 1#32) (.const 2#32) (.ret (.const 99#32))).interp = 100#32 := rfl

-- Splice + field projection `$px.red`
private def spliceFieldDemo {var fn} (px : QExpr var fn Pixel.qtype) : QExpr var fn (.bits 8) :=
  (quartz| $px.red + $px.blue)

example : (spliceFieldDemo (var := QType.interp) (fn := QType.interpFn)
    (.const (Pixel.toQ ⟨1#1, 10#8, 20#8, 32#8⟩))).interp = 42#8 := rfl

/-! ## 5. Higher-Order `QFn` Lambdas, Function Calls & `quartz_package!` Circuit -/

private def addHelperFn {var : QType → Type} : QFn var (.pair (.bits 32) (.bits 32)) (.bits 32) :=
  (quartz| fun p => p.1 + p.2)

private def subHelperFn {var : QType → Type} : QFn var (.pair (.bits 32) (.bits 32)) (.bits 32) :=
  (quartz| fun (p : .pair (.bits 32) (.bits 32)) => p.1 - p.2)

quartz_struct! AluReq where
  op : MiniAluOp
  lhs : BitVec 32
  rhs : BitVec 32

quartz_struct! AluResp where
  result : BitVec 32
  isZero : BitVec 1

private def miniAluFn {var : QType → Type} : QFn var AluReq.qtype AluResp.qtype :=
  (quartz| fun req =>
    let op := req.op
    let a := req.lhs
    let b := req.rhs
    let res :=
      if op == MiniAluOp.add then addHelperFn(a, b)
      else if op == MiniAluOp.sub then subHelperFn(a, b)
      else if op == MiniAluOp.bitAnd then a &&& b
      else if op == MiniAluOp.bitOr then a ||| b
      else if op == MiniAluOp.bitXor then a ^^^ b
      else if op == MiniAluOp.shl then a <<< (b &&& 31#32)
      else if op == MiniAluOp.shr then a >>> (b &&& 31#32)
      else zext(32, a .< b)
    let out : AluResp.qtype := { result := res, isZero := !res }
    out)

quartz_package! mini_alu_pkg from miniAluFn

private def evalMiniAlu (op : MiniAluOp) (a b : BitVec 32) : AluResp :=
  AluResp.ofQ ((mini_alu_pkg QType.interp QType.interpFn).interp (AluReq.toQ ⟨op, a, b⟩))

example : evalMiniAlu .add 10#32 32#32 = ⟨42#32, 0#1⟩ := rfl
example : evalMiniAlu .sub 42#32 42#32 = ⟨0#32, 1#1⟩ := rfl
example : evalMiniAlu .bitXor 0xff#32 0x0f#32 = ⟨0xf0#32, 0#1⟩ := rfl
example : evalMiniAlu .slt 0xffffffff#32 1#32 = ⟨1#32, 0#1⟩ := rfl

theorem mini_alu_add_ok (a b : BitVec 32) :
    (evalMiniAlu .add a b).result = a + b := rfl

-- Record-projected & spliced callee `$(f)(args)`
private def parametricAdder (w : Nat) {var : QType → Type} :
    QFn var (.pair (.bits w) (.bits w)) (.bits w) :=
  (quartz| fun p => p.1 + p.2)

private def callParamAdder {var : QType → Type} : QFn var (.bits 8) (.bits 8) :=
  (quartz| fun x => $(parametricAdder 8)(x, 1#8))

quartz_package! call_param_adder_pkg from callParamAdder

example : (call_param_adder_pkg QType.interp QType.interpFn).interp 41#8 = 42#8 := rfl

/-! ## 6. Delaboration (`#guard_msgs in #check`) & Precedence / Splice Fallback -/

section DelabTests
variable {var : QType → Type} {fn : QType → QType → Type}
variable (a b c : var (.bits 8)) (x : var (.bits 16)) (px : var Pixel.qtype)
variable (sel : var (.either (.bits 8) (.bits 8)))
variable (e : QExpr var fn (.bits 8))
variable (h : QExpr var fn (.bits 8) → QExpr var fn (.bits 8))

/-- info: (quartz| a + b) : QExpr var fn (QType.bits 8) -/
#guard_msgs in
#check ((quartz| a + b) : QExpr var fn (.bits 8))

/-- info: (quartz| (a + b) * c) : QExpr var fn (QType.bits 8) -/
#guard_msgs in
#check QExpr.binop (var := var) (fn := fn) (QBinop.mul (z := 8))
  (.binop .add (.var a) (.var b)) (.var c)

/-- info: (quartz| a + (b + c)) : QExpr var fn (QType.bits 8) -/
#guard_msgs in
#check QExpr.binop (var := var) (fn := fn) .add (.var a) (.binop .add (.var b) (.var c))

/-- info: (quartz| -(a + b)) : QExpr var fn (QType.bits 8) -/
#guard_msgs in
#check QExpr.unop (var := var) (fn := fn) .opp (.binop .add (.var a) (.var b))

/-- info: (quartz| a != b) : QExpr var fn QType.bool -/
#guard_msgs in
#check ((quartz| a != b) : QExpr var fn .bool)

/-- info: (quartz| x[7:0] ++ x[15:8]) : QExpr var fn (QType.bits (Nat.add 8 8)) -/
#guard_msgs in
#check ((quartz| x[7:0] ++ x[15:8]) : QExpr var fn (.bits 16))

/-- info: (quartz| (a, b, c).2 .1) : QExpr var fn (QType.bits 8) -/
#guard_msgs in
#check ((quartz| (a, b, c).2.1) : QExpr var fn (.bits 8))

/--
info: (quartz| let s := a + b;
  if s == 0#8 then a else s) : QEExpr var fn (QType.bits 8)
-/
#guard_msgs in
#check ((quartz| let s := a + b; if s == 0#8 then a else s) : QEExpr var fn (.bits 8))

/--
info: (quartz| match sel with
      | inl l => l + 1#8
      | inr r => r - 1#8) : QEExpr var fn (QType.bits 8)
-/
#guard_msgs in
#check ((quartz| match sel with | inl l => l + 1#8 | inr r => r - 1#8) : QEExpr var fn (.bits 8))

/--
info: (quartz| let px' := { px with red := a };
  px') : QEExpr var fn Pixel.qtype
-/
#guard_msgs in
#check ((quartz| let px' := { px with red := a }; px') : QEExpr var fn Pixel.qtype)

/--
info: (quartz| fun x => let y := x + 1#8;
      y) : QFn var (QType.bits 8) (QType.bits 8)
-/
#guard_msgs in
#check ((quartz| fun (x : .bits 8) => let y := x + 1#8; y) : QFn var (.bits 8) (.bits 8))

-- Opaque Lean variable falls back cleanly to `$e`; compound Lean term falls back to `$(...)`
/-- info: (quartz| $e + 1#8) : QExpr var fn (QType.bits 8) -/
#guard_msgs in
#check (quartz| $e + 1#8)

/-- info: (quartz| $(h e) + 1#8) : QExpr var fn (QType.bits 8) -/
#guard_msgs in
#check (quartz| $(h e) + 1#8)

-- Disabling `pp.quartz` restores raw AST printing
set_option pp.quartz false in
/-- info: QExpr.binop QBinop.add (QExpr.var a) (QExpr.const 1#8) : QExpr var fn (QType.bits 8) -/
#guard_msgs in
#check ((quartz| a + 1#8) : QExpr var fn (.bits 8))

end DelabTests

/-! ## 7. Programmatic Delaboration Round-Trip Verification (`ppExpr` → re-parse → `isDefEq`) -/

private def roundTripCircuit {var fn}
    (px : var Pixel.qtype)
    (sel : var (.either (.bits 8) (.bits 8)))
    (opaqueE : QExpr var fn (.bits 8)) :
    QEExpr var fn (.pair Pixel.qtype (.bits 8)) :=
  (quartz|
    let r := px.red
    let g := px.green
    let mixed := (r[3:0] ++ g[7:4]) ^^^ $opaqueE
    let chosen :=
      match sel with
      | inl lv => lv + mixed
      | inr rv =>
        if rv != 0#8 && !px.valid then rv - mixed else rv
    let px' := { px with red := chosen }
    (px', chosen))

open Lean Meta Elab Term PrettyPrinter in
#eval show TermElabM Unit from do
  let varSort := Expr.forallE `t (Lean.mkConst ``QType) (.sort 1) .default
  let fnSort := Expr.forallE `a (Lean.mkConst ``QType)
    (Expr.forallE `b (Lean.mkConst ``QType) (.sort 1) .default) .default
  withLocalDeclD `var varSort fun varF =>
  withLocalDeclD `fn fnSort fun fnF =>
  withLocalDeclD `px (mkApp varF (Lean.mkConst ``Pixel.qtype)) fun pxF =>
  withLocalDeclD `sel (mkApp varF (mkApp2 (Lean.mkConst ``QType.either)
    (mkApp (Lean.mkConst ``QType.bits) (mkNatLit 8))
    (mkApp (Lean.mkConst ``QType.bits) (mkNatLit 8)))) fun selF =>
  withLocalDeclD `opaqueE (mkApp3 (Lean.mkConst ``QExpr) varF fnF
    (mkApp (Lean.mkConst ``QType.bits) (mkNatLit 8))) fun opqF => do
    let orig := mkApp5 (Lean.mkConst ``roundTripCircuit) varF fnF pxF selF opqF
    let origUnfolded ← unfoldDefinition orig
    let origTy ← inferType origUnfolded
    let printed := (← PrettyPrinter.ppExpr origUnfolded).pretty
    -- Verify the pretty-printed string actually uses `(quartz| ...)` notation
    unless printed.startsWith "(quartz|" do
      throwError "round-trip check failed: ppExpr did not emit `(quartz| ...)`, got:\n{printed}"
    let env ← getEnv
    let .ok stx := Parser.runParserCategory env `term printed "<roundtrip>"
      | throwError "round-trip check failed: re-parsing failed for:\n{printed}"
    let reElab ← elabTermEnsuringType stx origTy
    synthesizeSyntheticMVarsNoPostponing
    let reElab ← instantiateMVars reElab
    unless ← isDefEq origUnfolded reElab do
      throwError
        "round-trip check failed: re-elaborated term is not defeq!\nPrinted:\n{printed}"

/-! ## 8. Negative Diagnostic Tests (`#guard_msgs`) -/

/-- error: quartz: unknown Quartz variable `missingVar` -/
#guard_msgs in
example {var fn} (a : var (.bits 8)) : QExpr var fn (.bits 8) := (quartz| a + missingVar)

/-- error: quartz: `e` has type `QExpr var fn (QType.bits 8)`, not `var _`; use `$e` to splice it -/
#guard_msgs in
example {var fn} (e : QExpr var fn (.bits 8)) : QExpr var fn (.bits 8) := (quartz| e + 1#8)

/-- error: quartz: width mismatch in `+`: expected `QType.bits 32`, got `QType.bits 8` -/
#guard_msgs in
example {var fn} (a : var (.bits 32)) : QExpr var fn (.bits 32) := (quartz| a + 1#8)

/--
error: quartz: operator `+` expects bitvector type `QType.bits _`, got `QType.bool.pair QType.bool`
-/
#guard_msgs in
example {var : QType → Type} {fn : QType → QType → Type}
    (p : var (.pair .bool .bool)) : QExpr var fn (.bits 8) := (quartz| p + p)

/-- error: quartz: boolean operator `&&`: expected `QType.bool`, got `QType.bits 8` -/
#guard_msgs in
example {var fn} (a : var (.bits 8)) : QExpr var fn .bool := (quartz| a && true)

/-- error: quartz: `if` condition: expected `QType.bool`, got `QType.bits 8` -/
#guard_msgs in
example {var fn} (a : var (.bits 8)) : QExpr var fn (.bits 8) := (quartz| if a then 1#8 else 0#8)

/-- error: quartz: `if` branch type mismatch: expected `QType.bits 8`, got `QType.bits 16` -/
#guard_msgs in
example {var : QType → Type} {fn : QType → QType → Type}
    (c : var .bool) : QExpr var fn (.bits 8) := (quartz| if c then 1#8 else 2#16)

/-- error: quartz: pair projection must be `.1` or `.2`, got `.3` -/
#guard_msgs in
example {var : QType → Type} {fn : QType → QType → Type}
    (p : var (.pair (.bits 8) (.bits 8))) : QExpr var fn (.bits 8) := (quartz| p.3)

/-- error: quartz: struct `Pixel` has no field `bogus` (available: valid, red, green, blue) -/
#guard_msgs in
example {var : QType → Type} {fn : QType → QType → Type}
    (px : var Pixel.qtype) : QExpr var fn (.bits 8) := (quartz| px.bogus)

/-- error: quartz: cannot access field `red` on non-struct Quartz type `QType.bits 8` -/
#guard_msgs in
example {var : QType → Type} {fn : QType → QType → Type}
    (a : var (.bits 8)) : QExpr var fn (.bits 8) := (quartz| a.red)

/-- error: quartz: bit slice `[hi:lo]` requires `hi >= lo` (got `3 < 8`) -/
#guard_msgs in
example {var : QType → Type} {fn : QType → QType → Type}
    (a : var (.bits 16)) : QExpr var fn (.bits 1) := (quartz| a[3:8])

/-- error: quartz: `let` requires an extended Quartz expression (`QEExpr` or `QFnEExpr`) -/
#guard_msgs in
example {var fn} (a : var (.bits 8)) : QExpr var fn (.bits 8) := (quartz| let x := a; x)

/-- error: quartz: expected `;` or newline after `let` binding value -/
#guard_msgs in
example {var fn} (a : var (.bits 8)) : QEExpr var fn (.bits 8) := (quartz| let x := a + 1#8 x)

/-- error: quartz: bit-pattern `match` requires a final wildcard arm `| _ => ...` -/
#guard_msgs in
example {var fn} (a : var (.bits 4)) : QExpr var fn (.bits 8) :=
  (quartz| match a with | 0#4 => 1#8 | 1#4 => 2#8)

/-- error: quartz: `inl`/`inr` match requires `QType.either _ _`, got `QType.bits 8` -/
#guard_msgs in
example {var fn} (a : var (.bits 8)) : QEExpr var fn (.bits 8) :=
  (quartz| match a with | inl x => x | inr y => y)

/-- error: quartz: struct literal for `Pixel` is missing field(s): green, blue -/
#guard_msgs in
example {var fn} : QEExpr var fn Pixel.qtype :=
  (quartz| { valid := true, red := 1#8 })

/-- error: quartz: duplicate field `red` in struct literal for `Pixel` -/
#guard_msgs in
example {var fn} : QEExpr var fn Pixel.qtype :=
  (quartz| { valid := true, red := 1#8, red := 2#8, green := 3#8, blue := 4#8 })

/--
error: Type mismatch
  n
has type
  Nat
but is expected to have type
  QExpr var fn (QType.bits 8)
-/
#guard_msgs in
example {var fn} (n : Nat) : QExpr var fn (.bits 8) := (quartz| $n + 1#8)

/-! ## 9. Exact Source-Span Localization Verification (`CommandElabM` Error Span Checks) -/

open Lean Elab Command in
private meta def assertErrorSpan (label : String) (code : String)
    (expectedSubstr : String) (expectedMsgSubstr : String) : CommandElabM Unit := do
  let env ← getEnv
  let fm := FileMap.ofString code
  let .ok stx := Parser.runParserCategory env `command code s!"<span:{label}>"
    | throwError "span test `{label}` failed to parse:\n{code}"
  let savedLog ← modifyGet fun s => (s.messages, { s with messages := {} })
  let savedFm ← getFileMap
  try
    withReader (fun ctx => { ctx with fileMap := fm }) do
      elabCommand stx
    let errs := (← get).messages.toList.filter (·.severity == .error)
    if errs.isEmpty then
      throwError "span test `{label}` unexpectedly succeeded without error"
    let msg := errs.head!
    let msgStr ← msg.data.toString
    unless (msgStr.splitOn expectedMsgSubstr).length > 1 do
      throwError
        "span test `{label}`: error did not contain `{expectedMsgSubstr}`, got:\n{msgStr}"
    let startOff := fm.ofPosition msg.pos
    let some endPos := msg.endPos
      | throwError "span test `{label}`: error had no `endPos` span!"
    let endOff := fm.ofPosition endPos
    let spanText := String.Pos.Raw.extract code startOff endOff
    unless spanText == expectedSubstr do
      throwError
        "span test `{label}`: expected span `{expectedSubstr}`, got `{spanText}`"
  finally
    modify fun s => { s with messages := savedLog }
    let _ := savedFm

#eval show Lean.Elab.Command.CommandElabM Unit from do
  assertErrorSpan "width_mismatch"
    "example {var fn} (a : var (.bits 32)) : QExpr var fn (.bits 32) := (quartz| a + 1#8)"
    "1#8" "width mismatch in `+`"
  assertErrorSpan "unknown_var"
    "example {var fn} (a : var (.bits 8)) : QExpr var fn (.bits 8) := (quartz| a + fooBar)"
    "fooBar" "unknown Quartz variable `fooBar`"
  assertErrorSpan "bad_field"
    "example {var fn} (px : var Pixel.qtype) : QExpr var fn (.bits 8) := (quartz| px.bogus)"
    "px.bogus" "has no field `bogus`"
  assertErrorSpan "bad_pair_proj"
    "example {var fn} (p : var (.pair .bool .bool)) : QExpr var fn .bool := (quartz| p.3)"
    "3" "pair projection must be `.1` or `.2`"
  assertErrorSpan "bad_slice"
    "example {var fn} (a : var (.bits 16)) : QExpr var fn (.bits 1) := (quartz| a[3:8])"
    "a[3:8]" "requires `hi >= lo`"
  assertErrorSpan "let_in_qexpr"
    "example {var fn} (a : var (.bits 8)) : QExpr var fn (.bits 8) := (quartz| let x := a; x)"
    "let" "`let` requires an extended Quartz expression"

/-! ## 10. V2 Real-Silicon Ergonomics Tests -/

/-! ### 10.1 Tuple Destructuring in `let` (2-tuple, 3-tuple, Nested, Wildcard, Compound RHS) -/

private def letDestruct2Demo {var fn}
    (arg : var (.pair (.bits 8) (.bits 8))) : QEExpr var fn (.bits 8) :=
  (quartz|
    let (st, inp) := arg
    st + inp)

example : (letDestruct2Demo (var := QType.interp) (fn := QType.interpFn) (10#8, 32#8)).interp =
    42#8 := rfl

private def letDestructNestedDemo {var fn}
    (t : var (.pair (.pair (.bits 8) (.bits 8)) (.pair (.bits 8) (.bits 8)))) :
    QEExpr var fn (.bits 8) :=
  (quartz|
    let ((a, _), (b, c)) := t
    let (x, y) := (a + b, c + 1#8)
    x ^^^ y)

example :
    (letDestructNestedDemo (var := QType.interp) (fn := QType.interpFn)
      ((10#8, 99#8), (5#8, 2#8))).interp = (15#8 ^^^ 3#8) := rfl

private def letDestruct3Demo {var fn}
    (t : var (.pair (.bits 8) (.pair (.bits 8) (.bits 8)))) :
    QEExpr var fn (.bits 8) :=
  (quartz|
    let (a, b, c) : .pair (.bits 8) (.pair (.bits 8) (.bits 8)) := t
    a + b + c)

example :
    (letDestruct3Demo (var := QType.interp) (fn := QType.interpFn)
      (10#8, (20#8, 12#8))).interp = 42#8 := rfl

/-! ### 10.2 ANF Auto-Lifting of Struct Literals, Updates, `let`, and Arrays in Expressions -/

-- Direct struct literal inside tuple, inferring `Pixel.qtype` from the expected pair type
private def anfTupleStructLitDemo {var fn}
    (r g b : var (.bits 8)) : QEExpr var fn (.pair Pixel.qtype (.bits 8)) :=
  (quartz|
    ({ valid := true, red := r, green := g, blue := b }, r + g))

example :
    let res := (anfTupleStructLitDemo (var := QType.interp) (fn := QType.interpFn)
      10#8 20#8 30#8).interp
    Pixel.ofQ res.1 = ⟨1#1, 10#8, 20#8, 30#8⟩ ∧ res.2 = 30#8 :=
  ⟨rfl, rfl⟩

-- Nested struct literal inside struct literal + chained struct updates + projection off struct upd
private def anfNestedStructDemo {var fn}
    (pkt : var Pkt.qtype) (px : var Pixel.qtype) (extra : QEExpr var fn (.bits 8)) :
    QEExpr var fn (.pair Pkt.qtype (.bits 8)) :=
  (quartz|
    let px2 := { { px with red := pkt.hdr.src } with blue := pkt.hdr.dst }
    let mixed := (let tmp := px2.red + px2.blue; tmp) + { px with green := 5#8 }.green
    let pairFromSplice := ($extra, mixed)
    let (eVal, mVal) := pairFromSplice
    let outPkt : Pkt.qtype := {
      hdr := { tag := pkt.hdr.tag, src := eVal, dst := mVal },
      words := pkt.words[0#1 := eVal + mVal]
    }
    (outPkt, if (let z := eVal == 0#8; z) then mVal else eVal))

example :
    let res := (anfNestedStructDemo (var := QType.interp) (fn := QType.interpFn)
      (Pkt.toQ samplePkt) (Pixel.toQ ⟨1#1, 1#8, 2#8, 3#8⟩) (.ret (.const 4#8))).interp
    let outPkt := Pkt.ofQ res.1
    outPkt.hdr.src = 4#8 ∧
    outPkt.hdr.dst = (0x11#8 + 0x22#8 + 5#8) ∧
    outPkt.words.getD 0#8 0 = (4#8 + (0x11#8 + 0x22#8 + 5#8)) ∧
    res.2 = 4#8 :=
  ⟨rfl, rfl, rfl, rfl⟩

-- Unannotated `(quartz| ...)` with struct literal inside tuple infers `QEExpr` automatically
private def anfAutoModeDemo {var : QType → Type} {fn : QType → QType → Type}
    (r g b : var (.bits 8)) :=
  (quartz| ({ valid := true, red := r, green := g, blue := b : Pixel.qtype }, r))

example :
    (anfAutoModeDemo (var := QType.interp) (fn := QType.interpFn) 7#8 8#8 9#8).interp.2 = 7#8 := rfl

/-! ### 10.3 Parametric-Value & Parametric-Width BitVector Literals (`$v#w`, `$(e)#w`) -/

private def paramValBvDemo {var fn} (bank : Nat) (sboxConst : BitVec 8)
    (adr : var (.bits 6)) (x : var (.bits 8)) : QExpr var fn (.bits 8) :=
  (quartz|
    if adr == $bank#6 then x ^^^ $sboxConst#8
    else if adr == $(bank + 1)#6 then x + $(bank * 2)#8
    else x)

example : (paramValBvDemo (var := QType.interp) (fn := QType.interpFn) 3 0x63#8 3#6 0x0f#8).interp =
    (0x0f#8 ^^^ 0x63#8) := rfl
example : (paramValBvDemo (var := QType.interp) (fn := QType.interpFn) 3 0x63#8 4#6 10#8).interp =
    16#8 := rfl

private def paramValAndWidthDemo {var fn} (w v : Nat) (x : var (.bits w)) :
    QExpr var fn (.bits w) :=
  (quartz| x + $v#w + $(v + 1)#(w))

example : (paramValAndWidthDemo (var := QType.interp) (fn := QType.interpFn) 8 5 10#8).interp =
    21#8 := rfl

/-! ### 10.4 Combinator Call Ergonomics (`$f(a, b, 1)` Without Re-Quoting) -/

private abbrev csrHitComb {var fn} (we : QExpr var fn .bool) (adr : QExpr var fn (.bits 16))
    (bank regOff : Nat) : QExpr var fn .bool :=
  (quartz| $we && ($adr[15:10] == $bank#6) && ($adr[9:0] == $regOff#10))

private abbrev clkGateComb {var fn} {t : QType}
    (tick : QExpr var fn .bool) (newV oldV : QExpr var fn t) : QExpr var fn t :=
  (quartz| if $tick then $newV else $oldV)

private abbrev rotl8Comb {var fn} (x : QExpr var fn (.bits 8)) (k : Nat) :
    QExpr var fn (.bits 8) :=
  match k % 8 with
  | 1 => (quartz| $x[6:0] ++ $x[7:7])
  | 2 => (quartz| $x[5:0] ++ $x[7:6])
  | _ => x

private abbrev bumpRedExtComb {var fn}
    (px : QExpr var fn Pixel.qtype) (d : QExpr var fn (.bits 8)) :
    QEExpr var fn Pixel.qtype :=
  (quartz| { $px with red := $px.red + $d })

private def combinatorCallDemo {var fn} (bank : Nat)
    (we tk : var .bool) (adr : var (.bits 16)) (px : var Pixel.qtype) :
    QEExpr var fn (.pair Pixel.qtype (.bits 8)) :=
  (quartz|
    let hit := $csrHitComb(we, adr, bank, 0)
    let hitNext := $csrHitComb(we, adr, $(bank + 1), 1)
    let rot := $rotl8Comb(px.red, 1) ^^^ $rotl8Comb(px.green, 2)
    let pxBumped := $bumpRedExtComb(px, rot)
    let pxOut := $clkGateComb(tk, if hit then pxBumped else { px with blue := rot }, px)
    (pxOut, if hitNext then 1#8 else 0#8))

example :
    let adrHit : BitVec 16 := (3#6 ++ 0#10)
    let res := (combinatorCallDemo (var := QType.interp) (fn := QType.interpFn) 3
      1#1 1#1 adrHit (Pixel.toQ ⟨1#1, 0x81#8, 0x01#8, 0x00#8⟩)).interp
    -- rotl8(0x81, 1) = 0x03, rotl8(0x01, 2) = 0x04 -> rot = 0x07 -> red = 0x88
    (Pixel.ofQ res.1).red = 0x88#8 ∧ res.2 = 0#8 :=
  ⟨rfl, rfl⟩

/-! ### 10.5 OR-Patterns, Don't-Care Bitmasks (`b"10??"`), & Parametric Patterns in `match` -/

private def orAndMaskMatchDemo {var fn} (target : Nat)
    (op : var (.bits 4)) (a b : var (.bits 8)) : QExpr var fn (.bits 8) :=
  (quartz|
    match op with
    | 0#4 | 1#4 => a + b
    | b"10??" => a - b
    | b"01_xx" | $target#4 => a &&& b
    | b"1100" => a ||| b
    | _ => a ^^^ b)

example :
    (orAndMaskMatchDemo (var := QType.interp) (fn := QType.interpFn) 15 0#4 10#8 3#8).interp =
    13#8 := rfl
example :
    (orAndMaskMatchDemo (var := QType.interp) (fn := QType.interpFn) 15 1#4 10#8 3#8).interp =
    13#8 := rfl
example :
    (orAndMaskMatchDemo (var := QType.interp) (fn := QType.interpFn) 15 0b1011#4 10#8 3#8).interp =
    7#8 := rfl
example :
    (orAndMaskMatchDemo (var := QType.interp) (fn := QType.interpFn)
      15 0b0110#4 0x0f#8 0x33#8).interp = 0x03#8 := rfl
example :
    (orAndMaskMatchDemo (var := QType.interp) (fn := QType.interpFn)
      15 15#4 0x0f#8 0x33#8).interp = 0x03#8 := rfl
example :
    (orAndMaskMatchDemo (var := QType.interp) (fn := QType.interpFn)
      15 0b1100#4 0x0f#8 0x30#8).interp = 0x3f#8 := rfl
example :
    (orAndMaskMatchDemo (var := QType.interp) (fn := QType.interpFn)
      15 0b1101#4 0x0f#8 0x03#8).interp = 0x0c#8 := rfl

private def enumOrMatchDemo {var fn} (op : var MiniAluOp.qtype) : QExpr var fn .bool :=
  (quartz|
    match op with
    | MiniAluOp.add | MiniAluOp.sub => true
    | _ => false)

example :
    (enumOrMatchDemo (var := QType.interp) (fn := QType.interpFn) (MiniAluOp.toQ .sub)).interp =
    1#1 := rfl
example :
    (enumOrMatchDemo (var := QType.interp) (fn := QType.interpFn) (MiniAluOp.toQ .bitOr)).interp =
    0#1 := rfl

/-! ### 10.6 First-Class `QFns` Surface Syntax (`let fn`, `fn`, Dynamic Name, `QSeqModule`) -/

private def multiSubroutineQFns (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair Pixel.qtype (.bits 8)) (.pair Pixel.qtype (.bits 8)) :=
  (quartz|
    let fn add8(ab : .pair (.bits 8) (.bits 8)) : .bits 8 :=
      let (x, y) := ab
      x + y
    let fn incRed(arg : .pair Pixel.qtype (.bits 8)) : Pixel.qtype :=
      let (px, d) := arg
      { px with red := add8(px.red, d) }
    fn top(inp) :=
      let (px, d) := inp
      let px' := incRed(px, d)
      (px', px'.red))

theorem multiSubroutineQFns_wf : QFns.Wf multiSubroutineQFns := by
  unfold multiSubroutineQFns
  quartz_wf

example :
    let res := (multiSubroutineQFns QType.interp QType.interpFn).interp
      (Pixel.toQ ⟨1#1, 10#8, 20#8, 30#8⟩, 32#8)
    (Pixel.ofQ res.1).red = 42#8 ∧ res.2 = 42#8 :=
  ⟨rfl, rfl⟩

private def dynNameSeqMod (modName : String) : QSeqModule (.bits 8) (.bits 8) (.bits 8) where
  name := modName
  step := fun _var _fn =>
    (quartz|
      let fn stepAcc(p : .pair (.bits 8) (.bits 8)) : .bits 8 :=
        let (st, inp) := p
        st + inp;
      fn $(modName)(arg) :=
        let (st, inp) := arg
        let nxt := stepAcc(st, inp)
        (nxt, st))

theorem dynNameSeqMod_wf : (dynNameSeqMod "acc_unit").Wf := by
  unfold QSeqModule.Wf dynNameSeqMod
  quartz_wf

example : (dynNameSeqMod "acc_unit").stepFn 10#8 5#8 = (15#8, 10#8) := rfl

-- `QFns` with spliced continuation (`$(k helper)`) and anonymous `fun arg => ...`
private def wrapIncQFns {var fn}
    (k : fn (.bits 8) (.bits 8) → QFns var fn (.bits 8) (.bits 8)) :
    QFns var fn (.bits 8) (.bits 8) :=
  (quartz|
    let fn inc1(x : .bits 8) : .bits 8 := x + 1#8
    $(k inc1))

private def anonRetQFns {var fn} : QFns var fn (.bits 8) (.bits 8) :=
  wrapIncQFns fun inc1 =>
    (quartz| fun x => inc1(inc1(x)))

example : (anonRetQFns (var := QType.interp) (fn := QType.interpFn)).interp 40#8 = 42#8 := rfl

-- Higher-order `QFn` with V2 ergonomics (destructuring, ANF struct lit, OR/mask match, `$v#w`)
quartz_struct! SingleOut where
  out : BitVec 8

private def hoV2Fn (bias : Nat) {var : QType → Type} :
    QFn var (.pair (.bits 4) Pixel.qtype) (.pair SingleOut.qtype Pixel.qtype) :=
  (quartz|
    fun arg =>
      let (op, px) := arg
      let (p1, p2) := ({ px with red := px.red + $bias#8 }, { out := px.green : SingleOut.qtype })
      let v :=
        match op with
        | 0#4 | 1#4 => p1.red + p2.out
        | b"10??" => p1.red - p2.out
        | _ => p1.blue
      ({ out := v }, { p1 with blue := v }))

example :
    let res := (hoV2Fn 2 (var := QType.interp)).interp (0b1001#4, Pixel.toQ ⟨1#1, 10#8, 3#8, 9#8⟩)
    SingleOut.ofQ res.1 = ⟨9#8⟩ ∧ (Pixel.ofQ res.2).blue = 9#8 :=
  ⟨rfl, rfl⟩

/-! ### 10.7 V2 Delaborator Tests (`#guard_msgs in #check`) & Round-Trip Verification -/

section V2DelabTests
variable {var : QType → Type} {fn : QType → QType → Type}
variable (a b c : var (.bits 8)) (sel : var (.bits 2)) (op4 : var (.bits 4))
variable (px : var Pixel.qtype)
variable (bank w : Nat) (xW : var (.bits w))
variable (h : QExpr var fn (.bits 8) → QExpr var fn (.bits 8))

-- Multi-field struct update re-folds from `.bind`/`.upd` chain into `{ px with ... }`
/--
info: (quartz| { px with red := a, green := b }) : QEExpr var fn Pixel.qtype
-/
#guard_msgs in
#check ((quartz| { px with red := a, green := b }) : QEExpr var fn Pixel.qtype)

-- Struct literal re-folds from `.bind`/`.upd` chain starting at `QType.default`
/--
info: (quartz| let p := { valid := true, red := a, green := b, blue := c : Pixel.qtype };
  p) : QEExpr var fn Pixel.qtype
-/
#guard_msgs in
#check ((quartz|
  let p : Pixel.qtype := { valid := true, red := a, green := b, blue := c };
  p) : QEExpr var fn Pixel.qtype)

-- Single-field struct literal re-folds from single `.upd` on `QType.default`
/--
info: (quartz| let s := { out := a : SingleOut.qtype };
  s) : QEExpr var fn SingleOut.qtype
-/
#guard_msgs in
#check ((quartz| let s : SingleOut.qtype := { out := a }; s) : QEExpr var fn SingleOut.qtype)

-- Nested `let` on RHS of `let` is parenthesized cleanly
/--
info: (quartz| let x := (let y := a + 1#8;
      y);
  x + 1#8) : QEExpr var fn (QType.bits 8)
-/
#guard_msgs in
#check ((quartz| let x := (let y := a + 1#8; y); x + 1#8) : QEExpr var fn (.bits 8))

-- Uniform `ite` chain re-folds back into `match`
/--
info: (quartz| match sel with
      | 0#2 => a + b
      | 1#2 => a - b
      | _ => a) : QExpr var fn (QType.bits 8)
-/
#guard_msgs in
#check ((quartz| match sel with | 0#2 => a + b | 1#2 => a - b | _ => a) : QExpr var fn (.bits 8))

-- OR-pattern & bitmask `match` re-folds back into `match`
/--
info: (quartz| match op4 with
      | 0#4 | 1#4 => a + b
      | b"10??" => a - b
      | _ => a) : QExpr var fn (QType.bits 8)
-/
#guard_msgs in
#check ((quartz|
  match op4 with | 0#4 | 1#4 => a + b | b"10??" => a - b | _ => a) : QExpr var fn (.bits 8))

-- Parametric-value & parametric-width BV literals delaborate cleanly
/-- info: (quartz| a + $bank#8) : QExpr var fn (QType.bits 8) -/
#guard_msgs in
#check ((quartz| a + $bank#8) : QExpr var fn (.bits 8))

/-- info: (quartz| a + $(bank + 1)#8) : QExpr var fn (QType.bits 8) -/
#guard_msgs in
#check ((quartz| a + $(bank + 1)#8) : QExpr var fn (.bits 8))

/-- info: (quartz| xW + 1#w) : QExpr var fn (QType.bits w) -/
#guard_msgs in
#check ((quartz| xW + 1#w) : QExpr var fn (.bits w))

-- Spliced projection inside Lean call avoids double parens `((quartz| ...))`
/-- info: (quartz| $(h (quartz| px.red)) + 1#8) : QExpr var fn (QType.bits 8) -/
#guard_msgs in
#check (quartz| $(h (quartz| px.red)) + 1#8)

-- `QFns` delaboration
/--
info: (quartz| let fn f(x : QType.bits 8) : QType.bits 8 := x + 1#8;
  fn top(y) := f(y)) : QFns var fn (QType.bits 8) (QType.bits 8)
-/
#guard_msgs in
#check ((quartz|
  let fn f(x : .bits 8) : .bits 8 := x + 1#8;
  fn top(y) := f(y)) : QFns var fn (.bits 8) (.bits 8))

end V2DelabTests

-- Programmatic `ppExpr` → re-parse → re-elaborate → `isDefEq` round-trip for V2 features
private def roundTripV2Circuit {var fn}
    (bank : Nat)
    (px : var Pixel.qtype)
    (op4 : var (.bits 4)) :
    QEExpr var fn (.pair Pixel.qtype (.bits 8)) :=
  (quartz|
    let chosen :=
      match op4 with
      | 0#4 | 1#4 => px.red + $bank#8
      | b"10??" => px.green - $(bank + 1)#8
      | _ => px.blue
    let nested := (let t := chosen + 1#8; t)
    let pxLit : Pixel.qtype := { valid := true, red := nested, green := px.green, blue := px.blue }
    let pxUpd := { pxLit with red := nested, blue := chosen }
    (pxUpd, nested))

open Lean Meta Elab Term PrettyPrinter in
#eval show TermElabM Unit from do
  let varSort := Expr.forallE `t (Lean.mkConst ``QType) (.sort 1) .default
  let fnSort := Expr.forallE `a (Lean.mkConst ``QType)
    (Expr.forallE `b (Lean.mkConst ``QType) (.sort 1) .default) .default
  -- 1. Round-trip V2 QEExpr (struct literal/update, nested let RHS, OR/mask match, param BV)
  withLocalDeclD `var varSort fun varF =>
  withLocalDeclD `fn fnSort fun fnF =>
  withLocalDeclD `bank (Lean.mkConst ``Nat) fun bankF =>
  withLocalDeclD `px (mkApp varF (Lean.mkConst ``Pixel.qtype)) fun pxF =>
  withLocalDeclD `op4 (mkApp varF (mkApp (Lean.mkConst ``QType.bits) (mkNatLit 4))) fun op4F => do
    let orig := mkApp5 (Lean.mkConst ``roundTripV2Circuit) varF fnF bankF pxF op4F
    let origUnfolded ← unfoldDefinition orig
    let origTy ← inferType origUnfolded
    let printed := (← PrettyPrinter.ppExpr origUnfolded).pretty
    unless printed.startsWith "(quartz|" do
      throwError "V2 round-trip failed: ppExpr did not emit `(quartz| ...)`, got:\n{printed}"
    -- Verify struct chains were collapsed (no `upd_` leaks) and `match` was re-folded
    if (printed.splitOn "upd_").length > 1 then
      throwError "V2 round-trip failed: struct chain was not collapsed:\n{printed}"
    if (printed.splitOn "match ").length ≤ 1 then
      throwError "V2 round-trip failed: match chain was not re-recognized:\n{printed}"
    let env ← getEnv
    let .ok stx := Parser.runParserCategory env `term printed "<roundtrip-v2>"
      | throwError "V2 round-trip failed: re-parsing failed for:\n{printed}"
    let reElab ← elabTermEnsuringType stx origTy
    synthesizeSyntheticMVarsNoPostponing
    let reElab ← instantiateMVars reElab
    unless ← isDefEq origUnfolded reElab do
      throwError
        "V2 round-trip failed: re-elaborated term is not defeq!\nPrinted:\n{printed}"
  -- 2. Round-trip `QFns` multi-subroutine telescope
  withLocalDeclD `var varSort fun varF =>
  withLocalDeclD `fn fnSort fun fnF => do
    let orig := mkApp2 (Lean.mkConst ``multiSubroutineQFns) varF fnF
    let origUnfolded ← unfoldDefinition orig
    let origTy ← inferType origUnfolded
    let printed := (← PrettyPrinter.ppExpr origUnfolded).pretty
    unless printed.startsWith "(quartz|" do
      throwError "QFns round-trip failed: ppExpr did not emit `(quartz| ...)`, got:\n{printed}"
    if (printed.splitOn "let fn ").length ≤ 1 then
      throwError "QFns round-trip failed: did not emit `let fn`:\n{printed}"
    let env ← getEnv
    let .ok stx := Parser.runParserCategory env `term printed "<roundtrip-qfns>"
      | throwError "QFns round-trip failed: re-parsing failed for:\n{printed}"
    let reElab ← elabTermEnsuringType stx origTy
    synthesizeSyntheticMVarsNoPostponing
    let reElab ← instantiateMVars reElab
    unless ← isDefEq origUnfolded reElab do
      throwError
        "QFns round-trip failed: re-elaborated QFns term is not defeq!\nPrinted:\n{printed}"

/-! ### 10.8 V2 Negative Diagnostic & Exact Source-Span Tests -/

/-- error: quartz: cannot destructure non-pair Quartz type `QType.bits 8` with tuple pattern -/
#guard_msgs in
example {var fn} (x : var (.bits 8)) : QEExpr var fn (.bits 8) :=
  (quartz| let (a, b) := x; a)

/-- error: quartz: invalid character '2' in bitmask pattern (expected '0', '1', '?', 'x', or '_') -/
#guard_msgs in
example {var fn} (op : var (.bits 4)) : QExpr var fn (.bits 8) :=
  (quartz| match op with | b"102?" => 1#8 | _ => 0#8)

/-- error: quartz: bitmask pattern must contain at least one bit -/
#guard_msgs in
example {var fn} (op : var (.bits 4)) : QExpr var fn (.bits 8) :=
  (quartz| match op with | b"___" => 1#8 | _ => 0#8)

/-- error: quartz: bitmask pattern width mismatch: expected `QType.bits 3`, got `QType.bits 4` -/
#guard_msgs in
example {var fn} (op : var (.bits 3)) : QExpr var fn (.bits 8) :=
  (quartz| match op with | b"10??" => 1#8 | _ => 0#8)

/-- error: quartz: wildcard `_` cannot be combined in an OR-pattern -/
#guard_msgs in
example {var fn} (op : var (.bits 3)) : QExpr var fn (.bits 8) :=
  (quartz| match op with | 0#3 | _ => 1#8 | _ => 0#8)

/-- error: quartz: OR-patterns are not supported for `inl`/`inr` sum match -/
#guard_msgs in
example {var fn} (s : var (.either (.bits 8) (.bits 8))) : QEExpr var fn (.bits 8) :=
  (quartz| match s with | inl x | inr y => x)

/-- error: quartz: bare Nat literal `1` is only valid for a spliced combinator -/
#guard_msgs in
example {var : QType → Type} (x : var (.bits 32)) : QFnExpr var (.bits 32) :=
  (quartz| addHelperFn(x, 1))

/-- error: quartz: `use` / `let fn` / `fn` requires a `QFns` target type -/
#guard_msgs in
example {var fn} (x : var (.bits 8)) : QEExpr var fn (.bits 8) :=
  (quartz| let fn f(a : .bits 8) : .bits 8 := a; x)

/--
error: quartz: combinator `bumpRedExtComb` returns extended `QEExpr`/`QFnEExpr` in pure position
-/
#guard_msgs in
example {var fn} (px : var Pixel.qtype) : QExpr var fn Pixel.qtype :=
  (quartz| $bumpRedExtComb(px, 1#8))

/-- error: quartz: too many arguments supplied to combinator `rotl8Comb` -/
#guard_msgs in
example {var fn} (a : var (.bits 8)) : QExpr var fn (.bits 8) :=
  (quartz| $rotl8Comb(a, 1, 2))

/-- error: quartz: width mismatch in `+`: expected `QType.bits 8`, got `QType.bits 4` -/
#guard_msgs in
example {var fn} (bank : Nat) (a : var (.bits 8)) : QExpr var fn (.bits 8) :=
  (quartz| a + $bank#4)

/--
error: Type mismatch
  s
has type
  String
but is expected to have type
  Nat
-/
#guard_msgs in
example {var fn} (s : String) : QExpr var fn (.bits 8) :=
  (quartz| $s#8)

#eval show Lean.Elab.Command.CommandElabM Unit from do
  assertErrorSpan "bad_bitmask_char"
    ("example {var fn} (op : var (.bits 4)) : QExpr var fn (.bits 8) := " ++
      "(quartz| match op with | b\"102?\" => 1#8 | _ => 0#8)")
    "b\"102?\"" "invalid character '2'"
  assertErrorSpan "bad_bitmask_width"
    ("example {var fn} (op : var (.bits 3)) : QExpr var fn (.bits 8) := " ++
      "(quartz| match op with | b\"10??\" => 1#8 | _ => 0#8)")
    "b\"10??\"" "bitmask pattern width mismatch"
  assertErrorSpan "wild_in_or_pat"
    ("example {var fn} (op : var (.bits 3)) : QExpr var fn (.bits 8) := " ++
      "(quartz| match op with | 0#3 | _ => 1#8 | _ => 0#8)")
    "_" "cannot be combined in an OR-pattern"
  assertErrorSpan "let_pat_in_qexpr"
    ("example {var fn} (p : var (.pair (.bits 8) (.bits 8))) : QExpr var fn (.bits 8) := " ++
      "(quartz| let (a, b) := p; a)")
    "let" "`let` requires an extended Quartz expression"
  assertErrorSpan "bare_nat_in_qfn_call"
    ("example {var : QType → Type} (x : var (.bits 32)) : QFnExpr var (.bits 32) := " ++
      "(quartz| addHelperFn(x, 1))")
    "1" "bare Nat literal `1` is only valid for a spliced combinator"
  assertErrorSpan "let_fn_in_qeexpr"
    ("example {var fn} (x : var (.bits 8)) : QEExpr var fn (.bits 8) := " ++
      "(quartz| let fn f(a : .bits 8) : .bits 8 := a; x)")
    "let" "`let fn` / `fn` requires a `QFns` target type"
  assertErrorSpan "too_many_comb_args"
    ("example {var fn} (a : var (.bits 8)) : QExpr var fn (.bits 8) := " ++
      "(quartz| $rotl8Comb(a, 1, 2))")
    "2" "too many arguments supplied to combinator"
  assertErrorSpan "param_bv_width_mismatch"
    ("example {var fn} (bank : Nat) (a : var (.bits 8)) : QExpr var fn (.bits 8) := " ++
      "(quartz| a + $bank#4)")
    "$bank#4" "width mismatch in `+`"

/-! ## 11. Kernel `<= std3` Axiom Audit -/

#assert_std3 LeanQbeTest.T.Quartz.QuartzTermSyntaxTest.mini_alu_add_ok
#assert_std3 LeanQbeTest.T.Quartz.QuartzTermSyntaxTest.multiSubroutineQFns_wf
#assert_std3 LeanQbeTest.T.Quartz.QuartzTermSyntaxTest.dynNameSeqMod_wf
#eval LeanQbeTest.T.Common.AxiomAudit.checkDeclsStd3 [
  ``LeanQbeTest.T.Quartz.QuartzTermSyntaxTest.MiniAluOp.ofQ_toQ,
  ``LeanQbeTest.T.Quartz.QuartzTermSyntaxTest.MiniAluOp.toQ_ofQ,
  ``LeanQbeTest.T.Quartz.QuartzTermSyntaxTest.Pixel.ofQ_toQ,
  ``LeanQbeTest.T.Quartz.QuartzTermSyntaxTest.Pixel.toQ_ofQ,
  ``LeanQbeTest.T.Quartz.QuartzTermSyntaxTest.Pkt.ofQ_toQ,
  ``LeanQbeTest.T.Quartz.QuartzTermSyntaxTest.Pkt.toQ_ofQ,
  ``LeanQbeTest.T.Quartz.QuartzTermSyntaxTest.mini_alu_pkg_interp,
  ``LeanQbeTest.T.Quartz.QuartzTermSyntaxTest.mini_alu_pkg_wf,
  ``LeanQbeTest.T.Quartz.QuartzTermSyntaxTest.mini_alu_add_ok,
  ``LeanQbeTest.T.Quartz.QuartzTermSyntaxTest.call_param_adder_pkg_interp,
  ``LeanQbeTest.T.Quartz.QuartzTermSyntaxTest.call_param_adder_pkg_wf,
  ``LeanQbeTest.T.Quartz.QuartzTermSyntaxTest.SingleOut.ofQ_toQ,
  ``LeanQbeTest.T.Quartz.QuartzTermSyntaxTest.SingleOut.toQ_ofQ,
  ``LeanQbeTest.T.Quartz.QuartzTermSyntaxTest.multiSubroutineQFns_wf,
  ``LeanQbeTest.T.Quartz.QuartzTermSyntaxTest.dynNameSeqMod_wf]

end LeanQbeTest.T.Quartz.QuartzTermSyntaxTest
