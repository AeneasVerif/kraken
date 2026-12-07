/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Quartz.Syntax
import LeanQbe.T.Examples.Quartz.Transform
import LeanQbe.T.Examples.Quartz.Wf
import LeanQbe.T.Examples.Quartz.Elab.Notation
import LeanQbe.T.Examples.Quartz.Elab.EnumElab
import LeanQbe.T.Examples.Quartz.Elab.StructElab
import LeanQbe.T.Examples.Quartz.Elab.PackageElab
import LeanQbe.T.Native.Std3Guard

/-!
# Quartz Surface DSL & Zero-TCB Monomorphizer Tests (`ElabTest`)

End-to-end tests for `quartz_struct!`, `quartz_enum!`, `quartz_expr:`/`quartz_eexpr:`,
and `quartz_package!` covering:
1. `Pixel` (`test_pack_pixel` + existing-structure `quartz_struct!` reification)
2. `NestedStruct` (`PktKind` enum + `PktHeader` + `Packet` nested struct/array + chained `..`)
3. `Alu` (`AluOp` 8-op `quartz_enum!` + `AluReq`/`AluResp` + multi-helper `quartz_package!`)
4. `Counter` (`CounterMod` sequential `QSeqModule` via `quartz_package! module` + trace & `Wf`)
5. `Fifo1` & `test_fifo_poly` (parametric `Fifo1State (t : QType)`, record-projected `FifoIface`,
   distinct monomorphized specializations, and parametric sequential `Fifo1Mod (t : QType)`)
6. `ParamModule` (width-parameterized `ParamAcc (w : Nat)` + concrete 8/16-bit packages)
7. Upstream monomorphizer suite (`test_global_polyfn`, `test_fn2fns_arity`, `test_let_record` +
   Catch C7 CSE deduplication verification)
8. Kernel `#assert_std3` axiom audit on every generated `_interp`, `_wf`, and bijection theorem.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Quartz.ElabTest

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab

/-- Count the number of `QFns.letFn` bindings in a `QFns` telescope (for CSE tests). -/
private def countLetFns {a b : QType} :
    QFns (fun _ => Unit) (fun _ _ => Unit) a b → Nat
  | .letFn _ _ _ cont => 1 + countLetFns (cont ())
  | .retFn _ _ _ => 0

/-! ## 1. `Pixel` & `test_pack_pixel` (`quartz_struct!` on existing `structure`) -/

structure Pixel where
  valid : BitVec 1
  red : BitVec 8
  green : BitVec 8
  blue : BitVec 8

quartz_struct! Pixel

private def samplePixel : Pixel := ⟨1#1, 0xab#8, 0x00#8, 42#8⟩

example : Pixel.qtype.size = 25 := rfl
example : Pixel.qtype.wf = true := Pixel.qtype_wf
example : Pixel.ofQ (Pixel.toQ samplePixel) = samplePixel := Pixel.ofQ_toQ samplePixel
example : (QEExpr.pack Pixel.qtype (.const (Pixel.toQ samplePixel))).interp = 0x1ab002a#25 := rfl

private def pixelGetGreenFn {var : QType → Type} : QFn var Pixel.qtype (.bits 8) :=
  .mk fun px => quartz_eexpr:(
    return #px..green
  )

quartz_package! test_pack_pixel_get from pixelGetGreenFn

example : (test_pack_pixel_get QType.interp QType.interpFn).interp (Pixel.toQ samplePixel) = 0#8 :=
  rfl

/-! ## 2. `NestedStruct` (`quartz_enum!` + nested `quartz_struct!` + chained `..` updates) -/

quartz_enum! PktKind where
  | data
  | ack
  | ctrl
  | err

quartz_struct! PktHeader where
  kind : PktKind
  src : BitVec 8
  dst : BitVec 8

quartz_struct! Packet where
  hdr : PktHeader
  words : QVec (BitVec 8) 2
  tag : BitVec 4

private def samplePkt : Packet :=
  { hdr := { kind := .data, src := 0x11#8, dst := 0x22#8 }
    words := .cons 0xaa#8 (.cons 0xbb#8 .nil)
    tag := 0x5#4 }

example : PktKind.width = 2 := rfl
example : PktHeader.qtype.size = 18 := rfl
example : Packet.qtype.size = 38 := rfl
example : Packet.ofQ (Packet.toQ samplePkt) = samplePkt := Packet.ofQ_toQ samplePkt

private def packetSwapRouteFn {var : QType → Type} : QFn var Packet.qtype Packet.qtype :=
  .mk fun pkt => quartz_eexpr:(
    let oldSrc := #pkt..hdr..src;
    let oldDst := #pkt..hdr..dst;
    let p1 <- #pkt..hdr..src := #oldDst;
    let p2 <- #p1..hdr..dst := #oldSrc;
    let p3 <- #p2..hdr..kind := ⟨PktKind.fnExpr_ack⟩;
    return #p3
  )

quartz_package! packet_swap_route from packetSwapRouteFn

example :
    let out := Packet.ofQ ((packet_swap_route QType.interp QType.interpFn).interp
      (Packet.toQ samplePkt))
    out.hdr.kind = .ack ∧ out.hdr.src = 0x22#8 ∧ out.hdr.dst = 0x11#8 ∧ out.tag = 0x5#4 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 3. `Alu` (`quartz_enum!` 8-op ALU + `quartz_struct!` + multi-helper `quartz_package!`) -/

quartz_enum! (width := 3) AluOp where
  | add := 0
  | sub := 1
  | bitAnd := 2
  | bitOr := 3
  | bitXor := 4
  | shl := 5
  | shr := 6
  | slt := 7

quartz_struct! AluReq where
  op : AluOp
  lhs : BitVec 32
  rhs : BitVec 32

quartz_struct! AluResp where
  result : BitVec 32
  isZero : BitVec 1

private def aluArithFn {var : QType → Type} :
    QFn var (.pair .bool (.pair (.bits 32) (.bits 32))) (.bits 32) :=
  .mk fun p => quartz_eexpr:(
    let isSub := #p.1;
    let a := #p.2.1;
    let b := #p.2.2;
    return if #isSub then #a - #b else #a + #b
  )

private def aluLogicFn {var : QType → Type} :
    QFn var (.pair AluOp.qtype (.pair (.bits 32) (.bits 32))) (.bits 32) :=
  .mk fun p => quartz_eexpr:(
    let op := #p.1;
    let a := #p.2.1;
    let b := #p.2.2;
    if ⟨AluOp.is_bitAnd (.var op)⟩ then
      return #a & #b
    else if ⟨AluOp.is_bitOr (.var op)⟩ then
      return #a | #b
    else
      return #a ^ #b
  )

private def aluShiftCmpFn {var : QType → Type} :
    QFn var (.pair AluOp.qtype (.pair (.bits 32) (.bits 32))) (.bits 32) :=
  .mk fun p => quartz_eexpr:(
    let op := #p.1;
    let a := #p.2.1;
    let b := #p.2.2;
    let sh := #b & 31#32;
    if ⟨AluOp.is_shl (.var op)⟩ then
      return #a << #sh
    else if ⟨AluOp.is_shr (.var op)⟩ then
      return #a >> #sh
    else
      return zext(32, #a .< #b)
  )

private def aluTopFn {var : QType → Type} : QFn var AluReq.qtype AluResp.qtype :=
  .mk fun req => quartz_eexpr:(
    let op := #req..op;
    let a := #req..lhs;
    let b := #req..rhs;
    let isAdd := ⟨AluOp.is_add (.var op)⟩;
    let isSub := ⟨AluOp.is_sub (.var op)⟩;
    let isArith := #isAdd | #isSub;
    let isLogic := ⟨AluOp.is_bitAnd (.var op)⟩ |
                   ⟨AluOp.is_bitOr (.var op)⟩ |
                   ⟨AluOp.is_bitXor (.var op)⟩;
    let resArith := call aluArithFn((#isSub, (#a, #b)));
    let resLogic := call aluLogicFn((#op, (#a, #b)));
    let resShift := call aluShiftCmpFn((#op, (#a, #b)));
    let res := if #isArith then #resArith else if #isLogic then #resLogic else #resShift;
    let z := !#res;
    let base := const(AluResp.toQ ⟨0#32, 0#1⟩);
    let r1 <- #base..result := #res;
    let r2 <- #r1..isZero := #z;
    return #r2
  )

quartz_package! alu_pkg from aluTopFn

private def evalAlu (op : AluOp) (a b : BitVec 32) : AluResp :=
  AluResp.ofQ ((alu_pkg QType.interp QType.interpFn).interp (AluReq.toQ ⟨op, a, b⟩))

example : (evalAlu .add 10#32 32#32) = ⟨42#32, 0#1⟩ := rfl
example : (evalAlu .sub 42#32 42#32) = ⟨0#32, 1#1⟩ := rfl
example : (evalAlu .bitAnd 0xf0#32 0x3c#32) = ⟨0x30#32, 0#1⟩ := rfl
example : (evalAlu .bitOr 0xf0#32 0x0f#32) = ⟨0xff#32, 0#1⟩ := rfl
example : (evalAlu .bitXor 0xff#32 0x0f#32) = ⟨0xf0#32, 0#1⟩ := rfl
example : (evalAlu .shl 1#32 4#32) = ⟨16#32, 0#1⟩ := rfl
example : (evalAlu .shr 32#32 2#32) = ⟨8#32, 0#1⟩ := rfl
example : (evalAlu .slt 0xffffffff#32 1#32) = ⟨1#32, 0#1⟩ := rfl

/-! ## 4. `Counter` (`quartz_package! module` sequential hardware module + `bads` + `Wf`) -/

quartz_struct! CounterState where
  count : BitVec 8
  wrapped : BitVec 1

quartz_struct! CounterIn where
  en : BitVec 1
  clear : BitVec 1
  load : BitVec 1
  loadVal : BitVec 8

private def counterIncFn {var : QType → Type} : QFn var (.bits 8) (.pair (.bits 8) .bool) :=
  .mk fun c => quartz_eexpr:(
    let nxt := #c + 1#8;
    let didWrap := #c == 255#8;
    return (#nxt, #didWrap)
  )

private def counterStepFn {var : QType → Type} :
    QFn var (.pair CounterState.qtype CounterIn.qtype)
      (.pair CounterState.qtype (.bits 8)) :=
  .mk fun si => quartz_eexpr:(
    let st := #si.1;
    let inp := #si.2;
    let cur := #st..count;
    let incPair := call counterIncFn(#cur);
    let incVal := #incPair.1;
    let incWrap := #incPair.2;
    let nextVal :=
      if #inp..clear then 0#8
      else if #inp..load then #inp..loadVal
      else if #inp..en then #incVal
      else #cur;
    let nextWrap :=
      if #inp..clear then false
      else if #inp..load then false
      else if #inp..en then #incWrap
      else #st..wrapped;
    let st1 <- #st..count := #nextVal;
    let st2 <- #st1..wrapped := #nextWrap;
    return (#st2, #cur)
  )

-- Safety predicate: `clear` never outputs `count != 0` while `en && !en` (impossible flag)
private def counterBadFn {var : QType → Type} :
    QFn var (.pair CounterState.qtype CounterIn.qtype) .bool :=
  .mk fun si => quartz_eexpr:(
    let st := #si.1;
    let w := #st..wrapped;
    return #w & !#w
  )

quartz_package! module CounterMod where
  | init := QResetTree.allZero CounterState.qtype
  | step := counterStepFn
  | bads := [counterBadFn]

example :
    let trace := CounterMod.runTrace CounterMod.initState.defaultState
      [ CounterIn.toQ ⟨0#1, 0#1, 1#1, 254#8⟩
      , CounterIn.toQ ⟨1#1, 0#1, 0#1, 0#8⟩
      , CounterIn.toQ ⟨1#1, 0#1, 0#1, 0#8⟩
      , CounterIn.toQ ⟨0#1, 1#1, 0#1, 0#8⟩ ]
    (CounterState.ofQ trace.1).count = 0#8 ∧ trace.2 = [0#8, 254#8, 255#8, 0#8] :=
  ⟨rfl, rfl⟩

/-! ## 5. `Fifo1` & `test_fifo_poly` (Parametric struct, record `QFn`, CSE & `QSeqModule`) -/

quartz_struct! Fifo1State (t : QType) where
  valid : BitVec 1
  payload : t.interp

structure FifoIface (var : QType → Type) (tState tData : QType) where
  cap : QFn var tState (.bits 32)
  length : QFn var tState (.bits 32)
  full : QFn var tState .bool
  empty : QFn var tState .bool
  enq : QFn var (.pair tState tData) tState
  deq : QFn var tState (.pair tState tData)

private def fifo1Impl (t : QType) {var : QType → Type} :
    FifoIface var (Fifo1State.qtype t) t where
  cap := .mk fun (_ : var (Fifo1State.qtype t)) => quartz_eexpr:(return 1#32)
  length := .mk fun st => quartz_eexpr:(
    return if #st..valid then 1#32 else 0#32
  )
  full := .mk fun st => quartz_eexpr:(return #st..valid)
  empty := .mk fun st => quartz_eexpr:(return !#st..valid)
  enq := .mk fun p => quartz_eexpr:(
    let st := #p.1;
    let d := #p.2;
    let st1 <- #st..valid := true;
    let st2 <- #st1..payload := #d;
    return #st2
  )
  deq := .mk fun st => quartz_eexpr:(
    let outD := #st..payload;
    let stNew <- #st..valid := false;
    return (#stNew, #outD)
  )

-- Upstream `test_fifo_poly.v` port: two distinct instantiations (`Bits 8` and `Bool`)
private def test_fifo_poly_inner {var : QType → Type} :
    QFn var (.pair (Fifo1State.qtype (.bits 8)) (Fifo1State.qtype .bool))
      (.pair (Fifo1State.qtype (.bits 8)) (Fifo1State.qtype .bool)) :=
  .mk fun p =>
    let f8 := fifo1Impl (.bits 8) (var := var)
    let fb := fifo1Impl .bool (var := var)
    quartz_eexpr:(
      let st1 := #p.1;
      let st2 := #p.2;
      let p1 := (#st1, 42#8);
      let st1New := call (f8.enq)(#p1);
      let p2 := (#st2, true);
      let st2New := call (fb.enq)(#p2);
      return (#st1New, #st2New)
    )

quartz_package! test_fifo_poly from test_fifo_poly_inner

-- Verify both distinct specializations were emitted (`enq` for `Bits 8` and `enq_1` for `Bool`)
example : countLetFns (test_fifo_poly (fun _ => Unit) (fun _ _ => Unit)) = 2 := rfl

-- Parametric sequential `Fifo1Mod (t : QType)` with mixed reset (valid := 0, payload := undef)
private def fifo1InTy (t : QType) : QType := .pair .bool (.pair .bool t)
private def fifo1OutTy (t : QType) : QType := .pair .bool (.pair .bool t)

private def fifo1Reset (t : QType) : QResetTree (Fifo1State.qtype t) :=
  .struct "Fifo1State" (.cons (.det (t := .bool) 0#1) (.cons (.undef t) .nil))

private def fifo1StepFn (t : QType) {var : QType → Type} :
    QFn var (.pair (Fifo1State.qtype t) (fifo1InTy t))
      (.pair (Fifo1State.qtype t) (fifo1OutTy t)) :=
  let m := fifo1Impl t (var := var)
  .mk fun si => quartz_eexpr:(
    let st := #si.1;
    let inp := #si.2;
    let enqEn := #inp.1;
    let deqEn := #inp.2.1;
    let enqD := #inp.2.2;
    let isFull := call (m.full)(#st);
    let isEmpty := call (m.empty)(#st);
    let doDeq := #deqEn & #isFull;
    let doEnq := #enqEn & #isEmpty;
    let deqRes := call (m.deq)(#st);
    let stDeq := #deqRes.1;
    let deqD := #deqRes.2;
    let stEnq := call (m.enq)((#st, #enqD));
    let nextSt := if #doDeq then #stDeq else if #doEnq then #stEnq else #st;
    return (#nextSt, (#isFull, (#isEmpty, #deqD)))
  )

private def fifo1BadFn (t : QType) {var : QType → Type} :
    QFn var (.pair (Fifo1State.qtype t) (fifo1InTy t)) .bool :=
  let m := fifo1Impl t (var := var)
  .mk fun si => quartz_eexpr:(
    let st := #si.1;
    let isFull := call (m.full)(#st);
    let isEmpty := call (m.empty)(#st);
    return #isFull & #isEmpty
  )

quartz_package! module Fifo1Mod (t : QType) where
  | init := fifo1Reset t
  | step := fifo1StepFn t
  | bads := [fifo1BadFn t]

example :
    ((Fifo1Mod (.bits 8)).runTrace (fifo1Reset (.bits 8)).defaultState
      [(1#1, (0#1, 0x42#8)), (0#1, (1#1, 0x00#8))]).2 =
    [(0#1, (1#1, 0x00#8)), (1#1, (0#1, 0x42#8))] := rfl

/-! ## 6. `ParamModule` (Width-Parameterized Accumulator: Parametric + Concrete 8/16-bit) -/

quartz_struct! AccState (w : Nat) where
  acc : BitVec w
  valid : BitVec 1

quartz_struct! AccIn (w : Nat) where
  en : BitVec 1
  delta : BitVec w

private def accAddFn (w : Nat) {var : QType → Type} :
    QFn var (.pair (.bits w) (.bits w)) (.bits w) :=
  .mk fun p => quartz_eexpr:(
    return #p.1 + #p.2
  )

private def accStepFn (w : Nat) {var : QType → Type} :
    QFn var (.pair (AccState.qtype w) (AccIn.qtype w))
      (.pair (AccState.qtype w) (.bits w)) :=
  .mk fun si => quartz_eexpr:(
    let st := #si.1;
    let inp := #si.2;
    let sum := call (accAddFn w)((#st..acc, #inp..delta));
    let nextAcc := if #inp..en then #sum else #st..acc;
    let nextValid := #st..valid | #inp..en;
    let st1 <- #st..acc := #nextAcc;
    let st2 <- #st1..valid := #nextValid;
    return (#st2, #nextAcc)
  )

quartz_package! module ParamAcc (w : Nat) where
  | init := QResetTree.allZero (AccState.qtype w)
  | step := accStepFn w

quartz_package! param_acc_step_8 from accStepFn 8
quartz_package! param_acc_step_16 from accStepFn 16

example :
    ((ParamAcc 8).runTrace (ParamAcc 8).initState.defaultState
      [AccIn.toQ 8 ⟨1#1, 10#8⟩, AccIn.toQ 8 ⟨1#1, 32#8⟩]).2 = [10#8, 42#8] := rfl

example :
    ((ParamAcc 16).runTrace (ParamAcc 16).initState.defaultState
      [AccIn.toQ 16 ⟨1#1, 1000#16⟩, AccIn.toQ 16 ⟨1#1, 234#16⟩]).2 = [1000#16, 1234#16] := rfl

/-! ## 7. Upstream Suite (`test_global_polyfn`, `test_fn2fns_arity`, `test_let_record`) -/

-- `test_global_polyfn.v` port
private def succFn {var : QType → Type} : QFn var (.bits 8) (.bits 8) :=
  .mk fun x => quartz_eexpr:(return #x + 1#8)

private def predFn {var : QType → Type} {n : Nat} : QFn var (.bits n) (.bits n) :=
  .mk fun y => quartz_eexpr:(
    let _u := call succFn(zext(8, #y));
    return #y - bits(n, 1)
  )

private def cycleFn {var : QType → Type} : QFn var (.bits 8) (.bits 8) :=
  .mk fun z => quartz_eexpr:(
    let s := call succFn(#z);
    let r := call predFn(#s);
    return #r
  )

quartz_package! test_global_polyfn from cycleFn

-- CSE check: `succFn` is called from BOTH `predFn` AND `cycleFn` -> deduplicated to 2 helpers!
example : countLetFns (test_global_polyfn (fun _ => Unit) (fun _ _ => Unit)) = 2 := rfl

theorem ok_cycle (z : BitVec 8) :
    (test_global_polyfn QType.interp QType.interpFn).interp z = z := by
  rw [test_global_polyfn_interp]
  simp only [cycleFn, predFn, succFn, QFn.interp, QFnEExpr.interp, QFnExpr.interp, QBinop.interp]
  bv_omega

-- `test_fn2fns_arity.v` port
private def innerExtractFn {var : QType → Type} : QFn var (.bits 32) (.bits 12) :=
  .mk fun inst => quartz_eexpr:(return zext(12, #inst))

private def test_fn2fns_arity_inner {var : QType → Type} : QFn var (.bits 32) (.bits 12) :=
  .mk fun inst => quartz_eexpr:(
    let extracted := call innerExtractFn(#inst);
    return #extracted
  )

quartz_package! test_fn2fns_arity from test_fn2fns_arity_inner

example : (test_fn2fns_arity QType.interp QType.interpFn).interp 0xdeadbeef#32 = 0xeef#12 := rfl

-- `test_let_record.v` port (record-projected & `let`-bound callees + diamond CSE deduplication!)
structure SimpleRecord (var : QType → Type) (t : QType) where
  myFn : QFn var t t
  myFn2 : QFn var t t

private def myLetFn {var : QType → Type} : QFn var (.bits 8) (.bits 8) :=
  .mk fun x => quartz_eexpr:(return #x + 1#8)

private def myLet2Fn {var : QType → Type} : QFn var (.bits 8) (.bits 8) :=
  .mk fun x => quartz_eexpr:(
    let res := call myLetFn(#x);
    return #res + 2#8
  )

private def simpleImpl {var : QType → Type} : SimpleRecord var (.bits 8) where
  myFn := myLetFn
  myFn2 := myLet2Fn

private def test_let_record_inner {var : QType → Type} : QFn var (.bits 8) (.bits 8) :=
  .mk fun x =>
    let r := simpleImpl (var := var)
    quartz_eexpr:(
      let a := call (r.myFn)(#x);
      let b := call (r.myFn2)(#a);
      let c := call (r.myFn)(#b);
      return #c
    )

quartz_package! test_let_record from test_let_record_inner

-- Catch C7 CSE check: `myLetFn` called 3x (via `r.myFn` x2 and `r.myFn2`) -> only 2 `letFn`s total!
example : countLetFns (test_let_record (fun _ => Unit) (fun _ _ => Unit)) = 2 := rfl
example : (test_let_record QType.interp QType.interpFn).interp 10#8 = 15#8 := rfl

/-! ## 8. Kernel `<= std3` Axiom Footprint Verification -/

#assert_std3 LeanQbeTest.T.Quartz.ElabTest.Pixel.ofQ_toQ
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.Pixel.toQ_ofQ
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.Pixel.qtype_wf
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.test_pack_pixel_get_interp
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.test_pack_pixel_get_wf
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.PktKind.ofQ_toQ
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.PktKind.toQ_ofQ
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.PktKind.qtype_wf
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.PktHeader.ofQ_toQ
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.PktHeader.toQ_ofQ
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.PktHeader.qtype_wf
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.Packet.ofQ_toQ
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.Packet.toQ_ofQ
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.Packet.qtype_wf
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.packet_swap_route_interp
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.packet_swap_route_wf
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.AluOp.ofQ_toQ
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.AluOp.toQ_ofQ
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.AluReq.ofQ_toQ
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.AluReq.toQ_ofQ
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.AluResp.ofQ_toQ
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.AluResp.toQ_ofQ
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.alu_pkg_interp
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.alu_pkg_wf
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.CounterState.ofQ_toQ
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.CounterState.toQ_ofQ
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.CounterMod_step_interp
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.CounterMod_step_wf
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.CounterMod_bad_0_interp
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.CounterMod_bad_0_wf
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.CounterMod_wf
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.Fifo1State.ofQ_toQ
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.Fifo1State.toQ_ofQ
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.test_fifo_poly_interp
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.test_fifo_poly_wf
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.Fifo1Mod_step_interp
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.Fifo1Mod_step_wf
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.Fifo1Mod_bad_0_interp
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.Fifo1Mod_bad_0_wf
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.Fifo1Mod_wf
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.AccState.ofQ_toQ
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.AccState.toQ_ofQ
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.ParamAcc_step_interp
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.ParamAcc_step_wf
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.ParamAcc_wf
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.param_acc_step_8_interp
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.param_acc_step_8_wf
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.param_acc_step_16_interp
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.param_acc_step_16_wf
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.test_global_polyfn_interp
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.test_global_polyfn_wf
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.ok_cycle
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.test_fn2fns_arity_interp
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.test_fn2fns_arity_wf
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.test_let_record_interp
#assert_std3 LeanQbeTest.T.Quartz.ElabTest.test_let_record_wf

end LeanQbeTest.T.Quartz.ElabTest
