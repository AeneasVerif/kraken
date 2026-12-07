/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Quartz.Syntax
import LeanQbe.T.Examples.Quartz.Transform
import LeanQbe.T.Examples.Quartz.Wf
import LeanQbe.T.Native.Std3Guard

/-!
# Core Quartz AST, Bit-Packing, Transforms, `Wf` & `Fifo1` Tests (`CoreTest`)

Leaf test verifying:
1. Bit-packing endianness for `App`, `Pair`, `Struct` (`Pixel`), `Either` (symmetric
   and asymmetric padding Catch C3), `Array`, and `Slice` overrun (`test_slice_overrun`).
2. Operator semantics (`mul`, signed/unsigned `resize`, `srs`, `compare`, `QPath`).
3. Rewrite passes (`unapp0l`, `unapp0r`, `unresizesame`, `simplifyForEmit`) and
   deeply embedded `QEExpr.pack`.
4. Mixed-reset `QResetTree.toResetBits` alignment with `QType.pack`.
5. Hand-built `Fifo1` (`InterfaceExample.fifo1` port): denotational proofs
   (`fifo1_empty_ok`, `fifo1_not_full_and_empty`, `fifo1_enq_deq_ok`),
   `QFns.interp = QFn.interp` by `rfl`, `QSeqModule` with mixed reset & safety
   predicate, and automated `quartz_wf` proofs.
6. Kernel `#assert_std3` axiom audit on every headline theorem (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Quartz.CoreTest

open LeanQbe.T.Examples.Quartz

/-! ## 1. Bit-Packing Endianness & Operator Semantics (`rfl` Kernel Checks) -/

-- `QBinop.app`: `e2` in HIGH bits, `e1` in LOW bits (`{e2, e1}`)
example : QBinop.interp (QBinop.app (n := 8) (m := 8)) 0x34#8 0x12#8 = 0x1234#16 := rfl
example : QBinop.interp (QBinop.app (n := 4) (m := 8)) 0xa#4 0xbc#8 = 0xbca#12 := rfl

-- `QType.pair`: `fst` in HIGH bits, `snd` in LOW bits
example : QType.pack (.pair (.bits 8) (.bits 8)) (0xab#8, 0xcd#8) = 0xabcd#16 := rfl
example : QType.unpack (.pair (.bits 8) (.bits 8)) 0xabcd#16 = (0xab#8, 0xcd#8) := rfl

-- `QType.struct` (`Pixel` from `test_pack_pixel.v`): `valid` MSB, `blue` LSB
private def pixelTy : QType :=
  .struct "Pixel" [("valid", .bool), ("red", .bits 8), ("green", .bits 8), ("blue", .bits 8)]

private def samplePixel : pixelTy.interp :=
  (1#1, (0xab#8, (0#8, (42#8, ()))))

example : pixelTy.size = 25 := rfl
example : pixelTy.wf = true := rfl
example : pixelTy.hasNoPadding = true := rfl
example : pixelTy.pack samplePixel = 0x1ab002a#25 := rfl
example : pixelTy.unpack 0x1ab002a#25 = samplePixel := rfl
example : (QEExpr.pack pixelTy (.const samplePixel)).interp = 0x1ab002a#25 := rfl

-- Duplicate struct field names rejected by `QType.wf`
private def dupStructTy : QType :=
  .struct "Dup" [("x", .bits 4), ("y", .bits 4), ("x", .bits 8)]

example : dupStructTy.wf = false := rfl

-- `QType.either` symmetric (`test_either_pack.v`): 1-bit tag in MSB
private def symEitherTy : QType := .either (.bits 1) (.bits 1)

example : symEitherTy.size = 2 := rfl
example : symEitherTy.hasNoPadding = true := rfl
example : symEitherTy.pack (Sum.inl 1#1) = 0b01#2 := rfl
example : symEitherTy.pack (Sum.inr 1#1) = 0b11#2 := rfl
example : symEitherTy.unpack 0b01#2 = Sum.inl 1#1 := rfl
example : symEitherTy.unpack 0b11#2 = Sum.inr 1#1 := rfl
example : (QEExpr.pack symEitherTy (.const (Sum.inl 1#1))).interp = 0b01#2 := rfl

-- `QType.either` asymmetric (Catch C3): `Either Unit (Bits 4)`
private def asymEitherTy : QType := .either .unit (.bits 4)

example : asymEitherTy.size = 5 := rfl
example : asymEitherTy.hasNoPadding = false := rfl
example : asymEitherTy.pack (Sum.inl 0#0) = 0b0_0000#5 := rfl
example : asymEitherTy.pack (Sum.inr 0b1011#4) = 0b1_1011#5 := rfl
example : asymEitherTy.unpack 0b0_1011#5 = Sum.inl 0#0 := rfl
example : asymEitherTy.pack (asymEitherTy.unpack 0b0_1011#5) = 0b0_0000#5 := rfl
example : asymEitherTy.PackedValid 0b0_0000#5 := rfl
example : asymEitherTy.PackedValid 0b1_1011#5 := rfl
example : ¬ asymEitherTy.PackedValid 0b0_1011#5 := by
  intro h
  have hneq : (0b0_0000#5 : BitVec 5) ≠ 0b0_1011#5 := by decide
  exact hneq h

-- `QType.array`: element `0` in LOW bits, element `n - 1` in HIGH bits (zero-cast!)
private def arr3Ty : QType := .array (.bits 8) 3
private def sampleArr3 : arr3Ty.interp := .cons 0x11#8 (.cons 0x22#8 (.cons 0x33#8 .nil))

example : arr3Ty.size = 24 := rfl
example : arr3Ty.hasNoPadding = true := rfl
example : arr3Ty.pack sampleArr3 = 0x332211#24 := rfl
example : arr3Ty.unpack 0x332211#24 = sampleArr3 := rfl
example : (QEExpr.pack arr3Ty (.const sampleArr3)).interp = 0x332211#24 := rfl

-- Nested array of arrays (`2 × 2` bytes)
private def arr2x2Ty : QType := .array (.array (.bits 8) 2) 2
private def sampleArr2x2 : arr2x2Ty.interp :=
  .cons (.cons 0x01#8 (.cons 0x02#8 .nil))
    (.cons (.cons 0x03#8 (.cons 0x04#8 .nil)) .nil)

example : arr2x2Ty.pack sampleArr2x2 = 0x04030201#32 := rfl
example : arr2x2Ty.unpack 0x04030201#32 = sampleArr2x2 := rfl

-- `QUnop.slice` overrun (`test_slice_overrun.v`: `Slice 5 8` on `0xb5#8` ↦ `0x05#8`)
example : QUnop.interp (QUnop.slice (n := 8) 5 8) 0xb5#8 = 0x05#8 := rfl
example : QUnop.interp (QUnop.slice (n := 8) 4 4) 0xb5#8 = 0xb#4 := rfl

-- `QUnop.resize` (unsigned vs signed), `QBinop.mul` (widening & truncating), `srs`, `compare`
example : QUnop.interp (QUnop.unsignedResize (n := 4) (m := 8)) 0xf#4 = 0x0f#8 := rfl
example : QUnop.interp (QUnop.signedResize (n := 4) (m := 8)) 0xf#4 = 0xff#8 := rfl
example : QUnop.interp (QUnop.signedResize (n := 8) (m := 4)) 0xfe#8 = 0xe#4 := rfl
example : QBinop.interp (QBinop.mul (n := 4) (m := 4) (z := 8)) 0xf#4 0xf#4 = 0xe1#8 := rfl
example : QBinop.interp (QBinop.mul (n := 8) (m := 8) (z := 4)) 0x13#8 0x15#8 = 0xf#4 := rfl
example : QBinop.interp (QBinop.srs (n := 8)) 0x80#8 0x04#8 = 0xf8#8 := rfl
example : QBinop.interp (QBinop.sru (n := 8)) 0x80#8 0x04#8 = 0x08#8 := rfl
example : QBinop.interp (QBinop.compare false .lt (n := 4)) 0xf#4 0x1#4 = 0#1 := rfl
example : QBinop.interp (QBinop.compare true .lt (n := 4)) 0xf#4 0x1#4 = 1#1 := rfl

-- `QPath` struct access reduces by `rfl`, array OOB returns default / upd is no-op
private def pathPixelGreen : QPath :=
  .struct "Pixel" [("valid", .bool), ("red", .bits 8)] "green" .hole [("blue", .bits 8)]

example : pathPixelGreen.get (t := .bits 8) samplePixel 0#0 = 0#8 := rfl
example : (pathPixelGreen.upd (t := .bits 8) samplePixel 0#0 (fun _ => 0x77#8)).2.2.1 = 0x77#8 :=
  rfl

private def pathArrElem : QPath := .array 3 .hole 4

example : pathArrElem.get (t := .bits 8) sampleArr3 (1#4, 0#0) = 0x22#8 := rfl
example : pathArrElem.get (t := .bits 8) sampleArr3 (5#4, 0#0) = 0#8 := rfl
example : pathArrElem.upd (t := .bits 8) sampleArr3 (5#4, 0#0) (fun _ => 0xff#8) = sampleArr3 :=
  rfl

-- Pre-emission rewrite (`unapp0l`, `unapp0r`, `unresizesame`, `simplifyForEmit`)
private def redundantFns (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.bits 8) (.bits 8) :=
  .retFn "id8" "x" fun x =>
    .ret (.unop (.resize false)
      (.binop .app (.const (t := .unit) 0#0)
        (.binop .app (.var x) (.const (t := .unit) 0#0))))

example (x : BitVec 8) :
    (QFns.simplifyForEmit (redundantFns QType.interp QType.interpFn)).interp x = x := by
  rw [QFns.interp_simplifyForEmit]
  simp only [redundantFns, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_cast, BitVec.getLsbD_append]
  have h0 : ¬ (i < 0) := Nat.not_lt_zero i
  simp [hi, h0]

private theorem redundantFns_wf : QFns.Wf redundantFns := by
  quartz_wf

/-! ## 2. Hand-Built `Fifo1` (`Syntax.v` `InterfaceExample.fifo1` Port) -/

private def fifo1StateTy (t : QType) : QType :=
  .struct "Fifo1State" [("valid", .bool), ("payload", t)]

private def fifo1PathValid (t : QType) : QPath :=
  .struct "Fifo1State" [] "valid" .hole [("payload", t)]

private def fifo1PathPayload : QPath :=
  .struct "Fifo1State" [("valid", .bool)] "payload" .hole []

-- Mixed reset tree: `valid := 0#1` (deterministic), `payload := undef` (unconstrained)
private def fifo1ResetTree (t : QType) : QResetTree (fifo1StateTy t) :=
  .struct "Fifo1State" (.cons (.det (t := .bool) 0#1) (.cons (.undef t) .nil))

-- For `t = .bits 4`: low 4 bits (`payload`) are `.undef`, MSB bit 4 (`valid`) is `.zero`!
example : (fifo1ResetTree (.bits 4)).toResetBits = [.undef, .undef, .undef, .undef, .zero] := rfl
example : (fifo1ResetTree (.bits 4)).defaultState = (0#1, (0#4, ())) := rfl

-- `QFn` modular methods matching `InterfaceExample.fifo1` in `Syntax.v`
private def fifo1Cap (t : QType) {var : QType → Type} : QFn var (fifo1StateTy t) (.bits 32) :=
  .mk fun (_ : var (fifo1StateTy t)) => .ret (.const (t := .bits 32) 1#32)

private def fifo1Length (t : QType) {var : QType → Type} : QFn var (fifo1StateTy t) (.bits 32) :=
  .mk fun st =>
    .ret (.ite (.get (fifo1PathValid t) (.var st) .tt)
      (.const (t := .bits 32) 1#32) (.const (t := .bits 32) 0#32))

private def fifo1Full (t : QType) {var : QType → Type} : QFn var (fifo1StateTy t) .bool :=
  .mk fun st => .ret (.get (fifo1PathValid t) (.var st) .tt)

private def fifo1Empty (t : QType) {var : QType → Type} : QFn var (fifo1StateTy t) .bool :=
  .mk fun st => .ret (.unop .isZero (.get (fifo1PathValid t) (.var st) .tt))

private def fifo1Enq (t : QType) {var : QType → Type} :
    QFn var (.pair (fifo1StateTy t) t) (fifo1StateTy t) :=
  .mk fun p =>
    .letE "st" (.get (.pairL .hole t) (.var p) .tt) fun st =>
    .letE "d" (.get (.pairR (fifo1StateTy t) .hole) (.var p) .tt) fun d =>
    .bind "st1" (.upd (fifo1PathValid t) .tt (.var st) .btrue) fun st1 =>
    .bind "st2" (.upd fifo1PathPayload .tt (.var st1) (.var d)) fun st2 =>
    .ret (.var st2)

private def fifo1Deq (t : QType) {var : QType → Type} :
    QFn var (fifo1StateTy t) (.pair (fifo1StateTy t) t) :=
  .mk fun st =>
    .letE "out_d" (.get fifo1PathPayload (.var st) .tt) fun out_d =>
    .bind "st_new" (.upd (fifo1PathValid t) .tt (.var st) .bfalse) fun st_new =>
    .ret (.binop .mkPair (.var st_new) (.var out_d))

-- Combined `QFn` calling `fifo1Enq` then `fifo1Deq`
private def fifo1EnqDeqFn (t : QType) {var : QType → Type} :
    QFn var (.pair (fifo1StateTy t) t) (.pair (fifo1StateTy t) t) :=
  .mk fun p =>
    .letE "st1" (.call (fifo1Enq t) (.var p)) fun st1 =>
    .ret (.call (fifo1Deq t) (.var st1))

-- Equivalent monomorphized `QFns` package
private def fifo1EnqDeqFns (t : QType) (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair (fifo1StateTy t) t) (.pair (fifo1StateTy t) t) :=
  .letFn "enq" "p" (fun p =>
    .letE "st" (.get (.pairL .hole t) (.var p) .tt) fun st =>
    .letE "d" (.get (.pairR (fifo1StateTy t) .hole) (.var p) .tt) fun d =>
    .bind "st1" (.upd (fifo1PathValid t) .tt (.var st) .btrue) fun st1 =>
    .bind "st2" (.upd fifo1PathPayload .tt (.var st1) (.var d)) fun st2 =>
    .ret (.var st2)) fun enqFn =>
  .letFn "deq" "st" (fun st =>
    .letE "out_d" (.get fifo1PathPayload (.var st) .tt) fun out_d =>
    .bind "st_new" (.upd (fifo1PathValid t) .tt (.var st) .bfalse) fun st_new =>
    .ret (.binop .mkPair (.var st_new) (.var out_d))) fun deqFn =>
  .retFn "enq_deq" "p" fun p =>
    .letE "st1" (.call enqFn (.var p)) fun st1 =>
    .ret (.call deqFn (.var st1))

-- Direct `rfl` equivalence between `QFns.interp` and `QFn.interp`!
theorem fifo1_enqDeq_pkg_interp (t : QType) (x : (QType.pair (fifo1StateTy t) t).interp) :
    (fifo1EnqDeqFns t QType.interp QType.interpFn).interp x =
      (fifo1EnqDeqFn t).interp x := rfl

-- Denotational proofs on `Fifo1`
theorem fifo1_empty_ok (t : QType) (st : (fifo1StateTy t).interp) :
    (fifo1Empty t).interp st = BitVec.ofBool (st.1 == 0#1) := rfl

theorem fifo1_not_full_and_empty (t : QType) (st : (fifo1StateTy t).interp) :
    (fifo1Empty t).interp st ≠ (fifo1Full t).interp st := by
  rcases st with ⟨v, p, u⟩
  simp only [fifo1Empty, fifo1Full, QFn.interp, QFnEExpr.interp, QFnExpr.interp,
    QPath.get, QType.structGetAt, QUnop.interp, fifo1PathValid]
  rcases QType.bool_cases v with rfl | rfl <;> decide

theorem fifo1_enq_deq_ok (t : QType) (st : (fifo1StateTy t).interp) (d : t.interp) :
    (fifo1Deq t).interp ((fifo1Enq t).interp (st, d)) = ((0#1, (d, ())), d) := rfl

theorem fifo1_enqDeqFns_wf (t : QType) : QFns.Wf (fifo1EnqDeqFns t) := by
  quartz_wf

/-! ## 3. Sequential `Fifo1` `QSeqModule` (Mixed Reset, Safety `bads` & `quartz_wf`) -/

-- Input: `(enq_en, (deq_en, enq_data))`; Output: `(full, (empty, deq_data))`
private def fifo1InTy (t : QType) : QType := .pair .bool (.pair .bool t)
private def fifo1OutTy (t : QType) : QType := .pair .bool (.pair .bool t)

private def fifo1StepFns (t : QType) (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair (fifo1StateTy t) (fifo1InTy t)) (.pair (fifo1StateTy t) (fifo1OutTy t)) :=
  .letFn "full" "st" (fun st =>
    .ret (.get (fifo1PathValid t) (.var st) .tt)) fun fullFn =>
  .letFn "empty" "st" (fun st =>
    .ret (.unop .isZero (.get (fifo1PathValid t) (.var st) .tt))) fun emptyFn =>
  .letFn "enq" "p" (fun p =>
    .letE "st" (.get (.pairL .hole t) (.var p) .tt) fun st =>
    .letE "d" (.get (.pairR (fifo1StateTy t) .hole) (.var p) .tt) fun d =>
    .bind "st1" (.upd (fifo1PathValid t) .tt (.var st) .btrue) fun st1 =>
    .bind "st2" (.upd fifo1PathPayload .tt (.var st1) (.var d)) fun st2 =>
    .ret (.var st2)) fun enqFn =>
  .letFn "deq" "st" (fun st =>
    .letE "out_d" (.get fifo1PathPayload (.var st) .tt) fun out_d =>
    .bind "st_new" (.upd (fifo1PathValid t) .tt (.var st) .bfalse) fun st_new =>
    .ret (.binop .mkPair (.var st_new) (.var out_d))) fun deqFn =>
  .retFn "fifo1_step" "si" fun si =>
    .letE "st" (.get (.pairL .hole (fifo1InTy t)) (.var si) .tt) fun st =>
    .letE "inp" (.get (.pairR (fifo1StateTy t) .hole) (.var si) .tt) fun inp =>
    .letE "enq_en" (.get (.pairL .hole (.pair .bool t)) (.var inp) .tt) fun enqEn =>
    .letE "deq_en" (.get (.pairR .bool (.pairL .hole t)) (.var inp) .tt) fun deqEn =>
    .letE "enq_d" (.get (.pairR .bool (.pairR .bool .hole)) (.var inp) .tt) fun enqD =>
    .letE "is_full" (.call fullFn (.var st)) fun isFull =>
    .letE "is_empty" (.call emptyFn (.var st)) fun isEmpty =>
    .letE "do_deq" (.binop .and (.var deqEn) (.var isFull)) fun doDeq =>
    .letE "do_enq" (.binop .and (.var enqEn) (.var isEmpty)) fun doEnq =>
    .letE "deq_res" (.call deqFn (.var st)) fun deqRes =>
    .letE "st_deq" (.get (.pairL .hole t) (.var deqRes) .tt) fun stDeq =>
    .letE "deq_d" (.get (.pairR (fifo1StateTy t) .hole) (.var deqRes) .tt) fun deqD =>
    .letE "st_enq" (.call enqFn (.binop .mkPair (.var st) (.var enqD))) fun stEnq =>
    .letE "next_st" (.ite (.var doDeq) (.var stDeq) (.ite (.var doEnq) (.var stEnq) (.var st)))
      fun nextSt =>
    .ret (.binop .mkPair (.var nextSt)
      (.binop .mkPair (.var isFull) (.binop .mkPair (.var isEmpty) (.var deqD))))

-- Safety failure predicate: `full && empty` (always `0#1`)
private def fifo1BadFullAndEmpty (t : QType) (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair (fifo1StateTy t) (fifo1InTy t)) .bool :=
  .retFn "bad_full_and_empty" "si" fun si =>
    .letE "st" (.get (.pairL .hole (fifo1InTy t)) (.var si) .tt) fun st =>
    .letE "v" (.get (fifo1PathValid t) (.var st) .tt) fun v =>
    .ret (.binop .and (.var v) (.unop .isZero (.var v)))

private def fifo1SeqMod (t : QType) :
    QSeqModule (fifo1InTy t) (fifo1StateTy t) (fifo1OutTy t) where
  name := "Fifo1"
  initState := fifo1ResetTree t
  step := fifo1StepFns t
  bads := [fifo1BadFullAndEmpty t]

theorem fifo1_seq_wf (t : QType) : (fifo1SeqMod t).Wf := by
  quartz_wf

theorem fifo1_bad_never_fires (t : QType)
    (s0 : (fifo1StateTy t).interp) (inputs : Nat → (fifo1InTy t).interp) (k : Nat) :
    (fifo1SeqMod t).badAt s0 inputs k = false := by
  simp only [QSeqModule.badAt]
  generalize (fifo1SeqMod t).stateAt s0 inputs k = st
  rcases st with ⟨v, p, u⟩
  simp only [fifo1SeqMod, List.any_cons, List.any_nil, Bool.or_false,
    fifo1BadFullAndEmpty, QFns.interp, QEExpr.interp, QExpr.interp, QPath.get,
    QType.structGetAt, QUnop.interp, QBinop.interp, fifo1PathValid]
  rcases QType.bool_cases v with rfl | rfl <;> decide

-- 2-cycle concrete simulation trace on 8-bit `Fifo1`: enqueue `0x42`, then dequeue `0x42`
example :
    ((fifo1SeqMod (.bits 8)).runTrace (fifo1ResetTree (.bits 8)).defaultState
      [(1#1, (0#1, 0x42#8)), (0#1, (1#1, 0x00#8))]).2 =
    [(0#1, (1#1, 0x00#8)), (1#1, (0#1, 0x42#8))] := rfl

/-! ## 4. Kernel `<= std3` Axiom Footprint Verification -/

#assert_std3 LeanQbe.T.Examples.Quartz.QVec.getD_modify_eq
#assert_std3 LeanQbe.T.Examples.Quartz.QVec.getD_modify_ne
#assert_std3 LeanQbe.T.Examples.Quartz.QVec.ext_getD
#assert_std3 LeanQbe.T.Examples.Quartz.QResetTree.defaultState_matches
#assert_std3 LeanQbe.T.Examples.Quartz.QType.bool_cases
#assert_std3 LeanQbe.T.Examples.Quartz.QSeqModule.runTrace_length
#assert_std3 LeanQbe.T.Examples.Quartz.QType.unpack_pack
#assert_std3 LeanQbe.T.Examples.Quartz.QType.pack_unpack_of_valid
#assert_std3 LeanQbe.T.Examples.Quartz.QType.packedValid_of_hasNoPadding
#assert_std3 LeanQbe.T.Examples.Quartz.QStruct.fieldNamesDistinct_iff_nodup
#assert_std3 LeanQbe.T.Examples.Quartz.QResetTree.toResetBits_length
#assert_std3 LeanQbe.T.Examples.Quartz.QExpr.interp_rmap
#assert_std3 LeanQbe.T.Examples.Quartz.QEExpr.interp_rmap
#assert_std3 LeanQbe.T.Examples.Quartz.QFns.interp_rmap
#assert_std3 LeanQbe.T.Examples.Quartz.interp_unapp0l
#assert_std3 LeanQbe.T.Examples.Quartz.interp_unapp0r
#assert_std3 LeanQbe.T.Examples.Quartz.interp_unresizesame
#assert_std3 LeanQbe.T.Examples.Quartz.QFns.interp_simplifyForEmit
#assert_std3 LeanQbe.T.Examples.Quartz.interp_eexpr_pack
#assert_std3 LeanQbe.T.Examples.Quartz.QExprRel.mono
#assert_std3 LeanQbe.T.Examples.Quartz.QEExprRel.mono
#assert_std3 LeanQbe.T.Examples.Quartz.QFnsRel.mono
#assert_std3 LeanQbe.T.Examples.Quartz.QFns.wf_simplifyForEmit
#assert_std3 LeanQbe.T.Examples.Quartz.QEExprRel.pack
#assert_std3 LeanQbeTest.T.Quartz.CoreTest.fifo1_enqDeq_pkg_interp
#assert_std3 LeanQbeTest.T.Quartz.CoreTest.fifo1_empty_ok
#assert_std3 LeanQbeTest.T.Quartz.CoreTest.fifo1_not_full_and_empty
#assert_std3 LeanQbeTest.T.Quartz.CoreTest.fifo1_enq_deq_ok
#assert_std3 LeanQbeTest.T.Quartz.CoreTest.fifo1_enqDeqFns_wf
#assert_std3 LeanQbeTest.T.Quartz.CoreTest.fifo1_seq_wf
#assert_std3 LeanQbeTest.T.Quartz.CoreTest.fifo1_bad_never_fires

end LeanQbeTest.T.Quartz.CoreTest
