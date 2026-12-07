module

import LeanQbe.T.FastInterp.Word
import LeanQbe.T.FastInterp.WordLemmas
import LeanQbe.T.FastInterp.WordArithLemmas
import LeanQbe.T.FastInterp.OpSimLemmas
import LeanQbe.T.Fold
import LeanQbe.T.Ops
import LeanQbe.T.Ty
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.FastInterp.Word
meta import LeanQbe.T.Fold
meta import LeanQbe.T.Ops
meta import LeanQbe.T.Ty

/-!
# Boundary-value executable specification tests for `LeanQbe.T.FastInterp.Word`

Tests `evalWord c (encWordTup xs) = (c.eval? xs).map encWordTup` across boundary values for every
supported opcode at `.bool` and `.bits n` for widths `0, 1, 8, 16, 32, 63, 64`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterpWordTest

open LeanQbe.T
open LeanQbe.T.FastInterp

private def wordTupBeq : {ts : List Ty} →
    Tup (fun _ : Ty => UInt64) ts → Tup (fun _ : Ty => UInt64) ts → Bool
  | [], (), () => true
  | _ :: _, (x, xs), (y, ys) => x == y && wordTupBeq xs ys

private def optWordTupBeq {ts : List Ty} :
    Option (Tup (fun _ : Ty => UInt64) ts) →
    Option (Tup (fun _ : Ty => UInt64) ts) → Bool
  | none, none => true
  | some xs, some ys => wordTupBeq xs ys
  | _, _ => false

private def checkOp {as rs : List Ty} (c : OpCode as rs) (xs : Tup Val as) : Bool :=
  c.wordSupported && optWordTupBeq (evalWord c (encWordTup xs)) ((c.eval? xs).map encWordTup)

private def boundaryVals (n : Nat) : List (BitVec n) :=
  if n == 0 then [0#n]
  else
    [0#n, 1#n, 2#n, 3#n, BitVec.allOnes n, BitVec.intMin n,
     BitVec.intMin n - 1#n, BitVec.intMin n + 1#n]

private def checkAllPairs {rs : List Ty} (n : Nat) (mk : OpCode [.bits n, .bits n] rs) : Bool :=
  (boundaryVals n).all fun a =>
    (boundaryVals n).all fun b =>
      checkOp mk (a, b, ())

private def checkAllUnary {rs : List Ty} (n : Nat) (mk : OpCode [.bits n] rs) : Bool :=
  (boundaryVals n).all fun a => checkOp mk (a, ())

private def checkWidth (n : Nat) : Bool :=
  checkAllUnary n (.copy (.bits n)) &&
  checkAllPairs n (.add (.bits n)) &&
  checkAllPairs n (.sub (.bits n)) &&
  checkAllPairs n (.mul (.bits n)) &&
  checkAllUnary n (.neg (.bits n)) &&
  checkAllPairs n (.and (.bits n)) &&
  checkAllPairs n (.or (.bits n)) &&
  checkAllPairs n (.xor (.bits n)) &&
  checkAllUnary n (.not (.bits n)) &&
  checkAllPairs n (.shl (.bits n)) &&
  checkAllPairs n (.lshr (.bits n)) &&
  checkAllPairs n (.ashr (.bits n)) &&
  checkAllPairs n (.rotl (.bits n)) &&
  checkAllPairs n (.rotr (.bits n)) &&
  checkAllUnary n (.clz n) &&
  checkAllUnary n (.ctz n) &&
  checkAllUnary n (.popcnt n) &&
  checkAllPairs n (.cmp .eq (.bits n)) &&
  checkAllPairs n (.cmp .ne (.bits n)) &&
  checkAllPairs n (.cmp .ult (.bits n)) &&
  checkAllPairs n (.cmp .ule (.bits n)) &&
  checkAllPairs n (.cmp .ugt (.bits n)) &&
  checkAllPairs n (.cmp .uge (.bits n)) &&
  checkAllPairs n (.cmp .slt (.bits n)) &&
  checkAllPairs n (.cmp .sle (.bits n)) &&
  checkAllPairs n (.cmp .sgt (.bits n)) &&
  checkAllPairs n (.cmp .sge (.bits n)) &&
  ([false, true].all fun c =>
    (boundaryVals n).all fun a =>
      (boundaryVals n).all fun b =>
        checkOp (.select (.bits n)) (c, a, b, ()) &&
        checkOp (.addc n) (a, b, c, ()) &&
        checkOp (.subb n) (a, b, c, ())) &&
  [false, true].all (fun b => checkOp (.ofBool n) (b, ())) &&
  checkAllPairs n (.umulw n) &&
  checkAllPairs n (.smulw n) &&
  checkAllPairs n (.udiv n) &&
  checkAllPairs n (.sdiv n) &&
  checkAllPairs n (.urem n) &&
  checkAllPairs n (.srem n) &&
  checkAllPairs n (.udiv0 n) &&
  checkAllPairs n (.sdiv0 n) &&
  checkOp (.bitcast (.bits n) (.bits n) rfl) (BitVec.allOnes n, ())

private def checkBoolOps : Bool :=
  [false, true].all fun a =>
    checkOp (.copy .bool) (a, ()) &&
    checkOp (.neg .bool) (a, ()) &&
    checkOp (.not .bool) (a, ()) &&
    checkOp (.bitcast .bool (.bits 1) rfl) (a, ()) &&
    checkOp (.bitcast (.bits 1) .bool rfl) (BitVec.ofBool a, ()) &&
    [false, true].all fun b =>
      checkOp (.add .bool) (a, b, ()) &&
      checkOp (.sub .bool) (a, b, ()) &&
      checkOp (.mul .bool) (a, b, ()) &&
      checkOp (.and .bool) (a, b, ()) &&
      checkOp (.or .bool) (a, b, ()) &&
      checkOp (.xor .bool) (a, b, ()) &&
      checkOp (.shl .bool) (a, b, ()) &&
      checkOp (.lshr .bool) (a, b, ()) &&
      checkOp (.ashr .bool) (a, b, ()) &&
      checkOp (.rotl .bool) (a, b, ()) &&
      checkOp (.rotr .bool) (a, b, ()) &&
      checkOp (.cmp .eq .bool) (a, b, ()) &&
      checkOp (.cmp .ne .bool) (a, b, ()) &&
      checkOp (.cmp .ult .bool) (a, b, ()) &&
      checkOp (.cmp .ule .bool) (a, b, ()) &&
      checkOp (.cmp .ugt .bool) (a, b, ()) &&
      checkOp (.cmp .uge .bool) (a, b, ()) &&
      checkOp (.cmp .slt .bool) (a, b, ()) &&
      checkOp (.cmp .sle .bool) (a, b, ()) &&
      checkOp (.cmp .sgt .bool) (a, b, ()) &&
      checkOp (.cmp .sge .bool) (a, b, ()) &&
      [false, true].all fun c =>
        checkOp (.select .bool) (c, a, b, ())

private def checkWidthPairs : Bool :=
  [0, 1, 8, 16, 32, 63, 64].all fun m =>
    [0, 1, 8, 16, 32, 63, 64].all fun n =>
      (boundaryVals m).all fun a =>
        checkOp (.zext m n) (a, ()) &&
        checkOp (.sext m n) (a, ()) &&
        checkOp (.trunc m n) (a, ())

private def checkBswap : Bool :=
  [0, 8, 16, 24, 32, 40, 48, 56, 64].all fun n =>
    (boundaryVals n).all fun a => checkOp (.bswap (.bits n)) (a, ())

#guard checkBoolOps
#guard checkWidth 0
#guard checkWidth 1
#guard checkWidth 8
#guard checkWidth 16
#guard checkWidth 32
#guard checkWidth 63
#guard checkWidth 64
#guard checkWidthPairs
#guard checkBswap

#guard OpCode.wordSupported (.prefetch .t0) == true
#guard OpCode.wordSupported (.prefetch .t1) == true
#guard evalWord (.prefetch .t0) (0, ()) == some ()
#guard evalWord (.prefetch .t1) (42, ()) == some ()

-- Unsupported constructs are rejected cleanly
#guard Ty.wordSupported (.bits 65) == false
#guard Ty.wordSupported f64 == false
#guard Ty.wordSupported (.pair i32 i32) == false
#guard OpCode.wordSupported (.add (.bits 65)) == false
#guard OpCode.wordSupported (.fadd f64) == false
#guard OpCode.wordSupported (.ternlog i32 0#8) == false
#guard OpCode.wordSupported (.fshl 32) == false
#guard OpCode.wordSupported (.fshr 32) == false
#guard OpCode.wordSupported (.cls 32) == false
#guard OpCode.wordSupported (.rbit 32) == false
#guard OpCode.wordSupported (.blend i32) == false
#guard OpCode.wordSupported (.mkpair i32 i32) == false
#guard OpCode.wordSupported (.unpair i32 i32) == false

-- Axiom footprint verification (must be <= std3: propext, Classical.choice, Quot.sound)
#assert_std3 LeanQbe.T.FastInterp.enc_inj
#assert_std3 LeanQbe.T.FastInterp.encWordTup_inj
#assert_std3 LeanQbe.T.FastInterp.sextWord_eq_enc
#assert_std3 LeanQbe.T.FastInterp.mulHi64_toNat
#assert_std3 LeanQbe.T.FastInterp.umulHiWord_eq
#assert_std3 LeanQbe.T.FastInterp.smulHiWord_eq
#assert_std3 LeanQbe.T.FastInterp.bswapWord_bits
#assert_std3 LeanQbe.T.FastInterp.clzAux_eq
#assert_std3 LeanQbe.T.FastInterp.ctzAux_eq
#assert_std3 LeanQbe.T.FastInterp.popcntAux_eq
#assert_std3 LeanQbe.T.FastInterp.cmpWord_bits
#assert_std3 LeanQbe.T.FastInterp.addcWord_eq
#assert_std3 LeanQbe.T.FastInterp.subbWord_eq
#assert_std3 LeanQbe.T.FastInterp.sdivWord_eq
#assert_std3 LeanQbe.T.FastInterp.sremWord_eq
#assert_std3 LeanQbe.T.FastInterp.opSim

end LeanQbeTest.T.FastInterpWordTest
