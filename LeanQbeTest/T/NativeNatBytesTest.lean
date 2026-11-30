module

import LeanQbe.T.Native.NatBytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.NatBytes

/-!
# Tests & `400 KiB` Kernel/Extraction Harness for `LeanQbe.T.Native.NatBytes`

Exercises:
1. `#guard` unit tests on length-sentineled `Nat` encoding/decoding, trailing-zero sensitivity,
   invalid sentinel rejection, `getByte` bounds, and `encodeByteArray`/`decodeByteArray`.
2. `#assert_std3` audits on all headline `NatBytes` bijection, kernel-shift, and nondeterminism
   theorems.
3. Concrete 2-outcome nondeterministic `NatMayReturn` witness test (`0` and `1` simultaneously
   without contradiction).
4. Kissat-scale `400 KiB` (`409,600` B) `Expr.lit (.natVal n)` kernel check, AST node count (`1`),
   `O(N log N)` roundtrip verification, and kernel-fast `shiftRight` length/byte-lookup harness.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.NativeNatBytesTest

open LeanQbe.T.Native

-- 1. `#guard` unit tests
#guard encodeBytes [] == 1
#guard encodeBytes [0] == 256
#guard encodeBytes [0, 0] == 65536
#guard encodeBytes [0xff] == 511
#guard encodeBytes [0x42, 0x00] == 0x010042

#guard decodeBytes (encodeBytes []) == []
#guard decodeBytes (encodeBytes [0]) == [0]
#guard decodeBytes (encodeBytes [0, 0]) == [0, 0]
#guard decodeBytes (encodeBytes [0x0f, 0x31, 0x83, 0xe0, 0x01, 0xc3]) ==
  [0x0f, 0x31, 0x83, 0xe0, 0x01, 0xc3]

#guard byteLen (encodeBytes []) == 0
#guard byteLen (encodeBytes [0]) == 1
#guard byteLen (encodeBytes [0, 0, 0]) == 3

#guard isEncodedBytes 0 == false
#guard isEncodedBytes 1 == true
#guard isEncodedBytes 2 == false
#guard isEncodedBytes 255 == false
#guard isEncodedBytes 256 == true
#guard isEncodedBytes 511 == true
#guard isEncodedBytes 512 == false

#guard getByte (encodeBytes [0xde, 0xad, 0xbe, 0xef]) 0 == 0xde
#guard getByte (encodeBytes [0xde, 0xad, 0xbe, 0xef]) 2 == 0xbe
#guard getByte (encodeBytes [0xde, 0xad, 0xbe, 0xef]) 3 == 0xef
#guard getByte (encodeBytes [0xde, 0xad, 0xbe, 0xef]) 4 == 0

#guard (decodeByteArray (encodeByteArray (ByteArray.mk #[0, 1, 2, 0, 255, 0, 0, 7, 9, 0]))).data
  == #[0, 1, 2, 0, 255, 0, 0, 7, 9, 0]

-- 2. `#assert_std3` on all headline `NatBytes` theorems
#assert_std3 LeanQbe.T.Native.encodeBytes_injective
#assert_std3 LeanQbe.T.Native.decodeBytes_encodeBytes
#assert_std3 LeanQbe.T.Native.encodeBytes_decodeBytes
#assert_std3 LeanQbe.T.Native.getByte_encodeBytes
#assert_std3 LeanQbe.T.Native.isEncodedBytes_and_byteLen_iff_shiftRight
#assert_std3 LeanQbe.T.Native.encodeByteArray_eq_encodeBytes
#assert_std3 LeanQbe.T.Native.decodeByteArray_data_toList
#assert_std3 LeanQbe.T.Native.decodeByteArray_encodeByteArray
#assert_std3 LeanQbe.T.Native.post_of_mayReturn
#assert_std3 LeanQbe.T.Native.nondetCoin_spec
#assert_std3 LeanQbe.T.Native.nondetCoin_both_outcomes
#assert_std3 LeanQbe.T.Native.nondetCoin_consistent
#assert_std3 LeanQbe.T.Native.mayReturn_of_codeImage_returns

-- 3. Theorem tests: kernel-fast `shiftRight` + simultaneous 2-outcome nondeterminism
private theorem shiftRight_cert_test :
    IsEncodedBytes nondetCoinBlob.code ∧ byteLen nondetCoinBlob.code = 8 :=
  isEncodedBytes_and_byteLen_iff_shiftRight.mpr (by decide)

private theorem nondet_both_post_test (x : Nat) :
    (0 = 0 ∨ 0 = 1) ∧ (1 = 0 ∨ 1 = 1) :=
  let ⟨h0, h1⟩ := nondetCoin_both_outcomes x
  ⟨post_of_mayReturn (nondetCoin_spec x) h0, post_of_mayReturn (nondetCoin_spec x) h1⟩

#assert_std3 shiftRight_cert_test
#assert_std3 nondet_both_post_test

-- 4. Kissat-scale `400 KiB` (`409,600` B) `Expr.lit (.natVal n)` benchmark & kernel harness
meta section

open Lean Elab Command Meta

private def mkTestBytes (len : Nat) : ByteArray := Id.run do
  let mut arr := ByteArray.emptyWithCapacity len
  for i in [:len] do
    arr := arr.push (((i * 131 + 17) % 256).toUInt8)
  return arr

private def exprNodeCount : Expr → Nat
  | .app f a => 1 + exprNodeCount f + exprNodeCount a
  | .lam _ t b _ => 1 + exprNodeCount t + exprNodeCount b
  | .forallE _ t b _ => 1 + exprNodeCount t + exprNodeCount b
  | .letE _ t v b _ => 1 + exprNodeCount t + exprNodeCount v + exprNodeCount b
  | .mdata _ e => 1 + exprNodeCount e
  | .proj _ _ e => 1 + exprNodeCount e
  | _ => 1

private def checkBlobScale (len : Nat) : MetaM Unit := do
  let ba := mkTestBytes len
  let tEnc0 ← IO.monoNanosNow
  let n := encodeByteArray ba
  let tEnc1 ← IO.monoNanosNow
  let tDec0 ← IO.monoNanosNow
  let ba' := decodeByteArray n
  let tDec1 ← IO.monoNanosNow
  unless ba == ba' do
    throwError "roundtrip mismatch at len={len}"
  let nLit := mkRawNatLit n
  unless exprNodeCount nLit == 1 do
    throwError "expected 1 Expr node for raw Nat literal, got {exprNodeCount nLit}"
  let env ← getEnv
  let hb0 ← IO.getNumHeartbeats
  let tChk0 ← IO.monoNanosNow
  match Kernel.check env {} nLit with
  | .error ex =>
    throwError "Kernel.check failed: {← (ex.toMessageData (← getOptions)).toString}"
  | .ok _ => pure ()
  let tChk1 ← IO.monoNanosNow
  let hb1 ← IO.getNumHeartbeats
  -- Verify kernel length+sentinel `(n >>> (8 * len)) == 1`
  let lenCheck := mkApp2 (mkConst ``Nat.beq)
    (mkApp2 (mkConst ``Nat.shiftRight) nLit (mkRawNatLit (8 * len))) (mkRawNatLit 1)
  let hbL0 ← IO.getNumHeartbeats
  let tLen0 ← IO.monoNanosNow
  let .ok lenRes := Kernel.whnf env {} lenCheck
    | throwError "Kernel.whnf failed on length check"
  let tLen1 ← IO.monoNanosNow
  let hbL1 ← IO.getNumHeartbeats
  unless lenRes == mkConst ``Bool.true do
    throwError "length+sentinel check did not reduce to Bool.true"
  -- Verify kernel byte lookup at midpoint
  let mid := len / 2
  let wantMid := (ba.get! mid).toNat
  let midExpr := mkApp2 (mkConst ``Nat.mod)
    (mkApp2 (mkConst ``Nat.shiftRight) nLit (mkRawNatLit (8 * mid))) (mkRawNatLit 256)
  let hbM0 ← IO.getNumHeartbeats
  let tMid0 ← IO.monoNanosNow
  let .ok midRes := Kernel.whnf env {} midExpr
    | throwError "Kernel.whnf failed on mid byte lookup"
  let tMid1 ← IO.monoNanosNow
  let hbM1 ← IO.getNumHeartbeats
  unless midRes == mkRawNatLit wantMid do
    throwError "mid byte mismatch: got {midRes}, want {wantMid}"
  let _ := (tEnc1 - tEnc0, tDec1 - tDec0, tChk1 - tChk0, hb1 - hb0,
    tLen1 - tLen0, hbL1 - hbL0, tMid1 - tMid0, hbM1 - hbM0)

#eval show CommandElabM Unit from liftTermElabM do
  checkBlobScale 64
  checkBlobScale 4096
  checkBlobScale 65536
  checkBlobScale 409600

end

end LeanQbeTest.T.NativeNatBytesTest
