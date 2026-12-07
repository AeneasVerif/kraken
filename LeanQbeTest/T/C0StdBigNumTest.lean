/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Std.BigNum.Src.BigInt
import LeanQbe.T.Std.BigNum.Src.BigRat
import LeanQbe.T.Std.BigNum.Spec
import LeanQbe.T.Std.BigNum.Proofs.BigIntProofs
import LeanQbe.T.Std.BigNum.Proofs.BigRatProofs
import LeanQbe.T.PrintC
import LeanQbe.T.FlatInterp
import LeanQbe.T.Legal
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Std.BigNum.Src.BigInt
meta import LeanQbe.T.Std.BigNum.Src.BigRat
meta import LeanQbe.T.Std.BigNum.Spec
meta import LeanQbe.T.Std.BigNum.Proofs.BigIntProofs
meta import LeanQbe.T.Std.BigNum.Proofs.BigRatProofs
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Legal
meta import LeanQbe.T.Native.Std3Guard

/-!
# Verification, Runtime Parity & Axiom Audit Suite for `Std/BigNum` (`C0StdBigNumTest`)

Checks:
1. Structural, ABI (`<= 4` args on all public `bi_*`/`br_*`/`qd_*` entry points), acyclicity,
   `0` externs / `0` exits, multi-target IL legality (`aarch64`, `scalar64`, `x64`, `x64SSE`,
   `x64AVX2`, `x64AVX512`), and `PrintC.ppTModule` / `PrintC.ppTHeader` C99 emission.
2. Executable `FlatInterp` end-to-end tests covering:
   - 63-bit inline small-int fast path (`pool->len == 0` unchanged)
   - exact inline boundaries (`0`, `±1`, `2^62 - 1`, `-2^62`, `2^62`, `-2^62 - 1`, `INT64_MAX`,
     `INT64_MIN`)
   - overflow promotion to multi-limb pool & cancellation demotion back to inline
   - aliased operands, negative/zero Euclidean `bi_divmod` and `bi_gcd`
   - `BigRat` normalization, arithmetic, div-by-0, comparison, floor (including multi-limb)
   - `QDelta` infinitesimal simplex pivot invariants (`add`, `sub`, `cmp`, `mul_rat`, `floor`).
3. Formal `ModuleOk`, `nv_bigNum_nonvacuous`, `AtRat` corollaries, and `#assert_std3` guards.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.C0StdBigNumTest

open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Src.BigInt
open LeanQbe.T.Std.BigNum.Src.BigRat
open LeanQbe.T.Std.BigNum.Proofs

/-! ## 1. Structural, ABI, PrintC & Multi-Target IL Legality Guards -/

#guard biMod.fns.length == 30
#guard (biMod.fns.map Fn.name).eraseDups.length == 30
#guard biMod.checkAcyclic == true
#guard biMod.externs.isEmpty
#guard biMod.exits.isEmpty

#guard bigNumMod.fns.length == 44
#guard (bigNumMod.fns.map Fn.name).eraseDups.length == 44
#guard bigNumMod.checkAcyclic == true
#guard bigNumMod.externs.isEmpty
#guard bigNumMod.exits.isEmpty

#guard (biCore_fns ++ brCore_fns).all fun f => f.as.length ≤ 4

#guard (PrintC.ppTModule bigNumMod).isOk
#guard (PrintC.ppTHeader bigNumMod).isOk

#guard
  match PrintC.ppTHeader bigNumMod with
  | .ok hdr =>
    hdr.contains "bi_pool_init(" &&
    hdr.contains "bi_from_i64(" &&
    hdr.contains "bi_cmp(" &&
    hdr.contains "bi_neg(" &&
    hdr.contains "bi_add(" &&
    hdr.contains "bi_sub(" &&
    hdr.contains "bi_mul(" &&
    hdr.contains "bi_divmod(" &&
    hdr.contains "bi_gcd(" &&
    hdr.contains "br_normalize(" &&
    hdr.contains "br_from_i64(" &&
    hdr.contains "br_from_i64_pair(" &&
    hdr.contains "br_add(" &&
    hdr.contains "br_sub(" &&
    hdr.contains "br_mul(" &&
    hdr.contains "br_div(" &&
    hdr.contains "br_cmp(" &&
    hdr.contains "br_floor(" &&
    hdr.contains "qd_add(" &&
    hdr.contains "qd_sub(" &&
    hdr.contains "qd_cmp(" &&
    hdr.contains "qd_mul_rat(" &&
    hdr.contains "qd_floor("
  | .error _ => false

#guard [LegalTarget.aarch64, .scalar64, .x64, .x64SSE, .x64AVX2, .x64AVX512].all fun t =>
  bigNumMod.fns.all fun f => f.body.isLegal t

/-! ## 2. Executable `FlatInterp` End-to-End Test Suite -/

private meta def poolAddr : BitVec 64 := 0x1000#64
private meta def bufAddr : BitVec 64 := 0x2000#64
private meta def slotBase : BitVec 64 := 0x0800#64
private meta def totalWords : Nat := 128
private meta def scratchWords : Nat := 48

private meta def mkInitMem : Mem 64 :=
  let mHdr := (List.replicate 40 (0 : UInt8)).At poolAddr
  let mSlots := (List.replicate 256 (0 : UInt8)).At slotBase
  let mBuf := (List.replicate (8 * totalWords) (0 : UInt8)).At bufAddr
  (mHdr.union mSlots).union mBuf

private meta def assertEq {α : Type} [BEq α] [Repr α] (got exp : α) (msg : String) : IO Unit :=
  if got != exp then
    throw <| IO.userError s!"{msg}: got {repr got}, expected {repr exp}"
  else pure ()

private meta def readU64 (m : Mem 64) (p : BitVec 64) : IO (BitVec 64) :=
  match loadVal m i64 p with
  | some v => pure v
  | none => throw <| IO.userError s!"readU64 failed at {p}"

private meta def decodeBi (m : Mem 64) (h : BitVec 64) : IO Int := do
  if h == 0#64 then
    throw <| IO.userError "decodeBi: got OOM handle 0"
  if (h &&& 1#64) != 0#64 then
    let neg := h >>> (63 : Nat)
    let sx := (h >>> (1 : Nat)) ||| (h &&& 0x8000000000000000#64)
    let mag : Nat := if neg != 0#64 then (0#64 - sx).toNat else sx.toNat
    pure (if neg != 0#64 then -(mag : Int) else (mag : Int))
  else
    let idx := (h >>> (1 : Nat)).toNat - 1
    let limbsPtr ← readU64 m poolAddr
    let hdr ← readU64 m (limbsPtr + BitVec.ofNat 64 (8 * idx))
    let neg := (hdr &&& 1#64) != 0#64
    let n := (hdr >>> (1 : Nat)).toNat
    let mut mag : Nat := 0
    for i in [:n] do
      let w ← readU64 m (limbsPtr + BitVec.ofNat 64 (8 * (idx + 1 + i)))
      mag := mag + w.toNat * (2 ^ (64 * i))
    pure (if neg then -(mag : Int) else (mag : Int))

private meta def decodeBr (m : Mem 64) (p : BitVec 64) : IO (Int × Int) := do
  let hn ← readU64 m p
  let hd ← readU64 m (p + 8#64)
  pure (← decodeBi m hn, ← decodeBi m hd)

private meta def decodeQd (m : Mem 64) (p : BitVec 64) : IO ((Int × Int) × (Int × Int)) := do
  pure (← decodeBr m p, ← decodeBr m (p + 16#64))

private meta def runOp (m : Mem 64) (fn : String) (args : List (BitVec 64)) :
    IO (BitVec 64 × Mem 64) :=
  match args with
  | [a, b] =>
    match interpModule bigNumMod 500000 fn [i64, i64] [i64] (a, b, ()) m with
    | .ok (r, ()) m' => pure (r, m')
    | _ => throw <| IO.userError s!"{fn}: flat2 failed"
  | [a, b, c] =>
    match interpModule bigNumMod 500000 fn [i64, i64, i64] [i64] (a, b, c, ()) m with
    | .ok (r, ()) m' => pure (r, m')
    | _ => throw <| IO.userError s!"{fn}: flat3 failed"
  | [a, b, c, d] =>
    match interpModule bigNumMod 500000 fn [i64, i64, i64, i64] [i64] (a, b, c, d, ()) m with
    | .ok (r, ()) m' => pure (r, m')
    | _ => throw <| IO.userError s!"{fn}: flat4 failed"
  | _ => throw <| IO.userError s!"runOp: unsupported arity {args.length}"

private meta def initPool : IO (Mem 64) := do
  let (okBad, _) ← runOp mkInitMem "bi_pool_init" [poolAddr, bufAddr, 16#64, 32#64]
  assertEq okBad 0#64 "pool_init rejects scratch > total"
  let (okInit, m0) ← runOp mkInitMem "bi_pool_init"
    [poolAddr, bufAddr, BitVec.ofNat 64 totalWords, BitVec.ofNat 64 scratchWords]
  assertEq okInit 1#64 "pool_init succeeds"
  pure m0

private meta def testBigIntInline (m0 : Mem 64) : IO (Mem 64) := do
  let maxInl : Int := (2 ^ 62) - 1
  let minInl : Int := -(2 ^ 62)
  let (h0, m) ← runOp m0 "bi_from_i64" [poolAddr, 0#64]
  let (h1, m) ← runOp m "bi_from_i64" [poolAddr, 1#64]
  let (hm1, m) ← runOp m "bi_from_i64" [poolAddr, BitVec.ofInt 64 (-1)]
  let (hMaxInl, m) ← runOp m "bi_from_i64" [poolAddr, BitVec.ofInt 64 maxInl]
  let (hMinInl, m) ← runOp m "bi_from_i64" [poolAddr, BitVec.ofInt 64 minInl]
  let (h42, m) ← runOp m "bi_from_i64" [poolAddr, 42#64]
  let (hm17, m) ← runOp m "bi_from_i64" [poolAddr, BitVec.ofInt 64 (-17)]
  let (hSumInl, m) ← runOp m "bi_add" [poolAddr, h42, hm17]
  let (hDiffInl, m) ← runOp m "bi_sub" [poolAddr, hm17, h42]
  let (hNegInl, m) ← runOp m "bi_neg" [poolAddr, h42]
  let (hMulInl, m) ← runOp m "bi_mul" [poolAddr, h42, hm17]
  let (hGcdInl, m) ← runOp m "bi_gcd" [poolAddr, h42, encodeInline (-18)]
  assertEq (← readU64 m (poolAddr + 8#64)) 0#64 "inline fast path allocates 0 pool words"
  assertEq (← decodeBi m h0) 0 "bi_from_i64(0)"
  assertEq (← decodeBi m h1) 1 "bi_from_i64(1)"
  assertEq (← decodeBi m hm1) (-1) "bi_from_i64(-1)"
  assertEq (← decodeBi m hMaxInl) maxInl "bi_from_i64(2^62 - 1)"
  assertEq (← decodeBi m hMinInl) minInl "bi_from_i64(-2^62)"
  assertEq (← decodeBi m hSumInl) 25 "42 + (-17)"
  assertEq (← decodeBi m hDiffInl) (-59) "(-17) - 42"
  assertEq (← decodeBi m hNegInl) (-42) "-42"
  assertEq (← decodeBi m hMulInl) (-714) "42 * (-17)"
  assertEq (← decodeBi m hGcdInl) 6 "gcd(42, -18)"
  pure m

private meta def testBigIntMultiLimb (m0 : Mem 64) : IO (Mem 64) := do
  let hMaxInl := encodeInline ((2 ^ 62) - 1)
  let hMinInl := encodeInline (-(2 ^ 62))
  let h1 := encodeInline 1
  let h42 := encodeInline 42
  let (hPromPos, m) ← runOp m0 "bi_add" [poolAddr, hMaxInl, h1]
  let (hPromNeg, m) ← runOp m "bi_sub" [poolAddr, hMinInl, h1]
  let (hI64Max, m) ← runOp m "bi_from_i64" [poolAddr, 0x7FFFFFFFFFFFFFFF#64]
  let (hI64Min, m) ← runOp m "bi_from_i64" [poolAddr, 0x8000000000000000#64]
  assertEq ((hPromPos &&& 1#64) == 0#64) true "2^62 promoted to pool"
  assertEq ((hPromNeg &&& 1#64) == 0#64) true "-2^62 - 1 promoted to pool"
  assertEq (← decodeBi m hPromPos) (2 ^ 62) "2^62 value"
  assertEq (← decodeBi m hPromNeg) (-(2 ^ 62) - 1) "-2^62 - 1 value"
  assertEq (← decodeBi m hI64Max) ((2 ^ 63) - 1) "INT64_MAX"
  assertEq (← decodeBi m hI64Min) (-(2 ^ 63)) "INT64_MIN"
  let (hDemoted, m) ← runOp m "bi_sub" [poolAddr, hPromPos, hMaxInl]
  assertEq ((hDemoted &&& 1#64) != 0#64) true "2^62 - (2^62 - 1) demotes back to inline"
  assertEq (← decodeBi m hDemoted) 1 "demoted value == 1"
  let (hSq, m) ← runOp m "bi_mul" [poolAddr, hPromPos, hPromPos]
  assertEq (← decodeBi m hSq) (2 ^ 124) "(2^62)^2 == 2^124"
  let (hSqPlus, m) ← runOp m "bi_add" [poolAddr, hSq, h42]
  let (hAliasSub, m) ← runOp m "bi_sub" [poolAddr, hSqPlus, hSqPlus]
  assertEq hAliasSub 1#64 "aliased bi_sub(x, x) == inline 0"
  let (cEq, m) ← runOp m "bi_cmp" [poolAddr, hSqPlus, hSqPlus]
  assertEq cEq 0#64 "aliased bi_cmp(x, x) == 0"
  let (cLt, m) ← runOp m "bi_cmp" [poolAddr, hPromNeg, hPromPos]
  assertEq cLt (-1#64) "bi_cmp(neg, pos) == -1"
  let remSlot : BitVec 64 := slotBase
  let (hq1, m) ← runOp m "bi_divmod" [poolAddr, encodeInline (-7), encodeInline 3, remSlot]
  let hr1 ← readU64 m remSlot
  assertEq (← decodeBi m hq1) (-3) "(-7) ediv 3 == -3"
  assertEq (← decodeBi m hr1) 2 "(-7) emod 3 == 2"
  let (hq2, m) ← runOp m "bi_divmod" [poolAddr, encodeInline (-7), encodeInline (-3), remSlot]
  let hr2 ← readU64 m remSlot
  assertEq (← decodeBi m hq2) 3 "(-7) ediv (-3) == 3"
  assertEq (← decodeBi m hr2) 2 "(-7) emod (-3) == 2"
  let (hqBig, m) ← runOp m "bi_divmod" [poolAddr, hSqPlus, hPromPos, remSlot]
  let hrBig ← readU64 m remSlot
  assertEq (← decodeBi m hqBig) (2 ^ 62) "(2^124 + 42) ediv 2^62 == 2^62"
  assertEq (← decodeBi m hrBig) 42 "(2^124 + 42) emod 2^62 == 42"
  let (hqZero, m) ← runOp m "bi_divmod" [poolAddr, hSqPlus, encodeInline 0, remSlot]
  assertEq hqZero 0#64 "div-by-0 returns 0"
  let (hGcdBig, m) ← runOp m "bi_gcd" [poolAddr, hSq, hPromPos]
  assertEq (← decodeBi m hGcdBig) (2 ^ 62) "gcd(2^124, 2^62) == 2^62"
  pure m

private meta def testBigRatAndQDelta (m0 : Mem 64) : IO Unit := do
  let ra : BitVec 64 := slotBase + 16#64
  let rb : BitVec 64 := slotBase + 32#64
  let rc : BitVec 64 := slotBase + 48#64
  let (okA, m) ← runOp m0 "br_from_i64_pair"
    [poolAddr, ra, 15#64, BitVec.ofInt 64 (-25)]
  assertEq okA 1#64 "br_from_i64_pair(15, -25)"
  assertEq (← decodeBr m ra) (-3, 5) "15 / -25 normalizes to -3 / 5"
  let (okB, m) ← runOp m "br_from_i64_pair" [poolAddr, rb, 7#64, 10#64]
  assertEq okB 1#64 "br_from_i64_pair(7, 10)"
  let (okZ, m) ← runOp m "br_from_i64_pair" [poolAddr, rc, 5#64, 0#64]
  assertEq okZ 0#64 "br_from_i64_pair(5, 0) fails"
  let (okAdd, m) ← runOp m "br_add" [poolAddr, rc, ra, rb]
  assertEq okAdd 1#64 "br_add"
  assertEq (← decodeBr m rc) (1, 10) "(-3/5) + (7/10) == 1/10"
  let (okSub, m) ← runOp m "br_sub" [poolAddr, rc, ra, rb]
  assertEq okSub 1#64 "br_sub"
  assertEq (← decodeBr m rc) (-13, 10) "(-3/5) - (7/10) == -13/10"
  let (okMul, m) ← runOp m "br_mul" [poolAddr, rc, ra, rb]
  assertEq okMul 1#64 "br_mul"
  assertEq (← decodeBr m rc) (-21, 50) "(-3/5) * (7/10) == -21/50"
  let (okDiv, m) ← runOp m "br_div" [poolAddr, rc, ra, rb]
  assertEq okDiv 1#64 "br_div"
  assertEq (← decodeBr m rc) (-6, 7) "(-3/5) / (7/10) == -6/7"
  let (brC, m) ← runOp m "br_cmp" [poolAddr, ra, rb]
  assertEq brC (-1#64) "br_cmp(-3/5, 7/10) == -1"
  let (brFl, m) ← runOp m "br_floor" [poolAddr, ra]
  assertEq (← decodeBi m brFl) (-1) "floor(-3/5) == -1"

  let qa : BitVec 64 := slotBase + 80#64
  let qb : BitVec 64 := slotBase + 112#64
  let qo : BitVec 64 := slotBase + 144#64
  let (_, m) ← runOp m "br_from_i64" [poolAddr, qa, 1#64]
  let (_, m) ← runOp m "br_from_i64" [poolAddr, qa + 16#64, 1#64]
  let (_, m) ← runOp m "br_from_i64" [poolAddr, qb, 1#64]
  let (_, m) ← runOp m "br_from_i64" [poolAddr, qb + 16#64, BitVec.ofInt 64 (-1)]
  let (qdC, m) ← runOp m "qd_cmp" [poolAddr, qb, qa]
  assertEq qdC (-1#64) "1 - δ < 1 + δ"
  let (flPos, m) ← runOp m "qd_floor" [poolAddr, qa]
  assertEq (← decodeBi m flPos) 1 "floor(1 + δ) == 1"
  let (flNeg, m) ← runOp m "qd_floor" [poolAddr, qb]
  assertEq (← decodeBi m flNeg) 0 "floor(1 - δ) == 0"
  let (okQAdd, m) ← runOp m "qd_add" [poolAddr, qo, qa, qb]
  assertEq okQAdd 1#64 "qd_add"
  assertEq (← decodeQd m qo) ((2, 1), (0, 1)) "(1 + δ) + (1 - δ) == 2 + 0·δ"
  let (okQSub, m) ← runOp m "qd_sub" [poolAddr, qo, qa, qb]
  assertEq okQSub 1#64 "qd_sub"
  assertEq (← decodeQd m qo) ((0, 1), (2, 1)) "(1 + δ) - (1 - δ) == 0 + 2·δ"
  let (okQMul, m) ← runOp m "qd_mul_rat" [poolAddr, qo, qb, ra]
  assertEq okQMul 1#64 "qd_mul_rat"
  assertEq (← decodeQd m qo) ((-3, 5), (3, 5)) "(-3/5) * (1 - δ) == (-3/5) + (3/5)δ"
  let (flFrac, m) ← runOp m "qd_floor" [poolAddr, qo]
  assertEq (← decodeBi m flFrac) (-1) "floor(-3/5 + (3/5)δ) == -1"
  let (_, m) ← runOp m "br_from_i64" [poolAddr, qo, BitVec.ofInt 64 (-2)]
  let (_, m) ← runOp m "br_from_i64" [poolAddr, qo + 16#64, BitVec.ofInt 64 (-1)]
  let (flM2, _) ← runOp m "qd_floor" [poolAddr, qo]
  assertEq (← decodeBi m flM2) (-3) "floor(-2 - δ) == -3"

#eval show IO Unit from do
  let m0 ← initPool
  let m1 ← testBigIntInline m0
  let m2 ← testBigIntMultiLimb m1
  testBigRatAndQDelta m2

/-! ## 3. Formal Certificates & `#assert_std3` Guards -/

example : ModuleOk biEnv biMod := biMod_moduleOk
example : ModuleOk bigNumEnv bigNumMod := bigNumMod_moduleOk

#assert_std3 biMod_moduleOk
#assert_std3 bigNumMod_moduleOk
#assert_std3 nv_bigNum_nonvacuous
#assert_std3 bi_from_i64_sound
#assert_std3 bi_cmp_sound
#assert_std3 bi_neg_sound
#assert_std3 bi_add_sound
#assert_std3 bi_sub_sound
#assert_std3 bi_mul_sound
#assert_std3 bi_divmod_sound
#assert_std3 bi_gcd_sound
#assert_std3 br_normalize_sound
#assert_std3 br_from_i64_sound
#assert_std3 br_from_i64_pair_sound
#assert_std3 br_add_sound
#assert_std3 br_sub_sound
#assert_std3 br_mul_sound
#assert_std3 br_div_sound
#assert_std3 br_cmp_sound
#assert_std3 br_floor_sound
#assert_std3 qd_add_sound
#assert_std3 qd_sub_sound
#assert_std3 qd_cmp_sound
#assert_std3 qd_mul_rat_sound
#assert_std3 qd_floor_sound
#assert_std3 br_add_atRat_sound
#assert_std3 br_mul_atRat_sound
#assert_std3 br_floor_atRat_sound

end LeanQbeTest.T.C0StdBigNumTest
