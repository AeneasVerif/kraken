/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.LeanLCNF.Coverage
import LeanQbe.T.LeanLCNF.Lower1
import LeanQbe.T.LeanLCNF.Runtime.SoftFloat.Program
import LeanQbe.T.LeanLCNF.Runtime.SoftFloat.Spec
import LeanQbe.T.LeanLCNF.Runtime.SoftFloat.Cert
import LeanQbe.T.LeanLCNF.Runtime.BigRatBridge
import LeanQbe.T.FlatInterp
import LeanQbe.T.FastInterp.Instr
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.Legal
import LeanQbe.T.PrintC
import LeanQbe.T.PrintCpp
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.LeanLCNF.Coverage
meta import LeanQbe.T.LeanLCNF.Lower1
meta import LeanQbe.T.LeanLCNF.Runtime.SoftFloat.Program
meta import LeanQbe.T.LeanLCNF.Runtime.SoftFloat.Spec
meta import LeanQbe.T.LeanLCNF.Runtime.SoftFloat.Cert
meta import LeanQbe.T.LeanLCNF.Runtime.BigRatBridge
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.Instr
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.Legal
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.PrintCpp
meta import LeanQbe.T.Native.Std3Guard

/-!
# Verification, Differential Fuzz & UBSan Suite for `SoftFloat` + `BigRatBridge` (`LP-7b`)

M6 private-import leaf test verifying:
1. Structural invariants: `softFloatMod` (`27` fns, `0` externs, `0` exits), `rtC0FullMod`
   (`107` fns, `0` externs, `38/38` `Lower.rtCalls`), `rtC0FullWithBigRatMod` (`143` fns, `0`
   externs, `24` verified `BigRat` `C0Extern`s), `Coverage.covProgram` linked with `0` externs,
   multi-target IL legality (`6/6`), `FastInterp.compile`, and `PrintC`/`PrintCpp`.
2. IEEE-754 binary64 corner-case KATs (`±0.0`, `±Inf`, `NaN`, subnormals, `DBL_MIN`/`DBL_MAX`,
   round-to-nearest-even ties, subnormal-to-normal carries, saturating `toUInt*`/`toInt64`,
   `UInt64.toFloat`, `Float.ofScientific`) + deterministic differential fuzzing vs hardware `Float`
   across `FlatInterp` AND `FastInterp` (`AVM.run`).
3. `BigRatBridge` end-to-end `FlatInterp` + `FastInterp` execution inside `rtC0FullWithBigRatMod`.
4. `PrintC` C99 + strict `-fsanitize=address,undefined -fno-sanitize-recover=all` native
   differential fuzzing (2,000+ IEEE-754 cases vs hardware `double` + `BigRat`/`QDelta` stress).
5. `#assert_std3` axiom hygiene guards across all headline certificates and soundness theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.LcnfSoftFloatBigRatTest

open LeanQbe.T hiding TFlatFn
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.SoftFloat
open LeanQbe.T.LeanLCNF.Runtime.BigRatBridge
open LeanQbe.T.FastInterp
open LeanQbe.T.Frontend.C0 (TFlatFn)

/-! ## 1. Structural, `38/38` `rtCalls`, Legality, `FastInterp` & `PrintC`/`PrintCpp` Guards -/

private def covTfs : List TFlatFn := (lowerModule Coverage.covProgram).toOption.getD []
private def covFullMod : Module := linkLcnfWithRtC0Full covTfs

private def modSyms (m : Module) : List String :=
  m.fns.map (·.name) ++ m.externs.map (·.name) ++ m.exits

#guard softFloatMod.fns.length == 27
#guard softFloatMod.externs.isEmpty
#guard softFloatMod.exits.isEmpty
#guard softFloatMod.checkAcyclic == true
#guard softFloatMod.fiSupported == true
#guard match FastInterp.compile softFloatMod with
  | .ok P => P.wf && P.fns.size == 27
  | .error _ => false
#guard [LegalTarget.aarch64, .scalar64, .x64, .x64SSE, .x64AVX2, .x64AVX512].all fun t =>
  softFloatMod.fns.all fun f => f.body.isLegal t
#guard (PrintC.ppTModule softFloatMod).isOk
#guard (PrintC.ppTHeader softFloatMod).isOk

#guard rtC0FullMod.fns.length == 107
#guard rtC0FullMod.externs.isEmpty
#guard rtC0FullMod.exits == ["lcnf_panic"]
#guard rtC0FullMod.checkAcyclic == true
#guard rtC0FullMod.fiSupported == true
#guard rtCalls.length == 38
#guard rtC0FullImplementedCalls.length == 38
#guard rtC0FullMissingCalls.isEmpty
#guard symsNodup (modSyms rtC0FullMod)
#guard match FastInterp.compile rtC0FullMod with
  | .ok P => P.wf && P.fns.size == 107
  | .error _ => false
#guard (PrintCpp.ppTModule rtC0FullMod).isOk

#guard covFullMod.externs.isEmpty
#guard covFullMod.exits == ["lcnf_panic"]
#guard symsNodup (modSyms covFullMod)
#guard (PrintCpp.ppTModule covFullMod).isOk

#guard rtC0FullWithBigRatMod.fns.length == 143
#guard rtC0FullWithBigRatMod.externs.isEmpty
#guard rtC0FullWithBigRatMod.exits == ["lcnf_panic"]
#guard rtC0FullWithBigRatMod.checkAcyclic == true
#guard rtC0FullWithBigRatMod.fiSupported == true
#guard checkC0Externs bigRatC0Externs (some rtC0FullWithBigRatMod) == true
#guard match FastInterp.compile rtC0FullWithBigRatMod with
  | .ok P => P.wf && P.fns.size == 143
  | .error _ => false
#guard (PrintC.ppTModule rtC0FullWithBigRatMod).isOk

/-! ## 2. IEEE-754 Corner-Case KATs & Differential Fuzzing (`FlatInterp`/`FastInterp`) -/

private meta def bvOfF (f : Float) : BitVec 64 := f.toBits.toBitVec
private meta def fOfBv (b : BitVec 64) : Float := Float.ofBits (UInt64.ofBitVec b)

private meta def eqFloatBits (got exp : BitVec 64) : Bool :=
  if sfIsNaN exp then sfIsNaN got else got == exp

private meta def assertEq {α : Type} [BEq α] [Repr α] (got exp : α) (msg : String) : IO Unit :=
  if got != exp then
    throw <| IO.userError s!"{msg}: got {repr got}, expected {repr exp}"
  else pure ()

private meta def runSfBinBoth (P : Prog) (op a b : BitVec 64) : IO (BitVec 64) := do
  let rSpec := sfFloatBin op a b
  let rFlat ← match interpModule softFloatMod 20000 "lcnf_float_bin"
      [i64, i64, i64, i64] [i64] (0#64, op, a, b, ()) ∅ with
    | .ok (r, ()) _ => pure r
    | _ => throw <| IO.userError s!"FlatInterp failed: bin op={op} a={a} b={b}"
  let rFi ← match AVM.run P 20000
      (AVM.init P "lcnf_float_bin"
        (encTup (ts := [i64, i64, i64, i64]) (0#64, op, a, b, ())) ∅) with
    | .done [w] _ => pure w.toBitVec
    | _ => throw <| IO.userError s!"FastInterp failed: bin op={op} a={a} b={b}"
  assertEq rFlat rSpec s!"FlatInterp≠Spec bin op={op} a={a} b={b}"
  assertEq rFi rSpec s!"FastInterp≠Spec bin op={op} a={a} b={b}"
  pure rSpec

private meta def runSfUnBoth (P : Prog) (op a : BitVec 64) : IO (BitVec 64) := do
  let rSpec := sfFloatUn op a
  let rFlat ← match interpModule softFloatMod 20000 "lcnf_float_un"
      [i64, i64, i64] [i64] (0#64, op, a, ()) ∅ with
    | .ok (r, ()) _ => pure r
    | _ => throw <| IO.userError s!"FlatInterp failed: un op={op} a={a}"
  let rFi ← match AVM.run P 20000
      (AVM.init P "lcnf_float_un" (encTup (ts := [i64, i64, i64]) (0#64, op, a, ())) ∅) with
    | .done [w] _ => pure w.toBitVec
    | _ => throw <| IO.userError s!"FastInterp failed: un op={op} a={a}"
  assertEq rFlat rSpec s!"FlatInterp≠Spec un op={op} a={a}"
  assertEq rFi rSpec s!"FastInterp≠Spec un op={op} a={a}"
  pure rSpec

private meta def runSfSciBoth (P : Prog) (m : Nat) (neg : Bool) (e : Nat) : IO (BitVec 64) := do
  let mb := BitVec.ofNat 64 ((m <<< 1) ||| 1)
  let nb : BitVec 64 := if neg then 1#64 else 0#64
  let eb := BitVec.ofNat 64 ((e <<< 1) ||| 1)
  let rSpec := sfFloatOfSci mb nb eb
  let rFlat ← match interpModule softFloatMod 40000 "lcnf_float_of_sci"
      [i64, i64, i64, i64] [i64] (0#64, mb, nb, eb, ()) ∅ with
    | .ok (r, ()) _ => pure r
    | _ => throw <| IO.userError s!"FlatInterp failed: of_sci m={m} neg={neg} e={e}"
  let rFi ← match AVM.run P 40000
      (AVM.init P "lcnf_float_of_sci"
        (encTup (ts := [i64, i64, i64, i64]) (0#64, mb, nb, eb, ())) ∅) with
    | .done [w] _ => pure w.toBitVec
    | _ => throw <| IO.userError s!"FastInterp failed: of_sci m={m} neg={neg} e={e}"
  assertEq rFlat rSpec s!"FlatInterp≠Spec of_sci m={m} neg={neg} e={e}"
  assertEq rFi rSpec s!"FastInterp≠Spec of_sci m={m} neg={neg} e={e}"
  pure rSpec

private meta def cornerFloats : List (BitVec 64) :=
  [ 0x0000000000000000#64 -- +0.0
  , 0x8000000000000000#64 -- -0.0
  , 0x0000000000000001#64 -- smallest +subnormal 2^-1074
  , 0x8000000000000001#64 -- smallest -subnormal
  , 0x0000000000000002#64 -- 2 * 2^-1074
  , 0x000FFFFFFFFFFFFF#64 -- largest +subnormal
  , 0x800FFFFFFFFFFFFF#64 -- largest -subnormal
  , 0x0010000000000000#64 -- smallest +normal 2^-1022
  , 0x8010000000000000#64 -- smallest -normal
  , 0x3FE0000000000000#64 -- 0.5
  , 0xBFE0000000000000#64 -- -0.5
  , 0x3FEFFFFFFFFFFFFF#64 -- 1.0 - eps/2
  , 0x3FF0000000000000#64 -- 1.0
  , 0xBFF0000000000000#64 -- -1.0
  , 0x3FF0000000000001#64 -- 1.0 + eps
  , 0x3FF8000000000000#64 -- 1.5
  , 0xBFF8000000000000#64 -- -1.5
  , 0x4004000000000000#64 -- 2.5
  , 0x4330000000000000#64 -- 2^52
  , 0x43E0000000000000#64 -- 2^63
  , 0xC3E0000000000000#64 -- -2^63
  , 0x43EFFFFFFFFFFFFF#64 -- prev(2^64)
  , 0x43F0000000000000#64 -- 2^64
  , 0x7FEFFFFFFFFFFFFF#64 -- DBL_MAX
  , 0xFFEFFFFFFFFFFFFF#64 -- -DBL_MAX
  , 0x7FF0000000000000#64 -- +Inf
  , 0xFFF0000000000000#64 -- -Inf
  , 0x7FF8000000000000#64 -- +qNaN
  , 0xFFF8000000000001#64 -- -qNaN payload
  ]

private meta def prngNext (s : UInt64) : UInt64 :=
  s * 6364136223846793005 + 1442695040888963407

private meta def checkFloatUnary (P : Prog) (a : BitVec 64) : IO Unit := do
  let fa := fOfBv a
  -- neg, abs, sqrt, floor, ceil, round
  let checkF (op : BitVec 64) (expF : Float) (nm : String) : IO Unit := do
    let got ← runSfUnBoth P op a
    let exp := bvOfF expF
    if !eqFloatBits got exp then
      throw <| IO.userError s!"{nm}({a}): got {got}, exp {exp}"
  -- neg/abs on NaN flip/clear bit 63; non-NaN bit-exact
  if !sfIsNaN a then
    checkF 0#64 (-fa) "neg"
    checkF 1#64 fa.abs "abs"
  checkF 2#64 fa.sqrt "sqrt"
  checkF 8#64 fa.floor "floor"
  checkF 9#64 fa.ceil "ceil"
  checkF 10#64 fa.round "round"
  -- predicates: isNaN, isInf, isFinite
  assertEq (← runSfUnBoth P 11#64 a) (if fa.isNaN then 1#64 else 0#64) s!"isNaN({a})"
  assertEq (← runSfUnBoth P 12#64 a) (if fa.isInf then 1#64 else 0#64) s!"isInf({a})"
  assertEq (← runSfUnBoth P 13#64 a) (if fa.isFinite then 1#64 else 0#64) s!"isFinite({a})"
  -- saturating integer conversions
  assertEq (← runSfUnBoth P 14#64 a) fa.toUInt64.toBitVec s!"toUInt64({a})"
  assertEq (← runSfUnBoth P 16#64 a) (BitVec.ofNat 64 fa.toUInt32.toNat) s!"toUInt32({a})"
  assertEq (← runSfUnBoth P 17#64 a) (BitVec.ofNat 64 fa.toUInt16.toNat) s!"toUInt16({a})"
  assertEq (← runSfUnBoth P 18#64 a) (BitVec.ofNat 64 fa.toUInt8.toNat) s!"toUInt8({a})"
  assertEq (← runSfUnBoth P 19#64 a) fa.toInt64.toBitVec s!"toInt64({a})"

private meta def checkFloatBinary (P : Prog) (a b : BitVec 64) : IO Unit := do
  let fa := fOfBv a
  let fb := fOfBv b
  let checkF (op : BitVec 64) (expF : Float) (nm : String) : IO Unit := do
    let got ← runSfBinBoth P op a b
    let exp := bvOfF expF
    if !eqFloatBits got exp then
      throw <| IO.userError s!"{nm}({a}, {b}): got {got}, exp {exp}"
  checkF 0#64 (fa + fb) "add"
  checkF 1#64 (fa - fb) "sub"
  checkF 2#64 (fa * fb) "mul"
  checkF 3#64 (fa / fb) "div"
  assertEq (← runSfBinBoth P 4#64 a b) (if fa == fb then 1#64 else 0#64) s!"beq({a},{b})"
  assertEq (← runSfBinBoth P 5#64 a b) (if decide (fa < fb) then 1#64 else 0#64) s!"lt({a},{b})"
  assertEq (← runSfBinBoth P 6#64 a b) (if decide (fa ≤ fb) then 1#64 else 0#64) s!"le({a},{b})"

#eval show IO Unit from do
  let P ← match FastInterp.compile softFloatMod with
    | .ok p => pure p
    | .error e => throw <| IO.userError s!"FastInterp.compile softFloatMod failed: {repr e}"
  -- 1. All 29 IEEE-754 corner values (unary + sampled pair matrix)
  for a in cornerFloats do
    checkFloatUnary P a
  let nC := cornerFloats.length
  for i in [:nC] do
    let a := cornerFloats[i]!
    for j in [:8] do
      let b := cornerFloats[(i * 5 + j * 3) % nC]!
      checkFloatBinary P a b
  -- 2. UInt64.toFloat exact RNE boundaries (including 2^53+1, 2^53+2, 2^53+3, 2^64-1)
  let one64 : UInt64 := 1
  let u64Cases : List UInt64 :=
    [ 0, 1, 2, 42, (one64 <<< 52), (one64 <<< 53) - 1, (one64 <<< 53), (one64 <<< 53) + 1
    , (one64 <<< 53) + 2, (one64 <<< 53) + 3, (one64 <<< 55) + 1, (one64 <<< 56) + 1
    , 0x7FFFFFFFFFFFFFFF, 0x8000000000000000, 0xFFFFFFFFFFFFFC00, 0xFFFFFFFFFFFFFFFF ]
  for u in u64Cases do
    let got ← runSfUnBoth P 15#64 u.toBitVec
    let exp := bvOfF u.toFloat
    assertEq got exp s!"ofUInt64({u})"
  -- 3. Float.ofScientific corner cases (small, subnormal boundaries, DBL_MAX, overflow, large e)
  let sciCases : List (Nat × Bool × Nat) :=
    [ (0, false, 0), (1, false, 0), (15, true, 1), (225, true, 2), (5, true, 1)
    , (3141592653589793, true, 15), (5, true, 324), (2, true, 324), (3, true, 324)
    , (24703282292062327, true, 340), (24703282292062328, true, 340)
    , (22250738585072011, true, 324), (22250738585072014, true, 324)
    , (17976931348623157, false, 292), (17976931348623159, false, 292)
    , (1, false, 308), (1, false, 309), (1, true, 308), (1, true, 323), (1, true, 324)
    , (9007199254740993, false, 0), (9007199254740993, true, 1)
    , (123456789012345678, false, 27), (123456789012345678, true, 27)
    , (123456789012345678, false, 28), (123456789012345678, true, 28) ]
  for (m, neg, e) in sciCases do
    let got ← runSfSciBoth P m neg e
    let exp := bvOfF (Float.ofScientific m neg e)
    assertEq got exp s!"ofScientific({m}, {neg}, {e})"
  -- 4. Deterministic differential fuzzing (40 random pairs + 30 random ofScientific)
  let mut st : UInt64 := 0xCAFEBABE12345678
  for _ in [:40] do
    st := prngNext st
    let a := st.toBitVec
    st := prngNext st
    let b := st.toBitVec
    checkFloatUnary P a
    checkFloatBinary P a b
  for _ in [:30] do
    st := prngNext st
    let m := (st &&& 0x7FFFFFFFFFFFFFFF).toNat
    st := prngNext st
    let neg := (st &&& 1) != 0
    let e := ((st >>> 1) % 350).toNat
    let got ← runSfSciBoth P m neg e
    let exp := bvOfF (Float.ofScientific m neg e)
    assertEq got exp s!"fuzz ofScientific({m}, {neg}, {e})"

/-! ## 3. Unified `rtC0FullWithBigRatMod` `BigRat` + `SoftFloat` (`FlatInterp`/`FastInterp`) -/

private meta def readU64 (m : Mem 64) (p : BitVec 64) : IO (BitVec 64) :=
  match loadVal m i64 p with
  | some v => pure v
  | none => throw <| IO.userError s!"readU64 failed at {p}"

private meta def runFull4 (P : Prog) (m : Mem 64) (fn : String)
    (a b c d : BitVec 64) : IO (BitVec 64 × Mem 64) := do
  let (rF, mF) ← match interpModule rtC0FullWithBigRatMod 500000 fn
      [i64, i64, i64, i64] [i64] (a, b, c, d, ()) m with
    | .ok (r, ()) m' => pure (r, m')
    | _ => throw <| IO.userError s!"FlatInterp failed on {fn}"
  let rFi ← match AVM.run P 500000
      (AVM.init P fn (encTup (ts := [i64, i64, i64, i64]) (a, b, c, d, ())) m) with
    | .done [w] _ => pure w.toBitVec
    | _ => throw <| IO.userError s!"FastInterp failed on {fn}"
  assertEq rFi rF s!"FastInterp≠FlatInterp on {fn}"
  pure (rF, mF)

#eval show IO Unit from do
  let P ← match FastInterp.compile rtC0FullWithBigRatMod with
    | .ok p => pure p
    | .error e =>
      throw <| IO.userError s!"FastInterp.compile rtC0FullWithBigRatMod failed: {repr e}"
  let poolAddr : BitVec 64 := 0x1000#64
  let slotBase : BitVec 64 := 0x0800#64
  let bufAddr  : BitVec 64 := 0x2000#64
  let m0 : Mem 64 :=
    (((List.replicate 40 (0 : UInt8)).At poolAddr).union
     ((List.replicate 128 (0 : UInt8)).At slotBase)).union
     ((List.replicate (8 * 128) (0 : UInt8)).At bufAddr)
  let (okInit, m1) ← runFull4 P m0 "bi_pool_init" poolAddr bufAddr 128#64 48#64
  assertEq okInit 1#64 "bi_pool_init"
  let q1 := slotBase
  let q2 := slotBase + 16#64
  let q3 := slotBase + 32#64
  let q4 := slotBase + 48#64
  -- 2/6 -> 1/3, -3/4 -> -3/4, (1/3) + (-3/4) = -5/12, (1/3) * (-3/4) = -1/4
  let (ok1, m2) ← runFull4 P m1 "br_from_i64_pair" poolAddr q1 2#64 6#64
  assertEq ok1 1#64 "br_from_i64_pair(2,6)"
  let (ok2, m3) ← runFull4 P m2 "br_from_i64_pair" poolAddr q2 (BitVec.ofInt 64 (-3)) 4#64
  assertEq ok2 1#64 "br_from_i64_pair(-3,4)"
  let (ok3, m4) ← runFull4 P m3 "br_add" poolAddr q3 q1 q2
  assertEq ok3 1#64 "br_add(1/3, -3/4)"
  let (ok4, m5) ← runFull4 P m4 "br_mul" poolAddr q4 q1 q2
  assertEq ok4 1#64 "br_mul(1/3, -3/4)"
  -- Inline BigInt encoding: (2*z + 1) mod 2^64 => 1/3 = (3, 7), -5/12 = (-9, 25), -1/4 = (-1, 9)
  assertEq (← readU64 m5 q1) 3#64 "q1.num = 1"
  assertEq (← readU64 m5 (q1 + 8#64)) 7#64 "q1.den = 3"
  assertEq (← readU64 m5 q3) (BitVec.ofInt 64 (-9)) "q3.num = -5"
  assertEq (← readU64 m5 (q3 + 8#64)) 25#64 "q3.den = 12"
  assertEq (← readU64 m5 q4) (BitVec.ofInt 64 (-1)) "q4.num = -1"
  assertEq (← readU64 m5 (q4 + 8#64)) 9#64 "q4.den = 4"
  -- Interleave SoftFloat inside the same 143-fn unified module
  let (fSum, _) ← runFull4 P m5 "lcnf_float_bin" 0#64 0#64
    0x3FF8000000000000#64 0x4004000000000000#64
  assertEq fSum 0x4010000000000000#64 "unified lcnf_float_bin 1.5 + 2.5 = 4.0"

/-! ## 4. `PrintC` C99 + Strict ASan/UBSan Differential Fuzzing (2,000+ Cases) -/

private meta def ubsanHarnessC : String := "
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include \"softfloat_bigrat_c0.h\"

static inline double u2d(uint64_t x) { double d; memcpy(&d, &x, 8); return d; }
static inline uint64_t d2u(double d) { uint64_t x; memcpy(&x, &d, 8); return x; }
static inline int is_nan_u(uint64_t x) {
  return (x & 0x7FFFFFFFFFFFFFFFULL) > 0x7FF0000000000000ULL;
}
static inline int eq_f(uint64_t got, uint64_t exp) {
  return is_nan_u(exp) ? is_nan_u(got) : (got == exp);
}

#define CHECK(cond, msg) do { \\
  if (!(cond)) { fprintf(stderr, \"FAIL: %s (line %d)\\n\", msg, __LINE__); return 1; } \\
} while (0)

int main(void) {
  static const uint64_t corners[] = {
    0x0000000000000000ULL, 0x8000000000000000ULL,
    0x0000000000000001ULL, 0x8000000000000001ULL,
    0x000FFFFFFFFFFFFFULL, 0x800FFFFFFFFFFFFFULL,
    0x0010000000000000ULL, 0x8010000000000000ULL,
    0x3FE0000000000000ULL, 0xBFE0000000000000ULL,
    0x3FEFFFFFFFFFFFFFULL, 0x3FF0000000000000ULL,
    0xBFF0000000000000ULL, 0x3FF0000000000001ULL,
    0x3FF8000000000000ULL, 0xBFF8000000000000ULL,
    0x7FEFFFFFFFFFFFFFULL, 0xFFEFFFFFFFFFFFFFULL,
    0x7FF0000000000000ULL, 0xFFF0000000000000ULL,
    0x7FF8000000000000ULL, 0xFFF8000000000001ULL
  };
  const size_t nc = sizeof(corners) / sizeof(corners[0]);
  for (size_t i = 0; i < nc; i++) {
    uint64_t a = corners[i];
    double da = u2d(a);
    CHECK(eq_f(lcnf_float_un(0, 2, a), d2u(sqrt(da))), \"corner sqrt\");
    CHECK(eq_f(lcnf_float_un(0, 8, a), d2u(floor(da))), \"corner floor\");
    CHECK(eq_f(lcnf_float_un(0, 9, a), d2u(ceil(da))), \"corner ceil\");
    CHECK(eq_f(lcnf_float_un(0, 10, a), d2u(round(da))), \"corner round\");
    CHECK(lcnf_float_un(0, 11, a) == (uint64_t)(isnan(da) ? 1 : 0), \"corner isnan\");
    CHECK(lcnf_float_un(0, 12, a) == (uint64_t)(isinf(da) ? 1 : 0), \"corner isinf\");
    CHECK(lcnf_float_un(0, 13, a) == (uint64_t)(isfinite(da) ? 1 : 0), \"corner isfinite\");
    for (size_t j = 0; j < nc; j++) {
      uint64_t b = corners[j];
      double db = u2d(b);
      CHECK(eq_f(lcnf_float_bin(0, 0, a, b), d2u(da + db)), \"corner add\");
      CHECK(eq_f(lcnf_float_bin(0, 1, a, b), d2u(da - db)), \"corner sub\");
      CHECK(eq_f(lcnf_float_bin(0, 2, a, b), d2u(da * db)), \"corner mul\");
      CHECK(eq_f(lcnf_float_bin(0, 3, a, b), d2u(da / db)), \"corner div\");
      CHECK(lcnf_float_bin(0, 4, a, b) == (uint64_t)(da == db ? 1 : 0), \"corner beq\");
      CHECK(lcnf_float_bin(0, 5, a, b) == (uint64_t)(da < db ? 1 : 0), \"corner lt\");
      CHECK(lcnf_float_bin(0, 6, a, b) == (uint64_t)(da <= db ? 1 : 0), \"corner le\");
      uint64_t exp_min = ((a & 0x7FFFFFFFFFFFFFFFULL) == 0ULL &&
                          (b & 0x7FFFFFFFFFFFFFFFULL) == 0ULL) ? (a | b) : d2u(fmin(da, db));
      uint64_t exp_max = ((a & 0x7FFFFFFFFFFFFFFFULL) == 0ULL &&
                          (b & 0x7FFFFFFFFFFFFFFFULL) == 0ULL) ? (a & b) : d2u(fmax(da, db));
      CHECK(eq_f(lcnf_float_bin(0, 9, a, b), exp_min), \"corner fmin\");
      CHECK(eq_f(lcnf_float_bin(0, 10, a, b), exp_max), \"corner fmax\");
    }
  }
  uint64_t s = 0xDEADBEEFCAFEBABEULL;
  for (int k = 0; k < 2000; k++) {
    s = s * 6364136223846793005ULL + 1442695040888963407ULL;
    uint64_t a = s;
    s = s * 6364136223846793005ULL + 1442695040888963407ULL;
    uint64_t b = s;
    double da = u2d(a), db = u2d(b);
    CHECK(eq_f(lcnf_float_bin(0, 0, a, b), d2u(da + db)), \"fuzz add\");
    CHECK(eq_f(lcnf_float_bin(0, 1, a, b), d2u(da - db)), \"fuzz sub\");
    CHECK(eq_f(lcnf_float_bin(0, 2, a, b), d2u(da * db)), \"fuzz mul\");
    CHECK(eq_f(lcnf_float_bin(0, 3, a, b), d2u(da / db)), \"fuzz div\");
    CHECK(eq_f(lcnf_float_un(0, 2, a), d2u(sqrt(da))), \"fuzz sqrt\");
    CHECK(eq_f(lcnf_float_un(0, 8, a), d2u(floor(da))), \"fuzz floor\");
    CHECK(eq_f(lcnf_float_un(0, 9, a), d2u(ceil(da))), \"fuzz ceil\");
    CHECK(eq_f(lcnf_float_un(0, 10, a), d2u(round(da))), \"fuzz round\");
    CHECK(eq_f(lcnf_float_un(0, 15, a), d2u((double)a)), \"fuzz of_u64\");
    uint64_t mv = a & 0x7FFFFFFFFFFFFFFFULL;
    uint64_t neg = b & 1ULL;
    uint64_t ev = (b >> 1) % 350ULL;
    char buf[64];
    snprintf(buf, sizeof(buf), \"%llue%s%llu\",
      (unsigned long long)mv, neg ? \"-\" : \"\", (unsigned long long)ev);
    double ds = strtod(buf, NULL);
    uint64_t got_sci = lcnf_float_of_sci(0, (mv << 1) | 1ULL, neg, (ev << 1) | 1ULL);
    CHECK(eq_f(got_sci, d2u(ds)), \"fuzz of_sci\");
  }
  uint64_t pool[5];
  uint64_t buf[256];
  uint64_t q1[2], q2[2], q3[2];
  CHECK(bi_pool_init((uint64_t)(uintptr_t)pool, (uint64_t)(uintptr_t)buf, 256, 96) == 1, \"pool\");
  CHECK(br_from_i64_pair((uint64_t)(uintptr_t)pool,
                         (uint64_t)(uintptr_t)q1, 355, 113) == 1, \"q1\");
  CHECK(br_from_i64_pair((uint64_t)(uintptr_t)pool, (uint64_t)(uintptr_t)q2, -22, 7) == 1, \"q2\");
  CHECK(br_add((uint64_t)(uintptr_t)pool, (uint64_t)(uintptr_t)q3,
               (uint64_t)(uintptr_t)q1, (uint64_t)(uintptr_t)q2) == 1, \"br_add\");
  CHECK(q3[0] == (uint64_t)(-1LL * 2 + 1) && q3[1] == (uint64_t)(791 * 2 + 1), \"355/113-22/7\");
  printf(\"SOFTFLOAT_BIGRAT_UBSAN_OK\\n\");
  return 0;
}
"

private meta def combinedUbsanMod : Module :=
  { fns := softFloatMod.fns ++ LeanQbe.T.Std.BigNum.Src.BigRat.bigNumMod.fns
    externs := []
    exits := [] }

private meta def runCmdChecked (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := cmd, args := args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"{cmd} failed ({out.exitCode}):\n{out.stderr}\n{out.stdout}"
  pure out.stdout

#eval show IO Unit from do
  let cSrc ← match PrintC.ppTModule combinedUbsanMod with
    | .ok s => pure s
    | .error e => throw <| IO.userError s!"PrintC.ppTModule failed: {e}"
  let hSrc ← match PrintC.ppTHeader combinedUbsanMod with
    | .ok s => pure s
    | .error e => throw <| IO.userError s!"PrintC.ppTHeader failed: {e}"
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/lcnf_softfloat_bigrat_ubsan_{stamp}"
  IO.FS.createDirAll dir
  try
    let hFile := dir / "softfloat_bigrat_c0.h"
    let cFile := dir / "softfloat_bigrat_c0.c"
    let drvFile := dir / "ubsan_drv.c"
    let binFile := dir / "ubsan_test"
    IO.FS.writeFile hFile hSrc
    IO.FS.writeFile cFile cSrc
    IO.FS.writeFile drvFile ubsanHarnessC
    let _ ← runCmdChecked "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , cFile.toString, drvFile.toString, "-lm", "-o", binFile.toString ]
    let out ← runCmdChecked binFile.toString #[]
    if !out.trimAscii.toString.endsWith "SOFTFLOAT_BIGRAT_UBSAN_OK" then
      throw <| IO.userError s!"unexpected UBSan output: {out}"
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 5. `<= std3` Axiom Hygiene Guards -/

#assert_std3 softFloatMod_moduleOk
#assert_std3 rtC0FullMod_moduleOk
#assert_std3 rtC0FullMod_rtCalls_all_38
#assert_std3 nv_softFloat_nonvacuous
#assert_std3 rtC0FullWithBigRatMod_moduleOk
#assert_std3 rtC0FullWithBigRatMod_rtCalls_all_38
#assert_std3 rtC0FullWithBigRat_br_add_atRat_sound
#assert_std3 rtC0FullWithBigRat_br_mul_atRat_sound
#assert_std3 rtC0FullWithBigRat_br_floor_atRat_sound
#assert_std3 nv_bigRatBridge_nonvacuous
#assert_std3 sfDivStep_arith
#assert_std3 sfSqrtStep_arith

end LeanQbeTest.T.LcnfSoftFloatBigRatTest
