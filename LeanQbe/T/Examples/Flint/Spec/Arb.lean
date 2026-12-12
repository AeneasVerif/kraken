/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Std.BigNum.Spec
public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Spec.Mag

/-!
# FrameCalc Heap Predicates & Fundamental Ball-Inclusion Specs for Arb/Acb (`Flint/Spec/Arb.lean`)

Arch-free, exit-insensitive (`Spec.XFree`) separation-logic heap predicates and function contracts
matching `flint_arb_types.h` byte-for-byte:
* `ArbCtxAt` (`24` B `ArbCtx { pool@0, scratch@8, scratch_cap@16 }` + `BiPool.At` + `region`)
* `ArfVal`, `ArfAt` (`24` B `arf_t { mant@0, exp@8, special@16 }`), `ArfSlot`
* `ArbVal`, `ArbVal.contains`, `ArbAt` (`40` B `arb_t { mid@0, rad@24 }`), `ArbSlot`
* `AcbVal`, `AcbVal.contains`, `AcbAt` (`80` B `acb_t { real@0, imag@40 }`), `AcbSlot`
* Fundamental Ball Inclusion contracts for `arf_*`, `arb_*`, and `acb_*` against `Flint/Ref/Real`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. `ArbCtx`, `arf_t`, `arb_t`, & `acb_t` Value Models and Heap Predicates -/

/-- `ARF_EXP_BOUND = 2^58`. -/
def arfExpBound : Int := 0x0400000000000000

/-- 24-byte `ArbCtx { pool@0, scratch@8, scratch_cap@16 }` plus owned `BiPool` and scratch. -/
def ArbCtxAt (ctxPtr : BitVec 64) (st : PoolState) (scrPtr : BitVec 64) (scrCap : Nat) :
    Mem 64 → Prop :=
  fun m => ∃ poolPtr : BitVec 64,
    scrCap < 2 ^ 58 ∧
    (cell64 ctxPtr poolPtr ⋆
     cell64 (ctxPtr + 8#64) scrPtr ⋆
     cell64 (ctxPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
     BiPool.At poolPtr st ⋆
     region scrPtr scrCap) m

/-- Extended dyadic floating-point value of an `arf_t`. -/
inductive ArfVal where
  | finite (q : Rat)
  | posInf
  | negInf
  | nan
  deriving DecidableEq

/-- Exact decoding of an `arf_t` word triple `(mant, exp, special)` given `BigInt` handle value. -/
def ArfWord.Wf (st : PoolState) (mant exp spec : BitVec 64) (v : ArfVal) : Prop :=
  match v with
  | .finite q =>
    spec = 0#64 ∧
    ∃ z : Int, BigInt.Denotes st mant z ∧
      (z = 0 → exp = 0#64) ∧
      -arfExpBound ≤ exp.toInt ∧ exp.toInt ≤ arfExpBound ∧
      q = dyadicVal z exp.toInt
  | .posInf => spec = 1#64 ∧ mant = 1#64 ∧ exp = 0#64
  | .negInf => spec = 2#64 ∧ mant = 1#64 ∧ exp = 0#64
  | .nan => spec = 3#64 ∧ mant = 1#64 ∧ exp = 0#64

/-- 24-byte `arf_t { mant@0, exp@8, special@16 }` at `p` denoting `v : ArfVal`. -/
def ArfAt (st : PoolState) (p : BitVec 64) (v : ArfVal) : Mem 64 → Prop :=
  fun m => ∃ mant exp spec : BitVec 64,
    ArfWord.Wf st mant exp spec v ∧
    (cell64 p mant ⋆ cell64 (p + 8#64) exp ⋆ cell64 (p + 16#64) spec) m

/-- Writable 24-byte `arf_t` output slot at `p`. -/
def ArfSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ w0 w1 w2 : BitVec 64,
    (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2) m

/-- Real ball value of an `arb_t`: either a finite `RatBall` or indeterminate `[-∞, +∞]`. -/
inductive ArbVal where
  | ball (b : RatBall)
  | indet

/-- Membership of an exact real number `x : CReal` in an `ArbVal`. -/
def ArbVal.contains (x : CReal) : ArbVal → Prop
  | .ball b => CReal.inBall x b
  | .indet => True

/-- Finite predicate on `ArbVal`. -/
def ArbVal.isFinite : ArbVal → Bool
  | .ball _ => true
  | .indet => false

/-- Construct `ArbVal` from midpoint `ArfVal` and non-negative radius `Option Rat`. -/
def arbValOf (mid : ArfVal) (rad : Option Rat) (hrad : ∀ r, rad = some r → 0 ≤ r) : ArbVal :=
  match mid, rad with
  | .finite m, some r =>
    if h : 0 ≤ r then .ball ⟨m, r, h⟩ else .indet
  | _, _ => .indet

/-- 40-byte `arb_t { mid@0, rad@24 }` at `p` denoting `v : ArbVal`. -/
def ArbAt (st : PoolState) (p : BitVec 64) (v : ArbVal) : Mem 64 → Prop :=
  fun m => ∃ (mv : ArfVal) (rv : Option Rat),
    (match v with
     | .ball b => mv = .finite b.mid ∧ rv = some b.rad
     | .indet => (∀ q, mv ≠ .finite q) ∨ rv = none) ∧
    (ArfAt st p mv ⋆ MagAt (p + 24#64) rv) m

/-- Writable 40-byte `arb_t` output slot at `p`. -/
def ArbSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => (ArfSlot p ⋆ MagSlot (p + 24#64)) m

/-- Complex rectangular ball value of an `acb_t`. -/
abbrev AcbVal : Type := ArbVal × ArbVal

/-- Membership of an exact complex number `z : CComplex` in an `AcbVal`. -/
def AcbVal.contains (z : CComplex) (b : AcbVal) : Prop :=
  b.1.contains z.1 ∧ b.2.contains z.2

/-- 80-byte `acb_t { real@0, imag@40 }` at `p` denoting `v : AcbVal`. -/
def AcbAt (st : PoolState) (p : BitVec 64) (v : AcbVal) : Mem 64 → Prop :=
  fun m => (ArbAt st p v.1 ⋆ ArbAt st (p + 40#64) v.2) m

/-- Writable 80-byte `acb_t` output slot at `p`. -/
def AcbSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => (ArbSlot p ⋆ ArbSlot (p + 40#64)) m

/-! ## 2. Exact Complex Elementary Reference Helpers (`CComplex`) -/

/-- Exact complex multiplicative inverse on `CComplex` (`0⁻¹ = 0`). -/
noncomputable def cComplexInv (z : CComplex) : CComplex :=
  let n2 := z.1 * z.1 + z.2 * z.2
  (z.1 / n2, (-z.2) / n2)

/-- Exact complex division `z / w`. -/
noncomputable def cComplexDiv (z w : CComplex) : CComplex :=
  CComplex.cMul z (cComplexInv w)

/-- Exact complex natural power `z^e`. -/
def cComplexPow (z : CComplex) : Nat → CComplex
  | 0 => (1, 0)
  | e + 1 => CComplex.cMul (cComplexPow z e) z

/-- Exact complex modulus `|z| = √(x^2 + y^2)`. -/
def cComplexAbs (z : CComplex) : CReal :=
  cSqrt (z.1 * z.1 + z.2 * z.2)

/-- Exact complex exponential `exp(x + i y) = e^x cos(y) + i e^x sin(y)`. -/
def cComplexExp (z : CComplex) : CComplex :=
  (cExp z.1 * cCos z.2, cExp z.1 * cSin z.2)

/-- Exact complex sine `sin(x + i y)`. -/
noncomputable def cComplexSin (z : CComplex) : CComplex :=
  let half : CReal := CReal.ofRat (1 / 2)
  let ep := cExp z.2
  let em := cExp (-z.2)
  (cSin z.1 * (half * (ep + em)), cCos z.1 * (half * (ep - em)))

/-- Exact complex cosine `cos(x + i y)`. -/
noncomputable def cComplexCos (z : CComplex) : CComplex :=
  let half : CReal := CReal.ofRat (1 / 2)
  let ep := cExp z.2
  let em := cExp (-z.2)
  (cCos z.1 * (half * (ep + em)), -(cSin z.1 * (half * (ep - em))))

/-- Exact principal argument `arg(x + i y) ∈ (-π, π]` (`arg(0) = 0`). -/
noncomputable def cComplexArg (z : CComplex) : CReal :=
  haveI := Classical.propDecidable
  if (0 : CReal) < z.1 then cAtan (z.2 / z.1)
  else if z.1 < 0 then
    if 0 ≤ z.2 then cAtan (z.2 / z.1) + cPi else cAtan (z.2 / z.1) - cPi
  else if (0 : CReal) < z.2 then CReal.ofRat (1 / 2) * cPi
  else if z.2 < 0 then -(CReal.ofRat (1 / 2) * cPi)
  else 0

/-- Exact principal complex logarithm `log(z) = ln|z| + i arg(z)`. -/
noncomputable def cComplexLog (z : CComplex) : CComplex :=
  (cLog (cComplexAbs z), cComplexArg z)

/-- Exact principal complex square root `√z` (`Re(√z) ≥ 0`, `Re = 0 → Im ≥ 0`). -/
noncomputable def cComplexSqrt (z : CComplex) : CComplex :=
  haveI := Classical.propDecidable
  let r := cComplexAbs z
  let u := cSqrt (CReal.ofRat (1 / 2) * (r + z.1))
  let v := cSqrt (CReal.ofRat (1 / 2) * (r - z.1))
  if 0 ≤ z.2 then (u, v) else (u, -v)

/-- Exact principal complex `atan(z) = (1 / (2i)) * log((1 + i z) / (1 - i z))`. -/
noncomputable def cComplexAtan (z : CComplex) : CComplex :=
  let iz : CComplex := (-z.2, z.1)
  let num : CComplex := CComplex.cAdd (1, 0) iz
  let den : CComplex := CComplex.cSub (1, 0) iz
  let lg := cComplexLog (cComplexDiv num den)
  (CReal.ofRat (1 / 2) * lg.2, -(CReal.ofRat (1 / 2) * lg.1))

/-- Exact principal complex `atanh(z) = (1 / 2) * log((1 + z) / (1 - z))`. -/
noncomputable def cComplexAtanh (z : CComplex) : CComplex :=
  let num : CComplex := CComplex.cAdd (1, 0) z
  let den : CComplex := CComplex.cSub (1, 0) z
  let lg := cComplexLog (cComplexDiv num den)
  (CReal.ofRat (1 / 2) * lg.1, CReal.ofRat (1 / 2) * lg.2)

/-! ## 3. Core `arb` Fundamental Ball-Inclusion Specs (`Flint/Src/Arb.lean`) -/

/-- `arb_zero(x)`: sets `*x = [0 ± 0]`. -/
def arbZeroSpec : Spec [i64] [] := fun (x, ()) m Q _ =>
  ∃ (st : PoolState) (R : Mem 64 → Prop),
    st.Wf ∧ (ArbSlot x ⋆ R) m ∧
    ∀ m', (ArbAt st x (.ball (RatBall.point 0)) ⋆ R) m' → Q () m'

/-- `arb_one(x)`: sets `*x = [1 ± 0]`. -/
def arbOneSpec : Spec [i64] [] := fun (x, ()) m Q _ =>
  ∃ (st : PoolState) (R : Mem 64 → Prop),
    st.Wf ∧ (ArbSlot x ⋆ R) m ∧
    ∀ m', (ArbAt st x (.ball (RatBall.point 1)) ⋆ R) m' → Q () m'

/-- `arb_indeterminate(x)`: sets `*x = [NaN ± +∞]`. -/
def arbIndeterminateSpec : Spec [i64] [] := fun (x, ()) m Q _ =>
  ∃ (st : PoolState) (R : Mem 64 → Prop),
    st.Wf ∧ (ArbSlot x ⋆ R) m ∧
    ∀ m', (ArbAt st x .indet ⋆ R) m' → Q () m'

/-- `arb_contains_zero(pool, x) -> {0, 1}`: sound non-zero certification (`rc = 0 → 0 ∉ x`). -/
def arbContainsZeroSpec : Spec [i64, i64] [i64] := fun (poolPtr, xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArbVal) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At poolPtr st ⋆ ArbAt st xPtr vx ⋆ R) m ∧
    ∀ rc : BitVec 64,
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 0#64 → ¬ vx.contains 0) →
      Q (rc, ()) m

/-- `arb_is_positive(pool, x) -> {0, 1}`: sound strict positivity (`rc = 1 → ∀ r ∈ x, 0 < r`). -/
def arbIsPositiveSpec : Spec [i64, i64] [i64] := fun (poolPtr, xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArbVal) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At poolPtr st ⋆ ArbAt st xPtr vx ⋆ R) m ∧
    ∀ rc : BitVec 64,
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ∀ r : CReal, vx.contains r → (0 : CReal) < r) →
      Q (rc, ()) m

/-- `arb_is_negative(pool, x) -> {0, 1}`: sound strict negativity (`rc = 1 → ∀ r ∈ x, r < 0`). -/
def arbIsNegativeSpec : Spec [i64, i64] [i64] := fun (poolPtr, xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArbVal) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At poolPtr st ⋆ ArbAt st xPtr vx ⋆ R) m ∧
    ∀ rc : BitVec 64,
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ∀ r : CReal, vx.contains r → r < (0 : CReal)) →
      Q (rc, ()) m

/-- Generic unary ball-inclusion contract `∀ r ∈ x, P r → f r ∈ res` for `ArbCtx` operations. -/
def arbUnarySpec (P : CReal → Prop) (f : CReal → CReal) : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, _prec, ()) m Q _ =>
    ∃ (st : PoolState) (scrPtr : BitVec 64) (scrCap : Nat) (vx : ArbVal) (R : Mem 64 → Prop),
      st.Wf ∧ (ArbCtxAt ctxPtr st scrPtr scrCap ⋆ ArbSlot resPtr ⋆ ArbAt st xPtr vx ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ r : CReal, vx.contains r → P r → vres.contains (f r)) →
          (ArbCtxAt ctxPtr st' scrPtr scrCap ⋆ ArbAt st' resPtr vres ⋆
            ArbAt st' xPtr vx ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxAt ctxPtr st' scrPtr scrCap ⋆ ArbSlot resPtr ⋆
            ArbAt st' xPtr vx ⋆ R) m' → Q (0#64, ()) m')

/-- Generic binary ball-inclusion contract `∀ rx ∈ x, ∀ ry ∈ y, P rx ry → f rx ry ∈ res`. -/
def arbBinarySpec (P : CReal → CReal → Prop) (f : CReal → CReal → CReal) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, yPtr, _prec, ()) m Q _ =>
    ∃ (st : PoolState) (scrPtr : BitVec 64) (scrCap : Nat) (vx vy : ArbVal) (R : Mem 64 → Prop),
      st.Wf ∧
      (ArbCtxAt ctxPtr st scrPtr scrCap ⋆ ArbSlot resPtr ⋆
        ArbAt st xPtr vx ⋆ ArbAt st yPtr vy ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ rx ry : CReal, vx.contains rx → vy.contains ry → P rx ry →
            vres.contains (f rx ry)) →
          (ArbCtxAt ctxPtr st' scrPtr scrCap ⋆ ArbAt st' resPtr vres ⋆
            ArbAt st' xPtr vx ⋆ ArbAt st' yPtr vy ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxAt ctxPtr st' scrPtr scrCap ⋆ ArbSlot resPtr ⋆
            ArbAt st' xPtr vx ⋆ ArbAt st' yPtr vy ⋆ R) m' → Q (0#64, ()) m')

/-- Generic constant ball-inclusion contract `c ∈ res` for `arb_const_pi` / `arb_const_log2`. -/
def arbConstSpec (c : CReal) : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, _prec, ()) m Q _ =>
    ∃ (st : PoolState) (scrPtr : BitVec 64) (scrCap : Nat) (R : Mem 64 → Prop),
      st.Wf ∧ (ArbCtxAt ctxPtr st scrPtr scrCap ⋆ ArbSlot resPtr ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 →
          vres.contains c →
          (ArbCtxAt ctxPtr st' scrPtr scrCap ⋆ ArbAt st' resPtr vres ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxAt ctxPtr st' scrPtr scrCap ⋆ ArbSlot resPtr ⋆ R) m' → Q (0#64, ()) m')

/-- `arb_add`: certified real ball addition. -/
def arbAddSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  arbBinarySpec (fun _ _ => True) (· + ·)

/-- `arb_sub`: certified real ball subtraction. -/
def arbSubSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  arbBinarySpec (fun _ _ => True) (· - ·)

/-- `arb_mul`: certified real ball multiplication. -/
def arbMulSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  arbBinarySpec (fun _ _ => True) (· * ·)

/-- `arb_div`: certified real ball division (`ry ≠ 0`). -/
def arbDivSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  arbBinarySpec (fun _ ry => ry ≠ 0) (· / ·)

/-- `arb_sqrt`: certified real ball square root (`0 ≤ rx`). -/
def arbSqrtSpec : Spec [i64, i64, i64, i64] [i64] :=
  arbUnarySpec (fun rx => 0 ≤ rx) cSqrt

/-- `arb_const_pi`: certified enclosure of exact `cPi`. -/
def arbConstPiSpec : Spec [i64, i64, i64] [i64] := arbConstSpec cPi

/-- `arb_const_log2`: certified enclosure of exact `cLog2`. -/
def arbConstLog2Spec : Spec [i64, i64, i64] [i64] := arbConstSpec cLog2

/-- `arb_exp`: certified enclosure of exact `cExp`. -/
def arbExpSpec : Spec [i64, i64, i64, i64] [i64] := arbUnarySpec (fun _ => True) cExp

/-- `arb_log`: certified enclosure of exact `cLog` (`0 < rx`). -/
def arbLogSpec : Spec [i64, i64, i64, i64] [i64] := arbUnarySpec (fun rx => (0 : CReal) < rx) cLog

/-- `arb_atan`: certified enclosure of exact `cAtan`. -/
def arbAtanSpec : Spec [i64, i64, i64, i64] [i64] := arbUnarySpec (fun _ => True) cAtan

/-- `arb_atanh`: certified enclosure of exact `cAtanh` (`-1 < rx < 1`). -/
def arbAtanhSpec : Spec [i64, i64, i64, i64] [i64] :=
  arbUnarySpec (fun rx => -(1 : CReal) < rx ∧ rx < 1) cAtanh

/-- `arb_sin_cos(ctx, s, c, x, prec)`: simultaneous certified enclosure of `(cSin, cCos)`. -/
def arbSinCosSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, sPtr, cPtr, xPtr, _prec, ()) m Q _ =>
    ∃ (st : PoolState) (scrPtr : BitVec 64) (scrCap : Nat) (vx : ArbVal) (R : Mem 64 → Prop),
      st.Wf ∧
      (ArbCtxAt ctxPtr st scrPtr scrCap ⋆ ArbSlot sPtr ⋆ ArbSlot cPtr ⋆
        ArbAt st xPtr vx ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vs vc : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ rx : CReal, vx.contains rx → vs.contains (cSin rx) ∧ vc.contains (cCos rx)) →
          (ArbCtxAt ctxPtr st' scrPtr scrCap ⋆ ArbAt st' sPtr vs ⋆ ArbAt st' cPtr vc ⋆
            ArbAt st' xPtr vx ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxAt ctxPtr st' scrPtr scrCap ⋆ ArbSlot sPtr ⋆ ArbSlot cPtr ⋆
            ArbAt st' xPtr vx ⋆ R) m' → Q (0#64, ()) m')

/-! ## 4. Core `acb` Complex Ball-Inclusion Specs (`Flint/Src/Acb.lean`) -/

/-- `acb_contains_zero(pool, z) -> {0, 1}`: sound non-zero certification (`rc = 0 → (0,0) ∉ z`). -/
def acbContainsZeroSpec : Spec [i64, i64] [i64] := fun (poolPtr, zPtr, ()) m Q _ =>
  ∃ (st : PoolState) (vz : AcbVal) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At poolPtr st ⋆ AcbAt st zPtr vz ⋆ R) m ∧
    ∀ rc : BitVec 64,
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 0#64 → ¬ vz.contains (0, 0)) →
      Q (rc, ()) m

/-- Generic unary complex ball-inclusion contract `∀ w ∈ z, P w → f w ∈ res`. -/
def acbUnarySpec (P : CComplex → Prop) (f : CComplex → CComplex) :
    Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, zPtr, _prec, ()) m Q _ =>
    ∃ (st : PoolState) (scrPtr : BitVec 64) (scrCap : Nat) (vz : AcbVal) (R : Mem 64 → Prop),
      st.Wf ∧ (ArbCtxAt ctxPtr st scrPtr scrCap ⋆ AcbSlot resPtr ⋆ AcbAt st zPtr vz ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ w : CComplex, vz.contains w → P w → vres.contains (f w)) →
          (ArbCtxAt ctxPtr st' scrPtr scrCap ⋆ AcbAt st' resPtr vres ⋆
            AcbAt st' zPtr vz ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxAt ctxPtr st' scrPtr scrCap ⋆ AcbSlot resPtr ⋆
            AcbAt st' zPtr vz ⋆ R) m' → Q (0#64, ()) m')

/-- Generic binary complex ball-inclusion contract `∀ u ∈ x, ∀ v ∈ y, P u v → f u v ∈ res`. -/
def acbBinarySpec (P : CComplex → CComplex → Prop) (f : CComplex → CComplex → CComplex) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, yPtr, _prec, ()) m Q _ =>
    ∃ (st : PoolState) (scrPtr : BitVec 64) (scrCap : Nat) (vx vy : AcbVal) (R : Mem 64 → Prop),
      st.Wf ∧
      (ArbCtxAt ctxPtr st scrPtr scrCap ⋆ AcbSlot resPtr ⋆
        AcbAt st xPtr vx ⋆ AcbAt st yPtr vy ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (∀ u v : CComplex, vx.contains u → vy.contains v → P u v →
            vres.contains (f u v)) →
          (ArbCtxAt ctxPtr st' scrPtr scrCap ⋆ AcbAt st' resPtr vres ⋆
            AcbAt st' xPtr vx ⋆ AcbAt st' yPtr vy ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (ArbCtxAt ctxPtr st' scrPtr scrCap ⋆ AcbSlot resPtr ⋆
            AcbAt st' xPtr vx ⋆ AcbAt st' yPtr vy ⋆ R) m' → Q (0#64, ()) m')

/-- `acb_add`: certified complex ball addition. -/
def acbAddSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  acbBinarySpec (fun _ _ => True) CComplex.cAdd

/-- `acb_sub`: certified complex ball subtraction. -/
def acbSubSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  acbBinarySpec (fun _ _ => True) CComplex.cSub

/-- `acb_mul`: certified complex ball multiplication. -/
def acbMulSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  acbBinarySpec (fun _ _ => True) CComplex.cMul

/-- `acb_div`: certified complex ball division (`v ≠ (0, 0)`). -/
def acbDivSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  acbBinarySpec (fun _ v => v ≠ (0, 0)) cComplexDiv

/-- `acb_inv`: certified complex ball reciprocal (`w ≠ (0, 0)`). -/
def acbInvSpec : Spec [i64, i64, i64, i64] [i64] :=
  acbUnarySpec (fun w => w ≠ (0, 0)) cComplexInv

/-- `acb_sqrt`: certified principal complex square root. -/
def acbSqrtSpec : Spec [i64, i64, i64, i64] [i64] :=
  acbUnarySpec (fun _ => True) cComplexSqrt

/-- `acb_exp`: certified complex exponential. -/
def acbExpSpec : Spec [i64, i64, i64, i64] [i64] :=
  acbUnarySpec (fun _ => True) cComplexExp

/-- `acb_log`: certified principal complex logarithm (`w ≠ (0, 0)`). -/
def acbLogSpec : Spec [i64, i64, i64, i64] [i64] :=
  acbUnarySpec (fun w => w ≠ (0, 0)) cComplexLog

/-- `acb_sin`: certified complex sine. -/
def acbSinSpec : Spec [i64, i64, i64, i64] [i64] :=
  acbUnarySpec (fun _ => True) cComplexSin

/-- `acb_cos`: certified complex cosine. -/
def acbCosSpec : Spec [i64, i64, i64, i64] [i64] :=
  acbUnarySpec (fun _ => True) cComplexCos

/-- `acb_atan`: certified principal complex arctangent (`w ≠ (0, 1) ∧ w ≠ (0, -1)`). -/
def acbAtanSpec : Spec [i64, i64, i64, i64] [i64] :=
  acbUnarySpec (fun w => w ≠ (0, 1) ∧ w ≠ (0, -1)) cComplexAtan

/-- `acb_atanh`: certified principal complex inverse hyperbolic tangent (`w ≠ ±1`). -/
def acbAtanhSpec : Spec [i64, i64, i64, i64] [i64] :=
  acbUnarySpec (fun w => w ≠ (1, 0) ∧ w ≠ (-1, 0)) cComplexAtanh

end

end LeanQbe.T.Examples.Flint.Spec
