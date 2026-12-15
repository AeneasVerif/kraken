/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.Rat.Basic
public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Query.Ref.ValidMap2D

/-!
# Pure Mathematical Reference for Verified 2D Algebraic CAD Certifier
  (`BRep/Query/Ref/Cad2DCert.lean`)

Zero-Mathlib, `[P-Ref]`-pure (`0` theorems, `0` tactics, `0` `partial def`, `0` C0/Spec/Proof
imports; ALL `CReal`-valued definitions marked `noncomputable def` for zero `@[csimp]` IR drift)
reference specification for the Phase 3d pure-GPR 2D Algebraic CAD & Outward-Rounded Interval
Box-Exclusion Certifier:

1. **Bounded Dyadic Arithmetic & Bounds Constants**: exact limits (`deg <= 8`, `shift <= 16`,
   `n_terms <= 64`, `|coeff| <= 2^28`, `|iv| <= 2^30`, `|acc| <= 2^61`) guaranteeing zero
   signed 64-bit overflow in the C0 implementation.
2. **Sparse Bivariate Integer Polynomials & Exact `CReal` Evaluation**:
   `Cad2DTermModel`, `Cad2DBoxModel`, `Cad2DBarrierModel`, `noncomputable def evalCad2DPolyReal`,
   and `noncomputable def cad2dDyadicReal`.
3. **Outward-Rounded Fixed-Point Dyadic Interval Mirror**:
   `cad2dDivFloor2s`, `cad2dDivCeil2s`, `cad2dPowNonnegLo`, `cad2dPowNonnegHi`, `cad2dPowLo`,
   `cad2dPowHi`, `cad2dIvMulLo`, `cad2dIvMulHi`, and `cad2dEvalBivIv` returning `+1` (`STRICT_POS`),
   `-1` (`STRICT_NEG`), or `0` (`INDET`).
4. **Pure Mathematical Certificate Validity Predicates**:
   * `Cad2DBarriersOk`: barrier-set pool slice, degree, coefficient, and sign-tag integrity.
   * `Cad2DBoxSignInvOk`: every barrier strictly sign-invariant (`±1`, respecting `reqSign`).
   * `Cad2DFiberLiftOk`: 1D vertical McCallum/Collins fiber stack with contiguous alternating
     `SECTOR` spans (all barriers strictly nonzero / sign-invariant) and odd-crossing `ROOT`
     brackets (strict opposite endpoint signs certifying `∃ r ∈ (yLo, yHi)` root existence by IVT,
     plus all other barriers nonzero; `expectedRoots` is a certified lower bound on real roots).
   * `Cad2DQuadCoverOk`: complete 2D quadtree/grid partition of `[X0, X1] × [Y0, Y1]` (boundary
     containment, pairwise interior non-overlap, exact area-sum, `VALID` leaves sign-invariant,
     `INVALID` / `ALL_INVALID` leaves with certified violating witness point).
   * `Cad2DAllOk`: composite top-level predicate combining barriers, fiber lift, and quadtree.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Query.Ref

open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Exact Overflow-Safe Bounds & ABI Constants -/

def cad2dMaxDeg      : Nat := 8
def cad2dMaxShift    : Nat := 16
def cad2dMaxTerms    : Nat := 64
def cad2dMaxBarriers : Nat := 256
def cad2dMaxPool     : Nat := 4096
def cad2dMaxSpans    : Nat := 256
def cad2dMaxLeaves   : Nat := 256

def cad2dMaxCoeff : Int := 268435456
def cad2dMaxIv    : Int := 1073741824
def cad2dMaxProd  : Int := 1152921504606846976
def cad2dMaxAcc   : Int := 2305843009213693952
def cad2dIvErr    : Int := 4611686018427387904

def cad2dSignPos   : Int := 1
def cad2dSignNeg   : Int := -1
def cad2dSignIndet : Int := 0

def cad2dSpanSector : Nat := 0
def cad2dSpanRoot   : Nat := 1

def cad2dLeafInvalid    : Nat := 0
def cad2dLeafValid      : Nat := 1
def cad2dLeafAllInvalid : Nat := 2

def cad2dModeFiber    : Nat := 1
def cad2dModeQuadtree : Nat := 2
def cad2dModeAll      : Nat := 3

/-! ## 2. Logical Certificate Struct Models (64-Bit LP64 Mirror) -/

/-- One sparse bivariate polynomial term `coeff * x^ex * y^ey` (`32 B` LP64 record). -/
structure Cad2DTermModel where
  coeff : Int
  ex    : Nat
  ey    : Nat
  pad   : Nat := 0
  deriving DecidableEq, Repr

/-- Axis-aligned 2D dyadic box `[xLo/2^s, xHi/2^s] × [yLo/2^s, yHi/2^s]` (`32 B` LP64 record). -/
structure Cad2DBoxModel where
  xLo : Int
  xHi : Int
  yLo : Int
  yHi : Int
  deriving DecidableEq, Repr

/-- Barrier polynomial descriptor slicing `termPool[termOff .. termOff + termLen)` (`32 B`). -/
structure Cad2DBarrierModel where
  termOff : Nat
  termLen : Nat
  reqSign : Int
  flags   : Nat := 0
  deriving DecidableEq, Repr

/-- Vertical fiber-lift header at `x = xSample/2^scaleShift` over `[yDomLo, yDomHi]` (`64 B`). -/
structure Cad2DFiberHdrModel where
  xSample       : Int
  yDomLo        : Int
  yDomHi        : Int
  scaleShift    : Nat
  nSpans        : Nat
  expectedRoots : Nat
  pad0          : Nat := 0
  pad1          : Nat := 0
  deriving DecidableEq, Repr

/-- Single contiguous vertical fiber span (`SECTOR = 0` or `ROOT = 1`, `64 B`). -/
structure Cad2DFiberSpanModel where
  yLo        : Int
  yHi        : Int
  kind       : Nat
  barrierIdx : Nat
  loSign     : Int
  hiSign     : Int
  pad0       : Nat := 0
  pad1       : Nat := 0
  deriving DecidableEq, Repr

/-- 2D quadtree/grid cover header (`target = [X0, X1] × [Y0, Y1]`, `64 B`). -/
structure Cad2DQuadHdrModel where
  target     : Cad2DBoxModel
  scaleShift : Nat
  nLeaves    : Nat
  pad0       : Nat := 0
  pad1       : Nat := 0
  deriving DecidableEq, Repr

/-- 2D quadtree/grid leaf cell with status & witness point (`64 B`). -/
structure Cad2DQuadLeafModel where
  box        : Cad2DBoxModel
  witX       : Int
  witY       : Int
  status     : Nat
  witBarrier : Nat
  deriving DecidableEq, Repr

/-- Top-level 2D CAD certificate header (`160 B`). -/
structure Cad2DCertHdrModel where
  nPoolTerms : Nat
  nBarriers  : Nat
  scaleShift : Nat
  modeFlags  : Nat
  fiberHdr   : Cad2DFiberHdrModel
  quadHdr    : Cad2DQuadHdrModel
  deriving DecidableEq, Repr

/-! ## 3. Exact `CReal` Semantics (ALL `CReal` Value Defs Marked `noncomputable def`) -/

/-- Exact real value of a scaled dyadic integer `v / 2^shift` over `CReal`. -/
noncomputable def cad2dDyadicReal (v : Int) (shift : Nat) : CReal :=
  CReal.ofRat ((v : Rat) / ((2 ^ shift : Nat) : Rat))

/-- Exact `CReal` integer power `x ^ k`. -/
noncomputable def cad2dCRealPow (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | k + 1 => cad2dCRealPow x k * x

/-- Exact `CReal` evaluation of one sparse bivariate monomial term `c * x^ex * y^ey`. -/
noncomputable def evalCad2DTermReal (t : Cad2DTermModel) (x y : CReal) : CReal :=
  CReal.ofRat (t.coeff : Rat) * (cad2dCRealPow x t.ex * cad2dCRealPow y t.ey)

/-- Exact `CReal` evaluation of a sparse bivariate polynomial `∑_k c_k x^{ex_k} y^{ey_k}`. -/
noncomputable def evalCad2DPolyReal : List Cad2DTermModel → CReal → CReal → CReal
  | [], _, _ => (0 : CReal)
  | t :: ts, x, y => evalCad2DTermReal t x y + evalCad2DPolyReal ts x y

/-- Extract the term slice `pool[off .. off + len)` for a barrier descriptor. -/
def cad2dSliceTerms (pool : List Cad2DTermModel) (off len : Nat) : List Cad2DTermModel :=
  (pool.drop off).take len

/-- Membership of a continuous real point `(x, y) ∈ ℝ²` in a closed dyadic box. -/
def Cad2DBoxModel.ContainsReal (b : Cad2DBoxModel) (shift : Nat) (x y : CReal) : Prop :=
  cad2dDyadicReal b.xLo shift ≤ x ∧ x ≤ cad2dDyadicReal b.xHi shift ∧
  cad2dDyadicReal b.yLo shift ≤ y ∧ y ≤ cad2dDyadicReal b.yHi shift

/-! ## 4. Exact Outward-Rounded Pure-Integer Dyadic Interval Mirror -/

/-- Check that `v ∈ [-cad2dMaxIv, cad2dMaxIv]`. -/
def cad2dInIvRange (v : Int) : Bool :=
  decide (-cad2dMaxIv ≤ v ∧ v ≤ cad2dMaxIv)

/-- Exact floor division `⌊p / 2^shift⌋` on `|p| ≤ 2^60`, `shift ≤ 16`. -/
def cad2dDivFloor2s (p : Int) (shift : Nat) : Int :=
  if shift > cad2dMaxShift || p < -cad2dMaxProd || p > cad2dMaxProd then cad2dIvErr
  else if shift == 0 then p
  else
    let d : Nat := 2 ^ shift
    if 0 ≤ p then ((p.toNat / d : Nat) : Int)
    else -(((((-p).toNat + (d - 1)) / d : Nat) : Int))

/-- Exact ceil division `⌈p / 2^shift⌉` on `|p| ≤ 2^60`, `shift ≤ 16`. -/
def cad2dDivCeil2s (p : Int) (shift : Nat) : Int :=
  if shift > cad2dMaxShift || p < -cad2dMaxProd || p > cad2dMaxProd then cad2dIvErr
  else if shift == 0 then p
  else
    let d : Nat := 2 ^ shift
    if 0 ≤ p then ((((p.toNat + (d - 1)) / d : Nat) : Int))
    else -((((-p).toNat / d : Nat) : Int))

/-- Iterative outward lower bound of `(a / 2^shift)^k` at scale `2^shift` for `0 ≤ a ≤ 2^30`. -/
def cad2dPowNonnegLoLoop (a : Int) (shift : Nat) : Nat → Int → Int
  | 0, acc => acc
  | k + 1, acc =>
    let next := cad2dDivFloor2s (acc * a) shift
    if next < 0 || next > cad2dMaxIv then cad2dIvErr
    else cad2dPowNonnegLoLoop a shift k next

/-- Outward lower bound of `(a / 2^shift)^exp` for `0 ≤ a ≤ 2^30`. -/
def cad2dPowNonnegLo (a : Int) (exp shift : Nat) : Int :=
  if a < 0 || a > cad2dMaxIv || exp > cad2dMaxDeg || shift > cad2dMaxShift then cad2dIvErr
  else cad2dPowNonnegLoLoop a shift exp ((2 ^ shift : Nat) : Int)

/-- Iterative outward upper bound of `(a / 2^shift)^k` at scale `2^shift` for `0 ≤ a ≤ 2^30`. -/
def cad2dPowNonnegHiLoop (a : Int) (shift : Nat) : Nat → Int → Int
  | 0, acc => acc
  | k + 1, acc =>
    let next := cad2dDivCeil2s (acc * a) shift
    if next < 0 || next > cad2dMaxIv then cad2dIvErr
    else cad2dPowNonnegHiLoop a shift k next

/-- Outward upper bound of `(a / 2^shift)^exp` for `0 ≤ a ≤ 2^30`. -/
def cad2dPowNonnegHi (a : Int) (exp shift : Nat) : Int :=
  if a < 0 || a > cad2dMaxIv || exp > cad2dMaxDeg || shift > cad2dMaxShift then cad2dIvErr
  else cad2dPowNonnegHiLoop a shift exp ((2 ^ shift : Nat) : Int)

/-- Tight outward lower bound of `x^exp` over `[lo/2^shift, hi/2^shift]`. -/
def cad2dPowLo (lo hi : Int) (exp shift : Nat) : Int :=
  if lo > hi || lo < -cad2dMaxIv || hi > cad2dMaxIv ||
      exp > cad2dMaxDeg || shift > cad2dMaxShift then cad2dIvErr
  else if exp == 0 then ((2 ^ shift : Nat) : Int)
  else if exp % 2 == 0 then
    if 0 ≤ lo then cad2dPowNonnegLo lo exp shift
    else if hi ≤ 0 then cad2dPowNonnegLo (-hi) exp shift
    else 0
  else
    if 0 ≤ lo then cad2dPowNonnegLo lo exp shift
    else
      let hiMag := cad2dPowNonnegHi (-lo) exp shift
      if hiMag < 0 || hiMag > cad2dMaxIv then cad2dIvErr
      else -hiMag

/-- Tight outward upper bound of `x^exp` over `[lo/2^shift, hi/2^shift]`. -/
def cad2dPowHi (lo hi : Int) (exp shift : Nat) : Int :=
  if lo > hi || lo < -cad2dMaxIv || hi > cad2dMaxIv ||
      exp > cad2dMaxDeg || shift > cad2dMaxShift then cad2dIvErr
  else if exp == 0 then ((2 ^ shift : Nat) : Int)
  else if exp % 2 == 0 then
    if 0 ≤ lo then cad2dPowNonnegHi hi exp shift
    else if hi ≤ 0 then cad2dPowNonnegHi (-lo) exp shift
    else
      let mag := if hi > -lo then hi else -lo
      cad2dPowNonnegHi mag exp shift
  else
    if 0 ≤ hi then cad2dPowNonnegHi hi exp shift
    else
      let loMag := cad2dPowNonnegLo (-hi) exp shift
      if loMag < 0 || loMag > cad2dMaxIv then cad2dIvErr
      else -loMag

/-- Outward lower bound of `[alo/2^s, ahi/2^s] * [blo/2^s, bhi/2^s]` at scale `2^s`. -/
def cad2dIvMulLo (alo ahi blo bhi : Int) (shift : Nat) : Int :=
  if alo > ahi || blo > bhi || shift > cad2dMaxShift ||
      alo < -cad2dMaxIv || ahi > cad2dMaxIv ||
      blo < -cad2dMaxIv || bhi > cad2dMaxIv then cad2dIvErr
  else
    let p0 := alo * blo
    let p1 := alo * bhi
    let p2 := ahi * blo
    let p3 := ahi * bhi
    let mn1 := if p1 < p0 then p1 else p0
    let mn2 := if p2 < mn1 then p2 else mn1
    let mn3 := if p3 < mn2 then p3 else mn2
    let r := cad2dDivFloor2s mn3 shift
    if r < -cad2dMaxIv || r > cad2dMaxIv then cad2dIvErr else r

/-- Outward upper bound of `[alo/2^s, ahi/2^s] * [blo/2^s, bhi/2^s]` at scale `2^s`. -/
def cad2dIvMulHi (alo ahi blo bhi : Int) (shift : Nat) : Int :=
  if alo > ahi || blo > bhi || shift > cad2dMaxShift ||
      alo < -cad2dMaxIv || ahi > cad2dMaxIv ||
      blo < -cad2dMaxIv || bhi > cad2dMaxIv then cad2dIvErr
  else
    let p0 := alo * blo
    let p1 := alo * bhi
    let p2 := ahi * blo
    let p3 := ahi * bhi
    let mx1 := if p1 > p0 then p1 else p0
    let mx2 := if p2 > mx1 then p2 else mx1
    let mx3 := if p3 > mx2 then p3 else mx2
    let r := cad2dDivCeil2s mx3 shift
    if r < -cad2dMaxIv || r > cad2dMaxIv then cad2dIvErr else r

/-- Step accumulator for outward-rounded bivariate polynomial interval evaluation. -/
def cad2dEvalTermStep (xLo xHi yLo yHi : Int) (shift : Nat)
    (t : Cad2DTermModel) (accLo accHi : Int) : Option (Int × Int) :=
  if t.ex + t.ey > cad2dMaxDeg || t.coeff < -cad2dMaxCoeff || t.coeff > cad2dMaxCoeff then none
  else
    let xlp := cad2dPowLo xLo xHi t.ex shift
    let xhp := cad2dPowHi xLo xHi t.ex shift
    if !cad2dInIvRange xlp || !cad2dInIvRange xhp then none
    else
      let ylp := cad2dPowLo yLo yHi t.ey shift
      let yhp := cad2dPowHi yLo yHi t.ey shift
      if !cad2dInIvRange ylp || !cad2dInIvRange yhp then none
      else
        let mlo := cad2dIvMulLo xlp xhp ylp yhp shift
        let mhi := cad2dIvMulHi xlp xhp ylp yhp shift
        if !cad2dInIvRange mlo || !cad2dInIvRange mhi then none
        else
          let tlo := if 0 ≤ t.coeff then t.coeff * mlo else t.coeff * mhi
          let thi := if 0 ≤ t.coeff then t.coeff * mhi else t.coeff * mlo
          let nlo := accLo + tlo
          let nhi := accHi + thi
          if nlo < -cad2dMaxAcc || nlo > cad2dMaxAcc ||
              nhi < -cad2dMaxAcc || nhi > cad2dMaxAcc then none
          else some (nlo, nhi)

/-- Fold over all polynomial terms accumulating outward-rounded bounds `[accLo, accHi]`. -/
def cad2dEvalTermsAcc (xLo xHi yLo yHi : Int) (shift : Nat) :
    List Cad2DTermModel → Int → Int → Option (Int × Int)
  | [], accLo, accHi => some (accLo, accHi)
  | t :: ts, accLo, accHi =>
    match cad2dEvalTermStep xLo xHi yLo yHi shift t accLo accHi with
    | none => none
    | some (nlo, nhi) => cad2dEvalTermsAcc xLo xHi yLo yHi shift ts nlo nhi

/-- Certified outward-rounded bivariate interval evaluator returning `+1`, `-1`, or `0`. -/
def cad2dEvalBivIvRaw (terms : List Cad2DTermModel) (shift : Nat)
    (xLo xHi yLo yHi : Int) : Int :=
  if terms.length == 0 || terms.length > cad2dMaxTerms || shift > cad2dMaxShift ||
      xLo > xHi || yLo > yHi ||
      xLo < -cad2dMaxIv || xHi > cad2dMaxIv ||
      yLo < -cad2dMaxIv || yHi > cad2dMaxIv then
    cad2dSignIndet
  else
    match cad2dEvalTermsAcc xLo xHi yLo yHi shift terms 0 0 with
    | none => cad2dSignIndet
    | some (accLo, accHi) =>
      if 0 < accLo then cad2dSignPos
      else if accHi < 0 then cad2dSignNeg
      else cad2dSignIndet

/-- Box-wrapper form of `cad2dEvalBivIvRaw`. -/
def cad2dEvalBivIv (terms : List Cad2DTermModel) (box : Cad2DBoxModel) (shift : Nat) : Int :=
  cad2dEvalBivIvRaw terms shift box.xLo box.xHi box.yLo box.yHi

/-! ## 5. Pure Mathematical Certificate Validity Predicates -/

/-- Valid term bounds (`ex + ey <= 8`, `|coeff| <= 2^28`). -/
def Cad2DTermOk (t : Cad2DTermModel) : Prop :=
  t.ex + t.ey ≤ cad2dMaxDeg ∧ -cad2dMaxCoeff ≤ t.coeff ∧ t.coeff ≤ cad2dMaxCoeff

/-- Valid single barrier descriptor against `pool`. -/
def Cad2DBarrierOk (pool : List Cad2DTermModel) (b : Cad2DBarrierModel) : Prop :=
  1 ≤ b.termLen ∧ b.termLen ≤ cad2dMaxTerms ∧
  b.termOff ≤ pool.length ∧ b.termLen ≤ pool.length - b.termOff ∧
  (b.reqSign = -1 ∨ b.reqSign = 0 ∨ b.reqSign = 1) ∧
  ∀ (k : Nat) (_hk : k < b.termLen) (hpk : b.termOff + k < pool.length),
    Cad2DTermOk (pool[b.termOff + k]'hpk)

/-- Valid barrier-set pool integrity predicate (`bq_cad2d_check_barriers`). -/
def Cad2DBarriersOk (pool : List Cad2DTermModel) (barriers : List Cad2DBarrierModel) : Prop :=
  1 ≤ pool.length ∧ pool.length ≤ cad2dMaxPool ∧
  1 ≤ barriers.length ∧ barriers.length ≤ cad2dMaxBarriers ∧
  ∀ (k : Nat) (hk : k < barriers.length), Cad2DBarrierOk pool (barriers[k]'hk)

/-- Sign-match rule between evaluator result `sgn` and `reqSign`. -/
def Cad2DSignMatches (sgn reqSign : Int) : Prop :=
  (sgn = 1 ∨ sgn = -1) ∧
  ((reqSign = 1 ∧ sgn = 1) ∨ (reqSign = -1 ∧ sgn = -1) ∨ reqSign = 0)

/-- Full 2D box sign-invariance predicate (`bq_cad2d_check_box_sign_inv`). -/
def Cad2DBoxSignInvOk (pool : List Cad2DTermModel) (barriers : List Cad2DBarrierModel)
    (box : Cad2DBoxModel) (shift : Nat) : Prop :=
  1 ≤ pool.length ∧ pool.length ≤ cad2dMaxPool ∧
  1 ≤ barriers.length ∧ barriers.length ≤ cad2dMaxBarriers ∧
  shift ≤ cad2dMaxShift ∧
  box.xLo ≤ box.xHi ∧ box.yLo ≤ box.yHi ∧
  -cad2dMaxIv ≤ box.xLo ∧ box.xHi ≤ cad2dMaxIv ∧
  -cad2dMaxIv ≤ box.yLo ∧ box.yHi ≤ cad2dMaxIv ∧
  ∀ (k : Nat) (hk : k < barriers.length),
    let b := barriers[k]'hk
    1 ≤ b.termLen ∧ b.termLen ≤ cad2dMaxTerms ∧
    b.termOff ≤ pool.length ∧ b.termLen ≤ pool.length - b.termOff ∧
    Cad2DSignMatches (cad2dEvalBivIv (cad2dSliceTerms pool b.termOff b.termLen) box shift)
      b.reqSign

/-- Single vertical fiber span check (`bq_cad2d_check_one_fiber_span`). -/
def Cad2DOneFiberSpanOk (pool : List Cad2DTermModel) (barriers : List Cad2DBarrierModel)
    (hdr : Cad2DFiberHdrModel) (sp : Cad2DFiberSpanModel) : Prop :=
  1 ≤ pool.length ∧ pool.length ≤ cad2dMaxPool ∧
  1 ≤ barriers.length ∧ barriers.length ≤ cad2dMaxBarriers ∧
  hdr.scaleShift ≤ cad2dMaxShift ∧
  -cad2dMaxIv ≤ hdr.xSample ∧ hdr.xSample ≤ cad2dMaxIv ∧
  -cad2dMaxIv ≤ hdr.yDomLo ∧ hdr.yDomLo < hdr.yDomHi ∧ hdr.yDomHi ≤ cad2dMaxIv ∧
  hdr.yDomLo ≤ sp.yLo ∧ sp.yLo < sp.yHi ∧ sp.yHi ≤ hdr.yDomHi ∧
  ((sp.kind = cad2dSpanSector ∧
    ∀ (j : Nat) (hj : j < barriers.length),
      let b := barriers[j]'hj
      1 ≤ b.termLen ∧ b.termLen ≤ cad2dMaxTerms ∧
      b.termOff ≤ pool.length ∧ b.termLen ≤ pool.length - b.termOff ∧
      cad2dEvalBivIvRaw (cad2dSliceTerms pool b.termOff b.termLen) hdr.scaleShift
        hdr.xSample hdr.xSample sp.yLo sp.yHi ≠ 0) ∨
   (sp.kind = cad2dSpanRoot ∧
    ∃ (hb : sp.barrierIdx < barriers.length),
      let rb := barriers[sp.barrierIdx]'hb
      1 ≤ rb.termLen ∧ rb.termLen ≤ cad2dMaxTerms ∧
      rb.termOff ≤ pool.length ∧ rb.termLen ≤ pool.length - rb.termOff ∧
      (sp.loSign = 1 ∨ sp.loSign = -1) ∧ sp.hiSign = -sp.loSign ∧
      cad2dEvalBivIvRaw (cad2dSliceTerms pool rb.termOff rb.termLen) hdr.scaleShift
        hdr.xSample hdr.xSample sp.yLo sp.yLo = sp.loSign ∧
      cad2dEvalBivIvRaw (cad2dSliceTerms pool rb.termOff rb.termLen) hdr.scaleShift
        hdr.xSample hdr.xSample sp.yHi sp.yHi = sp.hiSign ∧
      ∀ (j : Nat) (hj : j < barriers.length), j ≠ sp.barrierIdx →
        let b := barriers[j]'hj
        1 ≤ b.termLen ∧ b.termLen ≤ cad2dMaxTerms ∧
        b.termOff ≤ pool.length ∧ b.termLen ≤ pool.length - b.termOff ∧
        cad2dEvalBivIvRaw (cad2dSliceTerms pool b.termOff b.termLen) hdr.scaleShift
          hdr.xSample hdr.xSample sp.yLo sp.yHi ≠ 0))

/-- Count `ROOT` spans in a fiber span list. -/
def cad2dCountFiberRoots (spans : List Cad2DFiberSpanModel) : Nat :=
  (spans.filter fun s => s.kind == cad2dSpanRoot).length

/-- Full 1D vertical McCallum/Collins fiber-lift predicate (`bq_cad2d_check_fiber_lift`). -/
def Cad2DFiberLiftOk (pool : List Cad2DTermModel) (barriers : List Cad2DBarrierModel)
    (hdr : Cad2DFiberHdrModel) (spans : List Cad2DFiberSpanModel) : Prop :=
  1 ≤ pool.length ∧ pool.length ≤ cad2dMaxPool ∧
  1 ≤ barriers.length ∧ barriers.length ≤ cad2dMaxBarriers ∧
  hdr.scaleShift ≤ cad2dMaxShift ∧
  1 ≤ spans.length ∧ spans.length ≤ cad2dMaxSpans ∧ hdr.nSpans = spans.length ∧
  -cad2dMaxIv ≤ hdr.xSample ∧ hdr.xSample ≤ cad2dMaxIv ∧
  -cad2dMaxIv ≤ hdr.yDomLo ∧ hdr.yDomLo < hdr.yDomHi ∧ hdr.yDomHi ≤ cad2dMaxIv ∧
  (∀ (h0 : 0 < spans.length),
    (spans[0]'h0).yLo = hdr.yDomLo ∧ (spans[0]'h0).kind = cad2dSpanSector) ∧
  (∀ (h0 : 0 < spans.length),
    let last := spans[spans.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one)
    last.yHi = hdr.yDomHi ∧ last.kind = cad2dSpanSector) ∧
  (∀ (i : Nat) (hi : i < spans.length), Cad2DOneFiberSpanOk pool barriers hdr (spans[i]'hi)) ∧
  (∀ (i : Nat) (hi0 : i < spans.length) (hi1 : i + 1 < spans.length),
    (spans[i]'hi0).yHi = (spans[i + 1]'hi1).yLo ∧
    ¬ ((spans[i]'hi0).kind = cad2dSpanRoot ∧ (spans[i + 1]'hi1).kind = cad2dSpanRoot)) ∧
  cad2dCountFiberRoots spans = hdr.expectedRoots

/-- Two boxes have disjoint open interiors. -/
def Cad2DBoxDisjoint (a b : Cad2DBoxModel) : Prop :=
  a.xHi ≤ b.xLo ∨ b.xHi ≤ a.xLo ∨ a.yHi ≤ b.yLo ∨ b.yHi ≤ a.yLo

/-- Pairwise interior non-overlap across all leaves (`bq_cad2d_check_leaves_disjoint`). -/
def Cad2DLeavesDisjointOk (leaves : List Cad2DQuadLeafModel) : Prop :=
  1 ≤ leaves.length ∧ leaves.length ≤ cad2dMaxLeaves ∧
  ∀ (i j : Nat) (hi : i < leaves.length) (hj : j < leaves.length), i < j →
    Cad2DBoxDisjoint (leaves[i]'hi).box (leaves[j]'hj).box

/-- Exact natural-number integer area `(xHi - xLo) * (yHi - yLo)` of a box. -/
def cad2dBoxAreaNat (b : Cad2DBoxModel) : Nat :=
  (b.xHi - b.xLo).toNat * (b.yHi - b.yLo).toNat

/-- Sum of leaf areas across a list of leaves. -/
def cad2dLeavesAreaSum (leaves : List Cad2DQuadLeafModel) : Nat :=
  leaves.foldl (fun acc l => acc + cad2dBoxAreaNat l.box) 0

/-- Single quadtree leaf semantic check (VALID sign-inv or INVALID / ALL_INVALID witness). -/
def Cad2DQuadLeafOk (pool : List Cad2DTermModel) (barriers : List Cad2DBarrierModel)
    (target : Cad2DBoxModel) (shift : Nat) (lf : Cad2DQuadLeafModel) : Prop :=
  target.xLo ≤ lf.box.xLo ∧ lf.box.xLo < lf.box.xHi ∧ lf.box.xHi ≤ target.xHi ∧
  target.yLo ≤ lf.box.yLo ∧ lf.box.yLo < lf.box.yHi ∧ lf.box.yHi ≤ target.yHi ∧
  ((lf.status = cad2dLeafValid ∧ Cad2DBoxSignInvOk pool barriers lf.box shift) ∨
   ((lf.status = cad2dLeafInvalid ∨ lf.status = cad2dLeafAllInvalid) ∧
    lf.box.xLo ≤ lf.witX ∧ lf.witX ≤ lf.box.xHi ∧
    lf.box.yLo ≤ lf.witY ∧ lf.witY ≤ lf.box.yHi ∧
    ∃ (hb : lf.witBarrier < barriers.length),
      let b := barriers[lf.witBarrier]'hb
      1 ≤ b.termLen ∧ b.termLen ≤ cad2dMaxTerms ∧
      b.termOff ≤ pool.length ∧ b.termLen ≤ pool.length - b.termOff ∧
      (b.reqSign = 1 ∨ b.reqSign = -1) ∧
      cad2dEvalBivIvRaw (cad2dSliceTerms pool b.termOff b.termLen) shift
        lf.witX lf.witX lf.witY lf.witY = -b.reqSign ∧
      (lf.status = cad2dLeafAllInvalid →
        cad2dEvalBivIv (cad2dSliceTerms pool b.termOff b.termLen) lf.box shift = -b.reqSign)))

/-- Full 2D quadtree/grid cover predicate (`bq_cad2d_check_quadtree_cover`). -/
def Cad2DQuadCoverOk (pool : List Cad2DTermModel) (barriers : List Cad2DBarrierModel)
    (hdr : Cad2DQuadHdrModel) (leaves : List Cad2DQuadLeafModel) : Prop :=
  1 ≤ pool.length ∧ pool.length ≤ cad2dMaxPool ∧
  1 ≤ barriers.length ∧ barriers.length ≤ cad2dMaxBarriers ∧
  hdr.scaleShift ≤ cad2dMaxShift ∧
  1 ≤ leaves.length ∧ leaves.length ≤ cad2dMaxLeaves ∧ hdr.nLeaves = leaves.length ∧
  -cad2dMaxIv ≤ hdr.target.xLo ∧ hdr.target.xLo < hdr.target.xHi ∧ hdr.target.xHi ≤ cad2dMaxIv ∧
  -cad2dMaxIv ≤ hdr.target.yLo ∧ hdr.target.yLo < hdr.target.yHi ∧ hdr.target.yHi ≤ cad2dMaxIv ∧
  Cad2DLeavesDisjointOk leaves ∧
  cad2dLeavesAreaSum leaves = cad2dBoxAreaNat hdr.target ∧
  ∀ (i : Nat) (hi : i < leaves.length),
    Cad2DQuadLeafOk pool barriers hdr.target hdr.scaleShift (leaves[i]'hi)

/-- Top-level composite 2D CAD certificate predicate (`bq_cad2d_check_all`).
When `modeFlags = cad2dModeAll (3)`, cross-links the vertical fiber domain directly to
`quadHdr.target`: `target.xLo ≤ fiberHdr.xSample ≤ target.xHi`, `fiberHdr.yDomLo = target.yLo`,
and `fiberHdr.yDomHi = target.yHi`. -/
def Cad2DAllOk (cert : Cad2DCertHdrModel) (pool : List Cad2DTermModel)
    (barriers : List Cad2DBarrierModel)
    (spans : List Cad2DFiberSpanModel) (leaves : List Cad2DQuadLeafModel) : Prop :=
  cert.nPoolTerms = pool.length ∧ cert.nBarriers = barriers.length ∧
  cert.scaleShift ≤ cad2dMaxShift ∧
  1 ≤ cert.modeFlags ∧ cert.modeFlags ≤ cad2dModeAll ∧
  Cad2DBarriersOk pool barriers ∧
  (cert.modeFlags % 2 = 1 →
    cert.fiberHdr.scaleShift = cert.scaleShift ∧
    Cad2DFiberLiftOk pool barriers cert.fiberHdr spans) ∧
  (cert.modeFlags / 2 = 1 →
    cert.quadHdr.scaleShift = cert.scaleShift ∧
    Cad2DQuadCoverOk pool barriers cert.quadHdr leaves) ∧
  (cert.modeFlags = cad2dModeAll →
    cert.quadHdr.target.xLo ≤ cert.fiberHdr.xSample ∧
    cert.fiberHdr.xSample ≤ cert.quadHdr.target.xHi ∧
    cert.fiberHdr.yDomLo = cert.quadHdr.target.yLo ∧
    cert.fiberHdr.yDomHi = cert.quadHdr.target.yHi)

end

end LeanQbe.T.Examples.BRep.Query.Ref
