/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real

/-!
# Pure Mathematical Reference Model for Unified Exact Algebraic Kernel
  (`BRep/Ref/VKernelAlg.lean`)

Zero-Mathlib, `[P-Ref]`-pure mathematical definitions (`0` theorems/lemmas, `0` C0/Spec/Proof/ISA
imports, `100%` `@[expose]`, all `CReal`/`Rat` value definitions marked `noncomputable def`,
`vkAlg*`/`VkAlg*`-prefixed for `[M7]` FQN uniqueness) for Stage V2 (`NativeBRepVKernelAlg`):
1. Arbitrary-precision base-`2^32` signed integer arena (`VkAlgNumModel`, `VkAlgArenaState`,
   `vkAlgNumVal`) and exact rationals (`VkAlgRatModel`, `vkAlgRatVal`).
2. Pure-GPR certified dyadic intervals (`VkAlgBallModel`, `vkAlgBallContains`, outward-rounded
   Horner evaluator `vkAlgBallEvalPoly1`).
3. Dense univariate integer polynomials (`VkAlgPoly1Model`, `vkAlgEvalPoly1Int`,
   `vkAlgEvalPoly1Real`, `vkAlgPoly1Deriv`, `vkAlgPoly1PseudoRemStep`, `vkAlgSturmVar`,
   `VkAlgRealModel`, isolating brackets & exact comparison).
4. Dense bivariate integer polynomials (`VkAlgPoly2Model`, `vkAlgEvalPoly2Real`,
   `vkAlgPoly2LcV`, `vkAlgPoly2DerivU`, `vkAlgPoly2DerivV`, `vkAlgSylvesterMat`,
   `vkAlgDetReal`, exact curve-in-halfspace & curve-disjointness semantics).
5. Exact cyclotomic Chebyshev recurrence `S_k(2 cos θ)` / `T_k(cos θ)` (`vkAlgChebT`,
   `vkAlgChebS`, `vkAlgCycloMinPoly`) and `SO(2)` polar rotation matrix (`vkAlgRot2Mat`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Base-`2^32` Multi-Limb Integer Arena & Exact Rationals -/

/-- Maximum flat limb/array count (`< 2^28`). -/
def vkAlgMaxCount : Nat := 0x0FFFFFFF

/-- Limb radix `B = 2^32 = 4,294,967,296`. -/
def vkAlgLimbBase : Nat := 4294967296

/-- Maximum univariate polynomial degree (`<= 32`, length `<= 33`). -/
def vkAlgMaxDeg : Nat := 32

/-- Maximum univariate polynomial coefficient array length (`33`). -/
def vkAlgMaxPoly1Len : Nat := 33

/-- Maximum bivariate polynomial degree per axis (`<= 12`, length `<= 13`). -/
def vkAlgMaxBivDeg : Nat := 12

/-- Maximum bivariate polynomial axis length (`13`). -/
def vkAlgMaxBivLen : Nat := 13

/-- Maximum cyclotomic order `n` (`3 <= n <= 32`). -/
def vkAlgMaxCycN : Nat := 32

/-- Certified dyadic ball mantissa/radius normalization cap `2^29 = 536,870,912`. -/
def vkAlgBallMantMax : Nat := 536870912

/-- Certified dyadic ball exponent magnitude cap `1,000,000`. -/
def vkAlgBallExpMax : Int := 1000000

/-- Exact unsigned value of a little-endian base-`2^32` limb list. -/
def vkAlgLimbsVal : List Nat → Nat
  | [] => 0
  | w :: ws => w + vkAlgLimbBase * vkAlgLimbsVal ws

/-- LP64 model of 32-byte `BrepVkAlgNum`. -/
structure VkAlgNumModel where
  off : Nat
  len : Nat
  neg : Nat
  pad : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Canonical validity of a `VkAlgNumModel` inside committed limb table `limbs`. -/
def VkAlgNumWf (limbs : List Nat) (n : VkAlgNumModel) : Prop :=
  n.off ≤ limbs.length ∧
  n.len ≤ limbs.length - n.off ∧
  n.neg ≤ 1 ∧
  (n.len = 0 → n.neg = 0) ∧
  (∀ k, k < n.len → limbs.getD (n.off + k) 0 < vkAlgLimbBase) ∧
  (0 < n.len → 0 < limbs.getD (n.off + n.len - 1) 0)

/-- Extract the active limb slice of `n` from `limbs`. -/
def vkAlgNumSlice (limbs : List Nat) (n : VkAlgNumModel) : List Nat :=
  (limbs.drop n.off).take n.len

/-- Exact signed `Int` denoted by `n` inside `limbs`. -/
def vkAlgNumVal (limbs : List Nat) (n : VkAlgNumModel) : Int :=
  let mag : Int := (vkAlgLimbsVal (vkAlgNumSlice limbs n) : Int)
  if n.neg = 1 then -mag else mag

/-- Monotonic limb-arena state (`limbs.length = cap`, prefix `0..len-1` committed). -/
structure VkAlgArenaState where
  limbs : List Nat
  len   : Nat
  cap   : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Well-formedness of a `VkAlgArenaState`. -/
def VkAlgArenaState.Wf (st : VkAlgArenaState) : Prop :=
  st.len ≤ st.cap ∧ st.cap ≤ vkAlgMaxCount ∧ st.limbs.length = st.cap ∧
  ∀ i, i < st.len → st.limbs.getD i 0 < vkAlgLimbBase

/-- Monotonic arena extension: committed prefix `0..s1.len-1` is preserved verbatim. -/
def VkAlgArenaState.Extends (s1 s2 : VkAlgArenaState) : Prop :=
  s1.cap = s2.cap ∧ s1.len ≤ s2.len ∧
  ∀ i, i < s1.len → s2.limbs.getD i 0 = s1.limbs.getD i 0

/-- Exact `Int` sign function returning `-1`, `0`, or `+1`. -/
def vkAlgIntSign (z : Int) : Int :=
  if z < 0 then -1 else if 0 < z then 1 else 0

/-- Pure `CReal` sign predicate: `s = 1 → 0 < x`, `s = -1 → x < 0`, `s = 0 → x = 0`. -/
def vkAlgRealHasSign (x : CReal) (s : Int) : Prop :=
  (s = 1 ∧ (0 : CReal) < x) ∨ (s = -1 ∧ x < (0 : CReal)) ∨ (s = 0 ∧ x = (0 : CReal))

/-- Exact mathematical rational `(num, den)` with `den > 0`. -/
structure VkAlgRat where
  num : Int
  den : Int
  deriving DecidableEq, Repr, Inhabited

/-- Valid exact rational: strictly positive denominator `den > 0`. -/
def VkAlgRat.Valid (q : VkAlgRat) : Prop := 0 < q.den

/-- Embed a `VkAlgRat` into `CReal`. -/
noncomputable def vkAlgRatToReal (q : VkAlgRat) : CReal :=
  CReal.ofRat (q.num : Rat) / CReal.ofRat (q.den : Rat)

/-- LP64 model of 64-byte `BrepVkAlgRat`. -/
structure VkAlgRatModel where
  num : VkAlgNumModel
  den : VkAlgNumModel
  deriving DecidableEq, Repr, Inhabited

/-- Decode a `VkAlgRatModel` in `limbs` to `VkAlgRat`. -/
def VkAlgRatModel.toRat (limbs : List Nat) (q : VkAlgRatModel) : VkAlgRat :=
  ⟨vkAlgNumVal limbs q.num, vkAlgNumVal limbs q.den⟩

/-- Exact rational midpoint `(a + b) / 2` in unreduced positive-denominator form. -/
def vkAlgRatMid (a b : VkAlgRat) : VkAlgRat :=
  if a.den = b.den then ⟨a.num + b.num, 2 * a.den⟩
  else ⟨a.num * b.den + b.num * a.den, 2 * a.den * b.den⟩

/-- Exact rational comparison sign (`-1 / 0 / +1`) for `a.den > 0, b.den > 0`. -/
def vkAlgRatCmp (a b : VkAlgRat) : Int :=
  vkAlgIntSign (a.num * b.den - b.num * a.den)

/-! ## 2. Certified Dyadic Ball (`VkDyadicBall`) -/

/-- Exact dyadic ball `[mid - rad, mid + rad] * 2^exp ⊂ ℝ` (mirrors 32-byte `BrepVkAlgBall`). -/
structure VkAlgBall where
  mid : Int
  rad : Nat
  exp : Int
  deriving DecidableEq, Repr, Inhabited

/-- Exact `CReal` value `2^e` for arbitrary integer exponent `e : Int`. -/
noncomputable def vkAlgPow2Real (e : Int) : CReal :=
  CReal.ofRat (dyadicVal 1 e)

/-- Exact `CReal` lower endpoint `(mid - rad) * 2^exp` of a dyadic ball. -/
noncomputable def vkAlgBallLo (b : VkAlgBall) : CReal :=
  CReal.ofRat ((b.mid - (b.rad : Int) : Int) : Rat) * vkAlgPow2Real b.exp

/-- Exact `CReal` upper endpoint `(mid + rad) * 2^exp` of a dyadic ball. -/
noncomputable def vkAlgBallHi (b : VkAlgBall) : CReal :=
  CReal.ofRat ((b.mid + (b.rad : Int) : Int) : Rat) * vkAlgPow2Real b.exp

/-- Containment predicate `x ∈ [mid - rad, mid + rad] * 2^exp` in `CReal`. -/
def vkAlgBallContains (b : VkAlgBall) (x : CReal) : Prop :=
  vkAlgBallLo b ≤ x ∧ x ≤ vkAlgBallHi b

/-- One outward-rounded halving normalization step `(m, r, e) ↦ (m >> 1, (r + 2) / 2, e + 1)`. -/
def vkAlgBallHalfStep (b : VkAlgBall) : VkAlgBall :=
  ⟨b.mid / 2, (b.rad + 2) / 2, b.exp + 1⟩

/-- Fuel-bounded outward-rounded normalization into `|mid| ≤ 2^29 ∧ rad ≤ 2^29`. -/
def vkAlgBallNorm : Nat → VkAlgBall → VkAlgBall
  | 0, b => b
  | fuel + 1, b =>
    if b.mid.natAbs ≤ vkAlgBallMantMax ∧ b.rad ≤ vkAlgBallMantMax then b
    else vkAlgBallNorm fuel (vkAlgBallHalfStep b)

/-- Exact outward-rounded dyadic ball product `a * b` followed by normalization. -/
def vkAlgBallMul (a b : VkAlgBall) : VkAlgBall :=
  let pm : Int := a.mid * b.mid
  let pr : Nat := a.mid.natAbs * b.rad + b.mid.natAbs * a.rad + a.rad * b.rad
  vkAlgBallNorm 64 ⟨pm, pr, a.exp + b.exp⟩

/-- Exact outward-rounded addition of normalized ball `a` and bounded integer `c` (`|c| ≤ 2^29`). -/
def vkAlgBallAddInt (a : VkAlgBall) (c : Int) : VkAlgBall :=
  if c = 0 then a
  else if a.exp = 0 then vkAlgBallNorm 64 ⟨a.mid + c, a.rad, 0⟩
  else if 0 < a.exp then
    if a.exp ≤ 29 then
      let sh : Nat := a.exp.toNat
      vkAlgBallNorm 64 ⟨a.mid * ((2 ^ sh : Nat) : Int) + c, a.rad * (2 ^ sh), 0⟩
    else
      vkAlgBallNorm 64 ⟨a.mid, a.rad + 1, a.exp⟩
  else
    let d : Int := -a.exp
    if d ≤ 29 then
      let sh : Nat := d.toNat
      vkAlgBallNorm 64 ⟨a.mid + c * ((2 ^ sh : Nat) : Int), a.rad, a.exp⟩
    else
      ⟨c, 1, 0⟩

/-- Certified dyadic-ball Horner sign filter on integer polynomial `cs` (`c_0, ..., c_d`):
returns `+1` (`strictly > 0`), `-1` (`strictly < 0`), or `0` (`straddles 0` / escalate). -/
def vkAlgBallEvalPoly1Aux (cs : List Int) (x : VkAlgBall) : VkAlgBall :=
  match cs with
  | [] => ⟨0, 0, 0⟩
  | c :: rest => vkAlgBallAddInt (vkAlgBallMul (vkAlgBallEvalPoly1Aux rest x) x) c

/-- Extract certified strict sign (`+1 / -1 / 0`) from a dyadic ball. -/
def vkAlgBallSign (b : VkAlgBall) : Int :=
  if (b.rad : Int) < b.mid then 1
  else if b.mid < -(b.rad : Int) then -1
  else 0

/-! ## 3. Exact Univariate Polynomials `ℤ[x]`, Sturm Chains, & `VkAlgReal` -/

/-- Exact power `x ^ n` on `CReal` (local noncomputable definition, `0` `RealGrind`). -/
noncomputable def vkAlgRealPow (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * vkAlgRealPow x n

/-- Exact integer polynomial evaluation `∑_{k} c_k x^k` in `CReal` (Horner form). -/
noncomputable def vkAlgEvalPoly1Real : List Int → CReal → CReal
  | [], _ => (0 : CReal)
  | c :: rest, x => CReal.ofRat (c : Rat) + x * vkAlgEvalPoly1Real rest x

/-- Exact integer evaluation of a univariate polynomial at `x : Int`. -/
def vkAlgEvalPoly1Int : List Int → Int → Int
  | [], _ => 0
  | c :: rest, x => c + x * vkAlgEvalPoly1Int rest x

/-- Exact homogeneous evaluation `∑_{k=0}^{d} c_k p^k q^{d-k} ∈ ℤ` (for `p/q`, `q > 0`). -/
def vkAlgEvalPoly1HomAux (p q : Int) : List Int → Int × Int
  | [] => (0, 1)
  | [c] => (c, 1)
  | c :: rest =>
    let (acc, qpow) := vkAlgEvalPoly1HomAux p q rest
    let qpow' := qpow * q
    (acc * p + c * qpow', qpow')

/-- Exact homogeneous integer numerator of `P(p/q) * q^(len-1)`. -/
def vkAlgEvalPoly1Hom (cs : List Int) (p q : Int) : Int :=
  (vkAlgEvalPoly1HomAux p q cs).1

/-- Strip trailing zeros from an integer polynomial list. -/
def vkAlgPoly1Norm (cs : List Int) : List Int :=
  (cs.reverse.dropWhile (· == 0)).reverse

/-- Formal derivative `P'(x)` of an integer polynomial list `c_0 :: c_1 :: ...`. -/
def vkAlgPoly1DerivAux (idx : Nat) : List Int → List Int
  | [] => []
  | c :: rest => ((idx : Int) * c) :: vkAlgPoly1DerivAux (idx + 1) rest

/-- Normalized formal derivative `P'(x) ∈ ℤ[x]`. -/
def vkAlgPoly1Deriv : List Int → List Int
  | [] => []
  | _ :: rest => vkAlgPoly1Norm (vkAlgPoly1DerivAux 1 rest)

/-- Integer polynomial addition `A + B`. -/
def vkAlgPoly1Add : List Int → List Int → List Int
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: vkAlgPoly1Add as bs

/-- Integer polynomial subtraction `A - B`. -/
def vkAlgPoly1Sub : List Int → List Int → List Int
  | [], bs => bs.map (fun b => -b)
  | as, [] => as
  | a :: as, b :: bs => (a - b) :: vkAlgPoly1Sub as bs

/-- Integer polynomial scalar multiplication `s * P`. -/
def vkAlgPoly1Scale (s : Int) (p : List Int) : List Int :=
  p.map (fun c => s * c)

/-- Integer polynomial negation `-P`. -/
def vkAlgPoly1Neg (p : List Int) : List Int :=
  p.map (fun c => -c)

/-- Integer polynomial multiplication `A * B`. -/
def vkAlgPoly1Mul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, bs => vkAlgPoly1Add (vkAlgPoly1Scale a bs) (0 :: vkAlgPoly1Mul as bs)

/-- Shift polynomial by `x^k` (`k` leading zeros). -/
def vkAlgPoly1Shift : Nat → List Int → List Int
  | 0, p => p
  | k + 1, p => 0 :: vkAlgPoly1Shift k p

/-- Leading coefficient of an integer polynomial (`0` if empty). -/
def vkAlgPoly1Lc (p : List Int) : Int :=
  p.getLastD 0

/-- Exact positive integer content `gcd(|c_0|, ..., |c_d|)` of an integer polynomial (`0` iff all
coefficients are zero). -/
def vkAlgPoly1Content (cs : List Int) : Nat :=
  cs.foldl (fun g c => Nat.gcd g c.natAbs) 0

/-- Exact sign-preserving primitive part of an integer polynomial (normalized, `[]` iff zero). -/
def vkAlgPoly1PrimPart (cs : List Int) : List Int :=
  let g := vkAlgPoly1Content cs
  if g = 0 then []
  else vkAlgPoly1Norm (cs.map fun c => c / (g : Int))

/-- Exact polynomial equality in `ℤ[x]` (up to trailing zero padding). -/
def vkAlgPoly1Eq (p q : List Int) : Prop :=
  vkAlgPoly1Norm p = vkAlgPoly1Norm q

/-- Exact polynomial divisibility in `ℚ[x]` (`∃ c ≠ 0, Q ∈ ℤ[x], c * P = Q * D` in `ℤ[x]`). -/
def vkAlgPoly1DividesQ (d p : List Int) : Prop :=
  ∃ (c : Int) (q : List Int), c ≠ 0 ∧
    vkAlgPoly1Eq (vkAlgPoly1Scale c p) (vkAlgPoly1Mul q d)

/-- Exact GCD predicate in `ℚ[x]`: `g` divides both `a` and `b` and satisfies the Bézout identity
`c * g = u * a + v * b` (`c ≠ 0`) in `ℤ[x]`. -/
def vkAlgPoly1IsGcdQ (a b g : List Int) : Prop :=
  vkAlgPoly1DividesQ g a ∧ vkAlgPoly1DividesQ g b ∧
  ∃ (c : Int) (u v : List Int), c ≠ 0 ∧
    vkAlgPoly1Eq (vkAlgPoly1Scale c g)
      (vkAlgPoly1Add (vkAlgPoly1Mul u a) (vkAlgPoly1Mul v b))

/-- Exact square-free decomposition predicate: `sf` is a primitive `ℤ[x]` divisor of `prim(p)`
with identical `CReal` roots, every real root simple (`sf'(r) ≠ 0`), and `norm p = [] ↔ sf = []`. -/
def vkAlgPoly1IsSquarefreeOf (p sf : List Int) : Prop :=
  (vkAlgPoly1Norm p = [] ↔ sf = []) ∧
  (sf ≠ [] → vkAlgPoly1Content sf = 1) ∧
  (∃ g : List Int, vkAlgPoly1Eq (vkAlgPoly1Mul g sf) (vkAlgPoly1PrimPart p)) ∧
  (∀ r : CReal, vkAlgEvalPoly1Real sf r = (0 : CReal) ↔ vkAlgEvalPoly1Real p r = (0 : CReal)) ∧
  (sf ≠ [] → ∀ r : CReal, vkAlgEvalPoly1Real sf r = (0 : CReal) →
    vkAlgEvalPoly1Real (vkAlgPoly1Deriv sf) r ≠ (0 : CReal))

/-- Exact distinct real-root count of `p` in half-open `(a, b]` over `CReal` (`0` if `p ≡ 0`). -/
def vkAlgRealRootsIn (p : List Int) (a b : CReal) (cnt : Nat) : Prop :=
  (vkAlgPoly1Norm p = [] → cnt = 0) ∧
  (vkAlgPoly1Norm p ≠ [] →
    ∃ rs : List CReal,
      List.Pairwise (· < ·) rs ∧ rs.length = cnt ∧
      ∀ r : CReal, r ∈ rs ↔ a < r ∧ r ≤ b ∧ vkAlgEvalPoly1Real p r = (0 : CReal))

/-- Exact distinct real-root count of `p` over all of `CReal` (`0` if `p ≡ 0`). -/
def vkAlgRealRootsAll (p : List Int) (cnt : Nat) : Prop :=
  (vkAlgPoly1Norm p = [] → cnt = 0) ∧
  (vkAlgPoly1Norm p ≠ [] →
    ∃ rs : List CReal,
      List.Pairwise (· < ·) rs ∧ rs.length = cnt ∧
      ∀ r : CReal, r ∈ rs ↔ vkAlgEvalPoly1Real p r = (0 : CReal))

/-- One monic polynomial synthetic division step (`rem - qk * x^k * b`). -/
def vkAlgPoly1MonicSub (rem b : List Int) (k : Nat) (qk : Int) : List Int :=
  vkAlgPoly1Sub rem (vkAlgPoly1Scale qk (vkAlgPoly1Shift k b))

/-- Exact monic polynomial quotient `A / B` in `ℤ[x]` (structural fuel recursion). -/
def vkAlgPoly1MonicDivAux (b : List Int) (blen : Nat) : Nat → List Int → List Int → List Int
  | 0, _, qAcc => vkAlgPoly1Norm qAcc
  | fuel + 1, rem, qAcc =>
    let k := fuel
    let qk := rem.getD (k + blen - 1) 0
    let rem' := vkAlgPoly1MonicSub rem b k qk
    vkAlgPoly1MonicDivAux b blen fuel rem' (qk :: qAcc)

/-- Exact monic polynomial quotient `A / B` in `ℤ[x]` (`[]` if `A` shorter than `B`). -/
def vkAlgPoly1MonicDiv (a b : List Int) : List Int :=
  let an := vkAlgPoly1Norm a
  let bn := vkAlgPoly1Norm b
  if bn.length = 0 || an.length < bn.length then []
  else vkAlgPoly1MonicDivAux bn bn.length (an.length - bn.length + 1) an []

/-- Polynomial divisibility in `CReal[x]` (witnessed by integer quotient + nonzero scale):
`∃ c ≠ 0, Q, ∀ x, c * P(x) = Q(x) * D(x)`. -/
def vkAlgPoly1DividesReal (d p : List Int) : Prop :=
  ∃ (c : Int) (q : List Int), c ≠ 0 ∧
    ∀ x : CReal, CReal.ofRat (c : Rat) * vkAlgEvalPoly1Real p x =
      vkAlgEvalPoly1Real q x * vkAlgEvalPoly1Real d x

/-- Exact sign-variation count `V(xs)` of a list of signs `{-1, 0, +1}` (skipping zeros). -/
def vkAlgSignVarAux (last : Int) : List Int → Nat
  | [] => 0
  | s :: rest =>
    if s = 0 then vkAlgSignVarAux last rest
    else
      let inc := if last ≠ 0 ∧ last * s < 0 then 1 else 0
      inc + vkAlgSignVarAux s rest

/-- Sign variation count `V(xs)` of a list of `{-1, 0, +1}` signs. -/
def vkAlgSignVar (xs : List Int) : Nat :=
  vkAlgSignVarAux 0 xs

/-- Exact real sign (`-1 / 0 / +1`) of a `CReal` value (classical, `noncomputable`). -/
noncomputable def vkAlgRealSign (x : CReal) : Int :=
  haveI := Classical.propDecidable
  if (0 : CReal) < x then 1 else if x < (0 : CReal) then -1 else 0

/-- Sturm sign-variation count `V_chain(x)` of a polynomial chain `chain` at `x : CReal`. -/
noncomputable def vkAlgChainVarReal (chain : List (List Int)) (x : CReal) : Nat :=
  vkAlgSignVar (chain.map fun p => vkAlgRealSign (vkAlgEvalPoly1Real p x))

/-- Valid Sturm chain property on `[a, b]` for square-free head `p`:
1. Non-empty chain starting at `p`, ending at a polynomial nonvanishing on `[a, b]`.
2. Adjacent Sturm remainder relation: whenever `S_{k+1}(x) = 0`, `S_k(x) * S_{k+2}(x) < 0`.
3. Derivative sign relation at roots of `S_0 = p`: at every `r ∈ [a, b]` with `p(r) = 0`,
   `S_1(r) ≠ 0` and near `r`, `p` crosses `0` with the sign of `S_1(r)`. -/
def vkAlgSturmChainValidOn (chain : List (List Int)) (a b : CReal) : Prop :=
  chain.length ≥ 2 ∧
  (∀ x : CReal, a ≤ x → x ≤ b → vkAlgEvalPoly1Real (chain.getLastD []) x ≠ (0 : CReal)) ∧
  (∀ k, k + 2 < chain.length → ∀ x : CReal, a ≤ x → x ≤ b →
    vkAlgEvalPoly1Real (chain.getD (k + 1) []) x = (0 : CReal) →
    vkAlgEvalPoly1Real (chain.getD k []) x *
      vkAlgEvalPoly1Real (chain.getD (k + 2) []) x < (0 : CReal)) ∧
  (∀ x : CReal, a ≤ x → x ≤ b →
    vkAlgEvalPoly1Real (chain.getD 0 []) x = (0 : CReal) →
    vkAlgEvalPoly1Real (chain.getD 1 []) x ≠ (0 : CReal) ∧
    ∃ δ : CReal, (0 : CReal) < δ ∧
      (∀ t : CReal, x - δ < t → t < x →
        vkAlgEvalPoly1Real (chain.getD 0 []) t *
          vkAlgEvalPoly1Real (chain.getD 1 []) x < (0 : CReal)) ∧
      (∀ t : CReal, x < t → t < x + δ →
        (0 : CReal) < vkAlgEvalPoly1Real (chain.getD 0 []) t *
          vkAlgEvalPoly1Real (chain.getD 1 []) x))

/-- Exact real algebraic number isolating bracket predicate:
`α` is the UNIQUE real root of `poly` in `[lo, hi]`, and either `lo = hi = α` or
`lo < α < hi ∧ poly(lo) * poly(hi) < 0`. -/
def vkAlgIsoBracket (poly : List Int) (lo hi : VkAlgRat) (α : CReal) : Prop :=
  lo.Valid ∧ hi.Valid ∧
  vkAlgRatToReal lo ≤ α ∧ α ≤ vkAlgRatToReal hi ∧
  vkAlgEvalPoly1Real poly α = (0 : CReal) ∧
  (∀ r : CReal, vkAlgRatToReal lo ≤ r → r ≤ vkAlgRatToReal hi →
    vkAlgEvalPoly1Real poly r = (0 : CReal) → r = α) ∧
  (vkAlgRatToReal lo = vkAlgRatToReal hi ∨
    vkAlgEvalPoly1Real poly (vkAlgRatToReal lo) *
      vkAlgEvalPoly1Real poly (vkAlgRatToReal hi) < (0 : CReal))

/-- One pure bisection refinement step on an isolating bracket `(poly, lo, hi)`. -/
def vkAlgRefineStep (poly : List Int) (lo hi : VkAlgRat) : VkAlgRat × VkAlgRat :=
  if vkAlgRatCmp lo hi = 0 then (lo, hi)
  else
    let mid := vkAlgRatMid lo hi
    let sm := vkAlgIntSign (vkAlgEvalPoly1Hom poly mid.num mid.den)
    if sm = 0 then (mid, mid)
    else
      let slo := vkAlgIntSign (vkAlgEvalPoly1Hom poly lo.num lo.den)
      if sm = slo then (mid, hi) else (lo, mid)

/-- Exact real-value postcondition of one midpoint bisection step `bisect_rat_step` with sign
hint `slo` (`mid = (lo + hi) / 2`, `sm = sgn(p(mid))`). -/
def vkAlgBisectStepVal (p : List Int) (lo hi : VkAlgRat) (slo : Int)
    (lo' hi' : VkAlgRat) : Prop :=
  let loR := vkAlgRatToReal lo
  let hiR := vkAlgRatToReal hi
  let midR := (loR + hiR) / (2 : CReal)
  let sm := vkAlgRealSign (vkAlgEvalPoly1Real p midR)
  (sm = 0 → vkAlgRatToReal lo' = midR ∧ vkAlgRatToReal hi' = midR) ∧
  (sm ≠ 0 → sm = slo → vkAlgRatToReal lo' = midR ∧ vkAlgRatToReal hi' = hiR) ∧
  (sm ≠ 0 → sm ≠ slo → vkAlgRatToReal lo' = loR ∧ vkAlgRatToReal hi' = midR)

/-! ## 4. Exact Bivariate Polynomials `ℤ[u, v]`, Sylvester Determinant, & Curves -/

/-- Exact bivariate polynomial `F(u, v) = ∑_j F_j(u) v^j` represented as `List (List Int)`
(outer index `j` is power of `v`, inner list is polynomial in `u`). -/
abbrev VkAlgPoly2 := List (List Int)

/-- Evaluate bivariate polynomial `F(u, v)` at `(u, v) ∈ CReal²` via Horner in `v`. -/
noncomputable def vkAlgEvalPoly2Real : VkAlgPoly2 → CReal → CReal → CReal
  | [], _, _ => (0 : CReal)
  | row :: rest, u, v => vkAlgEvalPoly1Real row u + v * vkAlgEvalPoly2Real rest u v

/-- Leading `v`-coefficient `lc_v(F)(u) ∈ ℤ[u]`. -/
def vkAlgPoly2LcV (f : VkAlgPoly2) : List Int :=
  vkAlgPoly1Norm (f.getLastD [])

/-- Partial derivative `∂F/∂u` of `F(u, v) ∈ ℤ[u, v]`. -/
def vkAlgPoly2DerivU (f : VkAlgPoly2) : VkAlgPoly2 :=
  f.map vkAlgPoly1Deriv

/-- Partial derivative `∂F/∂v` of `F(u, v) ∈ ℤ[u, v]`. -/
def vkAlgPoly2DerivVAux (j : Nat) : VkAlgPoly2 → VkAlgPoly2
  | [] => []
  | row :: rest => vkAlgPoly1Scale (j : Int) row :: vkAlgPoly2DerivVAux (j + 1) rest

/-- Partial derivative `∂F/∂v`. -/
def vkAlgPoly2DerivV : VkAlgPoly2 → VkAlgPoly2
  | [] => []
  | _ :: rest => vkAlgPoly2DerivVAux 1 rest

/-- Specialize bivariate polynomial `F(u, v)` at exact rational `u = p/q` (`q > 0`),
scaled by `q^du > 0` to keep integer coefficients. -/
def vkAlgPoly2EvalURat (f : VkAlgPoly2) (du : Nat) (p q : Int) : List Int :=
  f.map fun row =>
    let padRow := row ++ List.replicate (du + 1 - row.length) 0
    vkAlgEvalPoly1Hom padRow p q

/-- Exact Sylvester matrix of formal `v`-degrees `(dv1, dv2)` evaluated at `u : CReal`:
size `N = dv1 + dv2`, row `i < dv2` holds `F` shifted (`F_{dv1}` at col `i`, ..., `F_0` at
`i + dv1`), row `dv2 + i` (`i < dv1`) holds `G` shifted (`G_{dv2}` at col `i`, ..., `G_0` at
`i + dv2`). -/
noncomputable def vkAlgSylvesterEntry (f g : VkAlgPoly2) (dv1 dv2 : Nat) (u : CReal)
    (r c : Nat) : CReal :=
  if r < dv2 then
    if r ≤ c ∧ c ≤ r + dv1 then
      vkAlgEvalPoly1Real (f.getD (r + dv1 - c) []) u
    else (0 : CReal)
  else
    let k := r - dv2
    if k ≤ c ∧ c ≤ k + dv2 then
      vkAlgEvalPoly1Real (g.getD (k + dv2 - c) []) u
    else (0 : CReal)

/-- Column-sum helper for recursive Laplace determinant `vkAlgDetReal`. -/
noncomputable def vkAlgDetRealCols (n : Nat) (recDet : (Nat → Nat → CReal) → CReal)
    (M : Nat → Nat → CReal) : Nat → CReal
  | 0 => (0 : CReal)
  | j + 1 =>
    let sign : CReal := if j % 2 = 0 then (1 : CReal) else (-1 : CReal)
    let subM : Nat → Nat → CReal := fun r c =>
      M (r + 1) (if c < j then c else c + 1)
    vkAlgDetRealCols n recDet M j + sign * M 0 j * recDet subM

/-- Exact recursive Laplace determinant over `CReal` for an `n × n` matrix `M`. -/
noncomputable def vkAlgDetReal : (n : Nat) → (Nat → Nat → CReal) → CReal
  | 0, _ => (1 : CReal)
  | n + 1, M => vkAlgDetRealCols n (vkAlgDetReal n) M (n + 1)

/-- Exact Sylvester resultant `Res_v(F, G)(u) ∈ CReal` of formal `v`-degrees `(dv1, dv2)`. -/
noncomputable def vkAlgResultantReal (f g : VkAlgPoly2) (dv1 dv2 : Nat) (u : CReal) : CReal :=
  vkAlgDetReal (dv1 + dv2) (vkAlgSylvesterEntry f g dv1 dv2 u)

/-- Linear half-space `A*u + B*v + C` represented as bivariate polynomial `[[C, A], [B]]`. -/
def vkAlgLinPoly2 (a b c : Int) : VkAlgPoly2 :=
  [[c, a], [b]]

/-- Continuous real algebraic curve branch `v : [u0, u1] → CReal` on `F(u, v) = 0`. -/
def vkAlgBranchOn (f : VkAlgPoly2) (u0 u1 : CReal) (v : CReal → CReal) : Prop :=
  (∀ u : CReal, u0 ≤ u → u ≤ u1 → vkAlgEvalPoly2Real f u (v u) = (0 : CReal)) ∧
  (∀ a b : CReal, u0 ≤ a → a < b → b ≤ u1 →
    ∀ h : CReal → CReal,
      (∀ u, h u = v u) →
      ∀ y : CReal, (h a < y ∧ y < h b) ∨ (h b < y ∧ y < h a) →
        ∃ c : CReal, a < c ∧ c < b ∧ h c = y)

/-- Decode a flat `v`-major `BrepVkAlgPoly2` coefficient grid `(lenU, lenV, strideU)` in `limbs`
into a `VkAlgPoly2` (`List (List Int)` of shape `lenV × lenU`). -/
def vkAlgGridToPoly2 (limbs : List Nat) (lenU lenV strideU : Nat)
    (grid : List VkAlgNumModel) : VkAlgPoly2 :=
  (List.range lenV).map fun j =>
    (List.range lenU).map fun i =>
      vkAlgNumVal limbs (grid.getD (j * strideU + i) default)

/-- Exact polynomial equality in `ℤ[u, v]` (every monomial `(j, i)` coefficient matches). -/
def vkAlgPoly2Eq (f g : VkAlgPoly2) : Prop :=
  ∀ j i, (f.getD j []).getD i 0 = (g.getD j []).getD i 0

/-- Trim trailing all-zero `v`-rows from a bivariate polynomial `VkAlgPoly2`. -/
def vkAlgPoly2TrimV (f : VkAlgPoly2) : VkAlgPoly2 :=
  (f.reverse.dropWhile fun row => (vkAlgPoly1Norm row).isEmpty).reverse

/-- Exact `v`-squarefree predicate for `F(u, v) ∈ ℤ[u, v]`: either `len_v ≤ 2` (linear or constant
in `v`) or `∂F/∂v` is nonzero and `Res_v(F, ∂F/∂v)(u)` is not identically zero over `CReal`. -/
def vkAlgPoly2IsVSqfree (f : VkAlgPoly2) : Prop :=
  f.length ≤ 2 ∨
  (0 < (vkAlgPoly2TrimV (vkAlgPoly2DerivV f)).length ∧
   ∃ u : CReal,
     vkAlgResultantReal f (vkAlgPoly2DerivV f) (f.length - 1)
       ((vkAlgPoly2TrimV (vkAlgPoly2DerivV f)).length - 1) u ≠ (0 : CReal))

/-- Exact `v`-squarefree postcondition of `brep_vkalg_poly2_v_squarefree` covering all branches:
empty `→` empty, already `v`-squarefree `→` exact copy of `f`, repeated `v`-factor `→` certified
`v`-squarefree `sf` matching `f`'s exact `CReal` fiber roots on `degH + 1` consecutive integer
fibers `x0 .. x0 + degH`. -/
def vkAlgPoly2VSqfreeRel (f sf : VkAlgPoly2) (lu lv lu' lv' : Nat) : Prop :=
  ((lu = 0 ∨ lv = 0) → lu' = 0 ∧ lv' = 0) ∧
  (0 < lu → 0 < lv → vkAlgPoly2IsVSqfree f →
    lu' = lu ∧ lv' = lv ∧ vkAlgPoly2Eq sf f) ∧
  (0 < lu → 0 < lv → ¬ vkAlgPoly2IsVSqfree f →
    2 ≤ lv' ∧ lv' ≤ vkAlgMaxBivLen ∧
    0 < (vkAlgPoly2TrimV (vkAlgPoly2DerivV sf)).length ∧
    (∃ u : CReal,
      vkAlgResultantReal sf (vkAlgPoly2DerivV sf) (lv' - 1)
        ((vkAlgPoly2TrimV (vkAlgPoly2DerivV sf)).length - 1) u ≠ (0 : CReal)) ∧
    ∃ (x0 degH : Nat) (ucont : List Int),
      degH = (vkAlgPoly2LcV f).length - 1 + (lu - 1) ∧
      vkAlgPoly1Norm ucont ≠ [] ∧
      ∀ k, k ≤ degH →
        let uM : CReal := CReal.ofRat (((x0 + k : Nat) : Int) : Rat)
        vkAlgEvalPoly1Real (vkAlgPoly2LcV f) uM ≠ (0 : CReal) ∧
        vkAlgEvalPoly1Real ucont uM ≠ (0 : CReal) ∧
        (∀ v : CReal, vkAlgEvalPoly2Real sf uM v = (0 : CReal) ↔
          vkAlgEvalPoly2Real f uM v = (0 : CReal)) ∧
        (∀ v : CReal, vkAlgEvalPoly2Real sf uM v = (0 : CReal) →
          vkAlgEvalPoly2Real (vkAlgPoly2DerivV sf) uM v ≠ (0 : CReal)))

/-- Exact `CReal` fiber-side root-exclusion predicate for `check_fiber_side` (`sideMode ∈ 0..3`). -/
def vkAlgFiberSideOk (pv : List Int) (vCut : CReal) (sideMode : Nat) : Prop :=
  if sideMode = 0 then ∀ v : CReal, vkAlgEvalPoly1Real pv v = (0 : CReal) → vCut < v
  else if sideMode = 1 then ∀ v : CReal, vkAlgEvalPoly1Real pv v = (0 : CReal) → vCut ≤ v
  else if sideMode = 2 then ∀ v : CReal, vkAlgEvalPoly1Real pv v = (0 : CReal) → v < vCut
  else ∀ v : CReal, vkAlgEvalPoly1Real pv v = (0 : CReal) → v ≤ vCut

/-- Exact `CReal` half-space containment soundness predicate (matches
`vkAlg_cert_curve_in_halfspace_sound`): every continuous real branch `v : [u0, u1] → CReal` of
`F(u, v) = 0` satisfies `A*u + B*v(u) + C ≥ 0` on `[u0, u1]` and `> 0` on `(u0, u1)`. -/
def vkAlgCurveInHalfspaceSound (f : VkAlgPoly2) (a b c : Int) (u0 u1 : CReal) : Prop :=
  ∀ v : CReal → CReal,
    (∀ u : CReal, u0 ≤ u → u ≤ u1 → vkAlgEvalPoly2Real f u (v u) = (0 : CReal)) →
    (∀ x y : CReal, u0 ≤ x → x < y → y ≤ u1 →
      let h : CReal → CReal := fun u =>
        CReal.ofRat (a : Rat) * u + CReal.ofRat (b : Rat) * v u + CReal.ofRat (c : Rat)
      (h x < (0 : CReal) ∧ (0 : CReal) < h y) ∨ ((0 : CReal) < h x ∧ h y < (0 : CReal)) →
      ∃ z : CReal, x < z ∧ z < y ∧ h z = (0 : CReal)) →
    (∀ u : CReal, u0 < u → u < u1 →
      (0 : CReal) < CReal.ofRat (a : Rat) * u +
        CReal.ofRat (b : Rat) * v u + CReal.ofRat (c : Rat)) ∧
    (∀ u : CReal, u0 ≤ u → u ≤ u1 →
      (0 : CReal) ≤ CReal.ofRat (a : Rat) * u +
        CReal.ofRat (b : Rat) * v u + CReal.ofRat (c : Rat))

/-- Exact `CReal` algebraic curve disjointness predicate (matches
`vkAlg_alg_curves_disjoint_sound`): `F(u, v) = 0` and `G(u, v) = 0` share ZERO real points
`(u, v) ∈ (uL, uR) × CReal`. -/
def vkAlgCurvesDisjointOn (f g : VkAlgPoly2) (uL uR : CReal) : Prop :=
  ∀ u v : CReal, uL < u → u < uR →
    ¬ (vkAlgEvalPoly2Real f u v = (0 : CReal) ∧ vkAlgEvalPoly2Real g u v = (0 : CReal))

/-! ## 5. Exact Chebyshev / Cyclotomic `Q(cos 2π/n)` Polynomials & `SO(2)` Rotations -/

/-- Structural pair `(T_k, T_{k+1})` for Chebyshev polynomials of the first kind in `ℤ[x]`. -/
def vkAlgChebTPair : Nat → List Int × List Int
  | 0 => ([1], [0, 1])
  | k + 1 =>
    let (p, q) := vkAlgChebTPair k
    (q, vkAlgPoly1Sub (vkAlgPoly1Scale 2 (0 :: q)) p)

/-- Exact Chebyshev polynomial of the first kind `T_k(x) ∈ ℤ[x]`:
`T_0 = 1`, `T_1 = x`, `T_{k+2} = 2 x T_{k+1} - T_k`. -/
def vkAlgChebT (k : Nat) : List Int :=
  (vkAlgChebTPair k).1

/-- Structural pair `(S_k, S_{k+1})` for monic Chebyshev polynomials `S_k(2 cos θ)` in `ℤ[x]`. -/
def vkAlgChebSPair : Nat → List Int × List Int
  | 0 => ([1], [0, 1])
  | k + 1 =>
    let (p, q) := vkAlgChebSPair k
    (q, vkAlgPoly1Sub (0 :: q) p)

/-- Exact monic Chebyshev polynomial `S_k(x) ∈ ℤ[x]` with `S_k(2 cos θ) = sin((k+1)θ)/sin(θ)`:
`S_0 = 1`, `S_1 = x`, `S_{k+2} = x S_{k+1} - S_k`. -/
def vkAlgChebS (k : Nat) : List Int :=
  (vkAlgChebSPair k).1

/-- Exact integer-multiple rotation `(cos(k θ), sin(k θ))` generated purely algebraically from
any unit-circle pair `(c, s) ∈ CReal²` (`c^2 + s^2 = 1`). -/
noncomputable def vkAlgRotStep (c s : CReal) : Nat → CReal × CReal
  | 0 => ((1 : CReal), (0 : CReal))
  | k + 1 =>
    let (ck, sk) := vkAlgRotStep c s k
    (c * ck - s * sk, s * ck + c * sk)

/-- Monic raw cyclotomic cosine-doubling polynomial `F_n(x)` for `n ≥ 3`:
- even `n = 2m`: `S_{m-1}(x)` (roots `2 cos(2π k/n)` for `1 ≤ k < m`)
- odd `n = 2m + 1`: `S_m(x) + S_{m-1}(x)` (roots `2 cos(2π k/n)` for `1 ≤ k ≤ m`). -/
def vkAlgCycloRawPoly (n : Nat) : List Int :=
  if n < 3 then []
  else if n % 2 = 0 then vkAlgChebS (n / 2 - 1)
  else vkAlgPoly1Add (vkAlgChebS (n / 2)) (vkAlgChebS (n / 2 - 1))

/-- Exact 2D rotation matrix `R(c, s) = [[c, -s], [s, c]]` over `CReal`. -/
noncomputable def vkAlgRot2Det (c s : CReal) : CReal := c * c - (-s) * s

/-- Exact `R^T R` entries for `R(c, s) = [[c, -s], [s, c]]`. -/
noncomputable def vkAlgRot2Ortho (c s : CReal) : Prop :=
  c * c + s * s = (1 : CReal) ∧ c * (-s) + s * c = (0 : CReal) ∧
  (-s) * c + c * s = (0 : CReal) ∧ (-s) * (-s) + c * c = (1 : CReal)

/-- Build `(d, Ψ_d)` table for all `3 ≤ d ≤ bound` with `d ∣ n` via structural recursion. -/
def vkAlgCycloDivTable (n : Nat) : Nat → List (Nat × List Int)
  | 0 => []
  | bound + 1 =>
    let prev := vkAlgCycloDivTable n bound
    let d := bound + 1
    if 3 ≤ d ∧ n % d = 0 then
      let psiD := prev.foldl
        (fun acc pair => if d % pair.1 = 0 then vkAlgPoly1MonicDiv acc pair.2 else acc)
        (vkAlgCycloRawPoly d)
      prev ++ [(d, psiD)]
    else prev

/-- Exact minimal polynomial `Ψ_n(x) ∈ ℤ[x]` of `2 cos(2π/n)` for `n ≥ 3` (`[]` for `n < 3`). -/
def vkAlgCycloMinPoly (n : Nat) : List Int :=
  if n < 3 then []
  else ((vkAlgCycloDivTable n n).getLastD (0, [])).2

/-- Exact mathematical postcondition of `brep_vkalg_bisect_sqrt_bound`: `r ∈ [0, 1]` and
for `t ∈ [0, 1]`, `wantUpper = 0` gives `r^2 ≤ t ≤ (r + 2^-16)^2`, while `wantUpper ≠ 0` gives
`t ≤ r^2` and `(r ≤ 2^-16 ∨ (r - 2^-16)^2 ≤ t)`. -/
def vkAlgSqrtBoundOk (t r : CReal) (wantUpper : Nat) : Prop :=
  (0 : CReal) ≤ r ∧ r ≤ (1 : CReal) ∧
  ((0 : CReal) ≤ t → t ≤ (1 : CReal) →
    (wantUpper = 0 → r * r ≤ t ∧
      t ≤ (r + (1 : CReal) / vkAlgRealPow (2 : CReal) 16) *
          (r + (1 : CReal) / vkAlgRealPow (2 : CReal) 16)) ∧
    (wantUpper ≠ 0 → t ≤ r * r ∧
      (r ≤ (1 : CReal) / vkAlgRealPow (2 : CReal) 16 ∨
       (r - (1 : CReal) / vkAlgRealPow (2 : CReal) 16) *
       (r - (1 : CReal) / vkAlgRealPow (2 : CReal) 16) ≤ t)))

/-- Exact bracket postcondition of `brep_vkalg_cyclo_bracket_frame` on polynomial `psi`:
brackets the largest real root `α ∈ (-2, 2]` of `psi` into `[2*cLo, 2*cHi]` of width `≤ 2^-18`
and bounds `√(1 - c^2)` in `[sLo, sHi] ⊆ [0, 1]`. -/
def vkAlgCycloBracketOk (psi : List Int) (cLo cHi sLo sHi : VkAlgRat) : Prop :=
  let cLoR := vkAlgRatToReal cLo
  let cHiR := vkAlgRatToReal cHi
  let sLoR := vkAlgRatToReal sLo
  let sHiR := vkAlgRatToReal sHi
  (-(1 : CReal)) ≤ cLoR ∧ cLoR ≤ cHiR ∧ cHiR ≤ (1 : CReal) ∧
  cHiR - cLoR ≤ (1 : CReal) / vkAlgRealPow (2 : CReal) 19 ∧
  (0 : CReal) ≤ sLoR ∧ sLoR ≤ sHiR ∧ sHiR ≤ (1 : CReal) ∧
  (∀ c s : CReal, c * c + s * s = (1 : CReal) → (0 : CReal) ≤ s →
    cLoR ≤ c → c ≤ cHiR → sLoR ≤ s ∧ s ≤ sHiR) ∧
  (vkAlgPoly1Norm psi ≠ [] →
    ∀ α : CReal, -(2 : CReal) < α → α ≤ (2 : CReal) →
      vkAlgEvalPoly1Real psi α = (0 : CReal) →
      (∀ r : CReal, α < r → r ≤ (2 : CReal) → vkAlgEvalPoly1Real psi r ≠ (0 : CReal)) →
      (2 : CReal) * cLoR ≤ α ∧ α ≤ (2 : CReal) * cHiR ∧
      ∀ r : CReal, (2 : CReal) * cHiR < r → r ≤ (2 : CReal) →
        vkAlgEvalPoly1Real psi r ≠ (0 : CReal))

/-- Exact `CReal` soundness of a `BrepVkAlgCycloFrame` for `3 ≤ n ≤ 32`:
exact minimal polynomial `Ψ_n(x) = vkAlgCycloMinPoly n` plus conjugate-free isolating bracket
`[cLo, cHi]` for `c = cos(2π/n)` and `[sLo, sHi]` for `s = sin(2π/n) > 0` satisfying exact
primitive `n`-th rotation `vkAlgRotStep c s n = (1, 0)` and `SO(2)` orthogonality! -/
def vkAlgCycloCosFrameOk (n : Nat) (psi : List Int) (cLo cHi sLo sHi : VkAlgRat) : Prop :=
  psi = vkAlgCycloMinPoly n ∧
  vkAlgCycloBracketOk psi cLo cHi sLo sHi ∧
  ∃ c s : CReal,
    c * c + s * s = (1 : CReal) ∧ (0 : CReal) < s ∧
    vkAlgRot2Det c s = (1 : CReal) ∧ vkAlgRot2Ortho c s ∧
    vkAlgRotStep c s n = ((1 : CReal), (0 : CReal)) ∧
    (∀ k, 1 ≤ k → k < n → vkAlgRotStep c s k ≠ ((1 : CReal), (0 : CReal))) ∧
    vkAlgEvalPoly1Real psi ((2 : CReal) * c) = (0 : CReal) ∧
    (∀ r : CReal, (2 : CReal) * vkAlgRatToReal cLo ≤ r →
      r ≤ (2 : CReal) * vkAlgRatToReal cHi →
      vkAlgEvalPoly1Real psi r = (0 : CReal) → r = (2 : CReal) * c) ∧
    (∀ r : CReal, (2 : CReal) * c < r → r ≤ (2 : CReal) →
      vkAlgEvalPoly1Real psi r ≠ (0 : CReal)) ∧
    vkAlgRatToReal cLo ≤ c ∧ c ≤ vkAlgRatToReal cHi ∧
    vkAlgRatToReal sLo ≤ s ∧ s ≤ vkAlgRatToReal sHi

/-! ## 6. LP64 Struct Models for `VkPoly1`, `VkPoly2`, `VkAlgReal`, `VkCycloFrame` -/

/-- LP64 model of 32-byte `BrepVkAlgPoly1` header + coefficient array. -/
structure VkAlgPoly1Model where
  coeffs : List VkAlgNumModel
  cap    : Nat
  pad    : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Decode a `VkAlgPoly1Model` in `limbs` to `List Int`. -/
def VkAlgPoly1Model.toIntList (limbs : List Nat) (p : VkAlgPoly1Model) : List Int :=
  p.coeffs.map (vkAlgNumVal limbs)

/-- LP64 model of 32-byte `BrepVkAlgPoly2` header + flat `v`-major coefficient grid. -/
structure VkAlgPoly2Model where
  rows    : List (List VkAlgNumModel)
  lenU    : Nat
  lenV    : Nat
  strideU : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Decode a `VkAlgPoly2Model` in `limbs` to `VkAlgPoly2`. -/
def VkAlgPoly2Model.toPoly2 (limbs : List Nat) (f : VkAlgPoly2Model) : VkAlgPoly2 :=
  f.rows.map fun row => row.map (vkAlgNumVal limbs)

/-- LP64 model of 160-byte `BrepVkAlgReal`. -/
structure VkAlgRealModel where
  poly : VkAlgPoly1Model
  lo   : VkAlgRatModel
  hi   : VkAlgRatModel
  deriving DecidableEq, Repr, Inhabited

/-- LP64 model of 160-byte `BrepVkAlgCurveSeg`. -/
structure VkAlgCurveSegModel where
  curve : VkAlgPoly2Model
  u0    : VkAlgRatModel
  u1    : VkAlgRatModel
  deriving DecidableEq, Repr, Inhabited

/-- LP64 model of 96-byte `BrepVkAlgLinHalf` (`A*u + B*v + C >= 0`). -/
structure VkAlgLinHalfModel where
  a : VkAlgNumModel
  b : VkAlgNumModel
  c : VkAlgNumModel
  deriving DecidableEq, Repr, Inhabited

/-- LP64 model of 128-byte `BrepVkAlgRatRange` (`[uL, uR]`). -/
structure VkAlgRatRangeModel where
  uL : VkAlgRatModel
  uR : VkAlgRatModel
  deriving DecidableEq, Repr, Inhabited

/-- LP64 model of 288-byte `BrepVkAlgCycloFrame`. -/
structure VkAlgCycloFrameModel where
  psi2Cos : VkAlgPoly1Model
  cosLo   : VkAlgRatModel
  cosHi   : VkAlgRatModel
  sinLo   : VkAlgRatModel
  sinHi   : VkAlgRatModel
  deriving DecidableEq, Repr, Inhabited

end

end LeanQbe.T.Examples.BRep.Ref
