module

meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.Std.Addr
meta import Lean.Meta.Sym.Simp
import LeanQbe.T.Logic.Mem
import Kraken.SeparationMem

/-!
# `framecalc` Canonical Address Index, Relevance Pruning, Ring Certificates, and `focusIndex?`

Provides:
* Universal `BitVec 64` ring-homomorphism lemmas (`LeanQbe.T.FC.bv64_*`);
* Untrusted structural polynomial reification (`Poly`, `reifyBv64Poly`, `CanonAddr`);
* Per-epoch E-graph base-pointer bucketing (`AddrIndex`) and exact polynomial distinctness
  (`distinct?`);
* Tier 3 relevance pruning (`mayOwnAddr?`, `mayOwn?`, `mayAliasBv64?`) over `FVarUnionFind`;
* Reflective `Sym.Arith.normalize?` equality proofs (`ringEq?`) wired into `Session.proveArgEq?`;
* Canonical polynomial index extraction (`focusIndex?`) with per-epoch `IntervalEnv` caching
  and two-tier `wnfExprOnSession` index normalization.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FC.AddrCanon

/-! ## Universal `BitVec 64` Ring-Homomorphism Lemmas -/

theorem bv64_setWidth_eq_ofNat_toNat {w : Nat} (x : BitVec w) :
    BitVec.setWidth 64 x = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

theorem bv64_zeroExtend_eq_ofNat_toNat {w : Nat} (x : BitVec w) :
    BitVec.zeroExtend 64 x = BitVec.ofNat 64 x.toNat :=
  bv64_setWidth_eq_ofNat_toNat x

theorem bv64_shiftLeft_nat_eq_mul (x : BitVec 64) (c : Nat) :
    x <<< c = x * BitVec.ofNat 64 (2 ^ c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mul_mod_mod]

theorem bv64_shiftLeft_bv_eq_mul {w' : Nat} (x : BitVec 64) (y : BitVec w') :
    x <<< y = x * BitVec.ofNat 64 (2 ^ y.toNat) := by
  rw [BitVec.shiftLeft_eq', bv64_shiftLeft_nat_eq_mul]

theorem bv64_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 (a + b) = BitVec.ofNat 64 a + BitVec.ofNat 64 b :=
  BitVec.ofNat_add a b

theorem bv64_ofNat_mul (a b : Nat) :
    BitVec.ofNat 64 (a * b) = BitVec.ofNat 64 a * BitVec.ofNat 64 b :=
  BitVec.ofNat_mul a b

theorem bv64_ofNat_shiftLeft_nat (a c : Nat) :
    BitVec.ofNat 64 (a <<< c) = BitVec.ofNat 64 a * BitVec.ofNat 64 (2 ^ c) := by
  rw [Nat.shiftLeft_eq, BitVec.ofNat_mul]

theorem bv64_ofNat_sub {a b : Nat} (h : b ≤ a) :
    BitVec.ofNat 64 (a - b) = BitVec.ofNat 64 a - BitVec.ofNat 64 b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h1 : (a - b) + b = a := Nat.sub_add_cancel h
  have h2 : ((a - b) % 2 ^ 64 + b % 2 ^ 64) % 2 ^ 64 = a % 2 ^ 64 := by
    rw [← Nat.add_mod, h1]
  have hpos : 0 < 2 ^ 64 := Nat.pow_pos (Nat.succ_pos 1)
  have hlt1 : (a - b) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ hpos
  have hlt2 : a % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ hpos
  have hlt3 : b % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ hpos
  omega

theorem bv64_ofNat_mod64 (a : Nat) :
    BitVec.ofNat 64 (a % 2 ^ 64) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]

theorem bv64_ofNat_toNat (x : BitVec 64) :
    BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem bv64_ofInt_add (a b : Int) :
    BitVec.ofInt 64 (a + b) = BitVec.ofInt 64 a + BitVec.ofInt 64 b :=
  BitVec.ofInt_add a b

theorem bv64_ofInt_toInt (x : BitVec 64) :
    BitVec.ofInt 64 x.toInt = x :=
  BitVec.ofInt_toInt

theorem bv64_ofInt_ofNat (n : Nat) :
    BitVec.ofInt 64 (Int.ofNat n) = BitVec.ofNat 64 n :=
  BitVec.ofInt_natCast 64 n

theorem bv64_ofInt_neg_ofNat (n : Nat) :
    BitVec.ofInt 64 (-(Int.ofNat n)) = -BitVec.ofNat 64 n := by
  rw [BitVec.ofInt_neg]
  exact congrArg Neg.neg (BitVec.ofInt_natCast 64 n)

theorem bv64_zeroExtend_eq (x : BitVec 64) :
    BitVec.zeroExtend 64 x = x :=
  BitVec.setWidth_eq x

theorem bv_ushiftRight_zero {w : Nat} (x : BitVec w) : x >>> (0 : Nat) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_zero]

theorem bv_ushiftRight_bv_eq_nat {w w' : Nat} (x : BitVec w) (y : BitVec w') (sh : Nat)
    (h : y.toNat = sh) : x >>> y = x >>> sh := by
  rw [BitVec.ushiftRight_eq', h]

theorem bv64_ushiftRight_of_ge {x : BitVec 64} {sh : Nat} (h : 64 ≤ sh) :
    x >>> sh = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (0#64).toNat = 0 from rfl]
  have hpow : 2 ^ 64 ≤ 2 ^ sh := Nat.pow_le_pow_right (by decide) h
  exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le x.isLt hpow)

theorem bv_setWidth_toNat_of_le {w1 w2 : Nat} (x : BitVec w1) (h : w1 ≤ w2) :
    (BitVec.setWidth w2 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth]
  have hpow : 2 ^ w1 ≤ 2 ^ w2 := Nat.pow_le_pow_right (by decide) h
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt hpow)

theorem bv_zeroExtend_toNat_of_le {w1 w2 : Nat} (x : BitVec w1) (h : w1 ≤ w2) :
    (BitVec.zeroExtend w2 x).toNat = x.toNat :=
  bv_setWidth_toNat_of_le x h

end LeanQbe.T.FC.AddrCanon

end

meta section

namespace FC.AddrCanon

open Lean Meta
open LeanQbe.T.FC
open LeanQbe.T.FC.AddrCanon
open FC.Addr (FocusIndexResult)

/-! ## Polynomial Representation over `BitVec 64` Ring / `Nat` Preimages -/

/-- A monomial is a sorted product of atomic expressions (`BitVec 64` atoms or `Nat` preimages). -/
private abbrev Mono := Array Expr

/-- Linear combination `const + Σ coeffᵢ * monoᵢ` with exact `Int` coefficients. -/
private structure Poly where
  const : Int := 0
  terms : Array (Mono × Int) := #[]

private instance : Inhabited Poly := ⟨{}⟩

private def monoCompare (a b : Mono) : Ordering :=
  if a.size < b.size then .lt
  else if a.size > b.size then .gt
  else Id.run do
    for i in [:a.size] do
      let ai := a[i]!
      let bi := b[i]!
      if ai != bi then
        return if Expr.lt ai bi then .lt else .gt
    return .eq

private def monoMul (a b : Mono) : Mono :=
  (a ++ b).qsort Expr.lt

private def Poly.constOf (c : Int) : Poly := { const := c, terms := #[] }

private def Poly.atom (e : Expr) : Poly := { const := 0, terms := #[(#[e], 1)] }

private def Poly.addTerm (p : Poly) (m : Mono) (c : Int) : Poly :=
  if c == 0 then p
  else if m.isEmpty then { p with const := p.const + c }
  else Id.run do
    let terms := p.terms
    for i in [:terms.size] do
      if terms[i]!.1 == m then
        let c' := terms[i]!.2 + c
        if c' == 0 then
          return { p with terms := terms.eraseIdx! i }
        else
          return { p with terms := terms.set! i (m, c') }
    return { p with terms := terms.push (m, c) }

private def Poly.add (p q : Poly) : Poly :=
  q.terms.foldl (fun acc (m, c) => acc.addTerm m c) { p with const := p.const + q.const }

private def Poly.scale (k : Int) (p : Poly) : Poly :=
  if k == 0 then {}
  else { const := k * p.const, terms := p.terms.map fun (m, c) => (m, k * c) }

private def Poly.sub (p q : Poly) : Poly :=
  p.add (q.scale (-1))

private def Poly.mul (p q : Poly) : Poly := Id.run do
  let mut out : Poly := Poly.constOf (p.const * q.const)
  if p.const != 0 then
    for (mq, cq) in q.terms do
      out := out.addTerm mq (p.const * cq)
  if q.const != 0 then
    for (mp, cp) in p.terms do
      out := out.addTerm mp (cp * q.const)
  for (mp, cp) in p.terms do
    for (mq, cq) in q.terms do
      out := out.addTerm (monoMul mp mq) (cp * cq)
  return out

/-- Canonical signed representative modulo `2^64` in `[-2^63, 2^63)`. -/
private def signedMod64 (c : Int) : Int :=
  let m : Int := Int.ofNat (2 ^ 64)
  let half : Int := Int.ofNat (2 ^ 63)
  let r := c % m
  if r ≥ half then r - m else r

/-- True iff `p` reduces modulo `2^64` to a non-zero constant (all monomial coefficients are `0`
mod `2^64` and `const % 2^64 ≠ 0`). -/
private def Poly.isNonZeroConstMod64 (p : Poly) : Bool :=
  signedMod64 p.const != 0 &&
    p.terms.all fun (_, c) => signedMod64 c == 0

private def mkSymNatLit (n : Nat) : Expr :=
  let raw := mkRawNatLit n
  mkApp3 (mkConst ``OfNat.ofNat [Level.zero]) (mkConst ``Nat) raw
    (mkApp (mkConst ``instOfNatNat) raw)

private def mkOfNat64 (t : Expr) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkSymNatLit 64) t

private def mkToNat (w x : Expr) : Expr :=
  mkApp2 (mkConst ``BitVec.toNat) w x

private def evalBvShiftAmt? (tyRhs rhs : Expr) : Option Nat :=
  let tyRhs := tyRhs.consumeMData
  if tyRhs.isConstOf ``Nat then
    FC.Wnf.evalConstNat? rhs
  else if tyRhs.isAppOfArity ``BitVec 1 then
    FC.Wnf.evalConstNat? (mkToNat tyRhs.appArg! rhs)
  else none

private def mkBvShiftRightNatE (wE lhs : Expr) (sh : Nat) : Expr :=
  let bvTy := mkApp (mkConst ``BitVec) wE
  let inst := mkApp (mkConst ``BitVec.instHShiftRightNat) wE
  mkApp6 (mkConst ``HShiftRight.hShiftRight [Level.zero, Level.zero, Level.zero])
    bvTy (mkConst ``Nat) bvTy inst lhs (mkSymNatLit sh)

private def mkBvShiftRightNat (w : Nat) (lhs : Expr) (sh : Nat) : Expr :=
  mkBvShiftRightNatE (mkSymNatLit w) lhs sh

private def liftNatPolyToBv64 (p : Poly) : Poly :=
  { const := p.const
    terms := p.terms.map fun (m, c) => (m.map mkOfNat64, c) }

/-- Reify a `Nat` expression into a `Poly` whose atoms are `Nat` expressions. -/
private partial def reifyNatPoly (e0 : Expr) : Poly :=
  let e := e0.consumeMData
  if let some n := FC.Wnf.evalConstNat? e then
    Poly.constOf (Int.ofNat n)
  else if e.isAppOfArity ``HAdd.hAdd 6 && (e.getArg! 0).isConstOf ``Nat then
    (reifyNatPoly (e.getArg! 4)).add (reifyNatPoly (e.getArg! 5))
  else if e.isAppOfArity ``Nat.add 2 then
    (reifyNatPoly (e.getArg! 0)).add (reifyNatPoly (e.getArg! 1))
  else if e.isAppOfArity ``HMul.hMul 6 && (e.getArg! 0).isConstOf ``Nat then
    (reifyNatPoly (e.getArg! 4)).mul (reifyNatPoly (e.getArg! 5))
  else if e.isAppOfArity ``Nat.mul 2 then
    (reifyNatPoly (e.getArg! 0)).mul (reifyNatPoly (e.getArg! 1))
  else if e.isAppOfArity ``HShiftLeft.hShiftLeft 6 && (e.getArg! 0).isConstOf ``Nat then
    match FC.Wnf.evalConstNat? (e.getArg! 5) with
    | some sh =>
      if sh < 64 then (reifyNatPoly (e.getArg! 4)).scale (Int.ofNat (2 ^ sh))
      else Poly.atom e
    | none => Poly.atom e
  else if e.isAppOfArity ``HShiftRight.hShiftRight 6 && (e.getArg! 0).isConstOf ``Nat &&
      FC.Wnf.evalConstNat? (e.getArg! 5) == some 0 then
    reifyNatPoly (e.getArg! 4)
  else if e.isAppOfArity ``Nat.shiftRight 2 &&
      FC.Wnf.evalConstNat? (e.getArg! 1) == some 0 then
    reifyNatPoly (e.getArg! 0)
  else if e.isAppOfArity ``BitVec.toNat 2 then
    let wE := e.getArg! 0
    let arg := (e.getArg! 1).consumeMData
    if (arg.isAppOfArity ``BitVec.setWidth 3 || arg.isAppOfArity ``BitVec.zeroExtend 3) then
      match FC.Wnf.evalConstNat? (arg.getArg! 0), FC.Wnf.evalConstNat? wE with
      | some w1, some w2 =>
        if w1 ≤ w2 then reifyNatPoly (mkToNat (mkSymNatLit w1) (arg.getArg! 2))
        else Poly.atom e
      | _, _ => Poly.atom e
    else if arg.isAppOfArity ``HShiftRight.hShiftRight 6 &&
        arg.getArg! 0 == arg.getArg! 2 then
      match FC.Wnf.evalConstNat? wE, evalBvShiftAmt? (arg.getArg! 1) (arg.getArg! 5) with
      | some w, some 0 => reifyNatPoly (mkToNat (mkSymNatLit w) (arg.getArg! 4))
      | some w, some sh =>
        if w == 64 && sh ≥ 64 then Poly.constOf 0
        else Poly.atom (mkToNat (mkSymNatLit w) (mkBvShiftRightNat w (arg.getArg! 4) sh))
      | some _w, none =>
        Poly.atom (mkToNat wE arg)
      | _, _ => Poly.atom e
    else
      Poly.atom e
  else
    Poly.atom e

private def isBv64Type (ty : Expr) : Bool :=
  let ty := ty.consumeMData
  ty.isAppOfArity ``BitVec 1 && FC.natLit? ty.appArg! == some 64

/-- Width-exact `BitVec 64` identity-wrapper peeling (unlike heuristic `FC.Addr.peelAddr`, never
strips `BitVec.ofNat 64 (x.toNat)` when `x`'s width differs from `64`). -/
private partial def peelBv64Exact (e0 : Expr) : Expr :=
  let e := e0.consumeMData
  if e.isAppOfArity ``BitVec.setWidth 3 &&
      FC.natLit? (e.getArg! 0) == some 64 && FC.natLit? (e.getArg! 1) == some 64 then
    peelBv64Exact (e.getArg! 2)
  else if e.isAppOfArity ``BitVec.extractLsb' 4 &&
      FC.natLit? (e.getArg! 0) == some 64 &&
      FC.natLit? (e.getArg! 1) == some 0 &&
      FC.natLit? (e.getArg! 2) == some 64 then
    peelBv64Exact (e.getArg! 3)
  else if e.isAppOfArity ``BitVec.ofNat 2 && FC.natLit? (e.getArg! 0) == some 64 then
    let t := (e.getArg! 1).consumeMData
    let t := if t.isAppOfArity ``HShiftRight.hShiftRight 6 &&
        (t.getArg! 0).isConstOf ``Nat && FC.natLit? (t.getArg! 5) == some 0 then
      (t.getArg! 4).consumeMData else t
    if t.isAppOfArity ``BitVec.toNat 2 && FC.natLit? (t.getArg! 0) == some 64 then
      peelBv64Exact (t.getArg! 1)
    else if e.isAppOfArity ``Prod.fst 3 && (e.getArg! 2).consumeMData.isAppOfArity ``Prod.mk 4 then
    peelBv64Exact ((e.getArg! 2).consumeMData.getArg! 2)
  else e
  else if e.isAppOfArity ``Prod.fst 3 && (e.getArg! 2).consumeMData.isAppOfArity ``Prod.mk 4 then
    peelBv64Exact ((e.getArg! 2).consumeMData.getArg! 2)
  else e

/-- Width-checked `BitVec.ofInt 64 (x.toInt + c₁ + …)` where `x : BitVec 64`. -/
private partial def intSum64? (t0 : Expr) : Option (Expr × Int) :=
  let t := t0.consumeMData
  if t.isAppOfArity ``BitVec.toInt 2 && FC.natLit? (t.getArg! 0) == some 64 then
    some (t.getArg! 1, 0)
  else if t.isAppOfArity ``HAdd.hAdd 6 && (t.getArg! 0).isConstOf ``Int &&
      (t.getArg! 1).isConstOf ``Int && (t.getArg! 2).isConstOf ``Int then
    match FC.Addr.intLit? (t.getArg! 5), intSum64? (t.getArg! 4) with
    | some c, some (x, d) => some (x, c + d)
    | _, _ =>
      match FC.Addr.intLit? (t.getArg! 4), intSum64? (t.getArg! 5) with
      | some c, some (x, d) => some (x, c + d)
      | _, _ => none
  else none

/-- Reify a `BitVec 64` expression into an exact `Poly` modulo `2^64`.
Atoms are either `BitVec 64` expressions or `BitVec.ofNat 64 t` Nat preimages. -/
private partial def reifyBv64Poly (e0 : Expr) : Poly :=
  let e := peelBv64Exact e0
  if let some n := FC.natLit? e then
    Poly.constOf (Int.ofNat n)
  else if e.isAppOfArity ``BitVec.ofNat 2 && FC.natLit? (e.getArg! 0) == some 64 then
    let t := (e.getArg! 1).consumeMData
    let t := if t.isAppOfArity ``HMod.hMod 6 && (t.getArg! 0).isConstOf ``Nat &&
        FC.Wnf.twoPowExp? (t.getArg! 5) == some 64 then t.getArg! 4 else t
    liftNatPolyToBv64 (reifyNatPoly t)
  else if e.isAppOfArity ``BitVec.ofInt 2 && FC.natLit? (e.getArg! 0) == some 64 then
    match intSum64? (e.getArg! 1) with
    | some (x, c) => (reifyBv64Poly x).add (Poly.constOf c)
    | none =>
      match FC.Addr.intLit? (e.getArg! 1) with
      | some c => Poly.constOf c
      | none => Poly.atom e
  else if (e.isAppOfArity ``BitVec.setWidth 3 || e.isAppOfArity ``BitVec.zeroExtend 3) &&
      FC.natLit? (e.getArg! 1) == some 64 then
    let wE := e.getArg! 0
    let y := e.getArg! 2
    match FC.Wnf.evalConstNat? wE with
    | some w =>
      if w == 64 then reifyBv64Poly y
      else if w < 64 then liftNatPolyToBv64 (reifyNatPoly (mkToNat wE y))
      else Poly.atom e
    | none => Poly.atom e
  else if e.isAppOfArity ``HAdd.hAdd 6 && isBv64Type (e.getArg! 0) &&
      isBv64Type (e.getArg! 1) && isBv64Type (e.getArg! 2) then
    (reifyBv64Poly (e.getArg! 4)).add (reifyBv64Poly (e.getArg! 5))
  else if e.isAppOfArity ``HSub.hSub 6 && isBv64Type (e.getArg! 0) &&
      isBv64Type (e.getArg! 1) && isBv64Type (e.getArg! 2) then
    (reifyBv64Poly (e.getArg! 4)).sub (reifyBv64Poly (e.getArg! 5))
  else if e.isAppOfArity ``Neg.neg 3 && isBv64Type (e.getArg! 0) then
    (reifyBv64Poly (e.getArg! 2)).scale (-1)
  else if e.isAppOfArity ``HMul.hMul 6 && isBv64Type (e.getArg! 0) &&
      isBv64Type (e.getArg! 1) && isBv64Type (e.getArg! 2) then
    (reifyBv64Poly (e.getArg! 4)).mul (reifyBv64Poly (e.getArg! 5))
  else if e.isAppOfArity ``HShiftLeft.hShiftLeft 6 && isBv64Type (e.getArg! 0) &&
      isBv64Type (e.getArg! 2) then
    let lhs := e.getArg! 4
    let rhs := e.getArg! 5
    match evalBvShiftAmt? (e.getArg! 1) rhs with
    | some sh =>
      if sh < 64 then (reifyBv64Poly lhs).scale (Int.ofNat (2 ^ sh))
      else Poly.atom e
    | none => Poly.atom e
  else if e.isAppOfArity ``HShiftRight.hShiftRight 6 && isBv64Type (e.getArg! 0) &&
      isBv64Type (e.getArg! 2) then
    let lhs := e.getArg! 4
    let rhs := e.getArg! 5
    match evalBvShiftAmt? (e.getArg! 1) rhs with
    | some 0 => reifyBv64Poly lhs
    | some sh =>
      if sh ≥ 64 then Poly.constOf 0
      else Poly.atom (mkOfNat64 (mkToNat (mkSymNatLit 64) (mkBvShiftRightNat 64 lhs sh)))
    | none => Poly.atom (mkOfNat64 (mkToNat (mkSymNatLit 64) e))
  else
    Poly.atom e

private def atomToNatPreimage (a : Expr) : Expr :=
  if a.isAppOfArity ``BitVec.ofNat 2 && FC.natLit? (a.getArg! 0) == some 64 then
    a.getArg! 1
  else
    mkToNat (mkSymNatLit 64) a

private def mkNatMul (a b : Expr) : MetaM Expr := mkAppM ``HMul.hMul #[a, b]
private def mkNatAdd (a b : Expr) : MetaM Expr := mkAppM ``HAdd.hAdd #[a, b]

private def monoToNatExpr (m : Mono) : MetaM Expr := do
  let preimages := m.map atomToNatPreimage
  let some f0 := preimages[0]? | return mkNatLit 1
  preimages.extract 1 preimages.size |>.foldlM mkNatMul f0

/-- Build `(pos?, neg?)` parts of a `Poly` after dividing each coefficient by stride `n`.
Returns `.error rem` if any coefficient has non-zero residue modulo `n`. -/
private def polyDivByStride (p : Poly) (n : Nat) :
    MetaM (Except Nat (Option Expr × Option Expr)) := do
  let nI : Int := Int.ofNat n
  let mut posParts : Array Expr := #[]
  let mut negParts : Array Expr := #[]
  let c0 := signedMod64 p.const
  if c0 % nI != 0 then
    return .error (c0 % nI).toNat
  let q0 := c0 / nI
  let sortedTerms := p.terms.qsort fun a b => monoCompare a.1 b.1 == .lt
  for (m, cRaw) in sortedTerms do
    let c := signedMod64 cRaw
    if c == 0 then continue
    if c % nI != 0 then
      return .error (c % nI).toNat
    let q := c / nI
    let mE ← monoToNatExpr m
    let term (mag : Nat) : MetaM Expr :=
      if mag == 1 then pure mE else mkNatMul (mkNatLit mag) mE
    if q > 0 then posParts := posParts.push (← term q.toNat)
    else if q < 0 then negParts := negParts.push (← term (-q).toNat)
  if q0 > 0 then posParts := posParts.push (mkNatLit q0.toNat)
  else if q0 < 0 then negParts := negParts.push (mkNatLit (-q0).toNat)
  let sumParts (parts : Array Expr) : MetaM (Option Expr) := do
    let some p0 := parts[0]? | return none
    return some (← parts.extract 1 parts.size |>.foldlM mkNatAdd p0)
  return .ok (← sumParts posParts, ← sumParts negParts)

/-! ## `CanonAddr` and Per-Run Reification Cache -/

/-- Untrusted canonical view `base + poly` of a `BitVec 64` address. -/
private structure CanonAddr where
  base?      : Option Expr
  altBases   : Array Expr
  poly       : Poly
  fullPoly   : Poly
  fvars      : Array FVarId
  isConst    : Bool
  isFallback : Bool

private instance : Inhabited CanonAddr :=
  ⟨{ base? := none, altBases := #[], poly := {}, fullPoly := {}, fvars := #[],
     isConst := false, isFallback := false }⟩

private initialize canonCacheRef : IO.Ref (Std.HashMap Expr CanonAddr) ← IO.mkRef {}

initialize registerAddrCacheClearer (canonCacheRef.set {})

private def pushUniqueFVars (acc : Array FVarId) (e : Expr) : Array FVarId :=
  let fvs := (collectFVars {} e).fvarIds
  fvs.foldl (fun a fv => if a.contains fv then a else a.push fv) acc

private def computeCanonAddr (e : Expr) : CanonAddr :=
  let fullPoly := reifyBv64Poly e
  let altBases : Array Expr := fullPoly.terms.filterMap fun (m, c) =>
    if signedMod64 c == 1 && m.size == 1 && !(m[0]!.isAppOfArity ``BitVec.ofNat 2) then
      some m[0]!
    else none
  let base? := altBases[0]?
  let poly := match base? with
    | some b => fullPoly.addTerm #[b] (-1)
    | none => fullPoly
  let isConst := altBases.isEmpty && !e.hasFVar
  let isFallback := altBases.isEmpty && e.hasFVar
  let fvars :=
    if !altBases.isEmpty then
      altBases.foldl pushUniqueFVars #[]
    else if e.hasFVar then
      (collectFVars {} e).fvarIds
    else #[]
  { base?, altBases, poly, fullPoly, fvars, isConst, isFallback }

/-- Reify `e` into `CanonAddr`, caching pure syntax by `Expr` across the `sym =>` run. -/
private def canonAddr (e0 : Expr) : MetaM CanonAddr := do
  let e ← zetaReduce (← instantiateMVars e0)
  if !e.hasExprMVar && !e.hasLooseBVars then
    if let some ca := (← canonCacheRef.get)[e]? then
      return ca
    let ca := computeCanonAddr e
    canonCacheRef.modify fun m =>
      let m := if m.size > 16384 then {} else m
      m.insert e ca
    return ca
  return computeCanonAddr e

/-! ## Per-Epoch E-Graph Root and Literal-Pinned Index -/

private def ensureAddrEpoch : FC.GrindContextM FC.AddrIndex := do
  FC.ensureCompsSeeded
  let s ← get
  match s.addr? with
  | some idx =>
    if idx.epoch == s.egEpoch then return idx
  | none => pure ()
  let idx : FC.AddrIndex := { epoch := s.egEpoch }
  modify fun st => { st with addr? := some idx }
  return idx

/-- Read-only batched lookup of `(root?, isPinnedLit)` in `egoal` for `es`, cached per epoch. -/
private def queryEGraphBaseInfo (es : Array Expr) :
    FC.GrindContextM (Array (Option Expr × Bool)) := do
  if es.isEmpty then return #[]
  let mut idx ← ensureAddrEpoch
  let mut missing : Array Expr := #[]
  for e in es do
    unless idx.pinnedLit.contains e do
      unless missing.contains e do
        missing := missing.push e
  if !missing.isEmpty && (← get).pendingDecls?.isNone then
    let egoal := (← get).egoal
    let (infos, _) ← Lean.Elab.Tactic.Grind.liftGrindM <| Meta.Grind.GoalM.run egoal do
      let mut out : Array (Option Expr × Bool) := Array.mkEmpty missing.size
      for e in missing do
        let mut k ← Meta.Grind.shareCommon e
        if !(← Meta.Grind.alreadyInternalized k) then
          k ← Meta.Grind.shareCommon (← Meta.Grind.canon e)
          if !(← Meta.Grind.alreadyInternalized k) then
            out := out.push (none, false)
            continue
        let root ← Meta.Grind.getRoot k
        let pinned ← Meta.Grind.foldEqc k false fun node acc => do
          if acc then return true
          return (FC.natLit? node.self).isSome
        out := out.push (some root, pinned)
      return out
    let mut baseKey := idx.baseKey
    let mut pinnedLit := idx.pinnedLit
    for i in [0:missing.size] do
      let e := missing[i]!
      let (r?, pin) := infos[i]!
      if let some r := r? then
        baseKey := baseKey.insert e r
      pinnedLit := pinnedLit.insert e pin
    idx := { idx with baseKey, pinnedLit }
    let s ← get
    if s.egEpoch == idx.epoch then
      modify fun st => { st with addr? := some idx }
  return es.map fun e =>
    let r? := idx.baseKey[e]?
    let pin := idx.pinnedLit[e]?.getD false
    (r?, pin)

private def isBv64Expr (e : Expr) : MetaM Bool := do
  let ty ← whnfR (← inferType e)
  return isBv64Type ty

/-! ## Exact Polynomial Distinctness (`distinct?`) -/

/-- Exact disequality filter for `BitVec 64` expressions: returns `true` only when `a ≠ b` holds
for all values in the current session (syntactic `fullPoly(a) - fullPoly(b)` is a non-zero constant
mod `2^64`, or `a` and `b` share an E-graph base root and `poly(a) - poly(b)` is a non-zero
constant mod `2^64`). Never used as a proof; rejecting a candidate loses no completeness. -/
private def distinct? (a b : Expr) : FC.GrindContextM Bool := FC.withCtx do
  if a == b || a.hasExprMVar || b.hasExprMVar then return false
  unless ← isBv64Expr a do return false
  unless ← isBv64Expr b do return false
  let ca ← canonAddr a
  let cb ← canonAddr b
  let fullDiff := ca.fullPoly.sub cb.fullPoly
  if fullDiff.isNonZeroConstMod64 then
    FC.recordAddrStat fun st => { st with distinctRejects := st.distinctRejects + 1 }
    return true
  if (← get).pendingDecls?.isNone then
    if let (some ba, some bb) := (ca.base?, cb.base?) then
      if ba != bb then
        let infos ← queryEGraphBaseInfo #[ba, bb]
        let (ra?, _) := infos[0]!
        let (rb?, _) := infos[1]!
        if ra?.isSome && ra? == rb? then
          let relDiff := ca.poly.sub cb.poly
          if relDiff.isNonZeroConstMod64 then
            FC.recordAddrStat fun st => { st with distinctRejects := st.distinctRejects + 1 }
            return true
  return false

/-! ## Base Bucketing and Tier 3 Relevance Gate (`mayOwnAddr?`, `mayOwn?`, `mayAliasBv64?`) -/

private def shareBaseRoot (ca cb : CanonAddr) : FC.GrindContextM (Bool × Bool) := do
  if ca.isConst && cb.isConst then
    return (true, true)
  for ba in ca.altBases do
    if cb.altBases.contains ba then
      return (true, true)
  let bases := ca.altBases ++ cb.altBases
  if bases.isEmpty then
    return (false, false)
  let infos ← queryEGraphBaseInfo bases
  let nA := ca.altBases.size
  let mut anyPinA := ca.isConst
  let mut anyPinB := cb.isConst
  let mut rootsA : Array Expr := #[]
  for i in [0:nA] do
    let (r?, pin) := infos[i]!
    if pin then anyPinA := true
    if let some r := r? then rootsA := rootsA.push r
  for j in [0:cb.altBases.size] do
    let (r?, pin) := infos[nA + j]!
    if pin then anyPinB := true
    if let some r := r? then
      if rootsA.contains r then
        return (true, true)
  return (false, anyPinA && anyPinB)

/-- Tier 1 bucket + Tier 3 relevance check for whether a region/array at `b` can own `a`, or
whether `a` and `b` can alias via context facts (`proveArgEq?`).
Respects `framecalc.addr.prune`. -/
private def mayOwnAddr? (b a : Expr) : FC.GrindContextM Bool := FC.withCtx do
  unless framecalc.addr.prune.get (← getOptions) do return true
  if b == a || b.hasExprMVar || a.hasExprMVar then return true
  let cb ← canonAddr b
  let ca ← canonAddr a
  FC.ensureCompsSeeded
  let (sameRoot, bothPinned) ← shareBaseRoot cb ca
  if sameRoot || bothPinned then return true
  if (← get).comps.sameComponent cb.fvars ca.fvars then return true
  if (← get).pendingDecls?.isSome then
    FC.ensureInternalised
    let (sameRoot2, bothPinned2) ← shareBaseRoot cb ca
    if sameRoot2 || bothPinned2 then return true
    if (← get).comps.sameComponent cb.fvars ca.fvars then return true
  if let (some bBase, some aBase) := (cb.base?, ca.base?) then
    let env ← getEnv
    if (FC.recordProjView? env bBase).isSome || (FC.recordProjView? env aBase).isSome then
      let bRed := match ← FC.reduceRecordProjChainProof? bBase (unfoldLets := true) with
        | some (x, _) => x | none => bBase
      let aRed := match ← FC.reduceRecordProjChainProof? aBase (unfoldLets := true) with
        | some (x, _) => x | none => aBase
      if bRed == aRed then return true
  return false

/-- Relevance gate for `proveArgEq?` on `BitVec 64`: like `mayOwnAddr?`, plus if one side is a
closed constant (`isConst`) we allow the solver (handles e.g. `x < 1 → x.setWidth 64 = 0#64`),
and if `distinct? a b` holds we reject immediately. -/
private def mayAliasBv64? (a b : Expr) : FC.GrindContextM Bool := FC.withCtx do
  unless framecalc.addr.prune.get (← getOptions) do return true
  if a == b || a.hasExprMVar || b.hasExprMVar then return true
  if ← distinct? a b then return false
  let ca ← canonAddr a
  let cb ← canonAddr b
  if ca.isConst || cb.isConst then
    -- Two constants with distinct values mod 2^64 were already rejected by `distinct?`.
    return true
  mayOwnAddr? a b

/-- Extract the primary `BitVec 64` address argument of a standard spatial predicate atom, if
the predicate's ownership footprint is anchored at that address. -/
private def standardSpatialAddr? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``LeanQbe.T.bytes 2 then some (e.getArg! 0)
  else if e.isAppOfArity ``LeanQbe.T.region 2 then some (e.getArg! 0)
  else if e.isAppOfArity ``LeanQbe.T.cell64 2 then some (e.getArg! 0)
  else if e.isAppOfArity ``LeanQbe.T.cell 3 then some (e.getArg! 1)
  else if e.isAppOfArity ``LeanQbe.T.array64 2 then some (e.getArg! 0)
  else if e.isAppOfArity ``LeanQbe.T.array 3 then some (e.getArg! 1)
  else none

/-- Extract a `BitVec 64` address argument from a target atom (standard spatial predicates, or
first non-mvar `BitVec 64` argument). -/
private def targetAddr? (t : Expr) : MetaM (Option Expr) := do
  if let some a := standardSpatialAddr? t then
    return some a
  if t.isAppOfArity ``Eq 3 then
    let lhs := t.getArg! 1
    if lhs.isAppOfArity ``List.At 2 then
      return some (lhs.getArg! 1)
  for arg in t.getAppArgs do
    if !arg.hasExprMVar && (← isBv64Expr arg) then
      return some arg
  return none

/-- True iff source atom `src` (from a standard spatial predicate) may own/produce target atom
`tgt`. Non-standard source predicates conservatively return `true` so custom struct unfoldings are
never pruned. -/
private def mayOwn? (src tgt : Expr) : FC.GrindContextM Bool := FC.withCtx do
  unless framecalc.addr.prune.get (← getOptions) do return true
  let some b := standardSpatialAddr? src | return true
  let some a ← targetAddr? tgt | return true
  mayOwnAddr? b a

/-- Return the canonical E-graph base root key for `b` (for bucketing source atoms in
`Bytes.bytesMerge`). -/
private def baseBucketKey? (b : Expr) : FC.GrindContextM (Option Expr) := FC.withCtx do
  if b.hasExprMVar then return none
  let cb ← canonAddr b
  let some base := cb.base? | return none
  let infos ← queryEGraphBaseInfo #[base]
  return infos[0]!.1

/-! ## Reflective `Sym.Arith` Proofs (`ringEq?`) -/

private def Poly.isZeroMod64 (p : Poly) : Bool :=
  signedMod64 p.const == 0 && p.terms.all fun (_, c) => signedMod64 c == 0

private def mkBv64OfNatLit (n : Nat) : Expr :=
  let w := mkSymNatLit 64
  let nLit := mkRawNatLit n
  mkApp3 (mkConst ``OfNat.ofNat [Level.zero])
    (mkApp (mkConst ``BitVec) w) nLit
    (mkApp2 (mkConst ``BitVec.instOfNat) w nLit)

private def natSubArgs? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``HSub.hSub 6 && (e.getArg! 0).isConstOf ``Nat then
    some (e.getArg! 4, e.getArg! 5)
  else if e.isAppOfArity ``Nat.sub 2 then
    some (e.getArg! 0, e.getArg! 1)
  else none

private def collectNatSubPairs (es : Array Expr) : MetaM (Array (Expr × Expr)) := do
  let pairsRef ← IO.mkRef (#[] : Array (Expr × Expr))
  for root in es do
    root.forEach' fun sub => do
      let s := sub.consumeMData
      if s.isAppOfArity ``BitVec.ofNat 2 && FC.natLit? (s.getArg! 0) == some 64 then
        (s.getArg! 1).forEach' fun inner => do
          if let some (a, b) := natSubArgs? inner.consumeMData then
            pairsRef.modify fun ps => if ps.contains (a, b) then ps else ps.push (a, b)
          return true
      return true
  pairsRef.get

private def dischargeNatSubPairs (pairs : Array (Expr × Expr)) (useSolver : Bool) :
    FC.GrindContextM (Std.HashMap (Expr × Expr) Expr) := do
  let mut out : Std.HashMap (Expr × Expr) Expr := {}
  for (a, b) in pairs do
    let leProp ← FC.withCtx (mkAppM ``LE.le #[b, a])
    if useSolver then
      if let some pf ← FC.discharge? leProp then
        out := out.insert (a, b) pf
    else if let some pf := (← get).memo[leProp]? then
      out := out.insert (a, b) pf
    else if (← get).cfg.fastProp then
      if let some (true, pf) ← FC.FastProp.fastProp? (← get).egoal leProp then
        out := out.insert (a, b) pf
  return out

private abbrev Bv64Rewrite := Option (Expr × Expr × Bool)

private def bv64SimpSetWidth (isSetWidth : Bool) (wE y : Expr) : MetaM Bv64Rewrite := do
  let some w := FC.Wnf.evalConstNat? wE | return none
  if w == 64 then
    let nm := if isSetWidth then ``BitVec.setWidth_eq else ``bv64_zeroExtend_eq
    return some (y, mkApp2 (mkConst nm) (mkSymNatLit 64) y, false)
  else if w < 64 then
    let e' := mkOfNat64 (mkToNat wE y)
    let nm := if isSetWidth then ``bv64_setWidth_eq_ofNat_toNat
              else ``bv64_zeroExtend_eq_ofNat_toNat
    return some (e', mkApp2 (mkConst nm) wE y, false)
  return none

private def bv64SimpShiftLeft (e0 : Expr) : MetaM Bv64Rewrite := do
  unless e0.getAppNumArgs == 6 && isBv64Type (e0.getArg! 0) &&
      isBv64Type (e0.getArg! 2) do
    return none
  let tyR := e0.getArg! 1
  let lhs := e0.getArg! 4
  let rhs := e0.getArg! 5
  if tyR.isConstOf ``Nat then
    if let some sh := FC.Wnf.evalConstNat? rhs then
      if sh < 64 then
        let powE ← mkAppM ``HPow.hPow #[mkSymNatLit 2, rhs]
        let e' ← mkAppM ``HMul.hMul #[lhs, mkOfNat64 powE]
        return some (e', mkApp2 (mkConst ``bv64_shiftLeft_nat_eq_mul) lhs rhs, false)
  else if tyR.isAppOfArity ``BitVec 1 then
    let w' := tyR.appArg!
    if let some sh := FC.Wnf.evalConstNat? (mkToNat w' rhs) then
      if sh < 64 then
        let powE ← mkAppM ``HPow.hPow #[mkSymNatLit 2, mkToNat w' rhs]
        let e' ← mkAppM ``HMul.hMul #[lhs, mkOfNat64 powE]
        return some (e', mkApp3 (mkConst ``bv64_shiftLeft_bv_eq_mul) w' lhs rhs, false)
  return none

private def bv64SimpShiftRight (e0 : Expr) : MetaM Bv64Rewrite := do
  unless e0.getAppNumArgs == 6 do return none
  let tyL := e0.getArg! 0
  let lhs := e0.getArg! 4
  let rhs := e0.getArg! 5
  if tyL.isAppOfArity ``BitVec 1 && e0.getArg! 2 == tyL then
    let wE := tyL.appArg!
    let tyR := e0.getArg! 1
    if tyR.isConstOf ``Nat then
      if let some sh := FC.Wnf.evalConstNat? rhs then
        if sh == 0 then
          return some (lhs, mkApp2 (mkConst ``bv_ushiftRight_zero) wE lhs, false)
        else if FC.Wnf.evalConstNat? wE == some 64 && sh ≥ 64 then
          let hGe ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit 64, rhs])
          return some (mkBv64OfNatLit 0,
            mkApp3 (mkConst ``bv64_ushiftRight_of_ge) lhs rhs hGe, true)
        else if rhs != mkSymNatLit sh then
          let e' := mkBvShiftRightNatE wE lhs sh
          let pf ← mkExpectedTypeHint (← mkEqRefl e') (← mkEq e0 e')
          return some (e', pf, false)
    else if tyR.isAppOfArity ``BitVec 1 then
      let w' := tyR.appArg!
      if let some sh := FC.Wnf.evalConstNat? (mkToNat w' rhs) then
        let shE := mkSymNatLit sh
        let hToNat ← mkExpectedTypeHint (← mkEqRefl shE) (← mkEq (mkToNat w' rhs) shE)
        let hNat := mkApp6 (mkConst ``bv_ushiftRight_bv_eq_nat) wE w' lhs rhs shE hToNat
        if sh == 0 then
          let hZero := mkApp2 (mkConst ``bv_ushiftRight_zero) wE lhs
          return some (lhs, ← mkEqTrans hNat hZero, false)
        else if FC.Wnf.evalConstNat? wE == some 64 && sh ≥ 64 then
          let hGe ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit 64, shE])
          let hZero := mkApp3 (mkConst ``bv64_ushiftRight_of_ge) lhs shE hGe
          return some (mkBv64OfNatLit 0, ← mkEqTrans hNat hZero, true)
        else
          let e' ← mkAppM ``HShiftRight.hShiftRight #[lhs, shE]
          return some (e', hNat, false)
  if tyL.isConstOf ``Nat && FC.Wnf.evalConstNat? rhs == some 0 then
    return some (lhs, mkApp (mkConst ``Nat.shiftRight_zero) lhs, false)
  return none

private def bv64SimpOfNat (subProofs : Std.HashMap (Expr × Expr) Expr) (t : Expr) :
    MetaM Bv64Rewrite := do
  if let some n := FC.Wnf.evalConstNat? t then
    let lit := mkBv64OfNatLit n
    let pf := mkApp2 (mkConst ``Eq.refl [Level.one])
      (mkApp (mkConst ``BitVec) (mkSymNatLit 64)) lit
    return some (lit, pf, true)
  if (t.isAppOfArity ``HAdd.hAdd 6 && (t.getArg! 0).isConstOf ``Nat) ||
      t.isAppOfArity ``Nat.add 2 then
    let (a, b) := if t.isAppOfArity ``Nat.add 2 then (t.getArg! 0, t.getArg! 1)
      else (t.getArg! 4, t.getArg! 5)
    let e' ← mkAppM ``HAdd.hAdd #[mkOfNat64 a, mkOfNat64 b]
    return some (e', mkApp2 (mkConst ``bv64_ofNat_add) a b, false)
  if (t.isAppOfArity ``HMul.hMul 6 && (t.getArg! 0).isConstOf ``Nat) ||
      t.isAppOfArity ``Nat.mul 2 then
    let (a, b) := if t.isAppOfArity ``Nat.mul 2 then (t.getArg! 0, t.getArg! 1)
      else (t.getArg! 4, t.getArg! 5)
    let e' ← mkAppM ``HMul.hMul #[mkOfNat64 a, mkOfNat64 b]
    return some (e', mkApp2 (mkConst ``bv64_ofNat_mul) a b, false)
  if t.isAppOfArity ``HShiftLeft.hShiftLeft 6 && (t.getArg! 0).isConstOf ``Nat then
    let a := t.getArg! 4; let sh := t.getArg! 5
    let powE ← mkAppM ``HPow.hPow #[mkSymNatLit 2, sh]
    let e' ← mkAppM ``HMul.hMul #[mkOfNat64 a, mkOfNat64 powE]
    return some (e', mkApp2 (mkConst ``bv64_ofNat_shiftLeft_nat) a sh, false)
  if let some (a, b) := natSubArgs? t then
    if let some hLe := subProofs[(a, b)]? then
      let e' ← mkAppM ``HSub.hSub #[mkOfNat64 a, mkOfNat64 b]
      return some (e', mkApp3 (mkConst ``bv64_ofNat_sub) a b hLe, false)
  if t.isAppOfArity ``HMod.hMod 6 && (t.getArg! 0).isConstOf ``Nat then
    if FC.Wnf.twoPowExp? (t.getArg! 5) == some 64 then
      let a := t.getArg! 4
      return some (mkOfNat64 a, mkApp (mkConst ``bv64_ofNat_mod64) a, false)
  if t.isAppOfArity ``BitVec.toNat 2 && FC.natLit? (t.getArg! 0) == some 64 then
    let x := t.getArg! 1
    return some (x, mkApp (mkConst ``bv64_ofNat_toNat) x, false)
  return none

private def bv64SimpOfInt (e0 t : Expr) : MetaM Bv64Rewrite := do
  if t.isAppOfArity ``HAdd.hAdd 6 && (t.getArg! 0).isConstOf ``Int then
    let a := t.getArg! 4; let b := t.getArg! 5
    let mkOfInt (z : Expr) := mkApp2 (mkConst ``BitVec.ofInt) (mkSymNatLit 64) z
    let e' ← mkAppM ``HAdd.hAdd #[mkOfInt a, mkOfInt b]
    return some (e', mkApp2 (mkConst ``bv64_ofInt_add) a b, false)
  if t.isAppOfArity ``BitVec.toInt 2 && FC.natLit? (t.getArg! 0) == some 64 then
    let x := t.getArg! 1
    return some (x, mkApp (mkConst ``bv64_ofInt_toInt) x, false)
  if t.isAppOfArity ``Int.ofNat 1 then
    let n := t.appArg!
    return some (mkOfNat64 n, mkApp (mkConst ``bv64_ofInt_ofNat) n, false)
  if !t.hasFVar && !t.hasMVar then
    if let some c := FC.Addr.intLit? t then
      if c < 0 then
        let mag := mkNatLit (-c).toNat
        if t.isAppOfArity ``Neg.neg 3 then
          let rhsNeg ← mkAppM ``Neg.neg #[mkOfNat64 mag]
          return some (rhsNeg, mkApp (mkConst ``bv64_ofInt_neg_ofNat) mag, true)
      let lit := mkBv64OfNatLit ((BitVec.ofInt 64 c).toNat)
      if ← withReducible (isDefEq e0 lit) then
        let pf := mkApp2 (mkConst ``Eq.refl [Level.one])
          (mkApp (mkConst ``BitVec) (mkSymNatLit 64)) lit
        return some (lit, pf, true)
  return none

private def bv64Rewrite? (subProofs : Std.HashMap (Expr × Expr) Expr) (e0 : Expr) :
    MetaM Bv64Rewrite := do
  let .const fn _ := e0.getAppFn | return none
  match fn with
  | ``Prod.fst =>
    if e0.getAppNumArgs == 3 then
      let arg := (e0.getArg! 2).consumeMData
      if arg.isAppOfArity ``Prod.mk 4 then
        let x := arg.getArg! 2
        return some (x, ← mkEqRefl x, false)
    return none
  | ``BitVec.setWidth =>
    if e0.getAppNumArgs == 3 && FC.natLit? (e0.getArg! 1) == some 64 then
      return ← bv64SimpSetWidth true (e0.getArg! 0) (e0.getArg! 2)
    return none
  | ``BitVec.zeroExtend =>
    if e0.getAppNumArgs == 3 && FC.natLit? (e0.getArg! 1) == some 64 then
      return ← bv64SimpSetWidth false (e0.getArg! 0) (e0.getArg! 2)
    return none
  | ``HShiftLeft.hShiftLeft =>
    bv64SimpShiftLeft e0
  | ``HShiftRight.hShiftRight =>
    bv64SimpShiftRight e0
  | ``Nat.shiftRight =>
    if e0.getAppNumArgs == 2 && FC.Wnf.evalConstNat? (e0.getArg! 1) == some 0 then
      let lhs := e0.getArg! 0
      return some (lhs, mkApp (mkConst ``Nat.shiftRight_zero) lhs, false)
    return none
  | ``BitVec.toNat =>
    if e0.getAppNumArgs == 2 then
      let wE := e0.getArg! 0
      let arg := (e0.getArg! 1).consumeMData
      if arg.isAppOfArity ``BitVec.setWidth 3 || arg.isAppOfArity ``BitVec.zeroExtend 3 then
        if let (some w1, some w2) :=
            (FC.Wnf.evalConstNat? (arg.getArg! 0), FC.Wnf.evalConstNat? wE) then
          if w1 ≤ w2 then
            let y := arg.getArg! 2
            let e' := mkToNat (mkSymNatLit w1) y
            let hLe ← mkDecideProof (← mkAppM ``LE.le #[arg.getArg! 0, wE])
            let nm := if arg.isAppOfArity ``BitVec.setWidth 3 then ``bv_setWidth_toNat_of_le
                      else ``bv_zeroExtend_toNat_of_le
            let pf := mkApp4 (mkConst nm) (arg.getArg! 0) wE y hLe
            return some (e', ← mkExpectedTypeHint pf (← mkEq e0 e'), false)
    return none
  | ``BitVec.ofNat =>
    if e0.getAppNumArgs == 2 && FC.natLit? (e0.getArg! 0) == some 64 then
      return ← bv64SimpOfNat subProofs (e0.getArg! 1).consumeMData
    return none
  | ``BitVec.ofInt =>
    if e0.getAppNumArgs == 2 && FC.natLit? (e0.getArg! 0) == some 64 then
      return ← bv64SimpOfInt e0 (e0.getArg! 1).consumeMData
    return none
  | _ => return none

private def bv64RingPreSimproc (subProofs : Std.HashMap (Expr × Expr) Expr)
    (baseSubsts : Std.HashMap Expr (Expr × Expr)) : Sym.Simp.Simproc := fun e => do
  let e0 := e.consumeMData
  if let some (sib, hBase) := baseSubsts[e0]? then
    return .step (← Sym.share sib) hBase
  let some (e', pf, done) ← bv64Rewrite? subProofs e0 | return .rfl
  return .step (← Sym.share e') pf (done := done)

private partial def collectBv64RingAtoms (e0 : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let e := e0.consumeMData
  if (e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6 ||
      e.isAppOfArity ``HMul.hMul 6) &&
      isBv64Type (e.getArg! 0) && isBv64Type (e.getArg! 1) && isBv64Type (e.getArg! 2) then
    let acc := collectBv64RingAtoms (e.getArg! 4) acc
    collectBv64RingAtoms (e.getArg! 5) acc
  else if e.isAppOfArity ``Neg.neg 3 && isBv64Type (e.getArg! 0) then
    collectBv64RingAtoms (e.getArg! 2) acc
  else if (FC.natLit? e).isSome then
    acc
  else if acc.contains e then
    acc
  else
    acc.push e

/-- Normalize a maximally-shared `BitVec 64` ring term via precompiled `Sym.Simp.simpArith`
without rewriting inside non-ring atoms (`BitVec.ofNat 64 …`, shifts, etc.). -/
private def arithNormTerm (e1 : Expr) : Sym.SymM Sym.Simp.Result := do
  let entered ← IO.mkRef false
  let pre : Sym.Simp.Simproc := fun e => do
    if ← entered.get then
      return .rfl (done := true)
    entered.set true
    match ← (Sym.Simp.simpArith (distrib := true) (maxChar? := none)) e with
    | .rfl _ cd => return .rfl (done := true) (contextDependent := cd)
    | .step e' h _ cd => return .step e' h (done := true) (contextDependent := cd)
  Sym.simp e1 { pre }

/-- Prove `lhs = rhs` at `BitVec 64` using `bv64RingPreSimproc` (with optional E-graph base
substitutions `baseSubsts` and session `FC.discharge?` for `Nat` subtraction guards) followed
by `Sym.Simp.simpArith` over `CommRing (BitVec 64)`. Zero `Grind.solve` calls. -/
private def proveBv64RingWithSubst? (lhs rhs : Expr)
    (baseSubsts : Array (Expr × Expr) := #[]) (useSolver : Bool := true) :
    FC.GrindContextM (Option Expr) := FC.withCtx do
  if lhs == rhs then return some (← mkEqRefl lhs)
  let eqTy ← mkEq lhs rhs
  let mut rawSubsts : Array (Expr × Expr × Expr) := #[]
  for (base, sib) in baseSubsts do
    let b := base.consumeMData
    let s := sib.consumeMData
    if b != s && (s.find? (· == b)).isNone then
      if let some hBase ← FC.egraphEq? b s then
        rawSubsts := rawSubsts.push (b, s, hBase)
      else if (FC.recordProjView? (← getEnv) b).isSome ||
          (FC.recordProjView? (← getEnv) s).isSome then
        if let some h? ← FC.proveArgEq? b s (useSolver := false) then
          rawSubsts := rawSubsts.push (b, s, ← FC.pGet h? b)
  let lhsZ ← zetaReduce (← instantiateMVars lhs)
  let rhsZ ← zetaReduce (← instantiateMVars rhs)
  let (lhsPre, rhsPre, substPairs, natSubPairs) ← Elab.Tactic.Grind.liftGrindM do
    let lPre ← Sym.preprocessExpr lhsZ
    let rPre ← Sym.preprocessExpr rhsZ
    let sPre ← rawSubsts.mapM fun (b, s, h) => do
      pure (← Sym.preprocessExpr b, ← Sym.preprocessExpr s, h)
    let mut exprs := #[lPre, rPre]
    for (_, sPreE, _) in sPre do
      exprs := exprs.push sPreE
    let pairs ← collectNatSubPairs exprs
    return (lPre, rPre, sPre, pairs)
  let subProofs ← dischargeNatSubPairs natSubPairs useSolver
  let mut substMap : Std.HashMap Expr (Expr × Expr) := {}
  for (bPre, sPre, hBase) in substPairs do
    substMap := substMap.insert bPre (sPre, hBase)
  let res? ← Elab.Tactic.Grind.liftGrindM do
    let simpProc := bv64RingPreSimproc subProofs substMap
    let methods : Sym.Simp.Methods := {
      pre := simpProc
      post := simpProc
    }
    let transOpt (h1? h2? : Option Expr) : MetaM (Option Expr) := do
      match h1?, h2? with
      | none, h2? => pure h2?
      | h1?, none => pure h1?
      | some h1, some h2 => some <$> mkEqTrans h1 h2
    let simpOne (ePre : Expr) : Sym.SymM (Expr × Option Expr) := do
      match ← Sym.simp ePre methods with
      | .rfl _ _ => return (ePre, none)
      | .step e' h _ _ => return (e', some h)
    let (l1, hl1?) ← simpOne lhsPre
    let (r1, hr1?0) ← simpOne rhsPre
    let mut r1' := r1
    let mut hr1? := hr1?0
    let lAtoms := collectBv64RingAtoms l1
    let rAtoms := collectBv64RingAtoms r1
    if rAtoms.any fun ra => !lAtoms.contains ra then
      let mut atomMap : Std.HashMap Expr Expr := {}
      for ra in rAtoms do
        if !lAtoms.contains ra && !ra.hasExprMVar then
          for la in lAtoms do
            if !la.hasExprMVar then
              if ← withReducible (isDefEq ra la) then
                atomMap := atomMap.insert ra la
                break
      if !atomMap.isEmpty then
        let aliasProc : Sym.Simp.Simproc := fun e => do
          let e0 := e.consumeMData
          if let some la := atomMap[e0]? then
            let laS ← Sym.share la
            let pf ← mkExpectedTypeHint (← mkEqRefl laS) (← mkEq e0 laS)
            return .step laS pf (done := true)
          return .rfl
        match ← Sym.simp r1 { pre := aliasProc } with
        | .rfl _ _ => pure ()
        | .step r' hAlias _ _ =>
          r1' := r'
          hr1? ← transOpt hr1? (some hAlias)
    let arithNorm (e1 : Expr) (h1? : Option Expr) : Sym.SymM (Expr × Option Expr) := do
      match ← arithNormTerm e1 with
      | .rfl _ _ => return (e1, h1?)
      | .step e2 h2 _ _ => return (e2, ← transOpt h1? (some h2))
    let (lNorm, hl?) ← arithNorm l1 hl1?
    let (rNorm, hr?) ← arithNorm r1' hr1?
    let eqOk ← if lNorm == rNorm then pure true else withReducible (isDefEq lNorm rNorm)
    if eqOk then
      let pf ← match hl?, hr? with
        | none, none => mkEqRefl lhs
        | some hl, none => pure hl
        | none, some hr => mkEqSymm hr
        | some hl, some hr => mkEqTrans hl (← mkEqSymm hr)
      return some (← mkExpectedTypeHint pf eqTy)
    return none
  if let some pf := res? then
    FC.checkPf "canonAddrRing" pf eqTy
    return some pf
  return none

/-- Reflective `Sym.Arith` equality prover for `BitVec 64` expressions, wired into
`Session.proveArgEq?` via `addrRingEqHookRef`. -/
private def ringEq? (a b : Expr) (useSolver : Bool := true) : FC.GrindContextM (Option Expr) :=
    FC.withCtx do
  if a == b || a.hasExprMVar || b.hasExprMVar then return none
  unless ← isBv64Expr a do return none
  unless ← isBv64Expr b do return none
  let ca ← canonAddr a
  let cb ← canonAddr b
  if (ca.fullPoly.sub cb.fullPoly).isZeroMod64 then
    return ← proveBv64RingWithSubst? a b #[] useSolver
  if let (some ba, some bb) := (ca.base?, cb.base?) then
    if ba != bb && (ca.poly.sub cb.poly).isZeroMod64 then
      if (← get).pendingDecls?.isSome then
        FC.ensureInternalised
      let infos ← queryEGraphBaseInfo #[ba, bb]
      let (ra?, rb?) := (infos[0]!.1, infos[1]!.1)
      if ra?.isSome && ra? == rb? then
        return ← proveBv64RingWithSubst? a b #[(ba, bb)] useSolver
      if ba != a || bb != b then
        let env ← getEnv
        if (FC.recordProjView? env ba).isSome || (FC.recordProjView? env bb).isSome then
          if (← FC.proveArgEq? ba bb (useSolver := false)).isSome then
            return ← proveBv64RingWithSubst? a b #[(ba, bb)] useSolver
  return none

/-! ## Canonical Polynomial Index Extraction (`focusIndex?`) -/

private initialize wnfEnvCacheRef : IO.Ref (Option (MVarId × Nat × FC.Wnf.IntervalEnv)) ←
  IO.mkRef none

initialize FC.registerAddrCacheClearer (wnfEnvCacheRef.set none)

private def wnfExprOnSessionCached (kRaw : Expr) :
    FC.GrindContextM (Expr × Option Expr) := do
  let s ← get
  let egoal := s.egoal
  let env? ← match ← wnfEnvCacheRef.get with
    | some (mid, ep, env) =>
      if mid == egoal.mvarId && ep == s.egEpoch then pure (some env) else pure none
    | none => pure none
  let (kNorm, hkEq?, env) ← FC.withCtx do
    Elab.Tactic.Grind.liftGrindM (FC.Wnf.wnfExprOnSession egoal kRaw env?)
  wnfEnvCacheRef.set (some (egoal.mvarId, s.egEpoch, env))
  return (kNorm, hkEq?)

private def expandPolyWithSibs (base : Expr) (p : Poly) (info? : Option (Expr × Array Expr)) :
    Array (Poly × Option (Expr × Expr)) :=
  match info? with
  | none => #[(p, none)]
  | some (_, sibs) =>
    sibs.foldl (init := #[(p, none)]) fun out sib =>
      let ps := reifyBv64Poly sib
      if ps.terms != #[(#[base], 1)] && (sib.find? (· == base)).isNone then
        out.push ((p.addTerm #[base] (-1)).add ps, some (base, sib))
      else out

private def diffBasesCancelled (bx ax : Poly) : Bool :=
  let d := ax.sub bx
  let bAtoms : Array Expr := bx.terms.filterMap fun (m, c) =>
    if signedMod64 c == 1 && m.size == 1 && !(m[0]!.isAppOfArity ``BitVec.ofNat 2) then
      some m[0]!
    else none
  let aAtoms : Array Expr := ax.terms.filterMap fun (m, c) =>
    if signedMod64 c == 1 && m.size == 1 && !(m[0]!.isAppOfArity ``BitVec.ofNat 2) then
      some m[0]!
    else none
  let ok := bAtoms.all fun ba =>
    !(d.terms.any fun (m, c) => m == #[ba] && signedMod64 c == -1)
  ok && (!bAtoms.isEmpty || aAtoms.isEmpty)

private def alignAndDiff? (b a : Expr) :
    FC.GrindContextM (Option (Poly × Array (Expr × Expr))) := do
  let (cb, ca) ← FC.withCtx do
    pure (← canonAddr b, ← canonAddr a)
  let diff0 := ca.fullPoly.sub cb.fullPoly
  let baseCancelled := cb.altBases.all fun ba =>
    !(diff0.terms.any fun (m, c) => m == #[ba] && signedMod64 c == -1)
  if baseCancelled && (!cb.isConst || ca.altBases.isEmpty) then
    return some (diff0, #[])
  if (← get).pendingDecls?.isSome then
    FC.ensureInternalised
  let egoal := (← get).egoal
  match cb.base?, ca.base? with
  | some bBase, some aBase =>
    let infos ← FC.FastProp.egraphAddrClasses egoal #[bBase, aBase]
    let (bInfo?, aInfo?) := (infos[0]!, infos[1]!)
    if let (some (rb, _), some (ra, _)) := (bInfo?, aInfo?) then
      if rb == ra then
        let d := (diff0.addTerm #[bBase] 1).addTerm #[aBase] (-1)
        return some (d, #[(aBase, bBase)])
    let env ← getEnv
    if (FC.recordProjView? env bBase).isSome || (FC.recordProjView? env aBase).isSome then
      if (← FC.proveArgEq? aBase bBase (useSolver := false)).isSome then
        let d := (diff0.addTerm #[bBase] 1).addTerm #[aBase] (-1)
        return some (d, #[(aBase, bBase)])
    let bExps := expandPolyWithSibs bBase cb.fullPoly bInfo?
    let aExps := expandPolyWithSibs aBase ca.fullPoly aInfo?
    for (bx, bSub?) in bExps do
      for (ax, aSub?) in aExps do
        if diffBasesCancelled bx ax then
          let mut subs := #[]
          if let some s := bSub? then subs := subs.push s
          if let some s := aSub? then subs := subs.push s
          return some (ax.sub bx, subs)
    return none
  | none, some aBase =>
    if cb.isConst then
      let infos ← FC.FastProp.egraphAddrClasses egoal #[aBase]
      for (ax, aSub?) in expandPolyWithSibs aBase ca.fullPoly infos[0]! do
        if diffBasesCancelled cb.fullPoly ax then
          return some (ax.sub cb.fullPoly, aSub?.toArray)
    return none
  | some bBase, none =>
    if ca.isConst then
      let infos ← FC.FastProp.egraphAddrClasses egoal #[bBase]
      for (bx, bSub?) in expandPolyWithSibs bBase cb.fullPoly infos[0]! do
        if diffBasesCancelled bx ca.fullPoly then
          return some (ca.fullPoly.sub bx, bSub?.toArray)
    return none
  | none, none => return none

/-- Canonical polynomial index extraction for target address `a` against base `b` with element
stride `n` bytes:
* `.winner k proveAddrEq` with `wnf`-normalized `k : Nat` and lazy `Sym.Arith` certificate
  builder `proveAddrEq : GrindContextM (Option Expr)` proving `a = b + BitVec.ofNat 64 (n * k)`;
* `.blocked rem msg` when in the same bucket but misaligned (`rem > 0`) or negative-offset guard
  `neg ≤ pos` fails (never scans other buckets);
* `.notCandidate` when bases do not align. -/
private def focusIndex? (b a : Expr) (n : Nat) : FC.GrindContextM FocusIndexResult := do
  if b == a then
    return .winner (mkNatLit 0) (FC.withCtx (Option.some <$> mkEqRefl a))
  let some (diff, baseSubsts) ← alignAndDiff? b a | return .notCandidate
  match ← FC.withCtx (polyDivByStride diff n) with
  | .error rem =>
    let msg := m!"misaligned offset (residue {rem} mod {n}) for {a} relative to {b}"
    return .blocked rem msg
  | .ok (pos?, neg?) =>
    if pos?.isNone && neg?.isSome then
      return .notCandidate
    if let (some pos, some neg) := (pos?, neg?) then
      let leProp ← FC.withCtx (mkAppM ``LE.le #[neg, pos])
      if (← FC.discharge? leProp).isNone then
        return .blocked 0 m!"{leProp} (non-negative offset guard)"
    let kRaw ← FC.withCtx do
      match pos?, neg? with
      | none, none => pure (mkNatLit 0)
      | some pos, none => pure pos
      | none, some _ => pure (mkNatLit 0)
      | some pos, some neg => mkAppM ``HSub.hSub #[pos, neg]
    let (k, hkEq?) ← wnfExprOnSessionCached kRaw
    let proveAddrEq : FC.GrindContextM (Option Expr) := do
      let nE := mkNatLit n
      let addrRaw ← FC.withCtx do mkAppM ``HAdd.hAdd #[b, mkOfNat64 (← mkNatMul nE kRaw)]
      let some hRaw ← proveBv64RingWithSubst? a addrRaw baseSubsts | return none
      match hkEq? with
      | none => return some hRaw
      | some hkEq =>
        FC.withCtx do
          let fn ← withLocalDeclD `z (mkConst ``Nat) fun z => do
            mkLambdaFVars #[z] (← mkAppM ``HAdd.hAdd #[b, mkOfNat64 (← mkNatMul nE z)])
          let hCongr ← mkCongrArg fn hkEq
          let addrRhs ← mkAppM ``HAdd.hAdd #[b, mkOfNat64 (← mkNatMul nE k)]
          let pf ← mkExpectedTypeHint (← mkEqTrans hRaw hCongr) (← mkEq a addrRhs)
          FC.checkPf "canonAddrEq" pf (← mkEq a addrRhs)
          return some pf
    return .winner k proveAddrEq

/-- Canonical stride-1 offset extractor for `FC.Addr.offsetChecked?` when `framecalc.canonAddr`
is enabled. Never falls back to `(a - b).toNat`. -/
private def canonOffsetChecked? (b a : Expr) : FC.GrindContextM (Option Expr) := do
  match ← focusIndex? b a 1 with
  | .winner k _ => return some k
  | .blocked _ _ | .notCandidate => return none

/-- True iff source atom `src` can align with target atom `tgt` in the current E-graph
(checked by `Rules.pass2` after a same-bucket candidate is blocked, so E-graph-aliased bases are
still checked while unrelated buckets are skipped). -/
private def mayAlignEGraph? (src tgt : Expr) : FC.GrindContextM Bool := FC.withCtx do
  let some b := standardSpatialAddr? src | return false
  let some a ← targetAddr? tgt | return false
  return (← alignAndDiff? b a).isSome

initialize
  FC.addrDistinctHookRef.set distinct?
  FC.addrMayAliasBv64HookRef.set mayAliasBv64?
  FC.addrMayOwnHookRef.set mayOwn?
  FC.addrMayOwnAddrHookRef.set mayOwnAddr?
  FC.addrBaseBucketKeyHookRef.set baseBucketKey?
  FC.addrRingEqHookRef.set (fun a b useSolver => ringEq? a b useSolver)
  FC.addrMayAlignEGraphHookRef.set mayAlignEGraph?
  FC.Addr.canonOffsetCheckedHookRef.set canonOffsetChecked?
  FC.Addr.canonFocusIndexHookRef.set focusIndex?

end FC.AddrCanon
