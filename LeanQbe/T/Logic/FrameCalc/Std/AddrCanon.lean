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
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

namespace LeanQbe.T.FC.AddrCanon

/-! ## Universal `BitVec 64` Ring-Homomorphism Lemmas -/

public theorem bv64_setWidth_eq_ofNat_toNat {w : Nat} (x : BitVec w) :
    BitVec.setWidth 64 x = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

public theorem bv64_shiftLeft_nat_eq_mul (x : BitVec 64) (c : Nat) :
    x <<< c = x * BitVec.ofNat 64 (2 ^ c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mul_mod_mod]

public theorem bv64_shiftLeft_bv_eq_mul {w' : Nat} (x : BitVec 64) (y : BitVec w') :
    x <<< y = x * BitVec.ofNat 64 (2 ^ y.toNat) := by
  rw [BitVec.shiftLeft_eq', bv64_shiftLeft_nat_eq_mul]

public theorem bv64_ofNat_shiftLeft_nat (a c : Nat) :
    BitVec.ofNat 64 (a <<< c) = BitVec.ofNat 64 a * BitVec.ofNat 64 (2 ^ c) := by
  rw [Nat.shiftLeft_eq, BitVec.ofNat_mul]

public theorem bv64_ofNat_sub {a b : Nat} (h : b ≤ a) :
    BitVec.ofNat 64 (a - b) = BitVec.ofNat 64 a - BitVec.ofNat 64 b := by
  have ha : BitVec.ofNat 64 a = BitVec.ofNat 64 (a - b) + BitVec.ofNat 64 b := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel h]
  rw [ha, BitVec.add_sub_cancel]

public theorem bv64_ofNat_mod64 (a : Nat) :
    BitVec.ofNat 64 (a % 2 ^ 64) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]

public theorem bv64_ofNat_toNat (x : BitVec 64) :
    BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

public theorem bv64_ofInt_neg_ofNat (n : Nat) :
    BitVec.ofInt 64 (-(Int.ofNat n)) = -BitVec.ofNat 64 n := by
  rw [BitVec.ofInt_neg]
  exact congrArg Neg.neg (BitVec.ofInt_natCast 64 n)

public theorem bv_ushiftRight_zero {w : Nat} (x : BitVec w) : x >>> (0 : Nat) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_zero]

public theorem bv_ushiftRight_bv_eq_nat {w w' : Nat} (x : BitVec w) (y : BitVec w') (sh : Nat)
    (h : y.toNat = sh) : x >>> y = x >>> sh := by
  rw [BitVec.ushiftRight_eq', h]

public theorem bv64_ushiftRight_of_ge {x : BitVec 64} {sh : Nat} (h : 64 ≤ sh) :
    x >>> sh = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (0#64).toNat = 0 from rfl]
  have hpow : 2 ^ 64 ≤ 2 ^ sh := Nat.pow_le_pow_right Nat.zero_lt_two h
  exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le x.isLt hpow)

public theorem bv_setWidth_toNat_of_le {w1 w2 : Nat} (x : BitVec w1) (h : w1 ≤ w2) :
    (BitVec.setWidth w2 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth]
  have hpow : 2 ^ w1 ≤ 2 ^ w2 := Nat.pow_le_pow_right Nat.zero_lt_two h
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt hpow)

end LeanQbe.T.FC.AddrCanon

meta section

namespace FC.AddrCanon

open Lean Meta
open LeanQbe.T.FC
open LeanQbe.T.FC.AddrCanon
open FC.Addr (FocusIndexResult)

/-! ## Compact Zero-Specialization Helpers -/

@[noinline] private def argAt (e : Expr) (i : Nat) : Expr :=
  e.getArg! i

@[noinline] private def natLitEq (e : Expr) (n : Nat) : Bool :=
  match FC.natLit? e with | some v => v == n | none => false

@[noinline] private def evalNatEq (e : Expr) (n : Nat) : Bool :=
  match FC.Wnf.evalConstNat? e with | some v => v == n | none => false

@[noinline] private def twoPowEq (e : Expr) (n : Nat) : Bool :=
  match FC.Wnf.twoPowExp? e with | some v => v == n | none => false

@[noinline] private def instExpr (e : Expr) : MetaM Expr := do
  if !e.hasMVar then return e
  let (e', mctx') := Lean.instantiateMVarsCore (← getMCtx) e
  modify fun s => { s with mctx := mctx' }
  return e'

@[noinline] private def mkAcConst (s : String) : Expr :=
  mkConst (Name.mkStr5 "LeanQbe" "T" "FC" "AddrCanon" s)

@[noinline] private def mkSymNatLit (n : Nat) : Expr :=
  let raw := mkRawNatLit n
  mkApp3 (mkConst ``OfNat.ofNat [Level.zero]) (mkConst ``Nat) raw
    (mkApp (mkConst ``instOfNatNat) raw)

@[noinline] private def mkBv64Ty : Expr :=
  mkApp (mkConst ``BitVec) (mkSymNatLit 64)

@[noinline] private def mkOfNat64 (t : Expr) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkSymNatLit 64) t

@[noinline] private def mkToNat (w x : Expr) : Expr :=
  mkApp2 (mkConst ``BitVec.toNat) w x

@[noinline] private def mkHomBin (opNm instHNm : Name) (ty instVal a b : Expr) : Expr :=
  let inst := mkApp2 (mkConst instHNm [Level.zero]) ty instVal
  mkApp6 (mkConst opNm [Level.zero, Level.zero, Level.zero]) ty ty ty inst a b

@[noinline] private def mkBv64Add (a b : Expr) : Expr :=
  mkHomBin ``HAdd.hAdd ``instHAdd mkBv64Ty (mkApp (mkConst ``BitVec.instAdd) (mkSymNatLit 64)) a b

@[noinline] private def mkBv64Sub (a b : Expr) : Expr :=
  mkHomBin ``HSub.hSub ``instHSub mkBv64Ty (mkApp (mkConst ``BitVec.instSub) (mkSymNatLit 64)) a b

@[noinline] private def mkBv64Mul (a b : Expr) : Expr :=
  mkHomBin ``HMul.hMul ``instHMul mkBv64Ty (mkApp (mkConst ``BitVec.instMul) (mkSymNatLit 64)) a b

@[noinline] private def mkBv64Neg (a : Expr) : Expr :=
  mkApp3 (mkConst ``Neg.neg [Level.zero]) mkBv64Ty
    (mkApp (mkConst ``BitVec.instNeg) (mkSymNatLit 64)) a

@[noinline] private def mkNatAddE (a b : Expr) : Expr :=
  mkHomBin ``HAdd.hAdd ``instHAdd (mkConst ``Nat) (mkConst ``instAddNat) a b

@[noinline] private def mkNatSubE (a b : Expr) : Expr :=
  mkHomBin ``HSub.hSub ``instHSub (mkConst ``Nat) (mkConst ``instSubNat) a b

@[noinline] private def mkNatMulE (a b : Expr) : Expr :=
  mkHomBin ``HMul.hMul ``instHMul (mkConst ``Nat) (mkConst ``instMulNat) a b

@[noinline] private def mkNatPow2E (sh : Expr) : Expr :=
  let natTy := mkConst ``Nat
  let inst := mkApp3 (mkConst ``instHPow [Level.zero, Level.zero]) natTy natTy
    (mkApp2 (mkConst ``instPowNat [Level.zero]) natTy (mkConst ``instNatPowNat))
  mkApp6 (mkConst ``HPow.hPow [Level.zero, Level.zero, Level.zero])
    natTy natTy natTy inst (mkSymNatLit 2) sh

@[noinline] private def mkNatLeE (a b : Expr) : Expr :=
  mkApp4 (mkConst ``LE.le [Level.zero]) (mkConst ``Nat) (mkConst ``instLENat) a b

@[noinline] private def mkExpEq (pf lhs rhs : Expr) : MetaM Expr := do
  mkExpectedTypeHint pf (← mkEq lhs rhs)

private def arrFoldGo {α β : Type} (xs : Array α) (f : β → α → β) (i : Nat) (acc : β) :
    Nat → β
  | 0 => acc
  | rem + 1 =>
    if h : i < xs.size then arrFoldGo xs f (i + 1) (f acc xs[i]) rem else acc

@[noinline, nospecialize] private def arrFold {α β : Type} (xs : Array α) (init : β)
    (f : β → α → β) : β :=
  arrFoldGo xs f 0 init xs.size

private def arrAnyGo {α : Type} (xs : Array α) (p : α → Bool) (i : Nat) : Nat → Bool
  | 0 => false
  | rem + 1 =>
    if h : i < xs.size then
      if p xs[i] then true else arrAnyGo xs p (i + 1) rem
    else false

@[noinline, nospecialize] private def arrAny {α : Type} (xs : Array α) (p : α → Bool) : Bool :=
  arrAnyGo xs p 0 xs.size

private def arrFindSomeGo {α β : Type} (xs : Array α) (f : α → Option β) (i : Nat) :
    Nat → Option β
  | 0 => none
  | rem + 1 =>
    if h : i < xs.size then
      match f xs[i] with
      | some v => some v
      | none => arrFindSomeGo xs f (i + 1) rem
    else none

@[noinline, nospecialize] private def arrFindSome {α β : Type} (xs : Array α)
    (f : α → Option β) : Option β :=
  arrFindSomeGo xs f 0 xs.size

private def arrFoldGCGo {α β : Type} (xs : Array α) (f : β → α → FC.GrindContextM β)
    (i : Nat) (acc : β) : Nat → FC.GrindContextM β
  | 0 => return acc
  | rem + 1 =>
    if h : i < xs.size then do arrFoldGCGo xs f (i + 1) (← f acc xs[i]) rem else return acc

@[noinline, nospecialize] private def arrFoldGC {α β : Type} (xs : Array α) (init : β)
    (f : β → α → FC.GrindContextM β) : FC.GrindContextM β :=
  arrFoldGCGo xs f 0 init xs.size

private def insertSortedGo {α : Type} (lt : α → α → Bool) (x : α) (src : Array α) (i : Nat)
    (acc : Array α) (inserted : Bool) : Nat → Array α
  | 0 => if inserted then acc else acc.push x
  | rem + 1 =>
    if h : i < src.size then
      let y := src[i]
      if !inserted && lt x y then
        insertSortedGo lt x src (i + 1) ((acc.push x).push y) true rem
      else
        insertSortedGo lt x src (i + 1) (acc.push y) inserted rem
    else if inserted then acc else acc.push x

@[noinline, nospecialize] private def insertSortArr {α : Type} (lt : α → α → Bool)
    (xs : Array α) : Array α :=
  arrFold xs (Array.mkEmpty xs.size) fun acc x =>
    insertSortedGo lt x acc 0 (Array.mkEmpty (acc.size + 1)) false acc.size

/-! ## Polynomial Representation over `BitVec 64` Ring / `Nat` Preimages -/

/-- A monomial is a sorted product of atomic expressions (`BitVec 64` atoms or `Nat` preimages). -/
private abbrev Mono := Array Expr

/-- Linear combination `const + Σ coeffᵢ * monoᵢ` with exact `Int` coefficients. -/
private structure Poly where
  const : Int := 0
  terms : Array (Mono × Int) := #[]

private instance : Inhabited Poly := ⟨{}⟩

private def monoCompareGo (a b : Mono) (i : Nat) : Nat → Ordering
  | 0 => .eq
  | rem + 1 =>
    if h1 : i < a.size then
      if h2 : i < b.size then
        let ai := a[i]; let bi := b[i]
        if ai != bi then (if Expr.lt ai bi then .lt else .gt)
        else monoCompareGo a b (i + 1) rem
      else .gt
    else .eq

@[noinline] private def monoCompare (a b : Mono) : Ordering :=
  if a.size < b.size then .lt
  else if a.size > b.size then .gt
  else monoCompareGo a b 0 a.size

@[noinline] private def monoEq (a b : Mono) : Bool :=
  monoCompare a b == .eq

@[noinline] private def monoMul (a b : Mono) : Mono :=
  insertSortArr Expr.lt (a ++ b)

private def Poly.constOf (c : Int) : Poly := { const := c, terms := #[] }

private def Poly.atom (e : Expr) : Poly := { const := 0, terms := #[(#[e], 1)] }

private def polyAddTermGo (terms : Array (Mono × Int)) (m : Mono) (c : Int) (i : Nat) :
    Nat → Array (Mono × Int)
  | 0 => terms.push (m, c)
  | rem + 1 =>
    if h : i < terms.size then
      if monoEq terms[i].1 m then
        let c' := terms[i].2 + c
        if c' == 0 then terms.eraseIdx! i else terms.set i (m, c')
      else polyAddTermGo terms m c (i + 1) rem
    else terms.push (m, c)

@[noinline] private def Poly.addTerm (p : Poly) (m : Mono) (c : Int) : Poly :=
  if c == 0 then p
  else if m.isEmpty then { p with const := p.const + c }
  else { p with terms := polyAddTermGo p.terms m c 0 p.terms.size }

@[noinline] private def Poly.add (p q : Poly) : Poly :=
  arrFold q.terms { p with const := p.const + q.const } fun acc (m, c) => acc.addTerm m c

@[noinline] private def Poly.scale (k : Int) (p : Poly) : Poly :=
  if k == 0 then {}
  else
    { const := k * p.const
      terms := arrFold p.terms (Array.mkEmpty p.terms.size) fun a (m, c) => a.push (m, k * c) }

@[noinline] private def Poly.sub (p q : Poly) : Poly :=
  p.add (q.scale (-1))

@[noinline] private def Poly.mul (p q : Poly) : Poly :=
  let out := Poly.constOf (p.const * q.const)
  let out := if p.const != 0 then
      arrFold q.terms out fun acc (mq, cq) => acc.addTerm mq (p.const * cq)
    else out
  let out := if q.const != 0 then
      arrFold p.terms out fun acc (mp, cp) => acc.addTerm mp (cp * q.const)
    else out
  arrFold p.terms out fun acc (mp, cp) =>
    arrFold q.terms acc fun acc2 (mq, cq) => acc2.addTerm (monoMul mp mq) (cp * cq)

/-- Canonical signed representative modulo `2^64` in `[-2^63, 2^63)`. -/
@[noinline] private def signedMod64 (c : Int) : Int :=
  let m : Int := Int.ofNat (2 ^ 64)
  let half : Int := Int.ofNat (2 ^ 63)
  let r := c % m
  if r ≥ half then r - m else r

/-- True iff `p` reduces modulo `2^64` to a non-zero constant (all monomial coefficients are `0`
mod `2^64` and `const % 2^64 ≠ 0`). -/
@[noinline] private def Poly.isNonZeroConstMod64 (p : Poly) : Bool :=
  signedMod64 p.const != 0 &&
    !arrAny p.terms fun (_, c) => signedMod64 c != 0

@[noinline] private def evalBvShiftAmt? (tyRhs rhs : Expr) : Option Nat :=
  let tyRhs := tyRhs.consumeMData
  if tyRhs.isConstOf ``Nat then
    FC.Wnf.evalConstNat? rhs
  else if tyRhs.isAppOfArity ``BitVec 1 then
    FC.Wnf.evalConstNat? (mkToNat tyRhs.appArg! rhs)
  else none

@[noinline] private def mkBvShiftRightNatE (wE lhs : Expr) (sh : Nat) : Expr :=
  let bvTy := mkApp (mkConst ``BitVec) wE
  let inst := mkApp (mkConst ``BitVec.instHShiftRightNat) wE
  mkApp6 (mkConst ``HShiftRight.hShiftRight [Level.zero, Level.zero, Level.zero])
    bvTy (mkConst ``Nat) bvTy inst lhs (mkSymNatLit sh)

@[noinline] private def mkBvShiftRightNat (w : Nat) (lhs : Expr) (sh : Nat) : Expr :=
  mkBvShiftRightNatE (mkSymNatLit w) lhs sh

@[noinline] private def liftNatPolyToBv64 (p : Poly) : Poly :=
  { const := p.const
    terms := arrFold p.terms (Array.mkEmpty p.terms.size) fun a (m, c) =>
      a.push (arrFold m (Array.mkEmpty m.size) (fun b e => b.push (mkOfNat64 e)), c) }

@[noinline] private def natBinArgs? (hNm rawNm : Name) (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity hNm 6 && (argAt e 0).isConstOf ``Nat then
    some (argAt e 4, argAt e 5)
  else if e.isAppOfArity rawNm 2 then
    some (argAt e 0, argAt e 1)
  else none

private def reifyNatPolyGo : Nat → Expr → Poly
  | 0, e0 => Poly.atom e0.consumeMData
  | fuel + 1, e0 =>
    let e := e0.consumeMData
    if let some n := FC.Wnf.evalConstNat? e then
      Poly.constOf (Int.ofNat n)
    else if let some (a, b) := natBinArgs? ``HAdd.hAdd ``Nat.add e then
      (reifyNatPolyGo fuel a).add (reifyNatPolyGo fuel b)
    else if let some (a, b) := natBinArgs? ``HMul.hMul ``Nat.mul e then
      (reifyNatPolyGo fuel a).mul (reifyNatPolyGo fuel b)
    else if e.isAppOfArity ``HShiftLeft.hShiftLeft 6 && (argAt e 0).isConstOf ``Nat then
      match FC.Wnf.evalConstNat? (argAt e 5) with
      | some sh =>
        if sh < 64 then (reifyNatPolyGo fuel (argAt e 4)).scale (Int.ofNat (2 ^ sh))
        else Poly.atom e
      | none => Poly.atom e
    else if let some (a, b) := natBinArgs? ``HShiftRight.hShiftRight ``Nat.shiftRight e then
      if evalNatEq b 0 then reifyNatPolyGo fuel a else Poly.atom e
    else if e.isAppOfArity ``BitVec.toNat 2 then
      let wE := argAt e 0
      let arg := (argAt e 1).consumeMData
      if arg.isAppOfArity ``BitVec.setWidth 3 || arg.isAppOfArity ``BitVec.zeroExtend 3 then
        match FC.Wnf.evalConstNat? (argAt arg 0), FC.Wnf.evalConstNat? wE with
        | some w1, some w2 =>
          if w1 ≤ w2 then reifyNatPolyGo fuel (mkToNat (mkSymNatLit w1) (argAt arg 2))
          else Poly.atom e
        | _, _ => Poly.atom e
      else if arg.isAppOfArity ``HShiftRight.hShiftRight 6 && argAt arg 0 == argAt arg 2 then
        match FC.Wnf.evalConstNat? wE, evalBvShiftAmt? (argAt arg 1) (argAt arg 5) with
        | some w, some 0 => reifyNatPolyGo fuel (mkToNat (mkSymNatLit w) (argAt arg 4))
        | some w, some sh =>
          if w == 64 && sh ≥ 64 then Poly.constOf 0
          else Poly.atom (mkToNat (mkSymNatLit w) (mkBvShiftRightNat w (argAt arg 4) sh))
        | some _, none => Poly.atom (mkToNat wE arg)
        | _, _ => Poly.atom e
      else Poly.atom e
    else Poly.atom e

@[noinline] private def reifyNatPoly (e : Expr) : Poly :=
  reifyNatPolyGo 128 e

@[noinline] private def isBv64Type (ty : Expr) : Bool :=
  let ty := ty.consumeMData
  ty.isAppOfArity ``BitVec 1 && natLitEq ty.appArg! 64

@[noinline] private def isBv64BinApp (e : Expr) (nm : Name) : Bool :=
  e.isAppOfArity nm 6 && isBv64Type (argAt e 0) &&
    isBv64Type (argAt e 1) && isBv64Type (argAt e 2)

@[noinline] private def isOfNat64 (e : Expr) : Bool :=
  e.isAppOfArity ``BitVec.ofNat 2 && natLitEq (argAt e 0) 64

@[noinline] private def isOfInt64 (e : Expr) : Bool :=
  e.isAppOfArity ``BitVec.ofInt 2 && natLitEq (argAt e 0) 64

private def peelBv64ExactGo : Nat → Expr → Expr
  | 0, e0 => e0.consumeMData
  | fuel + 1, e0 =>
    let e := e0.consumeMData
    if e.isAppOfArity ``BitVec.setWidth 3 &&
        natLitEq (argAt e 0) 64 && natLitEq (argAt e 1) 64 then
      peelBv64ExactGo fuel (argAt e 2)
    else if e.isAppOfArity ``BitVec.extractLsb' 4 &&
        natLitEq (argAt e 0) 64 && natLitEq (argAt e 1) 0 && natLitEq (argAt e 2) 64 then
      peelBv64ExactGo fuel (argAt e 3)
    else if isOfNat64 e then
      let t := (argAt e 1).consumeMData
      let t := if t.isAppOfArity ``HShiftRight.hShiftRight 6 &&
          (argAt t 0).isConstOf ``Nat && natLitEq (argAt t 5) 0 then
        (argAt t 4).consumeMData else t
      if t.isAppOfArity ``BitVec.toNat 2 && natLitEq (argAt t 0) 64 then
        peelBv64ExactGo fuel (argAt t 1)
      else e
    else if e.isAppOfArity ``Prod.fst 3 && (argAt e 2).consumeMData.isAppOfArity ``Prod.mk 4 then
      peelBv64ExactGo fuel (argAt (argAt e 2).consumeMData 2)
    else e

@[noinline] private def peelBv64Exact (e : Expr) : Expr :=
  peelBv64ExactGo 64 e

private def intSum64Go : Nat → Expr → Option (Expr × Int)
  | 0, _ => none
  | fuel + 1, t0 =>
    let t := t0.consumeMData
    if t.isAppOfArity ``BitVec.toInt 2 && natLitEq (argAt t 0) 64 then
      some (argAt t 1, 0)
    else if t.isAppOfArity ``HAdd.hAdd 6 && (argAt t 0).isConstOf ``Int &&
        (argAt t 1).isConstOf ``Int && (argAt t 2).isConstOf ``Int then
      match FC.Addr.intLit? (argAt t 5), intSum64Go fuel (argAt t 4) with
      | some c, some (x, d) => some (x, c + d)
      | _, _ =>
        match FC.Addr.intLit? (argAt t 4), intSum64Go fuel (argAt t 5) with
        | some c, some (x, d) => some (x, c + d)
        | _, _ => none
    else none

private def reifyBv64PolyGo : Nat → Expr → Poly
  | 0, e0 => Poly.atom (peelBv64Exact e0)
  | fuel + 1, e0 =>
    let e := peelBv64Exact e0
    if let some n := FC.natLit? e then
      Poly.constOf (Int.ofNat n)
    else if isOfNat64 e then
      let t := (argAt e 1).consumeMData
      let t := if t.isAppOfArity ``HMod.hMod 6 && (argAt t 0).isConstOf ``Nat &&
          twoPowEq (argAt t 5) 64 then argAt t 4 else t
      liftNatPolyToBv64 (reifyNatPoly t)
    else if isOfInt64 e then
      match intSum64Go 64 (argAt e 1) with
      | some (x, c) => (reifyBv64PolyGo fuel x).add (Poly.constOf c)
      | none =>
        match FC.Addr.intLit? (argAt e 1) with
        | some c => Poly.constOf c
        | none => Poly.atom e
    else if (e.isAppOfArity ``BitVec.setWidth 3 || e.isAppOfArity ``BitVec.zeroExtend 3) &&
        natLitEq (argAt e 1) 64 then
      let wE := argAt e 0; let y := argAt e 2
      match FC.Wnf.evalConstNat? wE with
      | some w =>
        if w == 64 then reifyBv64PolyGo fuel y
        else if w < 64 then liftNatPolyToBv64 (reifyNatPoly (mkToNat wE y))
        else Poly.atom e
      | none => Poly.atom e
    else if isBv64BinApp e ``HAdd.hAdd then
      (reifyBv64PolyGo fuel (argAt e 4)).add (reifyBv64PolyGo fuel (argAt e 5))
    else if isBv64BinApp e ``HSub.hSub then
      (reifyBv64PolyGo fuel (argAt e 4)).sub (reifyBv64PolyGo fuel (argAt e 5))
    else if e.isAppOfArity ``Neg.neg 3 && isBv64Type (argAt e 0) then
      (reifyBv64PolyGo fuel (argAt e 2)).scale (-1)
    else if isBv64BinApp e ``HMul.hMul then
      (reifyBv64PolyGo fuel (argAt e 4)).mul (reifyBv64PolyGo fuel (argAt e 5))
    else if e.isAppOfArity ``HShiftLeft.hShiftLeft 6 && isBv64Type (argAt e 0) &&
        isBv64Type (argAt e 2) then
      match evalBvShiftAmt? (argAt e 1) (argAt e 5) with
      | some sh =>
        if sh < 64 then (reifyBv64PolyGo fuel (argAt e 4)).scale (Int.ofNat (2 ^ sh))
        else Poly.atom e
      | none => Poly.atom e
    else if e.isAppOfArity ``HShiftRight.hShiftRight 6 && isBv64Type (argAt e 0) &&
        isBv64Type (argAt e 2) then
      let lhs := argAt e 4
      match evalBvShiftAmt? (argAt e 1) (argAt e 5) with
      | some 0 => reifyBv64PolyGo fuel lhs
      | some sh =>
        if sh ≥ 64 then Poly.constOf 0
        else Poly.atom (mkOfNat64 (mkToNat (mkSymNatLit 64) (mkBvShiftRightNat 64 lhs sh)))
      | none => Poly.atom (mkOfNat64 (mkToNat (mkSymNatLit 64) e))
    else Poly.atom e

@[noinline] private def reifyBv64Poly (e : Expr) : Poly :=
  reifyBv64PolyGo 128 e

@[noinline] private def atomToNatPreimage (a : Expr) : Expr :=
  if isOfNat64 a then argAt a 1 else mkToNat (mkSymNatLit 64) a

@[noinline] private def monoToNatExpr (m : Mono) : Expr :=
  if h : 0 < m.size then
    arrFold (m.extract 1 m.size) (atomToNatPreimage m[0]) fun acc a =>
      mkNatMulE acc (atomToNatPreimage a)
  else mkNatLit 1

private def polyDivTermsGo (sortedTerms : Array (Mono × Int)) (nI : Int) (i : Nat)
    (posParts negParts : Array Expr) :
    Nat → Except Nat (Array Expr × Array Expr)
  | 0 => .ok (posParts, negParts)
  | rem + 1 =>
    if h : i < sortedTerms.size then
      let (m, cRaw) := sortedTerms[i]
      let c := signedMod64 cRaw
      if c == 0 then polyDivTermsGo sortedTerms nI (i + 1) posParts negParts rem
      else if c % nI != 0 then .error (c % nI).toNat
      else
        let q := c / nI
        let mE := monoToNatExpr m
        let mag := if q > 0 then q.toNat else (-q).toNat
        let tE := if mag == 1 then mE else mkNatMulE (mkNatLit mag) mE
        if q > 0 then
          polyDivTermsGo sortedTerms nI (i + 1) (posParts.push tE) negParts rem
        else if q < 0 then
          polyDivTermsGo sortedTerms nI (i + 1) posParts (negParts.push tE) rem
        else
          polyDivTermsGo sortedTerms nI (i + 1) posParts negParts rem
    else .ok (posParts, negParts)

@[noinline] private def sumNatParts (parts : Array Expr) : Option Expr :=
  if h : 0 < parts.size then
    some (arrFold (parts.extract 1 parts.size) parts[0] mkNatAddE)
  else none

/-- Build `(pos?, neg?)` parts of a `Poly` after dividing each coefficient by stride `n`.
Returns `.error rem` if any coefficient has non-zero residue modulo `n`. -/
@[noinline] private def polyDivByStride (p : Poly) (n : Nat) :
    Except Nat (Option Expr × Option Expr) :=
  let nI : Int := Int.ofNat n
  let c0 := signedMod64 p.const
  if c0 % nI != 0 then .error (c0 % nI).toNat
  else
    let q0 := c0 / nI
    let sortedTerms := insertSortArr (fun a b => monoCompare a.1 b.1 == .lt) p.terms
    match polyDivTermsGo sortedTerms nI 0 #[] #[] sortedTerms.size with
    | .error r => .error r
    | .ok (posParts, negParts) =>
      let posParts := if q0 > 0 then posParts.push (mkNatLit q0.toNat) else posParts
      let negParts := if q0 < 0 then negParts.push (mkNatLit (-q0).toNat) else negParts
      .ok (sumNatParts posParts, sumNatParts negParts)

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

private initialize canonCacheRef : IO.Ref (Array (Option (Expr × CanonAddr))) ← IO.mkRef #[]

initialize registerAddrCacheClearer (canonCacheRef.set #[])

@[noinline] private def canonCacheGet? (e : Expr) : IO (Option CanonAddr) := do
  let arr ← canonCacheRef.get
  let slot := e.hash.toNat &&& 4095
  if h : slot < arr.size then
    match arr[slot] with
    | some (k, v) => return if k == e then some v else none
    | none => return none
  return none

@[noinline] private def canonCachePut (e : Expr) (ca : CanonAddr) : IO Unit :=
  canonCacheRef.modify fun arr =>
    let arr := if arr.size == 4096 then arr else Array.replicate 4096 none
    let slot := e.hash.toNat &&& 4095
    if h : slot < arr.size then arr.set slot (some (e, ca)) else arr

@[noinline] private def pushUniqueFVars (acc : Array FVarId) (e : Expr) : Array FVarId :=
  let fvs := (collectFVars {} e).fvarIds
  arrFold fvs acc fun a fv => if arrAny a (· == fv) then a else a.push fv

@[noinline] private def Poly.unitBaseAtoms (p : Poly) : Array Expr :=
  arrFold p.terms #[] fun acc (m, c) =>
    if signedMod64 c == 1 && m.size == 1 then
      if h : 0 < m.size then
        if !(m[0].isAppOfArity ``BitVec.ofNat 2) then acc.push m[0] else acc
      else acc
    else acc

@[noinline] private def computeCanonAddr (e : Expr) : CanonAddr :=
  let fullPoly := reifyBv64Poly e
  let altBases := fullPoly.unitBaseAtoms
  let base? := altBases[0]?
  let poly := match base? with
    | some b => fullPoly.addTerm #[b] (-1)
    | none => fullPoly
  let isConst := altBases.isEmpty && !e.hasFVar
  let isFallback := altBases.isEmpty && e.hasFVar
  let fvars :=
    if !altBases.isEmpty then
      arrFold altBases #[] pushUniqueFVars
    else if e.hasFVar then
      (collectFVars {} e).fvarIds
    else #[]
  { base?, altBases, poly, fullPoly, fvars, isConst, isFallback }

/-- Reify `e` into `CanonAddr`, caching pure syntax by `Expr` across the `sym =>` run. -/
@[noinline] private def canonAddr (e0 : Expr) : MetaM CanonAddr := do
  let e ← zetaReduce (← instExpr e0)
  if !e.hasExprMVar && !e.hasLooseBVars then
    if let some ca ← canonCacheGet? e then
      return ca
    let ca := computeCanonAddr e
    canonCachePut e ca
    return ca
  return computeCanonAddr e

/-! ## Per-Epoch E-Graph Root and Literal-Pinned Index -/

private initialize egraphBaseCacheRef :
    IO.Ref (MVarId × Nat × Array (Option (Expr × Option Expr × Bool))) ←
  IO.mkRef (⟨.anonymous⟩, 0, #[])

initialize registerAddrCacheClearer (egraphBaseCacheRef.set (⟨.anonymous⟩, 0, #[]))

@[noinline] private def egCacheLookup (arr : Array (Option (Expr × Option Expr × Bool)))
    (e : Expr) : Option (Option Expr × Bool) :=
  let slot := e.hash.toNat &&& 1023
  if h : slot < arr.size then
    match arr[slot] with
    | some (k, r?, pin) => if k == e then some (r?, pin) else none
    | none => none
  else none

@[noinline] private def egCacheStore (arr : Array (Option (Expr × Option Expr × Bool)))
    (e : Expr) (info : Option Expr × Bool) : Array (Option (Expr × Option Expr × Bool)) :=
  let arr := if arr.size == 1024 then arr else Array.replicate 1024 none
  let slot := e.hash.toNat &&& 1023
  if h : slot < arr.size then arr.set slot (some (e, info.1, info.2)) else arr

private def queryEGraphOne (e : Expr) : Meta.Grind.GoalM (Option Expr × Bool) := do
  let some k ← FC.FastPropBv.findKey? e | return (none, false)
  let root ← Meta.Grind.getRoot k
  let nodes ← FC.FastPropBv.collectEqcNodes k 64
  return (some root, arrAny nodes fun n => (FC.natLit? n).isSome)

private def queryEGraphMissingGo (missing : Array Expr) (i : Nat)
    (out : Array (Option Expr × Bool)) : Nat → Meta.Grind.GoalM (Array (Option Expr × Bool))
  | 0 => return out
  | rem + 1 =>
    if h : i < missing.size then do
      let info ← queryEGraphOne missing[i]
      queryEGraphMissingGo missing (i + 1) (out.push info) rem
    else return out

private def storeEGraphInfosGo (missing : Array Expr) (infos : Array (Option Expr × Bool))
    (i : Nat) (arr : Array (Option (Expr × Option Expr × Bool))) :
    Nat → Array (Option (Expr × Option Expr × Bool))
  | 0 => arr
  | rem + 1 =>
    if h1 : i < missing.size then
      if h2 : i < infos.size then
        storeEGraphInfosGo missing infos (i + 1) (egCacheStore arr missing[i] infos[i]) rem
      else arr
    else arr

/-- Read-only batched lookup of `(root?, isPinnedLit)` in `egoal` for `es`, cached per epoch. -/
@[noinline] private def queryEGraphBaseInfo (es : Array Expr) :
    FC.GrindContextM (Array (Option Expr × Bool)) := do
  if es.isEmpty then return #[]
  FC.ensureCompsSeeded
  let s ← get
  let mid := s.egoal.mvarId
  let ep := s.egEpoch
  let (cMid, cEp, cArr) ← egraphBaseCacheRef.get
  let mut arr := if cMid == mid && cEp == ep then cArr else #[]
  let missing := arrFold es #[] fun acc e =>
    if (egCacheLookup arr e).isSome || arrAny acc (· == e) then acc else acc.push e
  if !missing.isEmpty && s.pendingDecls?.isNone then
    let (infos, _) ← Lean.Elab.Tactic.Grind.liftGrindM <| Meta.Grind.GoalM.run s.egoal <|
      queryEGraphMissingGo missing 0 (Array.mkEmpty missing.size) missing.size
    arr := storeEGraphInfosGo missing infos 0 arr missing.size
    let s2 ← get
    if s2.egEpoch == ep then
      egraphBaseCacheRef.set (mid, ep, arr)
  return arrFold es (Array.mkEmpty es.size) fun acc e =>
    acc.push ((egCacheLookup arr e).getD (none, false))

@[noinline] private def isBv64Expr (e : Expr) : MetaM Bool := do
  return isBv64Type (← whnfR (← inferType e))

@[noinline, nospecialize] private def withFCCtx {α : Type} (x : FC.GrindContextM α) :
    FC.GrindContextM α :=
  FC.withCtx x

@[noinline] private def isPruneEnabled : FC.GrindContextM Bool := do
  return framecalc.addr.prune.get (← getOptions)

@[noinline] private def getBv64CanonPair? (a b : Expr) :
    MetaM (Option (CanonAddr × CanonAddr)) := do
  unless ← isBv64Expr a do return none
  unless ← isBv64Expr b do return none
  return some (← canonAddr a, ← canonAddr b)

@[noinline] private def sameEGraphBasePair (ba bb : Expr) : FC.GrindContextM Bool := do
  let infos ← queryEGraphBaseInfo #[ba, bb]
  let ra? := match infos[0]? with | some (r?, _) => r? | none => none
  let rb? := match infos[1]? with | some (r?, _) => r? | none => none
  return ra?.isSome && ra? == rb?

/-! ## Exact Polynomial Distinctness (`distinct?`) -/

@[noinline] private def bumpDistinctReject : FC.GrindContextM Bool := do
  FC.recordAddrStat fun st => { st with distinctRejects := st.distinctRejects + 1 }
  return true

/-- Exact disequality filter for `BitVec 64` expressions: returns `true` only when `a ≠ b` holds
for all values in the current session (syntactic `fullPoly(a) - fullPoly(b)` is a non-zero constant
mod `2^64`, or `a` and `b` share an E-graph base root and `poly(a) - poly(b)` is a non-zero
constant mod `2^64`). Never used as a proof; rejecting a candidate loses no completeness. -/
@[noinline] private def distinct? (a b : Expr) : FC.GrindContextM Bool := do
  if a == b || a.hasExprMVar || b.hasExprMVar then return false
  let some (ca, cb) ← withFCCtx (getBv64CanonPair? a b) | return false
  if (ca.fullPoly.sub cb.fullPoly).isNonZeroConstMod64 then
    return ← bumpDistinctReject
  if (← get).pendingDecls?.isNone then
    if let (some ba, some bb) := (ca.base?, cb.base?) then
      if ba != bb then
        if ← sameEGraphBasePair ba bb then
          if (ca.poly.sub cb.poly).isNonZeroConstMod64 then
            return ← bumpDistinctReject
  return false

/-! ## Base Bucketing and Tier 3 Relevance Gate (`mayOwnAddr?`, `mayOwn?`, `mayAliasBv64?`) -/

private def scanRootsAGo (infos : Array (Option Expr × Bool)) (i : Nat)
    (anyPin : Bool) (roots : Array Expr) : Nat → Bool × Array Expr
  | 0 => (anyPin, roots)
  | rem + 1 =>
    if h : i < infos.size then
      let (r?, pin) := infos[i]
      let roots' := match r? with | some r => roots.push r | none => roots
      scanRootsAGo infos (i + 1) (anyPin || pin) roots' rem
    else (anyPin, roots)

private def scanRootsBGo (infos : Array (Option Expr × Bool)) (rootsA : Array Expr)
    (i : Nat) (anyPinB : Bool) : Nat → Bool × Bool
  | 0 => (false, anyPinB)
  | rem + 1 =>
    if h : i < infos.size then
      let (r?, pin) := infos[i]
      match r? with
      | some r =>
        if arrAny rootsA (· == r) then (true, true)
        else scanRootsBGo infos rootsA (i + 1) (anyPinB || pin) rem
      | none => scanRootsBGo infos rootsA (i + 1) (anyPinB || pin) rem
    else (false, anyPinB)

@[noinline] private def shareBaseRoot (ca cb : CanonAddr) : FC.GrindContextM (Bool × Bool) := do
  if ca.isConst && cb.isConst then return (true, true)
  if arrAny ca.altBases (fun ba => arrAny cb.altBases (· == ba)) then return (true, true)
  let bases := ca.altBases ++ cb.altBases
  if bases.isEmpty then return (false, false)
  let infos ← queryEGraphBaseInfo bases
  let nA := ca.altBases.size
  let (anyPinA, rootsA) := scanRootsAGo infos 0 ca.isConst #[] nA
  let (hit, anyPinB) := scanRootsBGo infos rootsA nA cb.isConst cb.altBases.size
  if hit then return (true, true)
  return (false, anyPinA && anyPinB)

@[noinline] private def reduceRecProjBase (b : Expr) : MetaM Expr := do
  match ← FC.reduceRecordProjChainProof? b (unfoldLets := true) with
  | some (x, _) => return x
  | none => return b

@[noinline] private def checkBaseOwnership (cb ca : CanonAddr) : FC.GrindContextM Bool := do
  let (sameRoot, bothPinned) ← shareBaseRoot cb ca
  if sameRoot || bothPinned then return true
  return (← get).comps.sameComponent cb.fvars ca.fvars

@[noinline] private def sameRecordProjBase? (bBase aBase : Expr) : MetaM Bool := do
  let env ← getEnv
  if (FC.recordProjView? env bBase).isSome || (FC.recordProjView? env aBase).isSome then
    return (← reduceRecProjBase bBase) == (← reduceRecProjBase aBase)
  return false

/-- Tier 1 bucket + Tier 3 relevance check for whether a region/array at `b` can own `a`, or
whether `a` and `b` can alias via context facts (`proveArgEq?`).
Respects `framecalc.addr.prune`. -/
@[noinline] private def mayOwnAddr? (b a : Expr) : FC.GrindContextM Bool := do
  unless ← isPruneEnabled do return true
  if b == a || b.hasExprMVar || a.hasExprMVar then return true
  let (cb, ca) ← withFCCtx do return (← canonAddr b, ← canonAddr a)
  FC.ensureCompsSeeded
  if ← checkBaseOwnership cb ca then return true
  if (← get).pendingDecls?.isSome then
    FC.ensureInternalised
    if ← checkBaseOwnership cb ca then return true
  if let (some bBase, some aBase) := (cb.base?, ca.base?) then
    return ← withFCCtx (sameRecordProjBase? bBase aBase)
  return false

/-- Relevance gate for `proveArgEq?` on `BitVec 64`: like `mayOwnAddr?`, plus if one side is a
closed constant (`isConst`) we allow the solver (handles e.g. `x < 1 → x.setWidth 64 = 0#64`),
and if `distinct? a b` holds we reject immediately. -/
@[noinline] private def mayAliasBv64? (a b : Expr) : FC.GrindContextM Bool := do
  unless ← isPruneEnabled do return true
  if a == b || a.hasExprMVar || b.hasExprMVar then return true
  if ← distinct? a b then return false
  let (ca, cb) ← withFCCtx do return (← canonAddr a, ← canonAddr b)
  if ca.isConst || cb.isConst then return true
  mayOwnAddr? a b

/-- Extract the primary `BitVec 64` address argument of a standard spatial predicate atom, if
the predicate's ownership footprint is anchored at that address. -/
@[noinline] private def standardSpatialAddr? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``LeanQbe.T.bytes 2 || e.isAppOfArity ``LeanQbe.T.region 2 ||
      e.isAppOfArity ``LeanQbe.T.cell64 2 || e.isAppOfArity ``LeanQbe.T.array64 2 then
    some (argAt e 0)
  else if e.isAppOfArity ``LeanQbe.T.cell 3 || e.isAppOfArity ``LeanQbe.T.array 3 then
    some (argAt e 1)
  else none

private def findBv64ArgGo (args : Array Expr) (i : Nat) : Nat → MetaM (Option Expr)
  | 0 => return none
  | rem + 1 =>
    if h : i < args.size then do
      let arg := args[i]
      if !arg.hasExprMVar then
        if ← isBv64Expr arg then return some arg
      findBv64ArgGo args (i + 1) rem
    else return none

/-- Extract a `BitVec 64` address argument from a target atom (standard spatial predicates, or
first non-mvar `BitVec 64` argument). -/
@[noinline] private def targetAddr? (t : Expr) : MetaM (Option Expr) := do
  if let some a := standardSpatialAddr? t then return some a
  if t.isAppOfArity ``Eq 3 then
    let lhs := argAt t 1
    if lhs.isAppOfArity ``List.At 2 then return some (argAt lhs 1)
  let args := t.getAppArgs
  findBv64ArgGo args 0 args.size

/-- True iff source atom `src` (from a standard spatial predicate) may own/produce target atom
`tgt`. Non-standard source predicates conservatively return `true` so custom struct unfoldings are
never pruned. -/
@[noinline] private def mayOwn? (src tgt : Expr) : FC.GrindContextM Bool := do
  unless ← isPruneEnabled do return true
  let some b := standardSpatialAddr? src | return true
  let some a ← withFCCtx (targetAddr? tgt) | return true
  mayOwnAddr? b a

/-- Return the canonical E-graph base root key for `b` (for bucketing source atoms in
`Bytes.bytesMerge`). -/
@[noinline] private def baseBucketKey? (b : Expr) : FC.GrindContextM (Option Expr) := do
  if b.hasExprMVar then return none
  let cb ← withFCCtx (canonAddr b)
  let some base := cb.base? | return none
  let infos ← queryEGraphBaseInfo #[base]
  return match infos[0]? with | some (r?, _) => r? | none => none

/-! ## Reflective `Sym.Arith` Proofs (`ringEq?`) -/

@[noinline] private def Poly.isZeroMod64 (p : Poly) : Bool :=
  signedMod64 p.const == 0 && !arrAny p.terms fun (_, c) => signedMod64 c != 0

@[noinline] private def mkBv64OfNatLit (n : Nat) : Expr :=
  let w := mkSymNatLit 64
  let nLit := mkRawNatLit n
  mkApp3 (mkConst ``OfNat.ofNat [Level.zero]) mkBv64Ty nLit
    (mkApp2 (mkConst ``BitVec.instOfNat) w nLit)

@[noinline] private def mkBv64EqRefl (e : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) mkBv64Ty e

private def natSubArgs? (e : Expr) : Option (Expr × Expr) :=
  natBinArgs? ``HSub.hSub ``Nat.sub e

private def collectNatSubWorkGo :
    Nat → Array (Bool × Expr) → Array (Option (Bool × Expr)) → Array (Expr × Expr) →
    Array (Expr × Expr)
  | 0, _, _, acc => acc
  | fuel + 1, stk, vis, acc =>
    if h : 0 < stk.size then
      let (inOfNat, e) := stk[stk.size - 1]
      let stk := stk.pop
      let s := e.consumeMData
      let slot := (s.hash.toNat * 2 + if inOfNat then 1 else 0) &&& 2047
      let seen := if hv : slot < vis.size then
          match vis[slot] with
          | some (b, prev) => b == inOfNat && prev == s
          | none => false
        else false
      if seen then
        collectNatSubWorkGo fuel stk vis acc
      else
        let vis := if hv : slot < vis.size then vis.set slot (some (inOfNat, s)) else vis
        let (inOfNat', acc) :=
          if inOfNat then
            match natSubArgs? s with
            | some (a, b) =>
              let hasPair := arrAny acc fun p => p.1 == a && p.2 == b
              (true, if hasPair then acc else acc.push (a, b))
            | none => (true, acc)
          else if isOfNat64 s then (true, acc)
          else (false, acc)
        let stk :=
          if !inOfNat && inOfNat' then stk.push (true, argAt s 1)
          else match s with
            | .app f a => (stk.push (inOfNat', f)).push (inOfNat', a)
            | .lam _ d b _ | .forallE _ d b _ => (stk.push (inOfNat', d)).push (inOfNat', b)
            | .letE _ t v b _ => ((stk.push (inOfNat', t)).push (inOfNat', v)).push (inOfNat', b)
            | .proj _ _ a => stk.push (inOfNat', a)
            | _ => stk
        collectNatSubWorkGo fuel stk vis acc
    else acc

@[noinline] private def collectNatSubPairs (es : Array Expr) : Array (Expr × Expr) :=
  let initStk := arrFold es (Array.mkEmpty es.size) fun stk r => stk.push (false, r)
  collectNatSubWorkGo 65536 initStk (Array.replicate 2048 none) #[]

private abbrev SubProofList := Array (Expr × Expr × Expr)

@[noinline] private def lookupSubProof? (ps : SubProofList) (a b : Expr) : Option Expr :=
  arrFindSome ps fun (x, y, pf) => if x == a && y == b then some pf else none

@[noinline] private def lookupBaseSubst? (ss : Array (Expr × Expr × Expr)) (e : Expr) :
    Option (Expr × Expr) :=
  arrFindSome ss fun (b, s, h) => if b == e then some (s, h) else none

@[noinline] private def dischargeNatSubPairs (pairs : Array (Expr × Expr)) (useSolver : Bool) :
    FC.GrindContextM SubProofList :=
  arrFoldGC pairs #[] fun out (a, b) => do
    let leProp := mkNatLeE b a
    let pf? ←
      if useSolver then FC.discharge? leProp
      else if let some pf := (← get).memo[leProp]? then pure (some pf)
      else if (← get).cfg.fastProp then
        match ← FC.FastProp.fastProp? (← get).egoal leProp with
        | some (true, pf) => pure (some pf)
        | _ => pure none
      else pure none
    match pf? with
    | some pf => return out.push (a, b, pf)
    | none => return out

private abbrev Bv64Rewrite := Option (Expr × Expr × Bool)

@[noinline] private def bv64SimpSetWidth (e0 wE y : Expr) : MetaM Bv64Rewrite := do
  let some w := FC.Wnf.evalConstNat? wE | return none
  if w == 64 then
    let pf := mkApp2 (mkConst ``BitVec.setWidth_eq) (mkSymNatLit 64) y
    return some (y, ← mkExpEq pf e0 y, false)
  else if w < 64 then
    let e' := mkOfNat64 (mkToNat wE y)
    let pf := mkApp2 (mkAcConst "bv64_setWidth_eq_ofNat_toNat") wE y
    return some (e', ← mkExpEq pf e0 e', false)
  return none

@[noinline] private def bv64SimpShiftLeft (e0 : Expr) : MetaM Bv64Rewrite := do
  if !(e0.getAppNumArgs == 6 && isBv64Type (argAt e0 0) && isBv64Type (argAt e0 2)) then
    return none
  let tyR := argAt e0 1; let lhs := argAt e0 4; let rhs := argAt e0 5
  let some sh := evalBvShiftAmt? tyR rhs | return none
  if !(sh < 64) then return none
  let (shExp, pf) :=
    if tyR.isConstOf ``Nat then
      (rhs, mkApp2 (mkAcConst "bv64_shiftLeft_nat_eq_mul") lhs rhs)
    else
      let w' := tyR.appArg!
      (mkToNat w' rhs, mkApp3 (mkAcConst "bv64_shiftLeft_bv_eq_mul") w' lhs rhs)
  let lhsTy ← inferType lhs
  let ty0 := if isBv64Type lhsTy then mkBv64Ty else lhsTy
  let inst := mkApp2 (mkConst ``instHMul [Level.zero]) ty0
    (mkApp (mkConst ``BitVec.instMul) (mkSymNatLit 64))
  let e' := mkApp6 (mkConst ``HMul.hMul [Level.zero, Level.zero, Level.zero])
    ty0 mkBv64Ty ty0 inst lhs (mkOfNat64 (mkNatPow2E shExp))
  return some (e', pf, false)

@[noinline] private def wrapEqPre (hPre? : Option Expr) (h : Expr) : MetaM Expr :=
  match hPre? with | none => pure h | some hp => mkEqTrans hp h

@[noinline] private def bv64SimpShiftRight (e0 : Expr) : MetaM Bv64Rewrite := do
  unless e0.getAppNumArgs == 6 do return none
  let tyL := argAt e0 0; let lhs := argAt e0 4; let rhs := argAt e0 5
  if tyL.isAppOfArity ``BitVec 1 && argAt e0 2 == tyL then
    let wE := tyL.appArg!; let tyR := argAt e0 1
    if let some sh := evalBvShiftAmt? tyR rhs then
      let (shArg, hPre?) ←
        if tyR.isConstOf ``Nat then pure (rhs, none)
        else
          let w' := tyR.appArg!; let shE := mkSymNatLit sh
          let hToNat ← mkExpEq (← mkEqRefl shE) (mkToNat w' rhs) shE
          pure (shE, some (mkApp6 (mkAcConst "bv_ushiftRight_bv_eq_nat") wE w' lhs rhs shE hToNat))
      if sh == 0 then
        let pf ← wrapEqPre hPre? (mkApp2 (mkAcConst "bv_ushiftRight_zero") wE lhs)
        return some (lhs, pf, false)
      else if evalNatEq wE 64 && sh ≥ 64 then
        let hGe ← mkDecideProof (mkNatLeE (mkNatLit 64) shArg)
        let hZ := mkApp3 (mkAcConst "bv64_ushiftRight_of_ge") lhs shArg hGe
        return some (mkBv64OfNatLit 0, ← wrapEqPre hPre? hZ, true)
      else if let some hNat := hPre? then
        return some (mkBvShiftRightNatE wE lhs sh, hNat, false)
      else if rhs != mkSymNatLit sh then
        let e' := mkBvShiftRightNatE wE lhs sh
        return some (e', ← mkExpEq (← mkEqRefl e') e0 e', false)
  if tyL.isConstOf ``Nat && evalNatEq rhs 0 then
    return some (lhs, mkApp (mkConst ``Nat.shiftRight_zero) lhs, false)
  return none

@[noinline] private def bv64SimpOfNatPure (subProofs : SubProofList) (t : Expr) : Bv64Rewrite :=
  let w64 := mkSymNatLit 64
  if let some n := FC.Wnf.evalConstNat? t then
    let lit := mkBv64OfNatLit n
    some (lit, mkBv64EqRefl lit, true)
  else if let some (a, b) := natBinArgs? ``HAdd.hAdd ``Nat.add t then
    some (mkBv64Add (mkOfNat64 a) (mkOfNat64 b), mkApp3 (mkConst ``BitVec.ofNat_add) w64 a b, false)
  else if let some (a, b) := natBinArgs? ``HMul.hMul ``Nat.mul t then
    some (mkBv64Mul (mkOfNat64 a) (mkOfNat64 b), mkApp3 (mkConst ``BitVec.ofNat_mul) w64 a b, false)
  else if t.isAppOfArity ``HShiftLeft.hShiftLeft 6 && (argAt t 0).isConstOf ``Nat then
    let a := argAt t 4; let sh := argAt t 5
    some (mkBv64Mul (mkOfNat64 a) (mkOfNat64 (mkNatPow2E sh)),
      mkApp2 (mkAcConst "bv64_ofNat_shiftLeft_nat") a sh, false)
  else if let some (a, b) := natSubArgs? t then
    match lookupSubProof? subProofs a b with
    | some hLe =>
      some (mkBv64Sub (mkOfNat64 a) (mkOfNat64 b),
        mkApp3 (mkAcConst "bv64_ofNat_sub") a b hLe, false)
    | none => none
  else if t.isAppOfArity ``HMod.hMod 6 && (argAt t 0).isConstOf ``Nat &&
      twoPowEq (argAt t 5) 64 then
    let a := argAt t 4
    some (mkOfNat64 a, mkApp (mkAcConst "bv64_ofNat_mod64") a, false)
  else if t.isAppOfArity ``BitVec.toNat 2 && natLitEq (argAt t 0) 64 then
    let x := argAt t 1
    some (x, mkApp (mkAcConst "bv64_ofNat_toNat") x, false)
  else none

@[noinline] private def bv64SimpOfInt (e0 t : Expr) : MetaM Bv64Rewrite := do
  let w64 := mkSymNatLit 64
  if t.isAppOfArity ``HAdd.hAdd 6 && (argAt t 0).isConstOf ``Int then
    let a := argAt t 4; let b := argAt t 5
    let mkOfInt (z : Expr) := mkApp2 (mkConst ``BitVec.ofInt) w64 z
    return some (mkBv64Add (mkOfInt a) (mkOfInt b),
      mkApp3 (mkConst ``BitVec.ofInt_add) w64 a b, false)
  if t.isAppOfArity ``BitVec.toInt 2 && natLitEq (argAt t 0) 64 then
    let x := argAt t 1
    return some (x, mkApp2 (mkConst ``BitVec.ofInt_toInt) w64 x, false)
  if t.isAppOfArity ``Int.ofNat 1 then
    let n := t.appArg!
    return some (mkOfNat64 n, mkApp2 (mkConst ``BitVec.ofInt_natCast) w64 n, false)
  if !t.hasFVar && !t.hasMVar then
    if let some c := FC.Addr.intLit? t then
      if c < 0 && t.isAppOfArity ``Neg.neg 3 then
        let mag := mkNatLit (-c).toNat
        return some (mkBv64Neg (mkOfNat64 mag), mkApp (mkAcConst "bv64_ofInt_neg_ofNat") mag, true)
      let lit := mkBv64OfNatLit ((BitVec.ofInt 64 c).toNat)
      if ← withReducible (isDefEq e0 lit) then
        return some (lit, mkBv64EqRefl lit, true)
  return none

@[noinline] private def bv64Rewrite? (subProofs : SubProofList) (e0 : Expr) :
    MetaM Bv64Rewrite := do
  let .const fn _ := e0.getAppFn | return none
  match fn with
  | ``Prod.fst =>
    if e0.getAppNumArgs == 3 then
      let arg := (argAt e0 2).consumeMData
      if arg.isAppOfArity ``Prod.mk 4 then
        let x := argAt arg 2
        return some (x, ← mkEqRefl x, false)
    return none
  | ``BitVec.setWidth | ``BitVec.zeroExtend =>
    if e0.getAppNumArgs == 3 && natLitEq (argAt e0 1) 64 then
      return ← bv64SimpSetWidth e0 (argAt e0 0) (argAt e0 2)
    return none
  | ``HShiftLeft.hShiftLeft => bv64SimpShiftLeft e0
  | ``HShiftRight.hShiftRight => bv64SimpShiftRight e0
  | ``Nat.shiftRight =>
    if e0.getAppNumArgs == 2 && evalNatEq (argAt e0 1) 0 then
      let lhs := argAt e0 0
      return some (lhs, mkApp (mkConst ``Nat.shiftRight_zero) lhs, false)
    return none
  | ``BitVec.toNat =>
    if e0.getAppNumArgs == 2 then
      let wE := argAt e0 0
      let arg := (argAt e0 1).consumeMData
      if arg.isAppOfArity ``BitVec.setWidth 3 || arg.isAppOfArity ``BitVec.zeroExtend 3 then
        if let (some w1, some w2) :=
            (FC.Wnf.evalConstNat? (argAt arg 0), FC.Wnf.evalConstNat? wE) then
          if w1 ≤ w2 then
            let y := argAt arg 2
            let e' := mkToNat (mkSymNatLit w1) y
            let hLe ← mkDecideProof (mkNatLeE (argAt arg 0) wE)
            let pf := mkApp4 (mkAcConst "bv_setWidth_toNat_of_le") (argAt arg 0) wE y hLe
            return some (e', ← mkExpEq pf e0 e', false)
    return none
  | ``BitVec.ofNat =>
    if e0.getAppNumArgs == 2 && natLitEq (argAt e0 0) 64 then
      return bv64SimpOfNatPure subProofs (argAt e0 1).consumeMData
    return none
  | ``BitVec.ofInt =>
    if e0.getAppNumArgs == 2 && natLitEq (argAt e0 0) 64 then
      return ← bv64SimpOfInt e0 (argAt e0 1).consumeMData
    return none
  | _ => return none

private def bv64RingPreSimproc (subProofs : SubProofList)
    (baseSubsts : Array (Expr × Expr × Expr)) : Sym.Simp.Simproc := fun e => do
  let e0 := e.consumeMData
  if let some (sib, hBase) := lookupBaseSubst? baseSubsts e0 then
    return .step (← Sym.share sib) hBase
  let some (e', pf, done) ← bv64Rewrite? subProofs e0 | return .rfl
  return .step (← Sym.share e') pf (done := done)

private def collectBv64RingAtomsGo : Nat → Expr → Array Expr → Array Expr
  | 0, _, acc => acc
  | fuel + 1, e0, acc =>
    let e := e0.consumeMData
    if isBv64BinApp e ``HAdd.hAdd || isBv64BinApp e ``HSub.hSub || isBv64BinApp e ``HMul.hMul then
      collectBv64RingAtomsGo fuel (argAt e 5) (collectBv64RingAtomsGo fuel (argAt e 4) acc)
    else if e.isAppOfArity ``Neg.neg 3 && isBv64Type (argAt e 0) then
      collectBv64RingAtomsGo fuel (argAt e 2) acc
    else if (FC.natLit? e).isSome || arrAny acc (· == e) then acc
    else acc.push e

@[noinline] private def collectBv64RingAtoms (e : Expr) : Array Expr :=
  collectBv64RingAtomsGo 128 e #[]

@[noinline] private def recordProjArgEq? (x y : Expr) : FC.GrindContextM (Option FC.Pf) := do
  let env ← getEnv
  if (FC.recordProjView? env x).isSome || (FC.recordProjView? env y).isSome then
    return ← FC.proveArgEq? x y (useSolver := false)
  return none

/-- Normalize a maximally-shared `BitVec 64` ring term via precompiled `Sym.Simp.simpArith`
without rewriting inside non-ring atoms (`BitVec.ofNat 64 …`, shifts, etc.). -/
@[noinline] private def arithNormTerm (e1 : Expr) : Sym.SymM Sym.Simp.Result := do
  let entered ← IO.mkRef false
  let pre : Sym.Simp.Simproc := fun e => do
    if ← entered.get then
      return .rfl (done := true)
    entered.set true
    match ← (Sym.Simp.simpArith (distrib := true) (maxChar? := none)) e with
    | .rfl _ cd => return .rfl (done := true) (contextDependent := cd)
    | .step e' h _ cd => return .step e' h (done := true) (contextDependent := cd)
  Sym.simp e1 { pre }

@[noinline] private def transOptEq (h1? h2? : Option Expr) : MetaM (Option Expr) :=
  match h1?, h2? with
  | none, h2? => pure h2?
  | h1?, none => pure h1?
  | some h1, some h2 => some <$> mkEqTrans h1 h2

private def findDefEqAtomGo (lAtoms : Array Expr) (ra : Expr) (i : Nat) :
    Nat → MetaM (Option Expr)
  | 0 => return none
  | rem + 1 =>
    if h : i < lAtoms.size then do
      let la := lAtoms[i]
      if !la.hasExprMVar then
        if ← withReducible (isDefEq ra la) then return some la
      findDefEqAtomGo lAtoms ra (i + 1) rem
    else return none

private def buildAtomAliasMapGo (lAtoms rAtoms : Array Expr) (i : Nat)
    (acc : Array (Expr × Expr)) : Nat → MetaM (Array (Expr × Expr))
  | 0 => return acc
  | rem + 1 =>
    if h : i < rAtoms.size then do
      let ra := rAtoms[i]
      let acc' ←
        if !arrAny lAtoms (· == ra) && !ra.hasExprMVar then
          match ← findDefEqAtomGo lAtoms ra 0 lAtoms.size with
          | some la => pure (acc.push (ra, la))
          | none => pure acc
        else pure acc
      buildAtomAliasMapGo lAtoms rAtoms (i + 1) acc' rem
    else return acc

@[noinline] private def buildAtomAliasMap (lAtoms rAtoms : Array Expr) :
    MetaM (Array (Expr × Expr)) :=
  buildAtomAliasMapGo lAtoms rAtoms 0 #[] rAtoms.size

private def preprocessSubstPairsGo (rawSubsts : Array (Expr × Expr × Expr)) (i : Nat)
    (acc : Array (Expr × Expr × Expr)) : Nat → Sym.SymM (Array (Expr × Expr × Expr))
  | 0 => return acc
  | rem + 1 =>
    if h : i < rawSubsts.size then do
      let (b, s, hPf) := rawSubsts[i]
      let pair := (← Sym.preprocessExpr b, ← Sym.preprocessExpr s, hPf)
      preprocessSubstPairsGo rawSubsts (i + 1) (acc.push pair) rem
    else return acc

@[noinline] private def simpRingOne (ePre : Expr) (methods : Sym.Simp.Methods) :
    Sym.SymM (Expr × Option Expr) := do
  match ← Sym.simp ePre methods with
  | .rfl _ _ => return (ePre, none)
  | .step e' h _ _ => return (e', some h)

@[noinline] private def arithNormOne (e1 : Expr) (h1? : Option Expr) :
    Sym.SymM (Expr × Option Expr) := do
  match ← arithNormTerm e1 with
  | .rfl _ _ => return (e1, h1?)
  | .step e2 h2 _ _ => return (e2, ← transOptEq h1? (some h2))

@[noinline] private def runRingSymProof? (lhs eqTy lhsPre rhsPre : Expr)
    (subProofs : SubProofList) (substPairs : Array (Expr × Expr × Expr)) :
    Sym.SymM (Option Expr) := do
  let simpProc := bv64RingPreSimproc subProofs substPairs
  let methods : Sym.Simp.Methods := { pre := simpProc, post := simpProc }
  let (l1, hl1?) ← simpRingOne lhsPre methods
  let (r1, hr1?0) ← simpRingOne rhsPre methods
  let mut r1' := r1
  let mut hr1? := hr1?0
  let lAtoms := collectBv64RingAtoms l1
  let rAtoms := collectBv64RingAtoms r1
  if arrAny rAtoms (fun ra => !arrAny lAtoms (· == ra)) then
    let atomMap ← buildAtomAliasMap lAtoms rAtoms
    if !atomMap.isEmpty then
      let aliasProc : Sym.Simp.Simproc := fun e => do
        let e0 := e.consumeMData
        if let some la := arrFindSome atomMap (fun (r, l) => if r == e0 then some l else none) then
          let laS ← Sym.share la
          return .step laS (← mkExpEq (← mkEqRefl laS) e0 laS) (done := true)
        return .rfl
      match ← Sym.simp r1 { pre := aliasProc } with
      | .rfl _ _ => pure ()
      | .step r' hAlias _ _ =>
        r1' := r'
        hr1? ← transOptEq hr1? (some hAlias)
  let (lNorm, hl?) ← arithNormOne l1 hl1?
  let (rNorm, hr?) ← arithNormOne r1' hr1?
  let eqOk ← if lNorm == rNorm then pure true else withReducible (isDefEq lNorm rNorm)
  if eqOk then
    let pf ← match hl?, hr? with
      | none, none => mkEqRefl lhs
      | some hl, none => pure hl
      | none, some hr => mkEqSymm hr
      | some hl, some hr => mkEqTrans hl (← mkEqSymm hr)
    return some (← mkExpectedTypeHint pf eqTy)
  return none

/-- Prove `lhs = rhs` at `BitVec 64` using `bv64RingPreSimproc` (with optional E-graph base
substitutions `baseSubsts` and session `FC.discharge?` for `Nat` subtraction guards) followed
by `Sym.Simp.simpArith` over `CommRing (BitVec 64)`. Zero `Grind.solve` calls. -/
@[noinline] private def proveBv64RingWithSubst? (lhs rhs : Expr)
    (baseSubsts : Array (Expr × Expr) := #[]) (useSolver : Bool := true) :
    FC.GrindContextM (Option Expr) := withFCCtx do
  if lhs == rhs then return some (← mkEqRefl lhs)
  let eqTy ← mkEq lhs rhs
  let rawSubsts ← arrFoldGC baseSubsts #[] fun acc (base, sib) => do
    let b := base.consumeMData; let s := sib.consumeMData
    if b != s && (s.find? (· == b)).isNone then
      if let some hBase ← FC.egraphEq? b s then
        return acc.push (b, s, hBase)
      else if let some h? ← recordProjArgEq? b s then
        return acc.push (b, s, ← FC.pGet h? b)
    return acc
  let lhsZ ← zetaReduce (← instExpr lhs)
  let rhsZ ← zetaReduce (← instExpr rhs)
  let (lhsPre, rhsPre, substPairs, natSubPairs) ← Elab.Tactic.Grind.liftGrindM do
    let lPre ← Sym.preprocessExpr lhsZ
    let rPre ← Sym.preprocessExpr rhsZ
    let sPre ← preprocessSubstPairsGo rawSubsts 0 (Array.mkEmpty rawSubsts.size) rawSubsts.size
    let exprs := arrFold sPre #[lPre, rPre] (fun a (_, sPreE, _) => a.push sPreE)
    return (lPre, rPre, sPre, collectNatSubPairs exprs)
  let subProofs ← dischargeNatSubPairs natSubPairs useSolver
  let res? ← Elab.Tactic.Grind.liftGrindM <|
    runRingSymProof? lhs eqTy lhsPre rhsPre subProofs substPairs
  if let some pf := res? then
    FC.checkPf "canonAddrRing" pf eqTy
    return some pf
  return none

/-- Reflective `Sym.Arith` equality prover for `BitVec 64` expressions, wired into
`Session.proveArgEq?` via `addrRingEqHookRef`. -/
@[noinline] private def ringEq? (a b : Expr) (useSolver : Bool := true) :
    FC.GrindContextM (Option Expr) := do
  if a == b || a.hasExprMVar || b.hasExprMVar then return none
  let some (ca, cb) ← withFCCtx (getBv64CanonPair? a b) | return none
  if (ca.fullPoly.sub cb.fullPoly).isZeroMod64 then
    return ← proveBv64RingWithSubst? a b #[] useSolver
  if let (some ba, some bb) := (ca.base?, cb.base?) then
    if ba != bb && (ca.poly.sub cb.poly).isZeroMod64 then
      if (← get).pendingDecls?.isSome then
        FC.ensureInternalised
      if ← sameEGraphBasePair ba bb then
        return ← proveBv64RingWithSubst? a b #[(ba, bb)] useSolver
      if ba != a || bb != b then
        if (← withFCCtx (recordProjArgEq? ba bb)).isSome then
          return ← proveBv64RingWithSubst? a b #[(ba, bb)] useSolver
  return none

/-! ## Canonical Polynomial Index Extraction (`focusIndex?`) -/

private initialize wnfEnvCacheRef : IO.Ref (Option (MVarId × Nat × FC.Wnf.IntervalEnv)) ←
  IO.mkRef none

initialize FC.registerAddrCacheClearer (wnfEnvCacheRef.set none)

@[noinline] private def wnfExprOnSessionCached (kRaw : Expr) :
    FC.GrindContextM (Expr × Option Expr) := do
  let s ← get
  let egoal := s.egoal
  let env? ← match ← wnfEnvCacheRef.get with
    | some (mid, ep, env) =>
      if mid == egoal.mvarId && ep == s.egEpoch then pure (some env) else pure none
    | none => pure none
  let (kNorm, hkEq?, env) ← withFCCtx do
    Elab.Tactic.Grind.liftGrindM (FC.Wnf.wnfExprOnSession egoal kRaw env?)
  wnfEnvCacheRef.set (some (egoal.mvarId, s.egEpoch, env))
  return (kNorm, hkEq?)

@[noinline] private def expandPolyWithSibs (base : Expr) (p : Poly)
    (info? : Option (Expr × Array Expr)) : Array (Poly × Option (Expr × Expr)) :=
  match info? with
  | none => #[(p, none)]
  | some (_, sibs) =>
    arrFold sibs #[(p, none)] fun out sib =>
      let ps := reifyBv64Poly sib
      let isSameSingle :=
        if h : 0 < ps.terms.size then
          ps.terms.size == 1 && monoEq ps.terms[0].1 #[base] && ps.terms[0].2 == 1
        else false
      if !isSameSingle && (sib.find? (· == base)).isNone then
        out.push ((p.addTerm #[base] (-1)).add ps, some (base, sib))
      else out

@[noinline] private def diffBasesCancelled (bx ax : Poly) : Bool :=
  let d := ax.sub bx
  let bAtoms := bx.unitBaseAtoms
  let aAtoms := ax.unitBaseAtoms
  let ok := !arrAny bAtoms fun ba =>
    arrAny d.terms fun (m, c) => monoEq m #[ba] && signedMod64 c == -1
  ok && (!bAtoms.isEmpty || aAtoms.isEmpty)

@[noinline] private def optToArr {α : Type} : Option α → Array α
  | none => #[]
  | some x => #[x]

@[noinline] private def alignAndDiff? (b a : Expr) :
    FC.GrindContextM (Option (Poly × Array (Expr × Expr))) := do
  let (cb, ca) ← withFCCtx do pure (← canonAddr b, ← canonAddr a)
  let diff0 := ca.fullPoly.sub cb.fullPoly
  let baseCancelled := !arrAny cb.altBases fun ba =>
    arrAny diff0.terms fun (m, c) => monoEq m #[ba] && signedMod64 c == -1
  if baseCancelled && (!cb.isConst || ca.altBases.isEmpty) then
    return some (diff0, #[])
  if (← get).pendingDecls?.isSome then
    FC.ensureInternalised
  let egoal := (← get).egoal
  match cb.base?, ca.base? with
  | some bBase, some aBase =>
    let infos ← FC.FastProp.egraphAddrClasses egoal #[bBase, aBase]
    let bInfo? := (infos[0]?).join
    let aInfo? := (infos[1]?).join
    let sameRoot := match bInfo?, aInfo? with
      | some (rb, _), some (ra, _) => rb == ra | _, _ => false
    let aligned ← if sameRoot then pure true else pure (← recordProjArgEq? aBase bBase).isSome
    if aligned then
      return some ((diff0.addTerm #[bBase] 1).addTerm #[aBase] (-1), #[(aBase, bBase)])
    let bExps := expandPolyWithSibs bBase cb.fullPoly bInfo?
    let aExps := expandPolyWithSibs aBase ca.fullPoly aInfo?
    return arrFindSome bExps fun (bx, bSub?) =>
      arrFindSome aExps fun (ax, aSub?) =>
        if diffBasesCancelled bx ax then
          some (ax.sub bx, optToArr bSub? ++ optToArr aSub?)
        else none
  | none, some aBase =>
    if cb.isConst then
      let infos ← FC.FastProp.egraphAddrClasses egoal #[aBase]
      return arrFindSome (expandPolyWithSibs aBase ca.fullPoly (infos[0]?).join) fun (ax, aSub?) =>
        if diffBasesCancelled cb.fullPoly ax then
          some (ax.sub cb.fullPoly, optToArr aSub?)
        else none
    return none
  | some bBase, none =>
    if ca.isConst then
      let infos ← FC.FastProp.egraphAddrClasses egoal #[bBase]
      return arrFindSome (expandPolyWithSibs bBase cb.fullPoly (infos[0]?).join) fun (bx, bSub?) =>
        if diffBasesCancelled bx ca.fullPoly then
          some (ca.fullPoly.sub bx, optToArr bSub?)
        else none
    return none
  | none, none => return none

@[noinline] private def proveFocusAddrEq (b a kRaw k : Expr) (n : Nat) (hkEq? : Option Expr)
    (baseSubsts : Array (Expr × Expr)) : FC.GrindContextM (Option Expr) := do
  let nE := mkNatLit n
  let addrRaw := mkBv64Add b (mkOfNat64 (mkNatMulE nE kRaw))
  let some hRaw ← proveBv64RingWithSubst? a addrRaw baseSubsts | return none
  match hkEq? with
  | none => return some hRaw
  | some hkEq =>
    withFCCtx do
      let fn := Expr.lam `z (mkConst ``Nat)
        (mkBv64Add b (mkOfNat64 (mkNatMulE nE (.bvar 0)))) .default
      let hCongr ← mkCongrArg fn hkEq
      let addrRhs := mkBv64Add b (mkOfNat64 (mkNatMulE nE k))
      let eqTy ← mkEq a addrRhs
      let pf ← mkExpectedTypeHint (← mkEqTrans hRaw hCongr) eqTy
      FC.checkPf "canonAddrEq" pf eqTy
      return some pf

/-- Canonical polynomial index extraction for target address `a` against base `b` with element
stride `n` bytes:
* `.winner k proveAddrEq` with `wnf`-normalized `k : Nat` and lazy `Sym.Arith` certificate
  builder `proveAddrEq : GrindContextM (Option Expr)` proving `a = b + BitVec.ofNat 64 (n * k)`;
* `.blocked rem msg` when in the same bucket but misaligned (`rem > 0`) or negative-offset guard
  `neg ≤ pos` fails (never scans other buckets);
* `.notCandidate` when bases do not align. -/
@[noinline] private def focusIndex? (b a : Expr) (n : Nat) : FC.GrindContextM FocusIndexResult := do
  if b == a then
    return .winner (mkNatLit 0) (withFCCtx (Option.some <$> mkEqRefl a))
  let some (diff, baseSubsts) ← alignAndDiff? b a | return .notCandidate
  match polyDivByStride diff n with
  | .error rem =>
    let msg := m!"misaligned offset (residue {rem} mod {n}) for {a} relative to {b}"
    return .blocked rem msg
  | .ok (pos?, neg?) =>
    if pos?.isNone && neg?.isSome then
      return .notCandidate
    if let (some pos, some neg) := (pos?, neg?) then
      let leProp := mkNatLeE neg pos
      if (← FC.discharge? leProp).isNone then
        return .blocked 0 m!"{leProp} (non-negative offset guard)"
    let kRaw :=
      match pos?, neg? with
      | none, none => mkNatLit 0
      | some pos, none => pos
      | none, some _ => mkNatLit 0
      | some pos, some neg => mkNatSubE pos neg
    let (k, hkEq?) ← wnfExprOnSessionCached kRaw
    return .winner k (proveFocusAddrEq b a kRaw k n hkEq? baseSubsts)

/-- Canonical stride-1 offset extractor for `FC.Addr.offsetChecked?` when `framecalc.canonAddr`
is enabled. Never falls back to `(a - b).toNat`. -/
@[noinline] private def canonOffsetChecked? (b a : Expr) : FC.GrindContextM (Option Expr) := do
  match ← focusIndex? b a 1 with
  | .winner k _ => return some k
  | .blocked _ _ | .notCandidate => return none

/-- True iff source atom `src` can align with target atom `tgt` in the current E-graph
(checked by `Rules.pass2` after a same-bucket candidate is blocked, so E-graph-aliased bases are
still checked while unrelated buckets are skipped). -/
@[noinline] private def mayAlignEGraph? (src tgt : Expr) : FC.GrindContextM Bool := do
  let some b := standardSpatialAddr? src | return false
  let some a ← withFCCtx (targetAddr? tgt) | return false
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
