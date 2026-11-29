module

public import LeanQbe.T.Logic.FrameCalc.Tactic
public meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# `framecalc` standard module: `Addr`

`BitVec 64` addresses. No `norm` rewrites: Grind's `[grind hom]` machinery already translates
address equations to `Nat`/`Int` for CutSat during the kernel's solver check. Spike S3 found two
rules missing from the shipped set; they are registered here, scoped to `LeanQbe.T.FC`.

* `BitVec.toNat_ofNat`: `BitVec.ofNat w x` with a symbolic `x` (offsets `a + ofNat (off + len)`).
* `BitVec.toInt_eq_toNat_bmod`: links the signed and unsigned injections (X64 SIB addresses).
* `BitVec.toInt_ofInt`: signed round trips in stored values (found in step C, Kraken X64).

`FC.Addr.offset?` computes a candidate `Nat` offset `off` with `a = b + BitVec.ofNat 64 off`; the
caller proves that equation through the kernel (`proveArgEq?`), so the computation is untrusted.
-/

set_option autoImplicit false

namespace LeanQbe.T.FC

attribute [scoped grind hom] BitVec.toNat_ofNat BitVec.toInt_eq_toNat_bmod BitVec.toInt_ofInt

end LeanQbe.T.FC

public meta section

namespace FC.Addr

open Lean Meta

/-- `base + Σ consts + Σ ofNat syms`. -/
structure Affine where
  base   : Expr
  const  : Int := 0
  syms   : Array Expr := #[]
  deriving Inhabited

/-- An integer literal (`OfNat`, `Int.ofNat` of a literal, or a negation). -/
partial def intLit? (e : Expr) : Option Int :=
  match e.int? with
  | some i => some i
  | none => (FC.natLit? e).map Int.ofNat

/-- Peel identity wrappers a stepper leaves around addresses: `setWidth w x` at the same width,
`ofNat w (x.toNat >>> 0)`, `ofNat w x.toNat`. Candidates only: the kernel proves the result. -/
partial def peelAddr (e : Expr) : Expr :=
  if e.isAppOfArity ``BitVec.setWidth 3 then peelAddr e.appArg!
  else if e.isAppOfArity ``BitVec.ofNat 2 then
    let t := e.appArg!
    let t := if t.isAppOfArity ``HShiftRight.hShiftRight 6 && FC.natLit? t.appArg! == some 0 then
      t.appFn!.appArg! else t
    if t.isAppOfArity ``BitVec.toNat 2 then peelAddr t.appArg! else e
  else e

/-- `BitVec.ofInt w (x.toInt + c₁ + … )` (signed displacements, e.g. X64 `2(%rsp)`) is
`x + Σ cᵢ`. -/
partial def intSum? (t : Expr) : Option (Expr × Int) :=
  if t.isAppOfArity ``BitVec.toInt 2 then some (t.appArg!, 0)
  else if t.isAppOfArity ``HAdd.hAdd 6 then
    match intLit? t.appArg!, intSum? t.appFn!.appArg! with
    | some c, some (x, d) => some (x, c + d)
    | _, _ => none
  else none

/-- Address decomposition into `base + const + Σ syms`.
Contract: **heuristic only** — looks through `setWidth`, `ofInt (x.toInt + c)`, `toNat`, etc. to
guess a candidate offset that the caller then proves through the kernel (`proveArgEq?`). A wrong
guess only costs a failed proof attempt. Must **not** be used in `matchAtom`'s syntactic filter. -/
partial def decomp (e0 : Expr) : Affine :=
  let e := peelAddr e0
  if e.isAppOfArity ``BitVec.ofInt 2 then
    match intSum? e.appArg! with
    | some (x, c) => let ax := decomp x; { ax with const := ax.const + c }
    | none => { base := e }
  else if e.isAppOfArity ``HAdd.hAdd 6 then
    let x := e.appFn!.appArg!
    let y := e.appArg!
    let ax := decomp x
    match FC.natLit? y with
    | some n => { ax with const := ax.const + n }
    | none =>
      if y.isAppOfArity ``BitVec.ofNat 2 then { ax with syms := ax.syms.push y.appArg! }
      else
        -- a symbolic bit-vector summand (`a + i`, a loop index): offset `i.toNat`
        let ty := e.getArg! 0
        if ty.isAppOfArity ``BitVec 1 then
          { ax with syms := ax.syms.push (mkApp2 (mkConst ``BitVec.toNat) ty.appArg! y) }
        else { base := e }
  else if e.isAppOfArity ``HSub.hSub 6 then
    let ax := decomp e.appFn!.appArg!
    match FC.natLit? e.appArg! with
    | some n => { ax with const := ax.const - n }
    | none => { base := e }
  else { base := e }

/-- A candidate offset `off : Nat` with `a = b + BitVec.ofNat 64 off`. -/
def offset? (b a : Expr) : MetaM (Option Expr) := do
  -- look through local definitions (e.g. a register value bound by a stepper)
  let db := decomp (← zetaReduce (← instantiateMVars b))
  let da := decomp (← zetaReduce (← instantiateMVars a))
  -- different bases (e.g. an X64 SIB `ofInt` form against a natural base): the offset is
  -- `(a - b).toNat`; the solvers decide the side conditions through the hom rules
  unless db.base == da.base do
    return some (← mkAppM ``BitVec.toNat #[← mkAppM ``HSub.hSub #[a, b]])
  let mut rest := da.syms
  for s in db.syms do
    match rest.idxOf? s with
    | some i => rest := rest.eraseIdx! i
    | none => return none
  let d : Int := da.const - db.const
  if d < 0 then return none
  let terms := rest ++ (if d == 0 && !rest.isEmpty then #[] else #[mkNatLit d.toNat])
  let some t0 := terms[0]? | return some (mkNatLit 0)
  let tail := terms.extract 1 terms.size
  return some (← tail.foldlM (fun acc t => mkAppM ``HAdd.hAdd #[acc, t]) t0)

/-- When `offset? b a` returned `none`, can `b = a` still hold? Only if at least one address has a
symbolic summand (distinct constant offsets on the same base are unequal). -/
def mayEq (b a : Expr) : MetaM Bool := do
  let db := decomp (← zetaReduce (← instantiateMVars b))
  let da := decomp (← zetaReduce (← instantiateMVars a))
  return db.base != da.base || !db.syms.isEmpty || !da.syms.isEmpty

end FC.Addr
