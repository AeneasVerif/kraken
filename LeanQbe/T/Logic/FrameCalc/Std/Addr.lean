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

/-- Evaluate a closed `Nat` constant expression (`n`, `a + b`, `a * b`) for heuristic offset
decomposition (e.g. `BitVec.ofNat 64 (8 + 4)` produced by `IsArray.split`). -/
private partial def natConst? (e : Expr) : Option Nat :=
  match FC.natLit? e with
  | some n => some n
  | none =>
    if e.isAppOfArity ``HAdd.hAdd 6 then
      return (← natConst? e.appFn!.appArg!) + (← natConst? e.appArg!)
    else if e.isAppOfArity ``HMul.hMul 6 then
      return (← natConst? e.appFn!.appArg!) * (← natConst? e.appArg!)
    else none

private partial def addNatTerms (ax : Affine) (e : Expr) : Affine :=
  match natConst? e with
  | some n => { ax with const := ax.const + n }
  | none =>
    if e.isAppOfArity ``HAdd.hAdd 6 then
      addNatTerms (addNatTerms ax e.appFn!.appArg!) e.appArg!
    else
      { ax with syms := ax.syms.push e }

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
      if y.isAppOfArity ``BitVec.ofNat 2 then
        addNatTerms ax y.appArg!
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

private def sumNatTerms (terms : Array Expr) : MetaM Expr := do
  let some t0 := terms[0]? | return mkNatLit 0
  let tail := terms.extract 1 terms.size
  tail.foldlM (fun acc t => mkAppM ``HAdd.hAdd #[acc, t]) t0

/-- A candidate offset `off : Nat` with `a = b + BitVec.ofNat 64 off`. Callers that may receive
a symbolic `Nat` subtraction (`HSub.hSub pos neg`) should use `offsetChecked?` so `pos < neg`
cannot silently truncate to `0`. -/
def offset? (b a : Expr) : MetaM (Option Expr) := do
  -- look through local definitions (e.g. a register value bound by a stepper)
  let db := decomp (← zetaReduce (← instantiateMVars b))
  let da := decomp (← zetaReduce (← instantiateMVars a))
  -- different bases (e.g. an X64 SIB `ofInt` form against a natural base): the offset is
  -- `(a - b).toNat`; the solvers decide the side conditions through the hom rules
  unless db.base == da.base do
    return some (← mkAppM ``BitVec.toNat #[← mkAppM ``HSub.hSub #[a, b]])
  let mut rest := da.syms
  let mut unmatchedB : Array Expr := #[]
  for s in db.syms do
    match rest.idxOf? s with
    | some i => rest := rest.eraseIdx! i
    | none => unmatchedB := unmatchedB.push s
  let d : Int := da.const - db.const
  if unmatchedB.isEmpty then
    if d < 0 then return none
    let terms := rest ++ (if d == 0 && !rest.isEmpty then #[] else #[mkNatLit d.toNat])
    return some (← sumNatTerms terms)
  -- same-base symbolic subtraction (e.g. `a + u32VarBytes mv` vs `a + 4 * mv`): only when
  -- both sides have ground symbolic (FVar-bearing) terms; `offsetChecked?` checks `neg ≤ pos`
  if rest.isEmpty || rest.any (·.hasExprMVar) || unmatchedB.any (·.hasExprMVar) then return none
  if !rest.all (·.hasFVar) || !unmatchedB.all (·.hasFVar) then return none
  let posTerms := rest ++ (if d > 0 then #[mkNatLit d.toNat] else #[])
  let negTerms := unmatchedB ++ (if d < 0 then #[mkNatLit (-d).toNat] else #[])
  if posTerms.isEmpty then return none
  let pos ← sumNatTerms posTerms
  let neg ← sumNatTerms negTerms
  return some (← mkAppM ``HSub.hSub #[pos, neg])

/-- Like `offset?`, but verifies non-truncation (`neg ≤ pos`) whenever `offset?` produced a
symbolic `Nat` subtraction `pos - neg`, and collapses provably-zero `HSub` offsets to `0`. -/
def offsetChecked? (b a : Expr) : FC.GrindContextM (Option Expr) := do
  if b == a then return some (mkNatLit 0)
  let some off ← FC.withCtx (offset? b a) | return none
  if off.isAppOfArity ``HSub.hSub 6 then
    let pos := off.appFn!.appArg!
    let neg := off.appArg!
    let some _ ← FC.discharge? (← FC.withCtx (mkAppM ``LE.le #[neg, pos])) | return none
    if (← FC.proveArgEq? b a).isSome then return some (mkNatLit 0)
  return some off

/-- When `offset? b a` returned `none`, can `b = a` still hold? Only if at least one address has a
symbolic summand (distinct constant offsets on the same base are unequal). -/
def mayEq (b a : Expr) : MetaM Bool := do
  let db := decomp (← zetaReduce (← instantiateMVars b))
  let da := decomp (← zetaReduce (← instantiateMVars a))
  return db.base != da.base || !db.syms.isEmpty || !da.syms.isEmpty

end FC.Addr
