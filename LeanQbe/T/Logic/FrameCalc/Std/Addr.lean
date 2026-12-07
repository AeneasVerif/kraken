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

`FC.Addr.offsetChecked?` computes a candidate `Nat` offset `off` with `a = b + BitVec.ofNat 64 off`
(consulting the E-graph on a base miss and checking non-truncation on symbolic subtraction); the
caller proves that equation through the kernel (`proveArgEq?`), so the computation is untrusted.
-/

set_option autoImplicit false

namespace LeanQbe.T.FC

public theorem extractLsb'_zero_eq_setWidth {w : Nat} (n : Nat) (x : BitVec w) :
    x.extractLsb' 0 n = x.setWidth n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb'_toNat]

attribute [scoped grind hom fallback] BitVec.toInt_eq_toNat_bmod
attribute [scoped grind hom] BitVec.toNat_ofNat BitVec.toInt_ofInt
  BitVec.extractLsb'_eq_self Int64.toInt_ofNat Int64.toInt_zero
  BitVec.toNat_not BitVec.zeroExtend_eq_setWidth BitVec.truncate_eq_setWidth
  BitVec.extractLsb'_toNat extractLsb'_zero_eq_setWidth

end LeanQbe.T.FC

public meta section

namespace FC.Addr

open Lean Meta

/-- Result of canonical index extraction for target address `a` relative to base `b` at stride
`n`. -/
inductive FocusIndexResult where
  /-- Exact alignment `a = b + BitVec.ofNat 64 (n * k)` with `wnf`-normalized `k : Nat` and a lazy
  ring-certificate builder `proveAddrEq`. -/
  | winner (k : Expr) (proveAddrEq : FC.GrindContextM (Option Expr))
  /-- Same base bucket, but misaligned (`rem > 0`) or failed non-negativity guard (`neg ≤ pos`). -/
  | blocked (rem : Nat) (msg : MessageData)
  /-- Unaligned / different base bucket (never falls back to `(a - b).toNat`). -/
  | notCandidate
  deriving Inhabited

initialize canonOffsetCheckedHookRef : IO.Ref (Expr → Expr → FC.GrindContextM (Option Expr)) ←
  IO.mkRef fun _ _ => pure none

initialize canonFocusIndexHookRef :
    IO.Ref (Expr → Expr → Nat → FC.GrindContextM FocusIndexResult) ←
  IO.mkRef fun _ _ _ => pure .notCandidate

/-- `base + Σ consts + Σ ofNat syms`, plus non-wrap guards (`s * k.toNat < 2 ^ 64`) when
matching `BitVec 64` scaled offsets. -/
structure Affine where
  base   : Expr
  const  : Int := 0
  syms   : Array Expr := #[]
  guards : Array Expr := #[]
  deriving Inhabited

/-- An integer literal (`OfNat`, `Int.ofNat` of a literal, negation, or `Int64.toInt` of a
literal as emitted by Kraken Arm64 immediate offsets). -/
partial def intLit? (e : Expr) : Option Int :=
  match e.int? with
  | some i => some i
  | none =>
    match FC.natLit? e with
    | some n => some (Int.ofNat n)
    | none =>
      if e.isAppOfArity ``Int64.toInt 1 then
        let arg := e.appArg!
        if let some n := FC.natLit? arg then
          some ((Int.ofNat n).bmod Int64.size)
        else if arg.isAppOfArity ``Neg.neg 3 then
          (FC.natLit? arg.appArg!).map fun n => (-(Int.ofNat n)).bmod Int64.size
        else none
      else none

/-- Peel identity wrappers a stepper leaves around addresses: `setWidth w x` at the same width,
`extractLsb' 0 w x` at the same width, `ofNat w (x.toNat >>> 0)`, `ofNat w x.toNat`. Candidates
only: the kernel proves the result. -/
partial def peelAddr (e : Expr) : Expr :=
  if e.isAppOfArity ``BitVec.setWidth 3 &&
      (e.getArg! 0 == e.getArg! 1 ||
        ((FC.natLit? (e.getArg! 0)).isSome &&
          FC.natLit? (e.getArg! 0) == FC.natLit? (e.getArg! 1))) then
    peelAddr e.appArg!
  else if e.isAppOfArity ``BitVec.extractLsb' 4 &&
      FC.natLit? (e.getArg! 1) == some 0 &&
      (e.getArg! 0 == e.getArg! 2 ||
        ((FC.natLit? (e.getArg! 0)).isSome &&
          FC.natLit? (e.getArg! 0) == FC.natLit? (e.getArg! 2))) then
    peelAddr e.appArg!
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

private def natMulExpr (s : Nat) (x : Expr) : Expr :=
  let natTy := mkConst ``Nat
  let inst := mkApp2 (mkConst ``instHMul [Level.zero]) natTy (mkConst ``instMulNat)
  mkApp6 (mkConst ``HMul.hMul [Level.zero, Level.zero, Level.zero])
    natTy natTy natTy inst (mkNatLit s) x

/-- Match `BitVec.setWidth 64 x` or `BitVec.zeroExtend 64 x` where `x : BitVec 32`. -/
private def u32Widened64? (e : Expr) : Option Expr :=
  if (e.isAppOfArity ``BitVec.setWidth 3 || e.isAppOfArity ``BitVec.zeroExtend 3) &&
      FC.natLit? (e.getArg! 0) == some 32 && FC.natLit? (e.getArg! 1) == some 64 then
    some (e.getArg! 2)
  else none

/-- Match a `BitVec 32 → 64` widened or scaled summand (`setWidth 64 x`, `setWidth 64 x * s`,
`s * setWidth 64 x`, `setWidth 64 x <<< sh` for `s < 2 ^ 32` / `sh < 32`) as an exact
non-wrapping `Nat` offset `s * x.toNat` (or `x.toNat` when `s = 1`). -/
private def scaledBv32Offset? (e : Expr) : Option Expr :=
  let mkToNat32 (x : Expr) := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 32) x
  if let some x := u32Widened64? e then
    some (mkToNat32 x)
  else if e.isAppOfArity ``HMul.hMul 6 then
    let a := e.getArg! 4
    let b := e.getArg! 5
    if let (some x, some s) := (u32Widened64? a, FC.natLit? b) then
      if s < 2 ^ 32 then
        some (if s == 1 then mkToNat32 x else natMulExpr s (mkToNat32 x))
      else none
    else if let (some s, some x) := (FC.natLit? a, u32Widened64? b) then
      if s < 2 ^ 32 then
        some (if s == 1 then mkToNat32 x else natMulExpr s (mkToNat32 x))
      else none
    else none
  else if e.isAppOfArity ``HShiftLeft.hShiftLeft 6 then
    let a := e.getArg! 4
    let b := e.getArg! 5
    if let (some x, some sh) := (u32Widened64? a, FC.natLit? b) then
      if sh < 32 then
        let s := 2 ^ sh
        some (if s == 1 then mkToNat32 x else natMulExpr s (mkToNat32 x))
      else none
    else none
  else none

private def isBv64Ty (ty : Expr) : Bool :=
  let ty := ty.consumeMData
  ty.isAppOfArity ``BitVec 1 && FC.natLit? ty.appArg! == some 64

/-- Match a `BitVec 64` stride-4 or stride-8 scaled summand (`k * 4#64`, `4#64 * k`, `k * 8#64`,
`8#64 * k`, `k <<< 2#64`, `k <<< 3#64`, or `Nat` shift equivalents) as `s * k.toNat` (guarded
by `s * k.toNat < 2 ^ 64` in `offsetChecked?`). -/
private def scaledBv64Offset? (e : Expr) : Option Expr :=
  let mkToNat64 (k : Expr) := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) k
  if e.isAppOfArity ``HMul.hMul 6 && isBv64Ty (e.getArg! 0) then
    let a := e.getArg! 4
    let b := e.getArg! 5
    if let some s := FC.natLit? b then
      if s == 4 || s == 8 then some (natMulExpr s (mkToNat64 a)) else none
    else if let some s := FC.natLit? a then
      if s == 4 || s == 8 then some (natMulExpr s (mkToNat64 b)) else none
    else none
  else if e.isAppOfArity ``HShiftLeft.hShiftLeft 6 &&
      isBv64Ty (e.getArg! 0) && isBv64Ty (e.getArg! 2) then
    let a := e.getArg! 4
    let b := e.getArg! 5
    if let some sh := FC.natLit? b then
      if sh == 2 || sh == 3 then some (natMulExpr (2 ^ sh) (mkToNat64 a)) else none
    else none
  else none

private partial def addBv64Offset? (ax : Affine) (y : Expr) (useBv64 : Bool := false) :
    Option Affine :=
  if let some n := FC.natLit? y then
    some { ax with const := ax.const + n }
  else if y.isAppOfArity ``BitVec.ofNat 2 then
    some (addNatTerms ax y.appArg!)
  else if y.isAppOfArity ``BitVec.ofInt 2 then
    (intLit? y.appArg!).map fun c => { ax with const := ax.const + c }
  else if let some s := scaledBv32Offset? y then
    some { ax with syms := ax.syms.push s }
  else if let some s := if useBv64 then scaledBv64Offset? y else none then
    some { ax with syms := ax.syms.push s, guards := ax.guards.push s }
  else if y.isAppOfArity ``HAdd.hAdd 6 then
    (addBv64Offset? ax (y.getArg! 4) useBv64).bind fun ax1 =>
      addBv64Offset? ax1 (y.getArg! 5) useBv64
  else none

/-- Address decomposition into `base + const + Σ syms`.
Contract: **heuristic only** — looks through `setWidth`, `ofInt (x.toInt + c)`, `toNat`, scaled
`BitVec 32 → 64` offsets (and guarded `BitVec 64` offsets when `useBv64`), etc. to guess a
candidate offset that the caller then proves through the kernel (`proveArgEq?`). A wrong guess
only costs a failed proof attempt. Must **not** be used in `matchAtom`'s syntactic filter. -/
partial def decomp (e0 : Expr) (useBv64 : Bool := false) : Affine :=
  let e := peelAddr e0
  if e.isAppOfArity ``BitVec.ofInt 2 then
    match intSum? e.appArg! with
    | some (x, c) => let ax := decomp x useBv64; { ax with const := ax.const + c }
    | none => { base := e }
  else if e.isAppOfArity ``HAdd.hAdd 6 then
    let x := e.appFn!.appArg!
    let y := e.appArg!
    let ax := decomp x useBv64
    match addBv64Offset? ax y useBv64 with
    | some ax' => ax'
    | none =>
      -- a symbolic bit-vector summand (`a + i`, a loop index): offset `i.toNat`
      let ty := e.getArg! 0
      if ty.isAppOfArity ``BitVec 1 then
        { ax with syms := ax.syms.push (mkApp2 (mkConst ``BitVec.toNat) ty.appArg! y) }
      else { base := e }
  else if e.isAppOfArity ``HSub.hSub 6 then
    let ax := decomp e.appFn!.appArg! useBv64
    match FC.natLit? e.appArg! with
    | some n => { ax with const := ax.const - n }
    | none => { base := e }
  else { base := e }

private def sumNatTerms (terms : Array Expr) : MetaM Expr := do
  let some t0 := terms[0]? | return mkNatLit 0
  let tail := terms.extract 1 terms.size
  tail.foldlM (fun acc t => mkAppM ``HAdd.hAdd #[acc, t]) t0

/-- Compute the candidate offset `da - db` assuming `db` and `da` share the same base. -/
private def offsetSameBase? (db da : Affine) : MetaM (Option Expr) := do
  let mut rest := da.syms
  let mut unmatchedB : Array Expr := #[]
  for s in db.syms do
    match rest.idxOf? s with
    | some i => rest := rest.eraseIdx! i
    | none => unmatchedB := unmatchedB.push s
  let d : Int := (da.const - db.const).bmod (2 ^ 64)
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

/-- Read-only E-graph alignment for two syntactically distinct bases (`db.base != da.base`).
Recognises direct equivalence-class aliases (`p = q`) and one-step affine aliases (`p = q + c`,
`p = q + off`) without mutating the E-graph or calling `Grind.solve`. -/
private def alignBasesViaEGraph? (db da : Affine) (useBv64 : Bool := false) :
    FC.GrindContextM (Option (Affine × Affine)) := do
  if (← get).pendingDecls?.isSome then
    FC.ensureInternalised
  let egoal := (← get).egoal
  let infos ← FC.FastProp.egraphAddrClasses egoal #[db.base, da.base]
  let bInfo? := infos[0]!
  let aInfo? := infos[1]!
  if bInfo?.isNone && aInfo?.isNone then return none
  if let (some (rb, _), some (ra, _)) := (bInfo?, aInfo?) then
    if rb == ra then
      return some (db, { da with base := db.base })
  let expand (ax : Affine) (info? : Option (Expr × Array Expr)) : Array Affine :=
    match info? with
    | none => #[ax]
    | some (_, sibs) =>
      sibs.foldl (init := #[ax]) fun out sib =>
        let d := decomp sib useBv64
        if d.base != ax.base then
          out.push {
            base := d.base
            const := ax.const + d.const
            syms := d.syms ++ ax.syms
            guards := d.guards ++ ax.guards
          }
        else out
  let bExps := expand db bInfo?
  let aExps := expand da aInfo?
  if bExps.size == 1 && aExps.size == 1 then return none
  for bx in bExps do
    for ax in aExps do
      if bx.base == ax.base then
        return some (bx, ax)
  let allBases := (bExps.map (·.base)) ++ (aExps.map (·.base))
  let roots ← FC.FastProp.egraphRoots egoal allBases
  let nB := bExps.size
  for i in [0:nB] do
    if let some rb := roots[i]! then
      for j in [0:aExps.size] do
        if roots[nB + j]! == some rb then
          let bx := bExps[i]!
          let ax := aExps[j]!
          return some (bx, { ax with base := bx.base })
  return none

private def checkBv64Guards (guards : Array Expr) : FC.GrindContextM Bool := do
  if guards.isEmpty then return true
  let u64Bound ← FC.withCtx (mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64])
  let mut checked : Array Expr := #[]
  for gTerm in guards do
    if checked.contains gTerm then continue
    checked := checked.push gTerm
    let guardProp ← FC.withCtx (mkAppM ``LT.lt #[gTerm, u64Bound])
    if (← FC.discharge? guardProp).isNone then return false
  return true

private def offsetCheckedCore? (b a : Expr) (useBv64 : Bool) :
    FC.GrindContextM (Bool × Option Expr) := do
  let (db, da) ← FC.withCtx do
    let db := decomp (← zetaReduce (← instantiateMVars b)) useBv64
    let da := decomp (← zetaReduce (← instantiateMVars a)) useBv64
    return (db, da)
  let mut usedGuards := !db.guards.isEmpty || !da.guards.isEmpty
  let (db', da') ←
    if db.base == da.base then
      pure (db, da)
    else if let some pair ← alignBasesViaEGraph? db da useBv64 then
      pure pair
    else if (← FC.proveArgEq? db.base da.base (useSolver := false)).isSome then
      pure (db, { da with base := db.base })
    else if usedGuards then
      return (true, none)
    else
      let fallback ← FC.withCtx
        (return some (← mkAppM ``BitVec.toNat #[← mkAppM ``HSub.hSub #[a, b]]))
      return (false, fallback)
  let allGuards := db'.guards ++ da'.guards
  if !allGuards.isEmpty then usedGuards := true
  if useBv64 then
    unless ← checkBv64Guards allGuards do
      return (true, none)
  let some off ← FC.withCtx (offsetSameBase? db' da') | return (usedGuards, none)
  if off.isAppOfArity ``HSub.hSub 6 then
    let pos := off.appFn!.appArg!
    let neg := off.appArg!
    let some _ ← FC.discharge? (← FC.withCtx (mkAppM ``LE.le #[neg, pos])) |
      return (usedGuards, none)
    if (← FC.proveArgEq? b a).isSome then return (usedGuards, some (mkNatLit 0))
  return (usedGuards, some off)

/-- Like `offset?`, but consults the E-graph (read-only) on a syntactic base miss (`p = q` or
`p = q + c`), verifies non-truncation (`neg ≤ pos`) whenever a symbolic `Nat` subtraction
`pos - neg` is produced, and collapses provably-zero `HSub` offsets to `0`.
When `framecalc.normIdx = true` and `canonAddr = false`, first tries guarded `BitVec 64` stride
extraction (`s * k.toNat` with `s * k.toNat < 2 ^ 64` discharged via `FC.discharge?`), falling
back to the unscaled offset on guard failure. -/
def offsetChecked? (b a : Expr) : FC.GrindContextM (Option Expr) := do
  if b == a then return some (mkNatLit 0)
  let opts ← getOptions
  if FC.framecalc.canonAddr.get opts then
    return ← (← canonOffsetCheckedHookRef.get) b a
  if FC.framecalc.normIdx.get opts then
    let (usedGuards, res?) ← offsetCheckedCore? b a true
    if res?.isSome || !usedGuards then
      return res?
  return (← offsetCheckedCore? b a false).2

/-- When `offset? b a` returned `none`, can `b = a` still hold? Only if at least one address has a
symbolic summand (distinct constant offsets on the same base are unequal). -/
def mayEq (b a : Expr) : MetaM Bool := do
  let db := decomp (← zetaReduce (← instantiateMVars b))
  let da := decomp (← zetaReduce (← instantiateMVars a))
  return db.base != da.base || !db.syms.isEmpty || !da.syms.isEmpty

end FC.Addr
