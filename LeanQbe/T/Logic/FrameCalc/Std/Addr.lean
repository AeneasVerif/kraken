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
set_option compiler.extract_closed false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false

namespace LeanQbe.T.FC

public theorem extractLsb'_zero_eq_setWidth {w : Nat} (n : Nat) (x : BitVec w) :
    x.extractLsb' 0 n = x.setWidth n :=
  BitVec.eq_of_toNat_eq
    (by rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_setWidth])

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

instance instInhabitedFocusIndexResult : Inhabited FocusIndexResult := ⟨.notCandidate⟩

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

instance instInhabitedAffine : Inhabited Affine := ⟨{ base := default }⟩

@[noinline] private def natLitEq (e : Expr) (n : Nat) : Bool :=
  match FC.natLit? e with
  | some v => v == n
  | none => false

@[noinline] private def argAt (e : Expr) (i : Nat) : Expr :=
  e.getArg! i

@[noinline] private def binOp6? (e : Expr) (op : Name) : Option (Expr × Expr) :=
  if e.isAppOfArity op 6 then some (e.appFn!.appArg!, e.appArg!) else none

/-- An integer literal (`OfNat`, `Int.ofNat` of a literal, negation, or `Int64.toInt` of a
literal as emitted by Kraken Arm64 immediate offsets). -/
def intLit? (e : Expr) : Option Int :=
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

private def sameWidthArg (a b : Expr) : Bool :=
  if a == b then true
  else match FC.natLit? a, FC.natLit? b with
    | some x, some y => x == y
    | _, _ => false

private partial def peelAddrGo (e : Expr) : Expr :=
  if e.isAppOfArity ``BitVec.setWidth 3 && sameWidthArg (argAt e 0) (argAt e 1) then
    peelAddrGo e.appArg!
  else if e.isAppOfArity ``BitVec.extractLsb' 4 &&
      natLitEq (argAt e 1) 0 && sameWidthArg (argAt e 0) (argAt e 2) then
    peelAddrGo e.appArg!
  else if e.isAppOfArity ``BitVec.ofNat 2 then
    let t := e.appArg!
    let t := match binOp6? t ``HShiftRight.hShiftRight with
      | some (lhs, sh) => if natLitEq sh 0 then lhs else t
      | none => t
    if t.isAppOfArity ``BitVec.toNat 2 then peelAddrGo t.appArg! else e
  else e

/-- Peel identity wrappers a stepper leaves around addresses: `setWidth w x` at the same width,
`extractLsb' 0 w x` at the same width, `ofNat w (x.toNat >>> 0)`, `ofNat w x.toNat`. Candidates
only: the kernel proves the result. -/
def peelAddr (e : Expr) : Expr :=
  peelAddrGo e

private partial def intSumGo? (t : Expr) : Option (Expr × Int) :=
  if t.isAppOfArity ``BitVec.toInt 2 then some (t.appArg!, 0)
  else match binOp6? t ``HAdd.hAdd with
    | some (lhs, rhs) =>
      match intLit? rhs, intSumGo? lhs with
      | some c, some (x, d) => some (x, c + d)
      | _, _ => none
    | none => none

/-- `BitVec.ofInt w (x.toInt + c₁ + … )` (signed displacements, e.g. X64 `2(%rsp)`) is
`x + Σ cᵢ`. -/
def intSum? (t : Expr) : Option (Expr × Int) :=
  intSumGo? t

/-- Evaluate a closed `Nat` constant expression (`n`, `a + b`, `a * b`) for heuristic offset
decomposition (e.g. `BitVec.ofNat 64 (8 + 4)` produced by `IsArray.split`). -/
private partial def natConst? (e : Expr) : Option Nat :=
  match FC.natLit? e with
  | some n => some n
  | none =>
    match binOp6? e ``HAdd.hAdd with
    | some (a, b) => return (← natConst? a) + (← natConst? b)
    | none =>
      match binOp6? e ``HMul.hMul with
      | some (a, b) => return (← natConst? a) * (← natConst? b)
      | none => none

private partial def addNatTerms (ax : Affine) (e : Expr) : Affine :=
  match natConst? e with
  | some n => { ax with const := ax.const + n }
  | none =>
    match binOp6? e ``HAdd.hAdd with
    | some (a, b) => addNatTerms (addNatTerms ax a) b
    | none => { ax with syms := ax.syms.push e }

@[noinline] private def natBinE (op hInst inst : Name) (a b : Expr) : Expr :=
  let n := mkConst ``Nat
  mkApp6 (mkConst op [.zero, .zero, .zero]) n n n
    (mkApp2 (mkConst hInst [.zero]) n (mkConst inst)) a b

@[noinline] private def natRelE (op inst : Name) (a b : Expr) : Expr :=
  mkApp4 (mkConst op [.zero]) (mkConst ``Nat) (mkConst inst) a b

@[noinline] private def natMulExpr (s : Nat) (x : Expr) : Expr :=
  natBinE ``HMul.hMul ``instHMul ``instMulNat (mkNatLit s) x

@[noinline] private def mkBvToNat (w : Nat) (x : Expr) : Expr :=
  mkApp2 (mkConst ``BitVec.toNat) (mkNatLit w) x

/-- Match `BitVec.setWidth 64 x` or `BitVec.zeroExtend 64 x` where `x : BitVec 32`. -/
private def u32Widened64? (e : Expr) : Option Expr :=
  if (e.isAppOfArity ``BitVec.setWidth 3 || e.isAppOfArity ``BitVec.zeroExtend 3) &&
      natLitEq (argAt e 0) 32 && natLitEq (argAt e 1) 64 then
    some e.appArg!
  else none

private def mkScaled32 (s : Nat) (x : Expr) : Option Expr :=
  if s < 2 ^ 32 then
    let tn := mkBvToNat 32 x
    some (if s == 1 then tn else natMulExpr s tn)
  else none

/-- Match a `BitVec 32 → 64` widened or scaled summand (`setWidth 64 x`, `setWidth 64 x * s`,
`s * setWidth 64 x`, `setWidth 64 x <<< sh` for `s < 2 ^ 32` / `sh < 32`) as an exact
non-wrapping `Nat` offset `s * x.toNat` (or `x.toNat` when `s = 1`). -/
private def scaledBv32Offset? (e : Expr) : Option Expr :=
  if let some x := u32Widened64? e then
    some (mkBvToNat 32 x)
  else match binOp6? e ``HMul.hMul with
  | some (a, b) =>
    if let (some x, some s) := (u32Widened64? a, FC.natLit? b) then mkScaled32 s x
    else if let (some s, some x) := (FC.natLit? a, u32Widened64? b) then mkScaled32 s x
    else none
  | none =>
    match binOp6? e ``HShiftLeft.hShiftLeft with
    | some (a, b) =>
      if let (some x, some sh) := (u32Widened64? a, FC.natLit? b) then
        if sh < 32 then mkScaled32 (2 ^ sh) x else none
      else none
    | none => none

private def isBv64Ty (ty : Expr) : Bool :=
  let ty := ty.consumeMData
  ty.isAppOfArity ``BitVec 1 && natLitEq ty.appArg! 64

private def mkScaled64 (s : Nat) (k : Expr) : Option Expr :=
  if s == 4 || s == 8 then some (natMulExpr s (mkBvToNat 64 k)) else none

/-- Match a `BitVec 64` stride-4 or stride-8 scaled summand (`k * 4#64`, `4#64 * k`, `k * 8#64`,
`8#64 * k`, `k <<< 2#64`, `k <<< 3#64`, or `Nat` shift equivalents) as `s * k.toNat` (guarded
by `s * k.toNat < 2 ^ 64` in `offsetChecked?`). -/
private def scaledBv64Offset? (e : Expr) : Option Expr :=
  match binOp6? e ``HMul.hMul with
  | some (a, b) =>
    if isBv64Ty (argAt e 0) then
      if let some s := FC.natLit? b then mkScaled64 s a
      else if let some s := FC.natLit? a then mkScaled64 s b
      else none
    else none
  | none =>
    match binOp6? e ``HShiftLeft.hShiftLeft with
    | some (a, b) =>
      if isBv64Ty (argAt e 0) && isBv64Ty (argAt e 2) then
        if let some sh := FC.natLit? b then
          if sh == 2 || sh == 3 then some (natMulExpr (2 ^ sh) (mkBvToNat 64 a)) else none
        else none
      else none
    | none => none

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
  else match binOp6? y ``HAdd.hAdd with
  | some (a, b) =>
    (addBv64Offset? ax a useBv64).bind fun ax1 => addBv64Offset? ax1 b useBv64
  | none => none

private partial def decompGo (e0 : Expr) (useBv64 : Bool) : Affine :=
  let e := peelAddrGo e0
  if e.isAppOfArity ``BitVec.ofInt 2 then
    match intSumGo? e.appArg! with
    | some (x, c) => let ax := decompGo x useBv64; { ax with const := ax.const + c }
    | none => { base := e }
  else match binOp6? e ``HAdd.hAdd with
  | some (x, y) =>
    let ax := decompGo x useBv64
    match addBv64Offset? ax y useBv64 with
    | some ax' => ax'
    | none =>
      -- a symbolic bit-vector summand (`a + i`, a loop index): offset `i.toNat`
      let ty := argAt e 0
      if ty.isAppOfArity ``BitVec 1 then
        { ax with syms := ax.syms.push (mkApp2 (mkConst ``BitVec.toNat) ty.appArg! y) }
      else { base := e }
  | none =>
    match binOp6? e ``HSub.hSub with
    | some (x, y) =>
      let ax := decompGo x useBv64
      match FC.natLit? y with
      | some n => { ax with const := ax.const - n }
      | none => { base := e }
    | none => { base := e }

/-- Address decomposition into `base + const + Σ syms`.
Contract: **heuristic only** — looks through `setWidth`, `ofInt (x.toInt + c)`, `toNat`, scaled
`BitVec 32 → 64` offsets (and guarded `BitVec 64` offsets when `useBv64`), etc. to guess a
candidate offset that the caller then proves through the kernel (`proveArgEq?`). A wrong guess
only costs a failed proof attempt. Must **not** be used in `matchAtom`'s syntactic filter. -/
def decomp (e0 : Expr) (useBv64 : Bool := false) : Affine :=
  decompGo e0 useBv64

private partial def sumNatTermsGo (terms : Array Expr) (i : Nat) (acc : Expr) : Expr :=
  if h : i < terms.size then
    sumNatTermsGo terms (i + 1) (natBinE ``HAdd.hAdd ``instHAdd ``instAddNat acc terms[i])
  else acc

private def sumNatTerms (terms : Array Expr) : Expr :=
  if h : 0 < terms.size then sumNatTermsGo terms 1 terms[0] else mkNatLit 0

private partial def exprIdxOfGo (xs : Array Expr) (x : Expr) (i : Nat) : Option Nat :=
  if h : i < xs.size then
    if xs[i] == x then some i else exprIdxOfGo xs x (i + 1)
  else none

private partial def cancelSymsGo (bSyms : Array Expr) (i : Nat)
    (rest unmatchedB : Array Expr) : Array Expr × Array Expr :=
  if h : i < bSyms.size then
    let s := bSyms[i]
    match exprIdxOfGo rest s 0 with
    | some idx => cancelSymsGo bSyms (i + 1) (rest.eraseIdx! idx) unmatchedB
    | none => cancelSymsGo bSyms (i + 1) rest (unmatchedB.push s)
  else (rest, unmatchedB)

private partial def symsGroundGo (xs : Array Expr) (i : Nat) : Bool :=
  if h : i < xs.size then
    let x := xs[i]
    if x.hasExprMVar || !x.hasFVar then false else symsGroundGo xs (i + 1)
  else true

/-- Compute the candidate offset `da - db` assuming `db` and `da` share the same base. -/
@[noinline] private def offsetSameBase? (db da : Affine) : Option Expr :=
  let (rest, unmatchedB) := cancelSymsGo db.syms 0 da.syms #[]
  let d : Int := (da.const - db.const).bmod (2 ^ 64)
  if unmatchedB.isEmpty then
    if d < 0 then none
    else
      let terms := if d == 0 && !rest.isEmpty then rest else rest.push (mkNatLit d.toNat)
      some (sumNatTerms terms)
  else
    -- same-base symbolic subtraction (e.g. `a + u32VarBytes mv` vs `a + 4 * mv`): only when
    -- both sides have ground symbolic (FVar-bearing) terms; `offsetChecked?` checks `neg ≤ pos`
    if rest.isEmpty || !symsGroundGo rest 0 || !symsGroundGo unmatchedB 0 then none
    else
      let posTerms := if d > 0 then rest.push (mkNatLit d.toNat) else rest
      let negTerms := if d < 0 then unmatchedB.push (mkNatLit (-d).toNat) else unmatchedB
      if posTerms.isEmpty then none
      else some (natBinE ``HSub.hSub ``instHSub ``instSubNat
        (sumNatTerms posTerms) (sumNatTerms negTerms))

private partial def expandSibsGo (ax : Affine) (sibs : Array Expr) (useBv64 : Bool) (i : Nat)
    (out : Array Affine) : Array Affine :=
  if h : i < sibs.size then
    let d := decompGo sibs[i] useBv64
    let out' := if d.base != ax.base then
        out.push {
          base := d.base
          const := ax.const + d.const
          syms := d.syms ++ ax.syms
          guards := d.guards ++ ax.guards
        }
      else out
    expandSibsGo ax sibs useBv64 (i + 1) out'
  else out

private partial def findSameBase (bExps aExps : Array Affine) (i j : Nat) :
    Option (Affine × Affine) :=
  if hi : i < bExps.size then
    if hj : j < aExps.size then
      let bx := bExps[i]
      let ax := aExps[j]
      if bx.base == ax.base then some (bx, ax) else findSameBase bExps aExps i (j + 1)
    else findSameBase bExps aExps (i + 1) 0
  else none

private partial def pushBasesGo (xs : Array Affine) (i : Nat) (acc : Array Expr) : Array Expr :=
  if h : i < xs.size then pushBasesGo xs (i + 1) (acc.push xs[i].base) else acc

private partial def findSameRoot (bExps aExps : Array Affine) (roots : Array (Option Expr))
    (nB i j : Nat) : Option (Affine × Affine) :=
  if hi : i < nB then
    match roots[i]! with
    | some rb =>
      if hj : j < aExps.size then
        match roots[nB + j]! with
        | some ra =>
          if ra == rb then
            let bx := bExps[i]!
            some (bx, { aExps[j] with base := bx.base })
          else findSameRoot bExps aExps roots nB i (j + 1)
        | none => findSameRoot bExps aExps roots nB i (j + 1)
      else findSameRoot bExps aExps roots nB (i + 1) 0
    | none => findSameRoot bExps aExps roots nB (i + 1) 0
  else none

/-- Read-only E-graph alignment for two syntactically distinct bases (`db.base != da.base`).
Recognises direct equivalence-class aliases (`p = q`) and one-step affine aliases (`p = q + c`,
`p = q + off`) without mutating the E-graph or calling `Grind.solve`. -/
@[noinline] private def alignBasesViaEGraph? (db da : Affine) (useBv64 : Bool := false) :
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
  let bExps := match bInfo? with
    | none => #[db]
    | some (_, sibs) => expandSibsGo db sibs useBv64 0 #[db]
  let aExps := match aInfo? with
    | none => #[da]
    | some (_, sibs) => expandSibsGo da sibs useBv64 0 #[da]
  if bExps.size == 1 && aExps.size == 1 then return none
  if let some pair := findSameBase bExps aExps 0 0 then
    return some pair
  let allBases := pushBasesGo aExps 0 (pushBasesGo bExps 0 #[])
  let roots ← FC.FastProp.egraphRoots egoal allBases
  return findSameRoot bExps aExps roots bExps.size 0 0

private partial def checkBv64GuardsGo (guards : Array Expr) (u64Bound : Expr) (i : Nat)
    (checked : Array Expr) : FC.GrindContextM Bool := do
  if h : i < guards.size then
    let gTerm := guards[i]
    if (exprIdxOfGo checked gTerm 0).isSome then
      checkBv64GuardsGo guards u64Bound (i + 1) checked
    else
      if (← FC.discharge? (natRelE ``LT.lt ``instLTNat gTerm u64Bound)).isNone then
        return false
      checkBv64GuardsGo guards u64Bound (i + 1) (checked.push gTerm)
  else return true

@[noinline] private def checkBv64Guards (guards : Array Expr) : FC.GrindContextM Bool := do
  if guards.isEmpty then return true
  let n := mkConst ``Nat
  let powInst := mkApp2 (mkConst ``instPowNat [.zero]) n (mkConst ``instNatPowNat)
  let u64Bound := mkApp6 (mkConst ``HPow.hPow [.zero, .zero, .zero]) n n n
    (mkApp3 (mkConst ``instHPow [.zero, .zero]) n n powInst) (mkNatLit 2) (mkNatLit 64)
  checkBv64GuardsGo guards u64Bound 0 #[]

@[noinline] private def decompPairMeta (b a : Expr) (useBv64 : Bool) : MetaM (Affine × Affine) := do
  let db := decompGo (← zetaReduce (← instantiateMVars b)) useBv64
  let da := decompGo (← zetaReduce (← instantiateMVars a)) useBv64
  return (db, da)

@[noinline] private def fallbackOffsetMeta (a b : Expr) : MetaM (Option Expr) :=
  return some (← mkAppM ``BitVec.toNat #[← mkAppM ``HSub.hSub #[a, b]])

@[noinline] private def alignBases? (db da : Affine) (useBv64 : Bool) :
    FC.GrindContextM (Option (Affine × Affine)) := do
  if db.base == da.base then return some (db, da)
  if let some pair ← alignBasesViaEGraph? db da useBv64 then return some pair
  if (← FC.proveArgEq? db.base da.base (useSolver := false)).isSome then
    return some (db, { da with base := db.base })
  return none

@[noinline] private def offsetCheckedCore? (b a : Expr) (useBv64 : Bool) :
    FC.GrindContextM (Bool × Option Expr) := do
  let (db, da) ← FC.withCtx (decompPairMeta b a useBv64)
  let initGuards := !db.guards.isEmpty || !da.guards.isEmpty
  let some (db', da') ← alignBases? db da useBv64 |
    if initGuards then return (true, none)
    return (false, ← FC.withCtx (fallbackOffsetMeta a b))
  let allGuards := db'.guards ++ da'.guards
  let usedGuards := initGuards || !allGuards.isEmpty
  if useBv64 then
    unless ← checkBv64Guards allGuards do return (true, none)
  let some off := offsetSameBase? db' da' | return (usedGuards, none)
  if let some (pos, neg) := binOp6? off ``HSub.hSub then
    let some _ ← FC.discharge? (natRelE ``LE.le ``instLENat neg pos) |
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
  let (db, da) ← decompPairMeta b a false
  return db.base != da.base || !db.syms.isEmpty || !da.syms.isEmpty

end FC.Addr
