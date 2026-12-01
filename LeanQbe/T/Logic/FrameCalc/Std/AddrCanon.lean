module

meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.Std.Addr
import LeanQbe.T.Logic.Mem
import Kraken.SeparationMem

/-!
# `framecalc` Canonical Address Index, Relevance Pruning, and `distinct?`

Provides untrusted structural polynomial reification (`Poly`, `reifyBv64Poly`, `CanonAddr`),
per-epoch E-graph base-pointer bucketing (`AddrIndex`), exact polynomial distinctness
rejection (`distinct?`), and Tier 3 relevance pruning (`mayOwnAddr?`, `mayOwn?`, `mayAliasBv64?`)
over `FVarUnionFind` components.
-/

set_option autoImplicit false

meta section

namespace FC.AddrCanon

open Lean Meta

abbrev addrGrindConfig := FC.addrGrindConfig

/-! ## Polynomial Representation over `BitVec 64` Ring / `Nat` Preimages -/

/-- A monomial is a sorted product of atomic expressions (`BitVec 64` atoms or `Nat` preimages). -/
abbrev Mono := Array Expr

/-- Linear combination `const + Σ coeffᵢ * monoᵢ` with exact `Int` coefficients. -/
structure Poly where
  const : Int := 0
  terms : Array (Mono × Int) := #[]
  deriving Inhabited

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

def Poly.constOf (c : Int) : Poly := { const := c, terms := #[] }

def Poly.atom (e : Expr) : Poly := { const := 0, terms := #[(#[e], 1)] }

def Poly.addTerm (p : Poly) (m : Mono) (c : Int) : Poly :=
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

def Poly.add (p q : Poly) : Poly :=
  q.terms.foldl (fun acc (m, c) => acc.addTerm m c) { p with const := p.const + q.const }

def Poly.scale (k : Int) (p : Poly) : Poly :=
  if k == 0 then {}
  else { const := k * p.const, terms := p.terms.map fun (m, c) => (m, k * c) }

def Poly.sub (p q : Poly) : Poly :=
  p.add (q.scale (-1))

def Poly.mul (p q : Poly) : Poly := Id.run do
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
def signedMod64 (c : Int) : Int :=
  let m : Int := Int.ofNat (2 ^ 64)
  let half : Int := Int.ofNat (2 ^ 63)
  let r := c % m
  if r ≥ half then r - m else r

/-- True iff `p` reduces modulo `2^64` to a non-zero constant (all monomial coefficients are `0`
mod `2^64` and `const % 2^64 ≠ 0`). -/
def Poly.isNonZeroConstMod64 (p : Poly) : Bool :=
  signedMod64 p.const != 0 &&
    p.terms.all fun (_, c) => signedMod64 c == 0

private def mkOfNat64 (t : Expr) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) t

private def mkToNat (w x : Expr) : Expr :=
  mkApp2 (mkConst ``BitVec.toNat) w x

private def liftNatPolyToBv64 (p : Poly) : Poly :=
  { const := p.const
    terms := p.terms.map fun (m, c) => (m.map mkOfNat64, c) }

/-- Reify a `Nat` expression into a `Poly` whose atoms are `Nat` expressions. -/
partial def reifyNatPoly (e0 : Expr) : Poly :=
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
    else e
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
partial def reifyBv64Poly (e0 : Expr) : Poly :=
  let e := peelBv64Exact e0
  if let some n := FC.natLit? e then
    Poly.constOf (Int.ofNat n)
  else if e.isAppOfArity ``BitVec.ofNat 2 && FC.natLit? (e.getArg! 0) == some 64 then
    liftNatPolyToBv64 (reifyNatPoly (e.getArg! 1))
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
      else if w < 64 then Poly.atom (mkOfNat64 (mkToNat wE y))
      else Poly.atom e
    | none => Poly.atom e
  else if e.isAppOfArity ``HAdd.hAdd 6 && isBv64Type (e.getArg! 0) &&
      e.getArg! 1 == e.getArg! 0 && e.getArg! 2 == e.getArg! 0 then
    (reifyBv64Poly (e.getArg! 4)).add (reifyBv64Poly (e.getArg! 5))
  else if e.isAppOfArity ``HSub.hSub 6 && isBv64Type (e.getArg! 0) &&
      e.getArg! 1 == e.getArg! 0 && e.getArg! 2 == e.getArg! 0 then
    (reifyBv64Poly (e.getArg! 4)).sub (reifyBv64Poly (e.getArg! 5))
  else if e.isAppOfArity ``Neg.neg 3 && isBv64Type (e.getArg! 0) then
    (reifyBv64Poly (e.getArg! 2)).scale (-1)
  else if e.isAppOfArity ``HMul.hMul 6 && isBv64Type (e.getArg! 0) &&
      e.getArg! 1 == e.getArg! 0 && e.getArg! 2 == e.getArg! 0 then
    (reifyBv64Poly (e.getArg! 4)).mul (reifyBv64Poly (e.getArg! 5))
  else if e.isAppOfArity ``HShiftLeft.hShiftLeft 6 && isBv64Type (e.getArg! 0) &&
      isBv64Type (e.getArg! 2) then
    let lhs := e.getArg! 4
    let rhs := e.getArg! 5
    let sh? := FC.Wnf.evalConstNat? rhs <|>
      (if rhs.isAppOfArity ``BitVec.ofNat 2 then FC.Wnf.evalConstNat? (rhs.getArg! 1)
       else if rhs.isAppOfArity ``OfNat.ofNat 3 then FC.Wnf.evalConstNat? (rhs.getArg! 1)
       else none)
    match sh? with
    | some sh =>
      if sh < 64 then (reifyBv64Poly lhs).scale (Int.ofNat (2 ^ sh))
      else Poly.atom e
    | none => Poly.atom e
  else
    Poly.atom e

private def atomToNatPreimage (a : Expr) : Expr :=
  if a.isAppOfArity ``BitVec.ofNat 2 && FC.natLit? (a.getArg! 0) == some 64 then
    a.getArg! 1
  else
    mkToNat (mkNatLit 64) a

private def mkNatMul (a b : Expr) : MetaM Expr := mkAppM ``HMul.hMul #[a, b]
private def mkNatAdd (a b : Expr) : MetaM Expr := mkAppM ``HAdd.hAdd #[a, b]

private def monoToNatExpr (m : Mono) : MetaM Expr := do
  let preimages := m.map atomToNatPreimage
  let some f0 := preimages[0]? | return mkNatLit 1
  preimages.extract 1 preimages.size |>.foldlM mkNatMul f0

/-- Build `(pos?, neg?)` parts of a `Poly` after dividing each coefficient by stride `n`.
Returns `.error rem` if any coefficient has non-zero residue modulo `n`. -/
def polyDivByStride (p : Poly) (n : Nat) :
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
structure CanonAddr where
  base?      : Option Expr
  altBases   : Array Expr
  poly       : Poly
  fullPoly   : Poly
  fvars      : Array FVarId
  isConst    : Bool
  isFallback : Bool
  deriving Inhabited

initialize canonCacheRef : IO.Ref (Std.HashMap Expr CanonAddr) ← IO.mkRef {}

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
def canonAddr (e0 : Expr) : MetaM CanonAddr := do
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
      missing.mapM fun e => do
        let mut k ← Meta.Grind.shareCommon e
        if !(← Meta.Grind.alreadyInternalized k) then
          k ← Meta.Grind.shareCommon (← Meta.Grind.canon e)
          if !(← Meta.Grind.alreadyInternalized k) then
            return (none, false)
        let root ← Meta.Grind.getRoot k
        let pinned ← Meta.Grind.foldEqc k false fun node acc => do
          if acc then return true
          return (FC.natLit? node.self).isSome
        return (some root, pinned)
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
def distinct? (a b : Expr) : FC.GrindContextM Bool := FC.withCtx do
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
def mayOwnAddr? (b a : Expr) : FC.GrindContextM Bool := FC.withCtx do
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
  return false

/-- Relevance gate for `proveArgEq?` on `BitVec 64`: like `mayOwnAddr?`, plus if one side is a
closed constant (`isConst`) we allow the solver (handles e.g. `x < 1 → x.setWidth 64 = 0#64`),
and if `distinct? a b` holds we reject immediately. -/
def mayAliasBv64? (a b : Expr) : FC.GrindContextM Bool := FC.withCtx do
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
def mayOwn? (src tgt : Expr) : FC.GrindContextM Bool := FC.withCtx do
  unless framecalc.addr.prune.get (← getOptions) do return true
  let some b := standardSpatialAddr? src | return true
  let some a ← targetAddr? tgt | return true
  mayOwnAddr? b a

/-- Return the canonical E-graph base root key for `b` (for bucketing source atoms in
`Bytes.bytesMerge`). -/
def baseBucketKey? (b : Expr) : FC.GrindContextM (Option Expr) := FC.withCtx do
  if b.hasExprMVar then return none
  let cb ← canonAddr b
  let some base := cb.base? | return none
  let infos ← queryEGraphBaseInfo #[base]
  return infos[0]!.1

initialize
  FC.addrDistinctHookRef.set distinct?
  FC.addrMayAliasBv64HookRef.set mayAliasBv64?
  FC.addrMayOwnHookRef.set mayOwn?
  FC.addrMayOwnAddrHookRef.set mayOwnAddr?
  FC.addrBaseBucketKeyHookRef.set baseBucketKey?

end FC.AddrCanon
