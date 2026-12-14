module

import LeanQbe.T.Logic.FrameCalc.FastPropLemmas
public meta import Lean.Meta.Tactic.Grind.Main

/-!
# `framecalc` affine `BitVec` normalizer, `BitVec.toNat` steps, and E-graph address helpers

Direct kernel proof builder for exact affine `BitVec` equalities/disequalities, `BitVec.toNat`
shift/mask/widening rewrites, and read-only `Meta.Grind.GoalM` E-graph equivalence-class queries
used by `LeanQbe.T.Logic.FrameCalc.FastProp`.
-/

set_option autoImplicit false

meta section

namespace FC.FastPropBv

open Lean Meta

/-! ### Shared `Expr` helpers & read-only `GoalM` E-graph queries -/

@[noinline] public meta def isAppArity (e : Expr) (n : Name) (k : Nat) : Bool :=
  e.isAppOfArity n k

@[noinline] public meta def argAt (e : Expr) (i : Nat) : Expr :=
  e.getArg! i

@[noinline] public meta def lvl0 (e : Expr) : Level :=
  match e.getAppFn with
  | .const _ (u :: _) => u
  | _ => Level.zero

@[noinline] public meta def natLitOf? (e : Expr) : Option Nat :=
  e.nat? <|> e.rawNatLit?

@[noinline] public meta def k0 (n : Name) : Expr :=
  mkConst n

@[noinline] public meta def mkNatRefl (a : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) a

@[noinline] public meta def mkBoolRefl (b : Name) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst b)

@[noinline] private def fcBV (s : String) : Expr :=
  mkConst (.mkStr3 "FC" "BV" s)

@[noinline] public meta def fcNat (s : String) : Expr :=
  mkConst (.mkStr3 "FC" "NatFast" s)

@[noinline] public meta def mkStdNatBinFn (hCls instCls instNat : Name) : Expr :=
  let nat := k0 ``Nat
  mkApp4 (mkConst hCls [Level.zero, Level.zero, Level.zero]) nat nat nat
    (mkApp2 (mkConst instCls [Level.zero]) nat (k0 instNat))

@[noinline] public meta def mkNatDiv (a b : Expr) : Expr :=
  mkApp2 (mkStdNatBinFn ``HDiv.hDiv ``instHDiv ``Nat.instDiv) a b

@[noinline] public meta def mkNatMod (a b : Expr) : Expr :=
  mkApp2 (mkStdNatBinFn ``HMod.hMod ``instHMod ``Nat.instMod) a b

@[noinline] public meta def mkBVTy (w : Nat) : Expr :=
  mkApp (mkConst ``BitVec) (mkNatLit w)

@[noinline] public meta def mkCongrArg1 (aTy bTy a a' f h : Expr) : Expr :=
  mkApp6 (mkConst ``congrArg [Level.one, Level.one]) aTy bTy a a' f h

/-- Combine side equalities `a = a'` and `b = b'` across `f : argTy → argTy → resTy` where
`argTy, resTy : Sort 1` (`BitVec w`, `Nat`, or `Prop`). -/
@[noinline] public meta def mkBinCongr1? (argTy resTy f a a' b b' : Expr)
    (ha? hb? : Option Expr) : Option Expr :=
  let fnTy := mkForall `_ .default argTy resTy
  match ha?, hb? with
  | none, none => none
  | some ha, none =>
    let hf := mkCongrArg1 argTy fnTy a a' f ha
    let beta := Expr.lam `_ argTy resTy .default
    some <| mkApp6 (mkConst ``congrFun [Level.one, Level.one])
      argTy beta (mkApp f a) (mkApp f a') hf b
  | none, some hb =>
    some <| mkCongrArg1 argTy resTy b b' (mkApp f a) hb
  | some ha, some hb =>
    let hf := mkCongrArg1 argTy fnTy a a' f ha
    some <| mkApp8 (mkConst ``congr [Level.one, Level.one])
      argTy resTy (mkApp f a) (mkApp f a') b b' hf hb

@[noinline] public meta def bitVecWidth? (ty : Expr) : Option Nat :=
  let ty := ty.consumeMData
  if isAppArity ty ``BitVec 1 then
    match natLitOf? ty.appArg! with
    | some w => if w > 0 && w ≤ 128 then some w else none
    | none => none
  else if isAppArity ty `LeanQbe.T.Val 1 then
    let t := ty.appArg!.consumeMData
    if isAppArity t `LeanQbe.T.Ty.bits 1 then
      match natLitOf? t.appArg! with
      | some w => if w > 0 && w ≤ 128 then some w else none
      | none => none
    else if t.isConstOf `LeanQbe.T.i64 then some 64
    else if t.isConstOf `LeanQbe.T.i32 then some 32
    else if t.isConstOf `LeanQbe.T.i16 then some 16
    else if t.isConstOf `LeanQbe.T.i8 then some 8
    else none
  else none

/-- True when `egoal` is still in its initial empty state (no user terms or facts added). -/
@[inline] public meta def isEmptyEGoal (g : Meta.Grind.Goal) : Bool :=
  g.nextIdx ≤ 6 && g.facts.isEmpty && !g.inconsistent

/-- Read-only lookup of `e`'s internalized key in the E-graph. Never mutates `egoal`. -/
@[noinline] public meta def findKey? (e : Expr) (useCanon : Bool := true) :
    Meta.Grind.GoalM (Option Expr) := do
  let g ← get
  if g.nextIdx ≤ 6 && g.facts.isEmpty && !g.inconsistent then return none
  if e.hasExprMVar then return none
  let k ← Meta.Grind.shareCommon e
  if ← Meta.Grind.alreadyInternalized k then return some k
  if !useCanon then return none
  unless e.isApp || e.isProj || e.isMData do return none
  let ec ← Meta.Grind.canon e
  if ec == e then return none
  let k' ← Meta.Grind.shareCommon ec
  if ← Meta.Grind.alreadyInternalized k' then return some k'
  return none

/-- Single shared read-only E-graph equivalence-class node collector (up to `limit` nodes). -/
@[noinline] public meta def collectEqcNodes (key : Expr) (limit : Nat := 64) :
    Meta.Grind.GoalM (Array Expr) := do
  let (acc, _) ← Meta.Grind.foldEqc key ((#[], 0) : Array Expr × Nat) fun node (a, n) => do
    if n ≥ limit then return (a, n)
    return (a.push node.self, n + 1)
  return acc

@[noinline] public meta def egraphSameClassGoal? (a b : Expr) :
    Meta.Grind.GoalM (Option Expr) := do
  let some ka ← findKey? a | return none
  let some kb ← findKey? b | return none
  unless ← Meta.Grind.isEqv ka kb do return none
  return some (← Meta.Grind.mkEqProof ka kb)

@[noinline] public meta partial def egraphRootsGoal (es : Array Expr) (i : Nat := 0)
    (acc : Array (Option Expr) := #[]) : Meta.Grind.GoalM (Array (Option Expr)) := do
  if h : i < es.size then
    let r? ← match ← findKey? es[i] with
      | some k => pure (some (← Meta.Grind.getRoot k))
      | none => pure none
    egraphRootsGoal es (i + 1) (acc.push r?)
  else return acc

@[noinline] private def filterAddrSibs (k e : Expr) (nodes : Array Expr) : Array Expr :=
  nodes.filter fun cand =>
    cand != k && cand != e &&
      (isAppArity cand ``HAdd.hAdd 6 || isAppArity cand ``HSub.hSub 6 ||
       isAppArity cand ``BitVec.ofInt 2 || isAppArity cand ``BitVec.setWidth 3)

@[noinline] public meta partial def egraphAddrClassesGoal (es : Array Expr) (limit : Nat)
    (i : Nat := 0) (acc : Array (Option (Expr × Array Expr)) := #[]) :
    Meta.Grind.GoalM (Array (Option (Expr × Array Expr))) := do
  if h : i < es.size then
    let e := es[i]
    let item? ← match ← findKey? e with
      | none => pure none
      | some k =>
        let root ← Meta.Grind.getRoot k
        let nodes ← collectEqcNodes k limit
        pure (some (root, filterAddrSibs k e nodes))
    egraphAddrClassesGoal es limit (i + 1) (acc.push item?)
  else return acc

/-! ### `BitVec` affine normalizer & direct equality/disequality proof builder -/

@[noinline] private def mkBVOfNat (w n : Nat) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit n)

@[noinline] private def mkBVAddFn (w : Nat) : Expr :=
  let bvTy := mkBVTy w
  let inst := mkApp2 (mkConst ``instHAdd [Level.zero]) bvTy
    (mkApp (mkConst ``BitVec.instAdd) (mkNatLit w))
  mkApp4 (mkConst ``HAdd.hAdd [Level.zero, Level.zero, Level.zero]) bvTy bvTy bvTy inst

@[noinline] private def mkBVAdd (w : Nat) (x y : Expr) : Expr :=
  mkApp2 (mkBVAddFn w) x y

@[noinline] private def mkBVMulFn (w : Nat) : Expr :=
  let bvTy := mkBVTy w
  let inst := mkApp2 (mkConst ``instHMul [Level.zero]) bvTy
    (mkApp (mkConst ``BitVec.instMul) (mkNatLit w))
  mkApp4 (mkConst ``HMul.hMul [Level.zero, Level.zero, Level.zero]) bvTy bvTy bvTy inst

@[noinline] private def mkBVMul (w : Nat) (x y : Expr) : Expr :=
  mkApp2 (mkBVMulFn w) x y

@[noinline] private def mkBVNatShlFn (w : Nat) : Expr :=
  let bvTy := mkBVTy w
  let inst := mkApp (mkConst ``BitVec.instHShiftLeftNat) (mkNatLit w)
  mkApp4 (mkConst ``HShiftLeft.hShiftLeft [Level.zero, Level.zero, Level.zero])
    bvTy (mkConst ``Nat) bvTy inst

@[noinline] private def mkBVBvShlFn (w ws : Nat) : Expr :=
  let bvTy := mkBVTy w
  let sTy := mkBVTy ws
  let inst := mkApp2 (mkConst ``BitVec.instHShiftLeft) (mkNatLit w) (mkNatLit ws)
  mkApp4 (mkConst ``HShiftLeft.hShiftLeft [Level.zero, Level.zero, Level.zero]) bvTy sTy bvTy inst

@[noinline] private def mkBVRefl (bvTy a : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) bvTy a

@[noinline] private def mkBVSymm (bvTy a b h : Expr) : Expr :=
  mkApp4 (mkConst ``Eq.symm [Level.one]) bvTy a b h

@[noinline] private def mkBVTrans (bvTy a b c h1 h2 : Expr) : Expr :=
  mkApp6 (mkConst ``Eq.trans [Level.one]) bvTy a b c h1 h2

private def chainBVEq (bvTy a b c : Expr) (h1? h2? : Option Expr) : Option Expr :=
  match h1?, h2? with
  | none, none => none
  | some h1, none => some h1
  | none, some h2 => some h2
  | some h1, some h2 => some (mkBVTrans bvTy a b c h1 h2)

@[noinline] private def isBVLitHead (w : Nat) (e : Expr) : Bool :=
  ((isAppArity e ``OfNat.ofNat 3 || isAppArity e ``Nat.cast 3 ||
      isAppArity e ``NatCast.natCast 3) &&
    bitVecWidth? (argAt e 0) == some w) ||
  (isAppArity e ``BitVec.ofNat 2 && natLitOf? (argAt e 0) == some w)

@[noinline] private def isBVAddSub (w : Nat) (e : Expr) : Bool :=
  (isAppArity e ``HAdd.hAdd 6 || isAppArity e ``HSub.hSub 6) &&
    bitVecWidth? (argAt e 0) == some w &&
    bitVecWidth? (argAt e 1) == some w && bitVecWidth? (argAt e 2) == some w

@[noinline] private def pickBVAliasPure (w : Nat) (key e : Expr) (nodes : Array Expr) :
    Option Expr :=
  let rec go (i : Nat) (addSub? : Option Expr) : Option Expr :=
    if h : i < nodes.size then
      let cand := nodes[i]
      if cand == key || cand == e then go (i + 1) addSub?
      else if isBVLitHead w cand then some cand
      else if addSub?.isNone && isBVAddSub w cand &&
          argAt cand 4 != key && argAt cand 4 != e &&
          argAt cand 5 != key && argAt cand 5 != e then
        go (i + 1) (some cand)
      else go (i + 1) addSub?
    else addSub?
  go 0 none

@[noinline] private def egraphBVAliasGoal? (w : Nat) (e : Expr) :
    Meta.Grind.GoalM (Option (Expr × Expr)) := do
  let some key ← findKey? e | return none
  let some alt := pickBVAliasPure w key e (← collectEqcNodes key 64) | return none
  return some (alt, ← Meta.Grind.mkEqProof key alt)

private structure AffineNorm where
  base? : Option Expr
  off   : Nat
  pf?   : Option Expr

@[noinline] private def AffineNorm.normExpr (w : Nat) (n : AffineNorm) : Expr :=
  match n.base? with
  | none => mkBVOfNat w n.off
  | some b => if n.off == 0 then b else mkBVAdd w b (mkBVOfNat w n.off)

@[noinline] private def mkConstOffFold (w : Nat) (bvTy e mid : Expr) (hCongr? : Option Expr)
    (thm : String) (aOff bOff c : Nat) : AffineNorm :=
  let cLit := mkNatLit c
  let hFold := mkApp5 (fcBV thm) (mkNatLit w) (mkNatLit aOff) (mkNatLit bOff) cLit (mkNatRefl cLit)
  { base? := none, off := c, pf? := chainBVEq bvTy e mid (mkBVOfNat w c) hCongr? (some hFold) }

@[noinline] private def mkBaseOffFold (w : Nat) (bvTy e mid x baseOut : Expr)
    (hCongr? : Option Expr) (thmZero thmNonZero : String) (aOff bOff c : Nat) : AffineNorm :=
  let wLit := mkNatLit w
  if c == 0 then
    let hFold := mkApp5 (fcBV thmZero) wLit x (mkNatLit aOff) (mkNatLit bOff)
      (mkNatRefl (mkNatLit 0))
    { base? := some baseOut, off := 0, pf? := chainBVEq bvTy e mid baseOut hCongr? (some hFold) }
  else
    let cLit := mkNatLit c
    let hFold := mkApp6 (fcBV thmNonZero) wLit x (mkNatLit aOff) (mkNatLit bOff) cLit
      (mkNatRefl cLit)
    { base? := some baseOut, off := c,
      pf? := chainBVEq bvTy e mid (mkBVAdd w baseOut (mkBVOfNat w c)) hCongr? (some hFold) }

@[noinline] private def foldBVAddPure? (w : Nat) (e : Expr) (na nb : AffineNorm) :
    Option AffineNorm :=
  let bvTy := mkBVTy w
  let mod := 2 ^ w
  let wLit := mkNatLit w
  let a := argAt e 4
  let b := argAt e 5
  let f := e.appFn!.appFn!
  let a' := na.normExpr w
  let b' := nb.normExpr w
  let hCongr? := mkBinCongr1? bvTy bvTy f a a' b b' na.pf? nb.pf?
  let mid := mkApp2 f a' b'
  match na.base?, nb.base? with
  | none, none =>
    some (mkConstOffFold w bvTy e mid hCongr? "ofNat_add" na.off nb.off ((na.off + nb.off) % mod))
  | some x, none =>
    if nb.off == 0 then
      some { base? := some x, off := na.off,
             pf? := chainBVEq bvTy e mid a' hCongr? (some (mkApp2 (fcBV "add_zero") wLit a')) }
    else if na.off == 0 then
      some { base? := some x, off := nb.off, pf? := hCongr? }
    else
      some (mkBaseOffFold w bvTy e mid x x hCongr? "add_add_ofNat_zero" "add_add_ofNat"
        na.off nb.off ((na.off + nb.off) % mod))
  | none, some x =>
    if na.off == 0 then
      some { base? := some x, off := nb.off,
             pf? := chainBVEq bvTy e mid b' hCongr? (some (mkApp2 (fcBV "zero_add") wLit b')) }
    else if nb.off == 0 then
      let hFold := mkApp3 (fcBV "comm_add") wLit (mkNatLit na.off) x
      some { base? := some x, off := na.off,
             pf? := chainBVEq bvTy e mid (mkBVAdd w x (mkBVOfNat w na.off)) hCongr? (some hFold) }
    else
      some (mkBaseOffFold w bvTy e mid x x hCongr? "ofNat_add_add_zero" "ofNat_add_add"
        na.off nb.off ((na.off + nb.off) % mod))
  | some x1, some x2 =>
    if f == mkBVAddFn w && (na.pf?.isSome || nb.pf?.isSome || na.off != 0 || nb.off != 0) then
      let sumBase := mkBVAdd w x1 x2
      match na.off == 0, nb.off == 0 with
      | true, true => some { base? := some sumBase, off := 0, pf? := hCongr? }
      | true, false =>
        let hFold := mkApp4 (fcBV "add_right_add") wLit x1 x2 (mkNatLit nb.off)
        some { base? := some sumBase, off := nb.off,
               pf? := chainBVEq bvTy e mid (mkBVAdd w sumBase (mkBVOfNat w nb.off))
                 hCongr? (some hFold) }
      | false, true =>
        let hFold := mkApp4 (fcBV "add_left_add") wLit x1 (mkNatLit na.off) x2
        some { base? := some sumBase, off := na.off,
               pf? := chainBVEq bvTy e mid (mkBVAdd w sumBase (mkBVOfNat w na.off))
                 hCongr? (some hFold) }
      | false, false =>
        let c := (na.off + nb.off) % mod
        if c == 0 then
          let hFold := mkApp6 (fcBV "add_both_add_zero") wLit x1 x2
            (mkNatLit na.off) (mkNatLit nb.off) (mkNatRefl (mkNatLit 0))
          some { base? := some sumBase, off := 0,
                 pf? := chainBVEq bvTy e mid sumBase hCongr? (some hFold) }
        else
          let cLit := mkNatLit c
          let hFold := mkApp7 (fcBV "add_both_add") wLit x1 x2
            (mkNatLit na.off) (mkNatLit nb.off) cLit (mkNatRefl cLit)
          some { base? := some sumBase, off := c,
                 pf? := chainBVEq bvTy e mid (mkBVAdd w sumBase (mkBVOfNat w c))
                   hCongr? (some hFold) }
    else none

@[noinline] private def foldBVSubPure? (w : Nat) (e : Expr) (na nb : AffineNorm) :
    Option AffineNorm :=
  let bvTy := mkBVTy w
  let mod := 2 ^ w
  let wLit := mkNatLit w
  let a := argAt e 4
  let b := argAt e 5
  let f := e.appFn!.appFn!
  let a' := na.normExpr w
  let b' := nb.normExpr w
  let hCongr? := mkBinCongr1? bvTy bvTy f a a' b b' na.pf? nb.pf?
  let mid := mkApp2 f a' b'
  match na.base?, nb.base? with
  | none, none =>
    some (mkConstOffFold w bvTy e mid hCongr? "ofNat_sub" na.off nb.off
      ((na.off + (mod - nb.off)) % mod))
  | some x, none =>
    if nb.off == 0 then
      some { base? := some x, off := na.off,
             pf? := chainBVEq bvTy e mid a' hCongr? (some (mkApp2 (fcBV "sub_zero") wLit a')) }
    else if na.off == 0 then
      let c := (mod - nb.off) % mod
      let cLit := mkNatLit c
      let hFold := mkApp5 (fcBV "sub_ofNat") wLit x (mkNatLit nb.off) cLit (mkNatRefl cLit)
      some { base? := some x, off := c,
             pf? := chainBVEq bvTy e mid (mkBVAdd w x (mkBVOfNat w c)) hCongr? (some hFold) }
    else
      some (mkBaseOffFold w bvTy e mid x x hCongr? "add_sub_ofNat_zero" "add_sub_ofNat"
        na.off nb.off ((na.off + (mod - nb.off)) % mod))
  | _, some _ => none

@[noinline] private def foldBVMulPure? (w : Nat) (e : Expr) (na nb : AffineNorm) :
    Option AffineNorm :=
  let bvTy := mkBVTy w
  let mod := 2 ^ w
  let wLit := mkNatLit w
  let a := argAt e 4
  let b := argAt e 5
  let f := e.appFn!.appFn!
  let a' := na.normExpr w
  let b' := nb.normExpr w
  let hCongr? := mkBinCongr1? bvTy bvTy f a a' b b' na.pf? nb.pf?
  let mid := mkApp2 f a' b'
  match na.base?, nb.base? with
  | none, none =>
    some (mkConstOffFold w bvTy e mid hCongr? "ofNat_mul" na.off nb.off ((na.off * nb.off) % mod))
  | some x, none =>
    if nb.off == 0 then
      some { base? := none, off := 0,
             pf? := chainBVEq bvTy e mid (mkBVOfNat w 0) hCongr?
               (some (mkApp2 (fcBV "mul_zero_right") wLit a')) }
    else if nb.off == 1 then
      some { base? := some x, off := na.off,
             pf? := chainBVEq bvTy e mid a' hCongr? (some (mkApp2 (fcBV "mul_one_right") wLit a')) }
    else
      let scaled := mkBVMul w x (mkBVOfNat w nb.off)
      if na.off == 0 then some { base? := some scaled, off := 0, pf? := hCongr? }
      else
        some (mkBaseOffFold w bvTy e mid x scaled hCongr? "add_mul_ofNat_zero" "add_mul_ofNat"
          na.off nb.off ((na.off * nb.off) % mod))
  | none, some x =>
    if na.off == 0 then
      some { base? := none, off := 0,
             pf? := chainBVEq bvTy e mid (mkBVOfNat w 0) hCongr?
               (some (mkApp2 (fcBV "mul_zero_left") wLit b')) }
    else if na.off == 1 then
      some { base? := some x, off := nb.off,
             pf? := chainBVEq bvTy e mid b' hCongr? (some (mkApp2 (fcBV "mul_one_left") wLit b')) }
    else
      let scaled := mkBVMul w x (mkBVOfNat w na.off)
      if nb.off == 0 then
        let hFold := mkApp3 (fcBV "comm_mul") wLit (mkNatLit na.off) x
        some { base? := some scaled, off := 0,
               pf? := chainBVEq bvTy e mid scaled hCongr? (some hFold) }
      else
        some (mkBaseOffFold w bvTy e mid x scaled hCongr? "ofNat_mul_add_zero" "ofNat_mul_add"
          na.off nb.off ((nb.off * na.off) % mod))
  | some _, some _ => none

@[noinline] private def stepBVPreRecPure? (w : Nat) (e : Expr) (fuel : Nat) :
    Option (AffineNorm ⊕ (Expr × Expr)) :=
  let mod := 2 ^ w
  let wLit := mkNatLit w
  if isAppArity e ``OfNat.ofNat 3 && bitVecWidth? (argAt e 0) == some w &&
      (argAt e 2).isAppOf ``BitVec.instOfNat then
    match natLitOf? (argAt e 1) with
    | some n =>
      if n < mod then some (.inl { base? := none, off := n, pf? := none })
      else
        let cm := n % mod
        some (.inl { base? := none, off := cm,
                     pf? := some (mkApp4 (fcBV "ofNat_mod") wLit (mkNatLit n) (mkNatLit cm)
                       (mkNatRefl (mkNatLit cm))) })
    | none => none
  else if fuel > 0 && isAppArity e ``BitVec.ofInt 2 && natLitOf? (argAt e 0) == some w then
    let arg := argAt e 1
    if isAppArity arg ``Int.ofBytes 1 && isAppArity arg.appArg! ``Int.toBytes 2 then
      let bs := arg.appArg!
      match natLitOf? (argAt bs 0) with
      | some n =>
        let vInt := argAt bs 1
        if w == 8 * n && isAppArity vInt ``BitVec.toInt 2 &&
            natLitOf? (argAt vInt 0) == some w then
          let x := argAt vInt 1
          some (.inr (x, mkApp4 (k0 ``BitVec.ofInt_ofBytes_toBytes)
            wLit (mkNatLit n) (mkNatRefl wLit) x))
        else none
      | none => none
    else none
  else if fuel > 0 && (isAppArity e ``BitVec.setWidth 3 ||
      isAppArity e ``BitVec.zeroExtend 3 || isAppArity e ``BitVec.truncate 3) &&
      natLitOf? (argAt e 0) == some w && natLitOf? (argAt e 1) == some w then
    let x := argAt e 2
    let thm :=
      if isAppArity e ``BitVec.setWidth 3 then "setWidth_self"
      else if isAppArity e ``BitVec.zeroExtend 3 then "zeroExtend_self"
      else "truncate_self"
    some (.inr (x, mkApp2 (fcBV thm) wLit x))
  else none

/-- Tags: `0=ofNat, 1=natCast, 2=neg, 3=add, 4=sub, 5=mul, 6=shlNat, 7=shlBv`. -/
@[noinline] private def classifyBVOpPure? (w : Nat) (e : Expr) (fuel : Nat) :
    Option (UInt8 × Nat × Expr × Expr × Expr) :=
  let d := mkConst ``Nat
  if isAppArity e ``BitVec.ofNat 2 && natLitOf? (argAt e 0) == some w then
    some (0, 0, mkApp (k0 ``BitVec.ofNat) (mkNatLit w), e.appArg!, d)
  else if (isAppArity e ``Nat.cast 3 || isAppArity e ``NatCast.natCast 3) &&
      bitVecWidth? (argAt e 0) == some w then
    some (1, 0, e.appFn!, e.appArg!, d)
  else if isAppArity e ``Neg.neg 3 && bitVecWidth? (argAt e 0) == some w then
    some (2, 0, e.appFn!, e.appArg!, d)
  else if (isAppArity e ``HAdd.hAdd 6 || isAppArity e ``HSub.hSub 6 ||
      isAppArity e ``HMul.hMul 6) && bitVecWidth? (argAt e 0) == some w &&
      bitVecWidth? (argAt e 1) == some w && bitVecWidth? (argAt e 2) == some w then
    if isAppArity e ``HAdd.hAdd 6 then some (3, 0, d, argAt e 4, argAt e 5)
    else if isAppArity e ``HSub.hSub 6 then some (4, 0, d, argAt e 4, argAt e 5)
    else if e.appFn!.appFn! == mkBVMulFn w then some (5, 0, d, argAt e 4, argAt e 5)
    else none
  else if fuel > 0 && isAppArity e ``HShiftLeft.hShiftLeft 6 &&
      bitVecWidth? (argAt e 0) == some w && argAt e 2 == argAt e 0 then
    let sTy := argAt e 1
    let f := e.appFn!.appFn!
    if sTy.isConstOf ``Nat && f == mkBVNatShlFn w then some (6, 0, f, argAt e 4, argAt e 5)
    else match bitVecWidth? sTy with
      | some ws => if f == mkBVBvShlFn w ws then some (7, ws, f, argAt e 4, argAt e 5) else none
      | none => none
  else none

@[noinline] private def finishNatToBVPure (w : Nat) (isOfNat : Bool) (e castFn nExpr : Expr)
    (n : Nat) (hn? : Option Expr) : AffineNorm :=
  let bvTy := mkBVTy w
  let mod := 2 ^ w
  let c := n % mod
  let h1? := hn?.map fun hn => mkCongrArg1 (k0 ``Nat) bvTy nExpr (mkNatLit n) castFn hn
  if isOfNat && n < mod then { base? := none, off := n, pf? := h1? }
  else
    let thm := if isOfNat then "ofNat_mod" else "natCast_ofNat"
    let mid := if isOfNat then mkBVOfNat w n else mkApp castFn (mkNatLit n)
    let h2 := mkApp4 (fcBV thm) (mkNatLit w) (mkNatLit n) (mkNatLit c) (mkNatRefl (mkNatLit c))
    { base? := none, off := c, pf? := chainBVEq bvTy e mid (mkBVOfNat w c) h1? (some h2) }

@[noinline] private def finishNegBVPure (w : Nat) (e negFn a : Expr) (na : AffineNorm) :
    AffineNorm :=
  let bvTy := mkBVTy w
  let mod := 2 ^ w
  let c := (mod - na.off) % mod
  let h1? := na.pf?.map fun ha => mkCongrArg1 bvTy bvTy a (mkBVOfNat w na.off) negFn ha
  let h2 := mkApp4 (fcBV "neg_ofNat") (mkNatLit w) (mkNatLit na.off) (mkNatLit c)
    (mkNatRefl (mkNatLit c))
  { base? := none, off := c,
    pf? := chainBVEq bvTy e (mkApp negFn (mkBVOfNat w na.off)) (mkBVOfNat w c) h1? (some h2) }

@[noinline] private def mkBVShlToMulPure (w : Nat) (ws? : Option Nat) (e a sArg f : Expr)
    (sVal : Nat) (hs? : Option Expr) : Expr × Option Expr :=
  let bvTy := mkBVTy w
  let wLit := mkNatLit w
  let p := (2 ^ sVal) % (2 ^ w)
  let mulExpr := mkBVMul w a (mkBVOfNat w p)
  let hToMul := mkApp5 (fcBV "shl_nat_eq_mul_pow2") wLit a
    (mkNatLit sVal) (mkNatLit p) (mkNatRefl (mkNatLit p))
  match ws? with
  | none =>
    let shlLit := mkApp2 f a (mkNatLit sVal)
    let hSh? := hs?.map fun hs => mkCongrArg1 (k0 ``Nat) bvTy sArg (mkNatLit sVal) (mkApp f a) hs
    (mulExpr, chainBVEq bvTy e shlLit mulExpr hSh? (some hToMul))
  | some ws =>
    let sBvLit := mkBVOfNat ws sVal
    let shlBvLit := mkApp2 f a sBvLit
    let hShBv? := hs?.map fun hs => mkCongrArg1 (mkBVTy ws) bvTy sArg sBvLit (mkApp f a) hs
    let shlNat := mkApp2 (mkBVNatShlFn w) a (mkNatLit sVal)
    let hBvToNat := mkApp5 (fcBV "shl_bv_eq_shl_nat") wLit (mkNatLit ws) a
      (mkNatLit sVal) (mkBoolRefl ``Bool.true)
    let h1 := chainBVEq bvTy e shlBvLit shlNat hShBv? (some hBvToNat)
    (mulExpr, chainBVEq bvTy e shlNat mulExpr h1 (some hToMul))

private partial def affineNormGoal
    (evalNat? : Expr → Meta.Grind.GoalM (Option (Nat × Option Expr)))
    (w : Nat) (e : Expr) (fuel : Nat := 4) (visited : Array Expr := #[]) :
    Meta.Grind.GoalM AffineNorm := do
  let bvTy := mkBVTy w
  match stepBVPreRecPure? w e fuel with
  | some (.inl res) => return res
  | some (.inr (x, h)) =>
    let nx ← affineNormGoal evalNat? w x (fuel - 1) visited
    return { nx with pf? := chainBVEq bvTy e x (nx.normExpr w) (some h) nx.pf? }
  | none => pure ()
  if let some (tag, ws, fn, a, b) := classifyBVOpPure? w e fuel then
    if tag ≤ 1 then
      if let some (n, hn?) ← evalNat? a then
        return finishNatToBVPure w (tag == 0) e fn a n hn?
    else if tag == 2 then
      let na ← affineNormGoal evalNat? w a fuel visited
      if na.base?.isNone then return finishNegBVPure w e fn a na
    else if tag ≤ 5 then
      let na ← affineNormGoal evalNat? w a fuel visited
      let nb ← affineNormGoal evalNat? w b fuel visited
      let folded? :=
        if tag == 3 then foldBVAddPure? w e na nb
        else if tag == 4 then foldBVSubPure? w e na nb
        else foldBVMulPure? w e na nb
      if let some r := folded? then return r
    else if tag == 6 then
      if let some (sVal, hs?) ← evalNat? b then
        if sVal < w then
          let (mulExpr, hStep) := mkBVShlToMulPure w none e a b fn sVal hs?
          let nMul ← affineNormGoal evalNat? w mulExpr (fuel - 1) visited
          return { nMul with pf? := chainBVEq bvTy e mulExpr (nMul.normExpr w) hStep nMul.pf? }
    else
      let ns ← affineNormGoal evalNat? ws b (fuel - 1) visited
      if ns.base?.isNone && ns.off < w then
        let (mulExpr, hStep) := mkBVShlToMulPure w (some ws) e a b fn ns.off ns.pf?
        let nMul ← affineNormGoal evalNat? w mulExpr (fuel - 1) visited
        return { nMul with pf? := chainBVEq bvTy e mulExpr (nMul.normExpr w) hStep nMul.pf? }
  if fuel > 0 && !visited.contains e then
    if let some (alt, hEq) ← egraphBVAliasGoal? w e then
      let nAlt ← affineNormGoal evalNat? w alt (fuel - 1) (visited.push e)
      if nAlt.base? != some e then
        return { nAlt with pf? := chainBVEq bvTy e alt (nAlt.normExpr w) (some hEq) nAlt.pf? }
  return { base? := some e, off := 0, pf? := none }

@[noinline] private def mkBVNegProof (bvTy a b a' b' : Expr) (hA? hB? : Option Expr)
    (hNe : Expr) : Expr :=
  let eqAB := mkApp3 (mkConst ``Eq [Level.one]) bvTy a b
  let step1 := match hA? with
    | none => mkBVar 0
    | some hA => mkBVTrans bvTy a' a b (mkBVSymm bvTy a a' hA) (mkBVar 0)
  let step2 := match hB? with
    | none => step1
    | some hB => mkBVTrans bvTy a' b b' step1 hB
  Expr.lam `h eqAB (mkApp hNe step2) .default

@[noinline] private def finishBVConstEqPure (w : Nat) (a b : Expr)
    (na nb : AffineNorm) : Bool × Expr :=
  let bvTy := mkBVTy w
  let a' := na.normExpr w
  let b' := nb.normExpr w
  if na.off == nb.off then
    let h? := chainBVEq bvTy a a' b na.pf? (nb.pf?.map (mkBVSymm bvTy b b' ·))
    (true, h?.getD (mkBVRefl bvTy a))
  else
    let bt := mkBoolRefl ``Bool.true
    let hNe := mkApp6 (fcBV "ofNat_ne") (mkNatLit w) (mkNatLit na.off) (mkNatLit nb.off)
      bt bt (mkBoolRefl ``Bool.false)
    (false, mkBVNegProof bvTy a b a' b' na.pf? nb.pf? hNe)

@[noinline] private def finishBVBaseEqPure (w : Nat) (a b baseA baseB : Expr)
    (na nb : AffineNorm) (hBase? : Option Expr) : Bool × Expr :=
  let bvTy := mkBVTy w
  let wLit := mkNatLit w
  let a' := na.normExpr w
  let b' := nb.normExpr w
  let hMid? : Option Expr := match hBase? with
    | none => none
    | some hBase =>
      if na.off == 0 then some hBase
      else
        let cLit := mkBVOfNat w na.off
        mkBinCongr1? bvTy bvTy (mkBVAddFn w) baseA baseB cLit cLit (some hBase) none
  let h1? := chainBVEq bvTy a a' (if na.off == nb.off then b' else
    if na.off == 0 then baseB else mkBVAdd w baseB (mkBVOfNat w na.off)) na.pf? hMid?
  if na.off == nb.off then
    let h2? := chainBVEq bvTy a b' b h1? (nb.pf?.map (mkBVSymm bvTy b b' ·))
    (true, h2?.getD (mkBVRefl bvTy a))
  else
    let a'' := if na.off == 0 then baseB else mkBVAdd w baseB (mkBVOfNat w na.off)
    let bt := mkBoolRefl ``Bool.true
    let bf := mkBoolRefl ``Bool.false
    let hNe :=
      if na.off == 0 then mkApp5 (fcBV "self_ne_add_ofNat") wLit baseB (mkNatLit nb.off) bt bf
      else if nb.off == 0 then mkApp5 (fcBV "add_ofNat_ne_self") wLit baseB (mkNatLit na.off) bt bf
      else mkApp7 (fcBV "add_ofNat_ne") wLit baseB (mkNatLit na.off) (mkNatLit nb.off) bt bt bf
    (false, mkBVNegProof bvTy a b a'' b' h1? nb.pf? hNe)

@[noinline] public meta def fastBitVecEqGoal?
    (evalNat? : Expr → Meta.Grind.GoalM (Option (Nat × Option Expr)))
    (w : Nat) (a b : Expr) : Meta.Grind.GoalM (Option (Bool × Expr)) := do
  let na ← affineNormGoal evalNat? w a
  let nb ← affineNormGoal evalNat? w b
  match na.base?, nb.base? with
  | none, none => return some (finishBVConstEqPure w a b na nb)
  | some baseA, some baseB =>
    let baseEq? : Option (Option Expr) ←
      if baseA == baseB then pure (some none)
      else pure ((← egraphSameClassGoal? baseA baseB).map some)
    let some hBase? := baseEq? | return none
    return some (finishBVBaseEqPure w a b baseA baseB na nb hBase?)
  | _, _ => return none

/-! ### Pure `MetaM` affine `BitVec` equality solver (zero `Meta.Grind`) -/

private partial def evalNatPureMeta? (e0 : Expr) (fuel : Nat := 16) :
    MetaM (Option (Nat × Option Expr)) := do
  if fuel == 0 then return none
  let e := e0.consumeMData
  if let some n := natLitOf? e then
    let nLit := mkNatLit n
    if e == nLit then return some (n, none)
    return some (n, some (← mkExpectedTypeHint (mkNatRefl nLit) (← mkEq e0 nLit)))
  if e.isFVar then
    if let some d := (← getLCtx).find? e.fvarId! then
      if let some val := d.value? then
        if let some (n, _) ← evalNatPureMeta? val (fuel - 1) then
          let nLit := mkNatLit n
          return some (n, some (← mkExpectedTypeHint (mkNatRefl nLit) (← mkEq e0 nLit)))
    return none
  let evalBin (op : Nat → Nat → Option Nat) : MetaM (Option (Nat × Option Expr)) := do
    let some (na, _) ← evalNatPureMeta? (argAt e 4) (fuel - 1) | return none
    let some (nb, _) ← evalNatPureMeta? (argAt e 5) (fuel - 1) | return none
    let some n := op na nb | return none
    let nLit := mkNatLit n
    return some (n, some (← mkExpectedTypeHint (mkNatRefl nLit) (← mkEq e0 nLit)))
  if (argAt e 0).isConstOf ``Nat then
    if isAppArity e ``HAdd.hAdd 6 then return ← evalBin (fun a b => some (a + b))
    if isAppArity e ``HSub.hSub 6 then return ← evalBin (fun a b => some (a - b))
    if isAppArity e ``HMul.hMul 6 then return ← evalBin (fun a b => some (a * b))
    if isAppArity e ``HDiv.hDiv 6 then return ← evalBin (fun a b => some (a / b))
    if isAppArity e ``HMod.hMod 6 then return ← evalBin (fun a b => some (a % b))
    if isAppArity e ``HPow.hPow 6 then
      return ← evalBin (fun a b => if b ≤ 64 then some (a ^ b) else none)
  if e.isConst && !e.hasMVar then
    let eW ← withReducible (whnf e)
    if eW != e then
      if let some (n, _) ← evalNatPureMeta? eW (fuel - 1) then
        let nLit := mkNatLit n
        return some (n, some (← mkExpectedTypeHint (mkNatRefl nLit) (← mkEq e0 nLit)))
  return none

private def lctxBVAliasMeta? (w : Nat) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let .fvar fid := e.consumeMData | return none
  let lctx ← getLCtx
  let bvTy := mkBVTy w
  if let some d := lctx.find? fid then
    if let some val := d.value? then
      let val' ← instantiateMVars val
      if !val'.containsFVar fid then
        return some (val', ← mkExpectedTypeHint (mkBVRefl bvTy val') (← mkEq e val'))
  let isAliasRhs (r : Expr) : Bool :=
    !r.containsFVar fid && (isBVAddSub w r || isBVLitHead w r || r.isFVar)
  for d? in lctx.decls.toList.reverse do
    let some d := d? | continue
    if d.isImplementationDetail || d.isLet then continue
    let some (eqTy, lhs, rhs) := (← instantiateMVars d.type).consumeMData.eq? | continue
    unless bitVecWidth? eqTy == some w do continue
    let l0 := lhs.consumeMData
    let r0 := rhs.consumeMData
    if l0 == e && isAliasRhs r0 then return some (r0, d.toExpr)
    if r0 == e && isAliasRhs l0 then return some (l0, mkBVSymm bvTy l0 r0 d.toExpr)
  return none

private partial def affineNormMeta (w : Nat) (e0 : Expr) (useLctxEqs : Bool := true)
    (fuel : Nat := 6) (visited : Array Expr := #[]) : MetaM AffineNorm := do
  let e := (← instantiateMVars e0).consumeMData
  let bvTy := mkBVTy w
  match stepBVPreRecPure? w e fuel with
  | some (.inl res) => return res
  | some (.inr (x, h)) =>
    let nx ← affineNormMeta w x useLctxEqs (fuel - 1) visited
    return { nx with pf? := chainBVEq bvTy e x (nx.normExpr w) (some h) nx.pf? }
  | none => pure ()
  if let some (tag, ws, fn, a, b) := classifyBVOpPure? w e fuel then
    if tag ≤ 1 then
      if let some (n, hn?) ← evalNatPureMeta? a then
        return finishNatToBVPure w (tag == 0) e fn a n hn?
    else if tag == 2 then
      let na ← affineNormMeta w a useLctxEqs fuel visited
      if na.base?.isNone then return finishNegBVPure w e fn a na
    else if tag ≤ 5 then
      let na ← affineNormMeta w a useLctxEqs fuel visited
      let nb ← affineNormMeta w b useLctxEqs fuel visited
      let folded? :=
        if tag == 3 then foldBVAddPure? w e na nb
        else if tag == 4 then foldBVSubPure? w e na nb
        else foldBVMulPure? w e na nb
      if let some r := folded? then return r
    else if tag == 6 then
      if let some (sVal, hs?) ← evalNatPureMeta? b then
        if sVal < w then
          let (mulExpr, hStep) := mkBVShlToMulPure w none e a b fn sVal hs?
          let nMul ← affineNormMeta w mulExpr useLctxEqs (fuel - 1) visited
          return { nMul with pf? := chainBVEq bvTy e mulExpr (nMul.normExpr w) hStep nMul.pf? }
    else
      let ns ← affineNormMeta ws b useLctxEqs (fuel - 1) visited
      if ns.base?.isNone && ns.off < w then
        let (mulExpr, hStep) := mkBVShlToMulPure w (some ws) e a b fn ns.off ns.pf?
        let nMul ← affineNormMeta w mulExpr useLctxEqs (fuel - 1) visited
        return { nMul with pf? := chainBVEq bvTy e mulExpr (nMul.normExpr w) hStep nMul.pf? }
  if useLctxEqs && fuel > 0 && !visited.contains e then
    if let some (alt, hEq) ← lctxBVAliasMeta? w e then
      let nAlt ← affineNormMeta w alt useLctxEqs (fuel - 1) (visited.push e)
      if nAlt.base? != some e then
        return { nAlt with pf? := chainBVEq bvTy e alt (nAlt.normExpr w) (some hEq) nAlt.pf? }
  return { base? := some e, off := 0, pf? := none }

/-- Decide modular affine `BitVec w` equality/disequality in pure `MetaM` (zero `Meta.Grind`),
optionally expanding local `let` bindings and `x = rhs` pointer equalities from `lctx`. -/
@[noinline] public meta def fastBitVecEqMeta? (w : Nat) (a b : Expr)
    (useLctxEqs : Bool := true) : MetaM (Option (Bool × Expr)) := do
  let bvTy := mkBVTy w
  let na ← affineNormMeta w a useLctxEqs
  let nb ← affineNormMeta w b useLctxEqs
  match na.base?, nb.base? with
  | none, none => return some (finishBVConstEqPure w a b na nb)
  | some baseA, some baseB =>
    let baseEq? : Option (Option Expr) ←
      if baseA == baseB then pure (some none)
      else if ← withNewMCtxDepth (withReducibleAndInstances (withConfig
          (fun c => { c with zeta := true, zetaDelta := true }) (isDefEq baseA baseB))) then
        pure (some (some (← mkExpectedTypeHint (mkBVRefl bvTy baseB) (← mkEq baseA baseB))))
      else pure none
    let some hBase? := baseEq? | return none
    return some (finishBVBaseEqPure w a b baseA baseB na nb hBase?)
  | _, _ => return none

/-! ### Pure `BitVec.toNat` widening, shift, mask, and word-bound helpers -/

@[noinline] public meta def bvLitVal? (ws : Nat) (c : Expr) : Option Nat :=
  let ok? (e : Expr) := match natLitOf? e with
    | some n => if n < 2 ^ ws then some n else none
    | none => none
  if isAppArity c ``OfNat.ofNat 3 && bitVecWidth? (argAt c 0) == some ws &&
      (argAt c 2).isAppOf ``BitVec.instOfNat then ok? (argAt c 1)
  else if isAppArity c ``BitVec.ofNat 2 && natLitOf? (argAt c 0) == some ws then ok? (argAt c 1)
  else none

/-- Pure defEq canonicalizer rewriting `OfNat.ofNat (BitVec w) n (BitVec.instOfNat ...)` to
`BitVec.ofNat w n` and `OfNat.ofNat Nat n (instOfNatNat ...)` to `mkNatLit n` inside index
expressions so syntactic `Expr` comparisons match `1#64`/`(1 : BitVec 64)` and `8`/`mkNatLit 8`
identically across E-graph and `lctx` terms. -/
@[noinline] public meta partial def canonBvLits (e : Expr) (fuel : Nat := 24) : Expr :=
  if fuel == 0 then e else
  let e0 := e.consumeMData
  if isAppArity e0 ``OfNat.ofNat 3 then
    let ty := argAt e0 0
    let inst := argAt e0 2
    if inst.isAppOf ``BitVec.instOfNat then
      match bitVecWidth? ty, natLitOf? (argAt e0 1) with
      | some w, some n => mkBVOfNat w n
      | _, _ => e0
    else if ty.isConstOf ``Nat && inst.isAppOf ``instOfNatNat then
      match natLitOf? (argAt e0 1) with
      | some n => mkNatLit n
      | none => e0
    else e0
  else match e0 with
    | .app f a =>
      let f' := canonBvLits f (fuel - 1)
      let a' := canonBvLits a (fuel - 1)
      if f' == f && a' == a then e0 else mkApp f' a'
    | _ => e0

@[noinline] public meta def bvAddSides? (w : Nat) (e : Expr) : Option (Expr × Expr) :=
  if isAppArity e ``HAdd.hAdd 6 && e.appFn!.appFn! == mkBVAddFn w then
    some (argAt e 4, argAt e 5)
  else none

@[noinline] public meta def bvMulLitSides? (w : Nat) (e : Expr) : Option (Bool × Nat × Expr) :=
  if isAppArity e ``HMul.hMul 6 && e.appFn!.appFn! == mkBVMulFn w then
    let a := argAt e 4
    let b := argAt e 5
    match bvLitVal? w b with
    | some m => if m > 0 then some (true, m, a) else none
    | none =>
      match bvLitVal? w a with
      | some m => if m > 0 then some (false, m, b) else none
      | none => none
  else none

@[noinline] public meta def bvShlNatSides? (w : Nat) (e : Expr) : Option (Expr × Nat) :=
  if isAppArity e ``HShiftLeft.hShiftLeft 6 && e.appFn!.appFn! == mkBVNatShlFn w then
    match natLitOf? (argAt e 5) with
    | some s => if s ≤ 64 && s < w then some (argAt e 4, s) else none
    | none => none
  else none

@[noinline] public meta def bvOfNatArg? (w : Nat) (e : Expr) : Option Expr :=
  if isAppArity e ``BitVec.ofNat 2 && natLitOf? (argAt e 0) == some w then
    some (argAt e 1)
  else if (isAppArity e ``Nat.cast 3 || isAppArity e ``NatCast.natCast 3) &&
      bitVecWidth? (argAt e 0) == some w && (argAt e 1).isAppOf ``BitVec.instNatCast then
    some (argAt e 2)
  else none

/-- Pure 1-lemma proof of `(x * m).toNat % n = 0`, `(m * x).toNat % n = 0`, or
`(x <<< s).toNat % n = 0` whenever `n ∣ 2^w` and `n ∣ m` (resp. `n ∣ 2^s`). -/
@[noinline] public meta def bvMulPow2ModZeroPure? (a : Expr) (nn : Nat) : Option Expr :=
  if nn == 0 || !isAppArity a ``BitVec.toNat 2 then none
  else
    let wE := argAt a 0
    match natLitOf? wE with
    | some w =>
      if w == 0 || w > 128 || (2 ^ w) % nn != 0 then none
      else
        let arg := (argAt a 1).consumeMData
        let zLit := mkNatLit 0
        let zRefl := mkNatRefl zLit
        let bt := mkBoolRefl ``Bool.true
        match bvMulLitSides? w arg with
        | some (isRight, m, x) =>
          if m % nn == 0 then
            let thm := if isRight then "bv_mul_pow2_toNat_mod" else "bv_const_mul_pow2_toNat_mod"
            some (mkApp7 (fcNat thm) wE (mkNatLit m) (mkNatLit nn) x bt zRefl zRefl)
          else none
        | none =>
          match bvShlNatSides? w arg with
          | some (x, s) =>
            if (2 ^ s) % nn == 0 then
              some (mkApp6 (fcNat "bv_shl_pow2_toNat_mod") wE (mkNatLit s) (mkNatLit nn) x
                zRefl zRefl)
            else none
          | none => none
    | none => none

@[noinline] private def mkUshrToNatStep (ws? : Option Nat) (wE x : Expr)
    (s : Nat) : Option (Expr × Expr) :=
  if s > 64 then none else
    let sLit := mkNatLit s
    let dLit := mkNatLit (2 ^ s)
    let rhs := mkNatDiv (mkApp2 (k0 ``BitVec.toNat) wE x) dLit
    let pf := match ws? with
      | none => mkApp5 (fcNat "bv_ushr_nat_toNat") wE x sLit dLit (mkNatRefl dLit)
      | some ws =>
        mkApp7 (fcNat "bv_ushr_bv_toNat") wE (mkNatLit ws) x sLit dLit
          (mkBoolRefl ``Bool.true) (mkNatRefl dLit)
    some (rhs, pf)

@[noinline] public meta def stepBVToNatPure? (w : Nat) (wE arg : Expr) : Option (Expr × Expr) :=
  let bt := mkBoolRefl ``Bool.true
  if let some n := bvLitVal? w arg then
    let nLit := mkNatLit n
    some (nLit, mkApp4 (fcNat "bv_ofNat_toNat_lit") wE nLit nLit (mkNatRefl nLit))
  else if isAppArity arg ``BitVec.ofNat 2 && natLitOf? (argAt arg 0) == some w then
    match natLitOf? (argAt arg 1) with
    | some n =>
      let c := n % (2 ^ w)
      let cLit := mkNatLit c
      some (cLit, mkApp4 (fcNat "bv_ofNat_toNat_lit") wE (mkNatLit n) cLit (mkNatRefl cLit))
    | none => none
  else if isAppArity arg ``BitVec.setWidth 3 || isAppArity arg ``BitVec.zeroExtend 3 then
    match natLitOf? (argAt arg 0), natLitOf? (argAt arg 1) with
    | some v, some w' =>
      if w' == w && v ≤ w then
        let vE := argAt arg 0
        let x := argAt arg 2
        some (mkApp2 (k0 ``BitVec.toNat) vE x, mkApp4 (fcNat "bv_setWidth_toNat_le") vE wE x bt)
      else none
    | _, _ => none
  else if isAppArity arg ``HShiftRight.hShiftRight 6 &&
      bitVecWidth? (argAt arg 0) == some w && argAt arg 2 == argAt arg 0 then
    let sTy := argAt arg 1
    let inst := argAt arg 3
    let x := argAt arg 4
    let sArg := argAt arg 5
    if sTy.isConstOf ``Nat && inst == mkApp (k0 ``BitVec.instHShiftRightNat) (mkNatLit w) then
      (natLitOf? sArg).bind (mkUshrToNatStep none wE x)
    else match bitVecWidth? sTy with
      | some ws =>
        if inst == mkApp2 (k0 ``BitVec.instHShiftRight) (mkNatLit w) (mkNatLit ws) then
          (bvLitVal? ws sArg).bind (mkUshrToNatStep (some ws) wE x)
        else none
      | none => none
  else if isAppArity arg ``HAnd.hAnd 6 &&
      bitVecWidth? (argAt arg 0) == some w && argAt arg 1 == argAt arg 0 &&
      argAt arg 2 == argAt arg 0 &&
      argAt arg 3 == mkApp2 (mkConst ``instHAndOfAndOp [Level.zero]) (mkBVTy w)
        (mkApp (k0 ``BitVec.instAndOp) (mkNatLit w)) then
    let x := argAt arg 4
    match bvLitVal? w (argAt arg 5) with
    | some m =>
      let p := m + 1
      let k := p.log2
      if m > 0 && k ≤ w && 2 ^ k == p then
        let pLit := mkNatLit p
        some (mkNatMod (mkApp2 (k0 ``BitVec.toNat) wE x) pLit,
          mkApp8 (fcNat "bv_and_mask_toNat") wE (mkNatLit m) (mkNatLit k) pLit x
            bt (mkNatRefl pLit) (mkNatRefl pLit))
      else none
    | none => none
  else none

@[noinline] private def mkBvUbPure (w : Nat) (wE bvE : Expr) : Nat × Expr :=
  let hi := 2 ^ w - 1
  (hi, mkApp4 (fcNat "bv_toNat_le_const") wE (mkNatLit hi) bvE (mkBoolRefl ``Bool.true))

@[noinline] public meta def directWordUpper? (e : Expr) : Option (Nat × Expr) :=
  if isAppArity e ``BitVec.toNat 2 then
    match natLitOf? (argAt e 0) with
    | some w => if w ≤ 128 then some (mkBvUbPure w (argAt e 0) (argAt e 1)) else none
    | none => none
  else if !e.isApp || !e.appFn!.isConst then none
  else
    let fn := e.appFn!.constName!
    let x := e.appArg!
    let uintInfo? : Option (Nat × Name) :=
      if fn == ``UInt8.toNat then some (8, ``UInt8.toBitVec)
      else if fn == ``UInt16.toNat then some (16, ``UInt16.toBitVec)
      else if fn == ``UInt32.toNat then some (32, ``UInt32.toBitVec)
      else if fn == ``UInt64.toNat then some (64, ``UInt64.toBitVec)
      else none
    if let some (w, toBv) := uintInfo? then
      some (mkBvUbPure w (mkNatLit w) (mkApp (k0 toBv) x))
    else if fn == ``USize.toNat then
      some (18446744073709551615, mkApp (fcNat "usize_toNat_le64") x)
    else if fn == ``Bool.toNat then some (1, mkApp (fcNat "bool_toNat_le") x)
    else none

@[noinline] public meta def unaryToNatInfo? (e : Expr) :
    Option (Level × Expr × Expr × Expr × Bool) :=
  if isAppArity e ``BitVec.toNat 2 then
    match natLitOf? (argAt e 0) with
    | some w => if w ≤ 128 then some (Level.one, mkBVTy w, e.appFn!, e.appArg!, false) else none
    | none => none
  else if isAppArity e ``List.length 2 then
    let lvl := lvl0 e
    some (lvl.succ, mkApp (mkConst ``List [lvl]) (argAt e 0), e.appFn!, e.appArg!, true)
  else if !e.isApp || !e.appFn!.isConst then none
  else
    let fn := e.appFn!.constName!
    let ty? : Option Expr :=
      if fn == ``UInt8.toNat then some (k0 ``UInt8)
      else if fn == ``UInt16.toNat then some (k0 ``UInt16)
      else if fn == ``UInt32.toNat then some (k0 ``UInt32)
      else if fn == ``UInt64.toNat then some (k0 ``UInt64)
      else if fn == ``USize.toNat then some (k0 ``USize) else none
    ty?.map (Level.one, ·, e.appFn!, e.appArg!, false)

end FC.FastPropBv

end
