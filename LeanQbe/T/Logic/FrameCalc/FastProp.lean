module

public import LeanQbe.T.Logic.FrameCalc.FastPropLemmas
public meta import Lean.Elab.Tactic.Grind.Basic
public meta import Lean.Meta.Tactic.Grind.Main
public meta import LeanQbe.T.Logic.FrameCalc.FastPropBv

/-!
# `framecalc` fast E-graph `Nat` and affine `BitVec` decision procedures

Read-only decision procedures over a `Meta.Grind.Goal` E-graph, avoiding `Meta.Grind.solve` on
common ground `Nat`, symbolic offset-graph `Nat`, and affine `BitVec` side conditions:

* `FC.BV` / `FC.NatFast` (re-exported from `LeanQbe.T.Logic.FrameCalc.FastPropLemmas`): small
  kernel-checked `BitVec` and `Nat` proof-builder lemmas.
* `FC.FastProp.evalNatViaEGraph?`: evaluates `Nat` expressions via literals, E-graph equivalence
  classes, `Nat` arithmetic, and `List.length` lemmas.
* `FC.FastProp.fastBitVecEq?`: decides exact affine `BitVec` equalities/disequalities (via
  `LeanQbe.T.Logic.FrameCalc.FastPropBv`).
* `FC.FastProp.fastProp?`: decides E-graph-known propositions, ground and E-graph-transported
  symbolic `Nat` relations, modulo-zero guards, symbolic word/upper bounds, and affine `BitVec`
  equalities/disequalities without mutating the E-graph.
-/

set_option autoImplicit false

meta section

namespace FC.FastProp

open Lean Meta
open Lean.Elab.Tactic.Grind (GrindTacticM)
open FC.FastPropBv (isAppArity argAt lvl0 natLitOf? k0 mkNatRefl mkBoolRefl fcNat mkStdNatBinFn
  mkCongrArg1 mkBinCongr1? isEmptyEGoal findKey? collectEqcNodes egraphSameClassGoal?
  stepBVToNatPure? directWordUpper? unaryToNatInfo?
  bvLitVal? canonBvLits bvAddSides? bvMulLitSides? bvShlNatSides? bvOfNatArg? bvMulPow2ModZeroPure?)

/-! ### Fast E-graph `Nat` evaluation -/

@[noinline] private def runGoalM {α : Type} (egoal : Meta.Grind.Goal)
    (k : Meta.Grind.GoalM α) : GrindTacticM α := do
  let (res, _) ← Lean.Elab.Tactic.Grind.liftGrindM (Meta.Grind.GoalM.run egoal k)
  return res

@[noinline] private def mkNatTrans (a b c h1 h2 : Expr) : Expr :=
  mkApp6 (mkConst ``Eq.trans [Level.one]) (mkConst ``Nat) a b c h1 h2

@[noinline] private def mkNatSymm (a b h : Expr) : Expr :=
  mkApp4 (mkConst ``Eq.symm [Level.one]) (k0 ``Nat) a b h

private def chainNatEq (a b c : Expr) (h1? h2? : Option Expr) : Option Expr :=
  match h1?, h2? with
  | none, none => none
  | some h1, none => some h1
  | none, some h2 => some h2
  | some h1, some h2 => some (mkNatTrans a b c h1 h2)

@[noinline] private def mkNatAdd (a b : Expr) : Expr :=
  mkApp2 (mkStdNatBinFn ``HAdd.hAdd ``instHAdd ``instAddNat) a b

@[noinline] private def mkNatMul (a b : Expr) : Expr :=
  mkApp2 (mkStdNatBinFn ``HMul.hMul ``instHMul ``instMulNat) a b

/-- Combine proofs `a = a'` and `b = b'` for a binary `Nat → Nat → Nat` operation `f`. -/
@[noinline] private def combineBinNatEq (f a a' b b' : Expr) (ha? hb? : Option Expr) :
    Option Expr :=
  mkBinCongr1? (k0 ``Nat) (k0 ``Nat) f a a' b b' ha? hb?

/-- Combine proofs `a = na` and `b = nb` for a binary `Nat → Nat → Nat` operation `f`. -/
private def combineBinNat (f a b : Expr) (na nb : Nat) (ha? hb? : Option Expr) : Option Expr :=
  combineBinNatEq f a (mkNatLit na) b (mkNatLit nb) ha? hb?

@[noinline] private def finishBinListLen (e binFn a b hLem : Expr) (res na nb : Nat)
    (ha? hb? : Option Expr) : Nat × Option Expr :=
  match combineBinNat binFn a b na nb ha? hb? with
  | none => (res, some hLem)
  | some h2 => (res, some (mkNatTrans e (mkApp2 binFn a b) (mkNatLit res) hLem h2))

@[noinline] private def evalFixedOrReflLenPure? (env : Environment) (xs : Expr) :
    Option (Nat × Option Expr) :=
  if !xs.isApp || !xs.appFn!.isConst then none
  else
    let fnNm := xs.appFn!.constName!
    let arg := xs.appArg!
    let fixedWord? : Option (Name × Nat) :=
      if fnNm == `UInt64.toBytes then some (`UInt64.toBytes_length, 8)
      else if fnNm == `UInt32.toBytes then some (`UInt32.toBytes_length, 4)
      else if fnNm == `UInt16.toBytes then some (`UInt16.toBytes_length, 2)
      else if fnNm == `UInt8.toBytes then some (`UInt8.toBytes_length, 1)
      else none
    if let some (thmNm, sz) := fixedWord? then
      if env.contains thmNm then some (sz, some (mkApp (k0 thmNm) arg)) else none
    else
      let thmNm := fnNm.appendAfter "_length"
      match env.find? thmNm with
      | some ci =>
        if ci.levelParams.isEmpty then
          match ci.type with
          | .forallE _ _ body _ =>
            match body.eq? with
            | some (_, lhs, rhs) =>
              if isAppArity lhs ``List.length 2 && isAppArity lhs.appArg! fnNm 1 &&
                  lhs.appArg!.appArg! == mkBVar 0 then
                (natLitOf? rhs).map fun sz => (sz, some (mkApp (k0 thmNm) arg))
              else none
            | none => none
          | _ => none
        else none
      | none => none

private abbrev ListLenStep :=
  Option (Nat × Option Expr) ⊕
    ((Expr × (Nat → Option Expr → Nat × Option Expr)) ⊕
     (Expr × Expr × (Nat → Nat → Option Expr → Option Expr → Nat × Option Expr)))

@[noinline] private def classifyListLenPure (env : Environment) (e : Expr) : ListLenStep :=
  let u := lvl0 e
  let α := e.appFn!.appArg!
  let xs := e.appArg!
  let mkLen (l : Expr) := mkApp2 (mkConst ``List.length [u]) α l
  if isAppArity xs ``List.nil 1 then
    .inl (some (0, some (mkApp (mkConst ``List.length_nil [u]) α)))
  else if isAppArity xs ``List.set 4 then
    let l := argAt xs 1
    let lLen := mkLen l
    let hSet := mkApp4 (mkConst ``FC.NatFast.list_length_set [u]) α l (argAt xs 2) (argAt xs 3)
    .inr (.inl (lLen, fun n h? =>
      (n, some (match h? with | none => hSet | some h => mkNatTrans e lLen (mkNatLit n) hSet h))))
  else if isAppArity xs ``List.cons 3 then
    let a := xs.appFn!.appArg!
    let as := xs.appArg!
    let asLen := mkLen as
    let hCons := mkApp3 (mkConst ``List.length_cons [u]) α a as
    let addFn := mkStdNatBinFn ``HAdd.hAdd ``instHAdd ``instAddNat
    .inr (.inl (asLen, fun n h? =>
      finishBinListLen e addFn asLen (mkNatLit 1) hCons (n + 1) n 1 h? none))
  else if isAppArity xs ``HAppend.hAppend 6 then
    let listTy := mkApp (mkConst ``List [u]) α
    let stdInst := mkApp2 (mkConst ``instHAppendOfAppend [u]) listTy
      (mkApp (mkConst ``List.instAppend [u]) α)
    if argAt xs 0 == listTy && argAt xs 1 == listTy && argAt xs 2 == listTy &&
        argAt xs 3 == stdInst then
      let as := argAt xs 4
      let bs := argAt xs 5
      let asLen := mkLen as
      let bsLen := mkLen bs
      let hApp := mkApp3 (mkConst ``List.length_append [u]) α as bs
      let addFn := mkStdNatBinFn ``HAdd.hAdd ``instHAdd ``instAddNat
      .inr (.inr (asLen, bsLen, fun na nb ha? hb? =>
        finishBinListLen e addFn asLen bsLen hApp (na + nb) na nb ha? hb?))
    else .inl (evalFixedOrReflLenPure? env xs)
  else if isAppArity xs ``List.take 3 then
    let i := xs.appFn!.appArg!
    let l := xs.appArg!
    let lLen := mkLen l
    let hTake := mkApp3 (mkConst ``List.length_take [u]) α i l
    let minFn := mkApp2 (mkConst ``Min.min [Level.zero]) (k0 ``Nat) (k0 ``instMinNat)
    .inr (.inr (i, lLen, fun ni nl hi? hl? =>
      finishBinListLen e minFn i lLen hTake (min ni nl) ni nl hi? hl?))
  else if isAppArity xs ``List.drop 3 then
    let i := xs.appFn!.appArg!
    let l := xs.appArg!
    let lLen := mkLen l
    let hDrop := mkApp3 (mkConst ``List.length_drop [u]) α i l
    let subFn := mkStdNatBinFn ``HSub.hSub ``instHSub ``instSubNat
    .inr (.inr (i, lLen, fun ni nl hi? hl? =>
      finishBinListLen e subFn lLen i hDrop (nl - ni) nl ni hl? hi?))
  else if isAppArity xs ``List.replicate 3 then
    let n := argAt xs 1
    let a := argAt xs 2
    let hRep := mkApp3 (mkConst ``FC.NatFast.list_length_replicate [u]) α n a
    .inr (.inl (n, fun nn hn? =>
      (nn, some (match hn? with
        | none => hRep
        | some hn => mkNatTrans e n (mkNatLit nn) hRep hn))))
  else if isAppArity xs `Int.toBytes 2 || isAppArity xs `Nat.toBytes 2 then
    let thmNm := xs.getAppFn.constName!.appendAfter "_length"
    if env.contains thmNm then
      let k := xs.appFn!.appArg!
      let hLen := mkApp2 (k0 thmNm) k xs.appArg!
      .inr (.inl (k, fun nk hk? =>
        (nk, some (match hk? with
          | none => hLen
          | some hk => mkNatTrans e k (mkNatLit nk) hLen hk))))
    else .inl none
  else .inl (evalFixedOrReflLenPure? env xs)

@[noinline] private def evalNatBinTag (op : UInt8) (a b : Nat) : Nat :=
  if op == 0 then a + b
  else if op == 1 then a - b
  else if op == 2 then a * b
  else if op == 3 then a / b
  else if op == 4 then a % b
  else if op == 5 then a ^ b
  else if op == 6 then min a b
  else max a b

@[noinline] private def natBinOpPure? (e : Expr) : Option (UInt8 × Expr × Expr) :=
  let fn := e.getAppFn
  let n := e.getAppNumArgs
  if n == 6 && (argAt e 0).isConstOf ``Nat && (argAt e 1).isConstOf ``Nat &&
      (argAt e 2).isConstOf ``Nat then
    let a := argAt e 4
    let b := argAt e 5
    if fn.isConstOf ``HAdd.hAdd then some (0, a, b)
    else if fn.isConstOf ``HSub.hSub then some (1, a, b)
    else if fn.isConstOf ``HMul.hMul then some (2, a, b)
    else if fn.isConstOf ``HDiv.hDiv then some (3, a, b)
    else if fn.isConstOf ``HMod.hMod then some (4, a, b)
    else if fn.isConstOf ``HPow.hPow then some (5, a, b)
    else none
  else if n == 4 && (argAt e 0).isConstOf ``Nat then
    let a := argAt e 2
    let b := argAt e 3
    if fn.isConstOf ``Min.min then some (6, a, b)
    else if fn.isConstOf ``Max.max then some (7, a, b)
    else none
  else if n == 2 then
    let a := argAt e 0
    let b := argAt e 1
    if fn.isConstOf ``Nat.add then some (0, a, b)
    else if fn.isConstOf ``Nat.sub then some (1, a, b)
    else if fn.isConstOf ``Nat.mul then some (2, a, b)
    else if fn.isConstOf ``Nat.div then some (3, a, b)
    else if fn.isConstOf ``Nat.mod then some (4, a, b)
    else if fn.isConstOf ``Nat.pow then some (5, a, b)
    else none
  else none

/-- Read-only lookup of a `Nat` literal in an already-internalized `key`'s equivalence class. -/
@[noinline] private def egraphNatKeyGoal? (key : Expr) :
    Meta.Grind.GoalM (Option (Nat × Expr)) := do
  let nodes ← collectEqcNodes key 64
  let rec findLit (i : Nat) : Option (Nat × Expr) :=
    if h : i < nodes.size then
      let cand := nodes[i]
      match natLitOf? cand with
      | some v => some (v, cand)
      | none => findLit (i + 1)
    else none
  let some (v, lit) := findLit 0 | return none
  return some (v, ← Meta.Grind.mkEqProof key lit)

/-- Evaluate a `Nat`-typed expression `e` inside `GoalM` using literals, read-only E-graph
equivalence-class lookup, `Nat` arithmetic, and common `List.length` lemmas. -/
private partial def evalNatGoal? (e : Expr) : Meta.Grind.GoalM (Option (Nat × Option Expr)) := do
  if let some n := natLitOf? e then return some (n, none)
  if let some key ← findKey? e then
    if let some (n, pf) ← egraphNatKeyGoal? key then return some (n, some pf)
  if isAppArity e ``List.length 2 then
    match classifyListLenPure (← getEnv) e with
    | .inl res => return res
    | .inr (.inl (inner, finish)) =>
      let some (n, h?) ← evalNatGoal? inner | return none
      return some (finish n h?)
    | .inr (.inr (a, b, finish)) =>
      let some (na, ha?) ← evalNatGoal? a | return none
      let some (nb, hb?) ← evalNatGoal? b | return none
      return some (finish na nb ha? hb?)
  if isAppArity e ``Nat.succ 1 then
    let a := e.appArg!
    let some (na, ha?) ← evalNatGoal? a | return none
    let pf? := ha?.map fun ha =>
      mkCongrArg1 (k0 ``Nat) (k0 ``Nat) a (mkNatLit na) (k0 ``Nat.succ) ha
    return some (na + 1, pf?)
  if isAppArity e ``BitVec.toNat 2 then
    let wE := argAt e 0
    if let some w := natLitOf? wE then
      if w ≤ 128 then
        if let some (rhs, hStep) := stepBVToNatPure? w wE (argAt e 1).consumeMData then
          let some (nr, hr?) ← evalNatGoal? rhs | return none
          return some (nr, chainNatEq e rhs (mkNatLit nr) (some hStep) hr?)
  let some (op, a, b) := natBinOpPure? e | return none
  let some (na, ha?) ← evalNatGoal? a | return none
  let some (nb, hb?) ← evalNatGoal? b | return none
  if op == 5 && nb > 128 then return none
  return some (evalNatBinTag op na nb, combineBinNat e.appFn!.appFn! a b na nb ha? hb?)

/-! ### Symbolic `Nat` affine sums, E-graph `lctx` transport, mod-zero, & bounds -/

@[noinline] private def natBinSides? (hCls instCls instNat natFn : Name) (e : Expr) :
    Option (Expr × Expr) :=
  if isAppArity e hCls 6 && e.appFn!.appFn! == mkStdNatBinFn hCls instCls instNat then
    some (argAt e 4, argAt e 5)
  else if isAppArity e natFn 2 then some (argAt e 0, argAt e 1)
  else none

private abbrev natAddSides? (e : Expr) :=
  natBinSides? ``HAdd.hAdd ``instHAdd ``instAddNat ``Nat.add e
private abbrev natSubSides? (e : Expr) :=
  natBinSides? ``HSub.hSub ``instHSub ``instSubNat ``Nat.sub e
private abbrev natMulSides? (e : Expr) :=
  natBinSides? ``HMul.hMul ``instHMul ``instMulNat ``Nat.mul e
private abbrev natDivSides? (e : Expr) :=
  natBinSides? ``HDiv.hDiv ``instHDiv ``Nat.instDiv ``Nat.div e
private abbrev natModSides? (e : Expr) :=
  natBinSides? ``HMod.hMod ``instHMod ``Nat.instMod ``Nat.mod e

@[noinline] private def natOrdSides? (cls revCls instNm natFn : Name) (e : Expr) :
    Option (Expr × Expr) :=
  if isAppArity e cls 4 && (argAt e 0).isConstOf ``Nat && (argAt e 1).isConstOf instNm then
    some (argAt e 2, argAt e 3)
  else if isAppArity e revCls 4 && (argAt e 0).isConstOf ``Nat &&
      (argAt e 1).isConstOf instNm then
    some (argAt e 3, argAt e 2)
  else if isAppArity e natFn 2 then some (argAt e 0, argAt e 1)
  else none

private abbrev natLeSides? (e : Expr) := natOrdSides? ``LE.le ``GE.ge ``instLENat ``Nat.le e
private abbrev natLtSides? (e : Expr) := natOrdSides? ``LT.lt ``GT.gt ``instLTNat ``Nat.lt e

/-- Peel outer `List.set` wrappers from `List.length α xs`, returning `(List.length α xs₀, pf?)`. -/
@[noinline] private partial def peelListSetLength (u : Level) (α xs : Expr) : Expr × Option Expr :=
  let mkLen (l : Expr) := mkApp2 (mkConst ``List.length [u]) α l
  if isAppArity xs ``List.set 4 then
    let l := argAt xs 1
    let h1 := mkApp4 (mkConst ``FC.NatFast.list_length_set [u]) α l (argAt xs 2) (argAt xs 3)
    let (res, h2?) := peelListSetLength u α l
    (res, chainNatEq (mkLen xs) (mkLen l) res (some h1) h2?)
  else (mkLen xs, none)

/-- Pure recursive mod-zero prover (`a % n = 0`) using closed divisibility lemmas. -/
@[noinline] private partial def proveNatModZeroPure? (a n : Expr) (nn? : Option Nat)
    (fuel : Nat := 6) : Option Expr := do
  guard (fuel > 0)
  if let some na := natLitOf? a then
    if na == 0 then return mkApp (k0 ``Nat.zero_mod) n
    if let some nn := nn? then
      if na % nn == 0 then return mkNatRefl (mkNatLit 0) else failure
  if nn? == some 1 then return mkApp (k0 ``Nat.mod_one) a
  if let some nn := nn? then
    if natLitOf? n == some nn then
      if let some pf := bvMulPow2ModZeroPure? a nn then return pf
  if let some (x, y) := natMulSides? a then
    if x == n then return mkApp2 (k0 ``Nat.mul_mod_right) n y
    if y == n then return mkApp2 (k0 ``Nat.mul_mod_left) x n
    if let some hx := proveNatModZeroPure? x n nn? (fuel - 1) then
      return mkApp4 (fcNat "mul_mod_zero_left") x y n hx
    if let some hy := proveNatModZeroPure? y n nn? (fuel - 1) then
      return mkApp4 (fcNat "mul_mod_zero_right") x y n hy
  if let some (x, y) := natAddSides? a then
    let hx ← proveNatModZeroPure? x n nn? (fuel - 1)
    let hy ← proveNatModZeroPure? y n nn? (fuel - 1)
    return mkApp5 (fcNat "add_mod_zero") x y n hx hy
  if let some (x, y) := natSubSides? a then
    let hx ← proveNatModZeroPure? x n nn? (fuel - 1)
    let hy ← proveNatModZeroPure? y n nn? (fuel - 1)
    return mkApp5 (fcNat "sub_mod_zero") x y n hx hy
  failure

private structure NatAffine where
  base? : Option Expr
  off   : Nat
  pf?   : Option Expr

@[noinline] private def NatAffine.normExpr (n : NatAffine) : Expr :=
  match n.base? with
  | none => mkNatLit n.off
  | some s => if n.off == 0 then s else mkNatAdd s (mkNatLit n.off)

@[noinline] private def NatAffine.toBasePlusOff (e : Expr) (n : NatAffine) : Expr × Nat × Expr :=
  let ne := n.normExpr
  let z := mkNatLit 0
  match n.base? with
  | none =>
    let c := mkNatLit n.off
    let h0 := mkApp (fcNat "eq_zero_add") c
    (z, n.off, (chainNatEq e ne (mkNatAdd z c) n.pf? (some h0)).getD h0)
  | some s =>
    if n.off == 0 then
      let h0 := mkApp (fcNat "eq_add_zero") s
      (s, 0, (chainNatEq e ne (mkNatAdd s z) n.pf? (some h0)).getD h0)
    else (s, n.off, n.pf?.getD (mkNatRefl ne))

@[noinline] private def foldNatAdd (e f a b : Expr) (na nb : NatAffine) : NatAffine :=
  let a' := na.normExpr
  let b' := nb.normExpr
  let hCongr? := combineBinNatEq f a a' b b' na.pf? nb.pf?
  let mid := mkApp2 f a' b'
  match na.base?, nb.base? with
  | none, none => { base? := none, off := na.off + nb.off, pf? := hCongr? }
  | some x, none =>
    if nb.off == 0 then
      { base? := some x, off := na.off,
        pf? := chainNatEq e mid a' hCongr? (some (mkApp (k0 ``Nat.add_zero) a')) }
    else if na.off == 0 then { base? := some x, off := nb.off, pf? := hCongr? }
    else
      let c := na.off + nb.off
      let cLit := mkNatLit c
      let hF := mkApp5 (fcNat "add_add_const") x
        (mkNatLit na.off) (mkNatLit nb.off) cLit (mkNatRefl cLit)
      { base? := some x, off := c,
        pf? := chainNatEq e mid (mkNatAdd x cLit) hCongr? (some hF) }
  | none, some x =>
    if na.off == 0 then
      { base? := some x, off := nb.off,
        pf? := chainNatEq e mid b' hCongr? (some (mkApp (k0 ``Nat.zero_add) b')) }
    else if nb.off == 0 then
      let hF := mkApp2 (k0 ``Nat.add_comm) (mkNatLit na.off) x
      { base? := some x, off := na.off,
        pf? := chainNatEq e mid (mkNatAdd x (mkNatLit na.off)) hCongr? (some hF) }
    else
      let c := na.off + nb.off
      let cLit := mkNatLit c
      let hF := mkApp5 (fcNat "const_add_add") x
        (mkNatLit na.off) (mkNatLit nb.off) cLit (mkNatRefl cLit)
      { base? := some x, off := c,
        pf? := chainNatEq e mid (mkNatAdd x cLit) hCongr? (some hF) }
  | some x1, some x2 =>
    let totOff := na.off + nb.off
    let sumBase := mkNatAdd x1 x2
    let (pulledE, hPull?) : Expr × Option Expr :=
      match na.off == 0, nb.off == 0 with
      | true, true => (sumBase, none)
      | true, false =>
        (mkNatAdd sumBase (mkNatLit nb.off),
         some (mkApp3 (fcNat "add_right_add") x1 x2 (mkNatLit nb.off)))
      | false, true =>
        (mkNatAdd sumBase (mkNatLit na.off),
         some (mkApp3 (fcNat "add_left_add") x1 (mkNatLit na.off) x2))
      | false, false =>
        let cLit := mkNatLit totOff
        (mkNatAdd sumBase cLit,
         some (mkApp6 (fcNat "add_both_add") x1 x2
           (mkNatLit na.off) (mkNatLit nb.off) cLit (mkNatRefl cLit)))
    let h1? := chainNatEq e mid pulledE hCongr? hPull?
    if (natAddSides? x1).isNone && (natAddSides? x2).isNone && Expr.lt x2 x1 then
      let sortedBase := mkNatAdd x2 x1
      let hComm := mkApp2 (k0 ``Nat.add_comm) x1 x2
      let out : NatAffine := { base? := some sortedBase, off := totOff, pf? := none }
      let hLift :=
        if totOff == 0 then hComm
        else
          let cLit := mkNatLit totOff
          let addFn := mkStdNatBinFn ``HAdd.hAdd ``instHAdd ``instAddNat
          (combineBinNatEq addFn sumBase sortedBase cLit cLit (some hComm) none).getD hComm
      { out with pf? := chainNatEq e pulledE out.normExpr h1? (some hLift) }
    else
      { base? := some sumBase, off := totOff, pf? := h1? }

private def natMulConstAtom? (e : Expr) : Option (Nat × Expr) :=
  match natMulSides? e with
  | some (cE, x) =>
    match natLitOf? cE with
    | some c => if c ≥ 2 then some (c, x) else none
    | none => none
  | none => none

private def pickTighterUpper (cur? cand? : Option (Nat × Expr)) : Option (Nat × Expr) :=
  match cur?, cand? with
  | none, c | c, none => c
  | some (h1, p1), some (h2, p2) => if h2 < h1 then some (h2, p2) else some (h1, p1)

private abbrev OffsetMap := Array (Expr × Nat × Nat × Expr)

@[noinline] private partial def OffsetMap.find? (m : OffsetMap) (k : Expr) (i : Nat := 0) :
    Option (Nat × Nat × Expr) :=
  if h : i < m.size then
    let (e, c1, c2, pf) := m[i]
    if e == k then some (c1, c2, pf) else OffsetMap.find? m k (i + 1)
  else none

@[noinline] private partial def OffsetMap.upsertIfTighter (m : OffsetMap) (k : Expr)
    (c1 c2 : Nat) (pf : Expr) (i : Nat := 0) : OffsetMap × Bool :=
  if h : i < m.size then
    let (e, oc1, oc2, _) := m[i]
    if e == k then
      if (c1 : Int) - c2 > (oc1 : Int) - oc2 then (m.set i (k, c1, c2, pf), true)
      else (m, false)
    else OffsetMap.upsertIfTighter m k c1 c2 pf (i + 1)
  else (m.push (k, c1, c2, pf), true)

private structure OffsetEdge where
  src : Expr
  c1  : Nat
  dst : Expr
  c2  : Nat
  pf  : Expr

@[noinline] private def mkWordOffEdge (s : Expr) (hi : Nat) (pfHi : Expr) : OffsetEdge :=
  let z := mkNatLit 0
  let hiLit := mkNatLit hi
  let pfOff := mkApp (mkApp8 (fcNat "offset_le_of_le")
      s hiLit s z z hiLit (mkApp (fcNat "eq_add_zero") s) (mkApp (fcNat "eq_zero_add") hiLit)) pfHi
  { src := s, c1 := 0, dst := z, c2 := hi, pf := pfOff }

@[noinline] private def finishOffProof (a b sA sB : Expr) (nc1 nc2 kA kB : Nat)
    (hA hB npf : Expr) (strict : Bool) : Expr :=
  let thm := if strict then "lt_of_offset_le" else "le_of_offset_le"
  mkApp4 (mkApp8 (fcNat thm) a b sA sB (mkNatLit nc1) (mkNatLit nc2) (mkNatLit kA) (mkNatLit kB))
    hA hB npf (mkBoolRefl ``Bool.true)

/-- Unified pure offset-graph and ground-upper-bound (`sB = 0`) solver. -/
@[noinline] private partial def solveOffsetGraphPure (a b sA sB : Expr) (kA kB : Nat) (hA hB : Expr)
    (strict : Bool) (baseEdges monoEdges : Array OffsetEdge) : Option Expr :=
  let z := mkNatLit 0
  let need := if strict then kA + 1 else kA
  -- Seed structural Nat monotonicity edges:
  -- (1) `0 ≤ e.src` when `sA = 0` (handles `2 ≤ maxLimbs + 2 ≤ len`)
  -- (2) `u ≤ u + v` and `v ≤ u + v` for sums on `e.src` (handles `a ≤ a + b ≤ len`)
  -- (3) `x ≤ m * x` when `sB = m * x` or `e.src = m * x` (`m ≥ 1`)
  let extraEdges0 : Array OffsetEdge := Id.run do
    let mut out : Array OffsetEdge := #[]
    let mut seenZero : Array Expr := #[]
    if sA == z then
      for e in baseEdges do
        if e.src != z && seenZero.size < 32 && !seenZero.contains e.src then
          seenZero := seenZero.push e.src
          out := out.push { src := z, c1 := 0, dst := e.src, c2 := 0,
                            pf := mkApp (fcNat "zero_offset_le") e.src }
      if sB != z && !seenZero.contains sB then
        out := out.push { src := z, c1 := 0, dst := sB, c2 := 0,
                          pf := mkApp (fcNat "zero_offset_le") sB }
    let mut seenSum : Array Expr := #[]
    for e in baseEdges do
      if let some (u, v) := natAddSides? e.src then
        if seenSum.size < 16 && !seenSum.contains e.src then
          seenSum := seenSum.push e.src
          out := out.push { src := u, c1 := 0, dst := e.src, c2 := 0,
                            pf := mkApp2 (fcNat "add_right_le_offset") u v }
          out := out.push { src := v, c1 := 0, dst := e.src, c2 := 0,
                            pf := mkApp2 (fcNat "add_left_le_offset") u v }
    let bt := mkBoolRefl ``Bool.true
    if let some (m, x) := natMulConstAtom? sB then
      out := out.push { src := x, c1 := 0, dst := sB, c2 := 0,
                        pf := mkApp3 (fcNat "le_mul_const_offset") (mkNatLit m) x bt }
    for e in baseEdges do
      if let some (m, x) := natMulConstAtom? e.src then
        if x == sA || monoEdges.any (·.dst == x) then
          out := out.push { src := x, c1 := 0, dst := e.src, c2 := 0,
                            pf := mkApp3 (fcNat "le_mul_const_offset") (mkNatLit m) x bt }
    -- Additive congruence lifting for sums `u + v` appearing in
    -- `sA`, `sB`, `monoEdges`, or `baseEdges`:
    let mut partners : Array Expr := #[]
    let pushPartners (t : Expr) (ps : Array Expr) : Array Expr :=
      match natAddSides? t with
      | some (u, v) =>
        let ps := if u != z && !ps.contains u && ps.size < 8 then ps.push u else ps
        if v != z && !ps.contains v && ps.size < 8 then ps.push v else ps
      | none => ps
    partners := pushPartners sA (pushPartners sB partners)
    for me in monoEdges do
      partners := pushPartners me.dst partners
    if sA != z && (natAddSides? sA).isNone && !partners.contains sA && partners.size < 8 then
      if baseEdges.any fun e => match natAddSides? e.src with
          | some (u, v) => u == sA || v == sA | none => false then
        partners := partners.push sA
    if !partners.isEmpty then
      let mkCanonSum (x y : Expr) : Expr × Bool :=
        if (natAddSides? x).isNone && (natAddSides? y).isNone && Expr.lt y x then
          (mkNatAdd y x, true)
        else (mkNatAdd x y, false)
      let mut lifted := 0
      for p in partners do
        for e in baseEdges do
          if lifted < 96 && e.dst != z && (natAddSides? e.dst).isNone then
            if e.src == z then
              if e.c1 > e.c2 && e.dst != p then
                let (dstS, dstSw) := mkCanonSum p e.dst
                let thm := if dstSw then "add_right_zero_offset_le" else "add_left_zero_offset_le"
                let pfL := mkApp5 (fcNat thm) p e.dst (mkNatLit e.c1) (mkNatLit e.c2) e.pf
                out := out.push { src := p, c1 := e.c1, dst := dstS, c2 := e.c2, pf := pfL }
                lifted := lifted + 1
            else if (natAddSides? e.src).isNone && e.src != p && e.dst != p then
              let (srcS, srcSw) := mkCanonSum p e.src
              let (dstS, dstSw) := mkCanonSum p e.dst
              let thm := match srcSw, dstSw with
                | false, false => "add_left_offset_le"
                | true, true => "add_right_offset_le"
                | true, false => "add_left_comm_offset_le"
                | false, true => "add_right_comm_offset_le"
              let pfL := mkApp6 (fcNat thm) p e.src e.dst (mkNatLit e.c1) (mkNatLit e.c2) e.pf
              out := out.push { src := srcS, c1 := e.c1, dst := dstS, c2 := e.c2, pf := pfL }
              lifted := lifted + 1
    return out
  let baseAll := baseEdges ++ extraEdges0
  if baseAll.isEmpty && monoEdges.isEmpty then none else
  let sA0? := (natMulConstAtom? sA).map (·.2)
  let sB0? := (natMulConstAtom? sB).map (·.2)
  let monoDirect := monoEdges.any (·.dst == sB)
  let canLeaveStart := monoDirect || !monoEdges.isEmpty || baseAll.any fun e =>
    e.src == sA || some e.src == sA0?
  let canReachEnd := monoDirect || sB == z || baseAll.any fun e =>
    e.dst == sB || (e.dst != z && (some e.dst == sB0? ||
      (sB0?.isSome && (natMulConstAtom? e.dst).map (·.2) == sB0?)))
  if !canLeaveStart || !canReachEnd then none
  else
  let pushStride (t : Expr) (acc : Array Nat) : Array Nat :=
    match natMulConstAtom? t with
    | some (m, _) => if m ≤ 2 ^ 32 && !acc.contains m && acc.size < 4 then acc.push m else acc
    | none => acc
  let rec collectStrides (i : Nat) (acc : Array Nat) : Array Nat :=
    if h : i < baseEdges.size then
      let e : OffsetEdge := baseEdges[i]
      collectStrides (i + 1) (pushStride e.src (pushStride e.dst acc))
    else acc
  let strides := collectStrides 0 (pushStride sA (pushStride sB #[]))
  let isScalable (t : Expr) : Bool :=
    t != z && (natMulConstAtom? t).isNone && (natAddSides? t).isNone
  let rec addScaledFor (m : Nat) (mLit : Expr) (j : Nat) (acc : Array OffsetEdge) :
      Array OffsetEdge :=
    if h : j < baseEdges.size then
      let e : OffsetEdge := baseEdges[j]
      let acc :=
        if isScalable e.src then
          let mc1 := m * e.c1
          let mc2 := m * e.c2
          if mc1 ≤ 2 ^ 128 && mc2 ≤ 2 ^ 128 then
            if e.dst == z || isScalable e.dst then
              let dstE := if e.dst == z then z else mkNatMul mLit e.dst
              let pfS := mkApp2 (mkApp8 (fcNat "scale_offset_le")
                  mLit e.src e.dst (mkNatLit e.c1) (mkNatLit e.c2) (mkNatLit mc1) (mkNatLit mc2)
                  (mkNatRefl (mkNatLit mc1)))
                (mkNatRefl (mkNatLit mc2)) e.pf
              acc.push { src := mkNatMul mLit e.src, c1 := mc1, dst := dstE, c2 := mc2, pf := pfS }
            else match natMulConstAtom? e.dst with
              | some (m2, y) =>
                let m12 := m * m2
                if isScalable y && m12 ≤ 2 ^ 32 then
                  let m2Lit := mkNatLit m2
                  let m12Lit := mkNatLit m12
                  let pfS := mkApp5 (mkApp8 (fcNat "scale_mul_offset_le")
                      mLit m2Lit m12Lit e.src y (mkNatLit e.c1) (mkNatLit e.c2) (mkNatLit mc1))
                    (mkNatLit mc2) (mkNatRefl m12Lit) (mkNatRefl (mkNatLit mc1))
                    (mkNatRefl (mkNatLit mc2)) e.pf
                  acc.push { src := mkNatMul mLit e.src, c1 := mc1,
                             dst := mkNatMul m12Lit y, c2 := mc2, pf := pfS }
                else acc
              | none => acc
          else acc
        else acc
      addScaledFor m mLit (j + 1) acc
    else acc
  let rec addAllScaled (si : Nat) (acc : Array OffsetEdge) : Array OffsetEdge :=
    if h : si < strides.size then
      let m := strides[si]
      addAllScaled (si + 1) (addScaledFor m (mkNatLit m) 0 acc)
    else acc
  let edges := addAllScaled 0 (monoEdges ++ baseAll)
  if edges.isEmpty then none
  else
    let runFrom (startE : Expr) (rounds0 : Nat) (checkGoal : Bool) :
        Option Expr ⊕ OffsetMap :=
      let rec relaxPass (i : Nat) (dist : OffsetMap) (changed : Bool) :
          Option Expr ⊕ (OffsetMap × Bool) :=
        if h : i < edges.size then
          let e : OffsetEdge := edges[i]
          match dist.find? e.src with
          | none => relaxPass (i + 1) dist changed
          | some (uc1, uc2, upf) =>
            let nc1 := uc1 + e.c1
            let nc2 := uc2 + e.c2
            if nc1 ≤ 2 ^ 128 && nc2 ≤ 2 ^ 128 then
              let npf :=
                if e.src == startE && uc1 == 0 && uc2 == 0 then e.pf
                else mkApp5 (mkApp8 (fcNat "chain_offset_le")
                    startE e.src e.dst (mkNatLit uc1) (mkNatLit uc2)
                    (mkNatLit e.c1) (mkNatLit e.c2) (mkNatLit nc1))
                  (mkNatLit nc2) (mkNatRefl (mkNatLit nc1)) (mkNatRefl (mkNatLit nc2)) upf e.pf
              let (dist', upd) := dist.upsertIfTighter e.dst nc1 nc2 npf
              if upd then
                if checkGoal && e.dst == sB && need + nc2 ≤ nc1 + kB then
                  .inl (some (finishOffProof a b sA sB nc1 nc2 kA kB hA hB npf strict))
                else relaxPass (i + 1) dist' true
              else relaxPass (i + 1) dist changed
            else relaxPass (i + 1) dist changed
        else .inr (dist, changed)
      let rec runRelax (rounds : Nat) (dist : OffsetMap) : Option Expr ⊕ OffsetMap :=
        if rounds == 0 then .inr dist
        else match relaxPass 0 dist false with
          | .inl done => .inl done
          | .inr (dist', true) => runRelax (rounds - 1) dist'
          | .inr (dist', false) => .inr dist'
      runRelax rounds0 #[(startE, 0, 0, mkApp (k0 ``Nat.le_refl) (mkNatAdd startE z))]
    match runFrom sA 7 true with
    | .inl done => done
    | .inr dist =>
      -- If proving a ground upper bound `sA + kA ≤/< kB` and `sA` (or a reachable sum `u + v`)
      -- splits into `u + v` where `u` and `v` each have ground upper bounds in `edges`, combine!
      if sB != z then none
      else
        let findGroundUb (t : Expr) : Option (Nat × Expr) :=
          match runFrom t 4 false with
          | .inl _ => none
          | .inr dt =>
            match dt.find? z with
            | some (c1, c2, pf) =>
              if c1 == 0 then some (c2, pf)
              else if c1 ≤ c2 then
                let d := c2 - c1
                let dLit := mkNatLit d
                let pf' := mkApp4 (mkApp8 (fcNat "le_of_offset_le")
                    (mkNatAdd t z) (mkNatAdd z dLit) t z (mkNatLit c1) (mkNatLit c2) z dLit)
                  (mkNatRefl (mkNatAdd t z)) (mkNatRefl (mkNatAdd z dLit)) pf
                  (mkBoolRefl ``Bool.true)
                some (d, pf')
              else none
            | none => none
        let rec trySums (i : Nat) : Option Expr :=
          if h : i < dist.size then
            let (node, uc1, uc2, upf) := dist[i]
            match natAddSides? node with
            | some (u, v) =>
              match findGroundUb u, findGroundUb v with
              | some (hu, pfu), some (hv, pfv) =>
                if hu + hv ≤ 2 ^ 128 && uc2 + hu + hv ≤ 2 ^ 128 then
                  let sum := hu + hv
                  let sumLit := mkNatLit sum
                  let pfSum := mkApp8 (fcNat "offset_add_const_le_of_ub")
                    u v (mkNatLit hu) (mkNatLit hv) pfu pfv sumLit (mkNatRefl sumLit)
                  let nc1 := uc1
                  let nc2 := uc2 + sum
                  if need + nc2 ≤ nc1 + kB then
                    let npf :=
                      if node == sA && uc1 == 0 && uc2 == 0 then pfSum
                      else mkApp5 (mkApp8 (fcNat "chain_offset_le")
                          sA node z (mkNatLit uc1) (mkNatLit uc2) z sumLit (mkNatLit nc1))
                        (mkNatLit nc2) (mkNatRefl (mkNatLit nc1)) (mkNatRefl (mkNatLit nc2))
                        upf pfSum
                    some (finishOffProof a b sA z nc1 nc2 kA kB hA hB npf strict)
                  else trySums (i + 1)
                else trySums (i + 1)
              | _, _ => trySums (i + 1)
            | none => trySums (i + 1)
          else none
        trySums 0

/-! ### Thin `MetaM` / `GoalM` E-graph adapter (minimal monadic footprint) -/

@[inline] private def mayContainNatIneq (ty : Expr) : Bool :=
  match ty.getAppFn with
  | .const nm _ =>
    nm == ``LT.lt || nm == ``LE.le || nm == ``And || nm == ``Not ||
    nm == ``GT.gt || nm == ``GE.ge || nm == ``Nat.lt || nm == ``Nat.le ||
    (nm == ``Eq && isAppArity ty ``Eq 3 && (argAt ty 0).isConstOf ``Nat)
  | _ => false

@[noinline] private def collectCleanLCtxHyps : MetaM (Array (Expr × Expr)) := do
  return (← getLCtx).decls.foldl (init := #[]) fun out decl? =>
    match decl? with
    | some decl =>
      if !decl.isImplementationDetail then
        let ty := decl.type.consumeMData
        if mayContainNatIneq ty && !ty.hasExprMVar then out.push (ty, decl.toExpr) else out
      else out
    | none => out

@[noinline] private def unfoldLetFVar? (e : Expr) : MetaM (Option Expr) := do
  let .fvar fid := e.consumeMData | return none
  let some valRaw ← fid.getValue? | return none
  let val := valRaw.consumeMData
  if val.isLambda then return none
  if val.approxDepth > 32 && !isAppArity val ``GetElem.getElem 8 &&
      !(isAppArity val ``BitVec.toNat 2 &&
        isAppArity (argAt val 1).consumeMData ``GetElem.getElem 8) then return none
  return some val

private structure ElemEntry where
  prefix5 : Expr
  isList  : Bool
  xs      : Expr
  iOrig   : Expr
  iNorm   : NatAffine
  hBound  : Expr
  fullE   : Expr

private partial def findElemExact? (tab : Array ElemEntry) (p5 xs idx : Expr) (i : Nat := 0) :
    Option ElemEntry :=
  if h : i < tab.size then
    let d : ElemEntry := tab[i]
    if d.prefix5 == p5 && d.xs == xs && d.iOrig == idx then some d
    else findElemExact? tab p5 xs idx (i + 1)
  else none

private partial def findElemByNorm? (tab : Array ElemEntry) (p5 xs : Expr) (ni : NatAffine)
    (i : Nat := 0) : Option ElemEntry :=
  if h : i < tab.size then
    let d : ElemEntry := tab[i]
    if d.isList && d.prefix5 == p5 && d.xs == xs &&
        d.iNorm.base? == ni.base? && d.iNorm.off == ni.off then some d
    else findElemByNorm? tab p5 xs ni (i + 1)
  else none

/-- Best word upper bound across `s` and its E-graph equivalence class. -/
@[noinline] private partial def bestEqcWordUpper? (s : Expr) :
    Meta.Grind.GoalM (Option (Nat × Expr)) := do
  let best0? := directWordUpper? s
  let some ks ← findKey? s false | return best0?
  let nodes ← collectEqcNodes ks 10
  let rec go (i : Nat) (cur? : Option (Nat × Expr)) : Meta.Grind.GoalM (Option (Nat × Expr)) := do
    if h : i < nodes.size then
      let cand := nodes[i]
      if cand != s then
        if let some (hiC, pfC) := directWordUpper? cand then
          let pfS := mkApp5 (fcNat "le_of_eq_le") cand s (mkNatLit hiC)
            (← Meta.Grind.mkEqProof cand ks) pfC
          return ← go (i + 1) (pickTighterUpper cur? (some (hiC, pfS)))
      go (i + 1) cur?
    else return cur?
  go 0 best0?

@[noinline] private def stepUnaryEqcGoal? (orig curE : Expr) (hCur? : Option Expr)
    (uLvl : Level) (uTy f uRaw u : Expr) (isLen : Bool) (useCanon : Bool := true) :
    Meta.Grind.GoalM (Option (Bool × Expr × Option Expr)) := do
  let some ku ← findKey? u useCanon | return none
  let nodes ← collectEqcNodes ku 10
  if nodes.size ≤ 1 && u == uRaw && !(isLen && isAppArity ku ``List.set 4) then return none
  let mkCongr (src dst hU : Expr) : Expr :=
    mkApp6 (mkConst ``congrArg [uLvl, Level.one]) uTy (k0 ``Nat) src dst f hU
  let rec findApplied (i : Nat) :
      Meta.Grind.GoalM (Option (Expr × Option (Expr × Option Expr))) := do
    if h : i < nodes.size then
      let cand := nodes[i]
      if cand != uRaw then
        if (← findKey? (mkApp f cand) false).isSome then return some (cand, none)
      if isLen && isAppArity cand ``List.set 4 then
        let (peeled, hP?) := peelListSetLength (lvl0 curE) (argAt curE 0) cand
        if (← findKey? peeled false).isSome then return some (cand, some (peeled, hP?))
      findApplied (i + 1)
    else return none
  if let some (cand, peel?) := ← findApplied 0 then
    let fCand := mkApp f cand
    let hStep? ← if cand == ku then pure none
      else pure (some (mkCongr u cand (← Meta.Grind.mkEqProof ku cand)))
    let h1? := chainNatEq orig curE fCand hCur? hStep?
    return some <| match peel? with
      | none => (false, fCand, h1?)
      | some (peeled, hP?) => (false, peeled, chainNatEq orig fCand peeled h1? hP?)
  let ru ← Meta.Grind.getRoot ku
  if ru != ku && (← inferType ru) == uTy then
    let fRu := mkApp f ru
    return some (true, fRu,
      chainNatEq orig curE fRu hCur? (some (mkCongr u ru (← Meta.Grind.mkEqProof ku ru))))
  return none

@[inline] private def isOtherGroundNatBinHead (e : Expr) : Bool :=
  match e.getAppFn with
  | .const nm _ =>
    nm == ``HDiv.hDiv || nm == ``HMod.hMod || nm == ``HPow.hPow ||
    nm == ``Min.min || nm == ``Max.max ||
    nm == ``Nat.div || nm == ``Nat.mod || nm == ``Nat.pow
  | _ => false

@[noinline] private def finishNatBinStepPure? (op : UInt8) (e a b : Expr) (na nb : NatAffine) :
    Option (NatAffine ⊕ (Expr × Option Expr)) :=
  let f := e.appFn!.appFn!
  if na.base?.isNone && nb.base?.isNone then
    let v := if op == 0 then na.off * nb.off
      else if op == 1 then na.off - nb.off
      else if op == 2 then na.off / nb.off
      else na.off % nb.off
    some (.inl { base? := none, off := v,
                 pf? := combineBinNat f a b na.off nb.off na.pf? nb.pf? })
  else if op == 0 then
    if na.base?.isNone && na.off ≥ 2 then
      let cLit := mkNatLit na.off
      let b' := nb.normExpr
      let hc? := na.pf? <|> (if a == cLit then none else some (mkNatRefl cLit))
      some (.inr (mkNatMul cLit b', combineBinNatEq f a cLit b b' hc? nb.pf?))
    else if nb.base?.isNone && nb.off ≥ 2 then
      let cLit := mkNatLit nb.off
      let a' := na.normExpr
      let hc? := nb.pf? <|> (if b == cLit then none else some (mkNatRefl cLit))
      let h1? := combineBinNatEq f a a' b cLit na.pf? hc?
      let hComm := mkApp2 (k0 ``Nat.mul_comm) a' cLit
      some (.inr (mkNatMul cLit a',
        chainNatEq e (mkApp2 f a' cLit) (mkNatMul cLit a') h1? (some hComm)))
    else none
  else if op == 1 then
    (combineBinNatEq f a na.normExpr b nb.normExpr na.pf? nb.pf?).map fun hC =>
      .inr (mkApp2 f na.normExpr nb.normExpr, some hC)
  else if nb.base?.isNone && nb.off ≥ 2 then
    let mLit := mkNatLit nb.off
    let a' := na.normExpr
    let hm? := nb.pf? <|> (if b == mLit then none else some (mkNatRefl mLit))
    let hC? := combineBinNatEq f a a' b mLit na.pf? hm?
    let out := if op == 2 then FC.FastPropBv.mkNatDiv a' mLit else FC.FastPropBv.mkNatMod a' mLit
    let hOut? := match hC? with
      | some hC => some hC
      | none => if e == out then none else some (mkNatRefl out)
    if op == 2 then
      match natMulConstAtom? a' with
      | some (m', x) =>
        if m' == nb.off then
          let hCancel := mkApp3 (fcNat "mul_div_cancel_left_nat") mLit x (mkBoolRefl ``Bool.true)
          some (.inr (x, chainNatEq e out x hOut? (some hCancel)))
        else some (.inr (out, hOut?))
      | none => some (.inr (out, hOut?))
    else some (.inr (out, hOut?))
  else none

@[noinline] private def isFastListLenInner (xs : Expr) : Bool :=
  isAppArity xs ``List.nil 1 || isAppArity xs ``List.cons 3 ||
    isAppArity xs ``HAppend.hAppend 6 || isAppArity xs ``List.take 3 ||
    isAppArity xs ``List.drop 3 || isAppArity xs ``List.replicate 3 ||
    isAppArity xs `Int.toBytes 2 || isAppArity xs `Nat.toBytes 2

@[noinline] private def classifyNatBinOp? (e : Expr) : Option (UInt8 × Expr × Expr) :=
  if let some (a, b) := natMulSides? e then some (0, a, b)
  else if let some (a, b) := natSubSides? e then some (1, a, b)
  else if let some (a, b) := natDivSides? e then some (2, a, b)
  else if let some (a, b) := natModSides? e then some (3, a, b)
  else none

/-- Tags: `1=succ, 2=bvToNat, 3=add, 4=listSet, 5=listFast, 6=listFixed, 7..10=binOp, 11=ground`. -/
@[noinline] private def classifyNatAffPure? (e : Expr) (fuel : Nat) :
    Option (UInt8 × Nat × Expr × Expr × Option Expr) :=
  let d := mkConst ``Nat
  if fuel > 0 && isAppArity e ``Nat.succ 1 then
    some (1, 0, mkNatAdd e.appArg! (mkNatLit 1), d, none)
  else if fuel > 0 && isAppArity e ``BitVec.toNat 2 &&
      (match natLitOf? (argAt e 0) with | some w => w ≤ 128 | none => false) then
    let wE := argAt e 0
    some (2, (natLitOf? wE).getD 0, wE, (argAt e 1).consumeMData, none)
  else if let some (a, b) := natAddSides? e then
    some (3, 0, a, b, none)
  else if isAppArity e ``List.length 2 then
    let xs := argAt e 1
    if fuel > 0 && isAppArity xs ``List.set 4 then
      let (rhs, hStep?) := peelListSetLength (lvl0 e) (argAt e 0) xs
      some (4, 0, rhs, d, hStep?)
    else if isFastListLenInner xs then some (5, 0, d, d, none)
    else some (6, 0, xs, d, none)
  else if fuel > 0 then
    match classifyNatBinOp? e with
    | some (op, a, b) => some (7 + op, 0, a, b, none)
    | none => if isOtherGroundNatBinHead e then some (11, 0, d, d, none) else none
  else if isOtherGroundNatBinHead e then some (11, 0, d, d, none)
  else none

private abbrev ProveIneqFn := Expr → Expr → Bool → Meta.Grind.GoalM (Option Expr)

private def isStdListAppend (u : Level) (α xs : Expr) : Option (Expr × Expr) :=
  if isAppArity xs ``HAppend.hAppend 6 then
    let listTy := mkApp (mkConst ``List [u]) α
    let stdInst := mkApp2 (mkConst ``instHAppendOfAppend [u]) listTy
      (mkApp (mkConst ``List.instAppend [u]) α)
    if argAt xs 0 == listTy && argAt xs 1 == listTy && argAt xs 2 == listTy &&
        argAt xs 3 == stdInst then
      some (argAt xs 4, argAt xs 5)
    else none
  else if isAppArity xs ``List.append 3 && argAt xs 0 == α then
    some (argAt xs 1, argAt xs 2)
  else none

/-- Normalize a `Nat` expression into `NatAffine` using read-only E-graph roots, local `let`
unfolding, symbolic `List.length` & `BitVec.toNat` rules, and `GetElem` canonicalization. -/
private partial def normNatAffGoal (elemRef : IO.Ref (Array ElemEntry)) (e0 : Expr)
    (fuel : Nat := 5) (useCanon : Bool := true)
    (proveIneq? : Option ProveIneqFn := none) : Meta.Grind.GoalM NatAffine := do
  let e := e0.consumeMData
  if let some n := natLitOf? e then return { base? := none, off := n, pf? := none }
  if fuel > 0 then
    if let some val ← unfoldLetFVar? e then
      return ← normNatAffGoal elemRef val (fuel - 1) useCanon proveIneq?
  if let some (tag, w, a, b, hStep?) := classifyNatAffPure? e fuel then
    if tag == 1 then return ← normNatAffGoal elemRef a (fuel - 1) useCanon proveIneq?
    else if tag == 2 then
      let arg := (← unfoldLetFVar? b).getD b
      if let some (rhs, hStep) := stepBVToNatPure? w a arg then
        let nr ← normNatAffGoal elemRef rhs (fuel - 1) useCanon proveIneq?
        return { nr with pf? := chainNatEq e rhs nr.normExpr (some hStep) nr.pf? }
      if let some pIneq := proveIneq? then
        let boundE := mkNatLit (2 ^ w)
        if let some k := bvOfNatArg? w arg then
          if let some hlt ← pIneq k boundE true then
            let hStep := mkApp3 (fcNat "bv_ofNat_toNat_of_lt") a k hlt
            let nr ← normNatAffGoal elemRef k (fuel - 1) useCanon proveIneq?
            return { nr with pf? := chainNatEq e k nr.normExpr (some hStep) nr.pf? }
        else if let some (x, y) := bvAddSides? w arg then
          let sumE := mkNatAdd (mkApp2 (k0 ``BitVec.toNat) a x) (mkApp2 (k0 ``BitVec.toNat) a y)
          if let some hlt ← pIneq sumE boundE true then
            let hStep := mkApp4 (fcNat "bv_add_toNat_of_lt") a x y hlt
            let nr ← normNatAffGoal elemRef sumE (fuel - 1) useCanon proveIneq?
            return { nr with pf? := chainNatEq e sumE nr.normExpr (some hStep) nr.pf? }
        else if let some (isRight, m, x) := bvMulLitSides? w arg then
          let mLit := mkNatLit m
          let prodE := mkNatMul mLit (mkApp2 (k0 ``BitVec.toNat) a x)
          if let some hlt ← pIneq prodE boundE true then
            let thm := if isRight then "bv_mul_const_toNat_of_lt" else "bv_const_mul_toNat_of_lt"
            let hStep := mkApp5 (fcNat thm) a mLit x (mkBoolRefl ``Bool.true) hlt
            let nr ← normNatAffGoal elemRef prodE (fuel - 1) useCanon proveIneq?
            return { nr with pf? := chainNatEq e prodE nr.normExpr (some hStep) nr.pf? }
        else if let some (x, s) := bvShlNatSides? w arg then
          let pLit := mkNatLit (2 ^ s)
          let prodE := mkNatMul pLit (mkApp2 (k0 ``BitVec.toNat) a x)
          if let some hlt ← pIneq prodE boundE true then
            let hStep := mkApp6 (fcNat "bv_shl_nat_toNat_of_lt") a (mkNatLit s) pLit x
              (mkNatRefl pLit) hlt
            let nr ← normNatAffGoal elemRef prodE (fuel - 1) useCanon proveIneq?
            return { nr with pf? := chainNatEq e prodE nr.normExpr (some hStep) nr.pf? }
    else if tag == 3 then
      let na ← normNatAffGoal elemRef a fuel useCanon proveIneq?
      let nb ← normNatAffGoal elemRef b fuel useCanon proveIneq?
      let res := foldNatAdd e e.appFn!.appFn! a b na nb
      if let some s := res.base? then
        if !(isEmptyEGoal (← get)) then
          if res.off == 0 && fuel > 0 then
            if s != e then
              if let some k ← findKey? e useCanon then
                if (← Meta.Grind.getRoot k) != k then return ← canonLeaf e e none (fuel - 1)
            return ← canonLeaf e s res.pf? (fuel - 1)
          if let some k ← findKey? e useCanon then
            if let some (n, pf) ← egraphNatKeyGoal? k then
              return { base? := none, off := n, pf? := some pf }
      return res
    else if tag == 4 then
      let nr ← normNatAffGoal elemRef a (fuel - 1) useCanon proveIneq?
      return { nr with pf? := chainNatEq e a nr.normExpr hStep? nr.pf? }
    else if tag == 5 || tag == 11 then
      if let some (n, hn?) ← evalNatGoal? e then return { base? := none, off := n, pf? := hn? }
      if tag == 5 && fuel > 0 then
        if let some res ← normSymListLen e (fuel - 1) then return res
    else if tag == 6 then
      if let some (n, hn?) := evalFixedOrReflLenPure? (← getEnv) a then
        return { base? := none, off := n, pf? := hn? }
      if fuel > 0 then
        if let some res ← normSymListLen e (fuel - 1) then return res
    else
      let na ← normNatAffGoal elemRef a (fuel - 1) useCanon proveIneq?
      let nb ← normNatAffGoal elemRef b (fuel - 1) useCanon proveIneq?
      if tag == 10 then
        -- `u % m = u` when `u < m`
        if let some pIneq := proveIneq? then
          let a' := na.normExpr
          let b' := nb.normExpr
          let hCongr? := combineBinNatEq e.appFn!.appFn! a a' b b' na.pf? nb.pf?
          if let some hlt ← pIneq a' b' true then
            let mid := mkApp2 e.appFn!.appFn! a' b'
            let hMod := mkApp3 (fcNat "nat_mod_eq_of_lt") a' b' hlt
            return { na with pf? := chainNatEq e mid a' hCongr? (some hMod) }
      match finishNatBinStepPure? (tag - 7) e a b na nb with
      | some (.inl done) => return done
      | some (.inr (out, hOut?)) =>
        if tag == 9 && out != e && (natDivSides? out).isNone then
          let nr ← normNatAffGoal elemRef out (fuel - 1) useCanon proveIneq?
          return { nr with pf? := chainNatEq e out nr.normExpr hOut? nr.pf? }
        return ← canonLeaf e out hOut? (fuel - 1)
      | none => pure ()
  canonLeaf e e none fuel
where
  @[noinline] normSymListLen (e : Expr) (remFuel : Nat) : Meta.Grind.GoalM (Option NatAffine) := do
    let u := lvl0 e
    let α := argAt e 0
    let xsRaw := (argAt e 1).consumeMData
    let xs := (← unfoldLetFVar? xsRaw).getD xsRaw
    let mkLen (l : Expr) := mkApp2 (mkConst ``List.length [u]) α l
    if isAppArity xs ``List.replicate 3 then
      let n := argAt xs 1
      let v := argAt xs 2
      let hRep := mkApp3 (mkConst ``FC.NatFast.list_length_replicate [u]) α n v
      let nr ← normNatAffGoal elemRef n remFuel useCanon proveIneq?
      return some { nr with pf? := chainNatEq e n nr.normExpr (some hRep) nr.pf? }
    if isAppArity xs ``ite 5 then
      let p := argAt xs 1
      let inst := argAt xs 2
      let l1 := argAt xs 3
      let l2 := argAt xs 4
      let n1 ← normNatAffGoal elemRef (mkLen l1) remFuel useCanon proveIneq?
      let n2 ← normNatAffGoal elemRef (mkLen l2) remFuel useCanon proveIneq?
      if n1.base? == n2.base? && n1.off == n2.off then
        let mid := n1.normExpr
        let h1 := n1.pf?.getD (mkNatRefl mid)
        let h2 := n2.pf?.getD (mkNatRefl mid)
        let hIte := mkApp8 (mkConst ``FC.NatFast.list_length_ite_same [u]) α p inst l1 l2 mid h1 h2
        return some { n1 with pf? := some hIte }
      return none
    if isAppArity xs ``List.cons 3 then
      let a := argAt xs 1
      let as := argAt xs 2
      let hCons := mkApp3 (mkConst ``List.length_cons [u]) α a as
      let rhs := mkNatAdd (mkLen as) (mkNatLit 1)
      let nr ← normNatAffGoal elemRef rhs remFuel useCanon proveIneq?
      return some { nr with pf? := chainNatEq e rhs nr.normExpr (some hCons) nr.pf? }
    let some pIneq := proveIneq? | return none
    let proveLeLen (lhsE l : Expr) : Meta.Grind.GoalM (Option Expr) := do
      let lLen := mkLen l
      if let some h ← pIneq lhsE lLen false then return some h
      let nl ← normNatAffGoal elemRef lLen remFuel useCanon proveIneq?
      if let some hEq := nl.pf? then
        let lNorm := nl.normExpr
        if let some h ← pIneq lhsE lNorm false then
          return some (mkApp5 (fcNat "le_of_le_eq") lhsE lNorm lLen h hEq)
      return none
    if let some (as0, bs0) := isStdListAppend u α xs then
      let as := (← unfoldLetFVar? as0.consumeMData).getD as0.consumeMData
      let bs := (← unfoldLetFVar? bs0.consumeMData).getD bs0.consumeMData
      if isAppArity as ``List.take 3 && isAppArity bs ``List.drop 3 then
        let k1 := (argAt as 1).consumeMData
        let k2 := (argAt bs 1).consumeMData
        if k1 == k2 then
          let xs1 := (argAt as 2).consumeMData
          let ys1 := (argAt bs 2).consumeMData
          if let some hx ← proveLeLen k1 xs1 then
            if let some hy ← proveLeLen k1 ys1 then
              let hApp := mkApp6 (mkConst ``FC.NatFast.list_length_take_append_drop [u])
                α k1 xs1 ys1 hx hy
              let yLen := mkLen ys1
              let nr ← normNatAffGoal elemRef yLen remFuel useCanon proveIneq?
              return some { nr with pf? := chainNatEq e yLen nr.normExpr (some hApp) nr.pf? }
      return none
    if isAppArity xs ``List.take 3 then
      let lenE := (argAt xs 1).consumeMData
      let inner := (← unfoldLetFVar? (argAt xs 2).consumeMData).getD (argAt xs 2).consumeMData
      if isAppArity inner ``List.drop 3 then
        let offE := (argAt inner 1).consumeMData
        let baseL := (argAt inner 2).consumeMData
        if let some h ← proveLeLen (mkNatAdd offE lenE) baseL then
          let hTD := mkApp5 (mkConst ``FC.NatFast.list_length_take_drop_of_le [u])
            α offE lenE baseL h
          let nr ← normNatAffGoal elemRef lenE remFuel useCanon proveIneq?
          return some { nr with pf? := chainNatEq e lenE nr.normExpr (some hTD) nr.pf? }
      if let some h ← proveLeLen lenE inner then
        let hT := mkApp4 (mkConst ``FC.NatFast.list_length_take_of_le [u]) α lenE inner h
        let nr ← normNatAffGoal elemRef lenE remFuel useCanon proveIneq?
        return some { nr with pf? := chainNatEq e lenE nr.normExpr (some hT) nr.pf? }
      return none
    if isAppArity xs ``List.drop 3 then
      let nE := (argAt xs 1).consumeMData
      let inner := (← unfoldLetFVar? (argAt xs 2).consumeMData).getD (argAt xs 2).consumeMData
      let innerLen := mkLen inner
      let nIn ← normNatAffGoal elemRef innerLen remFuel useCanon proveIneq?
      let inNorm := nIn.normExpr
      if let some (m, x) := natMulConstAtom? inNorm then
        if m == 2 && x == nE then
          let hIn := nIn.pf?.getD (mkNatRefl inNorm)
          let hD := mkApp4 (mkConst ``FC.NatFast.list_length_drop_two_mul [u]) α nE inner hIn
          let nr ← normNatAffGoal elemRef nE remFuel useCanon proveIneq?
          return some { nr with pf? := chainNatEq e nE nr.normExpr (some hD) nr.pf? }
      if let some (lhs, rhs) := natAddSides? inNorm then
        if lhs == nE then
          let hIn := nIn.pf?.getD (mkNatRefl inNorm)
          let hD := mkApp5 (mkConst ``FC.NatFast.list_length_drop_add_cancel [u])
            α nE rhs inner hIn
          let nr ← normNatAffGoal elemRef rhs remFuel useCanon proveIneq?
          return some { nr with pf? := chainNatEq e rhs nr.normExpr (some hD) nr.pf? }
      return none
    return none
  canonLeaf (orig cur : Expr) (hToCur? : Option Expr) (remFuel : Nat) :
      Meta.Grind.GoalM NatAffine := do
    let curC := canonBvLits cur
    if let some k ← findKey? cur useCanon then
      if let some (n, hLit) ← egraphNatKeyGoal? k then
        return { base? := none, off := n,
                 pf? := chainNatEq orig cur (mkNatLit n) hToCur? (some hLit) }
      let root ← Meta.Grind.getRoot k
      if root == k then return { base? := some (canonBvLits k), off := 0, pf? := hToCur? }
      if (← inferType root).isConstOf ``Nat then
        let hTot? := chainNatEq orig cur root hToCur? (some (← Meta.Grind.mkEqProof k root))
        if remFuel > 0 && root != cur && root != orig then
          let nr ← normNatAffGoal elemRef root (remFuel - 1) useCanon proveIneq?
          return { nr with pf? := chainNatEq orig root nr.normExpr hTot? nr.pf? }
        return { base? := some (canonBvLits root), off := 0, pf? := hTot? }
      return { base? := some (canonBvLits k), off := 0, pf? := hToCur? }
    if curC != cur then
      if let some k ← findKey? curC useCanon then
        if let some (n, hLit) ← egraphNatKeyGoal? k then
          return { base? := none, off := n,
                   pf? := chainNatEq orig curC (mkNatLit n) hToCur? (some hLit) }
        let root ← Meta.Grind.getRoot k
        if root == k then return { base? := some curC, off := 0, pf? := hToCur? }
        if (← inferType root).isConstOf ``Nat then
          let hTot? := chainNatEq orig curC root hToCur? (some (← Meta.Grind.mkEqProof k root))
          if remFuel > 0 && root != curC && root != orig then
            let nr ← normNatAffGoal elemRef root (remFuel - 1) useCanon proveIneq?
            return { nr with pf? := chainNatEq orig root nr.normExpr hTot? nr.pf? }
          return { base? := some (canonBvLits root), off := 0, pf? := hTot? }
        return { base? := some curC, off := 0, pf? := hToCur? }
    if let some (uLvl, uTy, f, uRaw0, isLen) := unaryToNatInfo? cur then
      let uRaw := uRaw0.consumeMData
      let u0 := (← unfoldLetFVar? uRaw).getD uRaw
      let cur0 := if u0 == uRaw then cur else mkApp f u0
      let (u, curE, hCur?) ←
        if remFuel > 0 && isAppArity u0 ``GetElem.getElem 8 then
          dedupGetElem orig cur0 hToCur? uLvl uTy f u0 (remFuel - 1)
        else pure (u0, cur0, hToCur?)
      if let some (done, outE, hOut?) ←
          stepUnaryEqcGoal? orig curE hCur? uLvl uTy f uRaw u isLen useCanon then
        if !done && remFuel > 0 && outE != orig then
          let nr ← normNatAffGoal elemRef outE (remFuel - 1) useCanon proveIneq?
          return { nr with pf? := chainNatEq orig outE nr.normExpr hOut? nr.pf? }
        return { base? := some (canonBvLits outE), off := 0, pf? := hOut? }
      return { base? := some (canonBvLits curE), off := 0, pf? := hCur? }
    return { base? := some curC, off := 0, pf? := hToCur? }
  @[noinline] dedupGetElem (orig cur0 : Expr) (hToCur? : Option Expr)
      (uLvl : Level) (uTy f u0 : Expr) (subFuel : Nat) :
      Meta.Grind.GoalM (Expr × Expr × Option Expr) := do
    let p5 := u0.appFn!.appFn!.appFn!
    let xsRaw := (argAt u0 5).consumeMData
    let xs := (← unfoldLetFVar? xsRaw).getD xsRaw
    let idx := (argAt u0 6).consumeMData
    let hb := argAt u0 7
    if let some ent := findElemExact? (← elemRef.get) p5 xs idx then
      return (ent.fullE, mkApp f ent.fullE, hToCur?)
    let coll := argAt u0 0
    let elemTy := argAt u0 2
    let lLvl := lvl0 coll
    let isList := isAppArity coll ``List 1 &&
      argAt u0 4 == mkApp (mkConst ``List.instGetElemNatLtLength [lLvl]) elemTy
    if isList then
      let ni ← normNatAffGoal elemRef idx subFuel useCanon
      if let some ent := findElemByNorm? (← elemRef.get) p5 xs ni then
        let midI := ni.normExpr
        let hIdx := (chainNatEq idx midI ent.iOrig ni.pf?
          (ent.iNorm.pf?.map (mkNatSymm ent.iOrig midI ·))).getD (mkNatRefl idx)
        let hEl := mkApp7 (mkConst ``FC.NatFast.list_getElem_idx_eq [lLvl])
          elemTy xs idx ent.iOrig hb ent.hBound hIdx
        let nextE := mkApp f ent.fullE
        let hCongr := mkApp6 (mkConst ``congrArg [uLvl, Level.one])
          uTy (k0 ``Nat) u0 ent.fullE f hEl
        return (ent.fullE, nextE, chainNatEq orig cur0 nextE hToCur? (some hCongr))
      elemRef.modify (·.push {
        prefix5 := p5, isList := true, xs, iOrig := idx, iNorm := ni, hBound := hb, fullE := u0 })
      return (u0, cur0, hToCur?)
    elemRef.modify (·.push {
      prefix5 := p5, isList := false,
      xs, iOrig := idx, iNorm := { base? := none, off := 0, pf? := none },
      hBound := hb, fullE := u0 })
    return (u0, cur0, hToCur?)

@[noinline] private partial def proveNatModZeroGoal? (a n : Expr) :
    Meta.Grind.GoalM (Option Expr) := do
  let nn? := (← evalNatGoal? n).map (·.1) <|> natLitOf? n
  if let some pf := proveNatModZeroPure? a n nn? then return some pf
  let z := mkNatLit 0
  if let some (na, ha?) ← evalNatGoal? a then
    if na == 0 then
      let h0 := mkApp (k0 ``Nat.zero_mod) n
      return some <| match ha? with
        | none => h0
        | some ha =>
          mkApp7 (fcNat "mod_zero_of_eq") z a n n (mkNatSymm a z ha) (mkNatRefl n) h0
  let some ka ← findKey? a | return none
  let nodes ← collectEqcNodes ka 8
  let rec tryEqc (i : Nat) : Meta.Grind.GoalM (Option Expr) := do
    if h : i < nodes.size then
      let cand := nodes[i]
      if cand != a then
        if let some hC := proveNatModZeroPure? cand n nn? 4 then
          return some <| mkApp7 (fcNat "mod_zero_of_eq") cand a n n
            (← Meta.Grind.mkEqProof cand ka) (mkNatRefl n) hC
      tryEqc (i + 1)
    else return none
  tryEqc 0

/-- Tag: `0 = LE`, `1 = LT`, `2 = Eq`. -/
private abbrev LCtxIneq := Expr × Expr × Expr × UInt8

@[noinline] private partial def collectLCtxIneqs : MetaM (Array LCtxIneq) := do
  let rec visit (ty pf : Expr) (fuel : Nat) (acc : Array LCtxIneq) : Array LCtxIneq :=
    if fuel == 0 then acc else
    let ty := ty.consumeMData
    if isAppArity ty ``And 2 then
      let p1 := argAt ty 0
      let p2 := argAt ty 1
      visit p2 (mkApp3 (k0 ``And.right) p1 p2 pf) (fuel - 1)
        (visit p1 (mkApp3 (k0 ``And.left) p1 p2 pf) (fuel - 1) acc)
    else if let some (a, b) := natLtSides? ty then acc.push (a, b, pf, 1)
    else if let some (a, b) := natLeSides? ty then acc.push (a, b, pf, 0)
    else if isAppArity ty ``Eq 3 && (argAt ty 0).isConstOf ``Nat then
      let a := argAt ty 1
      let b := argAt ty 2
      if a == b then acc else acc.push (a, b, pf, 2)
    else if isAppArity ty ``Not 1 then
      let inner := ty.appArg!.consumeMData
      if let some (b, a) := natLeSides? inner then
        acc.push (a, b, mkApp3 (fcNat "lt_of_not_le") a b pf, 1)
      else if let some (b, a) := natLtSides? inner then
        acc.push (a, b, mkApp3 (fcNat "le_of_not_lt") a b pf, 0)
      else acc
    else acc
  return (← collectCleanLCtxHyps).foldl (init := #[]) fun acc (ty, pf) => visit ty pf 8 acc

@[noinline] private def sameNatFast? (x y : Expr) : MetaM Bool := do
  if x == y then return true
  if isAppArity x ``List.length 2 && isAppArity y ``List.length 2 && x.appArg! == y.appArg! then
    return true
  if x.isFVar || y.isFVar ||
      (isAppArity x ``BitVec.toNat 2 && (natLitOf? y).isSome) ||
      (isAppArity y ``BitVec.toNat 2 && (natLitOf? x).isSome) ||
      (x.getAppFn == y.getAppFn && (x.hasFVar || y.hasFVar)) then
    return ← withReducible (isDefEq x y)
  return false

@[noinline] private def mkTransportedIneqPure (rel a b a' b' : Expr) (ha? hb? : Option Expr)
    (liftedPf : Expr) : Expr :=
  match mkBinCongr1? (k0 ``Nat) (mkSort Level.zero) rel a' a b' b ha? hb? with
  | none => liftedPf
  | some hEq =>
    mkApp4 (mkConst ``Eq.mp [Level.zero]) (mkApp2 rel a' b') (mkApp2 rel a b) hEq liftedPf

@[noinline] private partial def tryDirectLCtxIneq? (ineqs : Array LCtxIneq) (a b : Expr)
    (strict : Bool) : Meta.Grind.GoalM (Option Expr) := do
  let liftPf (a' b' pf : Expr) (tag : UInt8) : Expr :=
    if tag == 1 && !strict then mkApp3 (k0 ``Nat.le_of_lt) a' b' pf
    else if tag == 2 then mkApp3 (k0 ``Nat.le_of_eq) a' b' pf
    else pf
  let rec findExact (i : Nat) : MetaM (Option Expr) := do
    if h : i < ineqs.size then
      let (a', b', pf, tag) := ineqs[i]
      if tag == 1 || !strict then
        if (← sameNatFast? b' b) && (← sameNatFast? a' a) then
          return some (liftPf a' b' pf tag)
        if tag == 2 && !strict then
          if (← sameNatFast? a' b) && (← sameNatFast? b' a) then
            return some (mkApp3 (k0 ``Nat.le_of_eq) b' a' (mkNatSymm a' b' pf))
      findExact (i + 1)
    else return none
  if let some pf ← findExact 0 then return some pf
  if isEmptyEGoal (← get) then return none
  let rel := if strict then mkApp2 (mkConst ``LT.lt [Level.zero]) (k0 ``Nat) (k0 ``instLTNat)
             else mkApp2 (mkConst ``LE.le [Level.zero]) (k0 ``Nat) (k0 ``instLENat)
  let ka? ← findKey? a
  let kb? ← findKey? b
  let rec findSingleEqc (i : Nat) : Meta.Grind.GoalM (Option Expr) := do
    if h : i < ineqs.size then
      let (a', b', pf, tag) := ineqs[i]
      if tag == 1 || !strict then
        if let some ka := ka? then
          if ← sameNatFast? b' b then
            if let some ka' ← findKey? a' false then
              if ← Meta.Grind.isEqv ka' ka then
                let hA ← Meta.Grind.mkEqProof ka' ka
                return some (mkTransportedIneqPure rel a b a' b (some hA) none
                  (liftPf a' b' pf tag))
        if let some kb := kb? then
          if ← sameNatFast? a' a then
            if let some kb' ← findKey? b' false then
              if ← Meta.Grind.isEqv kb' kb then
                let hB ← Meta.Grind.mkEqProof kb' kb
                return some (mkTransportedIneqPure rel a b a b' none (some hB)
                  (liftPf a' b' pf tag))
      findSingleEqc (i + 1)
    else return none
  findSingleEqc 0

@[noinline] private def mkHarvestEdgePure (a b s1 s2 : Expr) (c1 c2 : Nat) (h1 h2 h : Expr)
    (strict : Bool) : OffsetEdge :=
  if strict then
    let c1' := c1 + 1
    { src := s1, c1 := c1', dst := s2, c2,
      pf := mkApp3 (mkApp8 (fcNat "offset_le_of_lt")
          a b s1 s2 (mkNatLit c1) (mkNatLit c1') (mkNatLit c2) h1)
        h2 (mkNatRefl (mkNatLit c1')) h }
  else
    { src := s1, c1, dst := s2, c2,
      pf := mkApp (mkApp8 (fcNat "offset_le_of_le")
          a b s1 s2 (mkNatLit c1) (mkNatLit c2) h1 h2) h }

@[noinline] private partial def harvestOffsetEdges (elemRef : IO.Ref (Array ElemEntry))
    (ineqs : Array LCtxIneq) : Meta.Grind.GoalM (Array OffsetEdge) := do
  let z := mkNatLit 0
  let seedWord (s : Expr) (acc : Array OffsetEdge) (seen : Array Expr) :
      Meta.Grind.GoalM (Array OffsetEdge × Array Expr) := do
    if s == z || seen.contains s then return (acc, seen)
    let seen := seen.push s
    let some (hi, pfHi) ← bestEqcWordUpper? s | return (acc, seen)
    return (acc.push (mkWordOffEdge s hi pfHi), seen)
  let rec go (i : Nat) (acc : Array OffsetEdge) (seen : Array Expr) :
      Meta.Grind.GoalM (Array OffsetEdge) := do
    if hIdx : i < ineqs.size then
      let (a, b, h, tag) := ineqs[i]
      let na ← normNatAffGoal elemRef a 5 false
      let nb ← normNatAffGoal elemRef b 5 false
      let (s1, c1, h1) := na.toBasePlusOff a
      let (s2, c2, h2) := nb.toBasePlusOff b
      if tag == 2 then
        if s1 == s2 && c1 == c2 then
          go (i + 1) acc seen
        else
          let e1 : OffsetEdge := {
            src := s1, c1, dst := s2, c2,
            pf := mkApp (mkApp8 (fcNat "offset_le_of_eq")
              a b s1 s2 (mkNatLit c1) (mkNatLit c2) h1 h2) h }
          let e2 : OffsetEdge := {
            src := s2, c1 := c2, dst := s1, c2 := c1,
            pf := mkApp (mkApp8 (fcNat "offset_le_of_eq_symm")
              b a s2 s1 (mkNatLit c2) (mkNatLit c1) h2 h1) h }
          let (acc, seen) ← seedWord s1 (acc.push e1 |>.push e2) seen
          let (acc, seen) ← seedWord s2 acc seen
          go (i + 1) acc seen
      else
        let strict := tag == 1
        if s1 == s2 && (!strict && c1 ≤ c2) then
          go (i + 1) acc seen
        else
          let edge := mkHarvestEdgePure a b s1 s2 c1 c2 h1 h2 h strict
          let (acc, seen) ← seedWord s1 (acc.push edge) seen
          let (acc, seen) ← seedWord s2 acc seen
          go (i + 1) acc seen
    else return acc
  go 0 #[] #[]

@[noinline] private def directBaseUpper? (s : Expr) : Meta.Grind.GoalM (Option (Nat × Expr)) := do
  if let some r ← bestEqcWordUpper? s then return some r
  if let some (u, v) := natAddSides? s then
    if let some (hu, pfu) ← bestEqcWordUpper? u then
      if let some (hv, pfv) ← bestEqcWordUpper? v then
        if hu + hv ≤ 2 ^ 128 then
          return some (hu + hv, mkApp8 (fcNat "add_le_const") u v (mkNatLit hu) (mkNatLit hv)
            (mkNatLit (hu + hv)) pfu pfv (mkBoolRefl ``Bool.true))
  return none

private abbrev SymEdges := Array OffsetEdge × Array ElemEntry

private structure SymGoalKey where
  mvarId         : MVarId
  nextIdx        : Nat
  numFacts       : Nat
  lctxNumIndices : Nat
  lastFVarId     : Option FVarId
  deriving Nonempty

private instance : BEq SymGoalKey where
  beq a b :=
    a.mvarId == b.mvarId && a.nextIdx == b.nextIdx && a.numFacts == b.numFacts &&
      a.lctxNumIndices == b.lctxNumIndices && a.lastFVarId == b.lastFVarId

private structure SymGoalCache where
  key     : SymGoalKey
  edges?  : Option SymEdges
  queries : Array (Expr × Option (Bool × Expr))
  deriving Nonempty

private initialize symGoalCacheRef : IO.Ref (Array SymGoalCache) ← IO.mkRef #[]

@[inline] private def lastLCtxFVarId? (lctx : LocalContext) : Option FVarId :=
  let rec go : Nat → Option FVarId
    | 0 => none
    | n + 1 => match lctx.decls[n]! with | some d => some d.fvarId | none => go n
  go lctx.decls.size

private def findSymCache? (arr : Array SymGoalCache) (m : MVarId) : Option (Fin arr.size) :=
  let rec go : Nat → Option (Fin arr.size)
    | 0 => none
    | n + 1 =>
      if h : n < arr.size then
        if arr[n].key.mvarId == m then some ⟨n, h⟩ else go n
      else go n
  go arr.size

@[noinline] private partial def findSymQuery? (qs : Array (Expr × Option (Bool × Expr)))
    (prop : Expr) (i : Nat := 0) : Option (Option (Bool × Expr)) :=
  if h : i < qs.size then
    let (p, r) := qs[i]
    if p == prop then some r else findSymQuery? qs prop (i + 1)
  else none

@[noinline] private def syncSymGoalCache : Meta.Grind.GoalM SymGoalCache := do
  let g ← get
  let lctx ← getLCtx
  let key : SymGoalKey := {
    mvarId := g.mvarId, nextIdx := g.nextIdx, numFacts := g.facts.size,
    lctxNumIndices := lctx.numIndices, lastFVarId := lastLCtxFVarId? lctx }
  let arr ← symGoalCacheRef.get
  if let some idx := findSymCache? arr key.mvarId then
    if arr[idx].key == key then return arr[idx]
  symGoalCacheRef.modifyGet fun cur =>
    let fresh : SymGoalCache := { key, edges? := none, queries := #[] }
    match findSymCache? cur key.mvarId with
    | some idx =>
      let e := cur[idx]
      if e.key == key then (e, cur) else (fresh, cur.set idx fresh)
    | none =>
      (fresh, (if cur.size < 32 then cur else cur.extract 1 cur.size).push fresh)

@[noinline] private def commitSymGoalCache (key : SymGoalKey) (newEdges? : Option SymEdges)
    (newQuery? : Option (Expr × Option (Bool × Expr))) : IO Unit :=
  symGoalCacheRef.modify fun cur =>
    if let some idx := findSymCache? cur key.mvarId then
      let e := cur[idx]
      if e.key != key then cur else
        let edges? := newEdges? <|> e.edges?
        let queries := match newQuery? with
          | some q => if e.queries.size < 64 then e.queries.push q else e.queries
          | none => e.queries
        cur.set idx { e with edges?, queries }
    else cur

@[noinline] private def monoUpperTargetsPure (sA : Expr) :
    Array (Expr × (Expr → Nat → Expr → Expr)) :=
  let bt := mkBoolRefl ``Bool.true
  if let some (u, v) := natSubSides? sA then
    #[(u, fun sU offU hU => mkApp5 (fcNat "sub_offset_le") u v sU (mkNatLit offU) hU)]
  else if let some (u, m) := natModSides? sA then
    #[(u, fun sU offU hU => mkApp5 (fcNat "mod_offset_le") u m sU (mkNatLit offU) hU)]
  else if let some (m, q) := natMulConstAtom? sA then
    match natDivSides? q with
    | some (u, dE) =>
      if natLitOf? dE == some m then
        #[(u, fun sU offU hU =>
          mkApp5 (fcNat "mul_div_offset_le") (mkNatLit m) u sU (mkNatLit offU) hU)]
      else #[]
    | none => #[]
  else if isAppArity sA ``BitVec.toNat 2 then
    let wE := argAt sA 0
    match natLitOf? wE with
    | some w =>
      if w > 128 then #[] else
      let arg := (argAt sA 1).consumeMData
      if let some u := bvOfNatArg? w arg then
        #[(u, fun sU offU hU =>
          mkApp5 (fcNat "bv_ofNat_toNat_offset_le") wE u sU (mkNatLit offU) hU)]
      else if let some (x, y) := bvAddSides? w arg then
        let sumE := mkNatAdd (mkApp2 (k0 ``BitVec.toNat) wE x) (mkApp2 (k0 ``BitVec.toNat) wE y)
        #[(sumE, fun sU offU hU =>
          mkApp6 (fcNat "bv_add_toNat_offset_le") wE x y sU (mkNatLit offU) hU)]
      else if let some (x, s) := bvShlNatSides? w arg then
        let pLit := mkNatLit (2 ^ s)
        let prodE := mkNatMul pLit (mkApp2 (k0 ``BitVec.toNat) wE x)
        #[(prodE, fun sU offU hU =>
          mkApp8 (fcNat "bv_shl_nat_toNat_offset_le") wE (mkNatLit s) pLit x sU (mkNatLit offU)
            (mkNatRefl pLit) hU)]
      else #[]
    | none => #[]
  else if let some (num, dE) := natDivSides? sA then
    match natLitOf? dE with
    | some m =>
      if m == 0 || !isAppArity num ``BitVec.toNat 2 then #[] else
      let wE := argAt num 0
      match natLitOf? wE with
      | some w =>
        if w > 128 || m ≥ 2 ^ w then #[] else
        let arg := (argAt num 1).consumeMData
        match bvMulLitSides? w arg with
        | some (isRight, m', x) =>
          if m' == m then
            let thm :=
              if isRight then "bv_mul_const_div_offset_le" else "bv_const_mul_div_offset_le"
            let xNat := mkApp2 (k0 ``BitVec.toNat) wE x
            #[(xNat, fun sU offU hU =>
              mkApp8 (fcNat thm) wE (mkNatLit m) x sU (mkNatLit offU) bt bt hU)]
          else #[]
        | none => #[]
      | none => #[]
    | none => #[]
  else if isAppArity sA ``List.length 2 then
    let u := lvl0 sA
    let α := argAt sA 0
    let xs := (argAt sA 1).consumeMData
    if isAppArity xs ``List.take 3 then
      let n := argAt xs 1
      let l := argAt xs 2
      let lLen := mkApp2 (mkConst ``List.length [u]) α l
      #[(n, fun sU offU hU =>
          mkApp6 (mkConst ``FC.NatFast.list_length_take_le_n [u]) α n l sU (mkNatLit offU) hU),
        (lLen, fun sU offU hU =>
          mkApp6 (mkConst ``FC.NatFast.list_length_take_le_xs [u]) α n l sU (mkNatLit offU) hU)]
    else #[]
  else #[]

@[noinline] private partial def buildMonoEdgesGoal (elemRef : IO.Ref (Array ElemEntry))
    (sA sB : Expr) (baseEdges0 : Array OffsetEdge) (depth : Nat := 2) :
    Meta.Grind.GoalM (Array OffsetEdge × Array OffsetEdge) := do
  let z := mkNatLit 0
  let mut baseEdges := baseEdges0
  let mut monoEdges : Array OffsetEdge := #[]
  let mut frontier : Array Expr := #[sA]
  let mut visited : Array Expr := #[sA]
  for _ in [:depth] do
    let mut nextFrontier : Array Expr := #[]
    for cur in frontier do
      for (u, mkPf) in monoUpperTargetsPure cur do
        let nu ← normNatAffGoal elemRef u 3
        let (sU, offU, hU) := nu.toBasePlusOff u
        monoEdges := monoEdges.push { src := cur, c1 := 0, dst := sU, c2 := offU,
                                      pf := mkPf sU offU hU }
        if sB == z && sU != z then
          if let some (hi, pfHi) ← directBaseUpper? sU then
            baseEdges := baseEdges.push (mkWordOffEdge sU hi pfHi)
        if !visited.contains sU then
          visited := visited.push sU
          nextFrontier := nextFrontier.push sU
    frontier := nextFrontier
    if frontier.isEmpty then break
  return (baseEdges, monoEdges)

@[noinline] private def hasGuardReducible (e : Expr) : Bool :=
  (e.find? fun s =>
    isAppArity s ``BitVec.toNat 2 || isAppArity s ``List.take 3 ||
    isAppArity s ``List.drop 3 || isAppArity s ``HMod.hMod 6 ||
    isAppArity s ``Nat.mod 2 || isAppArity s ``List.length 2).isSome

@[noinline] private def appendDivEdgesPure (sA : Expr) (baseEdges : Array OffsetEdge) :
    Array OffsetEdge :=
  match natDivSides? sA with
  | some (u, dE) =>
    match natLitOf? dE with
    | some m =>
      if !(m ≥ 2 && m ≤ 2 ^ 32) then baseEdges else
        let mLit := mkNatLit m
        let bt := mkBoolRefl ``Bool.true
        baseEdges.foldl (init := baseEdges) fun acc e =>
          if e.src == u && e.c1 + (m - 1) ≥ e.c2 then
            match natMulConstAtom? e.dst with
            | some (m', y) =>
              if m' == m then
                let d := (e.c1 + (m - 1) - e.c2) / m
                let pfD := mkApp3 (mkApp6 (fcNat "div_offset_le")
                    mLit u y (mkNatLit e.c1) (mkNatLit e.c2) (mkNatLit d)) bt bt e.pf
                acc.push { src := sA, c1 := d, dst := y, c2 := 0, pf := pfD }
              else acc
            | none => acc
          else acc
    | none => baseEdges
  | none => baseEdges

@[noinline] private def seedGroundUppersGoal (sA sB : Expr) (sAUb? : Option OffsetEdge)
    (edges0 : Array OffsetEdge) : Meta.Grind.GoalM (Array OffsetEdge) := do
  let edges1 ← match sAUb? with
    | some e0 =>
      if e0.src == sA then pure (edges0.push e0)
      else if sB == mkNatLit 0 && sA != mkNatLit 0 then
        match ← directBaseUpper? sA with
        | some (hi, pfHi) => pure (edges0.push (mkWordOffEdge sA hi pfHi))
        | none => pure edges0
      else pure edges0
    | none => pure edges0
  if sB == mkNatLit 0 then
    if let some (_, u) := natMulConstAtom? sA then
      if let some (hi, pfHi) ← bestEqcWordUpper? u then
        return edges1.push (mkWordOffEdge u hi pfHi)
  return edges1

@[noinline] private def checkSameBasePure (a b sA sB : Expr) (kA kB : Nat) (hA hB : Expr)
    (strict : Bool) : Option Expr :=
  if sA == sB && (if strict then kA + 1 else kA) ≤ kB then
    let hRefl := mkApp (k0 ``Nat.le_refl) (mkNatAdd sA (mkNatLit 0))
    some (finishOffProof a b sA sB 0 0 kA kB hA hB hRefl strict)
  else none

@[noinline] private def solveWithBaseEdgesGoal? (elemRef : IO.Ref (Array ElemEntry))
    (baseEdges0 : Array OffsetEdge) (sAUb? : Option OffsetEdge)
    (a b : Expr) (na nb : NatAffine) (strict : Bool) : Meta.Grind.GoalM (Option Expr) := do
  let (sA, kA, hA) := na.toBasePlusOff a
  let (sB, kB, hB) := nb.toBasePlusOff b
  if let some pf := checkSameBasePure a b sA sB kA kB hA hB strict then
    return some pf
  let baseEdges1 ← seedGroundUppersGoal sA sB sAUb? baseEdges0
  let (baseEdges2, monoEdges) ← buildMonoEdgesGoal elemRef sA sB baseEdges1
  let baseEdges := if monoEdges.isEmpty then appendDivEdgesPure sA baseEdges2 else baseEdges2
  return solveOffsetGraphPure a b sA sB kA kB hA hB strict baseEdges monoEdges

@[noinline] private def mkBasicProveIneq (ineqs : Array LCtxIneq)
    (elemRef : IO.Ref (Array ElemEntry)) (baseEdges0 : Array OffsetEdge) : ProveIneqFn :=
  fun x y strict => do
    if let some pf ← tryDirectLCtxIneq? ineqs x y strict then return some pf
    let nx ← normNatAffGoal elemRef x 4 false none
    let ny ← normNatAffGoal elemRef y 4 false none
    let z := mkNatLit 0
    let (sX, kX, hX) := nx.toBasePlusOff x
    let (sY, kY, hY) := ny.toBasePlusOff y
    if let some pf := checkSameBasePure x y sX sY kX kY hX hY strict then return some pf
    let sXUb? ←
      if sY == z && sX != z then
        pure ((← directBaseUpper? sX).map fun (hi, pfHi) => mkWordOffEdge sX hi pfHi)
      else pure none
    if let some e0 := sXUb? then
      if (if strict then kX + 1 else kX) + e0.c2 ≤ kY then
        return some (finishOffProof x y sX z 0 e0.c2 kX kY hX hY e0.pf strict)
    solveWithBaseEdgesGoal? elemRef baseEdges0 sXUb? x y nx ny strict

@[noinline] private def proveNatIneqGoal? (cachedEdges? : Option SymEdges) (a b : Expr)
    (strict : Bool) : Meta.Grind.GoalM (Option Expr × Option SymEdges) := do
  let ineqs ← collectLCtxIneqs
  if let some pf ← tryDirectLCtxIneq? ineqs a b strict then return (some pf, none)
  let z := mkNatLit 0
  let elemRef ← IO.mkRef (match cachedEdges? with | some (_, es) => es | none => #[])
  let na0 ← normNatAffGoal elemRef a
  let nb0 ← normNatAffGoal elemRef b
  let (sA0, kA0, hA0) := na0.toBasePlusOff a
  let (sB0, kB0, hB0) := nb0.toBasePlusOff b
  if let some pf := checkSameBasePure a b sA0 sB0 kA0 kB0 hA0 hB0 strict then
    return (some pf, none)
  let sAUb? ←
    if sB0 == z && sA0 != z then
      pure ((← directBaseUpper? sA0).map fun (hi, pfHi) => mkWordOffEdge sA0 hi pfHi)
    else pure none
  if let some e0 := sAUb? then
    if (if strict then kA0 + 1 else kA0) + e0.c2 ≤ kB0 then
      return (some (finishOffProof a b sA0 z 0 e0.c2 kA0 kB0 hA0 hB0 e0.pf strict), none)
  let mut newEdges? : Option SymEdges := none
  let mut na := na0
  let mut nb := nb0
  let baseEdges0 ← match cachedEdges? with
    | some (es, _) => pure es
    | none =>
      let qHadElems := !(← elemRef.get).isEmpty
      let hElemRef ← IO.mkRef (#[] : Array ElemEntry)
      let es ← harvestOffsetEdges hElemRef ineqs
      let hElems ← hElemRef.get
      newEdges? := some (es, hElems)
      if qHadElems && !hElems.isEmpty then
        let reRef ← IO.mkRef hElems
        na ← normNatAffGoal reRef a
        nb ← normNatAffGoal reRef b
        elemRef.set (← reRef.get)
      else elemRef.set hElems
      pure es
  if let some pf ← solveWithBaseEdgesGoal? elemRef baseEdges0 sAUb? a b na nb strict then
    return (some pf, newEdges?)
  if hasGuardReducible a || hasGuardReducible b then
    let pIneq := mkBasicProveIneq ineqs elemRef baseEdges0
    let naR ← normNatAffGoal elemRef a 5 true (some pIneq)
    let nbR ← normNatAffGoal elemRef b 5 true (some pIneq)
    if let some pf ← solveWithBaseEdgesGoal? elemRef baseEdges0 none a b naR nbR strict then
      return (some pf, newEdges?)
  return (none, newEdges?)

@[noinline] private def fastPropSymGoalCore? (cachedEdges? : Option SymEdges) (tag : UInt8)
    (prop a b : Expr) : Meta.Grind.GoalM (Option (Bool × Expr) × Option SymEdges) := do
  if tag ≥ 2 then
    let (pf?, newEdges?) ← proveNatIneqGoal? cachedEdges? a b (tag == 3)
    return (pf?.map (true, ·), newEdges?)
  if tag == 0 then
    if natLitOf? b == some 0 then
      if let some (lhs, modN) := natModSides? a then
        if let some pf ← proveNatModZeroGoal? lhs modN then return (some (true, pf), none)
    if natLitOf? a == some 0 then
      if let some (rhs, modN) := natModSides? b then
        if let some pf ← proveNatModZeroGoal? rhs modN then
          return (some (true, mkNatSymm b (mkNatLit 0) pf), none)
  let mut newEdges? : Option SymEdges := none
  let pf? ← match ← egraphSameClassGoal? a b with
    | some pf => pure (some pf)
    | none =>
      let elemRef ← IO.mkRef (match cachedEdges? with | some (_, es) => es | none => #[])
      let na ← normNatAffGoal elemRef a 5 false
      let nb ← normNatAffGoal elemRef b 5 false
      if na.base? == nb.base? && na.off == nb.off then
        let mid := na.normExpr
        pure (some ((chainNatEq a mid b na.pf?
          (nb.pf?.map (mkNatSymm b mid ·))).getD (mkNatRefl a)))
      else if hasGuardReducible a || hasGuardReducible b then
        let ineqs ← collectLCtxIneqs
        let baseEdges0 ← match cachedEdges? with
          | some (es, _) => pure es
          | none =>
            let hElemRef ← IO.mkRef (#[] : Array ElemEntry)
            let es ← harvestOffsetEdges hElemRef ineqs
            let hElems ← hElemRef.get
            newEdges? := some (es, hElems)
            elemRef.set hElems
            pure es
        let pIneq := mkBasicProveIneq ineqs elemRef baseEdges0
        let naR ← normNatAffGoal elemRef a 5 true (some pIneq)
        let nbR ← normNatAffGoal elemRef b 5 true (some pIneq)
        if naR.base? == nbR.base? && naR.off == nbR.off then
          let mid := naR.normExpr
          pure (some ((chainNatEq a mid b naR.pf?
            (nbR.pf?.map (mkNatSymm b mid ·))).getD (mkNatRefl a)))
        else pure none
      else pure none
  let out := pf?.map fun pf =>
    if tag == 0 then (true, pf) else (false, Expr.lam `h prop (mkApp (mkBVar 0) pf) .default)
  return (out, newEdges?)

@[noinline] private def fastPropSymGoal? (tag : UInt8) (prop a b : Expr) :
    Meta.Grind.GoalM (Option (Bool × Expr)) := do
  if tag == 2 then
    if a == b then return some (true, mkApp (k0 ``Nat.le_refl) a)
    if natLitOf? a == some 0 then return some (true, mkApp (k0 ``Nat.zero_le) b)
  let c ← syncSymGoalCache
  let ok := !prop.hasExprMVar
  if ok then if let some cached := findSymQuery? c.queries prop then return cached
  let (res, newEdges?) ← fastPropSymGoalCore? c.edges? tag prop a b
  if newEdges?.isSome || ok then
    commitSymGoalCache c.key newEdges? (if ok then some (prop, res) else none)
  return res

/-! ### Top-level proposition decision & narrow `public meta` API -/

/-- Transport a proof of `rel (mkNatLit na) (mkNatLit nb)` (or its negation when `neg`) along
side equalities `a = mkNatLit na` and `b = mkNatLit nb`. -/
@[noinline] private def mkGroundNatRelPfPure (tag : UInt8) (prop a b : Expr) (na nb : Nat)
    (ha? hb? : Option Expr) : Bool × Expr :=
  let rel := prop.appFn!.appFn!
  let la := mkNatLit na
  let lb := mkNatLit nb
  let bt := mkBoolRefl ``Bool.true
  let bf := mkBoolRefl ``Bool.false
  let (ok, litPf) : Bool × Expr :=
    if tag == 0 then
      if na == nb then (true, mkNatRefl la)
      else (false, mkApp3 (mkConst ``Nat.ne_of_beq_eq_false) la lb bf)
    else if tag == 1 then
      if na != nb then (true, mkApp3 (mkConst ``Nat.ne_of_beq_eq_false) la lb bf)
      else (false, Expr.lam `h (mkApp2 rel la lb) (mkApp (mkBVar 0) (mkNatRefl la)) .default)
    else if tag == 2 then
      if na ≤ nb then (true, mkApp3 (mkConst ``Nat.le_of_ble_eq_true) la lb bt)
      else
        let hgt := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkNatLit (nb + 1)) la bt
        (false, mkApp3 (mkConst ``Nat.not_le_of_gt) la lb hgt)
    else
      if na < nb then (true, mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkNatLit (na + 1)) lb bt)
      else
        let hge := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) lb la bt
        (false, mkApp3 (mkConst ``Nat.not_lt_of_ge) lb la hge)
  match mkBinCongr1? (k0 ``Nat) (mkSort Level.zero) rel a la b lb ha? hb? with
  | none => (ok, litPf)
  | some hEq =>
    let lhsP := mkApp2 rel a b
    let rhsP := mkApp2 rel la lb
    if ok then (true, mkApp4 (mkConst ``Eq.mpr [Level.zero]) lhsP rhsP hEq litPf)
    else
      let mp := mkApp4 (mkConst ``Eq.mp [Level.zero]) lhsP rhsP hEq (mkBVar 0)
      (false, Expr.lam `h lhsP (mkApp litPf mp) .default)

/-- Kind tags for `decideNatRelGoal?`: `0 = Eq`, `1 = Ne`, `2 = LE`, `3 = LT` on `Nat`. -/
@[noinline] private def decideNatRelGoal? (tag : UInt8) (prop a b : Expr) :
    Meta.Grind.GoalM (Option (Bool × Expr)) := do
  if let some (na, ha?) ← evalNatGoal? a then
    if let some (nb, hb?) ← evalNatGoal? b then
      return some (mkGroundNatRelPfPure tag prop a b na nb ha? hb?)
  fastPropSymGoal? tag prop a b

/-- Tags: `0..3=natRel(0..3), 4=notP, 5=andP, 6=eqRefl, 7=bvEq, 8=bvNe, 9=genEq, 10=genNe`. -/
@[noinline] private def classifyPropPure? (prop : Expr) : Option (UInt8 × Nat × Expr × Expr) :=
  let d := mkConst ``Nat
  if isAppArity prop ``Not 1 then some (4, 0, prop.appArg!, d)
  else if isAppArity prop ``And 2 then some (5, 0, argAt prop 0, argAt prop 1)
  else if isAppArity prop ``Eq 3 then
    let α := argAt prop 0
    let a := argAt prop 1
    let b := argAt prop 2
    if a == b then some (6, 0, mkApp2 (mkConst ``Eq.refl [lvl0 prop]) α a, d)
    else if α.isConstOf ``Nat then some (0, 0, a, b)
    else match FC.FastPropBv.bitVecWidth? α with
      | some w => some (7, w, a, b)
      | none => some (9, 0, a, b)
  else if isAppArity prop ``Ne 3 then
    let α := argAt prop 0
    let a := argAt prop 1
    let b := argAt prop 2
    if α.isConstOf ``Nat then some (1, 0, a, b)
    else match FC.FastPropBv.bitVecWidth? α with
      | some w => some (8, w, a, b)
      | none => some (10, 0, a, b)
  else if isAppArity prop ``LE.le 4 && (argAt prop 0).isConstOf ``Nat &&
      (argAt prop 1).isConstOf ``instLENat then
    some (2, 0, argAt prop 2, argAt prop 3)
  else if isAppArity prop ``Nat.le 2 then
    some (2, 0, argAt prop 0, argAt prop 1)
  else if isAppArity prop ``LT.lt 4 && (argAt prop 0).isConstOf ``Nat &&
      (argAt prop 1).isConstOf ``instLTNat then
    some (3, 0, argAt prop 2, argAt prop 3)
  else if isAppArity prop ``Nat.lt 2 then
    some (3, 0, argAt prop 0, argAt prop 1)
  else none

@[noinline] private def egraphPropGoal? (prop : Expr) :
    Meta.Grind.GoalM (Option (Bool × Expr)) := do
  let some key ← findKey? prop | return none
  if ← Meta.Grind.isEqTrue key then
    return some (true, mkApp2 (mkConst ``of_eq_true) key (← Meta.Grind.mkEqTrueProof key))
  if ← Meta.Grind.isEqFalse key then
    return some (false, mkApp2 (mkConst ``of_eq_false) key (← Meta.Grind.mkEqFalseProof key))
  return none

@[noinline] private def finishAndLeftFalse (prop p q npf : Expr) : Bool × Expr :=
  (false, Expr.lam `h prop (mkApp npf (mkApp3 (mkConst ``And.left) p q (mkBVar 0))) .default)

@[noinline] private def finishAndRight (prop p q pfP : Expr) : Bool × Expr → Bool × Expr
  | (true, pfQ) => (true, mkApp4 (mkConst ``And.intro) p q pfP pfQ)
  | (false, npfQ) =>
    (false, Expr.lam `h prop (mkApp npfQ (mkApp3 (mkConst ``And.right) p q (mkBVar 0))) .default)

@[noinline] private def flipNeRes (prop : Expr) : Bool × Expr → Bool × Expr
  | (false, npf) => (true, npf)
  | (true, pf) => (false, Expr.lam `h prop (mkApp (mkBVar 0) pf) .default)

private partial def fastPropGoal? (prop : Expr) : Meta.Grind.GoalM (Option (Bool × Expr)) := do
  if prop.isConstOf ``True then return some (true, mkConst ``True.intro)
  if prop.isConstOf ``False then
    return some (false, Expr.lam `h (mkConst ``False) (mkBVar 0) .default)
  if let some r ← egraphPropGoal? prop then return some r
  let some (tag, w, a, b) := classifyPropPure? prop | return none
  if tag ≤ 3 then decideNatRelGoal? tag prop a b
  else if tag == 4 then return (← fastPropGoal? a).map (flipNeRes (mkNot a))
  else if tag == 5 then
    match ← fastPropGoal? a with
    | some (false, npf) => return some (finishAndLeftFalse prop a b npf)
    | some (true, pfP) => return (← fastPropGoal? b).map (finishAndRight prop a b pfP)
    | none => return none
  else if tag == 6 then return some (true, a)
  else if tag ≤ 8 then
    let res? ← FC.FastPropBv.fastBitVecEqGoal? evalNatGoal? w a b
    return if tag == 8 then res?.map (flipNeRes prop) else res?
  else
    return (← egraphSameClassGoal? a b).map fun pf =>
      if tag == 9 then (true, pf) else (false, Expr.lam `h prop (mkApp (mkBVar 0) pf) .default)

/-- Evaluate a `Nat`-typed expression `e` using literals, read-only E-graph equivalence-class
lookup, `Nat` arithmetic, and common `List.length` lemmas. Returns `(n, pf?)` where `none` means
`e` is already defEq to `mkNatLit n`, and `some pf` is a kernel proof of `e = mkNatLit n`. -/
public meta def evalNatViaEGraph? (egoal : Meta.Grind.Goal) (e : Expr) :
    GrindTacticM (Option (Nat × Option Expr)) := do
  if let some n := natLitOf? e then return some (n, none)
  runGoalM egoal (evalNatGoal? e)

public meta def bitVecWidth? (ty : Expr) : Option Nat :=
  FC.FastPropBv.bitVecWidth? ty

/-- Read-only E-graph check whether `a` and `b` are already in the same equivalence class.
Never mutates `egoal`. -/
public meta def egraphSameClass? (egoal : Meta.Grind.Goal) (a b : Expr) :
    GrindTacticM (Option Expr) := do
  if isEmptyEGoal egoal then return none
  runGoalM egoal (egraphSameClassGoal? a b)

/-- Read-only batched E-graph root lookup for `es`. Never mutates `egoal`. -/
public meta def egraphRoots (egoal : Meta.Grind.Goal) (es : Array Expr) :
    GrindTacticM (Array (Option Expr)) := do
  if es.isEmpty then return #[]
  if isEmptyEGoal egoal then return es.map fun _ => none
  runGoalM egoal (FC.FastPropBv.egraphRootsGoal es)

/-- Read-only batched E-graph lookup: for each `e` in `es`, returns `some (root, siblings)` if `e`
is internalized, where `siblings` are up to `limit` address-like expressions (`HAdd`/`HSub`/
`BitVec.ofInt`/`BitVec.setWidth`) in `e`'s equivalence class. Never mutates `egoal`. -/
public meta def egraphAddrClasses (egoal : Meta.Grind.Goal) (es : Array Expr) (limit : Nat := 16) :
    GrindTacticM (Array (Option (Expr × Array Expr))) := do
  if es.isEmpty then return #[]
  if isEmptyEGoal egoal then return es.map fun _ => none
  runGoalM egoal (FC.FastPropBv.egraphAddrClassesGoal es limit)

/-- Decide exact affine `BitVec w` equality `a = b` without invoking `Meta.Grind.solve` or mutating
`egoal`. Returns `some (true, pf)` with `pf : a = b`, `some (false, npf)` with `npf : ¬(a = b)`,
or `none` if undecided. -/
public meta def fastBitVecEq? (egoal : Meta.Grind.Goal) (w : Nat) (a b : Expr) :
    GrindTacticM (Option (Bool × Expr)) := do
  unless w > 0 && w ≤ 128 do return none
  runGoalM egoal (FC.FastPropBv.fastBitVecEqGoal? evalNatGoal? w a b)

/-- Fast E-graph, ground/symbolic `Nat`, and affine `BitVec` decision procedure: returns
`some (true, pf)` with `pf : prop`, `some (false, npf)` with `npf : ¬prop`, or `none` if
undecided. Never mutates `egoal` or invokes `Meta.Grind.solve`. -/
public meta def fastProp? (egoal : Meta.Grind.Goal) (prop : Expr) :
    GrindTacticM (Option (Bool × Expr)) := do
  if prop.isConstOf ``True then return some (true, mkConst ``True.intro)
  if prop.isConstOf ``False then
    return some (false, Expr.lam `h (mkConst ``False) (mkBVar 0) .default)
  runGoalM egoal (fastPropGoal? prop)

end FC.FastProp

end
