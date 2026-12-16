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
set_option compiler.extract_closed false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

meta section

namespace FC.FastProp

open Lean Meta
open Lean.Elab.Tactic.Grind (GrindTacticM)
open FC.FastPropBv (isAppArity argAt lvl0 natLitOf? k0 mkNatRefl mkBoolRefl fcNat mkStdNatBinFn
  mkCongrArg1 mkBinCongr1? isEmptyEGoal findKey? collectEqcNodes egraphSameClassGoal?
  stepBVToNatPure? directWordUpper? unaryToNatInfo?
  bvLitVal? canonBvLits bvAddSides? bvMulLitSides? bvShlNatSides? bvOfNatArg? bvMulPow2ModZeroPure?)

/-! ### Fast E-graph `Nat` evaluation -/

private structure GEnv where
  gRef      : IO.Ref Meta.Grind.Goal
  gMeth     : Meta.Grind.MethodsRef
  gCtx      : Meta.Grind.Context
  gSt       : IO.Ref Meta.Grind.State
  sCtx      : Meta.Sym.Context
  sSt       : IO.Ref Meta.Sym.State
  mCtx      : Meta.Context
  mSt       : IO.Ref Meta.State
  cCtx      : Core.Context
  cSt       : IO.Ref Core.State
  errRef    : IO.Ref (Option Exception)
  egoal     : Meta.Grind.Goal
  emptyGoal : Bool
  env       : Environment
  lctx      : LocalContext

private abbrev FastM := ReaderT GEnv BaseIO

@[noinline] private def withGEnv {α : Type} (k : FastM α) : Meta.Grind.GoalM α :=
  fun gRef gMeth gCtx gSt sCtx sSt mCtx mSt cCtx cSt => do
    let egoal ← gRef.get
    let env := (← cSt.get).env
    let errRef ← IO.mkRef (none : Option Exception)
    let res ← k { gRef, gMeth, gCtx, gSt, sCtx, sSt, mCtx, mSt, cCtx, cSt, errRef,
                  egoal, emptyGoal := isEmptyEGoal egoal, env, lctx := mCtx.lctx }
    if let some ex ← errRef.get then throw ex
    return res

@[noinline] private def catchGoal {α : Type} (d : α) (k : Meta.Grind.GoalM α) : FastM α :=
  fun e => do
    if (← e.errRef.get).isSome then return d
    match ← (k e.gRef e.gMeth e.gCtx e.gSt e.sCtx e.sSt e.mCtx e.mSt e.cCtx e.cSt).toBaseIO with
    | .ok v => return v
    | .error ex => e.errRef.set (some ex); return d

@[noinline] private def catchMeta {α : Type} (d : α) (k : MetaM α) : FastM α :=
  fun e => do
    if (← e.errRef.get).isSome then return d
    match ← (k e.mCtx e.mSt e.cCtx e.cSt).toBaseIO with
    | .ok v => return v
    | .error ex => e.errRef.set (some ex); return d

@[noinline] private def gFindKey? (x : Expr) (useCanon : Bool := true) : FastM (Option Expr) :=
  catchGoal none (findKey? x useCanon)

@[noinline] private def gCollectEqc (k : Expr) (lim : Nat) : FastM (Array Expr) :=
  catchGoal #[] (collectEqcNodes k lim)

@[noinline] private def gMkEqProof (a b : Expr) : FastM Expr :=
  catchGoal default (Meta.Grind.mkEqProof a b)

@[noinline] private def gGetRoot (k : Expr) : FastM Expr :=
  catchGoal k (Meta.Grind.getRoot k)

@[noinline] private def gIsEqv (a b : Expr) : FastM Bool :=
  catchGoal false (Meta.Grind.isEqv a b)

@[noinline] private def gIsEqTrue (k : Expr) : FastM Bool :=
  catchGoal false (Meta.Grind.isEqTrue k)

@[noinline] private def gMkEqTrueProof (k : Expr) : FastM Expr :=
  catchGoal default (Meta.Grind.mkEqTrueProof k)

@[noinline] private def gIsEqFalse (k : Expr) : FastM Bool :=
  catchGoal false (Meta.Grind.isEqFalse k)

@[noinline] private def gMkEqFalseProof (k : Expr) : FastM Expr :=
  catchGoal default (Meta.Grind.mkEqFalseProof k)

@[noinline] private def gSameClass? (a b : Expr) : FastM (Option Expr) :=
  catchGoal none (egraphSameClassGoal? a b)

@[noinline] private def gInferType (x : Expr) : FastM Expr :=
  catchMeta default (inferType x)

@[noinline] private def gIsDefEqRed (x y : Expr) : FastM Bool :=
  catchMeta false (withReducible (isDefEq x y))

@[noinline] private def runGoalM {α : Type} (egoal : Meta.Grind.Goal)
    (k : Meta.Grind.GoalM α) : GrindTacticM α := do
  let (res, _) ← Lean.Elab.Tactic.Grind.liftGrindM (Meta.Grind.GoalM.run egoal k)
  return res

@[noinline] private def natTy : Expr := k0 ``Nat
@[noinline] private def zeroE : Expr := mkNatLit 0
@[noinline] private def bTrue : Expr := mkBoolRefl ``Bool.true
@[noinline] private def isNatTy (e : Expr) : Bool := e.isConstOf ``Nat
@[noinline] private def isListLen (e : Expr) : Bool := isAppArity e ``List.length 2
@[noinline] private def isBvToNat (e : Expr) : Bool := isAppArity e ``BitVec.toNat 2
@[noinline] private def mkListLen (u : Level) (α l : Expr) : Expr :=
  mkApp2 (mkConst ``List.length [u]) α l
@[noinline] private def mkBvToNat (wE x : Expr) : Expr :=
  mkApp2 (k0 ``BitVec.toNat) wE x
@[noinline] private def fcNatU (s : String) (u : Level) : Expr :=
  mkConst (.mkStr3 "FC" "NatFast" s) [u]
@[noinline] private def kNat (s : String) : Expr :=
  k0 (.mkStr2 "Nat" s)
@[noinline] private def kListU (s : String) (u : Level) : Expr :=
  mkConst (.mkStr2 "List" s) [u]
@[noinline] private def isListApp (e : Expr) (s : String) (k : Nat) : Bool :=
  isAppArity e (.mkStr2 "List" s) k

@[noinline] private def mkNatTrans (a b c h1 h2 : Expr) : Expr :=
  mkApp6 (mkConst ``Eq.trans [Level.one]) natTy a b c h1 h2

@[noinline] private def mkNatSymm (a b h : Expr) : Expr :=
  mkApp4 (mkConst ``Eq.symm [Level.one]) natTy a b h

private def chainNatEq (a b c : Expr) (h1? h2? : Option Expr) : Option Expr :=
  match h1?, h2? with
  | none, none => none
  | some h1, none => some h1
  | none, some h2 => some h2
  | some h1, some h2 => some (mkNatTrans a b c h1 h2)

@[noinline] private def mkNatAddFn : Expr :=
  mkStdNatBinFn ``HAdd.hAdd ``instHAdd ``instAddNat

@[noinline] private def mkNatAdd (a b : Expr) : Expr :=
  mkApp2 mkNatAddFn a b

@[noinline] private def mkNatMul (a b : Expr) : Expr :=
  mkApp2 (mkStdNatBinFn ``HMul.hMul ``instHMul ``instMulNat) a b

/-- Combine proofs `a = a'` and `b = b'` for a binary `Nat → Nat → Nat` operation `f`. -/
@[noinline] private def combineBinNatEq (f a a' b b' : Expr) (ha? hb? : Option Expr) :
    Option Expr :=
  mkBinCongr1? natTy natTy f a a' b b' ha? hb?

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

/-- Pure data plan for `List.length` evaluation (zero higher-order closures). -/
private inductive ListLenPlan where
  | done (res : Option (Nat × Option Expr))
  | unary (arg hLem : Expr) (addOne : Bool)
  | binary (a b hLem binFn : Expr) (op : UInt8) -- 0=add, 1=min, 2=sub(b-a)

@[noinline] private def finishListLenUnary (e arg hLem : Expr) (addOne : Bool) (n : Nat)
    (h? : Option Expr) : Nat × Option Expr :=
  if addOne then
    finishBinListLen e mkNatAddFn arg (mkNatLit 1) hLem (n + 1) n 1 h? none
  else
    (n, some (match h? with | none => hLem | some h => mkNatTrans e arg (mkNatLit n) hLem h))

@[noinline] private def finishListLenBinary (e a b hLem binFn : Expr) (op : UInt8)
    (na nb : Nat) (ha? hb? : Option Expr) : Nat × Option Expr :=
  if op == 0 then
    finishBinListLen e binFn a b hLem (na + nb) na nb ha? hb?
  else if op == 1 then
    finishBinListLen e binFn a b hLem (min na nb) na nb ha? hb?
  else
    finishBinListLen e binFn b a hLem (nb - na) nb na hb? ha?

@[noinline] private def classifyListLenPure (env : Environment) (e : Expr) : ListLenPlan :=
  let u := lvl0 e
  let α := e.appFn!.appArg!
  let xs := e.appArg!
  if isListApp xs "nil" 1 then
    .done (some (0, some (mkApp (kListU "length_nil" u) α)))
  else if isListApp xs "set" 4 then
    let l := argAt xs 1
    let hSet := mkApp4 (fcNatU "list_length_set" u) α l (argAt xs 2) (argAt xs 3)
    .unary (mkListLen u α l) hSet false
  else if isListApp xs "cons" 3 then
    let a := xs.appFn!.appArg!
    let as := xs.appArg!
    let hCons := mkApp3 (kListU "length_cons" u) α a as
    .unary (mkListLen u α as) hCons true
  else if isAppArity xs ``HAppend.hAppend 6 then
    let listTy := mkApp (mkConst ``List [u]) α
    let stdInst := mkApp2 (mkConst ``instHAppendOfAppend [u]) listTy
      (mkApp (kListU "instAppend" u) α)
    if argAt xs 0 == listTy && argAt xs 1 == listTy && argAt xs 2 == listTy &&
        argAt xs 3 == stdInst then
      let as := argAt xs 4
      let bs := argAt xs 5
      let hApp := mkApp3 (kListU "length_append" u) α as bs
      .binary (mkListLen u α as) (mkListLen u α bs) hApp mkNatAddFn 0
    else .done (evalFixedOrReflLenPure? env xs)
  else if isListApp xs "take" 3 then
    let i := xs.appFn!.appArg!
    let l := xs.appArg!
    let hTake := mkApp3 (kListU "length_take" u) α i l
    let minFn := mkApp2 (mkConst ``Min.min [Level.zero]) natTy (k0 ``instMinNat)
    .binary i (mkListLen u α l) hTake minFn 1
  else if isListApp xs "drop" 3 then
    let i := xs.appFn!.appArg!
    let l := xs.appArg!
    let hDrop := mkApp3 (kListU "length_drop" u) α i l
    let subFn := mkStdNatBinFn ``HSub.hSub ``instHSub ``instSubNat
    .binary i (mkListLen u α l) hDrop subFn 2
  else if isListApp xs "replicate" 3 then
    let n := argAt xs 1
    let hRep := mkApp3 (fcNatU "list_length_replicate" u) α n (argAt xs 2)
    .unary n hRep false
  else if isAppArity xs `Int.toBytes 2 || isAppArity xs `Nat.toBytes 2 then
    let thmNm := xs.getAppFn.constName!.appendAfter "_length"
    if env.contains thmNm then
      let k := xs.appFn!.appArg!
      let hLen := mkApp2 (k0 thmNm) k xs.appArg!
      .unary k hLen false
    else .done none
  else .done (evalFixedOrReflLenPure? env xs)

@[noinline] private def evalNatBinTag (op : UInt8) (a b : Nat) : Nat :=
  if op == 0 then a + b
  else if op == 1 then a - b
  else if op == 2 then a * b
  else if op == 3 then a / b
  else if op == 4 then a % b
  else if op == 5 then a ^ b
  else if op == 6 then min a b
  else max a b

private structure NatBinOp where
  op : UInt8
  a  : Expr
  b  : Expr

@[noinline] private def natBinOpPure? (e : Expr) : Option NatBinOp :=
  let n := e.getAppNumArgs
  match e.getAppFn with
  | .const (.str (.str .anonymous s1) s2) _ =>
    if n == 6 && isNatTy (argAt e 0) && isNatTy (argAt e 1) && isNatTy (argAt e 2) then
      let op? : Option UInt8 :=
        if s1 == "HAdd" && s2 == "hAdd" then some 0
        else if s1 == "HSub" && s2 == "hSub" then some 1
        else if s1 == "HMul" && s2 == "hMul" then some 2
        else if s1 == "HDiv" && s2 == "hDiv" then some 3
        else if s1 == "HMod" && s2 == "hMod" then some 4
        else if s1 == "HPow" && s2 == "hPow" then some 5
        else none
      op?.map fun op => { op, a := argAt e 4, b := argAt e 5 }
    else if n == 4 && isNatTy (argAt e 0) then
      let op? : Option UInt8 :=
        if s1 == "Min" && s2 == "min" then some 6
        else if s1 == "Max" && s2 == "max" then some 7
        else none
      op?.map fun op => { op, a := argAt e 2, b := argAt e 3 }
    else if n == 2 && s1 == "Nat" then
      let op? : Option UInt8 :=
        if s2 == "add" then some 0
        else if s2 == "sub" then some 1
        else if s2 == "mul" then some 2
        else if s2 == "div" then some 3
        else if s2 == "mod" then some 4
        else if s2 == "pow" then some 5
        else none
      op?.map fun op => { op, a := argAt e 0, b := argAt e 1 }
    else none
  | _ => none

/-- Read-only lookup of a `Nat` literal in an already-internalized `key`'s equivalence class. -/
@[noinline] private def egraphNatKeyGoal? (key : Expr) :
    FastM (Option (Nat × Expr)) := do
  let nodes ← gCollectEqc key 64
  let rec findLit (i : Nat) : Nat → Option (Nat × Expr)
    | 0 => none
    | rem + 1 =>
      let cand := nodes[i]!
      match natLitOf? cand with
      | some v => some (v, cand)
      | none => findLit (i + 1) rem
  let some (v, lit) := findLit 0 nodes.size | return none
  return some (v, ← gMkEqProof key lit)

/-- Evaluate a `Nat`-typed expression `e` inside `FastM` using literals, read-only E-graph
equivalence-class lookup, `Nat` arithmetic, and common `List.length` lemmas. -/
private partial def evalNatGoal? (e : Expr) : FastM (Option (Nat × Option Expr)) := do
  if let some n := natLitOf? e then return some (n, none)
  if let some key ← gFindKey? e then
    if let some (n, pf) ← egraphNatKeyGoal? key then return some (n, some pf)
  if isListLen e then
    match classifyListLenPure (← read).env e with
    | .done res => return res
    | .unary inner hLem addOne =>
      let some (n, h?) ← evalNatGoal? inner | return none
      return some (finishListLenUnary e inner hLem addOne n h?)
    | .binary a b hLem binFn op =>
      let some (na, ha?) ← evalNatGoal? a | return none
      let some (nb, hb?) ← evalNatGoal? b | return none
      return some (finishListLenBinary e a b hLem binFn op na nb ha? hb?)
  if isAppArity e ``Nat.succ 1 then
    let a := e.appArg!
    let some (na, ha?) ← evalNatGoal? a | return none
    let pf? := ha?.map fun ha =>
      mkCongrArg1 natTy natTy a (mkNatLit na) (kNat "succ") ha
    return some (na + 1, pf?)
  if isBvToNat e then
    let wE := argAt e 0
    if let some w := natLitOf? wE then
      if w ≤ 128 then
        if let some (rhs, hStep) := stepBVToNatPure? w wE (argAt e 1).consumeMData then
          let some (nr, hr?) ← evalNatGoal? rhs | return none
          return some (nr, chainNatEq e rhs (mkNatLit nr) (some hStep) hr?)
  let some bo := natBinOpPure? e | return none
  let some (na, ha?) ← evalNatGoal? bo.a | return none
  let some (nb, hb?) ← evalNatGoal? bo.b | return none
  if bo.op == 5 && nb > 128 then return none
  return some (evalNatBinTag bo.op na nb, combineBinNat e.appFn!.appFn! bo.a bo.b na nb ha? hb?)

/-! ### Symbolic `Nat` affine sums, E-graph `lctx` transport, mod-zero, & bounds -/

@[noinline] private def natBinSides? (hCls instCls instNat natFn : Name) (e : Expr) :
    Option (Expr × Expr) :=
  if isAppArity e hCls 6 && e.appFn!.appFn! == mkStdNatBinFn hCls instCls instNat then
    some (argAt e 4, argAt e 5)
  else if isAppArity e natFn 2 then some (argAt e 0, argAt e 1)
  else none

@[noinline] private def natAddSides? (e : Expr) : Option (Expr × Expr) :=
  natBinSides? ``HAdd.hAdd ``instHAdd ``instAddNat ``Nat.add e
@[noinline] private def natSubSides? (e : Expr) : Option (Expr × Expr) :=
  natBinSides? ``HSub.hSub ``instHSub ``instSubNat ``Nat.sub e
@[noinline] private def natMulSides? (e : Expr) : Option (Expr × Expr) :=
  natBinSides? ``HMul.hMul ``instHMul ``instMulNat ``Nat.mul e
@[noinline] private def natDivSides? (e : Expr) : Option (Expr × Expr) :=
  natBinSides? ``HDiv.hDiv ``instHDiv ``Nat.instDiv ``Nat.div e
@[noinline] private def natModSides? (e : Expr) : Option (Expr × Expr) :=
  natBinSides? ``HMod.hMod ``instHMod ``Nat.instMod ``Nat.mod e

@[noinline] private def natOrdSides? (cls revCls instNm natFn : Name) (e : Expr) :
    Option (Expr × Expr) :=
  if isAppArity e cls 4 && isNatTy (argAt e 0) && (argAt e 1).isConstOf instNm then
    some (argAt e 2, argAt e 3)
  else if isAppArity e revCls 4 && isNatTy (argAt e 0) && (argAt e 1).isConstOf instNm then
    some (argAt e 3, argAt e 2)
  else if isAppArity e natFn 2 then some (argAt e 0, argAt e 1)
  else none

@[noinline] private def natLeSides? (e : Expr) : Option (Expr × Expr) :=
  natOrdSides? ``LE.le ``GE.ge ``instLENat ``Nat.le e
@[noinline] private def natLtSides? (e : Expr) : Option (Expr × Expr) :=
  natOrdSides? ``LT.lt ``GT.gt ``instLTNat ``Nat.lt e

/-- Peel outer `List.set` wrappers from `List.length α xs`, returning `(List.length α xs₀, pf?)`. -/
@[noinline] private def peelListSetLength (u : Level) (α : Expr) : Expr → Expr × Option Expr
  | xs@(.app (.app (.app (.app f _) l) idx) val) =>
    if f.isConstOf ``List.set then
      let h1 := mkApp4 (fcNatU "list_length_set" u) α l idx val
      let (res, h2?) := peelListSetLength u α l
      (res, chainNatEq (mkListLen u α xs) (mkListLen u α l) res (some h1) h2?)
    else (mkListLen u α xs, none)
  | xs => (mkListLen u α xs, none)

/-- Pure recursive mod-zero prover (`a % n = 0`) using closed divisibility lemmas. -/
@[noinline] private def proveNatModZeroPure? (a n : Expr) (nn? : Option Nat)
    (fuel : Nat := 6) : Option Expr :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    let res0? : Option Expr :=
      match natLitOf? a with
      | some na =>
        if na == 0 then some (mkApp (k0 ``Nat.zero_mod) n)
        else match nn? with
          | some nn => if na % nn == 0 then some (mkNatRefl (mkNatLit 0)) else none
          | none => none
      | none => none
    if res0?.isSome then res0?
    else if nn? == some 1 then some (mkApp (k0 ``Nat.mod_one) a)
    else
      let bvPf? := match nn? with
        | some nn =>
          if natLitOf? n == some nn then bvMulPow2ModZeroPure? a nn else none
        | none => none
      if bvPf?.isSome then bvPf?
      else if let some (x, y) := natMulSides? a then
        if x == n then some (mkApp2 (k0 ``Nat.mul_mod_right) n y)
        else if y == n then some (mkApp2 (k0 ``Nat.mul_mod_left) x n)
        else match proveNatModZeroPure? x n nn? fuel' with
          | some hx => some (mkApp4 (fcNat "mul_mod_zero_left") x y n hx)
          | none => (proveNatModZeroPure? y n nn? fuel').map fun hy =>
              mkApp4 (fcNat "mul_mod_zero_right") x y n hy
      else if let some (x, y) := natAddSides? a then
        match proveNatModZeroPure? x n nn? fuel', proveNatModZeroPure? y n nn? fuel' with
        | some hx, some hy => some (mkApp5 (fcNat "add_mod_zero") x y n hx hy)
        | _, _ => none
      else if let some (x, y) := natSubSides? a then
        match proveNatModZeroPure? x n nn? fuel', proveNatModZeroPure? y n nn? fuel' with
        | some hx, some hy => some (mkApp5 (fcNat "sub_mod_zero") x y n hx hy)
        | _, _ => none
      else none

private structure NatAffine where
  base? : Option Expr
  off   : Nat
  pf?   : Option Expr

private instance : Inhabited NatAffine := ⟨{ base? := none, off := 0, pf? := none }⟩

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

@[noinline] private def containsExpr (xs : Array Expr) (k : Expr) : Bool :=
  let rec go : Nat → Bool
    | 0 => false
    | i + 1 => xs[i]! == k || go i
  go xs.size

@[noinline] private def containsNat (xs : Array Nat) (k : Nat) : Bool :=
  let rec go : Nat → Bool
    | 0 => false
    | i + 1 => xs[i]! == k || go i
  go xs.size

@[noinline] private def OffsetMap.find? (m : OffsetMap) (k : Expr) :
    Option (Nat × Nat × Expr) :=
  let rec go (i : Nat) : Nat → Option (Nat × Nat × Expr)
    | 0 => none
    | rem + 1 =>
      let (e, c1, c2, pf) := m[i]!
      if e == k then some (c1, c2, pf) else go (i + 1) rem
  go 0 m.size

@[noinline] private def OffsetMap.upsertIfTighter (m : OffsetMap) (k : Expr)
    (c1 c2 : Nat) (pf : Expr) : OffsetMap × Bool :=
  let rec go (i : Nat) : Nat → OffsetMap × Bool
    | 0 => (m.push (k, c1, c2, pf), true)
    | rem + 1 =>
      let (e, oc1, oc2, _) := m[i]!
      if e == k then
        if (c1 : Int) - c2 > (oc1 : Int) - oc2 then (m.set! i (k, c1, c2, pf), true)
        else (m, false)
      else go (i + 1) rem
  go 0 m.size

private structure OffsetEdge where
  src : Expr
  c1  : Nat
  dst : Expr
  c2  : Nat
  pf  : Expr

private instance : Inhabited OffsetEdge :=
  ⟨{ src := default, c1 := 0, dst := default, c2 := 0, pf := default }⟩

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

private def anyEdgeDst (es : Array OffsetEdge) (x : Expr) : Bool :=
  let rec go : Nat → Bool
    | 0 => false
    | i + 1 => es[i]!.dst == x || go i
  go es.size

private def seedExtraEdgesPure (sA sB : Expr) (baseEdges monoEdges : Array OffsetEdge) :
    Array OffsetEdge :=
  let z := mkNatLit 0
  let bt := mkBoolRefl ``Bool.true
  let rec seedZero (i : Nat) (seen : Array Expr) (out : Array OffsetEdge) :
      Nat → Array Expr × Array OffsetEdge
    | 0 => (seen, out)
    | rem + 1 =>
      let e := baseEdges[i]!
      if e.src != z && seen.size < 32 && !containsExpr seen e.src then
        let out' := out.push { src := z, c1 := 0, dst := e.src, c2 := 0,
                               pf := mkApp (fcNat "zero_offset_le") e.src }
        seedZero (i + 1) (seen.push e.src) out' rem
      else seedZero (i + 1) seen out rem
  let out0 : Array OffsetEdge :=
    if sA == z then
      let (seenZ, o1) := seedZero 0 #[] #[] baseEdges.size
      if sB != z && !containsExpr seenZ sB then
        o1.push { src := z, c1 := 0, dst := sB, c2 := 0, pf := mkApp (fcNat "zero_offset_le") sB }
      else o1
    else #[]
  let rec seedSums (i : Nat) (seen : Array Expr) (out : Array OffsetEdge) :
      Nat → Array OffsetEdge
    | 0 => out
    | rem + 1 =>
      let e := baseEdges[i]!
      match natAddSides? e.src with
      | some (u, v) =>
        if seen.size < 16 && !containsExpr seen e.src then
          let o1 := out.push { src := u, c1 := 0, dst := e.src, c2 := 0,
                               pf := mkApp2 (fcNat "add_right_le_offset") u v }
          let o2 := o1.push { src := v, c1 := 0, dst := e.src, c2 := 0,
                              pf := mkApp2 (fcNat "add_left_le_offset") u v }
          seedSums (i + 1) (seen.push e.src) o2 rem
        else seedSums (i + 1) seen out rem
      | none => seedSums (i + 1) seen out rem
  let out1 := seedSums 0 #[] out0 baseEdges.size
  let out2 := match natMulConstAtom? sB with
    | some (m, x) => out1.push { src := x, c1 := 0, dst := sB, c2 := 0,
                                 pf := mkApp3 (fcNat "le_mul_const_offset") (mkNatLit m) x bt }
    | none => out1
  let rec seedMuls (i : Nat) (out : Array OffsetEdge) : Nat → Array OffsetEdge
    | 0 => out
    | rem + 1 =>
      let e := baseEdges[i]!
      let out' := match natMulConstAtom? e.src with
        | some (m, x) =>
          if x == sA || anyEdgeDst monoEdges x then
            out.push { src := x, c1 := 0, dst := e.src, c2 := 0,
                       pf := mkApp3 (fcNat "le_mul_const_offset") (mkNatLit m) x bt }
          else out
        | none => out
      seedMuls (i + 1) out' rem
  let out3 := seedMuls 0 out2 baseEdges.size
  let pushPartners (t : Expr) (ps : Array Expr) : Array Expr :=
    match natAddSides? t with
    | some (u, v) =>
      let ps := if u != z && !containsExpr ps u && ps.size < 8 then ps.push u else ps
      if v != z && !containsExpr ps v && ps.size < 8 then ps.push v else ps
    | none => ps
  let rec collectMonoPartners (i : Nat) (ps : Array Expr) : Nat → Array Expr
    | 0 => ps
    | rem + 1 => collectMonoPartners (i + 1) (pushPartners monoEdges[i]!.dst ps) rem
  let partners0 := collectMonoPartners 0 (pushPartners sA (pushPartners sB #[])) monoEdges.size
  let rec hasBaseSumWithSA : Nat → Bool
    | 0 => false
    | i + 1 =>
      let ok := match natAddSides? baseEdges[i]!.src with
        | some (u, v) => u == sA || v == sA
        | none => false
      ok || hasBaseSumWithSA i
  let partners :=
    if sA != z && (natAddSides? sA).isNone && !containsExpr partners0 sA && partners0.size < 8 &&
        hasBaseSumWithSA baseEdges.size then
      partners0.push sA
    else partners0
  if partners.isEmpty then out3
  else
    let mkCanonSum (x y : Expr) : Expr × Bool :=
      if (natAddSides? x).isNone && (natAddSides? y).isNone && Expr.lt y x then
        (mkNatAdd y x, true)
      else (mkNatAdd x y, false)
    let rec liftForPartner (p : Expr) (j lifted : Nat) (out : Array OffsetEdge) :
        Nat → Nat × Array OffsetEdge
      | 0 => (lifted, out)
      | rem + 1 =>
        if lifted ≥ 96 then (lifted, out)
        else
          let e := baseEdges[j]!
          if e.dst != z && (natAddSides? e.dst).isNone then
            if e.src == z then
              if e.c1 > e.c2 && e.dst != p then
                let (dstS, dstSw) := mkCanonSum p e.dst
                let thm := if dstSw then "add_right_zero_offset_le" else "add_left_zero_offset_le"
                let pfL := mkApp5 (fcNat thm) p e.dst (mkNatLit e.c1) (mkNatLit e.c2) e.pf
                let out' := out.push { src := p, c1 := e.c1, dst := dstS, c2 := e.c2, pf := pfL }
                liftForPartner p (j + 1) (lifted + 1) out' rem
              else liftForPartner p (j + 1) lifted out rem
            else if (natAddSides? e.src).isNone && e.src != p && e.dst != p then
              let (srcS, srcSw) := mkCanonSum p e.src
              let (dstS, dstSw) := mkCanonSum p e.dst
              let thm := match srcSw, dstSw with
                | false, false => "add_left_offset_le"
                | true, true => "add_right_offset_le"
                | true, false => "add_left_comm_offset_le"
                | false, true => "add_right_comm_offset_le"
              let pfL := mkApp6 (fcNat thm) p e.src e.dst (mkNatLit e.c1) (mkNatLit e.c2) e.pf
              let out' := out.push { src := srcS, c1 := e.c1, dst := dstS, c2 := e.c2, pf := pfL }
              liftForPartner p (j + 1) (lifted + 1) out' rem
            else liftForPartner p (j + 1) lifted out rem
          else liftForPartner p (j + 1) lifted out rem
    let rec liftAll (pi lifted : Nat) (out : Array OffsetEdge) : Nat → Array OffsetEdge
      | 0 => out
      | rem + 1 =>
        let (lifted', out') := liftForPartner partners[pi]! 0 lifted out baseEdges.size
        liftAll (pi + 1) lifted' out' rem
    liftAll 0 0 out3 partners.size

/-- Unified pure offset-graph and ground-upper-bound (`sB = 0`) solver. -/
@[noinline] private def solveOffsetGraphPure (a b sA sB : Expr) (kA kB : Nat) (hA hB : Expr)
    (strict : Bool) (baseEdges monoEdges : Array OffsetEdge) : Option Expr :=
  let z := mkNatLit 0
  let need := if strict then kA + 1 else kA
  let extraEdges0 := seedExtraEdgesPure sA sB baseEdges monoEdges
  let baseAll := baseEdges ++ extraEdges0
  if baseAll.isEmpty && monoEdges.isEmpty then none else
  let sA0? := (natMulConstAtom? sA).map (·.2)
  let sB0? := (natMulConstAtom? sB).map (·.2)
  let monoDirect := anyEdgeDst monoEdges sB
  let rec anyLeave : Nat → Bool
    | 0 => false
    | i + 1 =>
      let e := baseAll[i]!
      e.src == sA || some e.src == sA0? || anyLeave i
  let rec anyReach : Nat → Bool
    | 0 => false
    | i + 1 =>
      let e := baseAll[i]!
      e.dst == sB || (e.dst != z && (some e.dst == sB0? ||
        (sB0?.isSome && (natMulConstAtom? e.dst).map (·.2) == sB0?))) || anyReach i
  let canLeaveStart := monoDirect || !monoEdges.isEmpty || anyLeave baseAll.size
  let canReachEnd := monoDirect || sB == z || anyReach baseAll.size
  if !canLeaveStart || !canReachEnd then none
  else
  let pushStride (t : Expr) (acc : Array Nat) : Array Nat :=
    match natMulConstAtom? t with
    | some (m, _) => if m ≤ 2 ^ 32 && !containsNat acc m && acc.size < 4 then acc.push m else acc
    | none => acc
  let rec collectStrides (i : Nat) (acc : Array Nat) : Nat → Array Nat
    | 0 => acc
    | rem + 1 =>
      let e : OffsetEdge := baseEdges[i]!
      collectStrides (i + 1) (pushStride e.src (pushStride e.dst acc)) rem
  let strides := collectStrides 0 (pushStride sA (pushStride sB #[])) baseEdges.size
  let isScalable (t : Expr) : Bool :=
    t != z && (natMulConstAtom? t).isNone && (natAddSides? t).isNone
  let rec addScaledFor (m : Nat) (mLit : Expr) (j : Nat) (acc : Array OffsetEdge) :
      Nat → Array OffsetEdge
    | 0 => acc
    | rem + 1 =>
      let e : OffsetEdge := baseEdges[j]!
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
      addScaledFor m mLit (j + 1) acc rem
  let rec addAllScaled (si : Nat) (acc : Array OffsetEdge) : Nat → Array OffsetEdge
    | 0 => acc
    | rem + 1 =>
      let m := strides[si]!
      addAllScaled (si + 1) (addScaledFor m (mkNatLit m) 0 acc baseEdges.size) rem
  let edges := addAllScaled 0 (monoEdges ++ baseAll) strides.size
  if edges.isEmpty then none
  else
    let runFrom (startE : Expr) (rounds0 : Nat) (checkGoal : Bool) :
        Option Expr ⊕ OffsetMap :=
      let rec relaxPass (i : Nat) (dist : OffsetMap) (changed : Bool) :
          Nat → Option Expr ⊕ (OffsetMap × Bool)
        | 0 => .inr (dist, changed)
        | rem + 1 =>
          let e : OffsetEdge := edges[i]!
          match dist.find? e.src with
          | none => relaxPass (i + 1) dist changed rem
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
                else relaxPass (i + 1) dist' true rem
              else relaxPass (i + 1) dist changed rem
            else relaxPass (i + 1) dist changed rem
      let rec runRelax (dist : OffsetMap) : Nat → Option Expr ⊕ OffsetMap
        | 0 => .inr dist
        | r + 1 =>
          match relaxPass 0 dist false edges.size with
          | .inl done => .inl done
          | .inr (dist', true) => runRelax dist' r
          | .inr (dist', false) => .inr dist'
      runRelax #[(startE, 0, 0, mkApp (k0 ``Nat.le_refl) (mkNatAdd startE z))] rounds0
    match runFrom sA 7 true with
    | .inl done => done
    | .inr dist =>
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
        let rec trySums (i : Nat) : Nat → Option Expr
          | 0 => none
          | rem + 1 =>
            let (node, uc1, uc2, upf) := dist[i]!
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
                  else trySums (i + 1) rem
                else trySums (i + 1) rem
              | _, _ => trySums (i + 1) rem
            | none => trySums (i + 1) rem
        trySums 0 dist.size

/-! ### Thin `MetaM` / `GoalM` E-graph adapter (minimal monadic footprint) -/

@[noinline] private def mayContainNatIneq (ty : Expr) : Bool :=
  match ty.getAppFn with
  | .const (.str .anonymous s) _ =>
    s == "And" || s == "Not" ||
    (s == "Eq" && ty.getAppNumArgs == 3 && isNatTy (argAt ty 0))
  | .const (.str (.str .anonymous s1) s2) _ =>
    (s1 == "Nat" && (s2 == "lt" || s2 == "le")) ||
    (s1 == "LT" && s2 == "lt") || (s1 == "LE" && s2 == "le") ||
    (s1 == "GT" && s2 == "gt") || (s1 == "GE" && s2 == "ge")
  | _ => false

@[noinline] private def collectCleanLCtxHyps (lctx : LocalContext) : Array (Expr × Expr) :=
  let decls := lctx.decls
  let rec go (i : Nat) (out : Array (Expr × Expr)) : Nat → Array (Expr × Expr)
    | 0 => out
    | rem + 1 =>
      let out' := match decls[i]! with
        | some decl =>
          if !decl.isImplementationDetail then
            let ty := decl.type.consumeMData
            if mayContainNatIneq ty && !ty.hasExprMVar then out.push (ty, decl.toExpr) else out
          else out
        | none => out
      go (i + 1) out' rem
  go 0 #[] decls.size

@[noinline] private def unfoldLetFVarPure? (lctx : LocalContext) (e : Expr) : Option Expr :=
  match e.consumeMData with
  | .fvar fid =>
    match lctx.find? fid with
    | some decl =>
      match decl.value? with
      | some valRaw =>
        let val := valRaw.consumeMData
        if val.isLambda then none
        else if val.approxDepth > 32 && !isAppArity val ``GetElem.getElem 8 &&
            !(isBvToNat val &&
              isAppArity (argAt val 1).consumeMData ``GetElem.getElem 8) then none
        else some val
      | none => none
    | none => none
  | _ => none

@[noinline] private def unfoldLetOrSelf (lctx : LocalContext) (e : Expr) : Expr :=
  (unfoldLetFVarPure? lctx e).getD e

private structure ElemEntry where
  prefix5 : Expr
  isList  : Bool
  xs      : Expr
  iOrig   : Expr
  iNorm   : NatAffine
  hBound  : Expr
  fullE   : Expr

private instance : Inhabited ElemEntry :=
  ⟨{ prefix5 := default, isList := false, xs := default, iOrig := default,
     iNorm := { base? := none, off := 0, pf? := none }, hBound := default, fullE := default }⟩

private def findElemExact? (tab : Array ElemEntry) (p5 xs idx : Expr) :
    Option ElemEntry :=
  let rec go (i : Nat) : Nat → Option ElemEntry
    | 0 => none
    | rem + 1 =>
      let d := tab[i]!
      if d.prefix5 == p5 && d.xs == xs && d.iOrig == idx then some d
      else go (i + 1) rem
  go 0 tab.size

private def findElemByNorm? (tab : Array ElemEntry) (p5 xs : Expr) (ni : NatAffine) :
    Option ElemEntry :=
  let rec go (i : Nat) : Nat → Option ElemEntry
    | 0 => none
    | rem + 1 =>
      let d := tab[i]!
      if d.isList && d.prefix5 == p5 && d.xs == xs &&
          d.iNorm.base? == ni.base? && d.iNorm.off == ni.off then some d
      else go (i + 1) rem
  go 0 tab.size

/-- Best word upper bound across `s` and its E-graph equivalence class. -/
@[noinline] private def bestEqcWordUpper? (s : Expr) :
    FastM (Option (Nat × Expr)) := do
  let best0? := directWordUpper? s
  let some ks ← gFindKey? s false | return best0?
  let nodes ← gCollectEqc ks 10
  let rec go (i : Nat) (cur? : Option (Nat × Expr)) : Nat → FastM (Option (Nat × Expr))
    | 0 => return cur?
    | rem + 1 => do
      let cand := nodes[i]!
      if cand != s then
        if let some (hiC, pfC) := directWordUpper? cand then
          let pfS := mkApp5 (fcNat "le_of_eq_le") cand s (mkNatLit hiC)
            (← gMkEqProof cand ks) pfC
          return ← go (i + 1) (pickTighterUpper cur? (some (hiC, pfS))) rem
      go (i + 1) cur? rem
  go 0 best0? nodes.size

@[noinline] private def stepUnaryEqcGoal? (orig curE : Expr) (hCur? : Option Expr)
    (uLvl : Level) (uTy f uRaw u : Expr) (isLen : Bool) (useCanon : Bool := true) :
    FastM (Option (Bool × Expr × Option Expr)) := do
  let some ku ← gFindKey? u useCanon | return none
  let nodes ← gCollectEqc ku 10
  if nodes.size ≤ 1 && u == uRaw && !(isLen && isListApp ku "set" 4) then return none
  let mkCongr (src dst hU : Expr) : Expr :=
    mkApp6 (mkConst ``congrArg [uLvl, Level.one]) uTy natTy src dst f hU
  let rec findApplied (i : Nat) :
      Nat → FastM (Option (Expr × Option (Expr × Option Expr)))
    | 0 => return none
    | rem + 1 => do
      let cand := nodes[i]!
      if cand != uRaw then
        if (← gFindKey? (mkApp f cand) false).isSome then return some (cand, none)
      if isLen && isListApp cand "set" 4 then
        let (peeled, hP?) := peelListSetLength (lvl0 curE) (argAt curE 0) cand
        if (← gFindKey? peeled false).isSome then return some (cand, some (peeled, hP?))
      findApplied (i + 1) rem
  if let some (cand, peel?) := ← findApplied 0 nodes.size then
    let fCand := mkApp f cand
    let hStep? ← if cand == ku then pure none
      else pure (some (mkCongr u cand (← gMkEqProof ku cand)))
    let h1? := chainNatEq orig curE fCand hCur? hStep?
    return some <| match peel? with
      | none => (false, fCand, h1?)
      | some (peeled, hP?) => (false, peeled, chainNatEq orig fCand peeled h1? hP?)
  let ru ← gGetRoot ku
  if ru != ku && (← gInferType ru) == uTy then
    let fRu := mkApp f ru
    return some (true, fRu,
      chainNatEq orig curE fRu hCur? (some (mkCongr u ru (← gMkEqProof ku ru))))
  return none

@[noinline] private def isOtherGroundNatBinHead (e : Expr) : Bool :=
  match e.getAppFn with
  | .const (.str (.str .anonymous s1) s2) _ =>
    (s1 == "HDiv" && s2 == "hDiv") || (s1 == "HMod" && s2 == "hMod") ||
    (s1 == "HPow" && s2 == "hPow") || (s1 == "Min" && s2 == "min") ||
    (s1 == "Max" && s2 == "max") ||
    (s1 == "Nat" && (s2 == "div" || s2 == "mod" || s2 == "pow"))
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
  let n := xs.getAppNumArgs
  match xs.getAppFn with
  | .const (.str (.str .anonymous s1) s2) _ =>
    (s1 == "List" &&
      ((n == 1 && s2 == "nil") ||
       (n == 3 && (s2 == "cons" || s2 == "take" || s2 == "drop" || s2 == "replicate")))) ||
    (n == 6 && s1 == "HAppend" && s2 == "hAppend") ||
    (n == 2 && s2 == "toBytes" && (s1 == "Int" || s1 == "Nat"))
  | _ => false

private inductive NatAffPlan where
  | succ (rhs : Expr)
  | bvToNat (w : Nat) (wE arg : Expr)
  | add (a b : Expr)
  | listSet (rhs : Expr) (hStep? : Option Expr)
  | listFast
  | listFixed (xs : Expr)
  | binOp (op : UInt8) (a b : Expr)
  | ground

@[noinline] private def classifyNatAffPure? (e : Expr) (fuel : Nat) : Option NatAffPlan :=
  if fuel > 0 && isAppArity e ``Nat.succ 1 then
    some (.succ (mkNatAdd e.appArg! (mkNatLit 1)))
  else if fuel > 0 && isBvToNat e then
    let wE := argAt e 0
    match natLitOf? wE with
    | some w => if w ≤ 128 then some (.bvToNat w wE (argAt e 1).consumeMData) else none
    | none => none
  else if let some (a, b) := natAddSides? e then
    some (.add a b)
  else if isListLen e then
    let xs := argAt e 1
    if fuel > 0 && isListApp xs "set" 4 then
      let (rhs, hStep?) := peelListSetLength (lvl0 e) (argAt e 0) xs
      some (.listSet rhs hStep?)
    else if isFastListLenInner xs then some .listFast
    else some (.listFixed xs)
  else if fuel > 0 then
    if let some (a, b) := natMulSides? e then some (.binOp 0 a b)
    else if let some (a, b) := natSubSides? e then some (.binOp 1 a b)
    else if let some (a, b) := natDivSides? e then some (.binOp 2 a b)
    else if let some (a, b) := natModSides? e then some (.binOp 3 a b)
    else if isOtherGroundNatBinHead e then some .ground
    else none
  else if isOtherGroundNatBinHead e then some .ground
  else none

private abbrev ProveIneqFn := Expr → Expr → Bool → FastM (Option Expr)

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

private abbrev NormAffRec := Expr → Nat → Option ProveIneqFn → FastM NatAffine

@[noinline] private def normChainGoal (normRec : NormAffRec) (orig rhs : Expr)
    (hStep? : Option Expr) (remFuel : Nat) (proveIneq? : Option ProveIneqFn) :
    FastM NatAffine := do
  let nr ← normRec rhs remFuel proveIneq?
  return { nr with pf? := chainNatEq orig rhs nr.normExpr hStep? nr.pf? }

private structure BvGuard where
  tag : UInt8
  rhs : Expr
  a1  : Expr
  a2  : Expr
  s   : Nat := 0

@[noinline] private def classifyBvGuardedPure? (w : Nat) (wE arg : Expr) : Option BvGuard :=
  if let some k := bvOfNatArg? w arg then
    some { tag := 0, rhs := k, a1 := k, a2 := wE }
  else if let some (x, y) := bvAddSides? w arg then
    some { tag := 1, rhs := mkNatAdd (mkBvToNat wE x) (mkBvToNat wE y), a1 := x, a2 := y }
  else if let some (isRight, m, x) := bvMulLitSides? w arg then
    let mLit := mkNatLit m
    some { tag := if isRight then 2 else 3, rhs := mkNatMul mLit (mkBvToNat wE x),
           a1 := x, a2 := mLit }
  else if let some (x, s) := bvShlNatSides? w arg then
    let pLit := mkNatLit (2 ^ s)
    some { tag := 4, rhs := mkNatMul pLit (mkBvToNat wE x), a1 := x, a2 := pLit, s }
  else none

@[noinline] private def mkBvGuardStepPure (g : BvGuard) (wE hlt : Expr) : Expr :=
  if g.tag == 0 then mkApp3 (fcNat "bv_ofNat_toNat_of_lt") wE g.a1 hlt
  else if g.tag == 1 then mkApp4 (fcNat "bv_add_toNat_of_lt") wE g.a1 g.a2 hlt
  else if g.tag ≤ 3 then
    let thm := if g.tag == 2 then "bv_mul_const_toNat_of_lt" else "bv_const_mul_toNat_of_lt"
    mkApp5 (fcNat thm) wE g.a2 g.a1 bTrue hlt
  else
    mkApp6 (fcNat "bv_shl_nat_toNat_of_lt") wE (mkNatLit g.s) g.a2 g.a1 (mkNatRefl g.a2) hlt

@[noinline] private def dedupGetElemGoal (normRec : NormAffRec)
    (elemRef : IO.Ref (Array ElemEntry)) (orig cur0 : Expr) (hToCur? : Option Expr)
    (uLvl : Level) (uTy f u0 : Expr) (subFuel : Nat) :
    FastM (Expr × Expr × Option Expr) := do
  let p5 := u0.appFn!.appFn!.appFn!
  let xs := unfoldLetOrSelf (← read).lctx (argAt u0 5).consumeMData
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
    let ni ← normRec idx subFuel none
    if let some ent := findElemByNorm? (← elemRef.get) p5 xs ni then
      let midI := ni.normExpr
      let hIdx := (chainNatEq idx midI ent.iOrig ni.pf?
        (ent.iNorm.pf?.map (mkNatSymm ent.iOrig midI ·))).getD (mkNatRefl idx)
      let hEl := mkApp7 (fcNatU "list_getElem_idx_eq" lLvl)
        elemTy xs idx ent.iOrig hb ent.hBound hIdx
      let nextE := mkApp f ent.fullE
      let hCongr := mkApp6 (mkConst ``congrArg [uLvl, Level.one])
        uTy natTy u0 ent.fullE f hEl
      return (ent.fullE, nextE, chainNatEq orig cur0 nextE hToCur? (some hCongr))
    elemRef.modify (·.push {
      prefix5 := p5, isList := true, xs, iOrig := idx, iNorm := ni, hBound := hb, fullE := u0 })
    return (u0, cur0, hToCur?)
  elemRef.modify (·.push {
    prefix5 := p5, isList := false,
    xs, iOrig := idx, iNorm := { base? := none, off := 0, pf? := none },
    hBound := hb, fullE := u0 })
  return (u0, cur0, hToCur?)

@[noinline] private def canonEGraphKeyGoal? (normRec : NormAffRec) (orig keyE : Expr)
    (hToCur? : Option Expr) (remFuel : Nat) (useCanon : Bool)
    (proveIneq? : Option ProveIneqFn) : FastM (Option NatAffine) := do
  let some k ← gFindKey? keyE useCanon | return none
  if let some (n, hLit) ← egraphNatKeyGoal? k then
    return some { base? := none, off := n,
                  pf? := chainNatEq orig keyE (mkNatLit n) hToCur? (some hLit) }
  let root ← gGetRoot k
  if root == k then return some { base? := some (canonBvLits k), off := 0, pf? := hToCur? }
  if isNatTy (← gInferType root) then
    let hTot? := chainNatEq orig keyE root hToCur? (some (← gMkEqProof k root))
    if remFuel > 0 && root != keyE && root != orig then
      return some (← normChainGoal normRec orig root hTot? (remFuel - 1) proveIneq?)
    return some { base? := some (canonBvLits root), off := 0, pf? := hTot? }
  return some { base? := some (canonBvLits k), off := 0, pf? := hToCur? }

@[noinline] private def canonLeafGoal (normRec : NormAffRec)
    (elemRef : IO.Ref (Array ElemEntry)) (orig cur : Expr) (hToCur? : Option Expr)
    (remFuel : Nat) (useCanon : Bool) (proveIneq? : Option ProveIneqFn) :
    FastM NatAffine := do
  let curC := canonBvLits cur
  if let some r ← canonEGraphKeyGoal? normRec orig cur hToCur? remFuel useCanon proveIneq? then
    return r
  if curC != cur then
    if let some r ← canonEGraphKeyGoal? normRec orig curC hToCur? remFuel useCanon proveIneq? then
      return r
  if let some (uLvl, uTy, f, uRaw0, isLen) := unaryToNatInfo? cur then
    let uRaw := uRaw0.consumeMData
    let u0 := unfoldLetOrSelf (← read).lctx uRaw
    let cur0 := if u0 == uRaw then cur else mkApp f u0
    let (u, curE, hCur?) ←
      if remFuel > 0 && isAppArity u0 ``GetElem.getElem 8 then
        dedupGetElemGoal normRec elemRef orig cur0 hToCur? uLvl uTy f u0 (remFuel - 1)
      else pure (u0, cur0, hToCur?)
    if let some (done, outE, hOut?) ←
        stepUnaryEqcGoal? orig curE hCur? uLvl uTy f uRaw u isLen useCanon then
      if !done && remFuel > 0 && outE != orig then
        return ← normChainGoal normRec orig outE hOut? (remFuel - 1) proveIneq?
      return { base? := some (canonBvLits outE), off := 0, pf? := hOut? }
    return { base? := some (canonBvLits curE), off := 0, pf? := hCur? }
  return { base? := some curC, off := 0, pf? := hToCur? }

@[noinline] private def proveLeLenGoal? (normRec : NormAffRec) (pIneq : ProveIneqFn)
    (u : Level) (α lhsE l : Expr) (remFuel : Nat) (proveIneq? : Option ProveIneqFn) :
    FastM (Option Expr) := do
  let lLen := mkListLen u α l
  if let some h ← pIneq lhsE lLen false then return some h
  let nl ← normRec lLen remFuel proveIneq?
  if let some hEq := nl.pf? then
    let lNorm := nl.normExpr
    if let some h ← pIneq lhsE lNorm false then
      return some (mkApp5 (fcNat "le_of_le_eq") lhsE lNorm lLen h hEq)
  return none

@[noinline] private def normSymListLenGuardedGoal (normRec : NormAffRec) (pIneq : ProveIneqFn)
    (e : Expr) (u : Level) (α xs : Expr) (remFuel : Nat) (proveIneq? : Option ProveIneqFn) :
    FastM (Option NatAffine) := do
  let lctx := (← read).lctx
  if let some (as0, bs0) := isStdListAppend u α xs then
    let as := unfoldLetOrSelf lctx as0.consumeMData
    let bs := unfoldLetOrSelf lctx bs0.consumeMData
    if isListApp as "take" 3 && isListApp bs "drop" 3 then
      let k1 := (argAt as 1).consumeMData
      if k1 == (argAt bs 1).consumeMData then
        let xs1 := (argAt as 2).consumeMData
        let ys1 := (argAt bs 2).consumeMData
        if let some hx ← proveLeLenGoal? normRec pIneq u α k1 xs1 remFuel proveIneq? then
          if let some hy ← proveLeLenGoal? normRec pIneq u α k1 ys1 remFuel proveIneq? then
            let hApp := mkApp6 (fcNatU "list_length_take_append_drop" u) α k1 xs1 ys1 hx hy
            return some (← normChainGoal normRec e (mkListLen u α ys1) (some hApp) remFuel
              proveIneq?)
    return none
  if isListApp xs "take" 3 then
    let lenE := (argAt xs 1).consumeMData
    let inner := unfoldLetOrSelf lctx (argAt xs 2).consumeMData
    if isListApp inner "drop" 3 then
      let offE := (argAt inner 1).consumeMData
      let baseL := (argAt inner 2).consumeMData
      if let some h ← proveLeLenGoal? normRec pIneq u α (mkNatAdd offE lenE) baseL remFuel
          proveIneq? then
        let hTD := mkApp5 (fcNatU "list_length_take_drop_of_le" u) α offE lenE baseL h
        return some (← normChainGoal normRec e lenE (some hTD) remFuel proveIneq?)
    if let some h ← proveLeLenGoal? normRec pIneq u α lenE inner remFuel proveIneq? then
      let hT := mkApp4 (fcNatU "list_length_take_of_le" u) α lenE inner h
      return some (← normChainGoal normRec e lenE (some hT) remFuel proveIneq?)
    return none
  if isListApp xs "drop" 3 then
    let nE := (argAt xs 1).consumeMData
    let inner := unfoldLetOrSelf lctx (argAt xs 2).consumeMData
    let nIn ← normRec (mkListLen u α inner) remFuel proveIneq?
    let inNorm := nIn.normExpr
    if let some (m, x) := natMulConstAtom? inNorm then
      if m == 2 && x == nE then
        let hD := mkApp4 (fcNatU "list_length_drop_two_mul" u)
          α nE inner (nIn.pf?.getD (mkNatRefl inNorm))
        return some (← normChainGoal normRec e nE (some hD) remFuel proveIneq?)
    if let some (lhs, rhs) := natAddSides? inNorm then
      if lhs == nE then
        let hD := mkApp5 (fcNatU "list_length_drop_add_cancel" u)
          α nE rhs inner (nIn.pf?.getD (mkNatRefl inNorm))
        return some (← normChainGoal normRec e rhs (some hD) remFuel proveIneq?)
  return none

@[noinline] private def normSymListLenGoal (normRec : NormAffRec) (e : Expr) (remFuel : Nat)
    (proveIneq? : Option ProveIneqFn) : FastM (Option NatAffine) := do
  let u := lvl0 e
  let α := argAt e 0
  let xs := unfoldLetOrSelf (← read).lctx (argAt e 1).consumeMData
  if isListApp xs "replicate" 3 then
    let n := argAt xs 1
    let hRep := mkApp3 (fcNatU "list_length_replicate" u) α n (argAt xs 2)
    return some (← normChainGoal normRec e n (some hRep) remFuel proveIneq?)
  if isAppArity xs ``ite 5 then
    let l1 := argAt xs 3
    let l2 := argAt xs 4
    let n1 ← normRec (mkListLen u α l1) remFuel proveIneq?
    let n2 ← normRec (mkListLen u α l2) remFuel proveIneq?
    if n1.base? == n2.base? && n1.off == n2.off then
      let mid := n1.normExpr
      let hIte := mkApp8 (fcNatU "list_length_ite_same" u)
        α (argAt xs 1) (argAt xs 2) l1 l2 mid
        (n1.pf?.getD (mkNatRefl mid)) (n2.pf?.getD (mkNatRefl mid))
      return some { n1 with pf? := some hIte }
    return none
  if isListApp xs "cons" 3 then
    let as := argAt xs 2
    let hCons := mkApp3 (kListU "length_cons" u) α (argAt xs 1) as
    return some (← normChainGoal normRec e (mkNatAdd (mkListLen u α as) (mkNatLit 1))
      (some hCons) remFuel proveIneq?)
  match proveIneq? with
  | some pIneq => normSymListLenGuardedGoal normRec pIneq e u α xs remFuel proveIneq?
  | none => return none

/-- Normalize a `Nat` expression into `NatAffine` using read-only E-graph roots, local `let`
unfolding, symbolic `List.length` & `BitVec.toNat` rules, and `GetElem` canonicalization. -/
private partial def normNatAffGoal (elemRef : IO.Ref (Array ElemEntry)) (e0 : Expr)
    (fuel : Nat := 5) (useCanon : Bool := true)
    (proveIneq? : Option ProveIneqFn := none) : FastM NatAffine := do
  let e := e0.consumeMData
  if let some n := natLitOf? e then return { base? := none, off := n, pf? := none }
  let g ← read
  let normRec : NormAffRec := fun e' f' pI? => normNatAffGoal elemRef e' f' useCanon pI?
  if fuel > 0 then
    if let some val := unfoldLetFVarPure? g.lctx e then
      return ← normNatAffGoal elemRef val (fuel - 1) useCanon proveIneq?
  match classifyNatAffPure? e fuel with
  | some (.succ rhs) => return ← normNatAffGoal elemRef rhs (fuel - 1) useCanon proveIneq?
  | some (.bvToNat w wE b) =>
    let arg := unfoldLetOrSelf g.lctx b
    if let some (rhs, hStep) := stepBVToNatPure? w wE arg then
      return ← normChainGoal normRec e rhs (some hStep) (fuel - 1) proveIneq?
    if let some pIneq := proveIneq? then
      if let some gBv := classifyBvGuardedPure? w wE arg then
        if let some hlt ← pIneq gBv.rhs (mkNatLit (2 ^ w)) true then
          return ← normChainGoal normRec e gBv.rhs (some (mkBvGuardStepPure gBv wE hlt))
            (fuel - 1) proveIneq?
  | some (.add a b) =>
    let na ← normNatAffGoal elemRef a fuel useCanon proveIneq?
    let nb ← normNatAffGoal elemRef b fuel useCanon proveIneq?
    let res := foldNatAdd e e.appFn!.appFn! a b na nb
    if let some s := res.base? then
      if !g.emptyGoal then
        if res.off == 0 && fuel > 0 then
          if s != e then
            if let some k ← gFindKey? e useCanon then
              if (← gGetRoot k) != k then
                return ← canonLeafGoal normRec elemRef e e none (fuel - 1) useCanon proveIneq?
          return ← canonLeafGoal normRec elemRef e s res.pf? (fuel - 1) useCanon proveIneq?
        if let some k ← gFindKey? e useCanon then
          if let some (n, pf) ← egraphNatKeyGoal? k then
            return { base? := none, off := n, pf? := some pf }
    return res
  | some (.listSet rhs hStep?) =>
    return ← normChainGoal normRec e rhs hStep? (fuel - 1) proveIneq?
  | some .listFast =>
    if let some (n, hn?) ← evalNatGoal? e then return { base? := none, off := n, pf? := hn? }
    if fuel > 0 then
      if let some res ← normSymListLenGoal normRec e (fuel - 1) proveIneq? then return res
  | some .ground =>
    if let some (n, hn?) ← evalNatGoal? e then return { base? := none, off := n, pf? := hn? }
  | some (.listFixed xs) =>
    if let some (n, hn?) := evalFixedOrReflLenPure? g.env xs then
      return { base? := none, off := n, pf? := hn? }
    if fuel > 0 then
      if let some res ← normSymListLenGoal normRec e (fuel - 1) proveIneq? then return res
  | some (.binOp op a b) =>
    let na ← normNatAffGoal elemRef a (fuel - 1) useCanon proveIneq?
    let nb ← normNatAffGoal elemRef b (fuel - 1) useCanon proveIneq?
    if op == 3 then
      if let some pIneq := proveIneq? then
        let a' := na.normExpr
        let b' := nb.normExpr
        let hCongr? := combineBinNatEq e.appFn!.appFn! a a' b b' na.pf? nb.pf?
        if let some hlt ← pIneq a' b' true then
          let hMod := mkApp3 (fcNat "nat_mod_eq_of_lt") a' b' hlt
          let pf' := chainNatEq e (mkApp2 e.appFn!.appFn! a' b') a' hCongr? (some hMod)
          return { na with pf? := pf' }
    match finishNatBinStepPure? op e a b na nb with
    | some (.inl done) => return done
    | some (.inr (out, hOut?)) =>
      if op == 2 && out != e && (natDivSides? out).isNone then
        return ← normChainGoal normRec e out hOut? (fuel - 1) proveIneq?
      return ← canonLeafGoal normRec elemRef e out hOut? (fuel - 1) useCanon proveIneq?
    | none => pure ()
  | none => pure ()
  canonLeafGoal normRec elemRef e e none fuel useCanon proveIneq?

@[noinline] private def proveNatModZeroGoal? (a n : Expr) :
    FastM (Option Expr) := do
  let nn? := (← evalNatGoal? n).map (·.1) <|> natLitOf? n
  if let some pf := proveNatModZeroPure? a n nn? then return some pf
  if let some (na, ha?) ← evalNatGoal? a then
    if na == 0 then
      let h0 := mkApp (kNat "zero_mod") n
      return some <| match ha? with
        | none => h0
        | some ha =>
          mkApp7 (fcNat "mod_zero_of_eq") zeroE a n n (mkNatSymm a zeroE ha) (mkNatRefl n) h0
  let some ka ← gFindKey? a | return none
  let nodes ← gCollectEqc ka 8
  let rec tryEqc (i : Nat) : Nat → FastM (Option Expr)
    | 0 => return none
    | rem + 1 => do
      let cand := nodes[i]!
      if cand != a then
        if let some hC := proveNatModZeroPure? cand n nn? 4 then
          return some <| mkApp7 (fcNat "mod_zero_of_eq") cand a n n
            (← gMkEqProof cand ka) (mkNatRefl n) hC
      tryEqc (i + 1) rem
  tryEqc 0 nodes.size

/-- Tag: `0 = LE`, `1 = LT`, `2 = Eq`. -/
private abbrev LCtxIneq := Expr × Expr × Expr × UInt8

@[noinline] private def collectLCtxIneqs (lctx : LocalContext) : Array LCtxIneq :=
  let rec visit (ty pf : Expr) (acc : Array LCtxIneq) : Nat → Array LCtxIneq
    | 0 => acc
    | fuel + 1 =>
      let ty := ty.consumeMData
      if isAppArity ty ``And 2 then
        let p1 := argAt ty 0
        let p2 := argAt ty 1
        visit p2 (mkApp3 (k0 ``And.right) p1 p2 pf)
          (visit p1 (mkApp3 (k0 ``And.left) p1 p2 pf) acc fuel) fuel
      else if let some (a, b) := natLtSides? ty then acc.push (a, b, pf, 1)
      else if let some (a, b) := natLeSides? ty then acc.push (a, b, pf, 0)
      else if isAppArity ty ``Eq 3 && isNatTy (argAt ty 0) then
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
  let hyps := collectCleanLCtxHyps lctx
  let rec go (i : Nat) (acc : Array LCtxIneq) : Nat → Array LCtxIneq
    | 0 => acc
    | rem + 1 =>
      let (ty, pf) := hyps[i]!
      go (i + 1) (visit ty pf acc 8) rem
  go 0 #[] hyps.size

@[noinline] private def sameNatFast? (x y : Expr) : FastM Bool := do
  if x == y then return true
  if isListLen x && isListLen y && x.appArg! == y.appArg! then return true
  if x.isFVar || y.isFVar ||
      (isBvToNat x && (natLitOf? y).isSome) ||
      (isBvToNat y && (natLitOf? x).isSome) ||
      (x.getAppFn == y.getAppFn && (x.hasFVar || y.hasFVar)) then
    return ← gIsDefEqRed x y
  return false

@[noinline] private def mkTransportedIneqPure (rel a b a' b' : Expr) (ha? hb? : Option Expr)
    (liftedPf : Expr) : Expr :=
  match mkBinCongr1? natTy (mkSort Level.zero) rel a' a b' b ha? hb? with
  | none => liftedPf
  | some hEq =>
    mkApp4 (mkConst ``Eq.mp [Level.zero]) (mkApp2 rel a' b') (mkApp2 rel a b) hEq liftedPf

@[noinline] private def tryEqcSideGoal? (sameA sameB eqvFrom : Expr) (key? : Option Expr) :
    FastM (Option Expr) := do
  let some k := key? | return none
  unless ← sameNatFast? sameA sameB do return none
  let some k' ← gFindKey? eqvFrom false | return none
  unless ← gIsEqv k' k do return none
  return some (← gMkEqProof k' k)

@[noinline] private def tryDirectLCtxIneq? (ineqs : Array LCtxIneq) (a b : Expr)
    (strict : Bool) : FastM (Option Expr) := do
  let liftPf (a' b' pf : Expr) (tag : UInt8) : Expr :=
    if tag == 1 && !strict then mkApp3 (kNat "le_of_lt") a' b' pf
    else if tag == 2 then mkApp3 (kNat "le_of_eq") a' b' pf
    else pf
  let rec findExact (i : Nat) : Nat → FastM (Option Expr)
    | 0 => return none
    | rem + 1 => do
      let (a', b', pf, tag) := ineqs[i]!
      if tag == 1 || !strict then
        if (← sameNatFast? b' b) && (← sameNatFast? a' a) then
          return some (liftPf a' b' pf tag)
        if tag == 2 && !strict then
          if (← sameNatFast? a' b) && (← sameNatFast? b' a) then
            return some (mkApp3 (kNat "le_of_eq") b' a' (mkNatSymm a' b' pf))
      findExact (i + 1) rem
  if let some pf ← findExact 0 ineqs.size then return some pf
  if (← read).emptyGoal then return none
  let rel := if strict then mkApp2 (mkConst ``LT.lt [Level.zero]) natTy (k0 ``instLTNat)
             else mkApp2 (mkConst ``LE.le [Level.zero]) natTy (k0 ``instLENat)
  let ka? ← gFindKey? a
  let kb? ← gFindKey? b
  let rec findSingleEqc (i : Nat) : Nat → FastM (Option Expr)
    | 0 => return none
    | rem + 1 => do
      let (a', b', pf, tag) := ineqs[i]!
      if tag == 1 || !strict then
        if let some hA ← tryEqcSideGoal? b' b a' ka? then
          return some (mkTransportedIneqPure rel a b a' b (some hA) none (liftPf a' b' pf tag))
        if let some hB ← tryEqcSideGoal? a' a b' kb? then
          return some (mkTransportedIneqPure rel a b a b' none (some hB) (liftPf a' b' pf tag))
      findSingleEqc (i + 1) rem
  findSingleEqc 0 ineqs.size

@[noinline] private def mkHarvestEdgesPure (a b s1 s2 : Expr) (c1 c2 : Nat) (h1 h2 h : Expr)
    (tag : UInt8) (acc : Array OffsetEdge) : Option (Array OffsetEdge) :=
  if tag == 2 then
    if s1 == s2 && c1 == c2 then none
    else
      let e1 : OffsetEdge := {
        src := s1, c1, dst := s2, c2,
        pf := mkApp (mkApp8 (fcNat "offset_le_of_eq")
          a b s1 s2 (mkNatLit c1) (mkNatLit c2) h1 h2) h }
      let e2 : OffsetEdge := {
        src := s2, c1 := c2, dst := s1, c2 := c1,
        pf := mkApp (mkApp8 (fcNat "offset_le_of_eq_symm")
          b a s2 s1 (mkNatLit c2) (mkNatLit c1) h2 h1) h }
      some ((acc.push e1).push e2)
  else
    let strict := tag == 1
    if s1 == s2 && (!strict && c1 ≤ c2) then none
    else
      let edge : OffsetEdge :=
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
      some (acc.push edge)

@[noinline] private def harvestOffsetEdges (elemRef : IO.Ref (Array ElemEntry))
    (ineqs : Array LCtxIneq) : FastM (Array OffsetEdge) := do
  let seedWord (s : Expr) (acc : Array OffsetEdge) (seen : Array Expr) :
      FastM (Array OffsetEdge × Array Expr) := do
    if s == zeroE || containsExpr seen s then return (acc, seen)
    let seen := seen.push s
    let some (hi, pfHi) ← bestEqcWordUpper? s | return (acc, seen)
    return (acc.push (mkWordOffEdge s hi pfHi), seen)
  let rec go (i : Nat) (acc : Array OffsetEdge) (seen : Array Expr) :
      Nat → FastM (Array OffsetEdge)
    | 0 => return acc
    | rem + 1 => do
      let (a, b, h, tag) := ineqs[i]!
      let na ← normNatAffGoal elemRef a 5 false
      let nb ← normNatAffGoal elemRef b 5 false
      let (s1, c1, h1) := na.toBasePlusOff a
      let (s2, c2, h2) := nb.toBasePlusOff b
      match mkHarvestEdgesPure a b s1 s2 c1 c2 h1 h2 h tag acc with
      | none => go (i + 1) acc seen rem
      | some acc1 =>
        let (acc2, seen1) ← seedWord s1 acc1 seen
        let (acc3, seen2) ← seedWord s2 acc2 seen1
        go (i + 1) acc3 seen2 rem
  go 0 #[] #[] ineqs.size

@[noinline] private def directBaseUpper? (s : Expr) : FastM (Option (Nat × Expr)) := do
  if let some r ← bestEqcWordUpper? s then return some r
  if let some (u, v) := natAddSides? s then
    if let some (hu, pfu) ← bestEqcWordUpper? u then
      if let some (hv, pfv) ← bestEqcWordUpper? v then
        if hu + hv ≤ 2 ^ 128 then
          return some (hu + hv, mkApp8 (fcNat "add_le_const") u v (mkNatLit hu) (mkNatLit hv)
            (mkNatLit (hu + hv)) pfu pfv bTrue)
  return none

private abbrev SymEdges := Array OffsetEdge × Array ElemEntry

private structure SymGoalKey where
  mvarId         : MVarId
  nextIdx        : Nat
  numFacts       : Nat
  lctxNumIndices : Nat
  lastFVarId     : Option FVarId

private instance : BEq SymGoalKey where
  beq a b :=
    a.mvarId == b.mvarId && a.nextIdx == b.nextIdx && a.numFacts == b.numFacts &&
      a.lctxNumIndices == b.lctxNumIndices && a.lastFVarId == b.lastFVarId

private structure SymGoalCache where
  key     : SymGoalKey
  edges?  : Option SymEdges
  queries : Array (Expr × Option (Bool × Expr))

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

@[noinline] private def findSymQuery? (qs : Array (Expr × Option (Bool × Expr)))
    (prop : Expr) : Option (Option (Bool × Expr)) :=
  let rec go (i : Nat) : Nat → Option (Option (Bool × Expr))
    | 0 => none
    | rem + 1 =>
      let (p, r) := qs[i]!
      if p == prop then some r else go (i + 1) rem
  go 0 qs.size

@[noinline] private def syncSymGoalCache : FastM SymGoalCache := do
  let ge ← read
  let g := ge.egoal
  let lctx := ge.lctx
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
    (newQuery? : Option (Expr × Option (Bool × Expr))) : BaseIO Unit :=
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

/-- Pure data descriptor for monotonic upper-bound targets (zero higher-order closures). -/
private structure MonoTarget where
  target : Expr
  tag    : UInt8
  u      : Level := Level.zero
  a1     : Expr
  a2     : Expr
  a3     : Expr := mkConst ``Nat
  n1     : Nat := 0

@[noinline] private def MonoTarget.mkPf (t : MonoTarget) (sU : Expr) (offU : Nat) (hU : Expr) :
    Expr :=
  let offLit := mkNatLit offU
  if t.tag == 0 then mkApp5 (fcNat "sub_offset_le") t.a1 t.a2 sU offLit hU
  else if t.tag == 1 then mkApp5 (fcNat "mod_offset_le") t.a1 t.a2 sU offLit hU
  else if t.tag == 2 then mkApp5 (fcNat "mul_div_offset_le") t.a1 t.a2 sU offLit hU
  else if t.tag == 3 then mkApp5 (fcNat "bv_ofNat_toNat_offset_le") t.a1 t.a2 sU offLit hU
  else if t.tag == 4 then mkApp6 (fcNat "bv_add_toNat_offset_le") t.a1 t.a2 t.a3 sU offLit hU
  else if t.tag == 5 then
    mkApp8 (fcNat "bv_shl_nat_toNat_offset_le") t.a1 (mkNatLit t.n1) t.a2 t.a3 sU offLit
      (mkNatRefl t.a2) hU
  else if t.tag ≤ 7 then
    let bt := mkBoolRefl ``Bool.true
    let thm := if t.tag == 6 then "bv_mul_const_div_offset_le" else "bv_const_mul_div_offset_le"
    mkApp8 (fcNat thm) t.a1 t.a2 t.a3 sU offLit bt bt hU
  else if t.tag == 8 then
    mkApp6 (mkConst ``FC.NatFast.list_length_take_le_n [t.u]) t.a1 t.a2 t.a3 sU offLit hU
  else
    mkApp6 (mkConst ``FC.NatFast.list_length_take_le_xs [t.u]) t.a1 t.a2 t.a3 sU offLit hU

@[noinline] private def monoUpperTargetsPure (sA : Expr) : List MonoTarget :=
  if let some (u, v) := natSubSides? sA then
    [{ target := u, tag := 0, a1 := u, a2 := v }]
  else if let some (u, m) := natModSides? sA then
    [{ target := u, tag := 1, a1 := u, a2 := m }]
  else if let some (m, q) := natMulConstAtom? sA then
    match natDivSides? q with
    | some (u, dE) =>
      if natLitOf? dE == some m then
        [{ target := u, tag := 2, a1 := mkNatLit m, a2 := u }]
      else []
    | none => []
  else if isAppArity sA ``BitVec.toNat 2 then
    let wE := argAt sA 0
    match natLitOf? wE with
    | some w =>
      if w > 128 then [] else
      let arg := (argAt sA 1).consumeMData
      if let some u := bvOfNatArg? w arg then
        [{ target := u, tag := 3, a1 := wE, a2 := u }]
      else if let some (x, y) := bvAddSides? w arg then
        let sumE := mkNatAdd (mkApp2 (k0 ``BitVec.toNat) wE x) (mkApp2 (k0 ``BitVec.toNat) wE y)
        [{ target := sumE, tag := 4, a1 := wE, a2 := x, a3 := y }]
      else if let some (x, s) := bvShlNatSides? w arg then
        let pLit := mkNatLit (2 ^ s)
        let prodE := mkNatMul pLit (mkApp2 (k0 ``BitVec.toNat) wE x)
        [{ target := prodE, tag := 5, a1 := wE, a2 := pLit, a3 := x, n1 := s }]
      else []
    | none => []
  else if let some (num, dE) := natDivSides? sA then
    match natLitOf? dE with
    | some m =>
      if m == 0 || !isAppArity num ``BitVec.toNat 2 then [] else
      let wE := argAt num 0
      match natLitOf? wE with
      | some w =>
        if w > 128 || m ≥ 2 ^ w then [] else
        let arg := (argAt num 1).consumeMData
        match bvMulLitSides? w arg with
        | some (isRight, m', x) =>
          if m' == m then
            let xNat := mkApp2 (k0 ``BitVec.toNat) wE x
            [{ target := xNat, tag := if isRight then 6 else 7,
               a1 := wE, a2 := mkNatLit m, a3 := x }]
          else []
        | none => []
      | none => []
    | none => []
  else if isAppArity sA ``List.length 2 then
    let u := lvl0 sA
    let α := argAt sA 0
    let xs := (argAt sA 1).consumeMData
    if isAppArity xs ``List.take 3 then
      let n := argAt xs 1
      let l := argAt xs 2
      let lLen := mkApp2 (mkConst ``List.length [u]) α l
      [{ target := n, tag := 8, u, a1 := α, a2 := n, a3 := l },
       { target := lLen, tag := 9, u, a1 := α, a2 := n, a3 := l }]
    else []
  else []

@[noinline] private def buildMonoEdgesGoal (elemRef : IO.Ref (Array ElemEntry))
    (sA sB : Expr) (baseEdges0 : Array OffsetEdge) (depth : Nat := 2) :
    FastM (Array OffsetEdge × Array OffsetEdge) := do
  let rec stepTargets (cur : Expr) (baseEdges monoEdges : Array OffsetEdge)
      (visited nextF : Array Expr) :
      List MonoTarget → FastM (Array OffsetEdge × Array OffsetEdge × Array Expr × Array Expr)
    | [] => return (baseEdges, monoEdges, visited, nextF)
    | mt :: rest => do
      let nu ← normNatAffGoal elemRef mt.target 3
      let (sU, offU, hU) := nu.toBasePlusOff mt.target
      let monoEdges := monoEdges.push { src := cur, c1 := 0, dst := sU, c2 := offU,
                                        pf := mt.mkPf sU offU hU }
      let baseEdges ← if sB == zeroE && sU != zeroE then
          match ← directBaseUpper? sU with
          | some (hi, pfHi) => pure (baseEdges.push (mkWordOffEdge sU hi pfHi))
          | none => pure baseEdges
        else pure baseEdges
      let (visited, nextF) := if !containsExpr visited sU then
          (visited.push sU, nextF.push sU)
        else (visited, nextF)
      stepTargets cur baseEdges monoEdges visited nextF rest
  let rec stepFrontier (frontier : Array Expr) (fi : Nat) (baseEdges monoEdges : Array OffsetEdge)
      (visited nextF : Array Expr) :
      Nat → FastM (Array OffsetEdge × Array OffsetEdge × Array Expr × Array Expr)
    | 0 => return (baseEdges, monoEdges, visited, nextF)
    | rem + 1 => do
      let cur := frontier[fi]!
      let (b1, m1, v1, nf1) ← stepTargets cur baseEdges monoEdges visited nextF
        (monoUpperTargetsPure cur)
      stepFrontier frontier (fi + 1) b1 m1 v1 nf1 rem
  let rec loop (frontier visited : Array Expr) (baseEdges monoEdges : Array OffsetEdge) :
      Nat → FastM (Array OffsetEdge × Array OffsetEdge)
    | 0 => return (baseEdges, monoEdges)
    | rem + 1 => do
      if frontier.isEmpty then return (baseEdges, monoEdges)
      let (b1, m1, v1, nf1) ← stepFrontier frontier 0 baseEdges monoEdges visited #[] frontier.size
      loop nf1 v1 b1 m1 rem
  loop #[sA] #[sA] baseEdges0 #[] depth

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
        let rec go (i : Nat) (acc : Array OffsetEdge) : Nat → Array OffsetEdge
          | 0 => acc
          | rem + 1 =>
            let e := baseEdges[i]!
            let acc' :=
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
            go (i + 1) acc' rem
        go 0 baseEdges baseEdges.size
    | none => baseEdges
  | none => baseEdges

@[noinline] private def seedGroundUppersGoal (sA sB : Expr) (sAUb? : Option OffsetEdge)
    (edges0 : Array OffsetEdge) : FastM (Array OffsetEdge) := do
  let edges1 ← match sAUb? with
    | some e0 =>
      if e0.src == sA then pure (edges0.push e0)
      else if sB == zeroE && sA != zeroE then
        match ← directBaseUpper? sA with
        | some (hi, pfHi) => pure (edges0.push (mkWordOffEdge sA hi pfHi))
        | none => pure edges0
      else pure edges0
    | none => pure edges0
  if sB == zeroE then
    if let some (_, u) := natMulConstAtom? sA then
      if let some (hi, pfHi) ← bestEqcWordUpper? u then
        return edges1.push (mkWordOffEdge u hi pfHi)
  return edges1

@[noinline] private def checkSameBasePure (a b sA sB : Expr) (kA kB : Nat) (hA hB : Expr)
    (strict : Bool) : Option Expr :=
  if sA == sB && (if strict then kA + 1 else kA) ≤ kB then
    let hRefl := mkApp (kNat "le_refl") (mkNatAdd sA zeroE)
    some (finishOffProof a b sA sB 0 0 kA kB hA hB hRefl strict)
  else none

@[noinline] private def checkNormEqPure (a b : Expr) (na nb : NatAffine) : Option Expr :=
  if na.base? == nb.base? && na.off == nb.off then
    let mid := na.normExpr
    some ((chainNatEq a mid b na.pf? (nb.pf?.map (mkNatSymm b mid ·))).getD (mkNatRefl a))
  else none

@[noinline] private def getOrHarvestEdgesGoal (cachedEdges? : Option SymEdges)
    (ineqs : Array LCtxIneq) :
    FastM (Array OffsetEdge × Array ElemEntry × Option SymEdges) := do
  match cachedEdges? with
  | some (es, elems) => return (es, elems, none)
  | none =>
    let hElemRef ← IO.mkRef (#[] : Array ElemEntry)
    let es ← harvestOffsetEdges hElemRef ineqs
    let hElems ← hElemRef.get
    return (es, hElems, some (es, hElems))

@[noinline] private def solveWithBaseEdgesGoal? (elemRef : IO.Ref (Array ElemEntry))
    (baseEdges0 : Array OffsetEdge) (sAUb? : Option OffsetEdge)
    (a b : Expr) (na nb : NatAffine) (strict : Bool) : FastM (Option Expr) := do
  let (sA, kA, hA) := na.toBasePlusOff a
  let (sB, kB, hB) := nb.toBasePlusOff b
  if let some pf := checkSameBasePure a b sA sB kA kB hA hB strict then
    return some pf
  let baseEdges1 ← seedGroundUppersGoal sA sB sAUb? baseEdges0
  let (baseEdges2, monoEdges) ← buildMonoEdgesGoal elemRef sA sB baseEdges1
  let baseEdges := if monoEdges.isEmpty then appendDivEdgesPure sA baseEdges2 else baseEdges2
  return solveOffsetGraphPure a b sA sB kA kB hA hB strict baseEdges monoEdges

@[noinline] private def checkFastUpperGoal? (a b : Expr) (na nb : NatAffine) (strict : Bool) :
    FastM (Expr ⊕ Option OffsetEdge) := do
  let (sA, kA, hA) := na.toBasePlusOff a
  let (sB, kB, hB) := nb.toBasePlusOff b
  if let some pf := checkSameBasePure a b sA sB kA kB hA hB strict then
    return .inl pf
  if sB == zeroE && sA != zeroE then
    if let some (hi, pfHi) ← directBaseUpper? sA then
      let e0 := mkWordOffEdge sA hi pfHi
      if (if strict then kA + 1 else kA) + e0.c2 ≤ kB then
        return .inl (finishOffProof a b sA zeroE 0 e0.c2 kA kB hA hB e0.pf strict)
      return .inr (some e0)
  return .inr none

@[noinline] private def mkBasicProveIneq (ineqs : Array LCtxIneq)
    (elemRef : IO.Ref (Array ElemEntry)) (baseEdges0 : Array OffsetEdge) : ProveIneqFn :=
  fun x y strict => do
    if let some pf ← tryDirectLCtxIneq? ineqs x y strict then return some pf
    let nx ← normNatAffGoal elemRef x 4 false none
    let ny ← normNatAffGoal elemRef y 4 false none
    match ← checkFastUpperGoal? x y nx ny strict with
    | .inl pf => return some pf
    | .inr sXUb? => solveWithBaseEdgesGoal? elemRef baseEdges0 sXUb? x y nx ny strict

@[noinline] private def proveNatIneqGoal? (cachedEdges? : Option SymEdges) (a b : Expr)
    (strict : Bool) : FastM (Option Expr × Option SymEdges) := do
  let ineqs := collectLCtxIneqs (← read).lctx
  if let some pf ← tryDirectLCtxIneq? ineqs a b strict then return (some pf, none)
  let elemRef ← IO.mkRef (match cachedEdges? with | some (_, es) => es | none => #[])
  let na0 ← normNatAffGoal elemRef a
  let nb0 ← normNatAffGoal elemRef b
  let sAUb? ← match ← checkFastUpperGoal? a b na0 nb0 strict with
    | .inl pf => return (some pf, none)
    | .inr ub? => pure ub?
  let qHadElems := cachedEdges?.isNone && !(← elemRef.get).isEmpty
  let (baseEdges0, hElems, newEdges?) ← getOrHarvestEdgesGoal cachedEdges? ineqs
  let (na, nb) ←
    if cachedEdges?.isNone then
      if qHadElems && !hElems.isEmpty then
        let reRef ← IO.mkRef hElems
        let na' ← normNatAffGoal reRef a
        let nb' ← normNatAffGoal reRef b
        elemRef.set (← reRef.get)
        pure (na', nb')
      else
        elemRef.set hElems
        pure (na0, nb0)
    else pure (na0, nb0)
  if let some pf ← solveWithBaseEdgesGoal? elemRef baseEdges0 sAUb? a b na nb strict then
    return (some pf, newEdges?)
  if hasGuardReducible a || hasGuardReducible b then
    let pIneq := mkBasicProveIneq ineqs elemRef baseEdges0
    let naR ← normNatAffGoal elemRef a 5 true (some pIneq)
    let nbR ← normNatAffGoal elemRef b 5 true (some pIneq)
    if let some pf ← solveWithBaseEdgesGoal? elemRef baseEdges0 none a b naR nbR strict then
      return (some pf, newEdges?)
  return (none, newEdges?)

@[noinline] private def tryModZeroEqGoal? (a b : Expr) : FastM (Option Expr) := do
  if natLitOf? b == some 0 then
    if let some (lhs, modN) := natModSides? a then
      if let some pf ← proveNatModZeroGoal? lhs modN then return some pf
  if natLitOf? a == some 0 then
    if let some (rhs, modN) := natModSides? b then
      if let some pf ← proveNatModZeroGoal? rhs modN then
        return some (mkNatSymm b zeroE pf)
  return none

@[noinline] private def fastPropSymGoalCore? (cachedEdges? : Option SymEdges) (tag : UInt8)
    (prop a b : Expr) : FastM (Option (Bool × Expr) × Option SymEdges) := do
  if tag ≥ 2 then
    let (pf?, newEdges?) ← proveNatIneqGoal? cachedEdges? a b (tag == 3)
    return (pf?.map (true, ·), newEdges?)
  if tag == 0 then
    if let some pf ← tryModZeroEqGoal? a b then return (some (true, pf), none)
  let mut newEdges? : Option SymEdges := none
  let pf? ← match ← gSameClass? a b with
    | some pf => pure (some pf)
    | none =>
      let elemRef ← IO.mkRef (match cachedEdges? with | some (_, es) => es | none => #[])
      let na ← normNatAffGoal elemRef a 5 false
      let nb ← normNatAffGoal elemRef b 5 false
      match checkNormEqPure a b na nb with
      | some pf => pure (some pf)
      | none =>
        if hasGuardReducible a || hasGuardReducible b then
          let ineqs := collectLCtxIneqs (← read).lctx
          let (baseEdges0, hElems, harvested?) ← getOrHarvestEdgesGoal cachedEdges? ineqs
          if harvested?.isSome then
            newEdges? := harvested?
            elemRef.set hElems
          let pIneq := mkBasicProveIneq ineqs elemRef baseEdges0
          let naR ← normNatAffGoal elemRef a 5 true (some pIneq)
          let nbR ← normNatAffGoal elemRef b 5 true (some pIneq)
          pure (checkNormEqPure a b naR nbR)
        else pure none
  let out := pf?.map fun pf =>
    if tag == 0 then (true, pf) else (false, Expr.lam `h prop (mkApp (mkBVar 0) pf) .default)
  return (out, newEdges?)

@[noinline] private def fastPropSymGoal? (tag : UInt8) (prop a b : Expr) :
    FastM (Option (Bool × Expr)) := do
  if tag == 2 then
    if a == b then return some (true, mkApp (kNat "le_refl") a)
    if natLitOf? a == some 0 then return some (true, mkApp (kNat "zero_le") b)
  let c ← syncSymGoalCache
  let ok := !prop.hasExprMVar
  if ok then if let some cached := findSymQuery? c.queries prop then return cached
  let (res, newEdges?) ← fastPropSymGoalCore? c.edges? tag prop a b
  if (newEdges?.isSome || ok) && (← (← read).errRef.get).isNone then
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
    FastM (Option (Bool × Expr)) := do
  if let some (na, ha?) ← evalNatGoal? a then
    if let some (nb, hb?) ← evalNatGoal? b then
      return some (mkGroundNatRelPfPure tag prop a b na nb ha? hb?)
  fastPropSymGoal? tag prop a b

private inductive PropPlan where
  | natRel (tag : UInt8) (a b : Expr)
  | notP (p : Expr)
  | andP (p q : Expr)
  | eqRefl (pf : Expr)
  | bvRel (isNe : Bool) (w : Nat) (a b : Expr)
  | genRel (isNe : Bool) (a b : Expr)

@[noinline] private def classifyPropPure? (prop : Expr) : Option PropPlan :=
  let n := prop.getAppNumArgs
  match prop.getAppFn with
  | .const (.str .anonymous s) _ =>
    if n == 1 && s == "Not" then some (.notP prop.appArg!)
    else if n == 2 && s == "And" then some (.andP (argAt prop 0) (argAt prop 1))
    else if n == 3 && (s == "Eq" || s == "Ne") then
      let isNe := s == "Ne"
      let α := argAt prop 0
      let a := argAt prop 1
      let b := argAt prop 2
      if !isNe && a == b then some (.eqRefl (mkApp2 (mkConst ``Eq.refl [lvl0 prop]) α a))
      else if isNatTy α then some (.natRel (if isNe then 1 else 0) a b)
      else match FC.FastPropBv.bitVecWidth? α with
        | some w => some (.bvRel isNe w a b)
        | none => some (.genRel isNe a b)
    else none
  | .const (.str (.str .anonymous s1) s2) _ =>
    if n == 4 && isNatTy (argAt prop 0) then
      if s1 == "LE" && s2 == "le" && (argAt prop 1).isConstOf ``instLENat then
        some (.natRel 2 (argAt prop 2) (argAt prop 3))
      else if s1 == "LT" && s2 == "lt" && (argAt prop 1).isConstOf ``instLTNat then
        some (.natRel 3 (argAt prop 2) (argAt prop 3))
      else none
    else if n == 2 && s1 == "Nat" then
      if s2 == "le" then some (.natRel 2 (argAt prop 0) (argAt prop 1))
      else if s2 == "lt" then some (.natRel 3 (argAt prop 0) (argAt prop 1))
      else none
    else none
  | _ => none

@[noinline] private def egraphPropGoal? (prop : Expr) :
    FastM (Option (Bool × Expr)) := do
  let some key ← gFindKey? prop | return none
  if ← gIsEqTrue key then
    return some (true, mkApp2 (mkConst ``of_eq_true) key (← gMkEqTrueProof key))
  if ← gIsEqFalse key then
    return some (false, mkApp2 (mkConst ``of_eq_false) key (← gMkEqFalseProof key))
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

@[noinline] private def evalNatGoalBridge? (e : Expr) :
    Meta.Grind.GoalM (Option (Nat × Option Expr)) :=
  withGEnv (evalNatGoal? e)

private partial def fastPropGoal? (prop : Expr) : FastM (Option (Bool × Expr)) := do
  if prop.isConstOf ``True then return some (true, mkConst ``True.intro)
  if prop.isConstOf ``False then
    return some (false, Expr.lam `h (mkConst ``False) (mkBVar 0) .default)
  if let some r ← egraphPropGoal? prop then return some r
  match classifyPropPure? prop with
  | none => return none
  | some (.natRel tag a b) => decideNatRelGoal? tag prop a b
  | some (.notP a) => return (← fastPropGoal? a).map (flipNeRes (mkNot a))
  | some (.andP a b) =>
    match ← fastPropGoal? a with
    | some (false, npf) => return some (finishAndLeftFalse prop a b npf)
    | some (true, pfP) => return (← fastPropGoal? b).map (finishAndRight prop a b pfP)
    | none => return none
  | some (.eqRefl pf) => return some (true, pf)
  | some (.bvRel isNe w a b) =>
    let res? ← catchGoal none (FC.FastPropBv.fastBitVecEqGoal? evalNatGoalBridge? w a b)
    return if isNe then res?.map (flipNeRes prop) else res?
  | some (.genRel isNe a b) =>
    return (← gSameClass? a b).map fun pf =>
      if !isNe then (true, pf) else (false, Expr.lam `h prop (mkApp (mkBVar 0) pf) .default)

/-- Evaluate a `Nat`-typed expression `e` using literals, read-only E-graph equivalence-class
lookup, `Nat` arithmetic, and common `List.length` lemmas. Returns `(n, pf?)` where `none` means
`e` is already defEq to `mkNatLit n`, and `some pf` is a kernel proof of `e = mkNatLit n`. -/
public meta def evalNatViaEGraph? (egoal : Meta.Grind.Goal) (e : Expr) :
    GrindTacticM (Option (Nat × Option Expr)) := do
  if let some n := natLitOf? e then return some (n, none)
  runGoalM egoal (withGEnv (evalNatGoal? e))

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
  runGoalM egoal (FC.FastPropBv.fastBitVecEqGoal? evalNatGoalBridge? w a b)

/-- Fast E-graph, ground/symbolic `Nat`, and affine `BitVec` decision procedure: returns
`some (true, pf)` with `pf : prop`, `some (false, npf)` with `npf : ¬prop`, or `none` if
undecided. Never mutates `egoal` or invokes `Meta.Grind.solve`. -/
public meta def fastProp? (egoal : Meta.Grind.Goal) (prop : Expr) :
    GrindTacticM (Option (Bool × Expr)) := do
  if prop.isConstOf ``True then return some (true, mkConst ``True.intro)
  if prop.isConstOf ``False then
    return some (false, Expr.lam `h (mkConst ``False) (mkBVar 0) .default)
  runGoalM egoal (withGEnv (fastPropGoal? prop))

end FC.FastProp

end
