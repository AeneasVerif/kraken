module

public import LeanQbe.T.LeanLCNF.Lower1Fast
public meta import Lean
public meta import LeanQbe.T.LeanLCNF.Lower1Fast
public meta import LeanQbe.T.Frontend.C0.Elab
public meta import LeanQbe.T.MainCertMeta

/-!
# Topological Splicer for Lowered `LeanLCNF` Modules (`LeanLCNF.Splice`)

Provides the general `splice_lcnf_tflat!`, `lcnf_lower_thm!`, and `eval_dir_stats!` command
elaborators promoted out of `Bootstrap0/Splice0` so `LeanLCNF` callers materialize `lowerModule`
into exposed kernel `TFlatFn` definitions ordered strictly callees-first via post-order DFS
topological sort without depending on `LeanQbe.T.Bootstrap0.*`.

The splice is *not trusted*: besides `<tfs>` (callees-first), `splice_lcnf_tflat!` emits:
* `<tfs>_raw : List TFlatFn`, the same `tf_i` constants in `lowerModule`'s own order,
* `<tfs>_lower : lowerModule lcMod = .ok <tfs>_raw`, checked by kernel reduction (`Eq.refl`), and
* `<tfs>_perm : <tfs>.Perm <tfs>_raw` (`reorderBy_perm` over the topological index permutation).

`lcnf_lower_thm! <tfs> lcMod` emits `<tfs>_lower : lowerModule lcMod = .ok <tfs>` alone for
splicers that keep `lowerModule`'s order (such as cyclic/SCC modules).
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF

/-- `xs` reordered by the index list `idx` (out-of-range indices are dropped). -/
@[expose] public def reorderBy {α : Type} (idx : List Nat) (xs : List α) : List α :=
  idx.filterMap (xs[·]?)

private theorem filterMap_getElem?_range {α : Type} :
    ∀ xs : List α, (List.range xs.length).filterMap (xs[·]?) = xs
  | [] => rfl
  | _ :: xs => by
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
    simpa [Function.comp_def] using filterMap_getElem?_range xs

/-- Reordering by a permutation of the positions is a permutation. -/
public theorem reorderBy_perm {α : Type} {idx : List Nat} {xs ys : List α}
    (hidx : idx.Perm (List.range xs.length)) (h : reorderBy idx xs = ys) : ys.Perm xs := by
  subst h
  have := hidx.filterMap (xs[·]?)
  rwa [filterMap_getElem?_range] at this

meta section

open Lean Elab Command Term Meta
open LeanQbe.T
open LeanQbe.T.Notation (tyConst boolTyExpr i64TyExpr listTyConst mkTupTy listLit)
open LeanQbe.T.Frontend.C0 (TFlatFn valToExpr opCodeToExpr addExposedDecl)

private def tyExpr0 (t : Ty) : Lean.Expr :=
  LeanQbe.T.Frontend.C0.tyToExpr t

private def tyListE (ts : List Ty) : Lean.Expr :=
  listLit tyConst (ts.map tyExpr0)

private def spliceArgK (tE : Lean.Expr) : {t : Ty} → Arg K t → Lean.Expr
  | _, .var i =>
    mkApp3 (Lean.mkConst ``LeanQbe.T.Arg.var) (Lean.mkConst ``LeanQbe.T.K) tE (mkNatLit i)
  | t, .imm c =>
    mkApp3 (Lean.mkConst ``LeanQbe.T.Arg.imm) (Lean.mkConst ``LeanQbe.T.K) tE (valToExpr t c)

private def spliceTupArgK : (ts : List Ty) → Tup (Arg K) ts → Lean.Expr
  | [], () => Lean.mkConst ``Unit.unit
  | t :: ts, (a, rest) =>
    let tE := tyExpr0 t
    let fE := mkApp (Lean.mkConst ``LeanQbe.T.Arg) (Lean.mkConst ``LeanQbe.T.K)
    mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) (mkApp fE tE)
      (mkTupTy tyConst fE (ts.map tyExpr0)) (spliceArgK tE a) (spliceTupArgK ts rest)

private def spliceOpK {ts : List Ty} (op : Op K ts) : Except String Lean.Expr := do
  let { sig, code, args } := op
  let codeE ← opCodeToExpr code
  pure <| mkAppN (Lean.mkConst ``LeanQbe.T.Op.mk)
    #[Lean.mkConst ``LeanQbe.T.K, tyListE ts, tyListE sig, codeE, spliceTupArgK sig args]

mutual
private partial def spliceTFlat (rsE : Lean.Expr) {rs : List Ty} :
    TFlat rs → Except String Lean.Expr
  | .let_ (ts := ts) op k => do
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.TFlat.let_)
      #[rsE, tyListE ts, ← spliceOpK op, ← spliceTFlat rsE k]
  | .roAddr sym k => do
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.TFlat.roAddr) #[rsE, mkStrLit sym, ← spliceTFlat rsE k]
  | .fnAddr sym k => do
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.TFlat.fnAddr) #[rsE, mkStrLit sym, ← spliceTFlat rsE k]
  | .load t a k => do
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.TFlat.load)
      #[rsE, tyExpr0 t, spliceArgK i64TyExpr a, ← spliceTFlat rsE k]
  | .store (t := t) v a k => do
    let tE := tyExpr0 t
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.TFlat.store)
      #[rsE, tE, spliceArgK tE v, spliceArgK i64TyExpr a, ← spliceTFlat rsE k]
  | .call f (as := as) bs (hint := hint) args k => do
    let hintE := match hint with
      | .auto => Lean.mkConst ``LeanQbe.T.InlineHint.auto
      | .inline => Lean.mkConst ``LeanQbe.T.InlineHint.inline
      | .noinline => Lean.mkConst ``LeanQbe.T.InlineHint.noinline
      | .alwaysInline => Lean.mkConst ``LeanQbe.T.InlineHint.alwaysInline
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.TFlat.call)
      #[rsE, mkStrLit f, tyListE as, tyListE bs, spliceTupArgK as args, ← spliceTFlat rsE k, hintE]
  | .callTable tbl (as := as) bs idx args k => do
    let tblE := mkApp2 (Lean.mkConst ``LeanQbe.T.CallTable.mk)
      (mkStrLit tbl.name) (listLit (Lean.mkConst ``String) (tbl.targets.map mkStrLit))
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.TFlat.callTable)
      #[rsE, tblE, tyListE as, tyListE bs, spliceArgK (tyExpr0 i32) idx, spliceTupArgK as args,
        ← spliceTFlat rsE k]
  | .callInd fn (as := as) bs args k => do
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.TFlat.callInd)
      #[rsE, spliceArgK i64TyExpr fn, tyListE as, tyListE bs, spliceTupArgK as args,
        ← spliceTFlat rsE k]
  | .stackalloc size align ts body k => do
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.TFlat.stackalloc)
      #[rsE, mkNatLit size, mkNatLit align, tyListE ts, ← spliceTFlat rsE body,
        ← spliceTFlat rsE k]
  | .jnz c t e => do
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.TFlat.jnz)
      #[rsE, spliceArgK boolTyExpr c, ← spliceTFlat rsE t, ← spliceTFlat rsE e]
  | .jump (ts := ts) j args =>
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.TFlat.jump)
      #[rsE, tyListE ts, mkNatLit j, spliceTupArgK ts args]
  | .ret vs =>
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.TFlat.ret) #[rsE, spliceTupArgK rs vs]
  | .exit f (as := as) args =>
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.TFlat.exit)
      #[rsE, mkStrLit f, tyListE as, spliceTupArgK as args]
  | .hlt => pure <| mkApp (Lean.mkConst ``LeanQbe.T.TFlat.hlt) rsE
  | .group (sig := sig) bodies k => do
    let sigE := listLit listTyConst (sig.map tyListE)
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.TFlat.group)
      #[rsE, sigE, ← spliceTBlocks rsE bodies, ← spliceTFlat rsE k]

private partial def spliceTBlocks (rsE : Lean.Expr) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → Except String Lean.Expr
  | _, .nil => pure <| mkApp (Lean.mkConst ``LeanQbe.T.TBlocks.nil) rsE
  | _, .cons (ts := ts) (sig := restSig) b bs => do
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.TBlocks.cons)
      #[rsE, tyListE ts, listLit listTyConst (restSig.map tyListE),
        ← spliceTFlat rsE b, ← spliceTBlocks rsE bs]
end

/-- Reify `Frontend.C0.TFlatFn` to a kernel `Lean.Expr`. -/
@[noinline] public def spliceTFlatFn (tf : Frontend.C0.TFlatFn) : Except String Lean.Expr := do
  let rsE := tyListE tf.rs
  pure <| mkAppN (Lean.mkConst ``LeanQbe.T.Frontend.C0.TFlatFn.mk)
    #[mkStrLit tf.name, tyListE tf.as, rsE, ← spliceTFlat rsE tf.flat]

mutual
private partial def collectCallsTFlat {rs : List Ty} : TFlat rs → List String
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k
  | .callInd _ _ _ k => collectCallsTFlat k
  | .call f _ _ k _ => f :: collectCallsTFlat k
  | .callTable tbl _ _ _ k => tbl.targets ++ collectCallsTFlat k
  | .stackalloc _ _ _ body k => collectCallsTFlat body ++ collectCallsTFlat k
  | .jnz _ t e => collectCallsTFlat t ++ collectCallsTFlat e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => []
  | .group bodies k => collectCallsTBlocks bodies ++ collectCallsTFlat k

private partial def collectCallsTBlocks {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → List String
  | _, .nil => []
  | _, .cons b bs => collectCallsTFlat b ++ collectCallsTBlocks bs
end

/-- Topologically sort `Frontend.C0.TFlatFn`s strictly callees-first via DFS; fail on cycles. -/
@[noinline] public partial def topoSortTFlat (tfs : List Frontend.C0.TFlatFn) :
    Except String (List Frontend.C0.TFlatFn) := do
  let byName : Std.HashMap String Frontend.C0.TFlatFn :=
    tfs.foldl (fun m tf => m.insert tf.name tf) {}
  let rec visit (nm : String) (visiting done : Std.HashSet String)
      (out : List Frontend.C0.TFlatFn) :
      Except String (Std.HashSet String × List Frontend.C0.TFlatFn) := do
    if done.contains nm then return (done, out)
    if visiting.contains nm then throw s!"cycle in lowered LCNF module involving '{nm}'"
    match byName[nm]? with
    | none => return (done, out)
    | some tf =>
      let visiting' := visiting.insert nm
      let mut d := done
      let mut acc := out
      for c in collectCallsTFlat tf.flat do
        if byName.contains c then
          if visiting'.contains c then throw s!"cycle in lowered LCNF: '{nm}' calls '{c}'"
          (d, acc) ← visit c visiting' d acc
      return (d.insert nm, acc ++ [tf])
  let mut done : Std.HashSet String := {}
  let mut out : List Frontend.C0.TFlatFn := []
  for tf in tfs do
    (done, out) ← visit tf.name {} done out
  return out

/-- `List TFlatFn` type expression. -/
public def tflatFnListTy : Lean.Expr :=
  mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``LeanQbe.T.Frontend.C0.TFlatFn)

/-- List literal expression of the given `TFlatFn` constants. -/
@[noinline] public def tflatFnListLit (names : List Name) : Lean.Expr :=
  let c0TfConst := Lean.mkConst ``LeanQbe.T.Frontend.C0.TFlatFn
  (names.map Lean.mkConst).foldr
    (fun e acc => mkApp3 (Lean.mkConst ``List.cons [.zero]) c0TfConst e acc)
    (mkApp (Lean.mkConst ``List.nil [.zero]) c0TfConst)

/-- Add `thmNm : lowerModule lcE = .ok rawE`, proved by `Eq.refl` and checked by kernel
reduction of `lowerModule` alone. -/
@[noinline] public def addLowerThm (thmNm : Name) (lcE rawE : Lean.Expr) : CoreM Unit := do
  let exTy := mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String) tflatFnListTy
  let lhs := mkApp (Lean.mkConst ``LeanQbe.T.LeanLCNF.lowerModule) lcE
  let rhs := mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String)
    tflatFnListTy rawE
  addDecl <| .thmDecl {
    name := thmNm, levelParams := []
    type := mkApp3 (Lean.mkConst ``Eq [.succ .zero]) exTy lhs rhs
    value := mkApp2 (Lean.mkConst ``Eq.refl [.succ .zero]) exTy rhs }

/-- Add `thmNm : sortedE.Perm rawE` from `reorderBy idx rawE = sortedE` (`Eq.refl`) and
`idx.Perm (List.range rawE.length)` (`decide`), both checked by the kernel. -/
@[noinline] public def addPermThm (thmNm : Name) (idx : List Nat) (sortedE rawE : Lean.Expr) :
    MetaM Unit := do
  let tfC := Lean.mkConst ``LeanQbe.T.Frontend.C0.TFlatFn
  let idxE := Lean.toExpr idx
  let rangeE := mkApp (Lean.mkConst ``List.range)
    (mkApp2 (Lean.mkConst ``List.length [.zero]) tfC rawE)
  let hidx ← mkDecideProof
    (mkApp3 (Lean.mkConst ``List.Perm [.zero]) (Lean.mkConst ``Nat) idxE rangeE)
  let hre := mkApp2 (Lean.mkConst ``Eq.refl [.succ .zero]) tflatFnListTy sortedE
  addDecl <| .thmDecl {
    name := thmNm, levelParams := []
    type := mkApp3 (Lean.mkConst ``List.Perm [.zero]) tfC sortedE rawE
    value := mkAppN (Lean.mkConst ``LeanQbe.T.LeanLCNF.reorderBy_perm)
      #[tfC, idxE, rawE, sortedE, hidx, hre] }

/-! ### Safe `.olean` `LcModule` Decoder (Zero `evalExpr`, Zero `Name` Match Bloat) -/

private partial def unfoldLcExpr (e : Lean.Expr) : MetaM Lean.Expr := do
  let e := e.consumeMData
  if let .const nm [] := e then
    if let some ci := (← getEnv).find? nm then
      if let some v := ci.value? (allowOpaque := false) then
        return ← unfoldLcExpr v
    return (← whnf e).consumeMData
  if e.isLit || e.getAppFn.isConstOf ``OfNat.ofNat then return e
  if let .const nm _ := e.getAppFn.consumeMData then
    if let some (.ctorInfo _) := (← getEnv).find? nm then return e
  return (← whnf e).consumeMData

private def decNat (e : Lean.Expr) : MetaM Nat := do
  let e := e.consumeMData
  if let .lit (.natVal n) := e then return n
  if e.isAppOfArity ``OfNat.ofNat 3 then
    if let .lit (.natVal n) := (e.getArg! 1).consumeMData then return n
  if let some n ← Meta.evalNat e then return n
  let w ← whnf e
  if let some n ← Meta.evalNat w then return n
  throwError "splice_lcnf_tflat!: expected Nat, got{indentExpr w}"

private def decStr (e : Lean.Expr) : MetaM String := do
  let e := e.consumeMData
  if let .lit (.strVal s) := e then return s
  let w ← unfoldLcExpr e
  if let .lit (.strVal s) := w then return s
  let w' := (← whnf w).consumeMData
  if let .lit (.strVal s) := w' then return s
  throwError "splice_lcnf_tflat!: expected String, got{indentExpr w'}"

private def decBool (e : Lean.Expr) : MetaM Bool := do
  let w ← unfoldLcExpr e
  if w.isConstOf ``Bool.true then return true
  if w.isConstOf ``Bool.false then return false
  throwError "splice_lcnf_tflat!: expected Bool, got{indentExpr w}"

private partial def decList {α : Type} (decElem : Lean.Expr → MetaM α)
    (e0 : Lean.Expr) : MetaM (List α) := do
  let mut cur ← unfoldLcExpr e0
  let mut acc : Array α := #[]
  while cur.isAppOfArity ``List.cons 3 do
    acc := acc.push (← decElem (cur.getArg! 1))
    cur ← unfoldLcExpr (cur.getArg! 2)
  if cur.isAppOfArity ``List.nil 1 then return acc.toList
  throwError "splice_lcnf_tflat!: expected List, got{indentExpr cur}"

private def lcTyTable : List (Name × LcTy) :=
  [ (``LcTy.object, .object), (``LcTy.tobject, .tobject), (``LcTy.tagged, .tagged)
  , (``LcTy.erased, .erased), (``LcTy.void, .void), (``LcTy.uint8, .uint8)
  , (``LcTy.uint16, .uint16), (``LcTy.uint32, .uint32), (``LcTy.uint64, .uint64)
  , (``LcTy.usize, .usize), (``LcTy.float, .float) ]

private def decLcTy (e : Lean.Expr) : MetaM LcTy := do
  let w ← unfoldLcExpr e
  if let .const nm [] := w then
    if let some t := lcTyTable.lookup nm then return t
  throwError "splice_lcnf_tflat!: expected LcTy, got{indentExpr w}"

private def decLcArg (e : Lean.Expr) : MetaM LcArg := do
  let w ← unfoldLcExpr e
  if w.isConstOf ``LcArg.erased then return .erased
  if w.isAppOfArity ``LcArg.var 1 then return .var (← decNat (w.getArg! 0))
  throwError "splice_lcnf_tflat!: expected LcArg, got{indentExpr w}"

private def decLcLit (e : Lean.Expr) : MetaM LcLit := do
  let w ← unfoldLcExpr e
  if w.isAppOfArity ``LcLit.nat 1 then return .nat (← decNat (w.getArg! 0))
  if w.isAppOfArity ``LcLit.str 1 then return .str (← decStr (w.getArg! 0))
  if w.isAppOfArity ``LcLit.scalar 1 then return .scalar (← decNat (w.getArg! 0))
  throwError "splice_lcnf_tflat!: expected LcLit, got{indentExpr w}"

private def decLcCtor (e : Lean.Expr) : MetaM LcCtor := do
  let w ← unfoldLcExpr e
  if w.isAppOfArity ``LcCtor.mk 5 then
    return { name := ← decStr (w.getArg! 0), cidx := ← decNat (w.getArg! 1),
             size := ← decNat (w.getArg! 2), usize := ← decNat (w.getArg! 3),
             ssize := ← decNat (w.getArg! 4) }
  throwError "splice_lcnf_tflat!: expected LcCtor, got{indentExpr w}"

private def decLcParam (e : Lean.Expr) : MetaM LcParam := do
  let w ← unfoldLcExpr e
  if w.isAppOfArity ``LcParam.mk 3 then
    return { id := ← decNat (w.getArg! 0), ty := ← decLcTy (w.getArg! 1),
             borrow := ← decBool (w.getArg! 2) }
  throwError "splice_lcnf_tflat!: expected LcParam, got{indentExpr w}"

private def decLcPat (e : Lean.Expr) : MetaM LcPat := do
  let w ← unfoldLcExpr e
  if w.isConstOf ``LcPat.dflt then return .dflt
  if w.isAppOfArity ``LcPat.ctor 2 then
    return .ctor (← decNat (w.getArg! 0)) (← decStr (w.getArg! 1))
  throwError "splice_lcnf_tflat!: expected LcPat, got{indentExpr w}"

private def decLcVal (e : Lean.Expr) : MetaM LcVal := do
  let w ← unfoldLcExpr e
  let args := w.getAppArgs
  if let .const nm [] := w.getAppFn.consumeMData then
    let n := args.size
    if nm == ``LcVal.erased && n == 0 then return .erased
    if nm == ``LcVal.lit && n == 1 then return .lit (← decLcLit args[0]!)
    if nm == ``LcVal.unbox && n == 1 then return .unbox (← decNat args[0]!)
    if nm == ``LcVal.isShared && n == 1 then return .isShared (← decNat args[0]!)
    if nm == ``LcVal.ap && n == 2 then return .ap (← decNat args[0]!) (← decList decLcArg args[1]!)
    if nm == ``LcVal.ctor && n == 2 then
      return .ctor (← decLcCtor args[0]!) (← decList decLcArg args[1]!)
    if nm == ``LcVal.oproj && n == 2 then return .oproj (← decNat args[0]!) (← decNat args[1]!)
    if nm == ``LcVal.uproj && n == 2 then return .uproj (← decNat args[0]!) (← decNat args[1]!)
    if nm == ``LcVal.fap && n == 2 then
      return .fap (← decStr args[0]!) (← decList decLcArg args[1]!)
    if nm == ``LcVal.pap && n == 2 then
      return .pap (← decStr args[0]!) (← decList decLcArg args[1]!)
    if nm == ``LcVal.reset && n == 2 then return .reset (← decNat args[0]!) (← decNat args[1]!)
    if nm == ``LcVal.box && n == 2 then return .box (← decLcTy args[0]!) (← decNat args[1]!)
    if nm == ``LcVal.sproj && n == 3 then
      return .sproj (← decNat args[0]!) (← decNat args[1]!) (← decNat args[2]!)
    if nm == ``LcVal.reuse && n == 4 then
      return .reuse (← decNat args[0]!) (← decLcCtor args[1]!) (← decBool args[2]!)
        (← decList decLcArg args[3]!)
  throwError "splice_lcnf_tflat!: expected LcVal, got{indentExpr w}"

private partial def decLcCode (e : Lean.Expr) : MetaM LcCode := do
  let w ← unfoldLcExpr e
  let args := w.getAppArgs
  if let .const nm [] := w.getAppFn.consumeMData then
    let n := args.size
    if nm == ``LcCode.unreach && n == 0 then return .unreach
    if nm == ``LcCode.ret && n == 1 then return .ret (← decLcArg args[0]!)
    if nm == ``LcCode.jmp && n == 2 then
      return .jmp (← decNat args[0]!) (← decList decLcArg args[1]!)
    if nm == ``LcCode.del && n == 2 then return .del (← decNat args[0]!) (← decLcCode args[1]!)
    if nm == ``LcCode.cases && n == 2 then
      let alts ← decList (fun pE => do
        let pw ← unfoldLcExpr pE
        if pw.isAppOfArity ``Prod.mk 4 then
          return (← decLcPat (pw.getArg! 2), ← decLcCode (pw.getArg! 3))
        throwError "splice_lcnf_tflat!: expected alt pair, got{indentExpr pw}") args[1]!
      return .cases (← decNat args[0]!) alts
    if nm == ``LcCode.setTag && n == 3 then
      return .setTag (← decNat args[0]!) (← decNat args[1]!) (← decLcCode args[2]!)
    if nm == ``LcCode.let_ && n == 4 then
      return .let_ (← decNat args[0]!) (← decLcTy args[1]!) (← decLcVal args[2]!)
        (← decLcCode args[3]!)
    if nm == ``LcCode.jp && n == 4 then
      return .jp (← decNat args[0]!) (← decList decLcParam args[1]!) (← decLcCode args[2]!)
        (← decLcCode args[3]!)
    if nm == ``LcCode.oset && n == 4 then
      return .oset (← decNat args[0]!) (← decNat args[1]!) (← decLcArg args[2]!)
        (← decLcCode args[3]!)
    if nm == ``LcCode.uset && n == 4 then
      return .uset (← decNat args[0]!) (← decNat args[1]!) (← decNat args[2]!)
        (← decLcCode args[3]!)
    if nm == ``LcCode.inc && n == 4 then
      return .inc (← decNat args[0]!) (← decNat args[1]!) (← decBool args[2]!)
        (← decLcCode args[3]!)
    if nm == ``LcCode.dec && n == 4 then
      return .dec (← decNat args[0]!) (← decNat args[1]!) (← decBool args[2]!)
        (← decLcCode args[3]!)
    if nm == ``LcCode.sset && n == 6 then
      return .sset (← decNat args[0]!) (← decNat args[1]!) (← decNat args[2]!) (← decNat args[3]!)
        (← decLcTy args[4]!) (← decLcCode args[5]!)
  throwError "splice_lcnf_tflat!: expected LcCode, got{indentExpr w}"

private def decLcDecl (e : Lean.Expr) : MetaM LcDecl := do
  let w ← unfoldLcExpr e
  if w.isAppOfArity ``LcDecl.mk 4 then
    return { name := ← decStr (w.getArg! 0), params := ← decList decLcParam (w.getArg! 1),
             retTy := ← decLcTy (w.getArg! 2), body := ← decLcCode (w.getArg! 3) }
  throwError "splice_lcnf_tflat!: expected LcDecl, got{indentExpr w}"

private def decLcExtern (e : Lean.Expr) : MetaM LcExtern := do
  let w ← unfoldLcExpr e
  if w.isAppOfArity ``LcExtern.mk 3 then
    return { name := ← decStr (w.getArg! 0), params := ← decList decLcTy (w.getArg! 1),
             retTy := ← decLcTy (w.getArg! 2) }
  throwError "splice_lcnf_tflat!: expected LcExtern, got{indentExpr w}"

private def decLcModule (e : Lean.Expr) : MetaM LcModule := do
  let w ← unfoldLcExpr e
  if w.isAppOfArity ``LcModule.mk 5 then
    return { name := ← decStr (w.getArg! 0), roots := ← decList decStr (w.getArg! 1),
             decls := ← decList decLcDecl (w.getArg! 2),
             externs := ← decList decLcExtern (w.getArg! 3), snaps := [] }
  throwError "splice_lcnf_tflat!: expected LcModule, got{indentExpr w}"

@[noinline] private def elabLcnfLowerThm (tfsId : Ident) (lcModT : Term) : CommandElabM Unit := do
  let tfsNm ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo tfsId
  let lcE ← liftTermElabM do
    let e ← Term.elabTerm lcModT (some (Lean.mkConst ``LeanQbe.T.LeanLCNF.LcModule))
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  liftCoreM <| addLowerThm (tfsNm.appendAfter "_lower") lcE (Lean.mkConst tfsNm)

@[noinline] private def elabSpliceLcnfTflat (modId : Ident) (lcModT : Term) :
    CommandElabM Unit := do
  let outNm := (← getCurrNamespace) ++ modId.getId
  let (lcE, lcMod) ← liftTermElabM do
    let e ← Term.elabTerm lcModT (some (Lean.mkConst ``LeanQbe.T.LeanLCNF.LcModule))
    Term.synthesizeSyntheticMVarsNoPostponing
    let lcE ← instantiateMVars e
    return (lcE, ← decLcModule lcE)
  let tfsRaw ← match lowerModuleFast lcMod with
    | .ok tfs => pure tfs
    | .error e => throwError "splice_lcnf_tflat!: {e}"
  let tfs ← match topoSortTFlat tfsRaw with
    | .ok sorted => pure sorted
    | .error e => throwError "splice_lcnf_tflat!: {e}"
  for tf in tfs do
    if !tf.flat.wfCheck (pushTypes tf.as []) [] then
      throwError "splice_lcnf_tflat!: wfCheck failed for {tf.name}"
  let mut fnNames : List Name := []
  let c0TfConst := Lean.mkConst ``LeanQbe.T.Frontend.C0.TFlatFn
  for (tf, i) in tfs.zip (List.range tfs.length) do
    let e ← match spliceTFlatFn tf with
      | .ok e => pure e
      | .error err => throwError "splice_lcnf_tflat!: {err}"
    let nm := outNm ++ Name.mkSimple s!"tf_{i}"
    liftCoreM <| addExposedDecl nm c0TfConst e (forceExpose := true)
    fnNames := fnNames ++ [nm]
  liftCoreM <| addExposedDecl outNm tflatFnListTy (tflatFnListLit fnNames) (forceExpose := true)
  let posIn (xs : List Frontend.C0.TFlatFn) (nm : String) : Nat :=
    (xs.findIdx? (·.name == nm)).getD 0
  let rawNames := tfsRaw.map fun tf => fnNames.getD (posIn tfs tf.name) outNm
  let rawNm := outNm.appendAfter "_raw"
  liftCoreM <| addExposedDecl rawNm tflatFnListTy (tflatFnListLit rawNames) (forceExpose := true)
  liftCoreM <| addLowerThm (outNm.appendAfter "_lower") lcE (Lean.mkConst rawNm)
  liftTermElabM <| addPermThm (outNm.appendAfter "_perm") (tfs.map fun tf => posIn tfsRaw tf.name)
    (Lean.mkConst outNm) (Lean.mkConst rawNm)

public section

/-- Emits the kernel-checked `<tfs>_lower : lowerModule lcMod = .ok <tfs>` for an already spliced
`<tfs> : List TFlatFn` kept in `lowerModule`'s order. -/
elab "lcnf_lower_thm! " tfsId:ident lcModT:term : command =>
  elabLcnfLowerThm tfsId lcModT

/-- Splices `lowerModule lcMod` (topologically sorted callees-first) as kernel `TFlatFn` defs,
with the kernel-checked `<tfs>_lower : lowerModule lcMod = .ok <tfs>_raw` and
`<tfs>_perm : <tfs>.Perm <tfs>_raw`. -/
elab "splice_lcnf_tflat! " modId:ident lcModT:term : command =>
  elabSpliceLcnfTflat modId lcModT

end

/-- Compiled `meta` helper evaluating per-function compiled directive counts `(name, dirs)`. -/
@[noinline] public def evalModuleDirCounts (I : Isa) (lt : LegalTarget) (hintsOf : Fn → I.Hints)
    (raBytes : Nat) (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX maxBound : Nat)
    (fs : List Fn) : Except String (List (Sym × Nat)) := do
  let rec go (acc : List (SigEntry × Nat)) :
      List Fn → Except String (List (Sym × Nat))
    | [] => .ok []
    | f :: rest => do
      let (_, code, b, sig) ← evalOneFn I lt hintsOf raBytes exits nX maxBound acc f
      let tl ← go ((sig, b) :: acc) rest
      .ok ((f.name, code.length) :: tl)
  go ext0 fs

/-- `Lean.Syntax` wrapper around `evalModuleDirCounts` for safe `evalSyntaxConstant` evaluation. -/
@[noinline] public def evalModuleDirCountsSyntax (I : Isa) (lt : LegalTarget)
    (hintsOf : Fn → I.Hints) (raBytes : Nat) (ext0 : List (SigEntry × Nat)) (exits : List Sym)
    (nX maxBound : Nat) (fs : List Fn) : Lean.Syntax :=
  match evalModuleDirCounts I lt hintsOf raBytes ext0 exits nX maxBound fs with
  | .error e => .node .none `err #[.atom .none e]
  | .ok cs =>
    .node .none `ok <| cs.toArray.map fun (nm, d) =>
      .node .none `pair #[.atom .none nm, Syntax.mkNumLit (toString d)]

private partial def markLocalConstsMeta (env : Environment) (todo : List Name)
    (seen : NameSet := {}) : Environment :=
  match todo with
  | [] => env
  | nm :: rest =>
    if seen.contains nm || (env.getModuleIdxFor? nm).isSome then
      markLocalConstsMeta env rest seen
    else
      let seen' := seen.insert nm
      let extra := match env.find? nm with
        | some ci =>
          ci.type.getUsedConstants.toList ++
            (match ci.value? (allowOpaque := true) with
             | some v => v.getUsedConstants.toList
             | none => [])
        | none => []
      let env' := Lean.setDeclMeta (Lean.markMeta env nm) nm
      markLocalConstsMeta env' (extra ++ rest) seen'

private def evalSyntaxExpr (stxExpr : Lean.Expr) : MetaM Lean.Syntax :=
  withoutModifyingEnv do
    let tmpNm ← mkAuxDeclName `_evalDirStats
    let decl := Declaration.defnDecl {
      name := tmpNm, levelParams := [], type := Lean.mkConst ``Lean.Syntax,
      value := stxExpr, hints := .regular 0, safety := .safe }
    addDecl decl
    modifyEnv fun env => markLocalConstsMeta env [tmpNm]
    compileDecl decl
    match Lean.Elab.evalSyntaxConstant (← getEnv) (← getOptions) tmpNm with
    | .ok stx => return stx
    | .error err => throwError "eval_dir_stats!: {err}"

private def decodeDirStatsSyntax (stx : Lean.Syntax) : MetaM (List (Sym × Nat)) := do
  let k := stx.getKind
  let args := stx.getArgs
  if k == `err && args.size == 1 then
    if let .atom _ e := args[0]! then throwError "eval_dir_stats!: {e}"
  if k == `ok then
    return ← args.toList.mapM fun p => do
      let pargs := p.getArgs
      if pargs.size == 2 then
        if let .atom _ nm := pargs[0]! then
          if let some d := pargs[1]!.isNatLit? then
            return (nm, d)
      throwError "eval_dir_stats!: malformed pair syntax"
  throwError "eval_dir_stats!: malformed result syntax"

@[noinline] private def elabEvalDirStats (statsId : Ident) (targT ltT modT extT exitsT : Term) :
    CommandElabM Unit := do
  let outNm := (← getCurrNamespace) ++ statsId.getId
  let counts ← liftTermElabM do
    let targE ← Term.elabTerm targT (some (Lean.mkConst ``LeanQbe.T.Target))
    let ltE ← Term.elabTerm ltT (some (Lean.mkConst ``LeanQbe.T.LegalTarget))
    let modE ← Term.elabTerm modT (some (Lean.mkConst ``LeanQbe.T.Module))
    let sigEntryNatTy :=
      mkApp2 (Lean.mkConst ``Prod [.zero, .zero])
        (Lean.mkConst ``LeanQbe.T.SigEntry) (Lean.mkConst ``Nat)
    let ext0E ← Term.elabTerm extT (some (mkApp (Lean.mkConst ``List [.zero]) sigEntryNatTy))
    let exitsE ← Term.elabTerm exitsT
      (some (mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``LeanQbe.T.Sym)))
    Term.synthesizeSyntheticMVarsNoPostponing
    let isaE := mkApp (Lean.mkConst ``LeanQbe.T.Target.toIsa) (← instantiateMVars targE)
    let hintsE ← elabSpillHintsFn isaE
    let frameE ← mkAppM ``LeanQbe.T.Isa.frame #[isaE]
    let raE ← mkAppM ``LeanQbe.T.FrameIsa.raBytes #[frameE]
    let fnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) (← instantiateMVars modE)
    let callE ← instantiateMVars <| mkAppN (Lean.mkConst ``evalModuleDirCountsSyntax)
      #[isaE, ← instantiateMVars ltE, hintsE, raE, ← instantiateMVars ext0E,
        ← instantiateMVars exitsE, mkNatLit 64, mkNatLit 2048, fnsE]
    decodeDirStatsSyntax (← evalSyntaxExpr callE)
  let pairTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero])
    (Lean.mkConst ``LeanQbe.T.Sym) (Lean.mkConst ``Nat)
  let listPairTy := mkApp (Lean.mkConst ``List [.zero]) pairTy
  liftCoreM <| addExposedDecl outNm listPairTy (Lean.toExpr counts) (forceExpose := true)

public section

/-- Materialize `def statsId : List (Sym × Nat) := [...]` in compiled native C `meta` code. -/
elab "eval_dir_stats! " statsId:ident targT:term:arg ltT:term:arg modT:term:arg
    extT:term:arg exitsT:term:arg : command =>
  elabEvalDirStats statsId targT ltT modT extT exitsT

end

end

end LeanQbe.T.LeanLCNF
