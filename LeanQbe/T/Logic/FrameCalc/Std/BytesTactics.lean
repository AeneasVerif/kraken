module

import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
import LeanQbe.T.Logic.FrameCalc.Std.RecordSupport
import Kraken.SeparationMem
import LeanQbe.T.Logic.Mem
public meta import LeanQbe.T.Logic.FrameCalc.Std.Addr
public meta import LeanQbe.T.Logic.FrameCalc.Std.List
public meta import LeanQbe.T.Logic.FrameCalc.Std.BytesAttr
public meta import Lean.Meta.Sym.Simp

/-!
# `framecalc` Standard Module: `Bytes` Meta Engine (`FrameCalc.Std.BytesTactics`)

Internal `meta` implementation of `bytesView?`, `rewriteFcBytesSym?`, `rewriteWholeSliceSym?`,
`rewriteWholeReplaceSym?`, `targetLen?`, `bytesSliceImpl`, and `bytesMergeImpl`, imported via
`public meta import` by `BytesSyntax` and `Bytes` so compiled IR stays out of non-`meta` closures.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

meta section

namespace FC.Bytes

open Lean Meta Elab Tactic

public def bytesView? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``LeanQbe.T.bytes 2 then some (e.appFn!.appArg!, e.appArg!) else none

-- Compact pure `Expr` / `MessageData` builders (no `mkAppM` or `m!"..."` specializations)
@[noinline] private def argAt (e : Expr) (i : Nat) : Expr := e.getArg! i

@[noinline] private def fcNm (s : String) : Name :=
  Name.str (Name.str (Name.str `LeanQbe "T") "FC") s

@[noinline] private def bwNm (s : String) : Name :=
  Name.str (Name.str (Name.str `LeanQbe "T") "BytesWord") s

@[noinline] private def mkBytes (a xs : Expr) : Expr :=
  mkApp2 (mkConst ``LeanQbe.T.bytes) a xs

@[noinline] private def mkListLen (xs : Expr) : Expr :=
  mkApp2 (mkConst ``List.length [.zero]) (mkConst ``UInt8) xs

@[noinline] private def mkListTake (n xs : Expr) : Expr :=
  mkApp3 (mkConst ``List.take [.zero]) (mkConst ``UInt8) n xs

@[noinline] private def mkListDrop (n xs : Expr) : Expr :=
  mkApp3 (mkConst ``List.drop [.zero]) (mkConst ``UInt8) n xs

@[noinline] private def mkListAppend (a b : Expr) : Expr :=
  let u8 := mkConst ``UInt8
  let lTy := mkApp (mkConst ``List [.zero]) u8
  let inst := mkApp2 (mkConst ``instHAppendOfAppend [.zero]) lTy
    (mkApp (mkConst ``List.instAppend [.zero]) u8)
  mkApp6 (mkConst ``HAppend.hAppend [.zero, .zero, .zero]) lTy lTy lTy inst a b

@[noinline] private def mkNatBin (op hInst inst : Name) (a b : Expr) : Expr :=
  let n := mkConst ``Nat
  mkApp6 (mkConst op [.zero, .zero, .zero]) n n n
    (mkApp2 (mkConst hInst [.zero]) n (mkConst inst)) a b

@[noinline] private def mkNatAdd (a b : Expr) : Expr :=
  mkNatBin ``HAdd.hAdd ``instHAdd ``instAddNat a b

@[noinline] private def mkNatSub (a b : Expr) : Expr :=
  mkNatBin ``HSub.hSub ``instHSub ``instSubNat a b

@[noinline] private def mkNatDiv (a b : Expr) : Expr :=
  mkNatBin ``HDiv.hDiv ``instHDiv ``Nat.instDiv a b

@[noinline] private def mkNatMod (a b : Expr) : Expr :=
  mkNatBin ``HMod.hMod ``instHMod ``Nat.instMod a b

@[noinline] private def mkNatRel (op inst : Name) (a b : Expr) : Expr :=
  mkApp4 (mkConst op [.zero]) (mkConst ``Nat) (mkConst inst) a b

@[noinline] private def mkNatLe (a b : Expr) : Expr := mkNatRel ``LE.le ``instLENat a b

@[noinline] private def mkNatLt (a b : Expr) : Expr := mkNatRel ``LT.lt ``instLTNat a b

@[noinline] private def mkNatEq (a b : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Nat) a b

@[noinline] private def mkListU8Eq (a b : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [.succ .zero]) (mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)) a b

@[noinline] private def mkPropHint (pf ty : Expr) : Expr :=
  mkApp2 (mkConst ``id [.zero]) ty pf

@[noinline] private def mkPow2_64 : Expr :=
  let n := mkConst ``Nat
  let inst := mkApp3 (mkConst ``instHPow [.zero, .zero]) n n
    (mkApp2 (mkConst ``instPowNat [.zero]) n (mkConst ``instNatPowNat))
  mkApp6 (mkConst ``HPow.hPow [.zero, .zero, .zero]) n n n inst (mkNatLit 2) (mkNatLit 64)

@[noinline] private def mkBv64Add (a b : Expr) : Expr :=
  let w := mkNatLit 64
  let bv := mkApp (mkConst ``BitVec) w
  let inst := mkApp2 (mkConst ``instHAdd [.zero]) bv (mkApp (mkConst ``BitVec.instAdd) w)
  mkApp6 (mkConst ``HAdd.hAdd [.zero, .zero, .zero]) bv bv bv inst a b

@[noinline] private def mkBvZero (wLit : Expr) : Expr :=
  let z := mkRawNatLit 0
  mkApp3 (mkConst ``OfNat.ofNat [.zero]) (mkApp (mkConst ``BitVec) wLit) z
    (mkApp2 (mkConst ``BitVec.instOfNat) wLit z)

@[noinline] private def msg1 (a : String) (e : Expr) (b : String := "") : MessageData :=
  let m := MessageData.ofFormat a ++ MessageData.ofExpr e
  if b.isEmpty then m else m ++ MessageData.ofFormat b

@[noinline] private def msg2 (a : String) (e1 : Expr) (b : String) (e2 : Expr)
    (c : String := "") : MessageData :=
  let m := MessageData.ofFormat a ++ MessageData.ofExpr e1 ++
    MessageData.ofFormat b ++ MessageData.ofExpr e2
  if c.isEmpty then m else m ++ MessageData.ofFormat c

@[noinline] private def msg3 (a : String) (e1 : Expr) (b : String) (e2 : Expr)
    (c : String) (e3 : Expr) : MessageData :=
  MessageData.ofFormat a ++ MessageData.ofExpr e1 ++ MessageData.ofFormat b ++
    MessageData.ofExpr e2 ++ MessageData.ofFormat c ++ MessageData.ofExpr e3

@[noinline] private def instM (e : Expr) : MetaM Expr := do
  if !e.hasMVar then return e
  modifyGet fun s =>
    let (r, mctx) := Lean.instantiateMVarsCore s.mctx e
    (r, { s with mctx })

@[noinline] private def isDefEqNewDepth (a b : Expr) : MetaM Bool :=
  withNewMCtxDepth (isDefEq a b)

@[noinline] private def mkCongr2 (f a b : Expr) (ha? hb? : Option Expr) : MetaM (Option Expr) := do
  match ha?, hb? with
  | none, none => return none
  | some ha, none => return some (← mkCongrFun (← mkCongrArg f ha) b)
  | none, some hb => return some (← mkCongrArg (mkApp f a) hb)
  | some ha, some hb => return some (← mkCongr (← mkCongrArg f ha) hb)

@[noinline] private def mkTransOpt (h1? h2? : Option Expr) : MetaM (Option Expr) := do
  match h1?, h2? with
  | some h1, some h2 => return some (← mkEqTrans h1 h2)
  | some h1, none => return some h1
  | none, some h2 => return some h2
  | none, none => return none

@[noinline] private def inferEqRhs? (eq : Expr) : MetaM (Option Expr) := do
  let some (_, _, rhs) := (← inferType eq).eq? | return none
  return some rhs

@[noinline] private def inferEqLhsRhs? (eq : Expr) : MetaM (Option (Expr × Expr)) := do
  let some (_, lhs, rhs) := (← inferType eq).eq? | return none
  return some (lhs, rhs)

private def scalarToBytesLen? (bs : Expr) : Option (Nat × Expr) :=
  if bs.isAppOfArity ``UInt64.toBytes 1 then
    some (8, mkApp (mkConst ``UInt64.toBytes_length) bs.appArg!)
  else if bs.isAppOfArity ``UInt32.toBytes 1 then
    some (4, mkApp (mkConst ``UInt32.toBytes_length) bs.appArg!)
  else if bs.isAppOfArity ``UInt16.toBytes 1 then
    some (2, mkApp (mkConst ``UInt16.toBytes_length) bs.appArg!)
  else if bs.isAppOfArity ``UInt8.toBytes 1 then
    some (1, mkApp (mkConst ``UInt8.toBytes_length) bs.appArg!)
  else none

/-- O(1) `Nat` folder for slice/replace index & length arguments (`Nat` literals, `HAdd` of foldable
args, and `List.length` of `Int.toBytes` / `UInt*.toBytes` / `<S>.toBytes`). Never traverses `xs`
or `ys'`. Returns `(val, pf?)` where `pf? = none` iff `e` is already defEq to `mkNatLit val`. -/
private def foldNatArgGo : Nat → Expr → MetaM (Option (Nat × Option Expr))
  | 0, _ => return none
  | fuel + 1, e => do
    if let some n := FC.natLit? e then
      return some (n, none)
    if e.isAppOfArity ``HAdd.hAdd 6 && (argAt e 0).isConstOf ``Nat &&
        (argAt e 1).isConstOf ``Nat && (argAt e 2).isConstOf ``Nat then
      let a := argAt e 4
      let b := argAt e 5
      let some (na, ha?) ← foldNatArgGo fuel a | return none
      let some (nb, hb?) ← foldNatArgGo fuel b | return none
      return some (na + nb, ← mkCongr2 e.appFn!.appFn! a b ha? hb?)
    if e.isAppOfArity ``List.length 2 then
      let bs := e.appArg!
      if bs.isAppOfArity ``Int.toBytes 2 then
        let k := argAt bs 0
        let some (nk, hk?) ← foldNatArgGo fuel k | return none
        let h1 := mkApp2 (mkConst ``Int.toBytes_length) k (argAt bs 1)
        let pf ← match hk? with
          | none => pure h1
          | some hk => mkEqTrans h1 hk
        return some (nk, some pf)
      if let some (sz, pf) := scalarToBytesLen? bs then
        return some (sz, some pf)
      if bs.isAppOfArity ``LeanQbe.T.FC.c0ArrToBytes 4 then
        let elemFn := argAt bs 2
        if elemFn.isAppOfArity ``LeanQbe.T.FC.c0ScalarToBytes 2 then
          let bE := argAt elemFn 0
          let wE := argAt elemFn 1
          let nE := argAt bs 1
          if let (some b, some n) := (FC.natLit? bE, FC.natLit? nE) then
            let sz := b * n
            let rawPf := mkApp4 (mkConst ``LeanQbe.T.FC.c0ArrToBytes_bits_length)
              bE wE nE (argAt bs 3)
            return some (sz, some (mkPropHint rawPf (mkNatEq e (mkNatLit sz))))
      if bs.isApp && bs.appFn!.isConst then
        let fnName := bs.appFn!.constName!
        let lenThm := fnName.appendAfter "_length"
        if let some ci := (← getEnv).find? lenThm then
          if ci.levelParams.isEmpty then
            if let .forallE _ dom body _ := ci.type then
              if let some (_, lhs, rhs) := body.eq? then
                if lhs.isAppOfArity ``List.length 2 &&
                    lhs.appArg!.isAppOfArity fnName 1 &&
                    lhs.appArg!.appArg! == mkBVar 0 then
                  if let some sz := FC.natLit? rhs then
                    if ← isDefEqNewDepth (← inferType bs.appArg!) dom then
                      let pf := mkApp (mkConst lenThm) bs.appArg!
                      if ← isDefEqNewDepth (← inferType pf) (mkNatEq e (mkNatLit sz)) then
                        return some (sz, some pf)
    return none

/-- Fold a `List.take n l` or `List.drop n l` argument `n` in O(1), returning `(e', pf?)`. -/
private def foldTakeDropNat (e : Expr) : MetaM (Expr × Option Expr) := do
  unless e.isAppOfArity ``List.take 3 || e.isAppOfArity ``List.drop 3 do return (e, none)
  let n := argAt e 1
  let l := argAt e 2
  let some (k, hn?) ← foldNatArgGo 64 n | return (e, none)
  let lit := mkNatLit k
  if n == lit then return (e, none)
  let fn2 := e.appFn!.appFn!
  let pf? ← match hn? with
    | none => pure none
    | some hn => pure (some (← mkCongrFun (← mkCongrArg fn2 hn) l))
  return (mkApp2 fn2 lit l, pf?)

/-- Fold only the outer 2-3 `take`/`drop`/`++` spine `Nat` index/length arguments in O(1),
never traversing `xs` or `ys'`. -/
private def foldSpineNat? (e : Expr) : MetaM (Expr × Option Expr) := do
  if e.isAppOfArity ``List.take 3 then
    let (l', hl?) ← foldTakeDropNat (argAt e 2)
    let hMid? ← match hl? with
      | some hl => pure (some (← mkCongrArg e.appFn! hl))
      | none => pure none
    let (e', hOut?) ← foldTakeDropNat (mkApp e.appFn! l')
    return (e', ← mkTransOpt hMid? hOut?)
  if e.isAppOfArity ``HAppend.hAppend 6 then
    let f := e.appFn!.appFn!
    let lhs := argAt e 4
    let rhs := argAt e 5
    let (lhs', hl?) ← do
      if lhs.isAppOfArity ``HAppend.hAppend 6 then
        let pre := argAt lhs 4
        let (pre', hp?) ← foldTakeDropNat pre
        if pre' == pre then pure (lhs, none)
        else
          let suf := argAt lhs 5
          let lf := lhs.appFn!.appFn!
          let hl? ← match hp? with
            | some hp => pure (some (← mkCongrFun (← mkCongrArg lf hp) suf))
            | none => pure none
          pure (mkApp2 lf pre' suf, hl?)
      else pure (lhs, none)
    let (rhs', hr?) ← foldTakeDropNat rhs
    if lhs' == lhs && rhs' == rhs then return (e, none)
    return (mkApp2 f lhs' rhs', ← mkCongr2 f lhs rhs hl? hr?)
  return (e, none)

/-- True if an outer `take`/`drop`/`++` spine expression has only ground `Nat` literal indices
(as required by all `@[fc_bytes]` rules); returns `true` for `wholeSlice`/`wholeReplace`. -/
private def hasGroundSpineIndices (e : Expr) : Bool :=
  if e.isAppOfArity ``List.take 3 then
    (FC.natLit? (argAt e 1)).isSome &&
      let inner := argAt e 2
      if inner.isAppOfArity ``List.drop 3 then (FC.natLit? (argAt inner 1)).isSome else true
  else if e.isAppOfArity ``HAppend.hAppend 6 then
    let lhs := argAt e 4
    let rhs := argAt e 5
    let rhsOk := !rhs.isAppOfArity ``List.drop 3 || (FC.natLit? (argAt rhs 1)).isSome
    let lhsOk :=
      if lhs.isAppOfArity ``HAppend.hAppend 6 then
        let pre := argAt lhs 4
        !pre.isAppOfArity ``List.take 3 || (FC.natLit? (argAt pre 1)).isSome
      else true
    lhsOk && rhsOk
  else true

/-- Normalize `Int.toBytes k z` (for `k ∈ {1, 2, 4, 8}` when `z` is not already
`BitVec.toInt (8 * k) _`, e.g. concrete `Int` literals produced by `normMemSym` evaluating
`(1#64).toInt` to `1`) to `Int.toBytes k (BitVec.toInt v)` with an O(1) kernel proof so
`@[fc_bytes]` replace rules match without falling back to `take ++ ... ++ drop`. -/
private def normIntToBytes? (e : Expr) : Option (Expr × Expr) :=
  if !e.isAppOfArity ``Int.toBytes 2 then none
  else
    let kExpr := argAt e 0
    match FC.natLit? kExpr with
    | none => none
    | some k =>
      let kw? := match k with
        | 1 => some (8, "1") | 2 => some (16, "2")
        | 4 => some (32, "4") | 8 => some (64, "8") | _ => none
      match kw? with
      | none => none
      | some (w, sK) =>
        let z := argAt e 1
        if z.isAppOfArity ``BitVec.toInt 2 && FC.natLit? (argAt z 0) == some w then none
        else
          let kLit := mkNatLit k
          let wLit := mkNatLit w
          let pfx := "int_toBytes_" ++ sK
          let (bvExpr, rawPf) :=
            if z.isAppOfArity ``Int.ofNat 1 then
              let n := z.appArg!
              (mkApp2 (mkConst ``BitVec.ofNat) wLit n,
               mkApp (mkConst (fcNm (pfx ++ "_intOfNat_eq"))) n)
            else if z.isAppOfArity ``OfNat.ofNat 3 && (argAt z 0).isConstOf ``Int &&
                (argAt z 2).isAppOfArity ``instOfNat 1 && (argAt z 2).appArg! == argAt z 1 then
              let n := argAt z 1
              (mkApp2 (mkConst ``BitVec.ofNat) wLit n,
               mkApp (mkConst (fcNm (pfx ++ "_ofNat_eq"))) n)
            else
              (mkApp2 (mkConst ``BitVec.ofInt) wLit z,
               mkApp (mkConst (fcNm (pfx ++ "_eq_bv_toInt"))) z)
          let rhs := mkApp2 (mkConst ``Int.toBytes) kLit
            (mkApp2 (mkConst ``BitVec.toInt) wLit bvExpr)
          let pf := if kExpr == kLit then rawPf else mkPropHint rawPf (mkListU8Eq e rhs)
          some (rhs, pf)

/-- Normalize the replaced slice `ys'` inside an outer replace expression (`(pre ++ ys') ++ suf`,
`ys' ++ suf`, or `wholeReplace xs ys'`) via `normIntToBytes?` in O(1), returning `(e', pf?)`. -/
private def normReplaceSlice? (e : Expr) : MetaM (Expr × Option Expr) := do
  if e.isAppOfArity ``LeanQbe.T.FC.wholeReplace 2 then
    if let some (ys'', hys) := normIntToBytes? e.appArg! then
      return (mkApp e.appFn! ys'', some (← mkCongrArg e.appFn! hys))
    return (e, none)
  if e.isAppOfArity ``HAppend.hAppend 6 then
    let f := e.appFn!.appFn!
    let lhs := argAt e 4
    let suf := argAt e 5
    if lhs.isAppOfArity ``HAppend.hAppend 6 then
      let lf := lhs.appFn!.appFn!
      let pre := argAt lhs 4
      if let some (ys'', hys) := normIntToBytes? (argAt lhs 5) then
        let hl ← mkCongrArg (mkApp lf pre) hys
        return (mkApp2 f (mkApp2 lf pre ys'') suf, some (← mkCongrFun (← mkCongrArg f hl) suf))
    else if let some (ys'', hys) := normIntToBytes? lhs then
      return (mkApp2 f ys'' suf, some (← mkCongrFun (← mkCongrArg f hys) suf))
  return (e, none)

/-- Proof-producing reduction of record projection chains inside a carved slice `mid`
(`Int.toBytes k (BitVec.toInt <proj>)` or `<S>.toBytes <proj>`). Used only when a carved slice
flows into a caller-visible stand-in (e.g. `kframe` loads), never on stores. -/
private def reduceMidProjProof? (mid : Expr) : MetaM (Option (Expr × Expr)) := do
  if mid.isAppOfArity ``Int.toBytes 2 then
    let vInt := argAt mid 1
    if vInt.isAppOfArity ``BitVec.toInt 2 then
      if let some (val', hv) ← FC.reduceRecordProjChainProof? (argAt vInt 1)
          (unfoldAfterStep := true) then
        let hToB ← mkCongrArg mid.appFn! (← mkCongrArg vInt.appFn! hv)
        return some (mkApp mid.appFn! (mkApp vInt.appFn! val'), hToB)
    return none
  if mid.isApp && mid.appFn!.isConst then
    if let some (val', hv) ← FC.reduceRecordProjChainProof? mid.appArg!
        (unfoldAfterStep := true) then
      return some (mkApp mid.appFn! val', ← mkCongrArg mid.appFn! hv)
  return none

private def isExcludedFcBytesHead (n : Name) : Bool :=
  n == ``List.cons || n == ``List.nil || n == ``List.take ||
  n == ``List.drop || n == ``List.replicate || n == ``List.set ||
  n == ``HAppend.hAppend || n == ``List.append ||
  n == ``Int.toBytes || n == ``UInt64.toBytes ||
  n == ``UInt32.toBytes || n == ``UInt16.toBytes || n == ``UInt8.toBytes

/-- Rewrite a slice or replace expression over `xs` using registered `@[fc_bytes]` theorems in
`SymM`. Returns `none` immediately if `xs` is a list/scalar bytes constructor, no `@[fc_bytes]`
theorems are registered, or outer `take`/`drop` indices are non-ground (computed offsets). Folds
only outer spine `Nat` index/length arguments in O(1) (never traversing `xs` or `ys'`),
normalizes ground `Int` literals in replaced slices to `BitVec.toInt`, and applies a single
root-level `Sym.Simp.Theorems.rewrite`. Does NOT reduce struct projection chains here (so stores
do O(1) work with zero wasted projection reduction; loads and `solverProve?` reduce projections
via proof-producing `FC.reduceRecordProjChainProof?`). -/
public def rewriteFcBytesSym? (xs e : Expr) : Sym.SymM (Option (Expr × Expr)) := do
  let fn := xs.getAppFn
  unless fn.isConst do return none
  if isExcludedFcBytesHead fn.constName! then return none
  let thms ← fcBytesExt.getTheorems
  if thms.isEmpty then return none
  let (e1, pf1?) ← foldSpineNat? e
  unless hasGroundSpineIndices e1 do return none
  let (e2, pfNorm?) ← normReplaceSlice? e1
  let e2 ← Sym.shareCommonWithoutChecks (← Sym.foldProjs e2)
  let res ← Sym.Simp.SimpM.run' (thms.rewrite (d := Sym.Simp.dischargeNone) e2)
  let .step rExpr pf2 _ _ := res | return none
  let pf ← match ← mkTransOpt pf1? pfNorm? with
    | some p12 => mkEqTrans p12 pf2
    | none => pure pf2
  return some (rExpr, pf)

private def rewriteWholeSliceGo :
    Nat → Expr → Expr → Option Expr → Sym.SymM (Option (Expr × Expr))
  | 0, _, cur, pf? => return pf?.map (cur, ·)
  | fuel + 1, wholeSliceC, cur, pf? => do
    let some (next, stepPf) ← rewriteFcBytesSym? cur (mkApp wholeSliceC cur)
      | return pf?.map (cur, ·)
    let stepPf := mkPropHint stepPf (mkListU8Eq cur next)
    let pf' ← mkTransOpt pf? (some stepPf)
    rewriteWholeSliceGo fuel wholeSliceC next pf'

/-- Rewrite a whole-buffer 1-field unpadded struct `xs` via `@[fc_bytes]` `wholeSlice` rules in
`SymM`, peeling nested 1-field wrappers (up to 8 levels) to the underlying scalar bytes expr. -/
public def rewriteWholeSliceSym? (xs : Expr) : Sym.SymM (Option (Expr × Expr)) :=
  rewriteWholeSliceGo 8 (mkConst ``LeanQbe.T.FC.wholeSlice) xs none

/-- Rewrite a whole-buffer 1-field unpadded struct store `(xs, newBs)` via `@[fc_bytes]`
`wholeReplace` rules in `SymM`. -/
public def rewriteWholeReplaceSym? (xs newBs : Expr) : Sym.SymM (Option (Expr × Expr)) := do
  let e := mkApp2 (mkConst ``LeanQbe.T.FC.wholeReplace) xs newBs
  let some (res, pf) ← rewriteFcBytesSym? xs e | return none
  return some (res, mkPropHint pf (mkListU8Eq newBs res))

private def findPendingLenGo (ys : Expr) (tys : Array Expr) : Nat → Nat → Option Expr
  | 0, _ => none
  | rem + 1, i =>
    if h : i < tys.size then
      match tys[i].eq? with
      | some (_, l, r) =>
        if l.isAppOfArity ``List.length 2 && l.appArg! == ys then some r
        else if r.isAppOfArity ``List.length 2 && r.appArg! == ys then some l
        else findPendingLenGo ys tys rem (i + 1)
      | none => findPendingLenGo ys tys rem (i + 1)
    else none

/-- The length a target slice asks for: its own length, or a coupled pending goal. -/
public def targetLen? (ys : Expr) : FC.GrindContextM (Option Expr) := do
  let ys ← instM ys
  unless ys.hasExprMVar do return some (mkListLen ys)
  if ys.isMVar then
    let tys ← FC.pendingMentioning ys
    return findPendingLenGo ys tys tys.size 0
  if let some (n, _) ← FC.evalNatViaEGraph? (mkListLen ys) then
    return some (mkNatLit n)
  return none

-- 1-arg `BaseIO` monad compression: packs 9 `GrindContextM` args + `errRef` into a tuple alias.
private abbrev GEnv :=
  IO.Ref FC.FrameState × Elab.Tactic.Grind.Context × IO.Ref Elab.Tactic.Grind.State ×
  Elab.Term.Context × IO.Ref Elab.Term.State × Meta.Context × IO.Ref Meta.State ×
  Core.Context × IO.Ref Core.State × IO.Ref (Option Exception)

private abbrev GFast := ReaderT GEnv BaseIO

@[inline] private def gFsRef (e : GEnv) := e.1
@[inline] private def gMCtx (e : GEnv) := e.2.2.2.2.2.1
@[inline] private def gMSt (e : GEnv) := e.2.2.2.2.2.2.1
@[inline] private def gCCtx (e : GEnv) := e.2.2.2.2.2.2.2.1
@[inline] private def gCSt (e : GEnv) := e.2.2.2.2.2.2.2.2.1
@[inline] private def gErrRef (e : GEnv) := e.2.2.2.2.2.2.2.2.2

@[noinline, nospecialize] private def runGFast {α : Type} (k : GFast α) : FC.GrindContextM α :=
  fun fsRef gCtx gSt tCtx tSt mCtx mSt cCtx cSt => do
    let errRef ← IO.mkRef (none : Option Exception)
    let r ← k (fsRef, gCtx, gSt, tCtx, tSt, mCtx, mSt, cCtx, cSt, errRef)
    if let some ex ← errRef.get then throw ex
    return r

@[noinline, nospecialize] private def liftG {α : Type} [Inhabited α]
    (act : FC.GrindContextM α) : GFast α := fun e => do
  if (← (gErrRef e).get).isSome then return default
  match ← (act e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1
      e.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.1).toBaseIO with
  | .ok a => return a
  | .error ex => (gErrRef e).set (some ex); return default

@[noinline, nospecialize] private def liftM {α : Type} [Inhabited α] (act : MetaM α) : GFast α :=
  fun e => do
    if (← (gErrRef e).get).isSome then return default
    match ← (act (gMCtx e) (gMSt e) (gCCtx e) (gCSt e)).toBaseIO with
    | .ok a => return a
    | .error ex => (gErrRef e).set (some ex); return default

@[noinline] private def instG (x : Expr) : GFast Expr := fun e => do
  if !x.hasMVar then return x
  let ms ← (gMSt e).get
  let (r, mctx) := Lean.instantiateMVarsCore ms.mctx x
  (gMSt e).set { ms with mctx }
  return r

@[noinline] private def assignG (id : MVarId) (val : Expr) : GFast Unit := fun e => do
  if (← (gErrRef e).get).isSome then return ()
  let ms ← (gMSt e).get
  (gMSt e).set { ms with mctx := Lean.assignExp ms.mctx id val }

@[noinline] private def dischargeG (prop : Expr) : GFast (Option Expr) := liftG (FC.discharge? prop)
@[noinline] private def evalNatG (x : Expr) : GFast (Option (Nat × Option Expr)) :=
  liftG (FC.evalNatViaEGraph? x)
@[noinline] private def proveArgEqG (a b : Expr) : GFast Bool :=
  liftG (do return (← FC.proveArgEq? a b).isSome)
@[noinline] private def mayEqG (a b : Expr) : GFast Bool := liftG (FC.withCtx (FC.Addr.mayEq a b))
@[noinline] private def newPureG (prop : Expr) : GFast Expr := liftG (FC.newPure prop)
@[noinline] private def inferEqRhsG (eq : Expr) : GFast (Option Expr) := liftM (inferEqRhs? eq)
@[noinline] private def mkBytesCongrG (b hRaw : Expr) (rev : Bool) : GFast Expr :=
  liftM do
    let hEq ← if rev then mkEqSymm hRaw else pure hRaw
    mkCongrArg (mkApp (mkConst ``LeanQbe.T.bytes) b) hEq

private def collectAppendCandsGo (decls : PersistentArray (Option LocalDecl)) (xs : Expr) :
    Nat → Nat → Array (Expr × Expr × Expr × Bool) → GFast (Array (Expr × Expr × Expr × Bool))
  | 0, _, acc => return acc
  | rem + 1, i, acc => do
    if h : i < decls.size then
      let acc ← match decls[i] with
        | none => pure acc
        | some d =>
          if d.isImplementationDetail then pure acc
          else do
            let ty ← instG d.type
            if ty.hasExprMVar then pure acc
            else match ty.eq? with
              | some (_, l, r) =>
                if l == xs then
                  match FC.listAppendView? r with
                  | some (sL, sR) => pure (acc.push (sL, sR, d.toExpr, false))
                  | none => pure acc
                else if r == xs then
                  match FC.listAppendView? l with
                  | some (sL, sR) => pure (acc.push (sL, sR, d.toExpr, true))
                  | none => pure acc
                else pure acc
              | none => pure acc
      collectAppendCandsGo decls xs rem (i + 1) acc
    else return acc

private def lenMatchesG (sPart tPart : Expr) : GFast Bool := do
  let some tLen ← liftG (targetLen? tPart) | return true
  return (← dischargeG (mkNatEq (mkListLen sPart) tLen)).isSome

private def findAppendCandGo (b tLhs tRhs : Expr)
    (cands : Array (Expr × Expr × Expr × Bool)) : Nat → Nat → GFast (Option Expr)
  | 0, _ => return none
  | rem + 1, i => do
    if h : i < cands.size then
      let (sLhs, sRhs, hRaw, rev) := cands[i]
      let relevant ←
        if !tLhs.hasExprMVar then
          if sLhs == tLhs then pure true else proveArgEqG sLhs tLhs
        else if !tRhs.hasExprMVar then
          if sRhs == tRhs then pure true else proveArgEqG sRhs tRhs
        else if sRhs.isAppOfArity ``List.drop 3 then pure false
        else if ← lenMatchesG sLhs tLhs then lenMatchesG sRhs tRhs else pure false
      if relevant then return some (← mkBytesCongrG b hRaw rev)
      findAppendCandGo b tLhs tRhs cands rem (i + 1)
    else return none

private def expandSrcAppendFromLCtx? (b xs a tLhs tRhs : Expr) : GFast (Option Expr) := do
  let decls := (gMCtx (← read)).lctx.decls
  let cands ← collectAppendCandsGo decls xs decls.size 0 #[]
  if cands.isEmpty then return none
  if b != a then
    unless ← mayEqG b a do return none
    unless ← proveArgEqG b a do return none
  findAppendCandGo b tLhs tRhs cands cands.size 0

private def findPrefixCandGo (b ys : Expr) (cands : Array (Expr × Expr × Expr × Bool)) :
    Nat → Nat → GFast (Option Expr)
  | 0, _ => return none
  | rem + 1, i => do
    if h : i < cands.size then
      let (sLhs, _, hRaw, rev) := cands[i]
      if sLhs == ys then return some (← mkBytesCongrG b hRaw rev)
      if ← proveArgEqG sLhs ys then return some (← mkBytesCongrG b hRaw rev)
      findPrefixCandGo b ys cands rem (i + 1)
    else return none

private def expandSrcAppendPrefixFromLCtx? (b xs ys : Expr) : GFast (Option Expr) := do
  let decls := (gMCtx (← read)).lctx.decls
  let cands ← collectAppendCandsGo decls xs decls.size 0 #[]
  if cands.isEmpty then return none
  findPrefixCandGo b ys cands cands.size 0

private def wordsToBytesKind? (xs0 : Expr) (k : Nat) : Option (Expr × String × Bool) :=
  if k == 4 && xs0.isAppOfArity (bwNm "wordsToBytes32") 1 then
    some (xs0.appArg!, "32", false)
  else if k == 4 && xs0.isAppOfArity (bwNm "wordsToBytes32BE") 1 then
    some (xs0.appArg!, "32", true)
  else if k == 8 && xs0.isAppOfArity (bwNm "wordsToBytes64") 1 then
    some (xs0.appArg!, "64", false)
  else if k == 8 && xs0.isAppOfArity (bwNm "wordsToBytes64BE") 1 then
    some (xs0.appArg!, "64", true)
  else none

/-- Try rewriting a `wordsToBytes{32,64}{,BE} ws` slice (`take k` or `(drop off).take k`) to
`u{32,64}ToBytes{LE,BE} (ws.getD idx 0)`. -/
private def tryRewriteWordsToBytesSlice? (xs off len p1 : Expr) (isZero : Bool) :
    GFast (Option (Expr × Expr × Option Expr)) := do
  let env := (← (gCSt (← read)).get).env
  unless env.contains (bwNm "wordsToBytes32_slice_eq") do return none
  let some k := FC.natLit? len | return none
  let some (ws, wStr, isBE) := wordsToBytesKind? xs.consumeMData k | return none
  let wLit := mkNatLit (8 * k)
  let bvTy := mkApp (mkConst ``BitVec) wLit
  let zeroBv := mkBvZero wLit
  let pfx := "wordsToBytes" ++ wStr ++ (if isBE then "BE" else "")
  let encFn := bwNm ("u" ++ wStr ++ "ToBytes" ++ (if isBE then "BE" else "LE"))
  if isZero then
    let elem := mkApp4 (mkConst ``List.getD [.zero]) bvTy ws (mkNatLit 0) zeroBv
    return some (mkApp (mkConst encFn) elem, mkApp2 (mkConst (bwNm (pfx ++ "_prefix_eq"))) ws p1,
      none)
  let some pMod ← dischargeG (mkNatEq (mkNatMod off (mkNatLit k)) (mkNatLit 0)) | return none
  let elem := mkApp4 (mkConst ``List.getD [.zero]) bvTy ws (mkNatDiv off (mkNatLit k)) zeroBv
  let hmid := mkApp4 (mkConst (bwNm (pfx ++ "_slice_eq"))) ws off pMod p1
  return some (mkApp (mkConst encFn) elem, hmid, some pMod)

/-- Pure rewrite for `wordsToBytes{32,64}{,BE}` or raw `bytes` multi-byte store replacement. -/
private def tryRewriteBytesWordReplace? (env : Environment) (xs ys' off len p1 : Expr)
    (isZero useBytesWord : Bool) (pMod? : Option Expr) : Option (Expr × Expr) :=
  if !env.contains (bwNm "replace_toBytes4_eq_writeU32LE") then none
  else
    let ys0 := ys'.consumeMData
    if !ys0.isAppOfArity ``Int.toBytes 2 then none
    else match FC.natLit? (argAt ys0 0) with
    | none => none
    | some k =>
      if FC.natLit? len != some k then none
      else
        let vInt := (argAt ys0 1).consumeMData
        if !vInt.isAppOfArity ``BitVec.toInt 2 then none
        else match FC.natLit? (argAt vInt 0) with
        | none => none
        | some w =>
          if w != 8 * k then none
          else
            let v := argAt vInt 1
            let xs0 := xs.consumeMData
            let wbRes? := match wordsToBytesKind? xs0 k with
              | none => none
              | some (ws, wStr, isBE) =>
                let vStored := if isBE then mkApp (mkConst (bwNm ("bswap" ++ wStr))) v else v
                let bvTy := mkApp (mkConst ``BitVec) (mkNatLit w)
                let pfx := "wordsToBytes" ++ wStr ++ (if isBE then "BE" else "")
                if isZero then
                  let res := mkApp xs0.appFn!
                    (mkApp4 (mkConst ``List.set [.zero]) bvTy ws (mkNatLit 0) vStored)
                  some (res, mkApp3 (mkConst (bwNm (pfx ++ "_prefix_replace_eq"))) ws v p1)
                else match pMod? with
                  | none => none
                  | some pMod =>
                    let idx := mkNatDiv off (mkNatLit k)
                    let res := mkApp xs0.appFn!
                      (mkApp4 (mkConst ``List.set [.zero]) bvTy ws idx vStored)
                    some (res, mkApp5 (mkConst (bwNm (pfx ++ "_replace_eq"))) ws off v pMod p1)
            match wbRes? with
            | some r => some r
            | none =>
              if !useBytesWord then none
              else if k == 1 then
                let u8Val := mkApp (mkConst ``UInt8.ofBitVec) v
                if isZero then
                  let res := mkApp4 (mkConst ``List.set [.zero]) (mkConst ``UInt8) xs
                    (mkNatLit 0) u8Val
                  some (res, mkApp3 (mkConst (bwNm "prefix_toBytes1_eq_set")) xs v p1)
                else
                  let res := mkApp4 (mkConst ``List.set [.zero]) (mkConst ``UInt8) xs off u8Val
                  some (res, mkApp4 (mkConst (bwNm "replace_toBytes1_eq_set")) xs off v p1)
              else
                let kw? := match k with
                  | 2 => some ("2", "16") | 4 => some ("4", "32")
                  | 8 => some ("8", "64") | _ => none
                match kw? with
                | none => none
                | some (kStr, wStr) =>
                  let v0 := v.consumeMData
                  let (fnNm, midStr, argV) :=
                    if v0.isAppOfArity (bwNm ("bswap" ++ wStr)) 1 then
                      (bwNm ("writeU" ++ wStr ++ "BE"),
                       "_bswap" ++ wStr ++ "_eq_writeU" ++ wStr ++ "BE", v0.appArg!)
                    else if v0.isAppOfArity `LeanQbe.T.bswapBits 2 then
                      (bwNm ("writeU" ++ wStr ++ "BE"),
                       "_bswapBits_eq_writeU" ++ wStr ++ "BE", v0.appArg!)
                    else
                      (bwNm ("writeU" ++ wStr ++ "LE"), "_eq_writeU" ++ wStr ++ "LE", v)
                  let tail := "_toBytes" ++ kStr ++ midStr
                  if isZero then
                    some (mkApp3 (mkConst fnNm) xs (mkNatLit 0) argV,
                      mkApp3 (mkConst (bwNm ("prefix" ++ tail))) xs argV p1)
                  else
                    some (mkApp3 (mkConst fnNm) xs off argV,
                      mkApp4 (mkConst (bwNm ("replace" ++ tail))) xs off argV p1)

-- Shared address-offset resolver: returns `(isZero, off, blockedMsg?)` (`none` = noProgress).
private def resolveAddrOffset? (b a : Expr) (rejectBvToNat : Bool) :
    GFast (Option (Bool × Expr × Option MessageData)) := do
  let opts := (gCCtx (← read)).options
  if b == a then return some (true, mkNatLit 0, none)
  if FC.framecalc.canonAddr.get opts then
    match ← liftG (do (← FC.Addr.canonFocusIndexHookRef.get) b a 1) with
    | .winner k _ => return some (FC.natLit? k == some 0, k, none)
    | .blocked _ msg => return some (false, mkNatLit 0, some msg)
    | .notCandidate =>
      unless ← mayEqG b a do return none
      if ← proveArgEqG b a then return some (true, mkNatLit 0, none)
      return none
  match ← liftG (FC.Addr.offsetChecked? b a) with
  | some off =>
    if FC.natLit? off == some 0 then return some (true, off, none)
    if rejectBvToNat && off.isAppOfArity ``BitVec.toNat 2 then
      if ← proveArgEqG b a then return some (true, mkNatLit 0, none)
      return none
    return some (false, off, none)
  | none =>
    unless ← mayEqG b a do return none
    if ← proveArgEqG b a then return some (true, mkNatLit 0, none)
    return none

@[noinline] private def mkAppendFold (memTy b sLhs sRhs len hl p2 : Expr) : FC.Fold :=
  fun outs => do
    if h : outs.size = 2 then
      let some (_, zs) := bytesView? (outs[0]'(h ▸ Nat.zero_lt_succ 1)) | return none
      let some (_, sufBs) := bytesView? (outs[1]'(h ▸ Nat.lt_succ_self 1)) | return none
      unless sufBs == sRhs do return none
      let hz ← mkFreshExprMVar (mkNatEq (mkListLen zs) len)
      let eq := mkAppN (mkConst ``LeanQbe.T.FC.bytes_append_replace)
        #[b, sLhs, sRhs, zs, len, hl, hz, p2]
      let some (lhs, rhs) ← inferEqLhsRhs? eq | return none
      return some (lhs, ← FC.eqImp memTy rhs eq, #[hz])
    return none

@[noinline] private def mkSliceFold (memTy b xs off len p1 p2 : Expr)
    (isZero useBytesWord : Bool) (pModSaved : Option Expr) : FC.Fold :=
  fun outs => do
    let (ys', repE) ←
      if isZero then
        if h : outs.size = 2 then
          let some (_, ys') := bytesView? (outs[0]'(h ▸ Nat.zero_lt_succ 1)) | return none
          let some (_, sufBs) := bytesView? (outs[1]'(h ▸ Nat.lt_succ_self 1)) | return none
          let dropE := mkListDrop len xs
          unless sufBs == dropE do return none
          pure (ys', mkListAppend ys' dropE)
        else return none
      else
        if h : outs.size = 3 then
          let some (_, ys') := bytesView? (outs[0]'(h ▸ Nat.zero_lt_succ 2)) | return none
          let some (_, preBs) :=
            bytesView? (outs[1]'(h ▸ Nat.succ_lt_succ (Nat.zero_lt_succ 1))) | return none
          let some (_, sufBs) := bytesView? (outs[2]'(h ▸ Nat.lt_succ_self 2)) | return none
          let takeE := mkListTake off xs
          let dropE := mkListDrop (mkNatAdd off len) xs
          unless preBs == takeE && sufBs == dropE do return none
          pure (ys', mkListAppend (mkListAppend takeE ys') dropE)
        else return none
    let hy ← mkFreshExprMVar (mkNatEq (mkListLen ys') len)
    let env ← getEnv
    let rwRes? ← match tryRewriteBytesWordReplace? env xs ys' off len p1 isZero useBytesWord
        pModSaved with
      | some p => pure (some p)
      | none => rewriteFcBytesSym? xs repE
    let eq := match rwRes? with
      | some (res, hres) =>
        if isZero then
          mkAppN (mkConst ``LeanQbe.T.FC.bytes_prefix_replace_rw)
            #[b, xs, ys', res, len, p1, hy, p2, hres]
        else
          mkAppN (mkConst ``LeanQbe.T.FC.bytes_slice_replace_rw)
            #[b, xs, ys', res, off, len, p1, hy, p2, hres]
      | none =>
        if isZero then
          mkAppN (mkConst ``LeanQbe.T.FC.bytes_prefix_replace) #[b, xs, ys', len, p1, hy, p2]
        else
          mkAppN (mkConst ``LeanQbe.T.FC.bytes_slice_replace) #[b, xs, ys', off, len, p1, hy, p2]
    let some (lhs, rhs) ← inferEqLhsRhs? eq | return none
    return some (lhs, ← FC.eqImp memTy rhs eq, #[hy])

private def isStandInMVar (ys : Expr) : GFast Bool := do
  unless ys.isMVar do return false
  let id := ys.mvarId!
  return (← (gFsRef (← read)).get).standIns.any (·.2 == id)

private def bytesSliceOffset (src b xs a ys len : Expr) : GFast FC.ProcResult := do
  let some (isZero, off, blk?) ← resolveAddrOffset? b a false | return .noProgress
  if let some msg := blk? then return .blocked #[msg]
  let xsLen := mkListLen xs
  if isZero then
    if len == xsLen then return .noProgress
    let fastProp := (← (gFsRef (← read)).get).cfg.fastProp
    let fastEq ← if fastProp then
      pure (← evalNatG len, ← evalNatG xsLen)
    else pure (none, none)
    if let (some (n1, _), some (n2, _)) := fastEq then
      if n1 == n2 then return .noProgress
    else if (← dischargeG (mkNatEq len xsLen)).isSome then
      return .noProgress
  let c1 := if isZero then mkNatLe len xsLen else mkNatLe (mkNatAdd off len) xsLen
  let c2 := mkNatLe xsLen mkPow2_64
  let some p1 ← dischargeG c1 | do
    if isZero && !ys.hasExprMVar && (FC.listAppendView? xs).isNone then
      if let some eq ← expandSrcAppendPrefixFromLCtx? b xs ys then
        let some rhs ← inferEqRhsG eq | return .blocked #[msg1 "" c1 " (guard)"]
        return .rewrite rhs eq (msg1 "expand " src " via append hypothesis") (fun _ => pure none)
    return .blocked #[msg1 "" c1 " (guard)"]
  let p2 ← match ← dischargeG c2 with
    | some p2 => pure p2
    | none =>
      if (← liftG (FC.solverProve? (mkNot c2))).isSome then
        return .blocked #[msg1 "" c2 " (refuted)"]
      newPureG c2
  let sc ← liftG FC.getSC
  let useBytesWord := FC.framecalc.bytesWord.get (gCCtx (← read)).options
  if isZero then
    if let some (sLhs, sRhs) := FC.listAppendView? xs then
      let sLhsLen := mkListLen sLhs
      let hl? ←
        if sLhsLen == len then
          pure (some (mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Nat) sLhsLen))
        else dischargeG (mkNatEq sLhsLen len)
      if let some hl := hl? then
        let eq := mkApp6 (mkConst ``LeanQbe.T.FC.bytes_append_split) b sLhs sRhs len hl p2
        let some rhs ← inferEqRhsG eq | return .noProgress
        return .rewrite rhs eq (msg2 "split append " src " at length " len)
          (mkAppendFold sc.memTy b sLhs sRhs len hl p2)
  let isStandIn ← isStandInMVar ys
  let sliceE := if isZero then mkListTake len xs else mkListTake len (mkListDrop off xs)
  let (eq, pModSaved) ← match ← tryRewriteWordsToBytesSlice? xs off len p1 isZero with
    | some (mid, hmid, pm?) =>
      let eq := if isZero then
        mkAppN (mkConst ``LeanQbe.T.FC.bytes_prefix_rw) #[b, xs, mid, len, p1, p2, hmid]
      else
        mkAppN (mkConst ``LeanQbe.T.FC.bytes_slice_rw) #[b, xs, mid, off, len, p1, p2, hmid]
      pure (eq, pm?)
    | none =>
      let rw? ← liftG (FC.withCtx (Elab.Tactic.Grind.liftGrindM (rewriteFcBytesSym? xs sliceE)))
      match rw? with
      | some (mid, hmid) =>
        let (mid, hmid) ← if isStandIn then
          match ← liftG (FC.withCtx (reduceMidProjProof? mid)) with
          | some (mid', hm') => pure (mid', ← liftG (FC.withCtx (mkEqTrans hmid hm')))
          | none => pure (mid, hmid)
        else pure (mid, hmid)
        let eq := if isZero then
          mkAppN (mkConst ``LeanQbe.T.FC.bytes_prefix_rw) #[b, xs, mid, len, p1, p2, hmid]
        else
          mkAppN (mkConst ``LeanQbe.T.FC.bytes_slice_rw) #[b, xs, mid, off, len, p1, p2, hmid]
        pure (eq, none)
      | none =>
        let eq := if isZero then
          mkApp5 (mkConst ``LeanQbe.T.FC.bytes_prefix) b xs len p1 p2
        else
          mkApp6 (mkConst ``LeanQbe.T.FC.bytes_slice) b xs off len p1 p2
        pure (eq, none)
  let some rhs ← inferEqRhsG eq | return .noProgress
  let desc := if isZero then msg2 "slice " src " at offset 0, length " len
    else msg3 "slice " src " at offset " off ", length " len
  return .rewrite rhs eq desc
    (mkSliceFold sc.memTy b xs off len p1 p2 isZero useBytesWord pModSaved)

@[noinline] private def saveGrindG : GFast (Option Lean.Elab.Tactic.Grind.SavedState) :=
  liftG (some <$> (saveState : Elab.Tactic.Grind.GrindTacticM _))

public def bytesSliceImpl : FC.FrameProc := fun inp =>
    FC.withSolverCaller .bytes (runGFast do
  let some (b, xs) := bytesView? inp.src | return .noProgress
  let tgt ← instG inp.tgt
  let some (a, ys) := bytesView? tgt | return .noProgress
  if ys.isAppOfArity ``List.nil 1 then return .noProgress
  if let some (tLhs, tRhs) := FC.listAppendView? ys then
    if (FC.listAppendView? xs).isNone then
      if let some eq ← expandSrcAppendFromLCtx? b xs a tLhs tRhs then
        let some rhs ← inferEqRhsG eq | return .noProgress
        return .rewrite rhs eq (msg1 "expand " inp.src " via append hypothesis")
          (fun _ => pure none)
  let some len ← liftG (targetLen? ys) | return .noProgress
  let mayOwnAddr ← FC.addrMayOwnAddrHookRef.get
  unless ← liftG (mayOwnAddr b a) do
    if framecalc.addr.pruneCheck.get (gCCtx (← read)).options then
      let st0 ← (gFsRef (← read)).get
      if let some b0 ← saveGrindG then
        let res ← bytesSliceOffset inp.src b xs a ys len
        liftG (FC.rollbackTo st0 b0)
        if let .rewrite .. := res then
          liftG (FC.recordFalsePrune (msg2 "bytesSlice pruned " b " vs " a " but succeeded"))
    return .noProgress
  bytesSliceOffset inp.src b xs a ys len)

/-- Try splitting an existential `bytes a ?Y` target against one source buffer `s`. -/
private def tryBytesMergeSrc (a ys listTy len : Expr) (fastProp : Bool)
    (lenNat? : Option (Nat × Option Expr)) (s : Expr) : GFast (Option FC.TProcResult) := do
  let some (b, xs) := bytesView? s | return none
  let xl := mkListLen xs
  let some (isZero, off, blk?) ← resolveAddrOffset? b a true | return none
  if blk?.isSome then return none
  unless isZero do
    if off == xl then return none
    let some _ ← dischargeG (mkNatLt off xl) | return none
  let endOff := if isZero then len else mkNatAdd off len
  let some _ ← dischargeG (mkNatLe xl endOff) | return none
  if isZero then
    if xl == len then return none
    let xlNat? ← if fastProp then evalNatG xl else pure none
    match xlNat? with
    | some (0, _) => return none
    | some _ => pure ()
    | none => if (← dischargeG (mkNatEq xl (mkNatLit 0))).isSome then return none
    match xlNat?, lenNat? with
    | some (n1, _), some (n2, _) => if n1 == n2 then return none
    | _, _ => if (← dischargeG (mkNatEq xl len)).isSome then return none
  else
    if (← dischargeG (mkNatLe endOff xl)).isSome then return none
  let takeLen := if isZero then xl else mkNatSub xl off
  let x1 ← liftG (FC.newUnknown listTy `pre)
  let x2 ← liftG (FC.newUnknown listTy `suf)
  assignG ys.mvarId! (mkListAppend x1 x2)
  let x1Len := mkListLen x1
  let x2Len := mkListLen x2
  discard <| newPureG (mkNatEq x1Len takeLen)
  discard <| newPureG (mkNatEq x2Len (mkNatSub len takeLen))
  let hfit ← newPureG (mkNatLe (mkNatAdd x1Len x2Len) mkPow2_64)
  let a2 := mkBv64Add a (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) x1Len)
  let sc ← liftG FC.getSC
  let P := sc.mkSep (mkBytes a x1) (mkBytes a2 x2)
  let imp := mkApp4 (mkConst ``LeanQbe.T.FC.bytes_append_imp) a x1 x2 hfit
  return some (.split P imp (msg1 "merge at " a))

private def partitionMergeSrcsGo (a : Expr) (tgtKey? : Option Expr)
    (bucketKey : Expr → FC.GrindContextM (Option Expr)) (srcs : Array Expr) :
    Nat → Nat → Array Expr → Array Expr → Array Expr →
    GFast (Array Expr × Array Expr × Array Expr)
  | 0, _, ex, bk, ot => return (ex, bk, ot)
  | rem + 1, i, ex, bk, ot => do
    if h : i < srcs.size then
      let s := srcs[i]
      let (ex, bk, ot) ← match bytesView? s with
        | none => pure (ex, bk, ot)
        | some (b, _) =>
          if b == a then pure (ex.push s, bk, ot)
          else
            let same ← match tgtKey? with
              | some tk => pure ((← liftG (bucketKey b)) == some tk)
              | none => pure false
            if same then pure (ex, bk.push s, ot) else pure (ex, bk, ot.push s)
      partitionMergeSrcsGo a tgtKey? bucketKey srcs rem (i + 1) ex bk ot
    else return (ex, bk, ot)

private def tryMergeArrayGo (a ys listTy len : Expr) (fastProp : Bool)
    (lenNat? : Option (Nat × Option Expr)) (mayOwnAddr : Expr → Expr → FC.GrindContextM Bool)
    (srcs : Array Expr) : Nat → Nat → GFast (Option FC.TProcResult)
  | 0, _ => return none
  | rem + 1, i => do
    if h : i < srcs.size then
      let s := srcs[i]
      let tryIt ← match bytesView? s with
        | none => pure false
        | some (b, _) =>
          if b == a then pure true
          else if ← liftG (mayOwnAddr b a) then pure true
          else do
            if framecalc.addr.pruneCheck.get (gCCtx (← read)).options then
              let st0 ← (gFsRef (← read)).get
              if let some b0 ← saveGrindG then
                let res? ← tryBytesMergeSrc a ys listTy len fastProp lenNat? s
                liftG (FC.rollbackTo st0 b0)
                if res?.isSome then
                  let m := msg2 "bytesMerge pruned " b " vs " a " but succeeded"
                  liftG (FC.recordFalsePrune m)
            pure false
      if tryIt then
        if let some res ← tryBytesMergeSrc a ys listTy len fastProp lenNat? s then
          return some res
      tryMergeArrayGo a ys listTy len fastProp lenNat? mayOwnAddr srcs rem (i + 1)
    else return none

/-- Target procedure for `bytes a ys`. -/
public def bytesMergeImpl : FC.TargetProc := fun inp =>
    FC.withSolverCaller .bytes (runGFast do
  let tgt ← instG inp.tgt
  let some (a, ys) := bytesView? tgt | return .noProgress
  if ys.isAppOfArity ``List.nil 1 then
    let sc ← liftG FC.getSC
    return .split sc.empE (mkApp (mkConst ``LeanQbe.T.FC.bytes_nil_imp) a)
      (msg1 "empty buffer at " a)
  let fastProp := (← (gFsRef (← read)).get).cfg.fastProp
  if !(← liftG (FC.isUnknown ys)) then
    if !ys.hasExprMVar then
      let yl := mkListLen ys
      let p0? ← match (← if fastProp then evalNatG yl else pure none) with
        | some (0, some pf) => pure (some pf)
        | some (0, none) => dischargeG (mkNatEq yl (mkNatLit 0))
        | some _ => pure none
        | none => dischargeG (mkNatEq yl (mkNatLit 0))
      if let some p0 := p0? then
        let sc ← liftG FC.getSC
        return .split sc.empE (mkApp3 (mkConst ``LeanQbe.T.FC.bytes_len0_imp) a ys p0)
          (msg1 "empty buffer at " a)
    if let some (lhs, rhs) := FC.listAppendView? ys then
      let lhsLen := mkListLen lhs
      let rhsLen := mkListLen rhs
      let hfit ← newPureG (mkNatLe (mkNatAdd lhsLen rhsLen) mkPow2_64)
      let lhsNat? ← if !lhs.hasExprMVar && fastProp then evalNatG lhsLen else pure none
      let (a2, imp) := match lhsNat? with
        | some (n, some hn) =>
          let nLit := mkNatLit n
          (mkBv64Add a (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) nLit),
           mkApp6 (mkConst ``LeanQbe.T.FC.bytes_append_imp_len) a lhs rhs nLit hn hfit)
        | _ =>
          (mkBv64Add a (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) lhsLen),
           mkApp4 (mkConst ``LeanQbe.T.FC.bytes_append_imp) a lhs rhs hfit)
      let sc ← liftG FC.getSC
      return .split (sc.mkSep (mkBytes a lhs) (mkBytes a2 rhs)) imp (msg1 "split append at " a)
    return .noProgress
  let some len ← liftG (targetLen? ys) | return .noProgress
  let listTy := mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)
  let lenNat? ← if fastProp then evalNatG len else pure none
  let isLenZero ← match lenNat? with
    | some (0, _) => pure true
    | some _ => pure false
    | none => pure (← dischargeG (mkNatEq len (mkNatLit 0))).isSome
  if isLenZero then
    assignG ys.mvarId! (mkApp (mkConst ``List.nil [.zero]) (mkConst ``UInt8))
    let sc ← liftG FC.getSC
    return .split sc.empE (mkApp (mkConst ``LeanQbe.T.FC.bytes_nil_imp) a)
      (msg1 "empty buffer at " a)
  let bucketKey ← FC.addrBaseBucketKeyHookRef.get
  let mayOwnAddr ← FC.addrMayOwnAddrHookRef.get
  let tgtKey? ← liftG (bucketKey a)
  let (ex, bk, ot) ← partitionMergeSrcsGo a tgtKey? bucketKey inp.srcs inp.srcs.size 0 #[] #[] #[]
  if let some r ← tryMergeArrayGo a ys listTy len fastProp lenNat? mayOwnAddr ex ex.size 0 then
    return r
  if let some r ← tryMergeArrayGo a ys listTy len fastProp lenNat? mayOwnAddr bk bk.size 0 then
    return r
  if let some r ← tryMergeArrayGo a ys listTy len fastProp lenNat? mayOwnAddr ot ot.size 0 then
    return r
  return .noProgress)

end FC.Bytes

end
