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

public meta section

namespace FC.Bytes

open Lean Meta Elab Tactic

def bytesView? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``LeanQbe.T.bytes 2 then some (e.appFn!.appArg!, e.appArg!) else none

/-- O(1) `Nat` folder for slice/replace index & length arguments (`Nat` literals, `HAdd` of foldable
args, and `List.length` of `Int.toBytes` / `UInt*.toBytes` / `<S>.toBytes`). Never traverses `xs`
or `ys'`. Returns `(val, pf?)` where `pf? = none` iff `e` is already defEq to `mkNatLit val`. -/
private partial def foldNatArg? (e : Expr) : MetaM (Option (Nat × Option Expr)) := do
  if let some n := FC.natLit? e then
    return some (n, none)
  if e.isAppOfArity ``HAdd.hAdd 6 && (e.getArg! 0).isConstOf ``Nat &&
      (e.getArg! 1).isConstOf ``Nat && (e.getArg! 2).isConstOf ``Nat then
    let a := e.getArg! 4
    let b := e.getArg! 5
    let some (na, ha?) ← foldNatArg? a | return none
    let some (nb, hb?) ← foldNatArg? b | return none
    let f := e.appFn!.appFn!
    let pf? ← match ha?, hb? with
      | none, none => pure none
      | some ha, none => pure (some (← mkCongrFun (← mkCongrArg f ha) b))
      | none, some hb => pure (some (← mkCongrArg (mkApp f a) hb))
      | some ha, some hb => pure (some (← mkCongr (← mkCongrArg f ha) hb))
    return some (na + nb, pf?)
  if e.isAppOfArity ``List.length 2 then
    let bs := e.appArg!
    if bs.isAppOfArity ``Int.toBytes 2 then
      let k := bs.getArg! 0
      let some (nk, hk?) ← foldNatArg? k | return none
      let h1 := mkApp2 (mkConst ``Int.toBytes_length) k (bs.getArg! 1)
      let pf ← match hk? with
        | none => pure h1
        | some hk => mkEqTrans h1 hk
      return some (nk, some pf)
    for (fnNm, thmNm, sz) in
        #[(``UInt64.toBytes, ``UInt64.toBytes_length, 8),
          (``UInt32.toBytes, ``UInt32.toBytes_length, 4),
          (``UInt16.toBytes, ``UInt16.toBytes_length, 2),
          (``UInt8.toBytes, ``UInt8.toBytes_length, 1)] do
      if bs.isAppOfArity fnNm 1 then
        return some (sz, some (mkApp (mkConst thmNm) bs.appArg!))
    if bs.isAppOfArity ``LeanQbe.T.FC.c0ArrToBytes 4 then
      let elemFn := bs.getArg! 2
      if elemFn.isAppOfArity ``LeanQbe.T.FC.c0ScalarToBytes 2 then
        let bE := elemFn.getArg! 0
        let wE := elemFn.getArg! 1
        let nE := bs.getArg! 1
        if let (some b, some n) := (FC.natLit? bE, FC.natLit? nE) then
          let sz := b * n
          let rawPf := mkApp4 (mkConst ``LeanQbe.T.FC.c0ArrToBytes_bits_length)
            bE wE nE (bs.getArg! 3)
          let pf ← mkExpectedTypeHint rawPf (← mkEq e (mkNatLit sz))
          return some (sz, some pf)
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
                  if ← withNewMCtxDepth (isDefEq (← inferType bs.appArg!) dom) then
                    let pf := mkApp (mkConst lenThm) bs.appArg!
                    if ← withNewMCtxDepth (isDefEq (← inferType pf) (← mkEq e (mkNatLit sz))) then
                      return some (sz, some pf)
  return none

/-- Fold a `List.take n l` or `List.drop n l` argument `n` in O(1), returning `(e', pf?)`. -/
private def foldTakeDropNat (e : Expr) : MetaM (Expr × Option Expr) := do
  unless e.isAppOfArity ``List.take 3 || e.isAppOfArity ``List.drop 3 do return (e, none)
  let n := e.getArg! 1
  let l := e.getArg! 2
  let some (k, hn?) ← foldNatArg? n | return (e, none)
  let lit := mkNatLit k
  if n == lit then return (e, none)
  let e' := mkApp2 e.appFn!.appFn! lit l
  let pf? ← match hn? with
    | none => pure none
    | some hn => pure (some (← mkCongrFun (← mkCongrArg e.appFn!.appFn! hn) l))
  return (e', pf?)

/-- Fold only the outer 2-3 `take`/`drop`/`++` spine `Nat` index/length arguments in O(1),
never traversing `xs` or `ys'`. -/
private def foldSpineNat? (e : Expr) : MetaM (Expr × Option Expr) := do
  if e.isAppOfArity ``List.take 3 then
    let l := e.getArg! 2
    let (l', hl?) ← foldTakeDropNat l
    let eMid := mkApp e.appFn! l'
    let hMid? ← hl?.mapM fun hl => mkCongrArg e.appFn! hl
    let (e', hOut?) ← foldTakeDropNat eMid
    let pf? ← match hMid?, hOut? with
      | some h1, some h2 => pure (some (← mkEqTrans h1 h2))
      | some h1, none => pure (some h1)
      | none, some h2 => pure (some h2)
      | none, none => pure none
    return (e', pf?)
  if e.isAppOfArity ``HAppend.hAppend 6 then
    let f := e.appFn!.appFn!
    let lhs := e.getArg! 4
    let rhs := e.getArg! 5
    let (lhs', hl?) ← do
      if lhs.isAppOfArity ``HAppend.hAppend 6 then
        let pre := lhs.getArg! 4
        let (pre', hp?) ← foldTakeDropNat pre
        if pre' == pre then pure (lhs, none)
        else
          let lhs' := mkApp2 lhs.appFn!.appFn! pre' (lhs.getArg! 5)
          let hl? ← hp?.mapM fun hp => do
            mkCongrFun (← mkCongrArg lhs.appFn!.appFn! hp) (lhs.getArg! 5)
          pure (lhs', hl?)
      else pure (lhs, none)
    let (rhs', hr?) ← foldTakeDropNat rhs
    if lhs' == lhs && rhs' == rhs then return (e, none)
    let e' := mkApp2 f lhs' rhs'
    let pf? ← match hl?, hr? with
      | none, none => pure none
      | some hl, none => pure (some (← mkCongrFun (← mkCongrArg f hl) rhs))
      | none, some hr => pure (some (← mkCongrArg (mkApp f lhs) hr))
      | some hl, some hr => pure (some (← mkCongr (← mkCongrArg f hl) hr))
    return (e', pf?)
  return (e, none)

/-- True if an outer `take`/`drop`/`++` spine expression has only ground `Nat` literal indices
(as required by all `@[fc_bytes]` rules); returns `true` for `wholeSlice`/`wholeReplace`. -/
private def hasGroundSpineIndices (e : Expr) : Bool :=
  if e.isAppOfArity ``List.take 3 then
    (FC.natLit? (e.getArg! 1)).isSome &&
      let inner := e.getArg! 2
      if inner.isAppOfArity ``List.drop 3 then (FC.natLit? (inner.getArg! 1)).isSome else true
  else if e.isAppOfArity ``HAppend.hAppend 6 then
    let lhs := e.getArg! 4
    let rhs := e.getArg! 5
    let rhsOk := !rhs.isAppOfArity ``List.drop 3 || (FC.natLit? (rhs.getArg! 1)).isSome
    let lhsOk :=
      if lhs.isAppOfArity ``HAppend.hAppend 6 then
        let pre := lhs.getArg! 4
        !pre.isAppOfArity ``List.take 3 || (FC.natLit? (pre.getArg! 1)).isSome
      else true
    lhsOk && rhsOk
  else true

/-- Normalize `Int.toBytes k z` (for `k ∈ {1, 2, 4, 8}` when `z` is not already
`BitVec.toInt (8 * k) _`, e.g. concrete `Int` literals produced by `normMemSym` evaluating
`(1#64).toInt` to `1`) to `Int.toBytes k (BitVec.toInt v)` with an O(1) kernel proof so
`@[fc_bytes]` replace rules match without falling back to `take ++ ... ++ drop`. -/
private def normIntToBytes? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  unless e.isAppOfArity ``Int.toBytes 2 do return none
  let kExpr := e.getArg! 0
  let some k := FC.natLit? kExpr | return none
  let (w, ofNatThm, intOfNatThm, bvThm) ← match k with
    | 1 => pure (8, ``LeanQbe.T.FC.int_toBytes_1_ofNat_eq,
      ``LeanQbe.T.FC.int_toBytes_1_intOfNat_eq, ``LeanQbe.T.FC.int_toBytes_1_eq_bv_toInt)
    | 2 => pure (16, ``LeanQbe.T.FC.int_toBytes_2_ofNat_eq,
      ``LeanQbe.T.FC.int_toBytes_2_intOfNat_eq, ``LeanQbe.T.FC.int_toBytes_2_eq_bv_toInt)
    | 4 => pure (32, ``LeanQbe.T.FC.int_toBytes_4_ofNat_eq,
      ``LeanQbe.T.FC.int_toBytes_4_intOfNat_eq, ``LeanQbe.T.FC.int_toBytes_4_eq_bv_toInt)
    | 8 => pure (64, ``LeanQbe.T.FC.int_toBytes_8_ofNat_eq,
      ``LeanQbe.T.FC.int_toBytes_8_intOfNat_eq, ``LeanQbe.T.FC.int_toBytes_8_eq_bv_toInt)
    | _ => return none
  let z := e.getArg! 1
  if z.isAppOfArity ``BitVec.toInt 2 && FC.natLit? (z.getArg! 0) == some w then
    return none
  let kLit := mkNatLit k
  let wLit := mkNatLit w
  let (bvExpr, rawPf) ←
    if z.isAppOfArity ``Int.ofNat 1 then
      let n := z.appArg!
      pure (mkApp2 (mkConst ``BitVec.ofNat) wLit n, mkApp (mkConst intOfNatThm) n)
    else if z.isAppOfArity ``OfNat.ofNat 3 && (z.getArg! 0).isConstOf ``Int &&
        (z.getArg! 2).isAppOfArity ``instOfNat 1 && (z.getArg! 2).appArg! == z.getArg! 1 then
      let n := z.getArg! 1
      pure (mkApp2 (mkConst ``BitVec.ofNat) wLit n, mkApp (mkConst ofNatThm) n)
    else
      pure (mkApp2 (mkConst ``BitVec.ofInt) wLit z, mkApp (mkConst bvThm) z)
  let rhs := mkApp2 (mkConst ``Int.toBytes) kLit (mkApp2 (mkConst ``BitVec.toInt) wLit bvExpr)
  let pf ← if kExpr == kLit then pure rawPf
    else mkExpectedTypeHint rawPf (← mkEq e rhs)
  return some (rhs, pf)

/-- Normalize the replaced slice `ys'` inside an outer replace expression (`(pre ++ ys') ++ suf`,
`ys' ++ suf`, or `wholeReplace xs ys'`) via `normIntToBytes?` in O(1), returning `(e', pf?)`. -/
private def normReplaceSlice? (e : Expr) : MetaM (Expr × Option Expr) := do
  if e.isAppOfArity ``LeanQbe.T.FC.wholeReplace 2 then
    if let some (ys'', hys) ← normIntToBytes? e.appArg! then
      return (mkApp e.appFn! ys'', some (← mkCongrArg e.appFn! hys))
    return (e, none)
  if e.isAppOfArity ``HAppend.hAppend 6 then
    let f := e.appFn!.appFn!
    let lhs := e.getArg! 4
    let suf := e.getArg! 5
    if lhs.isAppOfArity ``HAppend.hAppend 6 then
      let lf := lhs.appFn!.appFn!
      let pre := lhs.getArg! 4
      let ys := lhs.getArg! 5
      if let some (ys'', hys) ← normIntToBytes? ys then
        let lhs' := mkApp2 lf pre ys''
        let hl ← mkCongrArg (mkApp lf pre) hys
        return (mkApp2 f lhs' suf, some (← mkCongrFun (← mkCongrArg f hl) suf))
    else if let some (ys'', hys) ← normIntToBytes? lhs then
      return (mkApp2 f ys'' suf, some (← mkCongrFun (← mkCongrArg f hys) suf))
  return (e, none)

/-- Proof-producing reduction of record projection chains inside a carved slice `mid`
(`Int.toBytes k (BitVec.toInt <proj>)` or `<S>.toBytes <proj>`). Used only when a carved slice
flows into a caller-visible stand-in (e.g. `kframe` loads), never on stores. -/
private def reduceMidProjProof? (mid : Expr) : MetaM (Option (Expr × Expr)) := do
  if mid.isAppOfArity ``Int.toBytes 2 then
    let vInt := mid.getArg! 1
    if vInt.isAppOfArity ``BitVec.toInt 2 then
      if let some (val', hv) ← FC.reduceRecordProjChainProof? (vInt.getArg! 1)
          (unfoldAfterStep := true) then
        let hInt ← mkCongrArg vInt.appFn! hv
        let hToB ← mkCongrArg mid.appFn! hInt
        return some (mkApp mid.appFn! (mkApp vInt.appFn! val'), hToB)
    return none
  if mid.isApp && mid.appFn!.isConst then
    if let some (val', hv) ← FC.reduceRecordProjChainProof? mid.appArg!
        (unfoldAfterStep := true) then
      return some (mkApp mid.appFn! val', ← mkCongrArg mid.appFn! hv)
  return none

/-- Rewrite a slice or replace expression over `xs` using registered `@[fc_bytes]` theorems in
`SymM`. Returns `none` immediately if `xs` is a list/scalar bytes constructor, no `@[fc_bytes]`
theorems are registered, or outer `take`/`drop` indices are non-ground (computed offsets). Folds
only outer spine `Nat` index/length arguments in O(1) (never traversing `xs` or `ys'`),
normalizes ground `Int` literals in replaced slices to `BitVec.toInt`, and applies a single
root-level `Sym.Simp.Theorems.rewrite`. Does NOT reduce struct projection chains here (so stores
do O(1) work with zero wasted projection reduction; loads and `solverProve?` reduce projections
via proof-producing `FC.reduceRecordProjChainProof?`). -/
def rewriteFcBytesSym? (xs e : Expr) : Sym.SymM (Option (Expr × Expr)) := do
  let fn := xs.getAppFn
  unless fn.isConst do return none
  let fnName := fn.constName!
  if fnName == ``List.cons || fnName == ``List.nil || fnName == ``List.take ||
      fnName == ``List.drop || fnName == ``List.replicate || fnName == ``List.set ||
      fnName == ``HAppend.hAppend || fnName == ``List.append ||
      fnName == ``Int.toBytes || fnName == ``UInt64.toBytes ||
      fnName == ``UInt32.toBytes || fnName == ``UInt16.toBytes ||
      fnName == ``UInt8.toBytes then
    return none
  let thms ← fcBytesExt.getTheorems
  if thms.isEmpty then return none
  let (e1, pf1?) ← foldSpineNat? e
  unless hasGroundSpineIndices e1 do return none
  let (e2, pfNorm?) ← normReplaceSlice? e1
  let e2 ← Sym.shareCommonWithoutChecks (← Sym.foldProjs e2)
  let res ← Sym.Simp.SimpM.run' (thms.rewrite (d := Sym.Simp.dischargeNone) e2)
  let .step rExpr pf2 _ _ := res | return none
  let pf12? ← match pf1?, pfNorm? with
    | some p1, some pn => pure (some (← mkEqTrans p1 pn))
    | some p1, none => pure (some p1)
    | none, some pn => pure (some pn)
    | none, none => pure none
  let pf ← match pf12? with
    | some p12 => mkEqTrans p12 pf2
    | none => pure pf2
  return some (rExpr, pf)

/-- Rewrite a whole-buffer 1-field unpadded struct `xs` via `@[fc_bytes]` `wholeSlice` rules in
`SymM`, peeling nested 1-field wrappers (up to 8 levels) to the underlying scalar bytes expr. -/
def rewriteWholeSliceSym? (xs : Expr) : Sym.SymM (Option (Expr × Expr)) := do
  let wholeSliceC := mkConst ``LeanQbe.T.FC.wholeSlice
  let mut cur := xs
  let mut pf? : Option Expr := none
  for _ in [:8] do
    let some (next, stepPf) ← rewriteFcBytesSym? cur (mkApp wholeSliceC cur) | break
    let stepPf ← mkExpectedTypeHint stepPf (← mkEq cur next)
    pf? ← match pf? with
      | none => pure (some stepPf)
      | some prevPf => pure (some (← mkEqTrans prevPf stepPf))
    cur := next
  let some pf := pf? | return none
  return some (cur, pf)

/-- Rewrite a whole-buffer 1-field unpadded struct store `(xs, newBs)` via `@[fc_bytes]`
`wholeReplace` rules in `SymM`. -/
def rewriteWholeReplaceSym? (xs newBs : Expr) : Sym.SymM (Option (Expr × Expr)) := do
  let e := mkApp2 (mkConst ``LeanQbe.T.FC.wholeReplace) xs newBs
  let some (res, pf) ← rewriteFcBytesSym? xs e | return none
  return some (res, ← mkExpectedTypeHint pf (← mkEq newBs res))

/-- The length a target slice asks for: its own length, or a coupled pending goal. -/
def targetLen? (ys : Expr) : FC.GrindContextM (Option Expr) := do
  let ys ← instantiateMVars ys
  unless ys.hasExprMVar do return some (← mkAppM ``List.length #[ys])
  if ys.isMVar then
    for ty in ← FC.pendingMentioning ys do
      if let some (_, l, r) := ty.eq? then
        if l.isAppOfArity ``List.length 2 && l.appArg! == ys then return some r
        if r.isAppOfArity ``List.length 2 && r.appArg! == ys then return some l
    return none
  let lenE ← mkAppM ``List.length #[ys]
  if let some (n, _) ← FC.evalNatViaEGraph? lenE then
    return some (mkNatLit n)
  return none

/-- Expand `bytes b xs` to `bytes b (sLhs ++ sRhs)` via a local hypothesis `xs = sLhs ++ sRhs`
(or its symmetric) when `b = a` and `(sLhs, sRhs)` matches an append target `(tLhs, tRhs)`.
Scans `lctx` syntactically before checking address equality, and for `(?x1 ++ ?x2)` only expands
when every coupled target length is provably matched by `(sLhs, sRhs)`. -/
private def expandSrcAppendFromLCtx? (b xs a tLhs tRhs : Expr) :
    FC.GrindContextM (Option Expr) := do
  let lctx ← getLCtx
  let mut cands : Array (Expr × Expr × Expr × Bool) := #[]
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.hasExprMVar then continue
    let some (_, l, r) := ty.eq? | continue
    if l == xs then
      if let some (sL, sR) := FC.listAppendView? r then
        cands := cands.push (sL, sR, d.toExpr, false)
    else if r == xs then
      if let some (sL, sR) := FC.listAppendView? l then
        cands := cands.push (sL, sR, d.toExpr, true)
  if cands.isEmpty then return none
  if b != a then
    unless ← FC.withCtx (FC.Addr.mayEq b a) do return none
    unless (← FC.proveArgEq? b a).isSome do return none
  for (sLhs, sRhs, hRaw, rev) in cands do
    let relevant ←
      if !tLhs.hasExprMVar then
        pure (sLhs == tLhs || (← FC.proveArgEq? sLhs tLhs).isSome)
      else if !tRhs.hasExprMVar then
        pure (sRhs == tRhs || (← FC.proveArgEq? sRhs tRhs).isSome)
      else if sRhs.isAppOfArity ``List.drop 3 then
        pure false
      else
        let lenMatches (sPart tPart : Expr) : FC.GrindContextM Bool := do
          let some tLen ← targetLen? tPart | return true
          let sLen ← mkAppM ``List.length #[sPart]
          return (← FC.discharge? (← mkEq sLen tLen)).isSome
        pure ((← lenMatches sLhs tLhs) && (← lenMatches sRhs tRhs))
    if relevant then
      let hEq ← if rev then mkEqSymm hRaw else pure hRaw
      return some (← mkCongrArg (mkApp (mkConst ``LeanQbe.T.bytes) b) hEq)
  return none

/-- Expand `bytes b xs` to `bytes b (sLhs ++ sRhs)` via a local hypothesis `xs = sLhs ++ sRhs`
when `sLhs` matches a concrete target prefix `ys` (used when `xs.length` is not known directly). -/
private def expandSrcAppendPrefixFromLCtx? (b xs ys : Expr) :
    FC.GrindContextM (Option Expr) := do
  let lctx ← getLCtx
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.hasExprMVar then continue
    let some (_, l, r) := ty.eq? | continue
    let cand? : Option (Expr × Expr × Bool) :=
      if l == xs then
        (FC.listAppendView? r).map fun (sL, _) => (sL, d.toExpr, false)
      else if r == xs then
        (FC.listAppendView? l).map fun (sL, _) => (sL, d.toExpr, true)
      else none
    let some (sLhs, hRaw, rev) := cand? | continue
    if sLhs == ys || (← FC.proveArgEq? sLhs ys).isSome then
      let hEq ← if rev then mkEqSymm hRaw else pure hRaw
      return some (← mkCongrArg (mkApp (mkConst ``LeanQbe.T.bytes) b) hEq)
  return none

/-- Try rewriting a `wordsToBytes{32,64}{,BE} ws` slice (`take k` or `(drop off).take k`) to
`u{32,64}ToBytes{LE,BE} (ws.getD idx 0)`. Returns `(mid, hmid, pMod?)` where `pMod?` caches the
discharged `off % k = 0` proof for symmetric store repacking. -/
private def tryRewriteWordsToBytesSlice? (xs off len p1 : Expr) (isZero : Bool) :
    FC.GrindContextM (Option (Expr × Expr × Option Expr)) := do
  let env ← getEnv
  unless env.contains `LeanQbe.T.BytesWord.wordsToBytes32_slice_eq do return none
  let xs0 := xs.consumeMData
  let info? : Option (Nat × Expr × Name × Name × Name × Expr) :=
    if xs0.isAppOfArity `LeanQbe.T.BytesWord.wordsToBytes32 1 && FC.natLit? len == some 4 then
      some (4, xs0.appArg!, `LeanQbe.T.BytesWord.u32ToBytesLE,
        `LeanQbe.T.BytesWord.wordsToBytes32_prefix_eq, `LeanQbe.T.BytesWord.wordsToBytes32_slice_eq,
        mkNatLit 32)
    else if xs0.isAppOfArity `LeanQbe.T.BytesWord.wordsToBytes32BE 1 &&
        FC.natLit? len == some 4 then
      some (4, xs0.appArg!, `LeanQbe.T.BytesWord.u32ToBytesBE,
        `LeanQbe.T.BytesWord.wordsToBytes32BE_prefix_eq,
        `LeanQbe.T.BytesWord.wordsToBytes32BE_slice_eq, mkNatLit 32)
    else if xs0.isAppOfArity `LeanQbe.T.BytesWord.wordsToBytes64 1 && FC.natLit? len == some 8 then
      some (8, xs0.appArg!, `LeanQbe.T.BytesWord.u64ToBytesLE,
        `LeanQbe.T.BytesWord.wordsToBytes64_prefix_eq, `LeanQbe.T.BytesWord.wordsToBytes64_slice_eq,
        mkNatLit 64)
    else if xs0.isAppOfArity `LeanQbe.T.BytesWord.wordsToBytes64BE 1 &&
        FC.natLit? len == some 8 then
      some (8, xs0.appArg!, `LeanQbe.T.BytesWord.u64ToBytesBE,
        `LeanQbe.T.BytesWord.wordsToBytes64BE_prefix_eq,
        `LeanQbe.T.BytesWord.wordsToBytes64BE_slice_eq, mkNatLit 64)
    else none
  let some (k, ws, encFn, pfxThm, sliceThm, wLit) := info? | return none
  let zeroBv ← FC.withCtx do
    mkAppOptM ``OfNat.ofNat #[some (mkApp (mkConst ``BitVec) wLit), some (mkRawNatLit 0), none]
  if isZero then
    let elem := mkApp4 (mkConst ``List.getD [.zero])
      (mkApp (mkConst ``BitVec) wLit) ws (mkNatLit 0) zeroBv
    let mid := mkApp (mkConst encFn) elem
    let hmid := mkApp2 (mkConst pfxThm) ws p1
    return some (mid, hmid, none)
  let modProp ← FC.withCtx do mkEq (← mkAppM ``HMod.hMod #[off, mkNatLit k]) (mkNatLit 0)
  let some pMod ← FC.discharge? modProp | return none
  let idx ← FC.withCtx (mkAppM ``HDiv.hDiv #[off, mkNatLit k])
  let elem := mkApp4 (mkConst ``List.getD [.zero]) (mkApp (mkConst ``BitVec) wLit) ws idx zeroBv
  let mid := mkApp (mkConst encFn) elem
  let hmid := mkApp4 (mkConst sliceThm) ws off pMod p1
  return some (mid, hmid, some pMod)

/-- Try rewriting a `wordsToBytes{32,64}{,BE}` or (when `useBytesWord`) raw `bytes` multi-byte
store replacement (`ys' ++ xs.drop k` or `xs.take off ++ ys' ++ xs.drop (off + k)`) to
`wordsToBytes*(ws.set idx ...)` / `xs.set off (UInt8.ofBitVec v)` / `writeU{16,32,64}{LE,BE}`. -/
private def tryRewriteBytesWordReplace? (xs ys' off len p1 : Expr) (isZero useBytesWord : Bool)
    (pMod? : Option Expr) : MetaM (Option (Expr × Expr)) := do
  let env ← getEnv
  unless env.contains `LeanQbe.T.BytesWord.replace_toBytes4_eq_writeU32LE do return none
  let ys0 := ys'.consumeMData
  unless ys0.isAppOfArity ``Int.toBytes 2 do return none
  let some k := FC.natLit? (ys0.getArg! 0) | return none
  unless FC.natLit? len == some k do return none
  let vInt := (ys0.getArg! 1).consumeMData
  unless vInt.isAppOfArity ``BitVec.toInt 2 do return none
  let some w := FC.natLit? (vInt.getArg! 0) | return none
  unless w == 8 * k do return none
  let v := vInt.getArg! 1
  -- 1. `wordsToBytes{32,64}{,BE} ws` update
  let xs0 := xs.consumeMData
  let wbInfo? : Option (Expr × Name × Name × Option Name) :=
    if k == 4 && xs0.isAppOfArity `LeanQbe.T.BytesWord.wordsToBytes32 1 then
      some (xs0.appArg!, `LeanQbe.T.BytesWord.wordsToBytes32_prefix_replace_eq,
        `LeanQbe.T.BytesWord.wordsToBytes32_replace_eq, none)
    else if k == 4 && xs0.isAppOfArity `LeanQbe.T.BytesWord.wordsToBytes32BE 1 then
      some (xs0.appArg!, `LeanQbe.T.BytesWord.wordsToBytes32BE_prefix_replace_eq,
        `LeanQbe.T.BytesWord.wordsToBytes32BE_replace_eq, some `LeanQbe.T.BytesWord.bswap32)
    else if k == 8 && xs0.isAppOfArity `LeanQbe.T.BytesWord.wordsToBytes64 1 then
      some (xs0.appArg!, `LeanQbe.T.BytesWord.wordsToBytes64_prefix_replace_eq,
        `LeanQbe.T.BytesWord.wordsToBytes64_replace_eq, none)
    else if k == 8 && xs0.isAppOfArity `LeanQbe.T.BytesWord.wordsToBytes64BE 1 then
      some (xs0.appArg!, `LeanQbe.T.BytesWord.wordsToBytes64BE_prefix_replace_eq,
        `LeanQbe.T.BytesWord.wordsToBytes64BE_replace_eq, some `LeanQbe.T.BytesWord.bswap64)
    else none
  if let some (ws, pfxThm, repThm, bswapFn?) := wbInfo? then
    let vStored := match bswapFn? with | some fn => mkApp (mkConst fn) v | none => v
    let bvTy := mkApp (mkConst ``BitVec) (mkNatLit w)
    if isZero then
      let res := mkApp xs0.appFn! (mkApp4 (mkConst ``List.set [.zero]) bvTy ws (mkNatLit 0) vStored)
      let pf := mkApp3 (mkConst pfxThm) ws v p1
      return some (res, pf)
    if let some pMod := pMod? then
      let idx ← mkAppM ``HDiv.hDiv #[off, mkNatLit k]
      let res := mkApp xs0.appFn! (mkApp4 (mkConst ``List.set [.zero]) bvTy ws idx vStored)
      let pf := mkApp5 (mkConst repThm) ws off v pMod p1
      return some (res, pf)
  -- 2. Opt-in `framecalc.bytesWord = true`: raw `bytes` 1/2/4/8-byte store collapse
  unless useBytesWord do return none
  let v0 := v.consumeMData
  if k == 1 then
    let u8Val := mkApp (mkConst ``UInt8.ofBitVec) v
    if isZero then
      let res := mkApp4 (mkConst ``List.set [.zero]) (mkConst ``UInt8) xs (mkNatLit 0) u8Val
      return some (res, mkApp3 (mkConst `LeanQbe.T.BytesWord.prefix_toBytes1_eq_set) xs v p1)
    else
      let res := mkApp4 (mkConst ``List.set [.zero]) (mkConst ``UInt8) xs off u8Val
      return some (res, mkApp4 (mkConst `LeanQbe.T.BytesWord.replace_toBytes1_eq_set) xs off v p1)
  let mkWrite (fnNm pfxThm repThm : Name) (argV : Expr) : Option (Expr × Expr) :=
    if isZero then
      some (mkApp3 (mkConst fnNm) xs (mkNatLit 0) argV, mkApp3 (mkConst pfxThm) xs argV p1)
    else
      some (mkApp3 (mkConst fnNm) xs off argV, mkApp4 (mkConst repThm) xs off argV p1)
  if k == 2 then
    if v0.isAppOfArity `LeanQbe.T.BytesWord.bswap16 1 then
      return mkWrite `LeanQbe.T.BytesWord.writeU16BE
        `LeanQbe.T.BytesWord.prefix_toBytes2_bswap16_eq_writeU16BE
        `LeanQbe.T.BytesWord.replace_toBytes2_bswap16_eq_writeU16BE v0.appArg!
    if v0.isAppOfArity `LeanQbe.T.bswapBits 2 then
      return mkWrite `LeanQbe.T.BytesWord.writeU16BE
        `LeanQbe.T.BytesWord.prefix_toBytes2_bswapBits_eq_writeU16BE
        `LeanQbe.T.BytesWord.replace_toBytes2_bswapBits_eq_writeU16BE v0.appArg!
    return mkWrite `LeanQbe.T.BytesWord.writeU16LE
      `LeanQbe.T.BytesWord.prefix_toBytes2_eq_writeU16LE
      `LeanQbe.T.BytesWord.replace_toBytes2_eq_writeU16LE v
  if k == 4 then
    if v0.isAppOfArity `LeanQbe.T.BytesWord.bswap32 1 then
      return mkWrite `LeanQbe.T.BytesWord.writeU32BE
        `LeanQbe.T.BytesWord.prefix_toBytes4_bswap32_eq_writeU32BE
        `LeanQbe.T.BytesWord.replace_toBytes4_bswap32_eq_writeU32BE v0.appArg!
    if v0.isAppOfArity `LeanQbe.T.bswapBits 2 then
      return mkWrite `LeanQbe.T.BytesWord.writeU32BE
        `LeanQbe.T.BytesWord.prefix_toBytes4_bswapBits_eq_writeU32BE
        `LeanQbe.T.BytesWord.replace_toBytes4_bswapBits_eq_writeU32BE v0.appArg!
    return mkWrite `LeanQbe.T.BytesWord.writeU32LE
      `LeanQbe.T.BytesWord.prefix_toBytes4_eq_writeU32LE
      `LeanQbe.T.BytesWord.replace_toBytes4_eq_writeU32LE v
  if k == 8 then
    if v0.isAppOfArity `LeanQbe.T.BytesWord.bswap64 1 then
      return mkWrite `LeanQbe.T.BytesWord.writeU64BE
        `LeanQbe.T.BytesWord.prefix_toBytes8_bswap64_eq_writeU64BE
        `LeanQbe.T.BytesWord.replace_toBytes8_bswap64_eq_writeU64BE v0.appArg!
    if v0.isAppOfArity `LeanQbe.T.bswapBits 2 then
      return mkWrite `LeanQbe.T.BytesWord.writeU64BE
        `LeanQbe.T.BytesWord.prefix_toBytes8_bswapBits_eq_writeU64BE
        `LeanQbe.T.BytesWord.replace_toBytes8_bswapBits_eq_writeU64BE v0.appArg!
    return mkWrite `LeanQbe.T.BytesWord.writeU64LE
      `LeanQbe.T.BytesWord.prefix_toBytes8_eq_writeU64LE
      `LeanQbe.T.BytesWord.replace_toBytes8_eq_writeU64LE v
  return none

private def bytesSliceOffset (src b xs a ys len : Expr) : FC.GrindContextM FC.ProcResult := do
  let off ←
    if b == a then
      pure (mkNatLit 0)
    else if FC.framecalc.canonAddr.get (← getOptions) then
      match ← (← FC.Addr.canonFocusIndexHookRef.get) b a 1 with
      | .winner k _ => pure k
      | .blocked _ msg => return .blocked #[msg]
      | .notCandidate =>
        unless ← FC.withCtx (FC.Addr.mayEq b a) do return .noProgress
        if (← FC.proveArgEq? b a).isSome then pure (mkNatLit 0)
        else return .noProgress
    else
      match ← FC.Addr.offsetChecked? b a with
      | some off => pure off
      | none =>
        unless ← FC.withCtx (FC.Addr.mayEq b a) do return .noProgress
        if (← FC.proveArgEq? b a).isSome then pure (mkNatLit 0)
        else return .noProgress
  let isZero := FC.natLit? off == some 0
  let xsLen ← mkAppM ``List.length #[xs]
  -- the whole slice needs no carving: Pass 1 matches it
  if isZero then
    if len == xsLen then return .noProgress
    let fastEq ← if (← get).cfg.fastProp then
      pure (← FC.evalNatViaEGraph? len, ← FC.evalNatViaEGraph? xsLen)
    else
      pure (none, none)
    if let (some (n1, _), some (n2, _)) := fastEq then
      if n1 == n2 then return .noProgress
    else if (← FC.discharge? (← mkEq len xsLen)).isSome then
      return .noProgress
  let c1 ← if isZero then mkAppM ``LE.le #[len, xsLen]
    else mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[off, len], xsLen]
  let c2 ← mkAppM ``LE.le #[xsLen, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]]
  let some p1 ← FC.discharge? c1 | do
    if isZero && !ys.hasExprMVar && (FC.listAppendView? xs).isNone then
      if let some eq ← expandSrcAppendPrefixFromLCtx? b xs ys then
        let some (_, _, rhs) := (← inferType eq).eq? | return .blocked #[m!"{c1} (guard)"]
        return .rewrite rhs eq m!"expand {src} via append hypothesis" (fun _ => pure none)
    return .blocked #[m!"{c1} (guard)"]
  let p2 ← match ← FC.discharge? c2 with
    | some p2 => pure p2
    | none =>
      if (← FC.solverProve? (mkNot c2)).isSome then
        return .blocked #[m!"{c2} (refuted)"]
      FC.newPure c2
  let sc ← FC.getSC
  let useBytesWord := FC.framecalc.bytesWord.get (← getOptions)
  if isZero then
    if let some (sLhs, sRhs) := FC.listAppendView? xs then
      let sLhsLen ← mkAppM ``List.length #[sLhs]
      let hl? ←
        if sLhsLen == len then pure (some (← mkEqRefl sLhsLen))
        else FC.discharge? (← mkEq sLhsLen len)
      if let some hl := hl? then
        let eq ← mkAppM ``LeanQbe.T.FC.bytes_append_split #[b, sLhs, sRhs, len, hl, p2]
        let some (_, _, rhs) := (← inferType eq).eq? | return .noProgress
        let fold : FC.Fold := fun outs => do
          let #[mid, suf] := outs | return none
          let some (_, zs) := bytesView? mid | return none
          let some (_, sufBs) := bytesView? suf | return none
          unless sufBs == sRhs do return none
          let hz ← mkFreshExprMVar (← mkEq (← mkAppM ``List.length #[zs]) len)
          let eq ← mkAppM ``LeanQbe.T.FC.bytes_append_replace #[b, sLhs, sRhs, zs, len, hl, hz, p2]
          let some (_, lhs, rhs) := (← inferType eq).eq? | return none
          return some (lhs, ← FC.eqImp sc.memTy rhs eq, #[hz])
        return .rewrite rhs eq m!"split append {src} at length {len}" fold
    let isStandIn := ys.isMVar && (← get).standIns.any (·.2 == ys.mvarId!)
    let sliceE ← mkAppM ``List.take #[len, xs]
    let eq ← match ← tryRewriteWordsToBytesSlice? xs off len p1 true with
      | some (mid, hmid, _) =>
        mkAppM ``LeanQbe.T.FC.bytes_prefix_rw #[b, xs, mid, len, p1, p2, hmid]
      | none =>
        match ← FC.withCtx <|
            Elab.Tactic.Grind.liftGrindM (rewriteFcBytesSym? xs sliceE) with
        | some (mid, hmid) =>
          let (mid, hmid) ← if isStandIn then
            match ← FC.withCtx (reduceMidProjProof? mid) with
            | some (mid', hm') => pure (mid', ← FC.withCtx (mkEqTrans hmid hm'))
            | none => pure (mid, hmid)
          else pure (mid, hmid)
          mkAppM ``LeanQbe.T.FC.bytes_prefix_rw #[b, xs, mid, len, p1, p2, hmid]
        | none =>
          mkAppM ``LeanQbe.T.FC.bytes_prefix #[b, xs, len, p1, p2]
    let some (_, _, rhs) := (← inferType eq).eq? | return .noProgress
    let fold : FC.Fold := fun outs => do
      let #[mid, suf] := outs | return none
      let some (_, ys') := bytesView? mid | return none
      let some (_, sufBs) := bytesView? suf | return none
      let dropE ← mkAppM ``List.drop #[len, xs]
      unless sufBs == dropE do return none
      let hy ← mkFreshExprMVar (← mkEq (← mkAppM ``List.length #[ys']) len)
      let repE ← mkAppM ``HAppend.hAppend #[ys', dropE]
      let eq ← match ← tryRewriteBytesWordReplace? xs ys' off len p1 true useBytesWord none with
        | some (res, hres) =>
          mkAppM ``LeanQbe.T.FC.bytes_prefix_replace_rw #[b, xs, ys', res, len, p1, hy, p2, hres]
        | none =>
          match ← rewriteFcBytesSym? xs repE with
          | some (res, hres) =>
            mkAppM ``LeanQbe.T.FC.bytes_prefix_replace_rw #[b, xs, ys', res, len, p1, hy, p2, hres]
          | none =>
            mkAppM ``LeanQbe.T.FC.bytes_prefix_replace #[b, xs, ys', len, p1, hy, p2]
      let some (_, lhs, rhs) := (← inferType eq).eq? | return none
      return some (lhs, ← FC.eqImp sc.memTy rhs eq, #[hy])
    return .rewrite rhs eq m!"slice {src} at offset 0, length {len}" fold
  let isStandIn := ys.isMVar && (← get).standIns.any (·.2 == ys.mvarId!)
  let sliceE ← mkAppM ``List.take #[len, ← mkAppM ``List.drop #[off, xs]]
  let mut pModWords? : Option Expr := none
  let eq ← match ← tryRewriteWordsToBytesSlice? xs off len p1 false with
    | some (mid, hmid, pm?) =>
      pModWords? := pm?
      mkAppM ``LeanQbe.T.FC.bytes_slice_rw #[b, xs, mid, off, len, p1, p2, hmid]
    | none =>
      match ← FC.withCtx <|
          Elab.Tactic.Grind.liftGrindM (rewriteFcBytesSym? xs sliceE) with
      | some (mid, hmid) =>
        let (mid, hmid) ← if isStandIn then
          match ← FC.withCtx (reduceMidProjProof? mid) with
          | some (mid', hm') => pure (mid', ← FC.withCtx (mkEqTrans hmid hm'))
          | none => pure (mid, hmid)
        else pure (mid, hmid)
        mkAppM ``LeanQbe.T.FC.bytes_slice_rw #[b, xs, mid, off, len, p1, p2, hmid]
      | none =>
        mkAppM ``LeanQbe.T.FC.bytes_slice #[b, xs, off, len, p1, p2]
  let some (_, _, rhs) := (← inferType eq).eq? | return .noProgress
  let pModSaved := pModWords?
  let fold : FC.Fold := fun outs => do
    let #[mid, pre, suf] := outs | return none
    let some (_, ys') := bytesView? mid | return none
    let some (_, preBs) := bytesView? pre | return none
    let some (_, sufBs) := bytesView? suf | return none
    let takeE ← mkAppM ``List.take #[off, xs]
    let dropE ← mkAppM ``List.drop #[← mkAppM ``HAdd.hAdd #[off, len], xs]
    unless preBs == takeE do return none
    unless sufBs == dropE do return none
    let hy ← mkFreshExprMVar (← mkEq (← mkAppM ``List.length #[ys']) len)
    let repE ← mkAppM ``HAppend.hAppend #[← mkAppM ``HAppend.hAppend #[takeE, ys'], dropE]
    let eq ← match ← tryRewriteBytesWordReplace? xs ys' off len p1 false useBytesWord pModSaved with
      | some (res, hres) =>
        mkAppM ``LeanQbe.T.FC.bytes_slice_replace_rw
          #[b, xs, ys', res, off, len, p1, hy, p2, hres]
      | none =>
        match ← rewriteFcBytesSym? xs repE with
        | some (res, hres) =>
          mkAppM ``LeanQbe.T.FC.bytes_slice_replace_rw
            #[b, xs, ys', res, off, len, p1, hy, p2, hres]
        | none =>
          mkAppM ``LeanQbe.T.FC.bytes_slice_replace #[b, xs, ys', off, len, p1, hy, p2]
    let some (_, lhs, rhs) := (← inferType eq).eq? | return none
    return some (lhs, ← FC.eqImp sc.memTy rhs eq, #[hy])
  return .rewrite rhs eq m!"slice {src} at offset {off}, length {len}" fold

def bytesSliceImpl : FC.FrameProc := fun inp =>
    FC.withSolverCaller .bytes do
  let some (b, xs) := bytesView? inp.src | return .noProgress
  let tgt ← instantiateMVars inp.tgt
  let some (a, ys) := bytesView? tgt | return .noProgress
  if ys.isAppOfArity ``List.nil 1 then return .noProgress
  if let some (tLhs, tRhs) := FC.listAppendView? ys then
    if (FC.listAppendView? xs).isNone then
      if let some eq ← expandSrcAppendFromLCtx? b xs a tLhs tRhs then
        let some (_, _, rhs) := (← inferType eq).eq? | return .noProgress
        return .rewrite rhs eq m!"expand {inp.src} via append hypothesis" (fun _ => pure none)
  let some len ← targetLen? ys | return .noProgress
  let mayOwnAddr ← FC.addrMayOwnAddrHookRef.get
  unless ← mayOwnAddr b a do
    if framecalc.addr.pruneCheck.get (← getOptions) then
      let st0 ← get
      let b0 : Lean.Elab.Tactic.Grind.SavedState ←
        (saveState : Lean.Elab.Tactic.Grind.GrindTacticM _)
      let res ← bytesSliceOffset inp.src b xs a ys len
      FC.rollbackTo st0 b0
      if let .rewrite .. := res then
        FC.recordFalsePrune m!"bytesSlice pruned {b} vs {a} but succeeded"
    return .noProgress
  bytesSliceOffset inp.src b xs a ys len

/-- Target procedure for `bytes a ys`:
* a zero-length target (concrete `[]` / provably empty, or existential with `len = 0`) is `emp`;
* a syntactic append `bytes a (lhs ++ rhs)` (ground or with metavariables inside `lhs`/`rhs`)
  splits via `bytes_append_imp`/`bytes_append_imp_len` into `bytes a lhs ⋆ bytes (a + |lhs|) rhs`
  with `|lhs| + |rhs| ≤ 2^64` queued as a pure obligation (discharged once pieces match);
* otherwise, for existential `bytes a ?Y` whose length is known from a coupled goal, if a source
  buffer `bytes b xs` contains `a` at offset `off` (`off < |xs|`) and `|xs| ≤ off + len`
  (excluding provably-empty or exact-length prefixes when `off = 0`, and single-buffer slices
  `off + len ≤ |xs|` when `off > 0`), split the target at `a + (|xs| - off)` as
  `bytes a ?X₁ ⋆ bytes (a + |?X₁|) ?X₂` with `?Y := ?X₁ ++ ?X₂`, so pass 1 and `bytesSlice` handle
  the pieces one by one (including possibly-0 trailing/padding pieces). -/
private def tryBytesMergeSrc (a ys listTy len : Expr) (fastProp : Bool)
    (lenNat? : Option (Nat × Option Expr)) (s : Expr) :
    FC.GrindContextM (Option FC.TProcResult) := do
  let some (b, xs) := bytesView? s | return none
  let xl ← mkAppM ``List.length #[xs]
  let (isZero, off) ←
    if FC.framecalc.canonAddr.get (← getOptions) then
      if b == a then
        pure (true, mkNatLit 0)
      else
        match ← (← FC.Addr.canonFocusIndexHookRef.get) b a 1 with
        | .winner k _ => pure (FC.natLit? k == some 0, k)
        | .blocked _ _ => return none
        | .notCandidate =>
          unless ← FC.withCtx (FC.Addr.mayEq b a) do return none
          if (← FC.proveArgEq? b a).isSome then pure (true, mkNatLit 0) else return none
    else
      match ← FC.Addr.offsetChecked? b a with
      | some off =>
        if FC.natLit? off == some 0 then
          pure (true, off)
        else if off.isAppOfArity ``BitVec.toNat 2 then
          if (← FC.proveArgEq? b a).isSome then pure (true, mkNatLit 0) else return none
        else
          pure (false, off)
      | none =>
        unless ← FC.withCtx (FC.Addr.mayEq b a) do return none
        if (← FC.proveArgEq? b a).isSome then pure (true, mkNatLit 0) else return none
  unless isZero do
    if off == xl then return none
    let some _ ← FC.discharge? (← mkAppM ``LT.lt #[off, xl]) | return none
  let endOff ← if isZero then pure len else mkAppM ``HAdd.hAdd #[off, len]
  let some _ ← FC.discharge? (← mkAppM ``LE.le #[xl, endOff]) | return none
  if isZero then
    if xl == len then return none
    let xlNat? ← if fastProp then FC.evalNatViaEGraph? xl else pure none
    match xlNat? with
    | some (0, _) => return none
    | some _ => pure ()
    | none => if (← FC.discharge? (← mkEq xl (mkNatLit 0))).isSome then return none
    match xlNat?, lenNat? with
    | some (n1, _), some (n2, _) => if n1 == n2 then return none
    | _, _ => if (← FC.discharge? (← mkEq xl len)).isSome then return none
  else
    if (← FC.discharge? (← mkAppM ``LE.le #[endOff, xl])).isSome then return none
  let takeLen ← if isZero then pure xl else mkAppM ``HSub.hSub #[xl, off]
  let x1 ← FC.newUnknown listTy `pre
  let x2 ← FC.newUnknown listTy `suf
  ys.mvarId!.assign (← mkAppM ``HAppend.hAppend #[x1, x2])
  -- lengths of the pieces, as coupled goals (they guide matching and slicing)
  discard <| FC.newPure (← mkEq (← mkAppM ``List.length #[x1]) takeLen)
  let remLen ← mkAppM ``HSub.hSub #[len, takeLen]
  discard <| FC.newPure (← mkEq (← mkAppM ``List.length #[x2]) remLen)
  let hfit ← FC.newPure (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd
    #[← mkAppM ``List.length #[x1], ← mkAppM ``List.length #[x2]],
    ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]])
  let a2 ← mkAppM ``HAdd.hAdd
    #[a, ← mkAppM ``BitVec.ofNat #[mkNatLit 64, ← mkAppM ``List.length #[x1]]]
  let P ← mkAppM ``Std.ExtHashMap.sep
    #[← mkAppM ``LeanQbe.T.bytes #[a, x1], ← mkAppM ``LeanQbe.T.bytes #[a2, x2]]
  let imp ← mkAppM ``LeanQbe.T.FC.bytes_append_imp #[a, x1, x2, hfit]
  return some (.split P imp m!"merge at {a}")

def bytesMergeImpl : FC.TargetProc := fun inp =>
    FC.withSolverCaller .bytes do
  let tgt ← instantiateMVars inp.tgt
  let some (a, ys) := bytesView? tgt | return .noProgress
  if ys.isAppOfArity ``List.nil 1 then
    let sc ← FC.getSC
    let imp ← mkAppM ``LeanQbe.T.FC.bytes_nil_imp #[a]
    return .split sc.empE imp m!"empty buffer at {a}"
  let fastProp := (← get).cfg.fastProp
  if !(← FC.isUnknown ys) then
    if !ys.hasExprMVar then
      let yl ← mkAppM ``List.length #[ys]
      let p0? ← match (← if fastProp then FC.evalNatViaEGraph? yl else pure none) with
        | some (0, some pf) => pure (some pf)
        | some (0, none) => FC.discharge? (← mkEq yl (mkNatLit 0))
        | some _ => pure none
        | none => FC.discharge? (← mkEq yl (mkNatLit 0))
      if let some p0 := p0? then
        let sc ← FC.getSC
        let imp ← mkAppM ``LeanQbe.T.FC.bytes_len0_imp #[a, ys, p0]
        return .split sc.empE imp m!"empty buffer at {a}"
    if let some (lhs, rhs) := FC.listAppendView? ys then
      let lhsLen ← mkAppM ``List.length #[lhs]
      let rhsLen ← mkAppM ``List.length #[rhs]
      let hfit ← FC.newPure (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[lhsLen, rhsLen],
        ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]])
      let lhsNat? ←
        if !lhs.hasExprMVar && fastProp then FC.evalNatViaEGraph? lhsLen else pure none
      let (a2, imp) ← match lhsNat? with
        | some (n, some hn) =>
          let nLit := mkNatLit n
          let a2 ← mkAppM ``HAdd.hAdd #[a, ← mkAppM ``BitVec.ofNat #[mkNatLit 64, nLit]]
          let imp ← mkAppM ``LeanQbe.T.FC.bytes_append_imp_len #[a, lhs, rhs, nLit, hn, hfit]
          pure (a2, imp)
        | _ =>
          let a2 ← mkAppM ``HAdd.hAdd #[a, ← mkAppM ``BitVec.ofNat #[mkNatLit 64, lhsLen]]
          let imp ← mkAppM ``LeanQbe.T.FC.bytes_append_imp #[a, lhs, rhs, hfit]
          pure (a2, imp)
      let P ← mkAppM ``Std.ExtHashMap.sep
        #[← mkAppM ``LeanQbe.T.bytes #[a, lhs], ← mkAppM ``LeanQbe.T.bytes #[a2, rhs]]
      return .split P imp m!"split append at {a}"
    return .noProgress
  let some len ← targetLen? ys | return .noProgress
  let listTy ← inferType ys
  let lenNat? ← if fastProp then FC.evalNatViaEGraph? len else pure none
  let isLenZero ← match lenNat? with
    | some (0, _) => pure true
    | some _ => pure false
    | none => pure (← FC.discharge? (← mkEq len (mkNatLit 0))).isSome
  if isLenZero then
    ys.mvarId!.assign (← mkAppOptM ``List.nil #[listTy.appArg!])
    let sc ← FC.getSC
    let imp ← mkAppM ``LeanQbe.T.FC.bytes_nil_imp #[a]
    return .split sc.empE imp m!"empty buffer at {a}"
  -- Try exact-address (`b == a`), then same E-graph bucket, then relevant `otherSrcs`.
  let mut exactSrcs := #[]
  let mut bucketSrcs := #[]
  let mut otherSrcs := #[]
  let bucketKey ← FC.addrBaseBucketKeyHookRef.get
  let mayOwnAddr ← FC.addrMayOwnAddrHookRef.get
  let tgtKey? ← bucketKey a
  for s in inp.srcs do
    let some (b, _) := bytesView? s | continue
    if b == a then exactSrcs := exactSrcs.push s
    else
      let sameBucket ← match tgtKey? with
        | some tk => pure ((← bucketKey b) == some tk)
        | none => pure false
      if sameBucket then bucketSrcs := bucketSrcs.push s
      else otherSrcs := otherSrcs.push s
  for s in exactSrcs ++ bucketSrcs ++ otherSrcs do
    let some (b, _) := bytesView? s | continue
    if b != a then
      unless ← mayOwnAddr b a do
        if framecalc.addr.pruneCheck.get (← getOptions) then
          let st0 ← get
          let b0 : Lean.Elab.Tactic.Grind.SavedState ←
            (saveState : Lean.Elab.Tactic.Grind.GrindTacticM _)
          let res? ← tryBytesMergeSrc a ys listTy len fastProp lenNat? s
          FC.rollbackTo st0 b0
          if res?.isSome then
            FC.recordFalsePrune m!"bytesMerge pruned {b} vs {a} but succeeded"
        continue
    if let some res ← tryBytesMergeSrc a ys listTy len fastProp lenNat? s then
      return res
  return .noProgress

end FC.Bytes

end
