/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
public meta import Lean
public meta import Lean.Elab.Tactic.Basic

/-!
# Hint-Unfolding & Slice Elaborator (`Bitblast.Build.CertElab`)

Holds `kb_hints_unfold` and `def_kb_hints_slice` in an `[M3]`-allowlisted `*Elab` module while
keeping `Bitblast/Build/CertHelpers.lean` zero-`meta` (`<= 52` `[M3]`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.CertElab

open LeanQbe.T.Examples.Bitblast.Build.CertHelpers
open Lean Elab Tactic Meta Command

private meta def proveKbHintsUnfold (pfx : Name) : TacticM Unit := do
  let decNm := pfx ++ `_decH
  let rbtNm := pfx ++ `_rBTrie
  let mkNm := pfx ++ `_mkBTGo
  let env ← getEnv
  let legacyInline := env.contains rbtNm && env.contains mkNm
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let some (_, lhs, _) := tgt.consumeMData.eq?
    | throwError "kb_hints_unfold: goal is not eq{indentExpr tgt}"
  let mut toUnfold : Array Name := #[]
  let mut seen : NameSet := {}
  let mut queue : List Name := lhs.getUsedConstants.toList
  while !queue.isEmpty do
    let c := queue.head!
    queue := queue.tail!
    let skipDec := legacyInline && (c == decNm || c == rbtNm || c == mkNm)
    if !seen.contains c && pfx.isPrefixOf c && !skipDec then
      seen := seen.insert c
      toUnfold := toUnfold.push c
      if let some ci := env.find? c then
        if let some val := ci.value? then
          for d in val.getUsedConstants do
            if pfx.isPrefixOf d && !seen.contains d then
              queue := d :: queue
  let deltaList ← toUnfold.mapM (fun n =>
    `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident))
  if legacyInline then
    let mkRep ← Elab.Term.elabTerm
      (← `(fun i t f acc => btFuel (t + f + 1) i t f acc)) none
    let some decInfo := env.find? decNm | throwError "unknown {decNm}"
    let some decBody := decInfo.value? | throwError "no value for {decNm}"
    let decWithRbt ← Meta.deltaExpand decBody (· == rbtNm)
    let decFuel := decWithRbt.replace
      (fun e => if e.isConstOf mkNm then some mkRep else none)
    let hDecTy ← mkEq (mkConst decNm) decFuel
    let hDecMVar ← mkFreshExprMVar hDecTy
    let gs ← getGoals
    setGoals [hDecMVar.mvarId!]
    evalTactic (← `(tactic|
      (have h_mk : $(mkIdent mkNm) = fun i t f acc => btFuel (t + f + 1) i t f acc :=
        btFuel_mk $(mkIdent mkNm)
          (fun i t f acc => by conv => lhs; unfold $(mkIdent mkNm); rfl)
       funext chunks
       dsimp only [$(mkIdent decNm):ident, $(mkIdent rbtNm):ident]
       rw [h_mk]
       try rfl)))
    setGoals gs
    let g' ← goal.assert (Name.mkSimple "h_dec") hDecTy hDecMVar
    let (_, g'') ← g'.intro1P
    replaceMainGoal [g'']
    if !deltaList.isEmpty then
      evalTactic (← `(tactic| dsimp only [$[$deltaList],*]))
    evalTactic (← `(tactic| try rw [h_dec]))
  else
    if !deltaList.isEmpty then
      evalTactic (← `(tactic| dsimp only [$[$deltaList],*]))
  let goal' ← getMainGoal
  let tgt' ← instantiateMVars (← goal'.getType)
  let some (α, lhs', rhs') := tgt'.consumeMData.eq?
    | throwError "kb_hints_unfold: goal is not eq{indentExpr tgt'}"
  if lhs'.hasExprMVar || rhs'.hasExprMVar then
    throwError "kb_hints_unfold: goal contains metavariables"
  let u ← getLevel α
  goal'.assign (mkApp2 (mkConst ``Eq.refl [u]) α lhs')
  replaceMainGoal []

/-- Close `lhs = chunksHints ...` for oracle prefix `mod` by swapping `_decH`'s `_mkBTGo` with
`btFuel` once before unfolding `mod.hints` / `mod.hint_*` and running kernel `Eq.refl`. -/
elab "kb_hints_unfold" mod:ident : tactic =>
  proveKbHintsUnfold mod.getId

private meta def rootIdent (n : Name) : Ident :=
  mkIdent (`_root_ ++ n)

private meta partial def parseListConstNames (e : _root_.Lean.Expr)
    (acc : Array Name := #[]) : MetaM (Option (Array Name)) := do
  let e := (← Meta.whnf e).consumeMData
  if e.isAppOfArity ``List.nil 1 then
    return some acc
  else if e.isAppOfArity ``List.cons 3 then
    let h := (e.getArg! 1).consumeMData
    let some c := (if h.isConst then some h.constName! else none) | return none
    parseListConstNames (e.getArg! 2) (acc.push c)
  else
    return none

private meta def parseTermListLit (t : Term) : CommandElabM (Array Term) := do
  match t with
  | `([$ts:term,*]) => return ts.getElems
  | _ => throwErrorAt t "expected list literal `[...]`"

private meta def parseNatListLit (t : Term) : CommandElabM (Array Nat) := do
  let ts ← parseTermListLit t
  ts.mapM fun x => do
    let some n := x.raw.isNatLit? | throwErrorAt x "expected Nat literal"
    return n

private meta def parseKvs (cmd : String) (allowed : List Name)
    (ks : TSyntaxArray `ident) (vs : TSyntaxArray `term) :
    CommandElabM (Array (Name × Term)) := do
  let mut out : Array (Name × Term) := #[]
  for kStx in ks, v in vs do
    let k := kStx.getId
    if !allowed.contains k then
      throwErrorAt kStx "{cmd}: unknown option '{k}'"
    if out.any (·.1 == k) then
      throwErrorAt kStx "{cmd}: duplicate option '{k}'"
    out := out.push (k, v)
  return out

private meta def optTerm (kvs : Array (Name × Term)) (k : Name) : Option Term :=
  (kvs.find? (·.1 == k)).map (·.2)

private meta def reqTerm (cmd : String) (kvs : Array (Name × Term)) (k : Name) :
    CommandElabM Term := do
  let some v := optTerm kvs k | throwError "{cmd}: missing required option '{k}'"
  return v

private meta def reqIdent (cmd : String) (kvs : Array (Name × Term)) (k : Name) :
    CommandElabM Ident := do
  let t ← reqTerm cmd kvs k
  if t.raw.isIdent then return ⟨t.raw⟩
  throwErrorAt t "{cmd}: '{k}' must be an identifier"

private meta def optIdent (cmd : String) (kvs : Array (Name × Term)) (k : Name) :
    CommandElabM (Option Ident) := do
  match optTerm kvs k with
  | some t =>
    if t.raw.isIdent then return some ⟨t.raw⟩
    throwErrorAt t "{cmd}: '{k}' must be an identifier"
  | none => return none

private meta def resolveOracleHints (oracle : Ident) : CommandElabM (Name × Name) := do
  let hintsId := mkIdent (Name.str oracle.getId "hints")
  let fullHints ← liftCoreM <| Lean.resolveGlobalConstNoOverload hintsId
  return (fullHints.getPrefix, fullHints)

private meta def foldAppendTerms (ts : Array Term) : CommandElabM Term := do
  if ts.isEmpty then throwError "foldAppendTerms: empty array"
  let mut acc := ts.back!
  for i in [1:ts.size] do
    let idx := ts.size - 1 - i
    acc ← `(($(ts[idx]!)) ++ ($acc))
  return acc

private meta def emitSliceProof
    (target : Term) (oracle : Ident) (offset : Nat)
    (counts : Array Nat) (segs : Array Term) (segsExpr? : Option Term)
    (lhs? : Option Ident) (thmId : Ident) :
    CommandElabM Unit := do
  if counts.isEmpty || counts.size != segs.size then
    throwError "def_kb_hints_slice: counts and segs must be non-empty and equal length"
  let (oraclePfx, fullHints) ← resolveOracleHints oracle
  let env ← getEnv
  let some ci := env.find? fullHints | throwError "unknown oracle hints '{fullHints}'"
  let some val := ci.value? | throwError "oracle hints '{fullHints}' has no value"
  let some allHints ← liftCoreM <| Meta.MetaM.run' <| parseListConstNames val
    | throwError "oracle hints '{fullHints}' is not a literal constant list"
  let total := counts.foldl (· + ·) 0
  if offset + total > allHints.size then
    throwError "def_kb_hints_slice: [{offset}..{offset + total}] out of range ({allHints.size})"
  let mut pos := offset
  let mut flatIds : Array Term := #[]
  let mut groupTerms : Array Term := #[]
  let mut partIds : Array Ident := #[]
  let oraclePfxId := mkIdent oraclePfx
  for i in [:counts.size] do
    let c := counts[i]!
    let mut gIds : Array Term := #[]
    for j in [:c] do
      let hintId : Term := rootIdent allHints[pos + j]!
      flatIds := flatIds.push hintId
      gIds := gIds.push hintId
    pos := pos + c
    let gTerm ← `([$[$gIds],*])
    groupTerms := groupTerms.push gTerm
    let pId := mkIdent (Name.mkSimple s!"_h_{thmId.getId}_{i}")
    partIds := partIds.push pId
    let segTerm := segs[i]!
    elabCommand (← `(command|
      private theorem $pId :
          $gTerm = LeanQbe.T.chunksHints (($segTerm).chunks) := by
        kb_hints_unfold $oraclePfxId))
  if let some lhsId := lhs? then
    elabCommand (← `(command|
      @[expose] def $lhsId : List ($target).toIsa.Hints := [$[$flatIds],*]))
  let lhsHead : Term := match lhs? with
    | some l => l
    | none => rootIdent fullHints
  let rhsSegs : Term := segsExpr?.getD (← `([$[$segs],*]))
  let mut tacs : Array (TSyntax `tactic) := #[]
  if counts.size == 1 then
    tacs := #[← `(tactic|
      exact LeanQbe.T.Examples.Bitblast.Build.CertHelpers.hints_singleton_eq
        (T := $target) $(partIds[0]!))]
  else
    let nested ← foldAppendTerms groupTerms
    tacs := tacs.push (← `(tactic| change $nested = _))
    for i in [:partIds.size - 1] do
      tacs := tacs.push (← `(tactic|
        refine LeanQbe.T.Examples.Bitblast.Build.CertHelpers.hints_cons_eq (T := $target) ?_ ?_))
      tacs := tacs.push (← `(tactic| exact $(partIds[i]!)))
    tacs := tacs.push (← `(tactic|
      exact LeanQbe.T.Examples.Bitblast.Build.CertHelpers.hints_singleton_eq
        (T := $target) $(partIds.back!)))
  elabCommand (← `(command|
    theorem $thmId :
        $lhsHead = LeanQbe.T.chunksHints (LeanQbe.T.SegChunks.allChunks $rhsSegs) := by
      $[$tacs]*))

/-- Proves `lhs = chunksHints (SegChunks.allChunks segs)` by slicing `oracle.hints` at `offset`
according to `counts` and discharging each chunk via `kb_hints_unfold`. -/
syntax "def_kb_hints_slice " ("(" ident " := " term ")")* : command

elab_rules : command
  | `(command| def_kb_hints_slice $[($ks:ident := $vs:term)]*) => do
    let allowed := [`target, `oracle, `offset, `counts, `segs, `segsExpr, `lhs, `thm]
    let kvs ← parseKvs "def_kb_hints_slice" allowed ks vs
    let target ← reqTerm "def_kb_hints_slice" kvs `target
    let oracle ← reqIdent "def_kb_hints_slice" kvs `oracle
    let offset ← match optTerm kvs `offset with
      | some t =>
        let some n := t.raw.isNatLit? | throwErrorAt t "offset must be a Nat literal"
        pure n
      | none => pure 0
    let counts ← parseNatListLit (← reqTerm "def_kb_hints_slice" kvs `counts)
    let segs ← parseTermListLit (← reqTerm "def_kb_hints_slice" kvs `segs)
    let segsExpr? := optTerm kvs `segsExpr
    let lhs? ← optIdent "def_kb_hints_slice" kvs `lhs
    let thmId ← reqIdent "def_kb_hints_slice" kvs `thm
    emitSliceProof target oracle offset counts segs segsExpr? lhs? thmId

end LeanQbe.T.Examples.Bitblast.Build.CertElab
