module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Parser
public import LeanQbe.T.Frontend.C0.Layout
public import LeanQbe.T.Frontend.C0.Lower
public import LeanQbe.T.Frontend.C0.ConstTableElab
public import LeanQbe.T.Notation
public meta import LeanQbe.T.Frontend.C0.Syntax
public meta import LeanQbe.T.Frontend.C0.Parser
public meta import LeanQbe.T.Frontend.C0.Layout
public meta import LeanQbe.T.Frontend.C0.Lower
public meta import LeanQbe.T.Frontend.C0.ConstTableElab
public meta import LeanQbe.T.Notation
public meta import Lean.Elab.Command
public meta import Lean.Util.ShareCommon

/-!
# C0 Direct PHOAS Elaborator, `c0_decl!`, `c0_file!`, and `#c0_shape`

Elaborates lowered C0 functions (`LFn`) directly into kernel `LeanQbe.T.Fn` definitions using
projection lambdas (`Prod.fst`/`Prod.snd`) and explicit `Op.mk` applications
(matching `Notation.lean`'s elaboration strategy),
checks acyclic `Module` ordering, and registers `#c0_shape` metadata for proof authors.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0

open Lean Elab Command Term Meta
open LeanQbe.T
open LeanQbe.T.Notation

/-! ## `#c0_shape`, `c0_header!`, and `#c0_audit` Environment Extensions -/

meta initialize c0ShapeExt :
    SimpleScopedEnvExtension (Name × FnShape) (NameMap FnShape × Std.HashMap String FnShape) ←
  registerSimpleScopedEnvExtension {
    name := `LeanQbe.T.Frontend.C0.c0ShapeExt
    initial := ({}, {})
    addEntry := fun (byLean, byC) (nm, sh) => (byLean.insert nm sh, byC.insert sh.name sh)
  }

meta initialize c0HeaderExt :
    SimpleScopedEnvExtension (String × String) (Std.HashMap String String) ←
  registerSimpleScopedEnvExtension {
    name := `LeanQbe.T.Frontend.C0.c0HeaderExt
    initial := {}
    addEntry := fun map (k, v) => map.insert k v
  }

/-- Retrieve all currently registered C0 headers from the environment. -/
meta def getC0Headers (env : Lean.Environment) : Std.HashMap String String :=
  c0HeaderExt.getState env

/-- Transient per-module `LFn` cache mapping `<fn>_body` names to lowered `LFn` ASTs so
`ProjectElab` can emit `c0_wf_of_denote` without kernel `toTFlat` reification (`0` `.olean` B). -/
meta initialize c0LFnExt : EnvExtension (NameMap LFn) ←
  registerEnvExtension (pure {})

/-- Transient per-module `ShareCommon.State` (`0` `.olean` B) so all C0/C++0 PHOAS bodies,
`TFlat` witnesses, types, and `Wf` proofs elaborated in the same module share a single
in-memory `Lean.Expr` DAG for `.olean` / `.olean.private` compaction. -/
meta initialize c0ShareCommonExt :
    EnvExtension (ShareCommon.State Lean.ShareCommon.objectFactory) ←
  registerEnvExtension (pure default) (asyncMode := .local)

/-- Hash-cons `a` against the per-module `c0ShareCommonExt` DAG (falling back to standalone
`Lean.ShareCommon.shareCommon` if dependency recording is active). -/
meta def c0ShareCommon {m : Type → Type} [Monad m] [MonadEnv m] {α : Type} (a : α) : m α := do
  let env ← getEnv
  if env.isRecordingDeps then
    return ShareCommon.shareCommon a
  let st := c0ShareCommonExt.getState env
  modifyEnv fun e => c0ShareCommonExt.setState e default
  let (a', st') := st.shareCommon a
  modifyEnv fun e => c0ShareCommonExt.setState e st'
  return a'

/-- Upstream provenance metadata captured from `#pragma c0_upstream`. -/
meta structure Provenance : Type where
  loc : String
  upstreamFn : String
  deriving Repr, BEq, Inhabited

/-- Function fidelity classification. -/
meta inductive FnTag : Type
  | fidelity
  | extension
  | unannotated
  deriving Repr, BEq, Inhabited

meta def FnTag.toString : FnTag → String
  | .fidelity => "@fidelity"
  | .extension => "@extension"
  | .unannotated => "@unannotated"

/-- Single loop audit verdict. -/
meta inductive LoopAuditVerdict : Type
  | okBoundedByPragma (reason : String)
  | okTickGuarded (detail : String)
  | okTickUpdated (detail : String)
  | okConstantBound (bound : Nat)
  | violationUnboundedLoop (detail : String)
  deriving Repr, BEq, Inhabited

meta def LoopAuditVerdict.isOk : LoopAuditVerdict → Bool
  | .violationUnboundedLoop _ => false
  | _ => true

/-- Audit record for a single loop. -/
meta structure LoopAudit : Type where
  loopIndex : Nat
  loopKind : String
  condStr : String
  verdict : LoopAuditVerdict
  deriving Repr, BEq, Inhabited

/-- Audit report for a single function. -/
meta structure FnAuditReport : Type where
  fnName : String
  provenance : Option Provenance := none
  tag : FnTag := .unannotated
  directCallees : List String := []
  reachableCallees : List String := []
  extensionCallsReachable : List String := []
  loops : List LoopAudit := []
  isFidelityClean : Bool := true
  hasLoopViolations : Bool := false
  deriving Repr, BEq, Inhabited

/-- Module audit report aggregating all functions. -/
meta structure ModuleAuditReport : Type where
  moduleName : String
  fnReports : List FnAuditReport := []
  totalFns : Nat := 0
  passedFns : Nat := 0
  hasViolations : Bool := false
  deriving Repr, BEq, Inhabited

/-- Formatted display for a function audit report. -/
meta def FnAuditReport.format (r : FnAuditReport) : String :=
  let provStr := match r.provenance with
    | some p => s!"{p.loc} ({p.upstreamFn})"
    | none => "(unannotated)"
  let tagStr := r.tag.toString
  let extStr :=
    if r.tag == .extension then
      "N/A (@extension function)"
    else if r.extensionCallsReachable.isEmpty then
      "PASS (0 @extension calls reachable)"
    else
      s!"FAIL (reaches @extension: {String.intercalate ", " r.extensionCallsReachable})"
  let loopLines :=
    if r.loops.isEmpty then
      ["  (no loops in function body)"]
    else
      r.loops.map fun l =>
        let vStr := match l.verdict with
          | .okBoundedByPragma reason => s!"[PASS: bounded] {reason}"
          | .okTickGuarded msg => s!"[PASS: tick-guarded] {msg}"
          | .okTickUpdated msg => s!"[PASS: tick-updated] {msg}"
          | .okConstantBound b => s!"[PASS: constant-bound <= {b}]"
          | .violationUnboundedLoop msg => s!"[FAIL: UNBOUNDED] {msg}"
        s!"  - Loop #{l.loopIndex} ({l.loopKind}): {vStr}\n    guard: {l.condStr}"
  let overallPass := r.isFidelityClean && !r.hasLoopViolations
  let statusStr :=
    if overallPass then
      "PASS (0 violations)"
    else
      let fidErr :=
        if !r.isFidelityClean then
          [s!"fidelity violation ({r.extensionCallsReachable.length} ext calls)"]
        else []
      let loopErr :=
        if r.hasLoopViolations then
          let violCount := (r.loops.filter (fun l => !l.verdict.isOk)).length
          [s!"{violCount} loop tick-accounting violation(s)"]
        else []
      s!"FAIL ({String.intercalate ", " (fidErr ++ loopErr)})"
  s!"============================================================\n" ++
  s!"C0 Audit Report: {r.fnName}\n" ++
  s!"============================================================\n" ++
  s!"* Provenance:  {provStr}\n" ++
  s!"* Tag:         {tagStr}\n" ++
  s!"* Extensions:  {extStr}\n" ++
  s!"* Loops ({r.loops.length}):\n" ++
  String.intercalate "\n" loopLines ++ "\n" ++
  s!"------------------------------------------------------------\n" ++
  s!"Result: {statusStr}\n" ++
  s!"============================================================"

/-- Formatted display for a module audit report. -/
meta def ModuleAuditReport.format (m : ModuleAuditReport) : String :=
  let fnSummaries := m.fnReports.map fun r =>
    let prov := match r.provenance with
      | some p => s!" -> {p.loc}"
      | none => ""
    let status := if r.isFidelityClean && !r.hasLoopViolations then "PASS" else "FAIL"
    s!"  - {r.fnName} [{r.tag.toString}]{prov} -> {status}"
  let statusStr := if !m.hasViolations then "PASS" else "FAIL (violations found)"
  let bodyStr :=
    if fnSummaries.isEmpty then "  (no functions)" else String.intercalate "\n" fnSummaries
  s!"============================================================\n" ++
  s!"C0 Module Audit: {m.moduleName} ({m.passedFns}/{m.totalFns} passed)\n" ++
  s!"============================================================\n" ++
  bodyStr ++ "\n" ++
  s!"------------------------------------------------------------\n" ++
  s!"Overall Module Status: {statusStr}\n" ++
  s!"============================================================"

meta inductive AuditEntry : Type
  | fn (rep : FnAuditReport)
  | mod (rep : ModuleAuditReport)
  deriving Repr, Inhabited

meta initialize c0AuditExt :
    SimpleScopedEnvExtension (Name × AuditEntry)
      (NameMap AuditEntry × Std.HashMap String AuditEntry) ←
  registerSimpleScopedEnvExtension {
    name := `LeanQbe.T.Frontend.C0.c0AuditExt
    initial := ({}, {})
    addEntry := fun (byLean, byC) (nm, ent) =>
      let cName := match ent with
        | .fn rep => rep.fnName
        | .mod rep => rep.moduleName
      (byLean.insert nm ent, byC.insert cName ent)
  }

private meta def toLowerChar (c : Char) : Char :=
  if 'A' <= c && c <= 'Z' then Char.ofNat (c.toNat + 32) else c

private meta def stringContainsCI (haystack needle : String) : Bool :=
  let hcs := haystack.toList.map toLowerChar
  let ncs := needle.toList.map toLowerChar
  if ncs.isEmpty then true
  else
    let rec go : List Char → Bool
      | [] => false
      | cs@(_ :: rest) =>
        if cs.take ncs.length == ncs then true
        else go rest
    go hcs

private meta partial def exprToString : Expr → String
  | .intLit v _ _ => s!"{v}"
  | .floatLit _ => "float"
  | .boolLit b => s!"{b}"
  | .null => "NULL"
  | .var s => s
  | .cast ty e => s!"({c0TypeToString ty}){exprToString e}"
  | .sizeofTy ty => s!"sizeof({c0TypeToString ty})"
  | .sizeofExpr e => s!"sizeof({exprToString e})"
  | .offsetof ty fld => s!"offsetof({c0TypeToString ty}, {fld})"
  | .unary op e => s!"{unaryOpToString op}{exprToString e}"
  | .binary op l r => s!"{exprToString l} {binOpToString op} {exprToString r}"
  | .ternary c t e => s!"{exprToString c} ? {exprToString t} : {exprToString e}"
  | .field e f => s!"{exprToString e}.{f}"
  | .arrow e f => s!"{exprToString e}->{f}"
  | .index a i => s!"{exprToString a}[{exprToString i}]"
  | .call fn args =>
    match parseCallTableCallee? fn, args with
    | some tbl, idx :: rest =>
      s!"{tbl}[{exprToString idx}]({String.intercalate ", " (rest.map exprToString)})"
    | _, _ =>
      s!"{fn}({String.intercalate ", " (args.map exprToString)})"
  | .callInd callee args =>
    s!"({exprToString callee})({String.intercalate ", " (args.map exprToString)})"
where
  c0TypeToString : C0Type → String
    | .u8 => "u8" | .u16 => "u16" | .u32 => "u32" | .u64 => "u64"
    | .i8 => "i8" | .i16 => "i16" | .i32 => "i32" | .i64 => "i64"
    | .bool => "bool" | .void => "void" | .f32 => "f32" | .f64 => "f64"
    | .v4f64 => "v4f64" | .v8f64 => "v8f64"
    | .ptr t => s!"{c0TypeToString t}*"
    | .fnPtr r ps =>
      s!"{c0TypeToString r}(*)({String.intercalate ", " (ps.map c0TypeToString)})"
    | .structRef s => s!"struct {s}"
    | .unionRef s => s!"union {s}"
    | .typedefRef s => s
    | _ => "type"
  unaryOpToString : UnaryOp → String
    | .neg => "-" | .pos => "+" | .bitnot => "~" | .lognot => "!"
    | .deref => "*" | .addrOf => "&"
  binOpToString : BinOp → String
    | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%"
    | .bitand => "&" | .bitor => "|" | .bitxor => "^" | .shl => "<<" | .shr => ">>"
    | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="
    | .logand => "&&" | .logor => "||"

private meta partial def exprVarNames : Expr → List String
  | .var nm => [nm]
  | .cast _ e | .sizeofExpr e | .unary _ e | .field e _ | .arrow e _ => exprVarNames e
  | .binary _ l r => exprVarNames l ++ exprVarNames r
  | .ternary c t e => exprVarNames c ++ exprVarNames t ++ exprVarNames e
  | .index a i => exprVarNames a ++ exprVarNames i
  | .call _ args => args.flatMap exprVarNames
  | .callInd c args => exprVarNames c ++ args.flatMap exprVarNames
  | _ => []

private meta def isTickName (s : String) : Bool :=
  stringContainsCI s "tick"

private meta def isLimitName (s : String) : Bool :=
  stringContainsCI s "lim" || stringContainsCI s "limit" ||
  stringContainsCI s "bound" || stringContainsCI s "budget" || stringContainsCI s "max"

private meta def checkCondTickGuarded (cond : Expr) : Option String :=
  let vars := exprVarNames cond
  let hasTick := vars.any isTickName
  let hasLim := vars.any isLimitName
  if hasTick && hasLim then
    some "guarded by ticks and limit/bound"
  else if hasLim then
    some "guarded by limit/bound variable"
  else if hasTick then
    some "guarded by tick condition"
  else
    none

private meta def checkSmallConstantBound (cond : Expr) : Option Nat :=
  match cond with
  | .binary op (.var _) (.intLit val _ _)
  | .binary op (.cast _ (.var _)) (.intLit val _ _) =>
    if (op == .lt || op == .le || op == .ne) && val > 0 && val ≤ 128 then
      some val.toNat
    else none
  | .binary op (.intLit val _ _) (.var _)
  | .binary op (.intLit val _ _) (.cast _ (.var _)) =>
    if (op == .gt || op == .ge || op == .ne) && val > 0 && val ≤ 128 then
      some val.toNat
    else none
  | _ => none

private meta partial def findSmallConstantBound : Expr → Option Nat
  | .binary .logand l r => findSmallConstantBound l <|> findSmallConstantBound r
  | e => checkSmallConstantBound e

private meta def lvalMentionsTick : LVal → Bool
  | .var nm => isTickName nm
  | .arrow _ fld => isTickName fld
  | .dot b fld => isTickName fld || lvalMentionsTick b
  | .index a i => (exprVarNames a ++ exprVarNames i).any isTickName
  | .deref p => (exprVarNames p).any isTickName

private meta partial def stmtUpdatesTicks : Stmt → Option String
  | .assign lv _ _ =>
    if lvalMentionsTick lv then some "ticks assigned via lvalue" else none
  | .incDec lv _ =>
    if lvalMentionsTick lv then some "ticks incremented/decremented" else none
  | .callStmt _ fn args =>
    let disp := (parseCallTableCallee? fn).getD fn
    if isTickName disp || (args.flatMap exprVarNames).any isTickName then
      some s!"call '{disp}' updating ticks"
    else none
  | .callIndStmt _ callee args =>
    if (exprVarNames callee ++ args.flatMap exprVarNames).any isTickName then
      some "indirect call updating ticks"
    else none
  | .block stmts =>
    stmts.findSome? stmtUpdatesTicks
  | .ifStmt _ thn els? =>
    stmtUpdatesTicks thn <|> (els?.bind stmtUpdatesTicks)
  | .whileStmt _ b | .doWhileStmt b _ =>
    stmtUpdatesTicks b
  | .forStmt _ _ step? b =>
    (step?.bind stmtUpdatesTicks) <|> stmtUpdatesTicks b
  | .labelStmt _ s =>
    stmtUpdatesTicks s
  | .switchStmt _ arms =>
    arms.findSome? fun arm => arm.body.findSome? stmtUpdatesTicks
  | _ => none

private meta structure LoopRecord where
  index : Nat
  kind : String
  cond : Option Expr
  step : Option Stmt
  body : Stmt

private meta partial def collectLoopRecords (body : Stmt) : List LoopRecord :=
  let rec go (s : Stmt) (acc : Array LoopRecord) (idx : Nat) : Array LoopRecord × Nat :=
    match s with
    | .whileStmt cond b =>
      let rec0 : LoopRecord :=
        { index := idx, kind := "while", cond := some cond, step := none, body := b }
      go b (acc.push rec0) (idx + 1)
    | .doWhileStmt b cond =>
      let rec0 : LoopRecord :=
        { index := idx, kind := "do-while", cond := some cond, step := none, body := b }
      go b (acc.push rec0) (idx + 1)
    | .forStmt _ cond? step? b =>
      let rec0 : LoopRecord :=
        { index := idx, kind := "for", cond := cond?, step := step?, body := b }
      let acc1 := acc.push rec0
      let (acc2, idx2) := match step? with
        | some st => go st acc1 (idx + 1)
        | none => (acc1, idx + 1)
      go b acc2 idx2
    | .block stmts =>
      stmts.foldl (fun (curAcc, curIdx) st => go st curAcc curIdx) (acc, idx)
    | .ifStmt _ thn els? =>
      let (acc1, idx2) := go thn acc idx
      match els? with
      | some els => go els acc1 idx2
      | none => (acc1, idx2)
    | .labelStmt _ st => go st acc idx
    | .switchStmt _ arms =>
      arms.foldl (fun (curAcc, curIdx) arm =>
        arm.body.foldl (fun (aAcc, aIdx) st => go st aAcc aIdx) (curAcc, curIdx)
      ) (acc, idx)
    | _ => (acc, idx)
  (go body #[] 0).1.toList

private meta def auditLoopRecord (lr : LoopRecord) (fd : FnDef) : LoopAudit :=
  let loopReason? := fd.boundedLoops.lookup lr.index
  let fnReason? := if !fd.boundedReasons.isEmpty then
    some (String.intercalate "; " fd.boundedReasons)
  else none
  let condStr := match lr.cond with
    | some c => exprToString c
    | none => "(none)"
  let stepTicks := match lr.step with
    | some st => stmtUpdatesTicks st
    | none => none
  let bodyTicks := stmtUpdatesTicks lr.body
  let condTickMsg? := match lr.cond with
    | some c => checkCondTickGuarded c
    | none => none
  let condBound? := match lr.cond with
    | some c => findSmallConstantBound c
    | none => none
  let tickUpdateMsg? := stepTicks <|> bodyTicks
  let verdict : LoopAuditVerdict :=
    if let some r := loopReason? then
      .okBoundedByPragma r
    else if let some r := fnReason? then
      .okBoundedByPragma r
    else if let some msg := condTickMsg? then
      .okTickGuarded msg
    else if let some tickMsg := tickUpdateMsg? then
      .okTickUpdated tickMsg
    else if let some bound := condBound? then
      .okConstantBound bound
    else
      .violationUnboundedLoop
        s!"non-trivial loop lacking tick update, limit guard, or #pragma c0_bounded: '{condStr}'"
  { loopIndex := lr.index, loopKind := lr.kind, condStr, verdict }

private meta partial def collectExprCallees
    (tblTargets : Std.HashMap String (List String)) (acc : Array String) : Expr → Array String
  | .call fn args =>
    let acc1 := match parseCallTableCallee? fn with
      | some tbl => (tblTargets.get? tbl |>.getD []).foldl Array.push acc
      | none => acc.push fn
    args.foldl (collectExprCallees tblTargets) acc1
  | .callInd callee args =>
    args.foldl (collectExprCallees tblTargets) (collectExprCallees tblTargets acc callee)
  | .unary _ e | .cast _ e | .sizeofExpr e | .field e _ | .arrow e _ =>
    collectExprCallees tblTargets acc e
  | .binary _ l r => collectExprCallees tblTargets (collectExprCallees tblTargets acc l) r
  | .ternary c t e =>
    collectExprCallees tblTargets
      (collectExprCallees tblTargets (collectExprCallees tblTargets acc c) t) e
  | .index a i => collectExprCallees tblTargets (collectExprCallees tblTargets acc a) i
  | _ => acc

private meta partial def collectStmtCallees
    (tblTargets : Std.HashMap String (List String)) (acc : Array String) : Stmt → Array String
  | .callStmt _ fn args =>
    let acc1 := match parseCallTableCallee? fn with
      | some tbl => (tblTargets.get? tbl |>.getD []).foldl Array.push acc
      | none => acc.push fn
    args.foldl (collectExprCallees tblTargets) acc1
  | .callIndStmt _ callee args =>
    args.foldl (collectExprCallees tblTargets) (collectExprCallees tblTargets acc callee)
  | .assign _ _ rhs => collectExprCallees tblTargets acc rhs
  | .ifStmt c thn els? =>
    let a1 := collectStmtCallees tblTargets (collectExprCallees tblTargets acc c) thn
    match els? with | some els => collectStmtCallees tblTargets a1 els | none => a1
  | .whileStmt c b => collectStmtCallees tblTargets (collectExprCallees tblTargets acc c) b
  | .doWhileStmt b c => collectExprCallees tblTargets (collectStmtCallees tblTargets acc b) c
  | .forStmt init? cond? step? b =>
    let a1 := match init? with | some s => collectStmtCallees tblTargets acc s | none => acc
    let a2 := match cond? with | some c => collectExprCallees tblTargets a1 c | none => a1
    let a3 := match step? with | some s => collectStmtCallees tblTargets a2 s | none => a2
    collectStmtCallees tblTargets a3 b
  | .switchStmt c arms =>
    arms.foldl (fun a arm => arm.body.foldl (collectStmtCallees tblTargets) a)
      (collectExprCallees tblTargets acc c)
  | .block stmts => stmts.foldl (collectStmtCallees tblTargets) acc
  | .labelStmt _ s => collectStmtCallees tblTargets acc s
  | .retStmt es => es.foldl (collectExprCallees tblTargets) acc
  | .assumeStmt c | .checkStmt c _ | .assertStmt c _ => collectExprCallees tblTargets acc c
  | _ => acc

private meta def fnCallees (fd : FnDef)
    (tblTargets : Std.HashMap String (List String) := {}) : List String := Id.run do
  let raw := fd.body.foldl (collectStmtCallees tblTargets) #[]
  let mut seen : Std.HashSet String := {}
  let mut out : Array String := #[]
  for c in raw do
    if !seen.contains c then
      seen := seen.insert c
      out := out.push c
  return out.toList

private meta def computeReachable (start : String)
    (callMap : Std.HashMap String (List String)) : List String := Id.run do
  let mut queue : Array String := #[start]
  let mut head : Nat := 0
  let mut visited : Std.HashSet String := Std.HashSet.emptyWithCapacity.insert start
  let mut out : Array String := #[]
  while h : head < queue.size do
    let cur := queue[head]
    head := head + 1
    for callee in callMap.get? cur |>.getD [] do
      if !visited.contains callee then
        visited := visited.insert callee
        queue := queue.push callee
        out := out.push callee
  return out.toList

/-- Audit a single parsed C0 function definition against a whole-module context. -/
meta def auditFunction (fd : FnDef) (callMap : Std.HashMap String (List String))
    (tagMap : Std.HashMap String FnTag) (defaultTag : FnTag := .unannotated) : FnAuditReport :=
  let provenance : Option Provenance := fd.upstreamLoc.map fun loc =>
    { loc, upstreamFn := fd.upstreamFn.getD fd.name }
  let tag : FnTag :=
    if fd.isExtension then .extension
    else if fd.isFidelity then .fidelity
    else defaultTag
  let direct := callMap.get? fd.name |>.getD (fnCallees fd)
  let reachable := computeReachable fd.name callMap
  let extReach := reachable.filter (fun c => (tagMap.get? c).getD .unannotated == .extension)
  let isFidelityClean := if tag == .fidelity then extReach.isEmpty else true
  let loops := (collectLoopRecords (.block fd.body)).map (fun lr => auditLoopRecord lr fd)
  let hasLoopViolations := loops.any (fun l => !l.verdict.isOk)
  {
    fnName := fd.name
    provenance
    tag
    directCallees := direct
    reachableCallees := reachable
    extensionCallsReachable := extReach
    loops
    isFidelityClean
    hasLoopViolations
  }

/-- Audit an entire parsed `TranslationUnit`. -/
meta def auditTranslationUnit (tu : TranslationUnit) (modName : String := "c0_module") :
    ModuleAuditReport := Id.run do
  let hasModFid := tu.decls.any fun | .pragma .fidelity => true | _ => false
  let hasModExt := tu.decls.any fun | .pragma .extension => true | _ => false
  let defaultTag : FnTag :=
    if hasModExt && !hasModFid then .extension
    else if hasModFid && !hasModExt then .fidelity
    else .unannotated
  let tblTargets : Std.HashMap String (List String) :=
    tu.callTables.foldl (fun m td => m.insert td.name td.targets) {}
  let mut fnDefs : Array FnDef := #[]
  let mut callMap : Std.HashMap String (List String) := {}
  let mut tagMap : Std.HashMap String FnTag := {}
  for d in tu.decls do
    if let .fnDef fd := d then
      fnDefs := fnDefs.push fd
      callMap := callMap.insert fd.name (fnCallees fd tblTargets)
      let tag := if fd.isExtension then .extension
        else if fd.isFidelity then .fidelity
        else defaultTag
      tagMap := tagMap.insert fd.name tag
  let fnReports := (fnDefs.map (fun fd => auditFunction fd callMap tagMap defaultTag)).toList
  let passedFns := (fnReports.filter (fun r => r.isFidelityClean && !r.hasLoopViolations)).length
  let hasViolations := passedFns < fnReports.length
  return {
    moduleName := modName
    fnReports
    totalFns := fnReports.length
    passedFns
    hasViolations
  }

/-- Audit a C0 source string directly (with optional header map). -/
meta def auditC0Source (src : String) (modName : String := "c0_module")
    (headers : Std.HashMap String String := {}) : Except String ModuleAuditReport := do
  let tu ← parseC0 src headers
  pure (auditTranslationUnit tu modName)

/-- Look up a single function's audit report from a C0 source string. -/
meta def auditC0Fn (src : String) (fnName : String)
    (headers : Std.HashMap String String := {}) : Except String FnAuditReport := do
  let rep ← auditC0Source src "c0_module" headers
  match rep.fnReports.find? (·.fnName == fnName) with
  | some r => pure r
  | none => throw s!"function '{fnName}' not found in audit"

/-! ## Direct PHOAS `Lean.Expr` Builder from `LExpr` -/

meta def tyToExpr : Ty → Lean.Expr
  | .bool => boolTyExpr
  | .bits 8 => i8TyExpr
  | .bits 16 => i16TyExpr
  | .bits 32 => i32TyExpr
  | .bits 64 => i64TyExpr
  | .bits n => mkApp (Lean.mkConst ``LeanQbe.T.Ty.bits) (mkNatLit n)
  | .float f => mkFloatTy f
  | .pair a b => mkPairTy (tyToExpr a) (tyToExpr b)

meta def valToExpr : (t : Ty) → Val t → Lean.Expr
  | .bool, true => Lean.mkConst ``Bool.true
  | .bool, false => Lean.mkConst ``Bool.false
  | .bits n, v => bvNatLit (mkNatLit n) v.toNat
  | .float f, v => bvNatLit (mkNatLit f.width) v.toNat
  | .pair a b, (va, vb) =>
    let ta := mkApp (Lean.mkConst ``LeanQbe.T.Val) (tyToExpr a)
    let tb := mkApp (Lean.mkConst ``LeanQbe.T.Val) (tyToExpr b)
    mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) ta tb (valToExpr a va) (valToExpr b vb)

meta def cmpOpToExpr (o : CmpOp) : Lean.Expr :=
  Lean.mkConst <| match o with
    | .eq => ``LeanQbe.T.CmpOp.eq | .ne => ``LeanQbe.T.CmpOp.ne
    | .ult => ``LeanQbe.T.CmpOp.ult | .ule => ``LeanQbe.T.CmpOp.ule
    | .ugt => ``LeanQbe.T.CmpOp.ugt | .uge => ``LeanQbe.T.CmpOp.uge
    | .slt => ``LeanQbe.T.CmpOp.slt | .sle => ``LeanQbe.T.CmpOp.sle
    | .sgt => ``LeanQbe.T.CmpOp.sgt | .sge => ``LeanQbe.T.CmpOp.sge

meta def fcmpOpToExpr (o : FCmpOp) : Lean.Expr :=
  Lean.mkConst <| match o with
    | .eq => ``LeanQbe.T.FCmpOp.eq | .ne => ``LeanQbe.T.FCmpOp.ne
    | .lt => ``LeanQbe.T.FCmpOp.lt | .le => ``LeanQbe.T.FCmpOp.le
    | .gt => ``LeanQbe.T.FCmpOp.gt | .ge => ``LeanQbe.T.FCmpOp.ge
    | .ord => ``LeanQbe.T.FCmpOp.ord | .uno => ``LeanQbe.T.FCmpOp.uno

private meta def mkTyOp (nm : Name) (t : Ty) : Except String Lean.Expr :=
  pure <| mkApp (Lean.mkConst nm) (tyToExpr t)

private meta def mkNatOp (nm : Name) (n : Nat) : Except String Lean.Expr :=
  pure <| mkApp (Lean.mkConst nm) (mkNatLit n)

private meta def mkNat2Op (nm : Name) (m n : Nat) : Except String Lean.Expr :=
  pure <| mkApp2 (Lean.mkConst nm) (mkNatLit m) (mkNatLit n)

meta def opCodeToExpr {sig rs : List Ty} : OpCode sig rs → Except String Lean.Expr
  | .copy t => mkTyOp ``LeanQbe.T.OpCode.copy t
  | .add t => mkTyOp ``LeanQbe.T.OpCode.add t
  | .sub t => mkTyOp ``LeanQbe.T.OpCode.sub t
  | .mul t => mkTyOp ``LeanQbe.T.OpCode.mul t
  | .neg t => mkTyOp ``LeanQbe.T.OpCode.neg t
  | .and t => mkTyOp ``LeanQbe.T.OpCode.and t
  | .or t => mkTyOp ``LeanQbe.T.OpCode.or t
  | .xor t => mkTyOp ``LeanQbe.T.OpCode.xor t
  | .not t => mkTyOp ``LeanQbe.T.OpCode.not t
  | .shl t => mkTyOp ``LeanQbe.T.OpCode.shl t
  | .lshr t => mkTyOp ``LeanQbe.T.OpCode.lshr t
  | .ashr t => mkTyOp ``LeanQbe.T.OpCode.ashr t
  | .rotl t => mkTyOp ``LeanQbe.T.OpCode.rotl t
  | .rotr t => mkTyOp ``LeanQbe.T.OpCode.rotr t
  | .fadd t => mkTyOp ``LeanQbe.T.OpCode.fadd t
  | .fsub t => mkTyOp ``LeanQbe.T.OpCode.fsub t
  | .fmul t => mkTyOp ``LeanQbe.T.OpCode.fmul t
  | .fdiv t => mkTyOp ``LeanQbe.T.OpCode.fdiv t
  | .fneg t => mkTyOp ``LeanQbe.T.OpCode.fneg t
  | .fabs t => mkTyOp ``LeanQbe.T.OpCode.fabs t
  | .fsqrt t => mkTyOp ``LeanQbe.T.OpCode.fsqrt t
  | .ffma t => mkTyOp ``LeanQbe.T.OpCode.ffma t
  | .select t => mkTyOp ``LeanQbe.T.OpCode.select t
  | .clz n => mkNatOp ``LeanQbe.T.OpCode.clz n
  | .ctz n => mkNatOp ``LeanQbe.T.OpCode.ctz n
  | .popcnt n => mkNatOp ``LeanQbe.T.OpCode.popcnt n
  | .ofBool n => mkNatOp ``LeanQbe.T.OpCode.ofBool n
  | .addc n => mkNatOp ``LeanQbe.T.OpCode.addc n
  | .subb n => mkNatOp ``LeanQbe.T.OpCode.subb n
  | .umulw n => mkNatOp ``LeanQbe.T.OpCode.umulw n
  | .udiv n => mkNatOp ``LeanQbe.T.OpCode.udiv n
  | .sdiv n => mkNatOp ``LeanQbe.T.OpCode.sdiv n
  | .urem n => mkNatOp ``LeanQbe.T.OpCode.urem n
  | .srem n => mkNatOp ``LeanQbe.T.OpCode.srem n
  | .zext m n => mkNat2Op ``LeanQbe.T.OpCode.zext m n
  | .sext m n => mkNat2Op ``LeanQbe.T.OpCode.sext m n
  | .trunc m n => mkNat2Op ``LeanQbe.T.OpCode.trunc m n
  | .cmp o t m _ =>
    let me := tyToExpr m
    pure <| mkApp4 (Lean.mkConst ``LeanQbe.T.OpCode.cmp)
      (cmpOpToExpr o) (tyToExpr t) me (mkMaskEqRefl me)
  | .fcmp o t m _ =>
    let me := tyToExpr m
    pure <| mkApp4 (Lean.mkConst ``LeanQbe.T.OpCode.fcmp)
      (fcmpOpToExpr o) (tyToExpr t) me (mkMaskEqRefl me)
  | .bitcast t u _ =>
    let eqPf := mkApp2 (Lean.mkConst ``Eq.refl [.succ .zero])
      (Lean.mkConst ``Nat) (mkNatLit t.size)
    pure <| mkApp3 (Lean.mkConst ``LeanQbe.T.OpCode.bitcast) (tyToExpr t) (tyToExpr u) eqPf
  | .fptoui f n => pure <| mkApp2 (Lean.mkConst ``LeanQbe.T.OpCode.fptoui) (fmtConst f) (mkNatLit n)
  | .fptosi f n => pure <| mkApp2 (Lean.mkConst ``LeanQbe.T.OpCode.fptosi) (fmtConst f) (mkNatLit n)
  | .uitofp n f => pure <| mkApp2 (Lean.mkConst ``LeanQbe.T.OpCode.uitofp) (mkNatLit n) (fmtConst f)
  | .sitofp n f => pure <| mkApp2 (Lean.mkConst ``LeanQbe.T.OpCode.sitofp) (mkNatLit n) (fmtConst f)
  | .prefetch .t0 =>
    pure <| mkApp (Lean.mkConst ``LeanQbe.T.OpCode.prefetch)
      (Lean.mkConst ``LeanQbe.T.PrefetchHint.t0)
  | .prefetch .t1 =>
    pure <| mkApp (Lean.mkConst ``LeanQbe.T.OpCode.prefetch)
      (Lean.mkConst ``LeanQbe.T.PrefetchHint.t1)
  | .mkpair a b =>
    pure <| mkApp2 (Lean.mkConst ``LeanQbe.T.OpCode.mkpair) (tyToExpr a) (tyToExpr b)
  | .unpair a b =>
    pure <| mkApp2 (Lean.mkConst ``LeanQbe.T.OpCode.unpair) (tyToExpr a) (tyToExpr b)
  | .vfcvt s d =>
    pure <| mkApp2 (Lean.mkConst ``LeanQbe.T.OpCode.vfcvt) (tyToExpr s) (tyToExpr d)
  | _ => throw "unsupported OpCode in C0 elaborator"

meta structure TupleProjSpec : Type where
  idx : Nat
  headTys : Array Lean.Expr
  tailTupTys : Array Lean.Expr

meta def TupleProjSpec.apply (p : TupleProjSpec) (base : Lean.Expr) : Lean.Expr := Id.run do
  let mut cur := base
  for k in [:p.idx] do
    cur := mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero])
      p.headTys[k]! p.tailTupTys[k]! cur
  return mkApp3 (Lean.mkConst ``Prod.fst [.zero, .zero])
    p.headTys[p.idx]! p.tailTupTys[p.idx]! cur

/-- Build `Tup elemKind f elemTys` together with `O(n)` suffix-shared `(f tₖ)` and tail
`Tup elemKind f [tₖ₊₁, …]` arrays matching `mkTypedProj` bit-for-bit without `O(n²)` list
rebuilds on every variable or label reference. -/
meta def mkTupleSpine (elemKind f : Lean.Expr) (elemTys : List Lean.Expr) :
    Lean.Expr × Array Lean.Expr × Array Lean.Expr := Id.run do
  let elems := elemTys.toArray
  let n := elems.size
  let tupC := Lean.mkConst ``LeanQbe.T.Tup
  let consC := Lean.mkConst ``List.cons [.zero]
  let mut curList := mkApp (Lean.mkConst ``List.nil [.zero]) elemKind
  let mut tailTupsRev : Array Lean.Expr := Array.emptyWithCapacity n
  let mut idx := n
  while idx > 0 do
    idx := idx - 1
    let tailTup := mkApp3 tupC elemKind f curList
    tailTupsRev := tailTupsRev.push tailTup
    curList := mkApp3 consC elemKind elems[idx]! curList
  let fullTupTy := mkApp3 tupC elemKind f curList
  let headTys := elems.map (mkApp f)
  return (fullTupTy, headTys, tailTupsRev.reverse)

/-- `O(k)` suffix-shared equivalent of `mkTupElems` (avoids `O(k²)` `mkTupTy` list rebuilds
on multi-parameter block jumps and calls while producing the exact same `Lean.Expr`). -/
meta def mkTupElemsFast (elemKind f : Lean.Expr) (tys vals : List Lean.Expr) : Lean.Expr :=
  let rec go : List Lean.Expr → List Lean.Expr → Lean.Expr × Lean.Expr
    | [], [] =>
      (mkApp (Lean.mkConst ``List.nil [.zero]) elemKind, Lean.mkConst ``Unit.unit)
    | t :: ts, v :: vs =>
      let (tailList, tailVal) := go ts vs
      let tailTupTy := mkApp3 (Lean.mkConst ``LeanQbe.T.Tup) elemKind f tailList
      let fullList := mkApp3 (Lean.mkConst ``List.cons [.zero]) elemKind t tailList
      let pairVal :=
        mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) (mkApp f t) tailTupTy v tailVal
      (fullList, pairVal)
    | _, _ =>
      (mkApp (Lean.mkConst ``List.nil [.zero]) elemKind, Lean.mkConst ``Unit.unit)
  (go tys vals).2

meta structure ElabCtx : Type where
  V : Lean.Expr
  L : Lean.Expr
  rsExpr : Lean.Expr
  depth : Nat := 0
  vars : Std.HashMap Nat (Nat × Option TupleProjSpec × Lean.Expr) := {}
  lbls : Std.HashMap Nat (Nat × Option TupleProjSpec × Lean.Expr) := {}

meta def ElabCtx.varRef (ctx : ElabCtx) (id : Nat) : Except String Lean.Expr :=
  match ctx.vars.get? id with
  | some (lvl, proj?, _) =>
    let base := Lean.Expr.bvar (ctx.depth - 1 - lvl)
    pure <| match proj? with
      | none => base
      | some p => p.apply base
  | none => throw s!"C0 elab: unbound variable id {id}"

meta def ElabCtx.lblRef (ctx : ElabCtx) (lid : Nat) : Except String (Lean.Expr × Lean.Expr) :=
  match ctx.lbls.get? lid with
  | some (lvl, proj?, sigExpr) =>
    let base := Lean.Expr.bvar (ctx.depth - 1 - lvl)
    let r := match proj? with
      | none => base
      | some p => p.apply base
    pure (r, sigExpr)
  | none => throw s!"C0 elab: unbound label id {lid}"

meta def argToExpr (ctx : ElabCtx) (a : LArg) : Except String Lean.Expr := do
  let tyE := tyToExpr a.ty
  match a with
  | .var id _ =>
    let vRef ← ctx.varRef id
    pure <| mkApp3 (Lean.mkConst ``LeanQbe.T.Arg.var) ctx.V tyE vRef
  | .imm t v =>
    pure <| mkApp3 (Lean.mkConst ``LeanQbe.T.Arg.imm) ctx.V tyE (valToExpr t v)

meta def argListToTupExpr (ctx : ElabCtx) (args : List LArg) : Except String Lean.Expr := do
  let argF := mkArgApp ctx.V
  let tys := args.map fun a => tyToExpr a.ty
  let vals ← args.mapM (argToExpr ctx)
  pure (mkTupElemsFast tyConst argF tys vals)

meta def withLoadVar (ctx : ElabCtx) (lv : LVar) (k : ElabCtx → Except String Lean.Expr) :
    Except String Lean.Expr := do
  let lvl := ctx.depth
  let tyE := tyToExpr lv.ty
  let vTy := mkApp ctx.V tyE
  let ctx' := {
    ctx with
    depth := ctx.depth + 1
    vars := ctx.vars.insert lv.id (lvl, none, tyE)
  }
  let body ← k ctx'
  pure (.lam (Name.mkSimple lv.name) vTy body .default)

meta def withTupleLVars (ctx : ElabCtx) (lvs : List LVar) (k : ElabCtx → Except String Lean.Expr) :
    Except String Lean.Expr := do
  let lvl := ctx.depth
  let elemTys := lvs.map fun v => tyToExpr v.ty
  let (tupTy, headTys, tailTupTys) := mkTupleSpine tyConst ctx.V elemTys
  let mut vars := ctx.vars
  let mut i := 0
  for (lv, tyE) in lvs.zip elemTys do
    let proj := some { idx := i, headTys, tailTupTys }
    vars := vars.insert lv.id (lvl, proj, tyE)
    i := i + 1
  let ctx' := { ctx with depth := ctx.depth + 1, vars }
  let body ← k ctx'
  pure (.lam `p tupTy body .default)

meta def withGroupLabelsL (ctx : ElabCtx)
    (blockSpecs : List ((Nat × List LVar × LExpr) × Lean.Expr))
    (k : ElabCtx → Except String Lean.Expr) : Except String Lean.Expr := do
  let lvl := ctx.depth
  let elemTys := blockSpecs.map (·.2)
  let (tupTy, headTys, tailTupTys) := mkTupleSpine listTyConst ctx.L elemTys
  let mut lbls := ctx.lbls
  let mut j := 0
  for ((lid, _, _), sigE) in blockSpecs do
    let proj := some { idx := j, headTys, tailTupTys }
    lbls := lbls.insert lid (lvl, proj, sigE)
    j := j + 1
  let ctx' := { ctx with depth := ctx.depth + 1, lbls }
  let body ← k ctx'
  pure (.lam `Js tupTy body .default)

meta partial def lExprToLeanExpr (ctx : ElabCtx) : LExpr → Except String Lean.Expr
  | .let_ op binders k => do
    let rsE := listLit tyConst (op.rs.map tyToExpr)
    let sigE := listLit tyConst (op.sig.map tyToExpr)
    let codeE ← opCodeToExpr op.code
    let argsE ← argListToTupExpr ctx op.args
    let opE := mkAppN (Lean.mkConst ``LeanQbe.T.Op.mk) #[ctx.V, rsE, sigE, codeE, argsE]
    let lamE ← withTupleLVars ctx binders fun ctx' => lExprToLeanExpr ctx' k
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.Expr.let_) #[ctx.V, ctx.L, ctx.rsExpr, rsE, opE, lamE]
  | .roAddr sym binder k => do
    let lamE ← withLoadVar ctx binder fun ctx' => lExprToLeanExpr ctx' k
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.Expr.roAddr)
      #[ctx.V, ctx.L, ctx.rsExpr, mkStrLit sym, lamE]
  | .fnAddr sym binder k => do
    let lamE ← withLoadVar ctx binder fun ctx' => lExprToLeanExpr ctx' k
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.Expr.fnAddr)
      #[ctx.V, ctx.L, ctx.rsExpr, mkStrLit sym, lamE]
  | .callInd as bs fp args binders k => do
    let fpE ← argToExpr ctx fp
    let asE := listLit tyConst (as.map tyToExpr)
    let bsE := listLit tyConst (bs.map tyToExpr)
    let argsE ← argListToTupExpr ctx args
    let lamE ← withTupleLVars ctx binders fun ctx' => lExprToLeanExpr ctx' k
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.Expr.callInd)
      #[ctx.V, ctx.L, ctx.rsExpr, fpE, asE, bsE, argsE, lamE]
  | .load t addr binder k => do
    let tE := tyToExpr t
    let addrE ← argToExpr ctx addr
    let lamE ← withLoadVar ctx binder fun ctx' => lExprToLeanExpr ctx' k
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.Expr.load) #[ctx.V, ctx.L, ctx.rsExpr, tE, addrE, lamE]
  | .store t val addr k => do
    let tE := tyToExpr t
    let valE ← argToExpr ctx val
    let addrE ← argToExpr ctx addr
    let restE ← lExprToLeanExpr ctx k
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.Expr.store)
      #[ctx.V, ctx.L, ctx.rsExpr, tE, valE, addrE, restE]
  | .call f as bs args binders k => do
    let asE := listLit tyConst (as.map tyToExpr)
    let bsE := listLit tyConst (bs.map tyToExpr)
    let hintE := Lean.mkConst ``LeanQbe.T.InlineHint.auto
    let argsE ← argListToTupExpr ctx args
    let lamE ← withTupleLVars ctx binders fun ctx' => lExprToLeanExpr ctx' k
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.Expr.call)
      #[ctx.V, ctx.L, ctx.rsExpr, mkStrLit f, asE, bsE, argsE, lamE, hintE]
  | .callTable tbl as bs idx args binders k => do
    let tblE := mkApp2 (Lean.mkConst ``LeanQbe.T.CallTable.mk)
      (mkStrLit tbl.name)
      (listLit (Lean.mkConst ``LeanQbe.T.Sym) (tbl.targets.map mkStrLit))
    let asE := listLit tyConst (as.map tyToExpr)
    let bsE := listLit tyConst (bs.map tyToExpr)
    let idxE ← argToExpr ctx idx
    let argsE ← argListToTupExpr ctx args
    let lamE ← withTupleLVars ctx binders fun ctx' => lExprToLeanExpr ctx' k
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.Expr.callTable)
      #[ctx.V, ctx.L, ctx.rsExpr, tblE, asE, bsE, idxE, argsE, lamE]
  | .stackalloc size align ptr doneLbl outs body k => do
    if ptr.ty != i64 then
      throw s!"C0 elab: stackalloc pointer binder {ptr.id} must have type i64"
    let tsE := listLit tyConst (outs.map fun v => tyToExpr v.ty)
    let lvlP := ctx.depth
    let lvlD := ctx.depth + 1
    let pTy := mkApp ctx.V i64TyExpr
    let dTy := mkApp ctx.L tsE
    let ctxBody : ElabCtx := {
      ctx with
      depth := ctx.depth + 2
      vars := ctx.vars.insert ptr.id (lvlP, none, i64TyExpr)
      lbls := ({} : Std.HashMap Nat (Nat × Option TupleProjSpec × Lean.Expr)).insert
        doneLbl (lvlD, none, tsE)
    }
    let bodyInner ← lExprToLeanExpr ctxBody body
    let bodyLam := Lean.Expr.lam (Name.mkSimple ptr.name) pTy
      (Lean.Expr.lam `done dTy bodyInner .default) .default
    let kLam ← withTupleLVars ctx outs fun ctx' => lExprToLeanExpr ctx' k
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.Expr.stackalloc)
      #[ctx.V, ctx.L, ctx.rsExpr, mkNatLit size, mkNatLit align, tsE, bodyLam, kLam]
  | .jnz c t e => do
    let cE ← argToExpr ctx c
    let tE ← lExprToLeanExpr ctx t
    let eE ← lExprToLeanExpr ctx e
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.Expr.jnz) #[ctx.V, ctx.L, ctx.rsExpr, cE, tE, eE]
  | .jump lid _ args => do
    let (lRef, tsE) ← ctx.lblRef lid
    let argsE ← argListToTupExpr ctx args
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.Expr.jump)
      #[ctx.V, ctx.L, ctx.rsExpr, tsE, lRef, argsE]
  | .ret _ args => do
    let vsE ← argListToTupExpr ctx args
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.Expr.ret) #[ctx.V, ctx.L, ctx.rsExpr, vsE]
  | .exit f as args => do
    let asE := listLit tyConst (as.map tyToExpr)
    let argsE ← argListToTupExpr ctx args
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.Expr.exit)
      #[ctx.V, ctx.L, ctx.rsExpr, mkStrLit f, asE, argsE]
  | .hlt =>
    pure <| mkApp3 (Lean.mkConst ``LeanQbe.T.Expr.hlt) ctx.V ctx.L ctx.rsExpr
  | .group blocks k => do
    let blockSpecs := blocks.map fun b@(_, ps, _) =>
      (b, listLit tyConst (ps.map fun v => tyToExpr v.ty))
    let sigE := listLit listTyConst (blockSpecs.map (·.2))
    let bodiesLam ← withGroupLabelsL ctx blockSpecs fun ctx' =>
      (·.2) <$> mkBlocksExpr ctx' blockSpecs
    let entryLam ← withGroupLabelsL ctx blockSpecs fun ctx' => lExprToLeanExpr ctx' k
    pure <| mkAppN (Lean.mkConst ``LeanQbe.T.Expr.group)
      #[ctx.V, ctx.L, ctx.rsExpr, sigE, bodiesLam, entryLam]
where
  mkBlocksExpr (ctx : ElabCtx) :
      List ((Nat × List LVar × LExpr) × Lean.Expr) → Except String (Lean.Expr × Lean.Expr)
    | [] =>
      pure (mkApp (Lean.mkConst ``List.nil [.zero]) listTyConst,
        mkApp3 (Lean.mkConst ``LeanQbe.T.Blocks.nil) ctx.V ctx.L ctx.rsExpr)
    | ((_, ps, body), tsE) :: rest => do
      let bLam ← withTupleLVars ctx ps fun ctx' => lExprToLeanExpr ctx' body
      let (restSigE, bsE) ← mkBlocksExpr ctx rest
      let fullSigE := mkApp3 (Lean.mkConst ``List.cons [.zero]) listTyConst tsE restSigE
      let consE := mkAppN (Lean.mkConst ``LeanQbe.T.Blocks.cons)
        #[ctx.V, ctx.L, ctx.rsExpr, tsE, restSigE, bLam, bsE]
      pure (fullSigE, consE)

meta def lFnToLeanExprM (lfn : LFn) : MetaM (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let asList := lfn.params.map fun v => tyToExpr v.ty
  let rsList := lfn.rs.map tyToExpr
  let asExpr := listLit tyConst asList
  let rsExpr := listLit tyConst rsList
  let vSort := Lean.Expr.forallE `t tyConst (.sort 1) .default
  let lSort := Lean.Expr.forallE `ts listTyConst (.sort 1) .default
  withLocalDeclD `V vSort fun V =>
  withLocalDeclD `L lSort fun L => do
    let initCtx : ElabCtx := { V, L, rsExpr }
    let bodyLam ← match withTupleLVars initCtx lfn.params
        fun ctx' => lExprToLeanExpr ctx' lfn.body with
      | .ok e => pure e
      | .error err => throwError err
    let funcExpr ← mkLambdaFVars #[V, L] bodyLam
    c0ShareCommon (funcExpr, asExpr, rsExpr)

/-! ## Acyclicity Check for Lowered Modules -/

private meta partial def collectLExprCalls (acc : Array Sym) : LExpr → Array Sym
  | .let_ _ _ k | .roAddr _ _ k | .fnAddr _ _ k | .load _ _ _ k | .store _ _ _ k =>
    collectLExprCalls acc k
  | .call f _ _ _ _ k => collectLExprCalls (acc.push f) k
  | .callTable tbl _ _ _ _ _ k =>
    collectLExprCalls (tbl.targets.foldl Array.push acc) k
  | .callInd _ _ _ _ _ k => collectLExprCalls acc k
  | .stackalloc _ _ _ _ _ body k =>
    collectLExprCalls (collectLExprCalls acc body) k
  | .jnz _ t e => collectLExprCalls (collectLExprCalls acc t) e
  | .jump _ _ _ | .ret _ _ | .exit _ _ _ | .hlt => acc
  | .group blocks k =>
    collectLExprCalls (blocks.foldl (fun a (_, _, b) => collectLExprCalls a b) acc) k

meta def lExprCalls (e : LExpr) : List Sym :=
  (collectLExprCalls #[] e).toList

private meta partial def checkLExprCallsCyclic
    (fnName : String) (sigs : Std.HashMap String (List Ty × List Ty))
    (exitSet : Std.HashSet String) : LExpr → Except String Unit
  | .let_ _ _ k | .roAddr _ _ k | .load _ _ _ k | .store _ _ _ k =>
    checkLExprCallsCyclic fnName sigs exitSet k
  | .fnAddr sym _ k => do
    if !sigs.contains sym then
      throw s!"fnAddr in '{fnName}' references undeclared function '{sym}'"
    checkLExprCallsCyclic fnName sigs exitSet k
  | .callInd _ _ _ _ _ k =>
    checkLExprCallsCyclic fnName sigs exitSet k
  | .call f as bs _ _ k => do
    match sigs.get? f with
    | some (fAs, fBs) =>
      if fAs != as || fBs != bs then
        throw s!"call signature mismatch from '{fnName}' to '{f}'"
    | none =>
      throw s!"call from '{fnName}' to undeclared function '{f}'"
    checkLExprCallsCyclic fnName sigs exitSet k
  | .callTable tbl as bs _ _ _ k => do
    for f in tbl.targets do
      match sigs.get? f with
      | some (fAs, fBs) =>
        if fAs != as || fBs != bs then
          throw (s!"call_table '{tbl.name}' in '{fnName}' target '{f}' " ++
            "signature mismatch")
      | none =>
        throw (s!"call_table '{tbl.name}' in '{fnName}' references " ++
          s!"undeclared function '{f}'")
    checkLExprCallsCyclic fnName sigs exitSet k
  | .stackalloc _ _ _ _ _ body k => do
    checkLExprCallsCyclic fnName sigs exitSet body
    checkLExprCallsCyclic fnName sigs exitSet k
  | .jnz _ t e => do
    checkLExprCallsCyclic fnName sigs exitSet t
    checkLExprCallsCyclic fnName sigs exitSet e
  | .jump _ _ _ | .ret _ _ | .hlt => pure ()
  | .exit f _ _ =>
    if exitSet.contains f then pure ()
    else throw s!"exit from '{fnName}' to undeclared exit symbol '{f}'"
  | .group blocks k => do
    for (_, _, b) in blocks do
      checkLExprCallsCyclic fnName sigs exitSet b
    checkLExprCallsCyclic fnName sigs exitSet k

/-- Validate cyclic / mutually recursive call and exit closure (`LinkRec.checkCyclic` invariant)
for a lowered C0 `LModule`. -/
meta def checkLModuleCyclic (m : LModule) : Except String Unit := do
  let mut sigs : Std.HashMap String (List Ty × List Ty) := {}
  let mut extSet : Std.HashSet String := {}
  for ex in m.externs do
    if extSet.contains ex.name then
      throw s!"duplicate extern declaration '{ex.name}'"
    extSet := extSet.insert ex.name
    sigs := sigs.insert ex.name (ex.as, ex.rs)
  let mut fnSet : Std.HashSet String := {}
  for fn in m.fns do
    if fnSet.contains fn.name then
      throw s!"duplicate function definition '{fn.name}'"
    if extSet.contains fn.name then
      throw s!"function '{fn.name}' collides with extern declaration"
    fnSet := fnSet.insert fn.name
    sigs := sigs.insert fn.name (fn.params.map (·.ty), fn.rs)
  let exitSet : Std.HashSet String := m.exits.foldl (fun s e => s.insert e) {}
  let mut tblMap : Std.HashMap String (List Sym) := {}
  for tbl in m.callTables do
    if fnSet.contains tbl.name || extSet.contains tbl.name || exitSet.contains tbl.name then
      throw s!"call_table '{tbl.name}' collides with function/extern/exit symbol"
    if let some prev := tblMap.get? tbl.name then
      if prev != tbl.targets then
        throw s!"inconsistent duplicate call_table '{tbl.name}'"
    tblMap := tblMap.insert tbl.name tbl.targets
  let mut roSet : Std.HashSet String := {}
  for rd in m.rodata do
    if rd.name.isEmpty || rd.name.startsWith ".L" then
      throw s!"invalid rodata symbol name '{rd.name}'"
    if roSet.contains rd.name || fnSet.contains rd.name || extSet.contains rd.name ||
        exitSet.contains rd.name || tblMap.contains rd.name then
      throw s!"rodata symbol '{rd.name}' collides with existing symbol"
    if !rd.alignOk then
      throw s!"invalid rodata alignment {rd.align} for '{rd.name}'"
    roSet := roSet.insert rd.name
  for fn in m.fns do
    checkLExprCallsCyclic fn.name sigs exitSet fn.body

meta def checkLModuleAcyclic (m : LModule) : Except String Unit := do
  let mut definedSoFar : Std.HashSet String := {}
  let mut extSet : Std.HashSet String := {}
  for ex in m.externs do
    if extSet.contains ex.name then
      throw s!"duplicate extern declaration '{ex.name}'"
    extSet := extSet.insert ex.name
  let exitSet : Std.HashSet String := m.exits.foldl (fun s e => s.insert e) {}
  let fnNames : Std.HashSet String := m.fns.foldl (fun s f => s.insert f.name) {}
  let mut roSet : Std.HashSet String := {}
  for rd in m.rodata do
    if rd.name.isEmpty || rd.name.startsWith ".L" then
      throw s!"invalid rodata symbol name '{rd.name}'"
    if roSet.contains rd.name || fnNames.contains rd.name || extSet.contains rd.name ||
        exitSet.contains rd.name then
      throw s!"rodata symbol '{rd.name}' collides with existing symbol"
    if !rd.alignOk then
      throw s!"invalid rodata alignment {rd.align} for '{rd.name}'"
    roSet := roSet.insert rd.name
  for fn in m.fns do
    if definedSoFar.contains fn.name then
      throw s!"duplicate function definition '{fn.name}'"
    if extSet.contains fn.name then
      throw s!"function '{fn.name}' collides with extern declaration"
    for callee in lExprCalls fn.body do
      if callee == fn.name then
        throw s!"recursive call to '{callee}' is not permitted in acyclic C0 module"
      if !definedSoFar.contains callee && !extSet.contains callee then
        if fnNames.contains callee then
          throw (s!"forward/cyclic call from '{fn.name}' to '{callee}' violates " ++
            "callees-first acyclic module ordering")
        else
          throw s!"call from '{fn.name}' to undeclared function '{callee}'"
    definedSoFar := definedSoFar.insert fn.name

/-! ## Commands: `c0_decl!`, `c0_file!`, and `#c0_shape` -/

/-- Elaborate a reducible `@[expose]` abbrev declaration in the current environment. -/
meta def addExposedAbbrev (name : Name) (type value : Lean.Expr)
    (forceExpose : Bool := false) (compile : Bool := true) : CoreM Unit := do
  let decl := .defnDecl {
    name, levelParams := [], type, value, hints := .abbrev, safety := .safe
  }
  addDecl decl (forceExpose := forceExpose)
  setReducibleAttribute name
  if compile then
    compileDecl decl
  else
    modifyEnv (Lean.addNoncomputable · name)
  enableRealizationsForConst name

/-- Lower a parsed `TranslationUnit`, verify cyclic/acyclic call structure, and elaborate
const-tables and indirect `CallTable` declarations, returning the lowered `LModule`. -/
meta def elabC0LModPrelude (tu : TranslationUnit) (exits : List Sym := [])
    (forceExpose pruneInline flattenElseIf balancedSwitch cyclic rodataTables : Bool := false) :
    CommandElabM LModule := do
  let layout ← match buildLayoutEnv tu (allowRodata := rodataTables) with
    | .ok e => pure e
    | .error err => throwError err
  let tblList ← match buildConstTables layout tu (allowRodata := rodataTables) with
    | .ok ts => pure ts
    | .error err => throwError err
  let lmod ← match lowerTranslationUnit tu (pruneInline := pruneInline)
      (flattenElseIf := flattenElseIf) (balancedSwitch := balancedSwitch)
      (rodataTables := rodataTables) with
    | .ok m => pure m
    | .error err => throwError err
  let lmod : LModule := if exits.isEmpty then lmod else
    { lmod with fns := lmod.fns.map fun f => { f with body := promoteExitCalls exits f.body } }
  if cyclic then
    if let .error err := checkLModuleCyclic lmod then
      throwError err
  else
    if let .error err := checkLModuleAcyclic lmod then
      throwError err
  let env ← getEnv
  let ns ← getCurrNamespace
  let hasWp := env.contains `LeanQbe.T.wp_join_group
  for tbl in tblList do
    elabConstTableDecls ns tbl forceExpose hasWp (asRodata := rodataTables)
  for rd in lmod.rodata do
    let rdName := ns ++ Name.mkSimple (rd.name ++ "_rodata")
    if !(← getEnv).contains rdName then
      liftCoreM <| addExposedDecl rdName (Lean.mkConst ``LeanQbe.T.RodataDef)
        (rodataDefToExpr rd) forceExpose
  for ct in lmod.callTables do
    let ctName := ns ++ Name.mkSimple ct.name
    let ctVal := mkApp2 (Lean.mkConst ``LeanQbe.T.CallTable.mk)
      (mkStrLit ct.name)
      (listLit (Lean.mkConst ``LeanQbe.T.Sym) (ct.targets.map mkStrLit))
    let (ctTy, ctVal) ← c0ShareCommon (Lean.mkConst ``LeanQbe.T.CallTable, ctVal)
    liftCoreM <| addExposedAbbrev ctName ctTy ctVal forceExpose
  pure lmod

/-- Emit `<pfx>_fns`, optional `<pfx>_rodata` def (when `emitRodataDef`), and optional
`<pfx>_module` for an elaborated `LModule`. -/
meta def elabC0ModuleFooter (ns pfx : Name) (fnConstNames : List Name) (lmod : LModule)
    (forceExpose emitModule emitRodataDef : Bool := false)
    (compile : Bool := true) : CommandElabM Name := do
  let fnType := Lean.mkConst ``LeanQbe.T.Fn
  let fnsName := ns ++ Name.mkSimple (pfx.toString ++ "_fns")
  let fnsTy := mkApp (Lean.mkConst ``List [.one]) fnType
  let fnsVal := listLit fnType (fnConstNames.map Lean.mkConst) .one
  let (fnsTy, fnsVal) ← c0ShareCommon (fnsTy, fnsVal)
  liftCoreM <| addExposedDecl fnsName fnsTy fnsVal forceExpose (compile := compile)
  let roExpr ←
    if lmod.rodata.isEmpty then
      pure (listLit (Lean.mkConst ``LeanQbe.T.RodataDef) [])
    else
      let rdType := Lean.mkConst ``LeanQbe.T.RodataDef
      let roVal := listLit rdType (lmod.rodata.map fun rd =>
        Lean.mkConst (ns ++ Name.mkSimple (rd.name ++ "_rodata")))
      if emitRodataDef then
        let roName := ns ++ Name.mkSimple (pfx.toString ++ "_rodata")
        let roTy := mkApp (Lean.mkConst ``List [.zero]) rdType
        liftCoreM <| addExposedDecl roName roTy roVal forceExpose
        pure (Lean.mkConst roName)
      else
        pure roVal
  if emitModule then
    let modName := ns ++ Name.mkSimple (pfx.toString ++ "_module")
    let extsExpr := listLit (Lean.mkConst ``LeanQbe.T.Extern) <| lmod.externs.map fun ex =>
      mkApp3 (Lean.mkConst ``LeanQbe.T.Extern.mk) (mkStrLit ex.name)
        (listLit tyConst (ex.as.map tyToExpr)) (listLit tyConst (ex.rs.map tyToExpr))
    let exitsExpr := listLit (Lean.mkConst ``LeanQbe.T.Sym) (lmod.exits.map mkStrLit)
    let modVal := mkApp4 (Lean.mkConst ``LeanQbe.T.Module.mk)
      (Lean.mkConst fnsName) extsExpr exitsExpr roExpr
    let (modTy, modVal) ← c0ShareCommon (Lean.mkConst ``LeanQbe.T.Module, modVal)
    liftCoreM <| addExposedDecl modName modTy modVal forceExpose (compile := compile)
  pure fnsName

/-- Elaborate a C0 translation unit into kernel `<fn>_body : Func as rs` / `<fn> : Fn` defs in
the current namespace, plus `<pfx>_fns` (and, if `emitModule`, `<pfx>_module`) when a prefix
is given. `exits` lists runtime symbols whose calls are promoted into `.exit` terminators;
`forceExpose` exports all bodies; `registerShapes` records `#c0_shape` metadata;
`emitWf := true` proves `<fn>_wf : Func.Wf <fn>_body` via `Func.wf_of_reify`;
`pruneInline := true` omits `static inline` helper definitions from the elaborated module;
`compile := false` marks `<fn>_body`/`<fn>`/`<pfx>_fns`/`<pfx>_module` noncomputable (zero LCNF). -/
meta def elabC0Module (modPrefix? : Option Name) (src : String) (exits : List Sym := [])
    (forceExpose : Bool := false) (registerShapes : Bool := true) (emitModule : Bool := true)
    (emitWf : Bool := false) (pruneInline : Bool := false)
    (flattenElseIf : Bool := false) (balancedSwitch : Bool := true)
    (cyclic : Bool := false) (rodataTables : Bool := false)
    (compile : Bool := true) :
    CommandElabM Unit := do
  let env ← getEnv
  let hdrMap := getC0Headers env
  let tu ← match parseC0 src hdrMap with
    | .ok tu => pure tu
    | .error err => throwError err
  let lmod ← elabC0LModPrelude tu exits forceExpose pruneInline flattenElseIf
    balancedSwitch cyclic rodataTables
  let ns ← getCurrNamespace
  let modAudit := auditTranslationUnit tu (modPrefix?.map (·.toString) |>.getD "anon_module")
  let fnAuditMap : Std.HashMap String FnAuditReport :=
    modAudit.fnReports.foldl (fun m r => m.insert r.fnName r) {}
  if emitWf && !env.contains `LeanQbe.T.Func.wf_of_reify then
    throwError
      "elabC0Module (emitWf := true): import LeanQbe.T.FlatLemmas (or LeanQbe.T.Frontend.C0)"
  let mut fnConstNames : Array Name := #[]
  for lfn in lmod.fns do
    let leanName := ns ++ Name.mkSimple lfn.name
    let bodyName := ns ++ Name.mkSimple (lfn.name ++ "_body")
    let (funcExpr, asExpr, rsExpr) ← liftTermElabM (lFnToLeanExprM lfn)
    -- Define `<lfn.name>_body : Func as rs` first so `<lfn.name> : Fn` references it cleanly
    let (funcTy, funcExpr) ← c0ShareCommon
      (mkApp2 (Lean.mkConst ``LeanQbe.T.Func) asExpr rsExpr, funcExpr)
    liftCoreM <| addExposedDecl bodyName funcTy funcExpr forceExpose
      (compile := compile) (pruneLcnf := some true)
    modifyEnv fun env => c0LFnExt.modifyState env (·.insert bodyName lfn)
    let fnExpr := mkApp4 (Lean.mkConst ``LeanQbe.T.Fn.mk)
      (mkStrLit lfn.name) asExpr rsExpr (Lean.mkConst bodyName)
    let (fnTy, fnExpr) ← c0ShareCommon (Lean.mkConst ``LeanQbe.T.Fn, fnExpr)
    liftCoreM <| addExposedDecl leanName fnTy fnExpr forceExpose (compile := compile)
    if emitWf then
      let wfName := ns ++ Name.mkSimple (lfn.name ++ "_wf")
      let wfTy := mkApp3 (Lean.mkConst ``LeanQbe.T.Func.Wf) asExpr rsExpr (Lean.mkConst bodyName)
      let funcUniv ← liftTermElabM (getLevel funcTy)
      let reflPf := mkApp2 (Lean.mkConst ``Eq.refl [funcUniv]) funcTy (Lean.mkConst bodyName)
      let wfVal := mkApp4 (Lean.mkConst `LeanQbe.T.Func.wf_of_reify)
        asExpr rsExpr (Lean.mkConst bodyName) reflPf
      let (wfTy, wfVal) ← c0ShareCommon (wfTy, wfVal)
      liftCoreM <| addDecl (.thmDecl {
        name := wfName, levelParams := [], type := wfTy, value := wfVal
      })
    if registerShapes then
      modifyEnv fun env =>
        let env := c0ShapeExt.addEntry env (leanName, lfn.shape)
        c0ShapeExt.addEntry env (bodyName, lfn.shape)
    if let some fnRep := fnAuditMap.get? lfn.name then
      modifyEnv fun env =>
        let env := c0AuditExt.addEntry env (leanName, .fn fnRep)
        c0AuditExt.addEntry env (bodyName, .fn fnRep)
    fnConstNames := fnConstNames.push leanName
  if let some pfx := modPrefix? then
    let modLeanName := ns ++ pfx
    modifyEnv fun env => c0AuditExt.addEntry env (modLeanName, .mod modAudit)
    let _ ← elabC0ModuleFooter ns pfx fnConstNames.toList lmod forceExpose emitModule true
      (compile := compile)

/-- Export Lean `def`s in the current namespace for all `enum` constants and constant-integer
`#define` object macros found in `srcOrHdr` (either a registered header name or C0 source). -/
meta def elabC0ExportConsts (srcOrHdr : String) (forceExpose : Bool := false) :
    CommandElabM Unit := do
  let env ← getEnv
  let hdrMap := getC0Headers env
  let src :=
    if !srcOrHdr.contains '\n' && !srcOrHdr.contains ';' && !srcOrHdr.contains '#' then
      (lookupHeader hdrMap srcOrHdr).getD srcOrHdr
    else
      srcOrHdr
  let lexOut ← match tokenizeWithMacros src hdrMap with
    | .ok out => pure out
    | .error err => throwError err
  let tu ← match parseC0 src hdrMap with
    | .ok tu => pure tu
    | .error err => throwError err
  let layoutEnv ← match buildLayoutEnv tu with
    | .ok lenv => pure lenv
    | .error err => throwError err
  let mut enumConsts : Std.HashMap String Int := {}
  let mut enumOrder : Array (String × Int) := #[]
  let mut tuTypedefs : Std.HashSet String := {}
  let mut tuStructs : Std.HashSet String := {}
  let mut tuUnions : Std.HashSet String := {}
  for d in tu.decls do
    match d with
    | .enumConsts items =>
      for (nm, v) in items do
        enumConsts := enumConsts.insert nm v
        enumOrder := enumOrder.push (nm, v)
    | .typedef nm _ => tuTypedefs := tuTypedefs.insert nm
    | .structDef sd =>
      if sd.isUnion then tuUnions := tuUnions.insert sd.name
      else tuStructs := tuStructs.insert sd.name
    | _ => pure ()
  let ns ← getCurrNamespace
  let mut emitted : Std.HashSet String := {}
  for (nm, v) in enumOrder do
    if !emitted.contains nm then
      emitted := emitted.insert nm
      let (tyE, valE) ← c0ShareCommon
        (mkApp (Lean.mkConst ``BitVec) (mkNatLit 32),
          bvNatLit (mkNatLit 32) (BitVec.ofInt 32 v).toNat)
      liftCoreM <| addExposedDecl (ns ++ Name.mkSimple nm) tyE valE forceExpose
  let lookupConstVar (x : String) : Except String C0Type :=
    if enumConsts.contains x then pure .i32
    else throw s!"unknown constant '{x}'"
  let lookupFn (_ : String) : Except String C0Type := throw "calls unsupported in c0_export_consts!"
  for nm in lexOut.macroOrder do
    if emitted.contains nm then continue
    let some rawToks := lexOut.macros.get? nm | continue
    if rawToks.isEmpty then continue
    let .ok expToks := expandToksWithMacros lexOut.macros lexOut.funcMacros rawToks | continue
    let .ok expr := parseConstExprToks expToks enumConsts tuTypedefs tuStructs tuUnions | continue
    let .ok ty := inferExprType layoutEnv lookupConstVar lookupFn expr | continue
    let .ok val := evalConstIntExpr layoutEnv enumConsts expr | continue
    match ty with
    | .int _ w =>
      emitted := emitted.insert nm
      let (tyE, valE) ← c0ShareCommon
        (mkApp (Lean.mkConst ``BitVec) (mkNatLit w),
          bvNatLit (mkNatLit w) (BitVec.ofInt w val).toNat)
      liftCoreM <| addExposedDecl (ns ++ Name.mkSimple nm) tyE valE forceExpose
    | .bool =>
      emitted := emitted.insert nm
      let (tyE, valE) ← c0ShareCommon
        (Lean.mkConst ``Bool,
          Lean.mkConst (if val != 0 then ``Bool.true else ``Bool.false))
      liftCoreM <| addExposedDecl (ns ++ Name.mkSimple nm) tyE valE forceExpose
    | _ => pure ()

syntax c0DeclOpt := ident " := " ident
syntax c0DeclOpts := "(" sepBy1(c0DeclOpt, ",") ")"

meta structure C0DeclOptsCfg where
  emitWf : Bool := false
  pruneInline : Bool := false
  flattenElseIf : Bool := false
  balancedSwitch : Bool := true
  cyclic : Bool := false
  rodata : Bool := false
  compile : Bool := true

/-- Parse boolean `(k := true/false, ...)` declaration option lists
shared by C0 and C++0 commands. -/
meta def parseBoolDeclOptSyntax {α : Type} (cmdLabel : String) (opts? : Option Syntax)
    (init : α) (onOpt : α → Ident → Bool → CommandElabM α) : CommandElabM α := do
  let some opts := opts? | return init
  let mut cfg := init
  for item in (opts.getArg 1).getSepArgs do
    let k : Ident := ⟨item.getArg 0⟩
    let v : Ident := ⟨item.getArg 2⟩
    let b ← match v.getId with
      | `true => pure true
      | `false => pure false
      | _ => throwErrorAt v s!"expected 'true' or 'false', got '{v.getId}'"
    cfg ← onOpt cfg k b
  if (opts.getArg 1).getSepArgs.isEmpty then
    throwErrorAt opts s!"invalid {cmdLabel} options"
  return cfg

meta def parseC0DeclOpts (opts? : Option (TSyntax ``c0DeclOpts)) :
    CommandElabM C0DeclOptsCfg :=
  parseBoolDeclOptSyntax "c0_decl!/c0_file!" (opts?.map (·.raw)) {} fun cfg k b =>
    match k.getId with
    | `wf => pure { cfg with emitWf := b }
    | `prune_inline => pure { cfg with pruneInline := b }
    | `flattenElseIf => pure { cfg with flattenElseIf := b }
    | `balancedSwitch => pure { cfg with balancedSwitch := b }
    | `cyclic => pure { cfg with cyclic := b }
    | `rodata => pure { cfg with rodata := b }
    | `compile => pure { cfg with compile := b }
    | _ => throwErrorAt k s!"unknown c0_decl!/c0_file! option '{k.getId}'"

syntax "c0_header! " ident str : command
syntax "c0_header! " str str : command
syntax "c0_decl! " (c0DeclOpts)? (ident)? str : command
syntax "c0_file! " (c0DeclOpts)? (ident)? str : command
syntax "c0_export_consts! " str : command
syntax "#c0_shape " ident : command
syntax "#c0_shape " str : command
syntax "#c0_audit " ident : command
syntax "#c0_audit " str : command

elab_rules : command
  | `(c0_header! $id:ident $src:str) => do
    let name := id.getId.toString
    modifyEnv fun env => c0HeaderExt.addEntry env (name, src.getString)
  | `(c0_header! $id:str $src:str) => do
    let name := id.getString
    modifyEnv fun env => c0HeaderExt.addEntry env (name, src.getString)
  | `(c0_decl! $[$opts:c0DeclOpts]? $[$pfx:ident]? $src:str) => do
    let cfg ← parseC0DeclOpts opts
    elabC0Module (pfx.map (·.getId)) src.getString
      (emitWf := cfg.emitWf) (pruneInline := cfg.pruneInline)
      (flattenElseIf := cfg.flattenElseIf) (balancedSwitch := cfg.balancedSwitch)
      (cyclic := cfg.cyclic) (rodataTables := cfg.rodata) (compile := cfg.compile)
  | `(c0_file! $[$opts:c0DeclOpts]? $[$pfx:ident]? $path:str) => do
    let cfg ← parseC0DeclOpts opts
    let content ← IO.FS.readFile path.getString
    elabC0Module (pfx.map (·.getId)) content
      (emitWf := cfg.emitWf) (pruneInline := cfg.pruneInline)
      (flattenElseIf := cfg.flattenElseIf) (balancedSwitch := cfg.balancedSwitch)
      (cyclic := cfg.cyclic) (rodataTables := cfg.rodata) (compile := cfg.compile)
  | `(c0_export_consts! $src:str) =>
    elabC0ExportConsts src.getString
  | `(#c0_shape $id:ident) => do
    let (byLean, byC) := c0ShapeExt.getState (← getEnv)
    let ns ← getCurrNamespace
    let sh? := byLean.find? id.getId <|> byLean.find? (ns ++ id.getId) <|>
      byC.get? id.getId.toString
    match sh? with
    | some sh => logInfo sh.format
    | none => throwErrorAt id s!"no C0 shape metadata registered for '{id.getId}'"
  | `(#c0_shape $nm:str) => do
    let (_, byC) := c0ShapeExt.getState (← getEnv)
    match byC.get? nm.getString with
    | some sh => logInfo sh.format
    | none => throwErrorAt nm s!"no C0 shape metadata registered for \"{nm.getString}\""
  | `(#c0_audit $id:ident) => do
    let (byLean, byC) := c0AuditExt.getState (← getEnv)
    let ns ← getCurrNamespace
    let ent? := byLean.find? id.getId <|> byLean.find? (ns ++ id.getId) <|>
      byC.get? id.getId.toString
    match ent? with
    | some (.fn rep) => logInfo rep.format
    | some (.mod rep) => logInfo rep.format
    | none => throwErrorAt id s!"no C0 audit metadata registered for '{id.getId}'"
  | `(#c0_audit $nm:str) => do
    let (_, byC) := c0AuditExt.getState (← getEnv)
    match byC.get? nm.getString with
    | some (.fn rep) => logInfo rep.format
    | some (.mod rep) => logInfo rep.format
    | none => throwErrorAt nm s!"no C0 audit metadata registered for \"{nm.getString}\""

end LeanQbe.T.Frontend.C0
