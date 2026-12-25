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
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

namespace LeanQbe.T.Frontend.C0

public section

syntax c0DeclOpt := ident " := " ident
syntax c0DeclOpts := "(" sepBy1(c0DeclOpt, ",") ")"

syntax (name := c0HeaderIdentCmd) "c0_header! " ident str : command
syntax (name := c0HeaderStrCmd) "c0_header! " str str : command
syntax (name := c0DeclCmd) "c0_decl! " (c0DeclOpts)? (ident)? str : command
syntax (name := c0FileCmd) "c0_file! " (c0DeclOpts)? (ident)? str : command
syntax (name := c0ExportConstsCmd) "c0_export_consts! " str : command
syntax (name := c0ShapeIdentCmd) "#c0_shape " ident : command
syntax (name := c0ShapeStrCmd) "#c0_shape " str : command
syntax (name := c0AuditIdentCmd) "#c0_audit " ident : command
syntax (name := c0AuditStrCmd) "#c0_audit " str : command

end

meta section

open Lean Elab Command Term Meta
open LeanQbe.T
open LeanQbe.T.Notation

@[noinline] private def failCmd {α : Type} (msg : String) : CommandElabM α := do
  throw (.error (← getRef) (MessageData.ofFormat msg))

@[noinline] private def failCmdAt {α : Type} (stx : Syntax) (msg : String) : CommandElabM α :=
  throw (.error stx (MessageData.ofFormat msg))

@[noinline] private def failMetaStr {α : Type} (msg : String) : MetaM α := do
  throw (.error (← getRef) (MessageData.ofFormat msg))

@[noinline] private def logInfoCore (s : String) : CoreM Unit :=
  logInfo (MessageData.ofFormat s)

@[noinline] private def logInfoStr (s : String) : CommandElabM Unit :=
  liftCoreM (logInfoCore s)

@[noinline] private def mkQbeTC (s : String) : Lean.Expr :=
  Lean.mkConst (.str (.str (.str .anonymous "LeanQbe") "T") s)

@[noinline] private def mkExprC (s : String) : Lean.Expr :=
  Lean.mkConst (.str (.str (.str (.str .anonymous "LeanQbe") "T") "Expr") s)

@[noinline] private def mkBlocksC (s : String) : Lean.Expr :=
  Lean.mkConst (.str (.str (.str (.str .anonymous "LeanQbe") "T") "Blocks") s)

@[noinline] private def mkOpCodeC (s : String) : Lean.Expr :=
  Lean.mkConst (.str (.str (.str (.str .anonymous "LeanQbe") "T") "OpCode") s)

@[noinline] private def mkCmpOpC (s : String) : Lean.Expr :=
  Lean.mkConst (.str (.str (.str (.str .anonymous "LeanQbe") "T") "CmpOp") s)

@[noinline] private def mkFCmpOpC (s : String) : Lean.Expr :=
  Lean.mkConst (.str (.str (.str (.str .anonymous "LeanQbe") "T") "FCmpOp") s)

/-! ## `#c0_shape`, `c0_header!`, and `#c0_audit` Environment Extensions -/

public initialize c0ShapeExt :
    SimpleScopedEnvExtension (Name × FnShape) (NameMap FnShape × Std.HashMap String FnShape) ←
  registerSimpleScopedEnvExtension {
    name := `LeanQbe.T.Frontend.C0.c0ShapeExt
    initial := ({}, {})
    addEntry := fun (byLean, byC) (nm, sh) => (byLean.insert nm sh, byC.insert sh.name sh)
  }

public initialize c0HeaderExt :
    SimpleScopedEnvExtension (String × String) (Std.HashMap String String) ←
  registerSimpleScopedEnvExtension {
    name := `LeanQbe.T.Frontend.C0.c0HeaderExt
    initial := {}
    addEntry := fun map (k, v) => map.insert k v
  }

/-- Retrieve all currently registered C0 headers from the environment. -/
public def getC0Headers (env : Lean.Environment) : Std.HashMap String String :=
  c0HeaderExt.getState env

private def walkRepoAncestors (rel : System.FilePath) :
    Nat → Option System.FilePath → IO (Option System.FilePath)
  | 0, _ | _, none => pure none
  | n + 1, some dir => do
    let cand := dir / rel
    if ← cand.pathExists then
      return some cand
    match dir.parent with
    | some p => if p == dir then pure none else walkRepoAncestors rel n (some p)
    | none => pure none

private def resolveRepoFilePathIO (fileName rel : String) : IO System.FilePath := do
  let fp : System.FilePath := rel
  if fp.isAbsolute || (← fp.pathExists) then
    return fp
  let anchor : System.FilePath ←
    try IO.FS.realPath fileName catch _ => pure (System.FilePath.mk fileName)
  if let some found ← walkRepoAncestors fp 12 anchor.parent then
    return found
  for pfx in (["..", "../..", "../../.."] : List System.FilePath) do
    let cand := pfx / fp
    if ← cand.pathExists then
      return cand
  let cwd ← IO.currentDir
  throw <| IO.userError
    s!"resolveRepoFilePath: cannot find '{rel}' (cwd: '{cwd}', file: '{fileName}')"

/-- Resolve a repo-root-relative path `rel` independently of the current working directory.
Checks `rel` directly, then walks up to 12 ancestor directories from the current Lean file
(`getFileName`), then tries `..`, `../..`, `../../..`. -/
public def resolveRepoFilePath {m : Type → Type} [Monad m] [MonadLiftT IO m] [Lean.MonadLog m]
    (rel : String) : m System.FilePath := do
  let fileName ← Lean.MonadLog.getFileName
  liftM (m := IO) (resolveRepoFilePathIO fileName rel)

/-- Transient per-module `LFn` cache mapping `<fn>_body` names to lowered `LFn` ASTs so
`ProjectElab` can emit `c0_wf_of_denote` without kernel `toTFlat` reification (`0` `.olean` B). -/
public initialize c0LFnExt : EnvExtension (NameMap LFn) ←
  registerEnvExtension (pure {})

/-- Transient per-module `ShareCommon.State` (`0` `.olean` B) so all C0/C++0 PHOAS bodies,
`TFlat` witnesses, types, and `Wf` proofs elaborated in the same module share a single
in-memory `Lean.Expr` DAG for `.olean` / `.olean.private` compaction. -/
private initialize c0ShareCommonExt :
    EnvExtension (ShareCommon.State Lean.ShareCommon.objectFactory) ←
  registerEnvExtension (pure default) (asyncMode := .local)

@[noinline] private def c0ShareCommonEnv {α : Type} (env : Lean.Environment) (a : α) :
    α × Lean.Environment :=
  if env.isRecordingDeps then
    (ShareCommon.shareCommon a, env)
  else
    let st := c0ShareCommonExt.getState env
    let env0 := c0ShareCommonExt.setState env default
    let (a', st') := st.shareCommon a
    (a', c0ShareCommonExt.setState env0 st')

@[noinline] private def shareCore {α : Type} (a : α) : CoreM α := do
  let (a', env') := c0ShareCommonEnv (← getEnv) a
  setEnv env'
  return a'

@[noinline] private def shareCmd {α : Type} (a : α) : CommandElabM α :=
  liftCoreM (shareCore a)

@[noinline] private def shareMeta {α : Type} (a : α) : MetaM α :=
  shareCore a

/-- Hash-cons `a` against the per-module `c0ShareCommonExt` DAG (falling back to standalone
`Lean.ShareCommon.shareCommon` if dependency recording is active). -/
public def c0ShareCommon {m : Type → Type} [Monad m] [MonadEnv m] {α : Type} (a : α) : m α := do
  let (a', env') := c0ShareCommonEnv (← getEnv) a
  setEnv env'
  return a'

/-- Upstream provenance metadata captured from `#pragma c0_upstream`. -/
public structure Provenance : Type where
  loc : String
  upstreamFn : String

public instance : Inhabited Provenance := ⟨{ loc := "", upstreamFn := "" }⟩
public instance : BEq Provenance :=
  ⟨fun a b => a.loc == b.loc && a.upstreamFn == b.upstreamFn⟩

/-- Function fidelity classification. -/
public inductive FnTag : Type
  | fidelity
  | extension
  | unannotated

public instance : Inhabited FnTag := ⟨.unannotated⟩
public instance : BEq FnTag := ⟨fun a b =>
  match a, b with
  | .fidelity, .fidelity | .extension, .extension | .unannotated, .unannotated => true
  | _, _ => false⟩

public def FnTag.toString : FnTag → String
  | .fidelity => "@fidelity"
  | .extension => "@extension"
  | .unannotated => "@unannotated"

/-- Single loop audit verdict. -/
public inductive LoopAuditVerdict : Type
  | okBoundedByPragma (reason : String)
  | okTickGuarded (detail : String)
  | okTickUpdated (detail : String)
  | okConstantBound (bound : Nat)
  | violationUnboundedLoop (detail : String)

public instance : Inhabited LoopAuditVerdict := ⟨.okConstantBound 0⟩

public def LoopAuditVerdict.isOk : LoopAuditVerdict → Bool
  | .violationUnboundedLoop _ => false
  | _ => true

/-- Audit record for a single loop. -/
public structure LoopAudit : Type where
  loopIndex : Nat
  loopKind : String
  condStr : String
  verdict : LoopAuditVerdict

public instance : Inhabited LoopAudit :=
  ⟨{ loopIndex := 0, loopKind := "", condStr := "", verdict := .okConstantBound 0 }⟩

/-- Audit report for a single function. -/
public structure FnAuditReport : Type where
  fnName : String
  provenance : Option Provenance := none
  tag : FnTag := .unannotated
  directCallees : List String := []
  reachableCallees : List String := []
  extensionCallsReachable : List String := []
  loops : List LoopAudit := []
  isFidelityClean : Bool := true
  hasLoopViolations : Bool := false

public instance : Inhabited FnAuditReport := ⟨{ fnName := "" }⟩

/-- Module audit report aggregating all functions. -/
public structure ModuleAuditReport : Type where
  moduleName : String
  fnReports : List FnAuditReport := []
  totalFns : Nat := 0
  passedFns : Nat := 0
  hasViolations : Bool := false

public instance : Inhabited ModuleAuditReport := ⟨{ moduleName := "" }⟩

private def formatLoopAudits : List LoopAudit → List String → List String
  | [], accRev => accRev.reverse
  | l :: rest, accRev =>
    let vStr := match l.verdict with
      | .okBoundedByPragma reason => s!"[PASS: bounded] {reason}"
      | .okTickGuarded msg => s!"[PASS: tick-guarded] {msg}"
      | .okTickUpdated msg => s!"[PASS: tick-updated] {msg}"
      | .okConstantBound b => s!"[PASS: constant-bound <= {b}]"
      | .violationUnboundedLoop msg => s!"[FAIL: UNBOUNDED] {msg}"
    let line := s!"  - Loop #{l.loopIndex} ({l.loopKind}): {vStr}\n    guard: {l.condStr}"
    formatLoopAudits rest (line :: accRev)

private def countLoopViolations : List LoopAudit → Nat → Nat
  | [], acc => acc
  | l :: rest, acc =>
    countLoopViolations rest (if !l.verdict.isOk then acc + 1 else acc)

/-- Formatted display for a function audit report. -/
public def FnAuditReport.format (r : FnAuditReport) : String :=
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
    if r.loops.isEmpty then ["  (no loops in function body)"]
    else formatLoopAudits r.loops []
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
          [s!"{countLoopViolations r.loops 0} loop tick-accounting violation(s)"]
        else []
      s!"FAIL ({String.intercalate ", " (fidErr ++ loopErr)})"
  "============================================================\n" ++
  s!"C0 Audit Report: {r.fnName}\n" ++
  "============================================================\n" ++
  s!"* Provenance:  {provStr}\n" ++
  s!"* Tag:         {tagStr}\n" ++
  s!"* Extensions:  {extStr}\n" ++
  s!"* Loops ({r.loops.length}):\n" ++
  String.intercalate "\n" loopLines ++ "\n" ++
  "------------------------------------------------------------\n" ++
  s!"Result: {statusStr}\n" ++
  "============================================================"

private def formatModFnReports : List FnAuditReport → List String → List String
  | [], accRev => accRev.reverse
  | r :: rest, accRev =>
    let prov := match r.provenance with | some p => s!" -> {p.loc}" | none => ""
    let status := if r.isFidelityClean && !r.hasLoopViolations then "PASS" else "FAIL"
    formatModFnReports rest (s!"  - {r.fnName} [{r.tag.toString}]{prov} -> {status}" :: accRev)

/-- Formatted display for a module audit report. -/
public def ModuleAuditReport.format (m : ModuleAuditReport) : String :=
  let fnSummaries := formatModFnReports m.fnReports []
  let statusStr := if !m.hasViolations then "PASS" else "FAIL (violations found)"
  let bodyStr :=
    if fnSummaries.isEmpty then "  (no functions)" else String.intercalate "\n" fnSummaries
  "============================================================\n" ++
  s!"C0 Module Audit: {m.moduleName} ({m.passedFns}/{m.totalFns} passed)\n" ++
  "============================================================\n" ++
  bodyStr ++ "\n" ++
  "------------------------------------------------------------\n" ++
  s!"Overall Module Status: {statusStr}\n" ++
  "============================================================"

public inductive AuditEntry : Type
  | fn (rep : FnAuditReport)
  | mod (rep : ModuleAuditReport)

public instance : Inhabited AuditEntry := ⟨.fn default⟩

public initialize c0AuditExt :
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

private def toLowerChar (c : Char) : Char :=
  if 'A' <= c && c <= 'Z' then Char.ofNat (c.toNat + 32) else c

private def mapLowerChars : List Char → List Char → List Char
  | [], accRev => accRev.reverse
  | c :: rest, accRev => mapLowerChars rest (toLowerChar c :: accRev)

private def charsHasPrefix : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | h :: hs, n :: ns => if h == n then charsHasPrefix hs ns else false

private def stringContainsCI (haystack needle : String) : Bool :=
  let hcs := mapLowerChars haystack.toList []
  let ncs := mapLowerChars needle.toList []
  if ncs.isEmpty then true
  else
    let rec go : List Char → Bool
      | [] => false
      | cs@(_ :: rest) =>
        if charsHasPrefix cs ncs then true else go rest
    go hcs

private def mapC0TypeStr (f : C0Type → String) : List C0Type → List String → List String
  | [], accRev => accRev.reverse
  | p :: rest, accRev => mapC0TypeStr f rest (f p :: accRev)

private def c0TypeToStringGo : Nat → C0Type → String
  | 0, _ => "type"
  | fuel + 1, ty =>
    match ty with
    | .u8 => "u8" | .u16 => "u16" | .u32 => "u32" | .u64 => "u64"
    | .i8 => "i8" | .i16 => "i16" | .i32 => "i32" | .i64 => "i64"
    | .bool => "bool" | .void => "void" | .f32 => "f32" | .f64 => "f64"
    | .v4f64 => "v4f64" | .v8f64 => "v8f64"
    | .ptr t => s!"{c0TypeToStringGo fuel t}*"
    | .fnPtr r ps =>
      let psStr := String.intercalate ", " (mapC0TypeStr (c0TypeToStringGo fuel) ps [])
      s!"{c0TypeToStringGo fuel r}(*)({psStr})"
    | .structRef s => s!"struct {s}"
    | .unionRef s => s!"union {s}"
    | .typedefRef s => s
    | _ => "type"

private def unaryOpToString : UnaryOp → String
  | .neg => "-" | .pos => "+" | .bitnot => "~" | .lognot => "!"
  | .deref => "*" | .addrOf => "&"

private def binOpToString : BinOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%"
  | .bitand => "&" | .bitor => "|" | .bitxor => "^" | .shl => "<<" | .shr => ">>"
  | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="
  | .logand => "&&" | .logor => "||"

private def mapExprStr (f : Expr → String) : List Expr → List String → List String
  | [], accRev => accRev.reverse
  | e :: rest, accRev => mapExprStr f rest (f e :: accRev)

private def exprToStringGo : Nat → Expr → String
  | 0, _ => "..."
  | fuel + 1, e =>
    match e with
    | .intLit v _ _ => s!"{v}"
    | .floatLit _ => "float"
    | .boolLit b => s!"{b}"
    | .null => "NULL"
    | .var s => s
    | .cast ty e => s!"({c0TypeToStringGo 64 ty}){exprToStringGo fuel e}"
    | .sizeofTy ty => s!"sizeof({c0TypeToStringGo 64 ty})"
    | .sizeofExpr e => s!"sizeof({exprToStringGo fuel e})"
    | .offsetof ty fld => s!"offsetof({c0TypeToStringGo 64 ty}, {fld})"
    | .unary op e => s!"{unaryOpToString op}{exprToStringGo fuel e}"
    | .binary op l r => s!"{exprToStringGo fuel l} {binOpToString op} {exprToStringGo fuel r}"
    | .ternary c t e =>
      s!"{exprToStringGo fuel c} ? {exprToStringGo fuel t} : {exprToStringGo fuel e}"
    | .field e f => s!"{exprToStringGo fuel e}.{f}"
    | .arrow e f => s!"{exprToStringGo fuel e}->{f}"
    | .index a i => s!"{exprToStringGo fuel a}[{exprToStringGo fuel i}]"
    | .call fn args =>
      match parseCallTableCallee? fn, args with
      | some tbl, idx :: rest =>
        let rs := mapExprStr (exprToStringGo fuel) rest []
        s!"{tbl}[{exprToStringGo fuel idx}]({String.intercalate ", " rs})"
      | _, _ =>
        let rs := mapExprStr (exprToStringGo fuel) args []
        s!"{fn}({String.intercalate ", " rs})"
    | .callInd callee args =>
      let rs := mapExprStr (exprToStringGo fuel) args []
      s!"({exprToStringGo fuel callee})({String.intercalate ", " rs})"

private def collectExprVarsList (goOne : Expr → Array String → Array String) :
    List Expr → Array String → Array String
  | [], acc => acc
  | e :: rest, acc => collectExprVarsList goOne rest (goOne e acc)

private def exprVarNamesGo : Nat → Expr → Array String → Array String
  | 0, _, acc => acc
  | fuel + 1, e, acc =>
    match e with
    | .var nm => acc.push nm
    | .cast _ e | .sizeofExpr e | .unary _ e | .field e _ | .arrow e _ =>
      exprVarNamesGo fuel e acc
    | .binary _ l r => exprVarNamesGo fuel r (exprVarNamesGo fuel l acc)
    | .ternary c t e => exprVarNamesGo fuel e (exprVarNamesGo fuel t (exprVarNamesGo fuel c acc))
    | .index a i => exprVarNamesGo fuel i (exprVarNamesGo fuel a acc)
    | .call _ args => collectExprVarsList (exprVarNamesGo fuel) args acc
    | .callInd c args => collectExprVarsList (exprVarNamesGo fuel) args (exprVarNamesGo fuel c acc)
    | _ => acc

private def isTickName (s : String) : Bool :=
  stringContainsCI s "tick"

private def isLimitName (s : String) : Bool :=
  stringContainsCI s "lim" || stringContainsCI s "limit" ||
  stringContainsCI s "bound" || stringContainsCI s "budget" || stringContainsCI s "max"

private def anyStrArr (p : String → Bool) (xs : Array String) : Bool :=
  let rec go (rem i : Nat) : Bool :=
    match rem with
    | 0 => false
    | r + 1 =>
      if h : i < xs.size then if p xs[i] then true else go r (i + 1) else false
  go xs.size 0

private def checkCondTickGuarded (cond : Expr) : Option String :=
  let vars := exprVarNamesGo 1024 cond #[]
  let hasTick := anyStrArr isTickName vars
  let hasLim := anyStrArr isLimitName vars
  if hasTick && hasLim then
    some "guarded by ticks and limit/bound"
  else if hasLim then
    some "guarded by limit/bound variable"
  else if hasTick then
    some "guarded by tick condition"
  else
    none

private def checkSmallConstantBound (cond : Expr) : Option Nat :=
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

private def findSmallConstantBoundGo : Nat → Expr → Option Nat
  | 0, _ => none
  | fuel + 1, e =>
    match e with
    | .binary .logand l r => findSmallConstantBoundGo fuel l <|> findSmallConstantBoundGo fuel r
    | _ => checkSmallConstantBound e

private def lvalMentionsTick : LVal → Bool
  | .var nm => isTickName nm
  | .arrow _ fld => isTickName fld
  | .dot b fld => isTickName fld || lvalMentionsTick b
  | .index a i => anyStrArr isTickName (exprVarNamesGo 1024 i (exprVarNamesGo 1024 a #[]))
  | .deref p => anyStrArr isTickName (exprVarNamesGo 1024 p #[])

private def findSomeStmt (f : Stmt → Option String) : List Stmt → Option String
  | [] => none
  | s :: rest => match f s with | some r => some r | none => findSomeStmt f rest

private def findSomeSwitchArm (f : Stmt → Option String) : List SwitchArm → Option String
  | [] => none
  | arm :: rest =>
    match findSomeStmt f arm.body with
    | some r => some r
    | none => findSomeSwitchArm f rest

private def stmtUpdatesTicksGo : Nat → Stmt → Option String
  | 0, _ => none
  | fuel + 1, s =>
    match s with
    | .assign lv _ _ =>
      if lvalMentionsTick lv then some "ticks assigned via lvalue" else none
    | .incDec lv _ =>
      if lvalMentionsTick lv then some "ticks incremented/decremented" else none
    | .callStmt _ fn args =>
      let disp := (parseCallTableCallee? fn).getD fn
      let argVars := collectExprVarsList (exprVarNamesGo 1024) args #[]
      if isTickName disp || anyStrArr isTickName argVars then
        some s!"call '{disp}' updating ticks"
      else none
    | .callIndStmt _ callee args =>
      let argVars := collectExprVarsList (exprVarNamesGo 1024) args (exprVarNamesGo 1024 callee #[])
      if anyStrArr isTickName argVars then
        some "indirect call updating ticks"
      else none
    | .block stmts => findSomeStmt (stmtUpdatesTicksGo fuel) stmts
    | .ifStmt _ thn els? =>
      stmtUpdatesTicksGo fuel thn <|> (els?.bind (stmtUpdatesTicksGo fuel))
    | .whileStmt _ b | .doWhileStmt b _ => stmtUpdatesTicksGo fuel b
    | .forStmt _ _ step? b =>
      (step?.bind (stmtUpdatesTicksGo fuel)) <|> stmtUpdatesTicksGo fuel b
    | .labelStmt _ s => stmtUpdatesTicksGo fuel s
    | .switchStmt _ arms => findSomeSwitchArm (stmtUpdatesTicksGo fuel) arms
    | _ => none

private structure LoopRecord where
  index : Nat
  kind : String
  cond : Option Expr
  step : Option Stmt
  body : Stmt

private def collectLoopStmts (goOne : Stmt → Array LoopRecord → Nat → Array LoopRecord × Nat) :
    List Stmt → Array LoopRecord → Nat → Array LoopRecord × Nat
  | [], acc, idx => (acc, idx)
  | s :: rest, acc, idx =>
    let (acc1, idx1) := goOne s acc idx
    collectLoopStmts goOne rest acc1 idx1

private def collectLoopArms (goOne : Stmt → Array LoopRecord → Nat → Array LoopRecord × Nat) :
    List SwitchArm → Array LoopRecord → Nat → Array LoopRecord × Nat
  | [], acc, idx => (acc, idx)
  | arm :: rest, acc, idx =>
    let (acc1, idx1) := collectLoopStmts goOne arm.body acc idx
    collectLoopArms goOne rest acc1 idx1

private def collectLoopRecordsGo :
    Nat → Stmt → Array LoopRecord → Nat → Array LoopRecord × Nat
  | 0, _, acc, idx => (acc, idx)
  | fuel + 1, s, acc, idx =>
    match s with
    | .whileStmt cond b =>
      let rec0 : LoopRecord :=
        { index := idx, kind := "while", cond := some cond, step := none, body := b }
      collectLoopRecordsGo fuel b (acc.push rec0) (idx + 1)
    | .doWhileStmt b cond =>
      let rec0 : LoopRecord :=
        { index := idx, kind := "do-while", cond := some cond, step := none, body := b }
      collectLoopRecordsGo fuel b (acc.push rec0) (idx + 1)
    | .forStmt _ cond? step? b =>
      let rec0 : LoopRecord :=
        { index := idx, kind := "for", cond := cond?, step := step?, body := b }
      let acc1 := acc.push rec0
      let (acc2, idx2) := match step? with
        | some st => collectLoopRecordsGo fuel st acc1 (idx + 1)
        | none => (acc1, idx + 1)
      collectLoopRecordsGo fuel b acc2 idx2
    | .block stmts => collectLoopStmts (collectLoopRecordsGo fuel) stmts acc idx
    | .ifStmt _ thn els? =>
      let (acc1, idx2) := collectLoopRecordsGo fuel thn acc idx
      match els? with
      | some els => collectLoopRecordsGo fuel els acc1 idx2
      | none => (acc1, idx2)
    | .labelStmt _ st => collectLoopRecordsGo fuel st acc idx
    | .switchStmt _ arms => collectLoopArms (collectLoopRecordsGo fuel) arms acc idx
    | _ => (acc, idx)

private def auditLoopRecord (lr : LoopRecord) (fd : FnDef) : LoopAudit :=
  let loopReason? := fd.boundedLoops.lookup lr.index
  let fnReason? := if !fd.boundedReasons.isEmpty then
    some (String.intercalate "; " fd.boundedReasons)
  else none
  let condStr := match lr.cond with
    | some c => exprToStringGo 1024 c
    | none => "(none)"
  let stepTicks := match lr.step with
    | some st => stmtUpdatesTicksGo 1024 st
    | none => none
  let bodyTicks := stmtUpdatesTicksGo 1024 lr.body
  let condTickMsg? := match lr.cond with
    | some c => checkCondTickGuarded c
    | none => none
  let condBound? := match lr.cond with
    | some c => findSmallConstantBoundGo 256 c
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

private def pushAllStrs : List String → Array String → Array String
  | [], acc => acc
  | s :: rest, acc => pushAllStrs rest (acc.push s)

private def collectExprListCallees (goOne : Array String → Expr → Array String) :
    List Expr → Array String → Array String
  | [], acc => acc
  | e :: rest, acc => collectExprListCallees goOne rest (goOne acc e)

private def collectExprCalleesGo (tblTargets : Std.HashMap String (List String)) :
    Nat → Array String → Expr → Array String
  | 0, acc, _ => acc
  | fuel + 1, acc, e =>
    match e with
    | .call fn args =>
      let acc1 := match parseCallTableCallee? fn with
        | some tbl => pushAllStrs (tblTargets.get? tbl |>.getD []) acc
        | none => acc.push fn
      collectExprListCallees (collectExprCalleesGo tblTargets fuel) args acc1
    | .callInd callee args =>
      let a1 := collectExprCalleesGo tblTargets fuel acc callee
      collectExprListCallees (collectExprCalleesGo tblTargets fuel) args a1
    | .unary _ e | .cast _ e | .sizeofExpr e | .field e _ | .arrow e _ =>
      collectExprCalleesGo tblTargets fuel acc e
    | .binary _ l r =>
      collectExprCalleesGo tblTargets fuel (collectExprCalleesGo tblTargets fuel acc l) r
    | .ternary c t e =>
      let a1 := collectExprCalleesGo tblTargets fuel acc c
      let a2 := collectExprCalleesGo tblTargets fuel a1 t
      collectExprCalleesGo tblTargets fuel a2 e
    | .index a i =>
      collectExprCalleesGo tblTargets fuel (collectExprCalleesGo tblTargets fuel acc a) i
    | _ => acc

private def collectStmtListCallees (goOne : Array String → Stmt → Array String) :
    List Stmt → Array String → Array String
  | [], acc => acc
  | s :: rest, acc => collectStmtListCallees goOne rest (goOne acc s)

private def collectArmListCallees (goOne : Array String → Stmt → Array String) :
    List SwitchArm → Array String → Array String
  | [], acc => acc
  | arm :: rest, acc =>
    collectArmListCallees goOne rest (collectStmtListCallees goOne arm.body acc)

private def collectStmtCalleesGo (tblTargets : Std.HashMap String (List String)) :
    Nat → Array String → Stmt → Array String
  | 0, acc, _ => acc
  | fuel + 1, acc, s =>
    match s with
    | .callStmt _ fn args =>
      let acc1 := match parseCallTableCallee? fn with
        | some tbl => pushAllStrs (tblTargets.get? tbl |>.getD []) acc
        | none => acc.push fn
      collectExprListCallees (collectExprCalleesGo tblTargets 1024) args acc1
    | .callIndStmt _ callee args =>
      let a1 := collectExprCalleesGo tblTargets 1024 acc callee
      collectExprListCallees (collectExprCalleesGo tblTargets 1024) args a1
    | .assign _ _ rhs => collectExprCalleesGo tblTargets 1024 acc rhs
    | .ifStmt c thn els? =>
      let a1 := collectStmtCalleesGo tblTargets fuel
        (collectExprCalleesGo tblTargets 1024 acc c) thn
      match els? with | some els => collectStmtCalleesGo tblTargets fuel a1 els | none => a1
    | .whileStmt c b =>
      collectStmtCalleesGo tblTargets fuel (collectExprCalleesGo tblTargets 1024 acc c) b
    | .doWhileStmt b c =>
      collectExprCalleesGo tblTargets 1024 (collectStmtCalleesGo tblTargets fuel acc b) c
    | .forStmt init? cond? step? b =>
      let a1 := match init? with
        | some st => collectStmtCalleesGo tblTargets fuel acc st | none => acc
      let a2 := match cond? with
        | some c => collectExprCalleesGo tblTargets 1024 a1 c | none => a1
      let a3 := match step? with
        | some st => collectStmtCalleesGo tblTargets fuel a2 st | none => a2
      collectStmtCalleesGo tblTargets fuel a3 b
    | .switchStmt c arms =>
      collectArmListCallees (collectStmtCalleesGo tblTargets fuel) arms
        (collectExprCalleesGo tblTargets 1024 acc c)
    | .block stmts => collectStmtListCallees (collectStmtCalleesGo tblTargets fuel) stmts acc
    | .labelStmt _ st => collectStmtCalleesGo tblTargets fuel acc st
    | .retStmt es => collectExprListCallees (collectExprCalleesGo tblTargets 1024) es acc
    | .assumeStmt c | .checkStmt c _ | .assertStmt c _ =>
      collectExprCalleesGo tblTargets 1024 acc c
    | _ => acc

private def dedupStrArr (raw : Array String) : List String :=
  let rec go (rem i : Nat) (seen : Std.HashSet String) (out : Array String) : List String :=
    match rem with
    | 0 => out.toList
    | r + 1 =>
      if h : i < raw.size then
        let c := raw[i]
        if seen.contains c then go r (i + 1) seen out
        else go r (i + 1) (seen.insert c) (out.push c)
      else out.toList
  go raw.size 0 {} #[]

private def fnCallees (fd : FnDef)
    (tblTargets : Std.HashMap String (List String) := {}) : List String :=
  let raw := collectStmtListCallees (collectStmtCalleesGo tblTargets 2048) fd.body #[]
  dedupStrArr raw

private def enqueueCallees :
    List String → Std.HashSet String → Array String → Array String →
    Std.HashSet String × Array String × Array String
  | [], visited, queue, out => (visited, queue, out)
  | callee :: rest, visited, queue, out =>
    if visited.contains callee then
      enqueueCallees rest visited queue out
    else
      enqueueCallees rest (visited.insert callee) (queue.push callee) (out.push callee)

private def bfsReachable (callMap : Std.HashMap String (List String)) :
    Nat → Nat → Std.HashSet String → Array String → Array String → List String
  | 0, _, _, _, out => out.toList
  | fuel + 1, head, visited, queue, out =>
    if h : head < queue.size then
      let cur := queue[head]
      let (visited', queue', out') :=
        enqueueCallees (callMap.get? cur |>.getD []) visited queue out
      bfsReachable callMap fuel (head + 1) visited' queue' out'
    else out.toList

private def computeReachable (start : String)
    (callMap : Std.HashMap String (List String)) : List String :=
  let vis0 := (Std.HashSet.emptyWithCapacity : Std.HashSet String).insert start
  bfsReachable callMap (callMap.size + 64) 0 vis0 #[start] #[]

private def filterExtCallees (tagMap : Std.HashMap String FnTag) :
    List String → List String → List String
  | [], accRev => accRev.reverse
  | c :: rest, accRev =>
    let keep := (tagMap.get? c).getD .unannotated == .extension
    filterExtCallees tagMap rest (if keep then c :: accRev else accRev)

private def auditLoopList (fd : FnDef) :
    List LoopRecord → List LoopAudit → Bool → List LoopAudit × Bool
  | [], accRev, hasViol => (accRev.reverse, hasViol)
  | lr :: rest, accRev, hasViol =>
    let a := auditLoopRecord lr fd
    auditLoopList fd rest (a :: accRev) (hasViol || !a.verdict.isOk)

/-- Audit a single parsed C0 function definition against a whole-module context. -/
public def auditFunction (fd : FnDef) (callMap : Std.HashMap String (List String))
    (tagMap : Std.HashMap String FnTag) (defaultTag : FnTag := .unannotated) : FnAuditReport :=
  let provenance : Option Provenance := fd.upstreamLoc.map fun loc =>
    { loc, upstreamFn := fd.upstreamFn.getD fd.name }
  let tag : FnTag :=
    if fd.isExtension then .extension
    else if fd.isFidelity then .fidelity
    else defaultTag
  let direct := callMap.get? fd.name |>.getD (fnCallees fd)
  let reachable := computeReachable fd.name callMap
  let extReach := filterExtCallees tagMap reachable []
  let isFidelityClean := if tag == .fidelity then extReach.isEmpty else true
  let lrs := (collectLoopRecordsGo 2048 (.block fd.body) #[] 0).1.toList
  let (loops, hasLoopViolations) := auditLoopList fd lrs [] false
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

private def buildCallTblTargets :
    List CallTableDecl → Std.HashMap String (List String) → Std.HashMap String (List String)
  | [], m => m
  | td :: rest, m => buildCallTblTargets rest (m.insert td.name td.targets)

private def collectAuditFnDefs (defaultTag : FnTag)
    (tblTargets : Std.HashMap String (List String)) :
    List Decl → Array FnDef → Std.HashMap String (List String) →
    Std.HashMap String FnTag →
    Array FnDef × Std.HashMap String (List String) × Std.HashMap String FnTag
  | [], fnDefs, callMap, tagMap => (fnDefs, callMap, tagMap)
  | d :: rest, fnDefs, callMap, tagMap =>
    match d with
    | .fnDef fd =>
      let tag := if fd.isExtension then .extension
        else if fd.isFidelity then .fidelity
        else defaultTag
      collectAuditFnDefs defaultTag tblTargets rest
        (fnDefs.push fd) (callMap.insert fd.name (fnCallees fd tblTargets))
        (tagMap.insert fd.name tag)
    | _ => collectAuditFnDefs defaultTag tblTargets rest fnDefs callMap tagMap

private def checkTuPragmas : List Decl → Bool → Bool → Bool × Bool
  | [], fid, ext => (fid, ext)
  | .pragma .fidelity :: rest, _, ext => checkTuPragmas rest true ext
  | .pragma .extension :: rest, fid, _ => checkTuPragmas rest fid true
  | _ :: rest, fid, ext => checkTuPragmas rest fid ext

private def auditFnArr (callMap : Std.HashMap String (List String))
    (tagMap : Std.HashMap String FnTag) (defaultTag : FnTag) (fnDefs : Array FnDef) :
    List FnAuditReport × Nat :=
  let rec go (rem i passed : Nat) (accRev : List FnAuditReport) : List FnAuditReport × Nat :=
    match rem with
    | 0 => (accRev.reverse, passed)
    | r + 1 =>
      if h : i < fnDefs.size then
        let rep := auditFunction fnDefs[i] callMap tagMap defaultTag
        let p' := if rep.isFidelityClean && !rep.hasLoopViolations then passed + 1 else passed
        go r (i + 1) p' (rep :: accRev)
      else (accRev.reverse, passed)
  go fnDefs.size 0 0 []

/-- Audit an entire parsed `TranslationUnit`. -/
public def auditTranslationUnit (tu : TranslationUnit) (modName : String := "c0_module") :
    ModuleAuditReport :=
  let (hasModFid, hasModExt) := checkTuPragmas tu.decls false false
  let defaultTag : FnTag :=
    if hasModExt && !hasModFid then .extension
    else if hasModFid && !hasModExt then .fidelity
    else .unannotated
  let tblTargets := buildCallTblTargets tu.callTables {}
  let (fnDefs, callMap, tagMap) := collectAuditFnDefs defaultTag tblTargets tu.decls #[] {} {}
  let (fnReports, passedFns) := auditFnArr callMap tagMap defaultTag fnDefs
  let totalFns := fnReports.length
  {
    moduleName := modName
    fnReports
    totalFns
    passedFns
    hasViolations := passedFns < totalFns
  }

/-- Audit a C0 source string directly (with optional header map). -/
public def auditC0Source (src : String) (modName : String := "c0_module")
    (headers : Std.HashMap String String := {}) : Except String ModuleAuditReport := do
  let tu ← parseC0 src headers
  pure (auditTranslationUnit tu modName)

private def findFnAuditReport (fnName : String) : List FnAuditReport → Option FnAuditReport
  | [] => none
  | r :: rest => if r.fnName == fnName then some r else findFnAuditReport fnName rest

/-- Look up a single function's audit report from a C0 source string. -/
public def auditC0Fn (src : String) (fnName : String)
    (headers : Std.HashMap String String := {}) : Except String FnAuditReport := do
  let rep ← auditC0Source src "c0_module" headers
  match findFnAuditReport fnName rep.fnReports with
  | some r => pure r
  | none => throw s!"function '{fnName}' not found in audit"

/-! ## Direct PHOAS `Lean.Expr` Builder from `LExpr` -/

private def tyToExprGo : Ty → Lean.Expr
  | .bool => boolTyExpr
  | .bits 8 => i8TyExpr
  | .bits 16 => i16TyExpr
  | .bits 32 => i32TyExpr
  | .bits 64 => i64TyExpr
  | .bits n => mkApp (Lean.mkConst ``LeanQbe.T.Ty.bits) (mkNatLit n)
  | .float f => mkFloatTy f
  | .pair a b => mkPairTy (tyToExprGo a) (tyToExprGo b)

public def tyToExpr (t : Ty) : Lean.Expr := tyToExprGo t

private def valToExprGo : (t : Ty) → Val t → Lean.Expr
  | .bool, true => Lean.mkConst ``Bool.true
  | .bool, false => Lean.mkConst ``Bool.false
  | .bits n, v => bvNatLit (mkNatLit n) v.toNat
  | .float f, v => bvNatLit (mkNatLit f.width) v.toNat
  | .pair a b, (va, vb) =>
    let ta := mkApp (mkQbeTC "Val") (tyToExprGo a)
    let tb := mkApp (mkQbeTC "Val") (tyToExprGo b)
    mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) ta tb (valToExprGo a va) (valToExprGo b vb)

public def valToExpr (t : Ty) (v : Val t) : Lean.Expr := valToExprGo t v

public def cmpOpToExpr (o : CmpOp) : Lean.Expr :=
  mkCmpOpC <| match o with
    | .eq => "eq" | .ne => "ne" | .ult => "ult" | .ule => "ule"
    | .ugt => "ugt" | .uge => "uge" | .slt => "slt" | .sle => "sle"
    | .sgt => "sgt" | .sge => "sge"

public def fcmpOpToExpr (o : FCmpOp) : Lean.Expr :=
  mkFCmpOpC <| match o with
    | .eq => "eq" | .ne => "ne" | .lt => "lt" | .le => "le"
    | .gt => "gt" | .ge => "ge" | .ord => "ord" | .uno => "uno"

@[noinline] private def mkTyOp (nm : String) (t : Ty) : Except String Lean.Expr :=
  pure <| mkApp (mkOpCodeC nm) (tyToExprGo t)

@[noinline] private def mkNatOp (nm : String) (n : Nat) : Except String Lean.Expr :=
  pure <| mkApp (mkOpCodeC nm) (mkNatLit n)

@[noinline] private def mkNat2Op (nm : String) (m n : Nat) : Except String Lean.Expr :=
  pure <| mkApp2 (mkOpCodeC nm) (mkNatLit m) (mkNatLit n)

public def opCodeToExpr {sig rs : List Ty} : OpCode sig rs → Except String Lean.Expr
  | .copy t => mkTyOp "copy" t
  | .add t => mkTyOp "add" t
  | .sub t => mkTyOp "sub" t
  | .mul t => mkTyOp "mul" t
  | .neg t => mkTyOp "neg" t
  | .and t => mkTyOp "and" t
  | .or t => mkTyOp "or" t
  | .xor t => mkTyOp "xor" t
  | .not t => mkTyOp "not" t
  | .shl t => mkTyOp "shl" t
  | .lshr t => mkTyOp "lshr" t
  | .ashr t => mkTyOp "ashr" t
  | .rotl t => mkTyOp "rotl" t
  | .rotr t => mkTyOp "rotr" t
  | .fadd t => mkTyOp "fadd" t
  | .fsub t => mkTyOp "fsub" t
  | .fmul t => mkTyOp "fmul" t
  | .fdiv t => mkTyOp "fdiv" t
  | .fneg t => mkTyOp "fneg" t
  | .fabs t => mkTyOp "fabs" t
  | .fsqrt t => mkTyOp "fsqrt" t
  | .ffma t => mkTyOp "ffma" t
  | .select t => mkTyOp "select" t
  | .clz n => mkNatOp "clz" n
  | .ctz n => mkNatOp "ctz" n
  | .popcnt n => mkNatOp "popcnt" n
  | .ofBool n => mkNatOp "ofBool" n
  | .addc n => mkNatOp "addc" n
  | .subb n => mkNatOp "subb" n
  | .umulw n => mkNatOp "umulw" n
  | .udiv n => mkNatOp "udiv" n
  | .sdiv n => mkNatOp "sdiv" n
  | .urem n => mkNatOp "urem" n
  | .srem n => mkNatOp "srem" n
  | .zext m n => mkNat2Op "zext" m n
  | .sext m n => mkNat2Op "sext" m n
  | .trunc m n => mkNat2Op "trunc" m n
  | .cmp o t m _ =>
    let me := tyToExprGo m
    pure <| mkApp4 (mkOpCodeC "cmp") (cmpOpToExpr o) (tyToExprGo t) me (mkMaskEqRefl me)
  | .fcmp o t m _ =>
    let me := tyToExprGo m
    pure <| mkApp4 (mkOpCodeC "fcmp") (fcmpOpToExpr o) (tyToExprGo t) me (mkMaskEqRefl me)
  | .bitcast t u _ =>
    let eqPf := mkApp2 (Lean.mkConst ``Eq.refl [.succ .zero])
      (Lean.mkConst ``Nat) (mkNatLit t.size)
    pure <| mkApp3 (mkOpCodeC "bitcast") (tyToExprGo t) (tyToExprGo u) eqPf
  | .fptoui f n => pure <| mkApp2 (mkOpCodeC "fptoui") (fmtConst f) (mkNatLit n)
  | .fptosi f n => pure <| mkApp2 (mkOpCodeC "fptosi") (fmtConst f) (mkNatLit n)
  | .uitofp n f => pure <| mkApp2 (mkOpCodeC "uitofp") (mkNatLit n) (fmtConst f)
  | .sitofp n f => pure <| mkApp2 (mkOpCodeC "sitofp") (mkNatLit n) (fmtConst f)
  | .prefetch .t0 => pure <| mkApp (mkOpCodeC "prefetch") (Lean.mkConst ``LeanQbe.T.PrefetchHint.t0)
  | .prefetch .t1 => pure <| mkApp (mkOpCodeC "prefetch") (Lean.mkConst ``LeanQbe.T.PrefetchHint.t1)
  | .mkpair a b => pure <| mkApp2 (mkOpCodeC "mkpair") (tyToExprGo a) (tyToExprGo b)
  | .unpair a b => pure <| mkApp2 (mkOpCodeC "unpair") (tyToExprGo a) (tyToExprGo b)
  | .vfcvt s d => pure <| mkApp2 (mkOpCodeC "vfcvt") (tyToExprGo s) (tyToExprGo d)
  | _ => throw "unsupported OpCode in C0 elaborator"

private structure TupleProjSpec : Type where
  idx : Nat
  headTys : Array Lean.Expr
  tailTupTys : Array Lean.Expr

private def TupleProjSpec.apply (p : TupleProjSpec) (base : Lean.Expr) : Lean.Expr :=
  let sndC := Lean.mkConst ``Prod.snd [.zero, .zero]
  let rec go (rem k : Nat) (cur : Lean.Expr) : Lean.Expr :=
    match rem with
    | 0 => cur
    | r + 1 =>
      go r (k + 1) (mkApp3 sndC (p.headTys.getD k default) (p.tailTupTys.getD k default) cur)
  let cur := go p.idx 0 base
  mkApp3 (Lean.mkConst ``Prod.fst [.zero, .zero])
    (p.headTys.getD p.idx default) (p.tailTupTys.getD p.idx default) cur

private def mapHeadTys (f : Lean.Expr) (elems : Array Lean.Expr) : Array Lean.Expr :=
  let rec go (rem i : Nat) (acc : Array Lean.Expr) : Array Lean.Expr :=
    match rem with
    | 0 => acc
    | r + 1 => if h : i < elems.size then go r (i + 1) (acc.push (mkApp f elems[i])) else acc
  go elems.size 0 (Array.emptyWithCapacity elems.size)

/-- Build `Tup elemKind f elemTys` together with `O(n)` suffix-shared `(f tₖ)` and tail
`Tup elemKind f [tₖ₊₁, …]` arrays matching `mkTypedProj` bit-for-bit without `O(n²)` list
rebuilds on every variable or label reference. -/
private def mkTupleSpine (elemKind f : Lean.Expr) (elemTys : List Lean.Expr) :
    Lean.Expr × Array Lean.Expr × Array Lean.Expr :=
  let elems := elemTys.toArray
  let n := elems.size
  let tupC := mkQbeTC "Tup"
  let consC := Lean.mkConst ``List.cons [.zero]
  let nilList := mkApp (Lean.mkConst ``List.nil [.zero]) elemKind
  let rec go (rem : Nat) (curList : Lean.Expr) (revAcc : Array Lean.Expr) :
      Lean.Expr × Array Lean.Expr :=
    match rem with
    | 0 => (curList, revAcc)
    | idx + 1 =>
      let tailTup := mkApp3 tupC elemKind f curList
      let nextList := mkApp3 consC elemKind (elems.getD idx default) curList
      go idx nextList (revAcc.push tailTup)
  let (fullList, tailTupsRev) := go n nilList (Array.emptyWithCapacity n)
  let fullTupTy := mkApp3 tupC elemKind f fullList
  let headTys := mapHeadTys f elems
  (fullTupTy, headTys, tailTupsRev.reverse)

private def mkTupElemsFastGo (elemKind f : Lean.Expr) :
    List Lean.Expr → List Lean.Expr → Lean.Expr × Lean.Expr
  | [], _ =>
    (mkApp (Lean.mkConst ``List.nil [.zero]) elemKind, Lean.mkConst ``Unit.unit)
  | t :: ts, vals =>
    match vals with
    | [] => (mkApp (Lean.mkConst ``List.nil [.zero]) elemKind, Lean.mkConst ``Unit.unit)
    | v :: vs =>
      let (tailList, tailVal) := mkTupElemsFastGo elemKind f ts vs
      let tailTupTy := mkApp3 (mkQbeTC "Tup") elemKind f tailList
      let fullList := mkApp3 (Lean.mkConst ``List.cons [.zero]) elemKind t tailList
      let pairVal :=
        mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) (mkApp f t) tailTupTy v tailVal
      (fullList, pairVal)

/-- `O(k)` suffix-shared equivalent of `mkTupElems` (avoids `O(k²)` `mkTupTy` list rebuilds
on multi-parameter block jumps and calls while producing the exact same `Lean.Expr`). -/
public def mkTupElemsFast (elemKind f : Lean.Expr) (tys vals : List Lean.Expr) : Lean.Expr :=
  (mkTupElemsFastGo elemKind f tys vals).2

private structure ElabCtx : Type where
  V : Lean.Expr
  L : Lean.Expr
  rsExpr : Lean.Expr
  depth : Nat := 0
  vars : Std.HashMap Nat (Nat × Option TupleProjSpec × Lean.Expr) := {}
  lbls : Std.HashMap Nat (Nat × Option TupleProjSpec × Lean.Expr) := {}

private def ElabCtx.varRef (ctx : ElabCtx) (id : Nat) : Except String Lean.Expr :=
  match ctx.vars.get? id with
  | some (lvl, proj?, _) =>
    let base := Lean.Expr.bvar (ctx.depth - 1 - lvl)
    pure <| match proj? with
      | none => base
      | some p => p.apply base
  | none => throw s!"C0 elab: unbound variable id {id}"

private def ElabCtx.lblRef (ctx : ElabCtx) (lid : Nat) : Except String (Lean.Expr × Lean.Expr) :=
  match ctx.lbls.get? lid with
  | some (lvl, proj?, sigExpr) =>
    let base := Lean.Expr.bvar (ctx.depth - 1 - lvl)
    let r := match proj? with
      | none => base
      | some p => p.apply base
    pure (r, sigExpr)
  | none => throw s!"C0 elab: unbound label id {lid}"

private def mapTyExprs : List Ty → List Lean.Expr → List Lean.Expr
  | [], accRev => accRev.reverse
  | t :: rest, accRev => mapTyExprs rest (tyToExprGo t :: accRev)

private def mapLVarTyExprs : List LVar → List Lean.Expr → List Lean.Expr
  | [], accRev => accRev.reverse
  | v :: rest, accRev => mapLVarTyExprs rest (tyToExprGo v.ty :: accRev)

private def mapSymLits : List Sym → List Lean.Expr → List Lean.Expr
  | [], accRev => accRev.reverse
  | s :: rest, accRev => mapSymLits rest (mkStrLit s :: accRev)

private def argToExpr (ctx : ElabCtx) (a : LArg) : Except String Lean.Expr := do
  let tyE := tyToExprGo a.ty
  match a with
  | .var id _ =>
    let vRef ← ctx.varRef id
    pure <| mkApp3 (Lean.mkConst ``LeanQbe.T.Arg.var) ctx.V tyE vRef
  | .imm t v =>
    pure <| mkApp3 (Lean.mkConst ``LeanQbe.T.Arg.imm) ctx.V tyE (valToExprGo t v)

private def argListToTupExpr (ctx : ElabCtx) (args : List LArg) : Except String Lean.Expr := do
  let argF := mkArgApp ctx.V
  let rec go : List LArg → List Lean.Expr → List Lean.Expr →
      Except String (List Lean.Expr × List Lean.Expr)
    | [], tysRev, valsRev => pure (tysRev.reverse, valsRev.reverse)
    | a :: rest, tysRev, valsRev => do
      let ve ← argToExpr ctx a
      go rest (tyToExprGo a.ty :: tysRev) (ve :: valsRev)
  let (tys, vals) ← go args [] []
  pure (mkTupElemsFast tyConst argF tys vals)

private def withLoadVar (ctx : ElabCtx) (lv : LVar) (k : ElabCtx → Except String Lean.Expr) :
    Except String Lean.Expr := do
  let lvl := ctx.depth
  let tyE := tyToExprGo lv.ty
  let vTy := mkApp ctx.V tyE
  let ctx' := {
    ctx with
    depth := ctx.depth + 1
    vars := ctx.vars.insert lv.id (lvl, none, tyE)
  }
  let body ← k ctx'
  pure (.lam (Name.mkSimple lv.name) vTy body .default)

private def insertTupleLVars (lvl : Nat) (headTys tailTupTys : Array Lean.Expr) :
    Nat → List LVar → List Lean.Expr →
    Std.HashMap Nat (Nat × Option TupleProjSpec × Lean.Expr) →
    Std.HashMap Nat (Nat × Option TupleProjSpec × Lean.Expr)
  | _, [], _, vars => vars
  | _, _, [], vars => vars
  | i, lv :: lvs, tyE :: tes, vars =>
    let proj := some { idx := i, headTys, tailTupTys }
    insertTupleLVars lvl headTys tailTupTys (i + 1) lvs tes (vars.insert lv.id (lvl, proj, tyE))

private def withTupleLVars (ctx : ElabCtx) (lvs : List LVar)
    (k : ElabCtx → Except String Lean.Expr) : Except String Lean.Expr := do
  let lvl := ctx.depth
  let elemTys := mapLVarTyExprs lvs []
  let (tupTy, headTys, tailTupTys) := mkTupleSpine tyConst ctx.V elemTys
  let vars := insertTupleLVars lvl headTys tailTupTys 0 lvs elemTys ctx.vars
  let ctx' := { ctx with depth := ctx.depth + 1, vars }
  let body ← k ctx'
  pure (.lam `p tupTy body .default)

private def insertGroupLabels (lvl : Nat) (headTys tailTupTys : Array Lean.Expr) :
    Nat → List ((Nat × List LVar × LExpr) × Lean.Expr) →
    Std.HashMap Nat (Nat × Option TupleProjSpec × Lean.Expr) →
    Std.HashMap Nat (Nat × Option TupleProjSpec × Lean.Expr)
  | _, [], lbls => lbls
  | j, ((lid, _, _), sigE) :: rest, lbls =>
    let proj := some { idx := j, headTys, tailTupTys }
    insertGroupLabels lvl headTys tailTupTys (j + 1) rest (lbls.insert lid (lvl, proj, sigE))

private def mapBlockSpecSigs :
    List ((Nat × List LVar × LExpr) × Lean.Expr) → List Lean.Expr → List Lean.Expr
  | [], accRev => accRev.reverse
  | (_, sigE) :: rest, accRev => mapBlockSpecSigs rest (sigE :: accRev)

private def withGroupLabelsL (ctx : ElabCtx)
    (blockSpecs : List ((Nat × List LVar × LExpr) × Lean.Expr))
    (k : ElabCtx → Except String Lean.Expr) : Except String Lean.Expr := do
  let lvl := ctx.depth
  let elemTys := mapBlockSpecSigs blockSpecs []
  let (tupTy, headTys, tailTupTys) := mkTupleSpine listTyConst ctx.L elemTys
  let lbls := insertGroupLabels lvl headTys tailTupTys 0 blockSpecs ctx.lbls
  let ctx' := { ctx with depth := ctx.depth + 1, lbls }
  let body ← k ctx'
  pure (.lam `Js tupTy body .default)

private def mkBlocksExprList (goExpr : ElabCtx → LExpr → Except String Lean.Expr) (ctx : ElabCtx) :
    List ((Nat × List LVar × LExpr) × Lean.Expr) → Except String (Lean.Expr × Lean.Expr)
  | [] =>
    pure (mkApp (Lean.mkConst ``List.nil [.zero]) listTyConst,
      mkApp3 (mkBlocksC "nil") ctx.V ctx.L ctx.rsExpr)
  | ((_, ps, body), tsE) :: rest => do
    let bLam ← withTupleLVars ctx ps fun ctx' => goExpr ctx' body
    let (restSigE, bsE) ← mkBlocksExprList goExpr ctx rest
    let fullSigE := mkApp3 (Lean.mkConst ``List.cons [.zero]) listTyConst tsE restSigE
    let consE := mkAppN (mkBlocksC "cons")
      #[ctx.V, ctx.L, ctx.rsExpr, tsE, restSigE, bLam, bsE]
    pure (fullSigE, consE)

private def buildBlockSpecs :
    List (Nat × List LVar × LExpr) → List ((Nat × List LVar × LExpr) × Lean.Expr) →
    List ((Nat × List LVar × LExpr) × Lean.Expr)
  | [], accRev => accRev.reverse
  | b@(_, ps, _) :: rest, accRev =>
    buildBlockSpecs rest ((b, listLit tyConst (mapLVarTyExprs ps [])) :: accRev)

private def lExprToLeanExprGo : Nat → ElabCtx → LExpr → Except String Lean.Expr
  | 0, _, _ => throw "C0 elab: expression nesting depth exceeded"
  | fuel + 1, ctx, e =>
    match e with
    | .let_ op binders k => do
      let rsE := listLit tyConst (mapTyExprs op.rs [])
      let sigE := listLit tyConst (mapTyExprs op.sig [])
      let codeE ← opCodeToExpr op.code
      let argsE ← argListToTupExpr ctx op.args
      let opE := mkApp5 (Lean.mkConst ``LeanQbe.T.Op.mk) ctx.V rsE sigE codeE argsE
      let lamE ← withTupleLVars ctx binders fun ctx' => lExprToLeanExprGo fuel ctx' k
      pure <| mkApp6 (mkExprC "let_") ctx.V ctx.L ctx.rsExpr rsE opE lamE
    | .roAddr sym binder k => do
      let lamE ← withLoadVar ctx binder fun ctx' => lExprToLeanExprGo fuel ctx' k
      pure <| mkApp5 (mkExprC "roAddr") ctx.V ctx.L ctx.rsExpr (mkStrLit sym) lamE
    | .fnAddr sym binder k => do
      let lamE ← withLoadVar ctx binder fun ctx' => lExprToLeanExprGo fuel ctx' k
      pure <| mkApp5 (mkExprC "fnAddr") ctx.V ctx.L ctx.rsExpr (mkStrLit sym) lamE
    | .callInd as bs fp args binders k => do
      let fpE ← argToExpr ctx fp
      let asE := listLit tyConst (mapTyExprs as [])
      let bsE := listLit tyConst (mapTyExprs bs [])
      let argsE ← argListToTupExpr ctx args
      let lamE ← withTupleLVars ctx binders fun ctx' => lExprToLeanExprGo fuel ctx' k
      pure <| mkAppN (mkExprC "callInd") #[ctx.V, ctx.L, ctx.rsExpr, fpE, asE, bsE, argsE, lamE]
    | .load t addr binder k => do
      let tE := tyToExprGo t
      let addrE ← argToExpr ctx addr
      let lamE ← withLoadVar ctx binder fun ctx' => lExprToLeanExprGo fuel ctx' k
      pure <| mkApp6 (mkExprC "load") ctx.V ctx.L ctx.rsExpr tE addrE lamE
    | .store t val addr k => do
      let tE := tyToExprGo t
      let valE ← argToExpr ctx val
      let addrE ← argToExpr ctx addr
      let restE ← lExprToLeanExprGo fuel ctx k
      pure <| mkAppN (mkExprC "store") #[ctx.V, ctx.L, ctx.rsExpr, tE, valE, addrE, restE]
    | .call f as bs args binders k => do
      let asE := listLit tyConst (mapTyExprs as [])
      let bsE := listLit tyConst (mapTyExprs bs [])
      let hintE := Lean.mkConst ``LeanQbe.T.InlineHint.auto
      let argsE ← argListToTupExpr ctx args
      let lamE ← withTupleLVars ctx binders fun ctx' => lExprToLeanExprGo fuel ctx' k
      pure <| mkAppN (mkExprC "call")
        #[ctx.V, ctx.L, ctx.rsExpr, mkStrLit f, asE, bsE, argsE, lamE, hintE]
    | .callTable tbl as bs idx args binders k => do
      let tblE := mkApp2 (Lean.mkConst ``LeanQbe.T.CallTable.mk)
        (mkStrLit tbl.name) (listLit (mkQbeTC "Sym") (mapSymLits tbl.targets []))
      let asE := listLit tyConst (mapTyExprs as [])
      let bsE := listLit tyConst (mapTyExprs bs [])
      let idxE ← argToExpr ctx idx
      let argsE ← argListToTupExpr ctx args
      let lamE ← withTupleLVars ctx binders fun ctx' => lExprToLeanExprGo fuel ctx' k
      pure <| mkAppN (mkExprC "callTable")
        #[ctx.V, ctx.L, ctx.rsExpr, tblE, asE, bsE, idxE, argsE, lamE]
    | .stackalloc size align ptr doneLbl outs body k => do
      if ptr.ty != i64 then
        throw s!"C0 elab: stackalloc pointer binder {ptr.id} must have type i64"
      let tsE := listLit tyConst (mapLVarTyExprs outs [])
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
      let bodyInner ← lExprToLeanExprGo fuel ctxBody body
      let bodyLam := Lean.Expr.lam (Name.mkSimple ptr.name) pTy
        (Lean.Expr.lam `done dTy bodyInner .default) .default
      let kLam ← withTupleLVars ctx outs fun ctx' => lExprToLeanExprGo fuel ctx' k
      pure <| mkAppN (mkExprC "stackalloc")
        #[ctx.V, ctx.L, ctx.rsExpr, mkNatLit size, mkNatLit align, tsE, bodyLam, kLam]
    | .jnz c t e => do
      let cE ← argToExpr ctx c
      let tE ← lExprToLeanExprGo fuel ctx t
      let eE ← lExprToLeanExprGo fuel ctx e
      pure <| mkApp6 (mkExprC "jnz") ctx.V ctx.L ctx.rsExpr cE tE eE
    | .jump lid _ args => do
      let (lRef, tsE) ← ctx.lblRef lid
      let argsE ← argListToTupExpr ctx args
      pure <| mkApp6 (mkExprC "jump") ctx.V ctx.L ctx.rsExpr tsE lRef argsE
    | .ret _ args => do
      let vsE ← argListToTupExpr ctx args
      pure <| mkApp4 (mkExprC "ret") ctx.V ctx.L ctx.rsExpr vsE
    | .exit f as args => do
      let asE := listLit tyConst (mapTyExprs as [])
      let argsE ← argListToTupExpr ctx args
      pure <| mkApp6 (mkExprC "exit") ctx.V ctx.L ctx.rsExpr (mkStrLit f) asE argsE
    | .hlt => pure <| mkApp3 (mkExprC "hlt") ctx.V ctx.L ctx.rsExpr
    | .group blocks k => do
      let blockSpecs := buildBlockSpecs blocks []
      let sigE := listLit listTyConst (mapBlockSpecSigs blockSpecs [])
      let bodiesLam ← withGroupLabelsL ctx blockSpecs fun ctx' => do
        let (_, bsE) ← mkBlocksExprList (lExprToLeanExprGo fuel) ctx' blockSpecs
        pure bsE
      let entryLam ← withGroupLabelsL ctx blockSpecs fun ctx' => lExprToLeanExprGo fuel ctx' k
      pure <| mkApp6 (mkExprC "group") ctx.V ctx.L ctx.rsExpr sigE bodiesLam entryLam

public def lFnToLeanExprM (lfn : LFn) : MetaM (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let asExpr := listLit tyConst (mapLVarTyExprs lfn.params [])
  let rsExpr := listLit tyConst (mapTyExprs lfn.rs [])
  let vSort := Lean.Expr.forallE `t tyConst (.sort 1) .default
  let lSort := Lean.Expr.forallE `ts listTyConst (.sort 1) .default
  withLocalDeclD `V vSort fun V =>
  withLocalDeclD `L lSort fun L => do
    let initCtx : ElabCtx := { V, L, rsExpr }
    let bodyLam ← match withTupleLVars initCtx lfn.params
        fun ctx' => lExprToLeanExprGo 65536 ctx' lfn.body with
      | .ok e => pure e
      | .error err => failMetaStr err
    let funcExpr ← mkLambdaFVars #[V, L] bodyLam
    shareMeta (funcExpr, asExpr, rsExpr)

/-! ## Acyclicity Check for Lowered Modules -/

private def collectBlockCalls (goOne : Array Sym → LExpr → Array Sym) :
    List (Nat × List LVar × LExpr) → Array Sym → Array Sym
  | [], acc => acc
  | (_, _, b) :: rest, acc => collectBlockCalls goOne rest (goOne acc b)

private def collectLExprCallsGo : Nat → Array Sym → LExpr → Array Sym
  | 0, acc, _ => acc
  | fuel + 1, acc, e =>
    match e with
    | .let_ _ _ k | .roAddr _ _ k | .fnAddr _ _ k | .load _ _ _ k | .store _ _ _ k =>
      collectLExprCallsGo fuel acc k
    | .call f _ _ _ _ k => collectLExprCallsGo fuel (acc.push f) k
    | .callTable tbl _ _ _ _ _ k => collectLExprCallsGo fuel (pushAllStrs tbl.targets acc) k
    | .callInd _ _ _ _ _ k => collectLExprCallsGo fuel acc k
    | .stackalloc _ _ _ _ _ body k =>
      collectLExprCallsGo fuel (collectLExprCallsGo fuel acc body) k
    | .jnz _ t e => collectLExprCallsGo fuel (collectLExprCallsGo fuel acc t) e
    | .jump _ _ _ | .ret _ _ | .exit _ _ _ | .hlt => acc
    | .group blocks k =>
      collectLExprCallsGo fuel (collectBlockCalls (collectLExprCallsGo fuel) blocks acc) k

public def lExprCalls (e : LExpr) : List Sym :=
  (collectLExprCallsGo 65536 #[] e).toList

private def checkCallTableTargets (fnName tblName : String) (as bs : List Ty)
    (sigs : Std.HashMap String (List Ty × List Ty)) : List Sym → Except String Unit
  | [] => pure ()
  | f :: rest => do
    match sigs.get? f with
    | some (fAs, fBs) =>
      if fAs != as || fBs != bs then
        throw (s!"call_table '{tblName}' in '{fnName}' target '{f}' signature mismatch")
    | none =>
      throw (s!"call_table '{tblName}' in '{fnName}' references undeclared function '{f}'")
    checkCallTableTargets fnName tblName as bs sigs rest

private def checkBlocksCyclic (goOne : LExpr → Except String Unit) :
    List (Nat × List LVar × LExpr) → Except String Unit
  | [] => pure ()
  | (_, _, b) :: rest => do goOne b; checkBlocksCyclic goOne rest

private def checkLExprCallsCyclicGo (fnName : String)
    (sigs : Std.HashMap String (List Ty × List Ty)) (exitSet : Std.HashSet String) :
    Nat → LExpr → Except String Unit
  | 0, _ => pure ()
  | fuel + 1, e =>
    match e with
    | .let_ _ _ k | .roAddr _ _ k | .load _ _ _ k | .store _ _ _ k =>
      checkLExprCallsCyclicGo fnName sigs exitSet fuel k
    | .fnAddr sym _ k => do
      if !sigs.contains sym then
        throw s!"fnAddr in '{fnName}' references undeclared function '{sym}'"
      checkLExprCallsCyclicGo fnName sigs exitSet fuel k
    | .callInd _ _ _ _ _ k => checkLExprCallsCyclicGo fnName sigs exitSet fuel k
    | .call f as bs _ _ k => do
      match sigs.get? f with
      | some (fAs, fBs) =>
        if fAs != as || fBs != bs then
          throw s!"call signature mismatch from '{fnName}' to '{f}'"
      | none =>
        throw s!"call from '{fnName}' to undeclared function '{f}'"
      checkLExprCallsCyclicGo fnName sigs exitSet fuel k
    | .callTable tbl as bs _ _ _ k => do
      checkCallTableTargets fnName tbl.name as bs sigs tbl.targets
      checkLExprCallsCyclicGo fnName sigs exitSet fuel k
    | .stackalloc _ _ _ _ _ body k => do
      checkLExprCallsCyclicGo fnName sigs exitSet fuel body
      checkLExprCallsCyclicGo fnName sigs exitSet fuel k
    | .jnz _ t e => do
      checkLExprCallsCyclicGo fnName sigs exitSet fuel t
      checkLExprCallsCyclicGo fnName sigs exitSet fuel e
    | .jump _ _ _ | .ret _ _ | .hlt => pure ()
    | .exit f _ _ =>
      if exitSet.contains f then pure ()
      else throw s!"exit from '{fnName}' to undeclared exit symbol '{f}'"
    | .group blocks k => do
      checkBlocksCyclic (checkLExprCallsCyclicGo fnName sigs exitSet fuel) blocks
      checkLExprCallsCyclicGo fnName sigs exitSet fuel k

private def insertStrSetList : List String → Std.HashSet String → Std.HashSet String
  | [], s => s
  | x :: rest, s => insertStrSetList rest (s.insert x)

private def collectExternSigs :
    List Extern → Std.HashSet String → Std.HashMap String (List Ty × List Ty) →
    Except String (Std.HashSet String × Std.HashMap String (List Ty × List Ty))
  | [], extSet, sigs => pure (extSet, sigs)
  | ex :: rest, extSet, sigs => do
    if extSet.contains ex.name then
      throw s!"duplicate extern declaration '{ex.name}'"
    collectExternSigs rest (extSet.insert ex.name) (sigs.insert ex.name (ex.as, ex.rs))

private def mapLVarTys : List LVar → List Ty → List Ty
  | [], accRev => accRev.reverse
  | v :: rest, accRev => mapLVarTys rest (v.ty :: accRev)

private def collectFnSigs (extSet : Std.HashSet String) :
    List LFn → Std.HashSet String → Std.HashMap String (List Ty × List Ty) →
    Except String (Std.HashSet String × Std.HashMap String (List Ty × List Ty))
  | [], fnSet, sigs => pure (fnSet, sigs)
  | fn :: rest, fnSet, sigs => do
    if fnSet.contains fn.name then
      throw s!"duplicate function definition '{fn.name}'"
    if extSet.contains fn.name then
      throw s!"function '{fn.name}' collides with extern declaration"
    collectFnSigs extSet rest (fnSet.insert fn.name)
      (sigs.insert fn.name (mapLVarTys fn.params [], fn.rs))

private def lookupTblTargets (nm : String) : List (String × List Sym) → Option (List Sym)
  | [] => none
  | (k, v) :: rest => if k == nm then some v else lookupTblTargets nm rest

private def collectCallTableSigs (fnSet extSet exitSet : Std.HashSet String) :
    List CallTable → List (String × List Sym) → Except String (List (String × List Sym))
  | [], tblMap => pure tblMap
  | tbl :: rest, tblMap => do
    if fnSet.contains tbl.name || extSet.contains tbl.name || exitSet.contains tbl.name then
      throw s!"call_table '{tbl.name}' collides with function/extern/exit symbol"
    if let some prev := lookupTblTargets tbl.name tblMap then
      if prev != tbl.targets then
        throw s!"inconsistent duplicate call_table '{tbl.name}'"
    collectCallTableSigs fnSet extSet exitSet rest ((tbl.name, tbl.targets) :: tblMap)

private def checkRodataDefs (fnSet extSet exitSet : Std.HashSet String)
    (tblMap : List (String × List Sym)) :
    List RodataDef → Std.HashSet String → Except String Unit
  | [], _ => pure ()
  | rd :: rest, roSet => do
    if rd.name.isEmpty || rd.name.startsWith ".L" then
      throw s!"invalid rodata symbol name '{rd.name}'"
    let inTbl := (lookupTblTargets rd.name tblMap).isSome
    if roSet.contains rd.name || fnSet.contains rd.name || extSet.contains rd.name ||
        exitSet.contains rd.name || inTbl then
      throw s!"rodata symbol '{rd.name}' collides with existing symbol"
    if !rd.alignOk then
      throw s!"invalid rodata alignment {rd.align} for '{rd.name}'"
    checkRodataDefs fnSet extSet exitSet tblMap rest (roSet.insert rd.name)

private def checkAllFnsCyclic (sigs : Std.HashMap String (List Ty × List Ty))
    (exitSet : Std.HashSet String) : List LFn → Except String Unit
  | [] => pure ()
  | fn :: rest => do
    checkLExprCallsCyclicGo fn.name sigs exitSet 65536 fn.body
    checkAllFnsCyclic sigs exitSet rest

/-- Validate cyclic / mutually recursive call and exit closure (`LinkRec.checkCyclic` invariant)
for a lowered C0 `LModule`. -/
public def checkLModuleCyclic (m : LModule) : Except String Unit := do
  let (extSet, sigs0) ← collectExternSigs m.externs {} {}
  let (fnSet, sigs) ← collectFnSigs extSet m.fns {} sigs0
  let exitSet := insertStrSetList m.exits {}
  let tblMap ← collectCallTableSigs fnSet extSet exitSet m.callTables []
  checkRodataDefs fnSet extSet exitSet tblMap m.rodata {}
  checkAllFnsCyclic sigs exitSet m.fns

private def collectExternNames :
    List Extern → Std.HashSet String → Except String (Std.HashSet String)
  | [], extSet => pure extSet
  | ex :: rest, extSet => do
    if extSet.contains ex.name then
      throw s!"duplicate extern declaration '{ex.name}'"
    collectExternNames rest (extSet.insert ex.name)

private def collectFnNameSet : List LFn → Std.HashSet String → Std.HashSet String
  | [], s => s
  | f :: rest, s => collectFnNameSet rest (s.insert f.name)

private def checkAcyclicCallees (fnName : String)
    (definedSoFar extSet fnNames : Std.HashSet String) :
    List Sym → Except String Unit
  | [] => pure ()
  | callee :: rest => do
    if callee == fnName then
      throw s!"recursive call to '{callee}' is not permitted in acyclic C0 module"
    if !definedSoFar.contains callee && !extSet.contains callee then
      if fnNames.contains callee then
        throw (s!"forward/cyclic call from '{fnName}' to '{callee}' violates " ++
          "callees-first acyclic module ordering")
      else
        throw s!"call from '{fnName}' to undeclared function '{callee}'"
    checkAcyclicCallees fnName definedSoFar extSet fnNames rest

private def checkAcyclicFns (extSet fnNames : Std.HashSet String) :
    List LFn → Std.HashSet String → Except String Unit
  | [], _ => pure ()
  | fn :: rest, definedSoFar => do
    if definedSoFar.contains fn.name then
      throw s!"duplicate function definition '{fn.name}'"
    if extSet.contains fn.name then
      throw s!"function '{fn.name}' collides with extern declaration"
    checkAcyclicCallees fn.name definedSoFar extSet fnNames (lExprCalls fn.body)
    checkAcyclicFns extSet fnNames rest (definedSoFar.insert fn.name)

public def checkLModuleAcyclic (m : LModule) : Except String Unit := do
  let extSet ← collectExternNames m.externs {}
  let exitSet := insertStrSetList m.exits {}
  let fnNames := collectFnNameSet m.fns {}
  checkRodataDefs fnNames extSet exitSet [] m.rodata {}
  checkAcyclicFns extSet fnNames m.fns {}

/-! ## Commands: `c0_decl!`, `c0_file!`, and `#c0_shape` -/

/-- Elaborate a reducible `@[expose]` abbrev declaration in the current environment. -/
public def addExposedAbbrev (name : Name) (type value : Lean.Expr)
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

private def promoteModuleExits (exits : List Sym) : List LFn → List LFn → List LFn
  | [], accRev => accRev.reverse
  | f :: rest, accRev =>
    promoteModuleExits exits rest ({ f with body := promoteExitCalls exits f.body } :: accRev)

private def elabConstTablesLoop (ns : Name) (forceExpose hasWp rodataTables : Bool) :
    List ResolvedConstTable → CommandElabM Unit
  | [] => pure ()
  | tbl :: rest => do
    elabConstTableDecls ns tbl forceExpose hasWp (asRodata := rodataTables)
    elabConstTablesLoop ns forceExpose hasWp rodataTables rest

private def elabRodataLoop (ns : Name) (forceExpose : Bool) : List RodataDef → CommandElabM Unit
  | [] => pure ()
  | rd :: rest => do
    let rdName := ns ++ Name.mkSimple (rd.name ++ "_rodata")
    if !(← getEnv).contains rdName then
      liftCoreM <| addExposedDecl rdName (mkQbeTC "RodataDef") (rodataDefToExpr rd) forceExpose
    elabRodataLoop ns forceExpose rest

private def elabCallTablesLoop (ns : Name) (forceExpose : Bool) :
    List CallTable → CommandElabM Unit
  | [] => pure ()
  | ct :: rest => do
    let ctName := ns ++ Name.mkSimple ct.name
    let ctVal := mkApp2 (Lean.mkConst ``LeanQbe.T.CallTable.mk)
      (mkStrLit ct.name) (listLit (mkQbeTC "Sym") (mapSymLits ct.targets []))
    let (ctTy, ctVal) ← shareCmd (mkQbeTC "CallTable", ctVal)
    liftCoreM <| addExposedAbbrev ctName ctTy ctVal forceExpose
    elabCallTablesLoop ns forceExpose rest

/-- Lower a parsed `TranslationUnit`, verify cyclic/acyclic call structure, and elaborate
const-tables and indirect `CallTable` declarations, returning the lowered `LModule`. -/
public def elabC0LModPrelude (tu : TranslationUnit) (exits : List Sym := [])
    (forceExpose pruneInline flattenElseIf balancedSwitch cyclic rodataTables : Bool := false) :
    CommandElabM LModule := do
  let layout ← match buildLayoutEnv tu (allowRodata := rodataTables) with
    | .ok e => pure e
    | .error err => failCmd err
  let tblList ← match buildConstTables layout tu (allowRodata := rodataTables) with
    | .ok ts => pure ts
    | .error err => failCmd err
  let lmod ← match lowerTranslationUnit tu (pruneInline := pruneInline)
      (flattenElseIf := flattenElseIf) (balancedSwitch := balancedSwitch)
      (rodataTables := rodataTables) with
    | .ok m => pure m
    | .error err => failCmd err
  let lmod : LModule := if exits.isEmpty then lmod else
    { lmod with fns := promoteModuleExits exits lmod.fns [] }
  if cyclic then
    if let .error err := checkLModuleCyclic lmod then failCmd err
  else
    if let .error err := checkLModuleAcyclic lmod then failCmd err
  let env ← getEnv
  let ns ← getCurrNamespace
  let hasWp := env.contains `LeanQbe.T.wp_join_group
  elabConstTablesLoop ns forceExpose hasWp rodataTables tblList
  elabRodataLoop ns forceExpose lmod.rodata
  elabCallTablesLoop ns forceExpose lmod.callTables
  pure lmod

private def mapNameConsts : List Name → List Lean.Expr → List Lean.Expr
  | [], accRev => accRev.reverse
  | nm :: rest, accRev => mapNameConsts rest (Lean.mkConst nm :: accRev)

private def mapRodataConsts (ns : Name) : List RodataDef → List Lean.Expr → List Lean.Expr
  | [], accRev => accRev.reverse
  | rd :: rest, accRev =>
    mapRodataConsts ns rest (Lean.mkConst (ns ++ Name.mkSimple (rd.name ++ "_rodata")) :: accRev)

private def mapExternExprs : List Extern → List Lean.Expr → List Lean.Expr
  | [], accRev => accRev.reverse
  | ex :: rest, accRev =>
    let e := mkApp3 (Lean.mkConst ``LeanQbe.T.Extern.mk) (mkStrLit ex.name)
      (listLit tyConst (mapTyExprs ex.as [])) (listLit tyConst (mapTyExprs ex.rs []))
    mapExternExprs rest (e :: accRev)

/-- Emit `<pfx>_fns`, optional `<pfx>_rodata` def (when `emitRodataDef`), and optional
`<pfx>_module` for an elaborated `LModule`. -/
public def elabC0ModuleFooter (ns pfx : Name) (fnConstNames : List Name) (lmod : LModule)
    (forceExpose emitModule emitRodataDef : Bool := false)
    (compile : Bool := true) : CommandElabM Name := do
  let fnType := mkQbeTC "Fn"
  let fnsName := ns ++ Name.mkSimple (pfx.toString ++ "_fns")
  let fnsTy := mkApp (Lean.mkConst ``List [.one]) fnType
  let fnsVal := listLit fnType (mapNameConsts fnConstNames []) .one
  let (fnsTy, fnsVal) ← shareCmd (fnsTy, fnsVal)
  liftCoreM <| addExposedDecl fnsName fnsTy fnsVal forceExpose (compile := compile)
  let roExpr ←
    if lmod.rodata.isEmpty then
      pure (listLit (mkQbeTC "RodataDef") [])
    else
      let rdType := mkQbeTC "RodataDef"
      let roVal := listLit rdType (mapRodataConsts ns lmod.rodata [])
      if emitRodataDef then
        let roName := ns ++ Name.mkSimple (pfx.toString ++ "_rodata")
        let roTy := mkApp (Lean.mkConst ``List [.zero]) rdType
        liftCoreM <| addExposedDecl roName roTy roVal forceExpose
        pure (Lean.mkConst roName)
      else
        pure roVal
  if emitModule then
    let modName := ns ++ Name.mkSimple (pfx.toString ++ "_module")
    let extsExpr := listLit (mkQbeTC "Extern") (mapExternExprs lmod.externs [])
    let exitsExpr := listLit (mkQbeTC "Sym") (mapSymLits lmod.exits [])
    let modVal := mkApp4 (Lean.mkConst ``LeanQbe.T.Module.mk)
      (Lean.mkConst fnsName) extsExpr exitsExpr roExpr
    let (modTy, modVal) ← shareCmd (mkQbeTC "Module", modVal)
    liftCoreM <| addExposedDecl modName modTy modVal forceExpose (compile := compile)
  pure fnsName

private def elabC0FnsLoop (ns : Name) (forceExpose registerShapes emitWf compile : Bool)
    (fnReports : List FnAuditReport) :
    List LFn → Array Name → CommandElabM (Array Name)
  | [], fnConstNames => pure fnConstNames
  | lfn :: rest, fnConstNames => do
    let leanName := ns ++ Name.mkSimple lfn.name
    let bodyName := ns ++ Name.mkSimple (lfn.name ++ "_body")
    let (funcExpr, asExpr, rsExpr) ← liftTermElabM (lFnToLeanExprM lfn)
    let (funcTy, funcExpr) ← shareCmd (mkApp2 (mkQbeTC "Func") asExpr rsExpr, funcExpr)
    liftCoreM <| addExposedDecl bodyName funcTy funcExpr forceExpose
      (compile := compile) (pruneLcnf := some true)
    modifyEnv fun env => c0LFnExt.modifyState env (·.insert bodyName lfn)
    let fnExpr := mkApp4 (Lean.mkConst ``LeanQbe.T.Fn.mk)
      (mkStrLit lfn.name) asExpr rsExpr (Lean.mkConst bodyName)
    let (fnTy, fnExpr) ← shareCmd (mkQbeTC "Fn", fnExpr)
    liftCoreM <| addExposedDecl leanName fnTy fnExpr forceExpose (compile := compile)
    if emitWf then
      let wfName := ns ++ Name.mkSimple (lfn.name ++ "_wf")
      let wfTy := mkApp3 (Lean.mkConst ``LeanQbe.T.Func.Wf) asExpr rsExpr (Lean.mkConst bodyName)
      let funcUniv ← liftTermElabM (getLevel funcTy)
      let reflPf := mkApp2 (Lean.mkConst ``Eq.refl [funcUniv]) funcTy (Lean.mkConst bodyName)
      let wfVal := mkApp4 (Lean.mkConst `LeanQbe.T.Func.wf_of_reify)
        asExpr rsExpr (Lean.mkConst bodyName) reflPf
      let (wfTy, wfVal) ← shareCmd (wfTy, wfVal)
      liftCoreM <| addDecl (.thmDecl {
        name := wfName, levelParams := [], type := wfTy, value := wfVal
      })
    if registerShapes then
      modifyEnv fun env =>
        let env := c0ShapeExt.addEntry env (leanName, lfn.shape)
        c0ShapeExt.addEntry env (bodyName, lfn.shape)
    if let some fnRep := findFnAuditReport lfn.name fnReports then
      modifyEnv fun env =>
        let env := c0AuditExt.addEntry env (leanName, .fn fnRep)
        c0AuditExt.addEntry env (bodyName, .fn fnRep)
    elabC0FnsLoop ns forceExpose registerShapes emitWf compile fnReports rest
      (fnConstNames.push leanName)

/-- Elaborate a C0 translation unit into kernel `<fn>_body : Func as rs` / `<fn> : Fn` defs in
the current namespace, plus `<pfx>_fns` (and, if `emitModule`, `<pfx>_module`) when a prefix
is given. `exits` lists runtime symbols whose calls are promoted into `.exit` terminators;
`forceExpose` exports all bodies; `registerShapes` records `#c0_shape` metadata;
`emitWf := true` proves `<fn>_wf : Func.Wf <fn>_body` via `Func.wf_of_reify`;
`pruneInline := true` omits `static inline` helper definitions from the elaborated module;
`compile := false` marks `<fn>_body`/`<fn>`/`<pfx>_fns`/`<pfx>_module` noncomputable (zero LCNF). -/
public def elabC0Module (modPrefix? : Option Name) (src : String) (exits : List Sym := [])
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
    | .error err => failCmd err
  let lmod ← elabC0LModPrelude tu exits forceExpose pruneInline flattenElseIf
    balancedSwitch cyclic rodataTables
  let ns ← getCurrNamespace
  let modAudit := auditTranslationUnit tu (modPrefix?.map (·.toString) |>.getD "anon_module")
  if emitWf && !env.contains `LeanQbe.T.Func.wf_of_reify then
    failCmd "elabC0Module (emitWf := true): import LeanQbe.T.FlatLemmas (or LeanQbe.T.Frontend.C0)"
  let fnConstNames ← elabC0FnsLoop ns forceExpose registerShapes emitWf compile modAudit.fnReports
    lmod.fns #[]
  if let some pfx := modPrefix? then
    let modLeanName := ns ++ pfx
    modifyEnv fun env => c0AuditExt.addEntry env (modLeanName, .mod modAudit)
    let _ ← elabC0ModuleFooter ns pfx fnConstNames.toList lmod forceExpose emitModule true
      (compile := compile)

private def collectEnumItems :
    List (String × Int) → Std.HashMap String Int → Array (String × Int) →
    Std.HashMap String Int × Array (String × Int)
  | [], m, ord => (m, ord)
  | (nm, v) :: rest, m, ord => collectEnumItems rest (m.insert nm v) (ord.push (nm, v))

private def collectExportDecls :
    List Decl → Std.HashMap String Int → Array (String × Int) →
    Std.HashSet String → Std.HashSet String → Std.HashSet String →
    Std.HashMap String Int × Array (String × Int) ×
      Std.HashSet String × Std.HashSet String × Std.HashSet String
  | [], ec, eo, td, ts, tu => (ec, eo, td, ts, tu)
  | d :: rest, ec, eo, td, ts, tu =>
    match d with
    | .enumConsts items =>
      let (ec', eo') := collectEnumItems items ec eo
      collectExportDecls rest ec' eo' td ts tu
    | .typedef nm _ => collectExportDecls rest ec eo (td.insert nm) ts tu
    | .structDef sd =>
      if sd.isUnion then collectExportDecls rest ec eo td ts (tu.insert sd.name)
      else collectExportDecls rest ec eo td (ts.insert sd.name) tu
    | _ => collectExportDecls rest ec eo td ts tu

private def emitEnumConstsLoop (ns : Name) (forceExpose : Bool) (enumOrder : Array (String × Int)) :
    Nat → Nat → Std.HashSet String → CommandElabM (Std.HashSet String)
  | 0, _, emitted => pure emitted
  | r + 1, i, emitted => do
    if h : i < enumOrder.size then
      let (nm, v) := enumOrder[i]
      if emitted.contains nm then
        emitEnumConstsLoop ns forceExpose enumOrder r (i + 1) emitted
      else
        let (tyE, valE) ← shareCmd
          (mkApp (Lean.mkConst ``BitVec) (mkNatLit 32),
            bvNatLit (mkNatLit 32) (BitVec.ofInt 32 v).toNat)
        liftCoreM <| addExposedDecl (ns ++ Name.mkSimple nm) tyE valE forceExpose
        emitEnumConstsLoop ns forceExpose enumOrder r (i + 1) (emitted.insert nm)
    else pure emitted

private def emitMacroConstsLoop (ns : Name) (forceExpose : Bool) (lexOut : LexOutput)
    (layoutEnv : LayoutEnv) (enumConsts : Std.HashMap String Int)
    (tuTypedefs tuStructs tuUnions : Std.HashSet String)
    (lookupConstVar lookupFn : String → Except String C0Type) :
    List String → Std.HashSet String → CommandElabM Unit
  | [], _ => pure ()
  | nm :: rest, emitted => do
    if emitted.contains nm then
      emitMacroConstsLoop ns forceExpose lexOut layoutEnv enumConsts
        tuTypedefs tuStructs tuUnions lookupConstVar lookupFn rest emitted
    else
      let emitted' ← do
        match lexOut.macros.get? nm with
        | none => pure emitted
        | some rawToks =>
          if rawToks.isEmpty then pure emitted
          else match expandToksWithMacros lexOut.macros lexOut.funcMacros rawToks with
            | .error _ => pure emitted
            | .ok expToks =>
              match parseConstExprToks expToks enumConsts
                  tuTypedefs.toList tuStructs.toList tuUnions.toList with
              | .error _ => pure emitted
              | .ok expr =>
                match inferExprType layoutEnv lookupConstVar lookupFn expr with
                | .error _ => pure emitted
                | .ok ty =>
                  match evalConstIntExpr layoutEnv enumConsts expr with
                  | .error _ => pure emitted
                  | .ok val =>
                    match ty with
                    | .int _ w =>
                      let (tyE, valE) ← shareCmd
                        (mkApp (Lean.mkConst ``BitVec) (mkNatLit w),
                          bvNatLit (mkNatLit w) (BitVec.ofInt w val).toNat)
                      liftCoreM <| addExposedDecl (ns ++ Name.mkSimple nm) tyE valE forceExpose
                      pure (emitted.insert nm)
                    | .bool =>
                      let (tyE, valE) ← shareCmd
                        (Lean.mkConst ``Bool,
                          Lean.mkConst (if val != 0 then ``Bool.true else ``Bool.false))
                      liftCoreM <| addExposedDecl (ns ++ Name.mkSimple nm) tyE valE forceExpose
                      pure (emitted.insert nm)
                    | _ => pure emitted
      emitMacroConstsLoop ns forceExpose lexOut layoutEnv enumConsts
        tuTypedefs tuStructs tuUnions lookupConstVar lookupFn rest emitted'

/-- Export Lean `def`s in the current namespace for all `enum` constants and constant-integer
`#define` object macros found in `srcOrHdr` (either a registered header name or C0 source). -/
public def elabC0ExportConsts (srcOrHdr : String) (forceExpose : Bool := false) :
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
    | .error err => failCmd err
  let tu ← match parseC0 src hdrMap with
    | .ok tu => pure tu
    | .error err => failCmd err
  let layoutEnv ← match buildLayoutEnv tu with
    | .ok lenv => pure lenv
    | .error err => failCmd err
  let (enumConsts, enumOrder, tuTypedefs, tuStructs, tuUnions) :=
    collectExportDecls tu.decls {} #[] {} {} {}
  let ns ← getCurrNamespace
  let emitted ← emitEnumConstsLoop ns forceExpose enumOrder enumOrder.size 0 {}
  let lookupConstVar (x : String) : Except String C0Type :=
    if enumConsts.contains x then pure .i32 else throw s!"unknown constant '{x}'"
  let lookupFn (_ : String) : Except String C0Type := throw "calls unsupported in c0_export_consts!"
  emitMacroConstsLoop ns forceExpose lexOut layoutEnv enumConsts
    tuTypedefs tuStructs tuUnions lookupConstVar lookupFn lexOut.macroOrder emitted

public structure C0DeclOptsCfg where
  emitWf : Bool := false
  pruneInline : Bool := false
  flattenElseIf : Bool := false
  balancedSwitch : Bool := true
  cyclic : Bool := false
  rodata : Bool := false
  compile : Bool := true

private def parseBoolOptLoop {α : Type} (items : Array Syntax)
    (onOpt : α → Ident → Bool → CommandElabM α) : Nat → Nat → α → CommandElabM α
  | 0, _, cfg => pure cfg
  | r + 1, i, cfg => do
    if h : i < items.size then
      let item := items[i]
      let k : Ident := ⟨item.getArg 0⟩
      let v : Ident := ⟨item.getArg 2⟩
      let b ← match v.getId with
        | `true => pure true
        | `false => pure false
        | _ => failCmdAt v s!"expected 'true' or 'false', got '{v.getId}'"
      let cfg' ← onOpt cfg k b
      parseBoolOptLoop items onOpt r (i + 1) cfg'
    else pure cfg

/-- Parse boolean `(k := true/false, ...)` declaration option lists
shared by C0 and C++0 commands. -/
public def parseBoolDeclOptSyntax {α : Type} (cmdLabel : String) (opts? : Option Syntax)
    (init : α) (onOpt : α → Ident → Bool → CommandElabM α) : CommandElabM α := do
  let some opts := opts? | return init
  let items := (opts.getArg 1).getSepArgs
  if items.isEmpty then
    failCmdAt opts s!"invalid {cmdLabel} options"
  parseBoolOptLoop items onOpt items.size 0 init

public def parseC0DeclOpts (opts? : Option (TSyntax ``c0DeclOpts)) :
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
    | _ => failCmdAt k s!"unknown c0_decl!/c0_file! option '{k.getId}'"

@[noinline] private def elabC0DeclOrFile (stx : Syntax) (isFile : Bool) : CommandElabM Unit := do
  let optsOpt := stx.getArg 1
  let opts? : Option (TSyntax ``c0DeclOpts) :=
    if optsOpt.getNumArgs == 1 then some ⟨optsOpt.getArg 0⟩ else none
  let pfxOpt := stx.getArg 2
  let pfx? : Option Name := if pfxOpt.getNumArgs == 1 then some (pfxOpt.getArg 0).getId else none
  let strLit : TSyntax `str := ⟨stx.getArg 3⟩
  let cfg ← parseC0DeclOpts opts?
  let src ← if isFile then
      IO.FS.readFile (← resolveRepoFilePath strLit.getString)
    else pure strLit.getString
  elabC0Module pfx? src
    (emitWf := cfg.emitWf) (pruneInline := cfg.pruneInline)
    (flattenElseIf := cfg.flattenElseIf) (balancedSwitch := cfg.balancedSwitch)
    (cyclic := cfg.cyclic) (rodataTables := cfg.rodata) (compile := cfg.compile)

@[noinline] private def logAuditEntry (ent : AuditEntry) : CommandElabM Unit :=
  match ent with
  | .fn rep => logInfoStr rep.format
  | .mod rep => logInfoStr rep.format

@[command_elab c0HeaderIdentCmd] public def elabC0HeaderIdent : CommandElab := fun stx => do
  unless stx.isOfKind ``c0HeaderIdentCmd do throw (.internal unsupportedSyntaxExceptionId)
  let name := (stx.getArg 1).getId.toString
  let src : TSyntax `str := ⟨stx.getArg 2⟩
  modifyEnv fun env => c0HeaderExt.addEntry env (name, src.getString)

@[command_elab c0HeaderStrCmd] public def elabC0HeaderStr : CommandElab := fun stx => do
  unless stx.isOfKind ``c0HeaderStrCmd do throw (.internal unsupportedSyntaxExceptionId)
  let id : TSyntax `str := ⟨stx.getArg 1⟩
  let src : TSyntax `str := ⟨stx.getArg 2⟩
  modifyEnv fun env => c0HeaderExt.addEntry env (id.getString, src.getString)

@[command_elab c0DeclCmd] public def elabC0Decl : CommandElab := fun stx => do
  unless stx.isOfKind ``c0DeclCmd do throw (.internal unsupportedSyntaxExceptionId)
  elabC0DeclOrFile stx false

@[command_elab c0FileCmd] public def elabC0File : CommandElab := fun stx => do
  unless stx.isOfKind ``c0FileCmd do throw (.internal unsupportedSyntaxExceptionId)
  elabC0DeclOrFile stx true

@[command_elab c0ExportConstsCmd] public def elabC0ExportConstsCmd : CommandElab := fun stx => do
  unless stx.isOfKind ``c0ExportConstsCmd do throw (.internal unsupportedSyntaxExceptionId)
  let src : TSyntax `str := ⟨stx.getArg 1⟩
  elabC0ExportConsts src.getString

@[command_elab c0ShapeIdentCmd] public def elabC0ShapeIdent : CommandElab := fun stx => do
  unless stx.isOfKind ``c0ShapeIdentCmd do throw (.internal unsupportedSyntaxExceptionId)
  let id := stx.getArg 1
  let (byLean, byC) := c0ShapeExt.getState (← getEnv)
  let ns ← getCurrNamespace
  let sh? := byLean.find? id.getId <|> byLean.find? (ns ++ id.getId) <|> byC.get? id.getId.toString
  match sh? with
  | some sh => logInfoStr sh.format
  | none => failCmdAt id s!"no C0 shape metadata registered for '{id.getId}'"

@[command_elab c0ShapeStrCmd] public def elabC0ShapeStr : CommandElab := fun stx => do
  unless stx.isOfKind ``c0ShapeStrCmd do throw (.internal unsupportedSyntaxExceptionId)
  let nm : TSyntax `str := ⟨stx.getArg 1⟩
  let (_, byC) := c0ShapeExt.getState (← getEnv)
  match byC.get? nm.getString with
  | some sh => logInfoStr sh.format
  | none => failCmdAt nm s!"no C0 shape metadata registered for \"{nm.getString}\""

@[command_elab c0AuditIdentCmd] public def elabC0AuditIdent : CommandElab := fun stx => do
  unless stx.isOfKind ``c0AuditIdentCmd do throw (.internal unsupportedSyntaxExceptionId)
  let id := stx.getArg 1
  let (byLean, byC) := c0AuditExt.getState (← getEnv)
  let ns ← getCurrNamespace
  let ent? := byLean.find? id.getId <|> byLean.find? (ns ++ id.getId) <|>
    byC.get? id.getId.toString
  match ent? with
  | some ent => logAuditEntry ent
  | none => failCmdAt id s!"no C0 audit metadata registered for '{id.getId}'"

@[command_elab c0AuditStrCmd] public def elabC0AuditStr : CommandElab := fun stx => do
  unless stx.isOfKind ``c0AuditStrCmd do throw (.internal unsupportedSyntaxExceptionId)
  let nm : TSyntax `str := ⟨stx.getArg 1⟩
  let (_, byC) := c0AuditExt.getState (← getEnv)
  match byC.get? nm.getString with
  | some ent => logAuditEntry ent
  | none => failCmdAt nm s!"no C0 audit metadata registered for \"{nm.getString}\""

end

end LeanQbe.T.Frontend.C0
