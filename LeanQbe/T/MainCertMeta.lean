module

public meta import Lean
public meta import LeanQbe.T.Main
public meta import LeanQbe.T.MainCertFlatDecode

/-!
# Sealed Pure-Executable Meta Helpers for Certificate Elaborators (`MainCertMeta`)

Pure runtime/MetaM helpers shared by `MainCertSegElab`, `MainCertSegStaged`, `MainCertScc`,
and `MainCertInlineMeta` with **zero** `MainCertCore`/`MainLink`/`*Lemmas*`
imports so `metaTransTrace` never pulls verification proofs into downstream cert shards.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option genInjectivity false
set_option genSizeOf false
set_option genCtorIdx false

namespace LeanQbe.T

meta section

open Lean Elab Command Meta

/-! ## 1. Shared Compact IR/Expr & List Helpers -/

@[noinline] private partial def foldStrName (base : Name) : List String → Name
  | [] => base
  | s :: ss => foldStrName (Name.str base s) ss

@[noinline] private def tNm (s : String) : Name :=
  foldStrName (`LeanQbe ++ `T) (s.splitOn ".")

@[noinline] private def tc (s : String) : Lean.Expr :=
  Lean.mkConst (tNm s)

@[noinline] private partial def appList (fn : Lean.Expr) : List Lean.Expr → Lean.Expr
  | [] => fn
  | a :: as => appList (mkApp fn a) as

@[noinline] private def tApp (s : String) (args : List Lean.Expr) : Lean.Expr :=
  appList (tc s) args

@[noinline] private partial def mapListGo {α β : Type _} (f : α → β) (rev : List β) :
    List α → List β
  | [] => rev.reverse
  | x :: xs => mapListGo f (f x :: rev) xs

@[noinline] private partial def concatMapRev {α β : Type _} (f : α → List β) (acc : List β) :
    List α → List β
  | [] => acc
  | x :: xs => concatMapRev f (f x ++ acc) xs

@[noinline] private def listTyE (u : Level) (a : Lean.Expr) : Lean.Expr :=
  mkApp (Lean.mkConst ``List [u]) a
@[noinline] private def listNilE (u : Level) (a : Lean.Expr) : Lean.Expr :=
  mkApp (Lean.mkConst ``List.nil [u]) a
@[noinline] private def prodTyE (a b : Lean.Expr) : Lean.Expr :=
  mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) a b
@[noinline] private def prodMkE (a b x y : Lean.Expr) : Lean.Expr :=
  mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) a b x y
@[noinline] private def instE (e : Lean.Expr) : TermElabM Lean.Expr :=
  instantiateMVars e

/-! ## 2. Pure `ToExpr` Instances & Dynamic Hint Lookup -/

public instance : Lean.ToExpr Empty where
  toTypeExpr := Lean.mkConst ``Empty
  toExpr e := e.elim

public instance : Lean.ToExpr Fmt where
  toTypeExpr := mkConst ``LeanQbe.T.Fmt
  toExpr f := Fmt.casesOn f (mkConst ``LeanQbe.T.Fmt.h) (mkConst ``LeanQbe.T.Fmt.s)
    (mkConst ``LeanQbe.T.Fmt.d) (mkConst ``LeanQbe.T.Fmt.q)

@[noinline] private partial def tyToExprCore (t : Ty) : Lean.Expr :=
  Ty.casesOn t (tc "Ty.bool")
    (fun n => mkApp (tc "Ty.bits") (mkNatLit n))
    (fun f => mkApp (tc "Ty.float") (Lean.toExpr f))
    (fun a b => mkApp2 (tc "Ty.pair") (tyToExprCore a) (tyToExprCore b))

public def tyToExpr (t : Ty) : Lean.Expr := tyToExprCore t

public instance : Lean.ToExpr Ty where
  toTypeExpr := mkConst ``LeanQbe.T.Ty
  toExpr := tyToExpr

public instance : Lean.ToExpr CallTable where
  toTypeExpr := mkConst ``LeanQbe.T.CallTable
  toExpr t := mkApp2 (mkConst ``LeanQbe.T.CallTable.mk) (Lean.toExpr t.name) (Lean.toExpr t.targets)

@[noinline] private partial def mkExprListRev (u : Level) (elemTy : Lean.Expr) (acc : Lean.Expr) :
    List Lean.Expr → Lean.Expr
  | [] => acc
  | e :: es => mkExprListRev u elemTy (mkApp3 (Lean.mkConst ``List.cons [u]) elemTy e acc) es

/-- Build a kernel `List` literal expression at universe `u`. -/
public def mkExprList (u : Level) (elemTy : Lean.Expr) (elems : List Lean.Expr) :
    Lean.Expr :=
  mkExprListRev u elemTy (listNilE u elemTy) elems.reverse

@[noinline] private def extToExpr (xs : List (SigEntry × Nat)) : Lean.Expr :=
  let tyE := tc "Ty"; let listTyT := listTyE .zero tyE
  let strTy := Lean.mkConst ``String; let natTy := Lean.mkConst ``Nat
  let pairTyT := prodTyE listTyT listTyT
  let sigTyE := prodTyE strTy pairTyT
  let mkTys (ts : List Ty) := mkExprList .zero tyE (mapListGo tyToExprCore [] ts)
  mkExprList .zero (prodTyE sigTyE natTy) (mapListGo (fun p =>
    let sigE := prodMkE strTy pairTyT (mkStrLit p.1.1)
      (prodMkE listTyT listTyT (mkTys p.1.2.1) (mkTys p.1.2.2))
    prodMkE sigTyE natTy sigE (mkNatLit p.2)) [] xs)

@[noinline] private def boundsToExpr (xs : List (Sym × Nat)) : Lean.Expr :=
  let strTy := Lean.mkConst ``String; let natTy := Lean.mkConst ``Nat
  mkExprList .zero (prodTyE strTy natTy)
    (mapListGo (fun p => prodMkE strTy natTy (mkStrLit p.1) (mkNatLit p.2)) [] xs)

/-- Resolve `LeanQbe.T.spillHintsFn I : Fn → I.Hints` dynamically from the meta environment so
`MainCertMeta` stays `Spill`/`Live`-free for precomputed-oracle cert builds. -/
public def elabSpillHintsFn (isaE : Lean.Expr) : MetaM Lean.Expr := do
  let spillHintsNm := tNm "spillHintsFn"
  unless (← getEnv).contains spillHintsNm do
    throw (Exception.error (← getRef)
      (MessageData.ofFormat "live hints: add meta import LeanQbe.T.MainHints"))
  return mkApp (Lean.mkConst spillHintsNm) isaE

/-! ## 3. Meta-Evaluated Chunk Records & Prepasses -/

/-- Meta-evaluated literal expressions for a single compiled chunk. -/
public structure EvalChunkData where
  startIdx : Nat
  fnCount : Nat
  isLast : Bool
  extLit : Lean.Expr
  hintsLit : Lean.Expr
  codeLit : Lean.Expr
  boundsLit : Lean.Expr

public instance : Inhabited EvalChunkData :=
  ⟨⟨0, 0, false, default, default, default, default⟩⟩

/-- Output of `evalLinkedChunks`: per-chunk literal data plus the final accumulated `exportedExt`
literal (`sigBounds` of all chunks prepended onto `ext0`) for downstream `LinkedCert.append`. -/
public structure EvalModuleData where
  chunks : List EvalChunkData
  finalExtLit : Lean.Expr
  tables : List CallTable := []

public instance : Inhabited EvalModuleData := ⟨⟨[], default, []⟩⟩

/-- Independent per-function meta prepass (`earlyOpt → supportsSource → legal → lateOpt →
`hintsOf` → `mf.ext`), safe to evaluate across worker tasks before sequential linking. -/
public def evalOneFnStage1 (I : Isa) (lt : LegalTarget) (hintsOf : Fn → I.Hints)
    (f : Fn) : Except String (Sym × I.Hints × Fn × Rega.Ext) :=
  let ef := Fn.renorm f.earlyOpt
  if !ef.body.supportsSource lt then .error s!"{f.name}: unsupported source op for target"
  else let mf := Fn.midFromEarly lt ef; .ok (f.name, hintsOf mf, mf, mf.ext)

/-- Sequential callee stack-bound check over pre-evaluated hints, `Rega.Ext`, and `fnTables`. -/
public def evalOneFnBoundCheckTables (I : Isa) (raBytes : Nat) (exits : List Sym)
    (nX maxBound : Nat) (acc : List (SigEntry × Nat)) (name : Sym) (h : I.Hints) (ext : Rega.Ext)
    (fnTables : List CallTable) : Except String Nat :=
  Option.casesOn (checkAndBoundExtTables I raBytes exits nX acc h ext fnTables)
    (.error s!"{name}: unknown callee, undeclared exit, or stack overflow")
    fun b =>
      if !Nat.ble b maxBound then .error s!"{name}: stack bound {b} exceeds maxBound={maxBound}"
      else .ok b

/-- Sequential callee stack-bound check over pre-evaluated hints and `Rega.Ext` (`tables := []`). -/
public def evalOneFnBoundCheck (I : Isa) (raBytes : Nat) (exits : List Sym) (nX maxBound : Nat)
    (acc : List (SigEntry × Nat)) (name : Sym) (h : I.Hints) (ext : Rega.Ext) :
    Except String Nat :=
  evalOneFnBoundCheckTables I raBytes exits nX maxBound acc name h ext []

/-- Single-function fused meta pass matching `compileModule` without repeating `earlyOpt`/`mid`. -/
public def evalOneFn (I : Isa) (lt : LegalTarget) (hintsOf : Fn → I.Hints)
    (raBytes : Nat) (exits : List Sym) (nX maxBound : Nat) (acc : List (SigEntry × Nat)) (f : Fn) :
    Except String (I.Hints × List I.Directive × Nat × SigEntry) :=
  match evalOneFnStage1 I lt hintsOf f with
  | .error e => .error e
  | .ok (nm, h, mf, ext) =>
    match Rega.lowerFn I h ext mf with
    | .error e => .error s!"{nm}: {e}"
    | .ok c =>
      match evalOneFnBoundCheckTables I raBytes exits nX maxBound acc nm h ext [] with
      | .error e => .error e
      | .ok b => .ok (h, I.postPair c, b, mf.sig)

@[noinline] private partial def hasSig (g : SigEntry) : List SigEntry → Bool
  | [] => false
  | x :: xs => if SigEntry.beq x g then true else hasSig g xs

@[noinline] private partial def pruneExtGo (acc : List (SigEntry × Nat))
    (seen : List SigEntry) : List SigEntry → List (SigEntry × Nat) → List (SigEntry × Nat)
  | [], out => out.reverse
  | g :: gs, out =>
    if hasSig g seen then pruneExtGo acc seen gs out
    else
      let out' := Option.casesOn (lookupBound acc g) out fun b => (g, b) :: out
      pruneExtGo acc (g :: seen) gs out'

/-- Deduplicate `callees` (by `SigEntry.beq`) and retain only their entries from `acc`,
yielding a minimal literal `extCallees` table for pruned-`ext` chunk compilation (`N4`). -/
public def pruneExtCallees (callees : List SigEntry)
    (acc : List (SigEntry × Nat)) : List (SigEntry × Nat) :=
  pruneExtGo acc [] callees []

@[noinline] private partial def collectTasks {β : Type _} (rev : List β) :
    List (Task (Except String β)) → Except String (List β)
  | [] => .ok rev.reverse
  | t :: ts =>
    match t.get with
    | .error e => .error e
    | .ok v => collectTasks (v :: rev) ts

@[noinline] private def spawnTasks {α β : Type _} (xs : List α) (work : α → Except String β) :
    Except String (List β) :=
  collectTasks [] (mapListGo (fun x => Task.spawn fun () => work x) [] xs)

/-- Spawn stage-1 + `Rega.lowerFn` across worker threads and collect outputs in source order. -/
@[nospecialize] public def spawnLowerItems {α β : Type _} (I : Isa) (lt : LegalTarget)
    (hintsOf : Fn → I.Hints) (xs : List α) (getFn : α → Fn)
    (mkOut : Sym → I.Hints → List I.Directive → Fn → Rega.Ext → α → β) :
    Except String (List β) :=
  spawnTasks xs fun x =>
    match evalOneFnStage1 I lt hintsOf (getFn x) with
    | .error e => .error e
    | .ok (nm, h, mf, ext) =>
      match Rega.lowerFn I h ext mf with
      | .ok c => .ok (mkOut nm h (I.postPair c) mf ext x) | .error e => .error s!"{nm}: {e}"

@[noinline] private partial def takeDirGo {α : Type _} (k maxDirs : Nat) (getDirs : α → Nat)
    (cnt dirSum : Nat) (rev : List α) : List α → List α × List α
  | [] => (rev.reverse, [])
  | x :: xs =>
    let nextDirs := dirSum + getDirs x
    if cnt < k && (maxDirs == 0 || nextDirs <= maxDirs) then
      takeDirGo k maxDirs getDirs (cnt + 1) nextDirs (x :: rev) xs
    else (rev.reverse, x :: xs)

/-- Greedily take a chunk prefix bounded by item count `k` and optional directive cap `maxDirs`. -/
@[nospecialize] public def takeDirBounded {α : Type _} (k maxDirs : Nat) (getDirs : α → Nat)
    (first : α) (rest : List α) : List α × List α :=
  takeDirGo k maxDirs getDirs 1 (getDirs first) [first] rest

@[noinline] private partial def addCallTables (acc : List CallTable) :
    List CallTable → List CallTable
  | [] => acc
  | t :: ts => addCallTables (addCallTable t acc) ts

@[noinline] private partial def mergeFnTables (acc : List CallTable) :
    List (Sym × List CallTable) → List CallTable
  | [] => acc
  | (_, ts) :: rest => mergeFnTables (addCallTables acc ts) rest

@[noinline] private partial def checkAllFnTables (tables : List CallTable) :
    List (Sym × List CallTable) → Option Sym
  | [] => none
  | (nm, ts) :: rest => if !checkTablesIn ts tables then some nm else checkAllFnTables tables rest

public def resolveModuleTables (tablesOpt : Option (List CallTable))
    (perFnTables : List (Sym × List CallTable)) : Except String (List CallTable) :=
  let tables := Option.casesOn tablesOpt (mergeFnTables [] perFnTables) id
  Option.casesOn (checkAllFnTables tables perFnTables) (.ok tables) fun nm =>
    .error s!"{nm}: undeclared or mismatched call table"

@[noinline] private partial def bindLoweredAll (I : Isa) (raBytes : Nat) (exits : List Sym)
    (nX maxBound : Nat) (acc : List (SigEntry × Nat))
    (rev : List (Nat × (Sym × I.Hints × List I.Directive × Rega.Ext × List CallTable × SigEntry))) :
    List (Sym × I.Hints × List I.Directive × Rega.Ext × List CallTable × SigEntry) →
    Except String
      (List (Nat × (Sym × I.Hints × List I.Directive × Rega.Ext × List CallTable × SigEntry)))
  | [] => .ok rev.reverse
  | item :: rest =>
    match evalOneFnBoundCheckTables I raBytes exits nX maxBound acc
        item.1 item.2.1 item.2.2.2.1 item.2.2.2.2.1 with
    | .error e => .error e
    | .ok b =>
      bindLoweredAll I raBytes exits nX maxBound
        ((item.2.2.2.2.2, b) :: acc) ((b, item) :: rev) rest

@[noinline] private partial def groupChunksLoop {I : Isa} (k maxDirs : Nat) (pruneExt : Bool)
    (tables : List CallTable) (toExprHints : List I.Hints → Lean.Expr)
    (toExprDir : List I.Directive → Lean.Expr) (idx : Nat) (acc : List (SigEntry × Nat))
    (out : List EvalChunkData) :
    List (Nat × (Sym × I.Hints × List I.Directive × Rega.Ext × List CallTable × SigEntry)) →
    EvalModuleData
  | [] => { chunks := out.reverse, finalExtLit := extToExpr acc, tables := tables }
  | first :: rest =>
    let (grp, rest') := takeDirBounded k maxDirs (·.2.2.2.1.length) first rest
    let chunkExt :=
      if pruneExt then pruneExtCallees (concatMapRev (·.2.2.2.2.1.callees) [] grp.reverse) acc
      else acc
    let entry : EvalChunkData := {
      startIdx := idx, fnCount := grp.length, isLast := rest'.isEmpty
      extLit := extToExpr chunkExt
      hintsLit := toExprHints (mapListGo (·.2.2.1) [] grp)
      codeLit := toExprDir (concatMapRev (·.2.2.2.1) [] grp.reverse)
      boundsLit := boundsToExpr (mapListGo (fun x => (x.2.1, x.1)) [] grp)
    }
    let sigs := mapListGo (fun x => (x.2.2.2.2.2.2, x.1)) [] grp
    groupChunksLoop k maxDirs pruneExt tables toExprHints toExprDir
      (idx + grp.length) (sigs.reverse ++ acc) (entry :: out) rest'

@[noinline] private def evalLinkedChunksImpl (I : Isa) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (chunkSize maxBound maxDirs : Nat) (pruneExt : Bool)
    (tablesOpt : Option (List CallTable))
    (lowered : List (Sym × I.Hints × List I.Directive × Rega.Ext × List CallTable × SigEntry))
    (toExprHints : List I.Hints → Lean.Expr) (toExprDir : List I.Directive → Lean.Expr) :
    Except String EvalModuleData := do
  let tables ← resolveModuleTables tablesOpt (mapListGo (fun x => (x.1, x.2.2.2.2.1)) [] lowered)
  let k := Nat.max chunkSize 1
  if lowered.isEmpty then
    pure {
      chunks := [{
        startIdx := 0, fnCount := 0, isLast := true
        extLit := extToExpr (if pruneExt then [] else ext0)
        hintsLit := toExprHints [], codeLit := toExprDir []
        boundsLit := boundsToExpr []
      }]
      finalExtLit := extToExpr ext0
      tables := tables
    }
  else
    let compiled ← bindLoweredAll I raBytes exits nX maxBound ext0 [] lowered
    pure (groupChunksLoop k maxDirs pruneExt tables toExprHints toExprDir 0 ext0 [] compiled)

/-- Table-aware chunk binder/grouper over pre-lowered `(name, hints, code, ext, ftbls, sig)`
records; 0-table `evalLinkedChunksCore` is the `tablesOpt := some []` specialization. -/
@[nospecialize] public def evalLinkedChunksTablesCore (I : Isa) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (chunkSize maxBound maxDirs : Nat) (pruneExt : Bool := false)
    (tablesOpt : Option (List CallTable) := none)
    (lowered : List (Sym × I.Hints × List I.Directive × Rega.Ext × List CallTable × SigEntry))
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    Except String EvalModuleData :=
  evalLinkedChunksImpl I raBytes ext0 exits nX chunkSize maxBound maxDirs pruneExt tablesOpt lowered
    (Lean.toExpr (α := List I.Hints)) (Lean.toExpr (α := List I.Directive))

/-- Shared 0-table chunk binder/grouper over pre-lowered `(name, hints, code, ext, sig)` records,
used by `MainCertSegElab` and `MainCertSegStaged`. -/
@[nospecialize] public def evalLinkedChunksCore (I : Isa) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (chunkSize maxBound maxDirs : Nat) (pruneExt : Bool := false)
    (lowered : List (Sym × I.Hints × List I.Directive × Rega.Ext × SigEntry))
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    Except String EvalModuleData :=
  evalLinkedChunksImpl I raBytes ext0 exits nX chunkSize maxBound maxDirs pruneExt (some [])
    (mapListGo (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.1, [], p.2.2.2.2)) [] lowered)
    (Lean.toExpr (α := List I.Hints)) (Lean.toExpr (α := List I.Directive))

/-! ## 4. Kernel Declaration & Term Emission Helpers -/

@[noinline] private def addDeclWithHB (decl : Declaration) (expose : Bool) : CoreM Unit :=
  withCurrHeartbeats do
    if expose then addDecl decl (forceExpose := true) else addDecl decl

@[noinline] private def addCertDefCore (declNm : Name) (ty val : Lean.Expr)
    (expose compile : Bool) : CoreM Unit := do
  let decl := Declaration.defnDecl {
    name := declNm, levelParams := [], type := ty, value := val,
    hints := .abbrev, safety := .safe }
  addDeclWithHB decl expose
  if compile then compileDecl decl else modifyEnv (Lean.addNoncomputable · declNm)

public def addCertDef (declNm : Name) (ty val : Lean.Expr) (compile : Bool := true) : CoreM Unit :=
  addCertDefCore declNm ty val true compile

/-- Add a private noncomputable (`compile := false`, `forceExpose := false`) certificate helper
definition, keeping its value in `.olean.private` with zero public interface bloat. -/
public def addPrivCertDef (declNm : Name) (ty val : Lean.Expr) : CoreM Unit :=
  addCertDefCore declNm ty val false false

public def addCertThm (declNm : Name) (ty val : Lean.Expr) : CoreM Unit :=
  addDeclWithHB (Declaration.thmDecl {
    name := declNm, levelParams := [], type := ty, value := val }) false

public def addKernelEqThm (declNm : Name) (eqTy lhs rhs : Lean.Expr) (u : Level) :
    CoreM Unit :=
  addCertThm declNm (mkApp3 (Lean.mkConst ``Eq [u.succ]) eqTy lhs rhs)
    (mkApp2 (Lean.mkConst ``Eq.refl [u.succ]) eqTy lhs)

/-- Build a `List.drop`/`List.take` slice expression over `baseListE` at universe `u`. -/
public def mkSliceExpr (elemTy baseListE : Lean.Expr) (startIdx fnCount : Nat)
    (isLast : Bool) (u : Level := 1) : Lean.Expr :=
  let dropE := mkApp3 (Lean.mkConst ``List.drop [u]) elemTy (mkNatLit startIdx) baseListE
  if isLast then dropE else mkApp3 (Lean.mkConst ``List.take [u]) elemTy (mkNatLit fnCount) dropE

/-- Common type constants reused across certificate elaborators. -/
public structure CertTypes where
  fnTy : Lean.Expr
  listFnTy : Lean.Expr
  symTy : Lean.Expr
  sigTy : Lean.Expr
  listSigTy : Lean.Expr
  natTy : Lean.Expr
  sigEntryNatTy : Lean.Expr
  listExtTy : Lean.Expr
  symNatTy : Lean.Expr
  listBoundsTy : Lean.Expr
  pairNatTy : Lean.Expr

public def mkCertTypes : CertTypes :=
  let fnTy := tc "Fn"
  let symTy := tc "Sym"
  let sigTy := tc "SigEntry"
  let natTy := Lean.mkConst ``Nat
  let sigEntryNatTy := prodTyE sigTy natTy
  let symNatTy := prodTyE symTy natTy
  { fnTy, listFnTy := listTyE 1 fnTy, symTy, sigTy,
    listSigTy := listTyE .zero sigTy, natTy, sigEntryNatTy,
    listExtTy := listTyE .zero sigEntryNatTy, symNatTy,
    listBoundsTy := listTyE .zero symNatTy,
    pairNatTy := prodTyE natTy natTy }

public def elabOptTerm (opt? : Option Term) (ty defaultE : Lean.Expr) :
    TermElabM Lean.Expr :=
  Option.casesOn opt? (pure defaultE) fun t => Term.elabTerm t (some ty)

/-- Elaborate `(ext0, exits, nX, maxBound)` terms shared by all cert commands. -/
public def elabCommonBoundArgs (extT? exitsT? nXT? maxBT? : Option Term) :
    TermElabM (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) := do
  let tys := mkCertTypes
  let ext0E ← elabOptTerm extT? tys.listExtTy (listNilE .zero tys.sigEntryNatTy)
  let exitsE ← elabOptTerm exitsT? (listTyE .zero tys.symTy) (listNilE .zero tys.symTy)
  let nXE ← elabOptTerm nXT? tys.natTy (mkNatLit 0)
  let maxBE ← elabOptTerm maxBT? tys.natTy (mkNatLit 2048)
  return (ext0E, exitsE, nXE, maxBE)

public structure CertOptions where
  maxBT? : Option Term := none
  extT? : Option Term := none
  exitsT? : Option Term := none
  nXT? : Option Term := none
  maxDirsT? : Option Term := none
  compileT? : Option Term := none
  compileExtT? : Option Term := none
  pruneExtT? : Option Term := none

public instance : Inhabited CertOptions := ⟨{}⟩

/-- Shared base target/layout/option fields elaborated for both acyclic and SCC certs. -/
public structure CertBaseEnv where
  targE : Lean.Expr
  layoutE : Lean.Expr
  ltE : Lean.Expr
  clE : Lean.Expr
  isaE : Lean.Expr
  raE : Lean.Expr
  labelE : Lean.Expr
  progSmallE : Lean.Expr
  dirTy : Lean.Expr
  listDirTy : Lean.Expr
  listHintsTy : Lean.Expr
  toExprHintsInst : Lean.Expr
  toExprDirInst : Lean.Expr
  ext0E : Lean.Expr
  exitsE : Lean.Expr
  nXE : Lean.Expr
  maxBE : Lean.Expr
  maxDirsE : Lean.Expr
  compileCert : Bool
  compileExt : Bool

@[noinline] private partial def parseKvLoop {α : Type} (cmd expected : String)
    (step : α → Name → Term → CommandElabM (Option α))
    (optKeys : TSyntaxArray `ident) (optVals : TSyntaxArray `term)
    (i : Nat) (st : α) : CommandElabM α := do
  if i >= optKeys.size then return st
  let keyStx := optKeys[i]!
  let k := keyStx.getId.eraseMacroScopes
  match ← step st k optVals[i]! with
  | some st' => parseKvLoop cmd expected step optKeys optVals (i + 1) st'
  | none =>
    throw (Exception.error keyStx
      (MessageData.ofFormat s!"{cmd}: unknown option '{k}'; expected {expected}"))

/-- Shared key-value option parser used across certificate commands. -/
@[nospecialize] public def parseKvOptions {α : Type} (cmd expected : String) (init : α)
    (step : α → Name → Term → CommandElabM (Option α))
    (optKeys : TSyntaxArray `ident) (optVals : TSyntaxArray `term) : CommandElabM α :=
  parseKvLoop cmd expected step optKeys optVals 0 init

public def evalBoolOpt (opt? : Option Term) (defaultVal : Bool) : TermElabM Bool := do
  match opt? with
  | none => pure defaultVal
  | some t =>
    let e ← Term.elabTerm t (some (Lean.mkConst ``Bool))
    Term.synthesizeSyntheticMVarsNoPostponing
    unsafe evalExpr Bool (Lean.mkConst ``Bool) (← instantiateMVars e)

/-- Synthesize `Lean.ToExpr` instances for `List I.Hints` and `List I.Directive`. -/
public def synthIsaToExpr (isaE : Lean.Expr) : TermElabM (Lean.Expr × Lean.Expr) := do
  let regTy ← whnf (mkApp (tc "Isa.Reg") isaE)
  let vregTy ← whnf (mkApp (tc "Isa.VReg") isaE)
  let condTy ← whnf (mkApp (tc "Isa.Cond") isaE)
  let hintTy := mkApp3 (tc "Hints") regTy vregTy condTy
  let dirTy ← whnf (mkApp (tc "Isa.Directive") isaE)
  let toExprC := Lean.mkConst ``Lean.ToExpr [.zero]
  let hInst ← synthInstance (mkApp toExprC (listTyE .zero hintTy))
  let dInst ← synthInstance (mkApp toExprC (listTyE .zero dirTy))
  return (hInst, dInst)

/-- Reduce `e` via `@[reducible]` definitions and structure projections on reducible constructors
so `evalExpr` only needs `meta import *.Isa`, never `*.Targ` or `*.BenchAbi`. -/
@[noinline] private partial def whnfReducibleProj (e : Lean.Expr) : MetaM Lean.Expr := do
  let e' ← withReducible (whnf e)
  let env ← getEnv
  match e' with
  | .proj typeName idx structE =>
    let major ← whnfReducibleProj structE
    if let some (.inductInfo iv) := env.find? typeName then
      if let [ctorNm] := iv.ctors then
        let mArgs := major.getAppArgs
        if major.isAppOf ctorNm && iv.numParams + idx < mArgs.size then
          return ← whnfReducibleProj mArgs[iv.numParams + idx]!
    return e'
  | _ =>
    if let .const declNm _ := e'.getAppFn then
      if let some pinfo := env.getProjectionFnInfo? declNm then
        let args := e'.getAppArgs
        if pinfo.numParams < args.size then
          let major ← whnfReducibleProj args[pinfo.numParams]!
          let mArgs := major.getAppArgs
          if major.isAppOf pinfo.ctorName && pinfo.numParams + pinfo.i < mArgs.size then
            let field := mArgs[pinfo.numParams + pinfo.i]!
            let rem := args.extract (pinfo.numParams + 1) args.size
            return ← whnfReducibleProj (mkAppN field rem)
    return e'

/-- Reduce `Target.toIsa targE` one step to its pure `Isa` expression (`x64Isa` / `armIsa` for
`@[reducible]` targets) so `evalExpr` only needs `meta import *.Isa`, never `*.Targ`. -/
@[noinline] private def resolveTargetIsa (targE : Lean.Expr) : TermElabM Lean.Expr := do
  let targW ← whnfReducibleProj targE
  if targW.isAppOf (tNm "Target.mk") && targW.getAppNumArgs > 0 then
    return targW.getArg! 0
  return mkApp (tc "Target.toIsa") targE

/-- Elaborate common target, layout, labelClean, option terms, and ISA meta instances. -/
public def elabCertBase (targT layoutT ltT clT : Term) (opts : CertOptions) :
    TermElabM CertBaseEnv := do
  let targE ← instE (← Term.elabTerm targT (some (tc "Target")))
  let layoutE ← Term.elabTerm layoutT (some (mkApp (tc "TargetLayout") targE))
  let ltE ← Term.elabTerm ltT (some (tc "LegalTarget"))
  let isaE ← instE (← resolveTargetIsa targE)
  let clE ← Term.elabTerm clT (some (mkApp (tc "Rega.LabelClean") isaE))
  let (ext0E, exitsE, nXE, maxBE) ←
    elabCommonBoundArgs opts.extT? opts.exitsT? opts.nXT? opts.maxBT?
  let maxDirsE ← elabOptTerm opts.maxDirsT? (Lean.mkConst ``Nat) (mkNatLit 0)
  let compileCert ← evalBoolOpt opts.compileT? false
  let compileExt ← evalBoolOpt opts.compileExtT? false
  Term.synthesizeSyntheticMVarsNoPostponing
  let targE ← instE targE; let layoutE ← instE layoutE
  let ltE ← instE (← whnfReducibleProj (← instE ltE))
  let clE ← instE clE
  let isaE ← instE (← resolveTargetIsa targE)
  let ext0E ← instE ext0E
  let exitsE ← instE exitsE; let nXE ← instE nXE
  let maxBE ← instE maxBE; let maxDirsE ← instE maxDirsE
  let (toExprHintsInst, toExprDirInst) ← synthIsaToExpr isaE
  let regTyE := mkApp (tc "Isa.Reg") isaE
  let dirTy := mkApp (tc "Isa.Directive") isaE
  let frameE := mkApp (tc "Isa.frame") isaE
  return {
    targE, layoutE, ltE, clE, isaE,
    raE := mkApp3 (tc "FrameIsa.raBytes") regTyE dirTy frameE,
    labelE := mkApp3 (tc "FrameIsa.label") regTyE dirTy frameE,
    progSmallE := mkApp2 (tc "TargetLayout.progSmall") targE layoutE,
    dirTy, listDirTy := listTyE .zero dirTy,
    listHintsTy := listTyE .zero (mkApp (tc "Isa.Hints") isaE),
    toExprHintsInst, toExprDirInst, ext0E, exitsE, nXE, maxBE, maxDirsE, compileCert, compileExt
  }

/-! ## 5. `.acyc` Chunk Def / Theorem / Assembly Emitters -/

/-- Emitted declaration names for one `.acyc` chunk (shared by
`MainCertSegElab` and `MainCertScc`). -/
public structure AcycChunkNames where
  startIdx : Nat
  fnCount : Nat
  isLast : Bool := false
  fnsNm : Name
  hintsNm : Name
  extNm : Name
  codeNm : Name
  boundsNm : Name
  cmNm : Name
  metaNm : Name
  compNm : Name
  flatNm? : Option Name := none
  cmFlatNm? : Option Name := none

public instance : Inhabited AcycChunkNames :=
  ⟨⟨0, 0, false, default, default, default, default, default, default, default, default,
    none, none⟩⟩

@[noinline] private def mkPfxNm (auxNs : Name) (pfx s : String) : Name :=
  auxNs ++ Name.mkSimple (pfx ++ "_" ++ s)

/-- Pass-1 emission of literal definitions for one `.acyc` chunk. -/
public def emitAcycChunkDefs (auxNs : Name) (pfx : String) (compileCert : Bool)
    (fnsBaseE listHintsTy listDirTy : Lean.Expr) (ch : EvalChunkData)
    (flatBaseE? : Option Lean.Expr := none) (privFlat : Bool := false) :
    CommandElabM AcycChunkNames := do
  let tys := mkCertTypes
  let nm (s : String) := mkPfxNm auxNs pfx s
  let fnsNm := nm "fns"; let hintsNm := nm "hints"; let extNm := nm "ext"
  let codeNm := nm "code"; let boundsNm := nm "bounds"
  let sliceE := mkSliceExpr tys.fnTy fnsBaseE ch.startIdx ch.fnCount ch.isLast
  let env ← getEnv
  let mkFlatNm (s : String) := if privFlat then Lean.mkPrivateName env (nm s) else nm s
  let flatNm? := flatBaseE?.map fun _ => mkFlatNm "flat"
  let cmFlatNm? := flatBaseE?.map fun _ => mkFlatNm "cm_flat"
  liftCoreM do
    addCertDefCore fnsNm tys.listFnTy sliceE true compileCert
    addCertDefCore hintsNm listHintsTy ch.hintsLit true compileCert
    addCertDefCore extNm tys.listExtTy ch.extLit true compileCert
    addCertDefCore codeNm listDirTy ch.codeLit true compileCert
    addCertDefCore boundsNm tys.listBoundsTy ch.boundsLit true compileCert
    if let (some flatBaseE, some flatNm) := (flatBaseE?, flatNm?) then
      let flatTy := tc "TFlatFn"
      let flatSliceE := mkSliceExpr flatTy flatBaseE ch.startIdx ch.fnCount ch.isLast .zero
      addCertDefCore flatNm (listTyE .zero flatTy) flatSliceE (!privFlat) false
  return {
    startIdx := ch.startIdx, fnCount := ch.fnCount, isLast := ch.isLast,
    fnsNm, hintsNm, extNm, codeNm, boundsNm,
    cmNm := nm "cm", metaNm := nm "meta", compNm := nm "compiled",
    flatNm?, cmFlatNm?
  }

@[noinline] private def emitAcycChunkThmsAux (b : CertBaseEnv) (ac : AcycChunkNames)
    (flatCtx? : Option (Lean.Expr × Lean.Expr × Name)) (tablesE? : Option Lean.Expr) :
    CoreM Unit := do
  let tys := mkCertTypes
  let okPairTy := prodTyE b.listDirTy tys.listBoundsTy
  let strTy := Lean.mkConst ``String
  let excTy := mkApp2 (Lean.mkConst ``Except [.zero, .zero]) strTy okPairTy
  let extC := Lean.mkConst ac.extNm; let fnsC := Lean.mkConst ac.fnsNm
  let hintsC := Lean.mkConst ac.hintsNm; let codeC := Lean.mkConst ac.codeNm
  let boundsC := Lean.mkConst ac.boundsNm
  let hasTbl := tablesE?.isSome
  let baseArgs : List Lean.Expr :=
    [b.isaE, b.ltE, b.raE, extC, b.exitsE, b.nXE] ++ Option.casesOn tablesE? [] fun te => [te]
  let cmLhs := tApp (if hasTbl then "compileModuleTablesAux" else "compileModule")
    (baseArgs ++ [fnsC, hintsC])
  let cmRhs := mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) strTy okPairTy
    (prodMkE b.listDirTy tys.listBoundsTy codeC boundsC)
  match flatCtx?, ac.flatNm?, ac.cmFlatNm? with
  | some (fnsBaseE, flatFnsConstE, fnsFlatEqNm), some flatNm, some cmFlatNm =>
    let flatTy := tc "TFlatFn"; let flatC := Lean.mkConst flatNm
    let cmFlatLhs := tApp (if hasTbl then "compileModuleFlatTablesAux" else "compileModuleFlat")
      (baseArgs ++ [flatC, hintsC])
    addKernelEqThm cmFlatNm excTy cmFlatLhs cmRhs .zero
    let sliceArgs : List Lean.Expr :=
      [flatTy, tys.fnTy, tc "TFlatFn.toFn", fnsBaseE, flatFnsConstE, Lean.mkConst fnsFlatEqNm,
        mkNatLit ac.startIdx] ++ if ac.isLast then [] else [mkNatLit ac.fnCount]
    let sliceEqPf := appList
      (Lean.mkConst (tNm (if ac.isLast then "map_drop_eq" else "map_slice_eq")) [.zero, .one])
      sliceArgs
    let cmTy := mkApp3 (Lean.mkConst ``Eq [.succ .zero]) excTy cmLhs cmRhs
    let ofFlatStr :=
      if hasTbl then "compileModuleTablesAux_of_flat_eq" else "compileModule_of_flat_eq"
    let cmVal := tApp ofFlatStr
      (baseArgs ++ [fnsC, flatC, hintsC, codeC, boundsC, sliceEqPf, Lean.mkConst cmFlatNm])
    addCertThm ac.cmNm cmTy cmVal
  | _, _, _ =>
    addKernelEqThm ac.cmNm excTy cmLhs cmRhs .zero
  let fnNamesE := mkApp4 (Lean.mkConst ``List.map [1, .zero]) tys.fnTy tys.symTy (tc "Fn.name") fnsC
  let metaLhs := Option.casesOn tablesE?
    (tApp "checkCompileLit"
      [b.dirTy, b.labelE, b.progSmallE, codeC, boundsC, fnNamesE, b.exitsE, b.maxBE])
    (fun _ => mkApp3 (tc "checkChunkTablesBounds") boundsC fnNamesE b.maxBE)
  addKernelEqThm ac.metaNm (Lean.mkConst ``Bool) metaLhs (Lean.mkConst ``Bool.true) .zero

/-- Pass-2 kernel equality theorems (`compileModule` & `checkCompileLit`) for `.acyc`. -/
public def emitAcycChunkThms (b : CertBaseEnv) (ac : AcycChunkNames)
    (flatCtx? : Option (Lean.Expr × Lean.Expr × Name) := none) : CoreM Unit :=
  emitAcycChunkThmsAux b ac flatCtx? none

@[noinline] private def emitCompiledCore (b : CertBaseEnv) (ac : AcycChunkNames)
    (tyNm valNm : String) (tyArgs valHead : List Lean.Expr) : CoreM Unit := do
  let tail : List Lean.Expr := [
    Lean.mkConst ac.extNm, b.exitsE, b.nXE, Lean.mkConst ac.fnsNm, Lean.mkConst ac.hintsNm,
    b.maxBE, Lean.mkConst ac.codeNm, Lean.mkConst ac.boundsNm, Lean.mkConst ac.cmNm,
    Lean.mkConst ac.metaNm]
  addCertDefCore ac.compNm (tApp tyNm tyArgs) (tApp valNm (valHead ++ tail)) true b.compileCert

/-- Pass-3 assembly of `Compiled` and `CompiledChunk.mk` for one `.acyc` chunk. -/
public def emitAcycCompiledChunk (b : CertBaseEnv) (ac : AcycChunkNames) :
    CoreM Lean.Expr := do
  let extC := Lean.mkConst ac.extNm; let fnsC := Lean.mkConst ac.fnsNm
  let hintsC := Lean.mkConst ac.hintsNm
  emitCompiledCore b ac "Compiled" "compileCheckedLit"
    [b.targE, b.ltE, extC, b.exitsE, b.nXE, fnsC, hintsC, b.maxBE]
    [b.targE, b.layoutE, b.ltE, b.clE]
  return tApp "CompiledChunk.mk"
    [b.targE, b.ltE, b.exitsE, b.nXE, extC, fnsC, hintsC, b.maxBE, Lean.mkConst ac.compNm]

/-! ## 6. Table-Aware (`*Tables`) Meta & Emission Helpers (`IC-4a`) -/

public def evalOneFnStage1Tables (I : Isa) (lt : LegalTarget) (hintsOf : Fn → I.Hints)
    (f : Fn) : Except String (Sym × I.Hints × Fn × Rega.Ext × List CallTable) :=
  let ef := Fn.renorm f.earlyOpt
  if !ef.body.supportsSourceTables lt then .error s!"{f.name}: unsupported source op for target"
  else let mf := Fn.midFromEarlyTables lt ef; .ok (f.name, hintsOf mf, mf, mf.ext, mf.tables)

@[nospecialize] public def spawnLowerItemsTables {α β : Type _} (I : Isa) (lt : LegalTarget)
    (hintsOf : Fn → I.Hints) (xs : List α) (getFn : α → Fn)
    (mkOut : Sym → I.Hints → List I.Directive → Fn → Rega.Ext → List CallTable → α → β) :
    Except String (List β) :=
  spawnTasks xs fun x =>
    match evalOneFnStage1Tables I lt hintsOf (getFn x) with
    | .error e => .error e
    | .ok (nm, h, mf, ext, ftbls) =>
      match Rega.lowerFn I h ext mf ftbls with
      | .ok c => .ok (mkOut nm h (I.postPair c) mf ext ftbls x) | .error e => .error s!"{nm}: {e}"

public def emitAcycChunkTablesThms (b : CertBaseEnv) (tablesE : Lean.Expr) (ac : AcycChunkNames)
    (flatCtx? : Option (Lean.Expr × Lean.Expr × Name) := none) : CoreM Unit :=
  emitAcycChunkThmsAux b ac flatCtx? (some tablesE)

public def emitAcycCompiledChunkTables (b : CertBaseEnv) (tablesE : Lean.Expr)
    (ac : AcycChunkNames) : CoreM Lean.Expr := do
  emitCompiledCore b ac "CompiledChunkTables" "compileChunkTablesLit"
    [b.targE, b.ltE, tablesE, b.exitsE, b.nXE]
    [b.targE, b.ltE, tablesE]
  return Lean.mkConst ac.compNm

end

end LeanQbe.T
