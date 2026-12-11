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

public section

namespace LeanQbe.T

meta section

open Lean Elab Command Meta

instance : Lean.ToExpr Empty where
  toTypeExpr := Lean.mkConst ``Empty
  toExpr e := e.elim

instance : Lean.ToExpr Fmt where
  toTypeExpr := mkConst ``LeanQbe.T.Fmt
  toExpr
    | .h => mkConst ``LeanQbe.T.Fmt.h
    | .s => mkConst ``LeanQbe.T.Fmt.s
    | .d => mkConst ``LeanQbe.T.Fmt.d
    | .q => mkConst ``LeanQbe.T.Fmt.q

partial def tyToExpr : Ty → Lean.Expr
  | .bool => mkConst ``LeanQbe.T.Ty.bool
  | .bits n => mkApp (mkConst ``LeanQbe.T.Ty.bits) (mkNatLit n)
  | .float f => mkApp (mkConst ``LeanQbe.T.Ty.float) (Lean.toExpr f)
  | .pair a b => mkApp2 (mkConst ``LeanQbe.T.Ty.pair) (tyToExpr a) (tyToExpr b)

instance : Lean.ToExpr Ty where
  toTypeExpr := mkConst ``LeanQbe.T.Ty
  toExpr := tyToExpr

instance : Lean.ToExpr CallTable where
  toTypeExpr := mkConst ``LeanQbe.T.CallTable
  toExpr t := mkApp2 (mkConst ``LeanQbe.T.CallTable.mk) (Lean.toExpr t.name) (Lean.toExpr t.targets)

/-- Resolve `LeanQbe.T.spillHintsFn I : Fn → I.Hints` dynamically from the meta environment so
`MainCertMeta` stays `Spill`/`Live`-free for precomputed-oracle cert builds. -/
def elabSpillHintsFn (isaE : Lean.Expr) : MetaM Lean.Expr := do
  let spillHintsNm := `LeanQbe.T.spillHintsFn
  unless (← getEnv).contains spillHintsNm do
    throwError "live hints: add meta import LeanQbe.T.MainHints"
  return mkApp (Lean.mkConst spillHintsNm) isaE

/-- Meta-evaluated literal expressions for a single compiled chunk. -/
structure EvalChunkData where
  startIdx : Nat
  fnCount : Nat
  isLast : Bool
  extLit : Lean.Expr
  hintsLit : Lean.Expr
  codeLit : Lean.Expr
  boundsLit : Lean.Expr
  deriving Inhabited

/-- Output of `evalLinkedChunks`: per-chunk literal data plus the final accumulated `exportedExt`
literal (`sigBounds` of all chunks prepended onto `ext0`) for downstream `LinkedCert.append`. -/
structure EvalModuleData where
  chunks : List EvalChunkData
  finalExtLit : Lean.Expr
  tables : List CallTable := []
  deriving Inhabited

/-- Independent per-function meta prepass (`earlyOpt → supportsSource → legal → lateOpt →
`hintsOf` → `mf.ext`), safe to evaluate across worker tasks before sequential linking. -/
def evalOneFnStage1 (I : Isa) (lt : LegalTarget) (hintsOf : Fn → I.Hints) (f : Fn) :
    Except String (Sym × I.Hints × Fn × Rega.Ext) :=
  let ef := Fn.renorm f.earlyOpt
  if !ef.body.supportsSource lt then .error s!"{f.name}: unsupported source op for target"
  else let mf := Fn.midFromEarly lt ef; .ok (f.name, hintsOf mf, mf, mf.ext)

/-- Sequential callee stack-bound check over pre-evaluated hints and `Rega.Ext`. -/
def evalOneFnBoundCheck (I : Isa) (raBytes : Nat) (exits : List Sym) (nX maxBound : Nat)
    (acc : List (SigEntry × Nat)) (name : Sym) (h : I.Hints) (ext : Rega.Ext) :
    Except String Nat :=
  match checkAndBoundExt I raBytes exits nX acc h ext with
  | some b =>
    if !Nat.ble b maxBound then .error s!"{name}: stack bound {b} exceeds maxBound={maxBound}"
    else .ok b
  | none => .error s!"{name}: unknown callee, undeclared exit, or stack overflow"

/-- Single-function fused meta pass matching `compileModule` without repeating `earlyOpt`/`mid`. -/
def evalOneFn (I : Isa) (lt : LegalTarget) (hintsOf : Fn → I.Hints) (raBytes : Nat)
    (exits : List Sym) (nX maxBound : Nat) (acc : List (SigEntry × Nat)) (f : Fn) :
    Except String (I.Hints × List I.Directive × Nat × SigEntry) :=
  match evalOneFnStage1 I lt hintsOf f with
  | .error e => .error e
  | .ok (nm, h, mf, ext) =>
    match Rega.lowerFn I h ext mf, evalOneFnBoundCheck I raBytes exits nX maxBound acc nm h ext with
    | .ok c, .ok b => .ok (h, I.postPair c, b, mf.sig)
    | .error e, _ => .error s!"{nm}: {e}"
    | _, .error e => .error e

/-- Deduplicate `callees` (by `SigEntry.beq`) and retain only their entries from `acc`,
yielding a minimal literal `extCallees` table for pruned-`ext` chunk compilation (`N4`). -/
def pruneExtCallees (callees : List SigEntry)
    (acc : List (SigEntry × Nat)) : List (SigEntry × Nat) :=
  let uniq := callees.foldl (fun seen g =>
    if seen.any (SigEntry.beq · g) then seen else seen ++ [g]) []
  uniq.filterMap fun g => (lookupBound acc g).map fun b => (g, b)

/-- Spawn stage-1 + `Rega.lowerFn` across worker threads and collect outputs in source order. -/
def spawnLowerItems {α β : Type _} (I : Isa) (lt : LegalTarget) (hintsOf : Fn → I.Hints)
    (xs : List α) (getFn : α → Fn)
    (mkOut : Sym → I.Hints → List I.Directive → Fn → Rega.Ext → α → β) :
    Except String (List β) :=
  let tasks := xs.map fun x => Task.spawn fun () =>
    match evalOneFnStage1 I lt hintsOf (getFn x) with
    | .error e => .error e
    | .ok (nm, h, mf, ext) =>
      match Rega.lowerFn I h ext mf with
      | .ok c => .ok (mkOut nm h (I.postPair c) mf ext x) | .error e => .error s!"{nm}: {e}"
  let rec collect : List (Task (Except String β)) → Except String (List β)
    | [] => .ok [] | t :: ts => do let v ← t.get; .ok (v :: (← collect ts))
  collect tasks

/-- Greedily take a chunk prefix bounded by item count `k` and optional directive cap `maxDirs`. -/
def takeDirBounded {α : Type _} (k maxDirs : Nat) (getDirs : α → Nat) (first : α)
    (rest : List α) : List α × List α :=
  let rec go (cnt dirSum : Nat) (rev : List α) : List α → List α × List α
    | [] => (rev.reverse, [])
    | x :: xs =>
      let nextDirs := dirSum + getDirs x
      if cnt < k && (maxDirs == 0 || nextDirs <= maxDirs) then
        go (cnt + 1) nextDirs (x :: rev) xs
      else (rev.reverse, x :: xs)
  go 1 (getDirs first) [first] rest

/-- Shared chunk binder/grouper over pre-lowered `(name, hints, code, ext, sig)` records, used
by `MainCertSegElab` and `MainCertSegStaged`. -/
def evalLinkedChunksCore (I : Isa) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (chunkSize maxBound maxDirs : Nat) (pruneExt : Bool := false)
    (lowered : List (Sym × I.Hints × List I.Directive × Rega.Ext × SigEntry))
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    Except String EvalModuleData := do
  let k := Nat.max chunkSize 1
  if lowered.isEmpty then
    let extLit := Lean.toExpr (if pruneExt then ([] : List (SigEntry × Nat)) else ext0)
    pure {
      chunks := [{
        startIdx := 0, fnCount := 0, isLast := true, extLit := extLit
        hintsLit := Lean.toExpr ([] : List I.Hints)
        codeLit := Lean.toExpr ([] : List I.Directive)
        boundsLit := Lean.toExpr ([] : List (Sym × Nat))
      }]
      finalExtLit := Lean.toExpr ext0
    }
  else
    let rec bindAll (acc : List (SigEntry × Nat)) :
        List (Sym × I.Hints × List I.Directive × Rega.Ext × SigEntry) →
        Except String (List (Sym × I.Hints × List I.Directive × Nat × SigEntry × Rega.Ext))
      | [] => .ok []
      | (nm, h, c, ext, sig) :: rest => do
        let b ← evalOneFnBoundCheck I raBytes exits nX maxBound acc nm h ext
        .ok ((nm, h, c, b, sig, ext) :: (← bindAll ((sig, b) :: acc) rest))
    let compiled ← bindAll ext0 lowered
    let rec groupChunks : Nat → Nat → List (SigEntry × Nat) →
        List (Sym × I.Hints × List I.Directive × Nat × SigEntry × Rega.Ext) →
        List EvalChunkData → EvalModuleData
      | 0, _, acc, _, out | _, _, acc, [], out =>
        { chunks := out.reverse, finalExtLit := Lean.toExpr acc }
      | fuel + 1, idx, acc, first :: rest, out =>
        let (grp, rest') := takeDirBounded k maxDirs (·.2.2.1.length) first rest
        let chunkExt :=
          if pruneExt then
            pruneExtCallees (grp.foldr (fun x cs => x.2.2.2.2.2.callees ++ cs) []) acc
          else acc
        let entry : EvalChunkData := {
          startIdx := idx, fnCount := grp.length, isLast := rest'.isEmpty
          extLit := Lean.toExpr chunkExt, hintsLit := Lean.toExpr (grp.map (·.2.1))
          codeLit := Lean.toExpr (grp.foldr (fun x cs => x.2.2.1 ++ cs) [])
          boundsLit := Lean.toExpr (grp.map fun x => (x.1, x.2.2.2.1))
        }
        let sigs := grp.map fun x => (x.2.2.2.2.1, x.2.2.2.1)
        groupChunks fuel (idx + grp.length) (sigs.reverse ++ acc) rest' (entry :: out)
    pure (groupChunks (compiled.length + 1) 0 ext0 compiled [])

def addCertDef (declNm : Name) (ty val : Lean.Expr) (compile : Bool := true) : CoreM Unit :=
  withCurrHeartbeats do
    let decl := Declaration.defnDecl {
      name := declNm, levelParams := [], type := ty, value := val,
      hints := .abbrev, safety := .safe }
    addDecl decl (forceExpose := true)
    if compile then compileDecl decl else modifyEnv (Lean.addNoncomputable · declNm)

/-- Add a private noncomputable (`compile := false`, `forceExpose := false`) certificate helper
definition, keeping its value in `.olean.private` with zero public interface bloat. -/
def addPrivCertDef (declNm : Name) (ty val : Lean.Expr) : CoreM Unit :=
  withCurrHeartbeats do
    let decl := Declaration.defnDecl {
      name := declNm, levelParams := [], type := ty, value := val,
      hints := .abbrev, safety := .safe }
    addDecl decl
    modifyEnv (Lean.addNoncomputable · declNm)

def addCertThm (declNm : Name) (ty val : Lean.Expr) : CoreM Unit :=
  withCurrHeartbeats do
    addDecl (Declaration.thmDecl { name := declNm, levelParams := [], type := ty, value := val })

def addKernelEqThm (declNm : Name) (eqTy lhs rhs : Lean.Expr) (u : Level) : CoreM Unit :=
  addCertThm declNm (mkApp3 (Lean.mkConst ``Eq [u.succ]) eqTy lhs rhs)
    (mkApp2 (Lean.mkConst ``Eq.refl [u.succ]) eqTy lhs)

/-- Build a kernel `List` literal expression at universe `u`. -/
def mkExprList (u : Level) (elemTy : Lean.Expr) (elems : List Lean.Expr) : Lean.Expr :=
  elems.foldr (fun e acc => mkApp3 (Lean.mkConst ``List.cons [u]) elemTy e acc)
    (mkApp (Lean.mkConst ``List.nil [u]) elemTy)

/-- Build a `List.drop`/`List.take` slice expression over `baseListE` at universe `u`. -/
def mkSliceExpr (elemTy baseListE : Lean.Expr) (startIdx fnCount : Nat)
    (isLast : Bool) (u : Level := 1) : Lean.Expr :=
  let dropE := mkApp3 (Lean.mkConst ``List.drop [u]) elemTy (mkNatLit startIdx) baseListE
  if isLast then dropE else mkApp3 (Lean.mkConst ``List.take [u]) elemTy (mkNatLit fnCount) dropE

/-- Common type constants reused across certificate elaborators. -/
structure CertTypes where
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

def mkCertTypes : CertTypes :=
  let fnTy := Lean.mkConst ``LeanQbe.T.Fn
  let symTy := Lean.mkConst ``LeanQbe.T.Sym
  let sigTy := Lean.mkConst ``LeanQbe.T.SigEntry
  let natTy := Lean.mkConst ``Nat
  let sigEntryNatTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) sigTy natTy
  let symNatTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) symTy natTy
  { fnTy, listFnTy := mkApp (Lean.mkConst ``List [1]) fnTy, symTy, sigTy,
    listSigTy := mkApp (Lean.mkConst ``List [.zero]) sigTy, natTy, sigEntryNatTy,
    listExtTy := mkApp (Lean.mkConst ``List [.zero]) sigEntryNatTy, symNatTy,
    listBoundsTy := mkApp (Lean.mkConst ``List [.zero]) symNatTy,
    pairNatTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) natTy natTy }

def elabOptTerm (opt? : Option Term) (ty defaultE : Lean.Expr) : TermElabM Lean.Expr :=
  match opt? with | some t => Term.elabTerm t (some ty) | none => pure defaultE

/-- Elaborate `(ext0, exits, nX, maxBound)` terms shared by all cert commands. -/
def elabCommonBoundArgs (extT? exitsT? nXT? maxBT? : Option Term) :
    TermElabM (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) := do
  let tys := mkCertTypes
  let ext0E ← elabOptTerm extT? tys.listExtTy
    (mkApp (Lean.mkConst ``List.nil [.zero]) tys.sigEntryNatTy)
  let exitsE ← elabOptTerm exitsT? (mkApp (Lean.mkConst ``List [.zero]) tys.symTy)
    (mkApp (Lean.mkConst ``List.nil [.zero]) tys.symTy)
  let nXE ← elabOptTerm nXT? tys.natTy (mkNatLit 0)
  let maxBE ← elabOptTerm maxBT? tys.natTy (mkNatLit 2048)
  return (ext0E, exitsE, nXE, maxBE)

structure CertOptions where
  maxBT? : Option Term := none
  extT? : Option Term := none
  exitsT? : Option Term := none
  nXT? : Option Term := none
  maxDirsT? : Option Term := none
  compileT? : Option Term := none
  compileExtT? : Option Term := none
  pruneExtT? : Option Term := none
  deriving Inhabited

/-- Shared base target/layout/option fields elaborated for both acyclic and SCC certs. -/
structure CertBaseEnv where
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

/-- Shared key-value option parser used across certificate commands. -/
def parseKvOptions {α : Type} (cmd expected : String) (init : α)
    (step : α → Name → Term → CommandElabM (Option α))
    (optKeys : TSyntaxArray `ident) (optVals : TSyntaxArray `term) : CommandElabM α := do
  let mut st := init
  for i in [:optKeys.size] do
    let k := optKeys[i]!.getId.eraseMacroScopes; let v := optVals[i]!
    match ← step st k v with
    | some st' => st := st'
    | none => throwErrorAt optKeys[i]! "{cmd}: unknown option '{k}'; expected {expected}"
  return st

def evalBoolOpt (opt? : Option Term) (defaultVal : Bool) : TermElabM Bool := do
  match opt? with
  | none => pure defaultVal
  | some t =>
    let e ← Term.elabTerm t (some (Lean.mkConst ``Bool))
    Term.synthesizeSyntheticMVarsNoPostponing
    unsafe evalExpr Bool (Lean.mkConst ``Bool) (← instantiateMVars e)

/-- Synthesize `Lean.ToExpr` instances for `List I.Hints` and `List I.Directive`. -/
def synthIsaToExpr (isaE : Lean.Expr) : TermElabM (Lean.Expr × Lean.Expr) := do
  let regTy ← whnf (mkApp (Lean.mkConst ``LeanQbe.T.Isa.Reg) isaE)
  let vregTy ← whnf (mkApp (Lean.mkConst ``LeanQbe.T.Isa.VReg) isaE)
  let condTy ← whnf (mkApp (Lean.mkConst ``LeanQbe.T.Isa.Cond) isaE)
  let hintTy := mkApp3 (Lean.mkConst ``LeanQbe.T.Hints) regTy vregTy condTy
  let dirTy ← whnf (mkApp (Lean.mkConst ``LeanQbe.T.Isa.Directive) isaE)
  let hInst ← synthInstance
    (mkApp (Lean.mkConst ``Lean.ToExpr [.zero]) (mkApp (Lean.mkConst ``List [.zero]) hintTy))
  let dInst ← synthInstance
    (mkApp (Lean.mkConst ``Lean.ToExpr [.zero]) (mkApp (Lean.mkConst ``List [.zero]) dirTy))
  return (hInst, dInst)

/-- Reduce `Target.toIsa targE` one step to its pure `Isa` expression (`x64Isa` / `armIsa` for
`@[reducible]` targets) so `evalExpr` only needs `meta import *.Isa`, never `*.Targ`. -/
private def resolveTargetIsa (targE : Lean.Expr) : TermElabM Lean.Expr := do
  let targW ← withReducible (whnf targE)
  if targW.isAppOf ``LeanQbe.T.Target.mk && targW.getAppNumArgs > 0 then
    return targW.getArg! 0
  return mkApp (Lean.mkConst ``LeanQbe.T.Target.toIsa) targE

/-- Elaborate common target, layout, labelClean, option terms, and ISA meta instances. -/
def elabCertBase (targT layoutT ltT clT : Term) (opts : CertOptions) : TermElabM CertBaseEnv := do
  let tys := mkCertTypes
  let targE ← Term.elabTerm targT (some (Lean.mkConst ``LeanQbe.T.Target))
  let layoutE ← Term.elabTerm layoutT (some (mkApp (Lean.mkConst `LeanQbe.T.TargetLayout) targE))
  let ltE ← Term.elabTerm ltT (some (Lean.mkConst ``LeanQbe.T.LegalTarget))
  let targE ← instantiateMVars targE
  let isaE ← instantiateMVars (← resolveTargetIsa targE)
  let clE ← Term.elabTerm clT (some (mkApp (Lean.mkConst ``LeanQbe.T.Rega.LabelClean) isaE))
  let (ext0E, exitsE, nXE, maxBE) ←
    elabCommonBoundArgs opts.extT? opts.exitsT? opts.nXT? opts.maxBT?
  let maxDirsE ← elabOptTerm opts.maxDirsT? tys.natTy (mkNatLit 0)
  let compileCert ← evalBoolOpt opts.compileT? false
  let compileExt ← evalBoolOpt opts.compileExtT? false
  Term.synthesizeSyntheticMVarsNoPostponing
  let targE ← instantiateMVars targE; let layoutE ← instantiateMVars layoutE
  let ltE ← instantiateMVars ltE; let clE ← instantiateMVars clE
  let isaE ← instantiateMVars (← resolveTargetIsa targE)
  let ext0E ← instantiateMVars ext0E
  let exitsE ← instantiateMVars exitsE; let nXE ← instantiateMVars nXE
  let maxBE ← instantiateMVars maxBE; let maxDirsE ← instantiateMVars maxDirsE
  let (toExprHintsInst, toExprDirInst) ← synthIsaToExpr isaE
  let frameE ← mkAppM ``LeanQbe.T.Isa.frame #[isaE]
  let raE ← mkAppM ``LeanQbe.T.FrameIsa.raBytes #[frameE]
  let labelE ← mkAppM ``LeanQbe.T.FrameIsa.label #[frameE]
  let progSmallE ← mkAppM `LeanQbe.T.TargetLayout.progSmall #[layoutE]
  let dirTy := mkApp (Lean.mkConst ``LeanQbe.T.Isa.Directive) isaE
  let listDirTy := mkApp (Lean.mkConst ``List [.zero]) dirTy
  let listHintsTy := mkApp (Lean.mkConst ``List [.zero])
    (mkApp (Lean.mkConst ``LeanQbe.T.Isa.Hints) isaE)
  return {
    targE, layoutE, ltE, clE, isaE, raE, labelE, progSmallE, dirTy, listDirTy, listHintsTy,
    toExprHintsInst, toExprDirInst, ext0E, exitsE, nXE, maxBE, maxDirsE, compileCert, compileExt
  }

/-- Emitted declaration names for one `.acyc` chunk (shared by
`MainCertSegElab` and `MainCertScc`). -/
structure AcycChunkNames where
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
  deriving Inhabited

/-- Pass-1 emission of literal definitions for one `.acyc` chunk. -/
def emitAcycChunkDefs (auxNs : Name) (pfx : String) (compileCert : Bool)
    (fnsBaseE listHintsTy listDirTy : Lean.Expr) (ch : EvalChunkData)
    (flatBaseE? : Option Lean.Expr := none) (privFlat : Bool := false) :
    CommandElabM AcycChunkNames := do
  let tys := mkCertTypes
  let nm := fun s => auxNs ++ Name.mkSimple s!"{pfx}_{s}"
  let fnsNm := nm "fns"; let hintsNm := nm "hints"; let extNm := nm "ext"
  let codeNm := nm "code"; let boundsNm := nm "bounds"
  let sliceE := mkSliceExpr tys.fnTy fnsBaseE ch.startIdx ch.fnCount ch.isLast
  let env ← getEnv
  let flatNm? := flatBaseE?.map fun _ =>
    if privFlat then Lean.mkPrivateName env (nm "flat") else nm "flat"
  let cmFlatNm? := flatBaseE?.map fun _ =>
    if privFlat then Lean.mkPrivateName env (nm "cm_flat") else nm "cm_flat"
  liftCoreM do
    addCertDef fnsNm tys.listFnTy sliceE compileCert
    addCertDef hintsNm listHintsTy ch.hintsLit compileCert
    addCertDef extNm tys.listExtTy ch.extLit compileCert
    addCertDef codeNm listDirTy ch.codeLit compileCert
    addCertDef boundsNm tys.listBoundsTy ch.boundsLit compileCert
    if let (some flatBaseE, some flatNm) := (flatBaseE?, flatNm?) then
      let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
      let listFlatTy := mkApp (Lean.mkConst ``List [.zero]) flatTy
      let flatSliceE := mkSliceExpr flatTy flatBaseE ch.startIdx ch.fnCount ch.isLast .zero
      if privFlat then
        addPrivCertDef flatNm listFlatTy flatSliceE
      else
        addCertDef flatNm listFlatTy flatSliceE false
  return {
    startIdx := ch.startIdx, fnCount := ch.fnCount, isLast := ch.isLast,
    fnsNm, hintsNm, extNm, codeNm, boundsNm,
    cmNm := nm "cm", metaNm := nm "meta", compNm := nm "compiled",
    flatNm?, cmFlatNm?
  }

/-- Pass-2 kernel equality theorems (`compileModule` & `checkCompileLit`) for `.acyc`.
When `flatCtx?` and `ac.flatNm?`/`ac.cmFlatNm?` are present, reduces `compileModuleFlat` in the
kernel and derives `ac.cmNm` in O(1) via `compileModule_of_flat_eq`. -/
def emitAcycChunkThms (b : CertBaseEnv) (ac : AcycChunkNames)
    (flatCtx? : Option (Lean.Expr × Lean.Expr × Name) := none) : CoreM Unit := do
  let tys := mkCertTypes
  let okPairTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) b.listDirTy tys.listBoundsTy
  let excTy := mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String) okPairTy
  let cmLhs := mkAppN (Lean.mkConst ``LeanQbe.T.compileModule)
    #[b.isaE, b.ltE, b.raE, Lean.mkConst ac.extNm, b.exitsE, b.nXE,
      Lean.mkConst ac.fnsNm, Lean.mkConst ac.hintsNm]
  let cmRhs := mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String) okPairTy
    (mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) b.listDirTy tys.listBoundsTy
      (Lean.mkConst ac.codeNm) (Lean.mkConst ac.boundsNm))
  match flatCtx?, ac.flatNm?, ac.cmFlatNm? with
  | some (fnsBaseE, flatFnsConstE, fnsFlatEqNm), some flatNm, some cmFlatNm =>
    let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
    let cmFlatLhs := mkAppN (Lean.mkConst `LeanQbe.T.compileModuleFlat)
      #[b.isaE, b.ltE, b.raE, Lean.mkConst ac.extNm, b.exitsE, b.nXE,
        Lean.mkConst flatNm, Lean.mkConst ac.hintsNm]
    addKernelEqThm cmFlatNm excTy cmFlatLhs cmRhs .zero
    let sliceEqPf := if ac.isLast then
      mkAppN (Lean.mkConst `LeanQbe.T.map_drop_eq [.zero, .one])
        #[flatTy, tys.fnTy, Lean.mkConst ``LeanQbe.T.TFlatFn.toFn, fnsBaseE, flatFnsConstE,
          Lean.mkConst fnsFlatEqNm, mkNatLit ac.startIdx]
    else
      mkAppN (Lean.mkConst `LeanQbe.T.map_slice_eq [.zero, .one])
        #[flatTy, tys.fnTy, Lean.mkConst ``LeanQbe.T.TFlatFn.toFn, fnsBaseE, flatFnsConstE,
          Lean.mkConst fnsFlatEqNm, mkNatLit ac.startIdx, mkNatLit ac.fnCount]
    let cmTy := mkApp3 (Lean.mkConst ``Eq [.succ .zero]) excTy cmLhs cmRhs
    let cmVal := mkAppN (Lean.mkConst `LeanQbe.T.compileModule_of_flat_eq)
      #[b.isaE, b.ltE, b.raE, Lean.mkConst ac.extNm, b.exitsE, b.nXE,
        Lean.mkConst ac.fnsNm, Lean.mkConst flatNm, Lean.mkConst ac.hintsNm,
        Lean.mkConst ac.codeNm, Lean.mkConst ac.boundsNm, sliceEqPf, Lean.mkConst cmFlatNm]
    addCertThm ac.cmNm cmTy cmVal
  | _, _, _ =>
    addKernelEqThm ac.cmNm excTy cmLhs cmRhs .zero
  let fnNamesE := mkApp4 (Lean.mkConst ``List.map [1, .zero])
    tys.fnTy tys.symTy (Lean.mkConst ``LeanQbe.T.Fn.name) (Lean.mkConst ac.fnsNm)
  let metaLhs := mkAppN (Lean.mkConst `LeanQbe.T.checkCompileLit)
    #[b.dirTy, b.labelE, b.progSmallE, Lean.mkConst ac.codeNm, Lean.mkConst ac.boundsNm,
      fnNamesE, b.exitsE, b.maxBE]
  addKernelEqThm ac.metaNm (Lean.mkConst ``Bool) metaLhs (Lean.mkConst ``Bool.true) .zero

/-- Pass-3 assembly of `Compiled` and `CompiledChunk.mk` for one `.acyc` chunk. -/
def emitAcycCompiledChunk (b : CertBaseEnv) (ac : AcycChunkNames) : CoreM Lean.Expr := do
  let compTy := mkAppN (Lean.mkConst `LeanQbe.T.Compiled)
    #[b.targE, b.ltE, Lean.mkConst ac.extNm, b.exitsE, b.nXE,
      Lean.mkConst ac.fnsNm, Lean.mkConst ac.hintsNm, b.maxBE]
  let compVal := mkAppN (Lean.mkConst `LeanQbe.T.compileCheckedLit)
    #[b.targE, b.layoutE, b.ltE, b.clE, Lean.mkConst ac.extNm, b.exitsE, b.nXE,
      Lean.mkConst ac.fnsNm, Lean.mkConst ac.hintsNm, b.maxBE, Lean.mkConst ac.codeNm,
      Lean.mkConst ac.boundsNm, Lean.mkConst ac.cmNm, Lean.mkConst ac.metaNm]
  addCertDef ac.compNm compTy compVal b.compileCert
  return mkAppN (Lean.mkConst `LeanQbe.T.CompiledChunk.mk)
    #[b.targE, b.ltE, b.exitsE, b.nXE, Lean.mkConst ac.extNm, Lean.mkConst ac.fnsNm,
      Lean.mkConst ac.hintsNm, b.maxBE, Lean.mkConst ac.compNm]

/-! ## Table-Aware (`*Tables`) Meta & Emission Helpers (`IC-4a`) -/

def evalOneFnStage1Tables (I : Isa) (lt : LegalTarget) (hintsOf : Fn → I.Hints) (f : Fn) :
    Except String (Sym × I.Hints × Fn × Rega.Ext × List CallTable) :=
  let ef := Fn.renorm f.earlyOpt
  if !ef.body.supportsSourceTables lt then .error s!"{f.name}: unsupported source op for target"
  else let mf := Fn.midFromEarlyTables lt ef; .ok (f.name, hintsOf mf, mf, mf.ext, mf.tables)

def evalOneFnBoundCheckTables (I : Isa) (raBytes : Nat) (exits : List Sym) (nX maxBound : Nat)
    (acc : List (SigEntry × Nat)) (name : Sym) (h : I.Hints) (ext : Rega.Ext)
    (fnTables : List CallTable) : Except String Nat :=
  match checkAndBoundExtTables I raBytes exits nX acc h ext fnTables with
  | some b =>
    if !Nat.ble b maxBound then .error s!"{name}: stack bound {b} exceeds maxBound={maxBound}"
    else .ok b
  | none => .error s!"{name}: unknown callee, undeclared exit, or stack overflow"

def spawnLowerItemsTables {α β : Type _} (I : Isa) (lt : LegalTarget) (hintsOf : Fn → I.Hints)
    (xs : List α) (getFn : α → Fn)
    (mkOut : Sym → I.Hints → List I.Directive → Fn → Rega.Ext → List CallTable → α → β) :
    Except String (List β) :=
  let tasks := xs.map fun x => Task.spawn fun () =>
    match evalOneFnStage1Tables I lt hintsOf (getFn x) with
    | .error e => .error e
    | .ok (nm, h, mf, ext, ftbls) =>
      match Rega.lowerFn I h ext mf ftbls with
      | .ok c => .ok (mkOut nm h (I.postPair c) mf ext ftbls x)
      | .error e => .error s!"{nm}: {e}"
  let rec collect : List (Task (Except String β)) → Except String (List β)
    | [] => .ok [] | t :: ts => do let v ← t.get; .ok (v :: (← collect ts))
  collect tasks

def resolveModuleTables (tablesOpt : Option (List CallTable))
    (perFnTables : List (Sym × List CallTable)) : Except String (List CallTable) := do
  let tables := match tablesOpt with
    | some ts => ts
    | none => perFnTables.foldl (fun acc (_, ts) => ts.foldl (fun a t => addCallTable t a) acc) []
  if let some (nm, _) := perFnTables.find? (fun (_, ts) => !checkTablesIn ts tables) then
    throw s!"{nm}: undeclared or mismatched call table"
  return tables

def evalLinkedChunksTablesCore (I : Isa) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (chunkSize maxBound maxDirs : Nat) (pruneExt : Bool := false)
    (tablesOpt : Option (List CallTable) := none)
    (lowered : List (Sym × I.Hints × List I.Directive × Rega.Ext × List CallTable × SigEntry))
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    Except String EvalModuleData := do
  let tables ← resolveModuleTables tablesOpt (lowered.map fun x => (x.1, x.2.2.2.2.1))
  let k := Nat.max chunkSize 1
  if lowered.isEmpty then
    let extLit := Lean.toExpr (if pruneExt then ([] : List (SigEntry × Nat)) else ext0)
    pure {
      chunks := [{
        startIdx := 0, fnCount := 0, isLast := true, extLit := extLit
        hintsLit := Lean.toExpr ([] : List I.Hints)
        codeLit := Lean.toExpr ([] : List I.Directive)
        boundsLit := Lean.toExpr ([] : List (Sym × Nat))
      }]
      finalExtLit := Lean.toExpr ext0
      tables := tables
    }
  else
    let rec bindAll (acc : List (SigEntry × Nat)) :
        List (Sym × I.Hints × List I.Directive × Rega.Ext × List CallTable × SigEntry) →
        Except String (List (Sym × I.Hints × List I.Directive × Nat × SigEntry × Rega.Ext))
      | [] => .ok []
      | (nm, h, c, ext, ftbls, sig) :: rest => do
        let b ← evalOneFnBoundCheckTables I raBytes exits nX maxBound acc nm h ext ftbls
        .ok ((nm, h, c, b, sig, ext) :: (← bindAll ((sig, b) :: acc) rest))
    let compiled ← bindAll ext0 lowered
    let rec groupChunks : Nat → Nat → List (SigEntry × Nat) →
        List (Sym × I.Hints × List I.Directive × Nat × SigEntry × Rega.Ext) →
        List EvalChunkData → EvalModuleData
      | 0, _, acc, _, out | _, _, acc, [], out =>
        { chunks := out.reverse, finalExtLit := Lean.toExpr acc, tables := tables }
      | fuel + 1, idx, acc, first :: rest, out =>
        let (grp, rest') := takeDirBounded k maxDirs (·.2.2.1.length) first rest
        let chunkExt :=
          if pruneExt then
            pruneExtCallees (grp.foldr (fun x cs => x.2.2.2.2.2.callees ++ cs) []) acc
          else acc
        let entry : EvalChunkData := {
          startIdx := idx, fnCount := grp.length, isLast := rest'.isEmpty
          extLit := Lean.toExpr chunkExt, hintsLit := Lean.toExpr (grp.map (·.2.1))
          codeLit := Lean.toExpr (grp.foldr (fun x cs => x.2.2.1 ++ cs) [])
          boundsLit := Lean.toExpr (grp.map fun x => (x.1, x.2.2.2.1))
        }
        let sigs := grp.map fun x => (x.2.2.2.2.1, x.2.2.2.1)
        groupChunks fuel (idx + grp.length) (sigs.reverse ++ acc) rest' (entry :: out)
    pure (groupChunks (compiled.length + 1) 0 ext0 compiled [])

def emitAcycChunkTablesThms (b : CertBaseEnv) (tablesE : Lean.Expr) (ac : AcycChunkNames)
    (flatCtx? : Option (Lean.Expr × Lean.Expr × Name) := none) : CoreM Unit := do
  let tys := mkCertTypes
  let okPairTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) b.listDirTy tys.listBoundsTy
  let excTy := mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String) okPairTy
  let cmLhs := mkAppN (Lean.mkConst ``LeanQbe.T.compileModuleTablesAux)
    #[b.isaE, b.ltE, b.raE, Lean.mkConst ac.extNm, b.exitsE, b.nXE, tablesE,
      Lean.mkConst ac.fnsNm, Lean.mkConst ac.hintsNm]
  let cmRhs := mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String) okPairTy
    (mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) b.listDirTy tys.listBoundsTy
      (Lean.mkConst ac.codeNm) (Lean.mkConst ac.boundsNm))
  match flatCtx?, ac.flatNm?, ac.cmFlatNm? with
  | some (fnsBaseE, flatFnsConstE, fnsFlatEqNm), some flatNm, some cmFlatNm =>
    let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
    let cmFlatLhs := mkAppN (Lean.mkConst `LeanQbe.T.compileModuleFlatTablesAux)
      #[b.isaE, b.ltE, b.raE, Lean.mkConst ac.extNm, b.exitsE, b.nXE, tablesE,
        Lean.mkConst flatNm, Lean.mkConst ac.hintsNm]
    addKernelEqThm cmFlatNm excTy cmFlatLhs cmRhs .zero
    let sliceEqPf := if ac.isLast then
      mkAppN (Lean.mkConst `LeanQbe.T.map_drop_eq [.zero, .one])
        #[flatTy, tys.fnTy, Lean.mkConst ``LeanQbe.T.TFlatFn.toFn, fnsBaseE, flatFnsConstE,
          Lean.mkConst fnsFlatEqNm, mkNatLit ac.startIdx]
    else
      mkAppN (Lean.mkConst `LeanQbe.T.map_slice_eq [.zero, .one])
        #[flatTy, tys.fnTy, Lean.mkConst ``LeanQbe.T.TFlatFn.toFn, fnsBaseE, flatFnsConstE,
          Lean.mkConst fnsFlatEqNm, mkNatLit ac.startIdx, mkNatLit ac.fnCount]
    let cmTy := mkApp3 (Lean.mkConst ``Eq [.succ .zero]) excTy cmLhs cmRhs
    let cmVal := mkAppN (Lean.mkConst `LeanQbe.T.compileModuleTablesAux_of_flat_eq)
      #[b.isaE, b.ltE, b.raE, Lean.mkConst ac.extNm, b.exitsE, b.nXE, tablesE,
        Lean.mkConst ac.fnsNm, Lean.mkConst flatNm, Lean.mkConst ac.hintsNm,
        Lean.mkConst ac.codeNm, Lean.mkConst ac.boundsNm, sliceEqPf, Lean.mkConst cmFlatNm]
    addCertThm ac.cmNm cmTy cmVal
  | _, _, _ =>
    addKernelEqThm ac.cmNm excTy cmLhs cmRhs .zero
  let fnNamesE := mkApp4 (Lean.mkConst ``List.map [1, .zero])
    tys.fnTy tys.symTy (Lean.mkConst ``LeanQbe.T.Fn.name) (Lean.mkConst ac.fnsNm)
  let metaLhs := mkApp3 (Lean.mkConst `LeanQbe.T.checkChunkTablesBounds)
    (Lean.mkConst ac.boundsNm) fnNamesE b.maxBE
  addKernelEqThm ac.metaNm (Lean.mkConst ``Bool) metaLhs (Lean.mkConst ``Bool.true) .zero

def emitAcycCompiledChunkTables (b : CertBaseEnv) (tablesE : Lean.Expr) (ac : AcycChunkNames) :
    CoreM Lean.Expr := do
  let compTy := mkAppN (Lean.mkConst `LeanQbe.T.CompiledChunkTables)
    #[b.targE, b.ltE, tablesE, b.exitsE, b.nXE]
  let compVal := mkAppN (Lean.mkConst `LeanQbe.T.compileChunkTablesLit)
    #[b.targE, b.ltE, tablesE, Lean.mkConst ac.extNm, b.exitsE, b.nXE,
      Lean.mkConst ac.fnsNm, Lean.mkConst ac.hintsNm, b.maxBE, Lean.mkConst ac.codeNm,
      Lean.mkConst ac.boundsNm, Lean.mkConst ac.cmNm, Lean.mkConst ac.metaNm]
  addCertDef ac.compNm compTy compVal b.compileCert
  return Lean.mkConst ac.compNm

end

end LeanQbe.T
