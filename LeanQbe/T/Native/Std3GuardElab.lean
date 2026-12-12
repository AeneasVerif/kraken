module

public meta import Lean

/-!
# Reusable `std3`-Only Environment Checker Core (`Std3GuardElab`)

Pure Lean metaprogramming guard (`0` `@[extern]`, `0` custom axioms, `<= std3`) enforcing that a
proof term `h : T` or declared constant is closed and valid in a `std3`-only Lean kernel
environment (`{propext, Classical.choice, Quot.sound}`) BEFORE native code execution or claim
publication. User-facing tactic/command syntax (`assert_std3`, `#assert_std3`) lives in
`LeanQbe.T.Native.Std3GuardSyntax` (re-exported by `LeanQbe.T.Native.Std3Guard`).

Also exports the canonical pure `Init`-typed TCB purity-allowlist functions in `public section`
(backed by phase-polymorphic `local macro` bodies) so `scripts/AuditAxioms.lean` imports them
directly in compiled non-meta code with zero policy duplication.
-/

set_option autoImplicit false
namespace LeanQbe.T.Native.Std3Guard
open Lean (Name)

local macro "allowedStd3Axioms%" : term => `(#[``propext, ``Classical.choice, ``Quot.sound])
local macro "isPureInitStubModule%" : term => `(fun (m : Name) => let s := m.toString
  #[`Init.Prelude, `Init.Core, `Init.WFComputable, `Init.WFExtrinsicFix, `Init.Control.Basic,
    `Init.Control.Id, `Init.Control.Option, `Init.Control.Except, `Init.Control.State,
    `Init.Control.Reader].contains m || s.startsWith "Init.Data." || s.startsWith "Init.Grind." ||
    s.startsWith "Init.Control.Lawful")
local macro "isImpureInitDecl%" : term => `(fun (c : Name) => #[``dbgTrace, ``dbgSleep,
  ``dbgStackTrace, ``dbgTraceVal, ``dbgTraceIfShared, ``panicCore, ``withIsExclusive,
  ``withIsExclusiveUnsafe, ``Lean.Order.fix].contains c || #[`ShareCommon, `IO, `ST, `EIO, `BaseIO,
    `Task].contains c.getRoot)
local macro "isPanicLeaf%" : term =>
  `(fun (d : Name) => #[``panicCore, ``panic, ``panicWithPos, ``panicWithPosWithDecl].contains d)
local macro "isPartialPanicSiteName%" : term => `(fun (inI : Name → Bool)
    (mOf? : Name → Option Name) (c : Name) =>
  let isB := match c with
    | .str (.str _ p) "_f" | .str (.str _ p) "_sunfold" => p.endsWith "!"
    | .str _ s => s.endsWith "!" | _ => false
  (mOf? c).any fun m => let ms := m.toString; (m == `Kraken.Layout && c == `Kraken.unresolvedLabel)
    || ((ms.startsWith "Std.Data." || ms.startsWith "Std.Internal.List.") && isB) || (inI m &&
    (#[``List.get!Internal, .str ``List.get!Internal "_f", ``outOfBounds,
      ``String.Slice.Pos.sliceOrPanic].contains c || ((m == `Init.GetElem ||
      ms.startsWith "Init.Data.") && isB))))
local macro "isTrustedMetaName%" : term => `(fun (mOf? : Name → Option Name) (isR isU isS : Bool)
    (c : Name) => !isR && !isU && ((isS &&
    match c with | .str _ s => s == "_autoParam" || s.startsWith "_auto_" | _ => false) ||
    (#[`gimmickId, `gimmick, `gimmickInv].contains c && mOf? c == some `Kraken.Tactics)))
local macro "isTrustedOpaqueName%" : term => `(fun (inI : Name → Bool) (mOf? : Name → Option Name)
    (wf unsR ext : Bool) (c : Name) => let mkP m d := ((Name.mkSimple "_private" ++ m).num 0) ++ d
  (wf && !ext && mOf? c == some `Init.WFExtrinsicFix && inI `Init.WFExtrinsicFix && #[mkP
    `Init.WFExtrinsicFix `WellFounded.opaqueFix, mkP `Init.WFExtrinsicFix `WellFounded.opaqueFix₂,
    ``WellFounded.opaqueFix₃].contains c) || (!unsR && if !ext then (c == `Kraken.unresolvedLabel &&
      mOf? c == some `Kraken.Layout) || (c == ``Lean.opaqueId && (mOf? c).any inI) || (c == mkP
      `Init.Data.Iterators.Basic `Std.Internal.idOpaque && mOf? c == some `Init.Data.Iterators.Basic
      && inI `Init.Data.Iterators.Basic) else (mOf? c).any fun m => inI m && match m with
    | `Init.Prelude =>
      #[``mixHash, ``mixHash32, ``String.hash, ``System.Platform.getNumBits].contains c
    | `Init.Data.ByteArray.Basic => c == ``ByteArray.hash
    | `Init.Data.String.Bootstrap =>
      #[`String.Internal, `Substring.Raw.Internal, `String.Pos.Raw.Internal].contains
        (match (c : Name) with | .str p _ | .num p _ => p | _ => .anonymous)
    | _ => false))
local macro "classifySpecialImpl%" : term => `(fun (inI : Name → Bool) (mOf? : Name → Option Name)
    (c imp : Name) => let mkP m d := ((Name.mkSimple "_private" ++ m).num 0) ++ d
  let (wfM, bvM) := (`Init.WFExtrinsicFix, `Std.Tactic.BVDecide.Bitblast.BVExpr.Basic)
  let bvT := #[`BVExpr.var, `BVExpr.const, `BVExpr.extract, `BVExpr.bin, `BVExpr.un, `BVExpr.append,
    `BVExpr.replicate, `BVExpr.shiftLeft, `BVExpr.shiftRight, `BVExpr.arithShiftRight,
    `BVExpr.casesOn, `BVLogicalExpr.literal, `BVLogicalExpr.const, `BVLogicalExpr.not,
    `BVLogicalExpr.gate, `BVLogicalExpr.ite, `BVLogicalExpr.casesOn].map (`Std.Tactic.BVDecide ++ ·)
  if c == ``List.attachWith && imp == mkP `Init.Data.List.Attach `List.attachWithImpl && inI
      `Init.Data.List.Attach && #[c, imp].all (mOf? · == some `Init.Data.List.Attach) then 1
  else if inI wfM && mOf? c == some wfM && mOf? imp == some wfM && #[(``WellFounded.extrinsicFix,
      mkP wfM `WellFounded.opaqueFix), (``WellFounded.extrinsicFix₂, mkP wfM
      `WellFounded.opaqueFix₂), (``WellFounded.extrinsicFix₃, ``WellFounded.opaqueFix₃)].contains
      (c, imp) then 2
  else if bvT.contains c && imp == Name.str c "_override" && mOf? c == some bvM &&
      mOf? imp == some bvM then (3 : UInt8) else 0)

public section
def allowedStd3Axioms : Array Name := allowedStd3Axioms%
def isPureInitStubModule := isPureInitStubModule%
def isImpureInitDecl := isImpureInitDecl%
def isPanicLeaf := isPanicLeaf%
def isPartialPanicSiteName := isPartialPanicSiteName%
def isTrustedMetaName := isTrustedMetaName%
def isTrustedOpaqueName := isTrustedOpaqueName%
def classifySpecialImpl := classifySpecialImpl%
end

public meta section
open Lean Meta Std

structure Std3Config where allowInitRuntime : Bool := true deriving Repr, BEq, Inhabited

structure Std3Report where
  (axioms disallowedAxioms unsafeDecls externDecls metaDecls opaqueOrStubDecls missingDecls :
    Array Name := #[])
  (implementedByDecls : Array (Name × Name) := #[]) (csimpDecls : Array (Name × Name × Name) := #[])
  (fvarNames violations : Array String := #[]) (hasMVar hasLevelMVar hasLevelParam : Bool := false)
  (kernelError? : Option String := none) deriving Repr, Inhabited

def Std3Report.isOk (r : Std3Report) : Bool := r.violations.isEmpty
def Std3Report.formatErrors (l : String) (r : Std3Report) : String := r.violations.foldl
  (init := s!"std3 guard failed for {l} ({r.violations.size} violation(s)):") (· ++ "\n  - " ++ ·)

abbrev ImportStamp := Name × Array Name × Nat × List System.FilePath × Nat
private abbrev FPs := List System.FilePath
private abbrev PrivCSimp := HashMap Name (Array Lean.Compiler.CSimp.Entry)
private abbrev PrivData := Environment × PrivCSimp
private abbrev NodeRes := Nat × Environment × Kernel.Environment × PrivCSimp × ConstantInfo
private abbrev VisSet := HashSet (Nat × Name)
private instance : MonadEnv (ReaderT Environment Id) where getEnv := read; modifyEnv _ := pure ()

private def modOf? (e : Environment) (c : Name) :=
  (e.getModuleIdxFor? c).bind (e.header.moduleNames[·]?)
private def isInitMod (s : HashSet Name) (e : Environment) (c : Name) := (modOf? e c).any s.contains
private def pushU {α : Type} [BEq α] (a : Array α) (x : α) := if a.contains x then a else a.push x

private def collectImportClosure (e : Environment) (root : Name) : HashSet Name := Id.run do
  let (ms, md) := (e.header.moduleNames, e.header.moduleData)
  let some rI := ms.idxOf? root | return {}
  let idxM := ms.size.fold (init := ({} : HashMap Name Nat)) fun i _ m => m.insert ms[i]! i
  let mut (mods, stk) : HashSet Name × Array Name := ({}, #[ms[rI]!])
  while !stk.isEmpty do
    let m := stk.back!; stk := stk.pop; if mods.contains m then continue
    mods := mods.insert m
    if let some i := idxM[m]? then if h : i < md.size then
      for d in md[i].imports do if !mods.contains d.module then stk := stk.push d.module
  return mods

private def addCSimp (m : PrivCSimp) (ent : ScopedEnvExtension.Entry Compiler.CSimp.Entry) :=
  let e := (match ent with | .global x | .scoped _ x => x); let a := m[e.fromDeclName]?.getD #[]
  if a.any (·.thmName == e.thmName) then m else m.insert e.fromDeclName (a.push e)
private def collectModCSimp (e : Environment) : PrivCSimp := e.header.moduleNames.size.fold
  (init := {}) fun i _ m => (Compiler.CSimp.ext.ext.getModuleEntries e i).foldl addCSimp m
private def impKey (e : Environment) (sp : FPs) (g := 0) : ImportStamp := let h := e.header
  (h.mainModule, h.moduleNames, h.moduleData.foldl (· + ·.constants.size) 0, sp, g)
private abbrev BaseData := HashSet Name × PrivCSimp
private initialize baseCache : Mutex (Option (ImportStamp × BaseData)) ← Mutex.new none
private def getBaseData (e : Environment) (sp : FPs) : IO BaseData := baseCache.atomically do
  let k := impKey e sp; if let some (ck, bd) ← get then if ck == k then return bd
  let bd := (collectImportClosure e `Init, collectModCSimp e); set (some (k, bd)); return bd

private abbrev PrivSt := FPs × Nat × Option PrivData
private initialize privCache : Mutex PrivSt ← Mutex.new ([], 0, none)
private def syncPrivPool : AtomicT PrivSt IO PrivSt := do
  if (← searchPathRef.get).isEmpty then (findSysroot >>= initSearchPath : IO Unit)
  let (sp, (cSp, g, p?)) := (← searchPathRef.get, ← get); if cSp == sp then return (sp, g, p?)
  let r := (sp, g + if p?.isSome then 1 else 0, none); set r; return r
private def getPriv : IO PrivSt := privCache.atomically syncPrivPool
private def loadPrivEnvFor (pe : Environment) (m : Name) := privCache.atomically do
  -- OOM P0: at most ONE unified private `Environment`, keyed by monotonic `envGen` (`>= 1`),
  -- replaced by a superset reload when `m` is missing; `importAll` exposes private imports.
  let (sp, g, p?) ← syncPrivPool
  if let some p := p? then if p.1.header.moduleNames.contains m then return some (g, p)
  let add (a : Array Import) (n : Name) :=
    if a.any (·.module == n) then a else a.push { module := n, importAll := true }
  let imps := pe.header.imports.foldl (fun a i => if i.isMeta then a else add a i.module) #[]
  let base := p?.elim imps fun p => p.1.header.imports.foldl (add · ·.module) #[]
  let load ms := try some <$> importModules ms {} (loadExts := false) (level := .private)
    catch _ => pure none
  let env? ← if base.isEmpty then pure none else load (add base m)
  let some env ← if env?.isSome then pure env? else load #[{ module := m, importAll := true }]
    | return none
  let (g', pd) := (g + 1, (env, collectModCSimp env)); set (sp, g', some pd); return some (g', pd)

private def privModOf? (c : Name) : Option Name :=
  match Lean.privatePrefix? c with | some (.num p 0) => go p | _ => none
where go | .str p s => if p == Lean.privateHeader then some (.str .anonymous s)
    else (go p).map (.str · s) | _ => none
private def isPartDef : ConstantInfo → Bool | .defnInfo v => v.safety == .partial | _ => false
private def isStubIn (k : ConstantKind) (e : Environment) (c : Name) (ci : ConstantInfo) :=
  ci.isAxiom && Lean.getOriginalConstKind? e c == some k
private def isOpaqueDecl (e : Environment) (c : Name) (ci : ConstantInfo) :=
  (ci matches .opaqueInfo _) || Lean.getOriginalConstKind? e c == some .opaque
private def isPureInitStub (s : HashSet Name) (e : Environment) (cfg : Std3Config) (c : Name) :=
  cfg.allowInitRuntime && !isImpureInitDecl% c &&
    (modOf? e c).any fun m => s.contains m && isPureInitStubModule% m

private def resolveNode (cfg : Std3Config) (e : Environment) (inI : HashSet Name)
    (ps : Option (Nat × PrivData)) (eI : Nat) (c : Name) :
    IO (Option (Nat × PrivData) × Option NodeRes) := do
  let findP i (p : PrivData) : Option NodeRes :=
    (p.1.checked.get.find? c).map fun ci => (i, p.1, p.1.checked.get, p.2, ci)
  if eI > 0 then return (ps, ps.bind fun (g, p) => if g == eI then findP eI p else none)
  if let some ci := e.checked.get.find? c then
    if ((isStubIn .defn e c ci && !isPureInitStub inI e cfg c) || isStubIn .thm e c ci) &&
        !isInitMod inI e c then if let some m := modOf? e c then
      if let some (i, p) ← loadPrivEnvFor e m then
        return (some (i, p), some ((findP i p).getD (0, e, e.checked.get, {}, ci)))
    return (ps, some (0, e, e.checked.get, {}, ci))
  if let some m := privModOf? c then if e.header.moduleNames.contains m then
    if let some (i, p) ← loadPrivEnvFor e m then return (some (i, p), findP i p)
  return (ps, none)

private def isTrustedOpaque (s : HashSet Name) (e : Environment) (wf : Bool) (c : Name)
    (ci : ConstantInfo) := !ci.isUnsafe && (Compiler.getImplementedBy? e c).isNone &&
  isTrustedOpaqueName% s.contains (modOf? e) wf (e.contains (c ++ `_unsafe_rec)) (isExtern e c) c

private def isTrustedInitImplementedBy (inits : HashSet Name) (pe : Environment)
    (ce : Kernel.Environment) (cfg : Std3Config) (c imp : Name) (ci : ConstantInfo) := Id.run do
  if !cfg.allowInitRuntime || ci.isUnsafe || isOpaqueDecl pe c ci || isImpureInitDecl% c ||
      !isInitMod inits pe c then return false
  let mut (cur, seen) := (imp, ({} : HashSet Name).insert c)
  for _ in [:32] do
    if seen.contains cur || !isInitMod inits pe cur || isImpureInitDecl% cur then return false
    seen := seen.insert cur
    let some cCi := ce.find? cur | return false
    if isOpaqueDecl pe cur cCi && !isTrustedOpaque inits pe false cur cCi then return false
    match Compiler.getImplementedBy? pe cur with | some n => cur := n | none => return true
  return false

private def collectFVarLabels (lctx : LocalContext) (e : Expr) : Array String :=
  (Lean.collectFVars {} e).fvarIds.foldl (init := #[]) fun out fid =>
    pushU out ((lctx.find? fid).elim s!"<fvar {fid.name}>" fun d => s!"{d.userName} ({fid.name})")
private def peelNLams : Nat → Expr → Option Expr
  | 0, e => some e | k + 1, .lam _ _ b _ => peelNLams k b | _, _ => none

private def isGenuineCtorIdxImpl (pe : Environment) (ce : Kernel.Environment) (c imp : Name)
    (ci : ConstantInfo) : Bool := Id.run do
  let .str ind "ctorIdx" := c | return false
  let (some (.inductInfo iv), .defnInfo cv) := (ce.find? ind, ci) | return false
  let (mI, p, n, k) := (pe.getModuleIdxFor? ind, iv.numParams, iv.numIndices, iv.numCtors)
  let ar := p + n + 1
  if imp != .str c "_impl" || iv.isUnsafe || k == 1 || cv.safety != .safe || isExtern pe c ||
      !isProtected pe c || !isProtected pe imp || pe.getModuleIdxFor? c != mI ||
      pe.getModuleIdxFor? imp != mI || cv.levelParams != iv.levelParams then return false
  let some cB := peelNLams ar cv.value | return false
  let (fn, args, alts) := (cB.getAppFn, cB.getAppArgs, ar + 1)
  unless fn == .const (mkCasesOnName ind) (Level.one :: iv.levelParams.map Level.param) &&
      args.size == alts + k && args[ar]! == .bvar 0 &&
      (List.range p).all (fun j => args[j]! == .bvar (n + p - j)) &&
      (List.range n).all (fun j => args[p + 1 + j]! == .bvar (n - j)) &&
      (List.range k).all fun i => (iv.ctors[i]?.bind ce.find?).any fun
        | .ctorInfo cv' => peelNLams cv'.numFields args[alts + i]! == some (.lit (.natVal i))
        | _ => false do return false
  let some (.defnInfo iv2) := ce.find? imp | return false
  let some (.app (.app (.const tf [_]) indTy) (.bvar 0)) := peelNLams ar iv2.value | return false
  return !isExtern pe imp && (Compiler.getImplementedBy? pe imp).isNone &&
    iv2.levelParams == iv.levelParams && iv2.type == cv.type && iv2.safety == .unsafe &&
    iv2.hints == .opaque && tf == ``getObjTagNat && indTy.getAppFn.constName? == some ind

private def isAllowedExtraImpl (inits : HashSet Name) (pe : Environment) (ce : Kernel.Environment)
    (cfg : Std3Config) (c imp : Name) (ci : ConstantInfo) : Bool :=
  isGenuineCtorIdxImpl pe ce c imp ci || (cfg.allowInitRuntime && !ci.isUnsafe && !isExtern pe c &&
    !isOpaqueDecl pe c ci && !isExtern pe imp && (Compiler.getImplementedBy? pe imp).isNone &&
    match classifySpecialImpl% inits.contains (modOf? pe) c imp, ce.find? imp with
    | 1, _ => true | 2, some v => !v.isUnsafe
    | 3, some (.defnInfo v) => v.levelParams == ci.levelParams && v.type == ci.type | _, _ => false)

private def fmtKEx (x : Kernel.Exception) : CoreM String := do
  (x.toMessageData (← getOptions)).toString
private def hasUnboundLP (lp : List Name) (e : Expr) : Bool :=
  e.hasLevelParam && (collectLevelParams {} e).params.any (!lp.contains ·)
private def foldCi {α : Type} (ci : ConstantInfo) (init : α) (f : Name → α → α) : α :=
  let s1 := ci.type.foldConsts init f; (ci.value? (allowOpaque := true)).elim s1 (·.foldConsts s1 f)

private def checkKernelVal (env : Environment) (e : Expr) (exp? : Option Expr := none) (tg := "")
    (mm := "type is not defeq to expected type") : CoreM (Option Expr × Option String) := do
  match Kernel.check env {} e with
  | .error ex => return (none, some s!"{tg}{← fmtKEx ex}")
  | .ok kty =>
    let some exp := exp? | return (some kty, none)
    match Kernel.check env {} exp |>.bind fun _ => Kernel.isDefEq env {} kty exp with
    | .error ex => return (some kty, some (← fmtKEx ex))
    | .ok ok => return (some kty, if ok then none else some mm)

private def checkDeclsKernel (pe : Environment) (decls : Array (Name × ConstantInfo))
    (checkCyc : Bool) : CoreM (Option String) := do
  if checkCyc then
    let locM := decls.foldl (init := ({} : HashMap Name ConstantInfo)) fun m (c, ci) =>
      if ci matches .inductInfo _ | .ctorInfo _ | .recInfo _ then m else m.insert c ci
    let mut (col, cyc?) : HashMap Name UInt8 × Option Name := ({}, none)
    for (r, _) in locM do
      if col[r]?.isSome || cyc?.isSome then continue
      let mut stk : Array (Name × Bool) := #[(r, false)]
      while !stk.isEmpty && cyc?.isNone do
        let (n, dn) := stk.back!; stk := stk.pop
        if dn then col := col.insert n 2 else match col[n]? with
          | some 2 => pure () | some _ => cyc? := some n
          | none => col := col.insert n 1; stk := stk.push (n, true)
            if let some ci := locM[n]? then stk := foldCi ci stk fun d s =>
              (if !locM.contains d || col[d]? == some 2 then s else s.push (d, false))
    if let some cyc := cyc? then return some s!"cyclic local declaration: {cyc}"
  let badE lp (e : Expr) := e.hasFVar || e.hasMVar || e.hasLevelMVar || hasUnboundLP lp e
  for (c, ci) in decls do
    Core.checkSystem "assert_std3"
    if ci.isUnsafe || isPartDef ci then continue
    if ci.levelParams.eraseDups.length != ci.levelParams.length || badE ci.levelParams ci.type then
      return some s!"invalid level params or non-closed type in {c}"
    match Kernel.check pe {} ci.type |>.bind (Kernel.whnf pe {}) with
    | .error ex => return some s!"{c} type invalid: {← fmtKEx ex}"
    | .ok (.sort l) =>
      if (ci matches .thmInfo _) && l.normalize != .zero then return some s!"theorem {c} not Prop"
    | .ok _ => return some s!"{c} type is not a Sort"
    if let some val := ci.value? (allowOpaque := true) then
      if badE ci.levelParams val then return some s!"non-closed value in {c}"
      if let (_, some err) ← checkKernelVal pe val (some ci.type) s!"{c}: " s!"{c} type mismatch"
        then return some err
    if checkCyc then if let (.defnInfo dv, some ir0) := (ci, IR.findEnvDecl pe c) then
      if dv.safety == .safe && !(← withoutModifyingEnv do
          let s := closedTermCacheExt.getState pe; setEnv (closedTermCacheExt.setState pe {})
          for e in s.revExprs.reverse do if let some n := s.map.find? e then
            if !c.isPrefixOf n then modifyEnv (cacheClosedTermName · e n)
          try Lean.compileDecl (.defnDecl dv) false
              pure ((IR.findEnvDecl (← getEnv) c).map toString == some (toString ir0))
          catch _ => pure false) then return some s!"@[csimp] / compiled IR mismatch in {c}"
  return none

private def irOwn (e : Kernel.Environment) : Name → Name
  | n@(.str p _) | n@(.num p _) => if (e.find? n).isSome then n else irOwn e p | n => n

private abbrev IRRoot := Nat × Environment × Kernel.Environment × Name
private def checkIRRoots (cfg : Std3Config) (pe : Environment) (inits : HashSet Name)
    (vis okImp : VisSet) (cs0 : Array (Name × Name × Name)) (irRoots : Array IRRoot) := Id.run do
  let mut (irVis, cs) : VisSet × Array (Name × Name × Name) := ({}, cs0)
  for (i, cE, curC, orig) in irRoots do
    let okC (cal : Name) := (cfg.allowInitRuntime && (isInitMod inits cE cal ||
      isInitMod inits pe cal)) || okImp.contains (i, cal) || okImp.contains (0, cal) ||
      vis.contains (i, cal) || vis.contains (0, cal) || match cal with
      | .str b "_impl" | .str b "_override" => Compiler.getImplementedBy? cE b == some cal &&
        (vis.contains (i, b) || vis.contains (0, b)) &&
        (curC.find? b).any (isAllowedExtraImpl inits cE curC cfg b cal ·)
      | _ => false
    let mut stk : Array Name := #[orig]
    while !stk.isEmpty do
      let f := stk.back!; stk := stk.pop; if irVis.contains (i, f) then continue
      irVis := irVis.insert (i, f)
      match IR.findEnvDecl cE f with
      | some (.fdecl _ _ _ body _) =>
        let mut bS : Array IR.FnBody := #[body]
        while !bS.isEmpty do
          match bS.back! with
          | .vdecl _ _ (.fap cal _) n | .vdecl _ _ (.pap cal _) n =>
            bS := bS.pop.push n
            if (curC.find? cal).isSome then
              if !okC cal then cs := pushU cs (orig, cal, `ir_baked_override)
            else if !irVis.contains (i, cal) && !(cfg.allowInitRuntime &&
                isInitMod inits cE (irOwn curC cal)) then stk := stk.push cal
          | .jdecl _ _ v n => bS := (bS.pop.push n).push v
          | .vdecl _ _ _ n | .set _ _ _ n | .setTag _ _ n | .uset _ _ _ n | .sset _ _ _ _ _ n
          | .inc _ _ _ _ n | .dec _ _ _ _ n | .del _ n => bS := bS.pop.push n
          | .case _ _ _ alts => bS := alts.foldl (fun s (a : IR.Alt) => s.push a.body) bS.pop
          | _ => bS := bS.pop
      | some (.extern _ _ _ _) =>
        if f != orig && !okC (irOwn curC f) then cs := pushU cs (orig, f, `ir_baked_extern)
      | none => pure ()
  return cs

private def scanConstantClosure (roots : Array Name) (cfg : Std3Config) (visitedInit : VisSet := {})
    : CoreM (Std3Report × Array (Nat × Name)) := withoutExporting <| Core.withCurrHeartbeats <|
  withTheReader Core.Context (fun c => {c with maxHeartbeats := max c.maxHeartbeats 2000000000}) do
  let pe := (← getEnv).setExporting false; let (sp, g0, p0?) ← getPriv
  let mut ps := p0?.map (g0, ·); let (inits, modCSimp) ← getBaseData pe sp
  let (csExt, csMap) := (Compiler.CSimp.ext.ext.getState pe, (Compiler.CSimp.ext.getState pe).map)
  let locCSimp := csExt.stateStack.foldl (init := csExt.newEntries.foldl addCSimp {}) fun m fr =>
    fr.state.map.map₂.foldl (init := m) fun a _ e => addCSimp a (.global e)
  let mut visited : VisSet := roots.foldl (init := visitedInit) fun s r =>
    if isMarkedMeta pe r || (privatePrefix? r).isSome then s.erase (0, r) else s
  let mut (allAxs, okImp) : HashSet Name × VisSet := ({}, {})
  let mut (newImp, locals) : Array (Nat × Name) × Array (Name × ConstantInfo) := (#[], #[])
  let mut (stack, scan, irRoots) := (roots.map (0, ·), ({} : Std3Report), (#[] : Array IRRoot))
  let recImp (a : Array (Nat × Name)) i n := if (i > 0 || (pe.getModuleIdxFor? n).isSome) &&
    !visitedInit.contains (i, n) then a.push (i, n) else a
  while !stack.isEmpty do
    let (eI, c) := stack.back!; stack := stack.pop; if visited.contains (eI, c) then continue
    Core.checkSystem "assert_std3"; if visited.size > 4000000 then throwError "std3: >4M nodes"
    visited := visited.insert (eI, c); newImp := recImp newImp eI c
    let (ps', resolved?) ← resolveNode cfg pe inits ps eI c; ps := ps'
    match resolved? with
    | none =>
      scan := { scan with missingDecls := pushU scan.missingDecls c }
      if isMarkedMeta pe c || (ps.any fun (g, p) => g == eI && isMarkedMeta p.1 c) then
        scan := { scan with metaDecls := pushU scan.metaDecls c }
    | some (cI, cE, curC, curCS, ci) =>
      if cI != eI then
        if visited.contains (cI, c) && !roots.contains c then continue
        visited := visited.insert (cI, c); newImp := recImp newImp cI c
      if cI == 0 && (pe.getModuleIdxFor? c).isNone then locals := locals.push (c, ci)
      if (ci matches .defnInfo _ | .opaqueInfo _) && !isInitMod inits cE c then
        irRoots := irRoots.push (cI, cE, curC, c)
      let (op, dS, tS) := (isOpaqueDecl cE c ci, isStubIn .defn cE c ci, isStubIn .thm cE c ci)
      if (cI == 0 && (pe.find? c).isSome) || tS then
        for ax in ((collectAxioms c : ReaderT _ Id _).run (if cI == 0 then pe else cE)).run do
          allAxs := allAxs.insert ax
      if isMarkedMeta cE c && !isTrustedMetaName% (modOf? cE) (roots.contains c) ci.isUnsafe
          (ci.type == .const ``Lean.Syntax []) c then
        scan := { scan with metaDecls := pushU scan.metaDecls c }
      if ci.isUnsafe then scan := { scan with unsafeDecls := pushU scan.unsafeDecls c }
      if ci.isAxiom && !op && !dS && !tS then allAxs := allAxs.insert c
      if isPartDef ci || (op && !(cfg.allowInitRuntime && isTrustedOpaque inits cE true c ci)) ||
          (dS && !isPureInitStub inits cE cfg c) || (tS && (isImpureInitDecl% c ||
          !isInitMod inits cE c)) || (!op && !dS && !tS && isImpureInitDecl% c &&
          !isExtern cE c && (Compiler.getImplementedBy? cE c).isNone) then
        scan := { scan with opaqueOrStubDecls := pushU scan.opaqueOrStubDecls c }
      if let some imp := Compiler.getImplementedBy? cE c then
        if isTrustedInitImplementedBy inits cE curC cfg c imp ci ||
            isAllowedExtraImpl inits cE curC cfg c imp ci then okImp := okImp.insert (cI, imp)
        else scan := { scan with implementedByDecls := pushU scan.implementedByDecls (c, imp) }
      if isExtern cE c && !(cfg.allowInitRuntime && !ci.isUnsafe && !isImpureInitDecl% c &&
          isInitMod inits cE c && (!op || isTrustedOpaque inits cE false c ci)) then
        scan := { scan with externDecls := pushU scan.externDecls c }
      let csimpHits := #[modCSimp, curCS, locCSimp].foldl (init := (csMap.find? c).elim #[] (#[·]))
        fun h m => (m[c]?.getD #[]).foldl (fun a p => if a.any (·.thmName == p.thmName) then a
          else a.push p) h
      let pushK (s : Array (Nat × Name)) i d := if visited.contains (i, d) then s else s.push (i, d)
      for e in csimpHits do
        let tI := if cI > 0 && (curC.find? e.thmName).isNone then 0 else cI
        let dI := if cI > 0 && (curC.find? e.toDeclName).isNone then 0 else cI
        if !(cfg.allowInitRuntime && isInitMod inits cE c && !isImpureInitDecl% e.toDeclName &&
            isInitMod inits (if tI == 0 then pe else cE) e.thmName &&
            isInitMod inits (if dI == 0 then pe else cE) e.toDeclName) then
          scan := { scan with csimpDecls := pushU scan.csimpDecls (c, e.toDeclName, e.thmName) }
        stack := pushK (pushK stack tI e.thmName) dI e.toDeclName
      stack := ci.type.foldConsts stack (fun d s => pushK s cI d)
      let skipP := cfg.allowInitRuntime && isPartialPanicSiteName% inits.contains (modOf? cE) c
      if let some val := ci.value? (allowOpaque := true) then
        stack := val.foldConsts stack fun d s => if skipP && isPanicLeaf% d then s else pushK s cI d
      let ds := match ci with
        | .defnInfo v => v.all | .inductInfo v => v.all ++ v.ctors
        | .ctorInfo v => [v.induct] | .recInfo v => v.all | _ => []
      for d in ds do stack := pushK stack cI d
  let cs := checkIRRoots cfg pe inits visited okImp scan.csimpDecls irRoots
  let locKErr? ← checkDeclsKernel pe locals true; let axs := allAxs.toArray.qsort Name.lt
  return ({ scan with
    axioms := axs, disallowedAxioms := axs.filter (!allowedStd3Axioms%.contains ·),
    csimpDecls := cs, kernelError? := locKErr? }, newImp)

private def mkReport (r : Std3Report) (fvs : Array String) (hMV hLMV hLP : Bool)
    (kErr? : Option String) : Std3Report :=
  let vs := Id.run do
    let mut vs := if fvs.isEmpty then #[] else
      #[s!"local hypothesis / section variable (FVar): {", ".intercalate fvs.toList}"]
    for (b, m) in #[(hMV, "unresolved expression metavariable (MVar)"), (hLMV,
        "unresolved universe level metavariable (LevelMVar)"),
        (hLP, "unbound universe level parameter (Level.param)")] do if b then vs := vs.push m
    let tr := " declaration in transitive closure: "
    for (xs, p) in #[(r.missingDecls, "unknown / unchecked constant: "),
        (r.disallowedAxioms, "disallowed axiom outside std3: "), (r.unsafeDecls, "unsafe" ++ tr),
        (r.metaDecls, "meta" ++ tr), (r.opaqueOrStubDecls, "partial / opaque / unexposed" ++ tr),
        (r.externDecls, "@[extern]" ++ tr)] do vs := xs.foldl (fun v x => v.push s!"{p}{x}") vs
    vs := r.implementedByDecls.foldl (init := vs) fun v (c, i) =>
      v.push s!"@[implemented_by {i}] override in transitive closure: {c}"
    vs := r.csimpDecls.foldl (init := vs) fun v (c, d, t) =>
      v.push s!"@[csimp] override {c} -> {d} (via {t}) in transitive closure"
    return kErr?.elim vs (vs.push s!"kernel type-check failed: {·}")
  { r with fvarNames := fvs, hasMVar := hMV, hasLevelMVar := hLMV, hasLevelParam := hLP,
           kernelError? := kErr?, violations := vs }

private def isOkTL (t : UInt32) : Bool := t == 0 || t == 1024 || t == 1025
private def trustRep? (e : Environment) : CoreM (Option Std3Report) := do
  let err? := if debug.skipKernelTC.get (← getOptions) then some "debug.skipKernelTC enabled" else
    let t := e.header.trustLevel; if !isOkTL t then some s!"unexpected trustLevel ({t})" else none
  return err?.map fun s => { kernelError? := some s, violations := #[s!"kernel trust failed: {s}"] }
private def chkRep (l : String) (r : Std3Report) : CoreM Unit := do
  unless r.isOk do throwError "{r.formatErrors l}"

private def auditExprStd3Core (h : Expr) (exp? : Option Expr := none) (cfg : Std3Config := {})
    (vInit : VisSet := {}) : MetaM (Std3Report × Array (Nat × Name)) := do
  let pe := (← getEnv).setExporting false; if let some r ← trustRep? pe then return (r, #[])
  let h ← instantiateMVars h; let exp? ← exp?.mapM instantiateMVars
  let elabTy? ← try some <$> (inferType h >>= instantiateMVars) catch _ => pure none
  let lctx ← getLCtx; let mut fvs := collectFVarLabels lctx h
  let mut (hMV, hLMV, hLP) := (h.hasMVar, h.hasLevelMVar, h.hasLevelParam)
  for e? in [elabTy?, exp?] do if let some e := e? then
    fvs := (collectFVarLabels lctx e).foldl pushU fvs
    hMV := hMV || e.hasMVar; hLMV := hLMV || e.hasLevelMVar; hLP := hLP || e.hasLevelParam
  let (kTy?, kErr?) ← if fvs.isEmpty && !hMV && !hLMV && !hLP then checkKernelVal pe h exp?
    else pure (none, none)
  let roots := #[elabTy?, kTy?, exp?].foldl (init := h.getUsedConstants)
    fun r t? => t?.elim r (r ++ ·.getUsedConstants)
  let (scan, newImp) ← scanConstantClosure roots cfg vInit
  return (mkReport scan fvs hMV hLMV (hLP || kTy?.any (·.hasLevelParam))
    (kErr? <|> scan.kernelError?), newImp)

def auditExprStd3 (h : Expr) (exp? : Option Expr := none) (c : Std3Config := {}) :=
  (·.1) <$> auditExprStd3Core h exp? c
def ensureStd3Closed (h : Expr) (c : Std3Config := {}) : MetaM Unit := do
  chkRep "expression" (← auditExprStd3 h none c)
def ensureStd3ClosedOfType (h exp : Expr) (c : Std3Config := {}) : MetaM Unit := do
  chkRep "typed expression" (← auditExprStd3 h (some exp) c)

def importStamp? (e : Environment) : IO (Option ImportStamp) := do
  let pe := e.setExporting false; let (iS, eS, csS) := (Compiler.implementedByAttr.ext.getState pe,
    externAttr.ext.getState pe, Compiler.CSimp.ext.ext.getState pe)
  let ok := iS.1.length + iS.2.size + eS.1.length + eS.2.size + csS.newEntries.length == 0 &&
    csS.stateStack.all (·.state.map.map₂.isEmpty) && isOkTL pe.header.trustLevel
  if !ok then return none else let (sp, g, _) ← getPriv; return some (impKey pe sp g)

private initialize impCache : Mutex (Option (ImportStamp × Std3Config × VisSet)) ← Mutex.new none
private def updImp (k? : Option ImportStamp) (c : Std3Config) (a : Array (Nat × Name) := #[]) :
    IO VisSet := k?.elim (pure {}) fun k => impCache.atomically do
  let b := match ← get with | some (k0, c0, v) => if k0 == k && c0 == c then v else {} | _ => {}
  if a.isEmpty then return b else let m := a.foldl (·.insert ·) b; set (some (k, c, m)); return m

structure Std3Session where private mk ::
  private cfg : Std3Config := {}
  private stamp : Option ImportStamp := none
  private seen : VisSet := {} deriving Inhabited

def ensureStd3ClosedOfTypeIn (s : Std3Session) (h exp : Expr) (cfg : Std3Config := {}) :
    MetaM Std3Session := do
  let ik? ← importStamp? (← getEnv)
  let init ← if !s.seen.isEmpty && s.cfg == cfg && ik?.isSome && s.stamp == ik? then pure s.seen
    else updImp ik? cfg
  let (rep, add) ← auditExprStd3Core h (some exp) cfg init; chkRep "typed expression" rep
  let ik'? ← if ik?.isSome then importStamp? (← getEnv) else pure none
  let sn ← if add.isEmpty && ik'? == ik? then pure init else updImp ik'? cfg add
  return { cfg, stamp := ik'?, seen := if ik'?.isSome then sn else {} }

private def auditDeclStd3Core (d : Name) (cfg : Std3Config := {}) (vInit : VisSet := {}) :
    CoreM (Std3Report × Array (Nat × Name)) := do
  let pe := (← getEnv).setExporting false; if let some r ← trustRep? pe then return (r, #[])
  let some ci := pe.checked.get.find? d |
    return ({ missingDecls := #[d], violations := #[s!"unknown declaration: {d}"] }, #[])
  let v? := ci.value? (allowOpaque := true); let has f := f ci.type || v?.any f
  let (hFV, hMV, hLMV, hLP) := (has (·.hasFVar), has (·.hasMVar), has (·.hasLevelMVar),
    has (hasUnboundLP ci.levelParams))
  let kErr? ← if !hFV && !hMV && !hLMV && !hLP && (pe.getModuleIdxFor? d).isSome then
    checkDeclsKernel pe #[(d, ci)] false else pure none
  let (scan, newImp) ← scanConstantClosure #[d] cfg vInit
  return (mkReport scan (if hFV then #["<fvar in declaration>"] else #[]) hMV hLMV hLP
    (kErr? <|> scan.kernelError?), newImp)

def auditDeclStd3 (d : Name) (c : Std3Config := {}) := (·.1) <$> auditDeclStd3Core d c
def checkDeclStd3 (d : Name) (c : Std3Config := {}) : CoreM Unit := do
  let ik? ← importStamp? (← getEnv); let (r, add) ← auditDeclStd3Core d c (← updImp ik? c)
  chkRep s!"declaration `{d}`" r
  if !add.isEmpty && ik?.isSome then discard <| updImp (← importStamp? (← getEnv)) c add

end
end LeanQbe.T.Native.Std3Guard
