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
local macro "isPureInitStubModule%" : term => `(fun (m : Name) => let p := m.toString.startsWith
  #[`Init.Prelude, `Init.Core, `Init.WFComputable, `Init.WFExtrinsicFix, `Init.Control.Basic,
    `Init.Control.Id, `Init.Control.Option, `Init.Control.Except, `Init.Control.State,
  `Init.Control.Reader].contains m || p "Init.Data." || p "Init.Grind." || p "Init.Control.Lawful")
local macro "isImpureInitDecl%" : term => `(fun (c : Name) => #[``dbgTrace, ``dbgSleep, ``panicCore,
  ``dbgStackTrace, ``dbgTraceVal, ``dbgTraceIfShared, ``withIsExclusive, ``withIsExclusiveUnsafe,
  ``Lean.Order.fix].contains c || #[`ShareCommon,`IO,`ST,`EIO,`BaseIO,`Task].contains c.getRoot)
local macro "isPanicLeaf%" : term =>
  `(fun (d : Name) => #[``panicCore, ``panic, ``panicWithPos, ``panicWithPosWithDecl].contains d)
local macro "isPartialPanicSiteName%" : term => `(fun (iI : Name → Bool) (m? : Name → Option Name)
    (c : Name) => let isB := (match c with | .str (.str _ p) "_f" | .str (.str _ p) "_sunfold" => p
                                           | .str _ s => s | _ => "").endsWith "!"
  (m? c).any fun m => let p := m.toString.startsWith; (m == `Kraken.Layout &&
    c == `Kraken.unresolvedLabel) || ((p "Std.Data." || p "Std.Internal.List.") && isB) || (iI m &&
    (#[``List.get!Internal, .str ``List.get!Internal "_f", ``outOfBounds,
  ``String.Slice.Pos.sliceOrPanic].contains c || ((m == `Init.GetElem || p "Init.Data.") && isB))))
local macro "isTrustedMetaName%" : term => `(fun (m? : Name → Option Name) (isR isU isS : Bool)
    (c : Name) => !isR && !isU && ((isS && match c with
      | .str _ s => s == "_autoParam" || s.startsWith "_auto_" | _ => false) ||
    (#[`gimmickId, `gimmick, `gimmickInv].contains c && m? c == some `Kraken.Tactics)))
local macro "isTrustedOpaqueName%" : term => `(fun (iI : Name → Bool) (m? : Name → Option Name)
    (wf uR ext : Bool) (c : Name) => let p m d := ((Name.mkSimple "_private" ++ m).num 0) ++ d
  let (wfM, itM) := (`Init.WFExtrinsicFix, `Init.Data.Iterators.Basic)
  (wf && !ext && m? c == some wfM && iI wfM && #[p wfM `WellFounded.opaqueFix,
    p wfM `WellFounded.opaqueFix₂, ``WellFounded.opaqueFix₃].contains c) || (!uR && if !ext then
    (c == `Kraken.unresolvedLabel && m? c == some `Kraken.Layout) || (c == ``Lean.opaqueId &&
      (m? c).any iI) || (c == p itM `Std.Internal.idOpaque && m? c == some itM && iI itM) else
    (m? c).any fun m => iI m && ((m == `Init.Prelude && #[``mixHash, ``mixHash32, ``String.hash,
      ``System.Platform.getNumBits].contains c) || (m == `Init.Data.ByteArray.Basic &&
      c == ``ByteArray.hash) || (m == `Init.Data.String.Bootstrap && #[`String.Internal,
      `Substring.Raw.Internal, `String.Pos.Raw.Internal].contains
      (match (c : Name) with | .str q _ | .num q _ => q | _ => .anonymous)))))
local macro "classifySpecialImpl%" : term => `(fun (iI : Name → Bool) (m? : Name → Option Name)
    (c imp : Name) => let p m d := ((Name.mkSimple "_private" ++ m).num 0) ++ d
  let (wM, lM, bP) := (`Init.WFExtrinsicFix, `Init.Data.List.Attach, `Std.Tactic.BVDecide)
  let bvT := #[`var,`const,`extract,`bin,`un,`append,`replicate,`shiftLeft,`shiftRight,`casesOn,
    `arithShiftRight].map (bP ++ `BVExpr ++ ·) ++ #[`literal,`const,`not,`gate,`ite,`casesOn].map
    (bP ++ `BVLogicalExpr ++ ·); let inM m := #[c, imp].all (m? · == some m)
  if c == ``List.attachWith && imp == p lM `List.attachWithImpl && iI lM && inM lM then 1
  else if iI wM && inM wM && #[(``WellFounded.extrinsicFix, p wM `WellFounded.opaqueFix),
    (``WellFounded.extrinsicFix₂, p wM `WellFounded.opaqueFix₂), (``WellFounded.extrinsicFix₃,
    ``WellFounded.opaqueFix₃)].contains (c, imp) then 2
  else if bvT.contains c && imp == Name.str c "_override" && inM (bP ++ `Bitblast.BVExpr.Basic) then
    (3 : UInt8) else 0)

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
open Lean Meta Std Compiler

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
private abbrev Env := Environment
private abbrev KEnv := Kernel.Environment
private abbrev NS := HashSet Name
private abbrev CInfo := ConstantInfo
private abbrev PCS := HashMap Name (Array Lean.Compiler.CSimp.Entry)
private abbrev Vis := HashSet (Nat × Name)
private instance : MonadEnv (ReaderT Env Id) where getEnv := read; modifyEnv _ := pure ()

private def modOf? (e : Env) c := (e.getModuleIdxFor? c).bind (e.header.moduleNames[·]?)
private def isInitM (s : NS) (e : Env) c := (modOf? e c).any s.contains
private def pU {α : Type} [BEq α] (a : Array α) (x : α) := if a.contains x then a else a.push x

private def collectImpClosure (e : Env) (k : Name) : NS := Id.run do
  let (ms, md) := (e.header.moduleNames, e.header.moduleData); let idx := ms.size.fold
    (init := ({} : HashMap Name Nat)) fun i _ m => m.insert ms[i]! i
  let mut (mods, stk) := (({} : NS), if idx.contains k then #[k] else #[]); while !stk.isEmpty do
    let m := stk.back!; stk := stk.pop; if mods.contains m then continue
    mods := mods.insert m; if let some i := idx[m]? then if h : i < md.size then
      for d in md[i].imports do if !mods.contains d.module then stk := stk.push d.module
  return mods

private def addCS (m : PCS) (ent : ScopedEnvExtension.Entry Compiler.CSimp.Entry) :=
  let e := (match ent with | .global x | .scoped _ x => x); let a := m[e.fromDeclName]?.getD #[]
  if a.any (·.thmName == e.thmName) then m else m.insert e.fromDeclName (a.push e)
private def modCS (e : Env) : PCS := e.header.moduleNames.size.fold (init := {}) fun i _ m =>
  (Compiler.CSimp.ext.ext.getModuleEntries e i).foldl addCS m
private def impKey (e : Env) (sp : List System.FilePath) (g := 0) : ImportStamp := let h := e.header
  (h.mainModule, h.moduleNames, h.moduleData.foldl (· + ·.constants.size) 0, sp, g)
private initialize baseCache : Mutex (Option (ImportStamp × NS × PCS)) ← Mutex.new none
private def getBase (e : Env) (sp : List System.FilePath) : IO (NS × PCS) := baseCache.atomically do
  let k := impKey e sp; if let some (ck, bd) ← get then if ck == k then return bd
  let bd := (collectImpClosure e `Init, modCS e); set (some (k, bd)); return bd

private abbrev PrivSt := List System.FilePath × Nat × Array (Nat × Env × PCS)
private initialize privCache : Mutex PrivSt ← Mutex.new ([], 0, #[])
private def syncPriv : AtomicT PrivSt IO PrivSt := do
  if (← searchPathRef.get).isEmpty then (findSysroot >>= initSearchPath : IO Unit)
  let (sp, (cSp, g, ps)) := (← searchPathRef.get, ← get); if cSp == sp then return (sp, g, ps)
  let r := (sp, g + if ps.isEmpty then 0 else 1, #[]); set r; return r
private def loadPriv (pe : Env) (m : Name) := privCache.atomically do
  -- Bounded `<= 2`-slot private `Environment` cache (prevents dual-arch X64/Arm64 OOM thrashing).
  let (sp, g, ps) ← syncPriv
  if let some s := ps.find? (·.2.1.header.moduleNames.contains m) then return some s
  let add (a : Array Import) n := if a.any (·.module == n) then a else a.push ⟨n, true, true, false⟩
  let base := (ps.back?.elim pe (·.2.1)).header.imports.foldl (fun a i =>
    if ps.isEmpty && i.isMeta then a else add a i.module) #[]
  let ld ms := try some <$> importModules ms {} (loadExts := false) (level := .private)
    catch _ => pure none
  let e? ← if base.isEmpty then pure none else ld (add base m)
  let some env ← if e?.isSome then pure e? else ld #[⟨m, true, true, false⟩] | return none
  let s := (g + 1, (env, modCS env)); set (sp, g + 1, if e?.isSome && !ps.isEmpty then
    ps.pop.push s else if ps.size < 2 then ps.push s else ps[1]?.elim #[s] (#[·, s])); return some s

private def privMod? (c : Name) : Option Name := match Lean.privatePrefix? c with
  | some (.num p 0) => go p | _ => none where go
  | .str p s => if p == privateHeader then some (.mkSimple s) else (go p).map (.str · s) | _ => none
private def isPart : CInfo → Bool | .defnInfo v => v.safety == .partial | _ => false
private def isStub k (e : Env) c (ci : CInfo) := ci.isAxiom && getOriginalConstKind? e c == some k
private def isOp (e : Env) c (ci : CInfo) :=
  (ci matches .opaqueInfo _) || getOriginalConstKind? e c == some .opaque
private def isPureIS (s : NS) (e : Env) (cfg : Std3Config) c := cfg.allowInitRuntime &&
  !isImpureInitDecl% c && (modOf? e c).any fun m => s.contains m && isPureInitStubModule% m

private def resolveN (cfg : Std3Config) (e : Env) (iI : NS) (ps : Array (Nat × Env × PCS)) eI c :=
  let fP i (p : Env × PCS) := (p.1.checked.get.find? c).map ((i, p.1, p.1.checked.get, p.2, ·))
  if eI > 0 then pure (ps, ps.findSome? fun (g, p) => if g == eI then fP eI p else none) else do
  let addP i p := if ps.any (·.1 == i) then ps else ps.push (i, p)
  let ce := e.checked.get; if let some ci := ce.find? c then
    if ((isStub .defn e c ci && !isPureIS iI e cfg c) || isStub .thm e c ci) && !isInitM iI e c
      then if let some m := modOf? e c then if let some (i, p) ← loadPriv e m then
        return (addP i p, some ((fP i p).getD (0, e, ce, {}, ci)))
    return (ps, some (0, e, ce, {}, ci))
  ((privMod? c).filter e.header.moduleNames.contains).elim (pure (ps, none)) fun m =>
    return match ← loadPriv e m with | some (i, p) => (addP i p, fP i p) | _ => (ps, none)

private def isTrOp (s : NS) (e : Env) (wf : Bool) c (ci : CInfo) := !ci.isUnsafe &&
  (getImplementedBy? e c).isNone && isTrustedOpaqueName% s.contains (modOf? e) wf
    (e.contains (c ++ `_unsafe_rec)) (isExtern e c) c
private def isTrInitIB (iI : NS) (pe : Env) (ce : KEnv) (cfg : Std3Config) c imp (ci : CInfo) :=
  cfg.allowInitRuntime && !ci.isUnsafe && !isOp pe c ci && !isImpureInitDecl% c && isInitM iI pe c
  && Id.run do
  let mut (cur, sn) := (imp, ({} : NS).insert c); for _ in [:32] do
    let some cCi := ce.find? cur | return false
    if sn.contains cur || !isInitM iI pe cur || isImpureInitDecl% cur ||
      (isOp pe cur cCi && !isTrOp iI pe false cur cCi) then return false
    match getImplementedBy? pe cur with | some n => sn := sn.insert cur; cur := n | _ => return true
  return false

private def addFVs (lc : LocalContext) (o : Array String) (e : Expr) := (collectFVars {} e).fvarIds
  |>.foldl (fun a f => pU a ((lc.find? f).elim s!"<fvar {f.name}>" (s!"{·.userName} ({f.name})"))) o
private def peelLams : Nat → Expr → Option Expr
  | 0, e => some e | k + 1, .lam _ _ b _ => peelLams k b | _, _ => none
private def isCtorIdxImpl (pe : Env) (ce : KEnv) (c imp : Name) (ci : CInfo) := Id.run do
  let (.str ind "ctorIdx", .defnInfo cv) := (c, ci) | return false
  let (some (.inductInfo iv), some (.defnInfo iv2)) := (ce.find? ind, ce.find? imp) | return false
  let (gM, lp) := (pe.getModuleIdxFor?, iv.levelParams)
  let (mI, p, n, k) := (gM ind, iv.numParams, iv.numIndices, iv.numCtors); let ar := p + n + 1
  let some cB := peelLams ar cv.value | return false
  let some (.app (.app (.const tf [_]) indTy) (.bvar 0)) := peelLams ar iv2.value | return false
  let (fn, as, al) := (cB.getAppFn, cB.getAppArgs, ar + 1)
  return imp == .str c "_impl" && !iv.isUnsafe && k != 1 && cv.safety == .safe && !isExtern pe c &&
    isProtected pe c && isProtected pe imp && gM c == mI && gM imp == mI && cv.levelParams == lp &&
    fn == .const (mkCasesOnName ind) (Level.one :: lp.map Level.param) && as.size == al + k &&
    as[ar]! == .bvar 0 && (List.range p).all (fun i => as[i]! == .bvar (n + p - i)) &&
    (List.range n).all (fun j => as[p + 1 + j]! == .bvar (n - j)) && (List.range k).all (fun i =>
      (iv.ctors[i]?.bind ce.find?).any fun
        | .ctorInfo v => peelLams v.numFields as[al + i]! == some (.lit (.natVal i)) | _ => false)
    && !isExtern pe imp && (getImplementedBy? pe imp).isNone && iv2.levelParams == lp &&
    iv2.type == cv.type && iv2.safety == .unsafe && iv2.hints == .opaque && tf == ``getObjTagNat &&
    indTy.getAppFn.constName? == some ind

private def isExtraImpl (iI : NS) (pe : Env) (ce : KEnv) (cfg : Std3Config) c imp (ci : CInfo) :=
  isCtorIdxImpl pe ce c imp ci || (cfg.allowInitRuntime && !ci.isUnsafe && !isExtern pe c &&
  !isOp pe c ci && !isExtern pe imp && (getImplementedBy? pe imp).isNone &&
  match classifySpecialImpl% iI.contains (modOf? pe) c imp, ce.find? imp with
  | 1, _ => true | 2, some v => !v.isUnsafe
  | 3, some (.defnInfo v) => v.levelParams == ci.levelParams && v.type == ci.type | _, _ => false)

private def fKO (o : Options) (x : Kernel.Exception) : BaseIO String := (x.toMessageData o).toString
private def hasULP (lp : List Name) (e : Expr) :=
  e.hasLevelParam && (collectLevelParams {} e).params.any (!lp.contains ·)
private def chkKVO (o : Options) (e : Env) (x : Expr) (exp? : Option Expr := none) (tg := "")
    (mm := "type is not defeq to expected type") : BaseIO (Option Expr × Option String) := do
  match Kernel.check e {} x with
  | .error ex => return (none, some s!"{tg}{← fKO o ex}")
  | .ok kt => match exp?.map fun ep => Kernel.check e {} ep |>.bind fun _ =>
      Kernel.isDefEq e {} kt ep with
    | none => return (some kt, none) | some (.error ex) => return (some kt, some (← fKO o ex))
    | some (.ok ok) => return (some kt, if ok then none else some mm)

def importStamp? (e : Environment) : IO (Option ImportStamp) := do
  let pe := e.setExporting false; let (iS, eS, cS) := (implementedByAttr.ext.getState pe,
    externAttr.ext.getState pe, CSimp.ext.ext.getState pe)
  if iS.1.length + iS.2.size + eS.1.length + eS.2.size + cS.newEntries.length != 0 || ![0, 1024,
    1025].contains pe.header.trustLevel || !cS.stateStack.all (·.state.map.map₂.isEmpty) then
    return none else let (sp, g, _) ← privCache.atomically syncPriv; return some (impKey pe sp g)

private def irCalls (b : IR.FnBody) : Array Name := Id.run do
  let mut (s, o) := (#[b], (#[] : Array Name)); while !s.isEmpty do match s.back! with
    | .vdecl _ _ (.fap f _) n | .vdecl _ _ (.pap f _) n => s := s.pop.push n; o := pU o f
    | .jdecl _ _ v n => s := (s.pop.push n).push v
    | .case _ _ _ as => s := as.foldl (·.push ·.body) s.pop
    | .vdecl _ _ _ n | .set _ _ _ n | .setTag _ _ n | .uset _ _ _ n | .sset _ _ _ _ _ n
    | .inc _ _ _ _ n | .dec _ _ _ _ n | .del _ n => s := s.pop.push n | _ => s := s.pop
  return o

private initialize locCache : Mutex (Option (ImportStamp ×
  HashMap Name (List Name × Expr × Option Expr × Option String))) ← Mutex.new none
private def chkDeclsK (pe : Env) (ds : Array (Name × CInfo)) (chkC : Bool) := show CoreM _ from do
  if chkC then
    let lm := ds.foldl (init := ({} : HashMap Name CInfo)) fun m (c, ci) =>
      if ci matches .inductInfo _ | .ctorInfo _ | .recInfo _ then m else m.insert c ci
    let mut (cl, cyc?) : HashMap Name UInt8 × Option Name := ({}, none)
    for (r, _) in lm do if cl[r]?.isNone && cyc?.isNone then
      let mut stk := #[(r, false)]; while !stk.isEmpty && cyc?.isNone do
        let (n, dn) := stk.back!; stk := stk.pop
        if dn then cl := cl.insert n 2 else if cl[n]? == some 1 then cyc? := some n
        else if cl[n]?.isNone then
          cl := cl.insert n 1; stk := stk.push (n, true); let ci := lm[n]!
          let f d (s : Array _) := if lm.contains d && cl[d]? != some 2 then s.push (d,false) else s
          let s1 := ci.type.foldConsts stk f; stk := (ci.value? true).elim s1 (·.foldConsts s1 f)
    if let some cyc := cyc? then return some s!"cyclic local declaration: {cyc}"
  let (ce, o, ik?) := (pe.checked.get, ← getOptions, ← if chkC then importStamp? pe else pure none)
  let sn c (v : CInfo) := (v.levelParams, v.type, v.value? true, toString <$> IR.findEnvDecl pe c)
  let prev ← match ik? with | none => pure {} | some ik => locCache.atomically do
    return match ← get with | some (k, m) => if k == ik && m.fold (fun b c e =>
      b && (ce.find? c).map (sn c) == some e) true then m else {} | _ => {}
  let badE lp (e : Expr) := e.hasFVar || e.hasMVar || e.hasLevelMVar || hasULP lp e
  let todo := ds.filter fun (c, ci) => !ci.isUnsafe && !isPart ci && prev[c]? != some (sn c ci)
  let tks ← (#[0, 1].mapM fun s => BaseIO.asTask do
    for (c, u) in todo, j in [:todo.size] do if j % 2 == s then
      if u.levelParams.eraseDups.length != u.levelParams.length || badE u.levelParams u.type then
        return some s!"invalid level params or non-closed type in {c}"
      match Kernel.check pe {} u.type |>.bind (Kernel.whnf pe {}) with
      | .error ex => return some s!"{c} type invalid: {← fKO o ex}"
      | .ok (.sort l) =>
        if (u matches .thmInfo _) && l.normalize != .zero then return some s!"theorem {c} not Prop"
      | .ok _ => return some s!"{c} type is not a Sort"
      if let some v := u.value? true then
        if badE u.levelParams v then return some s!"non-closed value in {c}"
        if let (_, some e) ← chkKVO o pe v (some u.type) s!"{c}: " s!"{c} type mismatch" then
          return some e
    return none : BaseIO _)
  for tk in tks do if let some err := tk.get then return some err
  if chkC then for (c, u) in todo do
    Core.checkSystem "assert_std3"; if let (.defnInfo dv, some _) := (u, IR.findEnvDecl pe c) then
      if dv.safety == .safe && !(← withoutModifyingEnv do
        let s := closedTermCacheExt.getState pe; setEnv (closedTermCacheExt.setState pe {})
        for e in s.revExprs.reverse do if let some n := s.map.find? e then
          if !c.isPrefixOf n then modifyEnv (cacheClosedTermName · e n)
        try Lean.compileDecl (.defnDecl dv) false; let e1 ← getEnv
            let mut (stk, vis, ok) := (#[c], ({} : NS), true); while !stk.isEmpty && ok do
              let f := stk.back!; stk := stk.pop; if vis.contains f then continue
              vis := vis.insert f; let d0? := IR.findEnvDecl pe f
              if d0?.map toString != (IR.findEnvDecl e1 f).map toString then ok := false
              else if let some (.fdecl _ _ _ b _) := d0? then for cal in irCalls b do
                if (pe.find? cal).isNone && !vis.contains cal && (c.isPrefixOf cal ||
                    (cal.toString.splitOn s!"._at_.{c}.").length > 1) then stk := stk.push cal
            pure ok
        catch _ => pure false) then return some s!"@[csimp] / compiled IR mismatch in {c}"
  match ik? with | none => return none | some k => locCache.atomically do
    set (some (k, todo.foldl (fun m (c, v) => m.insert c (sn c v)) prev)); return none

private def irOwn (e : KEnv) : Name → Name
  | n@(.str p _) | n@(.num p _) => if (e.find? n).isSome then n else irOwn e p | n => n
private partial def compExpr (dI : Nat) (g : IO.Ref (HashMap (Nat × Expr) Bool))
    (l : IO.Ref (HashMap Expr (NS × HashSet FVarId))) (e : Expr) : MetaM (NS × HashSet FVarId) := do
  let e := e.consumeMData.headBeta.consumeMData; if e matches .lit _ | .sort _ then return ({}, {})
  let (gM, lM) := (← g.get, ← l.get); if let some r := (e.constName?.bind fun n => gM[(dI, e)]?.map
    fun k => (if k then ({} : NS).insert n else {}, {})) <|> lM[e]? then return r
  let (go, ck) := (compExpr dI g l, fun (m : MetaM Bool) => try m catch _ => pure false)
  let mrg (a b : NS × HashSet FVarId) := (b.1.fold (·.insert ·) a.1, b.2.fold (·.insert ·) a.2)
  let pR (ev : Env) i (s : Expr) := let s := s.headBeta; (s.getAppFn.constName?.bind ev.find?).bind
    fun | .ctorInfo v => s.getAppArgs[v.numParams + i]? | _ => none
  let fA (xs : Array Expr) := xs.foldlM (init := ({}, {})) fun a x => mrg a <$> go x
  let er ← ck do let t ← inferType e; return t.isSort || (← isProp t) || (← isTypeFormerType t)
  let r ← if er then pure ({}, {}) else match e with
    | .const n _ => pure (({} : NS).insert n, {}) | .proj _ i s => go <| (pR (← getEnv) i s).getD s
    | .fvar i => pure ({}, ({} : HashSet FVarId).insert i)
    | .lam n t b bi => withLocalDecl n bi t fun f => do
      let r ← fA (if ← ck (isProp t) then #[] else t.getAppArgs)
      let (c, fv) ← go (b.instantiate1 f); pure (mrg r (c, fv.erase f.fvarId!))
    | .letE n t v b _ => withLetDecl n t v fun f => do
      let (c, fv) ← go (b.instantiate1 f); if !fv.contains f.fvarId! then pure (c, fv)
      else mrg (c, fv.erase f.fvarId!) <$> go v
    | .app .. => do
      let (f, as, ev) := (e.getAppFn, e.getAppArgs, ← getEnv)
      if let some e' := (f.constName?.bind ev.getProjectionFnInfo?).bind fun pi =>
          (as[pi.numParams]?.bind (pR ev pi.i)).map (mkAppN · as[pi.numParams + 1:]) then go e'
      else do let q? := if as.size < 6 then none else match f with
                | .const ``Eq.rec _ | .const ``Eq.ndrec _ => some 3 | .const ``Eq.recOn _
                | .const ``Eq.ndrecOn _ | .const ``Eq.casesOn _ => some 5 | _ => none
              fA (q?.elim (#[f] ++ as) (fun k => #[as[k]!] ++ as[6:])) | _ => pure ({}, {})
  (if e.isConst then g.modify (·.insert (dI, e) !er) else l.modify (·.insert e r)); return r
private def compConsts (dI : Nat) (gC : IO.Ref (HashMap (Nat × Expr) Bool)) (e : Env)
    (dv : DefinitionVal) : CoreM (Array Name) := withoutModifyingEnv do
  setEnv (e.setExporting false); return (← (compExpr dI gC (← IO.mkRef {}) dv.value).run').1.toArray

private def okInitIR (c : Std3Config) (iI : NS) (e : Env) (ce : KEnv) (skP : Bool) n :=
  c.allowInitRuntime && isInitM iI e n && ((skP && isPanicLeaf% n) || (!isImpureInitDecl% n &&
  !isPanicLeaf% n && (#[``Array.getInternalBorrowed, ``Array.get!InternalBorrowed,
    ``Array.ugetBorrowed].contains n || (n != ``unsafeCast && (modOf? e n).any (fun m =>
    isPureInitStubModule% m || #[`Init.GetElem, `Init.WF, `Init.Coe, `Init.SizeOf,
      `Init.Classical].contains m) && (ce.find? n).any fun ci => !isPart ci &&
    !(ci.isUnsafe && isExtern e n) && let (op, dS) := (isOp e n ci, isStub .defn e n ci)
    !(ci.isAxiom && !op && !dS) && (!op || isTrOp iI e true n ci) && (!dS || isPureIS iI e c n)))))
private def checkIRRoots (cfg : Std3Config) (pe : Env) (iI : NS) (ps : Array (Nat × Env × PCS))
    (c0 : Array (Name × Name × Name)) (rs : Array (Nat × Env × KEnv × Name)) := show CoreM _ from do
  let (peC, gC) := (pe.checked.get, ← IO.mkRef ({} : HashMap (Nat × Expr) Bool))
  let mut (cs, ccM) := (c0, ({} : HashMap (Nat × Name) (Array Name)))
  let isAux : Name → Bool | .str _ s => s.startsWith "_closed_" || s.startsWith "_lam_" | _ => false
  for (i, cE, cC, o) in rs do
    let isPS := isPartialPanicSiteName% iI.contains (modOf? cE); let hC n := (cC.find? n).isSome
    let isPI n := isInitM iI cE n || (i > 0 && isInitM iI pe n)
    let okI n := okInitIR cfg iI cE cC (isPS o) n || (i > 0 && okInitIR cfg iI pe peC (isPS o) n)
    let mut (stk, iV, cnd) : Array _ × NS × Array _ := (#[o], {}, #[]); while !stk.isEmpty do
      let f := stk.back!; stk := stk.pop; if iV.contains f then continue
      iV := iV.insert f; match IR.findEnvDecl cE f with
      | some (.fdecl _ _ _ b _) => for cal in irCalls b do
          let noAt := (cal.toString.splitOn "._at_.").length == 1
          let t? := if hC cal then some cal else match cal with
            | .str b "_redArg" | .str b "_boxed" => if b != o && !o.isPrefixOf b && (hC b ||
                (noAt && (privatePrefix? b).isSome && !isPI b && !isAux b)) then some b else none
            | _ => if !noAt || isAux cal || o.isPrefixOf cal then none else if isPI cal then
                (if isImpureInitDecl% cal || isPanicLeaf% cal then some cal else none)
              else if (privatePrefix? cal).isSome then some cal
              else let w := irOwn cC cal; if isPI w then some w else none
          match t? with | some t => if !okI t then cnd := cnd.push (t, cal, `ir_baked_override)
                        | none => if !iV.contains cal then stk := stk.push cal
      | some (.extern _ _ _ _) =>
        let own := irOwn cC f; if f != o && !okI own then cnd := cnd.push (own, f, `ir_baked_extern)
      | none => if f != o then cs := pU cs (o, f, `ir_baked_override)
    if cnd.isEmpty then continue
    let mut (cV, cS, qI) : NS × Array Name × Nat := (({} : NS).insert o, #[o], 0)
    let fD u j (e : Env) := e.checked.get.find? u >>= fun | .defnInfo d => some (j,e,d) | _ => none
    for (t, cal, tag) in cnd do
      while !cV.contains t && qI < cS.size do
        let u := cS[qI]!; qI := qI + 1; if let some (dI, dE, dv) := fD u i cE <|>
            if i == 0 then ps.findSome? (fun (g, p) => fD u g p.1) else none then
          let ds ← match ccM[(dI, u)]? with | some a => pure a | none => do
            let a ← compConsts dI gC dE dv; ccM := ccM.insert (dI, u) a; pure a
          for d in ds ++ dv.all.toArray do if !cV.contains d then
            cV := cV.insert d; if !isInitM iI cE d then cS := cS.push d
      unless cV.contains t || (cfg.allowInitRuntime && ((t == ``getObjTagNat && cV.any
        (· matches .str _ "ctorIdx" | .str _ "casesOn")) || ((isPanicLeaf% t ||
        t == ``mkPanicMessageWithDecl) && cV.any isPS))) || (match t with
        | .str b "_impl" | .str b "_override" => getImplementedBy? cE b == some t &&
            cV.contains b && (cC.find? b).any (isExtraImpl iI cE cC cfg b t ·) | _ => false) do
        cs := pU cs (o, cal, tag)
  return cs

private def scanClosure (roots : Array Name) (cfg : Std3Config) (vI : Vis := {}) :=
  withoutExporting <| Core.withCurrHeartbeats <| withTheReader Core.Context
    (fun c => {c with maxHeartbeats := max c.maxHeartbeats 2000000000}) <| show CoreM _ from do
  let (pe, (sp, _, p)) := ((← getEnv).setExporting false, ← (privCache.atomically syncPriv : IO _))
  let (iI, modC) ← getBase pe sp; let mut ps := p; let al := cfg.allowInitRuntime
  let (csE, csM) := (CSimp.ext.ext.getState pe, (CSimp.ext.getState pe).map)
  let locC := csE.stateStack.foldl (init := csE.newEntries.foldl addCS {}) fun m fr =>
    fr.state.map.map₂.foldl (init := m) fun a _ e => addCS a (.global e)
  let mut vis : Vis := roots.foldl (init := vI) fun s r =>
    if isMarkedMeta pe r || (privatePrefix? r).isSome then s.erase (0, r) else s
  let mut (axs, nI, locs, stk, irs) : NS × Array (Nat × Name) × Array (Name × CInfo) ×
    Array (Nat × Name) × Array (Nat × Env × KEnv × Name) := ({}, #[], #[], roots.map (0, ·), #[])
  let mut (mis, met, uns, opq, ext, ib, cs) : Array Name × Array Name × Array Name × Array Name ×
    Array Name × Array (Name × Name) × Array (Name × Name × Name) := (#[],#[],#[],#[],#[],#[],#[])
  let recI (a : Array (Nat × Name)) i n :=
    if (i > 0 || (pe.getModuleIdxFor? n).isSome) && !vI.contains (i, n) then a.push (i, n) else a
  while !stk.isEmpty do
    let (eI, c) := stk.back!; stk := stk.pop; if vis.contains (eI, c) then continue
    Core.checkSystem "assert_std3"; if vis.size > 4000000 then throwError "std3: >4M nodes"
    vis := vis.insert (eI, c); nI := recI nI eI c
    let (ps', res?) ← resolveN cfg pe iI ps eI c; ps := ps'; match res? with
    | none => mis := pU mis c; if isMarkedMeta pe c ||
        (ps.any fun (g, p) => g == eI && isMarkedMeta p.1 c) then met := pU met c
    | some (cI, cE, cC, cCS, ci) =>
      if cI != eI && vis.contains (cI, c) && !roots.contains c then continue
      if cI != eI then vis := vis.insert (cI, c); nI := recI nI cI c
      if cI == 0 && (pe.getModuleIdxFor? c).isNone then locs := locs.push (c, ci)
      if !isInitM iI cE c && (IR.findEnvDecl cE c).isSome then irs := irs.push (cI, cE, cC, c)
      let (op, dS, tS) := (isOp cE c ci, isStub .defn cE c ci, isStub .thm cE c ci)
      if roots.contains c || op || dS || tS then let r := ((collectAxiomsCore c : ReaderT _ Id _)
        |>.run (if (pe.find? c).isSome then pe else cE)).run; axs := r.axioms.foldl (·.insert ·) axs
      if isMarkedMeta cE c && !isTrustedMetaName% (modOf? cE) (roots.contains c) ci.isUnsafe
          (ci.type == .const ``Lean.Syntax []) c then met := pU met c
      let gIB := getImplementedBy? cE c; if ci.isUnsafe then uns := pU uns c
      if ci.isAxiom && !op && !dS && !tS then axs := axs.insert c
      if isPart ci || (op && !(al && isTrOp iI cE true c ci)) || (dS && !isPureIS iI cE cfg c) ||
          (tS && (isImpureInitDecl% c || !isInitM iI cE c)) || (!op && !dS && !tS &&
          isImpureInitDecl% c && !isExtern cE c && gIB.isNone) then opq := pU opq c
      if let some imp := gIB then if !(isTrInitIB iI cE cC cfg c imp ci ||
          isExtraImpl iI cE cC cfg c imp ci) then ib := pU ib (c, imp)
      if isExtern cE c && !(al && !ci.isUnsafe && !isImpureInitDecl% c && isInitM iI cE c &&
          (!op || isTrOp iI cE false c ci)) then ext := pU ext c
      let csH := #[modC, cCS, locC].foldl (init := (csM.find? c).elim #[] (#[·])) fun h m =>
        (m[c]?.getD #[]).foldl (fun a p => if a.any (·.thmName == p.thmName) then a else a.push p) h
      let pK (s : Array (Nat × Name)) i d := if vis.contains (i, d) then s else s.push (i, d)
      let idx n := if cI > 0 && (cC.find? n).isNone then 0 else cI
      for e in csH do
        let (tI, dI) := (idx e.thmName, idx e.toDeclName)
        if !(al && isInitM iI cE c && !isImpureInitDecl% e.toDeclName && isInitM iI (if tI == 0
          then pe else cE) e.thmName && isInitM iI (if dI == 0 then pe else cE) e.toDeclName) then
            cs := pU cs (c, e.toDeclName, e.thmName)
        stk := pK (pK stk tI e.thmName) dI e.toDeclName
      let skP := al && isPartialPanicSiteName% iI.contains (modOf? cE) c; let sT :=
        ci.type.foldConsts stk (fun d s => pK s cI d); stk := (ci.value? true).elim sT
        (·.foldConsts sT fun d s => if skP && isPanicLeaf% d then s else pK s cI d)
      stk := (match ci with
        | .defnInfo v => v.all | .recInfo v => v.all | .inductInfo v => v.all ++ v.ctors
        | .ctorInfo v => [v.induct] | _ => []).foldl (pK · cI ·) stk
  let (cs', kE?) := (← checkIRRoots cfg pe iI ps cs irs, ← chkDeclsK pe locs true)
  let axA := axs.toArray.qsort Name.lt; return ((⟨axA, axA.filter (!allowedStd3Axioms%.contains ·),
    uns, ext, met, opq, mis, ib, cs', #[], #[], false, false, false, kE?⟩ : Std3Report), nI)

private def mkReport (r : Std3Report) (fv : Array String) (hM hLM hLP : Bool) kE? := Id.run do
  let (tc, tr) := (" in transitive closure", " declaration in transitive closure: ")
  let mut v := if fv.isEmpty then #[] else
    #[s!"local hypothesis / section variable (FVar): {", ".intercalate fv.toList}"]
  for (b, m) in #[(hM, "unresolved expression metavariable (MVar)"),
    (hLM, "unresolved universe level metavariable (LevelMVar)"),
    (hLP, "unbound universe level parameter (Level.param)")] do if b then v := v.push m
  for (xs, p) in #[(r.missingDecls, "unknown / unchecked constant: "),
    (r.disallowedAxioms, "disallowed axiom outside std3: "), (r.unsafeDecls, "unsafe" ++ tr),
    (r.metaDecls, "meta" ++ tr), (r.opaqueOrStubDecls, "partial / opaque / unexposed" ++ tr),
    (r.externDecls, "@[extern]" ++ tr)] do v := xs.foldl (fun a x => a.push s!"{p}{x}") v
  for (c, i) in r.implementedByDecls do v := v.push s!"@[implemented_by {i}] override{tc}: {c}"
  for (c, d, t) in r.csimpDecls do v := v.push s!"@[csimp] override {c} -> {d} (via {t}){tc}"
  let vs := kE?.elim v (v.push s!"kernel type-check failed: {·}")
  { r with fvarNames := fv, hasMVar := hM, hasLevelMVar := hLM, hasLevelParam := hLP
           kernelError? := kE?, violations := vs }

private def trustRep? (e : Env) : CoreM (Option Std3Report) := do
  let err? := if debug.skipKernelTC.get (← getOptions) then some "debug.skipKernelTC enabled" else
    if ![0, 1024, 1025].contains e.header.trustLevel then some "unexpected trustLevel" else none
  return err?.map fun s => { kernelError? := some s, violations := #[s!"kernel trust failed: {s}"] }
private def chkRep {m} [Monad m] [MonadError m] (l : String) (r : Std3Report) : m Unit :=
  unless r.isOk do throwError "{r.formatErrors l}"
private def auditExprCore (h : Expr) (e? : Option Expr := none) (cfg : Std3Config := {})
    (vI : Vis := {}) : MetaM (Std3Report × Array (Nat × Name)) := do
  let pe := (← getEnv).setExporting false; if let some r ← trustRep? pe then return (r, #[])
  let (h, e?, lc) := (← instantiateMVars h, ← e?.mapM instantiateMVars, ← getLCtx)
  let eT? ← try some <$> (inferType h >>= instantiateMVars) catch _ => pure none
  let fv := #[some h, eT?, e?].foldl (fun a o => o.elim a (addFVs lc a)) #[]
  let anyF f := f h || eT?.any f || e?.any f
  let (hM, hLM, hLP) := (anyF (·.hasMVar), anyF (·.hasLevelMVar), anyF (·.hasLevelParam))
  let (kT?, kE?) ← if fv.isEmpty && !(hM || hLM || hLP) then chkKVO (← getOptions) pe h e?
    else pure (none, none)
  let (sc, nI) ← scanClosure
    (#[eT?, kT?, e?].foldl (· ++ ·.elim #[] Expr.getUsedConstants) h.getUsedConstants) cfg vI
  return (mkReport sc fv hM hLM (hLP || kT?.any (·.hasLevelParam)) (kE? <|> sc.kernelError?), nI)
def auditExprStd3 (h : Expr) (e? := none) (c : Std3Config := {}) := (·.1) <$> auditExprCore h e? c
def ensureStd3Closed h (c : Std3Config := {}) := auditExprStd3 h none c >>= chkRep "expression"
def ensureStd3ClosedOfType (h e : Expr) (c : Std3Config := {}) : MetaM Unit := do
  chkRep "typed expression" (← auditExprStd3 h (some e) c)

private initialize impCache : Mutex (Option (ImportStamp × Std3Config × Vis)) ← Mutex.new none
private def updImp (k? : Option ImportStamp) (c : Std3Config)
    (a : Array (Nat × Name) := #[]) : IO Vis := k?.elim (pure {}) fun k => impCache.atomically do
    let b := match ← get with | some (k0, c0, v) => if k0 == k && c0 == c then v else {} | _ => {}
    if a.isEmpty then return b else let m := a.foldl (·.insert ·) b; set (some (k, c, m)); return m

structure Std3Session where private mk ::
  private cfg : Std3Config := {}
  private stamp : Option ImportStamp := none
  private seen : Vis := {} deriving Inhabited
def ensureStd3ClosedOfTypeIn (s : Std3Session) (h e : Expr) (c : Std3Config := {}) :
    MetaM Std3Session := do
  let k? ← importStamp? (← getEnv)
  let ini ← if !s.seen.isEmpty && s.cfg == c && s.stamp == k? then pure s.seen else updImp k? c
  let (r, a) ← auditExprCore h (some e) c ini; chkRep "typed expression" r
  let j? ← if k?.isSome then importStamp? (← getEnv) else pure none
  let sn ← if a.isEmpty && j? == k? then pure ini else updImp j? c a
  return { cfg := c, stamp := j?, seen := if j?.isSome then sn else {} }
private def auditDeclCore (d : Name) (c : Std3Config := {}) (vI : Vis := {}) := show CoreM _ from do
  let pe := (← getEnv).setExporting false; if let some r ← trustRep? pe then return (r, #[])
  let some ci := pe.checked.get.find? d | return (
    { missingDecls := #[d], violations := #[s!"unknown declaration: {d}"] }, #[])
  let has (f : Expr → Bool) := f ci.type || (ci.value? true).any f; let (hF, hM, hLM, hLP) :=
    (has (·.hasFVar), has (·.hasMVar), has (·.hasLevelMVar), has (hasULP ci.levelParams))
  let kE? ← if !hF && !hM && !hLM && !hLP && (pe.getModuleIdxFor? d).isSome then
    chkDeclsK pe #[(d, ci)] false else pure none
  let (sc, nI) ← scanClosure #[d] c vI; return (mkReport sc
    (if hF then #["<fvar in declaration>"] else #[]) hM hLM hLP (kE? <|> sc.kernelError?), nI)
def auditDeclStd3 (d : Name) (c : Std3Config := {}) := (·.1) <$> auditDeclCore d c
def checkDeclStd3 (d : Name) (c : Std3Config := {}) : CoreM Unit := do
  let ik? ← importStamp? (← getEnv); let (r, add) ← auditDeclCore d c (← updImp ik? c)
  chkRep s!"declaration `{d}`" r; if !add.isEmpty && ik?.isSome then discard <| updImp ik? c add

end
end LeanQbe.T.Native.Std3Guard
