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

local macro "allowedStd3Axioms%" : term => `(#[``propext,``Classical.choice,``Quot.sound])
local macro "isPureInitStubModule%" : term => `(fun (m : Name) => let p := m.toString.startsWith
  #[`Init.Prelude,`Init.Core,`Init.WFComputable,`Init.WFExtrinsicFix,`Init.Control.Basic,
    `Init.Control.Id,`Init.Control.Option,`Init.Control.Except,`Init.Control.State,
    `Init.Control.Reader].contains m||p "Init.Data."||p "Init.Grind."||p "Init.Control.Lawful")
local macro "isImpureInitDecl%" : term => `(fun (c : Name) => #[``dbgTrace,``dbgSleep,``panicCore,
  ``dbgStackTrace,``dbgTraceVal,``dbgTraceIfShared,``withIsExclusive,``withIsExclusiveUnsafe,
  ``Lean.Order.fix].contains c || #[`ShareCommon,`IO,`ST,`EIO,`BaseIO,`Task].contains c.getRoot)
local macro "isPanicLeaf%" : term =>
  `(#[``panicCore,``panic,``panicWithPos,``panicWithPosWithDecl].contains)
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
    (#[`gimmickId,`gimmick,`gimmickInv].contains c && m? c == some `Kraken.Tactics)))
local macro "isTrustedOpaqueName%" : term => `(fun (iI : Name → Bool) (m? : Name → Option Name)
    (wf uR ext : Bool) (c : Name) => let p m d := ((Name.mkSimple "_private" ++ m).num 0) ++ d
  let (wfM, itM) := (`Init.WFExtrinsicFix, `Init.Data.Iterators.Basic); (wf && !ext && m? c == some
    wfM && iI wfM && #[p wfM `WellFounded.opaqueFix, p wfM `WellFounded.opaqueFix₂,
    ``WellFounded.opaqueFix₃].contains c) || (!uR && if !ext then (c==`Kraken.unresolvedLabel &&
    m? c==some `Kraken.Layout) || (c==``Lean.opaqueId&&(m? c).any iI) || (c==p itM
    `Std.Internal.idOpaque&&m? c==some itM&&iI itM) else (m? c).any fun m => iI m && ((m==
    `Init.Prelude && #[``mixHash,``mixHash32,``String.hash,``System.Platform.getNumBits].contains c)
    || (m==`Init.Data.ByteArray.Basic&&c==``ByteArray.hash) || (m==`Init.Data.String.Bootstrap &&
    #[`String.Internal,`Substring.Raw.Internal,`String.Pos.Raw.Internal].contains
    (match (c : Name) with | .str q _ | .num q _ => q | _ => .anonymous)))))
local macro "classifySpecialImpl%" : term => `(fun (iI : Name → Bool) (m? : Name → Option Name) c
    (imp : Name) => let p m d := ((Name.mkSimple "_private" ++ m).num 0) ++ d
  let (wM, lM, bP) := (`Init.WFExtrinsicFix,`Init.Data.List.Attach,`Std.Tactic.BVDecide)
  let bvT := #[`var,`const,`extract,`bin,`un,`append,`replicate,`shiftLeft,`shiftRight,`casesOn,
    `arithShiftRight].map (bP++`BVExpr++·) ++ #[`literal,`const,`not,`gate,`ite,`casesOn].map
    (bP++`BVLogicalExpr++·); let inM m := #[c, imp].all (m? · == some m); if c == ``List.attachWith
    && imp == p lM `List.attachWithImpl && iI lM && inM lM then 1 else if iI wM && inM wM &&
    #[(``WellFounded.extrinsicFix, p wM `WellFounded.opaqueFix), (``WellFounded.extrinsicFix₂, p wM
    `WellFounded.opaqueFix₂), (``WellFounded.extrinsicFix₃, ``WellFounded.opaqueFix₃)].contains
    (c, imp) then 2 else if bvT.contains c && imp == Name.str c "_override" &&
    inM (bP ++ `Bitblast.BVExpr.Basic) then (3 : UInt8) else 0)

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
    Array Name := #[]) (implementedByDecls : Array (Name × Name) := #[]) (csimpDecls : Array (Name ×
    Name × Name) := #[]) (fvarNames violations : Array String := #[]) (hasMVar hasLevelMVar
    hasLevelParam : Bool := false) (kernelError? : Option String := none) deriving Repr, Inhabited
def Std3Report.isOk (r : Std3Report) : Bool := r.violations.isEmpty
def Std3Report.formatErrors (l : String) (r : Std3Report) : String := r.violations.foldl
  (init := s!"std3 guard failed for {l} ({r.violations.size} violation(s)):") (· ++ "\n  - " ++ ·)

abbrev ImportStamp := Name × Array Name × Nat × List System.FilePath × Nat
private abbrev Env := Environment
private abbrev KEnv := Kernel.Environment
private abbrev NS := HashSet Name
private abbrev CInfo := ConstantInfo
private abbrev PCS := HashMap Name (Array Lean.Compiler.CSimp.Entry)
private abbrev PS := Array (Nat × Env × PCS)
private abbrev Vis := HashSet (Nat × Name)
private def modOf? (e : Env) c := (e.getModuleIdxFor? c).bind (e.header.moduleNames[·]?)
private def isInitM (s : NS) (e : Env) c := (modOf? e c).any s.contains
private def pU {α : Type} [BEq α] (a : Array α) (x : α) := if a.contains x then a else a.push x
private def addCS (m : PCS) (ent : ScopedEnvExtension.Entry Compiler.CSimp.Entry) :=
  let e := match ent with | .global x | .scoped _ x => x; let a := m[e.fromDeclName]?.getD #[]
  if a.any (·.thmName == e.thmName) then m else m.insert e.fromDeclName (a.push e)
private def modCS (e : Env) : PCS := e.header.moduleNames.size.fold (init := {}) fun i _ m =>
  (Compiler.CSimp.ext.ext.getModuleEntries e i).foldl addCS m
private def impKey (e : Env) (sp : List System.FilePath) (g := 0) : ImportStamp := let h := e.header
  (h.mainModule, h.moduleNames, h.moduleData.foldl (· + ·.constants.size) 0, sp, g)
private initialize baseCache : Mutex (Option (ImportStamp × NS × PCS)) ← Mutex.new none
private def getBase (e : Env) (sp : List System.FilePath) : IO (NS × PCS) := baseCache.atomically do
  let k := impKey e sp; if let some (ck, bd) ← get then if ck == k then return bd
  let mut (s, q) := (({} : NS), if (e.getModuleIdx? `Init).isSome then #[`Init] else #[])
  while !q.isEmpty do
    let m := q.back!; q := q.pop; if s.contains m then continue else s := s.insert m
    if let some d := (e.getModuleIdx? m).bind (e.header.moduleData[·]?) then
      for imp in d.imports do if !s.contains imp.module then q := q.push imp.module
  let bd := (s, modCS e); set (some (k, bd)); return bd
private initialize privCache : Mutex (List System.FilePath × Nat × PS) ← Mutex.new ([], 0, #[])
private def syncPriv := show AtomicT (List System.FilePath × Nat × PS) IO _ from do
  if (← searchPathRef.get).isEmpty then initSearchPath (← findSysroot)
  let (sp, (cSp, g, ps)) := (← searchPathRef.get, ← get); if cSp == sp then return (sp, g, ps)
  let r := (sp, g + if ps.isEmpty then 0 else 1, #[]); set r; return r
private def getPriv (pe : Env) (ps0 : PS) (m : Name) := do
  let fM (ps : PS) := ps.find? fun (x : Nat × Env × PCS) => (x.2.1.getModuleIdx? m).isSome
  if let some s := fM ps0 then return (ps0, some s)
  let s? ← privCache.atomically do -- Bounded `<= 2`-slot private `Env` cache (avoids OOM).
    let (sp, g, ps) ← syncPriv; if let some s := fM ps then return some s
    let add (a : Array Import) n := if a.any (·.module == n) then a else a.push ⟨n,true,true,false⟩
    let b := (ps.back?.elim pe (·.2.1)).header.imports.foldl (fun a (i : Import) => if ps.isEmpty
      && i.isMeta then a else add a i.module) #[]
    let ld x := try
      let e0 ← importModules x {} (level := .private); let me := Match.Extension.extension
      let mee := me.toEnvExtension; let ms := mee.getState (asyncMode := .sync) e0
      let mst ← me.addImportedFn ms.importedEntries { env := e0, opts := {} }
      pure <| some <| mee.setState (asyncMode:=.sync) (log:=.unlogged) e0 { ms with state := mst }
      catch _ => pure none
    let e? ← if b.isEmpty then pure none else ld (add b m)
    let some env ← e?.elim (ld #[⟨m, true, true, false⟩]) (pure ∘ some) | return none
    let s := (g+1, (env, modCS env)); set (sp, g+1, if e?.isSome && !ps.isEmpty then ps.pop.push s
      else if ps.size < 2 then ps.push s else ps[1]?.elim #[s] (#[·, s])); return some s
  return s?.elim (ps0, none) fun s => (if ps0.any (·.1 == s.1) then ps0 else ps0.push s, some s)

private def privMod? (c : Name) : Option Name := (privatePrefix? c).bind fun
  | .num p 0 => go p | _ => none where go : Name → Option Name
  | .str p s => if p==privateHeader then some (.mkSimple s) else (go p).map (.str · s) | _ => none
private def isPart : CInfo → Bool | .defnInfo v => v.safety == .partial | _ => false
private def isOp e c (i : CInfo) :=
  (i matches .opaqueInfo _) || getOriginalConstKind? e c == some .opaque
private def isPureIS (s : NS) (e : Env) (cfg : Std3Config) c := cfg.allowInitRuntime &&
  !isImpureInitDecl% c && (modOf? e c).any fun m => s.contains m && isPureInitStubModule% m
private def resolveN (e : Env) (iI : NS) (ps : PS) eI c :=
  let fP i (p : Env × PCS) := (p.1.checked.get.find? c).map ((i, p.1, p.1.checked.get, p.2, ·))
  if eI > 0 then pure (ps, ps.findSome? fun (g, p) => if g == eI then fP eI p else none) else do
  let ce := e.checked.get; if let some ci := ce.find? c then
    if !isInitM iI e c && ci.isAxiom &&
        getOriginalConstKind? e c != some (ConstantKind.ofConstantInfo ci) then
      if let some m := modOf? e c then if let (ps', some (i, p)) ← getPriv e ps m then
        return (ps', some ((fP i p).getD (0, e, ce, {}, ci)))
    return (ps, some (0, e, ce, {}, ci))
  ((privMod? c).filter (e.getModuleIdx? · |>.isSome)).elim (pure (ps, none)) fun m =>
    (fun (ps', s?) => (ps', Option.bind s? fun (i, p) => fP i p)) <$> getPriv e ps m

private def isTrOp (s : NS) (e : Env) wf c (ci : CInfo) := !ci.isUnsafe && (getImplementedBy? e
  c).isNone && isTrustedOpaqueName% s.contains (modOf? e) wf (e.contains (c++`_unsafe_rec))
  (isExtern e c) c
private def isTrInitIB (iI : NS) (pe : Env) (ce : KEnv) (cfg : Std3Config) c imp (ci : CInfo) :=
  cfg.allowInitRuntime && !ci.isUnsafe && !isOp pe c ci && !isImpureInitDecl% c && isInitM iI pe c
  && go 32 imp (({} : NS).insert c) where go : Nat → Name → NS → Bool
  | 0, _, _ => false | k+1, cur, sn => (ce.find? cur).any fun cCi => !sn.contains cur &&
    isInitM iI pe cur && !isImpureInitDecl% cur && (!isOp pe cur cCi || isTrOp iI pe false cur cCi)
    && (getImplementedBy? pe cur).elim true (go k · (sn.insert cur))
private def peelLams : Nat → Expr → Option Expr
  | 0, e => some e | k + 1, .lam _ _ b _ => peelLams k b | _, _ => none
private def isCtorIdxImpl (pe : Env) (ce : KEnv) (c imp : Name) (ci : CInfo) := Id.run do
  let (.str ind "ctorIdx", .defnInfo cv) := (c, ci) | return false
  let (some (.inductInfo iv), some (.defnInfo iv2)) := (ce.find? ind, ce.find? imp) | return false
  let (gM, lp, mI, p, n, k) := (pe.getModuleIdxFor?, iv.levelParams, pe.getModuleIdxFor? ind,
    iv.numParams, iv.numIndices, iv.numCtors); let ar := p + n + 1
  let some cB := peelLams ar cv.value | return false
  let some (.app (.app (.const tf [_]) indTy) (.bvar 0)) := peelLams ar iv2.value | return false
  let as := cB.getAppArgs; imp == .str c "_impl" && !iv.isUnsafe && k != 1 && cv.safety == .safe &&
    !isExtern pe c && isProtected pe c && isProtected pe imp && gM c == mI && gM imp == mI &&
    cv.levelParams == lp && cB.getAppFn == .const (mkCasesOnName ind) (Level.one :: lp.map
      Level.param) && as.size == ar+1+k && as[ar]! == .bvar 0 && (List.range p).all (fun i =>
      as[i]! == .bvar (n + p - i)) && (List.range n).all (fun j => as[p+1+j]! == .bvar (n - j)) &&
    (List.range k).all (fun i => (iv.ctors[i]?.bind ce.find?).any fun
      | .ctorInfo v => peelLams v.numFields as[ar+1+i]! == some (.lit (.natVal i)) | _ => false) &&
    !isExtern pe imp && (getImplementedBy? pe imp).isNone && iv2.levelParams == lp && iv2.type ==
    cv.type && iv2.safety == .unsafe && iv2.hints == .opaque && tf == ``getObjTagNat &&
    indTy.getAppFn.constName? == some ind
private def isExtraImpl (iI : NS) (pe : Env) (ce : KEnv) (cfg : Std3Config) c imp (ci : CInfo) :=
  isCtorIdxImpl pe ce c imp ci || (cfg.allowInitRuntime && !ci.isUnsafe && !isExtern pe c &&
  !isOp pe c ci && !isExtern pe imp && (getImplementedBy? pe imp).isNone &&
  match classifySpecialImpl% iI.contains (modOf? pe) c imp, ce.find? imp with
  | 1, _ => true | 2, some v => !v.isUnsafe
  | 3, some (.defnInfo v) => v.levelParams == ci.levelParams && v.type == ci.type | _, _ => false)

private def hasULP (lp : List Name) (e : Expr) := e.hasLevelParam &&
  (collectLevelParams {} e).params.any (!lp.contains ·)
private def chkKVO o (e : Env) x (exp? : Option Expr := none) (tg := "") (cE := true)
    (mm := "type is not defeq to expected type") := match Kernel.check e {} x with
  | .error ex => (fun s => (none, some s!"{tg}{s}")) <$> (ex.toMessageData o).toString
  | .ok kt => match exp?.map fun ep => (if cE then Kernel.check e {} ep *> Kernel.isDefEq e {} kt ep
      else Kernel.isDefEq e {} kt ep) with
    | none => pure (some kt, none) | some (.ok ok) => pure (some kt, if ok then none else some mm)
    | some (.error ex) => (some kt, some ·) <$> (ex.toMessageData o).toString
def importStamp? (e : Environment) : IO (Option ImportStamp) := do
  let pe := e.setExporting false; let (iS, eS, cS) := (implementedByAttr.ext.getState pe,
    externAttr.ext.getState pe, CSimp.ext.ext.getState pe)
  let hI {α} (m : PHashMap Name α) := m.foldl (fun b n _ => b||(pe.getModuleIdxFor? n).isSome) false
  let bL := pe.checked.get.constants.map₂.foldl (init := false) (fun b n _ =>
    b || (isUnsafeRecName? n).isSome) || hI (LCNF.baseExt.getState pe) ||
    hI (LCNF.monoExt.getState pe) || hI (LCNF.impureSigExt.getState pe) ||
    (IR.getDecls pe).any fun d => (pe.getModuleIdxFor? d.name).isSome
  if bL || iS.1.length + iS.2.size + eS.1.length + eS.2.size + cS.newEntries.length != 0 ||
    ![0, 1024, 1025].contains pe.header.trustLevel || !cS.stateStack.all (·.state.map.map₂.isEmpty)
  then return none else let (sp, g, _) ← privCache.atomically syncPriv; return some (impKey pe sp g)
private def impToIRTy? : Expr → Option IR.IRType
  | .const n [] => #[(``Float,.float),(``Float32,.float32),(``UInt8,.uint8),(``UInt16,.uint16),
      (``UInt32,.uint32),(``UInt64,.uint64),(``USize,.usize),(``lcErased,.erased),(`obj,.object),
      (`tobj,.tobject),(`tagged,.tagged),(``lcVoid,.void)].find? (·.1 == n) |>.map (·.2)
  | _ => none
private def sigOk (s0 : LCNF.Signature .impure) (xs : Array IR.Param) (rty : IR.IRType) :=
  impToIRTy? s0.type == some rty && s0.params.size == xs.size && (List.range xs.size).all fun k =>
    impToIRTy? s0.params[k]!.type == some xs[k]!.ty && s0.params[k]!.borrow == xs[k]!.borrow
private def lcnfEq (d0 d1 : LCNF.Decl .pure) := d0.levelParams == d1.levelParams &&
  match d0.value, d1.value with
  | .code c0, .code c1 => (LCNF.AlphaEqv.withParams d0.params d1.params
      (LCNF.AlphaEqv.eqv c0 c1)).run {} | .extern e0, .extern e1 => e0 == e1 | _, _ => false
private def hasLcnfExt (e : Env) c := (LCNF.getDeclCore? e LCNF.baseExt c).isSome ||
  (LCNF.getDeclCore? e LCNF.monoExt c).isSome || (LCNF.getSigCore? e LCNF.impureSigExt c).isSome
private partial def lcnfConsts : LCNF.Code .pure → Array Name → Array Name
  | .let d k, a => lcnfConsts k (match d.value with | .const n _ _ => a.push n | _ => a)
  | .fun d k, a | .jp d k, a => lcnfConsts k (lcnfConsts d.value a)
  | .cases cs, a => cs.alts.foldl (fun r alt => lcnfConsts alt.getCode r) a | _, a => a
private def irCalls (b : IR.FnBody) : Array Name := Id.run do
  let mut (s, o) := (#[b], (#[] : Array Name)); while !s.isEmpty do match s.back! with
    | .vdecl _ _ (.fap f _) n | .vdecl _ _ (.pap f _) n => s := s.pop.push n; o := pU o f
    | .jdecl _ _ v n => s := s.pop.push n |>.push v | .case _ _ _ a =>
      s := a.foldl (·.push ·.body) s.pop | .vdecl _ _ _ n | .set _ _ _ n | .setTag _ _ n
    | .uset _ _ _ n | .sset _ _ _ _ _ n | .inc _ _ _ _ n | .dec _ _ _ _ n | .del _ n =>
      s := s.pop.push n | _ => s := s.pop
  return o

private def irOwn (e : KEnv) : Name → Name
  | n@(.str p _) | n@(.num p _) => if (e.find? n).isSome then n else irOwn e p | n => n
private def afterLastAt (n : Name) : Name := (go n []).getD n where
  go : Name → List (Sum String Nat) → Option Name
  | .anonymous, _ => none | .str _ "_at_", a => some (a.foldl (init := .anonymous) fun r =>
      fun | .inl s => .str r s | .inr k => .num r k)
  | .str p s, a => go p (.inl s :: a) | .num p k, a => go p (.inr k :: a)
private def isOwnAux (e : Env) (c n : Name) : Bool := n == c ||
  ((e.find? n).isNone && (c.isPrefixOf n || (n.toString.splitOn s!"._at_.{c}.").length > 1))
private def clrSpec (hyd : Bool) (e : Env) : CoreM Env := do
  let hs := #[`Lean.classExtension,`Lean.structureExt,`Lean.externAttr,`Lean.Compiler.inlineAttrs,
    `Lean.Compiler.implementedByAttr,`Lean.Compiler.LCNF.trivialStructureInfoExt,
    `Lean.Compiler.LCNF.impureTrivialStructureInfoExt,`reducibilityCore,`reducibilityExtra]
  (← persistentEnvExtensionsRef.get).foldlM (init := e) fun acc x => do
    let nm := privateToUserName x.name; let isS := nm == `Lean.Compiler.LCNF.Specialize.specCacheExt
    if !isS && !(hyd && hs.contains nm) then pure acc else
      let xee := x.toEnvExtension; let xs := xee.getState (asyncMode := .sync) acc
      let xes := if hyd && isS then xs.importedEntries.map fun _ => #[] else xs.importedEntries
      let xst ← x.addImportedFn xes { env := acc, opts := {} }
      pure <| xee.setState (asyncMode := .sync) (log := .unlogged) acc ⟨xes, xst⟩
private def chkRecompIR (sE e1 : Env) (c : Name) (isImp isOpq : Bool)
    (getIR : Name → Option IR.Decl) : Bool := Id.run do
  let mut (stk, vis) := (#[c], ({} : NS)); while !stk.isEmpty do
    let f := stk.back!; stk := stk.pop; if vis.contains f then continue else vis := vis.insert f
    let d0? := IR.findEnvDecl sE f; if d0?.map toString != (getIR f).map toString then return false
    if let some (.fdecl _ _ _ b _) := d0? then for cal in irCalls b do
      if (sE.find? cal).isNone && !vis.contains cal && isOwnAux sE c cal then stk := stk.push cal
  let mut (cS, cV) := (vis.toArray.push (c ++ `_redArg), ({} : NS)); while !cS.isEmpty do
    let f := cS.back!; cS := cS.pop; if cV.contains f then continue else cV := cV.insert f
    for ext in #[LCNF.baseExt, LCNF.monoExt] do if let some d0 :=
        (if isImp then LCNF.getDeclCore? sE ext f else (ext.getState sE).find? f) then
      if (isOpq && f == c && d0.inlineAttr?.isSome) || !((ext.getState e1).find? f).any (lcnfEq d0)
        then return false
      if let .code cd := d0.value then for n in lcnfConsts cd #[] do
        if (sE.find? n).isNone && !cV.contains n && (if isImp then isOwnAux sE c n else
          (sE.getModuleIdxFor? n).isNone) then cS := cS.push n
    if (if isImp then LCNF.getSigCore? sE LCNF.impureSigExt f else
        (LCNF.impureSigExt.getState sE).find? f).any (fun s0 => !(getIR f).any (fun
          | .fdecl _ xs r _ _ => sigOk s0 xs r | _ => false)) then return false
  return true
private def runLcnf (doIR : Bool) (c : Name) : CoreM (Array IR.Decl) := LCNF.CompilerM.run do
  let runP (iP oP : LCNF.Purity) (ps : Array LCNF.Pass) (ds : Array (LCNF.Decl iP)) :
      LCNF.CompilerM (Array (LCNF.Decl oP)) := do
    let st ← ps.foldlM (init := (⟨iP, ds⟩ : (p : LCNF.Purity) × Array (LCNF.Decl p))) fun s p =>
      (⟨_, ·⟩) <$> LCNF.withPhase p.phase (s.1.withAssertPurity p.phase.toPurity (p.run <| · ▸ s.2))
    return st.1.withAssertPurity oP (· ▸ st.2)
  let m := LCNF.builtinPassManager; let mut out : Array IR.Decl := #[]
  for scc in ← LCNF.splitScc (← runP .pure .pure (m.basePasses ++ m.monoPasses)
      (LCNF.markRecDecls #[← LCNF.toDecl c])) do
    let ch ← LCNF.withPhase .impure do IR.toIR (← runP .impure .impure m.impurePasses
      (← runP .pure .impure m.monoPassesNoLambda scc))
    out := out ++ ch; if doIR then LCNF.withPhase .impure do discard <| IR.compile ch
  return out
private def chkImpTrOp (pe cE : Env) (cI : Nat) (c : Name) : CoreM Bool := do
  let some mI := cE.getModuleIdxFor? c | return false
  if cI > 0 && #[LCNF.baseExt, LCNF.monoExt].any (fun e => (LCNF.getDeclCore? pe e c).any fun d =>
      d.inlineAttr?.isSome || !(d.value matches .extern { entries := [.opaque] })) then return false
  let stI {α β σ} [Inhabited σ] (ext : PersistentEnvExtension α β σ) (nm : α → Name) (e : Env) :=
    let (ee, i) := (ext.toEnvExtension, mI.toNat); let s := ee.getState (asyncMode := .sync) e
    if h : i < s.importedEntries.size then ee.setState (asyncMode := .sync) (log := .unlogged) e
      { s with importedEntries := s.importedEntries.set i (s.importedEntries[i].filter
        fun x => !isOwnAux cE c (nm x)) } else e
  let e0 ← clrSpec true <| stI LCNF.impureSigExt (·.name) <| stI LCNF.monoExt (·.name) <|
    stI LCNF.baseExt (·.name) <| LCNF.impureExt.setState (LCNF.auxDeclCacheExt.toEnvExtension
      |>.setState (closedTermCacheExt.setState cE {}) ([], {})) {}
  withoutModifyingEnv <| withOptions (fun _ => {}) do setEnv e0; try
    let (irDs, e1) := (← runLcnf false c, ← getEnv)
    let irM : HashMap _ _ := irDs.foldl (init := {}) fun m d => m.insert d.name d
    return (cI == 0 || (LCNF.getSigCore? pe LCNF.impureSigExt c).all (fun s0 => irM[c]?.any
      (fun | .fdecl _ xs r _ _ => sigOk s0 xs r | _ => false))) && chkRecompIR cE e1 c true true
      (irM[·]?) catch _ => return false
private def chkDeclsK (pe : Env) (ds : Array (Name × CInfo)) (chkC : Bool) := show CoreM _ from do
  let peC := pe.checked.get; let isImpN n := (pe.getModuleIdxFor? n).isSome ||
    ((pe.find? n).isNone && (pe.getModuleIdxFor? (irOwn peC (afterLastAt n))).isSome)
  if chkC then
    let lm := ds.foldl (init := ({} : HashMap Name CInfo)) fun m (c, v) =>
      if v matches .inductInfo _ | .ctorInfo _ | .recInfo _ then m else m.insert c v
    let mut cl : HashMap Name UInt8 := {}; for (r, _) in lm do if cl[r]?.isNone then
      let mut stk := #[(r, false)]; while !stk.isEmpty do
        let (n, dn) := stk.back!; stk := stk.pop; if dn then cl := cl.insert n 2
        else if cl[n]? == some 1 then return some s!"cyclic local declaration: {n}"
        else if cl[n]?.isNone then
          cl := cl.insert n 1; stk := stk.push (n, true); let ci := lm[n]!
          let f d (s : Array _) := if lm.contains d && cl[d]? != some 2 then s.push (d,false) else s
          let t := ci.type.foldConsts stk f; stk := (ci.value? true).elim t (·.foldConsts t f)
  let (o, badE) := (← getOptions, fun lp (e : Expr) => e.hasFVar || e.hasMVar || e.hasLevelMVar ||
    hasULP lp e); let todo := ds.filter fun (_, v) => !v.isUnsafe && !isPart v
  let idx ← Mutex.new (0 : Nat); let tks ← (Array.range (min todo.size 12)).mapM fun _ =>
    (BaseIO.asTask do
      let mut e? : Option String := none; while e?.isNone do
        let j ← idx.atomically do let k ← get; set (k + 1); pure k
        let some (c, u) := todo[j]? | break
        let lp := u.levelParams; e? ← if lp.eraseDups != lp || badE lp u.type then pure (some
          s!"bad level/type in {c}") else match Kernel.check pe {} u.type >>= Kernel.whnf pe {} with
          | .error ex => pure (some s!"{c}: {← (ex.toMessageData o).toString}")
          | .ok (.sort l) => if (u matches .thmInfo _) && l.normalize != .zero then pure (some
              s!"theorem {c} not Prop") else if let some v := u.value? true then (if badE lp v then
              pure (some s!"non-closed value in {c}") else (·.2) <$> chkKVO o pe v u.type s!"{c}: "
                false s!"{c} type mismatch") else pure none
          | .ok _ => pure (some s!"{c} type is not a Sort")
      return e? : BaseIO _)
  for tk in tks do if let some err := tk.get then return some err
  let isCtorT n := (match n with | .str b "_impl" => some b | _ => none).any fun b =>
    getImplementedBy? pe b == some n && (peC.find? b).any (isCtorIdxImpl pe peC b n)
  let okU (kO : Bool) n (u : CInfo) := !isExtern pe n && (getImplementedBy? pe n).isNone &&
    (match u with | .defnInfo v => v.safety == .safe || (v.safety == .unsafe && isCtorT n)
                  | .opaqueInfo ov => kO && !ov.isUnsafe | _ => false)
  let dsSet := ds.foldl (init := ({} : NS)) fun s (n, _) => s.insert n; let mut seenR : NS := {}
  if chkC then for (c, u) in ds do if !seenR.contains c then
    seenR := seenR.insert c; Core.checkSystem "assert_std3"
    if (IR.findEnvDecl pe c).isSome && okU true c u && !(← withoutModifyingEnv do
        let okF kO n ci := okU kO n ci && (IR.findEnvDecl pe n matches some (.fdecl ..))
        let dropL kO n := isOwnAux pe c n || isImpN n || match pe.find? n with
          | some ci => !okF kO n ci | none => let o := irOwn peC (afterLastAt n)
            !dsSet.contains o || !(pe.find? o).any (okF kO o)
        let stL {α β} (x : PersistentEnvExtension α β (PHashMap Name α)) k e := x.modifyState e
          (·.foldl (init := {}) fun r m v => if dropL k m then r else r.insert m v)
        setEnv (← clrSpec false (LCNF.auxDeclCacheExt.toEnvExtension.setState (stL
          LCNF.impureSigExt true (stL LCNF.monoExt false (stL LCNF.baseExt false
            (closedTermCacheExt.setState pe {})))) ([], {})))
        for e in (closedTermCacheExt.getState pe).revExprs.reverse do
          if let some n := (closedTermCacheExt.getState pe).map.find? e then if !c.isPrefixOf n then
            modifyEnv (cacheClosedTermName · e n)
        try if ← LCNF.shouldGenerateCode c then match u with
              | .defnInfo dv => Lean.compileDecl (.defnDecl dv) false
              | .opaqueInfo ov => Lean.compileDecl (.opaqueDecl ov) false | _ => return false
            else if (u matches .defnInfo _) && isSparseCasesOn pe c then discard <| runLcnf true c
            else return false
            let e1 ← getEnv
            return chkRecompIR pe e1 c false (u matches .opaqueInfo _) (IR.findEnvDecl e1)
        catch _ => pure false) then return some s!"@[csimp] / IR mismatch in {c}"
  return none
private partial def compExpr (dI : Nat) (g : IO.Ref (HashMap (Nat × Expr) Bool))
    (l : IO.Ref (HashMap Expr (NS × HashSet FVarId))) (e : Expr) : MetaM (NS × HashSet FVarId) := do
  let e := e.consumeMData.headBeta.consumeMData; if e matches .lit _ | .sort _ | .forallE .. then
    return ({}, {})
  let (gM, lM) := (← g.get, ← l.get); if let some r := (e.constName?.bind fun n => gM[(dI, e)]?.map
    fun k => (if k then ({} : NS).insert n else {}, {})) <|> lM[e]? then return r
  let (go, ck) := (compExpr dI g l, fun (m : MetaM Bool) => try m catch _ => pure false)
  let mS {α} [BEq α] [Hashable α] (a b : HashSet α) := if a.size < b.size then
    a.fold (·.insert ·) b else b.fold (·.insert ·) a
  let (mrg, fA) := (fun (a b : NS × HashSet FVarId) => (mS a.1 b.1, mS a.2 b.2), fun (xs : Array
    Expr) => xs.foldlM (init := ({}, {})) fun a x => (fun b => (mS a.1 b.1, mS a.2 b.2)) <$> go x)
  let pR (ev : Env) i (s : Expr) := let s := s.headBeta; (s.getAppFn.constName?.bind ev.find?).bind
    fun | .ctorInfo v => s.getAppArgs[v.numParams + i]? | _ => none
  let er ← ck do let t ← inferType e; return t.isSort || (← isProp t) || (← isTypeFormerType t)
  let r ← if er then pure ({}, {}) else match e with
    | .const n _ => pure (({} : NS).insert n, {}) | .proj _ i s => go <| (pR (← getEnv) i s).getD s
    | .lam n t b bi => withLocalDecl n bi t fun f => (go (b.instantiate1 f) >>= fun (c, fv) => do
      mrg (c, fv.erase f.fvarId!) <$> fA (if ← ck (isProp t) then #[] else t.getAppArgs))
    | .letE n t v b _ => withLetDecl n t v fun f => (go (b.instantiate1 f) >>= fun (c, fv) =>
      if fv.contains f.fvarId! then mrg (c, fv.erase f.fvarId!) <$> go v else pure (c, fv))
    | .app .. => do
      let (f, as, ev) := (e.getAppFn, e.getAppArgs, ← getEnv)
      if let some e' := (f.constName?.bind ev.getProjectionFnInfo?).bind fun pi =>
          (as[pi.numParams]?.bind (pR ev pi.i)).map (mkAppN · as[pi.numParams + 1:]) then go e'
      else fA <| (if as.size < 6 then none else if f.constName?.any #[``Eq.rec,``Eq.ndrec].contains
        then some 3 else if f.constName?.any #[``Eq.recOn,``Eq.ndrecOn,``Eq.casesOn].contains
        then some 5 else none).elim (#[f] ++ as) (fun k => #[as[k]!] ++ as[6:])
    | .fvar i => pure ({}, ({} : HashSet FVarId).insert i) | _ => pure ({}, {})
  (if e.isConst then g.modify (·.insert (dI, e) !er) else l.modify (·.insert e r)); return r

private def okInitIR (c : Std3Config) (iI : NS) (e : Env) (ce : KEnv) (skP : Bool) n :=
  c.allowInitRuntime && isInitM iI e n && ((skP && isPanicLeaf% n) || (!isImpureInitDecl% n &&
  !isPanicLeaf% n && (#[``Array.getInternalBorrowed,``Array.get!InternalBorrowed,
    ``Array.ugetBorrowed].contains n || (n != ``unsafeCast && (modOf? e n).any (fun m =>
  isPureInitStubModule% m||#[`Init.GetElem,`Init.WF,`Init.Coe,`Init.SizeOf,`Init.Classical].contains
  m) && (ce.find? n).any fun ci => !isPart ci && !(ci.isUnsafe && isExtern e n) &&
  let op := isOp e n ci; let dS := ci.isAxiom && getOriginalConstKind? e n == some .defn
  !(ci.isAxiom && !op && !dS) && (!op || isTrOp iI e true n ci) && (!dS || isPureIS iI e c n)))))
private def checkIRRoots (cfg : Std3Config) (pe : Env) (iI : NS) (ps : PS)
    (c0 : Array (Name × Name × Name)) (rs : Array (Nat × Env × KEnv × Name)) := show CoreM _ from do
  let (ctx, nw, peC) := ({(← readThe Core.Context) with maxHeartbeats:=0}, min ((rs.size+63)/64) 12,
    pe.checked.get); let sz := if nw == 0 then 0 else (rs.size + nw - 1) / nw
  let isAux : Name → Bool | .str _ s => s.startsWith "_closed_" || s.startsWith "_lam_" | _ => false
  let fD u j (e : Env) := e.checked.get.find? u >>= fun | .defnInfo d => some (j,e,d) | _ => none
  let runSl initC (sl : Array _) : CoreM (Array (Name × Name × Name)) := withoutModifyingEnv do
    let (gC, msR) := (← IO.mkRef {}, ← IO.mkRef ({} : HashMap Nat Meta.State))
    let mut (cs, ccM) := (initC, ({} : HashMap (Nat × Name) (Array Name))); for (i,cE,cC,o) in sl do
      let (isPS, hC) := (isPartialPanicSiteName% iI.contains (modOf? cE), (cC.find? · |>.isSome))
      let isPI n := isInitM iI cE n || (i > 0 && isInitM iI pe n)
      let okI n := okInitIR cfg iI cE cC (isPS o) n || (i > 0 && okInitIR cfg iI pe peC (isPS o) n)
      let mut (stk, iV, cnd) : Array _ × NS × Array _ := (#[o], {}, #[]); while !stk.isEmpty do
        let f := stk.back!; stk := stk.pop; if iV.contains f then continue
        iV := iV.insert f; match IR.findEnvDecl cE f with
        | some (.fdecl _ xs rty b _) =>
          if let some s0 := LCNF.getSigCore? cE LCNF.impureSigExt f then
            if !sigOk s0 xs rty then cs := pU cs (o, f, `lcnf_bad_sig)
          for cal in irCalls b do
            let t? := if hC cal then some cal else
              let noAt := (cal.toString.splitOn "._at_.").length == 1; match cal with
              | .str b "_redArg" | .str b "_boxed" => if b != o && !o.isPrefixOf b && (hC b ||
                  (noAt && (privatePrefix? b).isSome && !isPI b && !isAux b)) then some b else none
              | _ => if !noAt || isAux cal || o.isPrefixOf cal then none else if isPI cal then
                  (if isImpureInitDecl% cal || isPanicLeaf% cal then some cal else none) else if
                  (privatePrefix? cal).isSome then some cal else (some (irOwn cC cal)).filter isPI
            match t? with | some t => if !okI t then cnd := cnd.push (t, cal, `ir_baked_override)
                          | none => if !iV.contains cal then stk := stk.push cal
        | some (.extern ..) => let w := irOwn cC f; if f != o && !okI w then
            cnd := cnd.push (w, f, `ir_baked_extern)
        | none => if f != o then cs := pU cs (o, f, `ir_baked_override)
      if cnd.isEmpty then continue
      let mut (cV, cS, qI) : NS × Array Name × Nat := (({} : NS).insert o, #[o], 0)
      for (t, cal, tag) in cnd do
        while !cV.contains t && qI < cS.size do
          let u := cS[qI]!; qI := qI + 1; if let some (dI, dE, dv) := fD u i cE <|>
              if i == 0 then ps.findSome? (fun (g, p) => fD u g p.1) else none then
            let ds ← match ccM[(dI, u)]? with | some a => pure a | none => do
              setEnv (dE.setExporting false); let s0 := (← msR.get)[dI]?.getD {}
              let ((r,_), s1) ← Meta.MetaM.run (compExpr dI gC (← IO.mkRef {}) dv.value) {} s0
              msR.modify (·.insert dI s1); ccM := ccM.insert (dI, u) r.toArray; pure r.toArray
            for d in ds ++ dv.all.toArray do if !cV.contains d then
              cV := cV.insert d; if !isInitM iI cE d then cS := cS.push d
        unless cV.contains t || (cfg.allowInitRuntime && ((t == ``getObjTagNat && cV.any
          (· matches .str _ "ctorIdx" | .str _ "casesOn")) || ((isPanicLeaf% t ||
          t == ``mkPanicMessageWithDecl) && cV.any isPS))) || (match t with
          | .str b "_impl" | .str b "_override" => getImplementedBy? cE b == some t && cV.contains b
            && (cC.find? b).any (isExtraImpl iI cE cC cfg b t ·) | _ => false) do
          cs := pU cs (o, cal, tag)
    return cs
  if nw <= 1 then runSl c0 rs else ((Array.range nw).mapM fun k => BaseIO.asTask do
    ((runSl #[] (rs.extract (k*sz) (min rs.size ((k+1)*sz)))).toIO ctx { env := pe }).toBaseIO) >>=
    (·.foldlM (init := c0) fun cs tk => match tk.get with
      | .ok (a, _) => pure (a.foldl pU cs) | .error ex => throwError "{ex}")
private def axWalk (e : Env) (s : Name) (v0 a0 : NS) (u0 : Array Name) := Id.run do
  let ce := e.checked.get; let mut (v, q, a, u) := (v0, #[s], a0, u0); while !q.isEmpty do
    let d := q.back!; q := q.pop; if v.contains d then continue else v := v.insert d
    if let some ci := ce.find? d then
      if ci.isAxiom && (e.getModuleIdxFor? d).isSome &&
          getOriginalConstKind? e d != some (ConstantKind.ofConstantInfo ci) then u := pU u d
      else if ci.isAxiom then a := a.insert d
      let p x (r : Array Name) := if v.contains x then r else r.push x; let s1 := ci.type.foldConsts
        q p; let t := (ci.value? true).elim s1 (·.foldConsts s1 p)
      q := match ci with | .inductInfo iv => iv.ctors.foldl (fun r x => p x r) t | _ => t
  (v, a, u)
private def findEqDef? (e : Env) c := let p := c ++ `eq_def; if e.contains p then some p else
  (modOf? e c).bind fun m => let n := ((Name.mkSimple "_private" ++ m).num 0) ++ p
    if e.contains n then some n else none
private partial def hbAll (e0 : Expr) : Expr :=
  let e := e0.consumeMData; if e.isHeadBetaTarget then hbAll e.headBeta else e
private def chkPrfK (baseE curE : Env) (prf ty : Expr) : Option (Array Name) :=
  match Kernel.check curE {} prf with
  | .ok kt => if (Kernel.isDefEq curE {} kt ty).toOption != some true then none else Id.run do
      let (bC, cC) := (baseE.checked.get, curE.checked.get)
      let mut (v, q, out) : NS × Array Name × Array Name := ({}, prf.getUsedConstants, #[])
      while !q.isEmpty do
        let d := q.back!; q := q.pop; if v.contains d then continue else v := v.insert d
        if (bC.find? d).isSome then out := out.push d else
          let some ci := cC.find? d | return none
          if ci.isAxiom && !allowedStd3Axioms%.contains d then return none
          let p x (r : Array Name) := if v.contains x then r else r.push x
          let s1 := ci.type.foldConsts q p; q := (ci.value? true).elim s1 (·.foldConsts s1 p)
      return some out
  | _ => none
private partial def chkStructDec (env : Env) (rP : HashMap Name Nat) (oS sS : HashSet FVarId)
    (sC : Array (Name × Array FVarId)) (fuel : Nat) (e : Expr) : MetaM Bool :=
  if fuel == 0 then pure false else do
    let fuel := fuel - 1; let (e, isO) := (hbAll e, fun (a : Expr) => a.consumeMData.isFVar &&
      oS.contains a.consumeMData.fvarId!)
    let rec isSA : Nat → Expr → Bool
      | 0, _ => false | d + 1, a => match a.consumeMData with
        | .fvar f => sS.contains f | .proj _ _ s => isO s || isSA d s
        | x@(.app ..) => match x.getAppFn.consumeMData, x.getAppArgs with
          | .fvar f, _ => sS.contains f
          | .const cn _, as => if #[``Eq.rec,``Eq.ndrec].contains cn&&as.size==6 then isSA d as[3]!
            else if #[``Eq.recOn, ``Eq.ndrecOn].contains cn && as.size == 6 then isSA d as[5]!
            else if #[``cast, ``Eq.mp, ``Eq.mpr].contains cn && as.size == 4 then isSA d as[3]!
            else (env.find? cn).any fun ci => if let .ctorInfo v := ci then
              as.size == v.numParams + v.numFields && sC.any fun (sc, sf) => sc == cn &&
                sf.size == v.numFields && (List.range v.numFields).all fun k =>
                  as[v.numParams + k]!.consumeMData == .fvar sf[k]! else false
          | _, _ => false
        | _ => false
    let (isS, go) := (isSA 16, chkStructDec env rP oS sS sC fuel)
    let chkAlt (alt : Expr) (nF nB : Nat) (m : Bool) (cS? : Option Name) (ex : Array Expr) :=
      lambdaBoundedTelescope alt nB fun xs b0 => do
        let (s', fvs) := (List.range (min nF xs.size)).foldl (init := (sS, #[])) fun (s, a) k =>
          let fv := xs[k]!.fvarId!; (cond m (s.insert fv) s, a.push fv)
        let sC' := cS?.elim sC fun cn => if fvs.size == nF then sC.push (cn, fvs) else sC
        let rec peelE (k : Nat) (oM sM : HashSet FVarId) (cur : Expr) : MetaM Bool := do
          let c := hbAll cur; if h : k < ex.size then if let .lam n t b bi := c then
            return ← withLocalDecl n bi t fun f => peelE (k+1) (cond (isO ex[k]) (oM.insert
              f.fvarId!) oM) (cond (isS ex[k]) (sM.insert f.fvarId!) sM) (b.instantiate1 f)
          chkStructDec env rP oM sM sC' fuel c
        if xs.size == nB then peelE 0 oS s' b0 else chkStructDec env rP oS s' sC' fuel b0
    match e with
    | .const n _ => pure (!rP.contains n) | .proj _ _ s | .mdata _ s => go s
    | .lam n t b bi => withLocalDecl n bi t fun f => go (b.instantiate1 f)
    | .letE n t v b _ => (go v <&&> withLetDecl n t v fun f => chkStructDec env rP
        (cond (isO v) (oS.insert f.fvarId!) oS) (cond (isS v) (sS.insert f.fvarId!) sS) sC fuel
        (b.instantiate1 f))
    | .app .. => do
      let (fn, as) := (e.getAppFn.consumeMData, e.getAppArgs)
      let chkAs lo hi := (List.range (hi - lo)).allM fun i => go as[lo + i]!
      if let .const n us := fn then
        if let some p := rP[n]? then
          return (if h : p < as.size then isS as[p] else false) && (← as.allM go)
        if let some (.recInfo rv) := env.find? n then
          let (mj, aS) := (rv.getMajorIdx, rv.getFirstMinorIdx)
          if mj < as.size && aS + rv.numMinors <= as.size then
            if !(← chkAs 0 aS <&&> chkAs (aS + rv.numMinors) as.size) then return false
            let (m, sM, ex) := (isO as[mj]! || isS as[mj]!, isS as[mj]!, as[mj + 1:].toArray)
            let mIs ← forallBoundedTelescope rv.type (aS + rv.numMinors) fun rxs _ =>
              (Array.range rv.numMinors).mapM fun i => do
                forallTelescope (← inferType rxs[aS + i]!) fun mxs ret => pure <| match
                  (ret.getAppArgs.back?.bind (·.getAppFn.constName?)).bind env.find? with
                | some (.ctorInfo v) => (some v.name,v.numFields,mxs.size) | _ => (none,0,mxs.size)
            return ← (List.range rv.numMinors).allM fun i =>
              let (ct?, nF, nB) := mIs[i]!; chkAlt as[aS + i]! nF nB m (if sM then ct? else none) ex
        if #[``Eq.rec, ``Eq.ndrec, ``Eq.recOn, ``Eq.ndrecOn].contains n && as.size >= 6 then
          let mI := if n == ``Eq.rec || n == ``Eq.ndrec then 3 else 5
          return ← chkAs 0 mI <&&> chkAs (mI + 1) as.size <&&>
            chkAlt as[mI]! 0 0 false none as[6:].toArray
        if (← isMatcher n) || (← isMatcherLike n) || isSparseCasesOn env n ||
            isCasesOnRecursor env n then if let some (.defnInfo mv) := env.find? n then
          return ← go (mkAppN (mv.value.instantiateLevelParams mv.levelParams us) as)
      go fn <&&> as.allM go
    | _ => pure true
private def chkPackArg (fA : Expr) (myI tot : Nat) (vA : Array Expr) : Bool :=
  let pl (c : Expr) nm n i := let (f, a) := (c.getAppFn.consumeMData, c.getAppArgs)
    if f.constName? == some nm && a.size == n then some a[i]!.consumeMData else none
  let rec pInr : Nat → Expr → Option Expr
    | 0, c => some c | k + 1, c => (pl c ``PSum.inr 3 2).bind (pInr k)
  let rec pSig k (c : Expr) := if h : k + 1 < vA.size then let (f, a) := (c.getAppFn.consumeMData,
    c.getAppArgs); f.constName? == some ``PSigma.mk && a.size == 4 && a[2]!.consumeMData == vA[k] &&
      pSig (k + 1) a[3]!.consumeMData else if h2 : k < vA.size then c == vA[k] else false
  !vA.isEmpty && ((pInr myI fA.consumeMData).bind fun c0 =>
    if myI + 1 < tot then pl c0 ``PSum.inl 3 2 else some c0).any (pSig 0)
private partial def hasAnyFV (s : HashSet FVarId) (e : Expr) : Bool := e.hasFVar && match e with
  | .fvar f => s.contains f | .app f a => hasAnyFV s f || hasAnyFV s a
  | .mdata _ b | .proj _ _ b => hasAnyFV s b
  | .lam _ t b _ | .forallE _ t b _ => hasAnyFV s t || hasAnyFV s b
  | .letE _ t v b _ => hasAnyFV s t || hasAnyFV s v || hasAnyFV s b | _ => false
private def isErE (e : Expr) : MetaM Bool :=
  (inferType e >>= fun t => pure t.isSort <||> isProp t <||> isTypeFormerType t) <|> pure false
private def stepWfL (e : Expr) : Option Expr :=
  let e := e.consumeMData; if e.isHeadBetaTarget then some e.headBeta.consumeMData else match e with
  | .proj ``PSigma i s => let s := hbAll s; if s.getAppFn.constName? == some ``PSigma.mk &&
      s.getAppArgs.size == 4 then some s.getAppArgs[2 + i]!.consumeMData else none
  | .app .. => let (f, a) := (e.getAppFn.consumeMData, e.getAppArgs); match f.constName? with
    | some ``PSigma.casesOn => if a.size >= 5 then let m := hbAll a[3]!; if m.getAppFn.constName? ==
        some ``PSigma.mk && m.getAppArgs.size == 4 then some (mkAppN (mkApp2 a[4]! m.getAppArgs[2]!
          m.getAppArgs[3]!) a[5:]) else none else none
    | some ``PSum.casesOn => if a.size >= 6 then let m := hbAll a[3]!; let (mf, ma) :=
        (m.getAppFn.consumeMData, m.getAppArgs); if mf.constName? == some ``PSum.inl && ma.size == 3
        then some (mkAppN (mkApp a[4]! ma[2]!) a[6:]) else if mf.constName? == some ``PSum.inr &&
          ma.size == 3 then some (mkAppN (mkApp a[5]! ma[2]!) a[6:]) else none else none
    | _ => none
  | _ => none
private def stepWf1C (env : Env) (fS : HashSet FVarId) (e : Expr) : Option Expr := do
  let (f, a) := (e.getAppFn.consumeMData, e.getAppArgs); let cn ← f.constName?
  let is1C ind := (env.find? ind).bind fun ci => if let .inductInfo iv := ci then
    if iv.numCtors == 1 && !iv.isRec && iv.numIndices == 0 then some iv else none else none
  match env.find? cn, cn with
  | some (.recInfo rv), _ =>
    let ind := rv.getMajorInduct; let iv ← is1C ind; let mj := rv.getMajorIdx
    guard (rv.numMinors == 1 && mj < a.size && !hasAnyFV fS a[mj]!); let maj := hbAll a[mj]!
    let some (.ctorInfo cv) := (iv.ctors[0]?).bind env.find? | none
    return mkAppN (mkAppN a[rv.getFirstMinorIdx]! ((Array.range cv.numFields).map
      (Expr.proj ind · maj))) a[mj + 1:]
  | some (.defnInfo dv), .str ind _ => if isCasesOnRecursor env cn && (is1C ind).isSome then
      some (mkAppN (dv.value.instantiateLevelParams dv.levelParams f.constLevels!) a) else none
  | _, _ => none
private partial def wfEqS (env : Env) (fS : HashSet FVarId) (fuel : Nat) (l r : Expr) :
    MetaM Bool := if fuel == 0 then pure false else do
    let (fuel, l, r) := (fuel - 1, l.consumeMData, r.consumeMData)
    if (!hasAnyFV fS l && !hasAnyFV fS r) || ((← isErE l) && (← isErE r)) then return true
    let go := wfEqS env fS fuel
    if let some l' := stepWfL l <|> stepWf1C env fS l then return ← go l' r
    if r.isHeadBetaTarget then if let (.lam _ _ b _, a) := (r.getAppFn.consumeMData, r.getAppArgs)
      then if h : 0 < a.size then if !hasAnyFV fS a[0] then return ← go l (mkAppN (b.instantiate1
        a[0]) a[1:])
    if let some r' := stepWf1C env fS r then return ← go l r' else if l == r then return true
    match l, r with
    | .letE n t v1 b1 _, .letE _ _ v2 b2 _ => (go v1 v2 <&&> withLetDecl n t v1 fun fv =>
        go (b1.instantiate1 fv) (b2.instantiate1 fv))
    | .letE _ _ v1 b1 _, _ => go (b1.instantiate1 v1) r
    | _, .letE _ _ v2 b2 _ => if !hasAnyFV fS v2 then go l (b2.instantiate1 v2) else return false
    | .lam n t b1 bi, .lam _ _ b2 _ => (withLocalDecl n bi t fun f =>
        go (b1.instantiate1 f) (b2.instantiate1 f))
    | .proj t1 i1 s1, .proj t2 i2 s2 => if t1 == t2 && i1 == i2 then go s1 s2 else return false
    | .app .., .app .. => do
      let ((lf, la), (rf, ra)) := ((l.getAppFn.consumeMData, l.getAppArgs),
        (r.getAppFn.consumeMData, r.getAppArgs))
      if lf.constName? == some ``dite && rf.constName? == some ``ite && la.size == 5 &&
          ra.size == 5 then
        let chkB lb rb := if let .lam n t b bi := hbAll lb then
          withLocalDecl n bi t fun fv => go (b.instantiate1 fv) rb else pure false
        return ← ((List.range 3).allM (fun i => go la[i]! ra[i]!) <&&> chkB la[3]! ra[3]! <&&>
          chkB la[4]! ra[4]!)
      if lf == rf && la.size == ra.size then
        let isFR := lf.isFVar && fS.contains lf.fvarId!
        return ← (List.range la.size).allM fun i => go la[i]! ra[i]! <&&> (if isFR &&
          !hasAnyFV fS la[i]! && !hasAnyFV fS ra[i]! then withConfig ({ · with etaStruct := .none })
            (withTransparency .default (isDefEq la[i]! ra[i]!)) else pure true)
      if let (some ln, some rn) := (lf.constName?, rf.constName?) then
        let (lM, rM) := (← isMatcher ln, ← isMatcher rn)
        if (lM || isCasesOnRecursor env ln) && (rM || isCasesOnRecursor env rn) && (lM || rM) &&
            (← (if !rM then pure true else (·.any fun m => m.discrs.all (!hasAnyFV fS ·) &&
              m.remaining.all (!hasAnyFV fS ·)) <$> matchMatcherApp? r)) then
          let unf m nm (f : Expr) as e := if let (true, some (.defnInfo d)) := (m, env.find? nm)
            then mkAppN (d.value.instantiateLevelParams d.levelParams f.constLevels!) as else e
          return ← go (unf lM ln lf la l) (unf rM rn rf ra r)
      return false
    | _, _ => return false
private def chkURWF (env : Env) (c : Name) (dv uv : DefinitionVal) (wi : Elab.WF.EqnInfo) :
    MetaM (Option (Array Name)) := do
  let rec withR : List Name → Array (Name × Expr) →
      (Array (Name × Expr) → MetaM (Option (Array Name))) → MetaM (Option (Array Name))
    | [], a, k => k a | g :: rs, a, k => (env.find? g).elim (pure none) fun ci =>
        withLocalDeclD (`_fR ++ g) (ci.type.instantiateLevelParams ci.levelParams
          (dv.levelParams.map Level.param)) fun f => withR rs (a.push (g, f)) k
  withR dv.all #[] fun rFVs => do
    lambdaTelescope (uv.value.replace fun e => (e.constName?.bind isUnsafeRecName?).bind fun b =>
        (rFVs.find? (·.1 == b)).map (·.2)) fun xs rhs => do
      let (fS, us) := (rFVs.foldl (init := ({} : HashSet FVarId)) (·.insert ·.2.fvarId!),
        dv.levelParams.map Level.param)
      let unfFix (nm : Name) (d : DefinitionVal) (ys : Array Expr) :=
        let l0 := hbAll (mkAppN (d.value.instantiateLevelParams d.levelParams us) ys)
        match l0.getAppFn.consumeMData with
        | .const nr nrU => if env.getModuleIdxFor? nr == env.getModuleIdxFor? nm then
            (env.find? nr).elim l0 fun ci => if let .defnInfo nrv := ci then
              hbAll (mkAppN (nrv.value.instantiateLevelParams nrv.levelParams nrU) l0.getAppArgs)
            else l0 else l0 | _ => l0
      let lhs := unfFix c dv xs; let (fn, as) := (lhs.getAppFn.consumeMData, lhs.getAppArgs)
      let some (fM, fF, fA) := (match fn with
        | .const ``WellFounded.fix _ => if as.size==6 then some (as[1]!, as[4]!, as[5]!) else none
        | .const ``WellFounded.Nat.fix _ => if as.size==5 then some (as[1]!,as[3]!,as[4]!) else none
        | _ => none) | return none
      let .forallE _ fty _ _ ← inferType (mkApp fF fA) | return none
      let (some myI, nFix, ps0, vns0) := (dv.all.idxOf? c, wi.fixedParamPerms.numFixed,
        wi.fixedParamPerms.perms, wi.argsPacker.varNamess) | return none
      let pOk (p : Elab.FixedParamPerm) (vn : Array Name) := let fs := p.filterMap id
        vn.size > 0 && p.size == nFix + vn.size && fs.size == nFix &&
          (Array.range nFix).all fs.contains
      if dv.all.eraseDups != dv.all || ps0.size != dv.all.length || vns0.size != dv.all.length ||
          !(List.range dv.all.length).all (fun i => pOk ps0[i]! vns0[i]!) then return none
      let myP := ps0[myI]!; let (vA, fixAs) := (myP.pickVarying xs, myP.pickFixed xs)
      let vS := vA.foldl (init := ({} : HashSet FVarId)) (·.insert ·.fvarId!)
      if myP.size != xs.size || !chkPackArg fA myI dv.all.length vA ||
          !(List.range (as.size - 1)).all (fun k => !hasAnyFV vS as[k]!) then return none
      if dv.all.length > 1 then for gI in [:dv.all.length] do if gI != myI then
        let (g, gP) := (dv.all[gI]!, ps0[gI]!)
        let (some (.defnInfo gDv), some gWi) := (env.find? g, Elab.WF.eqnInfoExt.find? env g)
          | return none
        if gDv.safety != .safe || gDv.all != dv.all || gDv.levelParams != dv.levelParams ||
            env.getModuleIdxFor? g != env.getModuleIdxFor? c || gWi.fixedParamPerms.numFixed != nFix
            || gWi.fixedParamPerms.perms != ps0 || gWi.argsPacker.varNamess != vns0 then return none
        if !(← forallBoundedTelescope (gDv.type.instantiateLevelParams gDv.levelParams us) gP.size
            fun gXs _ => pure (gXs.size == gP.size &&
              let gL := (unfFix g gDv gXs).replaceFVars (gP.pickFixed gXs) fixAs
              let (gFn, gAs) := (gL.getAppFn.consumeMData, gL.getAppArgs)
              gFn == fn && gAs.size == as.size && (List.range (as.size - 1)).all
                (fun k => gAs[k]! == as[k]!) && chkPackArg gAs[as.size - 1]! gI dv.all.length
                  (gP.pickVarying gXs))) then return none
      let some rLam ← forallBoundedTelescope fty (some 2) fun ys _ => do
        if ys.size < 2 then return none
        let rec unp (idx : Nat) (cy cm : Expr) : MetaM (Option Expr) := do
          let unp1 fi tup := match vns0[fi]?, ps0[fi]?, rFVs[fi]? with
            | some vn, some pm, some rf => if vn.size == 0 || fixAs.size + vn.size != pm.size then
                none else some (mkAppN rf.2 (pm.buildArgs fixAs ((List.range vn.size).foldl
                  (init := (#[], tup)) (fun (a, cr) k => if k + 1 == vn.size then (a.push cr, cr)
                  else (a.push (mkProj ``PSigma 0 cr), mkProj ``PSigma 1 cr))).1)) | _, _, _ => none
          if idx + 1 >= dv.all.length then pure (unp1 idx cy) else
            let ty ← inferType cy; let usP := ty.getAppFn.constLevels!
            let some (α, β) := ty.app2? ``PSum | return none
            let some lB ← withLocalDeclD `_l α (fun l => (unp1 idx l).mapM (mkLambdaFVars #[l]))
              | return none
            let rM ← withLocalDeclD `_r β fun r =>
              mkLambdaFVars #[r] (mkApp cm (mkApp3 (mkConst ``PSum.inr usP) α β r)).headBeta
            let some rB ← withLocalDeclD `_r β (fun r => (·.mapM (mkLambdaFVars #[r])) =<<
              unp (idx + 1) r rM) | return none
            return some (mkAppN (mkConst ``PSum.casesOn ((← getLevel (mkApp cm cy).headBeta) ::
              usP)) #[α, β, cm, cy, lB, rB])
        (← unp 0 ys[0]! fM).mapM (mkLambdaFVars ys) | return none
      let lS ← withTransparency .reducible (whnf (mkApp2 fF fA rLam)); let b := rFVs.map (·.2) ++ xs
      let noE {α} (m : MetaM α) := withConfig ({ · with etaStruct := .none }) m
      let ver p := do return chkPrfK env (← getEnv) (← mkLambdaFVars b p)
                        (← mkForallFVars b (← mkEq lS rhs))
      if ← noE (withTransparency .default (isDefEq lS rhs)) <&&> wfEqS env fS 1024 lS rhs then
        if let some rs ← ver (← mkEqRefl rhs) then return some rs
      let pushA (e : Expr) : Simp.SimpM Simp.Step := do
        let some mA ← matchMatcherApp? (alsoCasesOn := true) e | return .continue
        if mA.remaining.isEmpty || #[mA.params, mA.discrs, mA.remaining[1:].toArray].any
            (·.any (hasAnyFV fS)) then return .continue
        let some (al, be, fP) ← (lambdaBoundedTelescope mA.remaining[0]! 2 fun fys fb =>
          if fys.size != 2 || fb.containsFVar fys[1]!.fvarId! then pure none else do
            let v := #[fys[0]!]; return some (← inferType fys[0]!,
              ← mkLambdaFVars v (← inferType fb), ← mkLambdaFVars v fb)) | return .continue
        let some m' ← (lambdaBoundedTelescope mA.motive mA.discrs.size fun mxs mb =>
          if let .forallE _ _ b _ := mb then if mxs.size == mA.discrs.size && !b.hasLooseBVar 0
            then some <$> mkLambdaFVars mxs b else pure none else pure none) | return .continue
        let some rel ← (lambdaTelescope mA.motive fun mxs mb =>
          if let .forallE _ (.forallE bn bd (.forallE _ bd2 _ _) _) _ _ := mb then
            some <$> mkLambdaFVars mxs (.lam bn bd bd2 .default) else pure none) | return .continue
        let pub := mA.matcherName ++ `_arg_pusher; let pO m := let n := ((Name.mkSimple "_private"
          ++ m).num 0) ++ pub; if env.contains n then some n else none
        let some ap := (if env.contains pub then some pub else none) <|> (modOf? env c).bind pO <|>
          (modOf? env mA.matcherName).bind pO | return .continue
        let prf ← withTransparency .all <| mkAppOptM ap
          ((mA.params ++ #[m', al, be, fP, rel] ++ mA.discrs ++ mA.alts).map some)
        let some (_, _, pR) := (← inferType prf).eq? | return .continue
        let some rA ← matchMatcherApp? (alsoCasesOn := true) pR | return .continue
        let k (a : MatcherApp) := (a.matcherName, a.params, a.discrs, a.alts.size, a.altNumParams)
        if k rA != k mA || rA.motive != m' || !rA.remaining.isEmpty then return .continue
        let okA (i : Nat) : MetaM Bool := lambdaBoundedTelescope rA.alts[i]! mA.altNumParams[i]!
          fun bs bR => if bs.size != mA.altNumParams[i]! then pure false
          else wfEqS env fS 1024 (mkApp (mkAppN mA.alts[i]! bs) mA.remaining[0]!) bR
        if !(← ((List.range mA.alts.size).allM okA : MetaM Bool)) then return .continue
        return .continue (some (← ({ expr := pR, proof? := some prf } : Simp.Result).addExtraArgs
          mA.remaining[1:]))
      let r ← noE <| withTransparency .all do return (← Simp.main lS (← Simp.mkContext (config :=
        { dsimp := false, etaStruct := .none, letToHave := false, singlePass := true }))
        (methods := { pre := pushA })).1
      if ← wfEqS env fS 1024 r.expr rhs <&&> noE (withTransparency .all (isDefEq r.expr rhs)) then
        ver (← r.getProof) else return none
private def chkUR1 (cE : Env) (c : Name) (dv uv : DefinitionVal) : CoreM (Option (Array Name)) := do
  if !uv.value.getUsedConstants.all (isUnsafeRecName? · |>.all dv.all.contains) then return none
  let uS := uv.value.replace fun e => (e.constName?.bind isUnsafeRecName?).bind fun b =>
    if dv.all.contains b then some (mkConst b e.constLevels!) else none
  withoutModifyingEnv do
    setEnv (cE.setExporting false); try withAtLeastMaxRecDepth 8192 <| MetaM.run' do
      if let some wi := Elab.WF.eqnInfoExt.find? cE c then return ← chkURWF cE c dv uv wi
      let some si := Elab.Structural.eqnInfoExt.find? cE c | return none
      if !dv.value.getUsedConstants.any (fun n => isBRecOnRecursor cE n ||
        (cE.find? n matches some (.recInfo _))) then return none
      let some rP := dv.all.foldlM (init := ({} : HashMap Name Nat)) fun m g =>
        (Elab.Structural.eqnInfoExt.find? cE g).map fun gsi =>
          (m.insert (mkUnsafeRecName g) gsi.recArgPos).insert g gsi.recArgPos | return none
      if !(← lambdaTelescope uv.value fun xs b => if h : si.recArgPos < xs.size then chkStructDec
        cE rP (({} : HashSet FVarId).insert xs[si.recArgPos].fvarId!) {} #[] 2048 b else pure false)
      then return none
      let cC := mkConst c (dv.levelParams.map Level.param)
      let chkEq (e : Env) q : MetaM (Option (Array Name)) := do
        let some (.thmInfo tv) := (e.find? q).filter (·.levelParams == dv.levelParams) | return none
        return (← forallTelescope tv.type fun xs eqB => if let some (_, lhs, _) := eqB.eq? then
          if lhs != mkAppN cC xs then pure none else some <$> (mkEq lhs (mkAppN uS xs) >>=
            mkForallFVars xs) else pure none).bind (chkPrfK cE e tv.value)
      if let some rs ← (findEqDef? cE c).elim (pure none) (chkEq cE) then return some rs
      if let some rs ← (← (getUnfoldEqnFor? (nonRec := false) c <|> pure none)).elim (pure none)
          (fun eqN => do chkEq (← getEnv) eqN) then return some rs
      let mv ← mkFreshExprSyntheticOpaqueMVar (← forallTelescope dv.type fun xs _ =>
        mkEq (mkAppN cC xs) (mkAppN uS xs) >>= mkForallFVars xs); let (fvs, mv1) ← mv.mvarId!.intros
      if h : si.recArgPos < fvs.size then
        let gs ← mv1.cases fvs[si.recArgPos] <|> pure #[]
        let rec solveK : Nat → MVarId → MetaM Bool | d, g => g.withContext do
          let some (_, l, r) := (← g.getType).eq? | return false
          if (Kernel.isDefEq (← getEnv) (← getLCtx) l r).toOption == some true then
            g.assign (← mkEqRefl l); return true
          let d' + 1 := d | return false
          for ld in ← getLCtx do
            if !ld.isImplementationDetail &&
                (← whnf ld.type).getAppFn.constName?.any (cE.find? · matches some (.inductInfo _))
            then let s0 ← saveState; if ← ((← g.cases ld.fvarId).allM (solveK d' ·.mvarId) <|>
              pure false) then return true else restoreState s0
          return false
        if !gs.isEmpty && (← gs.allM (solveK 1 ·.mvarId)) then
          return chkPrfK cE (← getEnv) (← instantiateMVars mv) (← inferType mv)
      return none catch _ => pure none
private def scanClosure (roots : Array Name) (cfg : Std3Config) (vI : Vis := {}) :=
  withoutExporting <| Core.withCurrHeartbeats <| withTheReader Core.Context
    (fun c => {c with maxHeartbeats := max c.maxHeartbeats 2000000000}) <| show CoreM _ from do
  let (pe, (sp, _, p)) := ((← getEnv).setExporting false, ← (privCache.atomically syncPriv : IO _))
  let addI (s : NS) n :=
    let o := if (pe.find? n).isSome then n else irOwn pe.checked.get (afterLastAt n)
    if (pe.getModuleIdxFor? o).isSome then s.insert o else s
  let impOvr := (IR.getDecls pe).foldl (fun a d => addI a d.name) ((#[LCNF.baseExt.getState pe,
    LCNF.monoExt.getState pe].foldl (fun s m => m.foldl (fun a n _ => addI a n) s) {}) |> fun s =>
    (LCNF.impureSigExt.getState pe).foldl (fun a n _ => addI a n) s)
  let (iI, modC) ← getBase pe sp; let mut ps := p; let al := cfg.allowInitRuntime
  let (csE, csM) := (CSimp.ext.ext.getState pe, (CSimp.ext.getState pe).map)
  let allC := csE.stateStack.foldl (init := csE.newEntries.foldl addCS modC) fun m fr =>
    fr.state.map.map₂.foldl (init := m) fun a _ e => addCS a (.global e)
  let mut vis : Vis := roots.foldl (init := vI) fun s r =>
    if isMarkedMeta pe r || (privatePrefix? r).isSome then s.erase (0, r) else s
  let mut (axs, nI, locs, stk, irs, mis, met, uns, opq, ext, ib, cs, aV) := (({} : NS), #[], #[],
    roots.map (0, ·), #[], #[], #[], #[], #[], #[], #[], #[], ({} : HashMap Nat NS))
  let recI (a : Array (Nat × Name)) i n := if (i > 0 || (pe.getModuleIdxFor? n).isSome) &&
    !vI.contains (i, n) then a.push (i, n) else a
  while !stk.isEmpty do
    let (eI, c) := stk.back!; stk := stk.pop; if vis.contains (eI, c) then continue
    Core.checkSystem "assert_std3"; if vis.size > 4000000 then throwError "std3: >4M nodes"
    vis := vis.insert (eI, c); nI := recI nI eI c
    let (ps', res?) ← resolveN pe iI ps eI c; ps := ps'; match res? with
    | none => mis := pU mis c; if isMarkedMeta pe c ||
        (ps.any fun (g, p) => g == eI && isMarkedMeta p.1 c) then met := pU met c
    | some (cI, cE, cC, cCS, ci) =>
      if cI != eI && vis.contains (cI, c) && !roots.contains c then continue
      if cI != eI then vis := vis.insert (cI, c); nI := recI nI cI c
      if cI == 0 && (pe.getModuleIdxFor? c).isNone then locs := locs.push (c, ci)
      if !isInitM iI cE c && (IR.findEnvDecl cE c).isSome then irs := irs.push (cI, cE, cC, c)
      let st k := ci.isAxiom && getOriginalConstKind? cE c == some k
      let (iM, op, dS, tS) := (isInitM iI cE c, isOp cE c ci, st .defn, st .thm)
      if ci.isAxiom && (op || dS || tS) then
        let (ps', s?) ← if cI == 0 && iM then
          ((modOf? cE c).elim (pure (ps, none)) (getPriv pe ps) : IO _) else pure (ps, none)
        ps := ps'; let (g, e) := s?.elim (cI, cE) fun (g, p) => (g, p.1)
        let (v',a',o') := axWalk e c (aV[g]?.getD {}) axs opq; aV:=aV.insert g v'; axs:=a'; opq:=o'
      if isMarkedMeta cE c && !isTrustedMetaName% (modOf? cE) (roots.contains c) ci.isUnsafe
          (ci.type == .const ``Lean.Syntax []) c then met := pU met c
      let gIB := getImplementedBy? cE c; if ci.isUnsafe then uns := pU uns c
      if ci.isAxiom && !op && !dS && !tS then axs := axs.insert c
      if isPart ci || (isUnsafeRecName? c).isSome || (op && ((ci.isAxiom && !iM) || !(al && isTrOp
          iI cE true c ci))) || (dS && !isPureIS iI cE cfg c) || (tS && (isImpureInitDecl% c ||
          !iM)) || (!op && !dS && !tS && isImpureInitDecl% c && !isExtern cE c && gIB.isNone) then
        opq := pU opq c
      -- Imported `.fdecl`/LCNF recompilation is enforced by `audit_axioms --strict-std3`.
      let hasIR := (IR.findEnvDecl cE c matches some (.fdecl ..)) || (cI == 0 &&
        (pe.getModuleIdxFor? c).isSome && (IR.findEnvDecl cE c matches some
          (.extern _ _ _ { entries := [.opaque] })))
      let (trOp, isRec) := (op && isTrOp iI cE true c ci,
        (ci matches .defnInfo { safety := .safe, .. }) && !isExtern cE c && gIB.isNone && hasIR)
      if impOvr.contains c || (!iM && ((!trOp && !isRec && !opq.contains c && !ext.contains c &&
          !uns.contains c || trOp && !hasIR) && hasLcnfExt cE c)) then
        cs := pU cs (c, c, `lcnf_forged_ext)
      else if !iM && trOp && (cE.getModuleIdxFor? c).isSome then
        if !(← chkImpTrOp pe cE cI c) then cs := pU cs (c, c, `lcnf_forged_ext)
      if let some imp := gIB then
        if isCtorIdxImpl cE cC c imp ci && !isInitM iI cE imp then
          if cI == 0 && (pe.getModuleIdxFor? imp).isNone then
            if let some ic := cC.find? imp then locs := locs.push (imp, ic)
          if (IR.findEnvDecl cE imp).isSome then irs := irs.push (cI, cE, cC, imp)
          if !(IR.findEnvDecl cE imp matches some (.fdecl ..)) && hasLcnfExt cE imp then
            cs := pU cs (imp, imp, `lcnf_forged_ext)
        if !(isTrInitIB iI cE cC cfg c imp ci || isExtraImpl iI cE cC cfg c imp ci) then
          ib := pU ib (c, imp)
      if isExtern cE c && !(al && !ci.isUnsafe && !isImpureInitDecl% c && iM &&
          (!op || isTrOp iI cE false c ci)) then ext := pU ext c
      let pK (s : Array (Nat × Name)) i d := if vis.contains (i, d) then s else s.push (i, d)
      if csM.contains c || allC.contains c || cCS.contains c then
        let csH := #[allC, cCS].foldl (init := (csM.find? c).elim #[] (#[·])) fun h m =>
          (m[c]?.getD #[]).foldl (fun a p => if a.any (·.thmName==p.thmName) then a else a.push p) h
        let idx n := if cI > 0 && (cC.find? n).isNone then 0 else cI; for e in csH do
          let (t, d) := (e.thmName, e.toDeclName); let (tI, dI) := (idx t, idx d); stk := pK (pK stk
            tI t) dI d; if !(al && iM && !isImpureInitDecl% d && isInitM iI (if tI==0 then pe else
            cE) t && isInitM iI (if dI==0 then pe else cE) d) then cs := pU cs (c, d, t)
      let skP := al && isPartialPanicSiteName% iI.contains (modOf? cE) c
      let ur := c ++ `_unsafe_rec; let (uC?, uP?) := (cC.find? ur, pe.checked.get.find? ur)
      let sm (e : Env) := e.getModuleIdxFor? ur == e.getModuleIdxFor? c
      if let some uci := uC? <|> uP? then
        let okU := uC?.isSome && !(cI > 0 && uP?.isSome && ((pe.getModuleIdxFor? ur).isNone ||
          !sm pe)) && ((iM && sm cE) || match ci, uci with
          | .defnInfo dv, .defnInfo uv => dv.safety == .safe && uv.safety == .partial && uv.hints ==
            .opaque && sm cE && uv.levelParams == dv.levelParams && uv.type == dv.type && uv.all ==
            dv.all.map (·++`_unsafe_rec) && !isExtern cE ur && !isMarkedMeta cE ur &&
            (getImplementedBy? cE ur).isNone && !uv.value.hasFVar && !uv.value.hasMVar &&
            !uv.value.hasLevelMVar && !hasULP uv.levelParams uv.value &&
            ((Elab.Structural.eqnInfoExt.find? cE c).isSome||(Elab.WF.eqnInfoExt.find? cE c).isSome)
          | _, _ => false)
        if !okU then opq := (if opq.contains c then opq else pU opq ur) else if !iM then
          if let (.defnInfo dv, .defnInfo uv) := (ci, uci) then
            let peC := pe.checked.get; let mut (urR, urI) ← if cI > 0 && (peC.find? c).isSome &&
                (peC.find? ur).isSome then (·, 0) <$> chkUR1 pe c dv uv else pure (none, cI)
            if urR.isNone then do urR ← chkUR1 cE c dv uv; urI := cI
            if urR.isNone && cI == 0 && (pe.getModuleIdxFor? c).isSome then
              if let some m := modOf? cE c then
                let (ps', s?) ← getPriv pe ps m; ps := ps'
                if let some (g, p) := s? then do urR ← chkUR1 p.1 c dv uv; urI := g
            if let some pCs := urR then
              stk := uv.value.foldConsts (pCs.foldl (fun s d => if skP && isPanicLeaf% d then s
                else pK s urI d) stk |> fun s => (findEqDef? cE c).elim s (pK s cI)) fun d s =>
                if (skP && isPanicLeaf% d) || uv.all.contains d then s else pK s cI d
            else opq := pU opq ur
      let sT := ci.type.foldConsts stk (fun d s => pK s cI d); stk := (ci.value? true).elim sT
        (·.foldConsts sT fun d s => if skP && isPanicLeaf% d then s else pK s cI d)
      stk := (match ci with | .defnInfo v | .recInfo v => v.all | .ctorInfo v => [v.induct]
                            | .inductInfo v => v.all ++ v.ctors | _ => []).foldl (pK · cI) stk
  let (axA, kE?) := (axs.toArray.qsort Name.lt, ← chkDeclsK pe locs true); return ((⟨axA,
    axA.filter (!allowedStd3Axioms%.contains ·), uns, ext, met, opq, mis, ib, ← checkIRRoots cfg pe
    iI ps cs irs, #[], #[], false, false, false, kE?⟩ : Std3Report), nI)

private def mkReport (r : Std3Report) (fv : Array String) (hM hLM hLP : Bool) kE? := Id.run do
  let (tc, tr) := (" in transitive closure", " declaration in transitive closure: ")
  let mut v := #[]; for (b, m) in #[(!fv.isEmpty, "local hypothesis / section variable (FVar): " ++
    ", ".intercalate fv.toList), (hM, "unresolved expression metavariable (MVar)"), (hLM,
    "unresolved universe level metavariable (LevelMVar)"), (hLP,
    "unbound universe level parameter (Level.param)")] do if b then v := v.push m
  for (xs, p) in #[(r.missingDecls,"unknown / unchecked constant: "),(r.disallowedAxioms,
    "disallowed axiom outside std3: "),(r.unsafeDecls,"unsafe"++tr),(r.metaDecls,"meta"++tr),
    (r.opaqueOrStubDecls,"partial / opaque / unexposed"++tr),(r.externDecls,"@[extern]"++tr)] do
    v := xs.foldl (fun a x => a.push s!"{p}{x}") v
  for (c, i) in r.implementedByDecls do v := v.push s!"@[implemented_by {i}] override{tc}: {c}"
  for (c, d, t) in r.csimpDecls do v := v.push s!"@[csimp] override {c} -> {d} (via {t}){tc}"
  { r with violations := kE?.elim v (v.push s!"kernel type-check failed: {·}"), fvarNames := fv,
           hasMVar := hM, hasLevelMVar := hLM, hasLevelParam := hLP, kernelError? := kE? }
private def trustRep? (e : Env) : CoreM (Option Std3Report) := do
  return (if debug.skipKernelTC.get (← getOptions) then some "debug.skipKernelTC enabled" else if
    ![0,1024,1025].contains e.header.trustLevel then some "unexpected trustLevel" else none).map
    fun s => { kernelError? := some s, violations := #[s!"kernel trust failed: {s}"] }
private def chkRep {m} [Monad m] [MonadError m] (l : String) (r : Std3Report) : m Unit :=
  unless r.isOk do throwError "{r.formatErrors l}"
private def auditExprCore (h : Expr) (e? : Option Expr) cfg vI := show MetaM _ from do
  let pe := (← getEnv).setExporting false; if let some r ← trustRep? pe then return (r, #[])
  let (h, e?, lc) := (← instantiateMVars h, ← e?.mapM instantiateMVars, ← getLCtx)
  let eT? ← (some <$> (inferType h >>= instantiateMVars)) <|> pure none
  let fv := #[some h, eT?, e?].foldl (init := #[]) fun a o => o.elim a fun x => (collectFVars {}
    x).fvarIds.foldl (fun a f => pU a ((lc.find? f).elim s!"<fvar {f.name}>"
    (s!"{·.userName} ({f.name})"))) a
  let f g := g h || eT?.any g || e?.any g; let (hM, hLM, hLP) := (f (·.hasMVar), f (·.hasLevelMVar),
    f (·.hasLevelParam))
  let (kT?, kE?) ← if fv.isEmpty && !(hM||hLM||hLP) then chkKVO (← getOptions) pe h e?
    else pure (none, none)
  let (sc, nI) ← scanClosure (#[eT?, kT?, e?].foldl (· ++ ·.elim #[] Expr.getUsedConstants)
    h.getUsedConstants) cfg vI
  return (mkReport sc fv hM hLM (hLP || kT?.any (·.hasLevelParam)) (kE? <|> sc.kernelError?), nI)
def auditExprStd3 h (e? := none) (c : Std3Config := {}) := (·.1) <$> auditExprCore h e? c {}
def ensureStd3Closed h (c : Std3Config := {}) := auditExprStd3 h none c >>= chkRep "expression"
def ensureStd3ClosedOfType (h e : Expr) (c : Std3Config := {}) :=
  auditExprStd3 h (some e) c >>= chkRep "typed expression"
private initialize impCache : Mutex (Option (ImportStamp × Std3Config × Vis)) ← Mutex.new none
private def updImp (k? : Option ImportStamp) (c : Std3Config) (a : Array (Nat × Name) := #[]) :
    IO Vis := k?.elim (pure {}) fun k => impCache.atomically do
  let v0 := match ← get with | some (k0, c0, v) => if k0 == k && c0 == c then v else {} | _ => {}
  let v1 := a.foldl (·.insert ·) v0; if a.isEmpty then pure v1 else set (some (k, c, v1)) *> pure v1
structure Std3Session where private mk ::
  private cfg : Std3Config := {}
  private stamp : Option ImportStamp := none
  private seen : Vis := {} deriving Inhabited
def ensureStd3ClosedOfTypeIn (s : Std3Session) h e (c : Std3Config := {}) := show MetaM _ from do
  let k? ← importStamp? (← getEnv); let ini0 ← updImp k? c; let sn0 := if !s.seen.isEmpty &&
    s.cfg == c && s.stamp == k? then s.seen.fold (·.insert ·) ini0 else ini0
  let (r, a) ← auditExprCore h (some e) c sn0; chkRep "typed expression" r
  let j? ← if k?.isSome then importStamp? (← getEnv) else pure none
  let sn ← if a.isEmpty && j? == k? then pure sn0 else updImp j? c a
  return ({ cfg := c, stamp := j?, seen := if j?.isSome then sn else {} } : Std3Session)
private def auditDeclCore (d : Name) (c : Std3Config := {}) (vI : Vis := {}) := show CoreM _ from do
  let pe := (← getEnv).setExporting false; if let some r ← trustRep? pe then return (r, #[])
  let some ci := pe.checked.get.find? d | return ({ missingDecls := #[d], violations :=
    #[s!"unknown declaration: {d}"] }, #[])
  let has (f : Expr → Bool) := f ci.type || (ci.value? true).any f; let (hF, hM, hLM, hLP) :=
    (has (·.hasFVar), has (·.hasMVar), has (·.hasLevelMVar), has (hasULP ci.levelParams))
  let kE? ← if !(hF||hM||hLM||hLP) && (pe.getModuleIdxFor? d).isSome then
    chkDeclsK pe #[(d,ci)] false else pure none
  let (sc, nI) ← scanClosure #[d] c vI; return (mkReport sc (if hF then #["<fvar in declaration>"]
    else #[]) hM hLM hLP (kE? <|> sc.kernelError?), nI)
def auditDeclStd3 (d : Name) (c : Std3Config := {}) := (·.1) <$> auditDeclCore d c
def checkDeclStd3 (d : Name) (c : Std3Config := {}) : CoreM Unit := do
  let (pe, ik?) := ((← getEnv).setExporting false, ← importStamp? (← getEnv))
  let (r, a) ← auditDeclCore d c (← updImp ik? c); chkRep s!"declaration `{d}`" r
  if !a.isEmpty && ik?.isSome then discard <| updImp (← importStamp? pe) c a

end
end LeanQbe.T.Native.Std3Guard
