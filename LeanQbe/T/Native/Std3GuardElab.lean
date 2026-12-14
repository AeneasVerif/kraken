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
    let ld x := try some <$> importModules x {} catch _ => pure none
    let e? ← if b.isEmpty then pure none else ld (add b m)
    let some env ← e?.elim (ld #[⟨m, true, true, false⟩]) (pure ∘ some) | return none
    let s := (g+1, (env, modCS env)); set (sp, g+1, if e?.isSome && !ps.isEmpty then ps.pop.push s
      else if ps.size < 2 then ps.push s else ps[1]?.elim #[s] (#[·, s])); return some s
  return s?.elim (ps0, none) fun s => (if ps0.any (·.1 == s.1) then ps0 else ps0.push s, some s)

private def privMod? (c : Name) : Option Name := (privatePrefix? c).bind fun
  | .num p 0 => go p | _ => none where go : Name → Option Name
  | .str p s => if p==privateHeader then some (.mkSimple s) else (go p).map (.str · s) | _ => none
private abbrev cK := ConstantKind.ofConstantInfo
private def isPart : CInfo → Bool | .defnInfo v => v.safety == .partial | _ => false
private def isOp e c i := cK i == .opaque || getOriginalConstKind? e c == some .opaque
private def isPureIS (s : NS) (e : Env) (cfg : Std3Config) c := cfg.allowInitRuntime &&
  !isImpureInitDecl% c && (modOf? e c).any fun m => s.contains m && isPureInitStubModule% m
private def resolveN (e : Env) (iI : NS) (ps : PS) eI c :=
  let fP i (p : Env × PCS) := (p.1.checked.get.find? c).map ((i, p.1, p.1.checked.get, p.2, ·))
  if eI > 0 then pure (ps, ps.findSome? fun (g, p) => if g == eI then fP eI p else none) else do
  let ce := e.checked.get; if let some ci := ce.find? c then
    if !isInitM iI e c && ci.isAxiom && getOriginalConstKind? e c != some (cK ci) then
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

private def hasULP (lp : List Name) (e : Expr) :=
  e.hasLevelParam && (collectLevelParams {} e).params.any (!lp.contains ·)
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
  if iS.1.length + iS.2.size + eS.1.length + eS.2.size + cS.newEntries.length != 0 || ![0, 1024,
    1025].contains pe.header.trustLevel || !cS.stateStack.all (·.state.map.map₂.isEmpty) then
    return none else let (sp, g, _) ← privCache.atomically syncPriv; return some (impKey pe sp g)
private def irCalls (b : IR.FnBody) : Array Name := Id.run do
  let mut (s, o) := (#[b], (#[] : Array Name)); while !s.isEmpty do match s.back! with
    | .vdecl _ _ (.fap f _) n | .vdecl _ _ (.pap f _) n => s := s.pop.push n; o := pU o f
    | .jdecl _ _ v n => s := s.pop.push n |>.push v
    | .case _ _ _ a => s := a.foldl (·.push ·.body) s.pop | .vdecl _ _ _ n | .set _ _ _ n
    | .setTag _ _ n | .uset _ _ _ n | .sset _ _ _ _ _ n | .inc _ _ _ _ n | .dec _ _ _ _ n
    | .del _ n => s := s.pop.push n | _ => s := s.pop
  return o

private def chkDeclsK (pe : Env) (ds : Array (Name × CInfo)) (chkC : Bool) := show CoreM _ from do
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
  if chkC then for (c, u) in todo do Core.checkSystem "assert_std3"; if let (.defnInfo dv,
    some _) := (u, IR.findEnvDecl pe c) then if dv.safety == .safe && !(← withoutModifyingEnv do
        let s := closedTermCacheExt.getState pe; setEnv (closedTermCacheExt.setState pe {})
        for e in s.revExprs.reverse do if let some n := s.map.find? e then if !c.isPrefixOf n then
          modifyEnv (cacheClosedTermName · e n)
        try Lean.compileDecl (.defnDecl dv) false; let e1 ← getEnv
            let mut (stk, vis) := (#[c], ({} : NS)); while !stk.isEmpty do
              let f := stk.back!; stk := stk.pop; if vis.contains f then continue
              vis := vis.insert f; let d0? := IR.findEnvDecl pe f
              if d0?.map toString != (IR.findEnvDecl e1 f).map toString then return false
              if let some (.fdecl _ _ _ b _) := d0? then for cal in irCalls b do
                if (pe.find? cal).isNone && !vis.contains cal && (c.isPrefixOf cal ||
                    (cal.toString.splitOn s!"._at_.{c}.").length > 1) then stk := stk.push cal
            return true catch _ => pure false) then return some s!"@[csimp] / IR mismatch in {c}"
  return none

private def irOwn (e : KEnv) : Name → Name
  | n@(.str p _) | n@(.num p _) => if (e.find? n).isSome then n else irOwn e p | n => n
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
        | some (.fdecl _ _ _ b _) => for cal in irCalls b do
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
      if ci.isAxiom && (e.getModuleIdxFor? d).isSome && getOriginalConstKind? e d != some (cK ci)
        then u := pU u d else if ci.isAxiom then a := a.insert d
      let p x (r : Array Name) := if v.contains x then r else r.push x; let s1 := ci.type.foldConsts
        q p; let t := (ci.value? true).elim s1 (·.foldConsts s1 p)
      q := match ci with | .inductInfo iv => iv.ctors.foldl (fun r x => p x r) t | _ => t
  (v, a, u)
private def scanClosure (roots : Array Name) (cfg : Std3Config) (vI : Vis := {}) :=
  withoutExporting <| Core.withCurrHeartbeats <| withTheReader Core.Context
    (fun c => {c with maxHeartbeats := max c.maxHeartbeats 2000000000}) <| show CoreM _ from do
  let (pe, (sp, _, p)) := ((← getEnv).setExporting false, ← (privCache.atomically syncPriv : IO _))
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
      if isPart ci || (op && ((ci.isAxiom && !iM) || !(al && isTrOp iI cE true c ci))) ||
          (dS && !isPureIS iI cE cfg c) || (tS && (isImpureInitDecl% c || !iM)) || (!op && !dS &&
          !tS && isImpureInitDecl% c && !isExtern cE c && gIB.isNone) then opq := pU opq c
      if let some imp := gIB then if !(isTrInitIB iI cE cC cfg c imp ci ||
          isExtraImpl iI cE cC cfg c imp ci) then ib := pU ib (c, imp)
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
            (getImplementedBy? cE ur).isNone && ((Elab.Structural.eqnInfoExt.find? cE c).isSome ||
            (Elab.WF.eqnInfoExt.find? cE c).isSome)
          | _, _ => false)
        if !okU then opq := (if opq.contains c then opq else pU opq ur) else if !iM then
          if let .defnInfo uv := uci then stk := uv.value.foldConsts stk fun d s =>
            if (skP && isPanicLeaf% d) || uv.all.contains d then s else pK s cI d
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
  let eT? ← try some <$> (inferType h >>= instantiateMVars) catch _ => pure none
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
  let k? ← importStamp? (← getEnv); let ini0 ← updImp k? c
  let sn0 := if !s.seen.isEmpty && s.cfg == c && s.stamp == k? then s.seen.fold (·.insert ·) ini0
    else ini0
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
  let kE? ← if !(hF||hM||hLM||hLP)&&(pe.getModuleIdxFor? d).isSome then chkDeclsK pe #[(d,ci)] false
    else pure none
  let (sc, nI) ← scanClosure #[d] c vI; return (mkReport sc (if hF then #["<fvar in declaration>"]
    else #[]) hM hLM hLP (kE? <|> sc.kernelError?), nI)
def auditDeclStd3 (d : Name) (c : Std3Config := {}) := (·.1) <$> auditDeclCore d c
def checkDeclStd3 (d : Name) (c : Std3Config := {}) : CoreM Unit := do
  let (pe, ik?) := ((← getEnv).setExporting false, ← importStamp? (← getEnv))
  let (r, a) ← auditDeclCore d c (← updImp ik? c); chkRep s!"declaration `{d}`" r
  if !a.isEmpty && ik?.isSome then discard <| updImp (← importStamp? pe) c a

end
end LeanQbe.T.Native.Std3Guard
