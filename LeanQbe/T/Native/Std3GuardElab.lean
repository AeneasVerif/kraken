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
        let e0 ← importModules x {} (level := .private)
        let (me, mee) := (Match.Extension.extension, Match.Extension.extension.toEnvExtension)
        let ms := mee.getState (asyncMode := .sync) e0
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
  let hI {α} (m : PHashMap Name α) :=
    m.foldl (init := false) fun b n _ => b || (pe.getModuleIdxFor? n).isSome
  let bL := pe.checked.get.constants.map₂.foldl (init := false) (fun b n _ =>
    b || (isUnsafeRecName? n).isSome) || hI (LCNF.baseExt.getState pe) ||
    hI (LCNF.monoExt.getState pe) || hI (LCNF.impureSigExt.getState pe) ||
    (IR.getDecls pe).any fun d => (pe.getModuleIdxFor? d.name).isSome
  if bL || iS.1.length + iS.2.size + eS.1.length + eS.2.size + cS.newEntries.length != 0 ||
    ![0, 1024, 1025].contains pe.header.trustLevel || !cS.stateStack.all (·.state.map.map₂.isEmpty)
  then return none else let (sp, g, _) ← privCache.atomically syncPriv; return some (impKey pe sp g)
private def normIRTy : IR.IRType → IR.IRType | .object => .tobject | t => t
private def sigOk (s0 : LCNF.Signature .impure) (xs : Array IR.Param) (rty : IR.IRType) :=
  normIRTy (IR.toIRType s0.type) == normIRTy rty && s0.params.size == xs.size &&
  (List.range xs.size).all fun k => normIRTy (IR.toIRType s0.params[k]!.type) == normIRTy xs[k]!.ty
    && s0.params[k]!.borrow == xs[k]!.borrow
private def lcnfEq (d0 d1 : LCNF.Decl .pure) := d0.levelParams == d1.levelParams &&
  match d0.value, d1.value with
  | .code c0, .code c1 =>
    (LCNF.AlphaEqv.withParams d0.params d1.params (LCNF.AlphaEqv.eqv c0 c1)).run {}
  | .extern e0, .extern e1 => e0 == e1 | _, _ => false
private def hasLcnfExt (e : Env) c := (LCNF.getDeclCore? e LCNF.baseExt c).isSome ||
  (LCNF.getDeclCore? e LCNF.monoExt c).isSome || (LCNF.getSigCore? e LCNF.impureSigExt c).isSome
private partial def lcnfConsts : LCNF.Code .pure → Array Name → Array Name
  | .let d k, a => lcnfConsts k (match d.value with | .const n _ _ => a.push n | _ => a)
  | .fun d k, a | .jp d k, a => lcnfConsts k (lcnfConsts d.value a)
  | .cases cs, a => cs.alts.foldl (fun r alt => lcnfConsts alt.getCode r) a | _, a => a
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
        let ownA n := n == c || ((pe.find? n).isNone &&
          (c.isPrefixOf n || (n.toString.splitOn s!"._at_.{c}.").length > 1))
        let isSafeD n ci := (match ci with | .defnInfo v => v.safety == .safe | _ => false) ||
          match n with | .str b "_impl" => getImplementedBy? pe b == some n &&
            (pe.checked.get.find? b).any (isCtorIdxImpl pe pe.checked.get b n) | _ => false
        let dropL n := ownA n || ((pe.getModuleIdxFor? n).isNone && (pe.find? n).any fun ci =>
          !(isSafeD n ci && !isExtern pe n && (getImplementedBy? pe n).isNone &&
            (IR.findEnvDecl pe n matches some (.fdecl ..))))
        let stL {α β} (ext : PersistentEnvExtension α β (PHashMap Name α)) (e : Env) :=
          ext.modifyState e fun m => m.foldl (init := {}) fun r k v =>
            if dropL k then r else r.insert k v
        let pe0 := LCNF.auxDeclCacheExt.toEnvExtension.setState (stL LCNF.impureSigExt
          (stL LCNF.monoExt (stL LCNF.baseExt (closedTermCacheExt.setState pe {})))) ([], {})
        let pe1 ← (← persistentEnvExtensionsRef.get).foldlM (init := pe0) fun acc x => do
          if privateToUserName x.name == `Lean.Compiler.LCNF.Specialize.specCacheExt then
            let xee := x.toEnvExtension; let xs := xee.getState (asyncMode := .sync) acc
            let xst ← x.addImportedFn xs.importedEntries { env := acc, opts := {} }
            pure <| xee.setState (asyncMode:=.sync) (log:=.unlogged) acc { xs with state := xst }
          else pure acc
        setEnv pe1; let s := closedTermCacheExt.getState pe
        for e in s.revExprs.reverse do if let some n := s.map.find? e then if !c.isPrefixOf n then
          modifyEnv (cacheClosedTermName · e n)
        try
            if ← LCNF.shouldGenerateCode c then Lean.compileDecl (.defnDecl dv) false
            else if isSparseCasesOn pe c then LCNF.CompilerM.run do
              let runP (iP oP : LCNF.Purity) (ps : Array LCNF.Pass) (ds : Array (LCNF.Decl iP)) :
                  LCNF.CompilerM (Array (LCNF.Decl oP)) := do
                let mut st : (p : LCNF.Purity) × Array (LCNF.Decl p) := ⟨iP, ds⟩
                for p in ps do st := ⟨_, ← LCNF.withPhase p.phase <|
                  st.1.withAssertPurity p.phase.toPurity fun h => p.run (h ▸ st.2)⟩
                return st.1.withAssertPurity oP fun h => h ▸ st.2
              let mgr := LCNF.builtinPassManager
              let ds ← runP .pure .pure (mgr.basePasses ++ mgr.monoPasses)
                (LCNF.markRecDecls #[← LCNF.toDecl c])
              for scc in ← LCNF.splitScc ds do
                let scc ← runP .pure .impure mgr.monoPassesNoLambda scc
                LCNF.withPhase .impure do
                  discard <| IR.compile (← IR.toIR (← runP .impure .impure mgr.impurePasses scc))
            else return false
            let e1 ← getEnv
            let mut (stk, vis) := (#[c], ({} : NS)); while !stk.isEmpty do
              let f := stk.back!; stk := stk.pop; if vis.contains f then continue
              vis := vis.insert f; let d0? := IR.findEnvDecl pe f
              if d0?.map toString != (IR.findEnvDecl e1 f).map toString then return false
              if let some (.fdecl _ _ _ b _) := d0? then for cal in irCalls b do
                if (pe.find? cal).isNone && !vis.contains cal && ownA cal then stk := stk.push cal
            let mut (cS, cV) := (vis.toArray.push (c ++ `_redArg), ({} : NS))
            while !cS.isEmpty do
              let f := cS.back!; cS := cS.pop
              if cV.contains f then continue
              cV := cV.insert f
              for ext in #[LCNF.baseExt, LCNF.monoExt] do
                if let some d0 := (ext.getState pe).find? f then
                  if !((ext.getState e1).find? f).any (lcnfEq d0 ·) then return false
                  if let .code cd := d0.value then for n in lcnfConsts cd #[] do
                    if (pe.find? n).isNone && !cV.contains n && (pe.getModuleIdxFor? n).isNone then
                      cS := cS.push n
              if let some s0 := (LCNF.impureSigExt.getState pe).find? f then
                match IR.findEnvDecl e1 f with
                | some (.fdecl _ xs rty _ _) => if !sigOk s0 xs rty then return false
                | _ => return false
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
      if ci.isAxiom && (e.getModuleIdxFor? d).isSome && getOriginalConstKind? e d != some (cK ci)
        then u := pU u d else if ci.isAxiom then a := a.insert d
      let p x (r : Array Name) := if v.contains x then r else r.push x; let s1 := ci.type.foldConsts
        q p; let t := (ci.value? true).elim s1 (·.foldConsts s1 p)
      q := match ci with | .inductInfo iv => iv.ctors.foldl (fun r x => p x r) t | _ => t
  (v, a, u)
private def findEqDef? (e : Env) c := let p := c ++ `eq_def
  if e.contains p then some p else (modOf? e c).bind fun m =>
    let n := ((Name.mkSimple "_private" ++ m).num 0) ++ p; if e.contains n then some n else none
private def hbAll (e0 : Expr) : Expr := Id.run do
  let mut e := e0.consumeMData; while e.isHeadBetaTarget do e := e.headBeta.consumeMData
  return e
private def chkPrfK (baseE curE : Env) (prf ty : Expr) : Option (Array Name) :=
  match Kernel.check curE {} prf with
  | .ok kt => if (Kernel.isDefEq curE {} kt ty).toOption != some true then none else Id.run do
      let (bC, cC) := (baseE.checked.get, curE.checked.get)
      let mut (v, q, out) : NS × Array Name × Array Name := ({}, prf.getUsedConstants, #[])
      while !q.isEmpty do
        let d := q.back!; q := q.pop; if v.contains d then continue
        v := v.insert d
        if (bC.find? d).isSome then out := out.push d else
          let some ci := cC.find? d | return none
          if ci.isAxiom && !allowedStd3Axioms%.contains d then return none
          let p x (r : Array Name) := if v.contains x then r else r.push x
          let s1 := ci.type.foldConsts q p; q := (ci.value? true).elim s1 (·.foldConsts s1 p)
      return some out
  | _ => none
private partial def chkStructDec (env : Env) (rP : HashMap Name Nat) (oS sS : HashSet FVarId)
    (sC : Array (Name × Array FVarId)) (fuel : Nat) (e : Expr) : MetaM Bool := do
  if fuel == 0 then return false
  let e := hbAll e
  let isO (a : Expr) := match a.consumeMData with | .fvar f => oS.contains f | _ => false
  let rec isSA : Nat → Expr → Bool | 0, _ => false | d + 1, a => match a.consumeMData with
    | .fvar f => sS.contains f | .proj _ _ s => isO s || isSA d s
    | x@(.app ..) => match x.getAppFn.consumeMData, x.getAppArgs with
      | .fvar f, _ => sS.contains f
      | .const cn _, as =>
        if (cn == ``Eq.rec || cn == ``Eq.ndrec) && as.size == 6 then isSA d as[3]!
        else if (cn == ``Eq.recOn || cn == ``Eq.ndrecOn) && as.size == 6 then isSA d as[5]!
        else if (cn == ``cast || cn == ``Eq.mp || cn == ``Eq.mpr) && as.size == 4 then isSA d as[3]!
        else match env.find? cn with
          | some (.ctorInfo v) => as.size == v.numParams + v.numFields && sC.any fun (sc, sf) =>
              sc == cn && sf.size == v.numFields && (List.range v.numFields).all fun k =>
                as[v.numParams + k]!.consumeMData == .fvar sf[k]!
          | _ => false
      | _, _ => false
    | _ => false
  let (isS, go) := (isSA 16, chkStructDec env rP oS sS sC (fuel - 1))
  let chkAlt (alt : Expr) (nF nB : Nat) (m : Bool) (cS? : Option Name) (ex : Array Expr) :=
    lambdaBoundedTelescope alt (nB + ex.size) fun xs b => do
      let mut (o', s', fvs) := (oS, sS, #[])
      for k in [:min nF xs.size] do
        let fv := xs[k]!.fvarId!; fvs := fvs.push fv; if m then s' := s'.insert fv
      let sC' := cS?.elim sC fun cn => if fvs.size == nF then sC.push (cn, fvs) else sC
      for k in [:ex.size] do if h : nB + k < xs.size then
        if isS ex[k]! then s' := s'.insert xs[nB + k].fvarId!
        else if isO ex[k]! then o' := o'.insert xs[nB + k].fvarId!
      chkStructDec env rP o' s' sC' (fuel - 1) b
  match e with
  | .const n _ => return !rP.contains n
  | .lam n t b bi => withLocalDecl n bi t fun f => go (b.instantiate1 f)
  | .letE n t v b _ =>
    if !(← go v) then return false
    withLetDecl n t v fun f => chkStructDec env rP (cond (isO v) (oS.insert f.fvarId!) oS)
      (cond (isS v) (sS.insert f.fvarId!) sS) sC (fuel - 1) (b.instantiate1 f)
  | .proj _ _ s | .mdata _ s => go s
  | .app .. =>
    let (fn, as) := (e.getAppFn.consumeMData, e.getAppArgs)
    let chkAs lo hi := do
      for i in [lo:hi] do if !(← go as[i]!) then return false
      return true
    if let .const n us := fn then
      if let some p := rP[n]? then
        return (if h : p < as.size then isS as[p] else false) && (← as.allM go)
      if let .str ind "casesOn" := n then
        if let (some (.inductInfo iv), some (.defnInfo _)) := (env.find? ind, env.find? n) then
          let mj := iv.numParams + 1 + iv.numIndices; let aS := mj + 1
          if aS + iv.numCtors <= as.size then
            if !(← chkAs 0 aS) || !(← chkAs (aS + iv.numCtors) as.size) then return false
            let (m, sM) := (isO as[mj]! || isS as[mj]!, isS as[mj]!)
            let ex := as[aS + iv.numCtors:].toArray
            for i in [:iv.numCtors] do
              let nF := (iv.ctors[i]?.bind env.find?).elim 0 fun
                | .ctorInfo v => v.numFields | _ => 0
              if !(← chkAlt as[aS + i]! nF nF m (if sM then iv.ctors[i]? else none) ex) then
                return false
            return true
      if let some (.recInfo rv) := env.find? n then
        let (mj, aS) := (rv.getMajorIdx, rv.getFirstMinorIdx)
        if mj < as.size && aS + rv.numMinors <= as.size then
          if !(← chkAs 0 aS) || !(← chkAs (aS + rv.numMinors) as.size) then return false
          let (m, sM, ex) := (isO as[mj]! || isS as[mj]!, isS as[mj]!, as[mj + 1:].toArray)
          let mIs ← forallBoundedTelescope rv.type (aS + rv.numMinors) fun rxs _ => do
            (Array.range rv.numMinors).mapM fun i => do
              forallTelescope (← inferType rxs[aS + i]!) fun mxs ret =>
                match ret.getAppArgs.back?.bind (·.getAppFn.constName?) |>.bind env.find? with
                | some (.ctorInfo v) => pure (some v.name, v.numFields, mxs.size)
                | _ => pure (none, 0, mxs.size)
          for i in [:rv.numMinors] do
            let (ct?, nF, nB) := mIs[i]?.getD (none, 0, 0)
            if !(← chkAlt as[aS + i]! nF nB m (if sM then ct? else none) ex) then return false
          return true
      if #[``Eq.rec, ``Eq.ndrec, ``Eq.recOn, ``Eq.ndrecOn].contains n && as.size >= 6 then
        let mI := if n == ``Eq.rec || n == ``Eq.ndrec then 3 else 5
        if !(← chkAs 0 mI) || !(← chkAs (mI + 1) as.size) then return false
        return ← chkAlt as[mI]! 0 0 false none as[6:].toArray
      if (← isMatcher n) || (← isMatcherLike n) || isSparseCasesOn env n ||
          isCasesOnRecursor env n then if let some (.defnInfo mv) := env.find? n then
        return ← go (mkAppN (mv.value.instantiateLevelParams mv.levelParams us) as)
    return (← go fn) && (← as.allM go)
  | _ => return true
private def chkURWF (env : Env) (c : Name) (dv uv : DefinitionVal)
    (wi : Elab.WF.EqnInfo) : MetaM (Option (Array Name)) := do
  let us := dv.levelParams.map Level.param
  let rec withR : List Name → Array (Name × Expr) →
      (Array (Name × Expr) → MetaM (Option (Array Name))) → MetaM (Option (Array Name))
    | [], a, k => k a
    | g :: rs, a, k => (env.find? g).elim (pure none) fun ci => withLocalDeclD (`_fR ++ g)
        (ci.type.instantiateLevelParams ci.levelParams us) fun f => withR rs (a.push (g, f)) k
  withR dv.all #[] fun rFVs => do
    let uFV := uv.value.replace fun
      | .const n _ => (isUnsafeRecName? n).bind fun b => (rFVs.find? (·.1 == b)).map (·.2)
      | _ => none
    lambdaTelescope uFV fun xs rhs => do
      let mut lhs := hbAll (mkAppN dv.value xs)
      if let .const nrN nrU := lhs.getAppFn.consumeMData then
        if env.getModuleIdxFor? nrN == env.getModuleIdxFor? c then
          if let some (.defnInfo nrv) := env.find? nrN then
            let nV := nrv.value.instantiateLevelParams nrv.levelParams nrU
            lhs := hbAll (mkAppN nV lhs.getAppArgs)
      let (fn, as) := (lhs.getAppFn.consumeMData, lhs.getAppArgs)
      let some (fM, fF, fA, ex) := (match fn with
        | .const ``WellFounded.fix _ =>
          if as.size >= 6 then some (as[1]!, as[4]!, as[5]!, as[6:]) else none
        | .const ``WellFounded.Nat.fix _ =>
          if as.size >= 5 then some (as[1]!, as[3]!, as[4]!, as[5:]) else none
        | _ => none) | return none
      let .forallE _ fty _ _ ← inferType (mkApp fF fA) | return none
      let some myI := dv.all.idxOf? c | return none
      if wi.fixedParamPerms.perms.size != dv.all.length ||
          wi.argsPacker.varNamess.size != dv.all.length then return none
      let some myP := wi.fixedParamPerms.perms[myI]? | return none
      if myP.size != xs.size then return none
      let fixAs := myP.pickFixed xs
      let some rLam ← forallBoundedTelescope fty (some 2) fun ys _ => do
        if ys.size < 2 then return none
        let rec unp (idx : Nat) (cy cm : Expr) : MetaM (Option Expr) := do
          let unp1 fi tup : MetaM (Option Expr) := do
            let (some vn, some pm, some rf) := (wi.argsPacker.varNamess[fi]?,
              wi.fixedParamPerms.perms[fi]?, rFVs[fi]?) | return none
            if vn.size == 0 || fixAs.size + vn.size != pm.size then return none
            let mut (vA, cur) := (#[], tup)
            for k in [:vn.size] do
              if k + 1 == vn.size then vA := vA.push cur
              else vA := vA.push (mkProj ``PSigma 0 cur); cur := mkProj ``PSigma 1 cur
            return some (mkAppN rf.2 (pm.buildArgs fixAs vA))
          if idx + 1 >= dv.all.length then unp1 idx cy
          else
            let ty ← inferType cy
            let some (α, β) := ty.app2? ``PSum | return ← unp1 idx cy
            let usP := ty.getAppFn.constLevels!
            let some lB ← withLocalDeclD `_l α fun l => do
              (← unp1 idx l).mapM (mkLambdaFVars #[l]) | return none
            let rM ← withLocalDeclD `_r β fun r =>
              mkLambdaFVars #[r] (mkApp cm (mkApp3 (mkConst ``PSum.inr usP) α β r)).headBeta
            let some rB ← withLocalDeclD `_r β fun r => do
              (← unp (idx + 1) r rM).mapM (mkLambdaFVars #[r]) | return none
            let uE ← getLevel (mkApp cm cy).headBeta
            return some (mkAppN (mkConst ``PSum.casesOn (uE :: usP)) #[α, β, cm, cy, lB, rB])
        (← unp 0 ys[0]! fM).mapM (mkLambdaFVars ys) | return none
      let lhsS ← withTransparency .reducible (whnf (mkAppN (mkApp2 fF fA rLam) ex))
      let eqTy ← mkEq lhsS rhs; let bs := rFVs.map (·.2) ++ xs
      let ver p : MetaM (Option (Array Name)) := do
        return chkPrfK env (← getEnv) (← mkLambdaFVars bs p) (← mkForallFVars bs eqTy)
      if ← withTransparency .default (isDefEq lhsS rhs) then
        if let some rs ← ver (← mkEqRefl rhs) then return some rs
      let pushA (e : Expr) : Simp.SimpM Simp.Step := do
        let some mA ← matchMatcherApp? (alsoCasesOn := true) e | return .continue
        if mA.remaining.isEmpty then return .continue
        let p? ← lambdaBoundedTelescope mA.remaining[0]! 2 fun fys fb => do
          if fys.size != 2 then return none else return some (← inferType fys[0]!,
            ← mkLambdaFVars #[fys[0]!] (← inferType fb), ← mkLambdaFVars #[fys[0]!] fb)
        let some (al, be, fP) := p? | return .continue
        let m'? ← lambdaBoundedTelescope mA.motive mA.discrs.size fun mxs mb => match mb with
          | .forallE _ _ b _ => if mxs.size == mA.discrs.size && !b.hasLooseBVar 0 then
              some <$> mkLambdaFVars mxs b else pure none | _ => pure none
        let some m' := m'? | return .continue
        let r? ← lambdaTelescope mA.motive fun mxs mb => match mb with
          | .forallE _ (.forallE bn bd (.forallE _ bd2 _ _) _) _ _ =>
            some <$> mkLambdaFVars mxs (.lam bn bd bd2 .default) | _ => pure none
        let some rel := r? | return .continue
        let mn := mA.matcherName; let pub := mn ++ `_arg_pusher
        let privOf m := let n := ((Name.mkSimple "_private" ++ m).num 0) ++ pub
          if env.contains n then some n else none
        let some ap := (if env.contains pub then some pub else none) <|>
          (modOf? env c).bind privOf <|> (modOf? env mn).bind privOf | return .continue
        let prf ← withTransparency .all <| mkAppOptM ap
          ((mA.params ++ #[m', al, be, fP, rel] ++ mA.discrs ++ mA.alts).map some)
        let some (_, _, pR) := (← inferType prf).eq? | return .continue
        let r0 : Simp.Result := { expr := pR, proof? := some prf }
        return .continue (some (← r0.addExtraArgs mA.remaining[1:]))
      let mv ← mkFreshExprSyntheticOpaqueMVar eqTy
      let ok ← withTransparency .all do
        let cfg : Simp.Config :=
          { dsimp := false, etaStruct := .none, letToHave := false, singlePass := true }
        let (r, _) ← Simp.main (← mv.mvarId!.getType) (← Simp.mkContext (config := cfg))
          (methods := { pre := pushA })
        let mv' ← applySimpResultToTarget mv.mvarId! (← mv.mvarId!.getType) r
        try mv'.refl; pure true catch _ => pure false
      if !ok then return none else ver (← instantiateMVars mv)
private def chkUR1 (cE : Env) (c : Name) (dv uv : DefinitionVal) :
    CoreM (Option (Array Name)) := do
  if !uv.value.getUsedConstants.all fun n => (isUnsafeRecName? n).all dv.all.contains then
    return none
  let uS := uv.value.replace fun
    | .const n us => (isUnsafeRecName? n).bind fun b =>
        if dv.all.contains b then some (mkConst b us) else none
    | _ => none
  withoutModifyingEnv do
    setEnv (cE.setExporting false)
    try withAtLeastMaxRecDepth 8192 <| MetaM.run' do
      if let some wi := Elab.WF.eqnInfoExt.find? cE c then return ← chkURWF cE c dv uv wi
      let some si := Elab.Structural.eqnInfoExt.find? cE c | return none
      if !dv.value.getUsedConstants.any fun n =>
          isBRecOnRecursor cE n || (cE.find? n matches some (.recInfo _)) then return none
      let mut rP : HashMap Name Nat := {}
      for g in dv.all do
        let some gsi := Elab.Structural.eqnInfoExt.find? cE g | return none
        rP := (rP.insert (mkUnsafeRecName g) gsi.recArgPos).insert g gsi.recArgPos
      let sOk ← lambdaTelescope uv.value fun xs b => if h : si.recArgPos < xs.size then
          chkStructDec cE rP (({} : HashSet FVarId).insert xs[si.recArgPos].fvarId!) {} #[] 2048 b
        else pure false
      if !sOk then return none
      let cC := mkConst c (dv.levelParams.map Level.param)
      let chkEq (curE : Env) (eqN : Name) : MetaM (Option (Array Name)) := do
        let some (.thmInfo tv) := curE.find? eqN | return none
        if tv.levelParams != dv.levelParams then return none
        let tTy? ← forallTelescope tv.type fun xs eqB => match eqB.eq? with
          | some (_, lhs, _) => if lhs != mkAppN cC xs then pure none else
              some <$> (mkEq lhs (mkAppN uS xs) >>= mkForallFVars xs)
          | none => pure none
        let some tTy := tTy? | return none
        return chkPrfK cE curE tv.value tTy
      if let some eqN := findEqDef? cE c then if let some rs ← chkEq cE eqN then return some rs
      if let some eqN ← try getUnfoldEqnFor? (nonRec := false) c catch _ => pure none then
        if let some rs ← chkEq (← getEnv) eqN then return some rs
      -- Fallback for loadExts=false priv envs: prove `∀ xs, c xs = uS xs` via `cases`+`refl`
      let tTy ← forallTelescope dv.type fun xs _ => do
        let eqE ← mkEq (mkAppN cC xs) (mkAppN uS xs); mkForallFVars xs eqE
      let mv ← mkFreshExprSyntheticOpaqueMVar tTy
      let (fvs, mv1) ← mv.mvarId!.intros
      if h : si.recArgPos < fvs.size then
        let gs ← try mv1.cases fvs[si.recArgPos] catch _ => pure #[]
        let rec solveK : Nat → MVarId → MetaM Bool
          | d, g => g.withContext do
            let some (_, l, r) := (← g.getType).eq? | return false
            if (Kernel.isDefEq (← getEnv) (← getLCtx) l r).toOption == some true then
              g.assign (← mkEqRefl l); return true
            let d' + 1 := d | return false
            for ld in ← getLCtx do if !ld.isImplementationDetail then
              if (← whnf ld.type).getAppFn.constName?.any
                  (cE.find? · matches some (.inductInfo _)) then
                let s0 ← saveState
                let ok ← try (← g.cases ld.fvarId).allM (solveK d' ·.mvarId) catch _ => pure false
                if ok then return true else restoreState s0
            return false
        if !gs.isEmpty && (← gs.allM fun g => solveK 1 g.mvarId)
        then return chkPrfK cE (← getEnv) (← instantiateMVars mv) tTy
      return none
    catch _ => pure none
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
      if isPart ci || (isUnsafeRecName? c).isSome || (op && ((ci.isAxiom && !iM) || !(al && isTrOp
          iI cE true c ci))) || (dS && !isPureIS iI cE cfg c) || (tS && (isImpureInitDecl% c ||
          !iM)) || (!op && !dS && !tS && isImpureInitDecl% c && !isExtern cE c && gIB.isNone) then
        opq := pU opq c
      let hasIR := (IR.findEnvDecl cE c matches some (.fdecl ..)) ||
        (cI == 0 && (pe.getModuleIdxFor? c).isSome &&
          (IR.findEnvDecl cE c matches some (.extern _ _ _ { entries := [.opaque] })))
      let isRec := (match ci with | .defnInfo v => v.safety == .safe | _ => false) &&
        !isExtern cE c && gIB.isNone && hasIR
      if !iM && !(op && isTrOp iI cE true c ci) && !isRec && !opq.contains c && !ext.contains c &&
          !uns.contains c && hasLcnfExt cE c then cs := pU cs (c, c, `lcnf_forged_ext)
      if let some imp := gIB then
        if isCtorIdxImpl cE cC c imp ci && !isInitM iI cE imp &&
            !(IR.findEnvDecl cE imp matches some (.fdecl ..)) && hasLcnfExt cE imp then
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
            ((Elab.Structural.eqnInfoExt.find? cE c).isSome ||
              (Elab.WF.eqnInfoExt.find? cE c).isSome)
          | _, _ => false)
        if !okU then opq := (if opq.contains c then opq else pU opq ur) else if !iM then
          if let (.defnInfo dv, .defnInfo uv) := (ci, uci) then
            let mut (urRes, urI) ← if cI > 0 && (pe.checked.get.find? c).isSome &&
                (pe.checked.get.find? ur).isSome then (·, 0) <$> chkUR1 pe c dv uv
              else pure (none, cI)
            if urRes.isNone then do urRes ← chkUR1 cE c dv uv; urI := cI
            if urRes.isNone && cI == 0 && (pe.getModuleIdxFor? c).isSome then
              if let some m := modOf? cE c then
                let (ps', s?) ← getPriv pe ps m; ps := ps'
                if let some (g, p) := s? then do urRes ← chkUR1 p.1 c dv uv; urI := g
            match urRes with
            | none => opq := pU opq ur
            | some pCs =>
              stk := pCs.foldl (fun s d => if skP && isPanicLeaf% d then s else pK s urI d) stk
              stk := uv.value.foldConsts stk fun d s =>
                if (skP && isPanicLeaf% d) || uv.all.contains d then s else pK s cI d
              if let some eqN := findEqDef? cE c then stk := pK stk cI eqN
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
