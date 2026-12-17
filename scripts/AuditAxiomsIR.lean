module
public import Lean
import LeanQbe.T.Native.Std3GuardElab
/-!
IR/LCNF recompilation, `_unsafe_rec` structural/WF verification, and shared purity-policy
helpers factored out of `scripts/AuditAxioms.lean` (`audit_axioms`).
-/
set_option autoImplicit false
namespace AuditAxiomsIR
open Lean
open LeanQbe.T.Native.Std3Guard (allowedStd3Axioms classifySpecialImpl isImpureInitDecl
  isPanicLeaf isPartialPanicSiteName isPureInitStubModule isTrustedMetaName isTrustedOpaqueName)
private def isOrigStub : Option ConstantKind → Bool
  | some .defn | some .thm | some .opaque | some .induct | some .ctor | some .recursor | some .quot
  | none => true | some _ => false
private partial def collectAxiomsGo (qEnv : Environment) (kEnv : Kernel.Environment)
    (axClean : Std.HashSet Name) (stk : Array Name) (seen : Std.HashSet Name)
    (nonStd3 unresolved : Array Name) : Std.HashSet Name × Array Name × Array Name :=
  match stk.back? with
  | none => (seen, nonStd3, unresolved)
  | some c =>
    let stk := stk.pop
    if axClean.contains c || seen.contains c then
      collectAxiomsGo qEnv kEnv axClean stk seen nonStd3 unresolved
    else
      let seen := seen.insert c
      let pushE (s : Array Name) (e : Expr) := e.foldConsts s fun d a =>
        if axClean.contains d || seen.contains d then a else a.push d
      match kEnv.find? c with
      | none => collectAxiomsGo qEnv kEnv axClean stk seen nonStd3 unresolved
      | some ci =>
        let (ns, ur) := if !ci.isAxiom || allowedStd3Axioms.contains c then (nonStd3, unresolved)
          else if (qEnv.getModuleIdxFor? c).isSome && isOrigStub (Lean.getOriginalConstKind? qEnv c)
          then (nonStd3, unresolved.push c) else (nonStd3.push c, unresolved)
        let stk := match ci with
          | .quotInfo _ => stk
          | .inductInfo v => v.ctors.foldl (init := pushE stk v.type) fun s d =>
              if axClean.contains d || seen.contains d then s else s.push d
          | _ => let s1 := pushE stk ci.type; (ci.value? (allowOpaque := true)).elim s1 (pushE s1)
        collectAxiomsGo qEnv kEnv axClean stk seen ns ur
@[noinline] public def collectAxiomsCached (env : Environment) (axClean : Std.HashSet Name)
    (c : Name) := let qE := env.setExporting false
  let (sn, ns, ur) := collectAxiomsGo qE qE.checked.get axClean #[c] {} #[] #[]
  (if ns.isEmpty && ur.isEmpty then sn.fold Std.HashSet.insert axClean else axClean,
    ns.qsort Name.lt, ur.qsort Name.lt)
private def allIdx (n : Nat) (f : Nat → Bool) : Bool := (List.range n).all f
public def getModuleName? (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).bind (env.header.moduleNames[·.toNat]?)
public abbrev KEnvPair := Std.HashSet Name × Kernel.Environment
public initialize checkedKEnvRef : IO.Ref (Option KEnvPair) ← IO.mkRef none
public initialize cleanCompileEnvRef : IO.Ref (Option (Array Name × Environment)) ← IO.mkRef none
public def buildModIdxMap (ms : Array Name) : Std.HashMap Name Nat :=
  ms.size.fold (init := {}) fun i h m => m.insert ms[i] i
public partial def collectModClosure (idxMap : Std.HashMap Name Nat)
    (modData : Array ModuleData) (trustedStd : Std.HashSet Name) (stk : Array Name)
    (mods : Std.HashSet Name) : Std.HashSet Name := match stk.back? with
  | none => mods
  | some m =>
    let stk := stk.pop
    if mods.contains m || !trustedStd.contains m then
      collectModClosure idxMap modData trustedStd stk mods
    else
      let mods := mods.insert m
      let stk := (idxMap[m]?.bind (modData[·]?)).elim stk fun md =>
        md.imports.foldl (init := stk) fun a d =>
          if mods.contains d.module || !trustedStd.contains d.module then a else a.push d.module
      collectModClosure idxMap modData trustedStd stk mods
public def isInitModule (initMods : Std.HashSet Name) (env : Environment) (c : Name) : Bool :=
  (getModuleName? env c).any initMods.contains
public def isOpaqueDecl (env : Environment) (c : Name) (ci : ConstantInfo) : Bool :=
  (ci matches .opaqueInfo _) || Lean.getOriginalConstKind? env c == some .opaque
public def isTrustedOpaque (initMods : Std.HashSet Name) (env : Environment) (alsoWF : Bool)
    (c : Name) (ci : ConstantInfo) : Bool := !ci.isUnsafe &&
  (Lean.Compiler.getImplementedBy? env c).isNone && isTrustedOpaqueName initMods.contains
    (getModuleName? env) alsoWF (env.contains (c ++ `_unsafe_rec)) (Lean.isExtern env c) c
public def isAllowedNonCtorImpl (trustedStd initMods : Std.HashSet Name) (env : Environment)
    (isPriv : Bool) (c imp : Name) (ci : ConstantInfo) : Bool :=
  !ci.isUnsafe && !isOpaqueDecl env c ci && !Lean.isExtern env c && !Lean.isExtern env imp &&
    (Lean.Compiler.getImplementedBy? env imp).isNone &&
    match classifySpecialImpl initMods.contains (getModuleName? env) c imp with
    | 1 => true | 2 => (env.find? imp).elim (!isPriv) (isTrustedOpaque initMods env true imp)
    | 3 => trustedStd.contains `Std.Tactic.BVDecide.Bitblast.BVExpr.Basic &&
        (env.find? imp).any fun
          | .defnInfo v => v.levelParams == ci.levelParams && v.type == ci.type | _ => false
    | _ => false
private def isTrustedInitImplLoop (iM : Std.HashSet Name) (env : Environment) :
    Nat → Std.HashSet Name → Name → Bool
  | 0, _, _ => false
  | fuel + 1, seen, cur => !seen.contains cur && isInitModule iM env cur && !isImpureInitDecl cur &&
    (env.find? cur).any fun ci => (!isOpaqueDecl env cur ci || isTrustedOpaque iM env false cur ci)
      && (Lean.Compiler.getImplementedBy? env cur).elim true
        (isTrustedInitImplLoop iM env fuel (seen.insert cur))
public def isTrustedInitImplementedBy (initMods : Std.HashSet Name) (env : Environment)
    (c impName : Name) (ci : ConstantInfo) : Bool :=
  !ci.isUnsafe && !isOpaqueDecl env c ci && !isImpureInitDecl c && isInitModule initMods env c &&
    isTrustedInitImplLoop initMods env 32 (({} : Std.HashSet Name).insert c) impName
private def peelNLams : Nat → Expr → Option Expr
  | 0, e => some e | k + 1, .lam _ _ b _ => peelNLams k b | _, _ => none
@[noinline] public def isGenuineCtorIdxImpl (env : Environment) (c impName : Name)
    (ci : ConstantInfo) : Bool := match c with
  | .str indName "ctorIdx" => match env.find? indName, ci with
    | some (.inductInfo iv), .defnInfo cv =>
      let mIdx := env.getModuleIdxFor? indName
      if impName != Name.str c "_impl" || iv.isUnsafe || iv.numCtors == 1 || cv.safety != .safe ||
          Lean.isExtern env c || !Lean.isProtected env c || !Lean.isProtected env impName ||
          env.getModuleIdxFor? c != mIdx || env.getModuleIdxFor? impName != mIdx ||
          cv.levelParams != iv.levelParams then false
      else let arity := iv.numParams + iv.numIndices + 1
        (match peelNLams arity cv.value, env.find? impName with
        | some cBody, some (.defnInfo impVal) =>
          let (fn, args, altsStart) := (cBody.getAppFn, cBody.getAppArgs, arity + 1)
          let headOk := fn == Expr.const (mkCasesOnName indName) (Level.one :: iv.levelParams.map
            Level.param) && args.size == altsStart + iv.numCtors && args[arity]! == Expr.bvar 0
          let argsOk := headOk && allIdx iv.numParams (fun j => args[j]! == Expr.bvar (iv.numIndices
            + iv.numParams - j)) && allIdx iv.numIndices (fun k => args[iv.numParams + 1 + k]! ==
              Expr.bvar (iv.numIndices - k)) && allIdx iv.numCtors fun i =>
            match iv.ctors[i]?.bind env.find? with
            | some (.ctorInfo cv') =>
              peelNLams cv'.numFields args[altsStart + i]! == some (.lit (.natVal i)) | _ => false
          argsOk && !Lean.isExtern env impName &&
            (Lean.Compiler.getImplementedBy? env impName).isNone &&
            impVal.levelParams == iv.levelParams && impVal.type == cv.type &&
            impVal.safety == .unsafe && impVal.hints == .opaque &&
            match peelNLams arity impVal.value with
            | some (.app (.app (.const tagFn [_]) indTy) (.bvar 0)) =>
              tagFn == ``getObjTagNat && indTy.getAppFn.constName? == some indName | _ => false
        | _, _ => false)
    | _, _ => false
  | _ => false
private def isGenuineCtorIdxImplTarget (env : Environment) (imp : Name) : Bool := match imp with
  | .str c "_impl" => Lean.Compiler.getImplementedBy? env c == some imp &&
      (env.find? c).any (isGenuineCtorIdxImpl env c imp) | _ => false
public def isPartialPanicSite (tS iM : Std.HashSet Name) (env : Environment) (c : Name) :=
  isPartialPanicSiteName iM.contains (getModuleName? env) c tS.contains
public def pushUnvisitedList (vis : Std.HashSet Name) (stk : Array Name) : List Name → Array Name
  | [] => stk | d :: ds => pushUnvisitedList vis (if vis.contains d then stk else stk.push d) ds
public def pushUsedConsts (vis : Std.HashSet Name) (stk : Array Name) (e : Expr)
    (skipPanic : Bool := false) : Array Name := e.foldConsts stk fun d s =>
  if (skipPanic && isPanicLeaf d) || vis.contains d then s else s.push d
public def isTrustedStdlibMod (trustedStd : Std.HashSet Name) (env : Environment) (c : Name) :
    Bool := (getModuleName? env c).any trustedStd.contains
public def isRecompilableDef (env : Environment) (trustedStd initMods : Std.HashSet Name)
    (c : Name) : Option DefinitionVal :=
  if isTrustedStdlibMod trustedStd env c || Lean.isExtern env c ||
      (Lean.Compiler.getImplementedBy? env c).isSome ||
      !(IR.findEnvDecl env c matches some (.fdecl ..)) then none
  else match env.find? c with
    | some (.defnInfo dv) =>
      if dv.safety == .safe || isGenuineCtorIdxImplTarget env c then some dv else none
    | some (.opaqueInfo ov) => if isTrustedOpaque initMods env false c (.opaqueInfo ov) then
        some { ov with hints := .opaque, safety := .safe } else none | _ => none
public def findEqDefName? (env : Environment) (c : Name) : Option Name :=
  let pub := c ++ `eq_def
  if env.contains pub then some pub else (getModuleName? env c).bind fun m =>
    let priv := ((Name.mkSimple "_private" ++ m).num 0) ++ pub
    if env.contains priv then some priv else none
private def isIndFamilyInfo : ConstantInfo → Bool
  | .inductInfo _ | .ctorInfo _ | .recInfo _ => true | _ => false
public def declGroupRep (decls : Std.HashMap Name ConstantInfo) (n : Name) : Name :=
  match decls[n]? with
  | some (.inductInfo v) => v.all.headD n
  | some (.ctorInfo v) =>
    match decls[v.induct]? with | some (.inductInfo iv) => iv.all.headD v.induct | _ => v.induct
  | some (.recInfo v) => v.all.headD n | _ => n
private def addNodeEdges (decls : Std.HashMap Name ConstantInfo) (g : Name) (isIndFam : Bool)
    (e : Expr) (st : Option Name × Std.HashSet Name × Array Name) :
    Option Name × Std.HashSet Name × Array Name :=
  e.foldConsts st fun d (cyc?, seen, edges) =>
    if cyc?.isSome || !decls.contains d then (cyc?, seen, edges)
    else let gd := declGroupRep decls d
      if gd == g then if isIndFam then (cyc?, seen, edges) else (some g, seen, edges)
      else if seen.contains gd then (cyc?, seen, edges)
      else (none, seen.insert gd, edges.push gd)
private partial def cycleDfsGo (adj : Std.HashMap Name (Array Name))
    (stk : Array (Name × Bool)) (col : Std.HashMap Name UInt8) :
    Option Name × Std.HashMap Name UInt8 :=
  match stk.back? with
  | none => (none, col)
  | some (n, done) =>
    let stk := stk.pop
    if done then cycleDfsGo adj stk (col.insert n 2)
    else match col[n]? with
      | some 2 => cycleDfsGo adj stk col | some _ => (some n, col)
      | none =>
        let stk := (adj[n]?.getD #[]).foldl (init := stk.push (n, true)) fun s d =>
          if col[d]? == some 2 then s else s.push (d, false)
        cycleDfsGo adj stk (col.insert n 1)
public def hasDeclCycle (decls : Std.HashMap Name ConstantInfo) : Option Name :=
  let (selfCyc, adj) := decls.fold (init := (none, ({} : Std.HashMap Name (Array Name))))
    fun (cyc?, adj) n ci => if cyc?.isSome then (cyc?, adj) else
      let g := declGroupRep decls n
      let (isInd, cur) := (isIndFamilyInfo ci, adj[g]?.getD #[])
      let seen0 := cur.foldl (init := ({} : Std.HashSet Name)) (·.insert ·)
      let st1 := addNodeEdges decls g isInd ci.type (none, seen0, cur)
      let st2 := (ci.value? (allowOpaque := true)).elim st1 (addNodeEdges decls g isInd · st1)
      (st2.1, adj.insert g st2.2.2)
  selfCyc <|> (adj.fold (init := (none, ({} : Std.HashMap Name UInt8))) fun (found, col) root _ =>
    if found.isSome || col[root]?.isSome then (found, col)
    else cycleDfsGo adj #[(root, false)] col).1
private def collectStdRoots (env : Environment) (trustedStd : Std.HashSet Name) : Array Name :=
  let (idxMap, modData) := (buildModIdxMap env.header.moduleNames, env.header.moduleData)
  let importedByStd := trustedStd.fold (init := ({} : Std.HashSet Name)) fun acc m =>
    match idxMap[m]? with
    | some i => if h : i < modData.size then modData[i].imports.foldl (init := acc) fun s d =>
        if trustedStd.contains d.module then s.insert d.module else s
      else acc
    | none => acc
  (trustedStd.fold (init := (#[] : Array Name)) fun acc m =>
    if importedByStd.contains m then acc else acc.push m).qsort Name.quickLt
private def collectUsedStdMods (env : Environment) (trustedStd : Std.HashSet Name)
    (decls : Std.HashMap Name ConstantInfo) : Std.HashSet Name := Id.run do
  let mut used : Std.HashSet Name := {}
  if trustedStd.contains `Init.Prelude then used := used.insert `Init.Prelude
  for sp in #[``String.ofList, ``Char.ofNat] do
    if let some m := getModuleName? env sp then if trustedStd.contains m then used := used.insert m
  let addE (acc : Std.HashSet Name) (e : Expr) := e.foldConsts acc fun d s =>
    match getModuleName? env d with
    | some m => if trustedStd.contains m && !s.contains m then s.insert m else s
    | none => s
  for (_, ci) in decls do
    used := addE used ci.type
    if let some v := ci.value? (allowOpaque := true) then used := addE used v
  return used
public def getOrInitCheckedKEnv (env : Environment) (trustedStd : Std.HashSet Name)
    (decls : Std.HashMap Name ConstantInfo) :
    IO (Std.HashSet Name × Kernel.Environment × Bool) := do
  let (usedStd, cached?) := (collectUsedStdMods env trustedStd decls, ← checkedKEnvRef.get)
  if let some (loadedStd, kEnv) := cached? then
    if usedStd.all loadedStd.contains then return (loadedStd, kEnv, false)
  let seeds := cached?.elim usedStd fun (loadedStd, _) => loadedStd.fold (·.insert ·) usedStd
  let closure := collectModClosure (buildModIdxMap env.header.moduleNames) env.header.moduleData
    trustedStd seeds.toArray {}
  let imps := (collectStdRoots env closure).map fun m =>
    ({ module := m, importAll := true } : Import)
  let baseEnv ← importModules imps {} (trustLevel := 0) (loadExts := false) (level := .private)
  return (closure, baseEnv.checked.get, cached?.isSome)
private def collectIRCalls (body : IR.FnBody) : Array Name := Id.run do
  let mut (stk, out) : Array IR.FnBody × Array Name := (#[body], #[])
  while !stk.isEmpty do
    let b := stk.back!; stk := stk.pop
    match b with
    | .vdecl _ _ (.fap f _) n | .vdecl _ _ (.pap f _) n =>
      stk := stk.push n; if !out.contains f then out := out.push f
    | .jdecl _ _ v n => stk := (stk.push n).push v
    | .case _ _ _ alts => stk := alts.foldl (·.push ·.body) stk
    | _ => if !b.isTerminal then stk := stk.push b.body
  return out
private def irOwnerOf (env : Environment) : Name → Name
  | n@(.str p _) | n@(.num p _) => if (env.find? n).isSome then n else irOwnerOf env p | n => n
private def irHasReuse (b : IR.FnBody) : Bool := Id.run do
  let mut s := #[b]
  while !s.isEmpty do
    let c := s.back!; s := s.pop
    match c with
    | .vdecl _ _ (.reset ..) _ | .vdecl _ _ (.reuse ..) _
    | .vdecl _ _ (.isShared _) _ => return true
    | .jdecl _ _ u k => s := (s.push k).push u | .case _ _ _ as => s := as.foldl (·.push ·.body) s
    | _ => if !c.isTerminal then s := s.push c.body
  return false
private partial def collectLcnfCodeConsts (cd : Lean.Compiler.LCNF.Code .pure) (a : Array Name) :
    Array Name := match cd with
  | .let d k => collectLcnfCodeConsts k (match d.value with | .const n _ _ => a.push n | _ => a)
  | .fun d k | .jp d k => collectLcnfCodeConsts k (collectLcnfCodeConsts d.value a)
  | .cases cs => cs.alts.foldl (fun r alt => collectLcnfCodeConsts alt.getCode r) a | _ => a
private def irOwnedBy (env : Environment) (b n : Name) : Bool :=
  (IR.findEnvDecl env b).isSome && match env.getModuleIdxFor? b, env.getModuleIdxFor? n with
  | some mb, some mn => mb == mn && (IR.findEnvDecl env n).isSome &&
      !(IR.getDecls env).any (·.name == n)
  | none, none => (IR.getDecls env).any (·.name == n) | _, _ => false
private def irNormTy : IR.IRType → IR.IRType | .object => .tobject | t => t
private def irNormParams (xs : Array IR.Param) := xs.map fun p => { p with ty := irNormTy p.ty }
private def addArgU (s : Std.HashSet Nat) : IR.Arg → Std.HashSet Nat
  | .var v => s.insert v.idx | .erased => s
private def addArgsU (s : Std.HashSet Nat) (xs : Array IR.Arg) := xs.foldl addArgU s
private def addExprU (s : Std.HashSet Nat) : IR.Expr → Std.HashSet Nat
  | .ctor _ ys | .fap _ ys | .pap _ ys => addArgsU s ys
  | .reuse x _ _ ys | .ap x ys => addArgsU (s.insert x.idx) ys
  | .reset _ x | .proj _ x | .uproj _ x | .sproj _ _ x | .box _ x | .unbox x | .isShared x =>
    s.insert x.idx | .lit _ => s
private partial def irStripAuxGo (env : Environment) (okRed? : Option (Name → Bool))
    (b : IR.FnBody) : IR.FnBody × Array Name × Std.HashSet Nat :=
  let (stmts, term) := b.flatten
  let (term', aux0, u0) : IR.FnBody × Array Name × Std.HashSet Nat := match term with
    | .case t v vt as =>
      let (as', aa, uu) := as.foldl (init := ((#[] : Array IR.Alt), (#[] : Array Name),
          ({} : Std.HashSet Nat).insert v.idx)) fun (r, a, u) x =>
        let (b', ab, ub) := irStripAuxGo env okRed? x.body
        (r.push (x.setBody b'), a ++ ab, ub.fold (·.insert ·) u)
      (.case t v (irNormTy vt) as', aa, uu)
    | .ret y => (term, #[], addArgU {} y)
    | .jmp _ ys => (term, #[], addArgsU {} ys) | _ => (term, #[], {})
  Id.run do
    let mut (k, aux, u, idx) := (term', aux0, u0, stmts.size)
    while idx > 0 do
      idx := idx - 1
      match stmts[idx]! with
      | .inc .. | .dec .. => pure ()
      | .vdecl v t e _ => match okRed? with
        | none => k := .vdecl v (irNormTy t) e k; u := addExprU u e
        | some okR =>
          let isDeadDrop := !u.contains v.idx && match e with
            | .lit _ => true
            | .fap f _ => f == ``Array.mkEmpty || f == ``Array.emptyWithCapacity | _ => false
          if !isDeadDrop then
            let (e', aux') : IR.Expr × Array Name := match e with
              | .fap f xs =>
                let f' := match f with
                  | .str b "_redArg" => if (env.find? b).isSome && okR b then b else f | _ => f
                if (env.find? f').isSome then (.fap f' (xs.filter (· != .erased)), aux)
                else (.fap `_a xs, aux.push f)
              | .pap f xs => if (env.find? f).isSome then (e, aux) else (.pap `_a xs, aux.push f)
              | _ => (e, aux)
            k := .vdecl v (irNormTy t) e' k; aux := aux'; u := addExprU u e'
      | .jdecl j p v _ =>
        let (v', av, uv) := irStripAuxGo env okRed? v
        k := .jdecl j (irNormParams p) v' k; aux := av ++ aux; u := uv.fold (·.insert ·) u
      | .set x i y _ => k := .set x i y k; u := addArgU (u.insert x.idx) y
      | .uset x i y _ => k := .uset x i y k; u := (u.insert x.idx).insert y.idx
      | .sset x i o y t _ => k := .sset x i o y t k; u := (u.insert x.idx).insert y.idx
      | .setTag x i _ => k := .setTag x i k; u := u.insert x.idx
      | .del x _ => k := .del x k; u := u.insert x.idx
      | _ => pure ()
    return (k, aux, u)
private partial def unboxRet (rR : IR.IRType) : IR.FnBody → Option IR.FnBody
  | .vdecl v _ (.box t w) (.ret (.var z)) => if v==z && t==rR then some (.ret (.var w)) else none
  | .jdecl j p u k => .jdecl j p <$> unboxRet rR u <*> unboxRet rR k | .ret _ => none
  | .case n x t as => .case n x t <$> as.mapM fun a => a.setBody <$> unboxRet rR a.body
  | b@(.jmp ..) | b@(.unreachable) => some b | b => b.setBody <$> unboxRet rR b.body
private def redArgOk (env : Environment) (iM : Std.HashSet Name) (b : Name) : Bool :=
  let (r, gD) := (b ++ `_redArg, Lean.Compiler.LCNF.getDeclCore? env Lean.Compiler.LCNF.monoExt)
  let aOk (x y : Array IR.Param) := y.size<x.size || (y.size==1 && y[0]!.ty matches .erased|.void)
  let (mB, mR) := (gD b, gD r); let inl := mB.any (·.inlineAttr? == some .inline)
  let mC := inl && mR.isSome && mB.any fun d =>
    if let .code cd := d.value then (collectLcnfCodeConsts cd #[]).contains r else false
  let kp (xs : Array IR.Param) u := irNormParams (xs.filter (u.contains ·.x.idx))
  let c1 q rB rR := (if let .str p s := q then p==b && s.startsWith "_closed_" else false) &&
    irOwnedBy env b q && if let some (.fdecl _ #[] r0 (.vdecl x _ (.fap f xs) (.ret (.var z))) _) :=
    IR.findEnvDecl env q then f==r && x==z && xs.all (· == .erased) && irNormTy rB == irNormTy r0 &&
    irNormTy r0 == irNormTy rR else false
  let clOk rB rR bB := match (irStripAuxGo env none bB).1 with
    | .vdecl x _ (.fap q #[]) (.ret (.var z)) => x==z && c1 q rB rR | _ => false
  let eqS xB rB bB xR rR bR :=
    let (b1, _, u1) := irStripAuxGo env none bB; let (b2, _, u2) := irStripAuxGo env none bR
    let eq k1 := (IR.addParamsRename ∅ (kp xB u1) (kp xR u2)).any (IR.FnBody.alphaEqv · k1 b2)
    if irNormTy rB == irNormTy rR then eq b1 else (rB matches .object|.tobject) && rR.isScalar &&
      (unboxRet rR b1).any eq
  irOwnedBy env b r && match IR.findEnvDecl env b, IR.findEnvDecl env r with
  | some (.fdecl _ xB rB bB _), some (.fdecl _ xR rR bR _) => aOk xB xR && (mC ||
      (mB.isNone && mR.isNone && (collectIRCalls bB == #[r] || clOk rB rR bB)) ||
      (inl && eqS xB rB bB xR rR bR))
  | some (.extern _ xB _ _), some (.fdecl _ xR _ _ _) => isInitModule iM env b && aOk xB xR && mC
  | some (.fdecl _ xB _ _ _), some (.extern _ xR _ { entries := [.opaque] }) => aOk xB xR && mC
  | some (.extern _ xB _ { entries := [.opaque] }), some (.extern _ xR _ e) =>
      e.entries == [.opaque] && aOk xB xR && (inl || mB.isNone && mR.isNone) | _, _ => false
private def irStripAux (env : Environment) (iM : Std.HashSet Name) (b : IR.FnBody) :=
  let (b', a, _) := irStripAuxGo env (some (redArgOk env iM)) b; (b', a)
private abbrev JmpLog := Std.HashMap (Nat × Nat) (Array (Array IR.Arg × Array IR.Arg))
private def renIRArg (ρ : IR.IndexRenaming) : IR.Arg → IR.Arg
  | .var v => .var ⟨ρ.getD v.idx v.idx⟩ | .erased => .erased
private partial def findJpPerm (p0 p1 : Array IR.Param)
    (sites : Array (Array IR.Arg × Array IR.Arg)) (tryBody : IR.IndexRenaming → Option JmpLog)
    (ρ : IR.IndexRenaming) (i : Nat) (used : Array Bool) (fuel : Nat) : Option JmpLog × Nat :=
  if fuel == 0 then (none, 0)
  else if h : i < p0.size then
    let rec loop (j rem : Nat) : Option JmpLog × Nat :=
      if rem == 0 then (none, 0)
      else if hj : j < p1.size then
        if !used[j]! && p0[i].ty == p1[j].ty &&
            sites.all (fun (a0, a1) => a0[i]! == a1[j]!) then
          let ρ' := IR.addVarRename ρ p0[i].x.idx p1[j].x.idx
          let (res?, rem') := findJpPerm p0 p1 sites tryBody ρ' (i + 1) (used.set! j true) rem
          if res?.isSome then (res?, rem') else loop (j + 1) rem'
        else loop (j + 1) rem
      else (none, rem)
    loop 0 fuel
  else (tryBody ρ, fuel - 1)
private partial def irBodyEq (ρ0 : IR.IndexRenaming) (jMap : Std.HashMap Nat Nat)
    (jmps0 : JmpLog) (b0_init b1_init : IR.FnBody) : Option JmpLog := Id.run do
  let mut (ρ, b0, b1) := (ρ0, b0_init, b1_init)
  while true do
    match b0, b1 with
    | .vdecl x0 t0 v0 k0, .vdecl x1 t1 v1 k1 =>
      if !(t0 == t1 && IR.aeqv ρ v0 v1) then return none
      ρ := IR.addVarRename ρ x0.idx x1.idx; b0 := k0; b1 := k1
    | .set x0 i0 y0 k0, .set x1 i1 y1 k1 =>
      if !(IR.aeqv ρ x0 x1 && i0 == i1 && IR.aeqv ρ y0 y1) then return none else b0 := k0; b1 := k1
    | .uset x0 i0 y0 k0, .uset x1 i1 y1 k1 =>
      if !(IR.aeqv ρ x0 x1 && i0 == i1 && IR.aeqv ρ y0 y1) then return none else b0 := k0; b1 := k1
    | .sset x0 i0 o0 y0 t0 k0, .sset x1 i1 o1 y1 t1 k1 =>
      if !(IR.aeqv ρ x0 x1 && i0 == i1 && o0 == o1 && IR.aeqv ρ y0 y1 && t0 == t1) then return none
      b0 := k0; b1 := k1
    | .setTag x0 i0 k0, .setTag x1 i1 k1 =>
      if !(IR.aeqv ρ x0 x1 && i0 == i1) then return none else b0 := k0; b1 := k1
    | .del x0 k0, .del x1 k1 => if !(IR.aeqv ρ x0 x1) then return none else b0 := k0; b1 := k1
    | .jdecl j0 p0 v0 k0, .jdecl j1 p1 v1 k1 =>
      if p0.size != p1.size then return none
      let some jmps1 := irBodyEq ρ (jMap.insert j0.idx j1.idx) jmps0 k0 k1 | return none
      let (sites, jmps2) := (jmps1[(j0.idx, j1.idx)]?.getD #[], jmps1.erase (j0.idx, j1.idx))
      let tryV (ρv : IR.IndexRenaming) := irBodyEq ρv jMap jmps2 v0 v1
      if allIdx p0.size (fun i => p0[i]!.ty == p1[i]!.ty) &&
          sites.all fun (a0, a1) => a0 == a1 then
        let mut ρId := ρ
        for i in [:p0.size] do ρId := IR.addVarRename ρId p0[i]!.x.idx p1[i]!.x.idx
        if let some r := tryV ρId then return some r
      return (findJpPerm p0 p1 sites tryV ρ 0 (Array.replicate p1.size false) 32).1
    | .case n0 x0 _ alts0, .case n1 x1 _ alts1 =>
      if !(n0 == n1 && IR.aeqv ρ x0 x1 && alts0.size == alts1.size) then return none
      let mut jmps := jmps0
      for i in [:alts0.size] do match alts0[i]!, alts1[i]! with
        | .ctor c0 a0, .ctor c1 a1 =>
          if c0 != c1 then return none
          let some j' := irBodyEq ρ jMap jmps a0 a1 | return none
          jmps := j'
        | .default a0, .default a1 =>
          let some j' := irBodyEq ρ jMap jmps a0 a1 | return none
          jmps := j'
        | _, _ => return none
      return some jmps
    | .jmp j0 ys0, .jmp j1 ys1 =>
      if ys0.size != ys1.size || jMap[j0.idx]?.getD j0.idx != j1.idx then return none
      return some (jmps0.insert (j0.idx, j1.idx)
        ((jmps0[(j0.idx, j1.idx)]?.getD #[]).push (ys0.map (renIRArg ρ), ys1)))
    | .ret y0, .ret y1 => return if IR.aeqv ρ y0 y1 then some jmps0 else none
    | .unreachable, .unreachable => return some jmps0 | _, _ => return none
  return none
private partial def irSubgraphEqGo (env : Environment) (initMods : Std.HashSet Name)
    (newMap : Std.HashMap Name IR.Decl) (stk : Array (Name × Name))
    (vis : Std.HashSet (Name × Name)) : Option (Std.HashSet (Name × Name)) :=
  match stk.back? with
  | none => some vis
  | some (n0, n1) =>
    let stk := stk.pop
    if vis.contains (n0, n1) then irSubgraphEqGo env initMods newMap stk vis
    else
      let vis := vis.insert (n0, n1)
      match IR.findEnvDecl env n0, newMap[n1]? with
      | some (.fdecl _ x0 t0 b0 _), some (.fdecl _ x1 t1 b1 _) =>
        match if irNormTy t0 == irNormTy t1 then
            IR.addParamsRename ∅ (irNormParams x0) (irNormParams x1) else none with
        | none => none
        | some ρ =>
          let ((b0', a0), (b1', a1)) := (irStripAux env initMods b0, irStripAux env initMods b1)
          if a0.size != a1.size || (irBodyEq ρ {} {} b0' b1').isNone then none else
            let (ok, stk') := (a0.zip a1).foldl (init := (true, stk)) fun (ok, s) (f0, f1) =>
              if !ok then (false, s) else if newMap.contains f1 then (true, s.push (f0, f1))
              else if f0 == f1 then (true, s) else (false, s)
            if !ok then none else irSubgraphEqGo env initMods newMap stk' vis
      | some (.extern _ x0 t0 e0), some (.extern _ x1 t1 e1) =>
        if irNormTy t0 != irNormTy t1 || e0.entries != e1.entries ||
            (IR.addParamsRename ∅ (irNormParams x0) (irNormParams x1)).isNone then none
        else irSubgraphEqGo env initMods newMap stk vis
      | _, _ => none
private def irDeclTopEqVis (env : Environment) (initMods : Std.HashSet Name)
    (newMap : Std.HashMap Name IR.Decl) (c : Name) : Option (Std.HashSet Name) :=
  let roots := #[c, c ++ `_boxed, c ++ `_redArg, c ++ `_redArg ++ `_boxed].filter fun r =>
    r == c || (IR.findEnvDecl env r).isSome
  (irSubgraphEqGo env initMods newMap (roots.map fun r => (r, r)) {}).map fun vis =>
    vis.fold (init := ({} : Std.HashSet Name)) fun s (n0, _) => s.insert n0
private def irDeclTopEq (env : Environment) (initMods : Std.HashSet Name)
    (newMap : Std.HashMap Name IR.Decl) (c : Name) : Bool :=
  (irDeclTopEqVis env initMods newMap c).isSome
private def isCompilerAuxSuffix (s : String) : Bool :=
  s == "_redArg" || s == "_boxed" || s.startsWith "_lam_" || s.startsWith "_closed_" ||
  s.startsWith "spec_" || s.startsWith "_spec_" || s.startsWith "_elam_" ||
  s.startsWith "_boxed_const_"
private def nameHasAtOrDot : Name → Bool
  | .str p s => s == "_at_" || s.contains '.' || nameHasAtOrDot p
  | .num p _ => nameHasAtOrDot p | .anonymous => false
private def isCompilerAuxOf (a n : Name) : Bool :=
  if n == a then true
  else if a.isPrefixOf n then
    let rec firstAfter : Name → Option (Sum String Nat)
      | .str p s => if p == a then some (.inl s) else firstAfter p
      | .num p k => if p == a then some (.inr k) else firstAfter p | .anonymous => none
    match firstAfter n with
    | some (.inl s) => isCompilerAuxSuffix s | some (.inr _) => true | none => false
  else if nameHasAtOrDot n then (n.toString.splitOn s!"._at_.{a}.").length > 1 else false
private def isOwnAuxName (roots : List Name) (n : Name) : Bool := roots.any (isCompilerAuxOf · n)
private def nameAfterLastAt (n : Name) : Option Name :=
  let rec toComps : Name → List (Sum String Nat) → List (Sum String Nat)
    | .anonymous, acc => acc | .str p s, acc => toComps p (.inl s :: acc)
    | .num p k, acc => toComps p (.inr k :: acc)
  let rec splitLastAt (rem cur : List (Sum String Nat)) (found : Bool) :
      Option (List (Sum String Nat)) := match rem with
    | [] => if found then some cur.reverse else none
    | .inl "_at_" :: rest => splitLastAt rest [] true
    | x :: rest => splitLastAt rest (x :: cur) found
  (splitLastAt (toComps n []) [] false).map fun tail =>
    tail.foldl (init := Name.anonymous) fun a c =>
      match c with | .inl s => .str a s | .inr k => .num a k
private def ownerOfAuxInMod (env : Environment) (mIdx : ModuleIdx) (nm : Name) : Option Name :=
  if (env.find? nm).isSome then if env.getModuleIdxFor? nm == some mIdx then some nm else none
  else
    let base := (nameAfterLastAt nm).getD nm
    let own := irOwnerOf env base
    if (env.find? own).isSome && env.getModuleIdxFor? own == some mIdx &&
        (isCompilerAuxOf own base || isCompilerAuxOf own nm) then some own else none
private def filterNonStdExtToFdecl {α β σ : Type} [Inhabited σ]
    (ext : PersistentEnvExtension α β σ) (nameOf : α → Name) (env : Environment)
    (trustedStd initMods : Std.HashSet Name) (keepOpq : Bool) (acc : Environment) : Environment :=
  let (modNames, ee) := (env.header.moduleNames, ext.toEnvExtension)
  let s := ee.getState (asyncMode := .sync) acc
  let es := s.importedEntries.mapIdx fun i a =>
    if (modNames[i]?).any trustedStd.contains then a
    else a.filter fun x =>
      let nm := nameOf x
      (IR.findEnvDecl env nm matches some (.fdecl ..)) &&
        (ownerOfAuxInMod env i nm).any fun o =>
          (keepOpq || !(env.find? o matches some (.opaqueInfo _))) &&
          (isRecompilableDef env trustedStd initMods o).isSome
  ee.setState (asyncMode := .sync) (log := .unlogged) acc { s with importedEntries := es }
private def getOrMkCleanCompileEnv (env : Environment) (trustedStd initMods : Std.HashSet Name) :
    IO Environment := do
  let modNames := env.header.moduleNames
  if let some (cachedMods, ce) ← cleanCompileEnvRef.get then
    if cachedMods == modNames then return ce
  let (csExt, ee) := (Lean.Compiler.CSimp.ext.ext, Lean.Compiler.CSimp.ext.ext.toEnvExtension)
  let es := (ee.getState (asyncMode := .sync) env).importedEntries.mapIdx fun i a =>
    if (modNames[i]?).any initMods.contains then a else #[]
  let st ← csExt.addImportedFn es { env := env, opts := {} }
  let env1 := ee.setState (asyncMode := .sync) (log := .unlogged) env
    { importedEntries := es, state := st }
  let env1b ← (← persistentEnvExtensionsRef.get).foldlM (init := env1) fun acc x => do
    if Lean.privateToUserName x.name == `Lean.Compiler.LCNF.Specialize.specCacheExt then
      let xee := x.toEnvExtension
      let xes := (xee.getState (asyncMode := .sync) acc).importedEntries.map fun _ => #[]
      let xst ← x.addImportedFn xes { env := acc, opts := {} }
      pure <| xee.setState (asyncMode := .sync) (log := .unlogged) acc
        { importedEntries := xes, state := xst }
    else pure acc
  let fExt := fun {α β σ} [Inhabited σ] (ext : PersistentEnvExtension α β σ) n k e =>
    filterNonStdExtToFdecl ext n env trustedStd initMods k e
  let e2 := fExt Lean.Compiler.LCNF.impureSigExt (·.name) true
    (fExt Lean.Compiler.LCNF.monoExt (·.name) false
      (fExt Lean.Compiler.LCNF.baseExt (·.name) false env1b))
  let ce := Lean.Compiler.LCNF.impureExt.setState
    (Lean.Compiler.LCNF.auxDeclCacheExt.toEnvExtension.setState
      (closedTermCacheExt.setState e2 {}) ([], {})) {}
  cleanCompileEnvRef.set (some (modNames, ce)); return ce
private def runLcnfPasses (inP outP : Lean.Compiler.LCNF.Purity)
    (ps : Array Lean.Compiler.LCNF.Pass) (ds : Array (Lean.Compiler.LCNF.Decl inP)) :
    Lean.Compiler.LCNF.CompilerM (Array (Lean.Compiler.LCNF.Decl outP)) := do
  let mut st : (pu : Lean.Compiler.LCNF.Purity) × Array (Lean.Compiler.LCNF.Decl pu) := ⟨inP, ds⟩
  for p in ps do
    let ds' ← Lean.Compiler.LCNF.withPhase p.phase do
      st.1.withAssertPurity p.phase.toPurity fun h => p.run (h ▸ st.2)
    st := ⟨_, ds'⟩
  return st.1.withAssertPurity outP fun h => h ▸ st.2
private def shouldRecompileFdecl (env : Environment) (c : Name) : CoreM Bool := do
  if ← Lean.Compiler.LCNF.shouldGenerateCode c then return true
  if !Lean.isSparseCasesOn env c || Lean.Compiler.hasMacroInlineAttribute env c ||
      Lean.isCasesOnRecursor env c then return false
  let some (.defnInfo dv) := env.find? c | return false
  return !(← (Meta.isProp dv.type <||> Meta.isTypeFormerType dv.type).run') &&
    !(← Lean.Meta.isMatcher c) && !(← Lean.Meta.isMatcherLike c)
private def compileToIRDirect (declNames : Array Name) (forceNames : List Name := []) :
    CoreM (Array IR.Decl) :=
  Lean.Compiler.LCNF.CompilerM.run <| withAtLeastMaxRecDepth 8192 do
    let declNames ← declNames.filterM fun a =>
      if forceNames.contains a then pure true else Lean.Compiler.LCNF.shouldGenerateCode a
    if declNames.isEmpty then return #[]
    let decls := Lean.Compiler.LCNF.markRecDecls (← declNames.mapM Lean.Compiler.LCNF.toDecl)
    let mgr := Lean.Compiler.LCNF.builtinPassManager
    let decls ← runLcnfPasses .pure .pure mgr.basePasses decls
    let decls ← runLcnfPasses .pure .pure mgr.monoPasses decls
    let sccs ← Lean.Compiler.LCNF.splitScc decls
    let mut out : Array IR.Decl := #[]
    for scc in sccs do
      let scc ← runLcnfPasses .pure .impure mgr.monoPassesNoLambda scc
      let irDs ← Lean.Compiler.LCNF.withPhase .impure do
        IR.toIR (← runLcnfPasses .impure .impure mgr.impurePasses scc)
      out := out ++ irDs
    return out
private def stripExtModAux {α β σ : Type} [Inhabited σ]
    (ext : PersistentEnvExtension α β σ) (nameOf : α → Name) (e : Environment)
    (modIdx : ModuleIdx) (roots : List Name) : Environment :=
  let (ee, i) := (ext.toEnvExtension, modIdx.toNat)
  let s := ee.getState (asyncMode := .sync) e
  if h : i < s.importedEntries.size then
    let filtered := s.importedEntries[i].filter fun x => !isOwnAuxName roots (nameOf x)
    ee.setState (asyncMode := .sync) (log := .unlogged) e
      { s with importedEntries := s.importedEntries.set i filtered }
  else e
private def normAllDecls (c : Name) (dv : DefinitionVal) : List Name :=
  if dv.all.contains c then dv.all else c :: dv.all
private def lcnfDeclAlphaEq (d0 d1 : Lean.Compiler.LCNF.Decl .pure) : Bool :=
  d0.levelParams == d1.levelParams &&
  match d0.value, d1.value with
  | .code c0, .code c1 =>
    (Lean.Compiler.LCNF.AlphaEqv.withParams d0.params d1.params
      (Lean.Compiler.LCNF.AlphaEqv.eqv c0 c1)).run {}
  | .extern e0, .extern e1 => e0 == e1 | _, _ => false
private def impureExprToIRType? (e : Expr) : Option IR.IRType :=
  match e with
  | .const ``Float [] => some .float | .const ``Float32 [] => some .float32
  | .const ``UInt8 [] => some .uint8 | .const ``UInt16 [] => some .uint16
  | .const ``UInt32 [] => some .uint32 | .const ``UInt64 [] => some .uint64
  | .const ``USize [] => some .usize | .const ``lcErased [] => some .erased
  | .const `obj [] => some .object | .const `tobj [] => some .tobject
  | .const `tagged [] => some .tagged | .const ``lcVoid [] => some .void | _ => none
private def impureSigMatchesIR (s0 : Lean.Compiler.LCNF.Signature .impure) (d : IR.Decl) : Bool :=
  match d with
  | .fdecl _ xs rty _ _ =>
    impureExprToIRType? s0.type == some rty && s0.params.size == xs.size &&
    allIdx xs.size fun k =>
      impureExprToIRType? s0.params[k]!.type == some xs[k]!.ty &&
      s0.params[k]!.borrow == xs[k]!.borrow
  | _ => false
private def collectLcnfAuxClosure (env : Environment) (trustedStd : Std.HashSet Name)
    (owners seeds : List Name) : List Name := Id.run do
  let mut (vis, stk, out) : Std.HashSet Name × Array Name × List Name := ({}, seeds.toArray, [])
  while !stk.isEmpty do
    let x := stk.back!; stk := stk.pop
    if vis.contains x then continue
    vis := vis.insert x; out := x :: out
    let rx := x ++ `_redArg
    if !vis.contains rx &&
        (Lean.Compiler.LCNF.getDeclCore? env Lean.Compiler.LCNF.monoExt rx).isSome then
      stk := stk.push rx
    for ext in #[Lean.Compiler.LCNF.baseExt, Lean.Compiler.LCNF.monoExt] do
      if let some d := Lean.Compiler.LCNF.getDeclCore? env ext x then
        if let .code cd := d.value then
          for n in collectLcnfCodeConsts cd #[] do
            if !vis.contains n && (env.find? n).isNone && !isTrustedStdlibMod trustedStd env n &&
                owners.contains (irOwnerOf env ((nameAfterLastAt n).getD n)) then
              stk := stk.push n
  return out.reverse
private def compileLcnfPhaseToIR (env : Environment) (isBase : Bool)
    (ds : Array (Lean.Compiler.LCNF.Decl .pure)) (opts : Options) (noExtract := false) :
    IO (Std.HashMap Name IR.Decl) := do
  let ctx : Core.Context := { fileName := "<audit-lcnf>", fileMap := default, options := opts }
  let (irDs, _) ← (Core.CoreM.toIO (ctx := ctx) (s := { env })) <|
      Lean.Compiler.LCNF.CompilerM.run <| withAtLeastMaxRecDepth 8192 do
    let ds ← Lean.Compiler.LCNF.cleanup ds
    let mgr := Lean.Compiler.LCNF.builtinPassManager
    let sccs ← if isBase then
        ds.forM (·.saveBase)
        let d1 ← runLcnfPasses .pure .pure
          (#[Lean.Compiler.LCNF.simp, Lean.Compiler.LCNF.toMono] ++ mgr.monoPasses) ds
        Lean.Compiler.LCNF.splitScc d1
      else ds.forM (·.saveMono); Lean.Compiler.LCNF.splitScc ds
    let monoTail := if isBase then mgr.monoPassesNoLambda
      else if noExtract then #[Lean.Compiler.LCNF.toImpure]
      else #[Lean.Compiler.LCNF.extractClosed, Lean.Compiler.LCNF.toImpure]
    let mut out : Array IR.Decl := #[]
    for scc in sccs do
      let scc ← runLcnfPasses .pure .impure monoTail scc
      let chunk ← Lean.Compiler.LCNF.withPhase .impure do
        IR.toIR (← runLcnfPasses .impure .impure mgr.impurePasses scc)
      out := out ++ chunk
    return out
  return irDs.foldl (init := ({} : Std.HashMap Name IR.Decl)) fun acc d => acc.insert d.name d
private def checkStoredLcnf (env cleanEnv e1 : Environment) (trustedStd initMods : Std.HashSet Name)
    (newMap : Std.HashMap Name IR.Decl) (irVis : Std.HashSet Name) (recompDecls : List Name)
    (opts : Options) : IO Bool := do
  let topCands := recompDecls.flatMap fun a =>
    if (IR.findEnvDecl env (a ++ `_redArg)).isSome then [a, a ++ `_redArg] else [a]
  let ownIr := irVis.toList.filter fun n =>
    recompDecls.contains (irOwnerOf env ((nameAfterLastAt n).getD n))
  let allCands := collectLcnfAuxClosure env trustedStd recompDecls (topCands ++ ownIr)
  for a in allCands do
    if let some s0 := Lean.Compiler.LCNF.getSigCore? env Lean.Compiler.LCNF.impureSigExt a then
      let refDecl? := if topCands.contains a then newMap[a]? else IR.findEnvDecl env a
      if !(refDecl?.any (impureSigMatchesIR s0 ·)) then return false
  let stripNames (ext : Lean.Compiler.LCNF.DeclExt .pure) (rm : Std.HashSet Name)
      (e : Environment) : Environment :=
    let ee := ext.toEnvExtension
    let s := ee.getState (asyncMode := .sync) e
    let es := s.importedEntries.map fun arr =>
      if arr.any fun x => rm.contains x.name then arr.filter fun x => !rm.contains x.name else arr
    ee.setState (asyncMode := .sync) (log := .unlogged) e { s with importedEntries := es }
  let isClosedAux : Name → Bool | .str _ s => s.startsWith "_closed_" | _ => false
  let chkPhase (isBase : Bool) (ext : Lean.Compiler.LCNF.DeclExt .pure) : IO Bool := do
    let stored := allCands.filterMap fun a => (Lean.Compiler.LCNF.getDeclCore? env ext a).map (a, ·)
    if stored.isEmpty then return true
    if stored.any fun (a, d0) => (env.find? a matches some (.opaqueInfo _)) &&
        d0.inlineAttr?.isSome then return false
    let st1 := ext.getState e1
    if stored.all fun (a, d0) => (st1.find? a).any (lcnfDeclAlphaEq d0 ·) then return true
    let chkGroup (grp : List (Name × Lean.Compiler.LCNF.Decl .pure)) (noExt : Bool) : IO Bool := do
      if grp.isEmpty then return true
      let rm := grp.foldl (init := ({} : Std.HashSet Name)) fun s (a, _) => s.insert a
      let runEnv := if isBase then stripNames Lean.Compiler.LCNF.monoExt rm
        (stripNames Lean.Compiler.LCNF.baseExt rm cleanEnv) else cleanEnv
      let irM ← compileLcnfPhaseToIR runEnv isBase (grp.toArray.map (·.2)) opts noExt
      return grp.all fun (a, _) => irM.contains a && irDeclTopEq env initMods irM a
    if isBase then chkGroup stored false
    else
      let (cls, main) := stored.partition fun (a, _) => isClosedAux a
      if !(← chkGroup main false) then return false
      chkGroup cls true
  if !(← chkPhase true Lean.Compiler.LCNF.baseExt) then return false
  chkPhase false Lean.Compiler.LCNF.monoExt
private def sigModRoots (env : Environment) (trustedStd : Std.HashSet Name)
    (used : Std.HashSet Name) : Array Import :=
  let stdC := collectModClosure (buildModIdxMap env.header.moduleNames) env.header.moduleData
    trustedStd used.toArray {}
  (collectStdRoots env stdC).map fun m => ({ module := m, importAll := true } : Import)
private def verifyProofInKEnv (env curEnv : Environment) (trustedStd : Std.HashSet Name)
    (kEnv? : Option Kernel.Environment) (prf ty : Expr) : IO Bool := do
  let (_, badAx) := prf.getUsedConstants.foldl (init := (({} : Std.HashSet Name), false))
    fun (ac, bad) d => if bad then (ac, true) else
      let (ac', ns, unr) := collectAxiomsCached curEnv ac d; (ac', !ns.isEmpty || !unr.isEmpty)
  if badAx then return false
  let checkIn (ke : Kernel.Environment) : Bool :=
    let e := Environment.ofKernelEnv ke
    match Kernel.check e {} prf with
    | .ok kt => (Kernel.isDefEq e {} kt ty).toOption == some true | .error _ => false
  if let some ke := kEnv? then if checkIn ke then return true
  let mut (stk, seen, closure) : Array Name × Std.HashSet Name × Std.HashMap Name ConstantInfo :=
    (prf.getUsedConstants ++ ty.getUsedConstants, {}, {})
  while !stk.isEmpty do
    let d := stk.back!; stk := stk.pop
    if seen.contains d || isTrustedStdlibMod trustedStd env d then continue
    seen := seen.insert d
    let some ci := curEnv.find? d | return false
    if ci.isUnsafe || (match ci with | .defnInfo v => v.safety == .partial | _ => false) ||
        (ci.isAxiom && !allowedStd3Axioms.contains d) then return false
    closure := closure.insert d ci; stk := pushUsedConsts seen stk ci.type
    if let some v := ci.value? (allowOpaque := true) then stk := pushUsedConsts seen stk v
    stk := match ci with
      | .inductInfo v => pushUnvisitedList seen (pushUnvisitedList seen stk v.all) v.ctors
      | .ctorInfo v => if seen.contains v.induct then stk else stk.push v.induct
      | .recInfo v | .defnInfo v => pushUnvisitedList seen stk v.all | _ => stk
  if (hasDeclCycle closure).isSome then return false
  try
    let mut used := collectUsedStdMods env trustedStd closure
    for d in prf.getUsedConstants ++ ty.getUsedConstants do
      if let some m := getModuleName? env d then if trustedStd.contains m then used := used.insert m
    let (loadedStd, baseK0, _) ← getOrInitCheckedKEnv env trustedStd closure
    let needFresh := !used.all loadedStd.contains || closure.fold (init := false) fun b k ci =>
      b || (!ci.isAxiom && (baseK0.find? k).any (·.isAxiom))
    let baseK ← if needFresh then do
        let bE ← importModules (sigModRoots env trustedStd used) {} (trustLevel := 0)
          (loadExts := false) (level := .private)
        pure bE.checked.get
      else pure baseK0
    let toRep := closure.fold (init := ({} : Std.HashMap Name ConstantInfo)) fun m k v =>
      if (baseK.find? k).isSome then m else m.insert k v
    let ke' ← if toRep.isEmpty then pure baseK else Kernel.Environment.replay toRep baseK
    return checkIn ke'
  catch _ => return false
private partial def checkStructDecrease (env : Environment) (recPos : Std.HashMap Name Nat)
    (origs smaller : Std.HashSet FVarId) (smallCtors : Array (Bool × Expr × Name × Array FVarId))
    (fuel : Nat) (e : Expr) : MetaM Bool := do
  if fuel == 0 then return false
  let mut e := e.consumeMData
  while e.isHeadBetaTarget do e := e.headBeta.consumeMData
  let isOrig (arg : Expr) : Bool := match arg.consumeMData with
    | .fvar fv => origs.contains fv | _ => false
  let rec eqC : Nat → Expr → Expr → Bool
    | 0, _, _ => false
    | d + 1, a, b => let (a, b) := (a.consumeMData, b.consumeMData); a == b ||
      (match a, a.getAppFn.consumeMData with
      | .app .., .const cn _ => (env.find? cn).any fun ci => match ci with
        | .ctorInfo cv => let as := a.getAppArgs; as.size == cv.numParams + cv.numFields &&
          smallCtors.any fun (_, sm, scn, sfvs) => scn == cn && sm.consumeMData == b &&
            sfvs.size == cv.numFields && allIdx cv.numFields fun k =>
              eqC d as[cv.numParams + k]! (.fvar sfvs[k]!)
        | _ => false
      | _, _ => false)
  let rec isSmallAux : Nat → Expr → Bool
    | 0, _ => false
    | d + 1, arg => match arg.consumeMData with
      | .fvar fv => smaller.contains fv | .proj _ _ s => isOrig s || isSmallAux d s
      | a@(.app ..) => match a.getAppFn.consumeMData, a.getAppArgs with
        | .fvar fv, _ => smaller.contains fv
        | .const cn _, as => if (#[``Eq.rec,``Eq.ndrec].contains cn && as.size == 6) ||
            (#[``cast,``Eq.mp,``Eq.mpr].contains cn && as.size == 4) then isSmallAux d as[3]!
          else if #[``Eq.recOn,``Eq.ndrecOn].contains cn && as.size == 6 then isSmallAux d as[5]!
          else (env.find? cn).any fun ci => match ci with
            | .ctorInfo cv => as.size == cv.numParams + cv.numFields &&
              smallCtors.any fun (sM, _, scn, sfvs) => sM && scn == cn &&
                sfvs.size == cv.numFields && allIdx cv.numFields fun k =>
                  eqC d as[cv.numParams + k]! (.fvar sfvs[k]!)
            | _ => false
        | _, _ => false
      | _ => false
  let isSmall := isSmallAux 16
  let checkAlt (alt : Expr) (nFields nBinders : Nat) (matched : Bool)
      (cSmall? : Option (Bool × Expr × Name)) (extraArgs : Array Expr) : MetaM Bool :=
    Meta.lambdaBoundedTelescope alt nBinders fun xs altBody => do
      let (smaller', fvs) := (List.range (min nFields xs.size)).foldl (init := (smaller, #[]))
        fun (s, a) k => (cond matched (s.insert xs[k]!.fvarId!) s, a.push xs[k]!.fvarId!)
      let smallCtors' := cSmall?.elim smallCtors fun (sM, sm, cn) =>
        if fvs.size == nFields then smallCtors.push (sM, sm, cn, fvs) else smallCtors
      let rec peelExtra (k : Nat) (oS sS : Std.HashSet FVarId) (cur : Expr) : MetaM Bool := do
        let mut c := cur.consumeMData
        while c.isHeadBetaTarget do c := c.headBeta.consumeMData
        if h : k < extraArgs.size then
          if let .lam n t b bi := c then
            let ea := extraArgs[k]
            return ← Meta.withLocalDecl n bi t fun fv =>
              peelExtra (k + 1) (cond (isOrig ea) (oS.insert fv.fvarId!) oS)
                (cond (isSmall ea) (sS.insert fv.fvarId!) sS) (b.instantiate1 fv)
        checkStructDecrease env recPos oS sS smallCtors' (fuel - 1) c
      if xs.size == nBinders then peelExtra 0 origs smaller' altBody
      else checkStructDecrease env recPos origs smaller' smallCtors' (fuel - 1) altBody
  let go := checkStructDecrease env recPos
  match e with
  | .const n _ => return !recPos.contains n
  | .lam n t b bi =>
    Meta.withLocalDecl n bi t fun fv => go origs smaller smallCtors (fuel - 1) (b.instantiate1 fv)
  | .letE n t v b _ =>
    if !(← go origs smaller smallCtors (fuel - 1) v) then return false
    Meta.withLetDecl n t v fun fv =>
      go (cond (isOrig v) (origs.insert fv.fvarId!) origs)
        (cond (isSmall v) (smaller.insert fv.fvarId!) smaller) smallCtors (fuel - 1)
        (b.instantiate1 fv)
  | .proj _ _ s | .mdata _ s => go origs smaller smallCtors (fuel - 1) s
  | .forallE .. | .lit _ | .sort _ | .bvar _ | .fvar _ | .mvar _ => return true
  | .app .. =>
    let (fn, args) := (e.getAppFn.consumeMData, e.getAppArgs)
    let checkArgs (lo hi : Nat) : MetaM Bool := (List.range (hi - lo)).allM fun k =>
      go origs smaller smallCtors (fuel - 1) args[lo + k]!
    if let .const n us := fn then
      if let some pos := recPos[n]? then
        return (if h : pos < args.size then isSmall args[pos] else false) &&
          (← args.allM (go origs smaller smallCtors (fuel - 1)))
      if let some (.recInfo rv) := env.find? n then
        let (majorIdx, altsStart) := (rv.getMajorIdx, rv.getFirstMinorIdx)
        if majorIdx < args.size && altsStart + rv.numMinors <= args.size then
          let extra := args[majorIdx + 1 :].toArray
          if !(← checkArgs 0 altsStart) || !(← checkArgs (altsStart + rv.numMinors) args.size) then
            return false
          let (matched, sM) := (isOrig args[majorIdx]! || isSmall args[majorIdx]!,
            isSmall args[majorIdx]!)
          let minorInfos ← Meta.forallTelescope rv.type fun rxs rvRet =>
            (Array.range rv.numMinors).mapM fun i => do
              Meta.forallTelescope (← Meta.inferType rxs[altsStart + i]!) fun mxs ret =>
                let sm := ret.getAppFn == rvRet.getAppFn
                match ret.getAppArgs.back?.bind (·.getAppFn.constName?) |>.bind env.find? with
                | some (.ctorInfo cv) => pure (if sm then some cv.name else none, cv.numFields,
                    mxs.size) | _ => pure (none, 0, mxs.size)
          return ← (List.range rv.numMinors).allM fun i =>
            let (ct?, nF, nB) := minorInfos[i]?.getD (none, 0, 0)
            checkAlt args[altsStart + i]! nF nB matched (ct?.map (sM, args[majorIdx]!, ·)) extra
      if (n == ``Eq.rec || n == ``Eq.ndrec || n == ``Eq.recOn || n == ``Eq.ndrecOn) &&
          args.size >= 6 then
        let minorIdx := if n == ``Eq.rec || n == ``Eq.ndrec then 3 else 5
        if !(← checkArgs 0 minorIdx) || !(← checkArgs (minorIdx + 1) args.size) then return false
        return ← checkAlt args[minorIdx]! 0 0 false none args[6:].toArray
      if (← Meta.isMatcher n) || (← Meta.isMatcherLike n) || Lean.isSparseCasesOn env n ||
          Lean.isCasesOnRecursor env n then
        if let some (.defnInfo mdv) := env.find? n then
          let unfolded := mkAppN (mdv.value.instantiateLevelParams mdv.levelParams us) args
          return ← checkStructDecrease env recPos origs smaller smallCtors (fuel - 1) unfolded
    if !(← checkStructDecrease env recPos origs smaller smallCtors (fuel - 1) fn) then return false
    args.allM (checkStructDecrease env recPos origs smaller smallCtors (fuel - 1))
private def checkPackedArg (fixArg : Expr) (myIdx totalFns : Nat) (vArgs : Array Expr) :
    Bool := Id.run do
  let mut cur := fixArg.consumeMData
  let peel (c : Expr) (nm : Name) (n i : Nat) : Option Expr :=
    let (f, as) := (c.getAppFn.consumeMData, c.getAppArgs)
    if f.constName? == some nm && as.size == n then some as[i]!.consumeMData else none
  for _ in [:myIdx] do
    let some c' := peel cur ``PSum.inr 3 2 | return false
    cur := c'
  if myIdx + 1 < totalFns then
    let some c' := peel cur ``PSum.inl 3 2 | return false
    cur := c'
  if vArgs.isEmpty then return false
  for k in [:vArgs.size - 1] do
    let (f, as) := (cur.getAppFn.consumeMData, cur.getAppArgs)
    if f.constName? != some ``PSigma.mk || as.size != 4 || as[2]!.consumeMData != vArgs[k]! then
      return false
    cur := as[3]!.consumeMData
  return cur == vArgs[vArgs.size - 1]!
private partial def hasAnyFVar (fSet : Std.HashSet FVarId) (e : Expr) : Bool :=
  if !e.hasFVar then false else match e with
  | .fvar fv => fSet.contains fv | .app f a => hasAnyFVar fSet f || hasAnyFVar fSet a
  | .lam _ t b _ | .forallE _ t b _ => hasAnyFVar fSet t || hasAnyFVar fSet b
  | .letE _ t v b _ => hasAnyFVar fSet t || hasAnyFVar fSet v || hasAnyFVar fSet b
  | .mdata _ b | .proj _ _ b => hasAnyFVar fSet b | _ => false
private def isErasedExpr (e : Expr) : MetaM Bool := do
  try let ty ← Meta.inferType e; if ty.isSort then return true
      Meta.isProp ty <||> Meta.isTypeFormerType ty catch _ => return false
private partial def wfHeadBeta (e0 : Expr) : Expr :=
  let e := e0.consumeMData; if e.isHeadBetaTarget then wfHeadBeta e.headBeta else e
private def stepWfLhs (e : Expr) : Option Expr :=
  let e := e.consumeMData
  if e.isHeadBetaTarget then some e.headBeta.consumeMData
  else match e with
  | .proj ``PSigma idx s =>
    let s := wfHeadBeta s
    if s.getAppFn.constName? == some ``PSigma.mk && s.getAppArgs.size == 4 then
      some s.getAppArgs[2 + idx]!.consumeMData else none
  | .app .. =>
    let (fn, as) := (e.getAppFn.consumeMData, e.getAppArgs)
    match fn.constName? with
    | some ``PSigma.casesOn => if as.size >= 5 then
        let m := wfHeadBeta as[3]!
        if m.getAppFn.constName? == some ``PSigma.mk && m.getAppArgs.size == 4 then
          some (mkAppN (mkApp2 as[4]! m.getAppArgs[2]! m.getAppArgs[3]!) as[5:]) else none
      else none
    | some ``PSum.casesOn => if as.size >= 6 then
        let m := wfHeadBeta as[3]!; let (mf, ma) := (m.getAppFn.consumeMData, m.getAppArgs)
        if mf.constName? == some ``PSum.inl && ma.size == 3 then
          some (mkAppN (mkApp as[4]! ma[2]!) as[6:])
        else if mf.constName? == some ``PSum.inr && ma.size == 3 then
          some (mkAppN (mkApp as[5]! ma[2]!) as[6:]) else none
      else none
    | _ => none
  | _ => none
private def stepWfRec1Ctor (env : Environment) (fSet : Std.HashSet FVarId) (e : Expr) :
    Option Expr := do
  let (fn, as) := (e.getAppFn.consumeMData, e.getAppArgs); let cn ← fn.constName?
  let is1C ind := (env.find? ind).bind fun ci => if let .inductInfo iv := ci then
    if iv.numCtors == 1 && !iv.isRec && iv.numIndices == 0 then some iv else none else none
  match env.find? cn, cn with
  | some (.recInfo rv), _ =>
    let ind := rv.getMajorInduct; let iv ← is1C ind; let mj := rv.getMajorIdx
    guard (rv.numMinors == 1 && mj < as.size && !hasAnyFVar fSet as[mj]!)
    let maj := wfHeadBeta as[mj]!
    let some (.ctorInfo cv) := (iv.ctors[0]?).bind env.find? | none
    return mkAppN (mkAppN as[rv.getFirstMinorIdx]!
      ((Array.range cv.numFields).map (Expr.proj ind · maj))) as[mj + 1:]
  | some (.defnInfo dv), .str ind _ =>
    guard (Lean.isCasesOnRecursor env cn && (is1C ind).isSome)
    return mkAppN (dv.value.instantiateLevelParams dv.levelParams fn.constLevels!) as
  | _, _ => none
private partial def wfEqStrict (env : Environment) (fSet : Std.HashSet FVarId) (fuel : Nat)
    (lhs rhs : Expr) : MetaM Bool :=
  if fuel == 0 then pure false else do
    let (lhs, rhs) := (lhs.consumeMData, rhs.consumeMData)
    if (!hasAnyFVar fSet lhs && !hasAnyFVar fSet rhs) ||
        ((← isErasedExpr lhs) && (← isErasedExpr rhs)) then return true
    let go := wfEqStrict env fSet (fuel - 1)
    if let some l' := stepWfLhs lhs <|> stepWfRec1Ctor env fSet lhs then return ← go l' rhs
    if rhs.isHeadBetaTarget then
      if let (.lam _ _ b _, as) := (rhs.getAppFn.consumeMData, rhs.getAppArgs) then
        if h : 0 < as.size then if !hasAnyFVar fSet as[0] then
          return ← go lhs (mkAppN (b.instantiate1 as[0]) as[1:])
    if let some r' := stepWfRec1Ctor env fSet rhs then return ← go lhs r'
    if lhs == rhs then return true
    match lhs, rhs with
    | .letE n t v1 b1 _, .letE _ _ v2 b2 _ =>
      (go v1 v2 <&&> Meta.withLetDecl n t v1 fun fv => go (b1.instantiate1 fv) (b2.instantiate1 fv))
    | .letE _ _ v1 b1 _, _ => go (b1.instantiate1 v1) rhs
    | _, .letE _ _ v2 b2 _ =>
      if !hasAnyFVar fSet v2 then go lhs (b2.instantiate1 v2) else return false
    | .lam n t b1 bi, .lam _ _ b2 _ =>
      Meta.withLocalDecl n bi t fun fv => go (b1.instantiate1 fv) (b2.instantiate1 fv)
    | .proj tn1 i1 s1, .proj tn2 i2 s2 => if tn1 == tn2 && i1 == i2 then go s1 s2 else return false
    | .app .., .app .. => do
      let (lfn, las) := (lhs.getAppFn.consumeMData, lhs.getAppArgs)
      let (rfn, ras) := (rhs.getAppFn.consumeMData, rhs.getAppArgs)
      if lfn.constName? == some ``dite && rfn.constName? == some ``ite &&
          las.size == 5 && ras.size == 5 then
        let chkB lb rb := if let .lam n t b bi := wfHeadBeta lb then
          Meta.withLocalDecl n bi t fun fv => go (b.instantiate1 fv) rb else pure false
        return ← ((List.range 3).allM (fun i => go las[i]! ras[i]!) <&&> chkB las[3]! ras[3]! <&&>
          chkB las[4]! ras[4]!)
      if lfn == rfn && las.size == ras.size then
        let isFR := lfn.isFVar && fSet.contains lfn.fvarId!
        return ← (List.range las.size).allM fun i => go las[i]! ras[i]! <&&>
          (if isFR && !hasAnyFVar fSet las[i]! && !hasAnyFVar fSet ras[i]! then
            Meta.withConfig (fun c => { c with etaStruct := .none })
              (Meta.withTransparency .default (Meta.isDefEq las[i]! ras[i]!)) else pure true)
      if let (some ln, some rn) := (lfn.constName?, rfn.constName?) then
        let (lM, rM) := (← Meta.isMatcher ln, ← Meta.isMatcher rn)
        if (lM || Lean.isCasesOnRecursor env ln) && (rM || Lean.isCasesOnRecursor env rn) &&
            (lM || rM) && (← (if !rM then pure true else (·.any fun m =>
              m.discrs.all (!hasAnyFVar fSet ·) && m.remaining.all (!hasAnyFVar fSet ·))
              <$> Meta.matchMatcherApp? rhs)) then
          let unf m nm (f : Expr) as e := if let (true, some (.defnInfo d)) := (m, env.find? nm)
            then mkAppN (d.value.instantiateLevelParams d.levelParams f.constLevels!) as else e
          return ← go (unf lM ln lfn las lhs) (unf rM rn rfn ras rhs)
      return false
    | _, _ => return false
private def verifyUnsafeRecWF (env : Environment) (trustedStd : Std.HashSet Name)
    (kEnv? : Option Kernel.Environment) (c : Name) (dv uv : DefinitionVal)
    (wi : Lean.Elab.WF.EqnInfo) : MetaM Bool := do
  let us := dv.levelParams.map Level.param
  let rec withRecFVars : List Name → Array (Name × Expr) → (Array (Name × Expr) → MetaM Bool) →
      MetaM Bool
    | [], acc, k => k acc
    | g :: rest, acc, k => (env.find? g).elim (pure false) fun gCi =>
        Meta.withLocalDeclD (`_fRec ++ g) (gCi.type.instantiateLevelParams gCi.levelParams us)
          fun fv => withRecFVars rest (acc.push (g, fv)) k
  withRecFVars dv.all #[] fun recFVars => do
    let uWithFVar := uv.value.replace fun
      | .const n _ => (Lean.Compiler.isUnsafeRecName? n).bind fun b =>
          (recFVars.find? (·.1 == b)).map (·.2) | _ => none
    Meta.lambdaTelescope uWithFVar fun xs rhs => do
      let fSet := recFVars.foldl (init := ({} : Std.HashSet FVarId)) fun s (_, fv) =>
        s.insert fv.fvarId!
      let unfoldFix (nm : Name) (d : DefinitionVal) (ys : Array Expr) : Expr :=
        let l0 := wfHeadBeta (mkAppN (d.value.instantiateLevelParams d.levelParams us) ys)
        match l0.getAppFn.consumeMData with
        | .const nr nrUs => if env.getModuleIdxFor? nr == env.getModuleIdxFor? nm then
            if let some (.defnInfo nrv) := env.find? nr then
              wfHeadBeta (mkAppN (nrv.value.instantiateLevelParams nrv.levelParams nrUs)
                l0.getAppArgs) else l0 else l0
        | _ => l0
      let lhs := unfoldFix c dv xs; let (fn, args) := (lhs.getAppFn.consumeMData, lhs.getAppArgs)
      let some (fixMotive, fixF, fixArg) := (match fn with
        | .const ``WellFounded.fix _ =>
          if args.size == 6 then some (args[1]!, args[4]!, args[5]!) else none
        | .const ``WellFounded.Nat.fix _ =>
          if args.size == 5 then some (args[1]!, args[3]!, args[4]!) else none
        | _ => none) | return false
      let .forallE _ ftype _ _ ← Meta.inferType (mkApp fixF fixArg) | return false
      let some myIdx := dv.all.idxOf? c | return false
      let nFix := wi.fixedParamPerms.numFixed
      let permOk (p : Lean.Elab.FixedParamPerm) (vn : Array Name) :=
        let fs := p.filterMap id; vn.size > 0 && p.size == nFix + vn.size && fs.size == nFix &&
          (Array.range nFix).all fs.contains
      if dv.all.eraseDups != dv.all || wi.fixedParamPerms.perms.size != dv.all.length ||
          wi.argsPacker.varNamess.size != dv.all.length || !allIdx dv.all.length fun i =>
            permOk wi.fixedParamPerms.perms[i]! wi.argsPacker.varNamess[i]! then return false
      let myPerm := wi.fixedParamPerms.perms[myIdx]!; let varyArgs := myPerm.pickVarying xs
      let varyS := varyArgs.foldl (init := ({} : Std.HashSet FVarId)) (·.insert ·.fvarId!)
      if myPerm.size != xs.size || !checkPackedArg fixArg myIdx dv.all.length varyArgs ||
          !allIdx (args.size - 1) (fun k => !hasAnyFVar varyS args[k]!) then return false
      let fixedArgs := myPerm.pickFixed xs
      if dv.all.length > 1 then for gIdx in [:dv.all.length] do
        if gIdx == myIdx then continue
        let (g, gPerm) := (dv.all[gIdx]!, wi.fixedParamPerms.perms[gIdx]!)
        let some (.defnInfo gDv) := env.find? g | return false
        let some gWi := Lean.Elab.WF.eqnInfoExt.find? env g | return false
        if gDv.safety != .safe || gDv.all != dv.all || gDv.levelParams != dv.levelParams ||
            env.getModuleIdxFor? g != env.getModuleIdxFor? c ||
            gWi.fixedParamPerms.numFixed != nFix || gWi.fixedParamPerms.perms !=
              wi.fixedParamPerms.perms || gWi.argsPacker.varNamess != wi.argsPacker.varNamess then
          return false
        let okG ← Meta.forallBoundedTelescope
            (gDv.type.instantiateLevelParams gDv.levelParams us) gPerm.size fun gXs _ => do
          if gXs.size != gPerm.size then return false
          let gLhs := (unfoldFix g gDv gXs).replaceFVars (gPerm.pickFixed gXs) fixedArgs
          let (gFn, gArgs) := (gLhs.getAppFn.consumeMData, gLhs.getAppArgs)
          return gFn == fn && gArgs.size == args.size &&
            allIdx (args.size - 1) (fun k => gArgs[k]! == args[k]!) &&
            checkPackedArg gArgs[args.size - 1]! gIdx dv.all.length (gPerm.pickVarying gXs)
        if !okG then return false
      let some recLam ← Meta.forallBoundedTelescope ftype (some 2) fun ys _ => do
        if ys.size < 2 then return none
        let rec buildUnpack (idx : Nat) (curY curMotive : Expr) : MetaM (Option Expr) := do
          let unpackSingle (fnIdx : Nat) (tup : Expr) : MetaM (Option Expr) := do
            let (some vn, some perm, some rf) := (wi.argsPacker.varNamess[fnIdx]?,
              wi.fixedParamPerms.perms[fnIdx]?, recFVars[fnIdx]?) | return none
            if vn.size == 0 || fixedArgs.size + vn.size != perm.size then return none
            let mut (vArgs, cur) := ((#[] : Array Expr), tup)
            for k in [:vn.size] do
              if k + 1 == vn.size then vArgs := vArgs.push cur
              else vArgs := vArgs.push (mkProj ``PSigma 0 cur); cur := mkProj ``PSigma 1 cur
            return some (mkAppN rf.2 (perm.buildArgs fixedArgs vArgs))
          if idx + 1 >= dv.all.length then unpackSingle idx curY
          else
            let ty ← Meta.inferType curY
            let some (α, β) := ty.app2? ``PSum | return none
            let usP := ty.getAppFn.constLevels!
            let some lhsB ← Meta.withLocalDeclD `_l α fun l => do
              (← unpackSingle idx l).mapM (Meta.mkLambdaFVars #[l]) | return none
            let rhsMotive ← Meta.withLocalDeclD `_r β fun r => do
              let m := mkApp curMotive (mkApp3 (mkConst ``PSum.inr usP) α β r)
              Meta.mkLambdaFVars #[r] m.headBeta
            let some rhsB ← Meta.withLocalDeclD `_r β fun r => do
              (← buildUnpack (idx + 1) r rhsMotive).mapM (Meta.mkLambdaFVars #[r]) | return none
            let uElim ← Meta.getLevel (mkApp curMotive curY).headBeta
            return some (mkAppN (mkConst ``PSum.casesOn (uElim :: usP))
              #[α, β, curMotive, curY, lhsB, rhsB])
        (← buildUnpack 0 ys[0]! fixMotive).mapM (Meta.mkLambdaFVars ys) | return false
      let lhsStep ← Meta.withTransparency .reducible (Meta.whnf (mkApp2 fixF fixArg recLam))
      let eqTy ← Meta.mkEq lhsStep rhs
      let verifyPrf (prf : Expr) : MetaM Bool := do
        let bs := recFVars.map (·.2) ++ xs
        verifyProofInKEnv env (← getEnv) trustedStd kEnv? (← Meta.mkLambdaFVars bs prf)
          (← Meta.mkForallFVars bs eqTy)
      if ← Meta.withConfig (fun cfg => { cfg with etaStruct := .none })
          (Meta.withTransparency .default (Meta.isDefEq lhsStep rhs)) then
        if ← wfEqStrict env fSet 1024 lhsStep rhs then
          if ← verifyPrf (← Meta.mkEqRefl rhs) then return true
      let pushArgRec (e : Expr) : Meta.Simp.SimpM Meta.Simp.Step := do
        let some mApp ← Meta.matchMatcherApp? (alsoCasesOn := true) e | return .continue
        if mApp.remaining.isEmpty || !mApp.params.all (!hasAnyFVar fSet ·) ||
            !mApp.discrs.all (!hasAnyFVar fSet ·) ||
            !mApp.remaining[1:].all (!hasAnyFVar fSet ·) then return .continue
        let p? ← Meta.lambdaBoundedTelescope mApp.remaining[0]! 2 fun fys fBody => do
          if fys.size != 2 || fBody.containsFVar fys[1]!.fvarId! then return none
          return some (← Meta.inferType fys[0]!,
            ← Meta.mkLambdaFVars #[fys[0]!] (← Meta.inferType fBody),
            ← Meta.mkLambdaFVars #[fys[0]!] fBody)
        let some (alpha, beta, fPure) := p? | return .continue
        let motive'? ← Meta.lambdaBoundedTelescope mApp.motive mApp.discrs.size fun mxs mb =>
          match mb with
          | .forallE _ _ b _ => if mxs.size == mApp.discrs.size && !b.hasLooseBVar 0 then
              some <$> Meta.mkLambdaFVars mxs b else pure none | _ => pure none
        let some motive' := motive'? | return .continue
        let rel? ← Meta.lambdaTelescope mApp.motive fun mxs mb => match mb with
          | .forallE _ (.forallE bn bd (.forallE _ bd2 _ _) _) _ _ =>
            some <$> Meta.mkLambdaFVars mxs (.lam bn bd bd2 .default) | _ => pure none
        let some rel := rel? | return .continue
        let mn := mApp.matcherName; let pub := mn ++ `_arg_pusher
        let privOf m := let n := ((Name.mkSimple "_private" ++ m).num 0) ++ pub
          if env.contains n then some n else none
        let some argPusher := (if env.contains pub then some pub else none) <|>
          (getModuleName? env c).bind privOf <|> (getModuleName? env mn).bind privOf
          | return .continue
        let pArgs := mApp.params ++ #[motive', alpha, beta, fPure, rel] ++ mApp.discrs ++ mApp.alts
        let prf ← Meta.withTransparency .all <| Meta.mkAppOptM argPusher (pArgs.map some)
        let some (_, _, prfRhs) := (← Meta.inferType prf).eq? | return .continue
        let some rApp ← Meta.matchMatcherApp? (alsoCasesOn := true) prfRhs | return .continue
        if rApp.matcherName != mn || rApp.params != mApp.params || rApp.motive != motive' ||
            rApp.discrs != mApp.discrs || !rApp.remaining.isEmpty ||
            rApp.alts.size != mApp.alts.size || rApp.altNumParams != mApp.altNumParams then
          return .continue
        let okAlts ← ((List.range mApp.alts.size).allM fun i =>
          Meta.lambdaBoundedTelescope rApp.alts[i]! mApp.altNumParams[i]! fun bs bR =>
            if bs.size != mApp.altNumParams[i]! then pure false
            else wfEqStrict env fSet 1024 (mkApp (mkAppN mApp.alts[i]! bs) mApp.remaining[0]!) bR
          : MetaM Bool)
        if !okAlts then return .continue
        let res0 : Meta.Simp.Result := { expr := prfRhs, proof? := some prf }
        return .continue (some (← res0.addExtraArgs mApp.remaining[1:]))
      let r ← Meta.withConfig ({ · with etaStruct := .none }) <| Meta.withTransparency .all do
        let cfg : Meta.Simp.Config :=
          { dsimp := false, etaStruct := .none, letToHave := false, singlePass := true }
        return (← Meta.Simp.main lhsStep (← Meta.Simp.mkContext (config := cfg))
          (methods := { pre := pushArgRec })).1
      if !(← wfEqStrict env fSet 1024 r.expr rhs) then return false
      if !(← Meta.withConfig ({ · with etaStruct := .none })
          (Meta.withTransparency .all (Meta.isDefEq r.expr rhs))) then return false
      verifyPrf (← r.getProof)
private def verifyUnsafeRecOne (env : Environment) (trustedStd : Std.HashSet Name)
    (kEnv? : Option Kernel.Environment) (c : Name) (dv uv : DefinitionVal) :
    IO (Except String Bool) := do
  if !uv.value.getUsedConstants.all (fun n => (Lean.Compiler.isUnsafeRecName? n).all
      dv.all.contains) then return .ok false
  let uSubst := uv.value.replace fun
    | .const n us => (Lean.Compiler.isUnsafeRecName? n).bind fun b =>
        if dv.all.contains b then some (mkConst b us) else none | _ => none
  let ctx : Core.Context := { fileName := "<audit-ur>", fileMap := default, maxHeartbeats := 0 }
  try
    let (ok, _) ← (Core.CoreM.toIO (ctx := ctx) (s := { env })) <| withAtLeastMaxRecDepth 8192 <|
      Meta.MetaM.run' do
        if let some wi := Lean.Elab.WF.eqnInfoExt.find? env c then
          return ← verifyUnsafeRecWF env trustedStd kEnv? c dv uv wi
        let some si := Lean.Elab.Structural.eqnInfoExt.find? env c | return false
        if !dv.value.getUsedConstants.any fun n =>
            Lean.isBRecOnRecursor env n || (env.find? n matches some (.recInfo _)) then return false
        let some recPos := dv.all.foldlM (init := ({} : Std.HashMap Name Nat)) fun m g =>
          (Lean.Elab.Structural.eqnInfoExt.find? env g).map fun gsi =>
            (m.insert (Lean.Compiler.mkUnsafeRecName g) gsi.recArgPos).insert g gsi.recArgPos
          | return false
        if !(← Meta.lambdaTelescope uv.value fun xs body => if h : si.recArgPos < xs.size then
            let oS := ({} : Std.HashSet FVarId).insert xs[si.recArgPos].fvarId!
            checkStructDecrease env recPos oS {} #[] 2048 body else pure false) then return false
        let cConst := mkConst c (dv.levelParams.map Level.param)
        let checkEqThm (curEnv : Environment) (eqNm : Name) : MetaM Bool := do
          let some (.thmInfo tv) := curEnv.find? eqNm | return false
          if tv.levelParams != dv.levelParams then return false
          let some targetTy ← (Meta.forallTelescope tv.type fun xs eqBody => match eqBody.eq? with
            | some (_, lhs, _) => if lhs != mkAppN cConst xs then pure none else do
                some <$> Meta.mkForallFVars xs (← Meta.mkEq lhs (mkAppN uSubst xs))
            | none => pure none) | return false
          verifyProofInKEnv env curEnv trustedStd kEnv? tv.value targetTy
        if let some eqNm := findEqDefName? env c then if ← checkEqThm env eqNm then return true
        if let some eqNm ← Meta.getUnfoldEqnFor? (nonRec := false) c then
          return ← checkEqThm (← getEnv) eqNm
        return false
    return .ok ok catch e => return .error (toString e)
private def compileAndCheckOne (env cleanEnv : Environment) (trustedStd initMods : Std.HashSet Name)
    (dv : DefinitionVal) (c : Name) : IO (Except String Bool) := do
  let allDecls := normAllDecls c dv
  let recompDecls := allDecls.filter fun a => (isRecompilableDef env trustedStd initMods a).isSome
  let workEnv := (env.getModuleIdxFor? c).elim cleanEnv fun mIdx =>
    stripExtModAux Lean.Compiler.LCNF.baseExt (·.name) (stripExtModAux Lean.Compiler.LCNF.monoExt
      (·.name) (stripExtModAux Lean.Compiler.LCNF.impureSigExt (·.name) cleanEnv mIdx allDecls)
      mIdx allDecls) mIdx allDecls
  let runIn (e : Environment) (opts : Options) :
      IO (Option (Std.HashMap Name IR.Decl × Environment)) := do
    let ctx : Core.Context := { fileName := "<audit-ir>", fileMap := default, options := opts }
    let (ds?, st') ← (Core.CoreM.toIO (ctx := ctx) (s := { env := e })) <|
        withAtLeastMaxRecDepth 8192 do
      if !(← recompDecls.allM (shouldRecompileFdecl e ·)) then return none
      return some (← compileToIRDirect allDecls.toArray recompDecls)
    return ds?.map fun ds =>
      (ds.foldl (init := ({} : Std.HashMap Name IR.Decl)) fun acc d => acc.insert d.name d, st'.env)
  let checkMap (newMap : Std.HashMap Name IR.Decl) (e1 : Environment) (opts : Options) :
      IO Bool := do
    if !newMap.contains c then return false
    let mut irVis : Std.HashSet Name := {}
    for a in recompDecls do
      if !newMap.contains a then return false
      let some vs := irDeclTopEqVis env initMods newMap a | return false
      irVis := vs.fold (·.insert ·) irVis
    checkStoredLcnf env cleanEnv e1 trustedStd initMods newMap irVis recompDecls opts
  try
    let (ec, ru) := (Lean.Compiler.LCNF.compiler.extract_closed, Lean.Compiler.LCNF.compiler.reuse)
    let sm0 := Lean.Compiler.LCNF.compiler.small.set {} 0
    let noRu := recompDecls.all fun a => #[a, a ++ `_redArg].all fun r =>
      match IR.findEnvDecl env r with | some (.fdecl _ _ _ b _) => !irHasReuse b | _ => true
    let hasRu (m : Std.HashMap Name IR.Decl) := m.fold (init := false) fun b _ d =>
      b || match d with | .fdecl _ _ _ k _ => irHasReuse k | _ => false
    for opts in #[{}, ec.set {} false, sm0, ec.set sm0 false] do
      if let some (m, e) ← runIn workEnv opts then
        if ← checkMap m e opts then return .ok true
        if noRu && hasRu m then
          let o2 := ru.set opts false
          if let some (m2, e2) ← runIn workEnv o2 then
            if ← checkMap m2 e2 o2 then return .ok true
    return .ok false catch e => return .error (toString e)
@[noinline] public def verifyIRRecompileIO (env : Environment)
    (trustedStd initMods : Std.HashSet Name) (kEnv? : Option Kernel.Environment)
    (irRoots : Array Name) (root : Name) (irVerified : Std.HashSet Name) :
    IO (Array String × Array Name) := do
  let mut (seen, todo, urTodo) : Std.HashSet Name × Array (Name × DefinitionVal) ×
      Array (Name × DefinitionVal × DefinitionVal) := (irVerified, #[], #[])
  for c in irRoots do
    if seen.contains c then continue
    let isStd := isTrustedStdlibMod trustedStd env c
    if !isStd then
      if let (some (.defnInfo dv), some (.defnInfo uv)) :=
          (env.find? c, env.find? (c ++ `_unsafe_rec)) then urTodo := urTodo.push (c, dv, uv)
    if let some dv := isRecompilableDef env trustedStd initMods c then
      seen := seen.insert c; todo := todo.push (c, dv)
    else if !isStd && (env.find? (c ++ `_unsafe_rec)).isSome then seen := seen.insert c
  if todo.isEmpty && urTodo.isEmpty then return (#[], #[])
  let cleanEnv ← if todo.isEmpty then pure env else getOrMkCleanCompileEnv env trustedStd initMods
  let runSlice (worker numW : Nat) : IO (Array String × Array Name × Std.HashSet Name) := do
    let mut (errs, added, urBad) : Array String × Array Name × Std.HashSet Name := (#[], #[], {})
    for j in [:urTodo.size] do
      if j % numW != worker then continue
      let (c, dv, uv) := urTodo[j]!
      match ← verifyUnsafeRecOne env trustedStd kEnv? c dv uv with
      | .ok true =>
        if (isRecompilableDef env trustedStd initMods c).isNone then added := added.push c
      | .ok false =>
        urBad := urBad.insert c
        errs := errs.push s!"shadowing _unsafe_rec mismatch for {c} (from {root})"
      | .error msg =>
        urBad := urBad.insert c
        errs := errs.push s!"shadowing _unsafe_rec check failed for {c}: {msg} (from {root})"
    for j in [:todo.size] do
      if j % numW != worker then continue
      let (c, dv) := todo[j]!
      match ← compileAndCheckOne env cleanEnv trustedStd initMods dv c with
      | .ok true => added := added.push c
      | .ok false => errs := errs.push s!"@[csimp] baked IR mismatch for {c} (from {root})"
      | .error msg =>
        errs := errs.push s!"@[csimp] baked IR recompilation failed for {c}: {msg} (from {root})"
    return (errs, added, urBad)
  let numW := min 4 (max todo.size urTodo.size)
  let (errs, added0, urBad) ← if numW <= 1 then runSlice 0 1 else do
    let tasks ← (Array.range numW).mapM fun w => IO.asTask (runSlice w numW)
    tasks.foldlM (init := (#[], #[], ({} : Std.HashSet Name))) fun (es, ad, ub) tk => do
      let (e1, a1, u1) ← IO.ofExcept tk.get; pure (es ++ e1, ad ++ a1, u1.fold (·.insert ·) ub)
  return (errs, added0.filter (!urBad.contains ·))
private def existsInClosure (env : Environment) (origC : Name)
    (p : Name → ConstantInfo → Bool) : Bool := Id.run do
  let mut (seen, stk) : Std.HashSet Name × Array Name := ({}, #[origC])
  while !stk.isEmpty do
    let b := stk.back!; stk := stk.pop; if seen.contains b then continue
    seen := seen.insert b
    if let some ci := env.find? b then
      if p b ci then return true
      if let some v := ci.value? (allowOpaque := true) then
        stk := v.foldConsts stk fun d s => if seen.contains d then s else s.push d
      if let .defnInfo dv := ci then stk := pushUnvisitedList seen stk dv.all
  return false
private partial def scanIRFastGo (env : Environment) (trustedStd initMods : Std.HashSet Name)
    (isPriv : Bool) (root origC : Name) (vis : Std.HashSet Name) (stk : Array Name)
    (irVis : Std.HashSet Name) (errs : Array String) : Std.HashSet Name × Array String :=
  match stk.back? with
  | none => (irVis, errs)
  | some f =>
    let stk := stk.pop
    if irVis.contains f then
      scanIRFastGo env trustedStd initMods isPriv root origC vis stk irVis errs
    else
      let irVis := irVis.insert f
      let isOkInit (cal : Name) : Bool := isInitModule initMods env cal &&
        (((isPanicLeaf cal || cal == ``mkPanicMessageWithDecl) &&
          existsInClosure env origC fun b _ => isPartialPanicSite trustedStd initMods env b) ||
          (!isImpureInitDecl cal && !isPanicLeaf cal &&
          (#[``Array.getInternalBorrowed, ``Array.get!InternalBorrowed,
            ``Array.ugetBorrowed].contains cal || (cal == ``getObjTagNat && vis.any (· matches
              .str _ "ctorIdx" | .str _ "casesOn")) || (cal != ``unsafeCast && (getModuleName? env
            cal).any (fun m => isPureInitStubModule m || #[`Init.GetElem, `Init.WF, `Init.Coe,
              `Init.SizeOf, `Init.Classical].contains m) && (env.find? cal).any fun ci =>
            let (op, dS) := (isOpaqueDecl env cal ci, ci.isAxiom &&
              Lean.getOriginalConstKind? env cal == some .defn)
            !(ci matches .defnInfo { safety := .partial, .. }) && !ci.isUnsafe &&
              !(ci.isAxiom && !op && !dS) && (!op || isTrustedOpaque initMods env true cal ci) &&
              (!dS || (getModuleName? env cal).any isPureInitStubModule)))))
      let isOkIRCallee (cal : Name) : Bool := cal == origC || isOkInit cal || vis.contains cal ||
        (((isInitModule initMods env cal && !isImpureInitDecl cal) ||
          (cal matches .str _ "_impl" | .str _ "_override")) &&
          existsInClosure env origC fun b ci => (Lean.Compiler.getImplementedBy? env b).any fun imp
            => let sameSub := (Lean.privatePrefix? cal).isSome && env.getModuleIdxFor? cal ==
                env.getModuleIdxFor? imp && (Lean.privateToUserName cal).getPrefix == imp
              (isTrustedInitImplementedBy initMods env b imp ci && (imp == cal || (sameSub &&
                isInitModule initMods env cal && !isImpureInitDecl cal))) || (imp == cal &&
                (isGenuineCtorIdxImpl env b imp ci ||
                  isAllowedNonCtorImpl trustedStd initMods env isPriv b imp ci)))
      let ownAt n := irOwnerOf env ((nameAfterLastAt n).getD n)
      let extMsg x := s!"@[csimp] baked IR extern {origC} -> {x} (from {root})"
      let (stk, errs) := match IR.findEnvDecl env f with
        | some (.fdecl _ _ _ body _) =>
          (collectIRCalls body).foldl (init := (stk, errs)) fun (s, es) cal =>
            if (env.find? cal).isSome then
              if !isOkIRCallee cal then (s, es.push
                s!"@[csimp] baked IR call {origC} -> {cal} outside kernel closure (from {root})")
              else (s, es)
            else
              let badA := match cal with
                | .str b "_redArg" => (env.find? b).isSome && !redArgOk env initMods b
                | .str (.str b "_redArg") "_boxed" =>
                  (env.find? b).isSome && !(irOwnedBy env b cal && redArgOk env initMods b)
                | .str b "_boxed" => (env.find? b).isSome && !irOwnedBy env b cal
                | _ => (nameAfterLastAt cal).isNone && let w := irOwnerOf env cal
                  isInitModule initMods env w && !isInitModule initMods env cal
              let es' := if badA then es.push
                s!"@[csimp] baked IR call {origC} -> {cal} forged aux ownership (from {root})"
                else es
              if !irVis.contains cal && !isInitModule initMods env cal then (s.push cal, es')
              else (s, es')
        | some (.extern _ _ _ e) =>
          if !(e matches { entries := [.opaque] }) &&
              (f != origC || (!Lean.isExtern env origC && !isInitModule initMods env origC)) then
            (stk, errs.push (extMsg f))
          else if f != origC && !isOkIRCallee (ownAt f) then
            (stk, errs.push s!"{extMsg f} outside kernel closure") else (stk, errs)
        | none => (stk, errs)
      scanIRFastGo env trustedStd initMods isPriv root origC vis stk irVis errs
public def scanIRRootsFast (env : Environment) (tS iM : Std.HashSet Name) (isPriv : Bool)
    (root : Name) (vis : Std.HashSet Name) (irRoots : Array Name) (errs : Array String) :=
  irRoots.foldl (init := errs) fun es origC =>
    let (rN, bN) := (origC ++ `_redArg, origC ++ `_boxed)
    let addF (es : Array String) n ok := if (IR.findEnvDecl env n).isSome && !ok then
      es.push s!"@[csimp] baked IR call {origC} -> {n} forged aux (from {root})" else es
    let es := addF (addF es rN (redArgOk env iM origC)) bN (irOwnedBy env origC bN)
    let seeds := #[origC, rN, bN].filter (fun n => n == origC || (IR.findEnvDecl env n).isSome)
    (scanIRFastGo env tS iM isPriv root origC vis seeds {} es).2
end AuditAxiomsIR
