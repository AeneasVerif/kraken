module
public import Lean
import Lean.Compiler.LCNF.ToImpureType
import Lean.Meta.Constructions.CtorIdx
import Lean.Meta.Constructions.CtorElim
import LeanQbe.T.Native.Std3GuardElab
import scripts.AuditAxiomsC
import scripts.AuditAxiomsCEmit
/-! IR/LCNF recompilation, `_unsafe_rec` verification, and purity helpers for `audit_axioms`. -/
set_option autoImplicit false
namespace AuditAxiomsIR
open Lean
open LeanQbe.T.Native.Std3Guard (allowedStd3Axioms classifySpecialImpl isBadDeadSysTypeConst
  isImpureDeadSysDecl isImpureInitDecl isPanicLeaf isPartialPanicSiteName isPureInitStubModule
  isTrustedMetaName isTrustedOpaqueName)
private def isOrigStub : Option ConstantKind → Bool
  | some .defn | some .thm | some .opaque | some .induct | some .ctor | some .recursor | some .quot
  | none => true | some _ => false
private partial def collectAxiomsGo (qEnv : Environment) (kEnv : Kernel.Environment)
    (axClean : Std.HashSet Name) (stk : Array Name) (seen : Std.HashSet Name)
    (nonStd3 unresolved : Array Name) : Std.HashSet Name × Array Name × Array Name :=
  match stk.back? with
  | none => (seen, nonStd3, unresolved)
  | some c => let stk := stk.pop
    if axClean.contains c || seen.contains c then
      collectAxiomsGo qEnv kEnv axClean stk seen nonStd3 unresolved
    else let seen := seen.insert c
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
private abbrev SumVal := AuditAxiomsC.SumVal
private partial def sumLeIR : SumVal → SumVal → Bool
  | _, .top | .bot, _ => true
  | .ctor c1 a1, .ctor c2 a2 => c1 == c2 && a1.size == a2.size &&
      (List.range a1.size).all fun i => sumLeIR a1[i]! a2[i]!
  | .choice vs1, v2 => vs1.all (sumLeIR · v2)
  | v1, .choice vs2 => vs2.any (sumLeIR v1 ·)
  | _, _ => false
public initialize checkedKEnvRef : IO.Ref (Option KEnvPair) ← IO.mkRef none
public def getModIRDecls (env : Environment) (i : Nat) : Array IR.Decl :=
  IR.declMapExt.getModuleEntries env i ++ IR.declMapExt.getModuleIREntries env i
private initialize verifyKEnvMutex : Std.Mutex (Option KEnvPair) ← Std.Mutex.new none
public def buildModIdxMap (ms : Array Name) : Std.HashMap Name Nat :=
  ms.size.fold (init := {}) fun i _ m => m.insert ms[i] i
public partial def collectModClosure (idxMap : Std.HashMap Name Nat) (modData : Array ModuleData)
    (trustedStd : Std.HashSet Name) (stk : Array Name) (mods : Std.HashSet Name) :
    Std.HashSet Name := match stk.back? with
  | none => mods
  | some m => let stk := stk.pop
    if mods.contains m || !trustedStd.contains m then
      collectModClosure idxMap modData trustedStd stk mods
    else let mods := mods.insert m
      let stk := (idxMap[m]?.bind (modData[·]?)).elim stk fun md => md.imports.foldl (init := stk)
        fun a d => if mods.contains d.module || !trustedStd.contains d.module then a
          else a.push d.module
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
    | 4 => (getModuleName? env c).any trustedStd.contains &&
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
    let p := ((Name.mkSimple "_private" ++ m).num 0) ++ pub; if env.contains p then some p else none
private def isIndFamilyInfo : ConstantInfo → Bool
  | .inductInfo _ | .ctorInfo _ | .recInfo _ => true | _ => false
public def declGroupRep (decls : Std.HashMap Name ConstantInfo) (n : Name) : Name :=
  match decls[n]? with
  | some (.inductInfo v) | some (.recInfo v) => v.all.headD n
  | some (.ctorInfo v) => (match decls[v.induct]? with
      | some (.inductInfo iv) => iv.all.headD v.induct | _ => v.induct) | _ => n
private def addNodeEdges (decls : Std.HashMap Name ConstantInfo) (g : Name) (isIndFam : Bool)
    (e : Expr) (st : Option Name × Std.HashSet Name × Array Name) :=
  e.foldConsts st fun d (cyc?, seen, edges) =>
    if cyc?.isSome || !decls.contains d then (cyc?, seen, edges)
    else let gd := declGroupRep decls d
      if gd == g then if isIndFam then (cyc?, seen, edges) else (some g, seen, edges)
      else if seen.contains gd then (cyc?, seen, edges)
      else (none, seen.insert gd, edges.push gd)
private partial def cycleDfsGo (adj : Std.HashMap Name (Array Name)) (stk : Array (Name × Bool))
    (col : Std.HashMap Name UInt8) : Option Name × Std.HashMap Name UInt8 := match stk.back? with
  | none => (none, col)
  | some (n, done) => let stk := stk.pop
    if done then cycleDfsGo adj stk (col.insert n 2)
    else match col[n]? with
      | some 2 => cycleDfsGo adj stk col | some _ => (some n, col)
      | none => let stk := (adj[n]?.getD #[]).foldl (init := stk.push (n, true)) fun s d =>
          if col[d]? == some 2 then s else s.push (d, false)
        cycleDfsGo adj stk (col.insert n 1)
public def hasDeclCycle (decls : Std.HashMap Name ConstantInfo) : Option Name :=
  let (selfCyc, adj) := decls.fold (init := (none, ({} : Std.HashMap Name (Array Name))))
    fun (cyc?, adj) n ci => if cyc?.isSome then (cyc?, adj) else
      let (g, isInd) := (declGroupRep decls n, isIndFamilyInfo ci); let cur := adj[g]?.getD #[]
      let st1 := addNodeEdges decls g isInd ci.type (none, cur.foldl (·.insert ·) {}, cur)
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
public def importStdKEnv (env : Environment) (closure : Std.HashSet Name) :
    IO Kernel.Environment := do
  let imps := (collectStdRoots env closure).map fun m =>
    ({ module := m, importAll := true } : Import)
  let baseEnv ← importModules imps {} (trustLevel := 0) (loadExts := false) (level := .private)
  return baseEnv.checked.get
public def getOrInitCheckedKEnv (env : Environment) (trustedStd : Std.HashSet Name)
    (decls : Std.HashMap Name ConstantInfo) :
    IO (Std.HashSet Name × Kernel.Environment × Bool) := do
  let (usedStd, cached?) := (collectUsedStdMods env trustedStd decls, ← checkedKEnvRef.get)
  if let some (loadedStd, kEnv) := cached? then
    if usedStd.all loadedStd.contains then return (loadedStd, kEnv, false)
  let seeds := cached?.elim usedStd fun _ => trustedStd
  let closure := collectModClosure (buildModIdxMap env.header.moduleNames) env.header.moduleData
    trustedStd seeds.toArray {}
  return (closure, ← importStdKEnv env closure, cached?.isSome)
private def collectIRCalls (body : IR.FnBody) : Array Name := Id.run do
  let mut (stk, out) : Array IR.FnBody × Array Name := (#[body], #[])
  while !stk.isEmpty do
    let b := stk.back!; stk := stk.pop; match b with
    | .vdecl _ _ (.fap f _) n | .vdecl _ _ (.pap f _) n =>
      stk := stk.push n; if !out.contains f then out := out.push f
    | .jdecl _ _ v n => stk := (stk.push n).push v
    | .case _ _ _ alts => stk := alts.foldl (·.push ·.body) stk
    | _ => if !b.isTerminal then stk := stk.push b.body
  return out
private def irOwnerOf (env : Environment) : Name → Name
  | n@(.str p _) | n@(.num p _) => if (env.find? n).isSome then n else irOwnerOf env p | n => n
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
      | .inc x n c p _ => k := .inc x n c p k; u := u.insert x.idx
      | .dec x n c p _ => k := .dec x n c p k; u := u.insert x.idx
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
    | .vdecl x _ (.fap q #[]) (.ret (.var z)) => x==z && c1 q rB rR
    | .vdecl x _ (.fap q #[]) (.inc y _ _ _ (.ret (.var z))) => x==y && y==z && c1 q rB rR
    | _ => false
  let eqS xB rB bB xR rR bR :=
    let (b1, _, u1) := irStripAuxGo env none bB; let (b2, _, u2) := irStripAuxGo env none bR
    let eq k1 := (IR.addParamsRename ∅ (kp xB u1) (kp xR u2)).any fun ρ =>
      (AuditAxiomsC.irBodyEq ρ {} {} k1 b2).isSome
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
private def isCompilerAuxSuffix (s : String) : Bool :=
  s == "_redArg" || s == "_boxed" || s.startsWith "_lam_" || s.startsWith "_closed_" ||
  s.startsWith "spec_" || s.startsWith "_spec_" || s.startsWith "_elam_" ||
  s.startsWith "_boxed_const_"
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
private def isCompilerAuxOf (a n : Name) : Bool :=
  let chk (t : Name) : Bool := t == a || (a.isPrefixOf t &&
    let rec firstAfter : Name → Option (Sum String Nat)
      | .str p s => if p == a then some (.inl s) else firstAfter p
      | .num p k => if p == a then some (.inr k) else firstAfter p | .anonymous => none
    match firstAfter t with
    | some (.inl s) => isCompilerAuxSuffix s | some (.inr _) => true | none => false)
  chk n || (nameAfterLastAt n).any chk
private def isGenuineCasesOn (env : Environment) (casesOnNm : Name) : Bool :=
  match casesOnNm with
  | .str ind "casesOn" => match env.find? ind, env.find? casesOnNm with
    | some (.inductInfo iv), some (.defnInfo cov) =>
      Lean.isCasesOnRecursor env casesOnNm && env.getModuleIdxFor? casesOnNm ==
        env.getModuleIdxFor? ind && !iv.isUnsafe && cov.safety == .safe &&
        !Lean.isExtern env casesOnNm && (Lean.Compiler.getImplementedBy? env casesOnNm).isNone &&
      let projOk := iv.numCtors == 1 && !iv.isRec && iv.numIndices == 0 &&
        match iv.ctors[0]?.bind env.find?, peelNLams (iv.numParams + 3) cov.value with
        | some (.ctorInfo ctv), some body =>
          body == mkAppN (.bvar 0) ((Array.range ctv.numFields).map (Expr.proj ind · (.bvar 1)))
        | _, _ => false
      match Lean.mkCasesOnImp env.checked.get ind with
      | .ok (.defnDecl want) =>
        cov.levelParams == want.levelParams && cov.type == want.type &&
          (cov.value == want.value || projOk)
      | _ => projOk
    | _, _ => false
  | _ => false
private abbrev isTrustedRepoInitMod := AuditAxiomsC.isTrustedRepoInitMod
private abbrev isValidModPkg := AuditAxiomsC.isValidModPkg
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
    let e := Environment.ofKernelEnv ke; match Kernel.check e {} prf with
    | .ok kt => (Kernel.isDefEq e {} kt ty).toOption == some true | .error _ => false
  if let some ke := kEnv? then
    if checkIn ke then return true
    let mut (stk1, seen1, cl1, ok1) : Array Name × Std.HashSet Name ×
        Std.HashMap Name ConstantInfo × Bool := (prf.getUsedConstants ++ ty.getUsedConstants, {},
      {}, true)
    while !stk1.isEmpty && ok1 do
      let d := stk1.back!; stk1 := stk1.pop; if seen1.contains d then continue
      seen1 := seen1.insert d
      let some ci := curEnv.find? d | ok1 := false; break
      if (ke.find? d).any (!·.isAxiom || ci.isAxiom) then continue
      if ci.isUnsafe || (ci matches .defnInfo { safety := .partial, .. }) ||
          (ci.isAxiom && !allowedStd3Axioms.contains d) then ok1 := false; break
      cl1 := cl1.insert d ci; stk1 := pushUsedConsts seen1 stk1 ci.type
      if let some v := ci.value? (allowOpaque := true) then stk1 := pushUsedConsts seen1 stk1 v
      stk1 := match ci with
        | .inductInfo v => pushUnvisitedList seen1 (pushUnvisitedList seen1 stk1 v.all) v.ctors
        | .ctorInfo v => if seen1.contains v.induct then stk1 else stk1.push v.induct
        | .recInfo v | .defnInfo v => pushUnvisitedList seen1 stk1 v.all | _ => stk1
    if !ok1 || (hasDeclCycle cl1).isSome then return false
    let res? ← try
        let ke' ← if cl1.isEmpty then pure ke else Kernel.Environment.replay cl1 ke
        pure (some (checkIn ke'))
      catch _ => pure none
    if let some r := res? then return r
  let mut (stk, seen, closure) : Array Name × Std.HashSet Name × Std.HashMap Name ConstantInfo :=
    (prf.getUsedConstants ++ ty.getUsedConstants, {}, {})
  while !stk.isEmpty do
    let d := stk.back!; stk := stk.pop
    if seen.contains d || isTrustedStdlibMod trustedStd env d then continue
    seen := seen.insert d
    let some ci := curEnv.find? d | return false
    if ci.isUnsafe || (ci matches .defnInfo { safety := .partial, .. }) ||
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
    let baseK ← verifyKEnvMutex.atomically do
      let (loadedStd, baseK0, _) ← getOrInitCheckedKEnv env trustedStd closure
      let needFresh := !used.all loadedStd.contains || closure.fold (init := false) fun b k ci =>
        b || (!ci.isAxiom && (baseK0.find? k).any (·.isAxiom))
      if !needFresh then return baseK0
      if let some (cStd, cKe) ← get then
        if used.all cStd.contains && !closure.fold (init := false) (fun b k ci =>
            b || (!ci.isAxiom && (cKe.find? k).any (·.isAxiom))) then return cKe
      let allUsed := (← get).elim used fun (cStd, _) => cStd.fold (·.insert ·) used
      let bE ← importModules (sigModRoots env trustedStd allUsed) {} (trustLevel := 0)
        (loadExts := false) (level := .private)
      let keNew := bE.checked.get; set (some (allUsed, keNew)); return keNew
    let toRep := closure.fold (init := ({} : Std.HashMap Name ConstantInfo)) fun m k v =>
      if (baseK.find? k).isSome then m else m.insert k v
    let ke' ← if toRep.isEmpty then pure baseK else Kernel.Environment.replay toRep baseK
    return checkIn ke'
  catch _ => return false
private partial def checkStructDecrease (env : Environment) (recPos : Std.HashMap Name Nat)
    (origs smaller : Std.HashSet FVarId) (smallCtors : Array (Bool × Expr × Name × Array Expr))
    (fuel : Nat) (e : Expr) : MetaM Bool := do
  if fuel == 0 then return false
  let mut e := e.consumeMData; while e.isHeadBetaTarget do e := e.headBeta.consumeMData
  if !e.foldConsts false (fun n b => b || recPos.contains n) then return true
  if ← (try Meta.isProp (← Meta.inferType e) catch _ => pure false) then return true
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
              eqC d as[cv.numParams + k]! sfvs[k]!
        | _ => false
      | _, _ => false)
  let rec isSmallAux : Nat → Expr → Bool
    | 0, _ => false
    | d + 1, arg => match arg.consumeMData with
      | .fvar fv => smaller.contains fv | .proj _ _ s => isOrig s || isSmallAux d s
      | a@(.app ..) => match a.getAppFn.consumeMData, a.getAppArgs with
        | .fvar fv, _ => smaller.contains fv
        | .const cn _, as => if (#[``Eq.rec,``Eq.ndrec,``Eq.ndrec_symm].contains cn &&
            as.size == 6) || (#[``cast,``Eq.mp,``Eq.mpr].contains cn && as.size == 4) then
              isSmallAux d as[3]!
          else if #[``Eq.recOn,``Eq.ndrecOn].contains cn && as.size == 6 then isSmallAux d as[5]!
          else (env.find? cn).any fun ci => match ci with
            | .ctorInfo cv => as.size == cv.numParams + cv.numFields &&
              smallCtors.any fun (sM, _, scn, sfvs) => sM && scn == cn &&
                sfvs.size == cv.numFields && allIdx cv.numFields fun k =>
                  eqC d as[cv.numParams + k]! sfvs[k]!
            | _ => false
        | _, _ => false
      | _ => false
  let isSmall := isSmallAux 16
  let rwSC (sc : Array (Bool × Expr × Name × Array Expr)) (fE tE : Expr) :=
    let rp x := if x.consumeMData == fE.consumeMData then tE else x
    sc.map fun (sM, sm, cn, xs) => (sM, rp sm, cn, xs.map rp)
  let checkAlt (alt : Expr) (nFields nBinders : Nat) (matched : Bool)
      (cSmall? : Option (Bool × Expr × Name)) (ixSmall : Array Nat) (extraArgs : Array Expr)
      (scBase := smallCtors) : MetaM Bool :=
    Meta.lambdaBoundedTelescope alt nBinders fun xs altBody => do
      let (s0, fvs) := (List.range (min nFields xs.size)).foldl (init := (smaller, #[]))
        fun (s, a) k => (cond matched (s.insert xs[k]!.fvarId!) s, a.push xs[k]!)
      let smaller' := ixSmall.foldl (init := s0) fun s k =>
        if h : k < xs.size then s.insert xs[k].fvarId! else s
      let smallCtors' := cSmall?.elim scBase fun (sM, sm, cn) =>
        if fvs.size == nFields then scBase.push (sM, sm, cn, fvs) else scBase
      let rec peelExtra (k : Nat) (oS sS : Std.HashSet FVarId)
          (sc : Array (Bool × Expr × Name × Array Expr)) (cur : Expr) : MetaM Bool := do
        let mut c := cur.consumeMData
        while c.isHeadBetaTarget do c := c.headBeta.consumeMData
        if h : k < extraArgs.size then
          if let .lam n t b bi := c then
            let ea := extraArgs[k]
            if ea.consumeMData.isLambda then
              return ← peelExtra (k + 1) oS sS sc (b.instantiate1 ea)
            return ← Meta.withLocalDecl n bi t fun fv =>
              peelExtra (k + 1) (cond (isOrig ea) (oS.insert fv.fvarId!) oS)
                (cond (isSmall ea) (sS.insert fv.fvarId!) sS) (rwSC sc ea fv) (b.instantiate1 fv)
        extraArgs[k:].toArray.allM (checkStructDecrease env recPos oS sS sc (fuel - 1)) <&&>
          checkStructDecrease env recPos oS sS sc (fuel - 1) c
      if xs.size == nBinders then peelExtra 0 origs smaller' smallCtors' altBody
      else extraArgs.allM (checkStructDecrease env recPos origs smaller' smallCtors' (fuel - 1))
        <&&> checkStructDecrease env recPos origs smaller' smallCtors' (fuel - 1) altBody
  let go := checkStructDecrease env recPos
  match e with
  | .const n _ => return !recPos.contains n
  | .lam n t b bi =>
    Meta.withLocalDecl n bi t fun fv => go origs smaller smallCtors (fuel - 1) (b.instantiate1 fv)
  | .letE n t v b _ =>
    if !(← go origs smaller smallCtors (fuel - 1) v) then return false
    Meta.withLetDecl n t v fun fv =>
      go (cond (isOrig v) (origs.insert fv.fvarId!) origs)
        (cond (isSmall v) (smaller.insert fv.fvarId!) smaller) (rwSC smallCtors v fv) (fuel - 1)
        (b.instantiate1 fv)
  | .proj _ _ s | .mdata _ s => go origs smaller smallCtors (fuel - 1) s
  | .forallE .. | .lit _ | .sort _ | .bvar _ | .fvar _ | .mvar _ => return true
  | .app .. =>
    let (fn, args) := (e.getAppFn.consumeMData, e.getAppArgs)
    let checkArgs (lo hi : Nat) : MetaM Bool := (List.range (hi - lo)).allM fun k =>
      go origs smaller smallCtors (fuel - 1) args[lo + k]!
    let chkNonLam (xs : Array Expr) : MetaM Bool := xs.allM fun x =>
      if x.consumeMData.isLambda then pure true else go origs smaller smallCtors (fuel - 1) x
    if let .const n us := fn then
      if let some pos := recPos[n]? then
        return (if h : pos < args.size then isSmall args[pos] else false) &&
          (← args.allM (go origs smaller smallCtors (fuel - 1)))
      let recCase? : Option (Nat × Nat × Nat × Nat × Nat × Nat × Bool × Expr) :=
        match env.find? n with
        | some (.recInfo rv) =>
          let isNR := !(env.find? rv.getMajorInduct matches some (.inductInfo { isRec := true, .. })
            )
          some (rv.getMajorIdx, rv.getFirstMinorIdx, rv.getFirstIndexIdx, rv.numMinors,
            rv.numIndices, rv.getMajorIdx + 1, isNR, rv.type)
        | some (.defnInfo cov) => match n with
          | .str ind "casesOn" => if n != ``Eq.casesOn && isGenuineCasesOn env n then
              match env.find? ind with
              | some (.inductInfo iv) =>
                let fI := iv.numParams + 1; let mj := fI + iv.numIndices; let aS := mj + 1
                some (mj, aS, fI, iv.numCtors, iv.numIndices, aS + iv.numCtors, true, cov.type)
              | _ => none
            else none
          | _ => none
        | _ => none
      if let some (majorIdx, altsStart, firstIdx, numMinors, numIndices, extraStart, isNR, recTy) :=
          recCase? then
        if majorIdx < args.size && altsStart + numMinors <= args.size &&
            extraStart <= args.size then
          let extra := args[extraStart:].toArray
          if !(← checkArgs 0 altsStart) || !(← checkArgs (altsStart + numMinors) extraStart) ||
              !(← chkNonLam extra) then return false
          let (matched, sM) := (isOrig args[majorIdx]! || isSmall args[majorIdx]!,
            isSmall args[majorIdx]!)
          let ixMatched := if isNR then (Array.range numIndices).map fun j =>
            let a := args[firstIdx + j]!; isOrig a || isSmall a else #[]
          let rec colCF (inC : Bool) (x : Expr) (acc : Array FVarId) : Array FVarId :=
            match x.consumeMData with
            | .fvar fv => if inC then acc.push fv else acc
            | y => if !y.isApp then acc else
                match y.getAppFn.consumeMData.constName?.bind env.find? with
                | some (.ctorInfo cv) =>
                  let ys := y.getAppArgs
                  (List.range cv.numFields).foldl (init := acc) fun s k =>
                    (ys[cv.numParams + k]?).elim s (colCF true · s)
                | _ => acc
          let minorInfos ← Meta.forallTelescope recTy fun rxs rvRet =>
            (Array.range numMinors).mapM fun i => do
              Meta.forallTelescope (← Meta.inferType rxs[altsStart + i]!) fun mxs ret =>
                let (rA, sm) := (ret.getAppArgs, ret.getAppFn == rvRet.getAppFn)
                let ixS := if !sm then #[] else
                  (List.range ixMatched.size).foldl (init := #[]) fun s j =>
                    if ixMatched[j]! && j < rA.size then
                      let fvs := colCF false rA[j]! #[]
                      (List.range mxs.size).foldl (init := s) fun a k =>
                        if fvs.contains mxs[k]!.fvarId! && !a.contains k then a.push k else a
                    else s
                match rA.back?.bind (·.getAppFn.constName?) |>.bind env.find? with
                | some (.ctorInfo cv) => pure (if sm then some cv.name else none, cv.numFields,
                    mxs.size, ixS) | _ => pure (none, 0, mxs.size, ixS)
          return ← (List.range numMinors).allM fun i =>
            let (ct?, nF, nB, ixS) := minorInfos[i]?.getD (none, 0, 0, #[])
            checkAlt args[altsStart + i]! nF nB matched (ct?.map (sM, args[majorIdx]!, ·))
              ixS extra
      if #[``Eq.rec, ``Eq.ndrec, ``Eq.ndrec_symm, ``Eq.recOn, ``Eq.ndrecOn].contains n then
        let isOn := n == ``Eq.recOn || n == ``Eq.ndrecOn
        if args.size >= 6 then
          let minorIdx := if isOn then 5 else 3; let extra6 := args[6:].toArray
          if !(← checkArgs 0 minorIdx) || !(← checkArgs (minorIdx + 1) 6) ||
              !(← chkNonLam extra6) then return false
          let (fromE, toE) := (if isOn then args[3]! else args[4]!, args[1]!)
          return ← checkAlt args[minorIdx]! 0 0 false none #[] extra6 (rwSC smallCtors fromE toE)
      if n == ``dite && args.size >= 5 then
        if let some (_, eqL, eqR) := args[1]!.consumeMData.eq? then
          let mut tBr := args[3]!.consumeMData
          while tBr.isHeadBetaTarget do tBr := tBr.headBeta.consumeMData
          let (tFn, eAs) := (tBr.getAppFn.consumeMData, tBr.getAppArgs)
          let okEq := eAs.size == 5 && match tFn.constName? with
            | some ``Eq.ndrec_symm =>
              eAs[4]!.consumeMData == eqL.consumeMData && eAs[1]!.consumeMData == eqR.consumeMData
            | some ``Eq.rec | some ``Eq.ndrec =>
              eAs[1]!.consumeMData == eqL.consumeMData && eAs[4]!.consumeMData == eqR.consumeMData
            | _ => false
          if okEq then
            let (extra, g0) := (args[5:].toArray, go origs smaller smallCtors (fuel - 1))
            if !(← checkArgs 0 3) || !(← chkNonLam extra) ||
                !(← #[eAs[0]!, eAs[1]!, eAs[2]!, eAs[4]!].allM g0) ||
                !(← checkAlt args[4]! 0 1 false none #[] extra smallCtors) then return false
            return ← checkAlt eAs[3]! 0 0 false none #[] extra (rwSC smallCtors eAs[4]! eAs[1]!)
      let isNoConf := match n with
        | .str p "noConfusion" => (env.find? p matches some (.inductInfo _) | some (.ctorInfo _))
        | _ => false
      if (← Meta.isMatcher n) || (← Meta.isMatcherLike n) || Lean.isSparseCasesOn env n ||
          Lean.isCasesOnRecursor env n || isNoConf then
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
private def stepWfLhs (e : Expr) (fSet? : Option (Std.HashSet FVarId) := none) : Option Expr :=
  let noF (x : Expr) := fSet?.all fun s => !hasAnyFVar s x
  let okBr (x : Expr) := fSet?.isNone || x.consumeMData.isLambda || noF x; let e := e.consumeMData
  if fSet?.isNone && e.isHeadBetaTarget then some e.headBeta.consumeMData
  else match e with
  | .proj ``PSigma idx s =>
    if !noF s then none else
      let s := wfHeadBeta s
      if s.getAppFn.constName? == some ``PSigma.mk && s.getAppArgs.size == 4 then
        some s.getAppArgs[2 + idx]!.consumeMData else none
  | .app .. =>
    let (fn, as) := (e.getAppFn.consumeMData, e.getAppArgs)
    match fn.constName? with
    | some ``PSigma.casesOn => if as.size >= 5 && noF as[3]! then
        let m := wfHeadBeta as[3]!
        if m.getAppFn.constName? == some ``PSigma.mk && m.getAppArgs.size == 4 then
          some (mkAppN (mkApp2 as[4]! m.getAppArgs[2]! m.getAppArgs[3]!) as[5:]) else none
      else none
    | some ``PSum.casesOn => if as.size >= 6 && noF as[3]! && okBr as[4]! && okBr as[5]! then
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
  | some (.defnInfo _), .str ind _ =>
    guard (isGenuineCasesOn env cn)
    let iv ← is1C ind; let mj := iv.numParams + 1
    guard (mj + 1 < as.size && !hasAnyFVar fSet as[mj]!)
    let maj := wfHeadBeta as[mj]!
    let some (.ctorInfo cv) := (iv.ctors[0]?).bind env.find? | none
    return mkAppN (mkAppN as[mj + 1]!
      ((Array.range cv.numFields).map (Expr.proj ind · maj))) as[mj + 2:]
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
    if let some r' := stepWfLhs rhs (some fSet) <|> stepWfRec1Ctor env fSet rhs then
      return ← go lhs r'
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
              m.params.all (!hasAnyFVar fSet ·) && m.discrs.all (!hasAnyFVar fSet ·) &&
              m.remaining.all (!hasAnyFVar fSet ·) &&
              m.alts.all fun a => !hasAnyFVar fSet a || a.consumeMData.isLambda)
              <$> Meta.matchMatcherApp? rhs)) then
          let unf m nm (f : Expr) as e := if let (true, some (.defnInfo d)) := (m, env.find? nm)
            then (mkAppN (d.value.instantiateLevelParams d.levelParams f.constLevels!) as).headBeta
            else e
          return ← go (unf lM ln lfn las lhs) (unf rM rn rfn ras rhs)
      return false
    | _, _ => return false
private partial def whnfStopBranch (fuel : Nat) (e : Expr) : MetaM Expr := do
  if fuel == 0 then return e
  let e := e.consumeMData; if e.isHeadBetaTarget then return ← whnfStopBranch (fuel - 1) e.headBeta
  if let .letE _ _ v b _ := e then return ← whnfStopBranch (fuel - 1) (b.instantiate1 v)
  if let .proj t i s := e then
    let sW ← whnfStopBranch (fuel - 1) s; let e' := Expr.proj t i sW; let w ← Meta.whnfCore e'
    return ← if w != e' then whnfStopBranch (fuel - 1) w else pure e'
  let (fn, as) := (e.getAppFn.consumeMData, e.getAppArgs)
  let some n := fn.constName? | return e
  let env ← getEnv
  let isBoolL (x : Expr) := let c := x.consumeMData.getAppFn.consumeMData.constName?
    c == some ``Bool.true || c == some ``Bool.false
  let isDecL (x : Expr) := let x := x.consumeMData; let cn? := x.getAppFn.consumeMData.constName?
    (cn? == some ``Decidable.isTrue || cn? == some ``Decidable.isFalse) ||
    (cn?.any (env.find? · matches some (.ctorInfo _)) &&
      x.getAppArgs.size >= 2 && isBoolL x.getAppArgs[1]!)
  if (n == ``dite || n == ``ite || n == ``Decidable.casesOn) && as.size >= 3 && !isDecL as[2]! then
    return e
  if (n == ``cond || n == ``Bool.casesOn) && as.size >= 2 && !isBoolL as[1]! then return e
  if let some (.recInfo rv) := env.find? n then
    let mj := rv.getMajorIdx; if h : mj < as.size then
      let majW ← whnfStopBranch (fuel - 1) as[mj]; let e' := mkAppN fn (as.set mj majW)
      if majW.getAppFn.consumeMData.constName?.any (env.find? · matches some (.ctorInfo _)) then
        let w ← Meta.whnfCore e'; if w != e' then return ← whnfStopBranch (fuel - 1) w
      return e'
    return e
  if let some (.defnInfo dv) := env.find? n then if dv.safety == .safe then
    return ← whnfStopBranch (fuel - 1)
      (mkAppN (dv.value.instantiateLevelParams dv.levelParams fn.constLevels!) as)
  return e
private def findSplitExpr? (e : Expr) : MetaM (Option Expr) := do
  let w ← whnfStopBranch 64 e; let (fn, as) := (w.getAppFn.consumeMData, w.getAppArgs)
  let env ← getEnv
  match fn.constName? with
  | some ``dite | some ``ite | some ``Decidable.casesOn =>
    if as.size < 3 then return none else
    let d := as[2]!.consumeMData
    if d.getAppFn.constName?.any (env.find? · matches some (.ctorInfo _)) &&
        d.getAppArgs.size >= 2 then return some d.getAppArgs[1]! else return some d
  | some ``cond | some ``Bool.casesOn => return if as.size >= 2 then some as[1]! else none
  | some n => match env.find? n with
    | some (.recInfo rv) => return as[rv.getMajorIdx]? | _ => return none
  | none => return none
private partial def solveStructEqGoal (depth : Nat) (g : MVarId) (prefFvs : Array FVarId) :
    MetaM Bool := do
  let okRefl ← g.withContext do match (← instantiateMVars (← g.getType)).eq? with
    | some (_, l, r) =>
      if (Kernel.isDefEq (← getEnv) (← getLCtx) l r).toOption == some true then
        try g.assign (← Meta.mkEqRefl l); pure true catch _ => pure false
      else pure false
    | none => pure false
  if okRefl || (← try g.contradiction; pure true catch _ => pure false) then return true
  if depth == 0 then return false
  let splitE? ← g.withContext do match (← instantiateMVars (← g.getType)).eq? with
    | some (_, l, r) => return (← findSplitExpr? l) <|> (← findSplitExpr? r) | none => return none
  if let some se := splitE? then
    let mut seBase := se.consumeMData
    while seBase.isProj do match seBase with | .proj _ _ s => seBase := s.consumeMData | _ => break
    let mctx ← getMCtx; let res? ← try
      if seBase.isFVar then some <$> g.cases seBase.fvarId! else
        let g' ← g.change (← g.withContext do match (← instantiateMVars (← g.getType)).eq? with
          | some (_, l, r) => Meta.mkEq (← whnfStopBranch 64 l) (← whnfStopBranch 64 r)
          | none => instantiateMVars (← g.getType))
        match ← g'.generalize #[{ expr := se }] with
        | (#[fv], g'') => some <$> g''.cases fv | _ => pure none
    catch _ => pure none
    if let some subs := res? then if ← subs.allM (fun sg =>
        solveStructEqGoal (depth - 1) sg.mvarId (sg.fields.filterMap (·.fvarId?))) then return true
    setMCtx mctx
  let cands ← g.withContext do
    let mut (out, single) : Array FVarId × Array FVarId := (#[], #[])
    for fv in prefFvs do if !out.contains fv then out := out.push fv
    for ld in ← getLCtx do if !ld.isImplementationDetail && !out.contains ld.fvarId then
      if let some ind := (← whnfStopBranch 32 ld.type).getAppFn.constName? then
        if let some (.inductInfo iv) := (← getEnv).find? ind then
          if !iv.isRec && iv.numCtors != 1 then out := out.push ld.fvarId
          else if #[``Unit, ``PUnit, ``Prod, ``PProd, ``Sigma, ``PSigma].contains ind then
            single := single.push ld.fvarId
    return out ++ single
  for fv in cands do
    let mctx ← getMCtx; if let some subs ← try some <$> g.cases fv catch _ => pure none then
      if ← subs.allM (fun sg => solveStructEqGoal (min (depth - 1) 4) sg.mvarId
          (sg.fields.filterMap (·.fvarId?))) then return true
    setMCtx mctx
  return false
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
          let gVars := gPerm.pickVarying gXs
          let gLhs := unfoldFix g gDv (gPerm.buildArgs fixedArgs gVars)
          let (gFn, gArgs) := (gLhs.getAppFn.consumeMData, gLhs.getAppArgs)
          return gFn == fn && gArgs.size == args.size &&
            allIdx (args.size - 1) (fun k => gArgs[k]! == args[k]!) &&
            checkPackedArg gArgs[args.size - 1]! gIdx dv.all.length gVars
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
      let trySolve (e : Expr) (p0? : Option Expr) : MetaM Bool :=
        withOptions (fun o => Meta.smartUnfolding.set o false) do
          let mv ← Meta.mkFreshExprSyntheticOpaqueMVar (← Meta.mkEq e rhs)
          if ← solveStructEqGoal 24 mv.mvarId! #[] then
            let p ← instantiateMVars mv; verifyPrf (← p0?.elim (pure p) (Meta.mkEqTrans · p))
          else return false
      let wfL ← wfEqStrict env fSet 1024 lhsStep rhs
      if wfL then
        if ← Meta.withConfig ({ · with etaStruct := .none })
            (Meta.withTransparency .default (Meta.isDefEq lhsStep rhs)) then
          if ← verifyPrf (← Meta.mkEqRefl rhs) then return true
      let pushArgRec (e : Expr) : Meta.Simp.SimpM Meta.Simp.Step := do
        let some mApp ← Meta.matchMatcherApp? (alsoCasesOn := true) e | return .continue
        if mApp.remaining.isEmpty || !mApp.params.all (!hasAnyFVar fSet ·) ||
            !mApp.discrs.all (!hasAnyFVar fSet ·) ||
            !mApp.remaining[1:].all (!hasAnyFVar fSet ·) then return .continue
        let some (alpha, beta, fPure) ← Meta.lambdaBoundedTelescope mApp.remaining[0]! 2
            fun fys fBody => do
          if fys.size != 2 || fBody.containsFVar fys[1]!.fvarId! then return none
          return some (← Meta.inferType fys[0]!,
            ← Meta.mkLambdaFVars #[fys[0]!] (← Meta.inferType fBody),
            ← Meta.mkLambdaFVars #[fys[0]!] fBody) | return .continue
        let some motive' ← (Meta.lambdaBoundedTelescope mApp.motive mApp.discrs.size fun mxs mb =>
          match mb with
          | .forallE _ _ b _ => if mxs.size == mApp.discrs.size && !b.hasLooseBVar 0 then
              some <$> Meta.mkLambdaFVars mxs b else pure none | _ => pure none) | return .continue
        let some rel ← (Meta.lambdaTelescope mApp.motive fun mxs mb => match mb with
          | .forallE _ (.forallE bn bd (.forallE _ bd2 _ _) _) _ _ =>
            some <$> Meta.mkLambdaFVars mxs (.lam bn bd bd2 .default)
          | _ => pure none) | return .continue
        let (mn, pub) := (mApp.matcherName, mApp.matcherName ++ `_arg_pusher)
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
        if !(← ((List.range mApp.alts.size).allM fun i =>
          Meta.lambdaBoundedTelescope rApp.alts[i]! mApp.altNumParams[i]! fun bs bR =>
            if bs.size != mApp.altNumParams[i]! then pure false
            else wfEqStrict env fSet 1024 (mkApp (mkAppN mApp.alts[i]! bs) mApp.remaining[0]!) bR
          : MetaM Bool)) then return .continue
        let res0 : Meta.Simp.Result := { expr := prfRhs, proof? := some prf }
        return .continue (some (← res0.addExtraArgs mApp.remaining[1:]))
      let r ← Meta.withConfig ({ · with etaStruct := .none }) <| Meta.withTransparency .all do
        let cfg : Meta.Simp.Config :=
          { dsimp := false, etaStruct := .none, letToHave := false, singlePass := true }
        return (← Meta.Simp.main lhsStep (← Meta.Simp.mkContext (config := cfg))
          (methods := { pre := pushArgRec })).1
      let wfR ← wfEqStrict env fSet 1024 r.expr rhs
      if wfR then
        if ← Meta.withConfig ({ · with etaStruct := .none })
            (Meta.withTransparency .all (Meta.isDefEq r.expr rhs)) then
          if ← verifyPrf (← r.getProof) then return true
      if wfL then if ← trySolve lhsStep none then return true
      if wfR then if ← trySolve r.expr (some (← r.getProof)) then return true
      return false
private def proveStructEqByCases (env : Environment) (trustedStd : Std.HashSet Name)
    (kEnv? : Option Kernel.Environment) (dv : DefinitionVal) (cConst uSubst : Expr)
    (recArgPos : Nat) : MetaM Bool :=
  withOptions (fun o => Meta.smartUnfolding.set o false) <|
    Meta.forallTelescope dv.type fun xs _ => do
    let eqTy ← Meta.mkEq (mkAppN cConst xs) (mkAppN uSubst xs).headBeta
    let mvar ← Meta.mkFreshExprSyntheticOpaqueMVar eqTy
    let pref := (xs[recArgPos]?).elim #[] fun e => #[e.fvarId!]
    unless ← solveStructEqGoal 96 mvar.mvarId! pref do return false
    verifyProofInKEnv env (← getEnv) trustedStd kEnv?
      (← Meta.mkLambdaFVars xs (← instantiateMVars mvar)) (← Meta.mkForallFVars xs eqTy)
private def verifyUnsafeRecOne (env : Environment) (trustedStd : Std.HashSet Name)
    (kEnv? : Option Kernel.Environment) (c : Name) (dv uv : DefinitionVal) :
    IO (Except String Bool) := do
  let env := env.setExporting false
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
        let unfOk ← try
            match ← Meta.getUnfoldEqnFor? (nonRec := false) c with
            | some eqNm => checkEqThm (← getEnv) eqNm | none => pure false
          catch _ => pure false
        if unfOk then return true
        proveStructEqByCases env trustedStd kEnv? dv cConst uSubst si.recArgPos
    return .ok ok catch e => return .error (toString e)
private partial def wfSumValIR : SumVal → Bool
  | .bot | .top => true
  | .ctor _ as => as.all wfSumValIR
  | .choice vs =>
    vs.length >= 2 &&
    let rec go (sn : Std.HashSet Name) : List SumVal → Bool
      | [] => true
      | .ctor c as :: rs => !sn.contains c && as.all wfSumValIR && go (sn.insert c) rs
      | _ :: _ => false
    go {} vs
private partial def hasUnreachMonoIR : Lean.Compiler.LCNF.Code .pure → Bool
  | .unreach _ => true
  | .let _ k => hasUnreachMonoIR k
  | .fun d k | .jp d k => hasUnreachMonoIR d.value || hasUnreachMonoIR k
  | .cases cs => cs.alts.any fun
    | .alt _ _ b => hasUnreachMonoIR b | .default b => hasUnreachMonoIR b
  | .return _ | .jmp _ _ => false
private def stripAuxZfIR : Name → Name
  | .str p "_redArg" | .str p "_boxed" => stripAuxZfIR p
  | n => n
/-- Fast O(N) Park-induction verifier for `functionSummariesExt` (zero `LCNF.compile`). -/
private partial def checkAllZfSoundIR (env : Environment)
    (trustedStd : Std.HashSet Name) (root : Name) :
    Option String := Id.run do
  let sumE := Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt
  let monoE := Lean.Compiler.LCNF.monoExt
  let baseE := Lean.Compiler.LCNF.baseExt
  let isZeroCtorTy (ty : Expr) : Bool :=
    match ty.getAppFn.constName?.bind env.find? with
    | some (.inductInfo iv) => iv.numCtors == 0
    | _ => false
  let mut zfMap : Std.HashMap Name SumVal := {}
  let mut targets : Array (Name × SumVal) := #[]
  for h : i in [:env.header.moduleNames.size] do
    let isStd := trustedStd.contains env.header.moduleNames[i]
    for (k, v) in sumE.getModuleEntries env i ++ sumE.getModuleIREntries env i do
      if v != .top then
        if !isStd && !wfSumValIR v then
          return some s!"forged functionSummariesExt summary for {k} (from {root})"
        zfMap := zfMap.insert k v
        if !isStd then targets := targets.push (k, v)
  for (k, v) in (sumE.toEnvExtension.getState (asyncMode := .sync) env).state.1 do
    if v != .top then
      if !wfSumValIR v then
        return some s!"forged functionSummariesExt summary for {k} (from {root})"
      zfMap := zfMap.insert k v; targets := targets.push (k, v)
  let rec joinV (d : Nat) (a b : SumVal) : SumVal :=
    match d, a, b with
    | 0, _, _ => .top | _, .bot, x => x | _, x, .bot => x | _, .top, _ | _, _, .top => .top
    | d + 1, .ctor c1 a1, .ctor c2 a2 =>
      if c1 == c2 && a1.size == a2.size then
        .ctor c1 ((Array.range a1.size).map fun i => joinV d a1[i]! a2[i]!)
      else .choice [.ctor c1 a1, .ctor c2 a2]
    | d + 1, .choice xs, .ctor c a =>
      let rec ins : List SumVal → List SumVal
        | [] => [.ctor c a]
        | .ctor c0 a0 :: rs =>
          if c0 == c && a0.size == a.size then
            .ctor c ((Array.range a.size).map fun i => joinV d a0[i]! a[i]!) :: rs
          else .ctor c0 a0 :: ins rs
        | x :: rs => x :: ins rs
      let res := ins xs; .choice res
    | d + 1, .ctor c a, .choice ys => joinV (d + 1) (.choice ys) (.ctor c a)
    | d + 1, .choice xs, .choice ys => xs.foldl (joinV d) (.choice ys)
  let rec valLe (v1 v0 : SumVal) : Bool :=
    match v1, v0 with
    | .bot, _ => true | _, .top => true
    | .choice xs, v0 => xs.all (valLe · v0)
    | .ctor c1 a1, .choice ys => ys.any (valLe (.ctor c1 a1) ·)
    | .ctor c1 a1, .ctor c0 a0 =>
      if c1 == c0 then
        a1.size == a0.size && (List.range a1.size).all fun i => valLe a1[i]! a0[i]!
      else match c1 with
        | .num (.str .anonymous "_lit") n =>
          if c0 == ``Nat.zero then n == 0 && a0.isEmpty
          else if c0 == ``Nat.succ then
            n > 0 && a0.size == 1 && valLe (.ctor (.num `_lit (n - 1)) #[]) a0[0]!
          else match env.find? c0 with
            | some (.ctorInfo cv) => cv.numFields == 0 && cv.cidx == n && a0.isEmpty | _ => false
        | _ => false
    | _, _ => false
  let getLay (cn : Name) := AuditAxiomsCEmit.computeCtorLayoutE env.checked.get cn
  let mkIRCt (ci : IR.CtorInfo) (as : Array SumVal) : SumVal :=
    match getLay ci.name, env.find? ci.name with
    | some (nO, nU, sc, flds), some (.ctorInfo cv) =>
      if nO == ci.size && nU == ci.usize && sc == ci.ssize && flds.size == cv.numFields then
        .ctor ci.name (flds.map fun (knd, idx) => if knd == 0 then as[idx]?.getD .top else .top)
      else .top
    | none, some (.ctorInfo cv) =>
      if ci.usize == 0 && ci.ssize == 0 && as.size == cv.numFields then .ctor ci.name as else .top
    | _, _ => .top
  let setIRCtU (cn : Name) (fs : Array SumVal) (uIdx : Nat) (v : SumVal) : Array SumVal :=
    match getLay cn with
    | some (_, _, _, flds) => match flds.findIdx? fun (knd, i) => knd == 1 && i == uIdx with
      | some f => if f < fs.size then fs.set! f v else fs | none => fs
    | none => fs
  let setIRCtS (cn : Name) (fs : Array SumVal) (wIdx bOff : Nat) (v : SumVal) : Array SumVal :=
    match getLay cn with
    | some (nO, nU, _, flds) =>
      if wIdx == nO + nU then
        match flds.findIdx? fun (knd, off) => knd == 2 && off == bOff with
        | some f => if f < fs.size then fs.set! f v else fs | none => fs
      else fs
    | none => fs
  let projIRCt (cn : Name) (fs : Array SumVal) (knd a b : Nat) : SumVal :=
    match getLay cn with
    | some (nO, nU, _, flds) =>
      let idx? :=
        if knd == 0 then flds.findIdx? fun (k, i) => k == 0 && i == a
        else if knd == 1 then flds.findIdx? fun (k, i) => k == 1 && i == a
        else if a == nO + nU then flds.findIdx? fun (k, off) => k == 2 && off == b
        else none
      match idx? with | some f => fs[f]?.getD .top | none => .top
    | none => if knd == 0 then fs[a]?.getD .top else .top
  let rec evalClosed (fuel : Nat) (k : Name) : SumVal :=
    if fuel == 0 then zfMap[k]?.getD .top
    else match IR.findEnvDecl env k with
      | some (.fdecl _ #[] _ bd _) =>
        let rec goC (ve : Std.HashMap Nat SumVal) : IR.FnBody → SumVal
          | .vdecl v _ (.ctor ci as) k | .vdecl v _ (.reuse _ ci _ as) k =>
            let avs := as.map fun | .var x => ve[x.idx]?.getD .top | .erased => .top
            goC (ve.insert v.idx (mkIRCt ci avs)) k
          | .vdecl v _ (.fap g #[]) k => goC (ve.insert v.idx (evalClosed (fuel - 1) g)) k
          | .vdecl v _ (.fap g _) k => goC (ve.insert v.idx (zfMap[g]?.getD .top)) k
          | .vdecl v _ (.lit (.num n)) k => goC (ve.insert v.idx (.ctor (Name.num `_lit n) #[])) k
          | .vdecl v _ (.lit (.str _)) k => goC (ve.insert v.idx (.ctor `String.mk #[.top])) k
          | .vdecl v _ (.box _ x) k | .vdecl v _ (.unbox x) k =>
            goC (ve.insert v.idx (ve[x.idx]?.getD .top)) k
          | .vdecl v _ (.proj i x) k =>
            let pv := match ve[x.idx]?.getD .top with
              | .ctor cn fs => projIRCt cn fs 0 i 0 | _ => .top
            goC (ve.insert v.idx pv) k
          | .vdecl v _ (.uproj i x) k =>
            let pv := match ve[x.idx]?.getD .top with
              | .ctor cn fs => projIRCt cn fs 1 i 0 | _ => .top
            goC (ve.insert v.idx pv) k
          | .vdecl v _ (.sproj w b x) k =>
            let pv := match ve[x.idx]?.getD .top with
              | .ctor cn fs => projIRCt cn fs 2 w b | _ => .top
            goC (ve.insert v.idx pv) k
          | .vdecl v _ _ k => goC (ve.insert v.idx .top) k
          | .sset x w b y _ k =>
            let ve' := match ve[x.idx]? with
              | some (.ctor cn fs) =>
                ve.insert x.idx (.ctor cn (setIRCtS cn fs w b (ve[y.idx]?.getD .top)))
              | _ => ve
            goC ve' k
          | .uset x i y k =>
            let ve' := match ve[x.idx]? with
              | some (.ctor cn fs) =>
                ve.insert x.idx (.ctor cn (setIRCtU cn fs i (ve[y.idx]?.getD .top)))
              | _ => ve
            goC ve' k
          | .set _ _ _ k | .setTag _ _ k | .inc _ _ _ _ k | .dec _ _ _ _ k | .del _ k => goC ve k
          | .ret (.var x) => ve[x.idx]?.getD .top
          | _ => .top
        goC {} bd
      | _ => zfMap[k]?.getD .top
  let uMerge (a b : Std.HashSet (Name × Name)) : Std.HashSet (Name × Name) :=
    if a.isEmpty then b else if b.isEmpty then a else a.fold (·.insert ·) b
  let rec evalMono (ve : Std.HashMap FVarId SumVal) (natZ : Std.HashSet FVarId)
      (jpIn : Std.HashMap FVarId (Array SumVal)) (tag : Name × Name)
      (c : Lean.Compiler.LCNF.Code .pure) :
      SumVal × Std.HashSet (Name × Name) × Std.HashMap FVarId (Array SumVal) :=
    let argV : Lean.Compiler.LCNF.Arg .pure → SumVal | .fvar x => ve[x]?.getD .top | _ => .top
    let isLit0 (a : Lean.Compiler.LCNF.Arg .pure) := match argV a with
      | .ctor ``Nat.zero #[] => true | _ => false
    match c with
    | .let d k =>
      let natZ' := match d.value with
        | .const ``Nat.decEq _ #[a, b] =>
          if isLit0 a || isLit0 b then natZ.insert d.fvarId else natZ
        | _ => natZ
      let v : SumVal := match d.value with
        | .const n _ as => match env.find? n with
          | some (.ctorInfo cv) =>
            let fa := as.extract cv.numParams as.size
            if fa.size == cv.numFields then .ctor n (fa.map argV) else .top
          | _ => match zfMap[n]? with
            | some sv => sv | none => if as.isEmpty then evalClosed 8 n else .top
        | .proj _ i x => match ve[x]?.getD .top with
          | .ctor _ as => as[i]?.getD .top
          | .choice vs => vs.foldl (init := .bot) fun acc v0 =>
            match v0 with | .ctor _ as => joinV 8 acc (as[i]?.getD .top) | _ => .top
          | _ => .top
        | .fvar x as => if as.isEmpty then ve[x]?.getD .top else .top
        | .lit (.nat 0) => .ctor ``Nat.zero #[] | .lit (.nat _) => .ctor ``Nat.succ #[.top]
        | .lit (.str _) => .ctor `String.mk #[.top] | _ => .top
      evalMono (ve.insert d.fvarId v) natZ' jpIn tag k
    | .fun d k =>
      let (rk, uk, jp1) := evalMono ve natZ jpIn tag k
      let (_, ud, _) := evalMono ve natZ {} tag d.value
      (rk, uMerge uk ud, jp1)
    | .jp d k =>
      let (rk, uk, jp1) := evalMono ve natZ jpIn tag k
      match jp1[d.fvarId]? with
      | none => (rk, uk, jp1)
      | some avs =>
        let veU := (List.range d.params.size).foldl (init := ve) fun m i =>
          m.insert d.params[i]!.fvarId (avs[i]?.getD .top)
        let (ru, uu, jp2) := evalMono veU natZ (jp1.erase d.fvarId) tag d.value
        (joinV 8 rk ru, uMerge uk uu, jp2)
    | .jmp j ys =>
      let yVs := ys.map argV
      let mg := match jpIn[j]? with
        | none => yVs
        | some pr0 => (Array.range (max pr0.size yVs.size)).map fun i =>
          joinV 8 (pr0[i]?.getD .bot) (yVs[i]?.getD .bot)
      (.bot, {}, jpIn.insert j mg)
    | .cases cs =>
      let ctorLitM (c cn : Name) : Bool :=
        if c == cn then true
        else match c with
          | .num (.str .anonymous "_lit") n =>
            if cn == ``Nat.zero then n == 0 else if cn == ``Nat.succ then n > 0
            else match env.find? cn with
              | some (.ctorInfo cv) => cv.numFields == 0 && cv.cidx == n | _ => false
          | _ => false
      let isValidLit (n : Nat) : Bool :=
        cs.typeName == ``Nat || match env.find? cs.typeName with
          | some (.inductInfo iv) => iv.ctors.any fun cn => match env.find? cn with
              | some (.ctorInfo cv) => cv.numFields == 0 && cv.cidx == n | _ => false
          | _ => false
      let xv0 := ve[cs.discr]?.getD .top
      let xv := match xv0 with
        | .ctor (.num (.str .anonymous "_lit") n) _ => if isValidLit n then xv0 else .top
        | .choice vs =>
          if vs.any fun | .ctor (.num (.str .anonymous "_lit") n) _ => !isValidLit n | _ => false
          then .top else xv0
        | _ => xv0
      let cM (cn : Name) : Bool := match xv with
        | .bot => false | .top => true | .ctor c _ => ctorLitM c cn
        | .choice vs => vs.any fun | .ctor c _ => ctorLitM c cn | _ => true
      let hD : Bool := match xv with
        | .bot => false | .top => true
        | .ctor c _ => !cs.alts.any fun | .alt cn _ _ => ctorLitM c cn | .default _ => false
        | .choice vs => vs.any fun
          | .ctor c _ => (!cs.alts.any fun | .alt cn _ _ => ctorLitM c cn | .default _ => false)
          | _ => true
      cs.alts.foldl (init := (.bot, {}, jpIn)) fun (accV, accU, accJp) alt => match alt with
        | .alt cn ps ab =>
          if !cM cn || ps.any (fun p => isZeroCtorTy p.type) then (accV, accU, accJp) else
            let fv? : Option (Array SumVal) := match xv with
              | .ctor c as => if c == cn then some as else none
              | .choice vs => match vs.find? fun | .ctor c _ => c == cn | _ => false with
                | some (.ctor _ as) => some as | _ => none
              | _ => none
            let ve1 := (List.range ps.size).foldl (init := ve) fun m i =>
              m.insert ps[i]!.fvarId ((fv?.bind (·[i]?)).getD .top)
            let ve2 := ve1.insert cs.discr (.ctor cn (fv?.getD (Array.replicate ps.size .top)))
            let aTag : Name × Name := if cs.typeName == ``Bool && natZ.contains cs.discr then
                if cn == ``Bool.true then (``Nat, ``Nat.zero)
                else if cn == ``Bool.false then (``Nat, ``Nat.succ) else (cs.typeName, cn)
              else (cs.typeName, cn)
            let (av, au, jp1) := evalMono ve2 natZ accJp aTag ab
            (joinV 8 accV av, uMerge accU au, jp1)
        | .default ab =>
          if !hD then (accV, accU, accJp) else
            let (av, au, jp1) := evalMono ve natZ accJp (cs.typeName, `_default) ab
            (joinV 8 accV av, uMerge accU au, jp1)
    | .return x => (ve[x]?.getD .top, {}, jpIn)
    | .unreach _ => (.bot, ({} : Std.HashSet (Name × Name)).insert tag, jpIn)
  let rec isPureReuseBr : IR.FnBody → Bool
    | .set _ _ _ k | .setTag _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
    | .inc _ _ _ _ k | .dec _ _ _ _ k | .del _ k => isPureReuseBr k
    | .jmp _ _ | .ret _ => true | _ => false
  let rec evalIR (ve : Std.HashMap Nat SumVal) (jpIn : Std.HashMap Nat (Array SumVal))
      (shV : Std.HashSet Nat) (b : IR.FnBody) : SumVal × Std.HashMap Nat (Array SumVal) :=
    match b with
    | .vdecl v _ e k =>
      let (val, shV') : SumVal × Std.HashSet Nat := match e with
        | .ctor ci as | .reuse _ ci _ as =>
          (mkIRCt ci (as.map fun | .var x => ve[x.idx]?.getD .top | .erased => .top), shV)
        | .proj i x => (match ve[x.idx]?.getD .top with
          | .ctor cn fs => projIRCt cn fs 0 i 0 | _ => .top, shV)
        | .uproj i x => (match ve[x.idx]?.getD .top with
          | .ctor cn fs => projIRCt cn fs 1 i 0 | _ => .top, shV)
        | .sproj w b x => (match ve[x.idx]?.getD .top with
          | .ctor cn fs => projIRCt cn fs 2 w b | _ => .top, shV)
        | .fap g as =>
          let isCl := match g with | .str _ s => s.startsWith "_closed_" | _ => false
          let sv := if as.isEmpty && isCl then evalClosed 8 g
            else match zfMap[g]? with
              | some v => v | none => if as.isEmpty then evalClosed 8 g else .top
          (sv, shV)
        | .lit (.num n) => (.ctor (Name.num `_lit n) #[], shV)
        | .lit (.str _) => (.ctor `String.mk #[.top], shV)
        | .box _ x | .unbox x => (ve[x.idx]?.getD .top, shV)
        | .isShared _ => (.top, shV.insert v.idx) | _ => (.top, shV)
      evalIR (ve.insert v.idx val) jpIn shV' k
    | .jdecl j xs u k =>
      let (rk, jp1) := evalIR ve jpIn shV k
      match jp1[j.idx]? with
      | none => (rk, jp1)
      | some avs =>
        let (veU, shU) := (List.range xs.size).foldl (init := (ve, shV)) fun (m, s) i =>
          match avs[i]?.getD .top with
          | .ctor (.str .anonymous "_isSh") #[] =>
            (m.insert xs[i]!.x.idx .top, s.insert xs[i]!.x.idx)
          | pv => (m.insert xs[i]!.x.idx pv, s)
        let (ru, jp2) := evalIR veU (jp1.erase j.idx) shU u; (joinV 8 rk ru, jp2)
    | .jmp j ys =>
      let yVs := ys.map fun
        | .var x => if shV.contains x.idx then .ctor `_isSh #[] else ve[x.idx]?.getD .top
        | .erased => .top
      let mg := match jpIn[j.idx]? with
        | none => yVs
        | some pr0 => (Array.range (max pr0.size yVs.size)).map fun i =>
          match pr0[i]?.getD .bot, yVs[i]?.getD .bot with
          | .ctor (.str .anonymous "_isSh") #[], .ctor (.str .anonymous "_isSh") #[] =>
            .ctor `_isSh #[]
          | .ctor (.str .anonymous "_isSh") #[], .bot
          | .bot, .ctor (.str .anonymous "_isSh") #[] => .ctor `_isSh #[]
          | a, b => joinV 8 a b
      (.bot, jpIn.insert j.idx mg)
    | .case _ x _ alts =>
      let isR := shV.contains x.idx && alts.size == 2 && match alts[0]!, alts[1]! with
        | .ctor ci0 b0, .ctor ci1 _ =>
          ci0.name == ``Bool.false && ci1.name == ``Bool.true && isPureReuseBr b0
        | _, _ => false
      if isR then match alts[1]! with | .ctor _ ab => evalIR ve jpIn shV ab | _ => (.top, jpIn)
      else
        let xv := ve[x.idx]?.getD .top
        let cM (ci : IR.CtorInfo) : Bool := match xv with
          | .bot => false | .top => true
          | .ctor c _ => c == ci.name || c == Name.num `_lit ci.cidx
          | .choice vs => vs.any fun
            | .ctor c _ => c == ci.name || c == Name.num `_lit ci.cidx | _ => true
        let hD : Bool := match xv with
          | .bot => false | .top => true
          | .ctor c _ => !alts.any fun
            | .ctor ci _ => ci.name == c || Name.num `_lit ci.cidx == c | .default _ => false
          | .choice vs => vs.any fun
            | .ctor c _ => !alts.any fun
              | .ctor ci _ => ci.name == c || Name.num `_lit ci.cidx == c | .default _ => false
            | _ => true
        alts.foldl (init := (.bot, jpIn)) fun (accV, accJp) alt => match alt with
          | .ctor ci ab =>
            if !cM ci then (accV, accJp) else
              let nFlds := match env.find? ci.name with
                | some (.ctorInfo cv) => cv.numFields | _ => ci.size
              let ve1 := match xv with
                | .ctor c _ => if c == ci.name then ve else
                  ve.insert x.idx (.ctor ci.name (Array.replicate nFlds .top))
                | .choice vs => match vs.find? fun | .ctor c _ => c == ci.name | _ => false with
                  | some hit => ve.insert x.idx hit | none => ve
                | _ => ve.insert x.idx (.ctor ci.name (Array.replicate nFlds .top))
              let (av, jp1) := evalIR ve1 accJp shV ab; (joinV 8 accV av, jp1)
          | .default ab =>
            if !hD then (accV, accJp) else
              let (av, jp1) := evalIR ve accJp shV ab; (joinV 8 accV av, jp1)
    | .ret (.var x) => (ve[x.idx]?.getD .top, jpIn) | .ret .erased => (.top, jpIn)
    | .unreachable => (.bot, jpIn)
    | .sset x w b y _ k =>
      let ve' := match ve[x.idx]? with
        | some (.ctor cn fs) =>
          ve.insert x.idx (.ctor cn (setIRCtS cn fs w b (ve[y.idx]?.getD .top)))
        | _ => ve
      evalIR ve' jpIn shV k
    | .uset x i y k =>
      let ve' := match ve[x.idx]? with
        | some (.ctor cn fs) =>
          ve.insert x.idx (.ctor cn (setIRCtU cn fs i (ve[y.idx]?.getD .top)))
        | _ => ve
      evalIR ve' jpIn shV k
    | .set _ _ _ k | .setTag _ _ k | .inc _ _ _ _ k | .dec _ _ _ _ k | .del _ k =>
      evalIR ve jpIn shV k
  for (k, v0) in targets do
    let mDecl? := (monoE.getState env).find? k <|> Lean.Compiler.LCNF.getDeclCore? env monoE k
    match mDecl? with
    | some { value := .code cd, .. } =>
      if !valLe (evalMono {} {} {} (.anonymous, .anonymous) cd).1 v0 then
        return some s!"forged functionSummariesExt summary for {k} (from {root})"
    | _ => match IR.findEnvDecl env k with
      | some (.fdecl _ _ _ bd _) =>
        if !valLe (evalIR {} {} {} bd).1 v0 then
          return some s!"forged functionSummariesExt summary for {k} (from {root})"
      | _ => return some s!"forged functionSummariesExt summary for {k} (from {root})"
  let baseUSites (nm : Name) : Std.HashSet (Name × Name) :=
    let goB (x : Name) (acc : Std.HashSet (Name × Name)) : Std.HashSet (Name × Name) :=
      match (baseE.getState env).find? x <|> Lean.Compiler.LCNF.getDeclCore? env baseE x with
      | some { value := .code bc, .. } =>
        if !hasUnreachMonoIR bc then acc
        else uMerge acc (evalMono {} {} {} (.anonymous, .anonymous) bc).2.1
      | _ => acc
    goB (irOwnerOf env ((nameAfterLastAt nm).getD nm)) (goB (stripAuxZfIR nm) (goB nm {}))
  let chkMono (d : Lean.Compiler.LCNF.Decl .pure) : Option String :=
    if Lean.isMarkedMeta env d.name ||
        Lean.isMarkedMeta env (irOwnerOf env ((nameAfterLastAt d.name).getD d.name)) ||
        d.params.any (fun p => isZeroCtorTy p.type) then none
    else match d.value with
      | .code cd =>
        if !hasUnreachMonoIR cd then none
        else
          let uM := (evalMono {} {} {} (.anonymous, .anonymous) cd).2.1
          if uM.isEmpty then none
          else
            let uB := baseUSites d.name
            if uM.any (!uB.contains ·) then
              some s!"forged unreachable branch in monoExt for {d.name} (from {root})"
            else none
      | _ => none
  for h : i in [:env.header.moduleNames.size] do
    if trustedStd.contains env.header.moduleNames[i] then continue
    for d in monoE.getModuleEntries env i do
      if let some err := chkMono d then return some err
  for (_, d) in (monoE.getState env).toList do
    if let some err := chkMono d then return some err
  return none
private def peelLamsIR : Nat → Expr → Option Expr
  | 0, e => some e
  | k + 1, .lam _ _ b _ => peelLamsIR k b
  | _, _ => none
private def peelAllLamsIR : Expr → Nat × Expr
  | .lam _ _ b _ => let (k, r) := peelAllLamsIR b; (k + 1, r)
  | e => (0, e)
private def peelForallsIR : Nat → Expr → Option (Array Expr × Expr)
  | 0, e => some (#[], e)
  | k + 1, .forallE _ d b _ => (peelForallsIR k b).map fun (ds, r) => (#[d] ++ ds, r)
  | _, _ => none
private def isEqOrHEqIR (e : Expr) : Bool :=
  let fn := e.getAppFn; let n := e.getAppNumArgs
  (fn.isConstOf ``Eq && n == 3) || (fn.isConstOf ``HEq && n == 4)
private def isGenuineNoConfusionIR (env : Environment) (n : Name) (info : NoConfusionInfo) :
    Bool := AuditAxiomsCEmit.isGenuineNoConfE env env.checked.get n info
private def isGenuineSparseCasesOnIR (env : Environment) (n : Name) : Bool := Id.run do
  let some (.defnInfo v) := env.find? n | return false
  if v.safety != .safe || Lean.isExtern env n || (Lean.Compiler.getImplementedBy? env n).isSome then
    return false
  match Lean.Meta.getSparseCasesOnInfoCore env n with
  | some si =>
    let some (.inductInfo iv) := env.find? si.indName | return false
    if iv.isUnsafe then return false
    let some (.defnInfo cv) := env.find? (mkCasesOnName si.indName) | return false
    let some (.recInfo recV) := env.find? (mkRecName si.indName) | return false
    let ctors := si.insterestingCtors
    if v.levelParams != cv.levelParams || ctors.isEmpty || ctors.size >= iv.numCtors then
      return false
    let mut sn : Std.HashSet Name := {}
    for c in ctors do
      if sn.contains c || !iv.ctors.contains c then return false
      sn := sn.insert c
    let expMaj := iv.numParams + 1 + iv.numIndices
    let expAr := expMaj + 1 + ctors.size + 1
    if si.majorPos != expMaj || si.arity != expAr then return false
    let lv :: us := v.levelParams.map Level.param | return false
    let some (ds, r) := peelForallsIR expAr v.type | return false
    let mIdxInR := expAr - 1 - iv.numParams
    let rAs := r.getAppArgs
    if r.getAppFn != .bvar mIdxInR || rAs.size != iv.numIndices + 1 then return false
    for j in [:iv.numIndices + 1] do
      if rAs[j]! != .bvar (expAr - 1 - (iv.numParams + 1 + j)) then return false
    if ds[expMaj]!.getAppFn != .const si.indName us then return false
    for idx in [:ctors.size] do
      let some (.ctorInfo ctorV) := env.find? ctors[idx]! | return false
      let some (_, mr) := peelForallsIR ctorV.numFields ds[expMaj + 1 + idx]! | return false
      let mShift := (expMaj + 1 + idx) - 1 - iv.numParams + ctorV.numFields
      if mr.getAppFn != .bvar mShift || mr.getAppNumArgs != iv.numIndices + 1 then return false
      let cApp := mr.getAppArgs.back!
      let cAppAs := cApp.getAppArgs
      if cApp.getAppFn != .const ctors[idx]! us ||
         cAppAs.size != iv.numParams + ctorV.numFields then return false
      for f in [:ctorV.numFields] do
        if cAppAs[iv.numParams + f]! != .bvar (ctorV.numFields - 1 - f) then return false
    let some (eDs, eR) := peelForallsIR 1 ds[expAr - 1]! | return false
    let eMShift := (expAr - 1) - 1 - iv.numParams + 1
    if !eDs[0]!.getAppFn.isConstOf ``Nat.hasNotBit || eR.getAppFn != .bvar eMShift ||
       eR.getAppNumArgs != iv.numIndices + 1 then return false
    let some body := peelLamsIR (expAr - 1) v.value | return false
    let bAs := body.getAppArgs
    let recBase := iv.numParams + recV.numMotives
    let minorOff := (iv.all.takeWhile (· != si.indName)).foldl (init := 0) fun s a =>
      s + match env.find? a with | some (.inductInfo ivA) => ivA.numCtors | _ => 0
    if body.getAppFn != .const (mkRecName si.indName) (lv :: us) ||
       bAs.size != recBase + recV.numMinors + iv.numIndices + 1 then return false
    if bAs.back! != .bvar ctors.size then return false
    for cidx in [:iv.numCtors] do
      let c := iv.ctors[cidx]!
      let some (.ctorInfo ctorV) := env.find? c | return false
      let (nLams, ab) := peelAllLamsIR bAs[recBase + minorOff + cidx]!
      if nLams < ctorV.numFields + 1 then return false
      match ctors.idxOf? c with
      | some mIdx =>
        let expFn := Expr.bvar (ctors.size - 1 - mIdx + nLams)
        let abAs := ab.getAppArgs
        if ab.getAppFn != expFn || abAs.size != ctorV.numFields then return false
        for f in [:ctorV.numFields] do
          if abAs[f]! != .bvar (nLams - 1 - f) then return false
      | none =>
        if ab.getAppFn != .bvar 0 || ab.getAppNumArgs != 1 then return false
    return true
  | none =>
    let .str ct "elim" := n | return false
    let nMod := env.getModuleIdxFor? n
    let some (.ctorInfo cv) := env.find? ct | return false
    let some (.inductInfo iv) := env.find? cv.induct | return false
    if iv.isUnsafe || iv.numCtors <= 1 ||
       env.getModuleIdxFor? ct != nMod || env.getModuleIdxFor? cv.induct != nMod then return false
    let some (.defnInfo casV) := env.find? (mkCasesOnName cv.induct) | return false
    if v.levelParams != casV.levelParams then return false
    let lv :: us := v.levelParams.map Level.param | return false
    let ar := iv.numParams + 1 + iv.numIndices + 1 + 1 + 1
    let some (ds, r) := peelForallsIR ar v.type | return false
    let some body := peelLamsIR ar v.value | return false
    let mIdxInR := ar - 1 - iv.numParams
    if r.getAppFn != .bvar mIdxInR || r.getAppNumArgs != iv.numIndices + 1 then return false
    let hTy := ds[ar - 2]!
    if !hTy.getAppFn.isConstOf ``Eq || hTy.getAppNumArgs != 3 then return false
    let hAs := hTy.getAppArgs
    if hAs[1]!.getAppFn != .const (mkCtorIdxName cv.induct) us ||
       hAs[2]! != .lit (.natVal cv.cidx) then return false
    let some (_, mr) := peelForallsIR cv.numFields ds[ar - 1]! | return false
    if mr.getAppFn != .bvar ((ar - 1) - 1 - iv.numParams + cv.numFields) ||
       mr.getAppNumArgs != iv.numIndices + 1 then return false
    let cApp := mr.getAppArgs.back!
    let cAppAs := cApp.getAppArgs
    if cApp.getAppFn != .const ct us || cAppAs.size != iv.numParams + cv.numFields then return false
    for f in [:cv.numFields] do
      if cAppAs[iv.numParams + f]! != .bvar (cv.numFields - 1 - f) then return false
    let bAs := body.getAppArgs
    let expB := iv.numParams + 1 + 1 + iv.numIndices + 1 + 1 + 1
    if body.getAppFn != .const (mkCtorElimName cv.induct) (lv :: us) || bAs.size != expB then
      return false
    if bAs[iv.numParams]! != .bvar (iv.numIndices + 3) ||
       bAs[iv.numParams + 1]! != .lit (.natVal cv.cidx) ||
       bAs[iv.numParams + 2 + iv.numIndices]! != .bvar 2 then return false
    let up := bAs.back!
    return up.getAppFn.isConstOf ``PULift.up && up.getAppArgs.back? == some (.bvar 0)
public partial def hasBadIRSetIR (gl : Std.HashSet Nat) : IR.FnBody → Bool
  | .vdecl v _ (.fap _ #[]) k => hasBadIRSetIR (gl.insert v.idx) k
  | .vdecl v _ (.proj _ x) k | .vdecl v _ (.uproj _ x) k | .vdecl v _ (.sproj _ _ x) k =>
    hasBadIRSetIR (if gl.contains x.idx then gl.insert v.idx else gl) k
  | .vdecl _ _ (.reset _ x) k | .vdecl _ _ (.reuse x _ _ _) k =>
    gl.contains x.idx || hasBadIRSetIR gl k
  | .vdecl _ _ _ k => hasBadIRSetIR gl k
  | .jdecl _ _ v k => hasBadIRSetIR gl v || hasBadIRSetIR gl k
  | .set x _ _ k | .uset x _ _ k | .sset x _ _ _ _ k | .setTag x _ k =>
    gl.contains x.idx || hasBadIRSetIR gl k
  | .case _ _ _ as => as.any (hasBadIRSetIR gl ·.body)
  | x => if x.isTerminal then false else hasBadIRSetIR gl x.body
public partial def hasIRMutIR : IR.FnBody → Bool
  | .vdecl _ _ (.reset _ _) _ | .vdecl _ _ (.reuse ..) _ | .vdecl _ _ (.isShared _) _
  | .set .. | .uset .. | .sset .. | .setTag .. => true
  | .vdecl _ _ _ k => hasIRMutIR k | .jdecl _ _ v k => hasIRMutIR v || hasIRMutIR k
  | .case _ _ _ as => as.any (hasIRMutIR ·.body)
  | x => if x.isTerminal then false else hasIRMutIR x.body
private partial def isStaticGroundIRAux (env : Environment) (fl : Nat) : IR.FnBody → Bool
  | .vdecl _ _ (.lit _) k | .vdecl _ _ (.ctor _ _) k | .vdecl _ _ (.pap _ _) k
  | .vdecl _ _ (.box _ _) k | .inc _ _ _ _ k | .dec _ _ _ _ k => isStaticGroundIRAux env fl k
  | .vdecl _ _ (.fap g #[]) k => fl > 0 && (match IR.findEnvDecl env g with
      | some (.fdecl _ #[] _ bg _) => isStaticGroundIRAux env (fl - 1) bg | _ => false) &&
    isStaticGroundIRAux env fl k
  | .ret _ => true | _ => false
private partial def irPureNoApIR (isStd : Name → Bool) (cl0 : Std.HashSet Nat)
    (faps0 : Array Name) : IR.FnBody → Option (Array Name)
  | .vdecl v _ e k =>
    let argCl (ys : Array IR.Arg) := ys.any fun | .var x => cl0.contains x.idx | .erased => false
    match e with
    | .ap _ _ => none
    | .pap _ _ => irPureNoApIR isStd (cl0.insert v.idx) faps0 k
    | .ctor _ ys | .reuse _ _ _ ys =>
      irPureNoApIR isStd (if argCl ys then cl0.insert v.idx else cl0) faps0 k
    | .proj _ x => irPureNoApIR isStd (if cl0.contains x.idx then cl0.insert v.idx else cl0) faps0 k
    | .fap f ys =>
      if isStd f then
        if argCl ys then none else irPureNoApIR isStd cl0 (faps0.push f) k
      else irPureNoApIR isStd (cl0.insert v.idx) (faps0.push f) k
    | _ => irPureNoApIR isStd cl0 faps0 k
  | .jdecl _ ps v k =>
    let cl1 := ps.foldl (init := cl0) fun s p =>
      if p.ty matches .object | .tobject then s.insert p.x.idx else s
    match irPureNoApIR isStd cl1 faps0 v with
    | some f1 => irPureNoApIR isStd cl0 f1 k | none => none
  | .case _ _ _ as =>
    as.foldlM (init := faps0) fun acc a => irPureNoApIR isStd cl0 acc a.body
  | x => if x.isTerminal then some faps0 else irPureNoApIR isStd cl0 faps0 x.body
private def isClosedAuxNmIR : Name → Bool
  | .str p s => s.startsWith "_closed_" || isClosedAuxNmIR p
  | .num p _ => isClosedAuxNmIR p | .anonymous => false
private def stripAuxSIR : Name → Name
  | .str p "_redArg" | .str p "_boxed" => stripAuxSIR p
  | n => n
private def impureExprToIRType? : Expr → Option IR.IRType
  | .const ``Float [] => some .float | .const ``Float32 [] => some .float32
  | .const ``UInt8 [] => some .uint8 | .const ``UInt16 [] => some .uint16
  | .const ``UInt32 [] => some .uint32 | .const ``UInt64 [] => some .uint64
  | .const ``USize [] => some .usize | .const ``lcErased [] => some .erased
  | .const `obj [] => some .object | .const `tobj [] => some .tobject
  | .const `tagged [] => some .tagged | .const ``lcVoid [] => some .void | _ => none
private def impureSigMatchesIR (s0 : Lean.Compiler.LCNF.Signature .impure) : IR.Decl → Bool
  | .fdecl _ xs rty _ _ =>
    impureExprToIRType? s0.type == some rty && s0.params.size == xs.size &&
    allIdx xs.size fun k =>
      impureExprToIRType? s0.params[k]!.type == some xs[k]!.ty &&
      s0.params[k]!.borrow == xs[k]!.borrow
  | _ => false
public def irExecDepsIR (env : Environment) (trustedStd : Std.HashSet Name) (c : Name) :
    Option (Array Name) := Id.run do
  let isStd (n : Name) := (env.getModuleIdxFor? n).bind (env.header.moduleNames[·.toNat]?)
    |>.any trustedStd.contains
  let mut (q, sn, out) : Array Name × Std.HashSet Name × Array Name := (#[c], {}, #[])
  while !q.isEmpty do
    let x := q.back!; q := q.pop
    if sn.contains x then continue
    sn := sn.insert x
    let some d@(.fdecl _ xs _ bd _) := IR.findEnvDecl env x | return none
    if hasBadIRSetIR {} bd then return none
    if (Lean.Compiler.LCNF.getSigCore? env Lean.Compiler.LCNF.impureSigExt x).any
        (!impureSigMatchesIR · d) then return none
    let cl0 := xs.foldl (init := ({} : Std.HashSet Nat)) fun s p =>
      if p.ty matches .object | .tobject then s.insert p.x.idx else s
    let some fs := irPureNoApIR isStd cl0 #[] bd | return none
    for f in fs do
      if (f == ``getObjTagNat || #[``Array.getInternalBorrowed, ``Array.get!InternalBorrowed,
          ``Array.ugetBorrowed].contains f) && isStd f then continue
      let f0 := match f with
        | .str b "_override" =>
          if isStd f && classifySpecialImpl (fun _ => true)
              (fun d => (env.getModuleIdxFor? d).bind (env.header.moduleNames[·.toNat]?)) b f == 4
          then b else f
        | _ => f
      let fBase := stripAuxSIR f0
      if (env.find? f0).isSome then out := out.push f0
      else if isStd f then
        if (env.find? fBase).isSome then out := out.push fBase
        else if isImpureInitDecl f || isImpureInitDecl fBase || isPanicLeaf f ||
            isPanicLeaf fBase || ((env.getModuleIdxFor? f).bind
              (env.header.moduleNames[·.toNat]?)).any (fun m =>
                isImpureDeadSysDecl m f || isImpureDeadSysDecl m fBase) then
          return none
      else if (match IR.findEnvDecl env f with
          | some (.fdecl _ #[] _ bf _) => isStaticGroundIRAux env 8 bf | _ => false) then
        continue
      else if isClosedAuxNmIR f then
        if !sn.contains f then q := q.push f
      else
        let own := irOwnerOf env ((nameAfterLastAt f).getD f)
        if (env.find? own).isSome then
          if own != c then out := out.push own
          if !sn.contains f then q := q.push f
        else return none
  return some out
private def privModOf? (n : Name) : Option Name :=
  let rec strip : Name → Option Name
    | .str p s => if p == Lean.privateHeader then some (.mkSimple s) else (strip p).map (.str · s)
    | _ => none
  (Lean.privatePrefix? n).bind fun | .num p 0 => strip p | _ => none
public def checkEnvModulesIR (env : Environment) (trustedStd : Std.HashSet Name) (root : Name)
    (allowDeferPriv : Bool := false) : IO (Option String) := do
  let stripIrNm : Name → Name
    | .str (.str p "_redArg") "_boxed" | .str p "_redArg" | .str p "_boxed" => p | u => u
  let chkFor (mIdx : Nat) (nm : Name) : Option String :=
    let mNm := env.header.moduleNames[mIdx]!; let b := (nameAfterLastAt nm).getD nm
    let uB := stripIrNm nm
    let own := if (env.find? nm).isSome then nm else irOwnerOf env b
    let okPos := (env.getModuleIdxFor? nm).all (·.toNat == mIdx) &&
      ((env.find? uB).isNone || env.getModuleIdxFor? uB == some mIdx) &&
      (privModOf? b).all (· == mNm) &&
      (privModOf? b == some mNm ||
        ((env.find? own).isSome && env.getModuleIdxFor? own == some mIdx &&
          (nm == own || isCompilerAuxOf own b || isCompilerAuxOf own nm)))
    if okPos then none else some s!"foreign LCNF/IR override {nm} in {mNm} (from {root})"
  let addOwn (m : Std.HashMap Name Name) (mNm nm : Name) (isStd : Bool) :
      Option String × Std.HashMap Name Name :=
    match m[nm]? with
    | some prev =>
      if prev != mNm && (!isStd || !trustedStd.contains prev) then
        (some s!"duplicate LCNF/IR key {nm} in {mNm} (prev {prev}, from {root})", m)
      else (none, m)
    | none => (none, m.insert nm mNm)
  let mut ownOf : Std.HashMap Name Name := {}
  for h : i in [:env.header.moduleNames.size] do
    let mNm := env.header.moduleNames[i]; let isStd := trustedStd.contains mNm
    if let some md := env.header.moduleData[i]? then
      for h2 : j in [:md.constNames.size] do
        if !(md.constants[j]? matches some (.thmInfo _)) then
          let (err?, m') := addOwn ownOf mNm md.constNames[j] isStd; ownOf := m'
          if err?.isSome then return err?
  let mainM := env.header.mainModule
  let (locCErr?, ownOf1) := env.checked.get.constants.map₂.foldl
    (init := ((none : Option String), ownOf)) fun (e?, m) cn ci =>
      if e?.isSome || (ci matches .thmInfo _) then (e?, m) else addOwn m mainM cn false
  ownOf := ownOf1; if locCErr?.isSome then return locCErr?
  let chkArr {α : Type} (ownM : Std.HashMap Name Name) (mIdx : Nat) (mNm : Name) (isStd : Bool)
      (arr : Array α) (f : α → Name) : Option String × Std.HashMap Name Name := Id.run do
    let mut s := ownM
    for x in arr do
      let nm := f x; if !isStd then if let some err := chkFor mIdx nm then return (some err, s)
      let (err?, s') := addOwn s mNm nm isStd; s := s'; if err?.isSome then return (err?, s)
    return (none, s)
  let (baseE, monoE, sigE, sumE) := (Lean.Compiler.LCNF.baseExt, Lean.Compiler.LCNF.monoExt,
    Lean.Compiler.LCNF.impureSigExt, Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt)
  let (bEs, mEs, sEs, fEs) :=
    ((baseE.toEnvExtension.getState (asyncMode := .sync) env).importedEntries,
     (monoE.toEnvExtension.getState (asyncMode := .sync) env).importedEntries,
     (sigE.toEnvExtension.getState (asyncMode := .sync) env).importedEntries,
     (sumE.toEnvExtension.getState (asyncMode := .sync) env).importedEntries)
  for h : i in [:env.header.moduleNames.size] do
    let (m, isStd) := (env.header.moduleNames[i], trustedStd.contains env.header.moduleNames[i])
    if !isStd then
      if env.header.moduleData[i]?.any (fun md => !md.isModule ||
          md.imports.any (fun d => d.importAll && trustedStd.contains d.module)) ||
          !(Lean.Compiler.LCNF.Simp.ConstantFold.folderExt.getModuleEntries env i).isEmpty ||
          !(Lean.Compiler.LCNF.passManagerExt.getModuleEntries env i).isEmpty ||
          !(Lean.Compiler.LCNF.passManagerExt.getModuleIREntries env i).isEmpty ||
          !isValidModPkg m (env.getModulePackageByIdx? i) ||
          !(baseE.getModuleIREntries env i).isEmpty || !(monoE.getModuleIREntries env i).isEmpty ||
          !(sigE.getModuleIREntries env i).isEmpty then
        return some s!"non-empty irBaseExts/folder/cpass/pkg/impAll in {m} (from {root})"
      let mut needPriv := false
      let isStub (n : Name) (okThm : Bool) : Bool := (env.find? n).any fun ci =>
        ci.isAxiom && (Lean.getOriginalConstKind? env n == some .defn ||
          (okThm && Lean.getOriginalConstKind? env n == some .thm))
      let deferOk (n : Name) (okThm : Bool) : Bool := allowDeferPriv && isStub n okThm &&
        !Lean.isExtern env n && (Lean.Compiler.getImplementedBy? env n).isNone
      let cns := env.header.moduleData[i]?.elim #[] (·.constNames)
      if let some badSp := cns.find? fun n =>
          Lean.isSparseCasesOn env n && !Lean.isMarkedMeta env n && !deferOk n false &&
          !isGenuineSparseCasesOnIR env n then
        return some s!"forged sparseCasesOnExt {badSp} in {m} (from {root})"
      if allowDeferPriv && cns.any (fun n => Lean.isSparseCasesOn env n &&
          !Lean.isMarkedMeta env n && isStub n false) then needPriv := true
      let auxEs := Lean.auxRecExt.getModuleEntries env i
      if let some badAux := auxEs.find? fun n =>
          if Lean.isMarkedMeta env n then false
          else if let .str ind "casesOn" := n then !Lean.isMarkedMeta env ind &&
            !isGenuineCasesOn env n && !((env.find? ind matches some (.inductInfo _)) &&
              (env.find? n).any fun ci => (ci matches .thmInfo _) ||
                (ci.isAxiom && Lean.getOriginalConstKind? env n == some .thm))
          else !deferOk n true && !AuditAxiomsCEmit.isValidAuxRecEntryE env env.checked.get n then
        return some s!"forged auxRecExt {badAux} in {m} (from {root})"
      if allowDeferPriv && auxEs.any (fun n => !Lean.isMarkedMeta env n &&
          !(n matches .str _ "casesOn") && isStub n true) then needPriv := true
      let ncEs := Lean.noConfusionExt.getModuleEntries env i
      if let some (badNC, _) := ncEs.find? fun (n, info) => !Lean.isMarkedMeta env n &&
          !deferOk n false && !isGenuineNoConfusionIR env n info then
        return some s!"forged noConfusionExt {badNC} in {m} (from {root})"
      if allowDeferPriv && ncEs.any (fun (n, _) => !Lean.isMarkedMeta env n && isStub n false) then
        needPriv := true
      let pfEs := Lean.projectionFnInfoExt.getModuleEntries env i
      if let some (badPF, _) := pfEs.find? fun (n, info) => !Lean.isMarkedMeta env n &&
          !deferOk n true && !AuditAxiomsCEmit.isGenuineProjFnE env env.checked.get n info then
        return some s!"forged projectionFnInfoExt {badPF} in {m} (from {root})"
      if allowDeferPriv && pfEs.any (fun (n, _) => !Lean.isMarkedMeta env n && isStub n true) then
        needPriv := true
      if needPriv then return some "__NEEDS_PRIV__"
      let exE := Lean.exportAttr.ext.getModuleEntries env i ++
        Lean.exportAttr.ext.getModuleIREntries env i
      if let some (badEx, _) := exE.find? fun (_, sym) => !(m ==
          `LeanQbe.T.Amd64.Native.QbePhoasJitBridge && sym.toString.startsWith "lk_phoas_jit_") then
        return some s!"@[export] attr on {badEx} in {m} (from {root})"
      if let some (badBI, _) := (Lean.builtinInitAttr.ext.getModuleEntries env i ++
          Lean.builtinInitAttr.ext.getModuleIREntries env i)[0]? then
        return some s!"@[builtin_init] attr on {badBI} in {m} (from {root})"
      let (mIn, irIn) := (Lean.regularInitAttr.ext.getModuleEntries env i,
        Lean.regularInitAttr.ext.getModuleIREntries env i)
      let nmOk := #[`Kraken.ForLean, `LeanQbe.T.FastInterp.AttestBridge, `BvDecideQbe.FFI,
        `LeanQbe.T.Examples.NumOpt.Src.HeaderElab, `BvDecideQbe.Prover, `BvDecideQbePlugin,
        `LeanQbe.T.Examples.Quartz.Elab.QuartzTermSyntax, `LeanQbe.Bedrock2.Notation,
        `SundanceTactic.Preprocess, `SundanceTactic.Solve, `SundanceTactic.Tactic]
      if let some (badIr, _) := irIn.find? fun p => !mIn.contains p && !nmOk.contains m then
        return some s!"@[init] ir-only attr on {badIr} in {m} (from {root})"
      if let some (badIn, _) := (mIn ++ irIn).find? fun (n, fn) =>
          !isTrustedRepoInitMod m ||
          (fn != .anonymous && (env.find? n).any fun ci => !(ci matches .opaqueInfo _ ||
            (ci.isAxiom && Lean.getOriginalConstKind? env n == some .opaque))) then
        return some s!"@[init] attr on {badIn} in {m} (from {root})"
      if let some (badCI, _) := (Lean.Compiler.implementedByAttr.ext.getModuleEntries env i ++
          Lean.Compiler.implementedByAttr.ext.getModuleIREntries env i).find? fun (n, _) =>
          (n matches .str _ "casesOn") || Lean.isSparseCasesOn env n then
        return some s!"@[implemented_by] on eliminator {badCI} in {m} (from {root})"
    let step {α : Type} (o : Std.HashMap Name Name) (arr : Array α) (f : α → Name) :=
      chkArr o i m isStd arr f
    let chkDup {α : Type} (arr : Array α) (f : α → Name) : Option String := Id.run do
      if isStd then return none
      let mut sn : Std.HashSet Name := {}
      for a in arr do
        let nm := f a
        if sn.contains nm then return some s!"duplicate IR/LCNF ext entry {nm} in {m} (from {root})"
        sn := sn.insert nm
      return none
    let irM1 := IR.declMapExt.getModuleIREntries env i
    let irM0 := IR.declMapExt.getModuleEntries env i
    if !isStd then
      if let some d := (irM1 ++ irM0).find? (AuditAxiomsCEmit.irCallsMetaE env env.checked.get) then
        return some s!"cross-phase non-meta -> meta IR call in {d.name} ({m}, from {root})"
    if let some ed := chkDup irM1 (·.name) <|> chkDup irM0 (·.name) then return some ed
    let (e1, s1) := step ownOf irM1 (·.name)
    ownOf := s1; if e1.isSome then return e1
    let (e2, s2) := step ownOf irM0 (·.name)
    ownOf := s2; if e2.isSome then return e2
    if hB : i < bEs.size then
      if let some ed := chkDup bEs[i] (·.name) then return some ed
      let (eB, sB) := step ownOf bEs[i] (·.name); ownOf := sB; if eB.isSome then return eB
    if hM : i < mEs.size then
      if let some ed := chkDup mEs[i] (·.name) then return some ed
      let (eM, sM) := step ownOf mEs[i] (·.name); ownOf := sM; if eM.isSome then return eM
    if hS : i < sEs.size then
      if let some ed := chkDup sEs[i] (·.name) then return some ed
      let (eS, sS) := step ownOf sEs[i] (·.name); ownOf := sS; if eS.isSome then return eS
    if hF : i < fEs.size then
      let (eF, sF) := step ownOf fEs[i] (·.1); ownOf := sF; if eF.isSome then return eF
  let gIR (i : Nat) :=
    IR.declMapExt.getModuleEntries env i ++ IR.declMapExt.getModuleIREntries env i
  if let some badInd ← AuditAxiomsCEmit.chkIndExtForE env trustedStd gIR then
    return some s!"foreign indExt entry in {badInd} (from {root})"
  let chkLoc (nm : Name) : Option String :=
    let base := (nameAfterLastAt nm).getD nm; let uB := stripIrNm nm
    let own := if (env.find? nm).isSome then nm else irOwnerOf env base
    if ownOf[nm]?.all (· == mainM) && (env.getModuleIdxFor? nm).isNone &&
        (env.getModuleIdxFor? uB).isNone &&
        (privModOf? base).all (· == mainM) && (env.find? own).isSome &&
        (env.getModuleIdxFor? own).isNone &&
        (nm == own || isCompilerAuxOf own base || isCompilerAuxOf own nm) then none
    else some s!"local LCNF/IR override {nm} in {mainM} (from {root})"
  for d in IR.getDecls env do
    if let some err := chkLoc d.name then return some err
    if AuditAxiomsCEmit.irCallsMetaE env env.checked.get d then
      return some s!"cross-phase local non-meta -> meta IR call in {d.name} ({mainM}, from {root})"
  let chkMap {α : Type} (m : PHashMap Name α) : Option String :=
    m.foldl (init := none) fun acc k _ => acc <|> chkLoc k
  let chkSG (n0 : Name) : Option String := Id.run do
    let mut (stk, sn) : Array Name × Std.HashSet Name := (#[n0], {})
    while !stk.isEmpty do
      let x := stk.back!; stk := stk.pop; if sn.contains x then continue else sn := sn.insert x
      if let some g := Lean.Compiler.LCNF.getSimpleGroundExpr env x then
        if (env.getModuleIdxFor? x).isSome then
          return some s!"forged foreign simpleGround {x} (from {root})"
        match g with
        | .ctor _ oa _ _ | .pap _ oa | .array oa =>
          for a in oa do match a with
            | .rawReference _ => return some s!"forged rawReference {x} (from {root})"
            | .reference r => if !sn.contains r then stk := stk.push r | _ => pure ()
        | .reference r => if !sn.contains r then stk := stk.push r
        | .nameMkStr xs => for (r, _) in xs do if !sn.contains r then stk := stk.push r
        | _ => pure ()
    return none
  if let some err := chkMap (baseE.getState env) <|> chkMap (monoE.getState env) <|>
      chkMap (sigE.getState env) <|> chkMap (IR.declMapExt.getState env) <|>
      chkMap (Lean.Compiler.LCNF.impureExt.getState env) <|>
      chkMap (sumE.getState env) <|>
      (Lean.Compiler.LCNF.impureExt.getState env).foldl (init := none) (fun a k _ => a <|> chkSG k)
      <|> (Lean.Compiler.LCNF.declOrderExt.getState env).1.findSome? chkSG
      <|> (IR.getDecls env).findSome? (chkSG ·.name)
      <|> env.checked.get.constants.map₂.foldl (init := none) (fun a k _ => a <|> chkSG k)
      then return some err
  for (k, _) in (sumE.toEnvExtension.getState (asyncMode := .sync) env).state.1 do
    if let some err := chkLoc k then return some err
  let (flS, isLoc) := (Lean.Compiler.LCNF.Simp.ConstantFold.folderExt.getState env,
    fun (n : Name) => (env.getModuleIdxFor? n).isNone)
  let locExtOk := flS.1.isEmpty && flS.2.map₂.isEmpty &&
    (Lean.Compiler.LCNF.passManagerExt.getState env).1.isEmpty &&
    isValidModPkg mainM env.getModulePackage? &&
    (Lean.exportAttr.ext.getState env).1.isEmpty && (Lean.exportAttr.ext.getState env).2.isEmpty &&
    (Lean.builtinInitAttr.ext.getState env).1.isEmpty &&
    (Lean.builtinInitAttr.ext.getState env).2.isEmpty &&
    (Lean.noConfusionExt.getState env).foldl (fun b n z =>
      b && isLoc n && (Lean.isMarkedMeta env n || isGenuineNoConfusionIR env n z)) true &&
    env.checked.get.constants.map₂.foldl (fun b n _ =>
      b && (!Lean.isSparseCasesOn env n || Lean.isMarkedMeta env n ||
        isGenuineSparseCasesOnIR env n)) true &&
    (Lean.projectionFnInfoExt.getState env).foldl (fun b n z =>
      b && isLoc n && (Lean.isMarkedMeta env n ||
        AuditAxiomsCEmit.isGenuineProjFnE env env.checked.get n z)) true &&
    (Lean.auxRecExt.getState env).all (fun n => isLoc n && (Lean.isMarkedMeta env n ||
      if let .str ind "casesOn" := n then isGenuineCasesOn env n ||
        ((env.find? ind matches some (.inductInfo _)) && (env.find? n).any (· matches .thmInfo _))
      else AuditAxiomsCEmit.isValidAuxRecEntryE env env.checked.get n)) &&
    (Lean.IR.UnboxResult.unboxAttr.ext.getState env).all isLoc &&
    !(Lean.Compiler.implementedByAttr.ext.getState env).1.any (fun n =>
      (n matches .str _ "casesOn") || Lean.isSparseCasesOn env n) &&
    (Lean.regularInitAttr.ext.getState env).1.all (fun n => isLoc n && isTrustedRepoInitMod mainM)
  if !locExtOk then return some s!"local compiler ext override in {mainM} (from {root})"
  if let some err := checkAllZfSoundIR env trustedStd root then return some err
  return none
private initialize aaScOkCa : Std.Mutex (Std.HashMap (Name × Array Name × Array Nat)
    (Std.HashSet Name)) ← Std.Mutex.new {}
private initialize aaDangerCa : Std.Mutex (Std.HashMap (Name × Array Name × Array Nat)
    (Std.HashSet Name × Std.HashSet Nat)) ← Std.Mutex.new {}

private def chkScopedIRBatch (env : Environment) (trustedStd : Std.HashSet Name)
    (irRoots : Array Name) (root : Name)
    (getExpEnv : IO (Option Environment) := pure none) :
    IO (Array String × Std.HashSet Name) := do
  let clearAllDangerExtIR := @AuditAxiomsCEmit.clearAllDangerExtE
  let isDangerCompModIR (e : Environment) (_ : Std.HashSet Name) (m : Name) :=
    AuditAxiomsCEmit.isDangerCompModE e m (getModIRDecls e)
  let (irStripAuxIR, hoistScCtorIR) := (AuditAxiomsCEmit.irStripAuxE, AuditAxiomsCEmit.hoistScCtorE)
  let env := env.setExporting false
  let mns := env.header.moduleNames
  let skipSelf (m : Name) : Bool :=
    trustedStd.contains m || m == `LeanQbe.T.Native.Std3GuardElab ||
    m == `LeanQbe.T.Native.Std3GuardC || m == `LeanQbe.T.Native.Std3GuardCEmit ||
    m == `LeanQbe.T.Native.Std3GuardCInit
  let scKey := (env.header.mainModule, mns, env.header.moduleData.map (·.constNames.size))
  let (dangerMods, dangerIdxs) ← match ← aaDangerCa.atomically (return (← get)[scKey]?) with
    | some hit => pure hit
    | none =>
      let mut dm : Std.HashSet Name := {}
      let mut di : Std.HashSet Nat := {}
      if !skipSelf env.header.mainModule && isDangerCompModIR env trustedStd env.header.mainModule
        then dm := dm.insert env.header.mainModule
      for i in [:mns.size] do
        let m := mns[i]!
        if !skipSelf m && isDangerCompModIR env trustedStd m then
          dm := dm.insert m; di := di.insert i
      aaDangerCa.atomically (modify fun mp =>
        (if mp.size >= 32 then {} else mp).insert scKey (dm, di))
      pure (dm, di)
  let isDangerDecl (c : Name) : Bool :=
    let m := (getModuleName? env c).getD env.header.mainModule
    (env.getModuleIdxFor? c).isNone || dangerMods.contains m
  let auxIRNms (c : Name) : Array Name :=
    #[c.str "_redArg", c.str "_boxed", (c.str "_redArg").str "_boxed"]
  let isCompDef (c : Name) : Bool :=
    let m := (getModuleName? env c).getD env.header.mainModule
    !skipSelf m && !Lean.isMarkedMeta env c && !Lean.isExtern env c &&
    (Lean.Compiler.getImplementedBy? env c).isNone &&
    ((IR.findEnvDecl env c matches some (.fdecl ..)) ||
      (auxIRNms c).any (fun a => IR.findEnvDecl env a matches some (.fdecl ..)) ||
      (Lean.Compiler.LCNF.getDeclCore? env Lean.Compiler.LCNF.baseExt c).isSome ||
      (Lean.Compiler.LCNF.getDeclCore? env Lean.Compiler.LCNF.monoExt c).isSome) &&
    (match env.find? c with
      | some (.defnInfo dv) => dv.safety == .safe || isGenuineCtorIdxImplTarget env c
      | _ => false)
  let mut (todoSet, seeds, indSet) : Std.HashSet Name × Array Name × Std.HashSet Name :=
    ({}, #[], {})
  let addSeed (c : Name) (ts : Std.HashSet Name) (qs : Array Name) :
      Std.HashSet Name × Array Name :=
    if isDangerDecl c && !ts.contains c && isCompDef c then (ts.insert c, qs.push c)
    else (ts, qs)
  for c in irRoots do
    if let some im := Lean.Compiler.getImplementedBy? env c then
      if isGenuineCtorIdxImplTarget env im then
        let (t, s) := addSeed im todoSet seeds; todoSet := t; seeds := s
    let (t, s) := addSeed c todoSet seeds; todoSet := t; seeds := s
    if isDangerDecl c then match env.find? c with
      | some (.inductInfo iv) => for ia in iv.all do indSet := indSet.insert ia
      | some (.ctorInfo cv) => if let some (.inductInfo iv) := env.find? cv.induct then
          for ia in iv.all do indSet := indSet.insert ia
      | _ => pure ()
  let depsOf (m : Name) : Array Name :=
    let a := match env.find? m with | some (.defnInfo dv) => dv.value.getUsedConstants | _ => #[]
    match env.find? (m ++ `_unsafe_rec) with
    | some (.defnInfo uv) => a ++ uv.value.getUsedConstants | _ => a
  if seeds.isEmpty then return (#[], {})
  let mut q : Array Name := seeds
  while !q.isEmpty do
    let x := q.back!; q := q.pop
    if let some (.defnInfo dv) := env.find? x then
      for g in dv.all do let (t, s) := addSeed g todoSet q; todoSet := t; q := s
      for d in dv.value.getUsedConstants do
        if let some im := Lean.Compiler.getImplementedBy? env d then
          if isGenuineCtorIdxImplTarget env im then
            let (t, s) := addSeed im todoSet q; todoSet := t; q := s
        let (t, s) := addSeed d todoSet q; todoSet := t; q := s
        if isDangerDecl d then match env.find? d with
          | some (.inductInfo iv) => for ia in iv.all do indSet := indSet.insert ia
          | some (.ctorInfo cv) => if let some (.inductInfo iv) := env.find? cv.induct then
              for ia in iv.all do indSet := indSet.insert ia
          | _ => pure ()
  let (locIR, locB, locM) := (IR.declMapExt.getState env, Lean.Compiler.LCNF.baseExt.getState env,
    Lean.Compiler.LCNF.monoExt.getState env)
  let hasLocImpOvr : Bool :=
    (locIR.foldl (init := false) fun b k _ =>
      b || (env.getModuleIdxFor? (irOwnerOf env ((nameAfterLastAt k).getD k))).isSome) ||
    (locB.foldl (init := false) fun b k _ =>
      b || (env.getModuleIdxFor? (irOwnerOf env ((nameAfterLastAt k).getD k))).isSome) ||
    (locM.foldl (init := false) fun b k _ =>
      b || (env.getModuleIdxFor? (irOwnerOf env ((nameAfterLastAt k).getD k))).isSome)
  let okSet : Std.HashSet Name ← if !hasLocImpOvr then
      pure ((← aaScOkCa.atomically (return (← get)[scKey]?)).getD {})
    else pure {}
  let isCachedImp (c : Name) : Bool := !hasLocImpOvr && (env.getModuleIdxFor? c).isSome &&
    okSet.contains c
  let runTodo := todoSet.toArray.filter (!isCachedImp ·)
  if runTodo.isEmpty then return (#[], {})
  let runSet : Std.HashSet Name := runTodo.foldl (·.insert ·) {}
  let repOf (c : Name) : Name := match env.find? c with
    | some (.defnInfo dv) => dv.all.headD c | _ => c
  let mut (grpMap, allReps) : Std.HashMap Name (Array Name) × Array Name := ({}, #[])
  for c in runTodo do
    let r := repOf c
    if !grpMap.contains r then
      let mems : Array Name := match env.find? r with
        | some (.defnInfo dv) => dv.all.toArray.filter runSet.contains | _ => #[r]
      grpMap := grpMap.insert r mems; allReps := allReps.push r
  let (impReps, locReps0) := allReps.partition fun r => (env.getModuleIdxFor? r).isSome
  let mut (vis, sortedLoc) : Std.HashMap Name UInt8 × Array Name := ({}, #[])
  for r0 in locReps0 do
    if vis.contains r0 then continue
    let mut dfs : Array (Name × Bool) := #[(r0, false)]
    while !dfs.isEmpty do
      let (u, done) := dfs.back!; dfs := dfs.pop
      if done then
        if vis[u]? != some 2 then
          vis := vis.insert u 2
          if grpMap.contains u && (env.getModuleIdxFor? u).isNone then
            sortedLoc := sortedLoc.push u
      else if !vis.contains u then
        vis := vis.insert u 1; dfs := dfs.push (u, true)
        for m in grpMap[u]?.getD #[u] do
          for d in depsOf m do
            if (env.getModuleIdxFor? d).isNone &&
                !skipSelf ((getModuleName? env d).getD env.header.mainModule) then
              let dr := if runSet.contains d then repOf d else d
              if dr != u && !vis.contains dr then dfs := dfs.push (dr, false)
  let mut clrModIdxs := dangerIdxs
  for c in runTodo do
    if let some mi := env.getModuleIdxFor? c then clrModIdxs := clrModIdxs.insert mi.toNat
  let isClrMod (mi : Nat) : Bool := clrModIdxs.contains mi
  let (spReset, spRestore) ← AuditAxiomsCEmit.mkExtResetE env `Lean.sparseCasesOnExt
  let (specReset, _) ←
    AuditAxiomsCEmit.mkExtResetE env `Lean.Compiler.LCNF.Specialize.specCacheExt
  let resetLocCaches (e : Environment) : Environment :=
    let e1 := Lean.closedTermCacheExt.setState (asyncMode := .sync) (log := .unlogged) e default
    let e2 := Lean.Compiler.LCNF.auxDeclCacheExt.toEnvExtension.setState (asyncMode := .sync)
      (log := .unlogged) e1 ([], {})
    Lean.Compiler.LCNF.impureExt.setState (asyncMode := .sync) (log := .unlogged) e2 {}
  let resetGrpEnv (e : Environment) : Environment := resetLocCaches (specReset e)
  let (bExt, mExt, sExt) := (Lean.Compiler.LCNF.baseExt, Lean.Compiler.LCNF.monoExt,
    Lean.Compiler.LCNF.impureSigExt)
  let sumE := Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt
  let isAux (n : Name) : Bool := (env.find? n).isNone
  let ownFn (g : Name) : Name := irOwnerOf env ((nameAfterLastAt g).getD g)
  let isClrLoc (nm : Name) : Bool :=
    let ow := if (env.find? nm).isSome then nm else ownFn nm
    (env.getModuleIdxFor? ow).isSome || runSet.contains ow
  let wipeLoc {α γ : Type} (ext : PersistentEnvExtension α α (PHashMap Name γ))
      (e : Environment) : Environment :=
    let ee := ext.toEnvExtension; let s := ee.getState (asyncMode := .sync) e
    let st' := s.state.foldl (init := ({} : PHashMap Name γ)) fun m k v =>
      if isClrLoc k then m else m.insert k v
    ee.setState (asyncMode := .sync) (log := .unlogged) e { s with state := st' }
  let eBase1 := wipeLoc sExt (wipeLoc mExt (wipeLoc bExt (resetGrpEnv env)))
  let eBase2 :=
    let ee := sumE.toEnvExtension; let s := ee.getState (asyncMode := .sync) eBase1
    let l1 := s.state.1.filter fun (k, _) => !isClrLoc k
    let l2 := s.state.2.foldl (init := ({} : PHashMap Name SumVal)) fun m k v =>
      if isClrLoc k then m else m.insert k v
    ee.setState (asyncMode := .sync) (log := .unlogged) eBase1 { s with state := (l1, l2) }
  let eBase0 ← AuditAxiomsCEmit.clearScopedPExtsE eBase2 isClrMod
  let indSeeds := runTodo.foldl (init := irRoots ++ indSet.toArray) fun a c =>
    match env.find? c with
    | some (.defnInfo dv) => a ++ dv.type.getUsedConstants ++ dv.value.getUsedConstants | _ => a
  let some eBase ← AuditAxiomsCEmit.compileClrIndsE Lean.Compiler.LCNF.compileInductives eBase0
      trustedStd indSeeds
    | return (#[s!"@[csimp] inductive layout mismatch on {runTodo[0]!} (from {root})"],
        ({} : Std.HashSet Name).insert runTodo[0]!)
  let oldBByOw := AuditAxiomsCEmit.buildOldPureByOwnerE bExt env env.checked.get isClrMod
    runSet.contains ownFn
  let oldMByOw := AuditAxiomsCEmit.buildOldPureByOwnerE mExt env env.checked.get isClrMod
    runSet.contains ownFn
  let oldFByOw : Std.HashMap Name (Array (Name × SumVal)) := Id.run do
    let mut out : Std.HashMap Name (Array (Name × SumVal)) := {}
    let addF (mp : Std.HashMap Name (Array (Name × SumVal))) (p : Name × SumVal) :=
      let ow := if (env.checked.get.find? p.1).isSome then p.1 else ownFn p.1
      if runSet.contains ow then mp.insert ow ((mp[ow]?.getD #[]).push p) else mp
    for i in [:mns.size] do
      if isClrMod i then
        for p in sumE.getModuleEntries env i do out := addF out p
        for p in sumE.getModuleIREntries env i do out := addF out p
    for p in (sumE.toEnvExtension.getState (asyncMode := .sync) env).state.2.toList do
      out := addF out p
    return out
  let compileGrp (eIn : Environment) (grp : Array Name)
      (noEC noRe clrBM : Bool) : IO (Option Environment) := do
    let mut (gSet, gMods) : Std.HashSet Name × Std.HashSet Nat := ({}, {})
    for c in grp do
      gSet := gSet.insert c
      if let some mi := eIn.getModuleIdxFor? c then gMods := gMods.insert mi.toNat
    let isGDecl (nm : Name) : Bool := gSet.contains nm || ((env.find? nm).isNone &&
      let ow := irOwnerOf env ((nameAfterLastAt nm).getD nm)
      gSet.contains ow && ((env.getModuleIdxFor? ow).isNone || !AuditAxiomsCEmit.isGenAuxNmE nm))
    let e0 := if clrBM then
        let eBM := clearAllDangerExtIR mExt
          (clearAllDangerExtIR bExt eIn gMods.contains isGDecl (·.name))
          gMods.contains isGDecl (·.name)
        let ee := sumE.toEnvExtension; let s := ee.getState (asyncMode := .sync) eBM
        let imp' := s.importedEntries.mapIdx fun mi arr =>
          if gMods.contains mi then arr.filter fun (k, _) => !isGDecl k else arr
        let l1 := s.state.1.filter fun (k, _) => !isGDecl k
        let l2 := s.state.2.foldl (init := ({} : PHashMap Name SumVal)) fun m k v =>
          if isGDecl k then m else m.insert k v
        ee.setState (asyncMode := .sync) (log := .unlogged) eBM
          { s with importedEntries := imp', state := (l1, l2) }
      else eIn
    let eCl := Lean.Compiler.LCNF.auxDeclCacheExt.toEnvExtension.setState (asyncMode := .sync)
      (log := .unlogged) (Lean.Compiler.LCNF.impureExt.setState (asyncMode := .sync)
        (log := .unlogged) e0 {}) ([], {})
    let eRun0 := clearAllDangerExtIR sExt eCl gMods.contains isGDecl (·.name)
    let needSp := grp.any (isSparseCasesOn eRun0 ·)
    let eRun := if needSp then spReset eRun0 else eRun0
    let o1 := if noEC then Lean.Compiler.LCNF.compiler.extract_closed.set default false else default
    let o2 := if noRe then Lean.Compiler.LCNF.compiler.reuse.set o1 false else o1
    let c2 : Core.Context :=
      { fileName := "<aa-scoped-ir>", fileMap := default, options := o2, maxHeartbeats := 0 }
    try
      let (_, st) ← (Core.CoreM.toIO (ctx := c2) (s := { env := eRun })) <|
        Lean.Compiler.LCNF.CompilerM.run (Lean.Compiler.LCNF.PassManager.run grp o2)
      pure (some (if needSp then spRestore eRun0 st.env else st.env))
    catch _ => pure none
  let chkGrpCore (eIn : Environment) (grp : Array Name)
      (oldIR0? : Option (PHashMap Name IR.Decl) := none)
      (noEC : Bool := false) (noRe : Bool := false) (clrBM : Bool := false) :
      IO (Option Environment × Array (Name × String)) := do
    let oldIR := oldIR0?.getD (IR.declMapExt.getState eIn)
    match ← compileGrp eIn grp noEC noRe clrBM with
    | none =>
      let mut es : Array (Name × String) := #[]
      for c in grp do
        if (IR.findEnvDecl env c matches some (.fdecl ..)) ||
            (auxIRNms c).any (fun a => IR.findEnvDecl env a matches some (.fdecl ..)) ||
            oldBByOw.contains c || oldMByOw.contains c || oldFByOw.contains c then
          es := es.push (c, s!"@[csimp] baked IR mismatch on {c} (from {root})")
      return (none, es)
    | some eNext =>
      let irSt := IR.declMapExt.getState eNext
      let irPairOk (r1 r2 : Name) : Bool := Id.run do
        let mut (stk, vis) : Array (Name × Name) × Std.HashSet (Name × Name) := (#[(r1, r2)], {})
        while !stk.isEmpty do
          let (f1, f2) := stk.back!; stk := stk.pop
          if vis.contains (f1, f2) then continue
          vis := vis.insert (f1, f2)
          let isNewF2 := (irSt.find? f2).isSome && (oldIR.find? f2).isNone
          if f1 == f2 && f1 != r1 && !isNewF2 then continue
          let some d1@(.fdecl _ xs1 r1t b1 _) := IR.findEnvDecl env f1 | return false
          let d2? := if f2 == r2 then irSt.find? f2 else irSt.find? f2 <|> IR.findEnvDecl env f2
          let some (.fdecl _ xs2 r2t b2 _) := d2? | return false
          if r1t != r2t || xs1.size != xs2.size ||
              !(List.range xs1.size).all (fun k => xs1[k]!.ty == xs2[k]!.ty &&
                xs1[k]!.borrow == xs2[k]!.borrow) then return false
          if (Lean.Compiler.LCNF.getSigCore? env Lean.Compiler.LCNF.impureSigExt f1).any
              (!impureSigMatchesIR · d1) then return false
          let ((b1', a1), (b2', a2)) :=
            (irStripAuxIR isAux (hoistScCtorIR env trustedStd b1),
             irStripAuxIR isAux (hoistScCtorIR env trustedStd b2))
          if a1.size != a2.size then return false
          let some ρ := IR.addParamsRename ∅ xs1 xs2 | return false
          if (AuditAxiomsC.irBodyEq ρ {} {} b1' b2').isNone then return false
          for i in [:a1.size] do
            let p := (a1[i]!, a2[i]!)
            if !vis.contains p then stk := stk.push p
        return true
      let newF := (sumE.toEnvExtension.getState (asyncMode := .sync) eNext).state.2
      let mut es : Array (Name × String) := #[]
      for c in grp do
        let hasIR := IR.findEnvDecl env c matches some (.fdecl ..)
        let auxIRs := (auxIRNms c).filter fun a => IR.findEnvDecl env a matches some (.fdecl ..)
        let oldBs := oldBByOw[c]?.getD #[]; let oldMs := oldMByOw[c]?.getD #[]
        let oldFs := oldFByOw[c]?.getD #[]
        if !hasIR && auxIRs.isEmpty && oldBs.isEmpty && oldMs.isEmpty && oldFs.isEmpty then
          continue
        let sumOk := oldFs.isEmpty || Id.run do
          let newOwns : Array SumVal := newF.foldl (init := #[]) fun a k v =>
            if k == c || (isAux k && ownFn k == c) then a.push v else a
          return oldFs.all fun (k, vOld) =>
            if k == c then sumLeIR ((newF.find? c).getD .top) vOld
            else match newF.find? k with
              | some vNew => sumLeIR vNew vOld || newOwns.any (sumLeIR · vOld)
              | none => vOld == .top || newOwns.any (sumLeIR · vOld)
        let ok := (!hasIR || irPairOk c c) && auxIRs.all (fun a => irPairOk a a) && sumOk &&
          AuditAxiomsCEmit.chkPureExtsMatchE env eNext isAux ownFn c oldBs oldMs bExt mExt irPairOk
        if !ok then es := es.push (c, s!"@[csimp] baked IR mismatch on {c} (from {root})")
      return (some eNext, es)
  let chkGrp (eIn : Environment) (grp : Array Name) (isImp : Bool) :
      IO (Option Environment × Array (Name × String)) := do
    let (eN?, es) ← chkGrpCore eIn grp none false false isImp
    if eN?.isSome && es.isEmpty then return (if isImp then some eIn else eN?, es)
    let cMod := env.getModuleIdxFor? grp[0]!
    let noImpAll := cMod.any fun mi =>
      env.header.moduleData[mi.toNat]?.any fun md => md.isModule && md.imports.all (!·.importAll)
    let mut (ows, owS) : Array Name × Std.HashSet Name := (#[], {})
    for c in grp do
      for ow in AuditAxiomsCEmit.collectForeignClosedOwnersE env env.checked.get c isCompDef
          (fun g => irOwnerOf env ((nameAfterLastAt g).getD g)) do
        if !owS.contains ow then owS := owS.insert ow; ows := ows.push ow
    let keepK (k : Name) : Bool := grp.contains k ||
      ((env.find? k).isNone && grp.contains (irOwnerOf env ((nameAfterLastAt k).getD k)))
    let runRetry (useExp hideF noEC noRe warmOws : Bool) : IO (Option Environment) := do
      let eBaseR ← if useExp then
          match ← getExpEnv with
          | some eP =>
            pure <| AuditAxiomsCEmit.overlayExpPureExtsE bExt mExt sumE eIn eP cMod
              (fun _ => false) (fun _ => false)
          | none => return none
        else
          pure (if hideF then AuditAxiomsCEmit.hideForeignPureExtsE bExt mExt sumE eIn cMod
            else eIn)
      let mut eTry := resetGrpEnv eBaseR
      if warmOws then
        for ow in ows do
          let og : Array Name := match env.find? ow with
            | some (.defnInfo dv) => dv.all.toArray.filter isCompDef | _ => #[ow]
          if let some e' ← compileGrp eTry og noEC noRe true then eTry := e'
      let (eR?, esR) ← chkGrpCore eTry grp (some {}) noEC noRe isImp
      if !esR.isEmpty then return none
      if isImp then return some eIn
      return eR?.map (AuditAxiomsCEmit.mergeGrpExtsE bExt mExt sExt sumE eIn · keepK)
    let mut okE? : Option Environment := none
    if !ows.isEmpty then okE? ← runRetry false false false false true
    if okE?.isNone && noImpAll then okE? ← runRetry true false false false (!ows.isEmpty)
    if okE?.isNone && noImpAll then okE? ← runRetry false true false false (!ows.isEmpty)
    if okE?.isNone then okE? ← runRetry false false true false false
    if okE?.isNone && !ows.isEmpty then okE? ← runRetry false false true false true
    if okE?.isNone then okE? ← runRetry false false true true false
    if okE?.isNone && noImpAll then okE? ← runRetry true false true false false
    match okE? with | some eR => return (some eR, #[]) | none => return (eN?, es)
  let mut badItems : Array (Name × String) := #[]
  if !impReps.isEmpty then
    let nW := min 8 impReps.size
    let runW (w : Nat) : IO (Array (Name × String)) := do
      let mut (eOut, j) := (#[], w)
      while j < impReps.size do
        let r := impReps[j]!; j := j + nW
        let (_, es) ← chkGrp eBase (grpMap[r]?.getD #[r]) true
        eOut := eOut ++ es
      return eOut
    if nW <= 1 then badItems := badItems ++ (← runW 0)
    else
      let tks ← (Array.range nW).mapM fun w => IO.asTask (prio := .dedicated) (runW w)
      for tk in tks do badItems := badItems ++ (← IO.ofExcept tk.get)
  let mut eAcc := eBase
  for r in sortedLoc do
    let (eN?, es) ← chkGrp (resetGrpEnv eAcc) (grpMap[r]?.getD #[r]) false
    badItems := badItems ++ es
    if let some eN := eN? then eAcc := eN
  let mut (errs, badSet) : Array String × Std.HashSet Name := (#[], {})
  for (c, msg) in badItems do errs := errs.push msg; badSet := badSet.insert c
  let impDone := runTodo.filter fun c => (env.getModuleIdxFor? c).isSome && !badSet.contains c
  if !hasLocImpOvr && !impDone.isEmpty then
    aaScOkCa.atomically (modify fun mp =>
      let mp0 := if mp.size >= 32 then {} else mp
      mp0.insert scKey (impDone.foldl (·.insert ·) (mp0[scKey]?.getD {})))
  return (errs, badSet)

@[noinline] public def verifyIRRecompileIO (env : Environment)
    (trustedStd initMods : Std.HashSet Name) (kEnv? : Option Kernel.Environment)
    (irRoots : Array Name) (root : Name) (irVerified : Std.HashSet Name)
    (getExpEnv : IO (Option Environment) := pure none) :
    IO (Array String × Array Name) := do
  let mut (seen, urTodo, scRoots, candOk, gErrs) : Std.HashSet Name ×
      Array (Name × DefinitionVal × DefinitionVal) × Array Name × Array Name × Array String :=
    (irVerified, #[], #[], #[], #[])
  for c in irRoots do
    if seen.contains c then continue
    seen := seen.insert c
    let isStd := isTrustedStdlibMod trustedStd env c
    if !isStd then
      if let (some (.defnInfo dv), some (.defnInfo uv)) :=
          (env.find? c, env.find? (c ++ `_unsafe_rec)) then urTodo := urTodo.push (c, dv, uv)
      scRoots := scRoots.push c
      if let some ge ← AuditAxiomsC.checkGhostModC env trustedStd initMods c
          (isGenuineCtorIdxImplTarget env c) then
        gErrs := gErrs.push s!"@[csimp] {ge} (from {root})"
      else
        candOk := candOk.push c
    else
      candOk := candOk.push c
  let mut scBad : Std.HashSet Name := {}
  if !scRoots.isEmpty then
    let (scErrs, sb) ← chkScopedIRBatch env trustedStd scRoots root getExpEnv
    gErrs := gErrs ++ scErrs; scBad := sb
  if !scBad.isEmpty then candOk := candOk.filter (!scBad.contains ·)
  if urTodo.isEmpty then return (gErrs, candOk)
  let numW := min 8 urTodo.size
  let runUr (worker numW : Nat) : IO (Array String × Std.HashSet Name) := do
    let mut (errs, urBad) : Array String × Std.HashSet Name := (#[], {})
    for j in [:urTodo.size] do
      if j % numW != worker then continue
      let (c, dv, uv) := urTodo[j]!
      match ← verifyUnsafeRecOne env trustedStd kEnv? c dv uv with
      | .ok true => pure ()
      | .ok false =>
        urBad := urBad.insert c
        errs := errs.push s!"shadowing _unsafe_rec mismatch for {c} (from {root})"
      | .error msg =>
        urBad := urBad.insert c
        errs := errs.push s!"shadowing _unsafe_rec check failed for {c}: {msg} (from {root})"
    return (errs, urBad)
  let (urErrs, urBad) ← if numW <= 1 then runUr 0 1 else do
    let tasks ← (Array.range numW).mapM fun w => IO.asTask (prio := .dedicated) (runUr w numW)
    tasks.foldlM (init := (#[], ({} : Std.HashSet Name))) fun (es, ub) tk => do
      let (e1, u1) ← IO.ofExcept tk.get
      pure (es ++ e1, u1.fold (·.insert ·) ub)
  return (gErrs ++ urErrs, candOk.filter (!urBad.contains ·))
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
  | some f => let stk := stk.pop
    if irVis.contains f then
      scanIRFastGo env trustedStd initMods isPriv root origC vis stk irVis errs
    else let irVis := irVis.insert f
      let errs := if !Lean.isMarkedMeta env origC && !isInitModule initMods env f &&
          (Lean.isMarkedMeta env f || Lean.getIRPhases env f == .comptime) then
        errs.push s!"@[csimp] meta-marked IR decl {origC} -> {f} (from {root})" else errs
      let isOkInit (cal : Name) : Bool := isInitModule initMods env cal &&
        (((isPanicLeaf cal || cal == ``mkPanicMessageWithDecl) &&
          existsInClosure env origC fun b _ => isPartialPanicSite trustedStd initMods env b) ||
          (!isImpureInitDecl cal && !isPanicLeaf cal &&
          (#[``Array.getInternalBorrowed, ``Array.get!InternalBorrowed,
            ``Array.ugetBorrowed].contains cal || (cal == ``ptrAddrUnsafe &&
            trustedStd.contains `Std.Tactic.BVDecide.Bitblast.BVExpr.Basic &&
            getModuleName? env origC == some `Std.Tactic.BVDecide.Bitblast.BVExpr.Basic &&
            #[`Std.Tactic.BVDecide.BVExpr.decEq, `Std.Tactic.BVDecide.BVLogicalExpr.decEq].contains
              origC) || (cal == ``getObjTagNat && vis.any (· matches
              .str _ "ctorIdx" | .str _ "casesOn")) || (cal != ``unsafeCast && (getModuleName? env
            cal).any (fun m => isPureInitStubModule m || #[`Init.GetElem, `Init.WF, `Init.Coe,
              `Init.SizeOf, `Init.Classical].contains m) && (env.find? cal).any fun ci =>
            let (op, dS) := (isOpaqueDecl env cal ci, ci.isAxiom &&
              Lean.getOriginalConstKind? env cal == some .defn)
            !(ci matches .defnInfo { safety := .partial, .. }) && !ci.isUnsafe &&
              !(ci.isAxiom && !op && !dS) && (!op || isTrustedOpaque initMods env true cal ci) &&
              (!dS || (getModuleName? env cal).any isPureInitStubModule)))))
      let isBadDeadStd (cal : Name) : Bool :=
        (env.find? cal).any fun ci =>
          let isSpec4 := match cal with
            | .str b "_override" =>
              classifySpecialImpl (fun _ => true) (getModuleName? env) b cal == 4
            | _ => false
          let rec isTy : Expr → Bool | .forallE _ _ b _ => isTy b | .sort _ => true | _ => false
          let tyC := isTy ci.type
          (ci.isUnsafe && !isSpec4) ||
          (!tyC && (getModuleName? env cal).any (isImpureDeadSysDecl · cal)) ||
          (!(tyC || (ci matches .inductInfo _ | .ctorInfo _)) &&
            ci.type.foldConsts false (fun d b => b || isBadDeadSysTypeConst d))
      let isOkIRCallee (cal : Name) : Bool := cal == origC || isOkInit cal || vis.contains cal ||
        (Lean.isMarkedMeta env origC && isTrustedStdlibMod trustedStd env cal &&
          !isBadDeadStd cal) ||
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
        | some d@(.fdecl _ _ _ body _) =>
          let errs := if (Lean.Compiler.LCNF.getSigCore? env Lean.Compiler.LCNF.impureSigExt f).any
              (!impureSigMatchesIR · d) then
            errs.push s!"@[csimp] forged impureSigExt mismatch on {origC} -> {f} (from {root})"
            else errs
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
