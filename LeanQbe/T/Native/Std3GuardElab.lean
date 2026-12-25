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
(mirrored directly into `public meta section` by a tiny kernel-value `local elab` with zero policy
duplication) so `scripts/AuditAxioms.lean` imports them directly in compiled non-meta code.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option compiler.reuse false
namespace LeanQbe.T.Native.Std3Guard
open Lean (Name)

public section
def allowedStd3Axioms : Array Name := #[``propext,``Classical.choice,``Quot.sound]
def isPureInitStubModule (m : Name) : Bool := let p := m.toString.startsWith; (#[`Init.Prelude,
 `Init.Core,`Init.WFComputable,`Init.WFExtrinsicFix]++#[`Basic,`Id,`Option,`Except,`State,`Reader
 ].map (`Init.Control++·)).contains m||#["Init.Data.","Init.Grind.","Init.Control.Lawful"].any (p ·)
def isImpureInitDecl (c : Name) : Bool := let r := c.getRoot; #[`ShareCommon,`IO,`ST,`EIO,`BaseIO,
 `Task].contains r||#[``dbgTrace,``dbgSleep,``panicCore,``dbgStackTrace,``dbgTraceVal,
 ``dbgTraceIfShared,``withIsExclusive,``withIsExclusiveUnsafe,``Lean.Order.fix].contains c
def isPanicLeaf (c : Name) : Bool := c==``panicCore||c==``panic||c==``panicWithPos||
 c==``panicWithPosWithDecl||c==``String.Pos.sliceOrPanic||c==``String.Slice.Pos.sliceOrPanic
def isPartialPanicSiteName (iI : Name → Bool) (m? : Name → Option Name) (c : Name) (iS := iI) :
 Bool := if c==`Kraken.unresolvedLabel then m? c==some `Kraken.Layout else if #[``List.get!Internal,
 .str ``List.get!Internal "_f",``outOfBounds,``String.Pos.sliceOrPanic,
 ``String.Slice.Pos.sliceOrPanic].contains c then (m? c).any iI else let s : String := (Name.casesOn
 c "" (fun p s => if s=="_f"||s=="_sunfold" then (Name.casesOn p s (fun _ q => q) (fun _ _ => s) :
 String) else s) (fun _ _ => "")); (s.endsWith "!"||s.endsWith "!ₘ")&&(m? c).any fun m => let p :=
 m.toString.startsWith; (iS m&&(p "Std.Data."||p "Std.Internal.List."))||(iI m&&(m==`Init.GetElem||
 p "Init.Data."))
def isTrustedMetaName (m? : Name → Option Name) (r u s : Bool) (c : Name) : Bool := !r&&!u&&((s&&
 (Name.casesOn c false (fun _ t => t=="_autoParam"||t.startsWith "_auto_") (fun _ _ => false) :
 Bool))||(#[`gimmickId,`gimmick,`gimmickInv].contains c&&m? c==some `Kraken.Tactics))
def isTrustedOpaqueName (iI : Name → Bool) (m? : Name → Option Name) (wf uR ext : Bool) (c : Name) :
 Bool := let (p,w,it) := (fun m d => ((Name.mkSimple "_private"++m).num 0)++d,`Init.WFExtrinsicFix,
 `Init.Data.Iterators.Basic); let q : Name := Name.casesOn c .anonymous (fun p _ => p) (fun p _ =>
 p); (wf&&!ext&&m? c==some w&&iI w&&#[p w `WellFounded.opaqueFix,p w `WellFounded.opaqueFix₂,
 ``WellFounded.opaqueFix₃].contains c)||(!uR&&if !ext then (c==`Kraken.unresolvedLabel&&m? c==some
 `Kraken.Layout)||(c==``Lean.opaqueId&&(m? c).any iI)||(c==p it `Std.Internal.idOpaque&&m? c==some
 it&&iI it) else (m? c).any fun m => iI m&&((m==`Init.Prelude&&#[``mixHash,``mixHash32,
 ``String.hash,``System.Platform.getNumBits].contains c)||(m==`Init.Data.ByteArray.Basic&&c==
 ``ByteArray.hash)||(m==`Init.Data.String.Bootstrap&&#[`String.Internal,`Substring.Raw.Internal,
 `String.Pos.Raw.Internal].contains q)))
def classifySpecialImpl (iI : Name → Bool) (m? : Name → Option Name) (c j : Name) : UInt8 := let
 (p,w,l,b) := (fun m d => ((Name.mkSimple "_private"++m).num 0)++d,`Init.WFExtrinsicFix,
 `Init.Data.List.Attach,`Std.Tactic.BVDecide); let q m := m? c==some m&&m? j==some m; if c==
 ``List.attachWith&&j==p l `List.attachWithImpl&&iI l&&q l then 1 else if iI w&&q w&&
 #[(``WellFounded.extrinsicFix,p w `WellFounded.opaqueFix),(``WellFounded.extrinsicFix₂,p w
 `WellFounded.opaqueFix₂),(``WellFounded.extrinsicFix₃,``WellFounded.opaqueFix₃)].contains (c,j)
 then 2 else if (#[`var,`const,`extract,`bin,`un,`append,`replicate,`shiftLeft,`shiftRight,`casesOn,
 `arithShiftRight].map (b++`BVExpr++·)++#[`literal,`const,`not,`gate,`ite,`casesOn].map (b++
 `BVLogicalExpr++·)).contains c&&j==.str c "_override"&&q (b++`Bitblast.BVExpr.Basic) then 3 else 0
end

public meta section
open Lean Meta Std Compiler
local elab "mirror% " i:ident : term => do if let some v := (((← getEnv).setExporting false).find?
 (`LeanQbe.T.Native.Std3Guard++i.getId)).bind (·.value?) then pure v else throw (.error i "mirror%")
structure Std3Config where allowInitRuntime : Bool := true deriving Repr, BEq, Inhabited
structure Std3Report where
 (axioms disallowedAxioms unsafeDecls externDecls metaDecls opaqueOrStubDecls missingDecls : Array
  Name := #[]) (implementedByDecls : Array (Name × Name) := #[]) (csimpDecls : Array (Name × Name ×
  Name) := #[]) (fvarNames violations : Array String := #[]) (hasMVar hasLevelMVar hasLevelParam :
  Bool := false) (kernelError? : Option String := none) deriving Repr, Inhabited
def Std3Report.isOk (r : Std3Report) : Bool := r.violations.isEmpty
def Std3Report.formatErrors (l : String) (r : Std3Report) : String := r.violations.foldl
 (init := s!"std3 guard failed for {l} ({r.violations.size} violation(s)):") (·++"\n  - "++·)
abbrev ImportStamp := Name × Array Name × Nat × List System.FilePath × Nat
private abbrev Env := Environment
private abbrev KEnv := Kernel.Environment
private abbrev NS := HashSet Name
private abbrev VS := HashSet (Nat × Name)
private abbrev CS := HashMap Name (Array CSimp.Entry)
private abbrev PS := Array (Nat × Env × CS × NS)
private abbrev FV := HashSet FVarId
private abbrev bExt := LCNF.baseExt
private abbrev mExt := LCNF.monoExt
private abbrev sExt := LCNF.impureSigExt
private abbrev fIR := IR.findEnvDecl
private def isImp := mirror% isImpureInitDecl
private def isPanicL := mirror% isPanicLeaf
private def isPartialPS := mirror% isPartialPanicSiteName
@[noinline] private def failCore {α} (m : String) : CoreM α := do throw <| .error (← getRef) m
@[noinline] private def mMatchApp (e : Expr) (a := false) := matchMatcherApp? (m := MetaM) e a
@[noinline] private def nsHas (s : NS) (n : Name) : Bool := s.contains n
@[noinline] private def nsIns (s : NS) (n : Name) : NS := s.insert n
private def parTasks {α} (pe : Env) (nw : Nat) (f : Nat → CoreM α) : CoreM (Array α) := do { if
 nw<=1 then { return #[← f 0] }; let c := { (← readThe Core.Context) with maxHeartbeats := 0 };
 ((Array.range nw).mapM fun k => BaseIO.asTask (prio := .dedicated) do ((f k).toIO c { env := pe }
 ).toBaseIO) >>= (·.mapM fun t => Except.casesOn t.get (failCore ∘ toString) fun x => pure x.1) }
private def gD e (x : LCNF.DeclExt .pure) := LCNF.getDeclCore? e x
private def gIB := getImplementedBy?
private def gM (e : Env) := e.getModuleIdxFor?
private def cK (e : Env) := e.checked.get
private def rL := List.range
private def modOf? (e : Env) c := (gM e c).bind (e.header.moduleNames[·]?)
private def isInitM (s : NS) (e : Env) c := (modOf? e c).any (nsHas s)
private def pU {α : Type} [BEq α] (a : Array α) (x : α) := if a.contains x then a else a.push x
private def addCS (m : CS) (en : ScopedEnvExtension.Entry CSimp.Entry) := let e := match en with
 | .global x | .scoped _ x => x; let a := m[e.fromDeclName]?.getD #[]
 if a.any (·.thmName==e.thmName) then m else m.insert e.fromDeclName (a.push e)
private def bvM := `Std.Tactic.BVDecide.Bitblast.BVExpr.Basic
private def addStd (sp : SearchPath) (p : String) (s0 : NS) (e : Env) : IO NS :=
 e.header.moduleNames.foldlM (init := s0) fun s m => do { let t := m.toString; if !nsHas s m&&(
 t.startsWith "Std.Data."||t.startsWith "Std.Internal.List."||m==bvM) then { if let some f ←
 sp.findWithExt "olean" m then if ← (try (·.toString.startsWith p) <$> IO.FS.realPath f catch _
 => pure false) then return nsIns s m }; pure s }
private abbrev BD := NS × NS × NS × NS × String × CS
private initialize baseCache : Mutex (Option (ImportStamp × BD)) ← Mutex.new none
private def getBase (e : Env) (sp : SearchPath) : IO BD := baseCache.atomically do { let h :=
 e.header; let k := (h.mainModule,h.moduleNames,h.moduleData.foldl (·+·.constants.size) 0,sp,0); if
 let some (ck,bd) ← get then { if ck==k then return bd }; let mut (s,q) := (({} : NS),if
 (e.getModuleIdx? `Init).isSome then #[`Init] else #[]); while !q.isEmpty do { let m := q.back!;
 q := q.pop; if nsHas s m then { continue }; s := nsIns s m; if let some d := (e.getModuleIdx? m
 ).bind (h.moduleData[·]?) then { for imp in d.imports do if !nsHas s imp.module then
  q := q.push imp.module } }; let (sl,spS) := ((← IO.FS.realPath (← getLibDir (← findSysroot
 ))).toString,System.FilePath.pathSeparator.toString); let p := if sl.endsWith spS then sl else
 sl++spS; let iP := s.fold (init := ({} : NS)) fun a m => if (mirror% isPureInitStubModule) m then
 nsIns a m else a; let iOk := #[`Init.GetElem,`Init.WF,`Init.Coe,`Init.SizeOf,`Init.Classical].foldl
 nsIns iP; let bd := (s,iP,iOk,← addStd sp p {} e,p,h.moduleNames.size.fold (init := {}) fun i _ m
 => (CSimp.ext.ext.getModuleEntries e i).foldl addCS m); set (some (k,bd)); pure bd }
private initialize privCache : Mutex (SearchPath × Nat × Bool × PS) ← Mutex.new ([], 0, false, #[])
private def syncPriv := show AtomicT (SearchPath × Nat × Bool × PS) IO _ from do { let mut sp ←
 searchPathRef.get; if sp.isEmpty then { initSearchPath (← findSysroot); sp ← searchPathRef.get };
 let (cSp,g,_,ps) ← get; if cSp !=sp then { set (sp,g+cond ps.isEmpty 0 1,false,(#[] : PS)) }; get }
private def getPriv (pe : Env) (pfx : String) (ps0 : PS) (m : Name) := do { let fM (ps : PS) :=
 ps.find? fun (x : Nat × Env × CS × NS) => (x.2.1.getModuleIdx? m).isSome; if let some s := fM ps0
 then { return (ps0,some s) }; let s? ← (privCache.atomically do { let (sp,g,ev,ps) ← syncPriv; if
 let some s := fM ps then { return some s }; let add (a : Array Import) n := if a.any (·.module==n)
 then a else a.push ⟨n,true,true,false⟩; let b := (ps.back?.elim pe (·.2.1)).header.imports.foldl
 (fun a (i : Import) => if ps.isEmpty&&i.isMeta then a else add a i.module) #[]; let ld x := try {
  let (e0,me) := (← importModules x {} (level := .private),Match.Extension.extension); let ee :=
  me.toEnvExtension; let ms := ee.getState (asyncMode := .sync) e0; let st ← (me.addImportedFn
  ms.importedEntries ⟨e0,{}⟩); pure <| some <| ee.setState (asyncMode := .sync) (log := .unlogged)
  e0 { ms with state := st } } catch _ => { pure none }; let e? ← (if b.isEmpty then pure none else
 ld (add b m)); if let some env ← e?.elim (ld #[⟨m,true,true,false⟩]) (pure ∘ some) then { let s :=
 (g+1,(env,env.header.moduleNames.size.fold (init := {}) (fun i _ m =>
 (CSimp.ext.ext.getModuleEntries env i).foldl addCS m),← addStd sp pfx {} env)); let (ev',ps') := if
 e?.isSome&&!ps.isEmpty then (ev,ps.pop.push s) else if ps.size<2 then (ev,ps.push s) else (true,
 ps[1]?.elim #[s] (#[·,s])); set (sp,g+1,ev',ps'); pure (some s) } else { pure none } }); pure
 (s?.elim (ps0,none) fun s => (if ps0.any (·.1==s.1) then ps0 else ps0.push s,some s)) }
private def gOK := getOriginalConstKind?
private def isOp e c (i : ConstantInfo) := (i matches .opaqueInfo _)||gOK e c==some .opaque
private def resolveN (e : Env) (ce : KEnv) (pfx : String) (iI : NS) (ps : PS) eI c :=
 let fP i (p : Env × CS × NS) := ((cK p.1).find? c).map ((i,p.1,cK p.1,p.2.1,·))
 if eI>0 then pure (ps,ps.findSome? fun (g,p) => if g==eI then fP eI p else none) else do { if let
 some ci := ce.find? c then { if ci.isAxiom&&!isInitM iI e c&&gOK e c !=some
 (ConstantKind.ofConstantInfo ci) then { if let some m := modOf? e c then { if let (p',some (i,p))
 ← getPriv e pfx ps m then { return (p',some ((fP i p).getD (0,e,ce,{},ci))) } } }; return (ps,
 some (0,e,ce,{},ci)) }; let rec pm : Name → Option Name
 | .str p s => if p==privateHeader then some (.mkSimple s) else (pm p).map (.str · s) | _ => none;
 (((privatePrefix? c).bind fun | .num p 0 => pm p | _ => none).filter (e.getModuleIdx? · |>.isSome)
 ).elim (pure (ps,none)) fun m => (fun (p',s?) => (p',Option.bind s? fun (i,p) => fP i p)) <$>
 getPriv e pfx ps m }
private def isTrOp (s : NS) (e : Env) wf c (i : ConstantInfo) := !i.isUnsafe&&(gIB e c).isNone&&
 (mirror% isTrustedOpaqueName) (nsHas s) (modOf? e) wf (e.contains (.str c "_unsafe_rec"))
 (isExtern e c) c
private def isTrInitIB (iI : NS) (pe : Env) (ce : KEnv) (cfg : Std3Config) c imp (ci : ConstantInfo)
 := cfg.allowInitRuntime&&!ci.isUnsafe&&!isOp pe c ci&&!isImp c&&isInitM iI pe c&&go 32 imp (nsIns
 {} c) where go : Nat → Name → NS → Bool
 | 0,_,_ => false | k+1,x,s => (ce.find? x).any fun v => !nsHas s x&&isInitM iI pe x&&!isImp x&&
  (!isOp pe x v||isTrOp iI pe false x v)&&(gIB pe x).elim true (go k · (nsIns s x))
private def peelLams | 0, e => some e | k+1, Expr.lam _ _ b _ => peelLams k b | _, _ => none
private def isCtorIdxImpl (pe : Env) (ce : KEnv) (c imp : Name) (ci : ConstantInfo) : Bool :=
 if let (.str ind "ctorIdx",.defnInfo cv) := (c,ci) then if let (some (.inductInfo iv),some
  (.defnInfo iv2)) := (ce.find? ind,ce.find? imp) then let (lp,mI,p,n,k) := (iv.levelParams,gM pe
  ind,iv.numParams,iv.numIndices,iv.numCtors); let ar := p+n+1; if let (some cB,some (.app (.app
  (.const tf [_]) indTy) (.bvar 0))) := (peelLams ar cv.value,peelLams ar iv2.value) then let as :=
  cB.getAppArgs; imp==.str c "_impl"&&!iv.isUnsafe&&k !=1&&cv.safety==.safe&&!isExtern pe c&&
  isProtected pe c&&isProtected pe imp&&gM pe c==mI&&gM pe imp==mI&&cv.levelParams==lp&&cB.getAppFn
  ==.const (mkCasesOnName ind) (Level.one::lp.map Level.param)&&as.size==ar+1+k&&as[ar]! ==.bvar 0
  &&(rL p).all (fun i => as[i]! ==.bvar (n+p-i))&&(rL n).all (fun j => as[p+1+j]! ==.bvar (n-j))&&
  (rL k).all (fun i => (iv.ctors[i]?.bind ce.find?).any fun x => if let .ctorInfo v := x then
  peelLams v.numFields as[ar+1+i]! ==some (.lit (.natVal i)) else false)&&!isExtern pe imp&&
  (gIB pe imp).isNone&&iv2.levelParams==lp&&iv2.type==cv.type&&iv2.safety==.unsafe&&iv2.hints==
  .opaque&&tf==``getObjTagNat&&indTy.getAppFn.constName?==some ind else false else false else false
private def isExtraImpl (iI iS : NS) (pe : Env) (ce : KEnv) (cfg : Std3Config) c imp (ci :
 ConstantInfo) := isCtorIdxImpl pe ce c imp ci||(cfg.allowInitRuntime&&!ci.isUnsafe&&!isExtern pe c
 &&!isOp pe c ci&&!isExtern pe imp&&(gIB pe imp).isNone&&(let k := ((mirror% classifySpecialImpl)
 (nsHas iI) (modOf? pe) c imp); k==1||(ce.find? imp).any fun v => (k==2&&!v.isUnsafe)||(k==3&&nsHas
 iS bvM&&if let .defnInfo d := v then d.levelParams==ci.levelParams&&d.type==ci.type else false)))
private def hasULP (l : List Name) (e : Expr) := e.hasLevelParam&&(collectLevelParams {} e
 ).params.any (!l.contains ·)
private def chkKVO o (e : Env) x (exp? : Option Expr := none) (tg := "") (cE := true) (mm :=
 "type is not defeq to expected type") := match Kernel.check e {} x with
 | .error ex => (fun s => (none,some s!"{tg}{s}")) <$> (ex.toMessageData o).toString
 | .ok kt => match exp?.map fun ep => (if cE then Kernel.check e {} ep else pure default)*>
   Kernel.isDefEq e {} kt ep with
  | none => pure (some kt,none) | some (.ok ok) => pure (some kt,if ok then none else some mm)
  | some (.error ex) => (some kt,some ·) <$> (ex.toMessageData o).toString
private def irOwn (e : KEnv) : Name → Name
 | n@(.str p _) | n@(.num p _) => if (e.find? n).isSome then n else irOwn e p | n => n
private def hasAt : Name → Bool | .str p s => s=="_at_"||hasAt p | .num p _ => hasAt p | _ => false
private def atT (n : Name) : Name := if !hasAt n then n else (go n []).getD n where
 go : Name → List (Sum String Nat) → Option Name
 | .str _ "_at_",a => some (a.foldl (init := .anonymous) fun r => (·.elim (.str r) (.num r)))
 | .str p s,a => go p (.inl s::a) | .num p k,a => go p (.inr k::a) | _,_ => none
private def ownN (ce : KEnv) n := if (ce.find? n).isSome then n else irOwn ce (atT n)
def importStamp? (e : Environment) : IO (Option ImportStamp) := do { let pe := e.setExporting false;
 let (iS,eS,cS,h,peC) := (implementedByAttr.ext.getState pe,externAttr.ext.getState pe,
 CSimp.ext.ext.getState pe,pe.header,cK pe); let q := (privateHeader++h.mainModule).num 0; let f n
 := (gM pe n).isSome||(gM pe (ownN peC n)).isSome||(privatePrefix? (atT n)).any (· != q); let hI
 {α} (m : PHashMap Name α) := m.foldl (fun b n _ => b||f n) false; if iS.1.any f||iS.2.any (fun n
 _ => f n)||eS.1.length+eS.2.size+cS.newEntries.length !=0||![0,1024,1025].contains h.trustLevel||
 !cS.stateStack.all (·.state.map.map₂.isEmpty)||hI (bExt.getState pe)||hI (mExt.getState pe)||hI
 (sExt.getState pe)||(IR.getDecls pe).any (f ·.name) then { return none }; let (sp,g,ev,ps) ←
 (privCache.atomically syncPriv); let m := peC.constants.map₂; if m.foldl (init := false) (fun r n
 _ => r||(isUnsafeRecName? n).any fun b => ev||(gM pe b).isSome||!m.contains b||(privatePrefix? b
 ).any (· != q)||ps.any fun (_,p) => ((cK p.1).find? b).isSome) then { return none }; pure (some
 (h.mainModule,h.moduleNames,h.moduleData.foldl (·+·.constants.size) 0,sp,g)) }
private def sigOk (s0 : LCNF.Signature .impure) : Option IR.Decl → Bool
 | some (.fdecl _ xs rty _ _) => let toT (e : Expr) : Option IR.IRType := if let .const n [] := e
   then #[(``Float,.float),(``Float32,.float32),(``UInt8,.uint8),(``UInt16,.uint16),(``UInt32,
   .uint32),(``UInt64,.uint64),(``USize,.usize),(``lcErased,.erased),(`obj,.object),(`tobj,
   .tobject),(`tagged,.tagged),(``lcVoid,.void)].find? (·.1==n) |>.map (·.2) else none; toT s0.type
   ==some rty&&s0.params.size==xs.size&&(rL xs.size).all fun k => let p := s0.params[k]!; toT p.type
   ==some xs[k]!.ty&&p.borrow==xs[k]!.borrow | _ => false
private def lcnfEq (d0 d1 : LCNF.Decl .pure) := d0.levelParams==d1.levelParams&&match d0.value,
 d1.value with | .code c0,.code c1 => (LCNF.AlphaEqv.withParams d0.params d1.params
  (LCNF.AlphaEqv.eqv c0 c1)).run {} | .extern e0,.extern e1 => e0==e1 | _,_ => false
private partial def lcnfConsts : LCNF.Code .pure → Array Name → Array Name
 | .let d k,a => lcnfConsts k (if let .const n _ _ := d.value then a.push n else a)
 | .fun d k,a | .jp d k,a => lcnfConsts k (lcnfConsts d.value a)
 | .cases cs,a => cs.alts.foldl (fun r z => lcnfConsts z.getCode r) a | _,a => a
private partial def jpOrd (ap : Bool) (p : Array IR.Param) (v : IR.FnBody) : Array Nat := Id.run do
 { let aV s (x : IR.VarId) := (p.findIdx? (·.x==x)).elim s (pU s); let aA s (a : IR.Arg) := if let
 .var x := a then aV s x else s; let aE s : IR.Expr → Array Nat
  | .ctor _ as | .fap _ as | .pap _ as => as.foldl aA s | .lit _ => s
  | .reuse x _ _ as | .ap x as => as.foldl aA (aV s x)
  | .reset _ x | .proj _ x | .uproj _ x | .sproj _ _ x | .box _ x | .unbox x | .isShared x => aV s x
 let rec aB rc s : IR.FnBody → Array Nat
  | .vdecl _ _ e k => aB rc (aE s e) k | .jdecl _ _ u k => aB rc (aB rc s u) k
  | .set x _ y k => aB rc (aA (aV s x) y) k | .setTag x _ k | .del x k => aB rc (aV s x) k
  | .uset x _ y k | .sset x _ _ y _ k => aB rc (aV (aV s x) y) k | .jmp _ ys => ys.foldl aA s
  | .inc x _ _ _ k | .dec x _ _ _ k => aB rc (if rc then aV s x else s) k | .ret y => aA s y
  | .case _ x _ as => as.foldl (fun a z => aB rc a z.body) (aV s x) | .unreachable => s
 let r := aB true (aB false #[] v) v; pure (if ap then (rL p.size).foldl pU r else r) }
private partial def irStrip (p : Name → Bool) (b : IR.FnBody) : IR.FnBody × Array Name :=
 let rec g1 (jm : HashMap Nat (Array Nat)) (a : Array Name) (r : HashMap Nat Nat) : IR.FnBody →
   IR.FnBody × Array Name × HashMap Nat Nat
  | .vdecl x t (.fap f xs) k => let (k',a',r') := g1 jm (if p f then a.push f else a) r k; (.vdecl
    x t (.fap (if p f then `_a else f) xs) k',a',r')
  | .vdecl x t (.pap f xs) k => let (k',a',r') := g1 jm (if p f then a.push f else a) r k; (.vdecl
    x t (.pap (if p f then `_a else f) xs) k',a',r')
  | .jdecl j q v k => let (u,a1,r1) := g1 jm a r v; if q.size>1 then (let o := jpOrd true q u;
    let q' := o.map (q[·]!); let r2 := (rL q.size).foldl (init := r1) (fun m i => m.insert
    q'[i]!.x.idx q[i]!.x.idx); let (k',a2,r3) := g1 (jm.insert j.idx o) a1 r2 k; (.jdecl j q' u
    k',a2,r3)) else (let (k',a2,r2) := g1 (jm.erase j.idx) a1 r1 k; (.jdecl j q u k',a2,r2))
  | b@(.jmp j ys) => ((jm[j.idx]?.filter (·.size==ys.size)).elim b (.jmp j <| ·.map (ys[·]!)),a,r)
  | .case n x t as => let (a',au,rm) := as.foldl (init := (#[],a,r)) (fun (s,au,rm) z =>
    let (u,b,c) := g1 jm au rm z.body; (s.push (z.setBody u),b,c)); (.case n x t a',au,rm)
  | b => if b.isTerminal then (b,a,r) else let (k',a',r') := g1 jm a r b.body; (b.setBody k',a',r')
 let (b1,a,rk) := g1 {} #[] {} b; let (mk,rOf) := (fun (d : Bool) => if d then IR.FnBody.dec else
  .inc,fun (x : IR.VarId) => rk[x.idx]?.getD x.idx); let rec ins d x n c q : IR.FnBody → IR.FnBody
  | k@(.dec y m r u t) => if d&&rOf x>rOf y then .dec y m r u (ins d x n c q t) else mk d x n c q k
  | k@(.inc y m r u t) => if !d&&rOf x>rOf y then .inc y m r u (ins d x n c q t) else mk d x n c q k
  | k => mk d x n c q k; let rec g2 : IR.FnBody → IR.FnBody
  | .jdecl j q v k => .jdecl j q (g2 v) (g2 k) | .dec x n c q k => ins true x n c q (g2 k)
  | .inc x n c q k => ins false x n c q (g2 k) | .case n x t as => .case n x t (as.map fun z =>
    z.setBody (g2 z.body)) | b => if b.isTerminal then b else b.setBody (g2 b.body); (g2 b1,a)
private def irScan (ru : Bool) (b : IR.FnBody) : Array Name × Bool := Id.run do { let mut (s,o,v) :=
 (#[b],#[],({} : NS)); while !s.isEmpty do { let c := s.back!; s := s.pop; match c with
 | .vdecl _ _ e k => { s := s.push k; match e with
   | .fap f _ | .pap f _ => if !ru&&!nsHas v f then { v := nsIns v f; o := o.push f }
   | .reset .. | .reuse .. | .isShared _ => if ru then { return (#[],true) } | _ => pure () }
 | .jdecl _ _ u k => s := (s.push k).push u | .case _ _ _ as => s := as.foldl (·.push ·.body) s
 | _ => if !c.isTerminal then s := s.push c.body }; return (o,false) }
private def withRuF {α} (ok : α → Bool) (e : Env) c (f : Options → CoreM (α × HashMap Name IR.Decl))
 (o : Options) := do { let (r,m) ← f o; let ru (d : IR.Decl) := if let .fdecl _ _ _ k _ := d then
 (irScan true k).2 else false; if ok r||!m.fold (fun b _ => (b||ru ·)) false||!(#[c,c++`_redArg].all
 fun q => (fIR e q).all (!ru ·)) then pure r else Prod.fst <$> f (LCNF.compiler.reuse.set o false) }
private def irOwnM (e : Env) (lIR : NS) (b n : Name) : Bool := (fIR e b).isSome&&if let some x := gM
 e b then gM e n==some x&&(fIR e n).isSome&&!nsHas lIR n else (gM e n).isNone&&nsHas lIR n
private partial def unboxRet (rR : IR.IRType) : IR.FnBody → Option IR.FnBody
 | .vdecl v _ (.box t w) (.ret (.var z)) => if v==z&&t==rR then some (.ret (.var w)) else none
 | .jdecl j p u k => do some (.jdecl j p (← unboxRet rR u) (← unboxRet rR k))
 | .case n x t as => .case n x t <$> as.mapM fun a => a.setBody <$> unboxRet rR a.body
 | .ret _ => none | b@(.jmp ..) | b@(.unreachable) => some b | b => b.setBody <$> unboxRet rR b.body
private def redArgOk (iI : NS) (e : Env) (lIR : NS) (b : Name) : Bool := Id.run do { let r := .str b
 "_redArg"; if !irOwnM e lIR b r then { return false }; let (mB,mR) := (gD e mExt b,gD e mExt r);
 let nt (t : IR.IRType) := if t==.object then .tobject else t; let aOk (x y : Array IR.Param) :=
 y.size<x.size||(y.size==1&&y[0]!.ty matches .erased|.void); let (inl,mC) := (mB.any (·.inlineAttr?
 ==some .inline),mR.isSome&&mB.any fun d => if let .code c := d.value then d.inlineAttr?==some
 .inline&&(lcnfConsts c #[]).contains r else false); let k (x : Array IR.Param) d := ((rL
 x.size).filter (jpOrd false x d).contains).toArray.map (x[·]!); let eqB xB bB xR bR :=
 (IR.addParamsRename ∅ (k xB bB) (k xR bR)).any (IR.FnBody.alphaEqv · bB bR); let c q rB rR := (if
 let .str p s := q then p==b&&s.startsWith "_closed_" else false)&&irOwnM e lIR b q&&if let some
 (.fdecl _ #[] r0 (.vdecl x _ (.fap f xs) (.ret (.var z))) _) := fIR e q then f==r&&x==z&&xs.all
 (·==.erased)&&nt rB==nt r0&&nt r0==nt rR else false; let clOk a t : IR.FnBody → Bool
 | .vdecl x _ (.fap q #[]) (.inc y _ _ _ (.ret (.var z))) => x==y&&y==z&&c q a t
 | .vdecl x _ (.fap q #[]) (.ret (.var z)) => x==z&&c q a t | _ => false; match fIR e b,fIR e r with
 | some (.fdecl _ xB rB bB _),some (.fdecl _ xR rR bR _) => aOk xB xR&&(mC||(mB.isNone&&mR.isNone&&
  ((irScan false bB).1==#[r]||clOk rB rR bB))||(inl&&(let (b1,b2) := ((irStrip (fun _ => false)
  bB).1,(irStrip (fun _ => false) bR).1); if nt rB==nt rR then eqB xB b1 xR b2 else (rB matches
  .object|.tobject)&&rR.isScalar&&(unboxRet rR b1).any (eqB xB · xR b2))))
 | some (.extern _ xB _ _),some (.fdecl _ xR _ _ _) => isInitM iI e b&&aOk xB xR&&mC
 | some (.fdecl _ xB _ _ _),some (.extern _ xR _ { entries := [.opaque] }) => aOk xB xR&&mC
 | some (.extern _ xB _ { entries := [.opaque] }),some (.extern _ xR _ { entries := [.opaque] }) =>
  aOk xB xR&&(inl||mB.isNone&&mR.isNone) | _,_ => false }
private partial def renLcnf (m : HashMap Name Name) : LCNF.Code .pure → LCNF.Code .pure
 | .let d k => .let { d with value := if let .const n u a := d.value then .const (m[n]?.getD n) u a
   else d.value } (renLcnf m k)
 | .fun (.mk f b p t v) k => .fun (.mk f b p t (renLcnf m v)) (renLcnf m k) | .jp (.mk f b p t v) k
   => .jp (.mk f b p t (renLcnf m v)) (renLcnf m k)
 | .cases (.mk t r d as) => .cases (.mk t r d (as.map fun
   | .alt n p c => .alt n p (renLcnf m c) | .default c => .default (renLcnf m c))) | c => c
private def ownA (ce : KEnv) c n := n==c||((ce.find? n).isNone&&irOwn ce (atT n)==c)
private def clrSpec (mode : UInt8) (e : Env) : CoreM Env := do { let e := LCNF.impureExt.setState
 (LCNF.auxDeclCacheExt.toEnvExtension.setState (closedTermCacheExt.setState e {}) ([],{})) {}; if
 mode==0 then { return e }; let hs := #[`Lean.classExtension,`Lean.structureExt,`Lean.externAttr,
 `Lean.Compiler.inlineAttrs,`Lean.Compiler.implementedByAttr,`reducibilityCore,`reducibilityExtra,
 `Lean.Compiler.LCNF.trivialStructureInfoExt,`Lean.Compiler.LCNF.impureTrivialStructureInfoExt]; (←
 persistentEnvExtensionsRef.get).foldlM (init := e) fun a x => do { let nm := privateToUserName
 x.name; let isS := nm==`Lean.Compiler.LCNF.Specialize.specCacheExt; if !isS&&!(mode>1&&hs.contains
 nm) then { return a }; let ee := x.toEnvExtension; let xs := ee.getState (asyncMode := .sync) a;
 let xes := if mode>1&&isS then xs.importedEntries.map fun _ => #[] else xs.importedEntries; pure <|
 ee.setState (asyncMode := .sync) (log := .unlogged) a ⟨xes,← x.addImportedFn xes ⟨a,{}⟩⟩ } }
@[noinline] private def irSubEq (sE : Env) c (extOk : Bool) (get0 : Name → Option IR.Decl) (irM :
 HashMap Name IR.Decl) (roots : Array (Name × Name)) := Id.run do { let (sC,pR) := (cK sE,
 IR.addParamsRename ∅); let st := irStrip (sC.find? · |>.isNone); let mut (stk,vis) := (roots,({} :
 HashSet _)); while !stk.isEmpty do { let (f0,f1) := stk.back!; stk := stk.pop; if vis.contains
 (f0,f1) then { continue }; vis := vis.insert (f0,f1); match get0 f0,irM[f1]? with
 | some (.extern _ x0 r0 { entries := [.opaque] }),some (.fdecl _ x1 r1 _ _) => { if !(extOk&&f0==f1
  &&ownA sC c f0&&r0==r1&&(pR x0 x1).isSome) then { return none } }
 | some (.fdecl _ x0 r0 b0 _),some (.fdecl _ x1 r1 b1 _) => { if let some ρ := (if r0==r1 then pR x0
  x1 else none) then { let ((b0',a0),(b1',a1)) := (st b0,st b1); if a0.size !=a1.size||
  !IR.FnBody.alphaEqv ρ b0' b1' then { return none }; for (g0,g1) in a0.zip a1 do { if g0 !=g1&&
  !irM.contains g1 then { return none }; if (irM.contains g1||ownA sC c g0)&&!vis.contains (g0,g1)
  then { stk := stk.push (g0,g1) } } } else { return none } }
 | some (.extern _ x0 r0 e0),some (.extern _ x1 r1 e1) => { if r0 !=r1||e0 !=e1||(pR x0 x1).isNone
  then { return none } } | _,_ => { return none } }; return some vis }
@[noinline] private def runLcnf (src : Sum Name (Bool × Array (LCNF.Decl .pure))) : CoreM (HashMap
 Name IR.Decl) := LCNF.CompilerM.run <| withAtLeastMaxRecDepth 8192 do { let runP (iP oP :
 LCNF.Purity) (ps : Array LCNF.Pass) (xs : Array (LCNF.Decl iP)) : LCNF.CompilerM (Array (LCNF.Decl
 oP)) := (fun st => st.1.withAssertPurity oP (· ▸ st.2)) <$> ps.foldlM (init := (⟨iP,xs⟩ : (p :
 LCNF.Purity) × Array (LCNF.Decl p))) fun s p => (⟨_,·⟩) <$> LCNF.withPhase p.phase
 (s.1.withAssertPurity p.phase.toPurity (p.run <| · ▸ s.2)); let (m,pP) := (LCNF.builtinPassManager,
 runP .pure .pure); let nl := m.monoPassesNoLambda; let (ds,tail) ← (match src with
 | .inl c => do pure (← pP (m.basePasses++m.monoPasses) (LCNF.markRecDecls #[← LCNF.toDecl c]),nl)
 | .inr (true,d0) => do { let ds ← LCNF.cleanup d0; ds.forM (·.saveBase); pure (← pP (#[LCNF.simp,
   LCNF.toMono]++m.monoPasses) ds,nl) }
 | .inr (false,d0) => do { let ds ← LCNF.cleanup d0; ds.forM (·.saveMono); pure (ds,if ds.all (fun d
   => match d.name with | .str _ s => s.startsWith "_closed_" | _ => false) then #[LCNF.toImpure]
   else #[LCNF.extractClosed,LCNF.toImpure]) }); (← LCNF.splitScc ds).foldlM (init := {}) fun r scc
 => (·.foldl (fun a d => a.insert d.name d) r) <$> LCNF.withPhase .impure do IR.toIR (← runP .impure
 .impure m.impurePasses (← runP .pure .impure tail scc)) }
private def chkRecompIR (sE e1 : Env) (c : Name) (isImp isOpq extOk : Bool) (irM : HashMap Name
 IR.Decl) : CoreM (Option NS) := do { if let some vis := irSubEq sE c extOk (fIR sE) irM (#[c,.str c
 "_boxed",.str c "_redArg",.str (.str c "_redArg") "_boxed"].filterMap fun r => if r==c||(fIR sE
 r).isSome then some (r,r) else none) then { let (sC,vis0,renM) := (cK sE,vis.fold (init := ({} :
 NS)) (nsIns · ·.1),vis.fold (init := ({} : HashMap _ _)) fun m (a,b) => if a !=b then m.insert a b
 else m); let getD (x : LCNF.DeclExt .pure) f := if isImp then LCNF.getDeclCore? sE x f else
 (x.getState sE).find? f; let getS f := if isImp then LCNF.getSigCore? sE sExt f else (sExt.getState
 sE).find? f; let mkR m nm (d : LCNF.Decl .pure) := if let .code cd := d.value then { d with
  name := nm, value := .code (renLcnf m cd) } else d; let isL n := (sC.find? n).isNone&&ownA sC c
 n; let colEx x rm0 (sx : String) f0 f1 (d0 : LCNF.Decl .pure) := Id.run do { let mut (rm,ex,sn,q)
 := (rm0,#[(f0,f1,d0)],nsIns {} f0,match d0.value with | .code cd => lcnfConsts cd #[] | _ => #[]);
 while !q.isEmpty do { let n := q.back!; q := q.pop; if nsHas sn n then { continue }; sn := nsIns
 sn n; if isL n&&!nsHas vis0 n&&!rm.contains n then { if let some dn := getD x n then { if let
 .code dnc := dn.value then { let n' := n.appendAfter sx; rm := rm.insert n n'; ex := ex.push (n,
 n',dn); q := lcnfConsts dnc q } else { return none } } else { return none } } }; return (some (rm,
 ex)) }; let mut (cS,cV,vF) := (vis.toArray.push (.str c "_redArg",.str c "_redArg"),({} : HashSet
 _),({} : NS)); while !cS.isEmpty do { let (f0,f1) := cS.back!; cS := cS.pop; if cV.contains (f0,f1)
 then { continue }; cV := cV.insert (f0,f1); vF := nsIns vF f0; for (isB,ext) in #[(true,bExt),
 (false,mExt)] do { if let some d0 := getD ext f0 then { if isOpq&&f0==c&&d0.inlineAttr?.isSome
 then { return none }; if let some d1 := (ext.getState e1).find? f1 then { if lcnfEq (mkR renM f1
 d0) d1 then { if let .code cd := d0.value then { for n in lcnfConsts cd #[] do { let p := (n,
 renM[n]?.getD n); if isL n&&!cV.contains p then { cS := cS.push p } } } } else { if d0.levelParams
 !=d1.levelParams||d0.params.size !=d1.params.size||!(d0.value matches .code _) then { return none
 }; let er {α β} k e (x : PersistentEnvExtension α β (PHashMap Name α)) := x.modifyState e (·.erase
 k); let runE {α} e (a : CoreM α) := withoutModifyingEnv do { setEnv e; a }; let badS k := (getS
 k).any (!sigOk · (fIR sE k)); if let some (rm2,ex) := colEx ext renM "_chk" f0 f1 d0 then { let
 grp := ex.map fun (_,nm,d) => mkR rm2 nm d; let (ir2,e2) ← (runE (← clrSpec 0 (er f1 (er f1 e1
 bExt) mExt)) (do pure (← runLcnf (.inr (isB,grp)),← getEnv))); let g2 n := if n==f1 then ir2[n]?
 else ir2[n]? <|> irM[n]? <|> (if ownA sC c n then none else fIR sE n); if !ir2.contains f1||
 (irSubEq sE c false g2 irM #[(f1,f1)]).isNone then { return none }; let mut k := 1; while k<ex.size
 do { let (n,n',_) := ex[k]!; k := k+1; if badS n then { return none }; if isB then { if let some
 m0 := getD mExt n then { if !(m0.value matches .code _) then { return none }; if !((mExt.getState
 e2).find? n').any (lcnfEq (mkR rm2 n' m0)) then { if let some (rm3,mEx) := colEx mExt rm2 "_mchk"
 n n' m0 then { let ir3 ← (runE (← clrSpec 0 (er n' (er n' e2 mExt) sExt)) (runLcnf (.inr (false,
 mEx.map fun (_,nm,d) => mkR rm3 nm d)))); let g3 k := if k==n' then ir3[k]? else ir3[k]? <|>
 ir2[k]? <|> irM[k]? <|> (if ownA sC c k then none else fIR sE k); if !ir2.contains n'||
 !ir3.contains n'||(irSubEq sE c false g3 ir2 #[(n',n')]).isNone||mEx.any (start := 1) (badS ·.1)
 then { return none } } else { return none } } } } } } else { return none } } } else { return none
 } } }; if (getS f0).any (!sigOk · irM[f1]?) then { return none } }; return some vF }; return none }
private def chkImpTrOp (pe cE : Env) (cI : Nat) (c : Name) (isOpq := true) : CoreM Bool := do { if
 let some mI := gM cE c then { if isOpq&&cI>0&&#[bExt,mExt].any (fun e => (gD pe e c).any fun d =>
 d.inlineAttr?.isSome||!(d.value matches .extern { entries := [.opaque] })) then { return false };
 let stI {α β σ} [Inhabited σ] (x : PersistentEnvExtension α β σ) (nm : α → Name) (e : Env) :=
 Id.run do { let (ee,i) := (x.toEnvExtension,mI.toNat); let s := ee.getState (asyncMode := .sync) e;
 if h : i<s.importedEntries.size then { let es := s.importedEntries.set i (s.importedEntries[i
 ].filter fun y => !ownA (cK cE) c (nm y)); return (ee.setState (asyncMode := .sync) (log :=
 .unlogged) e { s with importedEntries := es }) } else { return e } }; let e0 ← (clrSpec (if isOpq
 then 2 else 0) (stI sExt (·.name) <| stI mExt (·.name) <| stI bExt (·.name) cE)); return ← (#[{},
 LCNF.compiler.extract_closed.set {} false].anyM <| withRuF id cE c fun o => withoutModifyingEnv <|
 withOptions (fun _ => o) do { setEnv e0; try { let irM ← runLcnf (.inl c); let e1 ← getEnv; let ok
 := (cI==0||((LCNF.getSigCore? pe sExt c).all (sigOk · irM[c]?)&&(isOpq||(#[bExt,mExt].all fun e =>
 (gD pe e c).all fun d => ((e.getState e1).find? c).any (lcnfEq d)))))&&(← chkRecompIR cE e1 c true
 isOpq (!isOpq&&cI==0) irM).isSome; pure (ok,irM) } catch _ => pure (false,{}) }) }; return false }
private def chkDeclsK (pe : Env) (ds : Array (Name × ConstantInfo)) (chkC : Bool) := show CoreM _
 from do { let peC := cK pe; let isImpN n := (gM pe n).isSome||(gM pe (ownN peC n)).isSome; if chkC
 then { let lm := ds.foldl (init := ({} : HashMap Name ConstantInfo)) fun m (c,v) => if v matches
 .inductInfo _ | .ctorInfo _ | .recInfo _ then m else m.insert c v; let mut cl : HashMap Name UInt8
 := {}; for (r,_) in lm do { if cl[r]?.isNone then { let mut stk := #[(r,false)]; while
 !stk.isEmpty do { let (n,dn) := stk.back!; stk := stk.pop; if dn then { cl := cl.insert n 2 } else
 if cl[n]?==some 1 then { return (some s!"cyclic local declaration: {n}") } else if cl[n]?.isNone
 then { cl := cl.insert n 1; stk := stk.push (n,true); let ci := lm[n]!; let f d (s : Array _) :=
 if lm.contains d&&cl[d]? !=some 2 then s.push (d,false) else s; let t := ci.type.foldConsts stk f;
 stk := (ci.value? true).elim t (·.foldConsts t f) } } } } }; let (o,badE) := (← getOptions,
 fun lp (e : Expr) => e.hasFVar||e.hasMVar||e.hasLevelMVar||hasULP lp e); let todo := ds.filter fun
 (_,v) => !v.isUnsafe&&!(v matches .defnInfo { safety := .partial, .. }); let idx ← Mutex.new (0 :
 Nat); let tks ← ((Array.range (min todo.size 12)).mapM fun _ => (BaseIO.asTask do { let mut e? :
 Option String := none; while e?.isNone do { if let some (c,u) := todo[← idx.atomically (modifyGet
 fun k => (k,k+1))]? then { let (lp,er) := (u.levelParams,fun s => pure (some s)); e? ← (if
 lp.eraseDups !=lp||badE lp u.type then er s!"bad level/type in {c}" else match Kernel.check pe {}
 u.type >>= Kernel.whnf pe {} with
 | .error ex => (fun s => some s!"{c}: {s}") <$> (ex.toMessageData o).toString
 | .ok (.sort l) => if (u matches .thmInfo _)&&l.normalize !=.zero then er s!"theorem {c} not Prop"
  else if let some v := u.value? true then (if badE lp v then er s!"non-closed value in {c}" else
  (·.2) <$> chkKVO o pe v u.type s!"{c}: " false s!"{c} type mismatch") else pure none | .ok _ => er
  s!"{c} type is not a Sort") } else { break } }; return e? } : BaseIO _)); for tk in tks do { if
 let some err := tk.get then { return some err } }; if !chkC then { return none }; let okU (kO :
 Bool) n (u : ConstantInfo) := !isExtern pe n&&(gIB pe n).isNone&&(if let .opaqueInfo ov := u then
 kO&&!ov.isUnsafe else if let .defnInfo v := u then v.safety==.safe||(v.safety==.unsafe&&if let .str
 b "_impl" := n then gIB pe b==some n&&(peC.find? b).any (isCtorIdxImpl pe peC b n) else false) else
 false); let (pe0,ec) := (← clrSpec 1 pe,LCNF.compiler.extract_closed); let okF kO n ci := okU kO n
 ci&&(fIR pe n matches some (.fdecl ..)); let eN : NS := {}; let mut (keepAux,q,v,seenR,verAux) :=
 (eN,ds.filterMap (fun (n,i) => if okF false n i then some n else none),eN,eN,eN); while !q.isEmpty
 do { let n := q.back!; q := q.pop; if nsHas v n then { continue }; v := nsIns v n; for ext in
 #[bExt,mExt] do { if let some d := (ext.getState pe).find? n then { if let .code cd := d.value then
 { for m in lcnfConsts cd #[] do { if (peC.find? m).isNone&&!isImpN m&&(fIR pe m matches some
 (.fdecl ..)) then { keepAux := nsIns keepAux m; if !nsHas v m then { q := q.push m } } } } } } };
 let stE (dr : Bool → Name → Bool) b := Id.run do { let f {α β} (x :
 PersistentEnvExtension α β (PHashMap Name α)) k e := x.modifyState e (·.foldl (init := {}) fun r a
 w => if dr k a then r else r.insert a w); return f sExt true (f mExt false (f bExt false b)) };
 let (mE,o2) := (fun (x : Name) => some s!"@[csimp] / IR mismatch in {x}",ec.set o !(ec.get o));
 let dr0 kO n := isImpN n||(peC.find? n).elim (!nsHas keepAux n) (!okF kO n ·); let wO {α} p (a :
 CoreM α) := withoutModifyingEnv <| withOptions (fun _ => p) a; for (c,u) in ds.reverse do { if
 !nsHas seenR c then { seenR := nsIns seenR c; Core.checkSystem "assert_std3"; if (fIR pe c).isSome
 &&okU true c u then { let useS := (pe.find? c).isNone||(u.value? true).any (·.getUsedConstants.any
 fun n => (pe.find? n).isNone&&(peC.find? n).isSome); let baseE ← (if useS then clrSpec 1
 (Environment.ofKernelEnv peC) else pure pe0); let eC := stE (fun kO n => ownA peC c n||dr0 kO n)
 baseE; let runW := withRuF Option.isSome pe c fun op => wO op do { setEnv eC; try { if (←
 LCNF.shouldGenerateCode c)||((u matches .defnInfo _)&&isSparseCasesOn baseE c) then { let irM ←
 (runLcnf (.inl c)); pure (← chkRecompIR pe (← getEnv) c false (u matches .opaqueInfo _) false irM,
 irM) } else { pure (none,{}) } } catch _ => { pure (none,{}) } }; if let some vf ← (runW o >>= fun
 r? => if r?.isSome then pure r? else runW o2) then { verAux := vf.fold nsIns verAux } else
 { return mE c } } } }; for m in keepAux do { if !nsHas verAux m then { let eM := stE (fun kO n =>
 n==m||dr0 kO n) pe0; if ((sExt.getState pe).find? m).any (!sigOk · (fIR pe m))||!(← #[(true,bExt),
 (false,mExt)].allM fun (isB,x) => ((x.getState pe).find? m).elim (pure true) fun d0 => #[o,o2].anyM
 <| withRuF id pe m fun p => wO p do { setEnv eM; try { if !(d0.value matches .code _) then { pure
 (false,{}) } else { let ir2 ← runLcnf (.inr (isB,#[d0])); pure (ir2.contains m&&(irSubEq pe m false
 (fIR pe) ir2 #[(m,m)]).isSome,ir2) } } catch _ => { pure (false,{}) } }) then { return mE m } } };
 pure none }
private def cM (e : Expr) := e.consumeMData
private def isErE (e : Expr) : MetaM Bool := (inferType e >>= fun t => pure t.isSort <||> isProp t
 <||> isTypeFormerType t) <|> pure false
private partial def compExpr (dI : Nat) (g : IO.Ref (HashMap (Nat × Expr) Bool)) (l : IO.Ref
 (HashMap Expr (NS × FV))) (e : Expr) : MetaM (NS × FV) := do { let e := cM (cM e).headBeta; if e
 matches .lit _ | .sort _ | .forallE .. then { return ({},{}) }; if let .const n _ := e then { if
 let some k := (← g.get)[(dI,e)]? then { return (if k then nsIns {} n else {},{}) } } else if let
 some r := (← l.get)[e]? then { return r }; let (go,ck) := (compExpr dI g l,fun (m : MetaM Bool) =>
 m <|> pure false); let mS {α} [BEq α] [Hashable α] (a b : HashSet α) := if a.size<b.size then
 a.fold (·.insert ·) b else b.fold (·.insert ·) a; let mrg (a b : NS × FV) := (mS a.1 b.1,mS a.2
 b.2); let fA (xs : Array Expr) := xs.foldlM (init := ({},{})) fun a x => mrg a <$> go x; let pR (ev
 : Env) i (s : Expr) := (fun s => (s.getAppFn.constName?.bind ev.find?).bind fun ci => if let
 .ctorInfo v := ci then s.getAppArgs[v.numParams+i]? else none) s.headBeta; let er ← isErE e; let r
 ← (if er then pure ({},{}) else match e with
  | .const n _ => pure (nsIns {} n,{}) | .proj _ i s => do go <| (pR (← getEnv) i s).getD s
  | .lam n t b bi => withLocalDecl n bi t fun f => (go (b.instantiate1 f) >>= fun (c,fv) => do
    mrg (c,fv.erase f.fvarId!) <$> fA (if ← ck (isProp t) then #[] else t.getAppArgs))
  | .letE n t v b _ => withLetDecl n t v fun f => (go (b.instantiate1 f) >>= fun (c,fv) => if
    fv.contains f.fvarId! then mrg (c,fv.erase f.fvarId!) <$> go v else pure (c,fv))
  | .app .. => do { let (f,as,ev) := (e.getAppFn,e.getAppArgs,← getEnv); if let some e' :=
    ((f.constName?.bind ev.getProjectionFnInfo?).bind fun pi => (as[pi.numParams]?.bind (pR ev
    pi.i)).map (mkAppN · as[pi.numParams+1:])) then go e' else fA <| ((if as.size<6 then none else
    if f.constName?.any #[``Eq.rec,``Eq.ndrec].contains then some 3 else if f.constName?.any
    #[``Eq.recOn,``Eq.ndrecOn,``Eq.casesOn].contains then some 5 else none).elim (#[f]++as) fun k =>
    #[as[k]!]++as[6:].toArray) }
  | .fvar i => pure ({},({} : FV).insert i) | _ => pure ({},{})); (if e.isConst then g.modify
  (·.insert (dI,e) !er) else l.modify (·.insert e r)); return r }
private def okInitIR (c : Std3Config) (iI iP iOk : NS) (e : Env) (ce : KEnv) (skP : Bool) n :=
 c.allowInitRuntime&&(modOf? e n).any fun m => nsHas iI m&&((skP&&isPanicL n)||(!isImp n&&!isPanicL
 n&&(#[``Array.getInternalBorrowed,``Array.get!InternalBorrowed,``Array.ugetBorrowed].contains n||
 (n !=``unsafeCast&&nsHas iOk m&&(ce.find? n).any fun ci => !(ci matches .defnInfo
 { safety := .partial, .. })&&!ci.isUnsafe&&(let op := isOp e n ci; let dS := (ci.isAxiom&& gOK e
 n==some .defn); !(ci.isAxiom&&!op&&!dS)&&(!op||isTrOp iI e true n ci)&&(!dS||nsHas iP m))))))
private def checkIRRoots (cfg : Std3Config) (pe : Env) (iI iP iOk iS : NS) (ps : PS) (c0 : Array
 (Name × Name × Name)) (rs : Array (Nat × Env × KEnv × Name)) := show CoreM _ from do { if
 rs.isEmpty then { return c0 }; let (nw,peC,al) := (max 1 (min ((rs.size+63)/64) 8),cK pe,
 cfg.allowInitRuntime); let (lIR0,sz) := ((IR.getDecls pe).foldl (nsIns · ·.name) {},(rs.size+nw-1)/
 nw); let isAux (n : Name) := if let .str _ s := n then #["_closed_","_lam_","_elam_",
 "_boxed_const_"].any (s.startsWith ·) else false; let fD u j (e : Env) := (cK e).find? u >>= fun
 | .defnInfo d => some (j,e,d) | _ => none; let isCt n := n matches .str _ "ctorIdx" | .str _
 "casesOn"; let (oIR,bo) := (okInitIR cfg iI iP iOk,`ir_baked_override); let runSl sl : CoreM _ :=
 withoutModifyingEnv do { let (gC,msR,rOkR) := (← IO.mkRef {},← IO.mkRef ({} : HashMap Nat
  Meta.State),← IO.mkRef ({} : HashMap (Nat × Name) Bool)); let mut (cs,ccM) := (#[],({} : HashMap
  (Nat × Name) (Array Name))); for (i,cE,cC,o) in sl do { let (lIR,isPS,cF,gE) := (if i==0 then lIR0
  else (IR.getDecls cE).foldl (nsIns · ·.name) {},fun z => isPartialPS (nsHas iI) (modOf? cE) z
  (nsHas iS),cC.find?,gM cE); let (isPSo,hC,iO) := (isPS o,fun n => (cF n).isSome,irOwn cC); let
  isPI n := isInitM iI cE n||(i>0&&isInitM iI pe n); let okI n := oIR cE cC isPSo n||(i>0&&oIR pe
  peC isPSo n); let (oRed,oBox) := (.str o "_redArg",.str o "_boxed"); let mut (stk,iV,cnd) : Array
  Name × NS × Array (Name × Name × Name) := (#[o],{},#[]); if (fIR cE oRed).isSome then { stk :=
  stk.push oRed }; if (fIR cE oBox).isSome then { stk := stk.push oBox }; let rOk b : CoreM Bool :=
  do { if let some v := (← rOkR.get)[(i,b)]? then { return v }; let v := redArgOk iI cE lIR b;
  rOkR.modify (·.insert (i,b) v); return v }; while !stk.isEmpty do { let f := stk.back!; stk :=
  stk.pop; if nsHas iV f then { continue }; iV := nsIns iV f; if f==oRed then { if !(← rOk o) then
  { cs := pU cs (o,f,bo) } } else if f==oBox&&!irOwnM cE lIR o f then { cs := pU cs (o,f,bo) };
  match fIR cE f with
  | some d@(.fdecl _ _ _ b _) => { if (LCNF.getSigCore? cE sExt f).any (!sigOk · (some d)) then
    { cs := pU cs (o,f,`lcnf_bad_sig) }; for x in (irScan false b).1 do { let noAt := !hasAt x;
    let bA ← (match x with
     | .str (.str b "_redArg") "_boxed" => pure (hC b) <&&> (pure (!irOwnM cE lIR b x) <||> (!·)
       <$> rOk b) | .str b "_redArg" => pure (hC b) <&&> (!·) <$> rOk b | .str b "_boxed" => pure
       (hC b&&!irOwnM cE lIR b x) | _ => pure (!hC x&&noAt&&let w := iO x; isPI w&&!isPI x)); if bA
    then { cs := pU cs (o,x,bo) }; let t? := if hC x then some x else (match x with
     | .str b "_redArg" | .str b "_boxed" => if b !=o&&!o.isPrefixOf b&&(hC b||(noAt&&
      (privatePrefix? b).isSome&&!isPI b&&!isAux b)) then some b else none
     | _ => if !noAt||isAux x||o.isPrefixOf x then none else if isPI x then (if isImp x||isPanicL x
      then some x else none) else if (privatePrefix? x).isSome then some x else (some (iO x)).filter
      isPI); if let some t := t? then { if !okI t then { cnd := cnd.push (t,x,bo) } }; if t?.all
    (fun t => !hC x&&!isPI x&&(okI t||bA||gE x !=gE t))&&!nsHas iV x then { stk := stk.push x } } }
  | some (.extern _ _ _ e) => { let w := iO (atT f); if e.entries !=[ExternEntry.opaque]&&(f !=o||
    (!isExtern cE o&&!isInitM iI cE o)) then { cs := pU cs (o,f,`ir_baked_extern) } else if f !=o&&
    !okI w then { cnd := cnd.push (w,f,`ir_baked_extern) } }
  | none => { if f !=o then { cs := pU cs (o,f,bo) } } }; if cnd.isEmpty then { continue }; let mut
  (cV,cS,qI,hCt,hPS) := (nsIns {} o,#[o],0,isCt o,isPSo); for (t,cal,tag) in cnd do { let (okT,okP)
  := (al&&t==``getObjTagNat,al&&(isPanicL t||t==``mkPanicMessageWithDecl)); let exB? := if let .str
  b s := t then if (s=="_impl"||s=="_override")&&gIB cE b==some t&&(cF b).any (isExtraImpl iI iS cE
  cC cfg b t ·) then some b else none else none; let sat (v : NS) hc hp := nsHas v t||(okT&&hc)||
  (okP&&hp)||exB?.any (nsHas v); while !sat cV hCt hPS&&qI<cS.size do { let u := cS[qI]!; qI :=
   qI+1; if let some (dI,dE,dv) := fD u i cE <|> (if i==0 then ps.findSome? fun (g,p) => fD u g p.1
   else none) then { let mut ds := ccM[(dI,u)]?.getD #[]; if !ccM.contains (dI,u) then { setEnv
   (dE.setExporting false); let ((r,_),s1) ← (Meta.MetaM.run (compExpr dI gC (← IO.mkRef {})
   dv.value) {} ((← msR.get)[dI]?.getD {})); msR.modify (·.insert dI s1); ds := r.toArray; ccM :=
   ccM.insert (dI,u) ds }; for d in ds++dv.all.toArray do { if !nsHas cV d then { cV := nsIns cV d;
   if !hCt&&isCt d then { hCt := true }; if !hPS&&isPS d then { hPS := true }; if !isInitM iI cE d
   then { cS := cS.push d } } } } }; let okIB (_ : Unit) := isPI t&&!isImp t&&Id.run do { let mut
   (iv,iq) := (({} : NS),cV.fold (fun a d => if isPI d then a.push d else a) #[]); while !iq.isEmpty
   do { let b := iq.back!; iq := iq.pop; if nsHas iv b then { continue }; iv := nsIns iv b; if (gIB
   cE b).any (fun imp => (imp==t||((privatePrefix? t).isSome&&gE t==gE imp&&(privateToUserName
   t).getPrefix==imp))&&(cF b).any (isTrInitIB iI cE cC cfg b imp ·)) then { return true }; if let
   some v := (cF b).bind (·.value? true) then { iq := v.foldConsts iq fun d s => if isPI d&&!nsHas
   iv d then s.push d else s } }; return false }; unless sat cV hCt hPS||(al&&okIB ()) do { cs := pU
  cs (o,cal,tag) } } }; return cs }; pure ((← parTasks pe nw fun k => runSl (rs.extract (k*sz) (min
  rs.size ((k+1)*sz)))).foldl (fun a xs => xs.foldl pU a) c0) }
private def axWalk (e : Env) (s : Name) (v0 a0 : NS) (u0 : Array Name) := Id.run do { let ce := cK e
 let mut (v,q,a,u) := (v0,#[s],a0,u0); while !q.isEmpty do { let d := q.back!; q := q.pop; if nsHas
 v d then { continue }; v := nsIns v d; if let some ci := ce.find? d then { if ci.isAxiom&&(gM e
 d).isSome&&gOK e d !=some (ConstantKind.ofConstantInfo ci) then { u := pU u d } else if ci.isAxiom
 then { a := nsIns a d }; let p x (r : Array Name) := if nsHas v x then r else r.push x; let t :=
 (ci.value? true).elim (ci.type.foldConsts q p) (·.foldConsts (ci.type.foldConsts q p) p); q := if
 let .inductInfo iv := ci then iv.ctors.foldl (flip p) t else t } }; pure (v,a,u) }
private def findEqDef? (e : Env) c := let p := c++`eq_def; if e.contains p then some p else
 (modOf? e c).bind fun m => (some <| ((Name.mkSimple "_private"++m).num 0)++p).filter e.contains
private def appFA (e : Expr) := (e.getAppFn.consumeMData, e.getAppArgs)
private def hdC? (e : Expr) := e.getAppFn.consumeMData.constName?
private def kEqM (a b : Expr) : MetaM Bool := (fun e l => (Kernel.isDefEq e l a b).toOption==
 some true) <$> getEnv <*> getLCtx
private partial def hbAll e0 := let e := cM e0; if e.isHeadBetaTarget then hbAll e.headBeta else e
private def chkPrfK (baseE curE : Env) (prf ty : Expr) := match Kernel.check curE {} prf with
 | .ok kt => if (Kernel.isDefEq curE {} kt ty).toOption !=some true then none else Id.run do { let
  (bC,cC) := (cK baseE,cK curE); let mut (v,q,out) := (({} : NS),prf.getUsedConstants,#[]); while
  !q.isEmpty do { let d := q.back!; q := q.pop; if nsHas v d then { continue }; v := nsIns v d; if
  (bC.find? d).isSome then { out := out.push d } else if let some ci := cC.find? d then { if
  ci.isAxiom&&!(mirror% allowedStd3Axioms).contains d then { return none }; let p x (r : Array Name)
  := if nsHas v x then r else r.push x; let t := ci.type.foldConsts q p; q := (ci.value? true).elim
  t (·.foldConsts t p) } else { return none } }; return some out } | _ => none
private partial def chkStructDec (env : Env) (rP : HashMap Name Nat) (oS sS : FV) (sC : Array (Bool
 × Expr × Name × Array Expr)) (fl : Nat) (e0 : Expr) : MetaM Bool := do { if fl==0 then
 { return false }; let (f',e,go,eF) := (fl-1,hbAll e0,chkStructDec env rP,env.find?); let isO a :=
  (cM a).isFVar&&oS.contains (cM a).fvarId!; let rec eqA (d : Nat) (a b : Expr) : Bool := match d,
 cM a with | 0,_ => false | d'+1,x => x==cM b||((if x.isApp then (hdC? x).bind eF else none).any fun
  ci => if let .ctorInfo v := ci then let as := x.getAppArgs; as.size==v.numParams+v.numFields&&
  sC.any fun (_,sm,sc,sf) => sc==v.name&&cM sm==cM b&&sf.size==v.numFields&&(rL v.numFields).all fun
  k => eqA d' as[v.numParams+k]! sf[k]! else false); let rec isSA (d : Nat) (a : Expr) : Bool :=
 match d,cM a with
  | 0,_ => false | _,.fvar f => sS.contains f | d'+1,.proj _ _ s => isO s||isSA d' s
  | d'+1,x@(.app ..) => match appFA x with
   | (.fvar f,_) => sS.contains f | (.const cn _,as) => if (#[``Eq.rec,``Eq.ndrec].contains cn&&
     as.size==6)||(#[``cast,``Eq.mp,``Eq.mpr].contains cn&&as.size==4) then isSA d' as[3]! else if
     #[``Eq.recOn,``Eq.ndrecOn].contains cn&&as.size==6 then isSA d' as[5]! else (eF cn).any fun ci
     => if let .ctorInfo v := ci then as.size==v.numParams+v.numFields&&sC.any fun (sM,_,sc,sf) =>
     sM&&sc==cn&&sf.size==v.numFields&&(rL v.numFields).all fun k => eqA d' as[v.numParams+k]!
     sf[k]! else false | _ => false
  | _,_ => false; let isS := isSA 16; let rw (sc : Array (Bool × Expr × Name × Array Expr)) fE tE :=
 let rp x := if cM x==cM fE then tE else x; sc.map fun (sM,sm,cn,xs) => (sM,rp sm,cn,xs.map rp);
 let chkAlt alt nF nB m (cS? : Option _)
 (ixS : Array Nat) (ex : Array Expr) scB := lambdaBoundedTelescope alt nB fun xs b0 => do { let (s0,
 fvs) := (rL (min nF xs.size)).foldl (init := (sS,#[])) fun (s,a) k => (cond m (s.insert
 xs[k]!.fvarId!) s,a.push xs[k]!); let s' := ixS.foldl (init := s0) fun s k => if h : k<xs.size then
 s.insert xs[k].fvarId! else s; let sC' := cS?.elim scB fun (sM,sm,cn) => if fvs.size==nF then
 scB.push (sM,sm,cn,fvs) else scB; let rec peelE k (oM sM : FV) sc cur : MetaM Bool := do { let c :=
 hbAll cur; if h : k<ex.size then { if let .lam n t b bi := c then { let ea := ex[k]; if
 (cM ea).isLambda then { return ← (peelE (k+1) oM sM sc (b.instantiate1 ea)) }; return ←
 (withLocalDecl n bi t fun f => peelE (k+1) (cond (isO ea) (oM.insert f.fvarId!) oM) (cond (isS ea)
 (sM.insert f.fvarId!) sM) (rw sc ea f) (b.instantiate1 f)) } }; ex[k:].toArray.allM (go oM sM sc
 f') <&&> go oM sM sc f' c }; if xs.size==nB then (peelE 0 oS s' sC' b0) else (ex.allM (go oS s' sC'
 f') <&&> go oS s' sC' f' b0) }; let g := go oS sS sC f'; match e with
 | .const n _ => { pure (!rP.contains n) } | .proj _ _ s | .mdata _ s => { g s }
 | .lam n t b bi => { withLocalDecl n bi t fun f => g (b.instantiate1 f) }
 | .letE n t v b _ => { g v <&&> withLetDecl n t v fun f => go (cond (isO v) (oS.insert f.fvarId!)
  oS) (cond (isS v) (sS.insert f.fvarId!) sS) (rw sC v f) f' (b.instantiate1 f) }
 | .app .. => { let (fn,as) := appFA e; let cA lo hi := (rL (hi-lo)).allM (g as[lo+·]!); let cN (xs
 : Array Expr) := xs.allM fun x => if (cM x).isLambda then pure true else g x; if let .const n us :=
 fn then { if let some p := rP[n]? then { return ← (pure (if h : p<as.size then isS as[p] else
 false) <&&> as.allM g) }; if let some (.recInfo rv) := eF n then { let (mj,aS) := (rv.getMajorIdx,
 rv.getFirstMinorIdx); if mj<as.size&&aS+rv.numMinors<=as.size then { let (ex,m,sM) :=
 (as[mj+1:].toArray,isO as[mj]!||isS as[mj]!,isS as[mj]!); if !(← cA 0 aS <&&> cA (aS+rv.numMinors)
 (mj+1) <&&> cN ex) then { return false }; let ixM := (Array.range rv.numIndices).map ((fun a =>
 isO a||isS a) ∘ (as[rv.getFirstIndexIdx+·]!)); let rec colCF ic x (a : Array FVarId) :=
 match cM x with | .fvar f => if ic then a.push f else a | y => if y.isApp then (if let some
 (.ctorInfo v) := (hdC? y).bind eF then (rL v.numFields).foldl (fun s k => (y.getAppArgs[v.numParams
 +k]?).elim s (colCF true · s)) a else a) else a; return ← (forallTelescope rv.type fun rxs rvRet
 => (rL rv.numMinors).allM fun i => do { let (ct?,nF,nB,ixS) ← (forallTelescope (← inferType
 rxs[aS+i]!) fun mxs ret => pure (Id.run do { let (rA,sameM) := (ret.getAppArgs,ret.getAppFn==
 rvRet.getAppFn); let ixS := if sameM then (rL ixM.size).foldl (init := #[]) fun s j => if ixM[j]!&&
 j<rA.size then ((fun fvs => (rL mxs.size).foldl (fun a k => if fvs.contains mxs[k]!.fvarId! then pU
 a k else a) s) (colCF false rA[j]! #[])) else s else #[]; return (if let some (.ctorInfo v) :=
 (rA.back?.bind hdC?).bind eF then (if sameM then some v.name else none,v.numFields,mxs.size,ixS)
 else (none,0,mxs.size,ixS)) })); chkAlt as[aS+i]! nF nB m (ct?.map (sM,as[mj]!,·)) ixS ex sC }) } }
 if #[``Eq.rec,``Eq.ndrec,``Eq.recOn,``Eq.ndrecOn].contains n&&as.size>=6 then { let (isOn,a6) := (n
 ==``Eq.recOn||n==``Eq.ndrecOn,as[6:].toArray); let mI := cond isOn 5 3; return ← (cA 0 mI <&&> cA
 (mI+1) 6 <&&> cN a6 <&&> chkAlt as[mI]! 0 0 false none #[] a6 (rw sC (if isOn then as[3]! else
 as[4]!) as[1]!)) }; let isNC := if let .str p "noConfusion" := n then eF p matches some
 (.inductInfo _) | some (.ctorInfo _) else false; if ← (pure (isSparseCasesOn env n||
 isCasesOnRecursor env n||isNC) <||> isMatcher n <||> isMatcherLike n) then { if let some (.defnInfo
 mv) := eF n then { return ← (g (mkAppN (mv.value.instantiateLevelParams mv.levelParams us) as)) } }
 }; g fn <&&> as.allM g } | _ => pure true }
private def chkPackArg (x : Expr) (i t : Nat) (v : Array Expr) : Bool :=
 let pl c nm n j := let (f,a) := appFA c; if f.constName?==some nm&&a.size==n then some (cM a[j]!)
  else none; let rec pI | 0,c => some c | k+1,c => (pl c ``PSum.inr 3 2).bind (pI k)
 let rec pS k c := if h : k+1<v.size then let (f,a) := appFA c; f.constName?==some ``PSigma.mk&&
  a.size==4&&cM a[2]! ==v[k]&&pS (k+1) (cM a[3]!) else if h2 : k<v.size then c==v[k] else false
 let q := pI i (cM x); !v.isEmpty&&(if i+1<t then q.bind (pl · ``PSum.inl 3 2) else q).any (pS 0)
private partial def hFV (s : FV) (e : Expr) : Bool := e.hasFVar && match e with
 | .fvar f => s.contains f | .app f a | .lam _ f a _ | .forallE _ f a _ => hFV s f || hFV s a
 | .mdata _ b | .proj _ _ b => hFV s b | .letE _ t v b _ => hFV s t||hFV s v||hFV s b | _ => false
private def stepWfL (e : Expr) (fS? : Option FV := none) : Option Expr := let (noF,e) := (fun x =>
 fS?.all (!hFV · x),cM e); let okB x := fS?.isNone||(cM x).isLambda||noF x; if fS?.isNone&&
 e.isHeadBetaTarget then some (cM e.headBeta) else match e with
 | .proj ``PSigma i s => if !noF s then none else let (f,a) := appFA (hbAll s); if f.constName?==
   some ``PSigma.mk&&a.size==4 then some (cM a[2+i]!) else none
 | .app .. => let (f,a) := appFA e; if a.size>=5&&noF a[3]! then let (m,z) := appFA (hbAll a[3]!);
   if f.isConstOf ``PSigma.casesOn&&m.isConstOf ``PSigma.mk&&z.size==4 then some (mkAppN (mkApp2
   a[4]! z[2]! z[3]!) a[5:]) else if f.isConstOf ``PSum.casesOn&&a.size>=6&&okB a[4]!&&okB a[5]!&&
   z.size==3 then (if m.isConstOf ``PSum.inl then some 4 else if m.isConstOf ``PSum.inr then some 5
   else none).map (fun k => mkAppN (mkApp a[k]! z[2]!) a[6:]) else none else none | _ => none
private def stepWf1C (env : Env) (fS : FV) (e : Expr) : Option Expr := do { let ((f,a),is1C) :=
 (appFA e,fun ind => if let some (.inductInfo v) := env.find? ind then if v.numCtors==1&&!v.isRec&&
 v.numIndices==0 then some v else none else none); let cn ← f.constName?; let (ind,mj,mi,rst) ← (if
 let some (.recInfo rv) := env.find? cn then (if rv.numMinors==1 then some (rv.getMajorInduct,
 rv.getMajorIdx,rv.getFirstMinorIdx,rv.getMajorIdx+1) else none) else if let (some (.defnInfo _),
 .str ind _) := (env.find? cn,cn) then (if isCasesOnRecursor env cn then (is1C ind).map fun iv =>
 let mj := iv.numParams+1; (ind,mj,mj+1,mj+2) else none) else none); let iv ← is1C ind; guard (mj<
 a.size&&mi<a.size&&!hFV fS a[mj]!); (iv.ctors[0]?).bind env.find? |>.bind fun
 | .ctorInfo cv => some (mkAppN (mkAppN a[mi]! ((Array.range cv.numFields).map (Expr.proj ind ·
   (hbAll a[mj]!)))) a[rst:]) | _ => none }
private partial def wfEqS (env : Env) (fS : FV) (fl : Nat) (l0 r0 : Expr) : MetaM Bool := do { if fl
 ==0 then { return false }; let (l,r,go,hf) := (cM l0,cM r0,wfEqS env fS (fl-1),hFV fS); if !hf l&&
 !hf r then { return true }; if ← (isErE l <&&> isErE r) then { return true }; if let some l' :=
 (stepWfL l <|> stepWf1C env fS l) then { return ← go l' r }; if r.isHeadBetaTarget then { if let
 (.lam _ _ b _,a) := appFA r then { if h : 0<a.size then { if !hf a[0] then { return ← (go l (mkAppN
 (b.instantiate1 a[0]) a[1:])) } } } }; if let some r' := (stepWfL r (some fS) <|> stepWf1C env fS
 r) then { return ← go l r' }; if l==r then { return true }; let gI (b1 b2 : Expr) f := go
 (b1.instantiate1 f) (b2.instantiate1 f); match l,r with
 | .letE n t v1 b1 _,.letE _ _ v2 b2 _ => go v1 v2 <&&> withLetDecl n t v1 (gI b1 b2)
 | .letE _ _ v1 b1 _,_ => go (b1.instantiate1 v1) r
 | _,.letE _ _ v2 b2 _ => if !hf v2 then go l (b2.instantiate1 v2) else pure false
 | .lam n t b1 bi,.lam _ _ b2 _ => withLocalDecl n bi t (gI b1 b2)
 | .proj t1 i1 s1,.proj t2 i2 s2 => if t1==t2&&i1==i2 then go s1 s2 else pure false
 | .app ..,.app .. => { let ((lf,la),(rf,ra)) := (appFA l,appFA r); if lf.constName?==some ``dite&&
  rf.constName?==some ``ite&&la.size==5&&ra.size==5 then { let chkB lb rb := if let .lam n t b bi :=
  hbAll lb then withLocalDecl n bi t fun fv => go (b.instantiate1 fv) rb else pure false; return ←
  ((rL 3).allM (fun i => go la[i]! ra[i]!) <&&> chkB la[3]! ra[3]! <&&> chkB la[4]! ra[4]!) }; if lf
  ==rf&&la.size==ra.size then { let isFR := lf.isFVar&&fS.contains lf.fvarId!; return ← ((rL
  la.size).allM fun i => go la[i]! ra[i]! <&&> (if isFR&&!hf la[i]!&&!hf ra[i]! then kEqM la[i]!
  ra[i]! else pure true)) }; if let (some ln,some rn) := (lf.constName?,rf.constName?) then { let
  (lM,rM) := (← isMatcher ln,← isMatcher rn); if (lM||isCasesOnRecursor env ln)&&(rM||
  isCasesOnRecursor env rn)&&(lM||rM) then { if ← (if !rM then pure true else (·.any fun m =>
  m.params.all (!hf ·)&&m.discrs.all (!hf ·)&&m.remaining.all (!hf ·)&&m.alts.all fun a => !hf a||
  (cM a).isLambda) <$> mMatchApp r) then { let unf m nm (f : Expr) as e := if let (true,some
  (.defnInfo d)) := (m,env.find? nm) then (mkAppN (d.value.instantiateLevelParams d.levelParams
  f.constLevels!) as).headBeta else e; return ← go (unf lM ln lf la l) (unf rM rn rf ra r) } } };
  return false } | _,_ => pure false }
private def chkURWF (env : Env) (c : Name) (dv uv : DefinitionVal) (wi : Elab.WF.EqnInfo) : MetaM
 (Option (Array Name)) := do { let (us,mkL,nA,eF) := (dv.levelParams.map Level.param,mkLambdaFVars,
 dv.all.length,env.find?); let iU (e : Expr) l := e.instantiateLevelParams l us; let wA {α} (m :
 MetaM α) := withTransparency .all m; let wLD {α} n t (k : Expr → MetaM α) := withLocalDeclD n t k;
 let rec withR (gs : List Name) (a : Array (Name × Expr)) k : MetaM (Option (Array Name)) := match
 gs with | [] => k a | g::rs => (eF g).elim (pure none) (fun ci => wLD (`_fR++g) (iU ci.type
  ci.levelParams) fun f => withR rs (a.push (g,f)) k); withR dv.all #[] fun rFVs => lambdaTelescope
 (uv.value.replace fun e => (e.constName?.bind isUnsafeRecName?).bind fun b => (rFVs.find? (·.1==b)
 ).map (·.2)) fun xs rhs => do { let fS := rFVs.foldl (init := ({} : FV)) (·.insert ·.2.fvarId!);
 let unfFix nm d ys := (fun l0 => if let .const nr nrU := (appFA l0).1 then if gM env nr==gM env nm
 then (eF nr).elim l0 (fun ci => if let .defnInfo v := ci then hbAll (mkAppN
 (v.value.instantiateLevelParams v.levelParams nrU) l0.getAppArgs) else l0) else l0 else l0) (hbAll
 (mkAppN (iU d.value d.levelParams) ys)); let (fn,as) := appFA (unfFix c dv xs); let fx? := if
 fn.isConstOf ``WellFounded.fix&&as.size==6 then some (as[1]!,as[4]!,as[5]!) else if fn.isConstOf
 ``WellFounded.Nat.fix&&as.size==5 then some (as[1]!,as[3]!,as[4]!) else none; if let (some (fM,fF,
 fA),some myI) := (fx?,dv.all.idxOf? c) then { if let .forallE _ fty _ _ ← inferType (mkApp fF fA)
 then { let (fp,vns0) := (wi.fixedParamPerms,wi.argsPacker.varNamess); let (nFix,ps0) :=
 (fp.numFixed,fp.perms); let myP := ps0[myI]!; let (vA,fixAs) := (myP.pickVarying xs,myP.pickFixed
 xs); let vS := vA.foldl (init := ({} : FV)) (·.insert ·.fvarId!); let pOk (p : Elab.FixedParamPerm)
 (vn : Array Name) := (let fs := p.filterMap id; vn.size>0&&p.size==nFix+vn.size&&fs.size==nFix&&
 (Array.range nFix).all fs.contains); if dv.all.eraseDups !=dv.all||ps0.size !=nA||vns0.size !=nA||
 !(rL nA).all (fun i => pOk ps0[i]! vns0[i]!)||myP.size !=xs.size||!chkPackArg fA myI nA vA||!(rL
 (as.size-1)).all (!hFV vS as[·]!) then { return none }; for gI in [:nA] do { if gI !=myI then { let
 (g,gP) := (dv.all[gI]!,ps0[gI]!); if let (some (.defnInfo gD),some gW) := (eF g,
 Elab.WF.eqnInfoExt.find? env g) then { let gF := gW.fixedParamPerms; if gD.safety !=.safe||gD.all
 !=dv.all||gD.levelParams !=dv.levelParams||gM env g !=gM env c||gF.numFixed !=nFix||gF.perms !=ps0
 ||gW.argsPacker.varNamess !=vns0 then { return none }; if !(← forallBoundedTelescope (iU gD.type
 gD.levelParams) gP.size fun gXs _ => pure (gXs.size==gP.size&&(let (gFn,gAs) := appFA ((unfFix g gD
 gXs).replaceFVars (gP.pickFixed gXs) fixAs); gFn==fn&&gAs.size==as.size&&(rL (as.size-1)).all (fun
 k => gAs[k]! ==as[k]!)&&chkPackArg gAs[as.size-1]! gI nA (gP.pickVarying gXs)))) then
 { return none } } else { return none } } }; let rLam? ← (forallBoundedTelescope fty (some 2) fun ys
 _ => do { if ys.size<2 then { return none }; let rec unp idx cy cm : MetaM (Option Expr) := do {
 let unp1 fi tup := match vns0[fi]?,ps0[fi]?,rFVs[fi]? with
 | some vn,some pm,some rf => if vn.size==0||fixAs.size+vn.size !=pm.size then none else some
  (mkAppN rf.2 (pm.buildArgs fixAs ((rL vn.size).foldl (init := (#[],tup)) (fun (a,cr) k => if k+1==
  vn.size then (a.push cr,cr) else (a.push (mkProj ``PSigma 0 cr),mkProj ``PSigma 1 cr))).1))
 | _,_,_ => none; if idx+1>=nA then { return unp1 idx cy }; let ty ← inferType cy; let usP :=
 ty.getAppFn.constLevels!; if let some (α,β) := ty.app2? ``PSum then { if let some lB ← wLD `_l α
 (fun l => (unp1 idx l).mapM (mkL #[l])) then { let rM ← (wLD `_r β fun r => mkL #[r] (mkApp cm
 (mkApp3 (mkConst ``PSum.inr usP) α β r)).headBeta); if let some rB ← wLD `_r β (fun r => (·.mapM
 (mkL #[r])) =<< unp (idx+1) r rM) then { return (some (mkAppN (mkConst ``PSum.casesOn ((← getLevel
 (mkApp cm cy).headBeta)::usP)) #[α,β,cm,cy,lB,rB])) } } }; return none }; (← unp 0 ys[0]! fM).mapM
 (mkL ys) }); if let some rLam := rLam? then { let (lS,b,wEq) := (← withTransparency .reducible
 (whnf (mkApp2 fF fA rLam)),rFVs.map (·.2)++xs,wfEqS env fS 1024); let ver p := do { return (chkPrfK
 env (← getEnv) (← mkL b p) (← mkForallFVars b (← mkEq lS rhs))) }; if ← kEqM lS rhs <&&> wEq lS rhs
 then { if let some rs ← ver (← mkEqRefl rhs) then { return some rs } }; let lBT {α} e n (k : Array
 Expr → Expr → MetaM α) := lambdaBoundedTelescope e n k; let pushA (e : Expr) : Simp.SimpM Simp.Step
 := do { if let some mA ← (mMatchApp e true : MetaM _) then { let (mn,mp,md,ma,an,mv,rm) :=
 (mA.matcherName,mA.params,mA.discrs,mA.alts,mA.altNumParams,mA.motive,mA.remaining); if rm.isEmpty
 ||#[mp,md,rm[1:].toArray].any (·.any (hFV fS)) then { return .continue }; let abf? ← (lBT rm[0]! 2
 fun fys fb => if fys.size !=2||fb.containsFVar fys[1]!.fvarId! then pure none else do { let v :=
 #[fys[0]!]; return some (← inferType fys[0]!,← mkL v (← inferType fb),← mkL v fb) }); let m'? ←
 (lBT mv md.size fun mxs mb => if let .forallE _ _ b _ := mb then if mxs.size==md.size&&
 !b.hasLooseBVar 0 then some <$> mkL mxs b else pure none else pure none); let rel? ←
 (lambdaTelescope mv fun mxs mb => if let .forallE _ (.forallE bn bd (.forallE _ bd2 _ _) _) _ _ :=
 mb then some <$> mkL mxs (.lam bn bd bd2 .default) else pure none); let pub := mn++`_arg_pusher;
 let pO m := (some (((Name.mkSimple "_private"++m).num 0)++pub)).filter env.contains; let ap? :=
 (some pub).filter env.contains <|> pO ((modOf? env c).getD env.header.mainModule) <|> (modOf? env
 mn).bind pO; if let (some (al,be,fP),some m',some rel,some ap) := (abf?,m'?,rel?,ap?) then { let
 prf ← (wA <| mkAppOptM ap ((mp++#[m',al,be,fP,rel]++md++ma).map some)); if let some (_,_,pR) := (←
 inferType prf).eq? then { if let some rA ← (mMatchApp pR true : MetaM _) then { let k (a :
 MatcherApp) := (a.matcherName,a.params,a.discrs,a.alts.size,a.altNumParams); if k rA !=k mA||
 rA.motive !=m'||!rA.remaining.isEmpty then { return .continue }; if !(← ((rL ma.size).allM fun i =>
 lBT rA.alts[i]! an[i]! fun bs bR => if bs.size !=an[i]! then pure false else wEq (mkApp (mkAppN
 ma[i]! bs) rm[0]!) bR : MetaM Bool)) then { return .continue }; return (.continue (some (←
 (Simp.Result.mk pR (some prf) false).addExtraArgs rm[1:]))) } } } }; return .continue }; let r ←
 (withConfig ({ · with etaStruct := .none }) <| wA do return (← Simp.main lS (← Simp.mkContext
 (config := { dsimp := false, etaStruct := .none, letToHave := false, singlePass := true }))
 (methods := { pre := pushA })).1); if ← wEq r.expr rhs <&&> kEqM r.expr rhs then { return ← ver (←
 r.getProof) } } } }; return none } }
private partial def solveK (d : Nat) (g : MVarId) (pref : Array FVarId) : MetaM Bool := do { let
 (wA,ev) := (withTransparency .all ∘ whnf,← getEnv); let wG {α} (a : MetaM α) := g.withContext a;
 let eq? ← wG ((·.eq?) <$> (instantiateMVars =<< g.getType)); if ← eq?.elim (pure false) (fun (_,l,
 r) => wG ((kEqM l r >>= fun | true => (mkEqRefl l >>= g.assign) *> pure true | false => pure false)
 <|> pure false)) <||> ((g.contradiction *> pure true) <|> pure false) then { return true }; if d==0
 then { return false }; let d' := d-1; let tryC (g0 : MVarId) f := (some <$> g0.cases f) <|> pure
 none; let tryS k (a : MetaM (Option (Array CasesSubgoal))) : MetaM Bool := do { let mc ← getMCtx;
 if let some s ← a then { if ← s.allM (fun x => solveK k x.mvarId (x.fields.filterMap (·.fvarId?)))
 then { return true } }; setMCtx mc; pure false }; let t2 f := tryS (min d' 2) (tryC g f); let rec
 fSp (e : Expr) : MetaM (Option Expr) := do { let w ← wA e; return ← (match (appFA w).1 with
 | .proj _ _ s => fSp s | fn => pure <| (fn.constName?.bind ev.find?).bind fun
   | .recInfo rv => (appFA w).2[rv.getMajorIdx]?.map fun m => let m := cM m; if m.isAppOfArity
     ``Decidable.decide 2 then let d0 := cM m.appArg!; if d0.isAppOfArity ``Decidable.intro 3 then
     d0.getAppArgs[1]! else d0 else if rv.name==``Decidable.rec&&(hdC? m).any (ev.find? · matches
     some (.ctorInfo _))&&m.getAppArgs.size>=2 then m.getAppArgs[1]! else m | _ => none) }; let rec
 pB e := let y := cM e; if let .proj _ _ s := y then pB s else if y.isApp then ((hdC? y).bind
 ev.getProjectionFnInfo?).elim y (fun p => y.getAppArgs[p.numParams]?.elim y pB) else y; if let some
 (_,l,r) := eq? then { if let some se ← wG (fSp l >>= fun x => if x.isSome then pure x else fSp r)
 then { let sb := pB se; let gC (g0 : MVarId) := (g0.generalize #[{ expr := se }] >>= fun
  | (#[f],g1) => some <$> g1.cases f | _ => pure none) <|> pure none; if ← tryS d' (if sb.isFVar
 then tryC g sb.fvarId! else (wG do { mkEq (← wA l) (← wA r) }) >>= g.change >>= fun g' => gC g' >>=
 fun r? => if r?.isSome then pure r? else gC g) then { return true }; if !sb.isFVar then { if ←
 (collectFVars {} se).fvarIds.reverse.anyM t2 then { return true } } } }; (← wG do { let mut (o,g1)
 := (pref.foldl pU #[],(#[] : Array FVarId)); for d in ← getLCtx do { let j := d.fvarId; if
 !d.isImplementationDetail&&!o.contains j then { if let some (.inductInfo iv) := (hdC? (← whnf
 d.type)).bind ev.find? then { if !iv.isRec&&iv.numCtors !=1 then { o := o.push j } else if
 #[``Unit,``PUnit,``Prod,``PProd,``Sigma,``PSigma].contains iv.name then { g1 := g1.push j } } } };
 pure (o++g1) }).anyM t2 }
private def chkUR1 (cE : Env) (c : Name) (dv uv : DefinitionVal) : CoreM (Option (Array Name)) := do
 { if !uv.value.foldConsts true (fun n b => b&&(isUnsafeRecName? n).all dv.all.contains) then
 { return none }; withoutModifyingEnv do { setEnv (cE.setExporting false); try {
 withAtLeastMaxRecDepth 8192 <| MetaM.run' do { if let some wi := Elab.WF.eqnInfoExt.find? cE c then
 { return ← chkURWF cE c dv uv wi }; let sF := Elab.Structural.eqnInfoExt.find? cE; if let some si
 := sF c then { if !dv.value.foldConsts false (fun n b => b||isBRecOnRecursor cE n||(cE.find? n
 matches some (.recInfo _))) then { return none }; if let some rP := dv.all.foldlM (init := ({} :
 HashMap Name Nat)) (fun m g => (sF g).map fun s => (m.insert (mkUnsafeRecName g) s.recArgPos
 ).insert g s.recArgPos) then { if !(← lambdaTelescope uv.value fun xs b => if h : si.recArgPos<
 xs.size then chkStructDec cE rP (({} : FV).insert xs[si.recArgPos].fvarId!) {} #[] 2048 b else pure
 false) then { return none }; let uS := uv.value.replace fun e => (e.constName?.bind
 isUnsafeRecName?).bind fun b => if dv.all.contains b then some (mkConst b e.constLevels!) else
 none; let cC := mkConst c (dv.levelParams.map Level.param); if let some (.thmInfo tv) :=
 ((findEqDef? cE c).bind cE.find? |>.filter (·.levelParams==dv.levelParams)) then { if let some rs
 := (← forallTelescope tv.type fun xs eqB => if let some (_,l,_) := eqB.eq? then (if l !=mkAppN cC
 xs then pure none else some <$> (mkEq l (mkAppN uS xs) >>= mkForallFVars xs)) else pure none).bind
 (chkPrfK cE cE tv.value) then { return some rs } }; return ← (withOptions (fun o =>
 smartUnfolding.set o false) <| forallTelescope dv.type fun xs _ => do { let eqTy ← (mkEq (mkAppN
 cC xs) (mkAppN uS xs).headBeta); let mv ← mkFreshExprSyntheticOpaqueMVar eqTy; if ← (solveK 96
 mv.mvarId! (xs[si.recArgPos]?.elim #[] (#[·.fvarId!]))) then { return (chkPrfK cE (← getEnv) (←
 mkLambdaFVars xs (← instantiateMVars mv)) (← mkForallFVars xs eqTy)) }; pure none }) } }; pure none
 } } catch _ => { pure none } } }
@[noinline] private def runURBatch (pe : Env) (jobs : Array (Nat × Env × Name × DefinitionVal ×
 DefinitionVal × Bool)) := show CoreM (Array (Option (Array Name) × Nat)) from do { let (nw,peC) :=
 (max 1 (min ((jobs.size+15)/16) 8),cK pe); pure ((← parTasks pe nw fun w => do { let mut (o,k) :=
 (#[],w); while k<jobs.size do { if let some (cI,cE,c,dv,uv,_) := jobs[k]? then { let r0 ← (if cI>0
 &&(peC.find? c).isSome&&(peC.find? (.str c "_unsafe_rec")).isSome then chkUR1 pe c dv uv else pure
 none); let p ← (if r0.isSome then pure (r0,0) else (·,cI) <$> chkUR1 cE c dv uv); o := o.push (k,p)
 }; k := k+nw }; pure o }).foldl (fun a xs => xs.foldl (fun a (k,r) => a.set! k r) a) (.replicate
 jobs.size (none,0))) }
private def scanClosure (roots : Array Name) (cfg : Std3Config) (vI : VS := {}) := show CoreM _ from
 do { let (pe,c0) := ((← getEnv).setExporting false,← readThe Core.Context); if !vI.isEmpty&&
 roots.all (fun r => vI.contains (0,r)&&!isMarkedMeta pe r&&(privatePrefix? r).isNone) then
 { return (({} : Std3Report),#[]) }; let c1 := { c0 with maxHeartbeats := (max c0.maxHeartbeats
 2000000000) }; let go : CoreM _ := Core.withCurrHeartbeats do { let peC := cK pe; let (sp,_,_,p) ←
 (privCache.atomically syncPriv : IO _); let addI (s : NS) n := let o := ownN peC n; if (gM pe
 o).isSome then nsIns s o else s; let fE {α} s (m : PHashMap Name α) := m.foldl (fun a n _ => addI
 a n) s; let impOvr := (IR.getDecls pe).foldl (fun a d => addI a d.name) (fE (fE (fE {}
 (bExt.getState pe)) (mExt.getState pe)) (sExt.getState pe)); let ((iI,iP,iOk,iS0,pfx,modC),csE,
 csM,al) := (← getBase pe sp,CSimp.ext.ext.getState pe,(CSimp.ext.getState pe).map,
 cfg.allowInitRuntime); let addIS s (ps : PS) := ps.foldl (init := s) fun a (_,_,_,z) => z.fold
 nsIns a; let allC := if csE.newEntries.isEmpty&&csE.stateStack.all (·.state.map.map₂.isEmpty)
 then modC else csE.stateStack.foldl (init := csE.newEntries.foldl addCS modC) fun m fr =>
 fr.state.map.map₂.foldl (init := m) fun a _ e => addCS a (.global e); let mut vis :=
 roots.foldl (init := vI) fun s r => if isMarkedMeta pe r||(privatePrefix? r).isSome then s.erase
 (0,r) else s; let mut (ps,iS,axs,nI,locs,stk,irs,urQ,mis,met,uns,opq,ext,ib,cs,aV) := (p,addIS iS0
 p,({} : NS),#[],#[],roots.map (0,·),#[],#[],#[],#[],#[],#[],#[],#[],#[],({} : HashMap Nat NS));
 let recI (a : Array (Nat × Name)) i n := if (i>0||(gM pe n).isSome)&&!vI.contains (i,n) then a.push
 (i,n) else a; let pK (v : VS) (s : Array _) i d := if v.contains (i,d) then s else s.push (i,d);
 while !stk.isEmpty||!urQ.isEmpty do { if stk.isEmpty then { let resA ← runURBatch pe urQ; for k in
  [:urQ.size] do { if let some (cI,cE,c,dv,uv,skP) := urQ[k]? then { let mut (urR,urI) := resA[k]!;
  if urR.isNone&&cI==0&&(gM pe c).isSome then { if let some m := modOf? cE c then { let (ps',s?) ←
  (getPriv pe pfx ps m); if ps'.size>ps.size then { iS := addIS iS ps' }; ps := ps'; if let some (g,
  p) := s? then { urR ← chkUR1 p.1 c dv uv; urI := g } } }; if let some pCs := urR then { stk :=
  uv.value.foldConsts (pCs.foldl (fun s d => if skP&&isPanicL d then s else pK vis s urI d) stk |>
  fun s => (findEqDef? cE c).elim s (pK vis s cI)) fun d s => if (skP&&isPanicL d)||uv.all.contains
  d then s else pK vis s cI d } else { opq := pU opq (.str c "_unsafe_rec") } } }; urQ := #[];
  continue }; let (eI,c) := stk.back!; stk := stk.pop; if vis.contains (eI,c) then { continue };
  Core.checkSystem "assert_std3"; if vis.size>4000000 then { failCore "std3: >4M" }; vis :=
  vis.insert (eI,c); nI := recI nI eI c; let (ps',res?) ← (resolveN pe peC pfx iI ps eI c);
  if ps'.size>ps.size then { iS := addIS iS ps' }; ps := ps'; match res? with
  | none => { mis := pU mis c; if isMarkedMeta pe c||(ps.any fun (g,p) => g==eI&&isMarkedMeta p.1 c)
    then { met := pU met c } }
  | some (cI,cE,cC,cCS,ci) => { if cI !=eI&&vis.contains (cI,c)&&!roots.contains c then { continue }
    if cI !=eI then { vis := vis.insert (cI,c); nI := recI nI cI c }; let mIdx? := gM cE c; let mod?
    := mIdx?.bind (cE.header.moduleNames[·]?); let (iM,op) := (mod?.any (nsHas iI),isOp cE c ci);
    let okC := if ci.isAxiom then gOK cE c else none; let (dS,tS,isPeImp) := (okC==some .defn,okC==
    some .thm,(gM pe c).isSome); let irC? := if !iM then fIR cE c else none; let hIR n ir0? :=
    ir0?.isSome||(fIR cE (.str n "_redArg")).isSome||(fIR cE (.str n "_boxed")).isSome; let hIRc :=
    hIR c irC?; if cI==0&&!isPeImp then { locs := locs.push (c,ci) }; if !iM&&hIRc then { irs :=
    irs.push (cI,cE,cC,c) }; if ci.isAxiom&&(op||dS||tS) then { let (ps1,s?) ← (if cI==0&&iM then
     (mod?.elim (pure (ps,none)) (getPriv pe pfx ps) : IO _) else pure (ps,none)); if ps1.size>
     ps.size then { iS := addIS iS ps1 }; ps := ps1; let (g,e) := s?.elim (cI,cE) fun (g,p) => (g,
     p.1); let (v',a',o') := axWalk e c (aV[g]?.getD {}) axs opq; aV := aV.insert g v'; axs := a';
     opq := o' }; if isMarkedMeta cE c&&!((mirror% isTrustedMetaName) (fun _ => mod?)
    (roots.contains c) ci.isUnsafe (ci.type==.const ``Lean.Syntax []) c) then { met := pU met c };
    let (gIBc,isExt) := (gIB cE c,isExtern cE c); if ci.isUnsafe then { uns := pU uns c }; if
    ci.isAxiom&&!op&&!dS&&!tS then { axs := nsIns axs c }; let trOp := op&&isTrOp iI cE true c ci;
    if (ci matches .defnInfo { safety := .partial, .. })||(isUnsafeRecName? c).isSome||(op&&
    ((ci.isAxiom&&!iM)||!(al&&trOp)))||(dS&&!(al&&!isImp c&&mod?.any (nsHas iP)))||(tS&&(isImp c||
    !iM))||(!op&&!dS&&!tS&&isImp c&&!isExt&&gIBc.isNone) then { opq := pU opq c }; let hasIR n ir0?
    := (ir0? matches some (.fdecl ..))||(cI==0&&(gM pe n).isSome&&(ir0? matches some (.extern _ _ _
    { entries := [ExternEntry.opaque] }))); let hasIRc := hasIR c irC?; let hLE n := (gD cE bExt
    n).isSome||(gD cE mExt n).isSome||(LCNF.getSigCore? cE sExt n).isSome; let isRec := !iM&&(ci
    matches .defnInfo { safety := .safe, .. })&&!isExt&&gIBc.isNone&&hasIRc; let fe :=
    `lcnf_forged_ext; if (!impOvr.isEmpty&&nsHas impOvr c)||(!iM&&(!trOp&&!isRec&&!opq.contains c&&
    !ext.contains c&&!uns.contains c||trOp&&!hasIRc)&&hLE c) then { cs := pU cs (c,c,fe) } else if
    !iM&&trOp&&mIdx?.isSome then { if !(← chkImpTrOp pe cE cI c) then { cs := pU cs (c,c,fe) } }; if
    let some imp := gIBc then { if !iM&&hIRc then { cs := pU cs (c,c,`ir_baked_override) }; if
    isCtorIdxImpl cE cC c imp ci&&!isInitM iI cE imp then { if cI==0&&(gM pe imp).isNone then { if
     let some ic := cC.find? imp then { locs := locs.push (imp,ic) } }; let irI? := fIR cE imp; if
     hIR imp irI? then { irs := irs.push (cI,cE,cC,imp) }; if (!impOvr.isEmpty&&nsHas impOvr imp)||
     (!hasIR imp irI?&&hLE imp) then { cs := pU cs (imp,imp,fe) } else if (gM cE imp).isSome&&
     irI?.isSome then { if !(← chkImpTrOp pe cE cI imp false) then { cs := pU cs (imp,imp,fe) } } };
    if !(isTrInitIB iI cE cC cfg c imp ci||isExtraImpl iI iS cE cC cfg c imp ci) then { ib := pU ib
    (c,imp) } }; if isExt&&!(al&&!ci.isUnsafe&&!isImp c&&iM&&(!op||isTrOp iI cE false c ci)) then {
    ext := pU ext c }; if csM.contains c||allC.contains c||cCS.contains c then { let csH := #[allC,
     cCS].foldl (init := (csM.find? c).elim #[] (#[·])) fun h m => (m[c]?.getD #[]).foldl (fun a p
     => if a.any (·.thmName==p.thmName) then a else a.push p) h; let idx n := if cI>0&&(cC.find?
     n).isNone then 0 else cI; for e in csH do { let (t,d) := (e.thmName,e.toDeclName); let (tI,dI)
     := (idx t,idx d); stk := pK vis (pK vis stk tI t) dI d; if !(al&&iM&&!isImp d&&isInitM iI (if
     tI==0 then pe else cE) t&&isInitM iI (if dI==0 then pe else cE) d) then { cs := pU cs (c,d,t) }
     } }; let (skP,ur) := (al&&isPartialPS (nsHas iI) (fun _ => mod?) c (nsHas iS),.str c
    "_unsafe_rec"); let uC? := cC.find? ur; let uP? := if cI==0 then uC? else peC.find? ur; if let
    some uci := (uC? <|> uP?) then { let du? := if let (.defnInfo dv,.defnInfo uv) := (ci,uci) then
     some (dv,uv) else none; let okU := uC?.isSome&&!(cI>0&&uP?.isSome&&((gM pe ur).isNone||gM pe ur
     !=gM pe c))&&((iM&&gM cE ur==mIdx?)||du?.any fun (dv,uv) => dv.safety==.safe&&uv.safety==
     .partial&&uv.hints==.opaque&&gM cE ur==mIdx?&&uv.levelParams==dv.levelParams&&uv.type==dv.type
     &&uv.all==dv.all.map (.str · "_unsafe_rec")&&!isExtern cE ur&&!isMarkedMeta cE ur&&(gIB cE
     ur).isNone&&(let v := uv.value; !v.hasFVar&&!v.hasMVar&&!v.hasLevelMVar&&!hasULP uv.levelParams
     v)&&((Elab.WF.eqnInfoExt.find? cE c).isSome||(Elab.Structural.eqnInfoExt.find? cE c).isSome));
    if !okU then { opq := if opq.contains c then opq else pU opq ur } else if !iM then { if let some
    (dv,uv) := du? then { urQ := urQ.push (cI,cE,c,dv,uv,skP) } } }; let p0 d s := pK vis s cI d;
    let sT := ci.type.foldConsts stk p0; stk := (ci.value? true).elim sT (·.foldConsts sT (if skP
    then (fun d s => if isPanicL d then s else pK vis s cI d) else p0)); stk := (if let .defnInfo v
    := ci then v.all else if let .recInfo v := ci then v.all else if let .ctorInfo v := ci then
    [v.induct] else if let .inductInfo v := ci then v.all++v.ctors else []).foldl (pK vis · cI) stk
  } }; let (axA,kE?) := (axs.toArray.qsort Name.lt,← chkDeclsK pe locs true); pure ((⟨axA,axA.filter
  (!(mirror% allowedStd3Axioms).contains ·),uns,ext,met,opq,mis,ib,← checkIRRoots cfg pe iI iP iOk
  iS ps cs irs,#[],#[],false,false,false,kE?⟩ : Std3Report),nI) }; return (← IO.ofExcept (←
  BaseIO.asTask (prio := .dedicated) do (go.toIO c1 { env := pe }).toBaseIO).get).1 }
private def mkReport (r : Std3Report) (fv : Array String) (hM hLM hLP : Bool) (kE? : Option String)
 := Id.run do { let (tc,tr) := (" in transitive closure"," declaration in transitive closure: ");
 let mut v := #[]; for (b,m) in #[(!fv.isEmpty,"local hypothesis / section variable (FVar): "++
 ", ".intercalate fv.toList),(hM,"unresolved expression metavariable (MVar)"),(hLM,
 "unresolved universe level metavariable (LevelMVar)"),(hLP,
 "unbound universe level parameter (Level.param)")] do { if b then { v := v.push m } }; for (xs,p)
 in #[(r.missingDecls,"unknown / unchecked constant: "),(r.disallowedAxioms,
 "disallowed axiom outside std3: "),(r.unsafeDecls,"unsafe"++tr),(r.metaDecls,"meta"++tr),
 (r.opaqueOrStubDecls,"partial / opaque / unexposed"++tr),(r.externDecls,"@[extern]"++tr)] do
 { v := xs.foldl (fun a x => a.push s!"{p}{x}") v }; v := r.implementedByDecls.foldl (fun a (c,i) =>
 a.push s!"@[implemented_by {i}] override{tc}: {c}") (r.csimpDecls.foldl (fun a (c,d,t) => a.push
 s!"@[csimp] override {c} -> {d} (via {t}){tc}") v); return ({ r with
  violations := kE?.elim v (v.push s!"kernel type-check failed: {·}"), fvarNames := fv,
  hasMVar := hM, hasLevelMVar := hLM, hasLevelParam := hLP, kernelError? := kE? }) }
private def trustRep? (e : Env) : CoreM (Option Std3Report) := do pure <| (if debug.skipKernelTC.get
 (← getOptions) then some "debug.skipKernelTC enabled" else if ![0,1024,1025].contains
 e.header.trustLevel then some "unexpected trustLevel" else none).map fun s =>
 { kernelError? := some s, violations := #[s!"kernel trust failed: {s}"] }
private def chkR l (r : Std3Report) := if r.isOk then pure () else failCore (r.formatErrors l)
private def auditExprCore (h : Expr) (e? : Option Expr) cfg vI := show MetaM _ from do { let (pe,iM)
 := ((← getEnv).setExporting false,instantiateMVars); if let some r ← trustRep? pe then { return (r,
 #[]) }; let (h,e?,lc) := (← iM h,← e?.mapM iM,← getLCtx); let eT? ← ((some <$> (inferType h >>=
 iM)) <|> pure none); let fv := #[some h,eT?,e?].foldl (init := #[]) fun a o => o.elim a fun x =>
 (collectFVars {} x).fvarIds.foldl (fun a f => pU a ((lc.find? f).elim s!"<fvar {f.name}>"
 (s!"{·.userName} ({f.name})"))) a; let (f,k) := (fun g => g h||eT?.any g||e?.any g,← getOptions);
 let (hM,hLM,hLP) := (f (·.hasMVar),f (·.hasLevelMVar),f (·.hasLevelParam)); let (kT?,kE?) ← (if
 fv.isEmpty&&!(hM||hLM||hLP) then chkKVO k pe h e? else pure (none,none)); let (sc,nI) ←
 (scanClosure (#[eT?,kT?,e?].foldl (·++·.elim #[] Expr.getUsedConstants) h.getUsedConstants) cfg
 vI); pure (mkReport sc fv hM hLM (hLP||kT?.any (·.hasLevelParam)) (kE? <|> sc.kernelError?),nI) }
def auditExprStd3 h (e? := none) (c : Std3Config := {}) := (·.1) <$> auditExprCore h e? c {}
def ensureStd3Closed h (c : Std3Config := {}) := do chkR "expression" (← auditExprStd3 h none c)
def ensureStd3ClosedOfType h e (c : Std3Config := {}) := do chkR "typed expression" (← auditExprStd3
 h (some e) c)
private initialize impCache : Mutex (Option (Nat × ImportStamp × Std3Config × VS)) ← Mutex.new none
private def updImp (k? : Option ImportStamp) (c : Std3Config) (a : Array (Nat × Name) := #[]) : IO
 (Nat × VS) := k?.elim (pure (0,{})) fun k => impCache.atomically do { let (g1,v0,chg) := (←
 get).elim (1,{},true) fun (g,k0,c0,v) => if k0==k&&c0==c then (g,v,false) else (g+1,{},true); let
 v1 := a.foldl (·.insert ·) v0; if chg||!a.isEmpty then { set (some (g1,k,c,v1)) }; pure (g1,v1) }
structure Std3Session where private mk ::
 private st : Std3Config × Option ImportStamp × Nat × HashSet (Nat × Name) := ({}, none, 0, {})
 deriving Inhabited
def ensureStd3ClosedOfTypeIn (s : Std3Session) (h e : Expr) (c : Std3Config := {}) : MetaM
 Std3Session := do { let k? ← importStamp? (← getEnv); let (g0,i0) ← updImp k? c; let (sc,st,sg,sv)
 := s.st; let s0 := if !k?.isSome||sc !=c||st !=k?||sv.isEmpty||sg==g0 then i0 else if i0.isEmpty
 then sv else if sv.size<i0.size then sv.fold (·.insert ·) i0 else i0.fold (·.insert ·) sv;
 let (r,a) ← auditExprCore h (some e) c s0; chkR "typed expression" r; let j? ← (if k?.isSome then
 do importStamp? (← getEnv) else pure none); pure ⟨(c,j?,← if j?.isSome then (if a.isEmpty&&j?==k?
 then pure (if s0.size==i0.size then g0 else 0,s0) else updImp j? c a) else pure (0,{}))⟩ }
private def auditDeclCore (d : Name) (c : Std3Config := {}) (vI : VS := {}) : CoreM (Std3Report ×
 Array (Nat × Name)) := do { let pe := (← getEnv).setExporting false; if let some r ← trustRep? pe
 then { return (r,#[]) }; ((cK pe).find? d).elim (pure ({ missingDecls := #[d], violations :=
 #[s!"unknown declaration: {d}"] },#[])) fun ci => do { let h (f : Expr → Bool) := f ci.type||
 (ci.value? true).any f; let (hF,hM,hL,hP) := (h (·.hasFVar),h (·.hasMVar),h (·.hasLevelMVar),h
 (hasULP ci.levelParams)); let kE? ← (if !(hF||hM||hL||hP)&&(gM pe d).isSome then chkDeclsK pe
 #[(d,ci)] false else pure none); let (sc,nI) ← scanClosure #[d] c vI; pure (mkReport sc (if hF
 then #["<fvar in declaration>"] else #[]) hM hL hP (kE? <|> sc.kernelError?),nI) } }
def auditDeclStd3 (d : Name) (c : Std3Config := {}) := (·.1) <$> auditDeclCore d c
def checkDeclStd3 (d : Name) (c : Std3Config := {}) : CoreM Unit := do { let e ← getEnv; let ik? ←
 (importStamp? e); let (r,a) ← auditDeclCore d c (← updImp ik? c).2; chkR s!"declaration `{d}`" r;
 if !a.isEmpty&&ik?.isSome then discard <| updImp (← importStamp? e) c a }

end
end LeanQbe.T.Native.Std3Guard
