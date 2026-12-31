module

public meta import Lean
public meta import Lean.Compiler.LCNF.ToImpureType
public meta import LeanQbe.T.Native.Std3GuardCInit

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

public section
open Lean (Name)
def allowedStd3Axioms:Array Name:=#[``propext,``Classical.choice,``Quot.sound]
def isPureInitStubModule (m:Name):Bool:=let p:=m.toString.startsWith;(#[`Init.Prelude,`Init.Core,
 `Init.WFComputable,`Init.WFExtrinsicFix]++#[`Basic,`Id,`Option,`Except,`State,`Reader].map (
 `Init.Control++·)).contains m||#["Init.Data.","Init.Grind.","Init.Control.Lawful"].any (p ·)
def isImpureInitDecl (c:Name):Bool:=#[`ShareCommon,`IO,`ST,`EIO,`BaseIO,`Task].contains c.getRoot||
 #[``dbgTrace,``dbgSleep,``panicCore,``dbgStackTrace,``dbgTraceVal,``dbgTraceIfShared,
 ``withIsExclusive,``withIsExclusiveUnsafe,``Lean.Order.fix].contains c
def isPanicLeaf (c:Name):Bool:=#[``panicCore,``panic,``panicWithPos,``panicWithPosWithDecl,
 ``String.Pos.sliceOrPanic,``String.Slice.Pos.sliceOrPanic].contains c
def isPartialPanicSiteName (iI:Name→Bool) (m?:Name→Option Name) (c:Name) (iS:=iI):Bool:=
 let pI:=((Name.mkSimple "_private"++`Init.Prelude).num 0)
 let mHs:=#[`assembleParts,`extractImported,`extractMainModule,`extractMacroScopesAux].foldl
  (fun a n=>let x:=pI++`Lean++n;a.push x |>.push (.str x "_f")) #[]
 if c==`Kraken.unresolvedLabel then m? c==some `Kraken.Layout else if
 (#[``List.get!Internal,.str ``List.get!Internal "_f",``outOfBounds,``String.Pos.sliceOrPanic,
 ``String.Slice.Pos.sliceOrPanic]++mHs).contains c then (m? c).any iI
 else let s:=if let .str p s:=c then if s=="_f"||s=="_sunfold" then (if let .str _ q:=p then q else
 s) else s else "";(s.endsWith "!"||s.endsWith "!ₘ")&&(m? c).any fun m=>
 let p:=m.toString.startsWith;(iS m&&(p "Std.Data."||p "Std.Internal.List."))||
 (iI m&&(m==`Init.GetElem||p "Init.Data."))
def isTrustedMetaName (m?:Name→Option Name) (r u s:Bool) (c:Name):Bool:=!r&&!u&&((s&&(if let .str _
 t:=c then t=="_autoParam"||t.startsWith "_auto_" else false))||(#[`gimmickId,`gimmick,
 `gimmickInv].contains c&&m? c==some `Kraken.Tactics))
def isTrustedOpaqueName (iI:Name→Bool) (m?:Name→Option Name) (wf uR ext:Bool) (
 c:Name):Bool:=let (p,w,it):=(fun m d=>((Name.mkSimple "_private"++m).num 0)++d,
 `Init.WFExtrinsicFix,`Init.Data.Iterators.Basic);(wf&&!ext&&m? c==some w&&iI w&&#[p w
 `WellFounded.opaqueFix,p w `WellFounded.opaqueFix₂,``WellFounded.opaqueFix₃].contains c)||(!uR&&
 if !ext then (c==`Kraken.unresolvedLabel&&m? c==some `Kraken.Layout)||(c==``Lean.opaqueId&&(m?
 c).any iI)||(c==p it `Std.Internal.idOpaque&&m? c==some it&&iI it) else (m? c).any fun m=>iI m&&((
 m==`Init.Prelude&& #[``mixHash,``mixHash32,``String.hash,``System.Platform.getNumBits].contains
 c)||(m==`Init.Data.ByteArray.Basic&&c==``ByteArray.hash)||(m==`Init.Data.String.Bootstrap&&#[
 `String.Internal,`Substring.Raw.Internal,`String.Pos.Raw.Internal].contains (if let .str p _:=c
 then p else if let .num p _:=c then p else .anonymous))))
def classifySpecialImpl (iI:Name→Bool) (m?:Name→Option Name) (c j:Name):UInt8:=let (p,w,l,b):=(fun m
 d=>((Name.mkSimple "_private"++m).num 0)++d,`Init.WFExtrinsicFix,`Init.Data.List.Attach,
 `Std.Tactic.BVDecide);let bm:=b++`Bitblast.BVExpr.Basic;let q m:=(m? c==some m&&m? j==some m);
 if c==``List.attachWith&&j==p l `List.attachWithImpl&&iI l&&q l then 1 else if iI w&&q w&&#[(
 ``WellFounded.extrinsicFix,p w `WellFounded.opaqueFix),(``WellFounded.extrinsicFix₂,p w
 `WellFounded.opaqueFix₂),(``WellFounded.extrinsicFix₃,``WellFounded.opaqueFix₃)].contains (c,j)
 then 2 else if q bm&&(((#[`var,`const,`extract,`bin,`un,`append,`replicate,`shiftLeft,`shiftRight,
 `casesOn,`arithShiftRight,`hashCode].map (b++`BVExpr++·)++#[`literal,`const,`not,`gate,`ite,
 `casesOn,`hashCode].map (b++`BVLogicalExpr++·)).contains c&&j==.str c "_override")||#[`BVExpr,
 `BVLogicalExpr].any fun t=>c==p bm (b++t++`withPtrEq)&&j==p bm (b++t++`withPtrEqUnsafe)) then 3
 else if j==.str c "_override"&&((q `Lean.Expr&&(#[`bvar,`fvar,`mvar,`sort,`const,`app,`lam,
 `forallE,`letE,`lit,`mdata,`proj].map (`Lean.Expr++·)).contains c)||(q `Lean.Level&&(#[`zero,`succ,
 `max,`imax,`param,`mvar].map (`Lean.Level++·)).contains c)||(q `Init.Prelude&&
 #[`Lean.Name.str,`Lean.Name.num].contains c)) then 4 else 0
def isImpureDeadSysDecl (m c : Name) : Bool :=
  #[`ShareCommon, `IO, `ST, `EIO, `BaseIO, `Task].contains c.getRoot || m == `Init.Util ||
  #[``dbgTrace, ``dbgSleep, ``panicCore, ``panic, ``panicWithPos, ``panicWithPosWithDecl,
    ``String.Pos.sliceOrPanic, ``String.Slice.Pos.sliceOrPanic, ``dbgStackTrace, ``dbgTraceVal,
    ``dbgTraceIfShared, ``withIsExclusive, ``withIsExclusiveUnsafe, ``Lean.Order.fix,
    ``unsafeBaseIO, ``unsafeIO, ``unsafeCast, ``unsafeEIO, `unsafeST, ``ptrAddrUnsafe,
    ``withPtrAddr, ``withPtrEq, ``withPtrEqDecEq, ``timeit, ``allocprof].contains c ||
  (c.toString.splitOn "dbgTrace").length > 1 || c.toString.startsWith "Lean.profileit" ||
  m.getRoot == `Lake ||
  (m.getRoot == `Init && m.toString.startsWith "Init.System." &&
    m != `Init.System.FilePath && m != `Init.System.Platform) ||
  (m.getRoot == `Std && !(m == `Std || m.toString.startsWith "Std.Data." ||
    m.toString.startsWith "Std.Classes." || m.toString.startsWith "Std.Internal.List." ||
    m.toString.startsWith "Std.Sat." || m.toString.startsWith "Std.Tactic.")) ||
  (m.getRoot == `Lean && !(#[`Lean.Expr, `Lean.Level, `Lean.ToExpr, `Lean.ToLevel, `Lean.Syntax,
    `Lean.Data.Name, `Lean.Data.Format, `Lean.Data.Json, `Lean.Data.KVMap, `Lean.Data.Position,
    `Lean.Data.LBool, `Lean.Data.Trie, `Lean.Data.PersistentHashMap, `Lean.Data.PersistentHashSet,
    `Lean.Data.PersistentArray, `Lean.Data.HashMap, `Lean.Data.HashSet, `Lean.Data.RBMap,
    `Lean.Data.RBTree, `Lean.Data.OpenDecl, `Lean.Data.SMap].contains m ||
    m.toString.startsWith "Lean.Data.Json."))
def isBadDeadSysTypeConst (d : Name) : Bool :=
  #[`IO, `EIO, `BaseIO, `EST, `EStateM, `ST, `Task, `ShareCommon].contains d.getRoot ||
  (d.getRoot == `System && d != `System.FilePath && !d.toString.startsWith "System.FilePath." &&
    !d.toString.startsWith "System.Platform.") ||
  #[``MonadLiftT, ``MonadLift, `MonadIO, `LiftIO, `Lean.MonadTrace, `Lean.Dynlib,
    `Lean.Core.CoreM, `Lean.Meta.MetaM, `Lean.MacroM, `Lean.Frontend.FrontendM,
    `Lean.Server.ServerM, `Lean.Elab.Term.TermElabM, `Lean.Elab.Command.CommandElabM,
    `Lean.Elab.Tactic.TacticM].contains d ||
  #["Std.Internal.UV.", "Std.Net.", "Std.Sync.", "Std.Http.", "Std.Async.", "Std.Time."].any
    (d.toString.startsWith ·)
end
public meta section
open Lean Meta Std Compiler
structure Std3Config where allowInitRuntime : Bool := true deriving Repr, BEq, Inhabited
structure Std3Report where
 (axioms disallowedAxioms unsafeDecls externDecls metaDecls opaqueOrStubDecls missingDecls:Array
 Name:=#[]) (implementedByDecls:Array (Name×Name):=#[]) (csimpDecls:Array (Name×Name×Name):=#[]) (
 fvarNames violations:Array String:=#[]) (hasMVar hasLevelMVar hasLevelParam:Bool:=false) (
 kernelError?:Option String:=none) deriving Repr,Inhabited
def Std3Report.isOk (r:Std3Report):Bool:=r.violations.isEmpty
def Std3Report.formatErrors (l:String) (r:Std3Report):String:=r.violations.foldl (
 init:=s!"std3 guard failed for {l} ({r.violations.size} violation(s)):") (·++"\n  - "++·)
abbrev ImportStamp:=Name×Array Name×Nat×List System.FilePath×Nat
end
meta section
open Lean Meta Std Compiler
open LCNF (CompilerM PassManager withPhase Purity SimpleGroundExpr getSimpleGroundExpr impureExt)
local elab "mirror% " i:ident:term=>do if let some v:=(((← getEnv).setExporting false).find? (
 `LeanQbe.T.Native.Std3Guard++i.getId)).bind (·.value?) then pure v else throw (.error i "mirror%")
deriving instance BEq for NoConfusionInfo,ProjectionFunctionInfo,CSimp.Entry,IR.Param,IR.DeclInfo,
 IR.Decl,ScopedEnvExtension.Entry,LCNF.Simp.ConstantFold.FolderOleanEntry
abbrev E:=Environment abbrev N:=Name abbrev A:=Array abbrev O:=Option abbrev B:=Bool abbrev X:=Expr
abbrev P:=PersistentEnvExtension abbrev C:=CSimp.Entry abbrev F:=IR.FnBody abbrev D:=IR.Decl
abbrev K:=Kernel.Environment abbrev NS:=HashSet N abbrev H:=HashMap abbrev I:=ConstantInfo
abbrev FV:=HashSet FVarId abbrev Q:=IR.Param abbrev S:=String abbrev Z:=Nat abbrev V:=FVarId
abbrev CM:=CoreM abbrev MM:=MetaM abbrev V2:=HashSet (Z×N) abbrev LD:=LCNF.Decl abbrev LC:=LCNF.Code
abbrev PS:=A (Z×E×H N (A C)×NS×O N) abbrev zB:=LCNF.baseExt abbrev zM:=LCNF.monoExt
abbrev zS:=LCNF.impureSigExt abbrev fIR:=IR.findEnvDecl abbrev iR0:=@Id.run abbrev F0:=false
abbrev T0:=true abbrev pr:=@pure abbrev oK:=Environment.ofKernelEnv abbrev uN0:=privateToUserName
abbrev zF:=LCNF.UnreachableBranches.functionSummariesExt abbrev I0:=@cond abbrev aR0:=Array.range
def zI:=mirror% isImpureInitDecl def N0 {α}:O α:=none def S0 {α} (x:α):O α:=some x def eN:NS:={}
def pF {m} [Pure m]:m B:=pure false def pT {m} [Pure m]:m B:=pure true def eV:FV:={}
def pN {m α} [Pure m]:m (O α):=pure none def cM (e:X):=e.consumeMData
def isUP (u:I):=u.isUnsafe||(u matches .defnInfo {safety:=.partial,.. })
def aF (e:X):=((e.getAppFn).consumeMData,e.getAppArgs)
def kQ (e:E) l a b:=(Kernel.isDefEq e l a b).toOption==S0 T0
@[noinline] def fCr {α} (m:S):CM α:=do throw<|.error (← getRef) m
@[noinline] def sH (s:NS) (n:N):B:=s.contains n @[noinline] def sI (s:NS) (n:N):NS:=s.insert n
def gD e (x:LCNF.DeclExt .pure):=LCNF.getDeclCore? e x def gB:=getImplementedBy? def rL:=List.range
def gM (e:E):=e.getModuleIdxFor? def cK (e:E):=e.checked.get def gK:=getOriginalConstKind?
def gSt {α} [Inhabited α] (x:EnvExtension α):=x.getState (asyncMode:=.sync)
def sSt {α} (x:EnvExtension α):=x.setState (asyncMode:=.sync) (log:=.unlogged)
def gIE {α β σ} [Inhabited σ] (x:P α β σ) (e:E):A (A α):=(gSt x.toEnvExtension e).importedEntries
def mN (e:E):=e.header.moduleNames def oS {α} (o:O α):=o.isSome def oN {α} (o:O α):=o.isNone
def wM {m α} [Monad m] [MonadEnv m] [MonadFinally m] (a:m α):=withoutModifyingEnv a
def iMM0:=isMarkedMeta def iSC:=isSparseCasesOn def iEx:=isExtern def kD:=Kernel.isDefEq
def pX:=privatePrefix? def mN0:=mkAppN abbrev mC:=@mkConst def iT:=inferType def lR:=@CompilerM.run
def wT {m α} [MonadControlT MM m] [Monad m]:=withTransparency (n:=m) (α:=α)
def fT {m α} [MonadControlT MM m] [Monad m]:=forallTelescope (n:=m) (α:=α)
def lBT {m α} [MonadControlT MM m] [Monad m]:=lambdaBoundedTelescope (n:=m) (α:=α)
def fBT {m α} [MonadControlT MM m] [Monad m]:=forallBoundedTelescope (n:=m) (α:=α)
def wLD {m α} [MonadControlT MM m] [Monad m]:=withLocalDecl (n:=m) (α:=α)
def lT {m α} [MonadControlT MM m] [Monad m]:=lambdaTelescope (n:=m) (α:=α)
def wLD0 {m α} [MonadControlT MM m] [Monad m]:=withLocalDeclD (n:=m) (α:=α)
def cN (x:X):=x.constName? def gA (x:X):=x.getAppArgs def gF (x:X):=x.getAppFn
def fV (x:X):=x.fvarId! def i1 (b x:X):=b.instantiate1 x def iLP (e:X):=e.instantiateLevelParams
def fC {α} (e:X):=e.foldConsts (α:=α) def vT (u:I):=u.value? true def eF (e:E):=e.find?
def kF (e:K):=e.find? def aE {α} (a:A α):=a.isEmpty def aH {α} [BEq α] (a:A α) (x:α):=a.contains x
def mO (e:E) c:=(gM e c).bind ((mN e)[·]?) def mH (s:NS) (e:E) c:=(mO e c).any (sH s)
def pU {α:Type} [BEq α] (a:A α) (x:α):=if a.contains x then a else a.push x
def gE {m} [MonadEnv m]:=getEnv (m:=m) def gL {m} [MonadLCtx m]:=getLCtx (m:=m)
def sW (s p:S):=s.startsWith p def pL:Z→X→O X | 0,e=>S0 e | k+1,.lam _ _ b _=>pL k b | _,_=>N0
def cR l (r:Std3Report):=if r.isOk then pr () else fCr (r.formatErrors l)
abbrev SumVal := LCNF.UnreachableBranches.Value
partial def sumLeE : SumVal → SumVal → B
  | _, .top | .bot, _ => T0
  | .ctor c1 a1, .ctor c2 a2 => c1 == c2 && a1.size == a2.size &&
      (rL a1.size).all fun i => sumLeE a1[i]! a2[i]!
  | .choice vs1, v2 => vs1.all (sumLeE · v2)
  | v1, .choice vs2 => vs2.any (sumLeE v1 ·)
  | _, _ => F0
partial def wfSumVal : SumVal → B
  | .bot | .top => T0
  | .ctor _ as => as.all wfSumVal
  | .choice vs =>
    vs.length >= 2 &&
    let rec go (sn : NS) : List SumVal → B
      | [] => T0
      | .ctor c as :: rs => !sH sn c && as.all wfSumVal && go (sI sn c) rs
      | _ :: _ => F0
    go eN vs
initialize bCa:Mutex (O (ImportStamp×NS×NS×NS×NS×NS×S×O N×O E))←Mutex.new N0
initialize iCa:Mutex (O (Z×ImportStamp×Std3Config×V2))←Mutex.new N0
initialize scOkCa:Mutex (H (SearchPath×N×A N×A Z) NS)←Mutex.new {}
def pTk {α} (pe:E) (nw:Nat) (f:Nat→CoreM α):=show CoreM _ from do {if nw<=1 then {return #[← f 0]};
 let c:={(← readThe Core.Context) with maxHeartbeats:=0};(← (Array.range nw).mapM fun k=>
 BaseIO.asTask (prio:=.dedicated) do ((f k).toIO c {env:=pe}).toBaseIO).mapM fun t=> Except.casesOn
 t.get (fCr ∘ toString) fun x=>pure x.1}
def aCS (m:H N (A C)) (en:ScopedEnvExtension.Entry C):=let e:=(if let .global x:=en then x else
 if let .scoped _ x:=en then x else unreachable!);let a:=(m[e.fromDeclName]?.getD #[]);if a.any (
 ·.thmName==e.thmName) then m else m.insert e.fromDeclName (a.push e)
def aSd (sp:SearchPath) (p:S) (s0:NS) (e:E):IO (NS×NS):=do {let (ms,mds,sp'):=((mN e),
 e.header.moduleData,sp++[System.FilePath.mk p]);let mut (s,sr):=(s0,eN);for m in ms do {
 let t:=m.toString;let isN:=!sH s m&&(t.startsWith "Std.Data."||t.startsWith "Std.Internal.List."||
 m==`Std.Tactic.BVDecide.Bitblast.BVExpr.Basic);let isR:=#[`Init,`Std,`Lean,`Lake].contains
 m.getRoot;if isN||isR then {if let some f←sp'.findWithExt "olean" m then {if←(try ((
 ·.toString.startsWith p)<$>IO.FS.realPath f) catch _=>pF) then {if isN then {s:=sI s m};if isR then
 {sr:=sI sr m} } } } };let mut chg:=T0;while chg do {chg:=F0;for h : i in [ :ms.size] do {let m:=ms[
 i];if sH sr m&&!(mds[i]?.any (·.imports.all fun d=>sH sr d.module)) then {sr:=sr.erase m;
 chg:=T0} } };pr (s,sr)}
def tIM (m:N):B:=iR0 do {let (q,f):=(`LeanQbe.T,`LeanQbe.T.Logic);let h p (xs:A N):=xs.any (p++·==
 m);pr (h `Kraken #[`Attribute,`ForLean,`SyntaxAffixed,`Tactics]||h (q++`Native) #[`Std3GuardElab,
 `ExecConfigElab,`Qbe3WpElab,`QbePhoasJitBridgeElab,`Std3GuardC,`Std3GuardCInit]||
 h (f++`FrameCalc) #[`C0Stepper,`C0StepperCore,
 `C0StepperFcallTactics,`C0StepperTactics,`FastProp,`HeadCore,`Heap,`KStep,`Registry,`Repack,`Rules,
 `SessionTactics,`Tactic,`WnfAttr,`WnfTacticsCore,`Std.Addr,`Std.AddrCanon,`Std.BytesAttr,`Std.C0,
 `Std.List]||
 h (f++`FrameCalcExt) #[`MonoPool,`SimpRecipeTactics,`StateLensSyntax,`StateLensTactics]||h f #[
 `BvBitTactics,`C0GrindTactics,`C0StepAttr,`LimbGrindSyntax,`LimbGrindTactics,`Rep.FrameCalcTactics,
 `Rep.RepSimpAttr]||h (q++`Examples.Flint.Proofs) #[`CaHeap,`CaTailKit,`FrameCalcKit,`QqbarHeap,
 `QqbarRootsHeap]||h `BvDecideQbe #[`AriscaRunExec,`BvSolveRunExec,`CecFFI,`FFI,`Prover]||h q #[
 `IselStepAttr,`StepSimpAttr,`Bootstrap0.Codec0Kit,`FastInterp.AttestBridge,`Frontend.C0.Elab,
 `Frontend.C0.Cpp.RodataElab,`Examples.Cpc.Rare.Tactics,
 `Examples.Kissat.Proofs.Lib.ArrSetAutoSyntax,`Examples.Kissat.Proofs.Lib.ArrSetAutoTactics,
 `Examples.Kissat.Proofs.Lib.ArrSetSimpAttr,`Examples.Kissat.Proofs.Lib.ProofPreludeSyntax,
 `Examples.NumOpt.Proofs.Tactics,`Examples.NumOpt.Src.HeaderElab,
 `Examples.Quartz.Bao1x.Arch.QuartzSimpAttr,
 `Examples.Quartz.Elab.QuartzTermSyntax]||aH #[`LeanQbe.Bedrock2.Notation,`LeanQbeAttest,
 `BvDecideQbePlugin,`LeanQbeTest.T.FrameCalc.LetStepper,`Bao1xNetlist.JitCecCore,
 `Bao1xBioNetlist.BioModuleCec,`Examples.NativeCec.FastBvMiter,`SundanceTactic.Derive,
 `SundanceTactic.Preprocess,`SundanceTactic.Solve,`SundanceTactic.Tactic] m)}
def oPk (m : N) (p? : O S) : B := p?.all fun p =>
  let r := m.getRoot
  (p == "LeanQbe" && (aH #[`LeanQbe, `Kraken, `LeanQbeAmd64, `LeanQbeArm64, `LeanQbeCore,
    `LeanQbeBootstrap0, `LeanQbeBedrock2, `LeanQbeClaimsCore, `LeanQbeClaimsX64,
    `LeanQbeClaimsArm64, `KrakenAArch64, `KrakenRISCV, `LeanQbeXed, `Claims, `Att2Intel,
    `Bedrock2C, `KrakenTest] r || sW m.toString "LeanQbeTest.T.")) ||
  (p == "tier1" && aH #[`Tier1, `Tier1Test, `Tier1HostX64Test, `Tier1HostArm64Test, `Bao1xNetlist,
    `Bao1xBioNetlist, `Bao1xOssBusNetlist, `TinySilicon, `SundanceTactic, `Examples] r) ||
  (p == "leanqbe_native" && m == `LeanQbeNative) ||
  (p == "leanqbe_attest" && aH #[`LeanQbeAttest, `AttestToy, `AttestCommon, `AttestTest,
    `AttestPinX64Test, `AttestPinArm64Test, `AttestInterpTest, `AttestInterpX64Test,
    `AttestInterpArm64Test, `AttestGrindDirectTest] m) ||
  (p == "bv_decide_qbe" && aH #[`BvDecideQbe, `BvDecideQbePlugin] r) ||
  (p == "wordloop" && aH #[`WordLoop, `WordLoopExec, `WordLoopAxioms, `WordLoopCollatz,
    `WordLoopMemBase, `WordLoopMem, `WordLoopMemDemo] r)
def iA (e:E) m:=(e.getModuleIdx? m).any fun i=>e.header.modules[i]?.any (·.importAll)
abbrev PC:=SearchPath×B×A Import×Z×B×NS×O (ImportState×O (E×H N
 (A C)))×A (ImportState×A Import×B×Z×E×H N (A C)×NS× O N)
initialize irOkCa:Mutex (O (SearchPath×B×A Import×E))←Mutex.new N0
initialize pImOkCa:Mutex (H (N×A Import) (H N (LD .impure×D×B)))←Mutex.new {}
initialize pCa:Mutex PC←Mutex.new ([],F0,#[],0,F0,{},N0,#[])
def sPr (pe:E):AtomicT PC IO PC:=do {let mut sp←searchPathRef.get;if sp.isEmpty then {initSearchPath
 (←findSysroot);sp←searchPathRef.get};let (cSp,cM,cI,g,_,_,_,bk)←get;if cSp !=sp||cM !=
 pe.header.isModule||cI !=pe.header.imports then {set ((sp,pe.header.isModule,pe.header.imports,g+
 I0 bk.isEmpty 0 1,F0,{},N0,#[]):PC)};get}
def getD (pe:E):=pCa.atomically do {let (sp,cM,cI,g,noP,bad,dSt,bk) ← (sPr pe);if let some r:= dSt
 then {return (sp,g,r,bk)};let lv:=if cM then OLeanLevel.exported else .private;let r←try {let (de,
 st)←(withImporting do {let (_,st)←(importModulesCore cI lv).run default;pr (←finalizeImport st cI
 {} 0 F0 F0 lv,st)});let dCs:=(mN de).size.fold (init:={}) fun i _ m=>(
 CSimp.ext.ext.getModuleEntries de i).foldl aCS m;pr (st,some (de,dCs))} catch _=>{pr (default,N0)};
 set (sp,cM,cI,g,noP,bad,S0 r,bk);pr (sp,g,r,bk)}
def rO (e:K):N→N
 | n@(.str p _) | n@(.num p _)=>if oS (e.find? n) then n else rO e p | n=>n
def atT (n:N):N:=(let rec go:N→List (Sum S Z)→O N
 | .str _ "_at_",a=>S0 (a.foldl (init:=.anonymous) fun r=>(·.elim (.str r) (.num r)))
 | .str p s,a=>go p (.inl s::a) | .num p k,a=>go p (.inr k::a) | _,_=>N0;go n []).getD n
def cAx (a:N):N→B
 | .str p z=>(p==a&&(z.startsWith "_"||z.startsWith "spec_"))||cAx a p
 | .num p _=>p==a||cAx a p | _=>F0
def pM:N→O N
 | .str p s=>if p==privateHeader then S0 (.mkSimple s) else (pM p).map (.str · s) | _=>N0
def chkSG (pe : E) (n0 : N) : O N :=
  if (getSimpleGroundExpr pe n0).isNone then N0 else Id.run do
    let mut (stk, sn) : A N × NS := (#[n0], eN)
    while !aE stk do
      let x := stk.back!; stk := stk.pop
      if sH sn x then continue
      sn := sI sn x
      if let some g := getSimpleGroundExpr pe x then
        if oS (gM pe x) then return S0 x
        match g with
        | .ctor _ oa _ _ | .pap _ oa | .array oa =>
          for y in oa do match y with
            | .rawReference _ => return S0 x
            | .reference r => if !sH sn r then stk := stk.push r
            | _ => pure ()
        | .reference r => if !sH sn r then stk := stk.push r
        | .nameMkStr xs => for (r, _) in xs do if !sH sn r then stk := stk.push r
        | _ => pure ()
    return N0
partial def serIRT : IR.IRType → S
  | .float => "f" | .uint8 => "u8" | .uint16 => "u16" | .uint32 => "u32" | .uint64 => "u64"
  | .usize => "us" | .erased => "e" | .object => "o" | .tobject => "to" | .float32 => "f32"
  | .tagged => "tg" | .void => "v" | .struct n ts => s!"S({n},{ts.toList.map serIRT})"
  | .union n ts => s!"U({n},{ts.toList.map serIRT})"
def serIRA : IR.Arg → S | .var x => s!"v{x.idx}" | .erased => "E"
def serIRC (c : IR.CtorInfo) : S := s!"C({c.name},{c.cidx},{c.size},{c.usize},{c.ssize})"
def serIRE : IR.Expr → S
  | .ctor i ys => s!"ct({serIRC i},{ys.toList.map serIRA})" | .reset n x => s!"rs({n},{x.idx})"
  | .reuse x i u ys => s!"ru({x.idx},{serIRC i},{u},{ys.toList.map serIRA})"
  | .proj i x => s!"p({i},{x.idx})" | .uproj i x => s!"up({i},{x.idx})"
  | .sproj n o x => s!"sp({n},{o},{x.idx})" | .fap c ys => s!"fa({c},{ys.toList.map serIRA})"
  | .pap c ys => s!"pa({c},{ys.toList.map serIRA})"
  | .ap x ys => s!"ap({x.idx},{ys.toList.map serIRA})"
  | .box t x => s!"bx({serIRT t},{x.idx})" | .unbox x => s!"ub({x.idx})"
  | .lit (.num n) => s!"N{n}" | .lit (.str s) => s!"S{repr s}" | .isShared x => s!"sh({x.idx})"
def serIRP (p : Q) : S := s!"P({p.x.idx},{p.borrow},{serIRT p.ty})"
partial def serIRB : F → S
  | .vdecl x t e k => s!"vd({x.idx},{serIRT t},{serIRE e});{serIRB k}"
  | .jdecl j xs v k => s!"jd({j.idx},{xs.toList.map serIRP},{serIRB v});{serIRB k}"
  | .set x i y k => s!"s({x.idx},{i},{serIRA y});{serIRB k}"
  | .setTag x i k => s!"st({x.idx},{i});{serIRB k}"
  | .uset x i y k => s!"us({x.idx},{i},{y.idx});{serIRB k}"
  | .sset x i o y t k => s!"ss({x.idx},{i},{o},{y.idx},{serIRT t});{serIRB k}"
  | .inc x n c p k => s!"in({x.idx},{n},{c},{p});{serIRB k}"
  | .dec x n c p k => s!"de({x.idx},{n},{c},{p});{serIRB k}"
  | .del x k => s!"dl({x.idx});{serIRB k}" | .ret x => s!"r({serIRA x})"
  | .case n x t cs => s!"cs({n},{x.idx},{serIRT t},{cs.toList.map serIRAlt})"
  | .jmp j ys => s!"j({j.idx},{ys.toList.map serIRA})" | .unreachable => "U"
where serIRAlt : IR.Alt → S
  | .ctor i b => s!"ca({serIRC i},{serIRB b})" | .default b => s!"da({serIRB b})"
def serExtE : ExternEntry → S
  | .adhoc b => s!"a({b})" | .inline b p => s!"i({b},{repr p})"
  | .standard b f => s!"s({b},{repr f})" | .opaque => "o"
def serIRD : D → S
  | .fdecl f xs t b info =>
    s!"F({f},{xs.toList.map serIRP},{serIRT t},{serIRB b},{info.maxVar},{info.maxJp})"
  | .extern f xs t e =>
    s!"X({f},{xs.toList.map serIRP},{serIRT t},{e.entries.map serExtE})"
def irArrPtrEq (a b : A D) : B :=
  withPtrEq a b (fun _ => a.map serIRD == b.map serIRD) (fun h => h ▸ beq_self_eq_true _)
def irDeclPtrEq (a b : D) : B :=
  withPtrEq a b (fun _ => serIRD a == serIRD b) (fun h => h ▸ beq_self_eq_true _)
def impDeclPtrEq (a b : LD .impure) : B :=
  withPtrEq a b (fun _ => (a == b) || !(a == a))
    (fun h => h ▸ Bool.or_not_self (a == a))
private def peelAllLamsE : X → Z × X
  | .lam _ _ b _ => let (k, r) := peelAllLamsE b; (k + 1, r)
  | e => (0, e)
private def peelForallsE : Z → X → O (A X × X)
  | 0, e => S0 (#[], e)
  | k + 1, .forallE _ d b _ => (peelForallsE k b).map fun (ds, r) => (#[d] ++ ds, r)
  | _, _ => N0
private def isEqHEqE (e : X) : B :=
  let fn := e.getAppFn; let n := e.getAppNumArgs
  (fn.isConstOf ``Eq && n == 3) || (fn.isConstOf ``HEq && n == 4)
private def gNC := Std3GuardCEmit.isGenuineNoConfE
def gSP (e : E) (ce : K) (n : N) : B := iR0 do
  let some (.defnInfo v) := kF ce n | return F0
  if v.safety != .safe || iEx e n || oS (gB e n) then return F0
  match Meta.getSparseCasesOnInfoCore e n with
  | some si =>
    let some (.inductInfo iv) := kF ce si.indName | return F0
    if iv.isUnsafe then return F0
    let some (.defnInfo cv) := kF ce (mkCasesOnName si.indName) | return F0
    let some (.recInfo recV) := kF ce (mkRecName si.indName) | return F0
    let ctors := si.insterestingCtors
    if v.levelParams != cv.levelParams || ctors.isEmpty || ctors.size >= iv.numCtors then
      return F0
    let mut sn : NS := eN
    for c in ctors do
      if sH sn c || !iv.ctors.contains c then return F0
      sn := sI sn c
    let expMaj := iv.numParams + 1 + iv.numIndices
    let expAr := expMaj + 1 + ctors.size + 1
    if si.majorPos != expMaj || si.arity != expAr then return F0
    let lv :: us := v.levelParams.map Level.param | return F0
    let some (ds, r) := peelForallsE expAr v.type | return F0
    let mIdxInR := expAr - 1 - iv.numParams
    let rAs := r.getAppArgs
    if r.getAppFn != .bvar mIdxInR || rAs.size != iv.numIndices + 1 then return F0
    for j in [:iv.numIndices + 1] do
      if rAs[j]! != .bvar (expAr - 1 - (iv.numParams + 1 + j)) then return F0
    if ds[expMaj]!.getAppFn != .const si.indName us then return F0
    for idx in [:ctors.size] do
      let some (.ctorInfo ctorV) := kF ce ctors[idx]! | return F0
      let some (_, mr) := peelForallsE ctorV.numFields ds[expMaj + 1 + idx]! | return F0
      let mShift := (expMaj + 1 + idx) - 1 - iv.numParams + ctorV.numFields
      if mr.getAppFn != .bvar mShift || mr.getAppNumArgs != iv.numIndices + 1 then return F0
      let cApp := mr.getAppArgs.back!
      let cAppAs := cApp.getAppArgs
      if cApp.getAppFn != .const ctors[idx]! us ||
         cAppAs.size != iv.numParams + ctorV.numFields then return F0
      for f in [:ctorV.numFields] do
        if cAppAs[iv.numParams + f]! != .bvar (ctorV.numFields - 1 - f) then return F0
    let some (eDs, eR) := peelForallsE 1 ds[expAr - 1]! | return F0
    let eMShift := (expAr - 1) - 1 - iv.numParams + 1
    if !eDs[0]!.getAppFn.isConstOf ``Nat.hasNotBit || eR.getAppFn != .bvar eMShift ||
       eR.getAppNumArgs != iv.numIndices + 1 then return F0
    let some body := pL (expAr - 1) v.value | return F0
    let bAs := body.getAppArgs
    let recBase := iv.numParams + recV.numMotives
    let minorOff := (iv.all.takeWhile (· != si.indName)).foldl (init := 0) fun s a =>
      s + match kF ce a with | some (.inductInfo ivA) => ivA.numCtors | _ => 0
    if body.getAppFn != .const (mkRecName si.indName) (lv :: us) ||
       bAs.size != recBase + recV.numMinors + iv.numIndices + 1 then return F0
    if bAs.back! != .bvar ctors.size then return F0
    for cidx in [:iv.numCtors] do
      let c := iv.ctors[cidx]!
      let some (.ctorInfo ctorV) := kF ce c | return F0
      let (nLams, ab) := peelAllLamsE bAs[recBase + minorOff + cidx]!
      if nLams < ctorV.numFields + 1 then return F0
      match ctors.idxOf? c with
      | some mIdx =>
        let expFn := Expr.bvar (ctors.size - 1 - mIdx + nLams)
        let abAs := ab.getAppArgs
        if ab.getAppFn != expFn || abAs.size != ctorV.numFields then return F0
        for f in [:ctorV.numFields] do
          if abAs[f]! != .bvar (nLams - 1 - f) then return F0
      | none =>
        if ab.getAppFn != .bvar 0 || ab.getAppNumArgs != 1 then return F0
    return T0
  | none =>
    let .str ct "elim" := n | return F0
    let nMod := gM e n
    let some (.ctorInfo cv) := kF ce ct | return F0
    let some (.inductInfo iv) := kF ce cv.induct | return F0
    if iv.isUnsafe || iv.numCtors <= 1 || gM e ct != nMod || gM e cv.induct != nMod then return F0
    let some (.defnInfo casV) := kF ce (mkCasesOnName cv.induct) | return F0
    if v.levelParams != casV.levelParams then return F0
    let lv :: us := v.levelParams.map Level.param | return F0
    let ar := iv.numParams + 1 + iv.numIndices + 1 + 1 + 1
    let some (ds, r) := peelForallsE ar v.type | return F0
    let some body := pL ar v.value | return F0
    let mIdxInR := ar - 1 - iv.numParams
    if r.getAppFn != .bvar mIdxInR || r.getAppNumArgs != iv.numIndices + 1 then return F0
    let hTy := ds[ar - 2]!
    if !hTy.getAppFn.isConstOf ``Eq || hTy.getAppNumArgs != 3 then return F0
    let hAs := hTy.getAppArgs
    if hAs[1]!.getAppFn != .const (cv.induct.str "ctorIdx") us ||
       hAs[2]! != .lit (.natVal cv.cidx) then return F0
    let some (_, mr) := peelForallsE cv.numFields ds[ar - 1]! | return F0
    if mr.getAppFn != .bvar ((ar - 1) - 1 - iv.numParams + cv.numFields) ||
       mr.getAppNumArgs != iv.numIndices + 1 then return F0
    let cApp := mr.getAppArgs.back!
    let cAppAs := cApp.getAppArgs
    if cApp.getAppFn != .const ct us || cAppAs.size != iv.numParams + cv.numFields then return F0
    for f in [:cv.numFields] do
      if cAppAs[iv.numParams + f]! != .bvar (cv.numFields - 1 - f) then return F0
    let bAs := body.getAppArgs
    let expB := iv.numParams + 1 + 1 + iv.numIndices + 1 + 1 + 1
    if body.getAppFn != .const (cv.induct.str "ctorElim") (lv :: us) || bAs.size != expB then
      return F0
    if bAs[iv.numParams]! != .bvar (iv.numIndices + 3) ||
       bAs[iv.numParams + 1]! != .lit (.natVal cv.cidx) ||
       bAs[iv.numParams + 2 + iv.numIndices]! != .bvar 2 then return F0
    let up := bAs.back!
    return up.getAppFn.isConstOf ``PULift.up && up.getAppArgs.back? == some (.bvar 0)

def gCO (e:E) (ind cn:N):B:=let ce:=cK e;if let (some (.inductInfo i),some (.defnInfo v)):=(kF ce
 ind,kF ce cn) then isCasesOnRecursor e cn&&gM e cn==gM e ind&&!i.isUnsafe&&v.safety==.safe&&!iEx e
 cn&&oN (gB e cn)&&(let pOk:=i.numCtors==1&&!i.isRec&&i.numIndices==0&&(if let (some (.ctorInfo c),
 some b):=(i.ctors[0]?.bind (kF ce),pL (i.numParams+3) v.value) then b==mN0 (.bvar 0) ((aR0
 c.numFields).map (Expr.proj ind · (.bvar 1))) else F0);if let .ok (.defnDecl w):=mkCasesOnImp ce
 ind then v.levelParams==w.levelParams&&v.type==w.type&&(v.value==w.value||pOk) else pOk) else F0

def sIr : N → N
  | .str (.str p "_redArg") "_boxed" | .str p "_redArg" | .str p "_boxed" => p | u => u
def cPe (pe:E) (peC:K) (mP:N) (d?:O (E×H N (A C))) (p0?:O E:=N0):O N:=iR0 do {let (m0,ms,l0):=(
 pe.header.mainModule,mN pe,fun n=>oN (gM pe n));let pS {α β σ} [Inhabited σ] (x:P α β
 σ):=x.getState pe;let cL n:=iR0 do {let uB:=sIr n;if oS (kF peC uB)&& !l0 uB then {return S0 uB};
 let b:=atT n;let q:=I0 (oS (kF peC n)) n (rO peC b);I0 (oS (kF
 peC q)&&l0 q&&(pX b).all (·==mP)&&(n==q||cAx q b||cAx q n)) N0 (S0 (I0 (oS (kF peC q)) q n))};
 let fE {α} (m:PHashMap N α):=m.foldl (fun a n _=>a<|>cL n) N0;let o:=(fE (pS zB)<|>fE (pS zM)<|>fE
 (pS zS)<|>fE (zF.getState pe)<|>fE (IR.declMapExt.getState pe)<|>(impureExt.getState pe).foldl (
 fun a n _=>a<|>cL n<|>I0 (oN (fIR pe n)) (S0 n) N0<|>chkSG pe n) N0<|>peC.constants.map₂.foldl (
 fun a n _=>a<|>chkSG pe n) N0<|>(closedTermCacheExt.getState pe).constNames.foldl (fun a n=>a<|>cL
 n<|>I0 (oN (fIR pe n)) (S0 n) N0<|>chkSG pe n) N0<|>(LCNF.declOrderExt.getState pe).1.findSome? (
 fun n=>cL n<|>chkSG pe n)<|>(gSt zF.toEnvExtension pe).state.1.findSome? (cL ·.1)<|>(IR.getDecls
 pe).findSome? (fun d=>cL d.name<|>chkSG pe d.name));if oS o then {return o};
 if let some (de,dCs):=d? then {let eQ {α β σ} [Inhabited σ] [BEq α] (x:P α β σ):=gIE x pe==gIE x
 de;let (fl,iA0,eA0,cA0,xA0,bA0,rA0,uA0,pA0,nA0):=(LCNF.Simp.ConstantFold.folderExt,
 implementedByAttr.ext,externAttr.ext,CSimp.ext.ext,exportAttr.ext,builtinInitAttr.ext,
 regularInitAttr.ext,IR.UnboxResult.unboxAttr.ext,projectionFnInfoExt,noConfusionExt);
 let (iS,eS,cS,flS,exS,bIS,rIS):=(pS iA0,pS eA0,pS cA0,pS fl,pS xA0,pS bA0,pS rA0);let lM {α} (
 m:NameMap α):=m.foldl (fun b n _=>b&&l0 n) T0;let lA {α} (p:List N×NameMap α):=p.1.all l0&&lM p.2;
 let lI (p:List N×NameMap N):=if tIM m0
  then p.1.all (fun n=>l0 n&&iMM0 pe n)&&p.2.foldl (fun b n
  _=>b&&l0 n&&iMM0 pe n) T0 else p.1.isEmpty&&p.2.isEmpty;let bE (n:N):=(n matches .str _
 "casesOn")||iSC pe n;let cO:=(cS.newEntries.all (fun e=>l0 (if let .scoped _ x:=e then x else
 if let .global x:=e then x else unreachable!).thmName)&&cS.stateStack.all fun fr=>
 fr.state.map.map₂.foldl (fun b _ e=>b&&l0 e.thmName) T0&&fr.state.map.map₁.fold (fun b k v=>b&&aH (
 dCs[k]?.getD #[]) v) T0);
 let locNcOk := (nA0.getState pe).foldl (init := T0) fun b n z => b && l0 n && gNC pe peC n z;
 let locPfOk := (pA0.getState pe).foldl (init := T0) fun b n z =>
   b && l0 n && Std3GuardCEmit.isGenuineProjFnE pe peC n z;
 let locSpOk := peC.constants.map₂.foldl (init := T0) fun b n _ =>
   b && (!iSC pe n || gSP pe peC n);
 let locAuxOk := (auxRecExt.getState pe).all fun n => l0 n &&
   if let .str d "casesOn" := n then gCO pe d n || ((peC.find? d matches some (.inductInfo _)) &&
     (peC.find? n).any (· matches .thmInfo _)) else Std3GuardCEmit.isValidAuxRecEntryE pe peC n;
 let pO:=(locPfOk&&locNcOk&&locSpOk&&locAuxOk&&(pS uA0).all l0&&exS.1.isEmpty&&exS.2.isEmpty&&
 bIS.1.isEmpty&&bIS.2.isEmpty&&lI rIS&&!iS.1.any bE&&!iS.2.foldl (fun b n _=>b||bE n) F0&&(pS
 LCNF.passManagerExt).1.isEmpty&&oPk m0 pe.getModulePackage?&&(rL ms.size).all fun i=>
 pe.getModulePackageByIdx? i==de.getModulePackageByIdx? i);I0 (ms==mN de&& #[iA0,xA0,rA0,bA0].all
 eQ&&eQ eA0&&eQ LCNF.passManagerExt&&eQ uA0&&eQ auxRecExt&& #[zB,zM].all eQ&&eQ zS&&eQ zF&&eQ cA0&&
 eQ fl&&eQ nA0.toPersistentEnvExtension&&eQ pA0.toPersistentEnvExtension&&((rL ms.size).all fun i=>
 match p0? with
 | some p0 => irArrPtrEq (IR.declMapExt.getModuleEntries pe i)
     (IR.declMapExt.getModuleEntries p0 i) &&
   irArrPtrEq (IR.declMapExt.getModuleIREntries pe i) (IR.declMapExt.getModuleIREntries p0 i)
 | none => IR.declMapExt.getModuleEntries pe i==IR.declMapExt.getModuleEntries de i&&
   IR.declMapExt.getModuleIREntries pe i==IR.declMapExt.getModuleIREntries de i)&&lA iS&&lA eS&&cO&&
 flS.1.isEmpty&&flS.2.map₂.isEmpty&&pO) N0 (S0 m0)} else {return (S0 m0)}}
def cPeIO (pe : E) (peC : K) (mP : N) (sp : SearchPath) (d? : O (E × H N (A C))) : IO (O N) := do
  let tk ← BaseIO.asTask (prio := .dedicated) ((do
    let p0? ← irOkCa.atomically do
      match ← get with
      | some (csp, cM, cI, p0) =>
        if csp == sp && cM == pe.header.isModule && cI == pe.header.imports then return S0 p0
        else return N0
      | none => return N0
    let res := cPe pe peC mP d? p0?
    if oN res && oN p0? && oS d? then
      irOkCa.atomically (set (S0 (sp, pe.header.isModule, pe.header.imports, pe)))
    return res : IO _).toBaseIO)
  IO.ofExcept tk.get
def fOv (sr:NS) (cI:B) (e:E):IO (O N):=do {let (ce,h,ms):=(cK e,e.header,mN e);let cF:=kF ce;
 let pMo (n:N):O N:=(pX n).bind fun | .num p 0 => pM p | _ => N0;
 let ck m nm:=iR0 do {let (mNm,uB,b):=(ms[m]!,sIr nm,atT nm);
 let q:=I0 (oS (cF nm)) nm (rO ce b);let isAx:=nm==q||cAx q b||cAx q nm;
 I0 ((gM e nm).all (·==m)&&(oN (cF uB)||gM e uB==S0 m)&&(pMo b).all (·==mNm)&&
  (if cI then pMo b==S0 mNm||(oS (cF q)&&gM e q==S0 m&&isAx)
   else !(oS (cF q)&&gM e q != S0 m&&isAx))) N0 (S0 nm)};
 let fI {α β σ} [Inhabited σ] (x:P α β σ) (f:α→N) i:=iR0 do {let es:=gIE x e;
 if h2 : i<es.size then es[i].findSome? (ck i<|f ·) else N0};let m1 {α β σ} [Inhabited σ] (x:P α β
 σ) i:=x.getModuleEntries e i;let m2 {α β σ} [Inhabited σ] (x:P α β σ) i:=m1 x i++
 x.getModuleIREntries e i;let nO:=#[`Kraken.ForLean,`LeanQbe.T.FastInterp.AttestBridge,
 `LeanQbe.T.Examples.NumOpt.Src.HeaderElab,`BvDecideQbe.FFI,`BvDecideQbe.Prover,`BvDecideQbePlugin,
 `LeanQbe.T.Examples.Quartz.Elab.QuartzTermSyntax,`LeanQbe.Bedrock2.Notation,
 `SundanceTactic.Preprocess,`SundanceTactic.Solve,`SundanceTactic.Tactic];for i in [:ms.size] do {
 let m:=ms[i]!;if sH sr m then {continue};
 if h.moduleData[i]?.any (fun md => !md.isModule ||
     md.imports.any (fun d => d.importAll && sH sr d.module))||!aE (m1
 LCNF.Simp.ConstantFold.folderExt i)||!aE (m2
 LCNF.passManagerExt i)||!oPk m (e.getModulePackageByIdx? i)||(cI&&(#[zB,zM].any (fun x=>!aE (
 x.getModuleIREntries e i))||!aE (zS.getModuleIREntries e i))) then {return (S0 m)};let (mI,rI):=(m1
 regularInitAttr.ext i,regularInitAttr.ext.getModuleIREntries e i);let badSp :=
 (h.moduleData[i]?.elim #[] (·.constNames)).findSome? (fun n =>
  if !iSC e n || (!cI && oN (cF n)) then N0 else
  if (!cI && (cF n).any (fun ci => ci.isAxiom && gK e n == S0 .defn && !iEx e n && oN (gB e n))) ||
      gSP e ce n then N0 else S0 n);if let some q:=badSp <|>(m1 auxRecExt
 i).findSome? (fun n=>if let .str d "casesOn":=n then I0 ((!cI&&(oN (cF n)||oN (cF d)))||
 gCO e d n||((cF d matches some (.inductInfo _))&&(cF n).any fun ci=>(ci matches .thmInfo
 _)||(ci.isAxiom&&(gK e n==S0 .thm||(!cI&&gK e n==S0 .defn&&!iEx e n&&oN (gB e n)&&gM e n==S0 i&&
 gM e d==S0 i))))) N0 (S0 n) else if !cI&&oN (cF n) then N0 else I0 ((!cI&&(cF n).any
 fun ci=>ci.isAxiom&&(gK e n==S0 .defn||gK e n==S0 .thm)&&!iEx e n&&oN (gB e n))||
 Std3GuardCEmit.isValidAuxRecEntryE e ce n) N0 (S0 n))<|>(noConfusionExt.getModuleEntries e
 i).findSome? (fun (n,z)=>if !cI&&oN (cF n) then N0 else let ok:B:=(
 (!cI && (cF n).any (fun ci => ci.isAxiom && gK e n == S0 .defn && !iEx e n && oN (gB e n))) ||
 gNC e ce n z);I0 ok N0 (S0 n))<|>(projectionFnInfoExt.getModuleEntries e
 i).findSome? (fun (n,z)=>if !cI&&oN (cF n) then N0 else let ok:B:=(
 (!cI && (cF n).any (fun ci => ci.isAxiom && (gK e n == S0 .defn || gK e n == S0 .thm) &&
   !iEx e n && oN (gB e n))) ||
 Std3GuardCEmit.isGenuineProjFnE e ce n z);I0 ok N0 (S0 n))<|>((m2
 exportAttr.ext i).findSome? fun (n,s)=>I0 (m==`LeanQbe.T.Amd64.Native.QbePhoasJitBridge&&sW
 s.toString "lk_phoas_jit_") N0 (S0 n))<|>((m2 builtinInitAttr.ext i)[0]?.map (·.1))<|>(rI.findSome?
 fun p=>I0 (!aH mI p&&!aH nO m) (S0 p.1) N0)<|>((mI++rI).findSome? fun (n,f)=>I0 (!tIM m||(f
 !=.anonymous&&(cF n).any fun ci=>!(ci matches .opaqueInfo _||(ci.isAxiom&&gK e n==S0 .opaque))))
 (S0 n) N0)<|>((m2
 implementedByAttr.ext i).findSome? fun (n,_)=>I0 ((n matches .str _ "casesOn")||iSC e n) (S0 n)
 N0)<|>fI zB (·.name) i<|>fI zM (·.name) i<|>fI zS (·.name) i<|>(zF.getModuleEntries e i++
 zF.getModuleIREntries e i).findSome? (fun (k,v)=>I0 (wfSumVal v) (ck i k) (S0 k))<|>(
 IR.declMapExt.getModuleEntries e i).findSome? (fun d => ck i d.name <|>
   I0 (Std3GuardCEmit.irCallsMetaE e ce d) (S0 d.name) N0)<|>(IR.declMapExt.getModuleIREntries e
 i).findSome? (fun d => ck i d.name <|>
   I0 (Std3GuardCEmit.irCallsMetaE e ce d) (S0 d.name) N0)<|>(
 let dup {α : Type} (arr : A α) (g : α → N) : O N := iR0 do
   let mut sn : NS := eN
   for a in arr do
     let nm := g a; if sH sn nm then return S0 nm else sn := sI sn nm
   return N0
 dup (IR.declMapExt.getModuleEntries e i) (·.name)<|>
 dup (IR.declMapExt.getModuleIREntries e i) (·.name)<|>dup (zB.getModuleEntries e i) (·.name)<|>
 dup (zB.getModuleIREntries e i) (·.name)<|>dup (zM.getModuleEntries e i) (·.name)<|>
 dup (zM.getModuleIREntries e i) (·.name)<|>dup (zS.getModuleEntries e i) (·.name)<|>
 dup (zS.getModuleIREntries e i) (·.name)) then {return (S0 q)}};
 if let some q := (IR.getDecls e).findSome? (fun d =>
   I0 (Std3GuardCEmit.irCallsMetaE e ce d) (S0 d.name) N0) then return S0 q
 Std3GuardCEmit.chkIndExtForE e sr (fun i =>
   IR.declMapExt.getModuleEntries e i ++ IR.declMapExt.getModuleIREntries e i)
   (fun n => (LCNF.getSigCore? e zS n).map (·.params.map (·.borrow)))}
def gPr (pe:E) (pfx:S) (ps0:PS) (m:N):=do {let fM (ps:PS):=ps.find? fun (x:Z×E×_×NS×O N)=>iA x.2.1
 m;if let some s:=fM ps0 then {return (ps0,S0 s)};let _←(getD pe);pCa.atomically do {
 let (sp,cM,cI,g,noP,bad,dSt,bk) ← (sPr pe);let toPS:=Array.map (fun x:ImportState×A Import×B×Z×E×H
 N (A C)×NS×O N=>x.2.2.2);if let some s:=fM (toPS bk) then {return (toPS bk,S0 s)};if sH bad m then
 {return (toPS bk,N0)};let mkE st imps pAll (priv:B):=try {let lv:=if priv then OLeanLevel.private
 else .exported;let (e0,st')←(withImporting do {let (_,st')←(importModulesCore imps lv).run st;pr (
 ←finalizeImport st' pAll {} 0 F0 F0 lv,st')});let me:=Match.Extension.extension;
 let ee:=me.toEnvExtension;let ms:= gSt ee e0;pr<|S0 (st',sSt ee e0 {ms with state:=(
 ←me.addImportedFn ms.importedEntries ⟨e0,{}⟩)})} catch _=>{pN};let mkS bId env:=do {let (iS,sr) ← (
 aSd sp pfx {} env);pr (bId,(env,(mN env).size.fold (init:={}) (fun i _ a=>(
 CSimp.ext.ext.getModuleEntries env i).foldl aCS a),iS,← fOv sr T0 env))};let b0:=dSt.elim default (
 ·.1);let isM:=cM&&((pe.getModuleIdx? m).bind (pe.header.moduleData[ ·]?)).all fun (d:ModuleData)=>
 d.isModule;let mut noP :=noP;if !noP&&bk.isEmpty&&isM&&!cI.isEmpty then {let pi:=(cI.map fun (
 i:Import)=>(⟨i.module,T0,T0,T0⟩:Import)).push ⟨m,T0,T0,T0⟩;if let some (st',env) ← (mkE b0 pi pi
 T0) then {let s←(mkS 1 env);let b1:=#[(st',pi,T0,s)];set (sp,cM,cI,g+1,F0,bad,dSt,b1);return (toPS
 b1,S0 s)} else {noP:=T0}};let sv b1 s:=do {set (sp,cM,cI,g+1,noP,bad,dSt,b1);return (toPS b1,
 S0 s)};let imp:Import:=⟨m,T0,T0,T0⟩;for h : k in [:bk.size] do {let (st,im,pr,_):=bk[k];if pr==
 !isM then {let im':=im.push imp;if let some (st',env) ← (mkE st #[imp] im' pr) then {let s←(mkS (
 k+1) env);return←(sv (bk.set k (st',im',pr,s)) s)}}};if let some (st',env) ← (mkE (if isM then b0
 else default) #[imp] #[imp] (!isM)) then {let s←(mkS (bk.size+1) env);return←(sv (bk.push (st',#[
 imp],!isM,s)) s)};set (sp,cM,cI,g,noP,sI bad m,dSt,bk);return (toPS bk,N0)}}
def iCI (pe:E) (ce:K) (c im:N) (ci:I):B:=if let (.str ind "ctorIdx",.defnInfo v):=(c,ci) then
 if let (some (.inductInfo iv),some (.defnInfo w)):=(ce.find? ind,ce.find? im) then
 let (lp,mI,p,n,k):=(iv.levelParams,gM pe ind,iv.numParams,iv.numIndices,iv.numCtors);let ar:=p+n+1;
 if let (some cB,some (.app (.app (.const tf [_]) indTy) (.bvar 0))):=(pL ar v.value,pL ar w.value)
 then let as:=(gA cB);im==.str c "_impl"&&!iv.isUnsafe&&k !=1&&v.safety==.safe&&!iEx pe c&&
 isProtected pe c&&isProtected pe im&&gM pe c ==mI&&gM pe im==mI&&v.levelParams==lp&& (gF
 cB)==.const (mkCasesOnName ind) (Level.one::lp.map Level.param)&&as.size==ar+1+k&&as[ar]! ==.bvar
 0&&(rL p).all (fun i=>as[i]! ==.bvar (n+p-i))&&(rL n).all (fun j=>as[p+1+j]! ==.bvar (n-j))&&(rL
 k).all (fun i=>(iv.ctors[i]?.bind ce.find?).any fun x=>if let .ctorInfo u:=x then pL u.numFields
 as[ar+1+i]! ==S0 (.lit (.natVal i)) else F0)&&!iEx pe im&&oN (gB pe im)&& w.levelParams==lp&&
 w.type==v.type&&w.safety==.unsafe&&w.hints ==.opaque&&tf==``getObjTagNat&&(gF indTy).constName?==
 S0 ind else F0 else F0 else F0
def u l (e:X):=e.hasLevelParam&&(collectLevelParams {} e).params.any (!List.elem · l)
def cKV o (e:E) x (exp?:O X:=N0) (tg:="") (cE:=T0)
 (mm:="type is not defeq to expected type"):=do {let ck:=(Kernel.check
 e {});let r0:=(ck x);if let .ok kt:=r0 then (if let some r:=exp?.map (fun ep=>(if cE then ck ep
 else .ok default)*>kD e {} kt ep) then (if let .ok ok:=r then pr (S0 kt,if ok then N0 else S0 mm)
 else if let .error ex:=r then (S0 kt,S0 ·)<$>(ex.toMessageData o).toString else unreachable!) else
 pr (S0 kt,N0)) else if let .error ex:=r0 then (fun s=>(N0,some s!"{tg}{s}"))<$>(ex.toMessageData
 o).toString else unreachable!}
def sOk (s0:LCNF.Signature .impure) (d:O D):B:=if let some (.fdecl _ xs rty _ _):=d then iR0 do {
 let toT (e:X):O IR.IRType:=if let .const n []:=e then (#[(``Float,.float),(``Float32,.float32),(
 ``UInt8,.uint8),(``UInt16,.uint16),(``UInt32,.uint32),(``UInt64,.uint64),(``USize,.usize),(
 ``lcErased,.erased),(`obj,.object),(`tobj,.tobject),(`tagged,.tagged),(``lcVoid,.void)].find? (
 ·.1==n)).map (·.2) else N0;toT s0.type==S0 rty&& s0.params.size== xs.size&&(rL xs.size).all fun k=>
 let p:=s0.params[k]!;toT p.type==S0 xs[k]!.ty&& p.borrow==xs[ k]!.borrow} else F0
partial def lC:LC .pure→A N→A N
 | .let d k,a=>lC k (if let .const n _ _:=d.value then a.push n else a)
 | .fun d k,a | .jp d k,a=>lC k (lC d.value a)
 | .cases cs,a=>cs.alts.foldl (fun r z=>lC z.getCode r) a | _,a=>a
partial def jO (ap:B) (p:A Q) (v:F):A Z:=iR0 do {let aV s (x:IR.VarId):=(p.findIdx? (·.x==x)).elim s
 (pU s);let aA s (a:IR.Arg):=if let .var x:=a then aV s x else s;let aE s:IR.Expr→A Z
  | .ctor _ as | .fap _ as | .pap _ as=>as.foldl aA s | .lit _=>s | .reuse x _ _ as | .ap x as=>
   as.foldl aA (aV s x) | .reset _ x | .proj _ x | .uproj _ x | .sproj _ _ x | .box _ x
    | .unbox x | .isShared x=>aV s x;let rec aB rc s:F→A Z
  | .vdecl _ _ e k=>aB rc (aE s e) k | .jdecl _ _ u k=>aB rc (aB rc s u) k | .set x _ y k=>aB rc (aA
   (aV s x) y) k | .setTag x _ k | .del x k=>aB rc (aV s x) k | .uset x _ y k
    | .sset x _ _ y _ k=>aB rc (aV (aV s x) y) k | .jmp _ ys=>ys.foldl aA s | .inc x _ _ _ k
    | .dec x _ _ _ k=>aB rc (if rc then aV s x else s) k | .ret y=>aA s y | .case _ x _ as =>
    as.foldl (fun a z=>aB rc a z.body) (aV s x) | .unreachable=>s
 let r:=aB T0 (aB F0 #[] v) v;pr (if ap then (rL p.size).foldl pU r else r)}
partial def rSt (p:N→B) (b:F):F×A N:=iR0 do {let rec g1 (jm:H Z (A Z)) (a:A N) (r:H Z Z) (
 x:F):F×A N×H Z Z:=if let .vdecl v t (.fap f xs) k:=x then iR0 do {let (k',a',r'):=g1 jm (if p f
 then a.push f else a) r k;(.vdecl v t (.fap (if p f then `_a else f) xs) k',a',r')} else
 if let .vdecl v t (.pap f xs) k:=x then iR0 do {let (k',a',r'):=g1 jm (if p f then a.push f else a)
 r k;(.vdecl v t (.pap (if p f then `_a else f) xs) k',a',r')} else if let .jdecl j q v k:=x then
 iR0 do {let (u,a1,r1):=g1 jm a r v;if q.size>1 then iR0 do {let o:=jO T0 q u;let q':=o.map (q[·]!);
 let r2:=(rL q.size).foldl (init:=r1) fun m i=>m.insert q'[i]!.x.idx q[i]!.x.idx;let (k',a2,r3):=g1
 (jm.insert j.idx o) a1 r2 k;(.jdecl j q' u k',a2,r3)} else iR0 do {let (k',a2,r2):=g1 (jm.erase
 j.idx) a1 r1 k;(.jdecl j q u k',a2,r2)}} else if let .jmp j ys:=x then ((jm[j.idx]?.filter (
 ·.size==ys.size)).elim x (.jmp j<|·.map (ys[·]!)),a,r) else if let .case n v t as:=x then iR0 do {
 let (a',au,rm):=as.foldl (init:=(#[],a,r)) fun (s,au,rm) z=>let (u,b,c):=(g1 jm au rm z.body);(
 s.push (z.setBody u),b,c);(.case n v t a',au,rm)} else if x.isTerminal then (x,a,r) else iR0 do {
 let (k',a',r'):=g1 jm a r x.body;(x.setBody k',a',r')};let (b1,a,rk):=g1 {} #[] {} b;
 let (mk,rOf):=(fun (d:B)=>if d then IR.FnBody.dec else .inc,fun (x:IR.VarId)=>rk[x.idx]?.getD
 x.idx);let rec ins d x n c q (k:F):F:=if let .dec y m r u t:=k then (if d&&rOf x>rOf y then .dec y
 m r u (ins d x n c q t) else mk d x n c q k) else if let .inc y m r u t:=k then (if !d&&rOf x>rOf y
 then .inc y m r u (ins d x n c q t) else mk d x n c q k) else mk d x n c q k;let rec g2 (
 x:F):F:=if let .jdecl j q v k:=x then .jdecl j q (g2 v) (g2 k) else if let .dec y n c q k:=x then
 ins T0 y n c q (g2 k) else if let .inc y n c q k:=x then ins F0 y n c q (g2 k) else if let .case n
 y t as:=x then .case n y t (as.map fun z=>z.setBody (g2 z.body)) else if x.isTerminal then x else
 x.setBody (g2 x.body);(g2 b1,a)}
def rSc (ru:B) (b:F):A N×B:=iR0 do {let mut (s,o,v):=(#[b],#[],eN);while !s.isEmpty do {
 let c:=s.back!;s:=s.pop;if let .vdecl _ _ e k:=c then {s:=s.push k;let f?:=(if let .fap f _:=e then
 some f else if let .pap f _:=e then S0 f else N0);if let some f:=f? then {if !ru&&!sH v f then {
 v:=sI v f;o:=o.push f}} else if ru&&(e matches .reset .. | .reuse .. | .isShared _) then {return (
 #[],T0)}} else if let .jdecl _ _ u k:=c then {s:=(s.push k).push u} else if let .case _ _ _ as:=c
 then {s:=as.foldl (·.push ·.body) s} else if !c.isTerminal then {s:=s.push c.body}};return (o,F0)}
partial def ubR (rR:IR.IRType):F→O F
 | .vdecl v _ (.box t w) (.ret (.var z))=>if v==z&&t==rR then S0 (.ret (.var w)) else N0
 | .jdecl j p u k=>.jdecl j p<$>ubR rR u<*>ubR rR k | .ret _=>N0
 | .case n x t as=>.case n x t<$>as.mapM fun a=>a.setBody<$>ubR rR a.body
 | b@(.jmp ..) | b@(.unreachable)=>S0 b | b=>b.setBody<$>ubR rR b.body
def oA (ce:K) c n:=n==c||(oN (ce.find? n)&&rO ce (atT n)==c)
@[noinline] def rEq (sE:E) (c:N) (extOk:B) (get0:N→O D) (irM:H N D) (roots:A (N×N)):=iR0 do {
 let sC:=cK sE;let (pR,st):=(IR.addParamsRename ∅,rSt (sC.find? · |>.isNone));let mut (stk,vis):=(
 roots,({}:HashSet _));while !stk.isEmpty do {let (f0,f1):=stk.back!;stk:=stk.pop;if vis.contains (
 f0,f1) then {continue};vis:=vis.insert (f0,f1);let p:=(get0 f0,irM[ f1]?);if let (some (.extern _
 x0 r0 {entries:=[.opaque]}),some (.fdecl _ x1 r1 _ _)):=p then {if !(extOk&&f0==f1&&oA sC c f0&&
 r0==r1&&oS (pR x0 x1)) then {return N0}} else if let (some (.fdecl _ x0 r0 b0 _),some (.fdecl _ x1
 r1 b1 _)):=p then {if let some ρ:=(if r0==r1 then pR x0 x1 else N0) then {let ((b0',a0),(b1',
 a1)):=(st b0,st b1);if a0.size !=a1.size||!IR.FnBody.alphaEqv ρ b0' b1' then {return N0};for (g0,
 g1) in a0.zip a1 do {if g0 !=g1&&!irM.contains g1 then {return N0};if (irM.contains g1||oA sC c
 g0)&&!vis.contains (g0,g1) then {stk:=stk.push (g0,g1)}}} else {return N0}} else if let (
 some (.extern _ x0 r0 e0),some (.extern _ x1 r1 e1)):=p then {if r0 != r1||e0 !=e1||oN (pR x0 x1)
 then {return N0}} else {return N0}};return (S0 vis)}
partial def hasBadIRSet (gl : HashSet Z) : F → B
  | .vdecl v _ (.fap _ #[]) k => hasBadIRSet (gl.insert v.idx) k
  | .vdecl v _ (.proj _ x) k | .vdecl v _ (.uproj _ x) k | .vdecl v _ (.sproj _ _ x) k =>
    hasBadIRSet (if gl.contains x.idx then gl.insert v.idx else gl) k
  | .vdecl _ _ (.reset _ x) k | .vdecl _ _ (.reuse x _ _ _) k =>
    gl.contains x.idx || hasBadIRSet gl k
  | .vdecl _ _ _ k => hasBadIRSet gl k | .jdecl _ _ v k => hasBadIRSet gl v || hasBadIRSet gl k
  | .set x _ _ k | .uset x _ _ k | .sset x _ _ _ _ k | .setTag x _ k =>
    gl.contains x.idx || hasBadIRSet gl k
  | .case _ _ _ as => as.any (hasBadIRSet gl ·.body)
  | x => if x.isTerminal then F0 else hasBadIRSet gl x.body
partial def hasIRMut : F → B
  | .vdecl _ _ (.reset _ _) _ | .vdecl _ _ (.reuse ..) _ | .vdecl _ _ (.isShared _) _
  | .set .. | .uset .. | .sset .. | .setTag .. => T0
  | .vdecl _ _ _ k => hasIRMut k | .jdecl _ _ v k => hasIRMut v || hasIRMut k
  | .case _ _ _ as => as.any (hasIRMut ·.body)
  | x => if x.isTerminal then F0 else hasIRMut x.body
def cDK (pe:E) (ds:A (N×I)) (chkC:B) : CM (O S) := do
  let peC := cK pe
  let (o, bE0) := (← getOptions, fun lp (e : X) =>
    e.hasFVar || e.hasMVar || e.hasLevelMVar || u lp e)
  let ck0 := Kernel.check pe {}
  if chkC then
    let lm := ds.foldl (init := ({} : H N I)) fun m (c, v) =>
      if v matches .inductInfo _ | .ctorInfo _ | .recInfo _ then m else m.insert c v
    let mut cl : H N UInt8 := {}
    for (r, _) in lm do
      if oN cl[r]? then
        let mut q := #[(r, F0)]
        while !aE q do
          let (n, dn) := q.back!; q := q.pop
          if dn then cl := cl.insert n 2
          else if cl[n]? == S0 1 then return S0 s!"cyclic {n}"
          else if oN cl[n]? then
            cl := cl.insert n 1; q := q.push (n, T0)
            let ci := lm[n]!
            let f d (s : A _) := I0 (lm.contains d && cl[d]? != S0 2) (s.push (d, F0)) s
            let t := fC ci.type q f
            q := (vT ci).elim t (fC · t f)
  let td := ds.filter (!isUP ·.2)
  let ix ← (Mutex.new (0 : Z) : IO _)
  let tks ← ((aR0 (min td.size 12)).mapM fun _ => (BaseIO.asTask do
    let mut e? : O S := N0
    while oN e? do
      if let some (c, u) := td[← ix.atomically (modifyGet fun k => (k, k + 1))]? then
        let (lp, er) := (u.levelParams, fun s => pr (S0 s))
        e? ← if lp.eraseDups != lp || bE0 lp u.type then er s!"bad {c}"
          else match ck0 u.type >>= Kernel.whnf pe {} with
          | .ok (.sort l) =>
            if (u matches .thmInfo _) && l.normalize != .zero then er s!"non-Prop {c}"
            else if let some v := vT u then
              if bE0 lp v then er s!"open {c}"
              else (·.2) <$> cKV o pe v u.type s!"{c}: " F0 s!"{c} type mismatch"
            else pN
          | .error ex => (fun s => S0 s!"{c}: {s}") <$> (ex.toMessageData o).toString
          | _ => er s!"{c} non-Sort"
      else break
    return e? : BaseIO _))
  for tk in tks do if let some err := tk.get then return S0 err
  if !chkC then return N0
  -- Fast local `impureExt` parity & local meta-CAF mutation check (zero `LCNF.compile`).
  let pIm0 := (impureExt.getState pe).foldl (init := #[]) fun a n d =>
    if oN (gM pe n) then a.push d else a
  if !aE pIm0 then
    let pKey := (pe.header.mainModule, pe.header.imports)
    let ca0 ← (pImOkCa.atomically (return (← get)[pKey]?.getD {}) : IO _)
    let pIm := pIm0.filter fun d => match ca0[d.name]?, fIR pe d.name with
      | some (d0, ir0, m0), some ir1 =>
        !(iMM0 pe d.name == m0 && impDeclPtrEq d d0 && irDeclPtrEq ir1 ir0)
      | _, _ => T0
    if !aE pIm then
      let iI := (← (lR <| withPhase .impure <| IR.toIR pIm)).foldl (init := ({} : H N D))
        fun m d => m.insert d.name d
      let mut okNew : A (N × LD .impure × D × B) := #[]
      for d in pIm do
        let isM := iMM0 pe d.name
        let badS := isM && d.params.isEmpty && (iI[d.name]?).any fun
          | .fdecl _ _ _ bd _ => hasBadIRSet {} bd | _ => F0
        if badS || oN (rEq pe d.name F0 (fIR pe) iI #[(d.name, d.name)]) then
          return S0 s!"@[csimp] / IR mismatch in {d.name}"
        if let some ir1 := fIR pe d.name then okNew := okNew.push (d.name, d, ir1, isM)
      if !aE okNew then
        (pImOkCa.atomically (modify fun mp =>
          let cur := mp[pKey]?.getD {}
          let nxt := okNew.foldl (init := cur) fun m (n, d, ir1, isM) => m.insert n (d, ir1, isM)
          (if mp.size >= 32 then {} else mp).insert pKey nxt) : IO _)
  -- Fast O(N) local CAF initialization-order check (zero `LCNF.compile`).
  let ord := (LCNF.declOrderExt.getState pe).1.reverse
  let ordM : H N Z := (rL ord.length).foldl (init := {}) fun m k => m.insert ord[k]! k
  let isI0 (n : N) : B :=
    oN (gM pe n) && !(oN (kF peC n) && isClosedTermName pe n) && !LCNF.isSimpleGroundDecl pe n &&
    (fIR pe n matches some (.fdecl _ #[] ..))
  let oU (n : N) (u : I) : B := !iEx pe n && oN (gB pe n) &&
    match u with | .opaqueInfo v => !v.isUnsafe | .defnInfo v => v.safety == .safe | _ => F0
  for (c, u) in ds do
    if isI0 c && oU c u && oN ordM[c]? then return S0 s!"@[csimp] / IR mismatch in {c}"
  for c in ord do
    if isI0 c then if let some pos := ordM[c]? then
      let mut (qI, vI) := (#[c], eN)
      while !aE qI do
        let x := qI.back!; qI := qI.pop
        if sH vI x then continue else vI := sI vI x
        if let some (.fdecl _ _ _ bx _) := fIR pe x then
          for g in (rSc F0 bx).1 do
            if oN (gM pe g) && !sH vI g then
              if isI0 g then
                match ordM[g]? with
                | some p => if p >= pos then return S0 s!"@[csimp] / IR mismatch in {c}"
                | none => return S0 s!"@[csimp] / IR mismatch in {c}"
              qI := qI.push g
  pN
partial def cEx (dI:Z) (g:IO.Ref (H (Z×X) B)) (l:IO.Ref (H X (NS×FV))) (e:X):MM (NS×FV):=do {
 let e:=cM (cM e).headBeta;if e matches .lit _ | .sort _ | .forallE .. then {return ({},{})};
 if let .const n _:=e then {if let some k:=(← g.get)[(dI,e)]? then {return (I0 k (sI {} n) {},{})}}
 else if let some r:=(← l.get)[e]? then {return r};let (go,ck):=(cEx dI g l,fun (m:MM B)=>m<|>pF);
 let mS {α} [BEq α] [Hashable α] (a b:HashSet α):=if a.size<b.size then a.fold (·.insert ·) b else
 b.fold (·.insert ·) a;let mrg (a b:NS×FV):=(mS a.1 b.1,mS a.2 b.2);let fA (xs:A X):=xs.foldlM (
 init:=({},{})) fun a x=>mrg a<$>go x;let pR (ev:E) i (s:X):=iR0 do {let s:=s.headBeta;(cN (gF
 s)|>.bind (eF ev)).bind fun c=>if let .ctorInfo v:=c then (gA s)[v.numParams+i]? else N0};let er←((
 iT e>>=fun t=>pr t.isSort<||>isProp t<||>isTypeFormerType t)<|>pF);let r←(if er then pr (∅,∅) else
 if let .const n _:=e then pr (sI {} n,{}) else if let .proj _ i s:=e then do {go<|(pR (←gE) i
 s).getD s} else if let .lam n t b bi:=e then wLD n bi t fun f=>go (i1 b f)>>=fun (c,fv)=>do (mrg (
 c,fv.erase (fV f))<$>fA (if←ck (isProp t) then #[] else gA t)) else if let .letE n t v b _:=e then
 withLetDecl n t v fun f=>go (i1 b f)>>=fun (c,fv)=>if fv.contains (fV f) then mrg (c,fv.erase (fV
 f))<$>go v else pr (c,fv) else if e.isApp then do {let (f,as,ev):=(gF e,gA e,←gE);if let some e':=(
 (cN f|>.bind ev.getProjectionFnInfo?).bind fun pi=>(as[pi.numParams]?.bind (pR ev pi.i)).map (mN0 ·
 as[pi.numParams+1:])) then go e' else fA<|((if as.size<6 then N0 else if (cN f).any (aH #[``Eq.rec,
 ``Eq.ndrec]) then S0 3 else if (cN f).any (aH #[``Eq.recOn,``Eq.ndrecOn,``Eq.casesOn]) then S0 5
 else N0).elim (#[f]++as) fun k=> #[as[k]!]++as[6:].toArray)} else if let .fvar i:=e then pr ({},
 eV.insert i) else pr ({},{}));(if e.isConst then g.modify (·.insert (dI,e) !er) else l.modify (
 ·.insert e r));return r}
partial def hB e0:=let e:=cM e0;if e.isHeadBetaTarget then hB e.headBeta else e
partial def cSD (e:E) (rP:H N Z) (oS sS:FV) (sC:A (B×X×N×A X)) (fl:Z) (e0:X):MM B:=do {if fl==0 then
 {return F0};let (f',ex0,go,eF0,iC):=(fl-1,hB e0,cSD e rP,e.find?,Expr.isConstOf);if !ex0.foldConsts
 F0 (fun n b=>b||rP.contains n) then {return T0};if←(try isProp (← iT ex0) catch _=>pF) then {
 return T0};let isO a:=(cM
 a).isFVar&& oS.contains (cM a).fvarId!;let rec eQ d (a b:X):B:=if d==0 then F0 else let x:=cM a;x==
 cM b||((if x.isApp then (aF x).1.constName?.bind eF0 else N0).any fun ci=> if let .ctorInfo v:=ci
 then let as:=(gA x);as.size==v.numParams+v.numFields&&sC.any fun (_,sm,sc,sf)=>sc==v.name&&cM sm==
 cM b&&sf.size==v.numFields&&(rL v.numFields).all fun k=>eQ (d-1) as[ v.numParams+k]! sf[k]! else
 F0);let rec iS (d:Z) (a:X):B:=if d==0 then F0 else iR0 do {let d':=d-1;let x:=cM a;if let .fvar
 f:=x then sS.contains f else if let .proj _ _ s:=x then isO s||iS d' s else if x.isApp then iR0 do
 {let (fn,as):=aF x;if let .fvar f:=fn then sS.contains f else if let .const cn _:=fn then (if (aH
 #[``Eq.rec,``Eq.ndrec,``Eq.ndrec_symm] cn&&as.size==6)||(aH #[``cast,``Eq.mp,``Eq.mpr] cn&&
 as.size==4) then iS d' as[3]! else if aH #[``Eq.recOn,``Eq.ndrecOn] cn&&as.size==6 then iS d' as[
 5]! else (eF0 cn).any fun ci=>if let .ctorInfo v:=ci then as.size==v.numParams+v.numFields&&sC.any
 fun (sM,_,sc,sf)=>sM&&sc==cn&&sf.size==v.numFields&&(rL v.numFields).all fun k=>eQ d' as[
 v.numParams+k]! sf[k]! else F0) else F0} else F0};let isS:=iS 16;let rw (sc:A (B×X×N×A X)) fE
 tE:=let rp x:=if cM x==cM fE then tE else x;sc.map fun (sM,sm,cn,xs)=>(sM,rp sm,cn,xs.map rp);
 let cA0 alt nF nB m (cS?:O _) (iX:A Z) (ex:A X) sB:=lBT alt nB fun xs b0=>do {let (s0,fv):=(rL (min
 nF xs.size)).foldl (init:=(sS,#[])) fun (s,a) k=>(I0 m (s.insert xs[k]!.fvarId!) s,a.push xs[k]!);
 let s':=iX.foldl (init:=s0) fun s k=>if h : k<xs.size then s.insert xs[k].fvarId! else s;
 let s1:=cS?.elim sB fun (sM,sm,cn)=>if fv.size==nF then sB.push (sM,sm,cn,fv) else sB;let rec pE k
 (oM sM:FV) sc cur:MM B:=do {let c:=hB cur;if h : k<ex.size then {if let .lam n t b bi:=c then {
 let ea:=ex[k];if (cM ea).isLambda then {return←(pE (k+1) oM sM sc (i1 b ea))};return←(wLD n bi t
 fun f=>pE (k+1) (I0 (isO ea) (oM.insert (fV f)) oM) (I0 (isS ea) (sM.insert (fV f)) sM) (rw sc ea
 f) (i1 b f))} };ex[k:].toArray.allM (go oM sM sc f')<&&>go oM sM sc f' c};if xs.size==nB then (pE 0
 oS s' s1 b0) else (ex.allM (go oS s' s1 f')<&&>go oS s' s1 f' b0)};let g:=go oS sS sC f';
 if let .const n _:=ex0 then {pr (!rP.contains n)} else if let .proj _ _ s:=ex0 then {g s} else
 if let .mdata _ s:=ex0 then {g s} else if let .lam n t b bi:=ex0 then {wLD n bi t fun f=>g (i1 b
 f)} else if let .letE n t v b _:=ex0 then {g v<&&>withLetDecl n t v fun f=>go (I0 (isO v) (
 oS.insert (fV f)) oS) (I0 (isS v) (sS.insert (fV f)) sS) (rw sC v f) f' (i1 b f)} else if ex0.isApp
 then {let (fn,as):=aF ex0;let cA lo hi:=(rL (hi-lo)).allM (g as[lo+·]!);let cN (xs:A X):=xs.allM
 fun x=>if (cM x).isLambda then pT else g x;if let .const n us:=fn then {if let some p:=rP[n]? then
 {return←(pr (if h : p<as.size then isS as[p] else F0)<&&>as.allM g)};let rc?:=if let some (.recInfo
 rv):=eF0 n then S0 (rv.getMajorIdx,rv.getFirstMinorIdx,rv.getFirstIndexIdx,rv.numMinors,
 rv.numIndices,rv.getMajorIdx+1,!(eF0 rv.getMajorInduct matches some (.inductInfo {isRec:=T0,.. })),
 rv.type) else if let some (.defnInfo cov):=eF0 n then (if let .str ind "casesOn":=n then if n !=
 ``Eq.casesOn&&gCO e ind n then (if let some (.inductInfo iv):=eF0 ind then iR0 do {let fI:=(
 iv.numParams+1);let mj:=(fI+iv.numIndices);some (mj,mj+1,fI,iv.numCtors,iv.numIndices,
 mj+1+iv.numCtors,T0,cov.type)} else N0) else N0 else N0) else N0;if let some (mj,aS,fI,nM,nI,eS,nR,
 rT):=rc? then {if mj<as.size&&aS+nM<=as.size&&eS<=as.size then {let (ex,m,sM):=(as[eS:].toArray,isO
 as[mj]! ||isS as[mj]!,isS as[mj]!);if !(← cA 0 aS<&&>cA (aS+nM) eS<&&>cN ex) then {return F0};
 let iM:=if nR then (aR0 nI).map ((fun a=>isO a ||isS a) ∘ (as[fI+·]!)) else #[];let rec cF ic x (
 a:A V):=iR0 do {let y:=(cM x);if let .fvar f:=y then (if ic then a.push f else a) else if y.isApp
 then (if let some (.ctorInfo v):=(aF y).1.constName?.bind eF0 then (rL v.numFields).foldl (fun s
 k=>((gA y)[ v.numParams+k]?).elim s (cF T0 · s)) a else a) else a};return←(fT rT fun rxs rvRet=>(rL
 nM).allM fun i=>do {let (ct?,nF,nB,iX)←(fT (← iT rxs[aS+i]!) fun mxs ret=>pr (Id.run do {
 let (rA,s):=((gA ret),(gF ret)==(gF rvRet));let iX:=if s then (rL iM.size).foldl (init:=#[]) fun a
 j=>if iM[j]!&&j<rA.size then ((fun fv=> (rL mxs.size).foldl (fun b k=>if fv.contains mxs[
 k]!.fvarId! then pU b k else b) a) (cF F0 rA[j]! #[])) else a else #[];return (
 if let some (.ctorInfo v):=(rA.back?.bind fun z=>(aF z).1.constName?).bind eF0 then (if s then
 some v.name else N0,v.numFields,mxs.size,iX) else (N0,0,mxs.size,iX))}));cA0 as[aS+i]! nF nB m (
 ct?.map (sM,as[mj]!,·)) iX ex sC})} };if #[``Eq.rec,``Eq.ndrec,``Eq.ndrec_symm,``Eq.recOn,
 ``Eq.ndrecOn].contains n then {let isOn:=n==``Eq.recOn||n==``Eq.ndrecOn;if as.size>=6 then {
 let (a6,mI):=(as[6:].toArray,I0 isOn 5 3);return←(cA 0 mI<&&>cA (mI+1) 6<&&>cN a6<&&>cA0 as[ mI]! 0
 0 F0 N0 #[] a6 (rw sC (if isOn then as[3]! else as[4]!) as[1]!))} };if n==``dite&& as.size>=5 then
 {if let some (_,eL,eR):=(cM as[1]!).eq? then {let (tF,eA):=aF (hB as[3]!);if eA.size==5 then {
 let (s4,s1,sL,sR):=(cM eA[4]!,cM eA[1]!,cM eL,cM eR);if (iC tF ``Eq.ndrec_symm&&s4==sL&&s1==sR)||((
 iC tF ``Eq.rec||iC tF ``Eq.ndrec)&&s1==sL&&s4==sR) then {let ex:=as[5:].toArray;return←(cA 0 3<&&>
 cN ex<&&>#[eA[0]!,eA[1]!,eA[2]!,eA[4]!].allM g<&&>cA0 as[4]! 0 1 F0 N0 #[] ex sC<&&>cA0 eA[3]! 0 0
 F0 N0 #[] ex (rw sC eA[4]! eA[ 1]!))} } } };let nC:=if let .str p "noConfusion":=n then eF0
 p matches some (.inductInfo _) | some (.ctorInfo _) else F0;if←(pr (iSC e n||isCasesOnRecursor e
 n||nC)<||>isMatcher n<||>isMatcherLike n) then {if let some (.defnInfo mv):=eF0 n then return←g (
 mN0 (mv.value.instantiateLevelParams mv.levelParams us) as)} };g fn<&&>as.allM g} else pT}
partial def hFV (s:FV) (e:X):B:=e.hasFVar&&match e with
 | .fvar f=>s.contains f | .app f a | .lam _ f a _ | .forallE _ f a _=>hFV s f||hFV s a
 | .mdata _ b | .proj _ _ b=>hFV s b | .letE _ t v b _=>hFV s t||hFV s v||hFV s b | _=>F0
partial def wfE (e:E) (fS:FV) (fl:Z) (l0 r0:X):MM B:=do {if fl== 0 then {return F0};
 let (l,r,go,hf,iC):=(cM l0,cM r0,wfE e fS (fl-1),hFV fS,Expr.isConstOf);if !hf l&&!hf r then {
 return T0};let iE x:=(iT x>>=fun t=>pr t.isSort<||>isProp t<||>isTypeFormerType t)<|> pF;if←(iE
 l<&&>iE r) then {return T0};let sW isR (x:X):O X:=(let (noF,x):=(fun y=>!isR||!hf y,cM x);let okB
 y:=(!isR||(cM y).isLambda||noF y);let sL:=(if !isR&&x.isHeadBetaTarget then some (cM x.headBeta)
 else if let .proj ``PSigma i s:=x then (if !noF s then N0 else iR0 do {let (f,a):=(aF (hB s));if iC
 f ``PSigma.mk&&a.size==4 then S0 (cM a[2+i]!) else N0}) else if x.isApp then (let (f,a):=aF x;
 if a.size>=5&&noF a[3]! then (let (m,z):=aF (hB a[3]!);if iC f ``PSigma.casesOn&&iC m ``PSigma.mk&&
 z.size==4 then S0 (mN0 (mkApp2 a[4]! z[2]! z[3]!) a[5:]) else if iC f ``PSum.casesOn&&a.size>=6&&
 okB a[4]!&&okB a[5]!&&z.size==3 then (if iC m ``PSum.inl then some 4 else if iC m ``PSum.inr then
 S0 5 else N0).map (fun k=>mN0 (mkApp a[k]! z[2]!) a[6:]) else N0) else N0) else N0);sL<|>do {let ((
 f,a),oC):=(aF x,fun ind=>if let some (.inductInfo v):=e.find? ind then if v.numCtors==1&&!v.isRec&&
 v.numIndices==0 then S0 v else N0 else N0);let cn←(cN f);let (ind,mj,mi,rst)←(if let some (.recInfo
 rv):=e.find? cn then (if rv.numMinors==1 then S0 (rv.getMajorInduct,rv.getMajorIdx,
 rv.getFirstMinorIdx,rv.getMajorIdx+1) else N0) else if let .str ind "casesOn":=cn then (if gCO e
 ind cn then (oC ind).map fun iv=> let mj:=iv.numParams+1;(ind,mj,mj+1,mj+2) else N0) else N0);
 let iv←(oC ind);guard (!iv.isUnsafe&&mj<a.size&&mi<a.size&&!hf a[mj]!);(iv.ctors[0]?).bind e.find?
 |>.bind fun z=>if let .ctorInfo cv:=z then S0 (mN0 (mN0 a[mi]! ((aR0 cv.numFields).map (Expr.proj
 ind · (hB a[mj]!)))) a[rst:]) else N0});if let some l':=sW F0 l then {return←go l' r};
 if r.isHeadBetaTarget then {if let (.lam _ _ b _,a):=aF r then {if h : 0<a.size then {if !hf a[0]
 then {return←go l (mN0 (i1 b a[0]) a[1:])} } } };if let some r':=sW T0 r then {return←go l r'};
 if l==r then {return T0};let gI (b1 b2:X) f:=go (i1 b1 f) (i1 b2 f);if let (.letE n t v1 b1 _,.letE
 _ _ v2 b2 _):=(l,r) then go v1 v2<&&>withLetDecl n t v1 (gI b1 b2) else if let .letE _ _ v1 b1 _:=l
 then go (i1 b1 v1) r else if let .letE _ _ v2 b2 _:=r then (if !hf v2 then go l (i1 b2 v2) else pF)
 else if let (.lam n t b1 bi,.lam _ _ b2 _):=(l,r) then wLD n bi t (gI b1 b2) else if let (.proj t1
 i1 s1,.proj t2 i2 s2):=(l,r) then (if t1==t2&&i1==i2 then go s1 s2 else pF) else if l.isApp&&
 r.isApp then {let ((lf,la),(rf,ra)):=(aF l,aF r);if iC lf ``dite&&iC rf ``ite&& la.size==5&&
 ra.size==5 then {let cB lb rb:=if let .lam n t b bi:=hB lb then wLD n bi t fun fv=>go (i1 b fv) rb
 else pF;return←((rL 3).allM (fun i=>go la[i]! ra[i]!)<&&>cB la[3]! ra[3]!<&&> cB la[4]! ra[4]!)};
 if lf==rf&&la.size ==ra.size then {let fR:=lf.isFVar&&fS.contains (fV lf);return←((rL la.size).allM
 fun i=>go la[i]! ra[i]!<&&>(if fR&&!hf la[i]!&&!hf ra[i]! then (kQ<$> gE<*>gL<*>pr la[i]!<*>pr ra[
 i]!) else pT))};if let (some ln,some rn):=((cN lf),(cN rf)) then {let (lM,rM):=(← isMatcher ln,
 ← isMatcher rn);if (lM||isCasesOnRecursor e ln)&&(rM||isCasesOnRecursor e rn)&&(lM||rM) then {if←(
 if !rM then pT else (·.any fun m=> m.params.all (!hf ·)&&m.discrs.all (!hf ·)&&m.remaining.all (!hf
 ·)&&m.alts.all fun a=>!hf a|| (cM a).isLambda)<$>matchMatcherApp? (m:=MM) r F0) then {let uN m nm (
 f:X) as x:=if let (true,some (.defnInfo d)):=(m,e.find? nm) then (mN0 (
 d.value.instantiateLevelParams d.levelParams f.constLevels!) as).headBeta else x;return←(go (uN lM
 ln lf la l) (uN rM rn rf ra r))} } };return F0} else pF}
partial def sK (d:Z) (g:MVarId) (pf:A V):MM B:=do {let (wA,ev):=(wT .all ∘ whnf,←gE);let wG {α} (
 a:MM α):=g.withContext a;let eq?←(wG ((·.eq?)<$>(instantiateMVars =<< g.getType)));if←eq?.elim pF (
 fun (_,l,r)=>wG do {if kQ ev (←gL) l r then ((mkEqRefl l>>=g.assign)*>pT<|>pF) else pF})<||>((
 g.contradiction*>pT)<|>pF) then {return T0};if d==0 then {return F0};let d':=d-1;let tC (g0:MVarId)
 f:=(S0<$>g0.cases f)<|>pN;let tS k (a:MM (O (A CasesSubgoal))):=do {let mc←getMCtx;if let some s←a
 then {if←s.allM (fun x=>sK k x.mvarId (x.fields.filterMap (·.fvarId?))) then {return T0}};setMCtx
 mc;pF};let t2 f:=tS (min d' 4) (tC g f);let rec fS (e:X):MM (O X):=do {let w←wA e;return←(
 if let .proj _ _ s:=(aF w).1 then fS s else pr<|(cN (aF w).1|>.bind (eF ev)|>.bind fun z=>
 if let .recInfo rv:=z then (aF w).2[rv.getMajorIdx]?.map fun m=>iR0 do {let m:=cM m;
 if m.isAppOfArity ``Decidable.decide 2 then iR0 do {let d0:=cM m.appArg!;I0 (d0.isAppOfArity
 ``Decidable.intro 3) (gA d0)[1]! d0} else I0 (rv.name==``Decidable.rec&&(cN (aF m).1).any (eF ev
 · matches some (.ctorInfo _))&&(gA m).size>=2) (gA m)[1]! m} else N0))};let rec pB e:=iR0 do {
 let y:=cM e;pr (if let .proj _ _ s:=y then pB s else if y.isApp then ((cN (aF y).1).bind
 ev.getProjectionFnInfo?).elim y (fun p=>(gA y)[p.numParams]?.elim y pB) else y)};if let some (_,l,
 r):=eq? then {if let some se←wG (fS l>>=fun x=>if oS x then pr x else fS r) then {let sb:=pB se;
 let gC (g0:MVarId):=(g0.generalize #[{expr:=se}]>>=fun p=>if let (#[f],g1):=p then S0<$>g1.cases f
 else pN)<|>pN;if←tS d' (if sb.isFVar then tC g (fV sb) else (wG do {mkEq (← wA l) (← wA r)})>>=
 g.change>>=fun g'=>gC g'>>=fun r?=>if oS r? then pr r? else gC g) then {return T0};if !sb.isFVar
 then {if←(collectFVars {} se).fvarIds.reverse.anyM t2 then {return T0}}}};((← wG do {let mut (o,
 g1):=(pf.foldl pU #[],(#[]:A V));for d in←gL do {let j:=d.fvarId;if !d.isImplementationDetail&&!aH
 o j then {if let some (.inductInfo iv):=(cN (aF (← whnf d.type)).1|>.bind (eF ev)) then {
 if !iv.isRec&&iv.numCtors !=1 then {o:=o.push j} else if aH #[``Unit,``PUnit,``Prod,``PProd,
 ``Sigma,``PSigma] iv.name then {g1:=g1.push j}}}};pr (o++g1)}).anyM t2)}
def cU1 (cE:E) (c:N) (dv uv:DefinitionVal):=show CM (O (A N)) from do {if !uv.value.foldConsts T0 (
 fun n b=>b&&(isUnsafeRecName? n).all dv.all.contains) then {return N0};let (us,uS):=(
 dv.levelParams.map Level.param,uv.value.replace fun e=>((cN e).bind isUnsafeRecName?).bind fun b=>
 if dv.all.contains b then S0 (mC b e.constLevels!) else N0);let cC:=mC c us;wM do {setEnv (
 cE.setExporting F0);try {withAtLeastMaxRecDepth 8192<|MetaM.run' do {let (mL,mF,mM,sU,mR,iM):=(
 mkLambdaFVars,mkForallFVars,mkFreshExprSyntheticOpaqueMVar,smartUnfolding,mkEqRefl,
 instantiateMVars);let nS {α} (a:MM α):=withOptions (sU.set · F0) a;let kP (e1:E) (pf
 ty:X):=if let .ok kt:=Kernel.check e1 {} pf then (if (kD e1 {} kt ty).toOption !=S0 T0 then N0 else
 iR0 do {let (bC,cC):=(cK cE,cK e1);let mut (v,q,out):=(eN,pf.getUsedConstants,#[]);while !q.isEmpty
 do {let d:=q.back!;q:=q.pop;if sH v d then {continue};v:=sI v d;if oS (bC.find? d) then {
 out:=out.push d} else if let some ci:=cC.find? d then {if isUP ci||(ci.isAxiom&&!(
 mirror% allowedStd3Axioms).contains d) then {return N0};let p x (r:A _):=if sH v x then r else
 r.push x;let t:=ci.type.foldConsts q p;q:=(vT ci).elim t (·.foldConsts t p)} else {return N0} };
 return S0 out}) else N0;let (wF,eF):=(Elab.WF.eqnInfoExt.find? cE,cE.find?);if let some wi:=wF c
 then {let cP (x:X) (i t:Z) (v:A X):B:=iR0 do {let pl c nm n j:=let (f,a):=aF c;if (cN f)==
 some nm&&a.size==n then S0 (cM a[j]!) else N0;
 let rec pI
 | 0,c=>S0 c | k+1,c=>(pl c ``PSum.inr 3 2).bind (pI k);let rec pS k c:=if h : k+1<v.size
 then let (f,a):=aF c;(cN f)==S0 ``PSigma.mk&&a.size==4&&cM a[2]! ==v[k]&&pS (k+1) (cM a[3]!) else
 if h2 : k< v.size then c==v[k] else F0;let q:=pI i (cM x);pr (!v.isEmpty&&(if i+1<t then q.bind (pl
 · ``PSum.inl 3 2) else q).any (pS 0))};let nA:=dv.all.length;let iU (e:X) l:=iLP e l us;let wA {α}
 (m:MM α):=wT .all m;let wLD {α} n t (k:X→MM α):=wLD0 n t k;let fBT {α} e n (k:A X→X→MM α):=fBT e n
 k;let rec wR (gs:List N) (a:A (N×X)) k:MM (O (A N)):=if let g::rs:=gs then (eF g).elim (pN)
 fun ci=>wLD (`_fR++g) (iU ci.type ci.levelParams) fun f=>wR rs (a.push (g,f)) k else k a;return←(wR
 dv.all #[] fun rF=> lT (uv.value.replace fun e=>((cN e).bind isUnsafeRecName?).bind fun b=>(
 rF.find? (·.1==b)).map (·.2)) fun xs rhs=>do {let fS:=rF.foldl (init:=eV) (·.insert ·.2.fvarId!);
 let uF nm d ys:=(fun l0=>if let .const nr nrU:=(aF l0).1 then if gM cE nr== gM cE nm then (eF
 nr).elim l0 (fun ci=>if let .defnInfo v:=ci then hB (mN0 (v.value.instantiateLevelParams
 v.levelParams nrU) (gA l0)) else l0) else l0 else l0) (hB (mN0 (iU d.value d.levelParams) ys));
 let (fn,as):=aF (uF c dv xs);let fx?:=if fn.isConstOf ``WellFounded.fix&& as.size==6 then S0 (as[
 1]!,as[4]!,as[5]!) else if fn.isConstOf ``WellFounded.Nat.fix&&as.size==5 then S0 (as[1]!,as[3]!,
 as[4]!) else N0;if let (some (fM,fF,fA),some mI):=(fx?,dv.all.idxOf? c) then {if let .forallE _ fty
 _ _←iT (mkApp fF fA) then {let (fp,vn):=(wi.fixedParamPerms,wi.argsPacker.varNamess);
 let (nF,ps0):=(fp.numFixed,fp.perms);let mP:=ps0[mI]!;let (vA,fX):=(mP.pickVarying xs,mP.pickFixed
 xs);let vS:=vA.foldl (init:=eV) (·.insert ·.fvarId!);let pOk (p:Elab.FixedParamPerm) (vn:A N):=(
 let fs:=p.filterMap id;vn.size>0&& p.size==nF+vn.size&&fs.size==nF&&(aR0 nF).all fs.contains);
 if dv.all.eraseDups !=dv.all||ps0.size !=nA||vn.size !=nA||!(rL nA).all (fun i=>pOk ps0[i]! vn[
 i]!)||mP.size !=xs.size||!cP fA mI nA vA||!(rL (as.size-1)).all (!hFV vS as[·]!) then {return N0};
 for gI in [:nA] do {if gI !=mI then {let (g,gP):=(dv.all[gI]!,ps0[gI]!);if let (some (.defnInfo
 gD),some gW):=(eF g,wF g) then {let gF:=gW.fixedParamPerms;if gD.safety !=.safe|| gD.all !=dv.all||
 gD.levelParams !=dv.levelParams||gM cE g !=gM cE c||gF.numFixed !=nF||gF.perms !=ps0||
 gW.argsPacker.varNamess !=vn then {return N0};if !(← fBT (iU gD.type gD.levelParams) gP.size fun z
 _=>pr (z.size==gP.size&&(let (gFn,gAs):=aF ((uF g gD z).replaceFVars (gP.pickFixed z) fX);gFn==fn&&
 gAs.size== as.size&&(rL (as.size-1)).all (fun k=>gAs[k]! ==as[k]!)&&cP gAs[ as.size-1]! gI nA (
 gP.pickVarying z)))) then {return N0} } else {return N0} } };let rl?←(fBT fty (S0 2) fun ys _=>do {
 if ys.size<2 then {return N0};let rec up idx cy cm:MM (O X):=do {let u1 fi tup:=if let (some vn,
 some pm,some rf):=(vn[fi]?,ps0[fi]?,rF[fi]?) then (if vn.size== 0|| fX.size+vn.size !=pm.size then
 N0 else S0 (mN0 rf.2 (pm.buildArgs fX ((rL vn.size).foldl (init:=(#[],tup)) (fun (a,cr) k=>if k+1==
 vn.size then (a.push cr,cr) else (a.push (mkProj ``PSigma 0 cr),mkProj ``PSigma 1 cr))).1))) else
 N0;if idx+1>=nA then {return (u1 idx cy)};let ty←iT cy;let usP:=(gF ty).constLevels!;if let some (
 α,β):=ty.app2? ``PSum then {if let some lB←wLD `_l α (fun l=>(u1 idx l).mapM (mL #[l])) then {
 let rM←(wLD `_r β fun r=>mL #[r] (mkApp cm (mkApp3 (mC ``PSum.inr usP) α β r)).headBeta);
 if let some rB←wLD `_r β (fun r=> (·.mapM (mL #[r])) =<< up (idx+1) r rM) then {return (S0 (mN0 (mC
 ``PSum.casesOn ((← getLevel (mkApp cm cy).headBeta)::usP)) #[α,β,cm,cy,lB,rB]))} } };return N0};(
 ← up 0 ys[0]! fM).mapM (mL ys)});if let some rl:=rl? then {let (lS,b,wE):=(← wT .reducible (whnf (
 mkApp2 fF fA rl)),rF.map (·.2)++xs,wfE cE fS 1024);let vr p:=do {return (kP (←gE) (← mL b p) (← mF
 b (← mkEq lS rhs)))};let wL←wE lS rhs;if wL then {if kQ (←gE) (←gL) lS rhs then {if let some rs←vr
 (← mR rhs) then {return (some rs)} } };let pA (e:X):Simp.SimpM Simp.Step:=do {
 let ct:Simp.Step:=.continue;let mM x:MM _:=matchMatcherApp? x T0;if let some mA←mM e then {
 let (mn,mp,md,ma,an,mv,rm):=(mA.matcherName,mA.params,mA.discrs,mA.alts,mA.altNumParams,mA.motive,
 mA.remaining);if rm.isEmpty|| #[mp,md,rm[ 1:].toArray].any (·.any (hFV fS)) then {return ct};
 let aQ←(lBT rm[0]! 2 fun fy fb=>if fy.size != 2|| fb.containsFVar fy[1]!.fvarId! then pN else do {
 let v:=#[fy[0]!];return S0 (← iT fy[0]!,← mL v (← iT fb),← mL v fb)});let mQ←(lBT mv md.size fun mx
 mb=>if let .forallE _ _ b _:=mb then if mx.size==md.size&&!b.hasLooseBVar 0 then some<$>mL mx b
 else pN else pN);let rQ←(lT mv fun mx mb=>if let .forallE _ (.forallE bn bd (.forallE _ bd2 _ _) _)
 _ _:=mb then some<$>mL mx (.lam bn bd bd2 .default) else pN);let pb:=mn++ `_arg_pusher;let pO m:=(
 S0 (((privateHeader++m).num 0)++pb)).filter cE.contains;let ap?:=(some pb).filter cE.contains<|>pO
 ((mO cE c).getD cE.header.mainModule)<|>(mO cE mn).bind pO;if let (some (al,be,fP),some m',
 some rel,some ap):=(aQ,mQ,rQ,ap?) then {let pf←(wA<|mkAppOptM ap ((mp++#[m',al,be,fP,rel]++md++
 ma).map some));if let some (_,_,pR):=(← iT pf).eq? then {if let some rA←mM pR then {let k (
 a:MatcherApp):=(a.matcherName,a.params,a.discrs,a.alts.size,a.altNumParams);if k rA !=k mA||
 rA.motive !=m'||!rA.remaining.isEmpty then {return ct};if !(← ((rL ma.size).allM fun i=>lBT
 rA.alts[i]! an[i]! fun bs bR=>if bs.size !=an[i]! then pF else wE (mkApp (mN0 ma[i]! bs) rm[0]!)
 bR:MM B)) then {return ct};return .continue (S0 (← (Simp.Result.mk pR (S0 pf) F0).addExtraArgs rm[
 1:]))} } } };return ct};let r←(withConfig ({· with etaStruct:=.none})<|wA do {return (← Simp.main
 lS (← Simp.mkContext (config:={dsimp:=F0,etaStruct:=.none,letToHave:=F0,singlePass:=T0})) (
 methods:={pre:=pA})).1});let wR0←(wE r.expr rhs);let tS e (p0?:O X):=do {if kQ (←gE) (←gL) e rhs
 then {return←vr (← p0?.getDM (mR rhs))};nS do {let mv←(mM (← mkEq e rhs));if←(sK 24 mv.mvarId! #[])
 then {let p←iM mv;return←(vr (← p0?.elim (pr p) (mkEqTrans · p)))};pN} };if wR0 then {
 if let some rs←tS r.expr (S0 (← r.getProof)) then {return S0 rs}};if wL then {if let some rs←tS lS
 N0 then {return S0 rs} } } } };return N0})};let sF:=Elab.Structural.eqnInfoExt.find? cE;
 if let some si:=sF c then {if !dv.value.foldConsts F0 (fun n b=>b||isBRecOnRecursor cE n||(eF
 n matches some (.recInfo _))) then {return N0};if let some rP:=dv.all.foldlM (init:={}) (fun m g=>(
 sF g).map fun s=>(m.insert (mkUnsafeRecName g) s.recArgPos).insert g s.recArgPos) then {if !(← lT
 uv.value fun xs b=> if h : si.recArgPos<xs.size then cSD cE rP (eV.insert xs[si.recArgPos].fvarId!)
 {} #[] 2048 b else pF) then {return N0};if let some rs←(wM do try {if let some q←(getUnfoldEqnFor?
 (nonRec:=F0) c) then {let e1←gE;if let some (.thmInfo tv):=(e1.find? q).filter (·.levelParams==
 dv.levelParams) then {let t?←(fT tv.type fun ys eqB=>if let some (_,l,_):=eqB.eq? then (if l !=mN0
 cC ys then pN else some<$>(mkEq l (mN0 uS ys)>>=mF ys)) else pN);pr (t?.bind (kP e1 tv.value))}
 else pN} else pN} catch _=>pN) then {return S0 rs};return←(nS<|fT dv.type fun x _=>do {let q←(mkEq
 (mN0 cC x) (mN0 uS x).headBeta);let m←mM q;if←(sK 96 m.mvarId! (x[si.recArgPos]?.elim #[] (#[
 ·.fvarId!]))) then {return (kP (←gE) (←mL x (←iM m)) (←mF x q))};pN})} };pN} } catch _=> pN} }
def locCafsOf (pe : E) (peC : K) : A (N × N) := iR0 do
  let imp := impureExt.getState pe
  let isC n := oN (gM pe n) && !iMM0 pe n && !(oN (peC.find? n) && isClosedTermName pe n) &&
    !LCNF.isSimpleGroundDecl pe n && ((fIR pe n matches some (.fdecl _ #[] ..)) ||
      (imp.find? n).any (·.params.isEmpty))
  let add (st : NS × A (N × N)) n := if sH st.1 n || !isC n then st else
    (sI st.1 n, st.2.push (n, if oS (peC.find? n) then n else rO peC (atT n)))
  let s1 := (IR.getDecls pe).foldl (fun st d => add st d.name)
    ((LCNF.declOrderExt.getState pe).1.foldl add (eN, #[]))
  return (imp.foldl (fun st n _ => add st n) s1).2
partial def isStaticGroundIR (eP : E) (fl : Z) : F → B
  | .vdecl _ _ (.lit _) k | .vdecl _ _ (.ctor _ _) k | .vdecl _ _ (.pap _ _) k
  | .vdecl _ _ (.box _ _) k | .inc _ _ _ _ k | .dec _ _ _ _ k => isStaticGroundIR eP fl k
  | .vdecl _ _ (.fap g #[]) k => fl > 0 && (match fIR eP g with
      | some (.fdecl _ #[] _ bg _) => isStaticGroundIR eP (fl - 1) bg | _ => F0) &&
    isStaticGroundIR eP fl k
  | .ret _ => T0 | _ => F0
partial def irPureNoAp (isStd : N → B) (cl0 : HashSet Z) (faps0 : A N) :
    F → O (A N)
  | .vdecl v _ e k =>
    let argCl (ys : A IR.Arg) := ys.any fun | .var x => cl0.contains x.idx | .erased => F0
    match e with
    | .ap _ _ => N0
    | .pap _ _ => irPureNoAp isStd (cl0.insert v.idx) faps0 k
    | .ctor _ ys | .reuse _ _ _ ys =>
      irPureNoAp isStd (if argCl ys then cl0.insert v.idx else cl0) faps0 k
    | .proj _ x => irPureNoAp isStd (if cl0.contains x.idx then cl0.insert v.idx else cl0) faps0 k
    | .fap f ys =>
      if isStd f then
        if argCl ys then N0 else irPureNoAp isStd cl0 (faps0.push f) k
      else irPureNoAp isStd (cl0.insert v.idx) (faps0.push f) k
    | _ => irPureNoAp isStd cl0 faps0 k
  | .jdecl _ ps v k =>
    let cl1 := ps.foldl (init := cl0) fun s p =>
      if p.ty matches .object | .tobject then s.insert p.x.idx else s
    match irPureNoAp isStd cl1 faps0 v with
    | some f1 => irPureNoAp isStd cl0 f1 k | none => N0
  | .case _ _ _ as =>
    as.foldlM (init := faps0) fun acc a => irPureNoAp isStd cl0 acc a.body
  | x => if x.isTerminal then S0 faps0 else irPureNoAp isStd cl0 faps0 x.body
def isClosedAuxNm : N → B
  | .str p s => s.startsWith "_closed_" || isClosedAuxNm p
  | .num p _ => isClosedAuxNm p | .anonymous => F0
def stripAuxS : N → N
  | .str p "_redArg" | .str p "_boxed" => stripAuxS p
  | n => n
def locMetaCafsOf (pe : E) (peC : K) : A (N × N) := iR0 do
  let imp := impureExt.getState pe
  let isC n := oN (gM pe n) && iMM0 pe n && !hasInitAttr pe n &&
    !(oN (peC.find? n) && isClosedTermName pe n) && !LCNF.isSimpleGroundDecl pe n &&
    ((fIR pe n matches some (.fdecl _ #[] ..)) || (imp.find? n).any (·.params.isEmpty))
  let add (st : NS × A (N × N)) n := if sH st.1 n || !isC n then st else
    (sI st.1 n, st.2.push (n, if oS (peC.find? n) then n else rO peC (atT n)))
  let s1 := (IR.getDecls pe).foldl (fun st d => add st d.name)
    ((LCNF.declOrderExt.getState pe).1.foldl add (eN, #[]))
  return (imp.foldl (fun st n _ => add st n) s1).2
def irExecDeps (eP : E) (cP : K) (isStd : N → B) (c : N) : O (A N) := iR0 do
  let mut (q, sn, out) : A N × NS × A N := (#[c], eN, #[])
  while !aE q do
    let x := q.back!; q := q.pop
    if sH sn x then continue
    sn := sI sn x
    let some (.fdecl _ xs _ bd _) := fIR eP x | return N0
    if hasBadIRSet {} bd then return N0
    let cl0 := xs.foldl (init := ({} : HashSet Z)) fun s p =>
      if p.ty matches .object | .tobject then s.insert p.x.idx else s
    let some fs := irPureNoAp isStd cl0 #[] bd | return N0
    for f in fs do
      if (f == ``getObjTagNat || #[``Array.getInternalBorrowed, ``Array.get!InternalBorrowed,
          ``Array.ugetBorrowed].contains f) && isStd f then continue
      let f0 := match f with
        | .str b "_override" =>
          if isStd f && (mirror% classifySpecialImpl) (fun _ => T0) (mO eP) b f == 4 then b else f
        | _ => f
      let fBase := stripAuxS f0
      if oS (cP.find? f0) then out := out.push f0
      else if isStd f then
        if oS (cP.find? fBase) then out := out.push fBase
        else if zI f || zI fBase || (mirror% isPanicLeaf) f || (mirror% isPanicLeaf) fBase ||
            (mO eP f).any (fun m => (mirror% isImpureDeadSysDecl) m f ||
              (mirror% isImpureDeadSysDecl) m fBase) then
          return N0
      else if (match fIR eP f with
          | some (.fdecl _ #[] _ bf _) => isStaticGroundIR eP 8 bf | _ => F0) then
        continue
      else if isClosedAuxNm f then
        if !sH sn f then q := q.push f
      else
        let own := rO cP (atT f)
        if oS (cP.find? own) then
          if own != c then out := out.push own
          if !sH sn f then q := q.push f
        else return N0
  return S0 out
def chkMetaCafStk (eP : E) (cP : K) (iI iSE srE : NS) (cCs : H N (A C)) (allowLocImp : B)
    (fbE? : O E) (roots : A N) : O N := iR0 do
  let iPL := mirror% isPanicLeaf
  let mut (mStk, mVis) : A N × NS := (roots, eN)
  while !aE mStk do
    let c := mStk.back!; mStk := mStk.pop; if sH mVis c then continue else mVis := sI mVis c
    let (eC, cC, ci) ← match cP.find? c with
      | some ci => pure (eP, cP, ci)
      | none => match fbE? with
        | some fe => match (cK fe).find? c with
          | some ci => pure (fe, cK fe, ci) | none => return S0 c
        | none => return S0 c
    let isSpec4 := match c with
      | .str b "_override" =>
        mH srE eC c && (mirror% classifySpecialImpl) (fun _ => T0) (mO eC) b c == 4
      | _ => F0
    if isSpec4 then continue
    if mH srE eC c then
      let isTy : X → B := fun e =>
        let rec goT : X → B | .forallE _ _ b _ => goT b | .sort _ => T0 | _ => F0; goT e
      let tyC := isTy ci.type
      let badAx := ci.isAxiom && !(ci matches .opaqueInfo _) &&
        (gK eC c).all (fun k => k != .defn && k != .thm && k != .opaque) &&
        !aH (mirror% allowedStd3Axioms) c
      let badTy := !(tyC || (ci matches .inductInfo _ | .ctorInfo _)) &&
        ci.type.foldConsts F0 (fun d b => b || (mirror% isBadDeadSysTypeConst) d)
      if badAx || ci.isUnsafe || (!tyC && (mO eC c).any ((mirror% isImpureDeadSysDecl) · c)) ||
          badTy then
        return S0 c
      continue
    if (impureExt.getState eC).contains c && (!allowLocImp || oS (gM eC c)) then return S0 c
    let isPDefM := ci matches .defnInfo { safety := .partial, .. }
    let isOpM := (ci matches .opaqueInfo _) || gK eC c == S0 .opaque
    if ci.isUnsafe || iPL c || iEx eC c || isPDefM || isOpM then return S0 c
    if let some im := gB eC c then if !iCI eC cC c im ci then return S0 c
    if let some es := cCs[c]? then
      for e in es do if !mH iI eC e.thmName || !mH iI eC e.toDeclName then return S0 c
    if ci.isAxiom && !(ci matches .opaqueInfo _) &&
        (gK eC c).all (fun k => k != .defn && k != .thm && k != .opaque) &&
        !aH (mirror% allowedStd3Axioms) c then return S0 c
    if let some (.fdecl _ _ _ bd _) := fIR eC c then if hasBadIRSet {} bd then return S0 c
    let sP := (mirror% isPartialPanicSiteName) (sH iI) (mO eC) c (sH iSE)
    let p0 d (s : A N) := if sH mVis d then s else s.push d
    let s1 := ci.type.foldConsts mStk p0
    let mIr? := if oN (gB eC c) && (cCs[c]?.all aE) then irExecDeps eC cC (mH srE eC) c else N0
    match mIr? with
    | some ds => mStk := ds.foldl (fun s d => if sP && iPL d then s else p0 d s) s1
    | none =>
      let mut s2 := (vT ci).elim s1 (·.foldConsts s1 fun d s => if sP && iPL d then s else p0 d s)
      let mut (iq, isn) : A N × NS := (#[c], eN)
      while !aE iq do
        let x := iq.back!; iq := iq.pop; if sH isn x then continue else isn := sI isn x
        if let some (.fdecl _ _ _ bx _) := fIR eC x then
          if hasBadIRSet {} bx then return S0 x
          for cal in (rSc F0 bx).1 do
            if (cal == ``getObjTagNat && mH srE eC cal) || (mH iI eC cal &&
                #[``Array.getInternalBorrowed, ``Array.get!InternalBorrowed,
                  ``Array.ugetBorrowed].contains cal) then continue
            let cBase := stripAuxS cal
            if oS (cC.find? cal) then
              if !(sP && iPL cal) then s2 := p0 cal s2
            else if mH srE eC cal then
              if oS (cC.find? cBase) then
                if !(sP && iPL cBase) then s2 := p0 cBase s2
              else if zI cal || zI cBase || ((iPL cal || iPL cBase) && !sP) ||
                  (mO eC cal).any (fun m => (mirror% isImpureDeadSysDecl) m cal ||
                    (mirror% isImpureDeadSysDecl) m cBase) then return S0 cal
            else if oS (fIR eC cal) then
              let own := rO cC (atT cal)
              if oS (cC.find? own) && mH srE eC own &&
                  (cal == own || cAx own (atT cal) || cAx own cal) then
                s2 := p0 own s2
              else
                if !sH isn cal then iq := iq.push cal
                if !isClosedAuxNm cal then
                  if oS (cC.find? own) then s2 := p0 own s2 else return S0 cal
            else return S0 cal
      mStk := s2
  return N0
private partial def hasUnreachMonoE : LC .pure → B
  | .unreach _ => T0
  | .let _ k => hasUnreachMonoE k
  | .fun d k | .jp d k => hasUnreachMonoE d.value || hasUnreachMonoE k
  | .cases cs => cs.alts.any fun | .alt _ _ b => hasUnreachMonoE b | .default b => hasUnreachMonoE b
  | .return _ | .jmp _ _ => F0

/-- Fast O(N) Park-induction verifier for `functionSummariesExt` (`zF`, zero `LCNF.compile`). -/
partial def chkAllZfSound (eP : E) (srE : NS) (locOnly : B := F0) (sk : N → B := fun _ => F0) :
    O N := iR0 do
  let cP := cK eP
  let isZeroCtorTy (ty : X) : B :=
    match ty.getAppFn.constName?.bind (kF cP) with
    | some (.inductInfo iv) => iv.numCtors == 0
    | _ => F0
  let mut zfMap : H N SumVal := {}
  let mut targets : A (N × SumVal) := #[]
  for (k, v) in (gSt zF.toEnvExtension eP).state.1 do
    if v != .top then
      if !wfSumVal v then return S0 k
      zfMap := zfMap.insert k v; targets := targets.push (k, v)
  if locOnly && aE targets then
    let mut needLocMono := F0
    for (_, d) in (zM.getState eP).toList do
      if !iMM0 eP d.name && !iMM0 eP (rO cP (atT d.name)) then
        if let .code cd := d.value then
          if hasUnreachMonoE cd then needLocMono := T0; break
    if !needLocMono then return N0
  for i in [:(mN eP).size] do
    let m := (mN eP)[i]!; let isStd := sH srE m || sk m
    for (k, v) in zF.getModuleEntries eP i ++ zF.getModuleIREntries eP i do
      if v != .top then
        if !isStd && !wfSumVal v then return S0 k
        zfMap := zfMap.insert k v
        if !locOnly && !isStd then targets := targets.push (k, v)
  let rec joinV (d : Z) (a b : SumVal) : SumVal :=
    match d, a, b with
    | 0, _, _ => .top | _, .bot, x => x | _, x, .bot => x | _, .top, _ | _, _, .top => .top
    | d + 1, .ctor c1 a1, .ctor c2 a2 =>
      if c1 == c2 && a1.size == a2.size then
        .ctor c1 ((aR0 a1.size).map fun i => joinV d a1[i]! a2[i]!)
      else .choice [.ctor c1 a1, .ctor c2 a2]
    | d + 1, .choice xs, .ctor c a =>
      let rec ins : List SumVal → List SumVal
        | [] => [.ctor c a]
        | .ctor c0 a0 :: rs =>
          if c0 == c && a0.size == a.size then
            .ctor c ((aR0 a.size).map fun i => joinV d a0[i]! a[i]!) :: rs
          else .ctor c0 a0 :: ins rs
        | x :: rs => x :: ins rs
      let res := ins xs; .choice res
    | d + 1, .ctor c a, .choice ys => joinV (d + 1) (.choice ys) (.ctor c a)
    | d + 1, .choice xs, .choice ys => xs.foldl (joinV d) (.choice ys)
  let rec valLe (v1 v0 : SumVal) : B :=
    match v1, v0 with
    | .bot, _ => T0 | _, .top => T0
    | .choice xs, v0 => xs.all (valLe · v0)
    | .ctor c1 a1, .choice ys => ys.any (valLe (.ctor c1 a1) ·)
    | .ctor c1 a1, .ctor c0 a0 =>
      if c1 == c0 then
        a1.size == a0.size && (rL a1.size).all fun i => valLe a1[i]! a0[i]!
      else match c1 with
        | .num (.str .anonymous "_lit") n =>
          if c0 == ``Nat.zero then n == 0 && a0.isEmpty
          else if c0 == ``Nat.succ then
            n > 0 && a0.size == 1 && valLe (.ctor (.num `_lit (n - 1)) #[]) a0[0]!
          else match cP.find? c0 with
            | some (.ctorInfo cv) => cv.numFields == 0 && cv.cidx == n && a0.isEmpty | _ => F0
        | _ => F0
    | _, _ => F0
  let getLay (cn : N) := Std3GuardCEmit.computeCtorLayoutE cP cn
  let mkIRCt (ci : IR.CtorInfo) (as : A SumVal) : SumVal :=
    match getLay ci.name, cP.find? ci.name with
    | some (nO, nU, sc, flds), some (.ctorInfo cv) =>
      if nO == ci.size && nU == ci.usize && sc == ci.ssize && flds.size == cv.numFields then
        .ctor ci.name (flds.map fun (knd, idx) => if knd == 0 then as[idx]?.getD .top else .top)
      else .top
    | none, some (.ctorInfo cv) =>
      if ci.usize == 0 && ci.ssize == 0 && as.size == cv.numFields then .ctor ci.name as else .top
    | _, _ => .top
  let setIRCtU (cn : N) (fs : A SumVal) (uIdx : Z) (v : SumVal) : A SumVal :=
    match getLay cn with
    | some (_, _, _, flds) => match flds.findIdx? fun (knd, i) => knd == 1 && i == uIdx with
      | some f => if f < fs.size then fs.set! f v else fs | none => fs
    | none => fs
  let setIRCtS (cn : N) (fs : A SumVal) (wIdx bOff : Z) (v : SumVal) : A SumVal :=
    match getLay cn with
    | some (nO, nU, _, flds) =>
      if wIdx == nO + nU then
        match flds.findIdx? fun (knd, off) => knd == 2 && off == bOff with
        | some f => if f < fs.size then fs.set! f v else fs | none => fs
      else fs
    | none => fs
  let projIRCt (cn : N) (fs : A SumVal) (knd a b : Z) : SumVal :=
    match getLay cn with
    | some (nO, nU, _, flds) =>
      let idx? :=
        if knd == 0 then flds.findIdx? fun (k, i) => k == 0 && i == a
        else if knd == 1 then flds.findIdx? fun (k, i) => k == 1 && i == a
        else if a == nO + nU then flds.findIdx? fun (k, off) => k == 2 && off == b
        else N0
      match idx? with | some f => fs[f]?.getD .top | none => .top
    | none => if knd == 0 then fs[a]?.getD .top else .top
  let rec evalClosed (fuel : Z) (k : N) : SumVal :=
    if fuel == 0 then zfMap[k]?.getD .top
    else match fIR eP k with
      | some (.fdecl _ #[] _ bd _) =>
        let rec goC (ve : H Z SumVal) : F → SumVal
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
  let uMerge (a b : HashSet (N × N)) : HashSet (N × N) :=
    if a.isEmpty then b else if b.isEmpty then a else a.fold (·.insert ·) b
  let rec evalMono (ve : H V SumVal) (natZ : HashSet V) (jpIn : H V (A SumVal)) (tag : N × N)
      (c : LC .pure) : SumVal × HashSet (N × N) × H V (A SumVal) :=
    let argV : LCNF.Arg .pure → SumVal | .fvar x => ve[x]?.getD .top | _ => .top
    let isLit0 (a : LCNF.Arg .pure) : B := match argV a with | .ctor ``Nat.zero #[] => T0 | _ => F0
    match c with
    | .let d k =>
      let natZ' := match d.value with
        | .const ``Nat.decEq _ #[a, b] =>
          if isLit0 a || isLit0 b then natZ.insert d.fvarId else natZ
        | _ => natZ
      let v : SumVal := match d.value with
        | .const n _ as => match cP.find? n with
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
        let veU := (rL d.params.size).foldl (init := ve) fun m i =>
          m.insert d.params[i]!.fvarId (avs[i]?.getD .top)
        let (ru, uu, jp2) := evalMono veU natZ (jp1.erase d.fvarId) tag d.value
        (joinV 8 rk ru, uMerge uk uu, jp2)
    | .jmp j ys =>
      let yVs := ys.map argV
      let mg := match jpIn[j]? with
        | none => yVs
        | some pr0 => (aR0 (max pr0.size yVs.size)).map fun i =>
          joinV 8 (pr0[i]?.getD .bot) (yVs[i]?.getD .bot)
      (.bot, {}, jpIn.insert j mg)
    | .cases cs =>
      let ctorLitM (c cn : N) : B :=
        if c == cn then T0
        else match c with
          | .num (.str .anonymous "_lit") n =>
            if cn == ``Nat.zero then n == 0 else if cn == ``Nat.succ then n > 0
            else match cP.find? cn with
              | some (.ctorInfo cv) => cv.numFields == 0 && cv.cidx == n | _ => F0
          | _ => F0
      let isValidLit (n : Z) : B :=
        cs.typeName == ``Nat || match cP.find? cs.typeName with
          | some (.inductInfo iv) => iv.ctors.any fun cn => match cP.find? cn with
              | some (.ctorInfo cv) => cv.numFields == 0 && cv.cidx == n | _ => F0
          | _ => F0
      let xv0 := ve[cs.discr]?.getD .top
      let xv := match xv0 with
        | .ctor (.num (.str .anonymous "_lit") n) _ => if isValidLit n then xv0 else .top
        | .choice vs =>
          if vs.any fun | .ctor (.num (.str .anonymous "_lit") n) _ => !isValidLit n | _ => F0
          then .top else xv0
        | _ => xv0
      let cM (cn : N) : B := match xv with
        | .bot => F0 | .top => T0 | .ctor c _ => ctorLitM c cn
        | .choice vs => vs.any fun | .ctor c _ => ctorLitM c cn | _ => T0
      let hD : B := match xv with
        | .bot => F0 | .top => T0
        | .ctor c _ => !cs.alts.any fun | .alt cn _ _ => ctorLitM c cn | .default _ => F0
        | .choice vs => vs.any fun
          | .ctor c _ => (!cs.alts.any fun | .alt cn _ _ => ctorLitM c cn | .default _ => F0)
          | _ => T0
      cs.alts.foldl (init := (.bot, {}, jpIn)) fun (accV, accU, accJp) alt => match alt with
        | .alt cn ps ab =>
          if !cM cn || ps.any (fun p => isZeroCtorTy p.type) then (accV, accU, accJp) else
            let fv? : O (A SumVal) := match xv with
              | .ctor c as => if c == cn then S0 as else N0
              | .choice vs => match vs.find? fun | .ctor c _ => c == cn | _ => F0 with
                | some (.ctor _ as) => S0 as | _ => N0
              | _ => N0
            let ve1 := (rL ps.size).foldl (init := ve) fun m i =>
              m.insert ps[i]!.fvarId ((fv?.bind (·[i]?)).getD .top)
            let ve2 := ve1.insert cs.discr (.ctor cn (fv?.getD (Array.replicate ps.size .top)))
            let aTag : N × N := if cs.typeName == ``Bool && natZ.contains cs.discr then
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
    | .unreach _ => (.bot, ({} : HashSet (N × N)).insert tag, jpIn)
  let rec isPureReuseBr : F → B
    | .set _ _ _ k | .setTag _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
    | .inc _ _ _ _ k | .dec _ _ _ _ k | .del _ k => isPureReuseBr k
    | .jmp _ _ | .ret _ => T0 | _ => F0
  let rec evalIR (ve : H Z SumVal) (jpIn : H Z (A SumVal)) (shV : HashSet Z) (b : F) :
      SumVal × H Z (A SumVal) :=
    match b with
    | .vdecl v _ e k =>
      let (val, shV') : SumVal × HashSet Z := match e with
        | .ctor ci as | .reuse _ ci _ as =>
          (mkIRCt ci (as.map fun | .var x => ve[x.idx]?.getD .top | .erased => .top), shV)
        | .proj i x => (match ve[x.idx]?.getD .top with
          | .ctor cn fs => projIRCt cn fs 0 i 0 | _ => .top, shV)
        | .uproj i x => (match ve[x.idx]?.getD .top with
          | .ctor cn fs => projIRCt cn fs 1 i 0 | _ => .top, shV)
        | .sproj w b x => (match ve[x.idx]?.getD .top with
          | .ctor cn fs => projIRCt cn fs 2 w b | _ => .top, shV)
        | .fap g as =>
          let sv := if as.isEmpty && isClosedAuxNm g then evalClosed 8 g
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
        let (veU, shU) := (rL xs.size).foldl (init := (ve, shV)) fun (m, s) i =>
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
        | some pr0 => (aR0 (max pr0.size yVs.size)).map fun i =>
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
        | _, _ => F0
      if isR then match alts[1]! with | .ctor _ ab => evalIR ve jpIn shV ab | _ => (.top, jpIn)
      else
        let xv := ve[x.idx]?.getD .top
        let cM (ci : IR.CtorInfo) : B := match xv with
          | .bot => F0 | .top => T0
          | .ctor c _ => c == ci.name || c == Name.num `_lit ci.cidx
          | .choice vs => vs.any fun
            | .ctor c _ => c == ci.name || c == Name.num `_lit ci.cidx | _ => T0
        let hD : B := match xv with
          | .bot => F0 | .top => T0
          | .ctor c _ => !alts.any fun
            | .ctor ci _ => ci.name == c || Name.num `_lit ci.cidx == c | .default _ => F0
          | .choice vs => vs.any fun
            | .ctor c _ => !alts.any fun
              | .ctor ci _ => ci.name == c || Name.num `_lit ci.cidx == c | .default _ => F0
            | _ => T0
        alts.foldl (init := (.bot, jpIn)) fun (accV, accJp) alt => match alt with
          | .ctor ci ab =>
            if !cM ci then (accV, accJp) else
              let nFlds := match cP.find? ci.name with
                | some (.ctorInfo cv) => cv.numFields | _ => ci.size
              let ve1 := match xv with
                | .ctor c _ => if c == ci.name then ve else
                  ve.insert x.idx (.ctor ci.name (Array.replicate nFlds .top))
                | .choice vs => match vs.find? fun | .ctor c _ => c == ci.name | _ => F0 with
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
    let mDecl? := (zM.getState eP).find? k <|> gD eP zM k
    match mDecl? with
    | some { value := .code cd, .. } =>
      if !valLe (evalMono {} {} {} (.anonymous, .anonymous) cd).1 v0 then return S0 k
    | _ => match fIR eP k with
      | some (.fdecl _ _ _ bd _) =>
        if !valLe (evalIR {} {} {} bd).1 v0 then return S0 k
      | _ => return S0 k
  -- `[R312-P0-2]` / `[R9-P0-3]` / `[R313-P1-1]` Layer 1: verify no live `.unreach` was injected
  -- into `monoExt` (per-`(typeName, altCtor)` check, no coarse whole-function `baseHasU` skip!).
  let baseUSites (nm : N) : HashSet (N × N) :=
    let goB (x : N) (acc : HashSet (N × N)) : HashSet (N × N) :=
      match (zB.getState eP).find? x <|> gD eP zB x with
      | some { value := .code bc, .. } =>
        if !hasUnreachMonoE bc then acc
        else uMerge acc (evalMono {} {} {} (.anonymous, .anonymous) bc).2.1
      | _ => acc
    goB (rO cP (atT nm)) (goB (stripAuxS nm) (goB nm {}))
  let chkMonoDecl (d : LD .pure) : O N :=
    if iMM0 eP d.name || iMM0 eP (rO cP (atT d.name)) ||
        d.params.any (fun p => isZeroCtorTy p.type) then N0
    else match d.value with
      | .code cd =>
        if !hasUnreachMonoE cd then N0
        else
          let uM := (evalMono {} {} {} (.anonymous, .anonymous) cd).2.1
          if uM.isEmpty then N0
          else
            let uB := baseUSites d.name
            if uM.any (!uB.contains ·) then S0 d.name else N0
      | _ => N0
  if !locOnly then
    for h : i in [:eP.header.moduleNames.size] do
      let m := eP.header.moduleNames[i]
      if sH srE m || sk m then continue
      for d in zM.getModuleEntries eP i do
        if let some bad := chkMonoDecl d then return S0 bad
  for (_, d) in (zM.getState eP).toList do
    if let some bad := chkMonoDecl d then return S0 bad
  return N0

private def isDangerCompModE (eP : E) (_sr : NS) (m : N) : B :=
  Std3GuardCEmit.isDangerCompModE eP m fun i =>
    IR.declMapExt.getModuleEntries eP i ++ IR.declMapExt.getModuleIREntries eP i

private def clearAllDangerExtE {α γ : Type} (ext : P α α (PHashMap N γ)) (env : E)
    (isDangerMod : Z → B) (pred : N → B) (getNm : α → N) : E :=
  let ee := ext.toEnvExtension
  let s := ee.getState (asyncMode := .sync) env
  let imp' := s.importedEntries.mapIdx fun mi arr =>
    if isDangerMod mi then arr.filter fun a => !pred (getNm a) else arr
  let st' := s.state.foldl (init := ({} : PHashMap N γ)) fun m k v =>
    if pred k then m else m.insert k v
  ee.setState (asyncMode := .sync) (log := .unlogged) env
    { s with importedEntries := imp', state := st' }

private def finExtsE (env : E) (sr : NS) : IO E := Std3GuardCInit.finMetaExtsC env sr false

private def stdRedArgTargetE (env : E) (sr : NS) (f : N) : O (N × A B) :=
  if !mH sr env f then N0
  else
    let rNm := f.str "_redArg"
    match fIR env f with
    | some (.fdecl _ xs _ (.vdecl r _ (.fap g ys) (.ret (.var r'))) _) =>
      if g == rNm && r == r' && ys.size < xs.size then
        let keep := xs.map fun p => ys.any fun | .var v => v == p.x | .erased => F0
        let keptXs := (rL xs.size).filterMap fun k =>
          if keep[k]! then S0 (IR.Arg.var xs[k]!.x) else N0
        if keptXs.toArray == ys then S0 (rNm, keep) else N0
      else N0
    | _ => N0

private partial def hoistScCtorE (env : E) (sr : NS) (b : F) : F :=
  let normFap (f : N) (xs : A IR.Arg) : IR.Expr :=
    match stdRedArgTargetE env sr f with
    | some (rNm, keep) =>
      if xs.size == keep.size && (rL xs.size).all (fun k => keep[k]! || xs[k]! == .erased) then
        .fap rNm ((rL xs.size).filterMap (fun k => if keep[k]! then S0 xs[k]! else N0)).toArray
      else .fap f xs
    | none => .fap f xs
  let rec peel (x : F) (sc : A (IR.VarId × IR.IRType × IR.CtorInfo)) :
      A (IR.VarId × IR.IRType × IR.CtorInfo) × F := match x with
    | .vdecl v t (.ctor ci #[]) k =>
      if ci.size == 0 && ci.usize == 0 && ci.ssize == 0 then peel k (sc.push (v, t, ci))
      else let (s2, k2) := peel k sc; (s2, .vdecl v t (.ctor ci #[]) k2)
    | .vdecl v t (.fap f xs) k => let (s2, k2) := peel k sc; (s2, .vdecl v t (normFap f xs) k2)
    | .vdecl v t e k => let (s2, k2) := peel k sc; (s2, .vdecl v t e k2)
    | .jdecl j ps u k => let (s2, k2) := peel k sc; (s2, .jdecl j ps (hoistScCtorE env sr u) k2)
    | .case n v t as => (sc, .case n v t (as.map fun a => a.setBody (hoistScCtorE env sr a.body)))
    | _ => if x.isTerminal then (sc, x) else let (s2, k2) := peel x.body sc; (s2, x.setBody k2)
  let (sc, rest) := peel b #[]
  let scS := sc.qsort fun a b => a.2.2.cidx < b.2.2.cidx ||
    (a.2.2.cidx == b.2.2.cidx && a.2.2.name.toString < b.2.2.name.toString)
  scS.foldr (init := rest) fun (v, t, ci) acc => .vdecl v t (.ctor ci #[]) acc

private def chkScopedIRE (env : E) (sr : NS) (os : A N) (needFin : B := F0)
    (ePub? : O E := N0) (locOnly : B := F0) : IO (A (N × N × N)) := do
  let env0 := env.setExporting F0
  let cP := cK env0
  let mns := mN env0
  let skipSelf (m : N) : B :=
    sH sr m || m == `LeanQbe.T.Native.Std3GuardElab || m == `LeanQbe.T.Native.Std3GuardC ||
    m == `LeanQbe.T.Native.Std3GuardCEmit || m == `LeanQbe.T.Native.Std3GuardCInit
  let mut dangerMods : NS := eN
  let mut dangerIdxs : HashSet Z := {}
  if !skipSelf env0.header.mainModule && isDangerCompModE env0 sr env0.header.mainModule then
    dangerMods := sI dangerMods env0.header.mainModule
  for i in [:mns.size] do
    let m := mns[i]!
    if !skipSelf m && isDangerCompModE env0 sr m then
      dangerMods := sI dangerMods m; dangerIdxs := dangerIdxs.insert i
  let isDangerDecl (c : N) : B :=
    let m := (mO env0 c).getD env0.header.mainModule
    oN (gM env0 c) || (!locOnly && sH dangerMods m)
  let isCtorIdxImplTgt (c : N) : B := match c with
    | .str base "_impl" => gB env0 base == some c && (cP.find? base).any (iCI env0 cP base c)
    | _ => F0
  let auxIRNms (c : N) : A N := #[c.str "_redArg", c.str "_boxed", (c.str "_redArg").str "_boxed"]
  let isCompDef (c : N) : B :=
    let m := (mO env0 c).getD env0.header.mainModule
    !skipSelf m && !iMM0 env0 c && !iEx env0 c && oN (gB env0 c) &&
    ((fIR env0 c matches some (.fdecl ..)) || (auxIRNms c).any (fIR env0 · matches some (.fdecl ..))
      || oS (gD env0 zB c) || oS (gD env0 zM c)) &&
    match env0.find? c with
    | some (.defnInfo dv) =>
      let asyncSp := oN (gM env0 c) &&
        dv.value.foldConsts F0 fun d b => b || (oN (env0.find? d) && oS (cP.find? d) && iSC env0 d)
      (dv.safety == .safe || isCtorIdxImplTgt c) && !asyncSp
    | _ => F0
  let mut (todoSet, seeds, indSet) : NS × A N × NS := (eN, #[], eN)
  let addSeed (c : N) (ts : NS) (qs : A N) : NS × A N :=
    if isDangerDecl c && !sH ts c && isCompDef c then (sI ts c, qs.push c) else (ts, qs)
  for o in os do
    if let some im := gB env0 o then
      if isCtorIdxImplTgt im then let (t, s) := addSeed im todoSet seeds; todoSet := t; seeds := s
    let (t, s) := addSeed o todoSet seeds; todoSet := t; seeds := s
    if isDangerDecl o then match env0.find? o with
      | some (.inductInfo iv) => for ia in iv.all do indSet := sI indSet ia
      | some (.ctorInfo cv) => if let some (.inductInfo iv) := env0.find? cv.induct then
          for ia in iv.all do indSet := sI indSet ia
      | _ => pure ()
  let depsOf (m : N) : A N :=
    let a := match env0.find? m with | some (.defnInfo dv) => dv.value.getUsedConstants | _ => #[]
    match env0.find? (m ++ `_unsafe_rec) with
    | some (.defnInfo uv) => a ++ uv.value.getUsedConstants | _ => a
  if aE seeds then return #[]
  let mut q : A N := seeds
  while !aE q do
    let x := q.back!; q := q.pop
    if let some (.defnInfo dv) := env0.find? x then
      for g in dv.all do let (t, s) := addSeed g todoSet q; todoSet := t; q := s
      for d in dv.value.foldConsts (#[] : A N) fun d a => a.push d do
        if let some im := gB env0 d then
          if isCtorIdxImplTgt im then let (t, s) := addSeed im todoSet q; todoSet := t; q := s
        let (t, s) := addSeed d todoSet q; todoSet := t; q := s
        if isDangerDecl d then match env0.find? d with
          | some (.inductInfo iv) => for ia in iv.all do indSet := sI indSet ia
          | some (.ctorInfo cv) => if let some (.inductInfo iv) := env0.find? cv.induct then
              for ia in iv.all do indSet := sI indSet ia
          | _ => pure ()
  let scKey := (← searchPathRef.get, env0.header.mainModule, mns,
    env0.header.moduleData.map (·.constNames.size))
  let (locIR, locB, locM) := (IR.declMapExt.getState env0, zB.getState env0, zM.getState env0)
  let hasLocImpOvr : B :=
    (locIR.foldl (init := F0) fun b k _ => b || oS (gM env0 (rO cP (atT k)))) ||
    (locB.foldl (init := F0) fun b k _ => b || oS (gM env0 (rO cP (atT k)))) ||
    (locM.foldl (init := F0) fun b k _ => b || oS (gM env0 (rO cP (atT k))))
  let okSet : NS ← if !hasLocImpOvr then
      (← scOkCa.atomically (return (← get)[scKey]?)).getD eN |> pure
    else pure eN
  let isCachedImp (c : N) : B := !hasLocImpOvr && oS (gM env0 c) && sH okSet c
  let runTodo : A N := todoSet.toArray.filter (!isCachedImp ·)
  if aE runTodo then return #[]
  let runSet : NS := runTodo.foldl sI eN
  -- Build mutual-group DAG and topologically sort so helpers compile BEFORE callers.
  let repOf (c : N) : N := match cP.find? c with
    | some (.defnInfo dv) => dv.all.headD c | _ => c
  let mut (grpMap, allReps) : H N (A N) × A N := ({}, #[])
  for c in runTodo do
    let r := repOf c
    if !grpMap.contains r then
      let mems : A N := match cP.find? r with
        | some (.defnInfo dv) => dv.all.toArray.filter (sH runSet) | _ => #[r]
      grpMap := grpMap.insert r mems; allReps := allReps.push r
  let (impReps, locReps0) := allReps.partition fun r => oS (gM env0 r)
  let mut (vis, sortedLoc) : H N UInt8 × A N := ({}, #[])
  for r0 in locReps0 do
    if vis.contains r0 then continue
    let mut dfs : A (N × B) := #[(r0, F0)]
    while !aE dfs do
      let (u, done) := dfs.back!; dfs := dfs.pop
      if done then
        if vis[u]? != some 2 then
          vis := vis.insert u 2
          if grpMap.contains u && oN (gM env0 u) then sortedLoc := sortedLoc.push u
      else if !vis.contains u then
        vis := vis.insert u 1; dfs := dfs.push (u, T0)
        for m in grpMap[u]?.getD #[u] do
          for d in depsOf m do
            if oN (gM env0 d) && !skipSelf ((mO env0 d).getD env0.header.mainModule) then
              let dr := if sH runSet d then repOf d else d
              if dr != u && !vis.contains dr then dfs := dfs.push (dr, F0)
  let env ← if needFin then finExtsE env0 sr else pure env0
  let mut clrModIdxs := dangerIdxs
  for c in runTodo do
    if let some mi := gM env c then clrModIdxs := clrModIdxs.insert mi.toNat
  let isClrMod (mi : Z) : B := clrModIdxs.contains mi
  let (spReset, spRestore) ← Std3GuardCEmit.mkExtResetE env `Lean.sparseCasesOnExt
  let (specReset, _) ← Std3GuardCEmit.mkExtResetE env `Lean.Compiler.LCNF.Specialize.specCacheExt
  let resetGrpEnv (e : E) : E :=
    let e1 := closedTermCacheExt.setState (asyncMode := .sync) (log := .unlogged) (specReset e)
      default
    let e2 := LCNF.auxDeclCacheExt.toEnvExtension.setState (asyncMode := .sync) (log := .unlogged)
      e1 ([], {})
    impureExt.setState (asyncMode := .sync) (log := .unlogged) e2 {}
  let isAux (n : N) : B := oN (cP.find? n)
  let ownFn (g : N) : N := rO cP (atT g)
  let isClrLoc (nm : N) : B :=
    let ow := if oS (cP.find? nm) then nm else ownFn nm
    oS (gM env ow) || sH runSet ow
  let wipeLoc {α γ : Type} (ext : PersistentEnvExtension α α (PHashMap N γ)) (e : E) : E :=
    let ee := ext.toEnvExtension; let s := ee.getState (asyncMode := .sync) e
    let st' := s.state.foldl (init := ({} : PHashMap N γ)) fun m k v =>
      if isClrLoc k then m else m.insert k v
    ee.setState (asyncMode := .sync) (log := .unlogged) e { s with state := st' }
  let eBase1 := wipeLoc zS (wipeLoc zM (wipeLoc zB (resetGrpEnv env)))
  let eBase2 :=
    let ee := zF.toEnvExtension; let s := ee.getState (asyncMode := .sync) eBase1
    let l1 := s.state.1.filter fun (k, _) => !isClrLoc k
    let l2 := s.state.2.foldl (init := ({} : PHashMap N SumVal)) fun m k v =>
      if isClrLoc k then m else m.insert k v
    ee.setState (asyncMode := .sync) (log := .unlogged) eBase1 { s with state := (l1, l2) }
  let eBase0 ← Std3GuardCEmit.clearScopedPExtsE eBase2 isClrMod
  let indSeeds := runTodo.foldl (init := os ++ indSet.toArray) fun a c =>
    match env.find? c with
    | some (.defnInfo dv) => a ++ dv.type.getUsedConstants ++ dv.value.getUsedConstants | _ => a
  let some eBase ← Std3GuardCEmit.compileClrIndsE LCNF.compileInductives eBase0 sr indSeeds
    | return #[(runTodo[0]!, runTodo[0]!, `ir_baked_override)]
  let oldBByOw := Std3GuardCEmit.buildOldPureByOwnerE zB env cP isClrMod (sH runSet) ownFn
  let oldMByOw := Std3GuardCEmit.buildOldPureByOwnerE zM env cP isClrMod (sH runSet) ownFn
  let oldFByOw : H N (A (N × SumVal)) := iR0 do
    let mut out : H N (A (N × SumVal)) := {}
    let addF (mp : H N (A (N × SumVal))) (p : N × SumVal) :=
      let ow := if oS (cP.find? p.1) then p.1 else ownFn p.1
      if sH runSet ow then mp.insert ow ((mp[ow]?.getD #[]).push p) else mp
    for i in [:(mN env).size] do
      if isClrMod i then
        for p in zF.getModuleEntries env i do out := addF out p
        for p in zF.getModuleIREntries env i do out := addF out p
    for p in (zF.toEnvExtension.getState (asyncMode := .sync) env).state.2.toList do
      out := addF out p
    return out
  let compileGrp (eIn : E) (grp : A N) (noEC noRe clrBM : B) : IO (O E) := do
    let mut (gSet, gMods) : NS × HashSet Z := (eN, {})
    for c in grp do
      gSet := sI gSet c; if let some mi := gM eIn c then gMods := gMods.insert mi.toNat
    let isGDecl (nm : N) : B := sH gSet nm || (oN (cP.find? nm) &&
      let ow := rO cP (atT nm); sH gSet ow && (oN (gM env ow) || !Std3GuardCEmit.isGenAuxNmE nm))
    let e0 := if clrBM then
        let eBM := clearAllDangerExtE zM
          (clearAllDangerExtE zB eIn gMods.contains isGDecl (·.name))
          gMods.contains isGDecl (·.name)
        let ee := zF.toEnvExtension; let s := ee.getState (asyncMode := .sync) eBM
        let imp' := s.importedEntries.mapIdx fun mi arr =>
          if gMods.contains mi then arr.filter fun (k, _) => !isGDecl k else arr
        let l1 := s.state.1.filter fun (k, _) => !isGDecl k
        let l2 := s.state.2.foldl (init := ({} : PHashMap N SumVal)) fun m k v =>
          if isGDecl k then m else m.insert k v
        ee.setState (asyncMode := .sync) (log := .unlogged) eBM
          { s with importedEntries := imp', state := (l1, l2) }
      else eIn
    let eCl := LCNF.auxDeclCacheExt.toEnvExtension.setState (asyncMode := .sync) (log := .unlogged)
      (impureExt.setState (asyncMode := .sync) (log := .unlogged) e0 {}) ([], {})
    let eRun0 := clearAllDangerExtE zS eCl gMods.contains isGDecl (·.name)
    let needSp := grp.any (isSparseCasesOn eRun0 ·)
    let eRun := if needSp then spReset eRun0 else eRun0
    let o1 := if noEC then LCNF.compiler.extract_closed.set default F0 else default
    let o2 := if noRe then LCNF.compiler.reuse.set o1 F0 else o1
    let c2 : Core.Context :=
      { fileName := "<std3-scoped-ir>", fileMap := default, options := o2, maxHeartbeats := 0 }
    try
      let (_, st) ← (Core.CoreM.toIO (ctx := c2) (s := { env := eRun })) <|
        LCNF.CompilerM.run (LCNF.PassManager.run grp o2)
      pure (some (if needSp then spRestore eRun0 st.env else st.env))
    catch _ => pure none
  let chkGrpCore (eIn : E) (grp : A N) (oldIR0? : O (PHashMap N D) := N0)
      (noEC : B := F0) (noRe : B := F0) (clrBM : B := F0) : IO (O E × A (N × N × N)) := do
    let oldIR := oldIR0?.getD (IR.declMapExt.getState eIn)
    match ← compileGrp eIn grp noEC noRe clrBM with
    | none =>
      let hasF (x : N) : B := fIR env x matches some (.fdecl ..)
      let bd := grp.foldl (init := (#[] : A (N × N × N))) fun a c =>
        if hasF c || (auxIRNms c).any hasF || oldBByOw.contains c || oldMByOw.contains c ||
            oldFByOw.contains c then pU a (c, c, `ir_baked_override) else a
      return (none, bd)
    | some eNext =>
      let irSt := IR.declMapExt.getState eNext
      let irPairOk (r1 r2 : N) : B := iR0 do
        let mut (stk, vis) : A (N × N) × HashSet (N × N) := (#[(r1, r2)], {})
        while !aE stk do
          let (f1, f2) := stk.back!; stk := stk.pop
          if vis.contains (f1, f2) then continue
          vis := vis.insert (f1, f2)
          let isNewF2 := (irSt.find? f2).isSome && (oldIR.find? f2).isNone
          if f1 == f2 && f1 != r1 && !isNewF2 then continue
          let some d1@(.fdecl _ xs1 r1t b1 _) := fIR env f1 | return F0
          let d2? := if f2 == r2 then irSt.find? f2 else irSt.find? f2 <|> fIR env f2
          let some (.fdecl _ xs2 r2t b2 _) := d2? | return F0
          if r1t != r2t || xs1.size != xs2.size ||
              !(rL xs1.size).all (fun k => xs1[k]!.ty == xs2[k]!.ty &&
                xs1[k]!.borrow == xs2[k]!.borrow) then return F0
          if (LCNF.getSigCore? env zS f1).any (!sOk · (S0 d1)) then return F0
          let ((b1', a1), (b2', a2)) :=
            (rSt isAux (hoistScCtorE env sr b1), rSt isAux (hoistScCtorE env sr b2))
          if a1.size != a2.size then return F0
          if !(IR.addParamsRename ∅ xs1 xs2).any
              (fun ρ => (Std3GuardCEmit.irBodyEqE ρ {} {} b1' b2').isSome) then return F0
          for i in [:a1.size] do
            let p := (a1[i]!, a2[i]!)
            if !vis.contains p then stk := stk.push p
        return T0
      let newF := (zF.toEnvExtension.getState (asyncMode := .sync) eNext).state.2
      let mut bd : A (N × N × N) := #[]
      for c in grp do
        let (hasIR, auxIRs) := (fIR env c matches some (.fdecl ..),
          (auxIRNms c).filter (fIR env · matches some (.fdecl ..)))
        let (oldBs, oldMs, oldFs) :=
          (oldBByOw[c]?.getD #[], oldMByOw[c]?.getD #[], oldFByOw[c]?.getD #[])
        if !hasIR && auxIRs.isEmpty && aE oldBs && aE oldMs && aE oldFs then continue
        let sumOk := aE oldFs || iR0 do
          let newOwns : A SumVal := newF.foldl (init := #[]) fun a k v =>
            if k == c || (isAux k && ownFn k == c) then a.push v else a
          return oldFs.all fun (k, vOld) =>
            if k == c then sumLeE ((newF.find? c).getD .top) vOld
            else match newF.find? k with
              | some vNew => sumLeE vNew vOld || newOwns.any (sumLeE · vOld)
              | none => vOld == .top || newOwns.any (sumLeE · vOld)
        let ok := (!hasIR || irPairOk c c) && auxIRs.all (fun a => irPairOk a a) && sumOk &&
          Std3GuardCEmit.chkPureExtsMatchE env eNext isAux ownFn c oldBs oldMs zB zM irPairOk
        if !ok then bd := pU bd (c, c, `ir_baked_override)
      return (some eNext, bd)
  let chkGrp (eIn : E) (grp : A N) (isImp : B) : IO (O E × A (N × N × N)) := do
    let (eN?, bd) ← chkGrpCore eIn grp N0 F0 F0 isImp
    if eN?.isSome && aE bd then return (if isImp then S0 eIn else eN?, bd)
    let cMod := gM env grp[0]!
    let noImpAll := cMod.any fun mi =>
      env.header.moduleData[mi.toNat]?.any fun md => md.isModule && md.imports.all (!·.importAll)
    let mut (ows, owS) : A N × NS := (#[], eN)
    for c in grp do
      for ow in Std3GuardCEmit.collectForeignClosedOwnersE env cP c isCompDef
          (fun g => rO cP (atT g)) do
        if !sH owS ow then owS := sI owS ow; ows := ows.push ow
    let keepK (k : N) : B := grp.contains k || (oN (cP.find? k) && grp.contains (rO cP (atT k)))
    let runRetry (useExp hideF noEC noRe warmOws : B) : IO (O E) := do
      let eBaseR := if useExp then ePub?.elim eIn (Std3GuardCEmit.overlayExpPureExtsE zB zM zF eIn
          · cMod (fun _ => F0) (fun _ => F0))
        else if hideF then Std3GuardCEmit.hideForeignPureExtsE zB zM zF eIn cMod else eIn
      let mut eTry := resetGrpEnv eBaseR
      if warmOws then for ow in ows do
        let og := match cP.find? ow with
          | some (.defnInfo dv) => dv.all.toArray.filter isCompDef | _ => #[ow]
        if let some e' ← compileGrp eTry og noEC noRe T0 then eTry := e'
      let (eR?, bdR) ← chkGrpCore eTry grp (S0 {}) noEC noRe isImp
      if !aE bdR then return N0 else if isImp then return S0 eIn
      return eR?.map (Std3GuardCEmit.mergeGrpExtsE zB zM zS zF eIn · keepK)
    let mut okE? : O E := N0
    for (c, u, h, ne, nr, w) in #[(!aE ows, F0, F0, F0, F0, T0),
        (noImpAll && ePub?.isSome, T0, F0, F0, F0, !aE ows), (noImpAll, F0, T0, F0, F0, !aE ows),
        (T0, F0, F0, T0, F0, F0), (!aE ows, F0, F0, T0, F0, T0), (T0, F0, F0, T0, T0, F0),
        (noImpAll && ePub?.isSome, T0, F0, T0, F0, F0)] do
      if oN okE? && c then okE? ← runRetry u h ne nr w
    return okE?.elim (eN?, bd) fun eR => (some eR, #[])
  let mut bad : A (N × N × N) := #[]
  if !aE impReps then
    let nW := min 4 impReps.size
    let runW (w : Z) : IO (A (N × N × N)) := do
      let mut (bOut, j) := (#[], w)
      while j < impReps.size do
        let r := impReps[j]!; j := j + nW
        bOut := (← chkGrp eBase (grpMap[r]?.getD #[r]) T0).2.foldl pU bOut
      return bOut
    if nW <= 1 then bad := (← runW 0).foldl pU bad
    else for tk in (← (aR0 nW).mapM fun w => IO.asTask (prio := .dedicated) (runW w)) do
      bad := (← IO.ofExcept tk.get).foldl pU bad
  let mut eAcc := eBase
  for r in sortedLoc do
    let (eN?, bd) ← chkGrp (resetGrpEnv eAcc) (grpMap[r]?.getD #[r]) F0
    bad := bd.foldl pU bad; if let some eN := eN? then eAcc := eN
  let badSet : NS := bad.foldl (fun s (c, _, _) => sI s c) eN
  let impDone := runTodo.filter fun c => oS (gM env0 c) && !sH badSet c
  if !hasLocImpOvr && !aE impDone then scOkCa.atomically (modify fun mp =>
    let m := if mp.size >= 32 then {} else mp
    m.insert scKey (impDone.foldl sI (m[scKey]?.getD eN)))
  return bad

private partial def goMonoIndE (trivM : HashMap N (O LCNF.TrivialStructureInfo))
    (getBaseTy : N → List Level → CM Expr) (t0 : Expr) : CM Expr := do
  let visit (f : Expr) (args : A Expr) : CM Expr := do match f with
    | .const ``lcErased _ => return LCNF.erasedExpr | .const ``lcAny _ => return LCNF.anyExpr
    | .const dn us =>
      if let some info ← if trivM.contains dn then pure trivM[dn]!
          else LCNF.hasTrivialStructure? dn then
        let ps := LCNF.getParamTypes (← LCNF.instantiateForall (← getBaseTy info.ctorName [])
          (args.extract 0 info.numParams)); goMonoIndE trivM getBaseTy ps[info.fieldIdx]!
      else
        let mut (res, ty) := (mkConst dn, ← getBaseTy dn us)
        if ty.isErased then return LCNF.erasedExpr
        for arg in args do
          let .forallE _ d b _ := ty.headBeta | return LCNF.anyExpr
          res := mkApp res (← if d matches .const ``lcErased _ | .sort _ then
            goMonoIndE trivM getBaseTy arg.headBeta else pure LCNF.anyExpr)
          ty := b.instantiate1 arg.headBeta
        return res
    | _ => return LCNF.anyExpr
  match t0.headBeta with
  | .const .. => visit t0.headBeta #[] | .app .. => t0.headBeta.withApp visit
  | .forallE n d b bi =>
    let mb ← goMonoIndE trivM getBaseTy (b.instantiate1 LCNF.anyExpr)
    if mb.isErased then return LCNF.erasedExpr
    else return .forallE n (← goMonoIndE trivM getBaseTy d) mb bi
  | .sort _ => return LCNF.erasedExpr
  | .mdata d b => return .mdata d (← goMonoIndE trivM getBaseTy b) | _ => return LCNF.anyExpr
private initialize indExtOkCaE : Std.Mutex
    (HashMap (SearchPath × N × A Std3GuardCInit.MetaModStampC) NS) ← Std.Mutex.new {}
private def verIndExtsE (env0 : E) (sr : NS) (seeds : A N) (useCa : B) (finFn : E → IO E := pure)
    : IO (A N) := do
  let getL (cn : N) : CM Std3GuardCInit.CtorLayoutTupleC := do
    let l ← LCNF.getCtorLayout cn; pr (l.1.1, l.1.2, l.1.3, l.1.4, l.1.5, l.2.map fun
      | .erased => (0,0,0,.bvar 0) | .void => (1,0,0,.bvar 0) | .object i t => (2,i,0,t)
      | .usize i => (3,i,0,.bvar 0) | .scalar s o t => (4,s,o,t) | .spilled d i t => (5,d,i,t))
  let env := env0.setExporting F0; let inds0 := Std3GuardCEmit.collectNonStdIndsE env sr seeds
  let inds := if useCa then inds0 else inds0.filter fun ia => (env.getModuleIdxFor? ia).isNone
  if aE inds then return #[]
  let (sp, gIR) := (← searchPathRef.get, fun (i : Z) =>
    IR.declMapExt.getModuleEntries env i ++ IR.declMapExt.getModuleIREntries env i)
  let indMs := (inds.foldl (init := sI eN env.header.mainModule) fun s ia =>
    ((env.getModuleIdxFor? ia).bind ((mN env)[·.toNat]?)).elim s s.insert).toArray.qsort Name.lt
  let ck := (sp, env.header.mainModule, ← indMs.mapM (Std3GuardCInit.modFileStampC sp env gIR))
  if useCa && inds.all (← indExtOkCaE.atomically (return (← get)[ck]?.getD eN)).contains then
    return #[]
  let bad ← try
      (·.1) <$> (Core.CoreM.toIO (ctx := { fileName := "", fileMap := default, maxHeartbeats := 0 })
        (s := { env := ← finFn env })) (Std3GuardCInit.verifyInductiveExtsCoreC goMonoIndE
          LCNF.hasTrivialImpureStructure? LCNF.nameToImpureType getL inds)
    catch _ => pure #[inds[0]!]
  if useCa && aE bad then indExtOkCaE.atomically (modify fun mp =>
    (if mp.size >= 32 then {} else mp).insert ck (inds.foldl (·.insert ·) (mp[ck]?.getD eN)))
  return bad

def chkRtCafs (sp : SearchPath) (pfx : S) (iI iP iS sr : NS) (pe : E) :
    IO (O N × O E) := do
  let mut (rtD, snD) : A N × NS := (#[], eN)
  for imp in pe.header.imports do if !sH sr imp.module && !sH snD imp.module then
    snD := sI snD imp.module; rtD := rtD.push imp.module
  if aE rtD then return (N0, N0)
  let imps := rtD.map fun m => ({ module := m, importAll := T0 } : Import)
  let some eP ← (try S0 <$> importModules imps {} 0 (loadExts := F0) (level := .private)
    catch _ => pN) | return (S0 rtD[0]!, N0)
  let (iSE, srE) ← aSd sp pfx iS eP; if let some b ← fOv srE T0 eP then return (S0 b, N0)
  let selfDir? ← (sp.findWithExt "olean" `LeanQbe.T.Native.Std3GuardElab).map fun p? =>
    p?.bind (·.parent)
  let mut selfSet : NS := eN
  for sm in #[`LeanQbe.T.Native.Std3GuardElab, `LeanQbe.T.Native.Std3GuardC,
      `LeanQbe.T.Native.Std3GuardCEmit, `LeanQbe.T.Native.Std3GuardCInit] do
    if selfDir?.isSome && (← sp.findWithExt "olean" sm).bind (·.parent) == selfDir? then
      selfSet := sI selfSet sm
  if let some bZ := chkAllZfSound eP srE F0 (sH selfSet) then return (S0 bZ, N0)
  let cJobs : A (Z × N) := (rL (mN eP).size).foldl (init := #[]) fun a i =>
    let m := (mN eP)[i]!; if !sH srE m && !sH selfSet m then a.push (i, m) else a
  let gIR i := IR.declMapExt.getModuleEntries eP i ++ IR.declMapExt.getModuleIREntries eP i
  let gIn i := regularInitAttr.ext.getModuleEntries eP i ++
    regularInitAttr.ext.getModuleIREntries eP i ++ builtinInitAttr.ext.getModuleEntries eP i ++
    builtinInitAttr.ext.getModuleIREntries eP i
  let (cafJobs, eFin?) ← match ← Std3GuardCInit.checkModulesC sp eP srE gIR gIn tIM cJobs
      (fun e sr ss => verIndExtsE e sr ss T0 pure) with
    | .error bC => return (S0 bC, N0)
    | .ok cs => pure cs
  let (cP, iPL) := (cK eP, mirror% isPanicLeaf)
  let cCs : H N (A C) := (mN eP).size.fold (init := {}) fun i _ m =>
    (CSimp.ext.ext.getModuleEntries eP i).foldl aCS m
  let mut (stk, mStk, vis) : A (N × B) × A N × HashSet (N × B) := (#[], #[], {})
  for (i, m, rtNT, mtNT) in cafJobs do
    let isNI := m == `LeanQbeNative && eP.getModulePackageByIdx? i == some "leanqbe_native"
    for (isM, nms) in #[(F0, rtNT), (T0, mtNT)] do
      for nm in nms do
        if let some (.fdecl _ #[] _ bd _) := fIR eP nm then
          if hasBadIRSet {} bd then return (S0 nm, N0)
        let own := if oS (cP.find? nm) then nm else rO cP (atT nm)
        if oN (cP.find? own) || gM eP own != S0 i then return (S0 nm, N0)
        let tgts := if oS (cP.find? nm) then #[nm] else
          (irExecDeps eP cP (mH srE eP) nm).getD #[own]
        for t in tgts do
          if isM then mStk := mStk.push t
          else if !vis.contains (t, isNI) then stk := stk.push (t, isNI)
  if let some badM := chkMetaCafStk eP cP iI iSE srE cCs F0 N0 mStk then
    return (S0 badM, N0)
  let iO2 c (i : I) := (i matches .opaqueInfo _) || gK eP c == S0 .opaque
  let tO wf c (i : I) := !i.isUnsafe && oN (gB eP c) && (mirror% isTrustedOpaqueName) (sH iI)
    (mO eP) wf (eP.contains (.str c "_unsafe_rec")) (iEx eP c) c
  while !aE stk do
    let (c, isNI) := stk.back!; stk := stk.pop; if vis.contains (c, isNI) then continue
    vis := vis.insert (c, isNI)
    let some ci := cP.find? c | return (S0 c, N0)
    let isSpec4 := match c with
      | .str b "_override" =>
        mH srE eP c && (mirror% classifySpecialImpl) (fun _ => T0) (mO eP) b c == 4
      | _ => F0
    if isSpec4 then continue
    let (iM, op, okC) := (mH iI eP c, iO2 c ci, if ci.isAxiom then gK eP c else N0)
    let (dS, tS) := (okC == S0 .defn, okC == S0 .thm)
    let isFB := c == (((privateHeader ++ `Init.Data.Format.Basic).num 0) ++ `Std.Format.be) &&
      mO eP c == S0 `Init.Data.Format.Basic && sH iI `Init.Data.Format.Basic
    let isPN := isNI && aH #[``System.Platform.getTarget, ``System.Platform.getIsOSX] c &&
      mO eP c == S0 `Init.System.Platform && sH iI `Init.System.Platform
    let isPDef := ci matches .defnInfo { safety := .partial, .. }
    let isNonInitOp := !iM && op && !ci.isAxiom
    let noMut := !iM && (fIR eP c).any fun | .fdecl _ _ _ bd _ => !hasIRMut bd | _ => F0
    let irDeps? := if !iM && !iEx eP c && oN (gB eP c) && (cCs[c]?.all aE) &&
        ((ci matches .defnInfo { safety := .safe, .. }) || ((isPDef || isNonInitOp) && noMut)) then
      irExecDeps eP cP (mH srE eP) c else N0
    let isPureMP := (isPDef || isNonInitOp) && noMut && (irDeps? == S0 #[])
    if ci.isUnsafe || (isPDef && !isPureMP) || (ci.isAxiom && !op && !dS && !tS &&
        !aH (mirror% allowedStd3Axioms) c) || (op && ((ci.isAxiom && !iM) ||
        (!tO T0 c ci && !isFB && !isPN && !isPureMP))) || (tS && (zI c || !iM)) ||
        (dS && !(!zI c && (mO eP c).any (sH iP))) ||
        (!op && !dS && !tS && zI c && !iEx eP c && oN (gB eP c)) ||
        (iEx eP c && !(!ci.isUnsafe && !zI c && iM && (!op || tO F0 c ci || isPN))) then
      return (S0 c, N0)
    if iMM0 eP c && !((mirror% isTrustedMetaName) (mO eP) F0 ci.isUnsafe
        (ci.type == .const ``Lean.Syntax []) c) then return (S0 c, N0)
    if let some im := gB eP c then
      if !(iCI eP cP c im ci || (iM && !zI c && !op && mH iI eP im && !zI im) ||
          (!op && !iEx eP c && !iEx eP im && oN (gB eP im) && (let k := ((mirror%
          classifySpecialImpl) (sH iI) (mO eP) c im); k == 1 || k == 2 || k == 3 ||
          (k == 4 && mH srE eP c)))) then return (S0 c, N0)
    if let some es := cCs[c]? then for e in es do
      if !(iM && !zI e.toDeclName && mH iI eP e.thmName && mH iI eP e.toDeclName) then
        return (S0 c, N0)
    let sP := (mirror% isPartialPanicSiteName) (sH iI) (mO eP) c (sH iSE)
    if !iM && oN irDeps? then if let some (.fdecl _ _ _ bd _) := fIR eP c then
      if hasBadIRSet {} bd then return (S0 c, N0)
      for cal in (rSc F0 bd).1 do
        if !mH iI eP cal && oS (cP.find? cal) && !vis.contains (cal, isNI) then
          stk := stk.push (cal, isNI)
        if zI cal && !sP then return (S0 c, N0)
    let p0 d (s : A (N × B)) := if vis.contains (d, isNI) then s else s.push (d, isNI)
    let s1 := ci.type.foldConsts stk p0
    stk := match irDeps? with
      | some ds => ds.foldl (fun s d => if sP && iPL d then s else p0 d s) s1
      | none => (vT ci).elim s1 (·.foldConsts s1 fun d s => if sP && iPL d then s else p0 d s)
    let ext := if let .defnInfo v := ci then v.all else if let .recInfo v := ci then v.all else
      if let .ctorInfo v := ci then [v.induct] else if let .inductInfo v := ci then v.all++v.ctors
      else []
    stk := ext.foldl (flip p0) stk
  return (N0, S0 (← eFin?.elim (finExtsE eP srE) pure))
def sC0 (rt0:A N) (cfg:Std3Config) (vI:V2:={}):=show CM _ from do {let (pe,c0,iPL,iMM):=((
 ←gE).setExporting F0,← readThe Core.Context,mirror% isPanicLeaf,iMM0);let iO2 e c (
 i:I):=(i matches .opaqueInfo _)||gK e c==S0 .opaque;let tO s e wf c (i:I):=!i.isUnsafe&&oN (gB e
 c)&&(mirror% isTrustedOpaqueName) (sH s) (mO e) wf (e.contains (.str c "_unsafe_rec")) (iEx e c) c;
 let iM1 e l b n:=oS (fIR e b)&& if let some x:=gM e b then gM e n== some x&&oS (fIR e n)&&!sH l n
 else oN (gM e n)&&sH l n;let locCafs:=locCafsOf pe (cK pe);
 let locMetaCafs:=locMetaCafsOf pe (cK pe);
 let hasLocMetaCaf := !aE locMetaCafs || (impureExt.getState pe).foldl (init := F0) fun b n _ =>
   b || (oN (gM pe n) && iMM0 pe n);
 if !vI.isEmpty&&aE locCafs&&!hasLocMetaCaf&&rt0.all (
 fun r=> vI.contains (0,r)&&!iMM pe r&&oN (pX r))
 then {return (({}:Std3Report),#[])};let c1:={c0 with maxHeartbeats:=(max c0.maxHeartbeats
 2000000000)};let go:CM _:=Core.withCurrHeartbeats do {let (peC,ceE):=(cK pe,CSimp.ext.ext);let (sp,
 _,(_,d?),bk)←(getD pe:IO _);let (p,mP,mC0):=(bk.map (·.2.2.2),(privateHeader++
 pe.header.mainModule).num 0,d?.elim ({}:H N (A C)) (·.2));let iO0 ← (cPeIO pe peC mP sp d? : IO _);
 let bK := (pe.header.mainModule, pe.header.moduleNames,
   pe.header.moduleData.foldl (· + ·.constants.size) 0, sp, 0);
 let ((iI,iP,
 iOk,iS0,sr0,pfx,imO,ep?),cE0,cM2,al):=(← (bCa.atomically do {let h:=pe.header;let k:=bK;
 if let some (ck,bd)←get then {if ck==
 k then {return bd}};let mut (s,q):=(eN,if oS (pe.getModuleIdx? `Init) then #[`Init] else #[]);
 while !q.isEmpty do {let m:=q.back!;q:=q.pop;if sH s m then {continue};s:=sI s m;if let some d:=(
 pe.getModuleIdx? m).bind (h.moduleData[·]?) then {for z in d.imports do {if !sH s z.module then {
 q:=q.push z.module} } } };let (sl,spS):=((← IO.FS.realPath (← getLibDir (← findSysroot))).toString,
 System.FilePath.pathSeparator.toString);let p:=if sl.endsWith spS then sl else sl++spS;
 let iP:=s.fold (init:=eN) fun a m=>if (mirror% isPureInitStubModule) m then sI a m else a;
 let iOk:=#[`Init.GetElem,`Init.WF,`Init.Coe,`Init.SizeOf,`Init.Classical].foldl sI iP;let (iS,sr)←(
 aSd sp p {} pe);let (rtO, ep0?)←chkRtCafs sp p s iP iS sr pe;
 let impAllStd := if pe.header.imports.any (fun d => d.importAll && sH sr d.module) then
   S0 pe.header.mainModule else N0
 let fO0 ← fOv sr F0 pe; let bd:=(s,iP,iOk,iS,sr,p,impAllStd<|>fO0<|>rtO,ep0?);
 set (S0 (k,bd));pr bd}:IO _),ceE.getState pe,(CSimp.ext.getState pe).map,cfg.allowInitRuntime);
 let aI s (ps:PS):=ps.foldl (init:=s) fun a (_,_,_,z,_)=>z.fold sI a;let fe:=`lcnf_forged_ext;
 let rV a (o?:O N):=o?.elim a fun q=>pU a (q,q,fe);let aC0:=if cE0.newEntries.isEmpty&&
 cE0.stateStack.all (·.state.map.map₂.isEmpty) then mC0 else cE0.stateStack.foldl (
 init:=cE0.newEntries.foldl aCS mC0) fun m fr=> fr.state.map.map₂.foldl (init:=m) fun a _ e=>
 aCS a (.global e);let mut vis:=rt0.foldl (init:=vI) fun s r=>if iMM pe r||oS (pX r) then
 s.erase (0,r) else s;let cafStk:=locCafs.foldl (init:=rt0.map (0,·)) fun a (_,w)=>if a.contains
 (0,w) then a else a.push (0,w);
 let locMetaRoots : A N := locMetaCafs.foldl (init := #[]) fun a (n, w) =>
   let tgts := if oS (peC.find? n) then #[n] else (irExecDeps pe peC (mH sr0 pe) n).getD #[w]
   tgts.foldl (fun s t => if s.contains t then s else s.push t) a;
 let locZfBad := chkAllZfSound pe sr0 T0;
 let locMetaBad0 := locMetaCafs.foldl (init := rV #[] (imO <|> iO0 <|> locZfBad)) fun a (n, w) =>
   if oN (peC.find? w) then pU a (n, n, fe) else a;
 let locMetaBad := rV locMetaBad0 (if aE locMetaRoots then N0 else
   chkMetaCafStk pe peC iI (aI iS0 p) sr0 aC0 T0 ep? locMetaRoots);
 let cafBad:=locCafs.foldl (init:=locMetaBad) fun a (n,w)=>
 if oN (peC.find? w) then pU a (n,n,fe) else a;let mut (ps,iS,axs,nI,lc0,stk,
 irs,indS,uQ,ms0,mt0,un0,oq0,ex0,ib,cs,aV):=(p,aI iS0 p,eN,#[],#[],cafStk,#[],(#[]:A N),(#[]:A (
 Z×N×DefinitionVal×DefinitionVal×B)),#[],#[],#[],#[],#[],#[],cafBad,({}:H Z NS));let rI
 (a:A _) i n:=if (i>0||oS (gM pe n))&&!vI.contains (i,n) then a.push (i,n) else a;let pK (v:V2) (
 s:A _) i d:=if v.contains (i,d) then s else s.push (i,d);let tB e (ce:K) c im (ci:I):=al&&
 !ci.isUnsafe&&!iO2 e c ci&&!zI c&&mH iI e c&&(iR0 do {let mut (k,x,s):=(32,im,sI {} c);while k>0 do
 {k:=k-1;if sH s x||!mH iI e x||zI x then {return F0};if let some v:=ce.find? x then {if iO2 e x v&&
 !tO iI e F0 x v then {return F0};if let some nx:=gB e x then {s:=sI s x;x:=nx} else {return T0}}
 else {return F0}};return F0});let eB0 iS e (ce:K) c m (ci:I):=iCI e ce c m ci||(al&&!ci.isUnsafe&&
 !iEx e c&&!iO2 e c ci&&!iEx e m&&oN (gB e m)&&(let k:=((mirror% classifySpecialImpl) (sH iI) (mO e)
 c m);k==1||(ce.find? m).any fun v=>(k==2&&!v.isUnsafe)||((k==3&&sH iS
 `Std.Tactic.BVDecide.Bitblast.BVExpr.Basic||k==4&&mH sr0 e c)&&if let .defnInfo d:=v then
 d.levelParams==ci.levelParams&&d.type==ci.type else F0)));while !stk.isEmpty||
 !uQ.isEmpty do {if stk.isEmpty then {let uG:=uQ.foldl (init:=({}:H Z (A _))) fun a (i,c,d,u,s)=>
 a.insert i ((a[i]?.getD #[]).push (c,d,u,s));uQ:=#[];for (cI,xs) in uG do {if let some cE:=(if cI==
 0 then S0 pe else (ps.find? (·.1== cI)).map (·.2.1)) then {let nw:=max 1 (min ((xs.size+15) /16)
 4);let rA1:=(← pTk pe nw fun w=>do {let mut (o,k):=(#[],w);while k<xs.size do {if let some (c,dv,
 uv,_):=xs[k]? then {let r0←(if cI>0&& oS (peC.find? c)&&(peC.find? (.str c "_unsafe_rec")).isSome
 then cU1 pe c dv uv else pN);let p←(if oS r0 then pr (r0,0) else (·,cI)<$>cU1 cE c dv uv);o:=o.push
 (k,p)};k:=k+nw};pr o}).foldl (fun a r=>r.foldl (fun a (k,v)=>a.set! k v) a) (Array.replicate
 xs.size (N0,0));for k in [:xs.size] do {if let some (c,dv,uv,sP):=xs[k]? then {let mut (uR,
 uI0):=rA1[k]!;if oN uR&&(mO cE c).any (!iA cE ·) then {if let some m:=mO cE c then {let (p',s?) ← (
 gPr pe pfx ps m);iS:=aI iS p';ps:=p';if let some (g,p):=s? then {cs:=rV cs p.2.2.2;uR←cU1 p.1 c dv
 uv;uI0:=g} } };if let some pC0:=uR then {stk:=uv.value.foldConsts (pC0.foldl (fun s d=>if sP&&iPL d
 then s else pK vis s uI0 d) stk|>fun s=>(let p:=c++`eq_def;if cE.contains p then S0 p else (mO cE
 c).bind fun m=>(some<|((privateHeader++m).num 0)++p).filter cE.contains).elim s (pK vis s cI))
 fun d s=> if (sP&&iPL d)||uv.all.contains d then s else pK vis s cI d} else {oq0:=pU oq0 (.str c
 "_unsafe_rec")} } } } else {for (c,_,_,_) in xs do {oq0:=pU oq0 (.str c "_unsafe_rec")} } };
 continue};let (eI,c):=stk.back!;stk:=stk.pop;if vis.contains (eI,c) then {continue};
 Core.checkSystem "assert_std3";if vis.size>4000000 then {fCr "std3: >4M"};vis:=vis.insert (eI,c);
 nI:=rI nI eI c;let fP i (p:E×H N (A C)×NS×O N):=((cK p.1).find? c).map ((i,p.1,cK p.1,p.2.1,
 p.2.2.2,·));let bR?:=if eI==0 then (peC.find? c).map (0,pe,peC,{},N0,·) else (ps.find? (·.1==
 eI)).bind fun (i,p)=>fP i p;let (ps',res?)←(if let some r@(cI,cE,_,_,ov?,ci):=bR? then (
 if ci.isAxiom&&!mH iI cE c&&gK cE c !=S0 (ConstantKind.ofConstantInfo ci) then (if let some m:=(mO
 cE c).filter (!iA cE ·) then (fun (p',s?)=>(p',some (s?.elim r fun (i,p)=> (fP i p).getD (cI,cE,cK
 cE,r.2.2.2.1,ov?<|>p.2.2.2,ci))))<$>gPr pe pfx ps m else pr (ps,S0 r)) else pr (ps,some r)) else ((
 ((pX c).bind fun x=>if let .num p 0:=x then pM p else N0).filter (pe.getModuleIdx? ·
 |>.isSome)).elim (pr (ps,N0)) fun m=>(fun (p',s?)=>(p',s?.bind fun (i,p)=>fP i p))<$>gPr pe pfx ps
 m));iS:=aI iS ps';ps:=ps';if let none:=res? then {ms0:=pU ms0 c;if iMM0 pe c||(ps.any fun (g,p)=>
 g==eI&&iMM0 p.1 c) then {mt0:=pU mt0 c}} else if let some (cI,cE,cC,cCS,ov?,ci):=res? then {cs:=rV
 cs ov?;if cI !=eI&&vis.contains (cI,c)&&!rt0.contains c then {continue};if cI !=eI then {
 vis:=vis.insert (cI,c);nI:=rI nI cI c};let mX:=gM cE c;let mod?:=mX.bind ((mN cE)[·]?);
 let (iM,op):=(mod?.any (sH iI),iO2 cE c ci);let okC :=if ci.isAxiom then gK cE c else N0;
 let (dS,tS,pI):=(okC==S0 .defn,okC==S0 .thm,oS (gM pe c));let iQ:=if !iM then fIR cE c else N0;
 let hR0 n r0:=oS r0||(fIR cE (.str n "_redArg")).isSome||(fIR cE (.str n "_boxed")).isSome;
 let hC1:=hR0 c iQ;if cI==0&&!pI then {lc0:=lc0.push (c,ci)};if cI==0&&pI&&LCNF.isSimpleGroundDecl
 pe c then {cs:=pU cs (c,c,fe)};if !iM&&(oS (getExportNameFor? cE c)||hasInitAttr cE c||
 isIOUnitInitFn cE c||mX.any (fun mI=> #[regularInitAttr.ext,builtinInitAttr.ext,exportAttr.ext].any
 fun x=>(x.getModuleIREntries cE mI).any (·.1==c))) then {cs:=pU cs (c,c,fe)};if !iM&&
 (ci matches .inductInfo _) then {let cn:= mkCasesOnName c;if oS (gB cE cn)&&!((cC.find? cn).any
 fun cci=>eB0 iS cE cC cn (gB cE cn).get! cci) then {ib:=pU ib (cn,(gB cE cn).get!)}};if !iM&&
 (ci matches .inductInfo _ | .ctorInfo _ | .recInfo _) then {indS:=indS.push c};if !iM&&hC1
 then {irs:=irs.push (cI,c)};if ci.isAxiom&&(op||dS||tS) then {let (ps1,s?)←(if iM&&mod?.any (!iA cE
 ·) then (mod?.elim (pr (ps,N0)) (gPr pe pfx ps):IO _) else pr (ps,N0));if oS s? then {iS:=aI iS
 ps1};ps:=ps1;cs:=rV cs (s?.bind (·.2.2.2.2));let (g,e):=s?.elim (cI,cE) fun (g,p)=>(g,p.1);
 let (v',a',o'):=iR0 do {let ce:=cK e;let mut (v,q,a,u):=(aV[g]?.getD {},#[c],axs,oq0);
 while !q.isEmpty do {let d:=q.back!;q:=q.pop;if sH v d then {continue};v:=sI v d;
 if let some xi:=ce.find? d then {if xi.isAxiom&&oS (gM e d)&&gK e d !=S0 (
 ConstantKind.ofConstantInfo xi) then {u:=pU u d} else if xi.isAxiom then {a:=sI a d};let p x (
 r:A N):=if sH v x then r else r.push x;let t:=(vT xi).elim (xi.type.foldConsts q p) (·.foldConsts (
 xi.type.foldConsts q p) p);q:=if let .inductInfo iv:=xi then iv.ctors.foldl (flip p) t else t} };
 pr (v,a,u)};aV:=aV.insert g v';axs:=a';oq0:=o'};if iMM cE c&&!((mirror% isTrustedMetaName) (fun _=>
 mod?) (rt0.contains c) ci.isUnsafe (ci.type==.const ``Lean.Syntax []) c) then {mt0:=pU mt0 c};
 let (gI,iE):=(gB cE c,iEx cE c);if ci.isUnsafe then {un0:=pU un0 c};if ci.isAxiom&&!op&&!dS&&!tS
 then {axs:=sI axs c};let tP:=op&&tO iI cE T0 c ci;if (ci matches .defnInfo {
 safety:=.partial,.. })||oS (isUnsafeRecName? c)||(op&&((ci.isAxiom&&!iM)||!(al&&tP)))||(dS&&!(al&&
 !zI c&&mod?.any (sH iP)))||(tS&&(zI c||!iM))||(!op&&!dS&&!tS&& zI c&&!iE&&oN gI) then {oq0:=pU oq0
 c};let hI n r0?:=(r0? matches some (.fdecl ..)) ||(cI==0&&oS (gM pe n)&&(r0? matches some (.extern
 _ _ _ {entries:=[.opaque]})));let hR:= hI c iQ;let hL n:=oS (gD cE zB n)||oS (gD cE zM n)||oS (
 LCNF.getSigCore? cE zS n);let iR:=!iM&& (ci matches .defnInfo {safety:=.safe,.. })&&!iE&&oN gI&&hR;
 if !iM&&(!tP&&!iR&&!oq0.contains c&&!ex0.contains c&&!un0.contains c||tP&&!hR)&&hL c then {cs:=pU
 cs (c,c,fe)};
 if let some im:=gI then {if !iM&&hC1 then {cs:=pU cs (c,c,`ir_baked_override)};if iCI cE cC c im
 ci&&!mH iI cE im then {if cI==0&&oN (gM pe im) then {if let some ic:=cC.find? im then {
 lc0:=lc0.push (im,ic)} };let rI?:=fIR cE im;if hR0 im rI? then {irs:=irs.push (cI,im)};if !hI im
 rI?&&hL im then {cs:=pU cs (im,im,fe)} };if !(tB cE cC c im ci||eB0 iS cE cC c im ci) then {
 ib:=pU ib (c,im)} };if iE&&!(al&&!ci.isUnsafe&&!zI c&&iM&&(!op|| tO iI cE F0 c ci)) then {
 ex0:=pU ex0 c};
 if cM2.contains c||aC0.contains c|| cCS.contains c then {let cH:=#[aC0,cCS ].foldl (init:=(
 cM2.find? c).elim #[] (#[·])) fun h m=>(m[c]?.getD #[]).foldl (fun a p=>if a.any (·.thmName==
 p.thmName) then a else a.push p) h;let iX n:=if cI>0&&oN (cC.find? n) then 0 else cI;for e in cH do
 {let (t,d):=(e.thmName,e.toDeclName);let (tI,dI):=(iX t,iX d);stk:=pK vis (pK vis stk tI t) dI d;
 if !(al&&iM&&!zI d&&mH iI (if tI==0 then pe else cE) t&&mH iI (if dI==0 then pe else cE) d) then {
 cs:=pU cs (c,d,t)} } };let (sP,ur):=(al&&(mirror% isPartialPanicSiteName) (sH iI) (fun _=>mod?) c (
 sH iS),.str c "_unsafe_rec");let uC?:=cC.find? ur;let uP?:=if cI==0 then uC? else peC.find? ur;
 if let some uI:=(uC?<|>uP?) then {let d?:=if let (.defnInfo dv,.defnInfo uv):=(ci,uI) then S0 (dv,
 uv) else N0;let tS0:=iM||mod?.any (fun m=>sH sr0 m||sH iS m);let oU:=oS uC?&&!(cI>0&&oS uP?&&(oN (
 gM pe ur)||gM pe ur !=gM pe c))&&((tS0&&gM cE ur==mX)||d?.any fun (dv,uv)=> dv.safety==.safe&&
 uv.safety==.partial&& uv.hints==.opaque&&gM cE ur==mX&&uv.levelParams== dv.levelParams&&
 uv.type==dv.type&& uv.all==dv.all.map (.str · "_unsafe_rec")&&!iEx cE ur&&!iMM cE ur&&oN (gB cE ur)
 &&(let v:=uv.value;!v.hasFVar&&!v.hasMVar&&!v.hasLevelMVar&&!u uv.levelParams v)&&(oS (
 Elab.WF.eqnInfoExt.find? cE c)||oS (Elab.Structural.eqnInfoExt.find? cE c)));if !oU then {oq0:=
 if oq0.contains c then oq0 else pU oq0 ur} else if !tS0 then {if let some (dv,uv):=d? then {uQ:=
 uQ.push (cI,c,dv,uv,sP)} } };let p0 d s:=pK vis s cI d;
 let sT:=ci.type.foldConsts stk p0;stk:=(vT ci).elim sT (·.foldConsts sT (if sP then (fun d s=>
 if iPL d then s else pK vis s cI d) else p0));stk:=(if let .defnInfo v:=ci then v.all else
 if let .recInfo v:=ci then v.all else if let .ctorInfo v:=ci then [v.induct] else
 if let .inductInfo v:=ci then v.all++v.ctors else []).foldl (pK vis · cI) stk} };
 let (aA,kE?):=(axs.toArray.qsort Name.lt,← cDK pe lc0 T0);
 let cF0←(if irs.isEmpty then pr cs else do {let aR (e:E):NS:= (IR.declMapExt.getState e).foldl (
 fun a n _=>sI a n) ((IR.getDecls e).foldl (sI · ·.name) {}) let l0:=aR pe;let iX n:=if let .str _
 s:=n then #["_closed_","_lam_","_elam_","_boxed_const_"].any (s.startsWith ·) else F0;let fD u j
 e:=(cK e).find? u>>=fun x=>if let .defnInfo d:=x then S0 (j,e,d) else N0;let iC n:=n matches .str _
 "ctorIdx" | .str _ "casesOn";let oIR e (ce:K) sP n:=al&&(mO e n).any fun m=>sH iI m&&((sP&&iPL n)||
 (!zI n&&!iPL n&& (#[``Array.getInternalBorrowed,``Array.get!InternalBorrowed,
 ``Array.ugetBorrowed].contains n||(n !=``unsafeCast&&sH iOk m&&(ce.find? n).any fun ci=>!isUP ci&&(
 let op:=iO2 e n ci;let dS:=(ci.isAxiom&&gK e n==S0 .defn);!(ci.isAxiom&&!op&&!dS)&&(!op||tO iI e T0
 n ci)&&(!dS||sH iP m))))));let bo:=`ir_baked_override;let rS (i:Z) (cE:E) (cC:K) (sl:A N):CM _:=wM
 do {let (gC,mR0,rR):=(← IO.mkRef {},← IO.mkRef ({}:H Z Meta.State),← IO.mkRef ({}:H (Z×N) B));
 let mut (cs,cM0,pL0):=(#[],({}:H (Z×N) (A N)),ps);let (lR0,pS,cF,gE):=(if i==0 then l0 else aR cE,
 fun z=>(mirror% isPartialPanicSiteName) (sH iI) (mO cE) z (sH iS),cC.find?,gM cE);for o in sl do {
 let (pO,hC,iO):=(pS o,fun n=> oS (cF n),rO cC);let iP0 n:=mH iI cE n||(i>0&&mH iI pe n);let bvP:=
 al&&sH iS `Std.Tactic.BVDecide.Bitblast.BVExpr.Basic&&mO cE o==S0
 `Std.Tactic.BVDecide.Bitblast.BVExpr.Basic&&aH #[`Std.Tactic.BVDecide.BVExpr.decEq,
 `Std.Tactic.BVDecide.BVLogicalExpr.decEq] o;let oI n:=oIR cE cC pO n||(i>0&&oIR pe peC pO n)||(
 bvP&&n==``ptrAddrUnsafe);let (oR,oB0):=(.str o "_redArg",.str o "_boxed");
 let mut (stk,iV,cd): A N×NS×A (N×N×N):=(#[o],{},#[]);if oS (fIR cE oR) then {stk:=stk.push oR};
 if oS (fIR cE oB0) then {stk:=stk.push oB0};let rO0 b:CM B:=do {if let some v:=(← rR.get)[(i,b)]?
 then {return v};let v:B:=iR0 do {let r:=.str b "_redArg";if !iM1 cE lR0 b r then {return F0};
 let (mB,mR):=(gD cE zM b,gD cE zM r);let nt (t:IR.IRType):=if t==.object then .tobject else t;
 let aO (x y:A Q):=y.size<x.size||(y.size== 1&&y[0]!.ty matches .erased|.void);let (in0,mC):=(mB.any
 (·.inlineAttr?==S0 .inline),oS mR&& mB.any fun d=>if let .code c:=d.value then d.inlineAttr?==
 S0 .inline&&(lC c #[]).contains r else F0);let k (x:A Q) d:=((rL x.size).filter (jO F0 x
 d).contains).toArray.map (x[·]!);let eB1 xB bB xR bR:=(IR.addParamsRename ∅ (k xB bB) (k xR
 bR)).any (IR.FnBody.alphaEqv · bB bR);let c q rB rR:=(if let .str p s:=q then p==b&&s.startsWith
 "_closed_" else F0)&&iM1 cE lR0 b q&& if let some (.fdecl _ #[] r0 (.vdecl x _ (.fap f xs) (.ret
 (.var z))) _):=fIR cE q then f==r&&x== z&& xs.all (·==.erased)&&nt rB==nt r0&&nt r0==nt rR else F0;
 let cO0 a t (d:F):B:=if let .vdecl x _ (.fap q #[]) k:=d then c q a t&&(if let .ret (.var z):=k
 then x==z else if let .inc y _ _ _ (.ret (.var z)):=k then x==y&&y==z else F0) else F0;let p:=(fIR
 cE b,fIR cE r);if let (some (.fdecl _ xB rB bB _),some (.fdecl _ xR rR bR _)):=p then aO xB xR&&(
 mC||(oN mB&&oN mR&&((rSc F0 bB).1==#[r]||cO0 rB rR bB))||((in0||(oN mB&&oN mR))&&iR0 do {let (b1,
 b2):=((rSt (fun _=>F0) bB).1,(rSt (fun _=>F0) bR).1);pr (if nt rB==nt rR then eB1 xB b1 xR b2 else
 (rB matches .object|.tobject)&&rR.isScalar&&(ubR rR b1).any (eB1 xB · xR b2))})) else if let (
 some (.extern _ xB _ _),some (.fdecl _ xR _ _ _)):=p then mH iI cE b&&aO xB xR&&mC else if let (
 some (.fdecl _ xB _ _ _),some (.extern _ xR _ {entries:=[.opaque]})):=p then aO xB xR&&mC else
 if let (some (.extern _ xB _ {entries:=[.opaque]}),some (.extern _ xR _ {entries:=[.opaque]})):=p
 then aO xB xR&&(in0||oN mB&&oN mR) else F0};rR.modify (·.insert (i,b) v);return v};
 while !stk.isEmpty do {let f:=stk.back!;stk:=stk.pop;if sH iV f then {continue};iV:=sI iV f;
 if !iP0 f&&!iMM0 cE o&&(iMM0 cE f||getIRPhases cE f==.comptime) then {cs:=pU cs (o,f,bo)};if f==oR
 then {if !(← rO0 o) then {cs:=pU cs (o,f,bo)} } else if f==oB0&&!iM1 cE lR0 o f then {cs:=pU cs
 (o,f,bo)};let rF?:=fIR cE f;if let some d@(.fdecl _ _ _ b _):=rF? then {if (LCNF.getSigCore? cE zS
 f).any (!sOk · (S0 d)) then {cs:=pU cs (o,f,`lcnf_bad_sig)};for x in (rSc F0 b).1 do {let nA:=atT
 x==x;let bA←(if let .str (.str b "_redArg") "_boxed":=x then pr (hC b)<&&>(pr (!iM1 cE lR0 b x)<||>
 (!·)<$>rO0 b) else if let .str b "_redArg":=x then pr (hC b)<&&>(!·)<$>rO0 b else
 if let .str b "_boxed":=x then pr (hC b&&!iM1 cE lR0 b x) else pr (!hC x&&nA&&(let w:=(iO x);iP0
 w&&!iP0 x)));if bA then {cs:=pU cs (o,x,bo)};let t?:=(if hC x then S0 x else iR0 do {let b?:=(
 if let .str b "_redArg":=x then S0 b else if let .str b "_boxed":=x then S0 b else N0);
 if let some b:=b? then (if b !=o&&!o.isPrefixOf b&&(hC b||(nA&&oS (pX b)&&!iP0 b&&!iX b)) then S0 b
 else N0) else if !nA||iX x||o.isPrefixOf x then N0 else if iP0 x then (if zI x|| iPL x then S0 x
 else N0) else if oS (pX x) then S0 x else (S0 (iO x)).filter iP0});if let some t:=t? then {if !oI t
 then {cd:=cd.push (t,x,bo)}};if t?.all (fun t=>!hC x&&!iP0 x&&(oI t||bA||gE x !=gE t))&&!sH iV x
 then {stk:=stk.push x}}} else if let some (.extern _ _ _ e):=rF? then {let w:=iO (atT f);
 if e.entries != [.opaque]&&(f !=o||(!iEx cE o&&!mH iI cE o)) then {cs:=pU cs (o,f,
 `ir_baked_extern)} else if f !=o&&!oI w then {cd:=cd.push (w,f,`ir_baked_extern)}} else if f !=o
 then {cs:=pU cs (o,f,bo)}};if cd.isEmpty then {continue};let mut (cV,cS,qI,hC0,hP):=(sI {} o,#[o],
 0,iC o,pO);for (t,cl0,tg0) in cd do {let (oT,oP):=(al&& t==``getObjTagNat,al&&(iPL t||t==
 ``mkPanicMessageWithDecl));let eB:=if let .str b s:=t then if (s=="_impl"||s=="_override")&&gB cE
 b==S0 t&&(cF b).any (eB0 iS cE cC b t ·) then S0 b else N0 else N0;let st0 v hc hp:=sH v t||(oT&&
 hc) ||(oP&&hp)||eB.any (sH v);while !st0 cV hC0 hP&&qI<cS.size do {let u:=cS[qI]!;qI:=qI+1;let (
 pL',fU?)←(if let some r:=fD u i cE then pr (pL0,S0 r) else if let some r:=pL0.findSome? fun (g,p)=>
 fD u g p.1 then pr (pL0,S0 r) else ((mO cE u).filter (!iA cE ·)).elim (pr (pL0,N0)) fun m=>(fun (
 p',s?)=>(p',s?.bind fun (g,p)=>fD u g p.1))<$>gPr pe pfx pL0 m);pL0:=pL';if let some (dI,dE,
 dv):=fU? then {let mut ds:=cM0[(dI,u)]?.getD #[];if !cM0.contains (dI,u) then {setEnv (
 dE.setExporting F0);let ((r,_),s1)←(MetaM.run (cEx dI gC (←IO.mkRef {}) dv.value) {} ((←mR0.get)[
 dI]?.getD {}));mR0.modify (·.insert dI s1);ds:=r.toArray;cM0:=cM0.insert (dI,u) ds};for d in ds++
 dv.all.toArray do {if !sH cV d then {cV:=sI cV d;if !hC0&&iC d then {hC0:=T0};if !hP&&pS d then {
 hP:=T0};if !mH iI cE d then {cS:=cS.push d} } } } };let oB (_:Unit):=iP0 t&&!zI t&&Id.run do {
 let mut (iv,iq):=(eN,cV.fold (fun a d=>if iP0 d then a.push d else a) #[]);while !iq.isEmpty do {
 let b:=iq.back!;iq:=iq.pop;if sH iv b then {continue};iv:=sI iv b;if (gB cE b).any (fun im=>(im==
 t||(oS (pX t)&&gE t==gE im&&(uN0 t).getPrefix==im))&&(cF b).any (tB cE cC b im ·)) then {
 return T0};if let some v:=(cF b).bind (·.value? T0) then {iq:=fC v iq fun d s=>if iP0 d&&!sH iv d
 then s.push d else s} };return F0};unless st0 cV hC0 hP||(al&&oB ()) do {cs:=pU cs (o,cl0,
 tg0)} } };return cs};let iG:=irs.foldl (init:=({}:H Z (A N))) fun a (i,o)=>a.insert i ((a[i]?.getD
 #[]).push o);let mut c10:=cs;for (i,os) in iG do {if let some (cE,cC):=(if i==0 then S0 (pe,peC)
 else (ps.find? (·.1==i)).map fun (_,p)=>(p.1,cK p.1)) then {let nw:=max 1 (min ((os.size+63)/64)
 4);let sz:=(os.size+nw-1)/nw;c10:=(← (pTk pe nw fun k=>rS i cE cC (os.extract (k*sz) (min os.size (
 (k+1)*sz))))).foldl (fun a xs=>xs.foldl pU a) c10;let eP?:=(if pe.header.isModule&&
 pe.header.imports.all (!·.importAll) then S0 pe else N0);let scBad←(if i==0 then do
   let (locOs,impOs):=os.partition fun o=>oN (gM pe o);
   let b1←if aE locOs then pr #[] else chkScopedIRE pe sr0 locOs F0 eP? (oS ep?);
   let impOs2:=locOs.foldl (init:=impOs) fun a c=>match peC.find? c with
     | some (.defnInfo dv)=>dv.value.foldConsts a fun d s=>if oS (gM pe d) then s.push d else s
     | _=>a;
   let b2←if aE impOs2 then pr #[] else chkScopedIRE (ep?.getD pe) sr0 impOs2 (oS ep?) eP?;
   pr (b1++b2)
 else chkScopedIRE cE sr0 os T0 eP?:IO _);
 c10:=scBad.foldl pU c10} };pr c10});
 let indBad ← if aE indS then pr #[] else (match ep? with
   | some eP => do
     let (impI, locI) := indS.partition fun c => oS (gM eP c)
     let bImp ← if aE impI then pr #[] else verIndExtsE eP sr0 impI T0 pure
     let bLoc ← if aE locI then pr #[] else verIndExtsE pe sr0 locI F0
     pr (bImp ++ bLoc)
   | none => verIndExtsE pe sr0 indS F0 : IO _);
 let cF1 := indBad.foldl (fun a b => pU a (b, b, `ir_baked_override)) cF0;
 pr ((⟨aA,aA.filter (!(
 mirror% allowedStd3Axioms).contains ·),un0,ex0,mt0,oq0,ms0,ib,cF1,#[],#[],F0,F0,F0,
 kE?⟩:Std3Report),nI)};(·.1)<$>IO.ofExcept (←BaseIO.asTask (prio:=.dedicated) (go.toIO c1 {
 env:=pe}).toBaseIO).get}
def mRp (r:Std3Report) (fv:A S) hM hLM hLP kE?:=show Std3Report from iR0 do {
 let tc:=" in transitive closure";let tr:=" declaration"++tc++": ";let v:=r.8.foldl (fun a (c,i)=>
 a.push s!"@[implemented_by {i}] override{tc}: {c}") (r.9.foldl (fun a (c,d,t)=>a.push
 s!"@[csimp] override {c} -> {d} (via {t}){tc}") (#[(r.7,"unknown / unchecked constant: "),(r.2,
 "disallowed axiom outside std3: "),(r.3,"unsafe"++tr),(r.5,"meta"++tr),(r.6,"partial / opaque"++
 " / unexposed"++tr),(r.4,"@[extern]"++tr)].foldl (init:=#[(!fv.isEmpty,"local hypothesis / "++
 "section variable (FVar): "++", ".intercalate fv.toList),(hM,"unresolved expression metavariable "
 ++"(MVar)"),(hLM,"unresolved universe level metavariable (LevelMVar)"),(hLP,"unbound universe "++
 "level parameter (Level.param)")].foldl (init:=#[]) (fun a (b,m)=>if b then a.push m else a)) fun v
 (xs,p)=>xs.foldl (fun a x=>a.push s!"{p}{x}") v));let e:=kE?.elim v (v.push
 s!"kernel type-check failed: {·}");pr ⟨r.1,r.2,r.3,r.4,r.5,r.6,r.7,r.8,r.9,fv,e,hM,hLM,hLP,kE?⟩}
def tR (e:E):CM (O Std3Report):=do {pr<|(if debug.skipKernelTC.get (←getOptions) then
 some "debug.skipKernelTC enabled" else if ![0,1024,1025].contains e.header.trustLevel then
 some "unexpected trustLevel" else N0).map fun s=>
 ({violations:=#[s!"kernel trust failed: {s}"],kernelError?:=S0 s}:Std3Report)}
def aEC (h:X) (e?:O X) cfg vI:=show MetaM _ from do {let (pe,iM):=((←gE).setExporting F0,
 instantiateMVars);if let some r←tR pe then {return (r,#[])};let (h,e?,lc):=(←iM h,←e?.mapM iM,←gL);
 let eT?←((some<$>(iT h>>=iM))<|>pN);let fv:=#[some h,eT?,e?].foldl (init:=#[]) fun a o=>o.elim a
 fun x=>(collectFVars {} x).fvarIds.foldl (fun a f=>pU a ((lc.find? f).elim s!"<fvar {f.name}>" (
 s!"{·.userName} ({f.name})"))) a;let (f,k):=(fun g=>g h|| eT?.any g||e?.any g,←getOptions);
 let (hM,hLM,hLP):=(f (·.hasMVar),f (·.hasLevelMVar),f (·.hasLevelParam));let (kT?,kE?)←(
 if fv.isEmpty&&!(hM||hLM||hLP) then cKV k pe h e? else pr (N0,N0));let g:=Expr.getUsedConstants;
 let (sc,nI)←(sC0 (#[eT?,kT?,e?].foldl (·++·.elim #[] g) (g h)) cfg vI);pr (mRp sc fv hM hLM (hLP||
 kT?.any (·.hasLevelParam)) (kE?<|>sc.15),nI)}
def uIm (k?:O ImportStamp) (c:Std3Config) (a:A (Z×N):=#[]):IO (Z×V2):= k?.elim (pr (0,{})) fun k=>
 iCa.atomically do {let (g1,v0,chg):=(←get).elim (1,{},T0) fun (g,k0,c0,v)=> if k0==k&&c0==c then (
 g,v,F0) else (g+1,{},T0);let v1:=a.foldl (·.insert ·) v0;if chg||!a.isEmpty then {set (S0 (g1,k,c,
 v1))};pr (g1,v1)}
def aDC (d:N) (c:Std3Config:={}) (vI:V2:={}):=show CoreM _ from do {let pe:= (←gE).setExporting F0;
 if let some r←tR pe then {return (r,#[])};((cK pe).find? d).elim (
 pr ({missingDecls:=#[d],violations:=#[s!"unknown declaration: {d}"]},#[])) fun ci=>do {let h (f:
 X→B):=f ci.type||(vT ci).any f;let (hF,hM,hL,hP):=(h (·.hasFVar),h (·.hasMVar),h (·.hasLevelMVar),h
 (u ci.levelParams));let (sc,nI)←sC0 #[d] c vI;pr (mRp sc (if hF then #["<fvar in declaration>"]
 else #[]) hM hL hP ((← if !(hF||hM||hL||hP)&&oS (gM pe d) then (cDK pe #[(d,ci)] F0) else
 pN)<|>sc.kernelError?),nI)} }
end
public meta section
open Lean Meta Std Compiler
def importStamp? (e:Environment):IO (Option ImportStamp):=do {let pe:=e.setExporting false;
 let (iS,eS,cS,h,peC):=(implementedByAttr.ext.getState pe,externAttr.ext.getState pe,
 CSimp.ext.ext.getState pe,pe.header,cK pe);let q:=(privateHeader++h.mainModule).num 0;let (sp,g,(_,
 d?),bk) ← (getD pe);let ps:=bk.map (·.2.2.2);
 let iSOk := iS.1.all (fun c => (gB pe c).any fun im => (peC.find? c).any (iCI pe peC c im)) &&
   iS.2.foldl (fun b c im => b && (peC.find? c).any (iCI pe peC c im)) T0;
 if !iSOk||eS.1.length+eS.2.size+cS.newEntries.length !=0||![0,1024,1025].contains
 h.trustLevel||!cS.stateStack.all (·.state.map.map₂.isEmpty)||(← cPeIO pe peC q sp d?).isSome then {
 return none};let m:=peC.constants.map₂;if m.foldl (init:=false) (fun r n _=>r|| (isUnsafeRecName?
 n).any fun b=>(gM pe b).isSome||!m.contains b||(pX b).any (· !=q)||ps.any fun (_,p)=>((cK
 p.1).find? b).isSome) then {return none};pure (some (h.mainModule,h.moduleNames,h.moduleData.foldl
 (·+·.constants.size) 0,sp,g))}
def auditExprStd3 (h : Expr) (e? : Option Expr := none) (c : Std3Config := {}) :
    MetaM Std3Report := (·.1) <$> aEC h e? c {}
def ensureStd3Closed (h : Expr) (c : Std3Config := {}) : MetaM Unit := do
  cR "expression" (← auditExprStd3 h none c)
def ensureStd3ClosedOfType (h e : Expr) (c : Std3Config := {}) : MetaM Unit := do
  cR "typed expression" (← auditExprStd3 h e c)
structure Std3Session where private mk ::
 private st:Std3Config×Option ImportStamp×Nat×HashSet (Nat×Name):=({},none,0,{}) deriving Inhabited
def ensureStd3ClosedOfTypeIn (s:Std3Session) (h e:Expr) (c:Std3Config:={}):MetaM Std3Session:=do {
 let k?←importStamp? (←getEnv);let (g0,i0)←uIm k? c;let (sc,st,sg,sv):=s.st;let s0:=if !oS k?|| sc
 !=c||st !=k?||sv.isEmpty||sg==g0 then i0 else if i0.isEmpty then sv else if sv.size<i0.size then
 sv.fold (·.insert ·) i0 else i0.fold (·.insert ·) sv;let (r,a)←(aEC h e c s0);cR "typed expression"
 r;let j?←(if oS k? then do importStamp? (←getEnv) else pure none);pure ⟨(c,j?,← if oS j? then (
 if a.isEmpty&&j?==k? then pure (if s0.size==i0.size then g0 else 0,s0) else uIm j? c a) else pure (
 0,{}))⟩}
def auditDeclStd3 (d : Name) (c : Std3Config := {}) : CoreM Std3Report := (·.1) <$> aDC d c
def checkDeclStd3 (d:Name) (c:Std3Config:={}):CoreM Unit:=do {let e←getEnv;let k?←importStamp? e;
 let (r,a)←(aDC d c (←uIm k? c).2);cR s!"declaration `{d}`" r;if !a.isEmpty&&oS k? then {let _ ← (
 uIm k? c a)}}

end
end LeanQbe.T.Native.Std3Guard
