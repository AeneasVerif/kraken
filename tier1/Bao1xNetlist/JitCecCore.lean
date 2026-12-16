/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.CecCore
public import Tier1.PostKit
public import LeanQbeAttest
meta import Lean
meta import LeanQbeAttest
meta import Tier1.PostKit
meta import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.CecCore
meta import LeanQbe.T.Examples.Native.CecFrontDoorProc
meta import LeanQbe.T.Examples.Cec.Seq.StepMiter
meta import LeanQbe.T.Examples.Cec.ShardCover
meta import LeanQbe.T.Examples.Cec.Seq.AigerEncode
meta import LeanQbe.T.Examples.Quartz.Backend.FastEncode
meta import LeanQbe.T.Examples.Cec.Netlist.SeqBridge
/-!
# Tier-1 JIT-Attested CEC Meta Combinators & Tactics (`JitCecCore`)
Thin Tier-1 `LeanQbe.Attest.runExec` / `runExecBatch` meta combinators and tactics (`jit_cecfd_*`)
over the pure `<= std3` Tier-0 theorem core `LeanQbe.T.Examples.Quartz.Bao1x.Netlist.CecCore`
(in `LeanQbe/T/Examples/Quartz/Bao1x/Netlist/CecCore.lean`).
-/
set_option autoImplicit false
namespace JitCecCore

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic LeanQbe.T.Native LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec LeanQbe.T.Examples.Cec.Ref LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.ShardCover LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Quartz.Backend LeanQbe.T.Examples.Native.CecFrontDoorProc
open LeanQbe.T.Examples.Cec.Netlist.SeqBridge CecCore
public section
export CecCore (encodeFdPairPackSized encodeFdPairPackAigerSized encodeFdPairPackCombAigerSized
  chunkLeftAiger chunkRightAiger checkChunksCover checkChunkBounds elabNetStep aigerNetStep
  RMapMatchesPerm idPermRMap trimProbCoi encodeFdPairPackSized_valid toList_encodeFdPairPackSized
  toList_encodeFdPairPackAigerSized toList_encodeFdPairPackCombAigerSized encodeAigerSeq_len_eq
  chunkLeftAiger_wf chunkRightAiger_wf miterEquiv_of_chunkEvalComb miterEquiv_of_chunkCecFdPost
  checkChunkBounds_sound checkChunksCover_sound miterEquiv_of_chunks_checked
  miterEquiv_of_coi_shards evalComb_eq_of_aigerCecFdPost seqTraceEquiv_of_aigerCecFdPost
  miterNonEquiv_of_aigerCecFdPost quartzComb_eq_elabNetlist_of_cecFdPost
  quartzSeq_traceEquiv_elabNetlist_of_miterEquiv
  quartzSeq_traceEquiv_elabNetlist_unmasked_of_miterEquiv
  quartzSeq_traceEquiv_elabNetlist_of_cecFdPost singleStepEquiv_aiger_of_miterEquiv
  quartzSeq_bvTraceEquiv_aiger_of_miterEquiv quartzSeq_bvTraceEquiv_elabNetlist_of_miterEquiv
  idPermRMap_matches miterEquiv_of_combStepMiter_evalComb AttestedCombShardPack
  attestedCombShardPack_of_cecFdPost quartzSeq_bvTraceEquiv_elabNetlist_of_trim_cover)
end
/-! ## 5. Reusable `runExec` / `runExecBatch` Meta Combinators & Tactics -/
meta section
/-- Kind of attested execution observation axiom minted by `LeanQbe.Attest`. -/
public inductive AttestObsKind where | native | interp deriving Repr, BEq, DecidableEq
/-- Evaluate a `SizedBytes`-typed Lean expression to a `ByteArray` in the kernel. -/
public def evalSizedBytesK (sbE : Lean.Expr) : MetaM ByteArray := do
  match Kernel.whnf (← getEnv) {} (mkApp (mkConst ``SizedBytes.n) sbE) with
  | .ok w => match w.consumeMData.rawNatLit? with
    | some n => return decodeByteArray n
    | none => throwError "bao1x_jit_cec: expected Nat literal from SizedBytes.n, got{indentExpr w}"
  | .error _ => throwError "bao1x_jit_cec: kernel reduction failed on{indentExpr sbE}"
/-- Evaluate a `Nat`-typed Lean expression in the kernel. -/
public def evalNatK (e : Lean.Expr) : MetaM Nat := do
  if let some n := e.consumeMData.rawNatLit? then return n
  match Kernel.whnf (← getEnv) {} e with
  | .ok w => w.consumeMData.rawNatLit?.getDM (throwError "bao1x_jit_cec: expected Nat literal")
  | .error _ => throwError "bao1x_jit_cec: kernel reduction failed on{indentExpr e}"
/-- Build an `O(N)` `ByteArray` `FDP1` pack from `(g0, g1, rm)`. -/
public def fastEncodeFdPairPackBA (g0 g1 : AigerSeq) (rm : RMap) : ByteArray :=
  SeqBridge.fastEncodeFdPairPackBA (fastEncodeAigerSeqBA g0) (fastEncodeAigerSeqBA g1)
    (if rm.entries.isEmpty && rm.piConsts.isEmpty then .empty else fastEncodeRMapBA rm)
/-- Extract `(sb0, sb1, outsE)` from `cecFdPost`. -/
public def destructCecFdPost (hPost : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let p ← Tier1.PostKit.destructNativePost hPost 2; return (p.inSbs[0]!, p.inSbs[1]!, p.outsE)
/-- Run a parallel batch of `(FDP1 pack, hints)` checks through `LeanQbe.Attest.runExecBatch`. -/
public def runExecBatchCecFd (workCap : Nat) (batch : Array (ByteArray × ByteArray))
    (expectedRcs : Array UInt64) (cfg : ExecConfig := {}) :
    MetaM (Array (ExecResult × Lean.Expr)) := do
  let procE := mkApp (mkConst ``cecFdProc) (mkNatLit workCap)
  let outs ← LeanQbe.Attest.runExecBatch procE (batch.map fun (p, h) => #[p, h]) cfg
  for i in [0:outs.size] do
    let (res, _) := outs[i]!; let want := expectedRcs.getD i 20
    unless res.rc == want do throwError "bao1x_jit_cec: shard #{i} rc={res.rc}, want {want}"
  return outs
/-- Run a single `(FDP1 pack, hints)` check through `LeanQbe.Attest.runExec` over `cecFdProc`. -/
public def runExecCecFdSingle (workCap : Nat) (packBA hintsBA : ByteArray)
    (wantRc : UInt64 := 20) (cfg : ExecConfig := {}) : MetaM (ExecResult × Lean.Expr) :=
  (·[0]!) <$> runExecBatchCecFd workCap #[(packBA, hintsBA)] #[wantRc] cfg
private def mkBoolTrueRefl (e : Lean.Expr) : Lean.Expr :=
  Tier1.PostKit.mkDefEqRefl (mkConst ``Bool) e (mkConst ``Bool.true)
private def mkNatLtDecide (lhs rhs : Lean.Expr) : MetaM Lean.Expr := mkLt lhs rhs >>= mkDecideProof
private def mkNatLeDecide (lhs rhs : Lean.Expr) : MetaM Lean.Expr := mkLe lhs rhs >>= mkDecideProof
private def parseOptWorkCap (stx? : Option Syntax) (defaultCap : Nat) : TacticM Nat :=
  stx?.elim (pure defaultCap) fun stx => do
    evalNatK (← Elab.Term.elabTerm stx (some (mkConst ``Nat)))
/-- Unpack a concrete `List α` expression into an `Array Lean.Expr` of its elements. -/
public partial def unpackListExpr (e : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let w ← whnf e; match w.consumeMData.getAppFnArgs with
  | (``List.nil, _) => return #[]
  | (``List.cons, #[_, hd, tl]) => return #[hd] ++ (← unpackListExpr tl)
  | _ => throwError "bao1x_jit_cec: expected concrete list, got{indentExpr w}"
private def obsTier0ExactRoots : Array String := #["LeanQbe", "LeanQbeAmd64", "LeanQbeArm64",
  "LeanQbeBootstrap0", "LeanQbeBedrock2", "LeanQbeXed", "LeanQbeTest", "LeanQbeBootstrap0Test",
  "Claims", "Kraken", "KrakenAArch64", "KrakenRISCV", "KrakenRunnerX64", "KrakenRunnerAArch64",
  "KrakenRunnerRISCV", "Att2Intel", "Bedrock2C", "scripts"]
private def isTier0ObsModule (mod : Name) : Bool := match mod.getRoot with
  | .str .anonymous raw =>
    let s1 := if raw.startsWith "«" then (raw.drop 1).toString else raw
    let r := if s1.endsWith "»" then (s1.dropEnd 1).toString else s1
    obsTier0ExactRoots.contains r || r.startsWith "LeanQbeClaims" || r.startsWith "Main"
  | _ => false
private def obsPrivModOf? (c : Name) : Option Name := match Lean.privatePrefix? c with
  | some (.num p 0) => go p | _ => none
where go : Name → Option Name
  | .str p s => if p == Lean.privateHeader then some (.str .anonymous s) else (go p).map (.str · s)
  | _ => none
private def obsModName? (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).bind (env.header.moduleNames[·.toNat]?)
private def isTier0ObsAxiom (qEnv : Environment) (ax : Name) : Bool :=
  let u := Lean.privateToUserName ax
  isTier0ObsModule ax || (obsPrivModOf? ax).any isTier0ObsModule ||
    (obsModName? qEnv ax).any isTier0ObsModule ||
    ((qEnv.getModuleIdxFor? ax).isNone && isTier0ObsModule qEnv.header.mainModule) ||
    (u.getPrefix.getPrefix != Name.anonymous && isTier0ObsModule u)
private def isObsDigitsSuffix (rest : String) : Bool :=
  rest.isEmpty || (rest.startsWith "_" &&
    let segs := (rest.drop 1).toString.splitOn "_"
    !segs.isEmpty && segs.all fun s => !s.isEmpty && s.all Char.isDigit)
/-- Classify an auxiliary axiom name (`_native_obs[_<digits>]` or `_interp_obs[_<digits>]`). -/
public def classifyAttestObsName? (ax : Name) : Option AttestObsKind :=
  if (ax.toString.splitOn "_native_obs_unpinned").length > 1 then none else match ax with
    | .str _ leaf =>
      if leaf.startsWith "_native_obs" && isObsDigitsSuffix (leaf.drop 11).toString then
        some .native
      else if leaf.startsWith "_interp_obs" && isObsDigitsSuffix (leaf.drop 11).toString then
        some .interp else none
    | _ => none
private def isPinnedNativeByteSem? (env : Environment) (pinE : Lean.Expr) : Option Name :=
  match pinE.consumeMData with
  | .const nm [] =>
    let (mX, mA) := (`LeanQbe.T.Amd64.Native.ByteSem, `LeanQbe.T.Arm64.Native.ByteSem)
    if nm == `LeanQbe.T.Amd64.Native.byteSem && obsModName? env nm == some mX then some mX
    else if nm == `LeanQbe.T.Arm64.Native.byteSem && obsModName? env nm == some mA then some mA
    else none
  | _ => none
private def modTransitivelyImports (env : Environment) (src target : Name) : Bool := Id.run do
  if src == target then return (env.getModuleIdx? src).isSome
  let mut (visited, stk) : Std.HashSet Name × Array Name := ({}, #[src])
  while !stk.isEmpty do
    let m := stk.back!; stk := stk.pop
    if visited.contains m then continue
    visited := visited.insert m
    let some md := (env.getModuleIdx? m).bind (env.header.moduleData[·]?) | continue
    for imp in md.imports do if !imp.isMeta then
      if imp.module == target then return true
      if !visited.contains imp.module then stk := stk.push imp.module
  return false
private def isKernelStringLit (env : Environment) (fnE : Lean.Expr) : Bool :=
  match fnE.consumeMData with
  | .lit (.strVal _) => true
  | e => match Kernel.whnf env {} e with
    | .ok v => (v.consumeMData matches .lit (.strVal _)) | .error _ => false
private def extractNativeImgNames (imgE : Lean.Expr) : List Name :=
  match imgE.consumeMData with
  | .proj ``LeanQbe.T.Native.Realization 0 rE =>
    rE.consumeMData.getAppFn.consumeMData.constName?.toList
  | e => match e.getAppFn.consumeMData.constName?, e.getAppArgs with
    | some ``LeanQbe.T.Native.Realization.image, #[_, uE, rE] =>
      [rE.consumeMData.getAppFn.consumeMData.constName?,
       uE.consumeMData.getAppFn.consumeMData.constName?].filterMap id
    | some c, _ => [c] | none, _ => []
private def extractInterpImgNames (flatNatE : Lean.Expr) : List Name :=
  match flatNatE.consumeMData with
  | .proj ``LeanQbe.T.Native.InterpRealization 0 irE =>
    irE.consumeMData.getAppFn.consumeMData.constName?.toList
  | e => match e.getAppFn.consumeMData.constName?, e.getAppArgs with
    | some ``LeanQbe.T.Native.InterpRealization.flatNat, #[uE, irE] =>
      [irE.consumeMData.getAppFn.consumeMData.constName?,
       uE.consumeMData.getAppFn.consumeMData.constName?].filterMap id
    | some c, _ => [c] | none, _ => []
private def checkObsTypeShape (axEnv : Environment) (kind : AttestObsKind) (ax : Name)
    (ty : Lean.Expr) (allowedImgs : Option (List Name)) (privMod? : Option Name := none) :
    Except String Unit := do
  let tyClean := ty.consumeMData
  let (head, args) := (tyClean.getAppFn.consumeMData, tyClean.getAppArgs)
  match kind with
  | .native =>
    let (retC, specM) := (``LeanQbe.T.Native.CodeImage.Returns, `LeanQbe.T.Native.Spec)
    unless head == Lean.Expr.const retC [] && obsModName? axEnv retC == some specM &&
        args.size == 6 do
      .error s!"forged/malformed _native_obs type in {ax}: expected CodeImage.Returns"
    let some pinMod := isPinnedNativeByteSem? axEnv args[1]! | .error s!"unpinned byteSem in {ax}"
    if let some pm := privMod? then
      unless modTransitivelyImports axEnv pm pinMod && modTransitivelyImports axEnv pm specM do
        .error s!"module {pm} of {ax} does not transitively import canonical {pinMod}"
    unless isKernelStringLit axEnv args[2]! do
      .error s!"non-literal entry symbol in _native_obs {ax}"
    if let some allowed := allowedImgs then
      let imgNames := extractNativeImgNames args[0]!
      unless imgNames.any allowed.contains do
        .error s!"disallowed image {imgNames} in _native_obs {ax} (allowed: {allowed})"
  | .interp =>
    let (resC, okC, flatC) := (``LeanQbe.T.Native.InterpCallResult,
      ``LeanQbe.T.Native.InterpCallResult.ok, ``LeanQbe.T.Native.interpFlatNatResult)
    let (vmM, codM) := (`LeanQbe.T.Native.InterpVM, `LeanQbe.T.Native.InterpCodec)
    unless (match head with | .const ``Eq [u] => u.normalize == Level.one | _ => false) &&
        args.size == 3 do
      .error s!"forged/malformed _interp_obs type in {ax}: expected Eq at Level 1"
    let (eqTyE, lhsE, rhsE) := (args[0]!.consumeMData, args[1]!.consumeMData, args[2]!.consumeMData)
    let (lhsHead, lhsArgs) := (lhsE.getAppFn.consumeMData, lhsE.getAppArgs)
    let (rhsHead, rhsArgs) := (rhsE.getAppFn.consumeMData, rhsE.getAppArgs)
    unless eqTyE == Lean.Expr.const resC [] && obsModName? axEnv resC == some vmM &&
        lhsHead == Lean.Expr.const flatC [] && obsModName? axEnv flatC == some codM &&
        lhsArgs.size == 5 && rhsHead == Lean.Expr.const okC [] &&
        obsModName? axEnv okC == some vmM && rhsArgs.size == 1 do
      .error s!"forged/malformed _interp_obs equation in {ax}"
    if let some pm := privMod? then
      unless modTransitivelyImports axEnv pm vmM && modTransitivelyImports axEnv pm codM do
        .error s!"module {pm} of {ax} does not transitively import canonical InterpVM/InterpCodec"
    unless isKernelStringLit axEnv lhsArgs[1]! do
      .error s!"non-literal entry symbol in _interp_obs {ax}"
    if let some allowed := allowedImgs then
      let imgNames := extractInterpImgNames lhsArgs[0]!
      unless imgNames.any allowed.contains do
        .error s!"disallowed interp image {imgNames} in _interp_obs {ax} (want: {allowed})"
private def collectInitMods (env : Environment) : Std.HashSet Name := Id.run do
  let mut (s, q) : Std.HashSet Name × Array Name :=
    ({}, if (env.getModuleIdx? `Init).isSome then #[`Init] else #[])
  while !q.isEmpty do
    let m := q.back!; q := q.pop
    if s.contains m then continue
    s := s.insert m
    if let some d := (env.getModuleIdx? m).bind (env.header.moduleData[·]?) then
      for imp in d.imports do if !s.contains imp.module then q := q.push imp.module
  return s
private def isInitMod (initMods : Std.HashSet Name) (env : Environment) (c : Name) : Bool :=
  (obsModName? env c).any initMods.contains
private def isOpEnv (env : Environment) (c : Name) (ci : ConstantInfo) : Bool :=
  (ci matches .opaqueInfo _) || Lean.getOriginalConstKind? env c == some .opaque
private def isTrustedOpaqueEnv (initMods : Std.HashSet Name) (env : Environment) (alsoWF : Bool)
    (c : Name) (ci : ConstantInfo) : Bool :=
  !ci.isUnsafe && (Lean.Compiler.getImplementedBy? env c).isNone &&
    LeanQbe.T.Native.Std3Guard.isTrustedOpaqueName initMods.contains (obsModName? env)
      alsoWF (env.contains (c ++ `_unsafe_rec)) (Lean.isExtern env c) c
private def peelNLams : Nat → Lean.Expr → Option Lean.Expr
  | 0, e => some e | k + 1, .lam _ _ b _ => peelNLams k b | _, _ => none
private def isGenuineCasesOn (env : Environment) (casesOnNm : Name) : Bool :=
  match casesOnNm with
  | .str ind "casesOn" => match env.find? ind, env.find? casesOnNm with
    | some (.inductInfo iv), some (.defnInfo cov) =>
      Lean.isCasesOnRecursor env casesOnNm && env.getModuleIdxFor? casesOnNm ==
        env.getModuleIdxFor? ind && !iv.isUnsafe && cov.safety == .safe &&
        !Lean.isExtern env casesOnNm && (Lean.Compiler.getImplementedBy? env casesOnNm).isNone &&
      match Lean.mkCasesOnImp env.checked.get ind with
      | .ok (.defnDecl want) =>
        cov.levelParams == want.levelParams && cov.type == want.type && cov.value == want.value
      | _ => iv.numCtors == 1 && !iv.isRec && iv.numIndices == 0 &&
        match iv.ctors[0]?.bind env.find?, peelNLams (iv.numParams + 3) cov.value with
        | some (.ctorInfo ctv), some body =>
          body == mkAppN (.bvar 0)
            ((Array.range ctv.numFields).map (Lean.Expr.proj ind · (.bvar 1)))
        | _, _ => false
    | _, _ => false
  | _ => false
private def isTrustedCtorIdxImpl (env : Environment) (c imp : Name) (ci : ConstantInfo) :
    Bool := Id.run do
  let (.str ind "ctorIdx", .defnInfo cv) := (c, ci) | return false
  let (some (.inductInfo iv), some (.defnInfo iv2)) := (env.find? ind, env.find? imp) | return false
  let (gM, lp, mI, p, n, k) := (env.getModuleIdxFor?, iv.levelParams, env.getModuleIdxFor? ind,
    iv.numParams, iv.numIndices, iv.numCtors)
  let ar := p + n + 1
  let some cB := peelNLams ar cv.value | return false
  let some (.app (.app (.const tf [_]) indTy) (.bvar 0)) := peelNLams ar iv2.value | return false
  let (casesOnNm, as) := (mkCasesOnName ind, cB.getAppArgs)
  imp == Name.str c "_impl" && !iv.isUnsafe && k != 1 && cv.safety == .safe &&
    isGenuineCasesOn env casesOnNm && !Lean.isExtern env c && Lean.isProtected env c &&
    Lean.isProtected env imp && gM c == mI && gM imp == mI && cv.levelParams == lp &&
    cB.getAppFn == Lean.Expr.const casesOnNm (Level.one :: lp.map Level.param) &&
    as.size == ar + 1 + k && as[ar]! == .bvar 0 &&
    (List.range p).all (fun i => as[i]! == .bvar (n + p - i)) &&
    (List.range n).all (fun j => as[p + 1 + j]! == .bvar (n - j)) &&
    (List.range k).all (fun i => (iv.ctors[i]?.bind env.find?).any fun
      | .ctorInfo v => peelNLams v.numFields as[ar + 1 + i]! == some (.lit (.natVal i))
      | _ => false) && !Lean.isExtern env imp && (Lean.Compiler.getImplementedBy? env imp).isNone &&
    iv2.levelParams == lp && iv2.type == cv.type && iv2.safety == .unsafe && iv2.hints == .opaque &&
    tf == ``getObjTagNat && indTy.getAppFn.constName? == some ind
private def isTrustedInitImpl (initMods : Std.HashSet Name) (env : Environment) (c imp : Name)
    (ci : ConstantInfo) : Bool :=
  !ci.isUnsafe && !isOpEnv env c ci && !LeanQbe.T.Native.Std3Guard.isImpureInitDecl c &&
    isInitMod initMods env c && go 32 imp (({} : Std.HashSet Name).insert c)
where
  go : Nat → Name → Std.HashSet Name → Bool
    | 0, _, _ => false
    | k + 1, cur, seen => !seen.contains cur && isInitMod initMods env cur &&
        (Lean.Compiler.isUnsafeRecName? cur).isNone &&
        !LeanQbe.T.Native.Std3Guard.isImpureInitDecl cur &&
        match env.find? cur with
        | none => false
        | some curCi =>
          (!isOpEnv env cur curCi || isTrustedOpaqueEnv initMods env false cur curCi) &&
          match Lean.Compiler.getImplementedBy? env cur with
          | some nxt => go k nxt (seen.insert cur) | none => true
private def isAllowedImplBy (initMods : Std.HashSet Name) (env : Environment) (c imp : Name)
    (ci : ConstantInfo) : Bool :=
  isTrustedInitImpl initMods env c imp ci || isTrustedCtorIdxImpl env c imp ci ||
  (!ci.isUnsafe && !isOpEnv env c ci && !Lean.isExtern env c && !Lean.isExtern env imp &&
    (Lean.Compiler.getImplementedBy? env imp).isNone &&
    match LeanQbe.T.Native.Std3Guard.classifySpecialImpl initMods.contains
        (obsModName? env) c imp, env.find? imp with
    | 1, _ => true | 2, some impCi => isTrustedOpaqueEnv initMods env true imp impCi
    | 3, some (.defnInfo v) => v.levelParams == ci.levelParams && v.type == ci.type
    | _, _ => false)
private def hasUnboundLevelParam (allowed : List Name) (e : Lean.Expr) : Bool :=
  e.hasLevelParam && (Lean.collectLevelParams {} e).params.any (!allowed.contains ·)
private def isValidUnsafeRecHeader (env : Environment) (c : Name) (ci : ConstantInfo) :
    Option (DefinitionVal × DefinitionVal) :=
  match ci, env.find? (c ++ `_unsafe_rec) with
  | .defnInfo cv, some (.defnInfo urv) =>
    let ur := c ++ `_unsafe_rec
    let ok := cv.safety == .safe && !Lean.isNoncomputable env c &&
      Lean.Meta.recExt.isTagged env c && urv.safety == .partial && urv.hints == .opaque &&
      urv.levelParams == cv.levelParams && urv.type == cv.type &&
      obsModName? env ur == obsModName? env c && !Lean.isExtern env ur &&
      (Lean.Compiler.getImplementedBy? env ur).isNone && !Lean.isMarkedMeta env ur &&
      !env.contains (ur ++ `_unsafe_rec) && urv.all == cv.all.map (· ++ `_unsafe_rec) &&
      !urv.value.hasFVar && !urv.value.hasMVar && !urv.value.hasLevelMVar &&
      !hasUnboundLevelParam urv.levelParams urv.value &&
      urv.value.getUsedConstants.all (fun n => (Lean.Compiler.isUnsafeRecName? n).all
        cv.all.contains) &&
      cv.all.all (fun b => obsModName? env (b ++ `_unsafe_rec) == obsModName? env c &&
        Lean.Meta.recExt.isTagged env b && match env.find? b with
          | some (.defnInfo bv) => bv.safety == .safe && !Lean.isNoncomputable env b
          | _ => false) &&
      ((Lean.Elab.Structural.eqnInfoExt.find? env c).isSome ||
        (Lean.Elab.WF.eqnInfoExt.find? env c).isSome)
    if ok then some (cv, urv) else none
  | _, _ => none
private abbrev AuditCSimpMap := Std.HashMap Name (Array Lean.Compiler.CSimp.Entry)
private def pushCSimpEntry (m : AuditCSimpMap) (e : Lean.Compiler.CSimp.Entry) : AuditCSimpMap :=
  let a := m[e.fromDeclName]?.getD #[]
  if a.any (·.thmName == e.thmName) then m else m.insert e.fromDeclName (a.push e)
private def collectModCSimp (env : Environment) : AuditCSimpMap := Id.run do
  let mut out : AuditCSimpMap := {}
  for i in [0:env.header.moduleNames.size] do
    for ent in Lean.Compiler.CSimp.ext.ext.getModuleEntries env i do
      out := pushCSimpEntry out (match ent with | .global x | .scoped _ x => x)
  return out
private def collectAllCSimpFrom (env : Environment) : AuditCSimpMap := Id.run do
  let mut out := collectModCSimp env; let csExt := Lean.Compiler.CSimp.ext.ext.getState env
  for ent in csExt.newEntries do
    out := pushCSimpEntry out (match ent with | .global x | .scoped _ x => x)
  for fr in csExt.stateStack do
    for (_, e) in fr.state.map.map₂.toList do out := pushCSimpEntry out e
  for (_, e) in (Lean.Compiler.CSimp.ext.getState env).map.toList do out := pushCSimpEntry out e
  return out
private def checkKernelProp (env : Environment) (ty : Lean.Expr) : Bool :=
  match Kernel.check env {} ty with
  | .ok (.sort .zero) => true
  | .ok kty => (Kernel.whnf env {} kty).toOption == some (.sort .zero) | .error _ => false
private def hasForeignCSimpIn (initMods : Std.HashSet Name) (env : Environment)
    (csMap : AuditCSimpMap) : Bool :=
  csMap.fold (init := false) fun bad fromDecl es => bad || es.any fun e =>
    obsModName? env e.thmName != obsModName? env fromDecl &&
    !(isInitMod initMods env fromDecl && isInitMod initMods env e.thmName &&
      isInitMod initMods env e.toDeclName &&
      !LeanQbe.T.Native.Std3Guard.isImpureInitDecl e.toDeclName)
private def hasForeignUnsafeRecIn (initMods : Std.HashSet Name) (env : Environment) :
    Bool := Id.run do
  let (mods, mds) := (env.header.moduleNames, env.header.moduleData)
  for i in [0:min mods.size mds.size] do
    let modNm := mods[i]!; if initMods.contains modNm then continue
    for nm in mds[i]!.constNames do if let some base := Lean.Compiler.isUnsafeRecName? nm then
      if (obsModName? env base <|> obsPrivModOf? base) != some modNm then return true
  return false
private def collectForeignAttrsIn (initMods : Std.HashSet Name) (env : Environment) :
    Std.HashSet Name := Id.run do
  let mut out : Std.HashSet Name := {}; let mods := env.header.moduleNames
  for i in [0:mods.size] do
    let modNm := mods[i]!; if initMods.contains modNm then continue
    for (d, _) in Lean.externAttr.ext.getModuleEntries env i do
      if (obsModName? env d <|> obsPrivModOf? d) != some modNm then out := out.insert d
    for (d, _) in Lean.Compiler.implementedByAttr.ext.getModuleEntries env i do
      if (obsModName? env d <|> obsPrivModOf? d) != some modNm then out := out.insert d
  return out
private structure PrivEnvSlot where
  (id : Nat) (isTransPriv : Bool) (roots : Array Name) (env : Environment)
  (initMods : Std.HashSet Name) (csimpMap : AuditCSimpMap) (foreignAttrs : Std.HashSet Name)
  (hasForeignCSimp hasForeignUnsafeRec : Bool)
private abbrev ObsCacheKey := List System.FilePath × Name × Array Name × Nat
private def mkObsCacheKey (sp : List System.FilePath) (qEnv : Environment) : ObsCacheKey :=
  (sp, qEnv.header.mainModule, qEnv.header.moduleNames,
    qEnv.header.moduleData.foldl (· + ·.constants.size) 0)
private abbrev ObsPairCache := Std.Mutex (ObsCacheKey × Std.HashSet (Name × Name))
private def emptyObsCacheKey : ObsCacheKey := ([], .anonymous, #[], 0)
private initialize obsPrivEnvCache :
    Std.Mutex (List System.FilePath × Nat × Array PrivEnvSlot) ← Std.Mutex.new ([], 0, #[])
private initialize obsPureCache : ObsPairCache ← Std.Mutex.new (emptyObsCacheKey, {})
private initialize obsKernelOkCache : ObsPairCache ← Std.Mutex.new (emptyObsCacheKey, {})
private initialize obsUrOkCache : ObsPairCache ← Std.Mutex.new (emptyObsCacheKey, {})
private initialize obsIrOkCache : ObsPairCache ← Std.Mutex.new (emptyObsCacheKey, {})
private def canUseObsPureCache (qEnv : Environment) (qInitMods : Std.HashSet Name)
    (qCSimp : AuditCSimpMap) : Bool :=
  let (csExt, impS, extS) := (Lean.Compiler.CSimp.ext.ext.getState qEnv,
    Lean.Compiler.implementedByAttr.ext.getState qEnv, Lean.externAttr.ext.getState qEnv)
  csExt.newEntries.isEmpty && csExt.stateStack.all (·.state.map.map₂.isEmpty) &&
    impS.1.isEmpty && impS.2.isEmpty && extS.1.isEmpty && extS.2.isEmpty &&
    !hasForeignCSimpIn qInitMods qEnv qCSimp && !hasForeignUnsafeRecIn qInitMods qEnv &&
    (collectForeignAttrsIn qInitMods qEnv).isEmpty &&
    qEnv.checked.get.constants.map₂.foldl (init := true) fun ok nm _ =>
      ok && (Lean.Compiler.isUnsafeRecName? nm).all fun b => (qEnv.getModuleIdxFor? b).isNone
private def loadObsCache (cache : ObsPairCache) (qEnv : Environment) (canUse : Bool) :
    IO (Std.HashSet (Name × Name)) := do
  unless canUse do return {}
  let key := mkObsCacheKey (← Lean.searchPathRef.get) qEnv
  cache.atomically do
    let (cKey, s) ← get; if cKey == key then return s
    set (key, ({} : Std.HashSet (Name × Name))); return {}
private def saveObsCache (cache : ObsPairCache) (qEnv : Environment) (canUse : Bool)
    (vals : Std.HashSet (Name × Name)) : IO Unit := do
  unless canUse && !vals.isEmpty do return
  let key := mkObsCacheKey (← Lean.searchPathRef.get) qEnv
  cache.atomically do
    let (cKey, s0) ← get
    set (key, vals.fold (init := if cKey == key then s0 else {}) fun acc k => acc.insert k)
private def slotCoversMod (s : PrivEnvSlot) (wantTransPriv : Bool) (m : Name) : Bool :=
  (s.isTransPriv && (s.env.getModuleIdx? m).isSome) || (!wantTransPriv && s.roots.contains m)
private def slotHasAllMods (s : PrivEnvSlot) (wantTransPriv : Bool) (mods : Array Name) : Bool :=
  mods.all (slotCoversMod s wantTransPriv)
private def findCachedSlotForMod (slotsRef : IO.Ref (Array PrivEnvSlot)) (wantTransPriv : Bool)
    (m : Name) : IO (Option PrivEnvSlot) := do
  if let some s := (← slotsRef.get).find? (slotCoversMod · wantTransPriv m) then return some s
  let s? ← obsPrivEnvCache.atomically do
    let sp ← Lean.searchPathRef.get; let (cSp, _, slots0) ← get
    if cSp != sp then return none else return slots0.find? (slotCoversMod · wantTransPriv m)
  if let some s := s? then
    slotsRef.modify fun ls => if ls.any (·.id == s.id) then ls else ls.push s
  return s?
private def getPrivEnvFor (qEnv : Environment) (slotsRef : IO.Ref (Array PrivEnvSlot))
    (wantTransPriv : Bool) (mods : Array Name) : IO (Except String PrivEnvSlot) := do
  if mods.isEmpty then return .error "empty module batch"
  if let some s := (← slotsRef.get).find? (slotHasAllMods · wantTransPriv mods) then return .ok s
  let sRes ← obsPrivEnvCache.atomically do
    if (← Lean.searchPathRef.get).isEmpty then Lean.initSearchPath (← Lean.findSysroot)
    let sp ← Lean.searchPathRef.get; let (cSp, gen, slots0) ← get
    let (gen, slots) := if cSp == sp then (gen, slots0) else (gen + 1, #[])
    if let some s := slots.find? (slotHasAllMods · wantTransPriv mods) then
      set (sp, gen, slots); return .ok s
    let rootArr := mods.foldl (init := #[]) fun acc m => if acc.contains m then acc else acc.push m
    let useTransPriv := wantTransPriv || !rootArr.all fun m =>
      ((qEnv.getModuleIdx? m).bind (qEnv.header.moduleData[·]?)).all (·.isModule)
    let imps := rootArr.map fun m =>
      { module := m, importAll := true, isExported := false, isMeta := false : Import }
    let envRes : Except String Environment ← try
      let e ← Lean.importModules imps {} (trustLevel := 0) (loadExts := false)
        (level := if useTransPriv then .private else .exported)
      pure (.ok (e.setExporting false))
    catch e => pure (.error (toString e))
    match envRes with
    | .error err => set (sp, gen, slots); return .error err
    | .ok env =>
      let (initMods, csimpMap) := (collectInitMods env, collectModCSimp env)
      let slot : PrivEnvSlot := ⟨gen + 1, useTransPriv, rootArr, env, initMods, csimpMap,
        collectForeignAttrsIn initMods env, hasForeignCSimpIn initMods env csimpMap,
        hasForeignUnsafeRecIn initMods env⟩
      set (sp, gen + 1,
        if slots.size < 2 then slots.push slot else (slots.extract 1 slots.size).push slot)
      return .ok slot
  if let .ok s := sRes then
    slotsRef.modify fun ls => if ls.any (·.id == s.id) then ls else ls.push s
  return sRes
private def isImportedNonAxiomStub (env : Environment) (c : Name) (ci : ConstantInfo) : Bool :=
  ci.isAxiom && (env.getModuleIdxFor? c).isSome &&
    Lean.getOriginalConstKind? env c != some (ConstantKind.ofConstantInfo ci)
private def findSlotById (slotsRef : IO.Ref (Array PrivEnvSlot)) (slotId : Nat) :
    IO (Option PrivEnvSlot) := return (← slotsRef.get).find? (·.id == slotId)
private def loadPendingSlots (qEnv : Environment) (slotsRef : IO.Ref (Array PrivEnvSlot))
    (label : String) (wantTransPriv : Bool) (pendingMods : Std.HashSet Name)
    (deferred : Array (Name × Name)) : MetaM (Array (Nat × Name)) := do
  let mut (byMod, missing) : Std.HashMap Name Nat × Array Name := ({}, #[])
  for m in pendingMods do match ← findCachedSlotForMod slotsRef wantTransPriv m with
    | some s => byMod := byMod.insert m s.id | none => missing := missing.push m
  if !missing.isEmpty then match ← getPrivEnvFor qEnv slotsRef wantTransPriv missing with
    | .ok s => for m in missing do byMod := byMod.insert m s.id
    | .error batchErr =>
      if missing.size > 8 then throwError "{label}: failed private batch {missing}: {batchErr}"
      for m in missing do match ← getPrivEnvFor qEnv slotsRef wantTransPriv #[m] with
        | .ok s => byMod := byMod.insert m s.id
        | .error err => throwError "{label}: failed private module {m}: {err}"
  deferred.mapM fun (m, c) => do
    let some sid := byMod[m]? | throwError "{label}: failed private slot for {c} in {m}"
    return (sid, c)
private def collectNonStd3WithPriv (qEnv : Environment) (slotsRef : IO.Ref (Array PrivEnvSlot))
    (label : String) (root : Name) : MetaM (Array Name) := do
  let mut (vis, nonStd3, stk) :
      Std.HashSet (Nat × Name) × Std.HashSet Name × Array (Nat × Name) := ({}, {}, #[(0, root)])
  while !stk.isEmpty do
    let mut (pendingH0, deferredH0) : Std.HashSet Name × Array (Name × Name) := ({}, #[])
    let mut (pendingH1, deferredH1) : Std.HashSet Name × Array (Name × Name) := ({}, #[])
    while !stk.isEmpty do
      let some (slotId, c) := stk.back? | break
      stk := stk.pop; if vis.contains (slotId, c) then continue
      vis := vis.insert (slotId, c)
      let (curEnv, curTransPriv, curRoots) ← if slotId == 0 then pure (qEnv, false, #[]) else do
        let some s ← findSlotById slotsRef slotId
          | throwError "{label}: missing private slot {slotId} for {c}"
        pure (s.env, s.isTransPriv, s.roots)
      match curEnv.checked.get.find? c <|> curEnv.find? c with
      | none =>
        let some pm := obsPrivModOf? c | throwError "{label}: unknown constant {c}"
        unless !curTransPriv && !curRoots.contains pm && (curEnv.getModuleIdx? pm).isSome do
          throwError "{label}: unknown constant {c}"
        if (← findCachedSlotForMod slotsRef false pm).isSome then
          pendingH0 := pendingH0.insert pm; deferredH0 := deferredH0.push (pm, c)
        else pendingH1 := pendingH1.insert pm; deferredH1 := deferredH1.push (pm, c)
      | some ci =>
        if ci.isAxiom && isImportedNonAxiomStub curEnv c ci then
          let some m := obsModName? curEnv c | throwError "{label}: unresolved module stub {c}"
          if curTransPriv || curRoots.contains m then
            throwError "{label}: unresolved module stub {c}"
          if slotId == 0 && (c == root || (← findCachedSlotForMod slotsRef false m).isSome) then
            pendingH0 := pendingH0.insert m; deferredH0 := deferredH0.push (m, c)
          else pendingH1 := pendingH1.insert m; deferredH1 := deferredH1.push (m, c)
          continue
        if ci.isAxiom then
          unless LeanQbe.T.Native.Std3Guard.allowedStd3Axioms.contains c do
            nonStd3 := nonStd3.insert c
          continue
        let pushE (s : Array (Nat × Name)) (e : Lean.Expr) :=
          e.foldConsts s fun d acc => if vis.contains (slotId, d) then acc else acc.push (slotId, d)
        match ci with
        | .quotInfo _ => pure ()
        | .inductInfo v => stk := v.ctors.foldl (init := pushE stk v.type) fun s ct =>
            if vis.contains (slotId, ct) then s else s.push (slotId, ct)
        | _ => let s1 := pushE stk ci.type
               stk := (ci.value? (allowOpaque := true)).elim s1 (pushE s1)
    if pendingH0.isEmpty && pendingH1.isEmpty then break
    for (tp, pm, df) in #[(false, pendingH0, deferredH0), (true, pendingH1, deferredH1)] do
      if !pm.isEmpty then for item in ← loadPendingSlots qEnv slotsRef label tp pm df do
        unless vis.contains item do stk := stk.push item
  return nonStd3.toArray.qsort Name.lt
private structure ObsAuditState where
  (pureSet kernelOk urOk irOk : Std.HashSet (Name × Name))
  (callKOk callUrOk callIrOk : Std.HashSet (Nat × Name) := {})
  (sawUnclean : Bool := false)
private def loadObsAuditState (qEnv : Environment) (qInitMods : Std.HashSet Name)
    (qCSimp : AuditCSimpMap) : IO (Bool × ObsAuditState) := do
  let ok := canUseObsPureCache qEnv qInitMods qCSimp; let ld c := loadObsCache c qEnv ok
  let (pureSet, kernelOk) := (← ld obsPureCache, ← ld obsKernelOkCache)
  let (urOk, irOk) := (← ld obsUrOkCache, ← ld obsIrOkCache)
  return (ok, { pureSet, kernelOk, urOk, irOk, sawUnclean := !ok })
private def saveObsAuditState (qEnv : Environment) (qInitMods : Std.HashSet Name)
    (qCSimp : AuditCSimpMap) (useCache : Bool) (st : ObsAuditState) : IO Unit := do
  unless useCache && !st.sawUnclean && canUseObsPureCache qEnv qInitMods qCSimp do return
  let sv c v := saveObsCache c qEnv true v
  sv obsPureCache st.pureSet; sv obsKernelOkCache st.kernelOk
  sv obsUrOkCache st.urOk; sv obsIrOkCache st.irOk
/-! ### P0-1: Kernel Re-Verification & Inductive Replay (`debug.skipKernelTC` Defense) -/
private def hasNonInitCycle (decls : Std.HashMap Name ConstantInfo) : Option Name := Id.run do
  let mut color : Std.HashMap Name UInt8 := {}
  for (r, _) in decls do
    if color[r]?.isSome then continue
    let mut stk : Array (Name × Bool) := #[(r, false)]
    while !stk.isEmpty do
      let (n, dn) := stk.back!; stk := stk.pop
      if dn then color := color.insert n 2
      else if color[n]? == some 1 then return some n
      else if color[n]?.isNone then
        color := color.insert n 1; stk := stk.push (n, true)
        if let some ci := decls[n]? then
          let addD (d : Name) (s : Array (Name × Bool)) :=
            if decls.contains d && color[d]? != some 2 then s.push (d, false) else s
          stk := (ci.value? (allowOpaque := true)).elim (ci.type.foldConsts stk addD)
            (·.foldConsts (ci.type.foldConsts stk addD) addD)
  return none
private def exprHasStrLit : Lean.Expr → Bool
  | .lit (.strVal _) => true | .app f a => exprHasStrLit f || exprHasStrLit a
  | .lam _ t b _ | .forallE _ t b _ => exprHasStrLit t || exprHasStrLit b
  | .letE _ t v b _ => exprHasStrLit t || exprHasStrLit v || exprHasStrLit b
  | .mdata _ b | .proj _ _ b => exprHasStrLit b | _ => false
private def replayInductivesK (env : Environment) (seeds : Array Name) :
    IO (Except String Unit) := do
  if seeds.isEmpty then return .ok ()
  let kenv := env.checked.get
  let expand (initStk : Array Name) (strict : Bool)
      (st : Std.HashMap Name ConstantInfo × Std.HashSet Name × Bool) :
      Except String (Std.HashMap Name ConstantInfo × Std.HashSet Name × Bool) := do
    let mut ((closure, seen, needStr), stk) := (st, initStk)
    while !stk.isEmpty do
      let d := stk.back!; stk := stk.pop; if seen.contains d then continue
      seen := seen.insert d
      let some ci := kenv.find? d
        | if strict then return ← .error s!"missing constant {d} in inductive replay" else continue
      if strict && (ci.isUnsafe ||
          (match ci with | .defnInfo v => v.safety == .partial | _ => false)) then
        return ← .error s!"unsafe/partial constant {d} in inductive type closure"
      closure := closure.insert d ci; if exprHasStrLit ci.type then needStr := true
      let pushE (s : Array Name) (e : Lean.Expr) :=
        e.foldConsts s fun x acc => if seen.contains x then acc else acc.push x
      stk := pushE stk ci.type
      let extra : List Name := match ci with
        | .inductInfo v => v.all ++ v.ctors | .ctorInfo v => [v.induct] | .recInfo v => v.all
        | .quotInfo _ => [``Eq] | .defnInfo dv => dv.all | _ => []
      for x in extra do unless seen.contains x do stk := stk.push x
      if !(ci matches .inductInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _) then
        if let some v := ci.value? (allowOpaque := true) then
          if exprHasStrLit v then needStr := true
          stk := pushE stk v
    return (closure, seen, needStr)
  let (closure0, seen0, needStr) ← match expand seeds true ({}, {}, false) with
    | .ok r => pure r | .error err => return .error err
  let closure ← if !needStr then pure closure0 else
    match expand #[``String.ofList, ``Char.ofNat] false (closure0, seen0, true) with
    | .ok (cl, _, _) => pure cl | .error err => return .error err
  try
    let emptyEnv ← Lean.mkEmptyEnvironment
    let _ ← Kernel.Environment.replay closure emptyEnv.checked.get; return .ok ()
  catch e => return .error s!"inductive kernel replay failed: {e}"
private def runPar2 {α : Type} (xs : Array α) (f : α → BaseIO (Option String)) : CoreM Unit := do
  let nw := min xs.size 2
  if nw <= 1 then for x in xs do
      Core.checkSystem "auditStd3PlusAttestObs"; if let some err ← f x then throwError "{err}"
  else
    let idx ← Std.Mutex.new (0 : Nat)
    let tks ← (Array.range nw).mapM fun _ => (BaseIO.asTask do
      let mut e? : Option String := none
      while e?.isNone do
        let j ← idx.atomically do let k ← get; set (k + 1); pure k
        let some x := xs[j]? | break
        e? ← f x
      return e? : BaseIO _)
    for tk in tks do if let some err := tk.get then throwError "{err}"
private def checkNonInitKernelDecls (label : String) (env : Environment)
    (decls : Array (Name × ConstantInfo)) (indSeeds : Array Name) : CoreM Unit := do
  let nonIndMap := decls.foldl (init := ({} : Std.HashMap Name ConstantInfo)) fun m (c, ci) =>
    if ci matches .inductInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _ then m else m.insert c ci
  if let some cyc := hasNonInitCycle nonIndMap then
    throwError "{label}: cyclic non-Init declaration {cyc}"
  let opts ← getOptions
  let fmtEx (ex : Kernel.Exception) : BaseIO String := (ex.toMessageData opts).toString
  let todo := decls.filter fun (_, ci) =>
    !(ci matches .inductInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _) && !ci.isAxiom &&
    !ci.isUnsafe && !(match ci with | .defnInfo v => v.safety == .partial | _ => false)
  let checkOne (p : Name × ConstantInfo) : BaseIO (Option String) := do
    let (c, u) := p
    match Kernel.check env {} u.type |>.bind (Kernel.whnf env {}) with
    | .error ex => return some s!"{label}: kernel type check failed for {c}: {← fmtEx ex}"
    | .ok (.sort l) =>
      if (u matches .thmInfo _) && l.normalize != .zero then
        return some s!"{label}: kernel check: theorem {c} is not Prop"
      let some v := u.value? (allowOpaque := true) | return none
      match Kernel.check env {} v with
      | .error ex => return some s!"{label}: kernel value check failed for {c}: {← fmtEx ex}"
      | .ok kv => match Kernel.isDefEq env {} kv u.type with
        | .error ex => return some s!"{label}: kernel defEq check failed for {c}: {← fmtEx ex}"
        | .ok true => return none | .ok false => return some s!"{label}: type mismatch in {c}"
    | .ok _ => return some s!"{label}: kernel check: {c} type is not a Sort"
  runPar2 todo checkOne
  if !indSeeds.isEmpty then
    if let .error err ← replayInductivesK env indSeeds then throwError "{label}: {err}"
/-! ### P1-1: Semantic Structural & Well-Founded `_unsafe_rec` Verification -/
private def hydrateMatcherExt (env : Environment) : IO Environment := do
  let ext := Lean.Meta.Match.Extension.extension; let ee := ext.toEnvExtension
  let s := ee.getState (asyncMode := .sync) env
  if !s.state.2.map.map₁.isEmpty || s.importedEntries.all (·.isEmpty) then return env
  let st ← ext.addImportedFn s.importedEntries { env := env, opts := {} }
  return ee.setState (asyncMode := .sync) (log := .unlogged) env { s with state := st }
private def findEqDefInEnv (env : Environment) (c : Name) : Option Name :=
  let pub := c ++ `eq_def
  if env.contains pub then some pub else (obsModName? env c).bind fun m =>
    let priv := ((Name.mkSimple "_private" ++ m).num 0) ++ pub
    if env.contains priv then some priv else none
private def verifyProofInEnv (initMods : Std.HashSet Name) (env : Environment)
    (kOk : Name → Bool) (prf ty : Lean.Expr) : CoreM Bool := do
  let kenv := env.checked.get
  let mut (stk, seen, kDecls, indSeeds) :
      Array Name × Std.HashSet Name × Array (Name × ConstantInfo) × Array Name :=
    (prf.getUsedConstants ++ ty.getUsedConstants, {}, #[], #[])
  let badE (lp : List Name) (e : Lean.Expr) :=
    e.hasFVar || e.hasMVar || e.hasLevelMVar || hasUnboundLevelParam lp e
  while !stk.isEmpty do
    let d := stk.back!; stk := stk.pop
    if seen.contains d then continue
    seen := seen.insert d
    let some ci := kenv.find? d <|> env.find? d | return false
    if ci.isUnsafe || (match ci with | .defnInfo v => v.safety == .partial | _ => false) then
      return false
    if ci.isAxiom then
      if !(isInitMod initMods env d && isImportedNonAxiomStub env d ci) &&
          !LeanQbe.T.Native.Std3Guard.allowedStd3Axioms.contains d then return false
      continue
    if ci.levelParams.eraseDups.length != ci.levelParams.length || badE ci.levelParams ci.type ||
        (ci.value? (allowOpaque := true)).any (badE ci.levelParams) then return false
    if !isInitMod initMods env d && !kOk d then
      kDecls := kDecls.push (d, ci)
      if ci matches .inductInfo _ | .ctorInfo _ | .recInfo _ then indSeeds := indSeeds.push d
    stk := ci.type.foldConsts stk fun x s => if seen.contains x then s else s.push x
    if let some v := ci.value? (allowOpaque := true) then
      stk := v.foldConsts stk fun x s => if seen.contains x then s else s.push x
    if let .defnInfo dv := ci then for g in dv.all do unless seen.contains g do stk := stk.push g
  if !kDecls.isEmpty then
    try checkNonInitKernelDecls "verifyProofInEnv" env kDecls indSeeds catch _ => return false
  return match Kernel.check env {} prf with
    | .ok kt => (Kernel.isDefEq env {} kt ty).toOption == some true | .error _ => false
private partial def checkStructDecrease (env : Environment) (recPos : Std.HashMap Name Nat)
    (origs smaller : Std.HashSet FVarId) (smallCtors : Array (Name × Array Lean.Expr))
    (fuel : Nat) (e : Lean.Expr) : MetaM Bool := do
  if fuel == 0 then return false
  let mut e := e.consumeMData
  while e.isHeadBetaTarget do e := e.headBeta.consumeMData
  let isOrig (arg : Lean.Expr) : Bool := match arg.consumeMData with
    | .fvar fv => origs.contains fv | _ => false
  let rec isSmallAux : Nat → Lean.Expr → Bool
    | 0, _ => false
    | d + 1, arg => match arg.consumeMData with
      | .fvar fv => smaller.contains fv
      | .proj _ _ s => isOrig s || isSmallAux d s
      | a@(.app ..) => match a.getAppFn.consumeMData, a.getAppArgs with
        | .fvar fv, _ => smaller.contains fv
        | .const cn _, as =>
          if (cn == ``Eq.rec || cn == ``Eq.ndrec) && as.size == 6 then isSmallAux d as[3]!
          else if (cn == ``Eq.recOn || cn == ``Eq.ndrecOn) && as.size == 6 then isSmallAux d as[5]!
          else if (cn == ``cast || cn == ``Eq.mp || cn == ``Eq.mpr) && as.size == 4 then
            isSmallAux d as[3]!
          else match env.find? cn with
            | some (.ctorInfo cv) =>
              as.size == cv.numParams + cv.numFields && smallCtors.any fun (scn, sfvs) =>
                scn == cn && sfvs.size == cv.numFields &&
                (List.range cv.numFields).all fun k =>
                  as[cv.numParams + k]!.consumeMData == sfvs[k]!.consumeMData
            | _ => false
        | _, _ => false
      | _ => false
  let isSmall := isSmallAux 16
  let rwSC (sc : Array (Name × Array Lean.Expr)) (fromE toE : Lean.Expr) :=
    let f := fromE.consumeMData
    sc.map fun (cn, xs) => (cn, xs.map fun x => if x.consumeMData == f then toE else x)
  let go := checkStructDecrease env recPos
  let checkAlt (alt : Lean.Expr) (nFields nBinders : Nat) (matched : Bool) (cSmall? : Option Name)
      (idxSmall : Array Nat) (extraArgs : Array Lean.Expr)
      (scBase : Array (Name × Array Lean.Expr)) : MetaM Bool :=
    Meta.lambdaBoundedTelescope alt nBinders fun xs altBody => do
      let mut (origs', smaller', fvs) := (origs, smaller, (#[] : Array Lean.Expr))
      for k in [:min nFields xs.size] do
        fvs := fvs.push xs[k]!
        if matched then smaller' := smaller'.insert xs[k]!.fvarId!
      for k in idxSmall do
        if h : k < xs.size then smaller' := smaller'.insert xs[k].fvarId!
      let sc0 := match cSmall? with
        | some cn => if fvs.size == nFields then scBase.push (cn, fvs) else scBase
        | none => scBase
      let rec peel (k : Nat) (oS sS : Std.HashSet FVarId) (sc : Array (Name × Array Lean.Expr))
          (cur : Lean.Expr) : MetaM Bool := do
        let mut c := cur.consumeMData
        while c.isHeadBetaTarget do c := c.headBeta.consumeMData
        if h : k < extraArgs.size then
          if let .lam n t b bi := c then
            let ea := extraArgs[k]
            if ea.consumeMData.isLambda then return ← peel (k + 1) oS sS sc (b.instantiate1 ea)
            return ← Meta.withLocalDecl n bi t fun fv =>
              peel (k + 1) (cond (isOrig ea) (oS.insert fv.fvarId!) oS)
                (cond (isSmall ea) (sS.insert fv.fvarId!) sS) (rwSC sc ea fv) (b.instantiate1 fv)
        extraArgs[k:].toArray.allM (go oS sS sc (fuel - 1)) <&&> go oS sS sc (fuel - 1) c
      if xs.size == nBinders then peel 0 origs' smaller' sc0 altBody
      else (extraArgs.allM (go origs' smaller' sc0 (fuel - 1)) <&&>
        go origs' smaller' sc0 (fuel - 1) altBody)
  match e with
  | .const n _ => return !recPos.contains n
  | .lam n t b bi =>
    Meta.withLocalDecl n bi t fun fv => go origs smaller smallCtors (fuel - 1) (b.instantiate1 fv)
  | .letE n t v b _ =>
    if !(← go origs smaller smallCtors (fuel - 1) v) then return false
    Meta.withLetDecl n t v fun fv => go (cond (isOrig v) (origs.insert fv.fvarId!) origs)
      (cond (isSmall v) (smaller.insert fv.fvarId!) smaller) (rwSC smallCtors v fv) (fuel - 1)
      (b.instantiate1 fv)
  | .proj _ _ s | .mdata _ s => go origs smaller smallCtors (fuel - 1) s
  | .forallE .. | .lit _ | .sort _ | .bvar _ | .fvar _ | .mvar _ => return true
  | .app .. =>
    let (fn, args) := (e.getAppFn.consumeMData, e.getAppArgs)
    let chkRange (lo hi : Nat) := args[lo:hi].toArray.allM (go origs smaller smallCtors (fuel - 1))
    let chkNonLam (xs : Array Lean.Expr) := xs.allM fun ea =>
      if ea.consumeMData.isLambda then pure true else go origs smaller smallCtors (fuel - 1) ea
    if let .const n us := fn then
      if let some pos := recPos[n]? then
        if h : pos < args.size then
          return isSmall args[pos] && (← args.allM (go origs smaller smallCtors (fuel - 1)))
        else return false
      if let some (.recInfo rv) := env.find? n then
        let (majorIdx, altsStart) := (rv.getMajorIdx, rv.getFirstMinorIdx)
        if majorIdx < args.size && altsStart + rv.numMinors <= args.size then
          let extra := args[majorIdx + 1 :].toArray
          if !(← chkRange 0 altsStart) || !(← chkRange (altsStart + rv.numMinors) (majorIdx + 1)) ||
              !(← chkNonLam extra) then return false
          let (matched, smMaj) := (isOrig args[majorIdx]! || isSmall args[majorIdx]!,
            isSmall args[majorIdx]!)
          let idxMatched := (Array.range rv.numIndices).map fun j =>
            let ia := args[rv.getFirstIndexIdx + j]!; isOrig ia || isSmall ia
          let rec colCF (inC : Bool) (e : Lean.Expr) (acc : Array FVarId) : Array FVarId :=
            match e.consumeMData with
            | .fvar fv => if inC then acc.push fv else acc
            | a@(.app ..) => match a.getAppFn.consumeMData.constName?.bind env.find? with
              | some (.ctorInfo cv) => let as := a.getAppArgs
                (List.range cv.numFields).foldl (init := acc) fun s k =>
                  (as[cv.numParams + k]?).elim s (colCF true · s)
              | _ => acc
            | _ => acc
          let minorInfos ← Meta.forallBoundedTelescope rv.type (altsStart + rv.numMinors)
              fun rxs _ => (Array.range rv.numMinors).mapM fun i => do
            Meta.forallTelescope (← Meta.inferType rxs[altsStart + i]!) fun mxs ret => do
              let retAs := ret.getAppArgs; let mut ixSm : Array Nat := #[]
              for j in [:rv.numIndices] do
                if idxMatched[j]! && j < retAs.size then
                  let fvs := colCF false retAs[j]! #[]
                  for k in [:mxs.size] do
                    if fvs.contains mxs[k]!.fvarId! && !ixSm.contains k then ixSm := ixSm.push k
              match retAs.back?.bind (·.getAppFn.constName?) |>.bind env.find? with
              | some (.ctorInfo cv) => pure (some cv.name, cv.numFields, mxs.size, ixSm)
              | _ => pure (none, 0, mxs.size, ixSm)
          for i in [:rv.numMinors] do
            let (ctor?, nFields, nBinders, ixSm) := minorInfos[i]?.getD (none, 0, 0, #[])
            if !(← checkAlt args[altsStart + i]! nFields nBinders matched
                (if smMaj then ctor? else none) ixSm extra smallCtors) then return false
          return true
      if (n == ``Eq.rec || n == ``Eq.ndrec || n == ``Eq.recOn || n == ``Eq.ndrecOn) &&
          args.size >= 6 then
        let isOn := n == ``Eq.recOn || n == ``Eq.ndrecOn; let minorIdx := if isOn then 5 else 3
        let (eqL, eqR) := if isOn then (args[1]!, args[3]!) else (args[1]!, args[4]!)
        let extra := args[6:].toArray
        if !(← chkRange 0 minorIdx) || !(← chkRange (minorIdx + 1) 6) || !(← chkNonLam extra) then
          return false
        return ← checkAlt args[minorIdx]! 0 0 false none #[] extra (rwSC smallCtors eqR eqL)
      let isNoConf := n.getString! == "noConfusion" && match env.find? n.getPrefix with
        | some (.inductInfo _) | some (.ctorInfo _) => true | _ => false
      if (← Meta.isMatcher n) || (← Meta.isMatcherLike n) || Lean.isSparseCasesOn env n ||
          isGenuineCasesOn env n || isNoConf then
        if let some (.defnInfo mdv) := env.find? n then
          return ← go origs smaller smallCtors (fuel - 1)
            (mkAppN (mdv.value.instantiateLevelParams mdv.levelParams us) args)
    go origs smaller smallCtors (fuel - 1) fn <&&>
      args.allM (go origs smaller smallCtors (fuel - 1))
private def checkPackedArg (fixArg : Lean.Expr) (myIdx totalFns : Nat) (vArgs : Array Lean.Expr) :
    Bool := Id.run do
  let mut cur := fixArg.consumeMData
  let peel (c : Lean.Expr) (nm : Name) (n i : Nat) : Option Lean.Expr :=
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
private partial def hasAnyFVar (fSet : Std.HashSet FVarId) (e : Lean.Expr) : Bool :=
  if !e.hasFVar then false else match e with
  | .fvar fv => fSet.contains fv | .app f a => hasAnyFVar fSet f || hasAnyFVar fSet a
  | .lam _ t b _ | .forallE _ t b _ => hasAnyFVar fSet t || hasAnyFVar fSet b
  | .letE _ t v b _ => hasAnyFVar fSet t || hasAnyFVar fSet v || hasAnyFVar fSet b
  | .mdata _ b | .proj _ _ b => hasAnyFVar fSet b | _ => false
private def isErasedExpr (e : Lean.Expr) : MetaM Bool := do
  try
    let ty ← Meta.inferType e
    if ty.isSort then return true
    Meta.isProp ty <||> Meta.isTypeFormerType ty
  catch _ => return false
private partial def wfHeadBeta (e0 : Lean.Expr) : Lean.Expr :=
  let e := e0.consumeMData; if e.isHeadBetaTarget then wfHeadBeta e.headBeta else e
private def stepWfLhs (e : Lean.Expr) (fSet? : Option (Std.HashSet FVarId) := none) :
    Option Lean.Expr :=
  let noF (x : Lean.Expr) := fSet?.all fun s => !hasAnyFVar s x
  let okBr (x : Lean.Expr) := fSet?.isNone || x.consumeMData.isLambda || noF x
  let e := e.consumeMData
  if fSet?.isNone && e.isHeadBetaTarget then some e.headBeta.consumeMData else match e with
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
private def stepWfRec1Ctor (env : Environment) (fSet : Std.HashSet FVarId) (e : Lean.Expr) :
    Option Lean.Expr := do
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
      ((Array.range cv.numFields).map (Lean.Expr.proj ind · maj))) as[mj + 1:]
  | some (.defnInfo _), .str ind _ =>
    let iv ← is1C ind; let mj := iv.numParams + 1
    guard (isGenuineCasesOn env cn && mj + 1 < as.size && !hasAnyFVar fSet as[mj]!)
    let maj := wfHeadBeta as[mj]!
    let some (.ctorInfo cv) := (iv.ctors[0]?).bind env.find? | none
    return mkAppN (mkAppN as[mj + 1]!
      ((Array.range cv.numFields).map (Lean.Expr.proj ind · maj))) as[mj + 2:]
  | _, _ => none
private def kIsDefEqCtx (a b : Lean.Expr) : MetaM Bool := do
  return (Kernel.isDefEq (← getEnv) (← getLCtx) a b).toOption == some true
private partial def wfEqStrict (env : Environment) (fSet : Std.HashSet FVarId) (fuel : Nat)
    (lhs rhs : Lean.Expr) : MetaM Bool :=
  if fuel == 0 then pure false else do
    let (lhs, rhs) := (lhs.consumeMData, rhs.consumeMData)
    if (!hasAnyFVar fSet lhs && !hasAnyFVar fSet rhs) ||
        ((← isErasedExpr lhs) && (← isErasedExpr rhs)) then return true
    let go := wfEqStrict env fSet (fuel - 1)
    if let some l' := stepWfLhs lhs <|> stepWfRec1Ctor env fSet lhs then return ← go l' rhs
    -- Forbid `rhs` beta hoisting whenever the substituted arg mentions `fSet` (`R3-P0-2`).
    if rhs.isHeadBetaTarget then
      if let (.lam _ _ b _, as) := (rhs.getAppFn.consumeMData, rhs.getAppArgs) then
        if h : 0 < as.size then
          if !hasAnyFVar fSet as[0] then
            return ← go lhs (mkAppN (b.instantiate1 as[0]) as[1:])
    if let some r' := stepWfLhs rhs (some fSet) <|> stepWfRec1Ctor env fSet rhs then
      return ← go lhs r'
    if lhs == rhs then return true
    match lhs, rhs with
    | .letE n t v1 b1 _, .letE _ _ v2 b2 _ =>
      (go v1 v2 <&&>
        Meta.withLetDecl n t v1 fun fv => go (b1.instantiate1 fv) (b2.instantiate1 fv))
    | .letE _ _ v1 b1 _, _ => go (b1.instantiate1 v1) rhs
    -- Forbid `rhs` zeta hoisting whenever `v2` contains `fSet`.
    | _, .letE _ _ v2 b2 _ =>
      if !hasAnyFVar fSet v2 then go lhs (b2.instantiate1 v2) else return false
    | .lam n t b1 bi, .lam _ _ b2 _ =>
      Meta.withLocalDecl n bi t fun fv => go (b1.instantiate1 fv) (b2.instantiate1 fv)
    | .proj tn1 i1 s1, .proj tn2 i2 s2 =>
      if tn1 == tn2 && i1 == i2 then go s1 s2 else return false
    | .app .., .app .. => do
      let (lfn, las) := (lhs.getAppFn.consumeMData, lhs.getAppArgs)
      let (rfn, ras) := (rhs.getAppFn.consumeMData, rhs.getAppArgs)
      if lfn.constName? == some ``dite && rfn.constName? == some ``ite &&
          las.size == 5 && ras.size == 5 then
        let chkB lb rb := if let .lam n t b bi := wfHeadBeta lb then
          Meta.withLocalDecl n bi t fun fv => go (b.instantiate1 fv) rb else pure false
        return ← ((List.range 3).allM (fun i => go las[i]! ras[i]!) <&&>
          chkB las[3]! ras[3]! <&&> chkB las[4]! ras[4]!)
      if lfn == rfn && las.size == ras.size then
        let isFR := lfn.isFVar && fSet.contains lfn.fvarId!
        return ← (List.range las.size).allM fun i => go las[i]! ras[i]! <&&>
          (if isFR && !hasAnyFVar fSet las[i]! && !hasAnyFVar fSet ras[i]! then
            kIsDefEqCtx las[i]! ras[i]! else pure true)
      if let (some ln, some rn) := (lfn.constName?, rfn.constName?) then
        let (lM, rM) := (← Meta.isMatcher ln, ← Meta.isMatcher rn)
        if (lM || isGenuineCasesOn env ln) && (rM || isGenuineCasesOn env rn) && (lM || rM) &&
            (← (if !rM then pure true else (·.any fun m => m.params.all (!hasAnyFVar fSet ·) &&
              m.discrs.all (!hasAnyFVar fSet ·) && m.remaining.all (!hasAnyFVar fSet ·) &&
              m.alts.all fun a => !hasAnyFVar fSet a || a.consumeMData.isLambda)
              <$> Meta.matchMatcherApp? rhs)) then
          let unf m nm (f : Lean.Expr) as e :=
            if let (true, some (.defnInfo d)) := (m, env.find? nm) then
              (mkAppN (d.value.instantiateLevelParams d.levelParams f.constLevels!) as).headBeta
            else e
          return ← go (unf lM ln lfn las lhs) (unf rM rn rfn ras rhs)
      return false
    | _, _ => return false
private def extractWfFix (env : Environment) (c : Name) (dv : DefinitionVal)
    (xs : Array Lean.Expr) :
    Option (Lean.Expr × Array Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) :=
  let lhs0 := wfHeadBeta (mkAppN (dv.value.instantiateLevelParams dv.levelParams
    (dv.levelParams.map Level.param)) xs)
  let lhs := match lhs0.getAppFn.consumeMData with
    | .const nrNm nrUs => if env.getModuleIdxFor? nrNm == env.getModuleIdxFor? c then
        match env.find? nrNm with
        | some (.defnInfo nrv) =>
          let nv := nrv.value.instantiateLevelParams nrv.levelParams nrUs
          wfHeadBeta (mkAppN nv lhs0.getAppArgs)
        | _ => lhs0
      else lhs0
    | _ => lhs0
  let (fn, args) := (lhs.getAppFn.consumeMData, lhs.getAppArgs)
  match fn with
  | .const ``WellFounded.fix _ =>
    if args.size == 6 then some (fn, args, args[1]!, args[4]!, args[5]!) else none
  | .const ``WellFounded.Nat.fix _ =>
    if args.size == 5 then some (fn, args, args[1]!, args[3]!, args[4]!) else none
  | _ => none
private def verifyUnsafeRecWF (initMods : Std.HashSet Name) (env : Environment) (kOk : Name → Bool)
    (c : Name) (dv uv : DefinitionVal) (wi : Lean.Elab.WF.EqnInfo) : MetaM Bool := do
  let us := dv.levelParams.map Level.param
  let rec withRecFVars : List Name → Array (Name × Lean.Expr) →
      (Array (Name × Lean.Expr) → MetaM Bool) → MetaM Bool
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
      let some (fn, args, fixMotive, fixF, fixArg) := extractWfFix env c dv xs | return false
      let .forallE _ ftype _ _ ← Meta.inferType (mkApp fixF fixArg) | return false
      let some myIdx := dv.all.idxOf? c | return false
      let nFix := wi.fixedParamPerms.numFixed
      let permOk (p : Lean.Elab.FixedParamPerm) (vn : Array Name) :=
        let fs := p.filterMap id
        vn.size > 0 && p.size == nFix + vn.size && fs.size == nFix &&
          (Array.range nFix).all fs.contains
      if dv.all.eraseDups != dv.all || wi.fixedParamPerms.perms.size != dv.all.length ||
          wi.argsPacker.varNamess.size != dv.all.length || !(List.range dv.all.length).all fun i =>
            permOk wi.fixedParamPerms.perms[i]! wi.argsPacker.varNamess[i]! then return false
      let myPerm := wi.fixedParamPerms.perms[myIdx]!; let varyArgs := myPerm.pickVarying xs
      let varyS := varyArgs.foldl (init := ({} : Std.HashSet FVarId)) (·.insert ·.fvarId!)
      if myPerm.size != xs.size || !checkPackedArg fixArg myIdx dv.all.length varyArgs ||
          !(List.range (args.size - 1)).all (fun k => !hasAnyFVar varyS args[k]!) then return false
      let fixedArgs := myPerm.pickFixed xs
      for gi in [:dv.all.length] do
        if gi == myIdx then continue
        let (g, gPerm) := (dv.all[gi]!, wi.fixedParamPerms.perms[gi]!)
        let (some (.defnInfo gdv), some gWi) := (env.find? g, Lean.Elab.WF.eqnInfoExt.find? env g)
          | return false
        if gdv.safety != .safe || gdv.all != dv.all || gdv.levelParams != dv.levelParams ||
            env.getModuleIdxFor? g != env.getModuleIdxFor? c ||
            gWi.fixedParamPerms.numFixed != nFix || gWi.fixedParamPerms.perms !=
              wi.fixedParamPerms.perms || gWi.argsPacker.varNamess != wi.argsPacker.varNamess then
          return false
        let gOk ← Meta.forallBoundedTelescope
            (gdv.type.instantiateLevelParams gdv.levelParams us) gPerm.size fun gxs _ => do
          if gxs.size != gPerm.size then return false
          let gVars := gPerm.pickVarying gxs
          match extractWfFix env g gdv (gPerm.buildArgs fixedArgs gVars) with
          | some (gFn, gArgs, _, _, gArg) =>
            return gFn == fn && gArgs.size == args.size &&
              (List.range (args.size - 1)).all (fun k => gArgs[k]! == args[k]!) &&
              checkPackedArg gArg gi dv.all.length gVars
          | none => return false
        unless gOk do return false
      let some recLam ← Meta.forallBoundedTelescope ftype (some 2) fun ys _ => do
        if ys.size < 2 then return none
        let rec buildUnpack (idx : Nat) (curY curMotive : Lean.Expr) :
            MetaM (Option Lean.Expr) := do
          let unpackSingle (fnIdx : Nat) (tup : Lean.Expr) : MetaM (Option Lean.Expr) := do
            let (some vn, some perm, some rf) := (wi.argsPacker.varNamess[fnIdx]?,
              wi.fixedParamPerms.perms[fnIdx]?, recFVars[fnIdx]?) | return none
            if vn.size == 0 || fixedArgs.size + vn.size != perm.size then return none
            let mut (vArgs, cur) := ((#[] : Array Lean.Expr), tup)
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
            let rhsMotive ← Meta.withLocalDeclD `_r β fun r =>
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
      let verifyPrf (prf : Lean.Expr) : MetaM Bool := do
        let bs := recFVars.map (·.2) ++ xs
        verifyProofInEnv initMods (← getEnv) kOk
          (← Meta.mkLambdaFVars bs prf) (← Meta.mkForallFVars bs eqTy)
      if ← kIsDefEqCtx lhsStep rhs then
        if ← wfEqStrict env fSet 1024 lhsStep rhs then
          if ← verifyPrf (← Meta.mkEqRefl rhs) then return true
      let pushArgRec (e : Lean.Expr) : Meta.Simp.SimpM Meta.Simp.Step := do
        let some mApp ← Meta.matchMatcherApp? (alsoCasesOn := true) e | return .continue
        if mApp.remaining.isEmpty || mApp.params.any (hasAnyFVar fSet) ||
            mApp.discrs.any (hasAnyFVar fSet) ||
            mApp.remaining[1:].any (hasAnyFVar fSet) then return .continue
        let p? ← Meta.lambdaBoundedTelescope mApp.remaining[0]! 2 fun fys fB =>
          if fys.size != 2 || hasAnyFVar (({} : Std.HashSet FVarId).insert fys[1]!.fvarId!) fB then
            pure none
          else return some (← Meta.inferType fys[0]!,
            ← Meta.mkLambdaFVars #[fys[0]!] (← Meta.inferType fB),
            ← Meta.mkLambdaFVars #[fys[0]!] fB)
        let some (alpha, beta, fPure) := p? | return .continue
        let some motive' ← (Meta.lambdaBoundedTelescope mApp.motive mApp.discrs.size fun mxs mb =>
          match mb with
          | .forallE _ _ b _ => if mxs.size == mApp.discrs.size && !b.hasLooseBVar 0 then
              some <$> Meta.mkLambdaFVars mxs b else pure none
          | _ => pure none) | return .continue
        let some rel ← (Meta.lambdaTelescope mApp.motive fun mxs mb => match mb with
          | .forallE _ (.forallE bn bd (.forallE _ bd2 _ _) _) _ _ =>
            some <$> Meta.mkLambdaFVars mxs (.lam bn bd bd2 .default)
          | _ => pure none) | return .continue
        let (mn, pub) := (mApp.matcherName, mApp.matcherName ++ `_arg_pusher)
        let privOf m := let n := ((Name.mkSimple "_private" ++ m).num 0) ++ pub
          if env.contains n then some n else none
        let some argPusher := (if env.contains pub then some pub else none) <|>
          (obsModName? env c).bind privOf <|> (obsModName? env mn).bind privOf | return .continue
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
      let r ← Meta.withConfig (fun cfg => { cfg with etaStruct := .none }) <|
        Meta.withTransparency .all do
          let cfg : Meta.Simp.Config :=
            { dsimp := false, etaStruct := .none, letToHave := false, singlePass := true }
          return (← Meta.Simp.main lhsStep (← Meta.Simp.mkContext (config := cfg))
            (methods := { pre := pushArgRec })).1
      if !(← wfEqStrict env fSet 1024 r.expr rhs) || !(← kIsDefEqCtx r.expr rhs) then return false
      verifyPrf (← r.getProof)
private partial def whnfStopBranch (fuel : Nat) (e : Lean.Expr) : MetaM Lean.Expr := do
  if fuel == 0 then return e
  let e := e.consumeMData
  if e.isHeadBetaTarget then return ← whnfStopBranch (fuel - 1) e.headBeta
  if let .letE _ _ v b _ := e then return ← whnfStopBranch (fuel - 1) (b.instantiate1 v)
  let (fn, as) := (e.getAppFn.consumeMData, e.getAppArgs)
  if let .proj ind i s := fn then
    let sw ← whnfStopBranch (fuel - 1) s
    if let some cn := sw.getAppFn.consumeMData.constName? then
      if let some (.ctorInfo cv) := (← getEnv).find? cn then
        if let some arg := sw.getAppArgs[cv.numParams + i]? then
          return ← whnfStopBranch (fuel - 1) (mkAppN arg as)
    return mkAppN (.proj ind i sw) as
  let some n := fn.constName? | return e
  let env ← getEnv
  let isBoolL (x : Lean.Expr) :=
    let c := x.consumeMData.constName?; c == some ``Bool.true || c == some ``Bool.false
  let isDecL (x : Lean.Expr) :=
    let x := x.consumeMData; let cn? := x.getAppFn.consumeMData.constName?
    (cn? == some ``Decidable.isTrue || cn? == some ``Decidable.isFalse) ||
    (cn?.any (fun cn => env.find? cn matches some (.ctorInfo _)) &&
      x.getAppArgs.size >= 2 && isBoolL x.getAppArgs[1]!)
  if (n == ``dite || n == ``ite || n == ``Decidable.casesOn) && as.size >= 3 && !isDecL as[2]! then
    return e
  if (n == ``cond || n == ``Bool.casesOn) && as.size >= 2 then
    let bw ← whnfStopBranch (fuel - 1) as[1]!
    if !isBoolL bw then return mkAppN fn (as.set! 1 bw)
  if let some (.recInfo rv) := env.find? n then
    let mj := rv.getMajorIdx
    if h : mj < as.size then
      let majW ← whnfStopBranch (fuel - 1) as[mj]
      let e' := mkAppN fn (as.set mj majW)
      if majW.getAppFn.consumeMData.constName?.any (fun cn =>
          env.find? cn matches some (.ctorInfo _)) then
        let w ← Meta.whnfCore e'
        if w != e' then return ← whnfStopBranch (fuel - 1) w
      return e'
    return e
  if let some (.defnInfo dv) := env.find? n then
    if dv.safety == .safe then
      return ← whnfStopBranch (fuel - 1)
        (mkAppN (dv.value.instantiateLevelParams dv.levelParams fn.constLevels!) as)
  return e
private def findSplitExpr? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let mut w ← whnfStopBranch 64 e
  while true do
    if let .proj _ _ s := w.getAppFn.consumeMData then w := s.consumeMData else break
  let (fn, as, env) := (w.getAppFn.consumeMData, w.getAppArgs, ← getEnv)
  match fn.constName? with
  | some ``dite | some ``ite | some ``Decidable.casesOn =>
    if as.size >= 3 then
      let d := as[2]!.consumeMData
      if d.getAppFn.constName?.any (fun cn => env.find? cn matches some (.ctorInfo _)) &&
          d.getAppArgs.size >= 2 then return some d.getAppArgs[1]! else return some d
    else return none
  | some ``cond | some ``Bool.casesOn => return if as.size >= 2 then some as[1]! else none
  | some n => match env.find? n with
    | some (.recInfo rv) => return as[rv.getMajorIdx]?
    | _ => return none
  | none => return none
private partial def solveStructEqGoal (depth : Nat) (g : MVarId) (prefFvs : Array FVarId) :
    MetaM Bool := do
  let okRefl ← g.withContext do match (← instantiateMVars (← g.getType)).eq? with
    | some (_, l, r) =>
      if ← kIsDefEqCtx l r then try g.assign (← Meta.mkEqRefl l); pure true catch _ => pure false
      else pure false
    | none => pure false
  if okRefl || (← try g.contradiction; pure true catch _ => pure false) then return true
  if depth == 0 then return false
  let splitE? ← g.withContext do match (← instantiateMVars (← g.getType)).eq? with
    | some (_, l, r) => return (← findSplitExpr? l) <|> (← findSplitExpr? r) | none => return none
  if let some se := splitE? then
    let mut seBase := se.consumeMData
    while seBase.isProj do
      match seBase with | .proj _ _ s => seBase := s.consumeMData | _ => break
    let mctx ← getMCtx
    let res? ← try
      if seBase.isFVar then some <$> g.cases seBase.fvarId!
      else
        let g' ← g.change (← g.withContext do
          let ty ← instantiateMVars (← g.getType)
          match ty.eq? with
          | some (_, l, r) => Meta.mkEq (← whnfStopBranch 64 l) (← whnfStopBranch 64 r)
          | none => pure ty)
        let (#[fv], g'') ← g'.generalize #[{ expr := se }] | pure none
        some <$> g''.cases fv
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
    let mctx ← getMCtx
    if let some subs ← try some <$> g.cases fv catch _ => pure none then
      if ← subs.allM (fun sg => solveStructEqGoal (min (depth - 1) 2) sg.mvarId
          (sg.fields.filterMap (·.fvarId?))) then return true
    setMCtx mctx
  return false
private def proveStructEqByCases (initMods : Std.HashSet Name) (kOk : Name → Bool)
    (dv : DefinitionVal) (cConst uSubst : Lean.Expr) (recArgPos : Nat) : MetaM Bool :=
  withOptions (fun o => smartUnfolding.set o false) <| Meta.forallTelescope dv.type fun xs _ => do
    let eqTy ← Meta.mkEq (mkAppN cConst xs) (mkAppN uSubst xs).headBeta
    let mvar ← Meta.mkFreshExprSyntheticOpaqueMVar eqTy
    let pref := (xs[recArgPos]?).elim #[] fun e => #[e.fvarId!]
    unless ← solveStructEqGoal 96 mvar.mvarId! pref do return false
    verifyProofInEnv initMods (← getEnv) kOk
      (← Meta.mkLambdaFVars xs (← instantiateMVars mvar)) (← Meta.mkForallFVars xs eqTy)
private def verifyUnsafeRecOne (initMods : Std.HashSet Name) (env' : Environment)
    (kOk : Name → Bool) (c : Name) (dv uv : DefinitionVal) : CoreM Bool := do
  let uSubst := uv.value.replace fun
    | .const n us => (Lean.Compiler.isUnsafeRecName? n).bind fun b =>
        if dv.all.contains b then some (mkConst b us) else none | _ => none
  withoutModifyingEnv do
    setEnv (env'.setExporting false)
    withAtLeastMaxRecDepth 8192 <| Meta.MetaM.run' (s := {}) do
      if let some wi := Lean.Elab.WF.eqnInfoExt.find? env' c then
        return ← verifyUnsafeRecWF initMods env' kOk c dv uv wi
      let some si := Lean.Elab.Structural.eqnInfoExt.find? env' c | return false
      if !dv.value.getUsedConstants.any (fun n => Lean.isBRecOnRecursor env' n ||
          (env'.find? n matches some (.recInfo _))) then return false
      let mut recPos : Std.HashMap Name Nat := {}
      for g in dv.all do
        let some gsi := Lean.Elab.Structural.eqnInfoExt.find? env' g | return false
        recPos := recPos.insert g gsi.recArgPos
        recPos := recPos.insert (Lean.Compiler.mkUnsafeRecName g) gsi.recArgPos
      let structOk ← Meta.lambdaTelescope uv.value fun xs body =>
        if h : si.recArgPos < xs.size then
          let oS : Std.HashSet FVarId := ({} : Std.HashSet FVarId).insert xs[si.recArgPos].fvarId!
          checkStructDecrease env' recPos oS {} #[] 2048 body else pure false
      if !structOk then return false
      let cConst := mkConst c (dv.levelParams.map Level.param)
      let checkEqThm (curEnv : Environment) (eqNm : Name) : MetaM Bool := do
        let some (.thmInfo tv) := curEnv.find? eqNm | return false
        if tv.levelParams != dv.levelParams then return false
        let some targetTy ← (Meta.forallTelescope tv.type fun xs eqBody => match eqBody.eq? with
          | some (_, lhs, _) => if lhs != mkAppN cConst xs then pure none
            else do some <$> Meta.mkForallFVars xs (← Meta.mkEq lhs (mkAppN uSubst xs))
          | none => pure none) | return false
        verifyProofInEnv initMods curEnv kOk tv.value targetTy
      if let some eqNm := findEqDefInEnv env' c then if ← checkEqThm env' eqNm then return true
      if ← proveStructEqByCases initMods kOk dv cConst uSubst si.recArgPos then return true
      try match ← Meta.getUnfoldEqnFor? (nonRec := false) c with
        | some eqNm => checkEqThm (← getEnv) eqNm | none => return false
      catch _ => return false
/-! ### P1-3: Full LCNF/IR Recompilation & Stored Cache Verification (`@[local csimp]` Defense) -/
private def irOwnerOf (env : Environment) : Name → Name
  | n@(.str p _) | n@(.num p _) => if (env.find? n).isSome then n else irOwnerOf env p | n => n
private def irAfterLastAt (n : Name) : Option Name :=
  let rec toC : Name → List (Sum String Nat) → List (Sum String Nat)
    | .anonymous, a => a | .str p s, a => toC p (.inl s :: a) | .num p k, a => toC p (.inr k :: a)
  let rec sp : List (Sum String Nat) → List (Sum String Nat) → Bool → Option (List (Sum String Nat))
    | [], c, true => some c.reverse | [], _, false => none
    | .inl "_at_" :: r, _, _ => sp r [] true | x :: r, c, f => sp r (x :: c) f
  (sp (toC n []) [] false).map fun tl =>
    tl.foldl (init := .anonymous) fun a c => match c with | .inl s => .str a s | .inr k => .num a k
private def irIsAuxOf (a n : Name) : Bool :=
  let isSuf (s : String) := s == "_redArg" || s == "_boxed" || s.startsWith "_lam_" ||
    s.startsWith "_closed_" || s.startsWith "spec_" || s.startsWith "_spec_" ||
    s.startsWith "_elam_" || s.startsWith "_boxed_const_"
  if n == a then true
  else if a.isPrefixOf n then
    let rec after : Name → Option (Sum String Nat)
      | .str p s => if p == a then some (.inl s) else after p
      | .num p k => if p == a then some (.inr k) else after p | .anonymous => none
    match after n with | some (.inl s) => isSuf s | some (.inr _) => true | none => false
  else (n.toString.splitOn s!"._at_.{a}.").length > 1
private def irIsOwnAux (roots : List Name) (n : Name) : Bool := roots.any (irIsAuxOf · n)
private def irOwnerInMod (env : Environment) (mIdx? : Option ModuleIdx) (nm : Name) : Option Name :=
  if (env.find? nm).isSome then if env.getModuleIdxFor? nm == mIdx? then some nm else none
  else
    let base := (irAfterLastAt nm).getD nm
    let own := irOwnerOf env base
    if (env.find? own).isSome && env.getModuleIdxFor? own == mIdx? &&
        (irIsAuxOf own base || irIsAuxOf own nm) then some own else none
private def isGenuineCtorIdxImplTarget (env : Environment) (c : Name) : Bool := match c with
  | .str b "_impl" => Lean.Compiler.getImplementedBy? env b == some c &&
      (env.find? b).any (isTrustedCtorIdxImpl env b c)
  | _ => false
private def irRecompDef (env : Environment) (initMods : Std.HashSet Name) (c : Name) :
    Option DefinitionVal :=
  if isInitMod initMods env c || Lean.isExtern env c ||
      (Lean.Compiler.getImplementedBy? env c).isSome then none
  else match env.find? c with
    | some (.defnInfo dv) =>
      if (dv.safety == .safe || isGenuineCtorIdxImplTarget env c) &&
          (IR.findEnvDecl env c matches some (.fdecl ..)) then some dv else none
    | some (.opaqueInfo ov) =>
      if isTrustedOpaqueEnv initMods env false c (.opaqueInfo ov) &&
          (IR.findEnvDecl env c matches some (.fdecl ..)) then
        some { ov with hints := .opaque, safety := .safe } else none
    | _ => none
private def hasForgedLcnfExt (env : Environment) (initMods : Std.HashSet Name) (c : Name) : Bool :=
  (irRecompDef env initMods c).isNone &&
    ((Lean.Compiler.LCNF.getDeclCore? env Lean.Compiler.LCNF.baseExt c).isSome ||
     (Lean.Compiler.LCNF.getDeclCore? env Lean.Compiler.LCNF.monoExt c).isSome ||
     (Lean.Compiler.LCNF.getSigCore? env Lean.Compiler.LCNF.impureSigExt c).isSome ||
     (!Lean.isExtern env c && #[c, c ++ `_redArg, c ++ `_boxed, c ++ `_redArg ++ `_boxed].any
       fun k => match IR.findEnvDecl env k with
         | some (.extern ..) => true
         | some _ => (Lean.Compiler.getImplementedBy? env c).isNone | none => false))
private def irNormTy : IR.IRType → IR.IRType | .object => .tobject | t => t
private def irNormParams (xs : Array IR.Param) : Array IR.Param :=
  xs.map fun p => { p with borrow := false, ty := irNormTy p.ty }
private def irAddArgU (s : Std.HashSet Nat) : IR.Arg → Std.HashSet Nat
  | .var v => s.insert v.idx | .erased => s
private def irAddExprU (s : Std.HashSet Nat) : IR.Expr → Std.HashSet Nat
  | .ctor _ ys | .fap _ ys | .pap _ ys => ys.foldl irAddArgU s
  | .reuse x _ _ ys | .ap x ys => ys.foldl irAddArgU (s.insert x.idx)
  | .reset _ x | .proj _ x | .uproj _ x | .sproj _ _ x | .box _ x | .unbox x | .isShared x =>
    s.insert x.idx | .lit _ => s
private partial def irStripAuxGo (env : Environment) (lk : Name → Option IR.Decl) (selfNm : Name)
    (b : IR.FnBody) : IR.FnBody × Array Name × Std.HashSet Nat :=
  let (stmts, term) := b.flatten
  let (term', aux0, u0) : IR.FnBody × Array Name × Std.HashSet Nat := match term with
    | .case t v vt as =>
      let (as', aa, uu) := as.foldl
        (init := ((#[] : Array IR.Alt), (#[] : Array Name), ({} : Std.HashSet Nat).insert v.idx))
        fun (r, a, u) x =>
          let (b', ab, ub) := irStripAuxGo env lk selfNm x.body
          (r.push (x.setBody b'), a ++ ab, ub.fold (·.insert ·) u)
      (.case t v (irNormTy vt) as', aa, uu)
    | .ret y => (term, #[], irAddArgU {} y)
    | .jmp _ ys => (term, #[], ys.foldl irAddArgU {}) | _ => (term, #[], {})
  Id.run do
    let mut (k, aux, u, idx) := (term', aux0, u0, stmts.size)
    while idx > 0 do
      idx := idx - 1
      match stmts[idx]! with
      | .inc .. | .dec .. => pure ()
      | .vdecl v t e _ =>
        let isDead := !u.contains v.idx && match e with
          | .lit _ => true
          | .fap f _ => f == ``Array.mkEmpty || f == ``Array.emptyWithCapacity | _ => false
        if !isDead then
          let (e', aux') : IR.Expr × Array Name := match e with
            | .fap f xs =>
              let ps? := match lk f with
                | some (.fdecl _ ps ..) | some (.extern _ ps ..) => some ps | _ => none
              let arityOk := ps?.all (·.size == xs.size) && (f != selfNm ++ `_redArg || ps?.isSome)
              let f' := match f with
                | .str b "_redArg" =>
                  if b != selfNm && ps?.isSome && arityOk && (env.find? b).isSome then b else f
                | _ => f
              let isK := (env.find? f').isSome || (f == selfNm ++ `_redArg)
              if isK && arityOk then
                let xs' := match ps? with
                  | some ps => (List.range xs.size).foldl (init := #[]) fun acc i =>
                      if xs[i]! == .erased && (ps[i]!.ty matches .erased | .void) then acc
                      else acc.push xs[i]!
                  | none => xs
                (.fap f' xs', aux)
              else (.fap `_a xs, aux.push f)
            | .pap f xs => if (env.find? f).isSome then (e, aux) else (.pap `_a xs, aux.push f)
            | _ => (e, aux)
          k := .vdecl v (irNormTy t) e' k; aux := aux'; u := irAddExprU u e'
      | .jdecl j p v _ =>
        let (v', av, uv) := irStripAuxGo env lk selfNm v
        k := .jdecl j (irNormParams p) v' k; aux := av ++ aux; u := uv.fold (·.insert ·) u
      | .set x i y _ => k := .set x i y k; u := irAddArgU (u.insert x.idx) y
      | .uset x i y _ => k := .uset x i y k; u := (u.insert x.idx).insert y.idx
      | .sset x i o y t _ => k := .sset x i o y t k; u := (u.insert x.idx).insert y.idx
      | .setTag x i _ => k := .setTag x i k; u := u.insert x.idx
      | .del x _ => k := .del x k; u := u.insert x.idx | _ => pure ()
    return (k, aux, u)
private abbrev IRJmpLog := Std.HashMap (Nat × Nat) (Array (Array IR.Arg × Array IR.Arg))
private def irRenArg (ρ : IR.IndexRenaming) : IR.Arg → IR.Arg
  | .var v => .var ⟨ρ.getD v.idx v.idx⟩ | .erased => .erased
private partial def irFindJpPerm (p0 p1 : Array IR.Param)
    (sites : Array (Array IR.Arg × Array IR.Arg)) (tryB : IR.IndexRenaming → Option IRJmpLog)
    (ρ : IR.IndexRenaming) (i : Nat) (used : Array Bool) (fuel : Nat) : Option IRJmpLog × Nat :=
  if fuel == 0 then (none, 0)
  else if h : i < p0.size then
    let rec loop (j rem : Nat) : Option IRJmpLog × Nat :=
      if rem == 0 then (none, 0)
      else if hj : j < p1.size then
        if !used[j]! && p0[i].ty == p1[j].ty &&
            sites.all (fun (a0, a1) => a0[i]! == a1[j]!) then
          let ρ' := IR.addVarRename ρ p0[i].x.idx p1[j].x.idx
          let (res?, rem') := irFindJpPerm p0 p1 sites tryB ρ' (i + 1) (used.set! j true) rem
          if res?.isSome then (res?, rem') else loop (j + 1) rem'
        else loop (j + 1) rem
      else (none, rem)
    loop 0 fuel
  else (tryB ρ, fuel - 1)
private partial def irBodyEq (ρ0 : IR.IndexRenaming) (jMap : Std.HashMap Nat Nat)
    (jmps0 : IRJmpLog) (b0_init b1_init : IR.FnBody) : Option IRJmpLog := Id.run do
  let mut (ρ, b0, b1) := (ρ0, b0_init, b1_init)
  while true do
    match b0, b1 with
    | .vdecl x0 t0 v0 k0, .vdecl x1 t1 v1 k1 =>
      if t0 == t1 && IR.aeqv ρ v0 v1 then
        ρ := IR.addVarRename ρ x0.idx x1.idx; b0 := k0; b1 := k1
      else if (v0 matches .unbox _) && (v1 matches .unbox _) then
        let rec pull : IR.FnBody → Option (IR.VarId × IR.FnBody)
          | .vdecl xa ta va ka => if ta == t0 && IR.aeqv ρ va v0 then some (xa, ka)
            else if va matches .unbox _ then (pull ka).map fun (xf, kr) => (xf, .vdecl xa ta va kr)
            else none
          | _ => none
        let some (xf, k1') := pull k1 | return none
        ρ := IR.addVarRename ρ x0.idx xf.idx; b0 := k0; b1 := .vdecl x1 t1 v1 k1'
      else return none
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
      if (List.range p0.size).all (fun i => p0[i]!.ty == p1[i]!.ty) &&
          sites.all fun (a0, a1) => a0 == a1 then
        let mut ρId := ρ
        for i in [:p0.size] do ρId := IR.addVarRename ρId p0[i]!.x.idx p1[i]!.x.idx
        if let some r := tryV ρId then return some r
      return (irFindJpPerm p0 p1 sites tryV ρ 0 (Array.replicate p1.size false) 32).1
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
        ((jmps0[(j0.idx, j1.idx)]?.getD #[]).push (ys0.map (irRenArg ρ), ys1)))
    | .ret y0, .ret y1 => return if IR.aeqv ρ y0 y1 then some jmps0 else none
    | .unreachable, .unreachable => return some jmps0 | _, _ => return none
  return none
private partial def irSubgraphEqVis (env : Environment) (lk0 : Name → Option IR.Decl)
    (newMap : Std.HashMap Name IR.Decl) (stk : Array (Name × Name))
    (vis : Std.HashSet (Name × Name)) (visMap : Std.HashMap Name IR.Decl) :
    Option (Std.HashMap Name IR.Decl) := Id.run do
  let some (n0, n1) := stk.back? | return some visMap
  let stk := stk.pop
  if vis.contains (n0, n1) then irSubgraphEqVis env lk0 newMap stk vis visMap else
    let vis := vis.insert (n0, n1)
    match lk0 n0, newMap[n1]? <|> lk0 n1 with
    | some (.fdecl _ x0 t0 b0 _), some (d1@(.fdecl _ x1 t1 b1 _)) =>
      let visMap := visMap.insert n0 d1
      let lk1 (k : Name) := newMap[k]? <|> lk0 k
      let unwrapRed (lk : Name → Option IR.Decl) (n : Name) (t : IR.IRType) (b : IR.FnBody) :=
        match (irStripAuxGo env lk n b).1 with
        | .vdecl r _ (.fap f as) (.ret (.var r2)) =>
          if r == r2 && f == n ++ `_redArg then match lk (n ++ `_redArg) with
            | some (rd@(.fdecl _ rxs rt rb _)) =>
              if rxs.size == as.size && irNormTy rt == irNormTy t then some (rxs, as, rb, rd)
              else none
            | _ => none
          else none
        | _ => none
      let chkB (ρ : IR.IndexRenaming) (pb0 pb1 : IR.FnBody) (vm : Std.HashMap Name IR.Decl) :=
        let ((b0', a0, _), (b1', a1, _)) :=
          (irStripAuxGo env lk0 n0 pb0, irStripAuxGo env lk1 n1 pb1)
        if a0.size != a1.size || (irBodyEq ρ {} {} b0' b1').isNone then none else
          let (ok, stk') := (a0.zip a1).foldl (init := (true, stk))
            fun (ok, (s : Array (Name × Name))) (f0, f1) =>
              if !ok then (false, s) else if newMap.contains f1 then (true, s.push (f0, f1))
              else if f0 == f1 then (true, s) else (false, s)
          if !ok then none else irSubgraphEqVis env lk0 newMap stk' vis vm
      match if irNormTy t0 == irNormTy t1 then
          IR.addParamsRename ∅ (irNormParams x0) (irNormParams x1) else none with
      | none => none
      | some ρ => chkB ρ b0 b1 visMap <|> match unwrapRed lk0 n0 t0 b0,
          unwrapRed (fun k => newMap[k]? <|> lk0 k) n1 t1 b1 with
        | some (rxs0, as0, rb0, _), some (rxs1, as1, rb1, rd1) =>
          let ρRed : Option (IR.IndexRenaming × Std.HashSet Nat) := (List.range rxs0.size).foldl
            (init := some (∅, {})) fun acc k0 => acc.bind fun (m, used) => match as0[k0]! with
              | .var v0 => let tv := ρ.getD v0.idx v0.idx
                ((List.range rxs1.size).find? fun k1 => !used.contains k1 &&
                  as1[k1]! == .var ⟨tv⟩ && irNormTy rxs0[k0]!.ty == irNormTy rxs1[k1]!.ty).map
                    fun k1 => (IR.addVarRename m rxs0[k0]!.x.idx rxs1[k1]!.x.idx, used.insert k1)
              | _ => none
          ρRed.bind fun (m, _) => chkB m rb0 rb1 (visMap.insert (n0 ++ `_redArg) rd1)
        | _, _ => none
    | some (.extern _ x0 t0 e0), some (d1@(.extern _ x1 t1 e1)) =>
      if irNormTy t0 == irNormTy t1 && e0.entries == e1.entries &&
          (IR.addParamsRename ∅ (irNormParams x0) (irNormParams x1)).isSome then
        irSubgraphEqVis env lk0 newMap stk vis (visMap.insert n0 d1)
      else none
    | _, _ => none
private def irIsBoxedTy : IR.IRType → Bool
  | .object | .tobject | .tagged => true | _ => false
private def irIsBoxWrapperOf (target : Name) (tgt? : Option IR.Decl) : IR.Decl → Bool
  | .fdecl _ xs rty b _ => match tgt? with
    | some (.fdecl _ txs trty ..) =>
      let pSet : Std.HashSet Nat := xs.foldl (init := {}) fun s p => s.insert p.x.idx
      xs.size == txs.size && pSet.size == xs.size && irIsBoxedTy rty &&
      xs.all (irIsBoxedTy ·.ty) && (trty.isScalar || irIsBoxedTy trty) &&
      let rec go (uMap : Std.HashMap Nat (Nat × IR.IRType)) : IR.FnBody → Bool
        | .inc _ _ _ _ k | .dec _ _ _ _ k => go uMap k
        | .vdecl v vt (.unbox y) k =>
          pSet.contains y.idx && !pSet.contains v.idx && vt.isScalar &&
            go (uMap.insert v.idx (y.idx, vt)) k
        | .vdecl r rvt (.fap f as) k =>
          f == target && as.size == xs.size && irNormTy rvt == irNormTy trty &&
          (List.range xs.size).all (fun i => match as[i]! with
            | .var v => if txs[i]!.ty.isScalar then uMap[v.idx]? == some (xs[i]!.x.idx, txs[i]!.ty)
                else irIsBoxedTy txs[i]!.ty && v.idx == xs[i]!.x.idx
            | .erased => txs[i]!.ty matches .erased | .void) &&
          let rec retOk (res : Nat) (needBox : Bool) : IR.FnBody → Bool
            | .inc _ _ _ _ k' | .dec _ _ _ _ k' => retOk res needBox k'
            | .vdecl v vt (.box bt y) k' =>
              needBox && bt == trty && irIsBoxedTy vt && y.idx == res && retOk v.idx false k'
            | .ret (.var y) => !needBox && y.idx == res | _ => false
          retOk r.idx trty.isScalar k
        | _ => false
      go {} b
    | _ => false
  | _ => false
private def irDeclTopEqVis (env : Environment) (lk0 : Name → Option IR.Decl)
    (newMap : Std.HashMap Name IR.Decl) (c : Name) : Option (Std.HashMap Name IR.Decl) :=
  let redNm := c ++ `_redArg
  if (lk0 redNm).isSome && !newMap.contains redNm then none else
  let sameRed := match lk0 redNm, newMap[redNm]? with
    | some (.fdecl _ x0 ..), some (.fdecl _ x1 ..) => x0.size == x1.size | _, _ => true
  let boxBad (b : Name) := (!newMap.contains (b ++ `_boxed) || (!sameRed && b == redNm)) &&
    (lk0 (b ++ `_boxed)).any (!irIsBoxWrapperOf b (lk0 b) ·)
  if boxBad c || boxBad redNm then none else
    let cands := if sameRed then #[c, c ++ `_boxed, redNm, redNm ++ `_boxed] else #[c, c ++ `_boxed]
    let stk := cands.filterMap fun r =>
      if r == c || ((lk0 r).isSome && newMap.contains r) then some (r, r) else none
    (irSubgraphEqVis env lk0 newMap stk {} {}).bind fun vm =>
      if (lk0 redNm).isNone || vm.contains redNm then some vm else none
private def irRunPasses (inP outP : Lean.Compiler.LCNF.Purity)
    (ps : Array Lean.Compiler.LCNF.Pass) (ds : Array (Lean.Compiler.LCNF.Decl inP)) :
    Lean.Compiler.LCNF.CompilerM (Array (Lean.Compiler.LCNF.Decl outP)) := do
  let mut st : (pu : Lean.Compiler.LCNF.Purity) × Array (Lean.Compiler.LCNF.Decl pu) := ⟨inP, ds⟩
  for p in ps do
    let ds' ← Lean.Compiler.LCNF.withPhase p.phase do
      st.1.withAssertPurity p.phase.toPurity fun h => p.run (h ▸ st.2)
    st := ⟨_, ds'⟩
  return st.1.withAssertPurity outP fun h => h ▸ st.2
private def irLowerSccs (monoTail : Array Lean.Compiler.LCNF.Pass)
    (sccs : Array (Array (Lean.Compiler.LCNF.Decl .pure))) :
    Lean.Compiler.LCNF.CompilerM (Array IR.Decl) := do
  let mgr := Lean.Compiler.LCNF.builtinPassManager; let mut out : Array IR.Decl := #[]
  for scc in sccs do
    let scc ← irRunPasses .pure .impure monoTail scc
    out := out ++ (← Lean.Compiler.LCNF.withPhase .impure do
      IR.toIR (← irRunPasses .impure .impure mgr.impurePasses scc))
  return out
private def irCompileDirect (declNames : Array Name) (forceNames : List Name) :
    CoreM (Array IR.Decl) :=
  Lean.Compiler.LCNF.CompilerM.run <| withAtLeastMaxRecDepth 8192 do
    let declNames ← declNames.filterM fun a =>
      if forceNames.contains a then pure true else Lean.Compiler.LCNF.shouldGenerateCode a
    if declNames.isEmpty then return #[]
    let decls := Lean.Compiler.LCNF.markRecDecls (← declNames.mapM Lean.Compiler.LCNF.toDecl)
    let mgr := Lean.Compiler.LCNF.builtinPassManager
    let bDecls ← irRunPasses .pure .pure mgr.basePasses decls
    irLowerSccs mgr.monoPassesNoLambda
      (← Lean.Compiler.LCNF.splitScc (← irRunPasses .pure .pure mgr.monoPasses bDecls))
private def irShouldRecompile (env : Environment) (c : Name) : CoreM Bool := do
  if ← Lean.Compiler.LCNF.shouldGenerateCode c then return true
  if !Lean.isSparseCasesOn env c || Lean.Compiler.hasMacroInlineAttribute env c ||
      Lean.isCasesOnRecursor env c then return false
  let some (.defnInfo dv) := env.find? c | return false
  return !(← (Meta.isProp dv.type <||> Meta.isTypeFormerType dv.type).run') &&
    !(← Lean.Meta.isMatcher c) && !(← Lean.Meta.isMatcherLike c)
private def lcnfDeclAlphaEq (d0 d1 : Lean.Compiler.LCNF.Decl .pure) : Bool :=
  d0.levelParams == d1.levelParams && match d0.value, d1.value with
  | .code c0, .code c1 =>
    (Lean.Compiler.LCNF.AlphaEqv.withParams d0.params d1.params
      (Lean.Compiler.LCNF.AlphaEqv.eqv c0 c1)).run {}
  | .extern e0, .extern e1 => e0 == e1 | _, _ => false
private def impureSigMatchesIR (s0 : Lean.Compiler.LCNF.Signature .impure) (d : IR.Decl) : Bool :=
  let toTy : Lean.Expr → Option IR.IRType
    | .const ``Float [] => some .float | .const ``Float32 [] => some .float32
    | .const ``UInt8 [] => some .uint8 | .const ``UInt16 [] => some .uint16
    | .const ``UInt32 [] => some .uint32 | .const ``UInt64 [] => some .uint64
    | .const ``USize [] => some .usize | .const ``lcErased [] => some .erased
    | .const `obj [] => some .object | .const `tobj [] => some .tobject
    | .const `tagged [] => some .tagged | .const ``lcVoid [] => some .void | _ => none
  match d with
  | .fdecl _ xs rty _ _ => toTy s0.type == some rty && s0.params.size == xs.size &&
      (List.range xs.size).all fun k =>
        toTy s0.params[k]!.type == some xs[k]!.ty && s0.params[k]!.borrow == xs[k]!.borrow
  | _ => false
private partial def collectLcnfConsts (cd : Lean.Compiler.LCNF.Code .pure) (acc : Array Name) :
    Array Name := match cd with
  | .let d k => collectLcnfConsts k (match d.value with | .const n _ _ => acc.push n | _ => acc)
  | .fun d k | .jp d k => collectLcnfConsts k (collectLcnfConsts d.value acc)
  | .cases cs => cs.alts.foldl (init := acc) fun a alt => collectLcnfConsts alt.getCode a | _ => acc
private def collectLcnfClosure (env : Environment) (initMods : Std.HashSet Name)
    (roots seeds : List Name) : List Name := Id.run do
  let mut (vis, stk, out) : Std.HashSet Name × Array Name × List Name := ({}, seeds.toArray, [])
  while !stk.isEmpty do
    let x := stk.back!; stk := stk.pop
    if vis.contains x then continue
    vis := vis.insert x; out := x :: out
    for ext in #[Lean.Compiler.LCNF.baseExt, Lean.Compiler.LCNF.monoExt] do
      if let some { value := .code cd, .. } := Lean.Compiler.LCNF.getDeclCore? env ext x then
        for n in collectLcnfConsts cd #[] do
          if !vis.contains n && (env.find? n).isNone && irIsOwnAux roots n &&
              !isInitMod initMods env n then stk := stk.push n
  return out.reverse
private def compileLcnfGrpToIR (env : Environment) (isBase : Bool)
    (ds : Array (Lean.Compiler.LCNF.Decl .pure)) (opts : Options) (noExtract := false) :
    IO (Std.HashMap Name IR.Decl) := do
  let ctx : Core.Context := { fileName := "<audit-lcnf>", fileMap := default, options := opts }
  let (irDs, _) ← (Core.CoreM.toIO (ctx := ctx) (s := { env })) <|
      Lean.Compiler.LCNF.CompilerM.run <| withAtLeastMaxRecDepth 8192 do
    let ds ← Lean.Compiler.LCNF.cleanup ds; let mgr := Lean.Compiler.LCNF.builtinPassManager
    let sccs ← if isBase then
        Lean.Compiler.LCNF.splitScc (← irRunPasses .pure .pure (#[Lean.Compiler.LCNF.toMono] ++
          mgr.monoPasses) ds)
      else ds.forM (·.saveMono); Lean.Compiler.LCNF.splitScc ds
    let monoTail := if isBase then mgr.monoPassesNoLambda
      else if noExtract then #[Lean.Compiler.LCNF.toImpure]
      else #[Lean.Compiler.LCNF.extractClosed, Lean.Compiler.LCNF.toImpure]
    irLowerSccs monoTail sccs
  return irDs.foldl (init := ({} : Std.HashMap Name IR.Decl)) fun acc d => acc.insert d.name d
private abbrev SumVal := Lean.Compiler.LCNF.UnreachableBranches.Value
private abbrev SumMap := Std.HashMap Name (Array (Name × SumVal))
private partial def sumValLe : SumVal → SumVal → Bool
  | .bot, _ | _, .top => true
  | .choice xs, v0 => xs.all (sumValLe · v0) | v1, .choice ys => ys.any (sumValLe v1 ·)
  | .ctor c1 a1, .ctor c0 a0 =>
    c1 == c0 && a1.size == a0.size && (List.range a1.size).all fun i => sumValLe a1[i]! a0[i]!
  | _, _ => false
@[noinline] private def mkMaskedIR (qEnv env ce : Environment)
    (initMods audited : Std.HashSet Name) : IO Environment := do
  let hasQMod (m : Name) := (qEnv.getModuleIdx? m).any fun j =>
    (qEnv.header.moduleData[j.toNat]?).any (!·.constNames.isEmpty)
  let missMods := audited.fold (init := ({} : Std.HashSet Name)) fun s c =>
    match obsModName? env c with | some m => if hasQMod m then s else s.insert m | none => s
  let expEnv? ← if missMods.isEmpty then pure none else
    some <$> Lean.importModules (missMods.toArray.map fun m => { module := m : Import })
      {} (trustLevel := 0) (loadExts := false) (level := .exported)
  let maskExt (ext : Lean.Compiler.LCNF.DeclExt .pure) (dst : Environment) : Environment :=
    let ee := ext.toEnvExtension; let sDst := ee.getState (asyncMode := .sync) dst
    let es := sDst.importedEntries.mapIdx fun i a =>
      if (env.header.moduleNames[i]?).any initMods.contains then a else
        let srcE := if (env.header.moduleNames[i]?).any hasQMod then qEnv else expEnv?.getD qEnv
        a.map fun d =>
          if (Lean.Compiler.LCNF.getDeclCore? srcE ext d.name).any (·.value matches .code _) then d
          else { d with value := .extern { entries := [] }, inlineAttr? := none }
    ee.setState (asyncMode := .sync) (log := .unlogged) dst { sDst with importedEntries := es }
  return maskExt Lean.Compiler.LCNF.baseExt (maskExt Lean.Compiler.LCNF.monoExt ce)
private def mkCleanIR (env : Environment) (initMods audited : Std.HashSet Name)
    (isLocal : Bool) : IO (Environment × SumMap) := do
  let mut ce := env
  let hydAllow : Array Name := #[`Lean.classExtension, `Lean.structureExt, `Lean.externAttr,
    `Lean.exportAttr, `Lean.neverExtractAttr, `Lean.IR.UnboxResult.unboxAttr, `Lean.auxRecExt,
    `Lean.Meta.Match.Extension.extension, `Lean.Meta.matcherLikeExt, `Lean.sparseCasesOnExt,
    `Lean.Meta.sparseCasesOnInfoExt, `Lean.noConfusionExt, `Lean.noncomputableExt, `recExt,
    `Lean.projectionFnInfoExt, `Lean.auxParentProjInfoExt, `Lean.Meta.instanceExtension,
    `Lean.Meta.defaultInstanceExtension, `Lean.metaExt, `Lean.declMetaExt, `Lean.regularInitAttr,
    `Lean.privateConstKindsExt, `Lean.builtinInitAttr, `reducibilityCore, `reducibilityExtra,
    `specMap, `internalSpecMap]
  let skipComp : Array Name := #[`Lean.Compiler.LCNF.baseExt, `Lean.Compiler.LCNF.monoExt,
    `Lean.Compiler.LCNF.impureSigExt, `Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt]
  for x in ← persistentEnvExtensionsRef.get do
    let nm := Lean.privateToUserName x.name; let isCS := nm == `Lean.Compiler.CSimp.ext
    let isSC := nm == `Lean.Compiler.LCNF.Specialize.specCacheExt
    if isCS || isSC || (!isLocal && !skipComp.contains nm &&
        (nm.toString.startsWith "Lean.Compiler." || hydAllow.contains nm)) then
      let xee := x.toEnvExtension; let cur := xee.getState (asyncMode := .sync) ce
      let imp := if isCS then cur.importedEntries.mapIdx fun i a =>
          if (env.header.moduleNames[i]?).any initMods.contains then a else #[]
        else if isSC then cur.importedEntries.map fun _ => #[] else cur.importedEntries
      ce := xee.setState (asyncMode := .sync) (log := .unlogged) ce
        ⟨imp, ← x.addImportedFn imp { env := ce, opts := {} }⟩
  let okOwner (mIdx? : Option ModuleIdx) (useSig : Bool) (nm : Name) : Option Name :=
    if !(if useSig then (IR.findEnvDecl env nm).isSome
        else (IR.findEnvDecl env nm matches some (.fdecl ..))) then none
    else (irOwnerInMod env mIdx? nm).bind fun own =>
      if audited.contains own && (useSig || !(env.find? own matches some (.opaqueInfo _))) then
        some own else none
  let filtMap {α : Type} [Inhabited α] (ext : PersistentEnvExtension α α (PHashMap Name α))
      (nmOf : α → Name) (useSig : Bool) (acc : Environment) : Environment :=
    let ee := ext.toEnvExtension; let s := ee.getState (asyncMode := .sync) acc
    let es := s.importedEntries.mapIdx fun i a =>
      if (env.header.moduleNames[i]?).any initMods.contains then a
      else a.filter fun x => (okOwner (some i) useSig (nmOf x)).isSome
    let st' : PHashMap Name α := if !isLocal then s.state else
      s.state.foldl (init := default) fun (m : PHashMap Name α) k v =>
        if (okOwner none useSig k).isSome then m.insert k v else m
    ee.setState (asyncMode := .sync) (log := .unlogged) acc { importedEntries := es, state := st' }
  let sumExt := Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt
  let sumEE := sumExt.toEnvExtension; let sumS := sumEE.getState (asyncMode := .sync) ce
  let mut (sumByOwn, sumEs) : SumMap × Array (Array (Name × SumVal)) := ({}, #[])
  for i in [:sumS.importedEntries.size] do
    let a := sumS.importedEntries[i]!
    if (env.header.moduleNames[i]?).any initMods.contains then sumEs := sumEs.push a
    else
      sumEs := sumEs.push #[]; for (k, v) in a do if v != .top then
        if let some own := okOwner (some i) false k then if k == own || k == own ++ `_redArg then
          sumByOwn := sumByOwn.insert own ((sumByOwn[own]?.getD #[]).push (k, v))
  if isLocal then for (k, v) in sumS.state.1 do if v != .top then
    if let some own := okOwner none false k then if k == own || k == own ++ `_redArg then
      sumByOwn := sumByOwn.insert own ((sumByOwn[own]?.getD #[]).push (k, v))
  let sumSt0 ← sumExt.addImportedFn sumEs { env := ce, opts := {} }
  ce := sumEE.setState (asyncMode := .sync) (log := .unlogged)
    (filtMap Lean.Compiler.LCNF.impureSigExt (·.name) true
      (filtMap Lean.Compiler.LCNF.monoExt (·.name) false
        (filtMap Lean.Compiler.LCNF.baseExt (·.name) false ce)))
    { importedEntries := sumEs, state := sumSt0 }
  return ((Lean.Compiler.LCNF.impureExt.setState
    (Lean.Compiler.LCNF.auxDeclCacheExt.toEnvExtension.setState
      (closedTermCacheExt.setState ce {}) ([], {})) {}).setExporting false, sumByOwn)
private def verifyIRRecompileBatch (label : String) (qEnv : Environment)
    (prevIrOk : Std.HashSet (Name × Name)) (prevCallIrOk : Std.HashSet (Nat × Name))
    (irChecks : Array (Nat × Environment × Std.HashSet Name × Name × DefinitionVal × Option Name)) :
    CoreM Unit := do
  if irChecks.isEmpty then return
  let mut bySlot :
      Std.HashMap Nat (Environment × Std.HashSet Name × Array (Name × DefinitionVal)) := {}
  for (sid, env, initM, c, dv, _) in irChecks do
    let cur := bySlot[sid]?.getD (env, initM, #[])
    bySlot := bySlot.insert sid (cur.1, cur.2.1, cur.2.2.push (c, dv))
  let stripMap {α : Type} [Inhabited α] (ext : PersistentEnvExtension α α (PHashMap Name α))
      (nmOf : α → Name) (e : Environment) (mIdx? : Option ModuleIdx) (pred : Name → Bool) :=
    let ee := ext.toEnvExtension; let s := ee.getState (asyncMode := .sync) e
    match mIdx? with
    | some mIdx => let i := mIdx.toNat
      if h : i < s.importedEntries.size then
        let f := s.importedEntries[i].filter fun x => !pred (nmOf x)
        ee.setState (asyncMode := .sync) (log := .unlogged) e
          { s with importedEntries := s.importedEntries.set i f }
      else e
    | none => ee.setState (asyncMode := .sync) (log := .unlogged) e
        { s with state := s.state.foldl (init := default) fun (m : PHashMap Name α) k v =>
            if pred k then m else m.insert k v }
  let stripNms (ext : Lean.Compiler.LCNF.DeclExt .pure) (rm : Std.HashSet Name) (e : Environment) :=
    let ee := ext.toEnvExtension; let s := ee.getState (asyncMode := .sync) e
    let es := s.importedEntries.map fun arr =>
      if arr.any fun x => rm.contains x.name then arr.filter fun x => !rm.contains x.name else arr
    let st' := s.state.foldl (init := default) fun (m : PHashMap Name _) k v =>
      if rm.contains k then m else m.insert k v
    ee.setState (asyncMode := .sync) (log := .unlogged) e { importedEntries := es, state := st' }
  let isClosedAux : Name → Bool | .str _ s => s.startsWith "_closed_" | _ => false
  let (sigE, monoE, baseE0) :=
    (Lean.Compiler.LCNF.impureSigExt, Lean.Compiler.LCNF.monoExt, Lean.Compiler.LCNF.baseExt)
  let sumExt := Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt
  let allAudited : Std.HashSet (Name × Name) := bySlot.fold (init := prevIrOk) fun s _ (e, im, t) =>
    t.foldl (init := s) fun acc (c, dv) =>
      let ins (a : Std.HashSet (Name × Name)) (x : Name) :=
        match obsModName? e x with | some m => a.insert (m, x) | none => a
      dv.all.foldl (init := ins acc c) fun a x => if (irRecompDef e im x).isSome then ins a x else a
  for (sid, (env, initM, todo)) in bySlot do
    let isLoc := sid == 0; let mut audited : Std.HashSet Name := {}
    for (c, dv) in todo do
      audited := audited.insert c
      for a in dv.all do if (irRecompDef env initM a).isSome then audited := audited.insert a
    for (m, c) in allAudited do if obsModName? env c == some m then audited := audited.insert c
    for (s0, c) in prevCallIrOk do
      if s0 == sid || (s0 > 0 && (env.getModuleIdxFor? c).isSome) then audited := audited.insert c
    let chkFor (mIdx : Nat) (nm : Name) : CoreM Unit := do
      let base := (irAfterLastAt nm).getD nm; let own := irOwnerOf env base
      if (env.find? own).isSome && env.getModuleIdxFor? own != some mIdx &&
          (irIsAuxOf own base || irIsAuxOf own nm) then
        throwError "{label}: foreign LCNF/IR override {nm} in {env.header.moduleNames[mIdx]!}"
    let todoMods := todo.foldl (init := ({} : Std.HashSet Nat)) fun s (c, _) =>
      (env.getModuleIdxFor? c).elim s (s.insert ·.toNat)
    for mIdx in todoMods do
      let chkA {α : Type} (a : Array (Array α)) (f : α → Name) :=
        if h : mIdx < a.size then a[mIdx].forM (chkFor mIdx <| f ·) else pure ()
      for ext in #[baseE0, monoE] do
        chkA (ext.toEnvExtension.getState (asyncMode := .sync) env).importedEntries (·.name)
      chkA (sigE.toEnvExtension.getState (asyncMode := .sync) env).importedEntries (·.name)
      chkA (sumExt.toEnvExtension.getState (asyncMode := .sync) env).importedEntries (·.1)
    let (ce, sumByOwn) ← mkCleanIR env initM audited isLoc
    let ceMaskRef ← IO.mkRef (none : Option Environment)
    let getCeMask : IO Environment := do
      if let some e ← ceMaskRef.get then return e
      let e ← mkMaskedIR qEnv env ce initM audited; ceMaskRef.set (some e); return e
    let provedSums ← IO.mkRef (({} : SumMap))
    let proveCalSums (cal : Name) : IO (Array (Name × SumVal)) := do
      let cands := sumByOwn[cal]?.getD #[]; if cands.isEmpty then return #[]
      if let some ch := (← provedSums.get)[cal]? then return ch
      let some cdv := irRecompDef env initM cal | return #[]
      let cAll := if cdv.all.contains cal then cdv.all else cal :: cdv.all
      let cRec := cAll.filter fun a => (irRecompDef env initM a).isSome
      let (cmI?, cOwnP) := (env.getModuleIdxFor? cal, irIsOwnAux cAll)
      let wC := stripMap sigE (·.name) (stripMap baseE0 (·.name)
        (stripMap monoE (·.name) ce cmI? cOwnP) cmI? cOwnP) cmI? cOwnP
      let ctx : Core.Context := { fileName := "<audit-sum>", fileMap := default, options := {} }
      let (okR, stC) ← (Core.CoreM.toIO (ctx := ctx) (s := { env := wC })) <|
          withAtLeastMaxRecDepth 8192 do
        if !(← cRec.allM (irShouldRecompile wC ·)) then return false
        let _ ← irCompileDirect cAll.toArray cRec; return true
      let ok := if !okR then #[] else
        let s1 := sumExt.getState stC.env
        cands.filter fun (k, v0) => sumValLe ((s1.find? k).getD .top) v0
      provedSums.modify (·.insert cal ok); return ok
    let checkOne (c : Name) (dv : DefinitionVal) : BaseIO (Option String) := do
      let allD := if dv.all.contains c then dv.all else c :: dv.all
      let recompD := allD.filter fun a => (irRecompDef env initM a).isSome
      let (mIdx?, ownP) := (env.getModuleIdxFor? c, irIsOwnAux allD)
      let runOne (baseE : Environment) (opts : Options) : IO Bool := do
        let wE := stripMap sigE (·.name) (stripMap baseE0 (·.name)
          (stripMap monoE (·.name) baseE mIdx? ownP) mIdx? ownP) mIdx? ownP
        let ctx : Core.Context := { fileName := "<audit-ir>", fileMap := default, options := opts }
        let (ds?, st') ← (Core.CoreM.toIO (ctx := ctx) (s := { env := wE })) <|
            withAtLeastMaxRecDepth 8192 do
          if !(← recompD.allM (irShouldRecompile wE ·)) then return none
          return some (← irCompileDirect allD.toArray recompD)
        let some ds := ds? | return false
        let m := ds.foldl (init := ({} : Std.HashMap Name IR.Decl)) fun a d => a.insert d.name d
        let mut visMap : Std.HashMap Name IR.Decl := {}
        for a in recompD do
          if !m.contains a then return false
          let some vm := irDeclTopEqVis env (IR.findEnvDecl env) m a | return false
          visMap := vm.fold (init := visMap) fun acc k v => acc.insert k v
        let e1 := st'.env
        let topCands := recompD.flatMap fun a =>
          if (IR.findEnvDecl env (a ++ `_redArg)).isSome then [a, a ++ `_redArg] else [a]
        let visOwn := visMap.toList.filterMap fun (k, _) => if ownP k then some k else none
        let allCands := collectLcnfClosure env initM allD (topCands ++ visOwn)
        for a in visMap.toList.map (·.1) ++ allCands do
          let s0? := Lean.Compiler.LCNF.getSigCore? env sigE a
          if let some s0 := s0? then
            let okSig := match visMap[a]? with
              | some rd =>
                impureSigMatchesIR s0 rd || (IR.findEnvDecl env a).any (impureSigMatchesIR s0)
              | none =>
                let fB? := (visMap[a ++ `_redArg]?).bind fun d1 => match d1.name with
                  | .str b "_redArg" => m[b]? | _ => none
                match m[a]? <|> fB? with
                | some rd => impureSigMatchesIR s0 rd || ((IR.findEnvDecl env a).any fun d0 =>
                    impureSigMatchesIR s0 d0 &&
                    (irSubgraphEqVis env (IR.findEnvDecl env) m #[(a, rd.name)] {} {}).isSome)
                | none => (Lean.Compiler.LCNF.getSigCore? e1 sigE a).any (· == s0)
            unless okSig do return false
        let lkVer (k : Name) : Option IR.Decl :=
          if ownP k then (if visMap.contains k then IR.findEnvDecl env k else none)
          else IR.findEnvDecl env k
        let addVisSig (e0 : Environment) : Environment := visMap.fold (init := e0) fun acc k _ =>
          if ownP k then acc else
            let a1 := match Lean.Compiler.LCNF.getSigCore? env sigE k with
              | some s0 => if (Lean.Compiler.LCNF.getSigCore? acc sigE k).isSome then acc
                  else sigE.addEntry (log := .unlogged) acc s0
              | none => acc
            match Lean.Compiler.LCNF.getDeclCore? env monoE k with
            | some d0 => if (Lean.Compiler.LCNF.getDeclCore? a1 monoE k).isSome then a1
                else monoE.addEntry (log := .unlogged) a1
                  { d0 with value := .extern { entries := [] }, inlineAttr? := none }
            | none => a1
        let chkPhase (isBase : Bool) (ext : Lean.Compiler.LCNF.DeclExt .pure) : IO Bool := do
          let stored := allCands.filterMap fun a =>
            (Lean.Compiler.LCNF.getDeclCore? env ext a).bind fun d0 =>
              if d0.value matches .code _ then some (a, d0) else none
          if stored.isEmpty then return true
          if stored.any fun (a, d0) => (env.find? a matches some (.opaqueInfo _)) &&
              d0.inlineAttr?.isSome then return false
          let st1 := ext.getState e1
          if stored.all fun (a, d0) => (st1.find? a).any (lcnfDeclAlphaEq d0 ·) then return true
          let chkGrp (grp : List (Name × Lean.Compiler.LCNF.Decl .pure)) (noExt : Bool) :
              IO Bool := do
            if grp.isEmpty then return true
            let rm := grp.foldl (init := ({} : Std.HashSet Name)) fun s (a, _) => s.insert a
            let eA := addVisSig
              (if isBase then stripNms monoE rm (stripNms baseE0 rm baseE) else baseE)
            let runE := if noExt then eA else
              stripMap sigE (·.name) eA mIdx? fun nm => ownP nm && isClosedAux nm
            let irM ← compileLcnfGrpToIR runE isBase (grp.toArray.map (·.2)) opts noExt
            return grp.all fun (a, _) => !(topCands.contains a || visMap.contains a) ||
              (irM.contains a && (irDeclTopEqVis env lkVer irM a).isSome)
          if isBase then chkGrp stored false
          else
            let (cls, main) := stored.partition fun (a, _) => isClosedAux a
            (chkGrp main false <||> chkGrp main true) <&&> chkGrp cls true
        chkPhase true baseE0 <&&> chkPhase false monoE
      let runWithSums : IO Bool := do
        let mut (ceS, added, cVis) := (ce, false, ({} : Std.HashSet Name))
        let mut cStk : Array Name := dv.value.getUsedConstants ++
          ((env.find? (c ++ `_unsafe_rec)).bind (·.value?)).elim #[] Lean.Expr.getUsedConstants
        while !cStk.isEmpty do
          let u := cStk.back!; cStk := cStk.pop
          if cVis.contains u then continue
          cVis := cVis.insert u
          if !allD.contains u && sumByOwn.contains u then
            for (k, v) in ← proveCalSums u do
              ceS := sumExt.addEntry (log := .unlogged) ceS (k, v); added := true
          else if env.getModuleIdxFor? u == mIdx? &&
              (u.toString.startsWith s!"{c}." || (u.toString.splitOn "._f").length > 1) then
            if let some uv := (env.find? u).bind (·.value?) then
              for x in uv.getUsedConstants do if !cVis.contains x then cStk := cStk.push x
        if added then runOne ceS {} else return false
      let ec0 := Lean.Compiler.LCNF.compiler.extract_closed.set {} false
      let ru0 := Lean.Compiler.LCNF.compiler.reuse.set {} false
      let oL : Array Options := #[{}, ec0, ru0, Lean.Compiler.LCNF.compiler.reuse.set ec0 false,
        Lean.Compiler.LCNF.compiler.small.set {} 0]
      let res ← (if isLoc then oL.anyM (runOne ce) <||> runWithSums else oL.anyM (runOne ce) <||>
        (getCeMask >>= fun m => oL.anyM (runOne m)) <||> runWithSums : IO Bool).toBaseIO
      match res with
      | .ok true => return none
      | .ok false => return some s!"{label}: @[csimp] / baked IR mismatch on {c}"
      | .error ex => return some s!"{label}: baked IR recompilation failed on {c}: {ex}"
    for (c, dv) in todo do
      Core.checkSystem "auditStd3PlusAttestObs"
      if let some err ← checkOne c dv then throwError "{err}"
/-- Check transitive purity across `qEnv` and batched private slots (`P0-1`, `P0-2`, `P1-1..3`):
stub/private resolution, per-slot attrs/csimp, kernel re-check + replay, semantic `_unsafe_rec`,
`mkCasesOnImp` `casesOn`, and full LCNF/IR recompilation + stored cache verification. -/
private def checkPurityClosureIn (qEnv : Environment) (qInitMods : Std.HashSet Name)
    (qCSimp : AuditCSimpMap) (slotsRef : IO.Ref (Array PrivEnvSlot)) (label : String)
    (roots : Array (Nat × Name)) (allowedObs? : Option (Std.HashSet Name))
    (st0 : ObsAuditState) : MetaM ObsAuditState := do
  let mut (st, visited, checkedImported) :
      ObsAuditState × Std.HashSet (Nat × Name) × Array (Name × Name) := (st0, {}, #[])
  let mut kernelBySlot : Std.HashMap Nat (Array (Name × ConstantInfo × Bool)) := {}
  let mut indBySlot : Std.HashMap Nat (Array Name) := {}; let mut stk : Array (Nat × Name) := roots
  let mut urChecks : Array (Nat × Name × DefinitionVal × DefinitionVal × Option Name) := #[]
  let mut irChecks :
      Array (Nat × Environment × Std.HashSet Name × Name × DefinitionVal × Option Name) := #[]
  let qForeignAttrs := collectForeignAttrsIn qInitMods qEnv
  let impOvr : Std.HashSet Name := Id.run do
    let addI (s : Std.HashSet Name) (n : Name) :=
      let o := if (qEnv.find? n).isSome then n else irOwnerOf qEnv ((irAfterLastAt n).getD n)
      if (qEnv.getModuleIdxFor? o).isSome then s.insert o else s
    let s0 := (IR.getDecls qEnv).foldl (fun a d => addI a d.name) {}
    let s1 := (Lean.Compiler.LCNF.baseExt.getState qEnv).foldl (fun a n _ => addI a n) s0
    let s2 := (Lean.Compiler.LCNF.monoExt.getState qEnv).foldl (fun a n _ => addI a n) s1
    let s3 := (Lean.Compiler.LCNF.impureSigExt.getState qEnv).foldl (fun a n _ => addI a n) s2
    return (Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt.toEnvExtension.getState
      (asyncMode := .sync) qEnv).state.1.foldl (fun a (n, _) => addI a n) s3
  if !impOvr.isEmpty then st := { st with sawUnclean := true }
  let rootNames : Std.HashSet Name := roots.foldl (init := {}) fun s (_, r) => s.insert r
  while !stk.isEmpty do
    let mut (pendingH0, deferredH0) : Std.HashSet Name × Array (Name × Name) := ({}, #[])
    let mut (pendingH1, deferredH1) : Std.HashSet Name × Array (Name × Name) := ({}, #[])
    while !stk.isEmpty do
      let some (curSlot, c) := stk.back? | break
      stk := stk.pop
      if visited.contains (curSlot, c) then continue
      visited := visited.insert (curSlot, c)
      let (curEnv, curInitMods, curCSimp, curFAttrs, curTransPriv, curRoots, slotClean) ←
        if curSlot == 0 then
          pure (qEnv, qInitMods, qCSimp, qForeignAttrs, false, (#[] : Array Name), !st.sawUnclean)
        else
          let some s ← findSlotById slotsRef curSlot
            | throwError "{label}: missing private slot {curSlot} for {c}"
          let clean := !(s.hasForeignCSimp || s.hasForeignUnsafeRec || !s.foreignAttrs.isEmpty)
          if !clean then st := { st with sawUnclean := true }
          pure (s.env, s.initMods, s.csimpMap, s.foreignAttrs, s.isTransPriv, s.roots, clean)
      match curEnv.checked.get.find? c <|> curEnv.find? c with
      | none =>
        let some pm := obsPrivModOf? c
          | throwError "{label}: unknown / missing constant {c} in transitive closure"
        unless !curTransPriv && !curRoots.contains pm && (curEnv.getModuleIdx? pm).isSome do
          throwError "{label}: unknown / missing constant {c} in transitive closure"
        if (← findCachedSlotForMod slotsRef false pm).isSome then
          pendingH0 := pendingH0.insert pm; deferredH0 := deferredH0.push (pm, c)
        else pendingH1 := pendingH1.insert pm; deferredH1 := deferredH1.push (pm, c)
      | some ci =>
        let (mod?, inInit, isStub) :=
          (obsModName? curEnv c, isInitMod curInitMods curEnv c, isImportedNonAxiomStub curEnv c ci)
        let needsPrivImp :=
          (Lean.Compiler.getImplementedBy? curEnv c).any fun imp => (curEnv.find? imp).isNone
        if mod?.any fun m => (curSlot == 0 || (!curTransPriv && !curRoots.contains m)) &&
            (isStub || !inInit || needsPrivImp) then
          let some m := mod? | throwError "{label}: missing module for {c}"
          if curSlot == 0 && (← findCachedSlotForMod slotsRef false m).isSome then
            pendingH0 := pendingH0.insert m; deferredH0 := deferredH0.push (m, c)
          else pendingH1 := pendingH1.insert m; deferredH1 := deferredH1.push (m, c)
          continue
        if (Lean.Compiler.isUnsafeRecName? c).isSome then
          throwError "{label}: direct _unsafe_rec declaration {c} in transitive closure"
        if ci.isAxiom && isStub then
          throwError "{label}: unresolved module stub {c} in transitive closure"
        let (isOp, urNm) := (isOpEnv curEnv c ci, c ++ `_unsafe_rec)
        if (qEnv.contains urNm && obsModName? qEnv urNm != mod?) ||
            (curEnv.contains urNm && obsModName? curEnv urNm != mod?) then
          throwError "{label}: cross-module _unsafe_rec shadow {urNm} on {c} in transitive closure"
        if qForeignAttrs.contains c || curFAttrs.contains c then
          throwError "{label}: foreign @[extern]/@[implemented_by] override on {c}"
        if impOvr.contains c then
          throwError "{label}: local LCNF/IR override on imported {c} in transitive closure"
        if Lean.isExtern curEnv c && !(inInit && !ci.isUnsafe &&
            !LeanQbe.T.Native.Std3Guard.isImpureInitDecl c &&
            (!isOp || isTrustedOpaqueEnv curInitMods curEnv false c ci)) then
          throwError "{label}: @[extern] declaration {c} in transitive closure"
        if curSlot > 0 && Lean.isExtern qEnv c && !Lean.isExtern curEnv c then
          throwError "{label}: local @[extern] override on imported {c} in transitive closure"
        if let some imp := Lean.Compiler.getImplementedBy? curEnv c then
          unless isAllowedImplBy curInitMods curEnv c imp ci do
            throwError "{label}: @[implemented_by {imp}] override on {c} in transitive closure"
        if curSlot > 0 then if let some qImp := Lean.Compiler.getImplementedBy? qEnv c then
          if Lean.Compiler.getImplementedBy? curEnv c != some qImp then
            throwError "{label}: local @[implemented_by {qImp}] override on imported {c}"
        let attrDiff := curSlot > 0 && (qEnv.getModuleIdxFor? c).isSome &&
          (Lean.isExtern curEnv c != Lean.isExtern qEnv c ||
            Lean.Compiler.getImplementedBy? curEnv c != Lean.Compiler.getImplementedBy? qEnv c)
        let csEntries := Id.run do
          let mut arr := qCSimp[c]?.getD #[]
          if curSlot > 0 then for e in curCSimp[c]?.getD #[] do
            if !arr.any (·.thmName == e.thmName) then arr := arr.push e
          return arr
        for e in csEntries do
          let (t, d) := (e.thmName, e.toDeclName)
          let (tSlot, tEnv, tInit) :=
            if (curEnv.find? t).isSome then (curSlot, curEnv, curInitMods) else (0, qEnv, qInitMods)
          let (dSlot, dEnv, dInit) :=
            if (curEnv.find? d).isSome then (curSlot, curEnv, curInitMods) else (0, qEnv, qInitMods)
          unless inInit && isInitMod tInit tEnv t && isInitMod dInit dEnv d &&
              !LeanQbe.T.Native.Std3Guard.isImpureInitDecl d do
            throwError "{label}: @[csimp] override {c} -> {d} (via {t}) in transitive closure"
          unless visited.contains (tSlot, t) do stk := stk.push (tSlot, t)
          unless visited.contains (dSlot, d) do stk := stk.push (dSlot, d)
        let nodeClean := slotClean && !attrDiff
        if nodeClean then if let some m := mod? then if st.pureSet.contains (m, c) then continue
        if ci.isAxiom && !isOp then
          if LeanQbe.T.Native.Std3Guard.allowedStd3Axioms.contains c then
            if nodeClean then
              if let some m := mod? then st := { st with pureSet := st.pureSet.insert (m, c) }
            continue
          match allowedObs? with
          | some okObs =>
            if okObs.contains c then continue
            throwError "{label}: disallowed axiom {c} in transitive closure"
          | none => throwError "{label}: disallowed non-std3 axiom {c} in observation axiom type"
        if ci.isUnsafe then throwError "{label}: unsafe declaration {c} in transitive closure"
        if (match ci with | .defnInfo v => v.safety == .partial | _ => false : Bool) then
          throwError "{label}: partial declaration {c} in transitive closure"
        if isOp && !isTrustedOpaqueEnv curInitMods curEnv true c ci then
          throwError "{label}: untrusted opaque declaration {c} in transitive closure"
        let mut urVal? : Option DefinitionVal := none
        if (!isOp || isTrustedOpaqueEnv curInitMods curEnv true c ci) && curEnv.contains urNm then
          if inInit then
            unless isInitMod curInitMods curEnv urNm do
              throwError "{label}: non-Init _unsafe_rec shadow {urNm} on {c} in transitive closure"
          else match isValidUnsafeRecHeader curEnv c ci with
            | some (cv, urv) =>
              urVal? := some urv
              unless st.callUrOk.contains (curSlot, c) ||
                  (nodeClean && mod?.any (fun m => st.urOk.contains (m, c))) do
                urChecks := urChecks.push (curSlot, c, cv, urv, if nodeClean then mod? else none)
            | none => throwError "{label}: _unsafe_rec shadow {urNm} on {c} in transitive closure"
        if Lean.isMarkedMeta curEnv c && !LeanQbe.T.Native.Std3Guard.isTrustedMetaName
            (obsModName? curEnv) (rootNames.contains c) ci.isUnsafe
            (ci.type == Lean.Expr.const ``Lean.Syntax []) c then
          throwError "{label}: meta declaration {c} in transitive closure"
        if !isOp && LeanQbe.T.Native.Std3Guard.isImpureInitDecl c &&
            !Lean.isExtern curEnv c && (Lean.Compiler.getImplementedBy? curEnv c).isNone then
          throwError "{label}: impure Init declaration {c} in transitive closure"
        let badExpr (lp : List Name) (e : Lean.Expr) : Bool :=
          e.hasFVar || e.hasMVar || e.hasLevelMVar || hasUnboundLevelParam lp e
        if ci.levelParams.eraseDups.length != ci.levelParams.length ||
            badExpr ci.levelParams ci.type ||
            (ci.value? (allowOpaque := true)).any (badExpr ci.levelParams) then
          throwError "{label}: non-closed declaration {c} in transitive closure"
        if !inInit then
          let opqInl := isOp &&
            ((Lean.Compiler.LCNF.getDeclCore? curEnv Lean.Compiler.LCNF.baseExt c).any
              (·.inlineAttr?.isSome) ||
             (Lean.Compiler.LCNF.getDeclCore? curEnv Lean.Compiler.LCNF.monoExt c).any
              (·.inlineAttr?.isSome))
          if hasForgedLcnfExt curEnv curInitMods c || opqInl then
            throwError "{label}: forged LCNF ext entry on non-recompilable {c}"
          unless st.callKOk.contains (curSlot, c) ||
              (nodeClean && mod?.any (fun m => st.kernelOk.contains (m, c))) do
            kernelBySlot := kernelBySlot.insert curSlot
              ((kernelBySlot[curSlot]?.getD #[]).push (c, ci, nodeClean))
            if ci matches .inductInfo _ | .ctorInfo _ | .recInfo _ then
              indBySlot := indBySlot.insert curSlot ((indBySlot[curSlot]?.getD #[]).push c)
          if let some dv := irRecompDef curEnv curInitMods c then
            unless st.callIrOk.contains (curSlot, c) ||
                (nodeClean && mod?.any (fun m => st.irOk.contains (m, c))) do
              irChecks := irChecks.push
                (curSlot, curEnv, curInitMods, c, dv, if nodeClean then mod? else none)
              let allC := if dv.all.contains c then dv.all else c :: dv.all
              let mI? := curEnv.getModuleIdxFor? c
              for a in collectLcnfClosure curEnv curInitMods allC
                  (allC.flatMap fun x => if (IR.findEnvDecl curEnv (x ++ `_redArg)).isSome then
                    [x, x ++ `_redArg] else [x]) do
                for ext in #[Lean.Compiler.LCNF.baseExt, Lean.Compiler.LCNF.monoExt] do
                  let d? := Lean.Compiler.LCNF.getDeclCore? curEnv ext a
                  if let some { value := .code cd, .. } := d? then
                    for n in collectLcnfConsts cd #[] do
                      if !isInitMod curInitMods curEnv n then
                        let inE := (curEnv.find? n).isSome
                        let host := if inE then n else irOwnerOf curEnv ((irAfterLastAt n).getD n)
                        let okH := inE || (irAfterLastAt n).isNone ||
                          ((irRecompDef curEnv curInitMods (irOwnerOf curEnv n)).isSome &&
                            curEnv.getModuleIdxFor? host == mI?)
                        if okH && (curEnv.find? host).isSome &&
                            !isInitMod curInitMods curEnv host &&
                            !visited.contains (curSlot, host) then stk := stk.push (curSlot, host)
          if let some imp := Lean.Compiler.getImplementedBy? curEnv c then
            if isTrustedCtorIdxImpl curEnv c imp ci then
              if hasForgedLcnfExt curEnv curInitMods imp then
                throwError "{label}: forged LCNF ext entry on {imp}"
              if let some idv := irRecompDef curEnv curInitMods imp then
                unless st.callIrOk.contains (curSlot, imp) ||
                    (nodeClean && mod?.any (fun m => st.irOk.contains (m, imp))) do
                  irChecks := irChecks.push
                    (curSlot, curEnv, curInitMods, imp, idv, if nodeClean then mod? else none)
        if nodeClean then if let some m := mod? then checkedImported := checkedImported.push (m, c)
        let skP := LeanQbe.T.Native.Std3Guard.isPartialPanicSiteName curInitMods.contains
          (obsModName? curEnv) c
        let pushDeps (s : Array (Nat × Name)) (e : Lean.Expr) (skipPanic : Bool)
            (skipSelf : List Name := []) :=
          e.foldConsts s fun d acc =>
            if (skipPanic && LeanQbe.T.Native.Std3Guard.isPanicLeaf d) ||
                skipSelf.contains d || visited.contains (curSlot, d) then acc
            else acc.push (curSlot, d)
        stk := pushDeps stk ci.type false
        if let some v := ci.value? (allowOpaque := true) then stk := pushDeps stk v skP
        if let some urv := urVal? then
          if badExpr urv.levelParams urv.value then
            throwError "{label}: non-closed _unsafe_rec value for {c} in transitive closure"
          stk := pushDeps stk urv.value skP urv.all
        let extra : List Name := match ci with
          | .defnInfo v | .recInfo v => v.all
          | .ctorInfo v => [v.induct] | .inductInfo v => v.all ++ v.ctors | _ => []
        for d in extra do unless visited.contains (curSlot, d) do stk := stk.push (curSlot, d)
    if pendingH0.isEmpty && pendingH1.isEmpty then break
    for (tp, pm, df) in #[(false, pendingH0, deferredH0), (true, pendingH1, deferredH1)] do
      if !pm.isEmpty then for item in ← loadPendingSlots qEnv slotsRef label tp pm df do
        unless visited.contains item do stk := stk.push item
  for (sid, ds) in kernelBySlot do
    let (kEnv, kClean) ← if sid == 0 then pure (qEnv, !st.sawUnclean)
      else let some s ← findSlotById slotsRef sid | throwError "{label}: missing slot {sid}"
           pure (s.env, !(s.hasForeignCSimp || s.hasForeignUnsafeRec || !s.foreignAttrs.isEmpty))
    checkNonInitKernelDecls label kEnv (ds.map fun (c, ci, _) => (c, ci)) (indBySlot[sid]?.getD #[])
    for (c, _, nClean) in ds do
      st := { st with callKOk := st.callKOk.insert (sid, c) }
      if kClean && nClean then if let some m := obsModName? kEnv c then
        st := { st with kernelOk := st.kernelOk.insert (m, c) }
  kernelBySlot := {}; indBySlot := {}
  if !urChecks.isEmpty then
    let mut hydBySlot : Std.HashMap Nat (Environment × Std.HashSet Name × Bool) := {}
    for (sid, _, _, _, _) in urChecks do if hydBySlot[sid]?.isNone then
      let (rawE, initM, cln) ← if sid == 0 then pure (qEnv, qInitMods, !st.sawUnclean)
        else let some s ← findSlotById slotsRef sid | throwError "{label}: missing slot {sid}"
             let cln := !(s.hasForeignCSimp || s.hasForeignUnsafeRec || !s.foreignAttrs.isEmpty)
             pure (s.env, s.initMods, cln)
      hydBySlot := hydBySlot.insert sid (← hydrateMatcherExt rawE, initM, cln)
    let ctx := { (← readThe Core.Context) with maxHeartbeats := 0 }
    runPar2 urChecks fun (sid, c, cv, urv, _) => do
      let (uEnv, uInit, uCln) := hydBySlot[sid]?.getD (qEnv, qInitMods, false)
      let kOk (d : Name) := st.callKOk.contains (sid, d) ||
        (uCln && (obsModName? uEnv d).any fun m => st.kernelOk.contains (m, d))
      match ← ((verifyUnsafeRecOne uInit uEnv kOk c cv urv).toIO ctx { env := uEnv }).toBaseIO with
      | .ok (true, _) => return none
      | .ok (false, _) =>
        return some s!"{label}: shadowing _unsafe_rec mismatch for {c} in transitive closure"
      | .error ex => return some s!"{label}: _unsafe_rec check error on {c}: {ex}"
    for (sid, c, _, _, mod?) in urChecks do
      st := { st with callUrOk := st.callUrOk.insert (sid, c) }
      if let some m := mod? then st := { st with urOk := st.urOk.insert (m, c) }
  urChecks := #[]
  if !irChecks.isEmpty then
    verifyIRRecompileBatch label qEnv st.irOk st.callIrOk irChecks
    for (sid, _, _, c, _, mod?) in irChecks do
      st := { st with callIrOk := st.callIrOk.insert (sid, c) }
      if let some m := mod? then st := { st with irOk := st.irOk.insert (m, c) }
  if allowedObs?.isNone && !st.sawUnclean then
    for k in checkedImported do st := { st with pureSet := st.pureSet.insert k }
  return st
private def validateAttestObsAxiomCore (ax : Name) (allowInterp : Bool)
    (allowedImgs : Option (List Name)) (qEnv : Environment) (qInitMods : Std.HashSet Name)
    (qCSimp : AuditCSimpMap) (slotsRef : IO.Ref (Array PrivEnvSlot))
    (st0 : ObsAuditState) : MetaM (AttestObsKind × ObsAuditState) := do
  let some kind := classifyAttestObsName? ax
    | throwError "validateAttestObsAxiom: disallowed non-std3 axiom {ax}"
  if kind == .interp && !allowInterp then
    throwError "validateAttestObsAxiom: unexpected _interp_obs axiom {ax} (native required)"
  if isTier0ObsAxiom qEnv ax then
    throwError "validateAttestObsAxiom: Tier-0 observation axiom {ax} is forbidden"
  let (privMod?, axSlot, axEnv, ci) ← match qEnv.checked.get.find? ax with
    | some ci => pure (none, 0, qEnv, ci)
    | none =>
      let some pm := obsPrivModOf? ax
        | throwError "validateAttestObsAxiom: unresolvable observation axiom {ax}"
      unless (qEnv.getModuleIdx? pm).isSome ||
          (← slotsRef.get).any (fun s => (s.env.getModuleIdx? pm).isSome) do
        throwError "validateAttestObsAxiom: observation axiom {ax} module {pm} is not imported"
      let slot ← match ← getPrivEnvFor qEnv slotsRef false #[pm] with
        | .ok s => pure s
        | .error err => throwError "validateAttestObsAxiom: private module {pm} for {ax}: {err}"
      let some ci := slot.env.checked.get.find? ax
        | throwError "validateAttestObsAxiom: unresolvable observation axiom {ax} in {pm}"
      if isTier0ObsAxiom slot.env ax then
        throwError "validateAttestObsAxiom: Tier-0 observation axiom {ax} is forbidden"
      pure (some pm, slot.id, slot.env, ci)
  let origKind := Lean.getOriginalConstKind? axEnv ax
  if !ci.isAxiom || isImportedNonAxiomStub axEnv ax ci || origKind == some .defn ||
      origKind == some .thm || origKind == some .opaque || ci.isUnsafe ||
      Lean.isMarkedMeta axEnv ax || !ci.levelParams.isEmpty ||
      axEnv.contains (ax ++ `_unsafe_rec) || qEnv.contains (ax ++ `_unsafe_rec) then
    throwError "validateAttestObsAxiom: invalid observation axiom declaration {ax}"
  let ty := ci.type
  if ty.hasFVar || ty.hasMVar || ty.hasLevelMVar || ty.hasLevelParam then
    throwError "validateAttestObsAxiom: non-closed observation axiom type in {ax}"
  if let .error msg := checkObsTypeShape axEnv kind ax ty allowedImgs privMod? then
    throwError "validateAttestObsAxiom: {msg}"
  unless checkKernelProp axEnv ty do
    throwError "validateAttestObsAxiom: kernel Prop check failed on observation axiom {ax}"
  return (kind, ← checkPurityClosureIn qEnv qInitMods qCSimp slotsRef
    s!"validateAttestObsAxiom ({ax})" (ty.getUsedConstants.map (axSlot, ·)) none st0)
/-- Validate a single attested execution-observation axiom `ax` in the current environment. -/
public def validateAttestObsAxiom (ax : Name) (allowInterp : Bool := false)
    (allowedImgs : Option (List Name) := none) : MetaM AttestObsKind :=
  Core.withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := 0 }) do
    LeanQbe.T.Native.Std3Guard.checkDeclStd3 ``True
    let qEnv := (← getEnv).setExporting false; let qInitMods := collectInitMods qEnv
    let qCSimp := collectAllCSimpFrom qEnv; let slotsRef ← IO.mkRef (#[] : Array PrivEnvSlot)
    let (useCache, st0) ← loadObsAuditState qEnv qInitMods qCSimp
    let (k, st') ← validateAttestObsAxiomCore ax allowInterp allowedImgs
      qEnv qInitMods qCSimp slotsRef st0
    saveObsAuditState qEnv qInitMods qCSimp useCache st'; return k
/-- Reusable Tier-1 compile-time theorem auditor enforcing kernel re-check + replay, semantic
`_unsafe_rec`, `mkCasesOnImp`, full LCNF/IR recompilation, purity, pinned obs, and count bounds. -/
public def auditStd3PlusAttestObs (thms : List Name) (minObs : Nat := 1)
    (maxObs : Option Nat := none) (allowedImgs : Option (List Name) := none)
    (allowInterp : Option Bool := none) : MetaM Unit :=
  Core.withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := 0 }) do
    LeanQbe.T.Native.Std3Guard.checkDeclStd3 ``True
    let imgs ← LeanQbe.Attest.loadedImages; let allowInt := allowInterp.getD (imgs == 0)
    let qEnv := (← getEnv).setExporting false; let qInitMods := collectInitMods qEnv
    let qCSimp := collectAllCSimpFrom qEnv; let slotsRef ← IO.mkRef (#[] : Array PrivEnvSlot)
    let (useCache, st0) ← loadObsAuditState qEnv qInitMods qCSimp
    let mut (verifiedObs, st) : Std.HashMap Name AttestObsKind × ObsAuditState := ({}, st0)
    for thm in thms do
      let some _ := qEnv.checked.get.find? thm
        | throwError "auditStd3PlusAttestObs: missing theorem {thm}"
      let topNonStd3 ← collectNonStd3WithPriv qEnv slotsRef s!"auditStd3PlusAttestObs ({thm})" thm
      unless topNonStd3.size ≥ minObs do
        throwError "auditStd3PlusAttestObs: {thm} need ≥{minObs} obs (imgs={imgs}), {topNonStd3}"
      if let some cap := maxObs then unless topNonStd3.size ≤ cap do
        throwError "auditStd3PlusAttestObs: {thm} >{cap} obs (imgs={imgs}), {topNonStd3.size}"
      let mut okObs : Std.HashSet Name := {}
      for ax in topNonStd3 do
        if verifiedObs[ax]?.isNone then
          let (kind, st') ← validateAttestObsAxiomCore ax allowInt allowedImgs
            qEnv qInitMods qCSimp slotsRef st
          st := st'; verifiedObs := verifiedObs.insert ax kind
        okObs := okObs.insert ax
      st ← checkPurityClosureIn qEnv qInitMods qCSimp slotsRef
        s!"auditStd3PlusAttestObs ({thm})" #[(0, thm)] (some okObs) st
    saveObsAuditState qEnv qInitMods qCSimp useCache st
/-- Audit theorem names: strictly `<= std3` + `[minObs, maxObs]` genuine pinned obs axioms. -/
public def auditStd3PlusNativeObs (thms : List Name) (minObs : Nat := 1)
    (maxObs : Option Nat := none) (allowedImgs : Option (List Name) := none) : MetaM Unit :=
  auditStd3PlusAttestObs thms minObs maxObs allowedImgs none
end
/-! ## 6. Tactic Surface (`jit_cecfd_*`) -/
public section
syntax "jit_cecfd_comb" ppSpace term:max ppSpace term:max
  ppSpace term:max ppSpace term:max (ppSpace term:max)? : tactic
syntax "jit_cecfd_seq" ppSpace term:max ppSpace term:max ppSpace term:max ppSpace term:max
  ppSpace term:max ppSpace term:max (ppSpace term:max)? : tactic
syntax "jit_cecfd_shard" ppSpace term:max ppSpace term:max ppSpace term:max (ppSpace term:max)? :
  tactic
syntax "jit_cecfd_shards" ppSpace term:max ppSpace term:max ppSpace term:max ppSpace term:max
  (ppSpace term:max)? : tactic
syntax "jit_cecfd_trim_shards" ppSpace term:max ppSpace term:max ppSpace term:max
  (ppSpace term:max)? : tactic
syntax "jit_cecfd_nonequiv" ppSpace term:max ppSpace term:max ppSpace term:max ppSpace term:max
  ppSpace term:max ppSpace term:max ppSpace term:max ppSpace term:max (ppSpace term:max)? : tactic
end
private meta def mkChunkAigers (gE cE : Lean.Expr) : Lean.Expr × Lean.Expr :=
  (mkApp2 (mkConst ``chunkLeftAiger) gE cE, mkApp2 (mkConst ``chunkRightAiger) gE cE)
private meta def mkPow2 (n : Nat) : MetaM Lean.Expr := mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit n]
private meta def mkAigerLenLt (aE p64 : Lean.Expr) : MetaM Lean.Expr :=
  mkNatLtDecide (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) aE)) p64
private meta def mkAigMLe (gE : Lean.Expr) : MetaM Lean.Expr := do
  mkNatLeDecide (← mkAdd (mkApp (mkConst ``Aig.A) gE)
    (← mkAppM ``Array.size #[mkApp (mkConst ``Aig.nodes) gE])) (mkConst ``aigerMaxM)
private meta def mkChunkBoundPrf (gE cE : Lean.Expr) : Lean.Expr :=
  mkApp3 (mkConst ``checkChunkBounds_sound) gE cE
    (mkBoolTrueRefl (mkApp2 (mkConst ``checkChunkBounds) gE cE))
elab_rules : tactic
  | `(tactic| jit_cecfd_comb $g0S $g1S $hWf0S $hWf1S $[$wS?]?) => withMainContext do
    let g0E ← Elab.Term.elabTerm g0S (some (mkConst ``AigerSeq))
    let g1E ← Elab.Term.elabTerm g1S (some (mkConst ``AigerSeq))
    let (hWf0, hWf1) := (← Elab.Term.elabTerm hWf0S none, ← Elab.Term.elabTerm hWf1S none)
    let workCap ← parseOptWorkCap wS? cecFdWorkCapKitten
    let packSbE := mkApp2 (mkConst ``encodeFdPairPackCombAigerSized) g0E g1E
    let (_, hPost) ← runExecCecFdSingle workCap (← evalSizedBytesK packSbE) ByteArray.empty 20
    let (sb0, sb1, outsE) ← destructCecFdPost hPost
    let hL0 := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Nat) (mkNatLit 0)
    let (p32, p64) := (← mkPow2 32, ← mkPow2 64)
    let hO0 ← mkNatLtDecide (mkApp (mkConst ``AigerSeq.O) g0E) p32
    let hO1 ← mkNatLtDecide (mkApp (mkConst ``AigerSeq.O) g1E) p32
    let (h0, h1) := (← mkAigerLenLt g0E p64, ← mkAigerLenLt g1E p64)
    let hsb0 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) sb0 packSbE
    let full := mkAppN (mkConst ``evalComb_eq_of_aigerCecFdPost)
      #[g0E, g1E, sb0, sb1, outsE, hWf0, hWf1, hL0, hL0, hO0, hO1, h0, h1, hsb0, hPost]
    (← getMainGoal).assign (← mkAppM ``And.right #[← mkAppM ``And.right #[full]])
  | `(tactic| jit_cecfd_seq $g0S $g1S $rmS $hWf0S $hWf1S $hRmS $[$wS?]?) => withMainContext do
    let g0E ← Elab.Term.elabTerm g0S (some (mkConst ``AigerSeq))
    let g1E ← Elab.Term.elabTerm g1S (some (mkConst ``AigerSeq))
    let rmE ← Elab.Term.elabTerm rmS (some (mkConst ``RMap))
    let hWf0 ← Elab.Term.elabTerm hWf0S none; let hWf1 ← Elab.Term.elabTerm hWf1S none
    let hRm ← Elab.Term.elabTerm hRmS none; let workCap ← parseOptWorkCap wS? cecFdWorkCapKitten
    let packSbE := mkApp3 (mkConst ``encodeFdPairPackAigerSized) g0E g1E rmE
    let (_, hPost) ← runExecCecFdSingle workCap (← evalSizedBytesK packSbE) ByteArray.empty 20
    let (sb0, sb1, outsE) ← destructCecFdPost hPost; let (p32, p64) := (← mkPow2 32, ← mkPow2 64)
    let hO0 ← mkNatLtDecide (mkApp (mkConst ``AigerSeq.O) g0E) p32
    let hO1 ← mkNatLtDecide (mkApp (mkConst ``AigerSeq.O) g1E) p32
    let hNP ← mkNatLtDecide (← mkAppM ``List.length #[mkApp (mkConst ``RMap.piConsts) rmE]) p32
    let (h0, h1) := (← mkAigerLenLt g0E p64, ← mkAigerLenLt g1E p64)
    let h2 ← mkNatLtDecide (← mkAppM ``List.length #[mkApp (mkConst ``encodeRMapFull) rmE]) p64
    let hsb0 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) sb0 packSbE
    let fdRes := mkAppN (mkConst ``seqTraceEquiv_of_aigerCecFdPost)
      #[g0E, g1E, rmE, sb0, sb1, outsE, hWf0, hWf1, hRm, hO0, hO1, hNP, h0, h1, h2, hsb0, hPost]
    let target ← instantiateMVars (← getMainTarget)
    let exIn ← mkAppM ``And.right #[← mkAppM ``And.right #[fdRes]]
    let hInTy ← mkEq (mkApp (mkConst ``AigerSeq.I) g1E) (mkApp (mkConst ``AigerSeq.I) g0E)
    let hOutTy ← mkEq (mkApp (mkConst ``AigerSeq.O) g1E) (mkApp (mkConst ``AigerSeq.O) g0E)
    let body ← withLocalDeclD `hIn hInTy fun hInF => do
      let exOutTy ← mkAppM ``Exists #[← withLocalDeclD `hOut hOutTy fun hOutF =>
        mkLambdaFVars #[hOutF] target]
      withLocalDeclD `hex exOutTy fun hexF => do
        let inner ← withLocalDeclD `hOut hOutTy fun hOutF =>
          withLocalDeclD `hTe target fun hTeF => mkLambdaFVars #[hOutF, hTeF] hTeF
        mkLambdaFVars #[hInF, hexF] (← mkAppM ``Exists.elim #[hexF, inner])
    (← getMainGoal).assign (← mkAppM ``Exists.elim #[exIn, body])
  | `(tactic| jit_cecfd_shard $gS $chunkS $hWfS $[$wS?]?) => withMainContext do
    let gE ← Elab.Term.elabTerm gS (some (mkConst ``Aig))
    let pairTy ← mkAppM ``Prod #[mkConst ``UInt32, mkConst ``UInt32]
    let chunkE ← Elab.Term.elabTerm chunkS (some (mkApp (mkConst ``List [.zero]) pairTy))
    let hWf ← Elab.Term.elabTerm hWfS none; let workCap ← parseOptWorkCap wS? cecFdWorkCapKitten
    let (leftE, rightE) := mkChunkAigers gE chunkE
    let packSbE := mkApp2 (mkConst ``encodeFdPairPackCombAigerSized) leftE rightE
    let (_, hPost) ← runExecCecFdSingle workCap (← evalSizedBytesK packSbE) ByteArray.empty 20
    let (sb0, sb1, outsE) ← destructCecFdPost hPost; let (p32, p64) := (← mkPow2 32, ← mkPow2 64)
    let hM ← mkAigMLe gE; let hO ← mkNatLtDecide (← mkAppM ``List.length #[chunkE]) p32
    let (h0, h1) := (← mkAigerLenLt leftE p64, ← mkAigerLenLt rightE p64)
    let hsb0 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) sb0 packSbE
    (← getMainGoal).assign <| mkAppN (mkConst ``miterEquiv_of_chunkCecFdPost)
      #[gE, chunkE, sb0, sb1, outsE, hWf, hM, hO, mkChunkBoundPrf gE chunkE, h0, h1, hsb0, hPost]
  | `(tactic| jit_cecfd_shards $gS $outsS $chunksS $hWfS $[$wS?]?) => withMainContext do
    let gE ← Elab.Term.elabTerm gS (some (mkConst ``Aig))
    let pairTy ← mkAppM ``Prod #[mkConst ``UInt32, mkConst ``UInt32]
    let listPairTy := mkApp (mkConst ``List [.zero]) pairTy
    let outsE ← Elab.Term.elabTerm outsS (some listPairTy)
    let chunksE ← Elab.Term.elabTerm chunksS (some (mkApp (mkConst ``List [.zero]) listPairTy))
    let hWf ← Elab.Term.elabTerm hWfS none; let workCap ← parseOptWorkCap wS? cecFdWorkCapKitten
    let chunkExprs ← unpackListExpr chunksE
    if chunkExprs.isEmpty then throwError "jit_cecfd_shards: empty chunk list"
    let mut (packExprs, batchBytes) :
        Array (Lean.Expr × Lean.Expr × Lean.Expr) × Array (ByteArray × ByteArray) :=
      (Array.mkEmpty chunkExprs.size, Array.mkEmpty chunkExprs.size)
    for cE in chunkExprs do
      let (lE, rE) := mkChunkAigers gE cE
      let pE := mkApp2 (mkConst ``encodeFdPairPackCombAigerSized) lE rE
      packExprs := packExprs.push (lE, rE, pE)
      batchBytes := batchBytes.push (← evalSizedBytesK pE, ByteArray.empty)
    let results ← runExecBatchCecFd workCap batchBytes (Array.replicate chunkExprs.size 20)
    let (p32, p64) := (← mkPow2 32, ← mkPow2 64); let hM ← mkAigMLe gE
    let mut shardPrfs : Array Lean.Expr := Array.mkEmpty chunkExprs.size
    for i in [0:chunkExprs.size] do
      let (cE, (lE, rE, pE), (_, hPost)) := (chunkExprs[i]!, packExprs[i]!, results[i]!)
      let (sb0, sb1, oE) ← destructCecFdPost hPost
      let hO ← mkNatLtDecide (← mkAppM ``List.length #[cE]) p32
      let (h0, h1) := (← mkAigerLenLt lE p64, ← mkAigerLenLt rE p64)
      let hsb0 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) sb0 pE
      shardPrfs := shardPrfs.push <| mkAppN (mkConst ``miterEquiv_of_chunkCecFdPost)
        #[gE, cE, sb0, sb1, oE, hWf, hM, hO, mkChunkBoundPrf gE cE, h0, h1, hsb0, hPost]
    let hAllShards ← Tier1.PostKit.buildListForallMem listPairTy chunkExprs shardPrfs
      (fun xF => pure (mkApp (mkConst ``MiterEquiv) (mkApp2 (mkConst ``CecMiter.mk) gE xF))) chunksE
    let hCov := mkBoolTrueRefl (mkApp2 (mkConst ``checkChunksCover) outsE chunksE)
    (← getMainGoal).assign <| mkAppN (mkConst ``miterEquiv_of_chunks_checked)
      #[gE, outsE, chunksE, hCov, hAllShards]
  | `(tactic| jit_cecfd_nonequiv $g0S $g1S $rmS $hintsS $hWf0S $hWf1S $hRmS $hProbS $[$wS?]?) =>
      withMainContext do
    let g0E ← Elab.Term.elabTerm g0S (some (mkConst ``AigerSeq))
    let g1E ← Elab.Term.elabTerm g1S (some (mkConst ``AigerSeq))
    let rmE ← Elab.Term.elabTerm rmS (some (mkConst ``RMap))
    let hintsE ← Elab.Term.elabTerm hintsS (some (mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)))
    let hWf0 ← Elab.Term.elabTerm hWf0S none; let hWf1 ← Elab.Term.elabTerm hWf1S none
    let hRm ← Elab.Term.elabTerm hRmS none; let hProb ← Elab.Term.elabTerm hProbS none
    let_expr Eq _ _ rhs := (← whnfR (← inferType hProb)).consumeMData
      | throwError "jit_cecfd_nonequiv: expected buildStepMiterProb equality"
    let_expr Option.some _ pE := rhs.consumeMData
      | throwError "jit_cecfd_nonequiv: expected `some p`"
    let workCap ← parseOptWorkCap wS? cecFdWorkCapKitten
    let packSbE := mkApp3 (mkConst ``encodeFdPairPackAigerSized) g0E g1E rmE
    let packBA ← evalSizedBytesK packSbE
    let hintsBA ← evalSizedBytesK (mkApp (mkConst ``SizedBytes.ofList) hintsE)
    let (_, hPost) ← runExecCecFdSingle workCap packBA hintsBA 10
    let (sb0, sb1, outsE) ← destructCecFdPost hPost; let (p32, p64) := (← mkPow2 32, ← mkPow2 64)
    let hO0 ← mkNatLtDecide (mkApp (mkConst ``AigerSeq.O) g0E) p32
    let hO1 ← mkNatLtDecide (mkApp (mkConst ``AigerSeq.O) g1E) p32
    let hNP ← mkNatLtDecide (← mkAppM ``List.length #[mkApp (mkConst ``RMap.piConsts) rmE]) p32
    let (h0, h1) := (← mkAigerLenLt g0E p64, ← mkAigerLenLt g1E p64)
    let h2 ← mkNatLtDecide (← mkAppM ``List.length #[mkApp (mkConst ``encodeRMapFull) rmE]) p64
    let hsb0 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) sb0 packSbE
    (← getMainGoal).assign <| mkAppN (mkConst ``miterNonEquiv_of_aigerCecFdPost)
      #[g0E, g1E, rmE, pE, sb0, sb1, outsE, hWf0, hWf1, hRm, hProb, hO0, hO1, hNP, h0, h1, h2,
        hsb0, hPost]
  | `(tactic| jit_cecfd_trim_shards $pS $shardsS $hOrigWfS $[$wS?]?) => withMainContext do
    let pE ← Elab.Term.elabTerm pS (some (mkConst ``CecProb))
    let natListTy := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
    let shardElemTy ← mkAppM ``Prod #[mkConst ``CecProb, ← mkAppM ``Prod #[natListTy, natListTy]]
    let shardsE ← Elab.Term.elabTerm shardsS (some (mkApp (mkConst ``List [.zero]) shardElemTy))
    let hOrigWf ← Elab.Term.elabTerm hOrigWfS none
    let workCap ← parseOptWorkCap wS? cecFdWorkCapKitten
    let shardExprs ← unpackListExpr shardsE; let nSh := shardExprs.size
    if nSh == 0 then throwError "jit_cecfd_trim_shards: empty shard list"
    let mut (subInfo, batchBytes) := (Array.mkEmpty nSh, Array.mkEmpty nSh)
    for sE in shardExprs do
      let sp ← mkAppM ``Prod.fst #[sE]
      let (gS, oS) := (mkApp (mkConst ``CecProb.orig) sp, mkApp (mkConst ``CecProb.outs) sp)
      let (lE, rE) := mkChunkAigers gS oS
      let packE := mkApp2 (mkConst ``encodeFdPairPackCombAigerSized) lE rE
      subInfo := subInfo.push (gS, oS, lE, rE, packE)
      batchBytes := batchBytes.push (← evalSizedBytesK packE, ByteArray.empty)
    let results ← runExecBatchCecFd workCap batchBytes (Array.replicate nSh 20)
    let (p32, p64) := (← mkPow2 32, ← mkPow2 64)
    let mut (shardPrfs, trimPrfs) := (Array.mkEmpty nSh, Array.mkEmpty nSh)
    let (pOrigE, pOutsE) := (mkApp (mkConst ``CecProb.orig) pE, mkApp (mkConst ``CecProb.outs) pE)
    let mkTrimChk (sE : Lean.Expr) : MetaM Lean.Expr := do
      let (subProbE, sndE) := (← mkAppM ``Prod.fst #[sE], ← mkAppM ``Prod.snd #[sE])
      let (origIdxE, outIdxsE) := (← mkAppM ``Prod.fst #[sndE], ← mkAppM ``Prod.snd #[sndE])
      return mkAppN (mkConst ``checkTrimWitness) #[pOrigE, pOutsE, subProbE, origIdxE, outIdxsE]
    for i in [0:nSh] do
      let (sE, (gS, oS, lE, rE, packE), (_, hPost)) := (shardExprs[i]!, subInfo[i]!, results[i]!)
      let (sb0, sb1, oE) ← destructCecFdPost hPost
      let hSubWf := mkApp2 (mkConst ``aigWf_of_checkAigWf) gS
        (mkBoolTrueRefl (mkApp (mkConst ``checkAigWf) gS))
      let hM ← mkAigMLe gS; let hO ← mkNatLtDecide (← mkAppM ``List.length #[oS]) p32
      let (h0, h1) := (← mkAigerLenLt lE p64, ← mkAigerLenLt rE p64)
      let hsb0 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) sb0 packE
      shardPrfs := shardPrfs.push <| mkAppN (mkConst ``miterEquiv_of_chunkCecFdPost)
        #[gS, oS, sb0, sb1, oE, hSubWf, hM, hO, mkChunkBoundPrf gS oS, h0, h1, hsb0, hPost]
      trimPrfs := trimPrfs.push (mkBoolTrueRefl (← mkTrimChk sE))
    let hTrimAll ← Tier1.PostKit.buildListForallMem shardElemTy shardExprs trimPrfs
      (fun sF => do mkEq (← mkTrimChk sF) (mkConst ``Bool.true)) shardsE
    let mkM := mkConst ``CecProb.toMiter; let mE := mkApp mkM pE
    let hMiterAll ← Tier1.PostKit.buildListForallMem shardElemTy shardExprs shardPrfs (fun sF => do
      return mkApp (mkConst ``MiterEquiv) (mkApp mkM (← mkAppM ``Prod.fst #[sF]))) shardsE
    let outIdxsLam ← withLocalDeclD `s shardElemTy fun sF => do
      mkLambdaFVars #[sF] (← mkAppM ``Prod.snd #[← mkAppM ``Prod.snd #[sF]])
    let mappedIdxs ← mkAppM ``List.map #[outIdxsLam, shardsE]
    let hCov := mkBoolTrueRefl <| mkApp2 (mkConst ``checkMaskCover)
      (← mkAppM ``List.length #[mkApp (mkConst ``CecMiter.outs) mE]) mappedIdxs
    (← getMainGoal).assign <| mkAppN (mkConst ``MiterEquiv.of_trim_cover)
      #[mE, hOrigWf, shardsE, hCov, hTrimAll, hMiterAll]
end JitCecCore
