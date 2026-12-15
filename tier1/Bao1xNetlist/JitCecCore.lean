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
over the pure `<= std3` Tier-0 theorem core
[`LeanQbe.T.Examples.Quartz.Bao1x.Netlist.CecCore`](../../LeanQbe/T/Examples/Quartz/Bao1x/Netlist/CecCore.lean).
-/

set_option autoImplicit false

namespace JitCecCore

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic
open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.ShardCover
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Native.CecFrontDoorProc
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Cec.Netlist.SeqBridge
open CecCore

public section

export CecCore (
  encodeFdPairPackSized encodeFdPairPackAigerSized encodeFdPairPackCombAigerSized
  chunkLeftAiger chunkRightAiger checkChunksCover checkChunkBounds
  elabNetStep aigerNetStep RMapMatchesPerm idPermRMap trimProbCoi
  encodeFdPairPackSized_valid toList_encodeFdPairPackSized
  toList_encodeFdPairPackAigerSized toList_encodeFdPairPackCombAigerSized
  encodeAigerSeq_len_eq chunkLeftAiger_wf chunkRightAiger_wf
  miterEquiv_of_chunkEvalComb miterEquiv_of_chunkCecFdPost
  checkChunkBounds_sound checkChunksCover_sound
  miterEquiv_of_chunks_checked miterEquiv_of_coi_shards
  evalComb_eq_of_aigerCecFdPost seqTraceEquiv_of_aigerCecFdPost
  miterNonEquiv_of_aigerCecFdPost quartzComb_eq_elabNetlist_of_cecFdPost
  quartzSeq_traceEquiv_elabNetlist_of_miterEquiv
  quartzSeq_traceEquiv_elabNetlist_unmasked_of_miterEquiv
  quartzSeq_traceEquiv_elabNetlist_of_cecFdPost
  singleStepEquiv_aiger_of_miterEquiv
  quartzSeq_bvTraceEquiv_aiger_of_miterEquiv
  quartzSeq_bvTraceEquiv_elabNetlist_of_miterEquiv
  idPermRMap_matches miterEquiv_of_combStepMiter_evalComb
  AttestedCombShardPack attestedCombShardPack_of_cecFdPost
  quartzSeq_bvTraceEquiv_elabNetlist_of_trim_cover
)

end

/-! ## 5. Reusable `runExec` / `runExecBatch` Meta Combinators & Tactics -/

meta section

/-- Kind of attested execution observation axiom minted by `LeanQbe.Attest`. -/
public inductive AttestObsKind where
  | native
  | interp
  deriving Repr, BEq, DecidableEq

/-- Evaluate a `SizedBytes`-typed Lean expression to a `ByteArray` in the kernel. -/
public def evalSizedBytesK (sbE : Lean.Expr) : MetaM ByteArray := do
  let nExpr := mkApp (mkConst ``SizedBytes.n) sbE
  match Kernel.whnf (← getEnv) {} nExpr with
  | .ok w =>
    let some n := w.consumeMData.rawNatLit?
      | throwError "bao1x_jit_cec: expected Nat literal from SizedBytes.n, got{indentExpr w}"
    return decodeByteArray n
  | .error _ => throwError "bao1x_jit_cec: kernel reduction failed on{indentExpr sbE}"

/-- Evaluate a `Nat`-typed Lean expression in the kernel. -/
public def evalNatK (e : Lean.Expr) : MetaM Nat := do
  if let some n := e.consumeMData.rawNatLit? then return n
  match Kernel.whnf (← getEnv) {} e with
  | .ok w =>
    let some n := w.consumeMData.rawNatLit?
      | throwError "bao1x_jit_cec: expected Nat literal, got{indentExpr w}"
    return n
  | .error _ => throwError "bao1x_jit_cec: kernel reduction failed on{indentExpr e}"

/-- Build an `O(N)` `ByteArray` `FDP1` pack directly from in-memory `(g0, g1, rm)` (for fast
live-silicon `runExecBatch` dispatch without kernel `List UInt8` encoding). -/
public def fastEncodeFdPairPackBA (g0 g1 : AigerSeq) (rm : RMap) : ByteArray :=
  let a0 := fastEncodeAigerSeqBA g0
  let a1 := fastEncodeAigerSeqBA g1
  let rmBA := if rm.entries.isEmpty && rm.piConsts.isEmpty then ByteArray.empty
              else fastEncodeRMapBA rm
  SeqBridge.fastEncodeFdPairPackBA a0 a1 rmBA

/-- Extract `(sb0, sb1, outsE)` from a `cecFdPost (sizedInputs #[sb0, sb1]) ⟨rc, outsE⟩` proof. -/
public def destructCecFdPost (hPost : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let parts ← Tier1.PostKit.destructNativePost hPost 2
  return (parts.inSbs[0]!, parts.inSbs[1]!, parts.outsE)

/-- Run a parallel batch of `(FDP1 pack, hints)` checks through `LeanQbe.Attest.runExecBatch`
over `cecFdProc workCap`, asserting every call achieves `expectedRcs[i]` via native execution. -/
public def runExecBatchCecFd (workCap : Nat) (batch : Array (ByteArray × ByteArray))
    (expectedRcs : Array UInt64) (cfg : ExecConfig := {}) :
    MetaM (Array (ExecResult × Lean.Expr)) := do
  let procE := mkApp (mkConst ``cecFdProc) (mkNatLit workCap)
  let rawBatch := batch.map fun (pack, hints) => #[pack, hints]
  let outs ← LeanQbe.Attest.runExecBatch procE rawBatch cfg
  for i in [0:outs.size] do
    let (res, _) := outs[i]!
    let want := expectedRcs.getD i 20
    unless res.rc == want do
      throwError "bao1x_jit_cec: batch shard #{i} returned rc={res.rc}, expected rc={want}"
  return outs

/-- Run a single `(FDP1 pack, hints)` check through `LeanQbe.Attest.runExec` over `cecFdProc`. -/
public def runExecCecFdSingle (workCap : Nat) (packBA hintsBA : ByteArray)
    (wantRc : UInt64 := 20) (cfg : ExecConfig := {}) : MetaM (ExecResult × Lean.Expr) := do
  let res ← runExecBatchCecFd workCap #[(packBA, hintsBA)] #[wantRc] cfg
  return res[0]!

private def mkBoolTrueRefl (e : Lean.Expr) : Lean.Expr :=
  Tier1.PostKit.mkDefEqRefl (mkConst ``Bool) e (mkConst ``Bool.true)

private def mkNatLtDecide (lhs rhs : Lean.Expr) : MetaM Lean.Expr := do
  mkDecideProof (← mkLt lhs rhs)

private def mkNatLeDecide (lhs rhs : Lean.Expr) : MetaM Lean.Expr := do
  mkDecideProof (← mkLe lhs rhs)

private def parseOptWorkCap (stx? : Option Syntax) (defaultCap : Nat) : TacticM Nat := do
  match stx? with
  | some stx => evalNatK (← Elab.Term.elabTerm stx (some (mkConst ``Nat)))
  | none => return defaultCap

/-- Unpack a concrete `List α` expression into an `Array Lean.Expr` of its elements. -/
public partial def unpackListExpr (e : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let w ← whnf e
  match w.consumeMData.getAppFnArgs with
  | (``List.nil, _) => return #[]
  | (``List.cons, #[_, hd, tl]) => return #[hd] ++ (← unpackListExpr tl)
  | _ => throwError "bao1x_jit_cec: expected concrete list, got{indentExpr w}"

private def obsTier0ExactRoots : Array String := #[
  "LeanQbe", "LeanQbeAmd64", "LeanQbeArm64", "LeanQbeBootstrap0",
  "LeanQbeBedrock2", "LeanQbeXed", "LeanQbeTest", "LeanQbeBootstrap0Test",
  "Claims", "Kraken", "KrakenAArch64", "KrakenRISCV",
  "KrakenRunnerX64", "KrakenRunnerAArch64", "KrakenRunnerRISCV",
  "Att2Intel", "Bedrock2C", "scripts"
]

private def isTier0ObsModule (mod : Name) : Bool :=
  match mod.getRoot with
  | .str .anonymous rawRoot =>
    let s1 := if rawRoot.startsWith "«" then (rawRoot.drop 1).toString else rawRoot
    let rootStr := if s1.endsWith "»" then (s1.dropEnd 1).toString else s1
    obsTier0ExactRoots.contains rootStr ||
      rootStr.startsWith "LeanQbeClaims" || rootStr.startsWith "Main"
  | _ => false

private def obsPrivModOf? (c : Name) : Option Name :=
  match Lean.privatePrefix? c with
  | some (.num p 0) => go p
  | _ => none
where
  go : Name → Option Name
    | .str p s =>
      if p == Lean.privateHeader then some (.str .anonymous s) else (go p).map (.str · s)
    | _ => none

private def obsModName? (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).bind (env.header.moduleNames[·.toNat]?)

private def isTier0ObsAxiom (qEnv : Environment) (ax : Name) : Bool :=
  let userNm := Lean.privateToUserName ax
  isTier0ObsModule ax ||
    (obsPrivModOf? ax).any isTier0ObsModule ||
    (obsModName? qEnv ax).any isTier0ObsModule ||
    (userNm.getPrefix.getPrefix != Name.anonymous && isTier0ObsModule userNm)

private def isObsDigitsSuffix (rest : String) : Bool :=
  if rest.isEmpty then true
  else if !rest.startsWith "_" then false
  else
    let segs := (rest.drop 1).toString.splitOn "_"
    !segs.isEmpty && segs.all fun seg => !seg.isEmpty && seg.all Char.isDigit

/-- Classify an auxiliary axiom name against `LeanQbe.Attest`'s pinned observation naming
(`_native_obs[_<digits>]` or `_interp_obs[_<digits>]`; rejects `_native_obs_unpinned` and any
forged prefix/suffix). -/
public def classifyAttestObsName? (ax : Name) : Option AttestObsKind :=
  if (ax.toString.splitOn "_native_obs_unpinned").length > 1 then none
  else
    match ax with
    | .str _ leaf =>
      if leaf.startsWith "_native_obs" &&
          isObsDigitsSuffix (leaf.drop "_native_obs".length).toString then
        some .native
      else if leaf.startsWith "_interp_obs" &&
          isObsDigitsSuffix (leaf.drop "_interp_obs".length).toString then
        some .interp
      else none
    | _ => none

private def amd64ByteSemConst : Name := `LeanQbe.T.Amd64.Native.byteSem
private def amd64ByteSemMod : Name := `LeanQbe.T.Amd64.Native.ByteSem
private def arm64ByteSemConst : Name := `LeanQbe.T.Arm64.Native.byteSem
private def arm64ByteSemMod : Name := `LeanQbe.T.Arm64.Native.ByteSem
private def codeImageReturnsConst : Name := ``LeanQbe.T.Native.CodeImage.Returns
private def nativeSpecMod : Name := `LeanQbe.T.Native.Spec
private def interpCallResultConst : Name := ``LeanQbe.T.Native.InterpCallResult
private def interpCallResultOkConst : Name := ``LeanQbe.T.Native.InterpCallResult.ok
private def nativeInterpVMMod : Name := `LeanQbe.T.Native.InterpVM
private def interpFlatNatResultConst : Name := ``LeanQbe.T.Native.interpFlatNatResult
private def nativeInterpCodecMod : Name := `LeanQbe.T.Native.InterpCodec

private def isPinnedNativeByteSem? (env : Environment) (pinE : Lean.Expr) : Option Name :=
  match pinE.consumeMData with
  | .const pinNm [] =>
    if pinNm == amd64ByteSemConst && obsModName? env pinNm == some amd64ByteSemMod then
      some amd64ByteSemMod
    else if pinNm == arm64ByteSemConst && obsModName? env pinNm == some arm64ByteSemMod then
      some arm64ByteSemMod
    else
      none
  | _ => none

private def modTransitivelyImports (env : Environment) (src target : Name) : Bool := Id.run do
  if src == target then return (env.getModuleIdx? src).isSome
  let mut visited : Std.HashSet Name := {}
  let mut stk : Array Name := #[src]
  while !stk.isEmpty do
    let m := stk.back!
    stk := stk.pop
    if visited.contains m then continue
    visited := visited.insert m
    let some idx := env.getModuleIdx? m | continue
    let some md := env.header.moduleData[idx]? | continue
    for imp in md.imports do
      if !imp.isMeta then
        if imp.module == target then return true
        if !visited.contains imp.module then
          stk := stk.push imp.module
  return false

private def isKernelStringLit (env : Environment) (fnE : Lean.Expr) : Bool :=
  match fnE.consumeMData with
  | .lit (.strVal _) => true
  | e =>
    match Kernel.whnf env {} e with
    | .ok v => (v.consumeMData matches .lit (.strVal _))
    | .error _ => false

private def extractNativeImgNames (imgE : Lean.Expr) : List Name :=
  let e := imgE.consumeMData
  match e with
  | .proj ``LeanQbe.T.Native.Realization 0 rE =>
    match rE.consumeMData.getAppFn.consumeMData.constName? with
    | some rNm => [rNm]
    | none => []
  | _ =>
    match e.getAppFn.consumeMData.constName?, e.getAppArgs with
    | some ``LeanQbe.T.Native.Realization.image, #[_, uE, rE] =>
      let rNm? := rE.consumeMData.getAppFn.consumeMData.constName?
      let uNm? := uE.consumeMData.getAppFn.consumeMData.constName?
      [rNm?, uNm?].filterMap id
    | some c, _ => [c]
    | none, _ => []

private def extractInterpImgNames (flatNatE : Lean.Expr) : List Name :=
  let e := flatNatE.consumeMData
  match e with
  | .proj ``LeanQbe.T.Native.InterpRealization 0 irE =>
    match irE.consumeMData.getAppFn.consumeMData.constName? with
    | some irNm => [irNm]
    | none => []
  | _ =>
    match e.getAppFn.consumeMData.constName?, e.getAppArgs with
    | some ``LeanQbe.T.Native.InterpRealization.flatNat, #[uE, irE] =>
      let irNm? := irE.consumeMData.getAppFn.consumeMData.constName?
      let uNm? := uE.consumeMData.getAppFn.consumeMData.constName?
      [irNm?, uNm?].filterMap id
    | some c, _ => [c]
    | none, _ => []

private def checkObsTypeShape (axEnv : Environment) (kind : AttestObsKind) (ax : Name)
    (ty : Lean.Expr) (allowedImgs : Option (List Name))
    (privMod? : Option Name := none) : Except String Unit := do
  let tyClean := ty.consumeMData
  let head := tyClean.getAppFn.consumeMData
  let args := tyClean.getAppArgs
  match kind with
  | .native =>
    let shapeOk := head == Lean.Expr.const codeImageReturnsConst [] &&
      obsModName? axEnv codeImageReturnsConst == some nativeSpecMod && args.size == 6
    unless shapeOk do
      .error s!"forged/malformed _native_obs type in {ax}: expected CodeImage.Returns"
    let some pinMod := isPinnedNativeByteSem? axEnv args[1]!
      | .error s!"unpinned or spoofed byteSem in {ax}"
    if let some pm := privMod? then
      unless modTransitivelyImports axEnv pm pinMod &&
          modTransitivelyImports axEnv pm nativeSpecMod do
        .error s!"module {pm} of {ax} does not transitively import canonical {pinMod}"
    unless isKernelStringLit axEnv args[2]! do
      .error s!"non-literal entry symbol in _native_obs {ax}"
    if let some allowed := allowedImgs then
      let imgNames := extractNativeImgNames args[0]!
      unless imgNames.any allowed.contains do
        .error s!"disallowed image {imgNames} in _native_obs {ax} (allowed: {allowed})"
  | .interp =>
    let eqHeadOk := match head with
      | .const ``Eq [u] => u.normalize == Level.one
      | _ => false
    unless eqHeadOk && args.size == 3 do
      .error s!"forged/malformed _interp_obs type in {ax}: expected Eq at Level 1"
    let eqTyE := args[0]!.consumeMData
    let lhsE := args[1]!.consumeMData
    let rhsE := args[2]!.consumeMData
    let (lhsHead, lhsArgs) := (lhsE.getAppFn.consumeMData, lhsE.getAppArgs)
    let (rhsHead, rhsArgs) := (rhsE.getAppFn.consumeMData, rhsE.getAppArgs)
    let interpShapeOk :=
      eqTyE == Lean.Expr.const interpCallResultConst [] &&
      obsModName? axEnv interpCallResultConst == some nativeInterpVMMod &&
      lhsHead == Lean.Expr.const interpFlatNatResultConst [] &&
      obsModName? axEnv interpFlatNatResultConst == some nativeInterpCodecMod &&
      lhsArgs.size == 5 &&
      rhsHead == Lean.Expr.const interpCallResultOkConst [] &&
      obsModName? axEnv interpCallResultOkConst == some nativeInterpVMMod &&
      rhsArgs.size == 1
    unless interpShapeOk do
      .error s!"forged/malformed _interp_obs equation in {ax}"
    if let some pm := privMod? then
      unless modTransitivelyImports axEnv pm nativeInterpVMMod &&
          modTransitivelyImports axEnv pm nativeInterpCodecMod do
        .error s!"module {pm} of {ax} does not transitively import canonical InterpVM/InterpCodec"
    unless isKernelStringLit axEnv lhsArgs[1]! do
      .error s!"non-literal entry symbol in _interp_obs {ax}"
    if let some allowed := allowedImgs then
      let imgNames := extractInterpImgNames lhsArgs[0]!
      unless imgNames.any allowed.contains do
        .error s!"disallowed interp image {imgNames} in _interp_obs {ax} (want: {allowed})"

private def collectInitMods (env : Environment) : Std.HashSet Name := Id.run do
  let mut s : Std.HashSet Name := {}
  let mut q : Array Name := if (env.getModuleIdx? `Init).isSome then #[`Init] else #[]
  while !q.isEmpty do
    let m := q.back!
    q := q.pop
    if s.contains m then continue
    s := s.insert m
    if let some d := (env.getModuleIdx? m).bind (env.header.moduleData[·]?) then
      for imp in d.imports do
        if !s.contains imp.module then q := q.push imp.module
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
  | 0, e => some e
  | k + 1, .lam _ _ b _ => peelNLams k b
  | _, _ => none

private def isTrustedCtorIdxImpl (env : Environment) (c imp : Name) (ci : ConstantInfo) :
    Bool := Id.run do
  let (.str ind "ctorIdx", .defnInfo cv) := (c, ci) | return false
  let (some (.inductInfo iv), some (.defnInfo iv2)) := (env.find? ind, env.find? imp) | return false
  let (gM, lp, mI, p, n, k) := (env.getModuleIdxFor?, iv.levelParams, env.getModuleIdxFor? ind,
    iv.numParams, iv.numIndices, iv.numCtors)
  let ar := p + n + 1
  let some cB := peelNLams ar cv.value | return false
  let some (.app (.app (.const tf [_]) indTy) (.bvar 0)) := peelNLams ar iv2.value | return false
  let as := cB.getAppArgs
  imp == Name.str c "_impl" && !iv.isUnsafe && k != 1 && cv.safety == .safe &&
    !Lean.isExtern env c && Lean.isProtected env c && Lean.isProtected env imp &&
    gM c == mI && gM imp == mI && cv.levelParams == lp &&
    cB.getAppFn == Lean.Expr.const (mkCasesOnName ind) (Level.one :: lp.map Level.param) &&
    as.size == ar + 1 + k && as[ar]! == .bvar 0 &&
    (List.range p).all (fun i => as[i]! == .bvar (n + p - i)) &&
    (List.range n).all (fun j => as[p + 1 + j]! == .bvar (n - j)) &&
    (List.range k).all (fun i =>
      (iv.ctors[i]?.bind env.find?).any fun
        | .ctorInfo v => peelNLams v.numFields as[ar + 1 + i]! == some (.lit (.natVal i))
        | _ => false) &&
    !Lean.isExtern env imp && (Lean.Compiler.getImplementedBy? env imp).isNone &&
    iv2.levelParams == lp && iv2.type == cv.type &&
    iv2.safety == .unsafe && iv2.hints == .opaque &&
    tf == ``getObjTagNat && indTy.getAppFn.constName? == some ind

private def isTrustedInitImpl (initMods : Std.HashSet Name) (env : Environment) (c imp : Name)
    (ci : ConstantInfo) : Bool :=
  !ci.isUnsafe && !isOpEnv env c ci && !LeanQbe.T.Native.Std3Guard.isImpureInitDecl c &&
    isInitMod initMods env c && go 32 imp (({} : Std.HashSet Name).insert c)
where
  go : Nat → Name → Std.HashSet Name → Bool
    | 0, _, _ => false
    | k + 1, cur, seen =>
      !seen.contains cur && isInitMod initMods env cur &&
        (Lean.Compiler.isUnsafeRecName? cur).isNone &&
        !LeanQbe.T.Native.Std3Guard.isImpureInitDecl cur &&
        match env.find? cur with
        | none => false
        | some curCi =>
          (!isOpEnv env cur curCi || isTrustedOpaqueEnv initMods env false cur curCi) &&
          match Lean.Compiler.getImplementedBy? env cur with
          | some nxt => go k nxt (seen.insert cur)
          | none => true

private def isAllowedImplBy (initMods : Std.HashSet Name) (env : Environment) (c imp : Name)
    (ci : ConstantInfo) : Bool :=
  isTrustedInitImpl initMods env c imp ci ||
  isTrustedCtorIdxImpl env c imp ci ||
  (!ci.isUnsafe && !isOpEnv env c ci && !Lean.isExtern env c && !Lean.isExtern env imp &&
    (Lean.Compiler.getImplementedBy? env imp).isNone &&
    match LeanQbe.T.Native.Std3Guard.classifySpecialImpl initMods.contains
        (obsModName? env) c imp, env.find? imp with
    | 1, _ => true
    | 2, some impCi => isTrustedOpaqueEnv initMods env true imp impCi
    | 3, some (.defnInfo v) => v.levelParams == ci.levelParams && v.type == ci.type
    | _, _ => false)

private def isGenuineUnsafeRec (env : Environment) (c : Name) (ci : ConstantInfo) :
    Option DefinitionVal :=
  match ci, env.find? (c ++ `_unsafe_rec) with
  | .defnInfo cv, some (.defnInfo urv) =>
    let ur := c ++ `_unsafe_rec
    let ok :=
      cv.safety == .safe &&
      !Lean.isNoncomputable env c &&
      Lean.Meta.recExt.isTagged env c &&
      urv.safety == .partial &&
      urv.hints == .opaque &&
      urv.levelParams == cv.levelParams &&
      urv.type == cv.type &&
      obsModName? env ur == obsModName? env c &&
      !Lean.isExtern env ur &&
      (Lean.Compiler.getImplementedBy? env ur).isNone &&
      !Lean.isMarkedMeta env ur &&
      !env.contains (ur ++ `_unsafe_rec) &&
      urv.all.contains ur &&
      urv.all.all (fun u =>
        match u with
        | .str b "_unsafe_rec" =>
          cv.all.contains b &&
            obsModName? env u == obsModName? env c &&
            Lean.Meta.recExt.isTagged env b &&
            match env.find? b with
            | some (.defnInfo bv) => bv.safety == .safe && !Lean.isNoncomputable env b
            | _ => false
        | _ => false) &&
      (urv.value.find? fun e => match e with
        | .const d _ => urv.all.contains d
        | _ => false).isSome
    if ok then some urv else none
  | _, _ => none

private abbrev AuditCSimpMap := Std.HashMap Name (Array Lean.Compiler.CSimp.Entry)

private def pushCSimpEntry (m : AuditCSimpMap) (e : Lean.Compiler.CSimp.Entry) : AuditCSimpMap :=
  let a := m[e.fromDeclName]?.getD #[]
  if a.any (·.thmName == e.thmName) then m else m.insert e.fromDeclName (a.push e)

private def collectModCSimp (env : Environment) : AuditCSimpMap := Id.run do
  let mut out : AuditCSimpMap := {}
  let n := env.header.moduleNames.size
  for i in [0:n] do
    for ent in Lean.Compiler.CSimp.ext.ext.getModuleEntries env i do
      out := pushCSimpEntry out (match ent with | .global x | .scoped _ x => x)
  return out

private def collectAllCSimpFrom (env : Environment) : AuditCSimpMap := Id.run do
  let mut out := collectModCSimp env
  let csExt := Lean.Compiler.CSimp.ext.ext.getState env
  for ent in csExt.newEntries do
    out := pushCSimpEntry out (match ent with | .global x | .scoped _ x => x)
  for fr in csExt.stateStack do
    for (_, e) in fr.state.map.map₂.toList do
      out := pushCSimpEntry out e
  for (_, e) in (Lean.Compiler.CSimp.ext.getState env).map.toList do
    out := pushCSimpEntry out e
  return out

private def checkKernelProp (env : Environment) (ty : Lean.Expr) : Bool :=
  match Kernel.check env {} ty with
  | .ok (.sort .zero) => true
  | .ok kty =>
    match Kernel.whnf env {} kty with
    | .ok (.sort .zero) => true
    | _ => false
  | .error _ => false

private structure PrivEnvSlot where
  id : Nat
  isTransPriv : Bool
  roots : Array Name
  env : Environment
  initMods : Std.HashSet Name
  csimpMap : AuditCSimpMap

/-- Bounded `<= 8`-slot demand-driven private `Environment` cache (`loadExts := false`),
invalidated whenever `searchPathRef` changes. Root wrapper slots (`isTransPriv = false`) load ONLY
`roots` at `.olean.private` (`level := .exported`, `importAll := true` on `roots`), shedding
unrelated `meta import`s (`JitCecCore`/`Kissat` and unused `Tier1.Host.X64` realizations). Library
dependency batches (`isTransPriv = true`) load in a single `level := .private` pass. -/
private initialize obsPrivEnvCache :
    Std.Mutex (List System.FilePath × Nat × Array PrivEnvSlot) ← Std.Mutex.new ([], 0, #[])

private initialize obsPureCache :
    Std.Mutex (List System.FilePath × Array Name × Std.HashSet (Name × Name)) ←
      Std.Mutex.new ([], #[], {})

private def canUseObsPureCache (qEnv : Environment) : Bool :=
  let csExt := Lean.Compiler.CSimp.ext.ext.getState qEnv
  let impS := Lean.Compiler.implementedByAttr.ext.getState qEnv
  let extS := Lean.externAttr.ext.getState qEnv
  let localAttrsEmpty := csExt.newEntries.isEmpty &&
    csExt.stateStack.all (·.state.map.map₂.isEmpty) &&
    impS.1.isEmpty && impS.2.isEmpty && extS.1.isEmpty && extS.2.isEmpty
  localAttrsEmpty &&
    qEnv.checked.get.constants.map₂.foldl (init := true) fun ok nm _ =>
      ok && match Lean.Compiler.isUnsafeRecName? nm with
        | some base => (qEnv.getModuleIdxFor? base).isNone
        | none => true

private def loadObsPureCache (qEnv : Environment) : IO (Bool × Std.HashSet (Name × Name)) := do
  unless canUseObsPureCache qEnv do return (false, {})
  let sp ← Lean.searchPathRef.get
  let mods := qEnv.header.moduleNames
  let cached : Std.HashSet (Name × Name) ← obsPureCache.atomically do
    let (cSp, cMods, s) ← get
    if cSp == sp && cMods == mods then return s
    set (sp, mods, ({} : Std.HashSet (Name × Name)))
    return ({} : Std.HashSet (Name × Name))
  return (true, cached)

private def saveObsPureCache (qEnv : Environment) (useCache : Bool)
    (pureSet : Std.HashSet (Name × Name)) : IO Unit := do
  unless useCache && canUseObsPureCache qEnv do return
  let sp ← Lean.searchPathRef.get
  let mods := qEnv.header.moduleNames
  obsPureCache.atomically do
    let (cSp, cMods, s0) ← get
    let base := if cSp == sp && cMods == mods then s0 else {}
    let merged := pureSet.fold (init := base) fun acc k => acc.insert k
    set (sp, mods, merged)

private def slotCoversMod (s : PrivEnvSlot) (wantTransPriv : Bool) (m : Name) : Bool :=
  if wantTransPriv then s.isTransPriv && (s.env.getModuleIdx? m).isSome
  else (s.isTransPriv && (s.env.getModuleIdx? m).isSome) || s.roots.contains m

private def slotHasAllMods (s : PrivEnvSlot) (wantTransPriv : Bool) (mods : Array Name) : Bool :=
  mods.all (slotCoversMod s wantTransPriv)

private def findCachedSlotForMod (slotsRef : IO.Ref (Array PrivEnvSlot)) (wantTransPriv : Bool)
    (m : Name) : IO (Option PrivEnvSlot) := do
  let localSlots ← slotsRef.get
  if let some s := localSlots.find? (slotCoversMod · wantTransPriv m) then
    return some s
  let s? ← obsPrivEnvCache.atomically do
    let sp ← Lean.searchPathRef.get
    let (cSp, _, slots0) ← get
    if cSp != sp then return none
    return slots0.find? (slotCoversMod · wantTransPriv m)
  if let some s := s? then
    slotsRef.modify fun ls => if ls.any (·.id == s.id) then ls else ls.push s
  return s?

private def getPrivEnvFor (qEnv : Environment) (slotsRef : IO.Ref (Array PrivEnvSlot))
    (wantTransPriv : Bool) (mods : Array Name) : IO (Except String PrivEnvSlot) := do
  if mods.isEmpty then return .error "empty module batch"
  let localSlots ← slotsRef.get
  if let some s := localSlots.find? (slotHasAllMods · wantTransPriv mods) then
    return .ok s
  let sRes ← obsPrivEnvCache.atomically do
    if (← Lean.searchPathRef.get).isEmpty then
      Lean.initSearchPath (← Lean.findSysroot)
    let sp ← Lean.searchPathRef.get
    let (cSp, gen, slots0) ← get
    let (gen, slots) := if cSp == sp then (gen, slots0) else (gen + 1, #[])
    if let some s := slots.find? (slotHasAllMods · wantTransPriv mods) then
      set (sp, gen, slots)
      return .ok s
    let rootArr := mods.foldl (init := #[]) fun acc m => if acc.contains m then acc else acc.push m
    let allIsMod := rootArr.all fun m =>
      ((qEnv.getModuleIdx? m).bind (qEnv.header.moduleData[·]?)).all (·.isModule)
    let useTransPriv := wantTransPriv || !allIsMod
    let imps := rootArr.map fun m =>
      { module := m, importAll := true, isExported := false, isMeta := false : Import }
    let lvl : Lean.OLeanLevel := if useTransPriv then .private else .exported
    let envRes : Except String Environment ←
      try
        let e ← Lean.importModules imps {} (trustLevel := 0) (loadExts := false) (level := lvl)
        pure (.ok (e.setExporting false))
      catch e => pure (.error (toString e))
    match envRes with
    | .error err =>
      set (sp, gen, slots)
      return .error err
    | .ok env =>
      let slot : PrivEnvSlot := {
        id := gen + 1
        isTransPriv := useTransPriv
        roots := rootArr
        env := env
        initMods := collectInitMods env
        csimpMap := collectModCSimp env
      }
      let slots' :=
        if slots.size < 8 then slots.push slot else (slots.extract 1 slots.size).push slot
      set (sp, gen + 1, slots')
      return .ok slot
  if let .ok s := sRes then
    slotsRef.modify fun ls => if ls.any (·.id == s.id) then ls else ls.push s
  return sRes

private def hasUnboundLevelParam (allowed : List Name) (e : Lean.Expr) : Bool :=
  e.hasLevelParam && (Lean.collectLevelParams {} e).params.any (!allowed.contains ·)

private def isImportedNonAxiomStub (env : Environment) (c : Name) (ci : ConstantInfo) : Bool :=
  ci.isAxiom && (env.getModuleIdxFor? c).isSome &&
    Lean.getOriginalConstKind? env c != some (ConstantKind.ofConstantInfo ci)

private def findSlotById (slotsRef : IO.Ref (Array PrivEnvSlot)) (slotId : Nat) :
    IO (Option PrivEnvSlot) := do
  return (← slotsRef.get).find? (·.id == slotId)

private def loadPendingSlots (qEnv : Environment) (slotsRef : IO.Ref (Array PrivEnvSlot))
    (label : String) (wantTransPriv : Bool) (pendingMods : Std.HashSet Name)
    (deferred : Array (Name × Name)) : MetaM (Array (Nat × Name)) := do
  let mut byMod : Std.HashMap Name Nat := {}
  let mut missing : Array Name := #[]
  for m in pendingMods do
    if let some s ← findCachedSlotForMod slotsRef wantTransPriv m then
      byMod := byMod.insert m s.id
    else
      missing := missing.push m
  if !missing.isEmpty then
    match ← getPrivEnvFor qEnv slotsRef wantTransPriv missing with
    | .ok s =>
      for m in missing do byMod := byMod.insert m s.id
    | .error batchErr =>
      if missing.size > 8 then
        throwError "{label}: failed to load private module batch {missing}: {batchErr}"
      for m in missing do
        match ← getPrivEnvFor qEnv slotsRef wantTransPriv #[m] with
        | .ok s => byMod := byMod.insert m s.id
        | .error err => throwError "{label}: failed to load private module {m}: {err}"
  let mut out : Array (Nat × Name) := Array.mkEmpty deferred.size
  for (m, c) in deferred do
    let some sid := byMod[m]?
      | throwError "{label}: failed to resolve private slot for {c} in {m}"
    out := out.push (sid, c)
  return out

/-- Collect all non-`std3` real axioms reachable from `root`, resolving imported module stubs
and private constants in batched private `Environment` passes (fail-closed on any unresolvable
constant/stub). -/
private def collectNonStd3WithPriv (qEnv : Environment)
    (slotsRef : IO.Ref (Array PrivEnvSlot)) (label : String)
    (root : Name) : MetaM (Array Name) := do
  let mut vis : Std.HashSet (Nat × Name) := {}
  let mut nonStd3 : Std.HashSet Name := {}
  let mut stk : Array (Nat × Name) := #[(0, root)]
  while !stk.isEmpty do
    let mut pendingH0 : Std.HashSet Name := {}
    let mut deferredH0 : Array (Name × Name) := #[]
    let mut pendingH1 : Std.HashSet Name := {}
    let mut deferredH1 : Array (Name × Name) := #[]
    while !stk.isEmpty do
      let some (slotId, c) := stk.back? | break
      stk := stk.pop
      if vis.contains (slotId, c) then continue
      vis := vis.insert (slotId, c)
      let (curEnv, curTransPriv, curRoots) ← if slotId == 0 then
        pure (qEnv, false, (#[] : Array Name))
      else
        let some s ← findSlotById slotsRef slotId
          | throwError "{label}: missing private slot {slotId} for {c}"
        pure (s.env, s.isTransPriv, s.roots)
      match curEnv.checked.get.find? c <|> curEnv.find? c with
      | none =>
        let some pm := obsPrivModOf? c
          | throwError "{label}: unknown / unresolvable constant {c} while collecting axioms"
        unless !curTransPriv && !curRoots.contains pm && (curEnv.getModuleIdx? pm).isSome do
          throwError "{label}: unknown / unresolvable constant {c} while collecting axioms"
        if (← findCachedSlotForMod slotsRef false pm).isSome then
          pendingH0 := pendingH0.insert pm
          deferredH0 := deferredH0.push (pm, c)
        else
          pendingH1 := pendingH1.insert pm
          deferredH1 := deferredH1.push (pm, c)
      | some ci =>
        if ci.isAxiom && isImportedNonAxiomStub curEnv c ci then
          let some m := obsModName? curEnv c
            | throwError "{label}: unresolved module stub {c} while collecting axioms"
          if curTransPriv || curRoots.contains m then
            throwError "{label}: unresolved module stub {c} while collecting axioms"
          if slotId == 0 && (c == root || (← findCachedSlotForMod slotsRef false m).isSome) then
            pendingH0 := pendingH0.insert m
            deferredH0 := deferredH0.push (m, c)
          else
            pendingH1 := pendingH1.insert m
            deferredH1 := deferredH1.push (m, c)
          continue
        if ci.isAxiom then
          if !LeanQbe.T.Native.Std3Guard.allowedStd3Axioms.contains c then
            nonStd3 := nonStd3.insert c
          continue
        let pushE (s : Array (Nat × Name)) (e : Lean.Expr) :=
          e.foldConsts s fun d acc =>
            if vis.contains (slotId, d) then acc else acc.push (slotId, d)
        match ci with
        | .quotInfo _ => pure ()
        | .inductInfo v =>
          stk := pushE stk v.type
          for ct in v.ctors do
            unless vis.contains (slotId, ct) do stk := stk.push (slotId, ct)
        | _ =>
          stk := pushE stk ci.type
          if let some v := ci.value? (allowOpaque := true) then
            stk := pushE stk v
    if pendingH0.isEmpty && pendingH1.isEmpty then break
    if !pendingH0.isEmpty then
      let next0 ← loadPendingSlots qEnv slotsRef label false pendingH0 deferredH0
      for item in next0 do
        unless vis.contains item do stk := stk.push item
    if !pendingH1.isEmpty then
      let next1 ← loadPendingSlots qEnv slotsRef label true pendingH1 deferredH1
      for item in next1 do
        unless vis.contains item do stk := stk.push item
  return nonStd3.toArray.qsort Name.lt

/-- Check full transitive purity of `roots` across `qEnv` and batched private `Environment` slots,
reusing the canonical allowlists from `LeanQbe.T.Native.Std3Guard`. Resolves all module stubs
(`defn`/`thm`/`opaque`), imported non-Init declarations, and private constants fail-closed,
verifies exact `ctorIdx._impl` bodies, enforces Init provenance and closure walking on `@[csimp]`
theorems/targets, and rejects `_unsafe_rec` shadowing and direct `_unsafe_rec` references. When
`allowedObs?` is `none`, rejects EVERY non-`std3` axiom; when `some okObs`, permits only axioms
in `okObs` and skips walking past them. -/
private def checkPurityClosureIn (qEnv : Environment) (qInitMods : Std.HashSet Name)
    (qCSimp : AuditCSimpMap) (slotsRef : IO.Ref (Array PrivEnvSlot)) (label : String)
    (roots : Array (Nat × Name)) (allowedObs? : Option (Std.HashSet Name))
    (verifiedPure : Std.HashSet (Name × Name)) : MetaM (Std.HashSet (Name × Name)) := do
  let mut pureSet := verifiedPure
  let mut visited : Std.HashSet (Nat × Name) := {}
  let mut checkedImported : Array (Name × Name) := #[]
  let mut stk : Array (Nat × Name) := roots
  let rootNames : Std.HashSet Name := roots.foldl (init := {}) fun s (_, r) => s.insert r
  while !stk.isEmpty do
    let mut pendingH0 : Std.HashSet Name := {}
    let mut deferredH0 : Array (Name × Name) := #[]
    let mut pendingH1 : Std.HashSet Name := {}
    let mut deferredH1 : Array (Name × Name) := #[]
    while !stk.isEmpty do
      let some (curSlot, c) := stk.back? | break
      stk := stk.pop
      if visited.contains (curSlot, c) then continue
      visited := visited.insert (curSlot, c)
      let (curEnv, curInitMods, curCSimp, curTransPriv, curRoots) ← if curSlot == 0 then
        pure (qEnv, qInitMods, qCSimp, false, (#[] : Array Name))
      else
        let some s ← findSlotById slotsRef curSlot
          | throwError "{label}: missing private slot {curSlot} for {c}"
        pure (s.env, s.initMods, s.csimpMap, s.isTransPriv, s.roots)
      match curEnv.checked.get.find? c <|> curEnv.find? c with
      | none =>
        let some pm := obsPrivModOf? c
          | throwError "{label}: unknown / missing constant {c} in transitive closure"
        unless !curTransPriv && !curRoots.contains pm && (curEnv.getModuleIdx? pm).isSome do
          throwError "{label}: unknown / missing constant {c} in transitive closure"
        if (← findCachedSlotForMod slotsRef false pm).isSome then
          pendingH0 := pendingH0.insert pm
          deferredH0 := deferredH0.push (pm, c)
        else
          pendingH1 := pendingH1.insert pm
          deferredH1 := deferredH1.push (pm, c)
      | some ci =>
        let mod? := obsModName? curEnv c
        if let some m := mod? then
          if pureSet.contains (m, c) then continue
        let inInit := isInitMod curInitMods curEnv c
        let isStub := isImportedNonAxiomStub curEnv c ci
        let needsPrivImp := match Lean.Compiler.getImplementedBy? curEnv c with
          | some imp => (curEnv.find? imp).isNone
          | none => false
        let needsUpgrade := match mod? with
          | some m =>
            (curSlot == 0 || (!curTransPriv && !curRoots.contains m)) &&
              (isStub || !inInit || needsPrivImp)
          | none => false
        if needsUpgrade then
          let some m := mod? | throwError "{label}: missing module for {c}"
          if curSlot == 0 && (← findCachedSlotForMod slotsRef false m).isSome then
            pendingH0 := pendingH0.insert m
            deferredH0 := deferredH0.push (m, c)
          else
            pendingH1 := pendingH1.insert m
            deferredH1 := deferredH1.push (m, c)
          continue
        if (Lean.Compiler.isUnsafeRecName? c).isSome then
          throwError "{label}: direct _unsafe_rec declaration {c} in transitive closure"
        if ci.isAxiom && isStub then
          throwError "{label}: unresolved module stub {c} in transitive closure"
        let isRealAx := ci.isAxiom && !isOpEnv curEnv c ci
        if isRealAx then
          if LeanQbe.T.Native.Std3Guard.allowedStd3Axioms.contains c then
            if let some m := mod? then pureSet := pureSet.insert (m, c)
            continue
          match allowedObs? with
          | some okObs =>
            if okObs.contains c then continue
            throwError "{label}: disallowed axiom {c} in transitive closure"
          | none =>
            throwError "{label}: disallowed non-std3 axiom {c} in observation axiom type"
        if ci.isUnsafe then
          throwError "{label}: unsafe declaration {c} in transitive closure"
        let isPartial : Bool := match ci with | .defnInfo v => v.safety == .partial | _ => false
        if isPartial then
          throwError "{label}: partial declaration {c} in transitive closure"
        let isOp := isOpEnv curEnv c ci
        let urNm := c ++ `_unsafe_rec
        if (qEnv.contains urNm && obsModName? qEnv urNm != mod?) ||
            (curEnv.contains urNm && obsModName? curEnv urNm != mod?) then
          throwError "{label}: cross-module _unsafe_rec shadow {urNm} on {c} in transitive closure"
        if isOp then
          let okOp := isTrustedOpaqueEnv curInitMods curEnv true c ci
          unless okOp do
            throwError "{label}: untrusted opaque declaration {c} in transitive closure"
        let mut urVal? : Option DefinitionVal := none
        if !isOp && curEnv.contains urNm then
          if inInit then
            unless isInitMod curInitMods curEnv urNm do
              throwError "{label}: non-Init _unsafe_rec shadow {urNm} on {c} in transitive closure"
          else
            match isGenuineUnsafeRec curEnv c ci with
            | some urv => urVal? := some urv
            | none =>
              throwError "{label}: _unsafe_rec shadow {urNm} on {c} in transitive closure"
        if Lean.isMarkedMeta curEnv c then
          let okMeta := LeanQbe.T.Native.Std3Guard.isTrustedMetaName (obsModName? curEnv)
            (rootNames.contains c) ci.isUnsafe (ci.type == Lean.Expr.const ``Lean.Syntax []) c
          unless okMeta do
            throwError "{label}: meta declaration {c} in transitive closure"
        if Lean.isExtern curEnv c then
          let okExt := inInit && !ci.isUnsafe && !LeanQbe.T.Native.Std3Guard.isImpureInitDecl c &&
            (!isOp || isTrustedOpaqueEnv curInitMods curEnv false c ci)
          unless okExt do
            throwError "{label}: @[extern] declaration {c} in transitive closure"
        if curSlot > 0 && Lean.isExtern qEnv c && !Lean.isExtern curEnv c then
          throwError "{label}: local @[extern] override on imported {c} in transitive closure"
        if let some imp := Lean.Compiler.getImplementedBy? curEnv c then
          unless isAllowedImplBy curInitMods curEnv c imp ci do
            throwError "{label}: @[implemented_by {imp}] override on {c} in transitive closure"
        if curSlot > 0 then
          if let some qImp := Lean.Compiler.getImplementedBy? qEnv c then
            if Lean.Compiler.getImplementedBy? curEnv c != some qImp then
              throwError "{label}: local @[implemented_by {qImp}] override on imported {c}"
        let csEntries := Id.run do
          let mut arr := qCSimp[c]?.getD #[]
          if curSlot > 0 then
            for e in curCSimp[c]?.getD #[] do
              if !arr.any (·.thmName == e.thmName) then arr := arr.push e
          return arr
        for e in csEntries do
          let (t, d) := (e.thmName, e.toDeclName)
          let tInCur := (curEnv.find? t).isSome
          let dInCur := (curEnv.find? d).isSome
          let (tSlot, tEnv, tInit) :=
            if tInCur then (curSlot, curEnv, curInitMods) else (0, qEnv, qInitMods)
          let (dSlot, dEnv, dInit) :=
            if dInCur then (curSlot, curEnv, curInitMods) else (0, qEnv, qInitMods)
          let csOk := inInit &&
            isInitMod tInit tEnv t &&
            isInitMod dInit dEnv d &&
            !LeanQbe.T.Native.Std3Guard.isImpureInitDecl d
          unless csOk do
            throwError "{label}: @[csimp] override {c} -> {d} (via {t}) in transitive closure"
          unless visited.contains (tSlot, t) do stk := stk.push (tSlot, t)
          unless visited.contains (dSlot, d) do stk := stk.push (dSlot, d)
        if !isOp && LeanQbe.T.Native.Std3Guard.isImpureInitDecl c &&
            !Lean.isExtern curEnv c && (Lean.Compiler.getImplementedBy? curEnv c).isNone then
          throwError "{label}: impure Init declaration {c} in transitive closure"
        let badExpr (lp : List Name) (e : Lean.Expr) : Bool :=
          e.hasFVar || e.hasMVar || e.hasLevelMVar || hasUnboundLevelParam lp e
        if ci.levelParams.eraseDups.length != ci.levelParams.length ||
            badExpr ci.levelParams ci.type ||
            (ci.value? (allowOpaque := true)).any (badExpr ci.levelParams) then
          throwError "{label}: non-closed declaration {c} in transitive closure"
        if let some m := mod? then
          checkedImported := checkedImported.push (m, c)
        let skP := LeanQbe.T.Native.Std3Guard.isPartialPanicSiteName curInitMods.contains
          (obsModName? curEnv) c
        let pushDeps (s : Array (Nat × Name)) (e : Lean.Expr) (skipPanic : Bool)
            (skipSelf : List Name := []) :=
          e.foldConsts s fun d acc =>
            if (skipPanic && LeanQbe.T.Native.Std3Guard.isPanicLeaf d) ||
                skipSelf.contains d || visited.contains (curSlot, d) then acc
            else acc.push (curSlot, d)
        stk := pushDeps stk ci.type false
        if let some v := ci.value? (allowOpaque := true) then
          stk := pushDeps stk v skP
        if let some urv := urVal? then
          if badExpr urv.levelParams urv.value then
            throwError "{label}: non-closed _unsafe_rec value for {c} in transitive closure"
          stk := pushDeps stk urv.value skP urv.all
        let extra : List Name := match ci with
          | .defnInfo v | .recInfo v => v.all
          | .ctorInfo v => [v.induct]
          | .inductInfo v => v.all ++ v.ctors
          | _ => []
        for d in extra do
          unless visited.contains (curSlot, d) do stk := stk.push (curSlot, d)
    if pendingH0.isEmpty && pendingH1.isEmpty then break
    if !pendingH0.isEmpty then
      let next0 ← loadPendingSlots qEnv slotsRef label false pendingH0 deferredH0
      for item in next0 do
        unless visited.contains item do stk := stk.push item
    if !pendingH1.isEmpty then
      let next1 ← loadPendingSlots qEnv slotsRef label true pendingH1 deferredH1
      for item in next1 do
        unless visited.contains item do stk := stk.push item
  if allowedObs?.isNone then
    for k in checkedImported do
      pureSet := pureSet.insert k
  return pureSet

private def validateAttestObsAxiomCore (ax : Name) (allowInterp : Bool)
    (allowedImgs : Option (List Name)) (qEnv : Environment) (qInitMods : Std.HashSet Name)
    (qCSimp : AuditCSimpMap) (slotsRef : IO.Ref (Array PrivEnvSlot))
    (verifiedPure : Std.HashSet (Name × Name)) :
    MetaM (AttestObsKind × Std.HashSet (Name × Name)) := do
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
      let pmImported := (qEnv.getModuleIdx? pm).isSome ||
        (← slotsRef.get).any fun s => (s.env.getModuleIdx? pm).isSome
      unless pmImported do
        throwError "validateAttestObsAxiom: observation axiom {ax} module {pm} is not imported"
      let slot ← match ← getPrivEnvFor qEnv slotsRef false #[pm] with
        | .ok s => pure s
        | .error err =>
          throwError "validateAttestObsAxiom: failed to load private module {pm} for {ax}: {err}"
      let some ci := slot.env.checked.get.find? ax
        | throwError "validateAttestObsAxiom: unresolvable observation axiom {ax} in {pm}"
      if isTier0ObsAxiom slot.env ax then
        throwError "validateAttestObsAxiom: Tier-0 observation axiom {ax} is forbidden"
      pure (some pm, slot.id, slot.env, ci)
  let origKind := Lean.getOriginalConstKind? axEnv ax
  let badDecl := !ci.isAxiom ||
    isImportedNonAxiomStub axEnv ax ci ||
    origKind == some .defn || origKind == some .thm || origKind == some .opaque ||
    ci.isUnsafe || Lean.isMarkedMeta axEnv ax || !ci.levelParams.isEmpty ||
    axEnv.contains (ax ++ `_unsafe_rec) || qEnv.contains (ax ++ `_unsafe_rec)
  if badDecl then
    throwError "validateAttestObsAxiom: invalid observation axiom declaration {ax}"
  let ty := ci.type
  if ty.hasFVar || ty.hasMVar || ty.hasLevelMVar || ty.hasLevelParam then
    throwError "validateAttestObsAxiom: non-closed observation axiom type in {ax}"
  if let .error msg := checkObsTypeShape axEnv kind ax ty allowedImgs privMod? then
    throwError "validateAttestObsAxiom: {msg}"
  unless checkKernelProp axEnv ty do
    throwError "validateAttestObsAxiom: kernel Prop check failed on observation axiom {ax}"
  let typeRoots := ty.getUsedConstants
  let pureSet' ← checkPurityClosureIn qEnv qInitMods qCSimp slotsRef
    s!"validateAttestObsAxiom ({ax})" (typeRoots.map (axSlot, ·)) none verifiedPure
  return (kind, pureSet')

/-- Validate a single attested execution-observation axiom `ax` in the current environment:
strict `_native_obs` / `_interp_obs` auxiliary name, non-Tier-0 provenance, safe monomorphic
axiom declaration, kernel `Prop` check, exact `CodeImage.Returns` (module-pinned `byteSem`) or
`Eq InterpCallResult` (`interpFlatNatResult`) type shape, optional `allowedImgs` realization/unit
allowlist, and pure `<= std3` type closure. -/
public def validateAttestObsAxiom (ax : Name) (allowInterp : Bool := false)
    (allowedImgs : Option (List Name) := none) : MetaM AttestObsKind := do
  Core.withCurrHeartbeats <| LeanQbe.T.Native.Std3Guard.checkDeclStd3 ``True
  let qEnv := (← getEnv).setExporting false
  let qInitMods := collectInitMods qEnv
  let qCSimp := collectAllCSimpFrom qEnv
  let slotsRef ← IO.mkRef (#[] : Array PrivEnvSlot)
  let (usePureCache, initPure) ← loadObsPureCache qEnv
  let (kind, pure') ← validateAttestObsAxiomCore ax allowInterp allowedImgs
    qEnv qInitMods qCSimp slotsRef initPure
  saveObsPureCache qEnv usePureCache pure'
  return kind

/-- Reusable Tier-1 compile-time theorem auditor enforcing:
1. Kernel trust invariants (`!debug.skipKernelTC`, valid `trustLevel`) and full transitive purity
   (zero `unsafe`, `partial`, untrusted `opaque`, `meta`, non-`Init` `@[extern]` /
   `@[implemented_by]` / `@[csimp]`, `_unsafe_rec` shadowing, direct `_unsafe_rec` calls,
   unresolved module stubs, or missing decls, reusing `Std3Guard` allowlists).
2. Every non-`std3` axiom passes `validateAttestObsAxiom` (strict pinned `_native_obs` /
   `_interp_obs` name, non-Tier-0 provenance incl. `Claims` & `KrakenRunnerRISCV`, kernel `Prop`,
   exact `CodeImage.Returns` / `Eq InterpCallResult` type shape, canonical transitive module
   import check on `.olean.private`, optional `allowedImgs`, and pure `<= std3` type closure).
3. Observation axiom count lies in `[minObs, maxObs]` (when `maxObs = some cap`). -/
public def auditStd3PlusAttestObs (thms : List Name) (minObs : Nat := 1)
    (maxObs : Option Nat := none) (allowedImgs : Option (List Name) := none)
    (allowInterp : Option Bool := none) : MetaM Unit := do
  -- Enforce kernel trust invariants (`!debug.skipKernelTC`, expected `trustLevel`).
  Core.withCurrHeartbeats <| LeanQbe.T.Native.Std3Guard.checkDeclStd3 ``True
  let imgs ← LeanQbe.Attest.loadedImages
  let allowInt := allowInterp.getD (imgs == 0)
  let qEnv := (← getEnv).setExporting false
  let qInitMods := collectInitMods qEnv
  let qCSimp := collectAllCSimpFrom qEnv
  let slotsRef ← IO.mkRef (#[] : Array PrivEnvSlot)
  let (usePureCache, initPure) ← loadObsPureCache qEnv
  let mut verifiedObs : Std.HashMap Name AttestObsKind := {}
  let mut verifiedPure : Std.HashSet (Name × Name) := initPure
  for thm in thms do
    let some _ := qEnv.checked.get.find? thm
      | throwError "auditStd3PlusAttestObs: missing theorem {thm}"
    let topNonStd3 ← collectNonStd3WithPriv qEnv slotsRef
      s!"auditStd3PlusAttestObs ({thm})" thm
    unless topNonStd3.size ≥ minObs do
      let got := topNonStd3
      throwError
        "auditStd3PlusAttestObs: {thm} expected ≥{minObs} obs axioms (imgs={imgs}), got {got}"
    if let some cap := maxObs then
      unless topNonStd3.size ≤ cap do
        let gotN := topNonStd3.size
        throwError
          "auditStd3PlusAttestObs: {thm} expected ≤{cap} obs axioms (imgs={imgs}), got {gotN}"
    let mut okObs : Std.HashSet Name := {}
    for ax in topNonStd3 do
      if verifiedObs[ax]?.isNone then
        let (kind, pure') ← validateAttestObsAxiomCore ax allowInt allowedImgs
          qEnv qInitMods qCSimp slotsRef verifiedPure
        verifiedPure := pure'
        verifiedObs := verifiedObs.insert ax kind
      okObs := okObs.insert ax
    verifiedPure ← checkPurityClosureIn qEnv qInitMods qCSimp slotsRef
      s!"auditStd3PlusAttestObs ({thm})" #[(0, thm)] (some okObs) verifiedPure
  saveObsPureCache qEnv usePureCache verifiedPure

/-- Audit a list of theorem names in the current environment, verifying each is transitively pure
and uses strictly `<= std3` + at least `minObs` (and at most `maxObs`, if set) genuine pinned
execution-observation axioms (`_native_obs` when native realization is loaded, or `_interp_obs`
only when `loadedImages == 0`). -/
public def auditStd3PlusNativeObs (thms : List Name) (minObs : Nat := 1)
    (maxObs : Option Nat := none) (allowedImgs : Option (List Name) := none) : MetaM Unit :=
  auditStd3PlusAttestObs thms minObs maxObs allowedImgs none

end

/-! ## 6. Tactic Surface (`jit_cecfd_comb`, `jit_cecfd_seq`, `jit_cecfd_shard`,
    `jit_cecfd_shards`, `jit_cecfd_trim_shards`, `jit_cecfd_nonequiv`) -/

public section

/-- Prove `∀ iv : Nat → Bool, g0.evalComb iv = g1.evalComb iv` (for well-formed `L = 0` `AigerSeq`s)
via `LeanQbe.Attest.runExec (cecFdProc workCap)`. -/
syntax "jit_cecfd_comb" ppSpace term:max ppSpace term:max
  ppSpace term:max ppSpace term:max (ppSpace term:max)? : tactic

/-- Prove `Cec.Seq.TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts) ...`
via `LeanQbe.Attest.runExec (cecFdProc workCap)`. -/
syntax "jit_cecfd_seq" ppSpace term:max ppSpace term:max ppSpace term:max
  ppSpace term:max ppSpace term:max ppSpace term:max (ppSpace term:max)? : tactic

/-- Prove `MiterEquiv ⟨g, chunk⟩` via `LeanQbe.Attest.runExec (cecFdProc workCap)`. -/
syntax "jit_cecfd_shard" ppSpace term:max ppSpace term:max ppSpace term:max
  (ppSpace term:max)? : tactic

/-- Prove `MiterEquiv ⟨g, outs⟩` by dispatching all chunks in `chunks` in parallel via
`LeanQbe.Attest.runExecBatch (cecFdProc workCap)` and stitching via
`StepMiter.shard_equiv_of_chunks`. -/
syntax "jit_cecfd_shards" ppSpace term:max ppSpace term:max ppSpace term:max
  ppSpace term:max (ppSpace term:max)? : tactic

/-- Prove `MiterEquiv p.toMiter` by dispatching COI-trimmed shards `(sub, origIdx, outIdxs)`
in parallel via `LeanQbe.Attest.runExecBatch (cecFdProc workCap)`, checking `checkMaskCover` +
`checkTrimWitness` in the kernel, and stitching via `ShardCover.MiterEquiv.of_trim_cover`. -/
syntax "jit_cecfd_trim_shards" ppSpace term:max ppSpace term:max ppSpace term:max
  (ppSpace term:max)? : tactic

/-- Prove `MiterNonEquiv p.toMiter` (`rc = 10#64`) via `LeanQbe.Attest.runExec cecFdProc`. -/
syntax "jit_cecfd_nonequiv" ppSpace term:max ppSpace term:max ppSpace term:max
  ppSpace term:max ppSpace term:max ppSpace term:max ppSpace term:max ppSpace term:max
  (ppSpace term:max)? : tactic

end

elab_rules : tactic
  | `(tactic| jit_cecfd_comb $g0S $g1S $hWf0S $hWf1S $[$wS?]?) => withMainContext do
    let g0E ← Elab.Term.elabTerm g0S (some (mkConst ``AigerSeq))
    let g1E ← Elab.Term.elabTerm g1S (some (mkConst ``AigerSeq))
    let hWf0 ← Elab.Term.elabTerm hWf0S none
    let hWf1 ← Elab.Term.elabTerm hWf1S none
    let workCap ← parseOptWorkCap wS? cecFdWorkCapKitten
    let packSbE := mkApp2 (mkConst ``encodeFdPairPackCombAigerSized) g0E g1E
    let packBA ← evalSizedBytesK packSbE
    let (_, hPost) ← runExecCecFdSingle workCap packBA ByteArray.empty 20
    let (sb0, sb1, outsE) ← destructCecFdPost hPost
    let hL0 := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Nat) (mkNatLit 0)
    let p32 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 32]
    let p64 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]
    let hO0 ← mkNatLtDecide (mkApp (mkConst ``AigerSeq.O) g0E) p32
    let hO1 ← mkNatLtDecide (mkApp (mkConst ``AigerSeq.O) g1E) p32
    let h0 ← mkNatLtDecide
      (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) g0E)) p64
    let h1 ← mkNatLtDecide
      (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) g1E)) p64
    let hsb0 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) sb0 packSbE
    let full := mkAppN (mkConst ``evalComb_eq_of_aigerCecFdPost)
      #[g0E, g1E, sb0, sb1, outsE, hWf0, hWf1, hL0, hL0, hO0, hO1, h0, h1, hsb0, hPost]
    let prf ← mkAppM ``And.right #[← mkAppM ``And.right #[full]]
    (← getMainGoal).assign prf

  | `(tactic| jit_cecfd_seq $g0S $g1S $rmS $hWf0S $hWf1S $hRmS $[$wS?]?) => withMainContext do
    let g0E ← Elab.Term.elabTerm g0S (some (mkConst ``AigerSeq))
    let g1E ← Elab.Term.elabTerm g1S (some (mkConst ``AigerSeq))
    let rmE ← Elab.Term.elabTerm rmS (some (mkConst ``RMap))
    let hWf0 ← Elab.Term.elabTerm hWf0S none
    let hWf1 ← Elab.Term.elabTerm hWf1S none
    let hRm ← Elab.Term.elabTerm hRmS none
    let workCap ← parseOptWorkCap wS? cecFdWorkCapKitten
    let packSbE := mkApp3 (mkConst ``encodeFdPairPackAigerSized) g0E g1E rmE
    let packBA ← evalSizedBytesK packSbE
    let (_, hPost) ← runExecCecFdSingle workCap packBA ByteArray.empty 20
    let (sb0, sb1, outsE) ← destructCecFdPost hPost
    let p32 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 32]
    let p64 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]
    let hO0 ← mkNatLtDecide (mkApp (mkConst ``AigerSeq.O) g0E) p32
    let hO1 ← mkNatLtDecide (mkApp (mkConst ``AigerSeq.O) g1E) p32
    let hNP ← mkNatLtDecide (← mkAppM ``List.length #[mkApp (mkConst ``RMap.piConsts) rmE]) p32
    let h0 ← mkNatLtDecide
      (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) g0E)) p64
    let h1 ← mkNatLtDecide
      (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) g1E)) p64
    let h2 ← mkNatLtDecide (← mkAppM ``List.length #[mkApp (mkConst ``encodeRMapFull) rmE]) p64
    let hsb0 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) sb0 packSbE
    let fdRes := mkAppN (mkConst ``seqTraceEquiv_of_aigerCecFdPost)
      #[g0E, g1E, rmE, sb0, sb1, outsE, hWf0, hWf1, hRm, hO0, hO1, hNP, h0, h1, h2, hsb0, hPost]
    let target ← instantiateMVars (← getMainTarget)
    let exIn ← mkAppM ``And.right #[← mkAppM ``And.right #[fdRes]]
    let hInTy ← mkEq (mkApp (mkConst ``AigerSeq.I) g1E) (mkApp (mkConst ``AigerSeq.I) g0E)
    let hOutTy ← mkEq (mkApp (mkConst ``AigerSeq.O) g1E) (mkApp (mkConst ``AigerSeq.O) g0E)
    let body ← withLocalDeclD `hIn hInTy fun hInF => do
      let exOutTy ← mkAppM ``Exists #[← withLocalDeclD `hOut hOutTy fun hOutF => do
        mkLambdaFVars #[hOutF] target]
      withLocalDeclD `hex exOutTy fun hexF => do
        let inner ← withLocalDeclD `hOut hOutTy fun hOutF =>
          withLocalDeclD `hTe target fun hTeF =>
            mkLambdaFVars #[hOutF, hTeF] hTeF
        let e2 ← mkAppM ``Exists.elim #[hexF, inner]
        mkLambdaFVars #[hInF, hexF] e2
    (← getMainGoal).assign (← mkAppM ``Exists.elim #[exIn, body])

  | `(tactic| jit_cecfd_shard $gS $chunkS $hWfS $[$wS?]?) => withMainContext do
    let gE ← Elab.Term.elabTerm gS (some (mkConst ``Aig))
    let pairTy ← mkAppM ``Prod #[mkConst ``UInt32, mkConst ``UInt32]
    let chunkE ← Elab.Term.elabTerm chunkS (some (mkApp (mkConst ``List [.zero]) pairTy))
    let hWf ← Elab.Term.elabTerm hWfS none
    let workCap ← parseOptWorkCap wS? cecFdWorkCapKitten
    let leftE := mkApp2 (mkConst ``chunkLeftAiger) gE chunkE
    let rightE := mkApp2 (mkConst ``chunkRightAiger) gE chunkE
    let packSbE := mkApp2 (mkConst ``encodeFdPairPackCombAigerSized) leftE rightE
    let packBA ← evalSizedBytesK packSbE
    let (_, hPost) ← runExecCecFdSingle workCap packBA ByteArray.empty 20
    let (sb0, sb1, outsE) ← destructCecFdPost hPost
    let p32 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 32]
    let p64 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]
    let hM ← mkNatLeDecide (← mkAdd (mkApp (mkConst ``Aig.A) gE)
      (← mkAppM ``Array.size #[mkApp (mkConst ``Aig.nodes) gE])) (mkConst ``aigerMaxM)
    let hO ← mkNatLtDecide (← mkAppM ``List.length #[chunkE]) p32
    let hbd := mkApp3 (mkConst ``checkChunkBounds_sound) gE chunkE
      (mkBoolTrueRefl (mkApp2 (mkConst ``checkChunkBounds) gE chunkE))
    let h0 ← mkNatLtDecide
      (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) leftE)) p64
    let h1 ← mkNatLtDecide
      (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) rightE)) p64
    let hsb0 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) sb0 packSbE
    (← getMainGoal).assign <| mkAppN (mkConst ``miterEquiv_of_chunkCecFdPost)
      #[gE, chunkE, sb0, sb1, outsE, hWf, hM, hO, hbd, h0, h1, hsb0, hPost]

  | `(tactic| jit_cecfd_shards $gS $outsS $chunksS $hWfS $[$wS?]?) => withMainContext do
    let gE ← Elab.Term.elabTerm gS (some (mkConst ``Aig))
    let pairTy ← mkAppM ``Prod #[mkConst ``UInt32, mkConst ``UInt32]
    let listPairTy := mkApp (mkConst ``List [.zero]) pairTy
    let outsE ← Elab.Term.elabTerm outsS (some listPairTy)
    let chunksE ← Elab.Term.elabTerm chunksS (some (mkApp (mkConst ``List [.zero]) listPairTy))
    let hWf ← Elab.Term.elabTerm hWfS none
    let workCap ← parseOptWorkCap wS? cecFdWorkCapKitten
    let chunkExprs ← unpackListExpr chunksE
    if chunkExprs.isEmpty then throwError "jit_cecfd_shards: empty chunk list"
    let mut packExprs : Array (Lean.Expr × Lean.Expr × Lean.Expr) := Array.mkEmpty chunkExprs.size
    let mut batchBytes : Array (ByteArray × ByteArray) := Array.mkEmpty chunkExprs.size
    for cE in chunkExprs do
      let lE := mkApp2 (mkConst ``chunkLeftAiger) gE cE
      let rE := mkApp2 (mkConst ``chunkRightAiger) gE cE
      let pE := mkApp2 (mkConst ``encodeFdPairPackCombAigerSized) lE rE
      let ba ← evalSizedBytesK pE
      packExprs := packExprs.push (lE, rE, pE)
      batchBytes := batchBytes.push (ba, ByteArray.empty)
    let results ← runExecBatchCecFd workCap batchBytes (Array.replicate chunkExprs.size 20)
    let p32 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 32]
    let p64 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]
    let hM ← mkNatLeDecide (← mkAdd (mkApp (mkConst ``Aig.A) gE)
      (← mkAppM ``Array.size #[mkApp (mkConst ``Aig.nodes) gE])) (mkConst ``aigerMaxM)
    let mut shardPrfs : Array Lean.Expr := Array.mkEmpty chunkExprs.size
    for i in [0:chunkExprs.size] do
      let cE := chunkExprs[i]!
      let (lE, rE, pE) := packExprs[i]!
      let (_, hPost) := results[i]!
      let (sb0, sb1, oE) ← destructCecFdPost hPost
      let hO ← mkNatLtDecide (← mkAppM ``List.length #[cE]) p32
      let hbd := mkApp3 (mkConst ``checkChunkBounds_sound) gE cE
        (mkBoolTrueRefl (mkApp2 (mkConst ``checkChunkBounds) gE cE))
      let h0 ← mkNatLtDecide
        (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) lE)) p64
      let h1 ← mkNatLtDecide
        (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) rE)) p64
      let hsb0 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) sb0 pE
      let prf := mkAppN (mkConst ``miterEquiv_of_chunkCecFdPost)
        #[gE, cE, sb0, sb1, oE, hWf, hM, hO, hbd, h0, h1, hsb0, hPost]
      shardPrfs := shardPrfs.push prf
    let hAllShards ← Tier1.PostKit.buildListForallMem listPairTy chunkExprs shardPrfs
      (fun xF => pure (mkApp (mkConst ``MiterEquiv) (mkApp2 (mkConst ``CecMiter.mk) gE xF)))
      chunksE
    let hCov := mkBoolTrueRefl (mkApp2 (mkConst ``checkChunksCover) outsE chunksE)
    (← getMainGoal).assign <| mkAppN (mkConst ``miterEquiv_of_chunks_checked)
      #[gE, outsE, chunksE, hCov, hAllShards]

  | `(tactic| jit_cecfd_nonequiv $g0S $g1S $rmS $hintsS $hWf0S $hWf1S $hRmS $hProbS $[$wS?]?) =>
      withMainContext do
    let g0E ← Elab.Term.elabTerm g0S (some (mkConst ``AigerSeq))
    let g1E ← Elab.Term.elabTerm g1S (some (mkConst ``AigerSeq))
    let rmE ← Elab.Term.elabTerm rmS (some (mkConst ``RMap))
    let hintsE ← Elab.Term.elabTerm hintsS (some (mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)))
    let hWf0 ← Elab.Term.elabTerm hWf0S none
    let hWf1 ← Elab.Term.elabTerm hWf1S none
    let hRm ← Elab.Term.elabTerm hRmS none
    let hProb ← Elab.Term.elabTerm hProbS none
    let hProbTy ← whnfR (← inferType hProb)
    let_expr Eq _ _ rhs := hProbTy.consumeMData
      | throwError "jit_cecfd_nonequiv: expected buildStepMiterProb equality"
    let_expr Option.some _ pE := rhs.consumeMData
      | throwError "jit_cecfd_nonequiv: expected `some p`"
    let workCap ← parseOptWorkCap wS? cecFdWorkCapKitten
    let packSbE := mkApp3 (mkConst ``encodeFdPairPackAigerSized) g0E g1E rmE
    let packBA ← evalSizedBytesK packSbE
    let hintsBA ← evalSizedBytesK (mkApp (mkConst ``SizedBytes.ofList) hintsE)
    let (_, hPost) ← runExecCecFdSingle workCap packBA hintsBA 10
    let (sb0, sb1, outsE) ← destructCecFdPost hPost
    let p32 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 32]
    let p64 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]
    let hO0 ← mkNatLtDecide (mkApp (mkConst ``AigerSeq.O) g0E) p32
    let hO1 ← mkNatLtDecide (mkApp (mkConst ``AigerSeq.O) g1E) p32
    let hNP ← mkNatLtDecide (← mkAppM ``List.length #[mkApp (mkConst ``RMap.piConsts) rmE]) p32
    let h0 ← mkNatLtDecide
      (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) g0E)) p64
    let h1 ← mkNatLtDecide
      (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) g1E)) p64
    let h2 ← mkNatLtDecide (← mkAppM ``List.length #[mkApp (mkConst ``encodeRMapFull) rmE]) p64
    let hsb0 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) sb0 packSbE
    (← getMainGoal).assign <| mkAppN (mkConst ``miterNonEquiv_of_aigerCecFdPost)
      #[g0E, g1E, rmE, pE, sb0, sb1, outsE, hWf0, hWf1, hRm, hProb, hO0, hO1, hNP, h0, h1, h2,
        hsb0, hPost]

elab_rules : tactic
  | `(tactic| jit_cecfd_trim_shards $pS $shardsS $hOrigWfS $[$wS?]?) => withMainContext do
    let pE ← Elab.Term.elabTerm pS (some (mkConst ``CecProb))
    let natListTy := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
    let shardElemTy ← mkAppM ``Prod #[mkConst ``CecProb, ← mkAppM ``Prod #[natListTy, natListTy]]
    let shardsE ← Elab.Term.elabTerm shardsS (some (mkApp (mkConst ``List [.zero]) shardElemTy))
    let hOrigWf ← Elab.Term.elabTerm hOrigWfS none
    let workCap ← parseOptWorkCap wS? cecFdWorkCapKitten
    let shardExprs ← unpackListExpr shardsE
    if shardExprs.isEmpty then throwError "jit_cecfd_trim_shards: empty shard list"
    let mut subInfo : Array (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) :=
      Array.mkEmpty shardExprs.size
    let mut batchBytes : Array (ByteArray × ByteArray) := Array.mkEmpty shardExprs.size
    for sE in shardExprs do
      let subProbE ← mkAppM ``Prod.fst #[sE]
      let gSubE := mkApp (mkConst ``CecProb.orig) subProbE
      let oSubE := mkApp (mkConst ``CecProb.outs) subProbE
      let lE := mkApp2 (mkConst ``chunkLeftAiger) gSubE oSubE
      let rE := mkApp2 (mkConst ``chunkRightAiger) gSubE oSubE
      let packE := mkApp2 (mkConst ``encodeFdPairPackCombAigerSized) lE rE
      let ba ← evalSizedBytesK packE
      subInfo := subInfo.push (gSubE, oSubE, lE, rE, packE)
      batchBytes := batchBytes.push (ba, ByteArray.empty)
    let results ← runExecBatchCecFd workCap batchBytes (Array.replicate shardExprs.size 20)
    let p32 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 32]
    let p64 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]
    let mut shardPrfs : Array Lean.Expr := Array.mkEmpty shardExprs.size
    let mut trimPrfs : Array Lean.Expr := Array.mkEmpty shardExprs.size
    let pOrigE := mkApp (mkConst ``CecProb.orig) pE
    let pOutsE := mkApp (mkConst ``CecProb.outs) pE
    for i in [0:shardExprs.size] do
      let sE := shardExprs[i]!
      let (gSubE, oSubE, lE, rE, packE) := subInfo[i]!
      let (_, hPost) := results[i]!
      let (sb0, sb1, oE) ← destructCecFdPost hPost
      let hSubWf := mkApp2 (mkConst ``aigWf_of_checkAigWf) gSubE
        (mkBoolTrueRefl (mkApp (mkConst ``checkAigWf) gSubE))
      let hM ← mkNatLeDecide (← mkAdd (mkApp (mkConst ``Aig.A) gSubE)
        (← mkAppM ``Array.size #[mkApp (mkConst ``Aig.nodes) gSubE])) (mkConst ``aigerMaxM)
      let hO ← mkNatLtDecide (← mkAppM ``List.length #[oSubE]) p32
      let hbd := mkApp3 (mkConst ``checkChunkBounds_sound) gSubE oSubE
        (mkBoolTrueRefl (mkApp2 (mkConst ``checkChunkBounds) gSubE oSubE))
      let h0 ← mkNatLtDecide
        (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) lE)) p64
      let h1 ← mkNatLtDecide
        (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) rE)) p64
      let hsb0 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) sb0 packE
      let mPrf := mkAppN (mkConst ``miterEquiv_of_chunkCecFdPost)
        #[gSubE, oSubE, sb0, sb1, oE, hSubWf, hM, hO, hbd, h0, h1, hsb0, hPost]
      shardPrfs := shardPrfs.push mPrf
      let subProbE ← mkAppM ``Prod.fst #[sE]
      let sndE ← mkAppM ``Prod.snd #[sE]
      let origIdxE ← mkAppM ``Prod.fst #[sndE]
      let outIdxsE ← mkAppM ``Prod.snd #[sndE]
      let tChk := mkAppN (mkConst ``checkTrimWitness)
        #[pOrigE, pOutsE, subProbE, origIdxE, outIdxsE]
      trimPrfs := trimPrfs.push (mkBoolTrueRefl tChk)
    let hTrimAll ← Tier1.PostKit.buildListForallMem shardElemTy shardExprs trimPrfs (fun sF => do
      let subProbE ← mkAppM ``Prod.fst #[sF]
      let sndE ← mkAppM ``Prod.snd #[sF]
      let origIdxE ← mkAppM ``Prod.fst #[sndE]
      let outIdxsE ← mkAppM ``Prod.snd #[sndE]
      mkEq (mkAppN (mkConst ``checkTrimWitness) #[pOrigE, pOutsE, subProbE, origIdxE, outIdxsE])
        (mkConst ``Bool.true)) shardsE
    let hMiterAll ← Tier1.PostKit.buildListForallMem shardElemTy shardExprs shardPrfs (fun sF => do
      let subProbE ← mkAppM ``Prod.fst #[sF]
      pure (mkApp (mkConst ``MiterEquiv) (mkApp (mkConst ``CecProb.toMiter) subProbE))) shardsE
    let outIdxsLam ← withLocalDeclD `s shardElemTy fun sF => do
      let sndE ← mkAppM ``Prod.snd #[sF]
      mkLambdaFVars #[sF] (← mkAppM ``Prod.snd #[sndE])
    let mappedIdxs ← mkAppM ``List.map #[outIdxsLam, shardsE]
    let mE := mkApp (mkConst ``CecProb.toMiter) pE
    let covChk := mkApp2 (mkConst ``checkMaskCover)
      (← mkAppM ``List.length #[mkApp (mkConst ``CecMiter.outs) mE]) mappedIdxs
    let hCov := mkBoolTrueRefl covChk
    (← getMainGoal).assign <| mkAppN (mkConst ``MiterEquiv.of_trim_cover)
      #[mE, hOrigWf, shardsE, hCov, hTrimAll, hMiterAll]


end JitCecCore
