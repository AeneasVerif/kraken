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
  "LeanQbeTest", "LeanQbeBootstrap0Test", "Kraken", "KrakenAArch64",
  "KrakenRISCV", "LeanQbeBedrock2", "LeanQbeXed", "KrakenRunnerX64",
  "KrakenRunnerAArch64", "Att2Intel", "Bedrock2C", "scripts"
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

private def isPinnedNativeByteSem (env : Environment) (pinE : Lean.Expr)
    (allowExternalPin : Bool := false) : Bool :=
  match pinE.consumeMData with
  | .const pinNm [] =>
    let check (cNm mNm : Name) : Bool :=
      pinNm == cNm &&
        match obsModName? env pinNm with
        | some m => m == mNm
        | none => allowExternalPin && (env.find? pinNm).isNone
    check amd64ByteSemConst amd64ByteSemMod || check arm64ByteSemConst arm64ByteSemMod
  | _ => false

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

private def checkObsTypeShape (qEnv : Environment) (kind : AttestObsKind) (ax : Name)
    (ty : Lean.Expr) (allowedImgs : Option (List Name))
    (fromPrivOlean : Bool := false) : Except String Unit := do
  let tyClean := ty.consumeMData
  let head := tyClean.getAppFn.consumeMData
  let args := tyClean.getAppArgs
  match kind with
  | .native =>
    let shapeOk := head == Lean.Expr.const codeImageReturnsConst [] &&
      obsModName? qEnv codeImageReturnsConst == some nativeSpecMod && args.size == 6
    unless shapeOk do
      .error s!"forged/malformed _native_obs type in {ax}: expected CodeImage.Returns"
    unless isPinnedNativeByteSem qEnv args[1]! fromPrivOlean do
      .error s!"unpinned or spoofed byteSem in {ax}"
    unless isKernelStringLit qEnv args[2]! do
      .error s!"non-literal entry symbol in _native_obs {ax}"
    if let some allowed := allowedImgs then
      let imgNames := extractNativeImgNames args[0]!
      unless imgNames.any allowed.contains do
        .error s!"disallowed realization/image {imgNames} in _native_obs {ax} (allowed: {allowed})"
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
      obsModName? qEnv interpCallResultConst == some nativeInterpVMMod &&
      lhsHead == Lean.Expr.const interpFlatNatResultConst [] &&
      obsModName? qEnv interpFlatNatResultConst == some nativeInterpCodecMod &&
      lhsArgs.size == 5 &&
      rhsHead == Lean.Expr.const interpCallResultOkConst [] &&
      obsModName? qEnv interpCallResultOkConst == some nativeInterpVMMod &&
      rhsArgs.size == 1
    unless interpShapeOk do
      .error s!"forged/malformed _interp_obs equation in {ax}"
    unless isKernelStringLit qEnv lhsArgs[1]! do
      .error s!"non-literal entry symbol in _interp_obs {ax}"
    if let some allowed := allowedImgs then
      let imgNames := extractInterpImgNames lhsArgs[0]!
      unless imgNames.any allowed.contains do
        .error s!"disallowed interp image {imgNames} in _interp_obs {ax} (allowed: {allowed})"

private def isStubOrigKind : Option ConstantKind → Bool
  | some .defn | some .thm | some .opaque => true
  | _ => false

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

private def isTrustedCtorIdxImpl (env : Environment) (c imp : Name) (ci : ConstantInfo) : Bool :=
  match c, ci with
  | .str ind "ctorIdx", .defnInfo cv =>
    match env.find? ind, env.find? imp with
    | some (.inductInfo iv), some (.defnInfo iv2) =>
      imp == Name.str c "_impl" && !iv.isUnsafe && iv.numCtors != 1 &&
        cv.safety == .safe && !Lean.isExtern env c && Lean.isProtected env c &&
        Lean.isProtected env imp && env.getModuleIdxFor? c == env.getModuleIdxFor? ind &&
        env.getModuleIdxFor? imp == env.getModuleIdxFor? ind &&
        cv.levelParams == iv.levelParams && !Lean.isExtern env imp &&
        (Lean.Compiler.getImplementedBy? env imp).isNone &&
        iv2.levelParams == iv.levelParams && iv2.type == cv.type &&
        iv2.safety == .unsafe && iv2.hints == .opaque
    | _, _ => false
  | _, _ => false

private def isTrustedInitImpl (initMods : Std.HashSet Name) (env : Environment) (c imp : Name)
    (ci : ConstantInfo) : Bool :=
  !ci.isUnsafe && !LeanQbe.T.Native.Std3Guard.isImpureInitDecl c && isInitMod initMods env c &&
    go 32 imp (({} : Std.HashSet Name).insert c)
where
  go : Nat → Name → Std.HashSet Name → Bool
    | 0, _, _ => false
    | k + 1, cur, seen =>
      !seen.contains cur && isInitMod initMods env cur &&
        !LeanQbe.T.Native.Std3Guard.isImpureInitDecl cur &&
        match env.find? cur with
        | none => false
        | some curCi =>
          let isOp := (curCi matches .opaqueInfo _) ||
            Lean.getOriginalConstKind? env cur == some .opaque
          (!isOp || (!curCi.isUnsafe && (Lean.Compiler.getImplementedBy? env cur).isNone &&
            LeanQbe.T.Native.Std3Guard.isTrustedOpaqueName initMods.contains (obsModName? env)
              false (env.contains (cur ++ `_unsafe_rec)) (Lean.isExtern env cur) cur)) &&
          match Lean.Compiler.getImplementedBy? env cur with
          | some nxt => go k nxt (seen.insert cur)
          | none => true

private def isAllowedImplBy (initMods : Std.HashSet Name) (env : Environment) (c imp : Name)
    (ci : ConstantInfo) : Bool :=
  isTrustedInitImpl initMods env c imp ci ||
  isTrustedCtorIdxImpl env c imp ci ||
  (!ci.isUnsafe && !Lean.isExtern env c && !Lean.isExtern env imp &&
    (Lean.Compiler.getImplementedBy? env imp).isNone &&
    match LeanQbe.T.Native.Std3Guard.classifySpecialImpl initMods.contains
        (obsModName? env) c imp, env.find? imp with
    | 1, _ => true
    | 2, some v => !v.isUnsafe
    | 3, some (.defnInfo v) => v.levelParams == ci.levelParams && v.type == ci.type
    | _, _ => false)

private def collectAllCSimpFrom (env : Environment) : Std.HashMap Name (Array Name) := Id.run do
  let pushEnt (m : Std.HashMap Name (Array Name)) (e : Lean.Compiler.CSimp.Entry) :=
    let a := m[e.fromDeclName]?.getD #[]
    if a.contains e.toDeclName then m else m.insert e.fromDeclName (a.push e.toDeclName)
  let mut out : Std.HashMap Name (Array Name) := {}
  let n := env.header.moduleNames.size
  for i in [0:n] do
    for ent in Lean.Compiler.CSimp.ext.ext.getModuleEntries env i do
      out := pushEnt out (match ent with | .global x | .scoped _ x => x)
  let csExt := Lean.Compiler.CSimp.ext.ext.getState env
  for ent in csExt.newEntries do
    out := pushEnt out (match ent with | .global x | .scoped _ x => x)
  for fr in csExt.stateStack do
    for (_, e) in fr.state.map.map₂.toList do
      out := pushEnt out e
  for (_, e) in (Lean.Compiler.CSimp.ext.getState env).map.toList do
    out := pushEnt out e
  return out

private def checkKernelProp (qEnv : Environment) (ty : Lean.Expr) : Bool :=
  match Kernel.check qEnv {} ty with
  | .ok (.sort .zero) => true
  | .ok kty =>
    match Kernel.whnf qEnv {} kty with
    | .ok (.sort .zero) => true
    | _ => false
  | .error _ => false

private abbrev PrivModEntry :=
  Array (ModuleData × CompactedRegion) × Std.HashMap Name ConstantInfo

/-- Read a module's `.olean` / `.olean.server` / `.olean.private` parts (~0.5 MB) without
re-importing the full transitive environment via `importModules`. -/
private def loadPrivModConstants (cache : IO.Ref (Std.HashMap Name PrivModEntry)) (pm : Name) :
    IO (Option (Std.HashMap Name ConstantInfo)) := do
  if let some (_, cmap) := (← cache.get)[pm]? then
    return some cmap
  try
    if (← Lean.searchPathRef.get).isEmpty then
      Lean.initSearchPath (← Lean.findSysroot)
    let mFile ← Lean.findOLean pm
    unless ← mFile.pathExists do return none
    let sFile := Lean.OLeanLevel.server.adjustFileName mFile
    let pFile := Lean.OLeanLevel.private.adjustFileName mFile
    let mut files : Array System.FilePath := #[mFile]
    if ← sFile.pathExists then files := files.push sFile
    if ← pFile.pathExists then files := files.push pFile
    let parts ← Lean.readModuleDataParts files
    let cmap := parts.foldl (init := ({} : Std.HashMap Name ConstantInfo)) fun acc (md, _) =>
      md.constants.foldl (init := acc) fun m ci => m.insert ci.name ci
    cache.modify (·.insert pm (parts, cmap))
    return some cmap
  catch _ =>
    return none

/-- Resolve an observation axiom `ax` in `qEnv`, or (for an imported private `_native_obs` /
`_interp_obs` axiom) directly from its defining module's `.olean.private` (~0.5 MB). -/
private def resolveObsAxiomIn (qEnv : Environment)
    (privCache : IO.Ref (Std.HashMap Name PrivModEntry)) (ax : Name) :
    IO (Option (Bool × ConstantInfo)) := do
  if let some ci := qEnv.find? ax then
    return some (false, ci)
  let some pm := obsPrivModOf? ax | return none
  unless (qEnv.getModuleIdx? pm).isSome do return none
  let some cmap ← loadPrivModConstants privCache pm | return none
  return cmap[ax]?.map (true, ·)

private def hasUnboundLevelParam (allowed : List Name) (e : Lean.Expr) : Bool :=
  e.hasLevelParam && (Lean.collectLevelParams {} e).params.any (!allowed.contains ·)

/-- Check full transitive purity of `roots` directly in `qEnv` (zero `importModules` calls),
reusing the canonical allowlists from `LeanQbe.T.Native.Std3Guard`. When `allowedObs?` is `none`,
rejects EVERY non-`std3` axiom (used for obs axiom types); when `some okObs`, permits only axioms
present in `okObs` and skips walking past them. -/
private def checkPurityClosureIn (qEnv : Environment) (initMods : Std.HashSet Name)
    (csimpMap : Std.HashMap Name (Array Name)) (label : String) (roots : Array Name)
    (allowedObs? : Option (Std.HashSet Name)) (verifiedPure : Std.HashSet Name) :
    MetaM (Std.HashSet Name) := do
  let mut pureSet := verifiedPure
  let mut visited : Std.HashSet Name := {}
  let mut stk : Array Name := roots
  while !stk.isEmpty do
    let some c := stk.back? | break
    stk := stk.pop
    if visited.contains c || pureSet.contains c then continue
    visited := visited.insert c
    let some ci := qEnv.find? c
      | throwError "{label}: unknown / missing constant {c} in transitive closure"
    let origKind := Lean.getOriginalConstKind? qEnv c
    let isRealAx := ci.isAxiom && !isStubOrigKind origKind
    if isRealAx then
      if LeanQbe.T.Native.Std3Guard.allowedStd3Axioms.contains c then
        pureSet := pureSet.insert c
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
    let inInit := isInitMod initMods qEnv c
    let isOp := (ci matches .opaqueInfo _) || origKind == some .opaque
    if isOp then
      let okOp := !ci.isUnsafe && (Lean.Compiler.getImplementedBy? qEnv c).isNone &&
        LeanQbe.T.Native.Std3Guard.isTrustedOpaqueName initMods.contains (obsModName? qEnv)
          true (qEnv.contains (c ++ `_unsafe_rec)) (Lean.isExtern qEnv c) c
      unless okOp do
        throwError "{label}: untrusted opaque declaration {c} in transitive closure"
    if Lean.isMarkedMeta qEnv c then
      let okMeta := LeanQbe.T.Native.Std3Guard.isTrustedMetaName (obsModName? qEnv)
        (roots.contains c) ci.isUnsafe (ci.type == Lean.Expr.const ``Lean.Syntax []) c
      unless okMeta do
        throwError "{label}: meta declaration {c} in transitive closure"
    if Lean.isExtern qEnv c then
      let okExt := inInit && !ci.isUnsafe && !LeanQbe.T.Native.Std3Guard.isImpureInitDecl c &&
        (!isOp || LeanQbe.T.Native.Std3Guard.isTrustedOpaqueName initMods.contains
          (obsModName? qEnv) false (qEnv.contains (c ++ `_unsafe_rec)) true c)
      unless okExt do
        throwError "{label}: @[extern] declaration {c} in transitive closure"
    if let some imp := Lean.Compiler.getImplementedBy? qEnv c then
      unless isAllowedImplBy initMods qEnv c imp ci do
        throwError "{label}: @[implemented_by {imp}] override on {c} in transitive closure"
    if let some tos := csimpMap[c]? then
      for d in tos do
        unless inInit && !LeanQbe.T.Native.Std3Guard.isImpureInitDecl d &&
            isInitMod initMods qEnv d do
          throwError "{label}: @[csimp] override {c} -> {d} in transitive closure"
    if !isOp && origKind != some .defn && origKind != some .thm &&
        LeanQbe.T.Native.Std3Guard.isImpureInitDecl c && !Lean.isExtern qEnv c &&
        (Lean.Compiler.getImplementedBy? qEnv c).isNone then
      throwError "{label}: impure Init declaration {c} in transitive closure"
    let badExpr (e : Lean.Expr) : Bool :=
      e.hasFVar || e.hasMVar || e.hasLevelMVar || hasUnboundLevelParam ci.levelParams e
    if badExpr ci.type || (ci.value? (allowOpaque := true)).any badExpr then
      throwError "{label}: non-closed declaration {c} in transitive closure"
    let skP := LeanQbe.T.Native.Std3Guard.isPartialPanicSiteName initMods.contains
      (obsModName? qEnv) c
    let pushDeps (s : Array Name) (e : Lean.Expr) (skipPanic : Bool) :=
      e.foldConsts s fun d acc =>
        if (skipPanic && LeanQbe.T.Native.Std3Guard.isPanicLeaf d) ||
            visited.contains d || pureSet.contains d then acc
        else acc.push d
    stk := pushDeps stk ci.type false
    if let some v := ci.value? (allowOpaque := true) then
      stk := pushDeps stk v skP
    let extra : List Name := match ci with
      | .defnInfo v | .recInfo v => v.all
      | .ctorInfo v => [v.induct]
      | .inductInfo v => v.all ++ v.ctors
      | _ => []
    for d in extra do
      unless visited.contains d || pureSet.contains d do
        stk := stk.push d
  if allowedObs?.isNone then
    for c in visited do
      pureSet := pureSet.insert c
  return pureSet

private def collectNonStd3 (c : Name) : MetaM (Array Name) := do
  let axs ← collectAxioms c
  return axs.filter (!LeanQbe.T.Native.Std3Guard.allowedStd3Axioms.contains ·)

private def validateAttestObsAxiomCore (ax : Name) (allowInterp : Bool)
    (allowedImgs : Option (List Name)) (initMods : Std.HashSet Name)
    (csimpMap : Std.HashMap Name (Array Name))
    (privCache : IO.Ref (Std.HashMap Name PrivModEntry))
    (verifiedPure : Std.HashSet Name) : MetaM (AttestObsKind × Std.HashSet Name) := do
  let some kind := classifyAttestObsName? ax
    | throwError "validateAttestObsAxiom: disallowed non-std3 axiom {ax}"
  if kind == .interp && !allowInterp then
    throwError "validateAttestObsAxiom: unexpected _interp_obs axiom {ax} (native required)"
  let qEnv := (← getEnv).setExporting false
  let some (fromPrivOlean, ci) ← resolveObsAxiomIn qEnv privCache ax
    | throwError "validateAttestObsAxiom: unresolvable observation axiom {ax}"
  if isTier0ObsAxiom qEnv ax then
    throwError "validateAttestObsAxiom: Tier-0 observation axiom {ax} is forbidden"
  let origKind := Lean.getOriginalConstKind? qEnv ax
  let badDecl := !ci.isAxiom || origKind == some .defn || origKind == some .thm ||
    origKind == some .opaque || ci.isUnsafe || Lean.isMarkedMeta qEnv ax ||
    !ci.levelParams.isEmpty
  if badDecl then
    throwError "validateAttestObsAxiom: invalid observation axiom declaration {ax}"
  let ty := ci.type
  if ty.hasFVar || ty.hasMVar || ty.hasLevelMVar || ty.hasLevelParam then
    throwError "validateAttestObsAxiom: non-closed observation axiom type in {ax}"
  if let .error msg := checkObsTypeShape qEnv kind ax ty allowedImgs fromPrivOlean then
    throwError "validateAttestObsAxiom: {msg}"
  let typeRoots := ty.getUsedConstants
  let allInQEnv := typeRoots.all fun c => (qEnv.find? c).isSome
  if !fromPrivOlean || allInQEnv then
    unless checkKernelProp qEnv ty do
      throwError "validateAttestObsAxiom: kernel Prop check failed on observation axiom {ax}"
  else
    -- Imported `.olean.private` axiom whose type references private imports of its defining
    -- module (e.g. `Tier1.Host.X64` imported privately by `Sha256Attest`): confirm the pinned
    -- `byteSem` constant exists in its canonical defining `.olean` module.
    if kind == .native then
      let pinNm? := ty.consumeMData.getAppArgs[1]?.bind (·.consumeMData.constName?)
      let pinMod? := match pinNm? with
        | some nm =>
          if nm == amd64ByteSemConst then some amd64ByteSemMod
          else if nm == arm64ByteSemConst then some arm64ByteSemMod
          else none
        | none => none
      let pinOk ← match pinNm?, pinMod? with
        | some pNm, some pMod =>
          match ← loadPrivModConstants privCache pMod with
          | some cmap => pure (cmap.contains pNm)
          | none => pure false
        | _, _ => pure false
      unless pinOk do
        throwError "validateAttestObsAxiom: pinned byteSem module check failed for {ax}"
  let qEnvRoots := if fromPrivOlean then typeRoots.filter (qEnv.find? · |>.isSome) else typeRoots
  for c in qEnvRoots do
    let nonStd3 ← collectNonStd3 c
    unless nonStd3.isEmpty do
      throwError "validateAttestObsAxiom: observation axiom {ax} type depends on non-std3 \
        axioms {nonStd3} via {c}"
  let pureSet' ← checkPurityClosureIn qEnv initMods csimpMap s!"validateAttestObsAxiom ({ax})"
    qEnvRoots none verifiedPure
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
  let privCache ← IO.mkRef ({} : Std.HashMap Name PrivModEntry)
  let (kind, _) ← validateAttestObsAxiomCore ax allowInterp allowedImgs
    (collectInitMods qEnv) (collectAllCSimpFrom qEnv) privCache {}
  return kind

/-- Reusable Tier-1 compile-time theorem auditor enforcing:
1. Kernel trust invariants (`!debug.skipKernelTC`, valid `trustLevel`) and full transitive purity
   (zero `unsafe`, `partial`, untrusted `opaque`, `meta`, non-`Init` `@[extern]` /
   `@[implemented_by]` / `@[csimp]`, or missing decls, reusing `Std3Guard` allowlists).
2. Every non-`std3` axiom passes `validateAttestObsAxiom` (strict pinned `_native_obs` /
   `_interp_obs` name, non-Tier-0 provenance, kernel `Prop`, exact `CodeImage.Returns` /
   `Eq InterpCallResult` type shape, optional `allowedImgs`, and pure `<= std3` type closure).
3. Observation axiom count lies in `[minObs, maxObs]` (when `maxObs = some cap`). -/
public def auditStd3PlusAttestObs (thms : List Name) (minObs : Nat := 1)
    (maxObs : Option Nat := none) (allowedImgs : Option (List Name) := none)
    (allowInterp : Option Bool := none) : MetaM Unit := do
  -- Enforce kernel trust invariants (`!debug.skipKernelTC`, expected `trustLevel`).
  Core.withCurrHeartbeats <| LeanQbe.T.Native.Std3Guard.checkDeclStd3 ``True
  let imgs ← LeanQbe.Attest.loadedImages
  let allowInt := allowInterp.getD (imgs == 0)
  let qEnv := (← getEnv).setExporting false
  let initMods := collectInitMods qEnv
  let csimpMap := collectAllCSimpFrom qEnv
  let privCache ← IO.mkRef ({} : Std.HashMap Name PrivModEntry)
  let mut verifiedObs : Std.HashMap Name AttestObsKind := {}
  let mut verifiedPure : Std.HashSet Name := {}
  for thm in thms do
    let some _ := qEnv.find? thm
      | throwError "auditStd3PlusAttestObs: missing theorem {thm}"
    let topNonStd3 ← collectNonStd3 thm
    let mut okObs : Std.HashSet Name := {}
    for ax in topNonStd3 do
      if verifiedObs[ax]?.isNone then
        let (kind, pure') ← validateAttestObsAxiomCore ax allowInt allowedImgs
          initMods csimpMap privCache verifiedPure
        verifiedPure := pure'
        verifiedObs := verifiedObs.insert ax kind
      okObs := okObs.insert ax
    unless topNonStd3.size ≥ minObs do
      let got := topNonStd3
      throwError
        "auditStd3PlusAttestObs: {thm} expected ≥{minObs} obs axioms (imgs={imgs}), got {got}"
    if let some cap := maxObs then
      unless topNonStd3.size ≤ cap do
        let gotN := topNonStd3.size
        throwError
          "auditStd3PlusAttestObs: {thm} expected ≤{cap} obs axioms (imgs={imgs}), got {gotN}"
    verifiedPure ← checkPurityClosureIn qEnv initMods csimpMap s!"auditStd3PlusAttestObs ({thm})"
      #[thm] (some okObs) verifiedPure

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
