/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Bao1xOssBusNetlist.OssBusNetlistLocate
public import Bao1xNetlist.JitCecCore
public import LeanQbe.T.Examples.Crypto.HmacHkdf.Cert
public import LeanQbe.T.Examples.Cec.Netlist.SeqBridge
public import LeanQbe.T.Examples.Native.CecProc
public import LeanQbe.T.Examples.Quartz.Backend.FastEncode
public import LeanQbe.T.Examples.Quartz.Backend.FastLower
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioAlign
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Artifacts
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Ahb2Apb
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Axi2Ahb
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.BioChannel
public import LeanQbeAttest
public meta import Lean
public meta import LeanQbeAttest
public meta import Tier1.PostKit
public meta import Bao1xOssBusNetlist.OssBusNetlistLocate
public meta import Bao1xNetlist.JitCecCore
public meta import LeanQbe.T.Examples.Crypto.HmacHkdf.Cert
public meta import LeanQbe.T.Examples.Cec.Netlist.Parser
public meta import LeanQbe.T.Examples.Cec.Netlist.Cells
public meta import LeanQbe.T.Examples.Cec.Netlist.Lower
public meta import LeanQbe.T.Examples.Cec.Netlist.SeqBridge
public meta import LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
public meta import LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
public meta import LeanQbe.T.Examples.Cec.Netlist.NativeWitnessEmit
public meta import LeanQbe.T.Examples.Native.CecProc
public meta import LeanQbe.T.Examples.Quartz.Backend.FastEncode
public meta import LeanQbe.T.Examples.Quartz.Backend.FastLower
public meta import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
public meta import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioAlign
public meta import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Artifacts
public meta import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Ahb2Apb
public meta import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Axi2Ahb
public meta import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.BioChannel
public meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared Pure Bridges, Alignment Helpers & `MetaM` Quoters (`OssBusChanCommon`)

Host-image-free shared core for live Tier-1 gate-level CEC of the open-source Baochip-1x BIO
channel netlists (`OssBusLiveLeafCec`, `OssBusLiveAxi2AhbCec`, `OssBusLiveBioChanCec`):
- Pure `<= std3` lifting theorems (`ossSha256Digest_eq_of_runExecPost`,
  `miterEquiv_exists_of_cecPost`, `miterNonEquiv_exists_of_cecPost`,
  `elabNetlist_traceEquiv_quartzSeq_of_cecPost`, `elabNetlist_traceEquiv_quartzSeq_of_probSb`).
- Yosys `0.65` `.Q(...)` net-name alignment helpers for `ahb2apb_bio_sfr`, `axil_cdc`, `axi2ahb`,
  and `oss_bio_chan`.
- Chunked `MetaM` quoters & reusable verified x86-64 `sha256HashProc` / `cecProc` drivers.
-/

set_option autoImplicit false

namespace Bao1xOssBusNetlist.OssBusChanCommon

open Lean Lean.Meta
open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Crypto.HmacHkdf
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.SeqBridge
open LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
open LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
open LeanQbe.T.Examples.Cec.Netlist.NativeWitnessEmit
open LeanQbe.T.Examples.Native.CecProc
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioAlign
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Artifacts
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Ahb2Apb
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Axi2Ahb
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.BioChannel
open Bao1xOssBusNetlist.OssBusNetlistLocate

/-! ## 1. Pure `<= std3` Lifting Theorems -/

@[expose] public section

def hexNibble (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

def hexCharsToBytes : List Char → List UInt8
  | hi :: lo :: rest => UInt8.ofNat (hexNibble hi * 16 + hexNibble lo) :: hexCharsToBytes rest
  | _ => []

def hexToBytes32 (hex : String) : List UInt8 :=
  hexCharsToBytes hex.toList

theorem ossSha256Digest_eq_of_runExecPost (msgSb outSb : SizedBytes) (rc : BitVec 64)
    (expected : List UInt8)
    (hPost : NativeProc.post sha256HashProc (sizedInputs #[msgSb])
      (NativeObs.mk rc (sizedOutputs #[outSb])))
    (hOut : outSb.toList = expected) :
    sha256Digest msgSb.toList = expected := by
  have hEq : (sizedOutputs #[outSb])[0]! = sha256Digest (sizedInputs #[msgSb])[0]! := hPost.2.2.2
  have hO0 : (sizedOutputs #[outSb])[0]! = outSb.toList := by simp [sizedOutputs]
  have hI0 : (sizedInputs #[msgSb])[0]! = msgSb.toList := by simp [sizedInputs]
  rw [hO0, hI0] at hEq
  exact hEq.symm.trans hOut

theorem miterEquiv_exists_of_cecPost {sb0 sb1 : SizedBytes} {outs : NativeOutputs}
    (hPost : cecPost (sizedInputs #[sb0, sb1]) ⟨cecAccept64, outs⟩) :
    ∃ p : CecProb, parseCecProb sb0.toList = some p ∧ MiterEquiv p.toMiter := by
  have h := hPost.2.1 rfl (by simp [sizedInputs])
  simpa [sizedInputs] using h

theorem miterNonEquiv_exists_of_cecPost {sb0 sb1 : SizedBytes} {outs : NativeOutputs}
    (hPost : cecPost (sizedInputs #[sb0, sb1]) ⟨cecSat64, outs⟩) :
    ∃ p : CecProb, parseCecProb sb0.toList = some p ∧ MiterNonEquiv p.toMiter := by
  have h := hPost.2.2 rfl (by simp [sizedInputs])
  simpa [sizedInputs] using h

private theorem traceEquiv_congr_oss {c1 c1' c2 c2' : SeqCircuit}
    (heq1 : c1 = c1') (heq2 : c2 = c2')
    {hIn : c2.nIn = c1.nIn} {hOut : c2.nOut = c1.nOut}
    {R0 : Bits c1.nReg → Bits c2.nReg → Prop}
    {hIn' : c2'.nIn = c1'.nIn} {hOut' : c2'.nOut = c1'.nOut}
    {R0' : Bits c1'.nReg → Bits c2'.nReg → Prop}
    (hR : ∀ sG sI, R0' (Bits.cast (congrArg SeqCircuit.nReg heq1) sG)
      (Bits.cast (congrArg SeqCircuit.nReg heq2) sI) → R0 sG sI)
    (h : LeanQbe.T.Examples.Cec.Seq.TraceEquiv c1 c2 hIn hOut R0) :
    LeanQbe.T.Examples.Cec.Seq.TraceEquiv c1' c2' hIn' hOut' R0' := by
  subst heq1 heq2
  intro sG0 sI0 hG hI hR0 tr _trI hAG hAI t
  exact h sG0 sI0 hG hI (hR sG0 sI0 hR0) tr hAG hAI t

theorem elabNetlist_traceEquiv_quartzSeq_of_cecPost {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    {nl : ElabNetlist} (hnlWf : Backend.fastCheckElabWf nl = true)
    {gImpl : AigerSeq} (hgImpl : checkAigSeqEq (fastElabToAigerSeq nl) gImpl = true)
    {gGold : AigerSeq} (hgGold : checkAigSeqEq (fastCompileQSeqToAigSeq m) gGold = true)
    {rm : RMap} (hrm : checkRMapWf rm gImpl.I gImpl.L gGold.L = true)
    {p : CecProb} (hp : checkOptCecProbEq (Backend.fastBuildStepMiterProb gImpl gGold rm) p = true)
    {sb0 sb1 : SizedBytes} {outs : NativeOutputs}
    (hsb0 : sb0 = encodeCecProbSized p)
    (hPost : cecPost (sizedInputs #[sb0, sb1]) ⟨cecAccept64, outs⟩) :
    ∃ (hIn : [In.size].sum = nl.piIds.size)
      (hOut : [Out.size].sum = nl.poSigs.size)
      (hrm' : rm.Wf nl.piIds.size nl.flops.size [State.size].sum),
      LeanQbe.T.Examples.Cec.Seq.TraceEquiv
        (elabToSeqCircuit nl rm.piConsts)
        ((flattenQSeq m).toSeqCircuit rm.piConsts)
        hIn hOut
        (rm.toRegCorr nl.flops.size [State.size].sum hrm').Rel := by
  obtain ⟨hWfI, hII, hLI, hOI, hCircI⟩ :=
    fastElabToAigerSeq_toSeqCircuit_eq hnlWf (checkAigSeqEq_sound hgImpl)
  have hc : compileWordToAigSeq (flattenQSeq m) = some gGold :=
    fastCompileQSeqToAigSeq_eq m (checkAigSeqEq_sound hgGold)
  obtain ⟨hWfG, hIG, hLG, hOG, _, hCircG⟩ :=
    compileWordToAigSeq_sound (flattenQSeq m) (flattenQSeq_checkWf m hwf) hc
  have hrm0 : rm.Wf gImpl.I gImpl.L gGold.L := checkRMapWf_sound hrm
  have hpStd : buildStepMiterProb gImpl gGold rm = some p :=
    (Backend.fastBuildStepMiterProb_eq _ _ _).symm.trans (checkOptCecProbEq_sound hp)
  have hProbWf : ProbWf p := buildStepMiterProb_wf hWfI hWfG hrm0 hpStd
  have hSbList : sb0.toList = encodeCecProbOf p := by rw [hsb0, toList_encodeCecProbSized hProbWf]
  have hMiter : MiterEquiv p.toMiter := miterEquiv_of_cecPost_sized hProbWf hSbList hPost
  obtain ⟨hIM, hOM⟩ := buildStepMiterProb_io hpStd
  have hTeAig := aigPair_stepMiter_implies_traceEquiv hWfI hWfG hrm0 hpStd hIM.symm hOM.symm hMiter
  have hIn : [In.size].sum = nl.piIds.size := hIG.symm.trans (hIM.symm.trans hII)
  have hOut : [Out.size].sum = nl.poSigs.size := hOG.symm.trans (hOM.symm.trans hOI)
  have hrm' : rm.Wf nl.piIds.size nl.flops.size [State.size].sum := by
    rwa [hII, hLI, hLG] at hrm0
  refine ⟨hIn, hOut, hrm', traceEquiv_congr_oss (hCircI rm.piConsts) (hCircG rm.piConsts) ?_ hTeAig⟩
  rcases gImpl with ⟨iI, iL, iO, iA, iLN, iLR, iOuts, iAnds⟩
  rcases gGold with ⟨gI, gL, gO, gA, gLN, gLR, gOuts, gAnds⟩
  dsimp only at hII hLI hOI hIG hLG hOG hrm0 hrm'
  subst hII hLI hOI hIG hLG hOG
  intro _ _ hR; exact hR

theorem elabNetlist_traceEquiv_quartzSeq_of_probSb {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    (probSb : SizedBytes)
    (hEquiv : ∃ p : CecProb, parseCecProb probSb.toList = some p ∧ MiterEquiv p.toMiter)
    {nl : ElabNetlist} {gImpl gGold : AigerSeq} {rm : RMap} {p : CecProb}
    (hnlWf : Backend.fastCheckElabWf nl = true)
    (hgImpl : fastElabToAigerSeq nl = some gImpl)
    (hgGold : fastCompileQSeqToAigSeq m = some gGold)
    (hrm : rm.Wf gImpl.I gImpl.L gGold.L)
    (hp : buildStepMiterProb gImpl gGold rm = some p)
    (hParse : parseCecProb probSb.toList = some p) :
    ∃ (hIn : [In.size].sum = nl.piIds.size)
      (hOut : [Out.size].sum = nl.poSigs.size)
      (hrm' : rm.Wf nl.piIds.size nl.flops.size [State.size].sum),
      LeanQbe.T.Examples.Cec.Seq.TraceEquiv
        (elabToSeqCircuit nl rm.piConsts)
        ((flattenQSeq m).toSeqCircuit rm.piConsts)
        hIn hOut
        (rm.toRegCorr nl.flops.size [State.size].sum hrm').Rel := by
  obtain ⟨p', hParse', hMiter'⟩ := hEquiv
  rw [hParse] at hParse'
  cases hParse'
  obtain ⟨hWfI, hII, hLI, hOI, hCircI⟩ := fastElabToAigerSeq_toSeqCircuit_eq hnlWf hgImpl
  have hc : compileWordToAigSeq (flattenQSeq m) = some gGold :=
    fastCompileQSeqToAigSeq_eq m hgGold
  obtain ⟨hWfG, hIG, hLG, hOG, _, hCircG⟩ :=
    compileWordToAigSeq_sound (flattenQSeq m) (flattenQSeq_checkWf m hwf) hc
  obtain ⟨hIM, hOM⟩ := buildStepMiterProb_io hp
  have hTeAig := aigPair_stepMiter_implies_traceEquiv hWfI hWfG hrm hp hIM.symm hOM.symm hMiter'
  have hIn : [In.size].sum = nl.piIds.size := hIG.symm.trans (hIM.symm.trans hII)
  have hOut : [Out.size].sum = nl.poSigs.size := hOG.symm.trans (hOM.symm.trans hOI)
  have hrm' : rm.Wf nl.piIds.size nl.flops.size [State.size].sum := by
    rwa [hII, hLI, hLG] at hrm
  refine ⟨hIn, hOut, hrm', traceEquiv_congr_oss (hCircI rm.piConsts) (hCircG rm.piConsts) ?_ hTeAig⟩
  rcases gImpl with ⟨iI, iL, iO, iA, iLN, iLR, iOuts, iAnds⟩
  rcases gGold with ⟨gI, gL, gO, gA, gLN, gLR, gOuts, gAnds⟩
  dsimp only at hII hLI hOI hIG hLG hOG hrm hrm'
  subst hII hLI hOI hIG hLG hOG
  intro _ _ hR; exact hR

end

/-! ## 2. Shared Netlist Alignment Helpers & `MetaM` Quoters -/

public meta section

def cecWorkCapOss : Nat := cecWorkCapSolver

def cleanYosysName (s : String) : String :=
  let s1 := if s.startsWith "\\" then (s.drop 1).toString else s
  s1.trimAsciiEnd.toString

def buildQBitMap (rpt : ClockTraceReport) : Std.HashMap (String × Nat) Nat := Id.run do
  let mut m : Std.HashMap (String × Nat) Nat := {}
  let arr := rpt.flops.toArray
  for i in [0:arr.size] do
    let qb := arr[i]!.qBit
    m := m.insert (cleanYosysName qb.name, qb.bit) i
  return m

def collectPortBitKeys (m : NetlistModule) :
    Except String (Array (String × Nat) × Array (String × Nat)) := do
  let decls ← validateModuleDecls m
  let mut piKeys : Array (String × Nat) := #[]
  let mut poKeys : Array (String × Nat) := #[]
  let portNames :=
    if m.ports.isEmpty then
      m.decls.filterMap (fun d => if d.dir.isSome then some d.name else none)
    else m.ports
  for pName in portNames do
    let some d := decls.get? pName | .error s!"missing decl `{pName}`"
    match d.dir with
    | some .input => for b in d.indices do piKeys := piKeys.push (pName, b)
    | some .output => for b in d.indices do poKeys := poKeys.push (pName, b)
    | _ => .error s!"bad port dir on `{pName}`"
  .ok (piKeys, poKeys)

def reorderElabGeneric (In Out : QType) (nl : ElabNetlist)
    (piKeys poKeys : Array (String × Nat)) (domains : Array ClockDomain)
    (multiClock : Bool)
    (mapTick : String → ClockPolarity → Except String (List String))
    (mapPi : String → Nat → Except String (Option (List String × Nat)))
    (mapPo : List String → Nat → Except String (String × Nat)) :
    Except String ElabNetlist := do
  let nlBase := if multiClock then ticksToEnables nl domains else nl
  let inMap := buildPathBitIndexMap In
  let outPaths := flattenLeafBitPathsArr Out
  let mut goldPiToNet : Array (Option NetId) := Array.replicate In.size none
  let mut idToPort : Std.HashMap NetId String := {}
  for i in [0:min nl.piIds.size piKeys.size] do
    idToPort := idToPort.insert nl.piIds[i]! piKeys[i]!.1
  let numTicks := if multiClock then domains.size else 0
  if multiClock then
    for dIdx in [0:domains.size] do
      let d := domains[dIdx]!
      let clkNm := match d.rootClock with
        | .net id => idToPort.getD id s!"<net:{id}>"
        | .const b => s!"<const:{b}>"
      let gPath ← mapTick clkNm d.clkPol
      let some gp := inMap.get? (gPath, 0) | .error s!"tick `{clkNm}` → unknown {gPath}"
      goldPiToNet := goldPiToNet.set! gp (some nlBase.piIds[dIdx]!)
  for i in [0:piKeys.size] do
    let (pNm, pBit) := piKeys[i]!
    match ← mapPi pNm pBit with
    | none => pure ()
    | some (gPath, gBit) =>
      let some gp := inMap.get? (gPath, gBit) | .error s!"PI `{pNm}[{pBit}]` → ({gPath},{gBit})"
      if (goldPiToNet[gp]!).isSome then
        .error s!"duplicate Gold PI {gp} from `{pNm}[{pBit}]`"
      goldPiToNet := goldPiToNet.set! gp (some nlBase.piIds[numTicks + i]!)
  let mut nextNet := nlBase.numNets
  let mut newPiIds : Array NetId := Array.mkEmpty In.size
  for gp in [0:In.size] do
    match goldPiToNet[gp]! with
    | some nid => newPiIds := newPiIds.push nid
    | none => newPiIds := newPiIds.push nextNet; nextNet := nextNet + 1
  let mut poKeyToIdx : Std.HashMap (String × Nat) Nat := {}
  for i in [0:poKeys.size] do poKeyToIdx := poKeyToIdx.insert poKeys[i]! i
  let mut newPoSigs : Array NetSig := Array.mkEmpty Out.size
  for j in [0:Out.size] do
    let (gPath, gBit) := outPaths[j]!
    let (pNm, pBit) ← mapPo gPath gBit
    let some ipo := poKeyToIdx.get? (pNm, pBit) | .error s!"PO `{pNm}[{pBit}]` missing"
    newPoSigs := newPoSigs.push nlBase.poSigs[ipo]!
  let nl' : ElabNetlist :=
    { nlBase with numNets := nextNet, piIds := newPiIds, poSigs := newPoSigs }
  if !Backend.fastCheckElabWf nl' then .error "reorderElabGeneric: fastCheckElabWf failed!"
  .ok nl'

def lookupFlop (qMap : Std.HashMap (String × Nat) Nat) (k : String × Nat) :
    Except String RMapEntry :=
  match qMap.get? k with
  | some idx => .ok (.goldBit idx false)
  | none => .error s!"missing flop `{k.1}[{k.2}]`"

def mkBoolE (b : Bool) : Lean.Expr :=
  mkConst (if b then ``Bool.true else ``Bool.false)

def mkU32E (v : UInt32) : Lean.Expr :=
  mkApp (mkConst ``UInt32.ofNat) (mkRawNatLit v.toNat)

def mkListChunked (ty : Lean.Expr) (es : Array Lean.Expr) (cs : Nat := 128) : Lean.Expr :=
  let nilE := mkApp (mkConst ``List.nil [.zero]) ty
  let consC := mkApp (mkConst ``List.cons [.zero]) ty
  let appC := mkApp (mkConst ``List.append [.zero]) ty
  let n := es.size
  let nc := (n + cs - 1) / cs
  let rec go (ci : Nat) : Lean.Expr :=
    if ci ≥ nc then nilE
    else
      let lo := ci * cs
      let hi := min n (lo + cs)
      let ch := Id.run do
        let mut acc := nilE
        for off in [0:(hi - lo)] do acc := mkApp2 consC es[hi - 1 - off]! acc
        return acc
      if ci + 1 ≥ nc then ch else mkApp2 appC ch (go (ci + 1))
  termination_by nc - ci
  go 0

def mkArrE (ty : Lean.Expr) (es : Array Lean.Expr) : Lean.Expr :=
  mkApp2 (mkConst ``Array.mk [.zero]) ty (mkListChunked ty es)

def mkOptE (ty : Lean.Expr) : Option Lean.Expr → Lean.Expr
  | none => mkApp (mkConst ``Option.none [.zero]) ty
  | some e => mkApp2 (mkConst ``Option.some [.zero]) ty e

def mkNetSigE : NetSig → Lean.Expr
  | .const b => mkApp (mkConst ``NetSig.const) (mkBoolE b)
  | .net id => mkApp (mkConst ``NetSig.net) (mkRawNatLit id)

partial def mkCombNetE : CombNetExpr → Lean.Expr
  | .const b => mkApp (mkConst ``CombNetExpr.const) (mkBoolE b)
  | .net id => mkApp (mkConst ``CombNetExpr.net) (mkRawNatLit id)
  | .not e => mkApp (mkConst ``CombNetExpr.not) (mkCombNetE e)
  | .and a b => mkApp2 (mkConst ``CombNetExpr.and) (mkCombNetE a) (mkCombNetE b)
  | .or a b => mkApp2 (mkConst ``CombNetExpr.or) (mkCombNetE a) (mkCombNetE b)
  | .xor a b => mkApp2 (mkConst ``CombNetExpr.xor) (mkCombNetE a) (mkCombNetE b)
  | .ite c t f => mkApp3 (mkConst ``CombNetExpr.ite) (mkCombNetE c) (mkCombNetE t) (mkCombNetE f)

def mkElabNetlistE (nl : ElabNetlist) : Except String Lean.Expr := do
  if !nl.blackboxes.isEmpty then .error "expected empty blackboxes"
  let mkRstKind : ResetKind → Lean.Expr
    | .none => mkConst ``ResetKind.none
    | .async => mkConst ``ResetKind.async
    | .sync => mkConst ``ResetKind.sync
  let mkPol : ClockPolarity → Lean.Expr
    | .posedge => mkConst ``ClockPolarity.posedge
    | .negedge => mkConst ``ClockPolarity.negedge
  let mkEn (e : ElabEnable) : Lean.Expr :=
    mkApp3 (mkConst ``ElabEnable.mk) (mkNetSigE e.enSig) (mkBoolE e.enActive)
      (mkOptE (mkConst ``NetSig) (e.teSig?.map mkNetSigE))
  let mkRst (r : ElabReset) : Lean.Expr :=
    mkAppN (mkConst ``ElabReset.mk)
      #[mkRstKind r.kind, mkOptE (mkConst ``NetSig) (r.sig?.map mkNetSigE),
        mkBoolE r.active, mkBoolE r.resetVal, mkRstKind r.setKind,
        mkOptE (mkConst ``NetSig) (r.setSig?.map mkNetSigE),
        mkBoolE r.setActive, mkBoolE r.setVal]
  let mkFl (f : ElabFlop) : Lean.Expr :=
    mkAppN (mkConst ``ElabFlop.mk)
      #[mkStrLit f.instName, mkRawNatLit f.laneIdx, mkRawNatLit f.qId, mkNetSigE f.dSig,
        mkListChunked (mkConst ``ElabEnable) (f.enConds.toArray.map mkEn),
        mkRst f.rst, mkNetSigE f.rootClock, mkPol f.clkPol]
  let mkDrv (d : CombNetDriver) : Lean.Expr :=
    mkApp2 (mkConst ``CombNetDriver.mk) (mkRawNatLit d.outId) (mkCombNetE d.expr)
  .ok <| mkAppN (mkConst ``ElabNetlist.mk)
    #[mkRawNatLit nl.numNets, mkArrE (mkConst ``Nat) (nl.piIds.map mkRawNatLit),
      mkArrE (mkConst ``NetSig) (nl.poSigs.map mkNetSigE),
      mkArrE (mkConst ``ElabFlop) (nl.flops.map mkFl),
      mkListChunked (mkConst ``CombNetDriver) (nl.drivers.toArray.map mkDrv),
      mkApp (mkConst ``List.nil [.zero]) (mkConst ``BlackboxIface)]

def mkU32PairE (p : UInt32 × UInt32) : Lean.Expr :=
  mkAppN (mkConst ``Prod.mk [.zero, .zero])
    #[mkConst ``UInt32, mkConst ``UInt32, mkU32E p.1, mkU32E p.2]

def u32PairTy : Lean.Expr :=
  mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``UInt32) (mkConst ``UInt32)

def mkAigerSeqE (g : AigerSeq) : Lean.Expr :=
  let mkLr : LatchReset → Lean.Expr
    | .zero => mkConst ``LatchReset.zero
    | .one => mkConst ``LatchReset.one
    | .undef => mkConst ``LatchReset.undef
  mkAppN (mkConst ``AigerSeq.mk)
    #[mkRawNatLit g.I, mkRawNatLit g.L, mkRawNatLit g.O, mkRawNatLit g.A,
      mkArrE (mkConst ``UInt32) (g.latchNext.map mkU32E),
      mkArrE (mkConst ``LatchReset) (g.latchReset.map mkLr),
      mkArrE (mkConst ``UInt32) (g.outs.map mkU32E),
      mkArrE u32PairTy (g.ands.map mkU32PairE)]

def mkCecProbE (p : CecProb) : Lean.Expr :=
  let aigE := mkApp2 (mkConst ``Aig.mk) (mkRawNatLit p.orig.A)
    (mkArrE u32PairTy (p.orig.nodes.map mkU32PairE))
  mkApp2 (mkConst ``CecProb.mk) aigE (mkListChunked u32PairTy (p.outs.toArray.map mkU32PairE))

def mkRMapE (rm : RMap) : Lean.Expr :=
  let mkEnt : RMapEntry → Lean.Expr
    | .goldBit idx inv => mkApp2 (mkConst ``RMapEntry.goldBit) (mkRawNatLit idx) (mkBoolE inv)
    | .constVal v => mkApp (mkConst ``RMapEntry.constVal) (mkBoolE v)
    | .free => mkConst ``RMapEntry.free
  let nbTy := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Nat) (mkConst ``Bool)
  let mkPiC (c : Nat × Bool) : Lean.Expr :=
    mkAppN (mkConst ``Prod.mk [.zero, .zero])
      #[mkConst ``Nat, mkConst ``Bool, mkRawNatLit c.1, mkBoolE c.2]
  mkApp2 (mkConst ``RMap.mk)
    (mkArrE (mkConst ``RMapEntry) (rm.entries.map mkEnt))
    (mkListChunked nbTy (rm.piConsts.toArray.map mkPiC))

def mkPackedPermE (p : PackedPerm16k) : Lean.Expr :=
  mkAppN (mkConst ``PackedPerm16k.mk)
    #[mkRawNatLit p.c0, mkRawNatLit p.c1, mkRawNatLit p.c2, mkRawNatLit p.c3,
      mkRawNatLit p.c4, mkRawNatLit p.c5, mkRawNatLit p.c6, mkRawNatLit p.c7]

def addDefC (nm : Name) (ty val : Lean.Expr) : MetaM Lean.Expr :=
  Core.withCurrHeartbeats do
    addDecl <| .defnDecl
      { name := nm, levelParams := [], type := ty, value := val
      , hints := .abbrev, safety := .safe }
    return mkConst nm

def addThmC (nm : Name) (ty val : Lean.Expr) : MetaM Lean.Expr :=
  Core.withCurrHeartbeats do
    addDecl <| .thmDecl { name := nm, levelParams := [], type := ty, value := val }
    return mkConst nm

def mkBoolRefl (e : Lean.Expr) : Lean.Expr :=
  Tier1.PostKit.mkDefEqRefl (mkConst ``Bool) e (mkConst ``Bool.true)

def mkNatRefl (a b : Lean.Expr) : Lean.Expr :=
  Tier1.PostKit.mkDefEqRefl (mkConst ``Nat) a b

def hexNibbleMeta (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

def hexCharsToBytesMeta : List Char → List UInt8
  | hi :: lo :: rest =>
      UInt8.ofNat (hexNibbleMeta hi * 16 + hexNibbleMeta lo) :: hexCharsToBytesMeta rest
  | _ => []

def hexToBytes32Meta (hex : String) : List UInt8 :=
  hexCharsToBytesMeta hex.toList

private def pushU32LEBA (ba : ByteArray) (w : UInt32) : ByteArray :=
  let v := w.toNat
  (((ba.push (UInt8.ofNat (v &&& 0xFF))).push
     (UInt8.ofNat ((v >>> 8) &&& 0xFF))).push
     (UInt8.ofNat ((v >>> 16) &&& 0xFF))).push
     (UInt8.ofNat ((v >>> 24) &&& 0xFF))

private def pushCeh2RecordBA (ba : ByteArray) (tag : UInt32) (words : Array UInt32) : ByteArray :=
  Id.run do
    let mut out := pushU32LEBA (pushU32LEBA ba tag) (UInt32.ofNat (4 * words.size))
    for w in words do
      out := pushU32LEBA out w
    return out

private def encodeCecHintsBA (ops : Array Ceh2Op) : ByteArray := Id.run do
  let mut ba := pushU32LEBA (pushU32LEBA (ByteArray.emptyWithCapacity (8 + 32 * ops.size))
    ceh2Magic) (UInt32.ofNat ops.size)
  for op in ops do
    match op with
    | .strash stopNode =>
      ba := pushCeh2RecordBA ba cecOpStrash #[UInt32.ofNat stopNode]
    | .equivSat target refLit flags cone =>
      let mut ws : Array UInt32 := Array.mkEmpty (4 + cone.length)
      ws := ws.push (UInt32.ofNat target)
      ws := ws.push refLit
      ws := ws.push flags
      ws := ws.push (UInt32.ofNat cone.length)
      for nd in cone do ws := ws.push (UInt32.ofNat nd)
      ba := pushCeh2RecordBA ba cecOpEquivSat ws
    | .outputSat cone =>
      let mut ws : Array UInt32 := Array.mkEmpty (1 + cone.length)
      ws := ws.push (UInt32.ofNat cone.length)
      for nd in cone do ws := ws.push (UInt32.ofNat nd)
      ba := pushCeh2RecordBA ba cecOpOutputSat ws
    | .cexPi piBits =>
      let mut ws : Array UInt32 := Array.mkEmpty (1 + piBits.size)
      ws := ws.push (UInt32.ofNat piBits.size)
      for w in piBits do ws := ws.push w
      ba := pushCeh2RecordBA ba cecOpCexPi ws
    | other =>
      ba := ba ++ ByteArray.mk (encodeCeh2Op other).toArray
  return ba

private def collectPairFullCone (nPi : Nat) (nodes : Array (UInt32 × UInt32))
    (tW rW : UInt32) : Array Nat := Id.run do
  let mut vis : Std.HashSet Nat := {}
  let mut stk : Array Nat := #[]
  let tNd := (tW >>> 1).toNat
  let rNd := (rW >>> 1).toNat
  if tNd > nPi then stk := stk.push tNd
  if rNd > nPi then stk := stk.push rNd
  while !stk.isEmpty do
    let nd := stk.back!; stk := stk.pop
    if vis.contains nd then continue
    vis := vis.insert nd
    let (l0, l1) := nodes[nd - (nPi + 1)]!
    let n0 := (l0 >>> 1).toNat
    let n1 := (l1 >>> 1).toNat
    if n0 > nPi && !vis.contains n0 then stk := stk.push n0
    if n1 > nPi && !vis.contains n1 then stk := stk.push n1
  return (vis.toList.toArray).qsort (· < ·)

/-- Build untrusted `CEH2` guidance hints (`strash` + per-output COI `.equivSat` merges +
`.outputSat`) so verified x86-64 `cecProc` solves multi-thousand-FF step miters in one call. -/
def buildOutputFraigHintsBA (prob : CecProb) : ByteArray × Nat × Nat := Id.run do
  let nPi := prob.orig.A
  let nGates := prob.orig.nodes.size
  let origLen := nPi + 1 + nGates
  let mut newNodes : Array (UInt32 × UInt32) := Array.mkEmpty (nGates + 4 * prob.outs.length + 1)
  let mut ht : Std.HashMap (UInt32 × UInt32) UInt32 := {}
  let mut subst : Array UInt32 := Array.ofFn (n := origLen) fun i =>
    if i.1 ≤ nPi then UInt32.ofNat (2 * i.1) else 0
  let mkAnd (nodes : Array (UInt32 × UInt32)) (hmap : Std.HashMap (UInt32 × UInt32) UInt32)
      (lhs rhs : UInt32) :
      Array (UInt32 × UInt32) × Std.HashMap (UInt32 × UInt32) UInt32 × UInt32 :=
    if lhs == 0 || rhs == 0 then (nodes, hmap, 0)
    else if lhs == 1 then (nodes, hmap, rhs)
    else if rhs == 1 then (nodes, hmap, lhs)
    else if lhs == rhs then (nodes, hmap, lhs)
    else if lhs == (rhs ^^^ 1) then (nodes, hmap, 0)
    else
      let (l, r) := if lhs > rhs then (rhs, lhs) else (lhs, rhs)
      match hmap.get? (l, r) with
      | some lit => (nodes, hmap, lit)
      | none =>
        let nid := nPi + 1 + nodes.size
        let lit := UInt32.ofNat (2 * nid)
        (nodes.push (l, r), hmap.insert (l, r) lit, lit)
  let substLitFast (sub : Array UInt32) (l : UInt32) : UInt32 :=
    (sub[(l >>> 1).toNat]!) ^^^ (l &&& 1)
  for i in [0:nGates] do
    let g := nPi + 1 + i
    let (l0, l1) := prob.orig.nodes[i]!
    let (nn', ht', tW) := mkAnd newNodes ht (substLitFast subst l0) (substLitFast subst l1)
    newNodes := nn'; ht := ht'; subst := subst.set! g tW
  let mut ops : Array Ceh2Op := #[.strash origLen]
  let mut nMerges : Nat := 0
  let mut maxCone : Nat := 0
  for (ol, or_) in prob.outs do
    let nl := substLitFast subst ol
    let nr := substLitFast subst or_
    if nl == nr then continue
    let lNd := (ol >>> 1).toNat
    let rNd := (or_ >>> 1).toNat
    let target? : Option (Nat × UInt32) :=
      if rNd > nPi then some (rNd, nl ^^^ (or_ &&& 1))
      else if lNd > nPi then some (lNd, nr ^^^ (ol &&& 1))
      else none
    if let some (target, rW) := target? then
      let tW := subst[target]!
      if tW != rW then
        let cone := collectPairFullCone nPi newNodes tW rW
        if cone.size > maxCone then maxCone := cone.size
        ops := ops.push (.equivSat target rW 0 cone.toList)
        subst := subst.set! target rW
        nMerges := nMerges + 1
  -- Shadow foldMiterXor for any residual outputs (empty cone when all outputs merged!)
  let mut acc : UInt32 := 0
  for (ol, or_) in prob.outs do
    let nl := substLitFast subst ol
    let nr := substLitFast subst or_
    let (nn1, ht1, nab) := mkAnd newNodes ht nl nr
    let (nn2, ht2, naNb) := mkAnd nn1 ht1 (nl ^^^ 1) (nr ^^^ 1)
    let (nn3, ht3, x) := mkAnd nn2 ht2 (nab ^^^ 1) (naNb ^^^ 1)
    let (nn4, ht4, nand) := mkAnd nn3 ht3 (acc ^^^ 1) (x ^^^ 1)
    newNodes := nn4; ht := ht4; acc := nand ^^^ 1
  let outCone := if (acc >>> 1).toNat > nPi then collectPairFullCone nPi newNodes acc 0 else #[]
  ops := ops.push (.outputSat outCone.toList)
  return (encodeCecHintsBA ops, nMerges, maxCone)

private def nextRand64Oss (s : UInt64) : UInt64 :=
  let s1 := s ^^^ (s >>> 12)
  let s2 := s1 ^^^ (s1 <<< 25)
  s2 ^^^ (s2 >>> 27)

/-- Synthesize a `CEH2` `.cexPi` counterexample hint for a negative-control mutant via 64-way
simulation so verified x86-64 `cecProc` returns `rc = 10` (SAT) in `< 1 ms`. -/
def findCexHints64BA (p : CecProb) (rounds : Nat := 32) : ByteArray := Id.run do
  let nPi := p.orig.A
  let nG := p.orig.nodes.size
  let mut rng : UInt64 := 0x9e3779b97f4a7c15
  for round in [0:rounds] do
    let mut vals : Array UInt64 := Array.replicate (nPi + 1 + nG) 0
    for k in [0:nPi] do
      rng := nextRand64Oss rng
      let w : UInt64 :=
        if round % 4 == 1 then rng ||| nextRand64Oss rng
        else if round % 4 == 2 then rng &&& nextRand64Oss rng
        else rng
      vals := vals.set! (k + 1) w
    for i in [0:nG] do
      let (la, lb) := p.orig.nodes[i]!
      let va := vals.getD (la >>> 1).toNat 0
      let vb := vals.getD (lb >>> 1).toNat 0
      let ea := if (la &&& 1) == 1 then ~~~va else va
      let eb := if (lb &&& 1) == 1 then ~~~vb else vb
      vals := vals.set! (nPi + 1 + i) (ea &&& eb)
    let mut diff : UInt64 := 0
    for (l1, l2) in p.outs do
      let v1 := vals.getD (l1 >>> 1).toNat 0
      let v2 := vals.getD (l2 >>> 1).toNat 0
      let e1 := if (l1 &&& 1) == 1 then ~~~v1 else v1
      let e2 := if (l2 &&& 1) == 1 then ~~~v2 else v2
      diff := diff ||| (e1 ^^^ e2)
    if diff != 0 then
      let mut lane : Nat := 0
      for b in [0:64] do
        if ((diff >>> b.toUInt64) &&& 1) == 1 then lane := b; break
      let nWords := (nPi + 31) / 32
      let mut piWords : Array UInt32 := Array.replicate nWords 0
      for k in [0:nPi] do
        let w := vals.getD (k + 1) 0
        if ((w >>> lane.toUInt64) &&& 1) == 1 then
          let wi := k / 32
          let bit := (1 : UInt32) <<< (k % 32).toUInt32
          piWords := piWords.set! wi (piWords[wi]! ||| bit)
      return encodeCecHintsBA #[.cexPi piWords]
  return .empty

/-- Read one pinned netlist once and attest its SHA-256 in-process via verified x86-64
`NativeHmacHkdf.sha256HashProc`, declaring `<ns>.<pfx>_bytes` and `<ns>.<pfx>_sha256_verified`. -/
def readAndAttestSha256 (ns : Name) (pfx fileName : String) :
    MetaM (ByteArray × OssSynthPin) := do
  let (bytes, pin) ← readOssBusNetlist fileName false
  let (shaRes, hShaPost) ← Core.withCurrHeartbeats <|
    LeanQbe.Attest.runExec (mkConst ``sha256HashProc) #[bytes] {}
  unless shaRes.rc == 1 && shaRes.outputs.size == 1 do
    throwError "OssBusChanCommon [{pfx}]: sha256HashProc failed (rc={shaRes.rc})"
  let expectedBytes := hexToBytes32Meta pin.sha256Hex
  unless shaRes.outputs[0]!.toList == expectedBytes do
    throwError "OssBusChanCommon [{pfx}]: SHA-256 mismatch against pinned {pin.fileName}"
  Core.withCurrHeartbeats do
    let parts ← Tier1.PostKit.destructNativePost hShaPost 1 (some 1)
    let msgSb := parts.inSbs[0]!
    let outSb := (parts.outSbs?.getD #[])[0]!
    let expectedE := mkApp (mkConst ``hexToBytes32) (mkStrLit pin.sha256Hex)
    let hOutTy ← mkEq (mkApp (mkConst ``SizedBytes.toList) outSb) expectedE
    let hOut := mkApp2 (mkConst ``id [.zero]) hOutTy (← mkEqRefl expectedE)
    let bytesC ← addDefC (ns ++ Name.mkSimple s!"{pfx}_bytes") (mkConst ``SizedBytes) msgSb
    let shaPrf := mkApp6 (mkConst ``ossSha256Digest_eq_of_runExecPost)
      bytesC outSb parts.rcE expectedE hShaPost hOut
    let shaTy ← mkEq
      (mkApp (mkConst ``sha256Digest) (mkApp (mkConst ``SizedBytes.toList) bytesC)) expectedE
    let _ ← addThmC (ns ++ Name.mkSimple s!"{pfx}_sha256_verified") shaTy shaPrf
  return (bytes, pin)

/-- Run verified x86-64 `cecProc` on a large `SizedBytes` step miter (`rc = 20` UNSAT) and a
1-bit flipped negative-control mutant (`rc = 10` SAT), declaring `<ns>.<pfx>_miter_equiv`,
`<ns>.<pfx>_netlist_equiv`, and `<ns>.<pfx>_mutant_nonequiv`. -/
def certifyLargeChannelX64 {In State Out : QType}
    (ns : Name) (pfx fileName top : String) (multiClk : Bool)
    (inE stE outE modE modWfE : Lean.Expr) (qMod : QSeqModule In State Out)
    (mapTick : String → ClockPolarity → Except String (List String))
    (mapPi : String → Nat → Except String (Option (List String × Nat)))
    (mapPo : List String → Nat → Except String (String × Nat))
    (buildRMap : Std.HashMap (String × Nat) Nat → Array (List String × Nat) →
      Except String RMap)
    (withMutant : Bool := true) : MetaM Unit := do
  let t0 ← IO.monoMsNow
  let (bytes, _) ← readAndAttestSha256 ns pfx fileName
  let d ← IO.ofExcept <| parseDesign (String.fromUTF8! bytes)
  let some m := d.modules.find? (·.name == top) | throwError "missing module {top}"
  let (piKeys, poKeys) ← IO.ofExcept <| collectPortBitKeys m
  let (nlRaw, rpt) ← IO.ofExcept <|
    if multiClk then elaborateModuleMultiClock m genericCellLib
    else elaborateModule m genericCellLib
  let domains := if multiClk then nlRaw.clockDomains else #[]
  let nl ← IO.ofExcept <|
    reorderElabGeneric In Out nlRaw piKeys poKeys domains multiClk mapTick mapPi mapPo
  unless Backend.fastCheckElabWf nl do throwError "{pfx}: fastCheckElabWf failed"
  let some gImpl := fastElabToAigerSeq nl | throwError "{pfx}: fastElabToAigerSeq failed"
  let some gGold := fastCompileQSeqToAigSeq qMod
    | throwError "{pfx}: fastCompileQSeqToAigSeq failed"
  let rm ← IO.ofExcept <| buildRMap (buildQBitMap rpt) (flattenLeafBitPathsArr State)
  unless checkRMapWf rm gImpl.I gImpl.L gGold.L do throwError "{pfx}: checkRMapWf failed"
  let (prob, _, _) ← IO.ofExcept <| NativeWitnessEmit.fastBuildStepMiterProb gImpl gGold rm
  let probBA := encodeCecProbBA prob
  let (hintsBA, nMerges, maxCone) := buildOutputFraigHintsBA prob
  let tPrep ← IO.monoMsNow
  let procE := mkApp (mkConst ``cecProc) (mkNatLit cecWorkCapOss)
  let (res, hPost) ← Core.withCurrHeartbeats <|
    LeanQbe.Attest.runExec procE #[probBA, hintsBA] {}
  unless res.rc == 20 do
    throwError "OssBusChanCommon [{pfx}]: cecProc returned rc={res.rc} \
(expected 20, merges={nMerges}, maxCone={maxCone})"
  let tCec ← IO.monoMsNow
  Core.withCurrHeartbeats do
    let parts ← Tier1.PostKit.destructNativePost hPost 2
    let sb0E := parts.inSbs[0]!
    let sb1E := parts.inSbs[1]!
    let outsE := parts.outsE
    let probSbC ← addDefC (ns ++ Name.mkSimple s!"{pfx}_prob_sb") (mkConst ``SizedBytes) sb0E
    let miterPrf := mkAppN (mkConst ``miterEquiv_exists_of_cecPost) #[probSbC, sb1E, outsE, hPost]
    let miterC ← addThmC (ns ++ Name.mkSimple s!"{pfx}_miter_equiv")
      (← inferType miterPrf) miterPrf
    let eqPrf := mkAppN (mkConst ``elabNetlist_traceEquiv_quartzSeq_of_probSb)
      #[inE, stE, outE, modE, modWfE, probSbC, miterC]
    let _ ← addThmC (ns ++ Name.mkSimple s!"{pfx}_netlist_equiv") (← inferType eqPrf) eqPrf
  let mut mutMsg := ""
  if withMutant then
    let gMut := { gGold with outs := gGold.outs.set! 0 (gGold.outs[0]! ^^^ 1) }
    let (probMut, _, _) ← IO.ofExcept <| NativeWitnessEmit.fastBuildStepMiterProb gImpl gMut rm
    let mutHintsBA := findCexHints64BA probMut
    let (resMut, hMutPost) ← Core.withCurrHeartbeats <|
      LeanQbe.Attest.runExec procE #[encodeCecProbBA probMut, mutHintsBA] {}
    unless resMut.rc == 10 do
      throwError "OssBusChanCommon [{pfx}]: mutant cecProc returned rc={resMut.rc} (expected 10)"
    Core.withCurrHeartbeats do
      let mParts ← Tier1.PostKit.destructNativePost hMutPost 2
      let mSbC ← addDefC (ns ++ Name.mkSimple s!"{pfx}_mut_prob_sb") (mkConst ``SizedBytes)
        mParts.inSbs[0]!
      let mPrf := mkAppN (mkConst ``miterNonEquiv_exists_of_cecPost)
        #[mSbC, mParts.inSbs[1]!, mParts.outsE, hMutPost]
      let _ ← addThmC (ns ++ Name.mkSimple s!"{pfx}_mutant_nonequiv") (← inferType mPrf) mPrf
    mutMsg := " + MUTANT SAT rc=10"
  let tEnd ← IO.monoMsNow
  IO.println s!"OssBusLiveChan [{pfx}]: PASS UNSAT rc=20{mutMsg} | \
impl(L={gImpl.L},A={gImpl.A}) gold(L={gGold.L},A={gGold.A}) \
miter(G={prob.orig.nodes.size},O={prob.outs.length},merges={nMerges},maxCone={maxCone}) | \
prep={tPrep - t0}ms cec={tCec - tPrep}ms mut={tEnd - tCec}ms"

end

end Bao1xOssBusNetlist.OssBusChanCommon
