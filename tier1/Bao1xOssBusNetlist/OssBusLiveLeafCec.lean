/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Bao1xOssBusNetlist.OssBusProjHelpers
import Tier1.Host.CecX64
import LeanQbe.T.Amd64.Examples.NativeHmacHkdf
import LeanQbe.T.Amd64.Examples.NativeWordAig
import LeanQbe.T.Amd64.Examples.NativeElabAig
import LeanQbe.T.Amd64.Examples.NativeVerilogSpan
meta import Lean
meta import LeanQbeAttest
meta import Tier1.PostKit
meta import Tier1.Host.CecX64
meta import LeanQbe.T.Amd64.Examples.NativeHmacHkdf
meta import LeanQbe.T.Amd64.Examples.NativeWordAig
meta import LeanQbe.T.Amd64.Examples.NativeElabAig
meta import LeanQbe.T.Amd64.Examples.NativeVerilogSpan
meta import Bao1xOssBusNetlist.OssBusProjHelpers

/-!
# Opt-In Live Zero-Gap x86-64 JIT CEC: `ahb2apb_bio_sfr` (`84` FF) + `axil_cdc` (`322` FF)

1. `ahb2apb_bio_sfr_gl.v` (`84` FF) ≡ `OssBus.Ahb2Apb.qAhb2Apb 0x124000#24` (`rc = 20` UNSAT,
   full kernel-checked zero-gap `TraceEquiv` + structurally linked 1-bit mutant `rc = 10` SAT).
2. `axil_cdc_gl.v` (`322` FF, dual-clock `s_clk`/`m_clk`) ≡ `Bio.Arch.Axil.Cdc.qAxilCdc` (`330` FF,
   closed projected zero-gap over all 5 verified x86-64 JIT images + structurally linked 1-bit
   mutant `rc = 10` SAT; ZERO open hypotheses).
3. Verified x86-64 `NativeHmacHkdf.sha256HashProc` SHA-256 attestation on both netlists + inline
   axiom audit (`imgs = 5`, `flat = 0`, strictly `<= std3` + pinned `_native_obs`).
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option leanqbe.exec.policy "auto"
set_option leanqbe.exec.interpFuel 200000000

namespace Bao1xOssBusNetlist.OssBusLiveLeafCec

open Lean Lean.Meta
open LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.HmacHkdf
open LeanQbe.T.Examples.Cec.Ref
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
open Bao1xOssBusNetlist.OssBusChanCommon
open Bao1xOssBusNetlist.OssBusWordPkgs
open Bao1xOssBusNetlist.OssBusZeroGap
open Bao1xOssBusNetlist.OssBusProjHelpers
open JitCecCore

meta section

private def liveNs : Name := `Bao1xOssBusNetlist.OssBusLiveLeafCec.Live

private def axilReqPortMap (pfx : String) (pNm : String) : Option (List String) :=
  if pNm == pfx ++ "awaddr" then some ["aw", "addr"]
  else if pNm == pfx ++ "awprot" then some ["aw", "prot"]
  else if pNm == pfx ++ "awvalid" then some ["aw", "valid"]
  else if pNm == pfx ++ "wdata" then some ["w", "data"]
  else if pNm == pfx ++ "wstrb" then some ["w", "strb"]
  else if pNm == pfx ++ "wvalid" then some ["w", "valid"]
  else if pNm == pfx ++ "bready" then some ["bready"]
  else if pNm == pfx ++ "araddr" then some ["ar", "addr"]
  else if pNm == pfx ++ "arprot" then some ["ar", "prot"]
  else if pNm == pfx ++ "arvalid" then some ["ar", "valid"]
  else if pNm == pfx ++ "rready" then some ["rready"]
  else none

private def axilRspPortMap (pfx : String) (pNm : String) : Option (List String) :=
  if pNm == pfx ++ "awready" then some ["awready"]
  else if pNm == pfx ++ "wready" then some ["wready"]
  else if pNm == pfx ++ "bresp" then some ["b", "resp"]
  else if pNm == pfx ++ "bvalid" then some ["b", "valid"]
  else if pNm == pfx ++ "arready" then some ["arready"]
  else if pNm == pfx ++ "rdata" then some ["r", "data"]
  else if pNm == pfx ++ "rresp" then some ["r", "resp"]
  else if pNm == pfx ++ "rvalid" then some ["r", "valid"]
  else none

private def axilReqPortOfPath (pfx : String) : List String → Option String
  | ["aw", "addr"] => some (pfx ++ "awaddr") | ["aw", "prot"] => some (pfx ++ "awprot")
  | ["aw", "valid"] => some (pfx ++ "awvalid") | ["w", "data"] => some (pfx ++ "wdata")
  | ["w", "strb"] => some (pfx ++ "wstrb") | ["w", "valid"] => some (pfx ++ "wvalid")
  | ["bready"] => some (pfx ++ "bready") | ["ar", "addr"] => some (pfx ++ "araddr")
  | ["ar", "prot"] => some (pfx ++ "arprot") | ["ar", "valid"] => some (pfx ++ "arvalid")
  | ["rready"] => some (pfx ++ "rready") | _ => none

private def axilRspPortOfPath (pfx : String) : List String → Option String
  | ["awready"] => some (pfx ++ "awready") | ["wready"] => some (pfx ++ "wready")
  | ["b", "resp"] => some (pfx ++ "bresp") | ["b", "valid"] => some (pfx ++ "bvalid")
  | ["arready"] => some (pfx ++ "arready") | ["r", "data"] => some (pfx ++ "rdata")
  | ["r", "resp"] => some (pfx ++ "rresp") | ["r", "valid"] => some (pfx ++ "rvalid")
  | _ => none

private def buildAhb2ApbBijectiveRMap (rpt : ClockTraceReport) : Except String RMap := do
  let stMap := buildPathBitIndexMap Ahb2ApbState.qtype
  let arr := rpt.flops.toArray
  let mut es : Array RMapEntry := Array.mkEmpty arr.size
  for tf in arr do
    let nm := cleanYosysName tf.qBit.name
    let b := tf.qBit.bit
    let gp : List String := match nm with
      | "fsm0" => ["fsm"]
      | "pstrb" => ["pstrbLo"]
      | other => [other]
    let some gIdx := stMap.get? (gp, b)
      | .error s!"ahb2apb unknown flop `{nm}[{b}]`"
    es := es.push (.goldBit gIdx false)
  .ok { entries := es, piConsts := [] }

private def buildAxilCdcRMap (qMap : Std.HashMap (String × Nat) Nat)
    (stPaths : Array (List String × Nat)) : Except String RMap := do
  let mut es : Array RMapEntry := Array.mkEmpty stPaths.size
  for (gp, gb) in stPaths do
    let key? : Option (String × Nat) := match gp with
      | [_, "sDom", "m_clkmode_0"] => some ("axil_cdc_rd_inst.m_clkmode[0]", gb)
      | [_, "sDom", "m_clkmode_1"] => some ("axil_cdc_rd_inst.m_clkmode[1]", gb)
      | [_, "mDom", "s_clkmode_0"] => some ("axil_cdc_rd_inst.s_clkmode[0]", gb)
      | [_, "mDom", "s_clkmode_1"] => some ("axil_cdc_rd_inst.s_clkmode[1]", gb)
      | ["wr", "sDom", "s_axil_bresp_reg"] => some ("s_axil_bresp", gb)
      | ["wr", "sDom", "s_axil_bvalid_reg"] => some ("s_axil_bvalid", gb)
      | ["wr", "mDom", "m_axil_awaddr_reg"] => some ("m_axil_awaddr", gb)
      | ["wr", "mDom", "m_axil_awprot_reg"] => some ("m_axil_awprot", gb)
      | ["wr", "mDom", "m_axil_awvalid_reg"] => some ("m_axil_awvalid", gb)
      | ["wr", "mDom", "m_axil_wdata_reg"] => some ("m_axil_wdata", gb)
      | ["wr", "mDom", "m_axil_wstrb_reg"] => some ("m_axil_wstrb", gb)
      | ["wr", "mDom", "m_axil_wvalid_reg"] => some ("m_axil_wvalid", gb)
      | ["rd", "sDom", "s_axil_rdata_reg"] => some ("s_axil_rdata", gb)
      | ["rd", "sDom", "s_axil_rresp_reg"] => some ("s_axil_rresp", gb)
      | ["rd", "sDom", "s_axil_rvalid_reg"] => some ("s_axil_rvalid", gb)
      | ["rd", "mDom", "m_axil_araddr_reg"] => some ("m_axil_araddr", gb)
      | ["rd", "mDom", "m_axil_arprot_reg"] => some ("m_axil_arprot", gb)
      | ["rd", "mDom", "m_axil_arvalid_reg"] => some ("m_axil_arvalid", gb)
      | ["wr", _, fld] => some (s!"axil_cdc_wr_inst.{fld}", gb)
      | ["rd", _, fld] => some (s!"axil_cdc_rd_inst.{fld}", gb)
      | _ => none
    let some key := key? | .error s!"axil_cdc bad path {gp}"
    es := es.push (← lookupFlop qMap key)
  .ok { entries := es, piConsts := [] }

end

public section

-- 1. `ahb2apb_bio_sfr_gl.v` (84 FF) vs `qAhb2Apb 0x124000#24` (full kernel-checked zero-gap)
set_option maxHeartbeats 700000 in
run_meta do
  let t0 ← IO.monoMsNow
  let (bytes, _) ← readAndAttestSha256 liveNs "ahb2apb" ahb2ApbSynthPin.fileName
  let d ← IO.ofExcept <| parseDesign (String.fromUTF8! bytes)
  let some m := d.modules.find? (·.name == "ahb2apb_bio_sfr") | throwError "missing ahb2apb"
  let (piKeys, poKeys) ← IO.ofExcept <| collectPortBitKeys m
  let (nlRaw, rpt) ← IO.ofExcept <| elaborateModule m genericCellLib
  let nl ← IO.ofExcept <| reorderElabGeneric Ahb2ApbIn.qtype Ahb2ApbOut.qtype nlRaw piKeys poKeys
    #[] false (fun _ _ => .error "no ticks")
    (fun pNm b =>
      if pNm == "sys_clk" then .ok none
      else if pNm == "sys_rst" then .ok (some (["rst"], 0))
      else .ok (some ([pNm], b)))
    (fun gp gb => match gp with | [nm] => .ok (nm, gb) | _ => .error s!"po {gp}")
  let qMod := qAhb2Apb 0x124000#24
  let some gGold := fastCompileQSeqToAigSeq qMod | throwError "ahb2apb gGold failed"
  let some gImpl := fastElabToAigerSeq nl | throwError "ahb2apb gImpl failed"
  let rm ← IO.ofExcept <| buildAhb2ApbBijectiveRMap rpt
  let (fwd, inv, _) ← IO.ofExcept <|
    PackedPerm16k.rmapToCheckedSignedPerm rm Ahb2ApbState.qtype.size
  let rmPacked := rmapOfPackedPerm Ahb2ApbState.qtype.size fwd 0
  let (prob, _, _) ← IO.ofExcept <| NativeWitnessEmit.fastBuildStepMiterProb gGold gImpl rmPacked
  let nlE ← IO.ofExcept <| mkElabNetlistE nl
  let nlC ← addDefC (liveNs ++ `ahb2apb_elab) (mkConst ``ElabNetlist) nlE
  let g0C ← addDefC (liveNs ++ `ahb2apb_gold) (mkConst ``AigerSeq) (mkAigerSeqE gGold)
  let g1C ← addDefC (liveNs ++ `ahb2apb_impl) (mkConst ``AigerSeq) (mkAigerSeqE gImpl)
  let fwdC ← addDefC (liveNs ++ `ahb2apb_fwd) (mkConst ``PackedPerm16k) (mkPackedPermE fwd)
  let invC ← addDefC (liveNs ++ `ahb2apb_inv) (mkConst ``PackedPerm16k) (mkPackedPermE inv)
  let probC ← addDefC (liveNs ++ `ahb2apb_prob) (mkConst ``CecProb) (mkCecProbE prob)
  let baseE := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 24) (mkRawNatLit 0x124000)
  let modE := mkApp (mkConst ``qAhb2Apb) baseE
  let modWfE := mkApp (mkConst ``qAhb2Apb_wf) baseE
  let inE := mkConst ``Ahb2ApbIn.qtype
  let stE := mkConst ``Ahb2ApbState.qtype
  let outE := mkConst ``Ahb2ApbOut.qtype
  let stSzE := mkApp (mkConst ``QType.size) stE
  let hg0C ← addThmC (liveNs ++ `ahb2apb_gold_eq)
    (← mkEq (mkApp2 (mkConst ``checkAigSeqEq)
      (mkAppN (mkConst ``fastCompileQSeqToAigSeq) #[inE, stE, outE, modE]) g0C)
      (mkConst ``Bool.true))
    (mkBoolRefl (mkApp2 (mkConst ``checkAigSeqEq)
      (mkAppN (mkConst ``fastCompileQSeqToAigSeq) #[inE, stE, outE, modE]) g0C))
  let hnlWfC ← addThmC (liveNs ++ `ahb2apb_elab_wf)
    (← mkEq (mkApp (mkConst ``Backend.fastCheckElabWf) nlC) (mkConst ``Bool.true))
    (mkBoolRefl (mkApp (mkConst ``Backend.fastCheckElabWf) nlC))
  let hg1C ← addThmC (liveNs ++ `ahb2apb_impl_eq)
    (← mkEq (mkApp2 (mkConst ``checkAigSeqEq) (mkApp (mkConst ``fastElabToAigerSeq) nlC) g1C)
      (mkConst ``Bool.true))
    (mkBoolRefl (mkApp2 (mkConst ``checkAigSeqEq) (mkApp (mkConst ``fastElabToAigerSeq) nlC) g1C))
  let hPermC ← addThmC (liveNs ++ `ahb2apb_perm_ok)
    (← mkEq (mkApp3 (mkConst ``PackedPerm16k.checkPermBijective) stSzE fwdC invC)
      (mkConst ``Bool.true))
    (mkBoolRefl (mkApp3 (mkConst ``PackedPerm16k.checkPermBijective) stSzE fwdC invC))
  let rmE := mkApp3 (mkConst ``rmapOfPackedPerm) stSzE fwdC (mkRawNatLit 0)
  let hpC ← addThmC (liveNs ++ `ahb2apb_prob_eq)
    (← mkEq (mkApp2 (mkConst ``checkOptCecProbEq)
      (mkApp3 (mkConst ``Backend.fastBuildStepMiterProb) g0C g1C rmE) probC) (mkConst ``Bool.true))
    (mkBoolRefl (mkApp2 (mkConst ``checkOptCecProbEq)
      (mkApp3 (mkConst ``Backend.fastBuildStepMiterProb) g0C g1C rmE) probC))
  let hInLhs := mkApp2 (mkConst ``Array.size [.zero]) (mkConst ``Nat)
    (mkApp (mkConst ``ElabNetlist.piIds) nlC)
  let hIn ← addThmC (liveNs ++ `ahb2apb_in_eq)
    (← mkEq hInLhs (mkApp (mkConst ``QType.size) inE))
    (mkNatRefl hInLhs (mkApp (mkConst ``QType.size) inE))
  let hRegLhs := mkApp2 (mkConst ``Array.size [.zero]) (mkConst ``ElabFlop)
    (mkApp (mkConst ``ElabNetlist.flops) nlC)
  let hReg ← addThmC (liveNs ++ `ahb2apb_reg_eq)
    (← mkEq hRegLhs stSzE) (mkNatRefl hRegLhs stSzE)
  let hOutLhs := mkApp2 (mkConst ``Array.size [.zero]) (mkConst ``NetSig)
    (mkApp (mkConst ``ElabNetlist.poSigs) nlC)
  let hOut ← addThmC (liveNs ++ `ahb2apb_out_eq)
    (← mkEq hOutLhs (mkApp (mkConst ``QType.size) outE))
    (mkNatRefl hOutLhs (mkApp (mkConst ``QType.size) outE))
  let origBA := encodeCecProbBA prob
  let (hintsBA, nMerges, maxCone) := buildOutputFraigHintsBA prob
  let tPrep ← IO.monoMsNow
  let procE := mkApp (mkConst ``cecProc) (mkNatLit cecWorkCapOss)
  let (res, hPost) ← Core.withCurrHeartbeats <|
    LeanQbe.Attest.runExec procE #[origBA, hintsBA] {}
  unless res.rc == 20 do throwError "ahb2apb: cecProc returned rc={res.rc}"
  let tCec ← IO.monoMsNow
  let parts ← Tier1.PostKit.destructNativePost hPost 2
  let sb0E := parts.inSbs[0]!; let sb1E := parts.inSbs[1]!; let outsE := parts.outsE
  let hsb0 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) sb0E
    (mkApp (mkConst ``encodeCecProbSized) probC)
  let eqPrf := mkAppN (mkConst ``quartzSeq_bvTraceEquiv_elabNetlist_of_cecPost)
    #[inE, stE, outE, modE, modWfE, g0C, hg0C, nlC, hnlWfC, g1C, hg1C,
      hIn, hReg, hOut, fwdC, invC, hPermC, mkRawNatLit 0, probC, hpC,
      sb0E, sb1E, outsE, hsb0, hPost]
  let eqTy ← Core.withCurrHeartbeats <| inferType eqPrf
  let _ ← addThmC (liveNs ++ `ahb2apb_netlist_equiv) eqTy eqPrf
  -- Structurally linked 1-bit output-0 negative-control mutant (`rc = 10` SAT)
  let nG := prob.orig.nodes.size
  let out0Off := 20 + 8 * nG
  let (o0l, o0r) := prob.outs.head!
  let mutProb : CecProb := { prob with outs := (o0l ^^^ 1, o0r) :: prob.outs.tail! }
  let mutBA := encodeCecProbBA mutProb
  let (resMut, hMutPost) ← Core.withCurrHeartbeats <|
    LeanQbe.Attest.runExec procE #[mutBA, findCexHints64BA mutProb] {}
  unless resMut.rc == 10 do throwError "ahb2apb mutant: expected rc=10, got {resMut.rc}"
  let mParts ← Tier1.PostKit.destructNativePost hMutPost 2
  let mutSb := mParts.inSbs[0]!; let mutHintsSb := mParts.inSbs[1]!
  let origC ← addDefC (liveNs ++ `ahb2apb_orig_sb) (mkConst ``SizedBytes) sb0E
  let mutC ← addDefC (liveNs ++ `ahb2apb_mut_orig_sb) (mkConst ``SizedBytes) mutSb
  let preOutSb := Tier1.PostKit.mkSbLit (origBA.extract 0 out0Off)
  let out0Sb := Tier1.PostKit.mkSbLit (origBA.extract out0Off (out0Off + 4))
  let mutOut0Sb := Tier1.PostKit.mkSbLit (mutBA.extract out0Off (out0Off + 4))
  let postOutSb := Tier1.PostKit.mkSbLit (origBA.extract (out0Off + 4) origBA.size)
  let mkBlt (s : Lean.Expr) := Tier1.PostKit.mkDefEqRefl (mkConst ``Bool)
    (mkApp2 (mkConst ``Nat.blt)
      (mkApp2 (mkConst ``Nat.mul) (mkNatLit 8) (mkApp (mkConst ``SizedBytes.len) s))
      (mkNatLit 4294967296)) (mkConst ``Bool.true)
  let mkSp3 (a b c f : Lean.Expr) := mkAppN (mkConst ``ZeroGapSlice.sbConcat3_eq_of_fast)
    #[a, b, c, f, mkBlt a, mkBlt b,
      Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes)
        (mkApp2 (mkConst ``ZeroGapSlice.sbConcatFast) a
          (mkApp2 (mkConst ``ZeroGapSlice.sbConcatFast) b c)) f]
  let hPreLen := Tier1.PostKit.mkDefEqRefl (mkConst ``Nat)
    (mkApp (mkConst ``SizedBytes.len) preOutSb) (mkNatLit out0Off)
  let hFlip := Tier1.PostKit.mkDefEqRefl (mkConst ``UInt32)
    (mkApp2 (mkConst ``ZeroGapSlice.sbWord32) mutOut0Sb (mkNatLit 0))
    (← mkAppM ``HXor.hXor #[mkApp2 (mkConst ``ZeroGapSlice.sbWord32) out0Sb (mkNatLit 0),
      mkApp (mkConst ``UInt32.ofNat) (mkNatLit 1)])
  let mPrf := mkAppN (mkConst ``oss_mutant_nonequiv_linked)
    #[origC, mutC, mutHintsSb, preOutSb, out0Sb, mutOut0Sb, postOutSb, mParts.outsE,
      mkNatLit out0Off,
      Tier1.PostKit.mkSbValidProof preOutSb, Tier1.PostKit.mkSbValidProof out0Sb,
      Tier1.PostKit.mkSbValidProof mutOut0Sb, Tier1.PostKit.mkSbValidProof postOutSb,
      mkSp3 preOutSb out0Sb postOutSb sb0E, mkSp3 preOutSb mutOut0Sb postOutSb mutSb, hPreLen,
      Tier1.PostKit.mkDefEqRefl (mkConst ``Nat)
        (mkApp (mkConst ``SizedBytes.len) out0Sb) (mkNatLit 4),
      Tier1.PostKit.mkDefEqRefl (mkConst ``Nat)
        (mkApp (mkConst ``SizedBytes.len) mutOut0Sb) (mkNatLit 4), hFlip, hMutPost]
  let _ ← addThmC (liveNs ++ `ahb2apb_mutant_nonequiv) (← inferType mPrf) mPrf
  let tEnd ← IO.monoMsNow
  IO.println s!"OssBusLiveLeafCec [ahb2apb]: PASS ZERO-GAP UNSAT rc=20 + LINKED MUTANT SAT rc=10 \
| 84 FF, miter(G={prob.orig.nodes.size},O={prob.outs.length},merges={nMerges},maxCone={maxCone}) \
| prep={tPrep - t0}ms cec={tCec - tPrep}ms mut={tEnd - tCec}ms"

-- 2. `axil_cdc_gl.v` (322/330 FF) vs `qAxilCdc` (closed 5-image projected zero-gap + linked mutant)
set_option maxHeartbeats 700000 in
run_meta do
  let stInvE ← withLocalDeclD `q (mkApp (mkConst ``QType.interp) (mkConst ``AxilCdcState.qtype))
    fun qF => mkLambdaFVars #[qF]
      (mkApp (mkConst ``AxilCdcClkModeInv) (mkApp (mkConst ``AxilCdcState.ofQ) qF))
  let isC0E ← withLocalDeclD `_ (mkConst ``Nat) fun nF =>
    mkLambdaFVars #[nF] (mkConst ``Bool.false)
  certifyProjectedZeroGapNativeX64 liveNs "axil_cdc" axilCdcSynthPin.fileName "axil_cdc" true
    (mkConst ``AxilCdcIn.qtype) (mkConst ``AxilCdcState.qtype) (mkConst ``AxilCdcOut.qtype)
    (mkConst ``qAxilCdc) (mkConst ``qAxilCdc_wf) (mkConst ``axilCdcCert)
    stInvE (mkConst ``axilCdcClkModeInv_preserved)
    isC0E (mkConst ``axilCdcMergedTgt) (mkConst ``axilCdc_hConst0_vacuous)
    (mkConst ``axilCdc_hMerged) ``pkgAxilCdc qAxilCdc axilCdcCert
    (fun clk _ =>
      if clk == "s_clk" then .ok ["ticks", "tick_s_clk"]
      else if clk == "m_clk" then .ok ["ticks", "tick_m_clk"]
      else .error s!"clk {clk}")
    (fun pNm b =>
      if pNm == "s_clk" || pNm == "m_clk" then .ok none
      else if pNm == "s_rst" then .ok (some (["s", "s_rst"], 0))
      else if pNm == "m_rst" then .ok (some (["m", "m_rst"], 0))
      else if pNm == "clkmode" then .ok (some (["clkmode"], b))
      else if let some sub := axilReqPortMap "s_axil_" pNm then .ok (some ("s" :: "s" :: sub, b))
      else if let some sub := axilRspPortMap "m_axil_" pNm then .ok (some ("m" :: "m" :: sub, b))
      else .error s!"axil_cdc PI {pNm}")
    (fun gp gb => match gp with
      | "s" :: sub =>
        match axilRspPortOfPath "s_axil_" sub with | some p => .ok (p, gb) | none => .error "po"
      | "m" :: sub =>
        match axilReqPortOfPath "m_axil_" sub with | some p => .ok (p, gb) | none => .error "po"
      | _ => .error "po")
    buildAxilCdcRMap
    (fun g => !(160 ≤ g && g < 164) && !(245 ≤ g && g < 249))
    true

run_meta do
  let thms : List Name :=
    [ ``Live.ahb2apb_sha256_verified
    , ``Live.ahb2apb_netlist_equiv
    , ``Live.ahb2apb_mutant_nonequiv
    , ``Live.axil_cdc_zero_gap_verified
    , ``Live.axil_cdc_mutant_nonequiv ]
  let mut prf := mkConst thms.head!
  for nm in thms.tail! do prf ← mkAppM ``And.intro #[prf, mkConst nm]
  let bundleNm := liveNs ++ `leaf_all_verified
  let _ ← addThmC bundleNm (← inferType prf) prf
  let imgs ← LeanQbe.Attest.loadedImages
  let fms ← LeanQbe.Attest.loadedFlatModules
  unless imgs == 5 && fms == 0 do
    throwError "OssBusLiveLeafCec: expected imgs=5, flat=0, got ({imgs},{fms})"
  auditStd3PlusNativeObs [bundleNm] 10
  IO.println s!"OssBusLiveLeafCec AXIOM AUDIT OK: imgs={imgs}, flat={fms}, 2/2+2mut <= std3 + obs"

end

end Bao1xOssBusNetlist.OssBusLiveLeafCec
