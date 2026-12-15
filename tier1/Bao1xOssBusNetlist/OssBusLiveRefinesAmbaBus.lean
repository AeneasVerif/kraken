/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Bao1xOssBusNetlist.OssBusZeroGap
public import Bao1xOssBusNetlist.OssBusLiveChanCec
public import Bao1xOssBusNetlist.OssBusLiveDaricCec
public import Bao1xOssBusNetlist.OssBusLivePxbarCec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.RefinesAmbaBus
meta import Lean
meta import Bao1xNetlist.JitCecCore

/-!
# Closed Ground Zero-Gap Netlist → `AmbaBus.lean` Refinement (`OssBusLiveRefinesAmbaBus`)

Plugs LIVE 5-image verified x86-64 JIT gate-level zero-gap certificates (`NativeHmacHkdf`,
`NativeWordAig`, `NativeElabAig`, `NativeVerilogSpan`, `Tier1.Host.CecX64`) for the Yosys `0.65`
open-source Baochip-1x (`baochip/baochip-1x`, `oss-sim` @ `40a7b05be`) bus netlists directly into
`OssBus.RefinesAmbaBus` with **ZERO open netlist-linkage hypotheses**:

1. **`Live.synthesized_oss_path1_refines_ambaBus`**:
   Combines LIVE closed zero-gap `oss_pxbar_2x15_full_gl.v` (`4,892` FF, `rc = 20` UNSAT, SHA-256 +
   `VSP1` `ByteSpanNetlistSat`) and `oss_bio_chan_gl.v` (`2,607` FF projected dual-clock
   `sys_clk`/`p_clk`, `rc = 20` UNSAT, SHA-256 + `VSP1` `ByteSpanNetlistSat`) with
   `OssBus.ossBusNetlist_path1_refines_ambaBus` (`port = .sfr`, `bioPortBase24 .sfr = 0x124000#24`)
   to transfer universal Path 1 write (`store` + `commitOp`) AND read (`load`) refinement directly
   onto the synthesized gate-level netlists over unmodified `AmbaBus.lean`.
2. **`Live.synthesized_oss_path2_refines_ambaBus`**:
   Combines LIVE closed zero-gap `oss_ahb_to_ahb_sync_b1_gl.v` (`91` FF, `rc = 20` UNSAT, SHA-256 +
   `VSP1`) and `oss_ahb_to_apb_bio_mux_gl.v` (`56` FF, `rc = 20` UNSAT, SHA-256 + `VSP1`) with
   `OssBus.ossBusNetlist_path2_refines_ambaBus` to transfer universal Path 2 write (`store` +
   `commitOp`) AND read (`load`) refinement directly onto the gate-level netlists over unmodified
   `AmbaBus.lean`.
3. **`Live.oss_bus_all_11_netlists_verified`**:
   Closed ground summary bundling all 11 live verified x86-64 SHA-256 attestations (`16,193`
   verified gate-level flip-flops) and all 8 structurally linked negative-control mutants (`rc = 10`
   SAT).
-/

set_option autoImplicit false

namespace Bao1xOssBusNetlist.OssBusLiveRefinesAmbaBus

open LeanQbe.T.Examples.Crypto.HmacHkdf
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.ElabAigNative
open LeanQbe.T.Examples.Cec.VerilogSpanNative
open LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
open LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Artifacts
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.BioChannel
open Bao1xOssBusNetlist.OssBusChanCommon
open Bao1xOssBusNetlist.OssBusRefinesBridge
open Bao1xOssBusNetlist.OssBusZeroGap
open Bao1xOssBusNetlist.OssBusLiveLeafCec
open Bao1xOssBusNetlist.OssBusLiveAxi2AhbCec
open Bao1xOssBusNetlist.OssBusLiveBioChanCec
open Bao1xOssBusNetlist.OssBusLiveDaricCec
open Bao1xOssBusNetlist.OssBusLivePxbar1x9Cec
open Bao1xOssBusNetlist.OssBusLivePxbar2x9Cec
open Bao1xOssBusNetlist.OssBusLivePxbar2x15Cec

public section

namespace Live

/-- **100% CLOSED ZERO-HYPOTHESIS Ground Theorem — Path 1 Gate-Level OSS Bus
(`oss_pxbar_2x15_full_gl.v` `4,892` FF + `oss_bio_chan_gl.v` `2,607` FF) Refines Unmodified
`AmbaBus.lean` (`<= std3` + pinned `_native_obs`).** -/
theorem synthesized_oss_path1_refines_ambaBus
    (addr : BitVec 32) (off : BitVec 12)
    (hDec : decodeBioPort addr = some (.sfr, off)) (hAl : (addr &&& 3#32) = 0#32)
    (px0 : Pxbar2x15State) (hPxIdle : Pxbar2x15IdleInv px0)
    (ch0 : BioChanState) (hChIdle : BioChanIdleInv ch0) (hChDead : BioChanDeadBitsInv ch0)
    (b : AmbaBusState) (bio : BioSystem) :
    sha256Digest OssBusLivePxbar2x15Cec.Live.oss_pxbar_2x15_full_bytes.toList =
      hexToBytes32 ossPxbar2x15FullSynthPin.sha256Hex ∧
    sha256Digest OssBusLiveBioChanCec.Live.oss_bio_chan_bytes.toList =
      hexToBytes32 ossBioChanSynthPin.sha256Hex ∧
    ∃ (wPx : ElabAigWire) (emapPx : ElabToMiterMap) (hFlPx : wPx.nFlop = Pxbar2x15State.qtype.size)
      (wCh : ElabAigWire) (emapCh : ElabToMiterMap) (hFlCh : wCh.nFlop = 2607),
      let pxRmap := PackedPerm16k.permFn OssBusLivePxbar2x15Cec.Live.oss_pxbar_2x15_full_perm_ok
      let pxInvBit := fun i : Fin Pxbar2x15State.qtype.size => (0 : Nat).testBit i.val
      let pxNet := siliconStepOfElabWireW (In := Pxbar2x15In.qtype) (Out := Pxbar2x15Out.qtype)
        wPx emapPx.poMap hFlPx (encodePhysPiOfEmap emapPx.piMap wPx.nPi)
      let chProj := rmProjSt (packedProjFn OssBusLiveBioChanCec.Live.oss_bio_chan_proj_bd)
      let chNet := siliconStepOfElabWireW (In := BioChanIn.qtype) (Out := BioChanOut.qtype)
        wCh emapCh.poMap hFlCh (encodePhysPiOfEmap emapCh.piMap wCh.nPi)
      let aPx0 := applyRMap pxRmap pxInvBit (Pxbar2x15State.qtype.pack px0.toQ)
      let aCh0 := applyRMap (fun i => i) (fun _ => false) (chProj ch0.toQ)
      parseElabAigWire OssBusLivePxbar2x15Cec.Live.oss_pxbar_2x15_full_elab_sb.toList = some wPx ∧
      parseElabToMiterMap OssBusLivePxbar2x15Cec.Live.oss_pxbar_2x15_full_emap_sb.toList =
        some emapPx ∧
      (∃ vPx : VerilogSpanWire,
        parseVerilogSpanWire OssBusLivePxbar2x15Cec.Live.oss_pxbar_2x15_full_vsp_sb.toList =
          some vPx ∧
        ∀ (inp : Bits wPx.nPi) (st : Bits wPx.nFlop),
          let ρ := encodeEnvRaw wPx.nPi wPx.nFlop inp st
          ByteSpanNetlistSat OssBusLivePxbar2x15Cec.Live.oss_pxbar_2x15_full_bytes.toList wPx vPx
            (fun id => wPx.toAig.evalLit ρ (wPx.netToLit.getD id 0))) ∧
      parseElabAigWire OssBusLiveBioChanCec.Live.oss_bio_chan_elab_sb.toList = some wCh ∧
      parseElabToMiterMap OssBusLiveBioChanCec.Live.oss_bio_chan_emap_sb.toList = some emapCh ∧
      (∃ vCh : VerilogSpanWire,
        parseVerilogSpanWire OssBusLiveBioChanCec.Live.oss_bio_chan_vsp_sb.toList = some vCh ∧
        ∀ (inp : Bits wCh.nPi) (st : Bits wCh.nFlop),
          let ρ := encodeEnvRaw wCh.nPi wCh.nFlop inp st
          ByteSpanNetlistSat OssBusLiveBioChanCec.Live.oss_bio_chan_bytes.toList wCh vCh
            (fun id => wCh.toAig.evalLit ρ (wCh.netToLit.getD id 0))) ∧
      Nonempty (BijectiveRMap Pxbar2x15State.qtype.size pxRmap) ∧
      -- Universal Path 1 WRITE transfer (`∀ data w pxInputs insPre insPost ...`)
      (∀ (data : BitVec 32) (w : Nat) (pxInputs : Nat → Pxbar2x15In)
        (insPre insPost : List BioChanIn),
        PxbarCleanWriteSched addr data 0xF#4 0#2 .sfr w pxInputs →
        BioChanCleanWriteSched ch0.a2a.cmd.read addr data 0xF#4 insPre insPost →
        (∀ e ∈ b.wq, !(e.2.sameKey (.write { addr := addr, data := data, strb := 0xF#4 }))) →
        ∀ (bio' : BioSystem) (imemLatch' : BitVec 32) (restartActive' : BitVec 4),
        let bw : BusWrite := { addr := addr, data := data, strb := 0xF#4 }
        let b1 := postWriteBusState b bw
        let b2 : AmbaBusState :=
          { b1 with wq := b.wq, imemLatch := imemLatch', restartActive := restartActive' }
        CommitOpSem b1 bio (.write bw) bio' imemLatch' restartActive' →
        let pxPostQ := qOssPxbar2x15Full.stateAt px0.toQ (fun k => (pxInputs k).toQ) (8 + w)
        let rPre  := runBioChan (bioPortBase24 .sfr) ch0 insPre
        let rPost := runBioChan (bioPortBase24 .sfr) rPre.1 insPost
        let nPre  := runNetStepList chNet aCh0 (insPre.map packBioChanIn)
        let nPost := runNetStepList chNet nPre.1 (insPost.map packBioChanIn)
        (∀ t, t ≤ 7 + w →
          netOutAt pxNet aPx0 (fun k => Pxbar2x15In.qtype.pack (pxInputs k).toQ) t =
            Pxbar2x15Out.qtype.pack
              (qOssPxbar2x15Full.outAt px0.toQ (fun k => (pxInputs k).toQ) t)) ∧
        Pxbar2x15IdleInv (Pxbar2x15State.ofQ pxPostQ) ∧
        netStateAt pxNet aPx0 (fun k => Pxbar2x15In.qtype.pack (pxInputs k).toQ) (8 + w) =
          applyRMap pxRmap pxInvBit (Pxbar2x15State.qtype.pack pxPostQ) ∧
        nPre.2 = rPre.2.map (fun o => BioChanOut.qtype.pack o.toQ) ∧
        nPost.2 = rPost.2.map (fun o => BioChanOut.qtype.pack o.toQ) ∧
        nPost.1 = applyRMap (fun i => i) (fun _ => false) (chProj rPost.1.toQ) ∧
        apbPClkAccessEvents (insPre ++ insPost) (rPre.2 ++ rPost.2) = [(1#1, off, data)] ∧
        (∀ o ∈ rPre.2, o.s.b.valid = 0#1) ∧
        (∃ o ∈ rPost.2, o.s.b.valid = 1#1 ∧ o.s.b.resp = 0#2) ∧
        BioChanIdleInv rPost.1 ∧ BioChanDeadBitsInv rPost.1 ∧
        AmbaBusStep (b, bio) (.store bw) (b1, bio) ∧
        AmbaBusStep (b1, bio) .tau (b2, bio')) ∧
      -- Universal Path 1 READ transfer (`∀ prdata w pxInputs insPre insPost ...`)
      (∀ (prdata : BitVec 32) (w : Nat) (pxInputs : Nat → Pxbar2x15In)
        (insPre insPost : List BioChanIn) (b' : AmbaBusState),
        PxbarCleanReadSched addr prdata 0#2 .sfr w pxInputs →
        BioChanCleanReadSched ch0.a2a.cmd.read addr prdata insPre insPost →
        BioApbReadSpec b bio addr prdata b' →
        let pxPostQ := qOssPxbar2x15Full.stateAt px0.toQ (fun k => (pxInputs k).toQ) (7 + w)
        let rPre  := runBioChan (bioPortBase24 .sfr) ch0 insPre
        let rPost := runBioChan (bioPortBase24 .sfr) rPre.1 insPost
        let nPre  := runNetStepList chNet aCh0 (insPre.map packBioChanIn)
        let nPost := runNetStepList chNet nPre.1 (insPost.map packBioChanIn)
        (∀ t, t ≤ 6 + w →
          netOutAt pxNet aPx0 (fun k => Pxbar2x15In.qtype.pack (pxInputs k).toQ) t =
            Pxbar2x15Out.qtype.pack
              (qOssPxbar2x15Full.outAt px0.toQ (fun k => (pxInputs k).toQ) t)) ∧
        Pxbar2x15IdleInv (Pxbar2x15State.ofQ pxPostQ) ∧
        netStateAt pxNet aPx0 (fun k => Pxbar2x15In.qtype.pack (pxInputs k).toQ) (7 + w) =
          applyRMap pxRmap pxInvBit (Pxbar2x15State.qtype.pack pxPostQ) ∧
        nPre.2 = rPre.2.map (fun o => BioChanOut.qtype.pack o.toQ) ∧
        nPost.2 = rPost.2.map (fun o => BioChanOut.qtype.pack o.toQ) ∧
        nPost.1 = applyRMap (fun i => i) (fun _ => false) (chProj rPost.1.toQ) ∧
        apbPClkAccessAddrEvents (insPre ++ insPost) (rPre.2 ++ rPost.2) = [(0#1, off)] ∧
        (∀ o ∈ rPre.2, o.s.r.valid = 0#1) ∧
        (∃ o ∈ rPost.2, o.s.r.valid = 1#1 ∧ o.s.r.data = prdata ∧ o.s.r.resp = 0#2) ∧
        BioChanIdleInv rPost.1 ∧ BioChanDeadBitsInv rPost.1 ∧
        AmbaBusStep (b, bio) (.load addr 32 prdata true) (b', bio)) := by
  obtain ⟨wPx, emapPx, hFlPx, hElabPx, hMapPx, hBijPx, hPxEq, hShaPx, hVspPx⟩ :=
    OssBusLivePxbar2x15Cec.Live.oss_pxbar_2x15_full_zero_gap_verified
  obtain ⟨wCh, emapCh, hFlCh, hElabCh, hMapCh, hChEq, hShaCh, hVspCh⟩ :=
    OssBusLiveBioChanCec.Live.oss_bio_chan_zero_gap_verified
  have hChDeadQ : BioChanDeadBitsInv (BioChanState.ofQ ch0.toQ) := by
    rw [BioChanState.ofQ_toQ]; exact hChDead
  have hRef := ossBusNetlist_path1_refines_ambaBus addr .sfr off hDec hAl
    hPxEq px0 hPxIdle
    (applyRMap (PackedPerm16k.permFn OssBusLivePxbar2x15Cec.Live.oss_pxbar_2x15_full_perm_ok)
      (fun i => (0 : Nat).testBit i.val) (Pxbar2x15State.qtype.pack px0.toQ))
    trivial rfl
    hChEq ch0 hChIdle
    (applyRMap (fun i => i) (fun _ => false)
      (rmProjSt (packedProjFn OssBusLiveBioChanCec.Live.oss_bio_chan_proj_bd) ch0.toQ))
    hChDeadQ rfl (fun _ _ => trivial) b bio
  refine ⟨hShaPx, hShaCh, wPx, emapPx, hFlPx, wCh, emapCh, hFlCh,
    hElabPx, hMapPx, hVspPx, hElabCh, hMapCh, hVspCh, hBijPx, ?_, ?_⟩
  · intro data w pxInputs insPre insPost hPxS hChS hNoP bio' imL' rstA' bw b1 b2 hSem
    have h := hRef.1 data w pxInputs insPre insPost hPxS (fun _ _ => trivial) hChS hNoP
      bio' imL' rstA' hSem
    refine ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
      ?_, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    simpa [BioChanState.ofQ_toQ] using h.2.2.2.2.2.2.2.2.2.2.2.1
  · intro prdata w pxInputs insPre insPost b' hPxS hChS hRd
    have h := hRef.2 prdata w pxInputs insPre insPost b' hPxS (fun _ _ => trivial) hChS hRd
    refine ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
      ?_, h.2.2.2.2.2.2.2.2.2.2.2.2⟩
    simpa [BioChanState.ofQ_toQ] using h.2.2.2.2.2.2.2.2.2.2.2.1

/-- **100% CLOSED ZERO-HYPOTHESIS Ground Theorem — Path 2 Gate-Level Daric OSS Bridges
(`oss_ahb_to_ahb_sync_b1_gl.v` `91` FF + `oss_ahb_to_apb_bio_mux_gl.v` `56` FF) Refine Unmodified
`AmbaBus.lean` (`<= std3` + pinned `_native_obs`).** -/
theorem synthesized_oss_path2_refines_ambaBus
    (addr : BitVec 32) (port : BioPort) (off : BitVec 12)
    (hDec : decodeBioPort addr = some (port, off)) (hAl : (addr &&& 3#32) = 0#32)
    (stApb0 : OssAhbToApbState) (hApbIdle : stApb0.state_q = 0#3)
    (b : AmbaBusState) (bio : BioSystem) :
    sha256Digest OssBusLiveDaricCec.Live.oss_ahb_to_ahb_sync_b1_bytes.toList =
      hexToBytes32 ossAhbToAhbSyncB1SynthPin.sha256Hex ∧
    sha256Digest OssBusLiveDaricCec.Live.oss_ahb_to_apb_bio_mux_bytes.toList =
      hexToBytes32 ossAhbToApbBioMuxSynthPin.sha256Hex ∧
    ∃ (wSy : ElabAigWire) (emapSy : ElabToMiterMap)
      (hFlSy : wSy.nFlop = OssAhbToAhbSyncState.qtype.size)
      (wAp : ElabAigWire) (emapAp : ElabToMiterMap)
      (hFlAp : wAp.nFlop = OssAhbToApbState.qtype.size),
      let syRmap := PackedPerm16k.permFn OssBusLiveDaricCec.Live.oss_ahb_to_ahb_sync_b1_perm_ok
      let syInvBit := fun i : Fin OssAhbToAhbSyncState.qtype.size => (0 : Nat).testBit i.val
      let syNet := siliconStepOfElabWireW (In := OssAhbToAhbSyncIn.qtype)
        (Out := OssAhbToAhbSyncOut.qtype) wSy emapSy.poMap hFlSy
        (encodePhysPiOfEmap emapSy.piMap wSy.nPi)
      let apRmap := PackedPerm16k.permFn OssBusLiveDaricCec.Live.oss_ahb_to_apb_bio_mux_perm_ok
      let apInvBit := fun i : Fin OssAhbToApbState.qtype.size => (0 : Nat).testBit i.val
      let apNet := siliconStepOfElabWireW (In := OssAhbToApbBioMuxIn.qtype)
        (Out := OssAhbToApbBioMuxOut.qtype) wAp emapAp.poMap hFlAp
        (encodePhysPiOfEmap emapAp.piMap wAp.nPi)
      let aSy0 := applyRMap syRmap syInvBit
        (OssAhbToAhbSyncState.qtype.pack ossAhbToAhbSyncResetState.toQ)
      let aAp0 := applyRMap apRmap apInvBit (OssAhbToApbState.qtype.pack stApb0.toQ)
      parseElabAigWire OssBusLiveDaricCec.Live.oss_ahb_to_ahb_sync_b1_elab_sb.toList = some wSy ∧
      parseElabToMiterMap OssBusLiveDaricCec.Live.oss_ahb_to_ahb_sync_b1_emap_sb.toList =
        some emapSy ∧
      (∃ vSy : VerilogSpanWire,
        parseVerilogSpanWire OssBusLiveDaricCec.Live.oss_ahb_to_ahb_sync_b1_vsp_sb.toList =
          some vSy ∧
        ∀ (inp : Bits wSy.nPi) (st : Bits wSy.nFlop),
          let ρ := encodeEnvRaw wSy.nPi wSy.nFlop inp st
          ByteSpanNetlistSat OssBusLiveDaricCec.Live.oss_ahb_to_ahb_sync_b1_bytes.toList wSy vSy
            (fun id => wSy.toAig.evalLit ρ (wSy.netToLit.getD id 0))) ∧
      parseElabAigWire OssBusLiveDaricCec.Live.oss_ahb_to_apb_bio_mux_elab_sb.toList = some wAp ∧
      parseElabToMiterMap OssBusLiveDaricCec.Live.oss_ahb_to_apb_bio_mux_emap_sb.toList =
        some emapAp ∧
      (∃ vAp : VerilogSpanWire,
        parseVerilogSpanWire OssBusLiveDaricCec.Live.oss_ahb_to_apb_bio_mux_vsp_sb.toList =
          some vAp ∧
        ∀ (inp : Bits wAp.nPi) (st : Bits wAp.nFlop),
          let ρ := encodeEnvRaw wAp.nPi wAp.nFlop inp st
          ByteSpanNetlistSat OssBusLiveDaricCec.Live.oss_ahb_to_apb_bio_mux_bytes.toList wAp vAp
            (fun id => wAp.toAig.evalLit ρ (wAp.netToLit.getD id 0))) ∧
      Nonempty (BijectiveRMap OssAhbToAhbSyncState.qtype.size syRmap) ∧
      Nonempty (BijectiveRMap OssAhbToApbState.qtype.size apRmap) ∧
      -- Universal Path 2 WRITE transfer (`AmbaBusStep.store` + `commitOp`)
      (∀ (data : BitVec 32) (hprot hmaster : BitVec 4)
        (prdata0 prdata1 prdata2 : QVec (BitVec 32) 16)
        (pready0 pready1 pready2 pslverr0 pslverr1 pslverr2 : BitVec 16),
        pready2.getLsbD (bioPortApbIdx port).toNat = true →
        pslverr2.getLsbD (bioPortApbIdx port).toNat = false →
        ∀ (syncInp3 : OssAhbToAhbSyncIn) (apbInp3 : OssAhbToApbBioMuxIn),
        let syncIn := ossSyncSingleInputs addr data 0#32 1#1 hprot hmaster syncInp3
        let apbIn := ossApbMuxInputs addr data 1#1 hprot prdata0 prdata1 prdata2
          pready0 pready1 pready2 pslverr0 pslverr1 pslverr2 apbInp3
        (∀ e ∈ b.wq, !(e.2.sameKey (.write { addr := addr, data := data, strb := 0xF#4 }))) →
        ∀ (bio' : BioSystem) (imemLatch' : BitVec 32) (restartActive' : BitVec 4),
        let bw : BusWrite := { addr := addr, data := data, strb := 0xF#4 }
        let b1 := postWriteBusState b bw
        let b2 : AmbaBusState :=
          { b1 with wq := b.wq, imemLatch := imemLatch', restartActive := restartActive' }
        CommitOpSem b1 bio (.write bw) bio' imemLatch' restartActive' →
        (∀ t, t ≤ 3 →
          netOutAt syNet aSy0 (fun k => OssAhbToAhbSyncIn.qtype.pack (syncIn k).toQ) t =
            OssAhbToAhbSyncOut.qtype.pack
              (qOssAhbToAhbSync.outAt ossAhbToAhbSyncResetState.toQ
                (fun k => (syncIn k).toQ) t)) ∧
        netStateAt syNet aSy0 (fun k => OssAhbToAhbSyncIn.qtype.pack (syncIn k).toQ) 4 =
          applyRMap syRmap syInvBit (OssAhbToAhbSyncState.qtype.pack
            (qOssAhbToAhbSync.stateAt ossAhbToAhbSyncResetState.toQ
              (fun k => (syncIn k).toQ) 4)) ∧
        (∀ t, t ≤ 3 →
          netOutAt apNet aAp0 (fun k => OssAhbToApbBioMuxIn.qtype.pack (apbIn k).toQ) t =
            OssAhbToApbBioMuxOut.qtype.pack
              (qOssAhbToApbBioMux.outAt stApb0.toQ (fun k => (apbIn k).toQ) t)) ∧
        netStateAt apNet aAp0 (fun k => OssAhbToApbBioMuxIn.qtype.pack (apbIn k).toQ) 4 =
          applyRMap apRmap apInvBit (OssAhbToApbState.qtype.pack
            (qOssAhbToApbBioMux.stateAt stApb0.toQ (fun k => (apbIn k).toQ) 4)) ∧
        AmbaBusStep (b, bio) (.store bw) (b1, bio) ∧
        AmbaBusStep (b1, bio) .tau (b2, bio')) ∧
      -- Universal Path 2 READ transfer (`AmbaBusStep.load`)
      (∀ (prdata : BitVec 32) (hprot hmaster : BitVec 4)
        (prdata0 prdata1 prdata2 : QVec (BitVec 32) 16)
        (pready0 pready1 pready2 pslverr0 pslverr1 pslverr2 : BitVec 16),
        prdata2.getD 0#32 (bioPortApbIdx port).toNat = prdata →
        pready2.getLsbD (bioPortApbIdx port).toNat = true →
        pslverr2.getLsbD (bioPortApbIdx port).toNat = false →
        ∀ (syncInp3 : OssAhbToAhbSyncIn) (apbInp3 : OssAhbToApbBioMuxIn) (b' : AmbaBusState),
        let syncIn := ossSyncSingleInputs addr 0#32 prdata 0#1 hprot hmaster syncInp3
        let apbIn := ossApbMuxInputs addr 0#32 0#1 hprot prdata0 prdata1 prdata2
          pready0 pready1 pready2 pslverr0 pslverr1 pslverr2 apbInp3
        BioApbReadSpec b bio addr prdata b' →
        (∀ t, t ≤ 3 →
          netOutAt syNet aSy0 (fun k => OssAhbToAhbSyncIn.qtype.pack (syncIn k).toQ) t =
            OssAhbToAhbSyncOut.qtype.pack
              (qOssAhbToAhbSync.outAt ossAhbToAhbSyncResetState.toQ
                (fun k => (syncIn k).toQ) t)) ∧
        netStateAt syNet aSy0 (fun k => OssAhbToAhbSyncIn.qtype.pack (syncIn k).toQ) 4 =
          applyRMap syRmap syInvBit (OssAhbToAhbSyncState.qtype.pack
            (qOssAhbToAhbSync.stateAt ossAhbToAhbSyncResetState.toQ
              (fun k => (syncIn k).toQ) 4)) ∧
        (∀ t, t ≤ 3 →
          netOutAt apNet aAp0 (fun k => OssAhbToApbBioMuxIn.qtype.pack (apbIn k).toQ) t =
            OssAhbToApbBioMuxOut.qtype.pack
              (qOssAhbToApbBioMux.outAt stApb0.toQ (fun k => (apbIn k).toQ) t)) ∧
        netStateAt apNet aAp0 (fun k => OssAhbToApbBioMuxIn.qtype.pack (apbIn k).toQ) 4 =
          applyRMap apRmap apInvBit (OssAhbToApbState.qtype.pack
            (qOssAhbToApbBioMux.stateAt stApb0.toQ (fun k => (apbIn k).toQ) 4)) ∧
        AmbaBusStep (b, bio) (.load addr 32 prdata true) (b', bio)) := by
  obtain ⟨wSy, emapSy, hFlSy, hElabSy, hMapSy, hBijSy, hSyEq, hShaSy, hVspSy⟩ :=
    OssBusLiveDaricCec.Live.oss_ahb_to_ahb_sync_b1_zero_gap_verified
  obtain ⟨wAp, emapAp, hFlAp, hElabAp, hMapAp, hBijAp, hApEq, hShaAp, hVspAp⟩ :=
    OssBusLiveDaricCec.Live.oss_ahb_to_apb_bio_mux_zero_gap_verified
  let syRmap := PackedPerm16k.permFn OssBusLiveDaricCec.Live.oss_ahb_to_ahb_sync_b1_perm_ok
  let syInvBit := fun i : Fin OssAhbToAhbSyncState.qtype.size => (0 : Nat).testBit i.val
  let apRmap := PackedPerm16k.permFn OssBusLiveDaricCec.Live.oss_ahb_to_apb_bio_mux_perm_ok
  let apInvBit := fun i : Fin OssAhbToApbState.qtype.size => (0 : Nat).testBit i.val
  have hRef := ossBusNetlist_path2_refines_ambaBus addr port off hDec hAl
    hSyEq (applyRMap syRmap syInvBit
      (OssAhbToAhbSyncState.qtype.pack ossAhbToAhbSyncResetState.toQ))
    trivial rfl
    hApEq stApb0 hApbIdle (applyRMap apRmap apInvBit (OssAhbToApbState.qtype.pack stApb0.toQ))
    trivial rfl b bio
  refine ⟨hShaSy, hShaAp, wSy, emapSy, hFlSy, wAp, emapAp, hFlAp,
    hElabSy, hMapSy, hVspSy, hElabAp, hMapAp, hVspAp, hBijSy, hBijAp, ?_, ?_⟩
  · intro data hprot hmaster pr0 pr1 pr2 rdy0 rdy1 rdy2 err0 err1 err2 hRdy2 hErr2
      syncInp3 apbInp3 syncIn apbIn hNoP bio' imL' rstA' bw b1 b2 hSem
    have h := hRef.1 data hprot hmaster pr0 pr1 pr2 rdy0 rdy1 rdy2 err0 err1 err2 hRdy2 hErr2
      syncInp3 apbInp3 (fun _ _ => trivial) (fun _ _ => trivial) hNoP bio' imL' rstA' hSem
    exact ⟨h.1, h.2.1.2, h.2.2.1, h.2.2.2.1.2, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · intro prdata hprot hmaster pr0 pr1 pr2 rdy0 rdy1 rdy2 err0 err1 err2 hRd2 hRdy2 hErr2
      syncInp3 apbInp3 b' syncIn apbIn hRead
    have h := hRef.2 prdata hprot hmaster pr0 pr1 pr2 rdy0 rdy1 rdy2 err0 err1 err2 hRd2 hRdy2
      hErr2 syncInp3 apbInp3 b' (fun _ _ => trivial) (fun _ _ => trivial) hRead
    exact ⟨h.1, h.2.1.2, h.2.2.1, h.2.2.2.1.2, h.2.2.2.2⟩

/-- **Closed 11-Netlist SHA-256 Attestation Bundle (`16,193` Total Verified Flip-Flops):**
Bundles all 11 live verified x86-64 SHA-256 attestations across the 11 synthesized open-source
Baochip-1x bus netlists (`ahb2apb`, `axil_cdc`, `axi2ahb`, `oss_bio_chan`, 4 Daric bridges, and 3
`pxbar` crossbars). The full bundle combining all 11 closed zero-gap equivalences, all 8
structurally linked negative-control mutants (`rc = 10` SAT), and both Path 1 and Path 2 `AmbaBus`
refinements is `Live.oss_bus_refines_all_verified`. -/
theorem oss_bus_all_11_netlists_verified :
    sha256Digest OssBusLiveLeafCec.Live.ahb2apb_bytes.toList =
      hexToBytes32 ahb2ApbSynthPin.sha256Hex ∧
    sha256Digest OssBusLiveLeafCec.Live.axil_cdc_bytes.toList =
      hexToBytes32 axilCdcSynthPin.sha256Hex ∧
    sha256Digest OssBusLiveAxi2AhbCec.Live.axi2ahb_bytes.toList =
      hexToBytes32 axi2AhbSynthPin.sha256Hex ∧
    sha256Digest OssBusLiveBioChanCec.Live.oss_bio_chan_bytes.toList =
      hexToBytes32 ossBioChanSynthPin.sha256Hex ∧
    sha256Digest OssBusLiveDaricCec.Live.oss_ahb_to_apb_bytes.toList =
      hexToBytes32 ossAhbToApbSynthPin.sha256Hex ∧
    sha256Digest OssBusLiveDaricCec.Live.oss_ahb_to_apb_bio_mux_bytes.toList =
      hexToBytes32 ossAhbToApbBioMuxSynthPin.sha256Hex ∧
    sha256Digest OssBusLiveDaricCec.Live.oss_ahb_to_ahb_sync_b0_bytes.toList =
      hexToBytes32 ossAhbToAhbSyncB0SynthPin.sha256Hex ∧
    sha256Digest OssBusLiveDaricCec.Live.oss_ahb_to_ahb_sync_b1_bytes.toList =
      hexToBytes32 ossAhbToAhbSyncB1SynthPin.sha256Hex ∧
    sha256Digest OssBusLivePxbar1x9Cec.Live.oss_pxbar_1x9_bio_bytes.toList =
      hexToBytes32 ossPxbar1x9BioSynthPin.sha256Hex ∧
    sha256Digest OssBusLivePxbar2x9Cec.Live.oss_pxbar_2x9_bio_bytes.toList =
      hexToBytes32 ossPxbar2x9BioSynthPin.sha256Hex ∧
    sha256Digest OssBusLivePxbar2x15Cec.Live.oss_pxbar_2x15_full_bytes.toList =
      hexToBytes32 ossPxbar2x15FullSynthPin.sha256Hex :=
  ⟨ OssBusLiveLeafCec.Live.ahb2apb_sha256_verified
  , OssBusLiveLeafCec.Live.axil_cdc_sha256_verified
  , OssBusLiveAxi2AhbCec.Live.axi2ahb_sha256_verified
  , OssBusLiveBioChanCec.Live.oss_bio_chan_sha256_verified
  , OssBusLiveDaricCec.Live.oss_ahb_to_apb_sha256_verified
  , OssBusLiveDaricCec.Live.oss_ahb_to_apb_bio_mux_sha256_verified
  , OssBusLiveDaricCec.Live.oss_ahb_to_ahb_sync_b0_sha256_verified
  , OssBusLiveDaricCec.Live.oss_ahb_to_ahb_sync_b1_sha256_verified
  , OssBusLivePxbar1x9Cec.Live.oss_pxbar_1x9_bio_sha256_verified
  , OssBusLivePxbar2x9Cec.Live.oss_pxbar_2x9_bio_sha256_verified
  , OssBusLivePxbar2x15Cec.Live.oss_pxbar_2x15_full_sha256_verified ⟩

end Live

run_meta do
  let thms : List Lean.Name :=
    [ ``Live.synthesized_oss_path1_refines_ambaBus
    , ``Live.synthesized_oss_path2_refines_ambaBus
    , ``Live.oss_bus_all_11_netlists_verified
    , ``OssBusLiveLeafCec.Live.leaf_all_verified
    , ``OssBusLiveAxi2AhbCec.Live.axi2ahb_all_verified
    , ``OssBusLiveBioChanCec.Live.oss_bio_chan_all_verified
    , ``OssBusLiveDaricCec.Live.daric_all_verified
    , ``OssBusLivePxbar1x9Cec.Live.oss_pxbar_1x9_bio_zero_gap_verified
    , ``OssBusLivePxbar2x9Cec.Live.oss_pxbar_2x9_bio_zero_gap_verified
    , ``OssBusLivePxbar2x15Cec.Live.oss_pxbar_2x15_all_verified ]
  let mut prf := Lean.mkConst thms.head!
  for nm in thms.tail! do prf ← Lean.Meta.mkAppM ``And.intro #[prf, Lean.mkConst nm]
  let bundleNm := `Bao1xOssBusNetlist.OssBusLiveRefinesAmbaBus.Live.oss_bus_refines_all_verified
  Lean.addDecl <| .thmDecl
    { name := bundleNm, levelParams := [], type := ← Lean.Meta.inferType prf, value := prf }
  JitCecCore.auditStd3PlusNativeObs [bundleNm] 70
  IO.println "OssBusLiveRefinesAmbaBus AXIOM AUDIT OK: ALL 11 netlists + 8 mutants + Path 1 & 2"

end

end Bao1xOssBusNetlist.OssBusLiveRefinesAmbaBus
