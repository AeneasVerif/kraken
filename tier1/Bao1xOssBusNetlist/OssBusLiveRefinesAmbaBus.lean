/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Bao1xOssBusNetlist.OssBusZeroGap
public import Bao1xOssBusNetlist.OssBusLiveChanCec
public import Bao1xOssBusNetlist.OssBusLiveBioChanImemCec
public import Bao1xOssBusNetlist.OssBusLiveBioChanFifoCec
public import Bao1xOssBusNetlist.OssBusLiveDaricCec
public import Bao1xOssBusNetlist.OssBusLivePxbarCec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.RefinesAmbaBus
meta import Lean
meta import Bao1xNetlist.JitCecCore

/-!
# Closed Ground Zero-Gap Netlist → `AmbaBus.lean` Refinement (`OssBusLiveRefinesAmbaBus`)

Plugs LIVE 5-image verified x86-64 JIT gate-level zero-gap certificates (`NativeHmacHkdf`,
`NativeWordAig`, `NativeElabAig`, `NativeVerilogSpan`, `Tier1.Host.CecX64`) for all **19** Yosys
`0.65` synthesized open-source Baochip-1x (`baochip/baochip-1x`, `oss-sim` @ `40a7b05be`) bus
netlists (`37,049` verified gate-level flip-flops, covering ALL 9 BIO ports `0x5012_4000..CFFF`)
directly into `OssBus.RefinesAmbaBus` with **ZERO open netlist-linkage hypotheses**:

1. **`Live.synthesized_oss_path1_refines_ambaBus` (`∀ port : BioPort`):**
   Combines LIVE closed zero-gap `oss_pxbar_2x15_full_gl.v` (`4,892` FF) and the matching
   synthesized per-port `oss_bio_chan*` netlist (`2,607` FF projected dual-clock `sys_clk`/`p_clk`,
   all 9 ports `.sfr`, `.imem 0..3`, `.fifo 0..3`) with `OssBus.ossBusNetlist_path1_refines_ambaBus`
   to transfer universal Path 1 write (`store` + `commitOp`) AND read (`load`) refinement directly
   onto the synthesized gate-level netlists over unmodified `AmbaBus.lean`, retaining all 6
   byte-to-circuit linkage conjuncts inside the existential scope.
2. **`Live.synthesized_oss_path2_refines_ambaBus` (`∀ port : BioPort`):**
   Combines LIVE closed zero-gap `oss_ahb_to_ahb_sync_b1_gl.v` (`91` FF) and
   `oss_ahb_to_apb_bio_mux_gl.v` (`56` FF) with `OssBus.ossBusNetlist_path2_refines_ambaBus` to
   transfer universal Path 2 write (`store` + `commitOp`) AND read (`load`) refinement directly
   onto the gate-level netlists over unmodified `AmbaBus.lean`, retaining all 6 byte-to-circuit
   linkage conjuncts inside the existential scope.
3. **`Live.synthesized_oss_bus_refines_ambaBus_nonvacuous` (Zero-Hypothesis Live Witness):**
   Directly invokes `Live.synthesized_oss_path1_refines_ambaBus` AND
   `Live.synthesized_oss_path2_refines_ambaBus` on concrete `.imem 0` (`0x5012_5000`) and `.sfr`
   (`0x5012_4000`, `0x5012_4040`) transactions, stepping the actual Yosys `0.65` `ElabAigWire`
   netlist steppers (`pxNet`, `chNet`, `syNet`, `apNet`) across chained consecutive write + read
   BIO transactions into real `AmbaBusStep.{store,tau,load}` transitions on unmodified
   `AmbaBus.lean`.
4. **`Live.oss_bus_all_19_netlists_verified` & `Live.oss_bus_refines_all_verified`:**
   Bundles all 19 verified SHA-256 attestations (`37,049` FF), all 19 closed zero-gap equivalences,
   all 8 structurally linked negative-control mutants (`rc = 10` SAT), Path 1 & Path 2 refinements,
   and the live chained non-vacuity witness (`118` pinned `_native_obs`, `<= std3 + obs`).
-/

set_option autoImplicit false

namespace Bao1xOssBusNetlist.OssBusLiveRefinesAmbaBus

open LeanQbe.T.Native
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
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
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
open Bao1xOssBusNetlist.OssBusLiveBioChanImemCec
open Bao1xOssBusNetlist.OssBusLiveBioChanFifoCec
open Bao1xOssBusNetlist.OssBusLiveDaricCec
open Bao1xOssBusNetlist.OssBusLivePxbar1x9Cec
open Bao1xOssBusNetlist.OssBusLivePxbar2x9Cec
open Bao1xOssBusNetlist.OssBusLivePxbar2x15Cec

public section

namespace Live

/-! ## 1. Per-Port Dispatch Tables Across All 9 Synthesized BIO Channels (`0x124000..0x12C000`) -/

/-- Pinned Yosys `0.65` artifact record for the synthesized `oss_bio_chan*` netlist of `port`. -/
@[expose] def ossBioChanPin : BioPort → OssSynthPin
  | .sfr         => ossBioChanSynthPin
  | .imem ⟨0, _⟩ => ossBioChanImem0SynthPin
  | .imem ⟨1, _⟩ => ossBioChanImem1SynthPin
  | .imem ⟨2, _⟩ => ossBioChanImem2SynthPin
  | .imem ⟨3, _⟩ => ossBioChanImem3SynthPin
  | .fifo ⟨0, _⟩ => ossBioChanFifo0SynthPin
  | .fifo ⟨1, _⟩ => ossBioChanFifo1SynthPin
  | .fifo ⟨2, _⟩ => ossBioChanFifo2SynthPin
  | .fifo ⟨3, _⟩ => ossBioChanFifo3SynthPin

/-- SHA-256-attested netlist byte stream for the synthesized `oss_bio_chan*` netlist of `port`. -/
@[expose] noncomputable def ossBioChanBytes : BioPort → SizedBytes
  | .sfr         => OssBusLiveBioChanCec.Live.oss_bio_chan_bytes
  | .imem ⟨0, _⟩ => OssBusLiveBioChanImemCec.Live.oss_bio_chan_imem0_bytes
  | .imem ⟨1, _⟩ => OssBusLiveBioChanImemCec.Live.oss_bio_chan_imem1_bytes
  | .imem ⟨2, _⟩ => OssBusLiveBioChanImemCec.Live.oss_bio_chan_imem2_bytes
  | .imem ⟨3, _⟩ => OssBusLiveBioChanImemCec.Live.oss_bio_chan_imem3_bytes
  | .fifo ⟨0, _⟩ => OssBusLiveBioChanFifoCec.Live.oss_bio_chan_fifo0_bytes
  | .fifo ⟨1, _⟩ => OssBusLiveBioChanFifoCec.Live.oss_bio_chan_fifo1_bytes
  | .fifo ⟨2, _⟩ => OssBusLiveBioChanFifoCec.Live.oss_bio_chan_fifo2_bytes
  | .fifo ⟨3, _⟩ => OssBusLiveBioChanFifoCec.Live.oss_bio_chan_fifo3_bytes

/-- Verified `ElabAigWire` byte buffer for the synthesized `oss_bio_chan*` netlist of `port`. -/
@[expose] noncomputable def ossBioChanElabSb : BioPort → SizedBytes
  | .sfr         => OssBusLiveBioChanCec.Live.oss_bio_chan_elab_sb
  | .imem ⟨0, _⟩ => OssBusLiveBioChanImemCec.Live.oss_bio_chan_imem0_elab_sb
  | .imem ⟨1, _⟩ => OssBusLiveBioChanImemCec.Live.oss_bio_chan_imem1_elab_sb
  | .imem ⟨2, _⟩ => OssBusLiveBioChanImemCec.Live.oss_bio_chan_imem2_elab_sb
  | .imem ⟨3, _⟩ => OssBusLiveBioChanImemCec.Live.oss_bio_chan_imem3_elab_sb
  | .fifo ⟨0, _⟩ => OssBusLiveBioChanFifoCec.Live.oss_bio_chan_fifo0_elab_sb
  | .fifo ⟨1, _⟩ => OssBusLiveBioChanFifoCec.Live.oss_bio_chan_fifo1_elab_sb
  | .fifo ⟨2, _⟩ => OssBusLiveBioChanFifoCec.Live.oss_bio_chan_fifo2_elab_sb
  | .fifo ⟨3, _⟩ => OssBusLiveBioChanFifoCec.Live.oss_bio_chan_fifo3_elab_sb

/-- Verified `ElabToMiterMap` byte buffer for the synthesized `oss_bio_chan*` netlist of `port`. -/
@[expose] noncomputable def ossBioChanEmapSb : BioPort → SizedBytes
  | .sfr         => OssBusLiveBioChanCec.Live.oss_bio_chan_emap_sb
  | .imem ⟨0, _⟩ => OssBusLiveBioChanImemCec.Live.oss_bio_chan_imem0_emap_sb
  | .imem ⟨1, _⟩ => OssBusLiveBioChanImemCec.Live.oss_bio_chan_imem1_emap_sb
  | .imem ⟨2, _⟩ => OssBusLiveBioChanImemCec.Live.oss_bio_chan_imem2_emap_sb
  | .imem ⟨3, _⟩ => OssBusLiveBioChanImemCec.Live.oss_bio_chan_imem3_emap_sb
  | .fifo ⟨0, _⟩ => OssBusLiveBioChanFifoCec.Live.oss_bio_chan_fifo0_emap_sb
  | .fifo ⟨1, _⟩ => OssBusLiveBioChanFifoCec.Live.oss_bio_chan_fifo1_emap_sb
  | .fifo ⟨2, _⟩ => OssBusLiveBioChanFifoCec.Live.oss_bio_chan_fifo2_emap_sb
  | .fifo ⟨3, _⟩ => OssBusLiveBioChanFifoCec.Live.oss_bio_chan_fifo3_emap_sb

/-- Verified `VerilogSpanWire` byte buffer for the synthesized `oss_bio_chan*` netlist of `port`. -/
@[expose] noncomputable def ossBioChanVspSb : BioPort → SizedBytes
  | .sfr         => OssBusLiveBioChanCec.Live.oss_bio_chan_vsp_sb
  | .imem ⟨0, _⟩ => OssBusLiveBioChanImemCec.Live.oss_bio_chan_imem0_vsp_sb
  | .imem ⟨1, _⟩ => OssBusLiveBioChanImemCec.Live.oss_bio_chan_imem1_vsp_sb
  | .imem ⟨2, _⟩ => OssBusLiveBioChanImemCec.Live.oss_bio_chan_imem2_vsp_sb
  | .imem ⟨3, _⟩ => OssBusLiveBioChanImemCec.Live.oss_bio_chan_imem3_vsp_sb
  | .fifo ⟨0, _⟩ => OssBusLiveBioChanFifoCec.Live.oss_bio_chan_fifo0_vsp_sb
  | .fifo ⟨1, _⟩ => OssBusLiveBioChanFifoCec.Live.oss_bio_chan_fifo1_vsp_sb
  | .fifo ⟨2, _⟩ => OssBusLiveBioChanFifoCec.Live.oss_bio_chan_fifo2_vsp_sb
  | .fifo ⟨3, _⟩ => OssBusLiveBioChanFifoCec.Live.oss_bio_chan_fifo3_vsp_sb

/-- Verified `2,607`-FF projection permutation for the synthesized `oss_bio_chan*` of `port`. -/
@[expose] noncomputable def ossBioChanProjFwd : BioPort → PackedPerm16k
  | .sfr         => OssBusLiveBioChanCec.Live.oss_bio_chan_proj_fwd
  | .imem ⟨0, _⟩ => OssBusLiveBioChanImemCec.Live.oss_bio_chan_imem0_proj_fwd
  | .imem ⟨1, _⟩ => OssBusLiveBioChanImemCec.Live.oss_bio_chan_imem1_proj_fwd
  | .imem ⟨2, _⟩ => OssBusLiveBioChanImemCec.Live.oss_bio_chan_imem2_proj_fwd
  | .imem ⟨3, _⟩ => OssBusLiveBioChanImemCec.Live.oss_bio_chan_imem3_proj_fwd
  | .fifo ⟨0, _⟩ => OssBusLiveBioChanFifoCec.Live.oss_bio_chan_fifo0_proj_fwd
  | .fifo ⟨1, _⟩ => OssBusLiveBioChanFifoCec.Live.oss_bio_chan_fifo1_proj_fwd
  | .fifo ⟨2, _⟩ => OssBusLiveBioChanFifoCec.Live.oss_bio_chan_fifo2_proj_fwd
  | .fifo ⟨3, _⟩ => OssBusLiveBioChanFifoCec.Live.oss_bio_chan_fifo3_proj_fwd

/-- Kernel-checked projection bounds proof for `ossBioChanProjFwd port` on all 9 BIO ports. -/
theorem ossBioChanProjBd :
    ∀ port : BioPort, checkPackedLt 2607 BioChanState.qtype.size (ossBioChanProjFwd port) = true
  | .sfr         => OssBusLiveBioChanCec.Live.oss_bio_chan_proj_bd
  | .imem ⟨0, _⟩ => OssBusLiveBioChanImemCec.Live.oss_bio_chan_imem0_proj_bd
  | .imem ⟨1, _⟩ => OssBusLiveBioChanImemCec.Live.oss_bio_chan_imem1_proj_bd
  | .imem ⟨2, _⟩ => OssBusLiveBioChanImemCec.Live.oss_bio_chan_imem2_proj_bd
  | .imem ⟨3, _⟩ => OssBusLiveBioChanImemCec.Live.oss_bio_chan_imem3_proj_bd
  | .fifo ⟨0, _⟩ => OssBusLiveBioChanFifoCec.Live.oss_bio_chan_fifo0_proj_bd
  | .fifo ⟨1, _⟩ => OssBusLiveBioChanFifoCec.Live.oss_bio_chan_fifo1_proj_bd
  | .fifo ⟨2, _⟩ => OssBusLiveBioChanFifoCec.Live.oss_bio_chan_fifo2_proj_bd
  | .fifo ⟨3, _⟩ => OssBusLiveBioChanFifoCec.Live.oss_bio_chan_fifo3_proj_bd

private theorem base_add_eq (base b : BitVec 24) (k n : Nat) (hn : n = k)
    (hb : b = base + BitVec.ofNat 24 (0x1000 * n)) :
    b = base + BitVec.ofNat 24 (0x1000 * k) :=
  hn ▸ hb

private theorem stepEquiv_bioChan_congr {b1 b2 : BitVec 24} (hb : b1 = b2)
    {projSt : BioChanState.qtype.interp → BitVec 2607}
    {net : BitVec 2607 → BitVec BioChanIn.qtype.size → BitVec 2607 × BitVec BioChanOut.qtype.size}
    (h : OssBusNetlistStepEquiv (qBioChannel b1)
      (fun q => BioChanDeadBitsInv (BioChanState.ofQ q)) (fun _ => True)
      projSt BioChanOut.qtype.pack net (fun i => i) (fun _ => false)) :
    OssBusNetlistStepEquiv (qBioChannel b2)
      (fun q => BioChanDeadBitsInv (BioChanState.ofQ q)) (fun _ => True)
      projSt BioChanOut.qtype.pack net (fun i => i) (fun _ => false) :=
  hb ▸ h

private theorem ossBioChan_zero_gap_for (port : BioPort) :
    ∃ (w : ElabAigWire) (emap : ElabToMiterMap) (hFlopSz : w.nFlop = 2607),
      parseElabAigWire (ossBioChanElabSb port).toList = some w ∧
      parseElabToMiterMap (ossBioChanEmapSb port).toList = some emap ∧
      OssBusNetlistStepEquiv (qBioChannel (bioPortBase24 port))
        (fun q => BioChanDeadBitsInv (BioChanState.ofQ q)) (fun _ => True)
        (rmProjSt (packedProjFn (ossBioChanProjBd port))) BioChanOut.qtype.pack
        (siliconStepOfElabWireW w emap.poMap hFlopSz (encodePhysPiOfEmap emap.piMap w.nPi))
        (fun i => i) (fun _ => false) ∧
      sha256Digest (ossBioChanBytes port).toList =
        hexToBytes32 (ossBioChanPin port).sha256Hex ∧
      (∃ v : VerilogSpanWire,
        parseVerilogSpanWire (ossBioChanVspSb port).toList = some v ∧
        ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
          let ρ := encodeEnvRaw w.nPi w.nFlop inp st
          ByteSpanNetlistSat (ossBioChanBytes port).toList w v
            (fun id => w.toAig.evalLit ρ (w.netToLit.getD id 0))) := by
  rcases port with _ | ⟨i, hi⟩ | ⟨i, hi⟩
  · obtain ⟨w, emap, hFl, hEl, hMp, hEq, hSha, hVsp⟩ :=
      OssBusLiveBioChanCec.Live.oss_bio_chan_zero_gap_verified
    exact ⟨w, emap, hFl, hEl, hMp, stepEquiv_bioChan_congr rfl hEq, hSha, hVsp⟩
  · match i, hi with
    | 0, _ =>
      obtain ⟨w, emap, hFl, hEl, hMp, hEq, hSha, hVsp⟩ :=
        OssBusLiveBioChanImemCec.Live.oss_bio_chan_imem0_zero_gap_verified
      exact ⟨w, emap, hFl, hEl, hMp, stepEquiv_bioChan_congr rfl hEq, hSha, hVsp⟩
    | 1, _ =>
      obtain ⟨w, emap, hFl, hEl, hMp, hEq, hSha, hVsp⟩ :=
        OssBusLiveBioChanImemCec.Live.oss_bio_chan_imem1_zero_gap_verified
      exact ⟨w, emap, hFl, hEl, hMp, stepEquiv_bioChan_congr rfl hEq, hSha, hVsp⟩
    | 2, _ =>
      obtain ⟨w, emap, hFl, hEl, hMp, hEq, hSha, hVsp⟩ :=
        OssBusLiveBioChanImemCec.Live.oss_bio_chan_imem2_zero_gap_verified
      exact ⟨w, emap, hFl, hEl, hMp,
        stepEquiv_bioChan_congr (base_add_eq 0x125000#24 0x127000#24 2 2 rfl rfl) hEq, hSha, hVsp⟩
    | 3, _ =>
      obtain ⟨w, emap, hFl, hEl, hMp, hEq, hSha, hVsp⟩ :=
        OssBusLiveBioChanImemCec.Live.oss_bio_chan_imem3_zero_gap_verified
      exact ⟨w, emap, hFl, hEl, hMp,
        stepEquiv_bioChan_congr (base_add_eq 0x125000#24 0x128000#24 3 3 rfl rfl) hEq, hSha, hVsp⟩
  · match i, hi with
    | 0, _ =>
      obtain ⟨w, emap, hFl, hEl, hMp, hEq, hSha, hVsp⟩ :=
        OssBusLiveBioChanFifoCec.Live.oss_bio_chan_fifo0_zero_gap_verified
      exact ⟨w, emap, hFl, hEl, hMp, stepEquiv_bioChan_congr rfl hEq, hSha, hVsp⟩
    | 1, _ =>
      obtain ⟨w, emap, hFl, hEl, hMp, hEq, hSha, hVsp⟩ :=
        OssBusLiveBioChanFifoCec.Live.oss_bio_chan_fifo1_zero_gap_verified
      exact ⟨w, emap, hFl, hEl, hMp, stepEquiv_bioChan_congr rfl hEq, hSha, hVsp⟩
    | 2, _ =>
      obtain ⟨w, emap, hFl, hEl, hMp, hEq, hSha, hVsp⟩ :=
        OssBusLiveBioChanFifoCec.Live.oss_bio_chan_fifo2_zero_gap_verified
      exact ⟨w, emap, hFl, hEl, hMp,
        stepEquiv_bioChan_congr (base_add_eq 0x129000#24 0x12B000#24 2 2 rfl rfl) hEq, hSha, hVsp⟩
    | 3, _ =>
      obtain ⟨w, emap, hFl, hEl, hMp, hEq, hSha, hVsp⟩ :=
        OssBusLiveBioChanFifoCec.Live.oss_bio_chan_fifo3_zero_gap_verified
      exact ⟨w, emap, hFl, hEl, hMp,
        stepEquiv_bioChan_congr (base_add_eq 0x129000#24 0x12C000#24 3 3 rfl rfl) hEq, hSha, hVsp⟩

/-! ## 2. Closed Universal Path 1 (`∀ port : BioPort`) & Path 2 Gate-Level Refinements -/

/-- **100% CLOSED ZERO-HYPOTHESIS Ground Theorem — Path 1 Gate-Level OSS Bus Across ALL 9 BIO
Ports (`oss_pxbar_2x15_full_gl.v` `4,892` FF + per-port `oss_bio_chan*` `2,607` FF) Refines
Unmodified `AmbaBus.lean` (`∀ port : BioPort`, `<= std3` + pinned `_native_obs`).** -/
theorem synthesized_oss_path1_refines_ambaBus
    (addr : BitVec 32) (port : BioPort) (off : BitVec 12)
    (hDec : decodeBioPort addr = some (port, off)) (hAl : (addr &&& 3#32) = 0#32)
    (px0 : Pxbar2x15State) (hPxIdle : Pxbar2x15IdleInv px0)
    (ch0 : BioChanState) (hChIdle : BioChanIdleInv ch0) (hChDead : BioChanDeadBitsInv ch0)
    (b : AmbaBusState) (bio : BioSystem) :
    sha256Digest OssBusLivePxbar2x15Cec.Live.oss_pxbar_2x15_full_bytes.toList =
      hexToBytes32 ossPxbar2x15FullSynthPin.sha256Hex ∧
    sha256Digest (ossBioChanBytes port).toList =
      hexToBytes32 (ossBioChanPin port).sha256Hex ∧
    ∃ (wPx : ElabAigWire) (emapPx : ElabToMiterMap) (hFlPx : wPx.nFlop = Pxbar2x15State.qtype.size)
      (wCh : ElabAigWire) (emapCh : ElabToMiterMap) (hFlCh : wCh.nFlop = 2607),
      let pxRmap := PackedPerm16k.permFn OssBusLivePxbar2x15Cec.Live.oss_pxbar_2x15_full_perm_ok
      let pxInvBit := fun i : Fin Pxbar2x15State.qtype.size => (0 : Nat).testBit i.val
      let pxNet := siliconStepOfElabWireW (In := Pxbar2x15In.qtype) (Out := Pxbar2x15Out.qtype)
        wPx emapPx.poMap hFlPx (encodePhysPiOfEmap emapPx.piMap wPx.nPi)
      let chProj := rmProjSt (packedProjFn (ossBioChanProjBd port))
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
      parseElabAigWire (ossBioChanElabSb port).toList = some wCh ∧
      parseElabToMiterMap (ossBioChanEmapSb port).toList = some emapCh ∧
      (∃ vCh : VerilogSpanWire,
        parseVerilogSpanWire (ossBioChanVspSb port).toList = some vCh ∧
        ∀ (inp : Bits wCh.nPi) (st : Bits wCh.nFlop),
          let ρ := encodeEnvRaw wCh.nPi wCh.nFlop inp st
          ByteSpanNetlistSat (ossBioChanBytes port).toList wCh vCh
            (fun id => wCh.toAig.evalLit ρ (wCh.netToLit.getD id 0))) ∧
      Nonempty (BijectiveRMap Pxbar2x15State.qtype.size pxRmap) ∧
      -- Universal Path 1 WRITE transfer (`∀ data w pxInputs insPre insPost ...`)
      (∀ (data : BitVec 32) (w : Nat) (pxInputs : Nat → Pxbar2x15In)
        (insPre insPost : List BioChanIn),
        PxbarCleanWriteSched addr data 0xF#4 0#2 port w pxInputs →
        BioChanCleanWriteSched ch0.a2a.cmd.read addr data 0xF#4 insPre insPost →
        (∀ e ∈ b.wq, !(e.2.sameKey (.write { addr := addr, data := data, strb := 0xF#4 }))) →
        ∀ (bio' : BioSystem) (imemLatch' : BitVec 32) (restartActive' : BitVec 4),
        let bw : BusWrite := { addr := addr, data := data, strb := 0xF#4 }
        let b1 := postWriteBusState b bw
        let b2 : AmbaBusState :=
          { b1 with wq := b.wq, imemLatch := imemLatch', restartActive := restartActive',
                    cfgTainted := b1.cfgTainted || !isModeledBusOp (.write bw) }
        CommitOpSem b1 bio (.write bw) bio' imemLatch' restartActive' →
        let pxPostQ := qOssPxbar2x15Full.stateAt px0.toQ (fun k => (pxInputs k).toQ) (8 + w)
        let rPre  := runBioChan (bioPortBase24 port) ch0 insPre
        let rPost := runBioChan (bioPortBase24 port) rPre.1 insPost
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
        PxbarCleanReadSched addr prdata 0#2 port w pxInputs →
        BioChanCleanReadSched ch0.a2a.cmd.read addr prdata insPre insPost →
        BioApbReadSpec b bio addr prdata b' →
        let pxPostQ := qOssPxbar2x15Full.stateAt px0.toQ (fun k => (pxInputs k).toQ) (7 + w)
        let rPre  := runBioChan (bioPortBase24 port) ch0 insPre
        let rPost := runBioChan (bioPortBase24 port) rPre.1 insPost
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
    ossBioChan_zero_gap_for port
  have hChDeadQ : BioChanDeadBitsInv (BioChanState.ofQ ch0.toQ) := by
    rw [BioChanState.ofQ_toQ]; exact hChDead
  have hRef := ossBusNetlist_path1_refines_ambaBus addr port off hDec hAl
    hPxEq px0 hPxIdle
    (applyRMap (PackedPerm16k.permFn OssBusLivePxbar2x15Cec.Live.oss_pxbar_2x15_full_perm_ok)
      (fun i => (0 : Nat).testBit i.val) (Pxbar2x15State.qtype.pack px0.toQ))
    trivial rfl
    hChEq ch0 hChIdle
    (applyRMap (fun i => i) (fun _ => false)
      (rmProjSt (packedProjFn (ossBioChanProjBd port)) ch0.toQ))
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
`AmbaBus.lean` (`∀ port : BioPort`, `<= std3` + pinned `_native_obs`).** -/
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
          { b1 with wq := b.wq, imemLatch := imemLatch', restartActive := restartActive',
                    cfgTainted := b1.cfgTainted || !isModeledBusOp (.write bw) }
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

/-! ## 3. Zero-Hypothesis Live Chained `ElabAigWire` Non-Vacuity Witness (Workstream 2a) -/

private theorem qvec_getD_ofFn32 (f : Fin 16 → BitVec 32) (i : Fin 16) :
    (QVec.ofFn f).getD 0#32 i.val = f i := by
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
  | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl
  | 8, _ => rfl | 9, _ => rfl | 10, _ => rfl | 11, _ => rfl
  | 12, _ => rfl | 13, _ => rfl | 14, _ => rfl | 15, _ => rfl
  | _ + 16, hv => omega

private theorem sync_reset_step_eq (st : OssAhbToAhbSyncState.qtype.interp) :
    (qOssAhbToAhbSync.stepFn st (OssAhbToAhbSyncIn.ofQ OssAhbToAhbSyncIn.qtype.default).toQ).1 =
      ossAhbToAhbSyncResetState.toQ := by
  rw [← OssAhbToAhbSyncState.toQ_ofQ st]
  rcases OssAhbToAhbSyncState.ofQ st with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only [qOssAhbToAhbSync, LeanQbe.T.Examples.Quartz.Bao1x.Arch.mkSeq, stepOssAhbToAhbSync,
    QSeqModule.stepFn, QFns.interp, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    QUnop.interp, QBinop.interp,
    OssAhbToAhbSyncState.qtype, OssAhbToAhbSyncIn.qtype, OssAhbToAhbSyncOut.qtype,
    OssAhbToAhbSyncState.toQ, OssAhbToAhbSyncIn.toQ, OssAhbToAhbSyncIn.ofQ,
    ossAhbToAhbSyncResetState]
  rfl

private theorem apb_reset_step_idle (st : OssAhbToApbState.qtype.interp) :
    (OssAhbToApbState.ofQ
      (qOssAhbToApbBioMux.stepFn st
        (OssAhbToApbBioMuxIn.ofQ OssAhbToApbBioMuxIn.qtype.default).toQ).1).state_q = 0#3 := by
  rw [← OssAhbToApbState.toQ_ofQ st]
  rcases OssAhbToApbState.ofQ st with ⟨_, _, _, _, _, _⟩
  dsimp only [qOssAhbToApbBioMux, qOssAhbToApb, qApbMux16,
    LeanQbe.T.Examples.Quartz.Bao1x.Arch.mkSeq, LeanQbe.T.Examples.Quartz.Bao1x.Arch.mkComb,
    stepOssAhbToApb, QSeqModule.stepFn, QFns.interp, QEExpr.interp, QExpr.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    QUnop.interp, QBinop.interp,
    OssAhbToApbState.qtype, OssAhbToApbBioMuxIn.qtype, OssAhbToApbBioMuxOut.qtype,
    OssAhbToApbIn.qtype, OssAhbToApbOut.qtype, ApbMux16In.qtype, ApbMux16Out.qtype,
    OssAhbToApbState.toQ, OssAhbToApbState.ofQ, OssAhbToApbBioMuxIn.toQ, OssAhbToApbBioMuxIn.ofQ]
  rfl

/-- **Zero-Hypothesis Live Tier-1 Chained `ElabAigWire` Non-Vacuity Witness
(`Live.synthesized_oss_bus_refines_ambaBus_nonvacuous`, `<= std3` + pinned `_native_obs`):**
Directly invokes BOTH `Live.synthesized_oss_path1_refines_ambaBus` (on `.imem 0` `0x5012_5000`
AND `.sfr` `0x5012_4000`/`0x5012_4040`) AND `Live.synthesized_oss_path2_refines_ambaBus` (on
`.imem 0` AND `.sfr`), stepping the **actual Yosys `0.65` `ElabAigWire` netlist step functions**
(`pxNet`, `chNetIm`, `chNetSfr`, `syNet`, `apNet`) across chained consecutive WRITE → READ →
WRITE → READ BIO transactions (feeding each post-write netlist state directly into the subsequent
read on the exact same `ElabAigWire` circuit!) to witness live `AmbaBusStep.{store,tau,load}`
transitions on unmodified `AmbaBus.lean`! -/
theorem synthesized_oss_bus_refines_ambaBus_nonvacuous :
    let imem0Addr : BitVec 32 := imemWordAddr ⟨0, by decide⟩ 0#10
    let b0 : AmbaBusState :=
      { wq := [], next := 0, pclkCtrlEn := 0#4, pclkSnap := snapOfBio BioSystem.init
      , imemLatch := 0#32, restartActive := 0#4, cfgTainted := false }
    let bwIm : BusWrite := { addr := imem0Addr, data := 0x0000_0013#32, strb := 0xF#4 }
    let bwCtrl : BusWrite := { addr := HW_BIO_SFR_CTRL, data := 1#32, strb := 0xF#4 }
    -- Part 1: Path 1 LIVE chained 4-op execution on `pxbar_2x15` + `bio_chan_imem0` + `bio_chan`
    (∃ (wPx : ElabAigWire) (emapPx : ElabToMiterMap) (hFlPx : wPx.nFlop = Pxbar2x15State.qtype.size)
       (wChIm : ElabAigWire) (emapChIm : ElabToMiterMap) (hFlChIm : wChIm.nFlop = 2607)
       (wChSfr : ElabAigWire) (emapChSfr : ElabToMiterMap) (hFlChSfr : wChSfr.nFlop = 2607),
      let pxNet := siliconStepOfElabWireW (In := Pxbar2x15In.qtype) (Out := Pxbar2x15Out.qtype)
        wPx emapPx.poMap hFlPx (encodePhysPiOfEmap emapPx.piMap wPx.nPi)
      let chNetIm := siliconStepOfElabWireW (In := BioChanIn.qtype) (Out := BioChanOut.qtype)
        wChIm emapChIm.poMap hFlChIm (encodePhysPiOfEmap emapChIm.piMap wChIm.nPi)
      let chNetSfr := siliconStepOfElabWireW (In := BioChanIn.qtype) (Out := BioChanOut.qtype)
        wChSfr emapChSfr.poMap hFlChSfr (encodePhysPiOfEmap emapChSfr.piMap wChSfr.nPi)
      parseElabAigWire OssBusLivePxbar2x15Cec.Live.oss_pxbar_2x15_full_elab_sb.toList = some wPx ∧
      parseElabToMiterMap OssBusLivePxbar2x15Cec.Live.oss_pxbar_2x15_full_emap_sb.toList =
        some emapPx ∧
      parseElabAigWire (ossBioChanElabSb (.imem ⟨0, by decide⟩)).toList = some wChIm ∧
      parseElabToMiterMap (ossBioChanEmapSb (.imem ⟨0, by decide⟩)).toList = some emapChIm ∧
      parseElabAigWire (ossBioChanElabSb .sfr).toList = some wChSfr ∧
      parseElabToMiterMap (ossBioChanEmapSb .sfr).toList = some emapChSfr ∧
      ∃ (aPx0 : BitVec Pxbar2x15State.qtype.size) (aChIm0 aChSfr0 : BitVec 2607)
        (pxIn1 pxIn2 pxIn3 pxIn4 : Nat → Pxbar2x15In)
        (imPre1 imPost1 imPre2 imPost2 sfrPre3 sfrPost3 sfrPre4 sfrPost4 : List BioChanIn)
        (prIm prEv : BitVec 32)
        (b1 b2 b3 b4 b5 b6 : AmbaBusState) (bio1 bio2 : BioSystem),
        let aPx1 := netStateAt pxNet aPx0 (fun k => Pxbar2x15In.qtype.pack (pxIn1 k).toQ) 8
        let aPx2 := netStateAt pxNet aPx1 (fun k => Pxbar2x15In.qtype.pack (pxIn2 k).toQ) 9
        let aPx3 := netStateAt pxNet aPx2 (fun k => Pxbar2x15In.qtype.pack (pxIn3 k).toQ) 11
        let aChIm1 := (runNetStepList chNetIm
          (runNetStepList chNetIm aChIm0 (imPre1.map packBioChanIn)).1
          (imPost1.map packBioChanIn)).1
        let aChSfr1 := (runNetStepList chNetSfr
          (runNetStepList chNetSfr aChSfr0 (sfrPre3.map packBioChanIn)).1
          (sfrPost3.map packBioChanIn)).1
        -- Chained real Yosys `ElabAigWire` netlist readbacks on post-write states
        ((Pxbar2x15Out.ofQ (Pxbar2x15Out.qtype.unpack
            (netOutAt pxNet aPx1 (fun k => Pxbar2x15In.qtype.pack (pxIn2 k).toQ) 8))).s0.r =
          { data := prIm, resp := 0#2, valid := 1#1 }) ∧
        ((Pxbar2x15Out.ofQ (Pxbar2x15Out.qtype.unpack
            (netOutAt pxNet aPx3 (fun k => Pxbar2x15In.qtype.pack (pxIn4 k).toQ) 11))).s0.r =
          { data := prEv, resp := 0#2, valid := 1#1 }) ∧
        (∃ o ∈ (runNetStepList chNetIm
            (runNetStepList chNetIm aChIm1 (imPre2.map packBioChanIn)).1
            (imPost2.map packBioChanIn)).2,
          let u := BioChanOut.ofQ (BioChanOut.qtype.unpack o)
          u.s.r.valid = 1#1 ∧ u.s.r.data = prIm ∧ u.s.r.resp = 0#2) ∧
        (∃ o ∈ (runNetStepList chNetSfr
            (runNetStepList chNetSfr aChSfr1 (sfrPre4.map packBioChanIn)).1
            (sfrPost4.map packBioChanIn)).2,
          let u := BioChanOut.ofQ (BioChanOut.qtype.unpack o)
          u.s.r.valid = 1#1 ∧ u.s.r.data = prEv ∧ u.s.r.resp = 0#2) ∧
        -- Chained unmodified `AmbaBus.lean` steps (`IMEM0 WR -> IMEM0 RD -> SFR WR -> SFR RD`)
        AmbaBusStep (b0, BioSystem.init) (.store bwIm) (b1, BioSystem.init) ∧
        AmbaBusStep (b1, BioSystem.init) .tau (b2, bio1) ∧
        AmbaBusStep (b2, bio1) (.load imem0Addr 32 prIm true) (b3, bio1) ∧
        AmbaBusStep (b3, bio1) (.store bwCtrl) (b4, bio1) ∧
        AmbaBusStep (b4, bio1) .tau (b5, bio2) ∧
        AmbaBusStep (b5, bio2) (.load HW_BIO_SFR_EVENT_STATUS 32 prEv true) (b6, bio2)) ∧
    -- Part 2: Path 2 LIVE chained 4-op execution on Yosys `sync_b1` + `apb_bio_mux`
    (∃ (wSy : ElabAigWire) (emapSy : ElabToMiterMap)
       (hFlSy : wSy.nFlop = OssAhbToAhbSyncState.qtype.size)
       (wAp : ElabAigWire) (emapAp : ElabToMiterMap)
       (hFlAp : wAp.nFlop = OssAhbToApbState.qtype.size),
      let syNet := siliconStepOfElabWireW (In := OssAhbToAhbSyncIn.qtype)
        (Out := OssAhbToAhbSyncOut.qtype) wSy emapSy.poMap hFlSy
        (encodePhysPiOfEmap emapSy.piMap wSy.nPi)
      let apNet := siliconStepOfElabWireW (In := OssAhbToApbBioMuxIn.qtype)
        (Out := OssAhbToApbBioMuxOut.qtype) wAp emapAp.poMap hFlAp
        (encodePhysPiOfEmap emapAp.piMap wAp.nPi)
      parseElabAigWire OssBusLiveDaricCec.Live.oss_ahb_to_ahb_sync_b1_elab_sb.toList = some wSy ∧
      parseElabToMiterMap OssBusLiveDaricCec.Live.oss_ahb_to_ahb_sync_b1_emap_sb.toList =
        some emapSy ∧
      parseElabAigWire OssBusLiveDaricCec.Live.oss_ahb_to_apb_bio_mux_elab_sb.toList = some wAp ∧
      parseElabToMiterMap OssBusLiveDaricCec.Live.oss_ahb_to_apb_bio_mux_emap_sb.toList =
        some emapAp ∧
      ∃ (aSy0 : BitVec OssAhbToAhbSyncState.qtype.size) (aAp0 : BitVec OssAhbToApbState.qtype.size)
        (syIn1 syIn2 syIn3 syIn4 : Nat → OssAhbToAhbSyncIn)
        (apIn1 apIn2 apIn3 apIn4 : Nat → OssAhbToApbBioMuxIn)
        (prIm prEv : BitVec 32)
        (b1 b2 b3 b4 b5 b6 : AmbaBusState) (bio1 bio2 : BioSystem),
        let aSy1 := netStateAt syNet aSy0 (fun k => OssAhbToAhbSyncIn.qtype.pack (syIn1 k).toQ) 4
        let aSy2 := netStateAt syNet aSy1 (fun k => OssAhbToAhbSyncIn.qtype.pack (syIn2 k).toQ) 4
        let aSy3 := netStateAt syNet aSy2 (fun k => OssAhbToAhbSyncIn.qtype.pack (syIn3 k).toQ) 4
        let aAp1 := netStateAt apNet aAp0 (fun k => OssAhbToApbBioMuxIn.qtype.pack (apIn1 k).toQ) 4
        let aAp2 := netStateAt apNet aAp1 (fun k => OssAhbToApbBioMuxIn.qtype.pack (apIn2 k).toQ) 4
        let aAp3 := netStateAt apNet aAp2 (fun k => OssAhbToApbBioMuxIn.qtype.pack (apIn3 k).toQ) 4
        (OssAhbToAhbSyncOut.ofQ (OssAhbToAhbSyncOut.qtype.unpack
          (netOutAt syNet aSy1
            (fun k => OssAhbToAhbSyncIn.qtype.pack (syIn2 k).toQ) 3))).hreadyouts = 1#1 ∧
        (OssAhbToAhbSyncOut.ofQ (OssAhbToAhbSyncOut.qtype.unpack
          (netOutAt syNet aSy3
            (fun k => OssAhbToAhbSyncIn.qtype.pack (syIn4 k).toQ) 3))).hreadyouts = 1#1 ∧
        (OssAhbToApbBioMuxOut.ofQ (OssAhbToApbBioMuxOut.qtype.unpack
          (netOutAt apNet aAp3
            (fun k => OssAhbToApbBioMuxIn.qtype.pack (apIn4 k).toQ) 3))).hreadyout = 1#1 ∧
        AmbaBusStep (b0, BioSystem.init) (.store bwIm) (b1, BioSystem.init) ∧
        AmbaBusStep (b1, BioSystem.init) .tau (b2, bio1) ∧
        AmbaBusStep (b2, bio1) (.load imem0Addr 32 prIm true) (b3, bio1) ∧
        AmbaBusStep (b3, bio1) (.store bwCtrl) (b4, bio1) ∧
        AmbaBusStep (b4, bio1) .tau (b5, bio2) ∧
        AmbaBusStep (b5, bio2) (.load HW_BIO_SFR_EVENT_STATUS 32 prEv true) (b6, bio2)) := by
  intro imem0Addr b0 bwIm bwCtrl
  have hImAl : (imem0Addr &&& 3#32) = 0#32 := (imemWordAddr_props ⟨0, by decide⟩ 0#10).2.1
  have hDecIm : decodeBioPort imem0Addr = some (.imem ⟨0, by decide⟩, 0x000#12) := by decide
  have hDecCtrl : decodeBioPort HW_BIO_SFR_CTRL = some (.sfr, 0x000#12) := by decide
  have hDecEv : decodeBioPort HW_BIO_SFR_EVENT_STATUS = some (.sfr, 0x040#12) := by decide
  let chDef := BioChanState.ofQ BioChanState.qtype.default
  let rstIn : BioChanIn :=
    { ticks := { tick_sys_clk := 1#1, tick_p_clk := 1#1 }
    , sys_rst := 1#1, p_rst := 1#1, s := axilIdleReq 0#1 0#1
    , prdata := 0#32, pready := 1#1, pslverr := 0#1 }
  let chInit (p : BioPort) : BioChanState :=
    let base := bioPortBase24 p
    (stepBioChannel base (stepBioChannel base (stepBioChannel base chDef rstIn).1 rstIn).1 rstIn).1
  have hChInv : ∀ p, BioChanIdleInv (chInit p) ∧ BioChanDeadBitsInv (chInit p) := fun p =>
    let h := bioChannel_reset_reaches_inv (bioPortBase24 p) chDef (axilIdleReq 0#1 0#1) 0#32 1#1 0#1
    ⟨h.1, h.2.2.2⟩
  let b1 := postWriteBusState b0 bwIm
  let eff1 := canonicalCommitWrite b1 BioSystem.init bwIm
  let b2 : AmbaBusState :=
    { b1 with wq := b0.wq, imemLatch := eff1.2.1, restartActive := eff1.2.2,
              cfgTainted := b1.cfgTainted || !isModeledBusOp (.write bwIm) }
  rcases bioApbReadSpec_total b2 eff1.1 imem0Addr with ⟨prIm, b3, hSpIm⟩
  have hB3Wq : b3.wq = [] := by
    dsimp only [BioApbReadSpec] at hSpIm
    have hRdKind : decodeBioRead imem0Addr = .imem ⟨0, by decide⟩ 0#10 := by decide
    rw [hRdKind] at hSpIm
    dsimp only at hSpIm
    by_cases hEn : eff1.1.coreEnabled.get ⟨0, by decide⟩ = false
    · simp only [hEn, ↓reduceIte] at hSpIm
      rw [hSpIm.2]
    · simp only [hEn] at hSpIm
      obtain ⟨_, hEq⟩ := hSpIm; rw [hEq]
  let b4 := postWriteBusState b3 bwCtrl
  let eff2 := canonicalCommitWrite b4 eff1.1 bwCtrl
  let b5 : AmbaBusState :=
    { b4 with wq := b3.wq, imemLatch := eff2.2.1, restartActive := eff2.2.2,
              cfgTainted := b4.cfgTainted || !isModeledBusOp (.write bwCtrl) }
  rcases bioApbReadSpec_total b5 eff2.1 HW_BIO_SFR_EVENT_STATUS with ⟨prEv, b6, hSpEv⟩
  constructor
  · -- Part 1: Path 1 LIVE chained 4-op execution
    have hP1_1 := synthesized_oss_path1_refines_ambaBus imem0Addr (.imem ⟨0, by decide⟩) 0x000#12
      hDecIm hImAl pxbar2x15ReadyState pxbar2x15ReadyState_idleInv
      (chInit (.imem ⟨0, by decide⟩)) (hChInv _).1 (hChInv _).2 b0 BioSystem.init
    rcases hP1_1 with ⟨_, _, wPx, emapPx, hFlPx, wChIm, emapChIm, hFlChIm,
      hElPx, hMpPx, _, hElIm, hMpIm, _, _, hW1Fn, _⟩
    let pxIn1 := pxbarCleanWriteInputs imem0Addr 0x0000_0013#32 0xF#4 0#2 (.imem ⟨0, by decide⟩) 0
    let imPre1 := bioCanonWrPre (chInit (.imem ⟨0, by decide⟩)).a2a.cmd.read imem0Addr
      0x0000_0013#32 0xF#4
    have hW1 := hW1Fn 0x0000_0013#32 0 pxIn1 imPre1 bioCanonWrPost
      (pxbarCleanWriteInputs_valid _ _ _ _ _ _) (bioChanCleanWriteSched_canon _ _ _ _)
      (by simp [b0]) eff1.1 eff1.2.1 eff1.2.2 (canonicalCommitWrite_sem b1 BioSystem.init bwIm)
    let px1 := Pxbar2x15State.ofQ
      (qOssPxbar2x15Full.stateAt pxbar2x15ReadyState.toQ (fun k => (pxIn1 k).toQ) 8)
    let chIm1 := (runBioChan (bioPortBase24 (.imem ⟨0, by decide⟩))
      (runBioChan (bioPortBase24 (.imem ⟨0, by decide⟩)) (chInit (.imem ⟨0, by decide⟩)) imPre1).1
      bioCanonWrPost).1
    have hP1_2 := synthesized_oss_path1_refines_ambaBus imem0Addr (.imem ⟨0, by decide⟩) 0x000#12
      hDecIm hImAl px1 hW1.2.1 chIm1 hW1.2.2.2.2.2.2.2.2.2.1 hW1.2.2.2.2.2.2.2.2.2.2.1 b2 eff1.1
    rcases hP1_2 with ⟨_, _, wPx2, emapPx2, hFlPx2, wChIm2, emapChIm2, hFlChIm2,
      hElPx2, hMpPx2, _, hElIm2, hMpIm2, _, _, _, hR2Fn⟩
    have hEqPx2 : wPx2 = wPx := Option.some.inj (hElPx2.symm.trans hElPx)
    have hEqMPx2 : emapPx2 = emapPx := Option.some.inj (hMpPx2.symm.trans hMpPx)
    have hEqIm2 : wChIm2 = wChIm := Option.some.inj (hElIm2.symm.trans hElIm)
    have hEqMIm2 : emapChIm2 = emapChIm := Option.some.inj (hMpIm2.symm.trans hMpIm)
    subst wPx2; subst emapPx2; subst wChIm2; subst emapChIm2
    let pxIn2 := pxbarCleanReadInputs imem0Addr prIm 0#2 (.imem ⟨0, by decide⟩) 2
    let imPre2 := bioCanonRdPre chIm1.a2a.cmd.read imem0Addr prIm
    have hR2 := hR2Fn prIm 2 pxIn2 imPre2 bioCanonRdPost b3
      (pxbarCleanReadInputs_valid _ _ _ _ _) (bioChanCleanReadSched_canon _ _ _) hSpIm
    let px2 := Pxbar2x15State.ofQ (qOssPxbar2x15Full.stateAt px1.toQ (fun k => (pxIn2 k).toQ) 9)
    have hP1_3 := synthesized_oss_path1_refines_ambaBus HW_BIO_SFR_CTRL .sfr 0x000#12
      hDecCtrl rfl px2 hR2.2.1 (chInit .sfr) (hChInv .sfr).1 (hChInv .sfr).2 b3 eff1.1
    rcases hP1_3 with ⟨_, _, wPx3, emapPx3, hFlPx3, wChSfr, emapChSfr, hFlChSfr,
      hElPx3, hMpPx3, _, hElSfr, hMpSfr, _, _, hW3Fn, _⟩
    have hEqPx3 : wPx3 = wPx := Option.some.inj (hElPx3.symm.trans hElPx)
    have hEqMPx3 : emapPx3 = emapPx := Option.some.inj (hMpPx3.symm.trans hMpPx)
    subst wPx3; subst emapPx3
    let pxIn3 := pxbarCleanWriteInputs HW_BIO_SFR_CTRL 1#32 0xF#4 0#2 .sfr 3
    let sfrPre3 := bioPaddedWrPre (chInit .sfr).a2a.cmd.read HW_BIO_SFR_CTRL 1#32 0xF#4
    have hW3 := hW3Fn 1#32 3 pxIn3 sfrPre3 bioPaddedWrPost
      (pxbarCleanWriteInputs_valid _ _ _ _ _ _) (bioChanCleanWriteSched_padded _ _ _ _)
      (by simp [hB3Wq]) eff2.1 eff2.2.1 eff2.2.2 (canonicalCommitWrite_sem b4 eff1.1 bwCtrl)
    let px3 := Pxbar2x15State.ofQ (qOssPxbar2x15Full.stateAt px2.toQ (fun k => (pxIn3 k).toQ) 11)
    let chSfr1 := (runBioChan (bioPortBase24 .sfr)
      (runBioChan (bioPortBase24 .sfr) (chInit .sfr) sfrPre3).1 bioPaddedWrPost).1
    have hP1_4 := synthesized_oss_path1_refines_ambaBus HW_BIO_SFR_EVENT_STATUS .sfr 0x040#12
      hDecEv rfl px3 hW3.2.1 chSfr1 hW3.2.2.2.2.2.2.2.2.2.1 hW3.2.2.2.2.2.2.2.2.2.2.1 b5 eff2.1
    rcases hP1_4 with ⟨_, _, wPx4, emapPx4, hFlPx4, wChSfr2, emapChSfr2, hFlChSfr2,
      hElPx4, hMpPx4, _, hElSfr2, hMpSfr2, _, _, _, hR4Fn⟩
    have hEqPx4 : wPx4 = wPx := Option.some.inj (hElPx4.symm.trans hElPx)
    have hEqMPx4 : emapPx4 = emapPx := Option.some.inj (hMpPx4.symm.trans hMpPx)
    have hEqSfr2 : wChSfr2 = wChSfr := Option.some.inj (hElSfr2.symm.trans hElSfr)
    have hEqMSfr2 : emapChSfr2 = emapChSfr := Option.some.inj (hMpSfr2.symm.trans hMpSfr)
    subst wPx4; subst emapPx4; subst wChSfr2; subst emapChSfr2
    let pxIn4 := pxbarCleanReadInputs HW_BIO_SFR_EVENT_STATUS prEv 0#2 .sfr 5
    let sfrPre4 := bioPaddedRdPre chSfr1.a2a.cmd.read HW_BIO_SFR_EVENT_STATUS prEv
    have hR4 := hR4Fn prEv 5 pxIn4 sfrPre4 bioPaddedRdPost b6
      (pxbarCleanReadInputs_valid _ _ _ _ _) (bioChanCleanReadSched_padded _ _ _) hSpEv
    refine ⟨wPx, emapPx, hFlPx, wChIm, emapChIm, hFlChIm, wChSfr, emapChSfr, hFlChSfr,
      hElPx, hMpPx, hElIm, hMpIm, hElSfr, hMpSfr,
      applyRMap (PackedPerm16k.permFn OssBusLivePxbar2x15Cec.Live.oss_pxbar_2x15_full_perm_ok)
        (fun i => (0 : Nat).testBit i.val) (Pxbar2x15State.qtype.pack pxbar2x15ReadyState.toQ),
      applyRMap (fun i => i) (fun _ => false)
        (rmProjSt (packedProjFn (ossBioChanProjBd (.imem ⟨0, by decide⟩)))
          (chInit (.imem ⟨0, by decide⟩)).toQ),
      applyRMap (fun i => i) (fun _ => false)
        (rmProjSt (packedProjFn (ossBioChanProjBd .sfr)) (chInit .sfr).toQ),
      pxIn1, pxIn2, pxIn3, pxIn4,
      imPre1, bioCanonWrPost, imPre2, bioCanonRdPost,
      sfrPre3, bioPaddedWrPost, sfrPre4, bioPaddedRdPost,
      prIm, prEv, b1, b2, b3, b4, b5, b6, eff1.1, eff2.1,
      ?_, ?_, ?_, ?_,
      hW1.2.2.2.2.2.2.2.2.2.2.2.1, hW1.2.2.2.2.2.2.2.2.2.2.2.2,
      hR2.2.2.2.2.2.2.2.2.2.2.2,
      hW3.2.2.2.2.2.2.2.2.2.2.2.1, hW3.2.2.2.2.2.2.2.2.2.2.2.2,
      hR4.2.2.2.2.2.2.2.2.2.2.2⟩
    · have hA1 := hW1.2.2.1
      rw [← Pxbar2x15State.toQ_ofQ
        (qOssPxbar2x15Full.stateAt pxbar2x15ReadyState.toQ (fun k => (pxIn1 k).toQ) 8)] at hA1
      rw [hA1, hR2.1 8 (by decide), QType.unpack_pack]
      have hRdPx := pxbarCleanReadInputs_valid imem0Addr prIm 0#2 (.imem ⟨0, by decide⟩) 2
      exact (qOssPxbar2x15Full_bio_read_exact px1 hW1.2.1 imem0Addr prIm 0#2 (.imem ⟨0, by decide⟩)
        0x000#12 2 hDecIm pxIn2 hRdPx.1 hRdPx.2.1 hRdPx.2.2.1 hRdPx.2.2.2.1 hRdPx.2.2.2.2.1
        hRdPx.2.2.2.2.2.1 hRdPx.2.2.2.2.2.2.1 hRdPx.2.2.2.2.2.2.2).2.2.2.2.2.2.1
    · have hA1 := hW1.2.2.1
      have hA2 := hR2.2.2.1
      have hA3 := hW3.2.2.1
      rw [← Pxbar2x15State.toQ_ofQ
        (qOssPxbar2x15Full.stateAt pxbar2x15ReadyState.toQ (fun k => (pxIn1 k).toQ) 8)] at hA1
      rw [← Pxbar2x15State.toQ_ofQ
        (qOssPxbar2x15Full.stateAt px1.toQ (fun k => (pxIn2 k).toQ) 9)] at hA2
      rw [← Pxbar2x15State.toQ_ofQ
        (qOssPxbar2x15Full.stateAt px2.toQ (fun k => (pxIn3 k).toQ) 11)] at hA3
      rw [hA1, hA2, hA3, hR4.1 11 (by decide), QType.unpack_pack]
      have hRdPx := pxbarCleanReadInputs_valid HW_BIO_SFR_EVENT_STATUS prEv 0#2 .sfr 5
      exact (qOssPxbar2x15Full_bio_read_exact px3 hW3.2.1 HW_BIO_SFR_EVENT_STATUS prEv 0#2 .sfr
        0x040#12 5 hDecEv pxIn4 hRdPx.1 hRdPx.2.1 hRdPx.2.2.1 hRdPx.2.2.2.1 hRdPx.2.2.2.2.1
        hRdPx.2.2.2.2.2.1 hRdPx.2.2.2.2.2.2.1 hRdPx.2.2.2.2.2.2.2).2.2.2.2.2.2.1
    · have hCh1Eq :
          (runNetStepList
            (siliconStepOfElabWireW (In := BioChanIn.qtype) (Out := BioChanOut.qtype)
              wChIm emapChIm.poMap hFlChIm (encodePhysPiOfEmap emapChIm.piMap wChIm.nPi))
            (runNetStepList
              (siliconStepOfElabWireW (In := BioChanIn.qtype) (Out := BioChanOut.qtype)
                wChIm emapChIm.poMap hFlChIm (encodePhysPiOfEmap emapChIm.piMap wChIm.nPi))
              (applyRMap (fun i => i) (fun _ => false)
                (rmProjSt (packedProjFn (ossBioChanProjBd (.imem ⟨0, by decide⟩)))
                  (chInit (.imem ⟨0, by decide⟩)).toQ))
              (imPre1.map packBioChanIn)).1
            (bioCanonWrPost.map packBioChanIn)).1 =
          applyRMap (fun i => i) (fun _ => false)
            (rmProjSt (packedProjFn (ossBioChanProjBd (.imem ⟨0, by decide⟩))) chIm1.toQ) :=
        hW1.2.2.2.2.2.1
      rw [hCh1Eq, hR2.2.2.2.2.1]
      obtain ⟨o, hMem, hV, hD, hR⟩ := hR2.2.2.2.2.2.2.2.2.1
      refine ⟨BioChanOut.qtype.pack o.toQ, List.mem_map.mpr ⟨o, hMem, rfl⟩, ?_⟩
      simpa [QType.unpack_pack, BioChanOut.ofQ_toQ] using ⟨hV, hD, hR⟩
    · have hCh3Eq :
          (runNetStepList
            (siliconStepOfElabWireW (In := BioChanIn.qtype) (Out := BioChanOut.qtype)
              wChSfr emapChSfr.poMap hFlChSfr (encodePhysPiOfEmap emapChSfr.piMap wChSfr.nPi))
            (runNetStepList
              (siliconStepOfElabWireW (In := BioChanIn.qtype) (Out := BioChanOut.qtype)
                wChSfr emapChSfr.poMap hFlChSfr (encodePhysPiOfEmap emapChSfr.piMap wChSfr.nPi))
              (applyRMap (fun i => i) (fun _ => false)
                (rmProjSt (packedProjFn (ossBioChanProjBd .sfr)) (chInit .sfr).toQ))
              (sfrPre3.map packBioChanIn)).1
            (bioPaddedWrPost.map packBioChanIn)).1 =
          applyRMap (fun i => i) (fun _ => false)
            (rmProjSt (packedProjFn (ossBioChanProjBd .sfr)) chSfr1.toQ) :=
        hW3.2.2.2.2.2.1
      rw [hCh3Eq, hR4.2.2.2.2.1]
      obtain ⟨o, hMem, hV, hD, hR⟩ := hR4.2.2.2.2.2.2.2.2.1
      refine ⟨BioChanOut.qtype.pack o.toQ, List.mem_map.mpr ⟨o, hMem, rfl⟩, ?_⟩
      simpa [QType.unpack_pack, BioChanOut.ofQ_toQ] using ⟨hV, hD, hR⟩
  · -- Part 2: Path 2 LIVE chained 4-op execution
    let syDef := OssAhbToAhbSyncIn.ofQ OssAhbToAhbSyncIn.qtype.default
    let apDef := OssAhbToApbBioMuxIn.ofQ OssAhbToApbBioMuxIn.qtype.default
    let zVec := QVec.ofFn (fun _ : Fin 16 => 0#32)
    have hP2_1 := synthesized_oss_path2_refines_ambaBus imem0Addr (.imem ⟨0, by decide⟩) 0x000#12
      hDecIm hImAl ossAhbToApbResetState rfl b0 BioSystem.init
    rcases hP2_1 with ⟨_, _, wSy, emapSy, hFlSy, wAp, emapAp, hFlAp,
      hElSy, hMpSy, _, hElAp, hMpAp, _, _, _, hW1Fn, _⟩
    have hW1 := hW1Fn 0x0000_0013#32 0#4 0#4 zVec zVec zVec 0xFFFF#16 0xFFFF#16 0xFFFF#16
      0#16 0#16 0#16 (by decide) (by decide) syDef apDef (by simp [b0])
      eff1.1 eff1.2.1 eff1.2.2 (canonicalCommitWrite_sem b1 BioSystem.init bwIm)
    let syIn1 := ossSyncSingleInputs imem0Addr 0x0000_0013#32 0#32 1#1 0#4 0#4 syDef
    let apIn1 := ossApbMuxInputs imem0Addr 0x0000_0013#32 1#1 0#4 zVec zVec zVec
      0xFFFF#16 0xFFFF#16 0xFFFF#16 0#16 0#16 0#16 apDef
    let stAp1 := OssAhbToApbState.ofQ
      (qOssAhbToApbBioMux.stateAt ossAhbToApbResetState.toQ (fun k => (apIn1 k).toQ) 4)
    have hStAp1Idle : stAp1.state_q = 0#3 := apb_reset_step_idle _
    have hP2_2 := synthesized_oss_path2_refines_ambaBus imem0Addr (.imem ⟨0, by decide⟩) 0x000#12
      hDecIm hImAl stAp1 hStAp1Idle b2 eff1.1
    rcases hP2_2 with ⟨_, _, wSy2, emapSy2, hFlSy2, wAp2, emapAp2, hFlAp2,
      hElSy2, hMpSy2, _, hElAp2, hMpAp2, _, _, _, _, hR2Fn⟩
    have hEqSy2 : wSy2 = wSy := Option.some.inj (hElSy2.symm.trans hElSy)
    have hEqMSy2 : emapSy2 = emapSy := Option.some.inj (hMpSy2.symm.trans hMpSy)
    have hEqAp2 : wAp2 = wAp := Option.some.inj (hElAp2.symm.trans hElAp)
    have hEqMAp2 : emapAp2 = emapAp := Option.some.inj (hMpAp2.symm.trans hMpAp)
    subst wSy2; subst emapSy2; subst wAp2; subst emapAp2
    have hR2 := hR2Fn prIm 0#4 0#4 zVec zVec (QVec.ofFn fun _ => prIm)
      0xFFFF#16 0xFFFF#16 0xFFFF#16 0#16 0#16 0#16
      (qvec_getD_ofFn32 _ ⟨(bioPortApbIdx (.imem ⟨0, by decide⟩)).toNat,
        (bioPortApbIdx (.imem ⟨0, by decide⟩)).isLt⟩)
      (by decide) (by decide) syDef apDef b3 hSpIm
    let syIn2 := ossSyncSingleInputs imem0Addr 0#32 prIm 0#1 0#4 0#4 syDef
    let apIn2 := ossApbMuxInputs imem0Addr 0#32 0#1 0#4 zVec zVec (QVec.ofFn fun _ => prIm)
      0xFFFF#16 0xFFFF#16 0xFFFF#16 0#16 0#16 0#16 apDef
    let stAp2 := OssAhbToApbState.ofQ
      (qOssAhbToApbBioMux.stateAt stAp1.toQ (fun k => (apIn2 k).toQ) 4)
    have hStAp2Idle : stAp2.state_q = 0#3 := apb_reset_step_idle _
    have hP2_3 := synthesized_oss_path2_refines_ambaBus HW_BIO_SFR_CTRL .sfr 0x000#12
      hDecCtrl rfl stAp2 hStAp2Idle b3 eff1.1
    rcases hP2_3 with ⟨_, _, wSy3, emapSy3, hFlSy3, wAp3, emapAp3, hFlAp3,
      hElSy3, hMpSy3, _, hElAp3, hMpAp3, _, _, _, hW3Fn, _⟩
    have hEqSy3 : wSy3 = wSy := Option.some.inj (hElSy3.symm.trans hElSy)
    have hEqMSy3 : emapSy3 = emapSy := Option.some.inj (hMpSy3.symm.trans hMpSy)
    have hEqAp3 : wAp3 = wAp := Option.some.inj (hElAp3.symm.trans hElAp)
    have hEqMAp3 : emapAp3 = emapAp := Option.some.inj (hMpAp3.symm.trans hMpAp)
    subst wSy3; subst emapSy3; subst wAp3; subst emapAp3
    have hW3 := hW3Fn 1#32 0#4 0#4 zVec zVec zVec 0xFFFF#16 0xFFFF#16 0xFFFF#16
      0#16 0#16 0#16 (by decide) (by decide) syDef apDef (by simp [hB3Wq])
      eff2.1 eff2.2.1 eff2.2.2 (canonicalCommitWrite_sem b4 eff1.1 bwCtrl)
    let syIn3 := ossSyncSingleInputs HW_BIO_SFR_CTRL 1#32 0#32 1#1 0#4 0#4 syDef
    let apIn3 := ossApbMuxInputs HW_BIO_SFR_CTRL 1#32 1#1 0#4 zVec zVec zVec
      0xFFFF#16 0xFFFF#16 0xFFFF#16 0#16 0#16 0#16 apDef
    let stAp3 := OssAhbToApbState.ofQ
      (qOssAhbToApbBioMux.stateAt stAp2.toQ (fun k => (apIn3 k).toQ) 4)
    have hStAp3Idle : stAp3.state_q = 0#3 := apb_reset_step_idle _
    have hP2_4 := synthesized_oss_path2_refines_ambaBus HW_BIO_SFR_EVENT_STATUS .sfr 0x040#12
      hDecEv rfl stAp3 hStAp3Idle b5 eff2.1
    rcases hP2_4 with ⟨_, _, wSy4, emapSy4, hFlSy4, wAp4, emapAp4, hFlAp4,
      hElSy4, hMpSy4, _, hElAp4, hMpAp4, _, _, _, _, hR4Fn⟩
    have hEqSy4 : wSy4 = wSy := Option.some.inj (hElSy4.symm.trans hElSy)
    have hEqMSy4 : emapSy4 = emapSy := Option.some.inj (hMpSy4.symm.trans hMpSy)
    have hEqAp4 : wAp4 = wAp := Option.some.inj (hElAp4.symm.trans hElAp)
    have hEqMAp4 : emapAp4 = emapAp := Option.some.inj (hMpAp4.symm.trans hMpAp)
    subst wSy4; subst emapSy4; subst wAp4; subst emapAp4
    have hR4 := hR4Fn prEv 0#4 0#4 zVec zVec (QVec.ofFn fun _ => prEv)
      0xFFFF#16 0xFFFF#16 0xFFFF#16 0#16 0#16 0#16
      (qvec_getD_ofFn32 _ ⟨(bioPortApbIdx .sfr).toNat, (bioPortApbIdx .sfr).isLt⟩)
      (by decide) (by decide) syDef apDef b6 hSpEv
    let syIn4 := ossSyncSingleInputs HW_BIO_SFR_EVENT_STATUS 0#32 prEv 0#1 0#4 0#4 syDef
    let apIn4 := ossApbMuxInputs HW_BIO_SFR_EVENT_STATUS 0#32 0#1 0#4 zVec zVec
      (QVec.ofFn fun _ => prEv) 0xFFFF#16 0xFFFF#16 0xFFFF#16 0#16 0#16 0#16 apDef
    have hSy1Eq :
        qOssAhbToAhbSync.stateAt ossAhbToAhbSyncResetState.toQ (fun k => (syIn1 k).toQ) 4 =
          ossAhbToAhbSyncResetState.toQ := sync_reset_step_eq _
    have hSy2Eq :
        qOssAhbToAhbSync.stateAt ossAhbToAhbSyncResetState.toQ (fun k => (syIn2 k).toQ) 4 =
          ossAhbToAhbSyncResetState.toQ := sync_reset_step_eq _
    have hSy3Eq :
        qOssAhbToAhbSync.stateAt ossAhbToAhbSyncResetState.toQ (fun k => (syIn3 k).toQ) 4 =
          ossAhbToAhbSyncResetState.toQ := sync_reset_step_eq _
    have hSyOut2 :
        (OssAhbToAhbSyncOut.ofQ
          (qOssAhbToAhbSync.outAt ossAhbToAhbSyncResetState.toQ
            (fun k => (syIn2 k).toQ) 3)).hreadyouts = 1#1 :=
      (daricOssBridge_path2_read_refines_ambaBus stAp1 hStAp1Idle imem0Addr prIm
        (.imem ⟨0, by decide⟩) 0x000#12 hDecIm hImAl 0#4 0#4 zVec zVec (QVec.ofFn fun _ => prIm)
        0xFFFF#16 0xFFFF#16 0xFFFF#16 0#16 0#16 0#16
        (qvec_getD_ofFn32 _ ⟨(bioPortApbIdx (.imem ⟨0, by decide⟩)).toNat,
          (bioPortApbIdx (.imem ⟨0, by decide⟩)).isLt⟩)
        (by decide) (by decide) syDef apDef b2 b3 eff1.1 hSpIm).1.2.2.2.2.1
    have hSyOut4 :
        (OssAhbToAhbSyncOut.ofQ
          (qOssAhbToAhbSync.outAt ossAhbToAhbSyncResetState.toQ
            (fun k => (syIn4 k).toQ) 3)).hreadyouts = 1#1 :=
      (daricOssBridge_path2_read_refines_ambaBus stAp3 hStAp3Idle HW_BIO_SFR_EVENT_STATUS prEv
        .sfr 0x040#12 hDecEv rfl 0#4 0#4 zVec zVec (QVec.ofFn fun _ => prEv)
        0xFFFF#16 0xFFFF#16 0xFFFF#16 0#16 0#16 0#16
        (qvec_getD_ofFn32 _ ⟨(bioPortApbIdx .sfr).toNat, (bioPortApbIdx .sfr).isLt⟩)
        (by decide) (by decide) syDef apDef b5 b6 eff2.1 hSpEv).1.2.2.2.2.1
    have hApOut4 :
        (OssAhbToApbBioMuxOut.ofQ
          (qOssAhbToApbBioMux.outAt stAp3.toQ (fun k => (apIn4 k).toQ) 3)).hreadyout = 1#1 :=
      (daricOssBridge_path2_read_refines_ambaBus stAp3 hStAp3Idle HW_BIO_SFR_EVENT_STATUS prEv
        .sfr 0x040#12 hDecEv rfl 0#4 0#4 zVec zVec (QVec.ofFn fun _ => prEv)
        0xFFFF#16 0xFFFF#16 0xFFFF#16 0#16 0#16 0#16
        (qvec_getD_ofFn32 _ ⟨(bioPortApbIdx .sfr).toNat, (bioPortApbIdx .sfr).isLt⟩)
        (by decide) (by decide) syDef apDef b5 b6 eff2.1 hSpEv).2.2.2.1.1
    refine ⟨wSy, emapSy, hFlSy, wAp, emapAp, hFlAp, hElSy, hMpSy, hElAp, hMpAp,
      applyRMap (PackedPerm16k.permFn OssBusLiveDaricCec.Live.oss_ahb_to_ahb_sync_b1_perm_ok)
        (fun i => (0 : Nat).testBit i.val)
        (OssAhbToAhbSyncState.qtype.pack ossAhbToAhbSyncResetState.toQ),
      applyRMap (PackedPerm16k.permFn OssBusLiveDaricCec.Live.oss_ahb_to_apb_bio_mux_perm_ok)
        (fun i => (0 : Nat).testBit i.val)
        (OssAhbToApbState.qtype.pack ossAhbToApbResetState.toQ),
      syIn1, syIn2, syIn3, syIn4, apIn1, apIn2, apIn3, apIn4,
      prIm, prEv, b1, b2, b3, b4, b5, b6, eff1.1, eff2.1,
      ?_, ?_, ?_,
      hW1.2.2.2.2.1, hW1.2.2.2.2.2, hR2.2.2.2.2,
      hW3.2.2.2.2.1, hW3.2.2.2.2.2, hR4.2.2.2.2⟩
    · have hA1 := hW1.2.1
      rw [hSy1Eq] at hA1
      rw [hA1, hR2.1 3 (by decide), QType.unpack_pack]
      exact hSyOut2
    · have hA1 := hW1.2.1; rw [hSy1Eq] at hA1
      have hA2 := hR2.2.1; rw [hSy2Eq] at hA2
      have hA3 := hW3.2.1; rw [hSy3Eq] at hA3
      rw [hA1, hA2, hA3, hR4.1 3 (by decide), QType.unpack_pack]
      exact hSyOut4
    · have hP1 := hW1.2.2.2.1
      have hP2 := hR2.2.2.2.1
      have hP3 := hW3.2.2.2.1
      rw [← OssAhbToApbState.toQ_ofQ
        (qOssAhbToApbBioMux.stateAt ossAhbToApbResetState.toQ (fun k => (apIn1 k).toQ) 4)] at hP1
      rw [← OssAhbToApbState.toQ_ofQ
        (qOssAhbToApbBioMux.stateAt stAp1.toQ (fun k => (apIn2 k).toQ) 4)] at hP2
      rw [← OssAhbToApbState.toQ_ofQ
        (qOssAhbToApbBioMux.stateAt stAp2.toQ (fun k => (apIn3 k).toQ) 4)] at hP3
      rw [hP1, hP2, hP3, hR4.2.2.1 3 (by decide), QType.unpack_pack]
      exact hApOut4

/-! ## 4. Closed 19-Netlist (`37,049` FF) SHA-256 & Full-Suite Audit Bundles -/

/-- **Closed 11-Netlist SHA-256 Attestation Bundle (`16,193` Core Verified Flip-Flops):**
Bundles the 11 core verified x86-64 SHA-256 attestations (`ahb2apb`, `axil_cdc`, `axi2ahb`,
`oss_bio_chan` `.sfr`, 4 Daric bridges, and 3 `pxbar` crossbars). All 19 synthesized netlists
(`37,049` total verified flip-flops across all 9 BIO ports) are bundled in
`Live.oss_bus_all_19_netlists_verified`, and the full bundle combining all 19 closed zero-gap
equivalences, all 8 structurally linked mutants (`rc = 10` SAT), Path 1 (`∀ port`), Path 2, and
the live chained non-vacuity witness is `Live.oss_bus_refines_all_verified`. -/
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

/-- **Closed 19-Netlist SHA-256 Attestation Bundle (`37,049` Total Verified Flip-Flops):**
Bundles all 19 verified x86-64 SHA-256 attestations covering all 9 BIO ports (`0x124000..0x12C000`),
all 3 `pxbar` crossbars, all 3 channel leaves, and all 4 Path 2 Daric OSS bridges. -/
theorem oss_bus_all_19_netlists_verified :
    sha256Digest OssBusLiveLeafCec.Live.ahb2apb_bytes.toList =
      hexToBytes32 ahb2ApbSynthPin.sha256Hex ∧
    sha256Digest OssBusLiveLeafCec.Live.axil_cdc_bytes.toList =
      hexToBytes32 axilCdcSynthPin.sha256Hex ∧
    sha256Digest OssBusLiveAxi2AhbCec.Live.axi2ahb_bytes.toList =
      hexToBytes32 axi2AhbSynthPin.sha256Hex ∧
    (∀ port : BioPort,
      sha256Digest (ossBioChanBytes port).toList =
        hexToBytes32 (ossBioChanPin port).sha256Hex) ∧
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
      hexToBytes32 ossPxbar2x15FullSynthPin.sha256Hex := by
  refine ⟨OssBusLiveLeafCec.Live.ahb2apb_sha256_verified,
    OssBusLiveLeafCec.Live.axil_cdc_sha256_verified,
    OssBusLiveAxi2AhbCec.Live.axi2ahb_sha256_verified, ?_,
    OssBusLiveDaricCec.Live.oss_ahb_to_apb_sha256_verified,
    OssBusLiveDaricCec.Live.oss_ahb_to_apb_bio_mux_sha256_verified,
    OssBusLiveDaricCec.Live.oss_ahb_to_ahb_sync_b0_sha256_verified,
    OssBusLiveDaricCec.Live.oss_ahb_to_ahb_sync_b1_sha256_verified,
    OssBusLivePxbar1x9Cec.Live.oss_pxbar_1x9_bio_sha256_verified,
    OssBusLivePxbar2x9Cec.Live.oss_pxbar_2x9_bio_sha256_verified,
    OssBusLivePxbar2x15Cec.Live.oss_pxbar_2x15_full_sha256_verified⟩
  intro port
  rcases port with _ | ⟨i, hi⟩ | ⟨i, hi⟩
  · exact OssBusLiveBioChanCec.Live.oss_bio_chan_sha256_verified
  · match i, hi with
    | 0, _ => exact OssBusLiveBioChanImemCec.Live.oss_bio_chan_imem0_sha256_verified
    | 1, _ => exact OssBusLiveBioChanImemCec.Live.oss_bio_chan_imem1_sha256_verified
    | 2, _ => exact OssBusLiveBioChanImemCec.Live.oss_bio_chan_imem2_sha256_verified
    | 3, _ => exact OssBusLiveBioChanImemCec.Live.oss_bio_chan_imem3_sha256_verified
  · match i, hi with
    | 0, _ => exact OssBusLiveBioChanFifoCec.Live.oss_bio_chan_fifo0_sha256_verified
    | 1, _ => exact OssBusLiveBioChanFifoCec.Live.oss_bio_chan_fifo1_sha256_verified
    | 2, _ => exact OssBusLiveBioChanFifoCec.Live.oss_bio_chan_fifo2_sha256_verified
    | 3, _ => exact OssBusLiveBioChanFifoCec.Live.oss_bio_chan_fifo3_sha256_verified

end Live

run_meta do
  let thms : List Lean.Name :=
    [ ``Live.synthesized_oss_path1_refines_ambaBus
    , ``Live.synthesized_oss_path2_refines_ambaBus
    , ``Live.synthesized_oss_bus_refines_ambaBus_nonvacuous
    , ``Live.oss_bus_all_11_netlists_verified
    , ``Live.oss_bus_all_19_netlists_verified
    , ``OssBusLiveLeafCec.Live.leaf_all_verified
    , ``OssBusLiveAxi2AhbCec.Live.axi2ahb_all_verified
    , ``OssBusLiveBioChanCec.Live.oss_bio_chan_all_verified
    , ``OssBusLiveBioChanImemCec.Live.bio_chan_imem_all_verified
    , ``OssBusLiveBioChanFifoCec.Live.bio_chan_fifo_all_verified
    , ``OssBusLiveDaricCec.Live.daric_all_verified
    , ``OssBusLivePxbar1x9Cec.Live.oss_pxbar_1x9_bio_zero_gap_verified
    , ``OssBusLivePxbar2x9Cec.Live.oss_pxbar_2x9_bio_zero_gap_verified
    , ``OssBusLivePxbar2x15Cec.Live.oss_pxbar_2x15_all_verified ]
  let mut prf := Lean.mkConst thms.head!
  for nm in thms.tail! do prf ← Lean.Meta.mkAppM ``And.intro #[prf, Lean.mkConst nm]
  let bundleNm := `Bao1xOssBusNetlist.OssBusLiveRefinesAmbaBus.Live.oss_bus_refines_all_verified
  Lean.addDecl <| .thmDecl
    { name := bundleNm, levelParams := [], type := ← Lean.Meta.inferType prf, value := prf }
  JitCecCore.auditStd3PlusNativeObs [bundleNm] 118
  IO.println "OssBusLiveRefinesAmbaBus AXIOM AUDIT OK: 19 netlists + 8 mut + Path 1/2 + nonvac"

end

end Bao1xOssBusNetlist.OssBusLiveRefinesAmbaBus
