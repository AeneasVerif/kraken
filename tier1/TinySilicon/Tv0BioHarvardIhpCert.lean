/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TinySilicon.ZeroGapCert
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Soc
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.SocTraceBridge
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SramModel
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.QspiHarvard
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SocHarvard
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SocHarvardTraceBridge
public import LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsIhpSg13g2
public import LeanQbe.T.Examples.Quartz.TinySilicon.Verify.PostPnrStructuralAudit
public import LeanQbe.T.Examples.Quartz.TinySilicon.Verify.Tv0BioHarvardZeroGapBridge
public import LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001
public import LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
public import LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
public import LeanQbeAttest
import Tier1.Host
import LeanQbe.T.Amd64.Examples.NativeHmacHkdf
import LeanQbe.T.Amd64.Examples.NativeWordAig
import LeanQbe.T.Amd64.Examples.NativeElabAig
import LeanQbe.T.Amd64.Examples.NativeVerilogSpan
import LeanQbe.T.Amd64.Examples.NativeShardCover
import Tier1.Host.CecX64
meta import Lean
meta import LeanQbeAttest
meta import TinySilicon.ZeroGapCert
meta import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Soc
meta import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SocHarvard
meta import LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsIhpSg13g2
meta import LeanQbe.T.Examples.Quartz.TinySilicon.Verify.PostPnrStructuralAudit
meta import LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001
meta import Tier1.Host
meta import LeanQbe.T.Amd64.Examples.NativeHmacHkdf
meta import LeanQbe.T.Amd64.Examples.NativeWordAig
meta import LeanQbe.T.Amd64.Examples.NativeElabAig
meta import LeanQbe.T.Amd64.Examples.NativeVerilogSpan
meta import LeanQbe.T.Amd64.Examples.NativeShardCover
meta import Tier1.Host.CecX64

/-!
# Live Post-P&R IHP SG13G2 Zero-Gap Proof for `TV0Bio-Harvard` (`TinySilicon.Tv0BioHarvardIhpCert`)

End-to-end live Tier-1 JIT-attested Zero-Gap certification (`cutBb := true` on foundry SRAM macro
`RM_IHPSG13_1P_256x32_c2_bm_bist u_sram`, strictly isolated to **`sg13g2Lib`** +
**`IhpPdkAuditBundle`**) of the signed-off IHP SG13G2 (130nm BiCMOS) `4×2` post-P&R gate-level
netlist `tt_um_tv0bio_harvard.nl.v` against
`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SocHarvard.qTv0BioHarvardSoc`
(`1,259` Pure-FFs = `171` AON + `1,088` gated on banked Pass-5BC, or `1,264` Pure-FFs = `171` AON +
`1,093` gated on Pass-5D, derived automatically via `tv0HarvardGatedBankW`):

1. Invokes `ZeroGapCert.certifyPostPnrZeroGap` with `cutBb := true`, `cellLib := sg13g2Lib`,
   COI sharding (`shardSize? := some 64`), `bankLayout? := some (0, tv0HarvardGatedBankW)`
   (`some (0, 1088)` for `1,259`-FF or `some (0, 1093)` for Pass-5D `1,264`-FF),
   `invGoldMask := tv0BioHarvardResetMask`, `104`-bit projected boundary outputs
   `tv0HarvardBoundaryPack` (`24` TT pins + `80` foundry SRAM pins), `tv0HarvardSramPinConstraints`,
   and non-skippable `mkTv0HarvardStructuralAuditCfg (some (0, tv0HarvardGatedBankW)) true` over the
   live post-P&R netlist (`TINYSILICON_TV0BIO_HARVARD_IHP_NL` +
   `TINYSILICON_TV0BIO_HARVARD_IHP_SHA256`).
2. Declares `Live.tv0bio_harvard_ihp_postpnr_verified`, `Live.tv0bio_harvard_ihp_static_pin_cert`,
   and auditor-facing `Live.tv0bio_harvard_ihp_silicon_cert` (`Tv0BioHarvardHardenedSiliconCert
   IhpPdkAuditBundle`).
3. Lifts multi-cycle trace equivalence, closed-loop foundry SRAM execution transfer,
   `IhpSram1pPinsOk`, and ALL Silicon T2a/T2b/T4 safety theorems onto `Live.siliconStep`.
4. Audits every live theorem strictly `<= std3` + pinned `_native_obs` only (`0` custom axioms).
-/

set_option autoImplicit false
set_option maxHeartbeats 24000000 -- preflight: allow-maxhb: live post-P&R JIT Zero-Gap cert
set_option leanqbe.exec.policy "auto"
set_option leanqbe.exec.interpFuel 200000000

namespace Tv0BioHarvardIhpCert

open Lean Lean.Meta Lean.Elab Lean.Elab.Command
open LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.HmacHkdf
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.ElabAigNative
open LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
open LeanQbe.T.Examples.Cec.VerilogSpanNative
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001
open LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsIhpSg13g2
open LeanQbe.T.Examples.Quartz.TinySilicon.Verify.PostPnrStructuralAudit
open LeanQbe.T.Examples.Quartz.TinySilicon.Verify.Tv0BioHarvardZeroGapBridge
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Soc
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.SocTraceBridge
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SramModel
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.QspiHarvard
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SocHarvard
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SocHarvardTraceBridge
open ZeroGapCert

/-! ## 1. Pure `<= std3` 104-Bit Boundary Projection Lemma & Live Certification Command -/

public section

/-- Bit-level agreement between the low `104` bits of `Tv0HarvardSocOut.qtype.pack` and
`tv0HarvardBoundaryPack` (dropping internal `clk_en` at bit `[104]`). -/
theorem tv0HarvardBoundaryPack_bit_eq (o : Tv0HarvardSocOut.qtype.interp)
    (j : Fin Tv0HarvardBoundaryOut.qtype.size) :
    (Tv0HarvardSocOut.qtype.pack o).getLsbD j.val = (tv0HarvardBoundaryPack o).getLsbD j.val := by
  rcases o with ⟨ce, uo, uio, oe, men, wen, ren, addr, din, bm, dly, ben, bmen, bwen, bren, ⟨⟩⟩
  have hj : j.val < 104 := j.isLt
  change (ce ++ (uo ++ (uio ++ (oe ++ (men ++ (wen ++ (ren ++ (addr ++
    (din ++ (bm ++ (dly ++ (ben ++ (bmen ++ (bwen ++ (bren ++ 0#0))))))))))))))).getLsbD j.val =
    (uo ++ (uio ++ (oe ++ (men ++ (wen ++ (ren ++ (addr ++
    (din ++ (bm ++ (dly ++ (ben ++ (bmen ++ (bwen ++ (bren ++ 0#0)))))))))))))).getLsbD j.val
  rw [BitVec.getLsbD_append]
  simp [hj]

#assert_std3 tv0HarvardBoundaryPack_bit_eq

/-- Active clock-gated bank FF count derived structurally from `tv0HarvardSocStateTy`
(dropping the leading `wfe` + `timer` `171`-FF Always-On bank):
- Banked Pass-5BC (`1,259` FFs = `171` AON + `1,088` gated) -> `1088`
- Pass-5D (`1,264` FFs = `171` AON + `1,093` gated) -> `1093` -/
abbrev tv0HarvardGatedBankW : Nat :=
  match tv0HarvardSocStateTy with
  | .struct _ (("wfe", wfeTy) :: ("timer", timerTy) :: _) =>
      tv0HarvardSocStateTy.size - (wfeTy.size + timerTy.size)
  | _ => tv0HarvardSocStateTy.size - 171

end

meta section

private def tv0BioHarvardIhpShardSize : Nat := 64

/-- Meta-phase mirror of `tv0HarvardGatedBankW`: selects `bankLayout? := some (0, 1088)` for
banked `1,259`-FF RTL or `some (0, 1093)` for Pass-5D `1,264`-FF RTL automatically. -/
private def tv0HarvardGatedBankWMeta : Nat :=
  match tv0HarvardSocStateTy with
  | .struct _ (("wfe", wfeTy) :: ("timer", timerTy) :: _) =>
      tv0HarvardSocStateTy.size - (wfeTy.size + timerTy.size)
  | _ => tv0HarvardSocStateTy.size - 171

private def tv0BioHarvardIhpNlRelCandidates : List String :=
  [ "ll_tv0bio_harvard_ihp_4x2/runs/signoff/final/nl/tt_um_tv0bio_harvard.nl.v"
  , "tv0bio_harvard_ihp.nl.v" ]

private def locateTv0BioHarvardIhpNlPath : IO String :=
  locateTinySiliconNlPath "Tv0BioHarvardIhpCert" "TINYSILICON_TV0BIO_HARVARD_IHP_NL"
    tv0BioHarvardIhpNlRelCandidates

end

elab "certify_tv0bio_harvard_ihp_postpnr" : command => liftTermElabM do
  let nlPath ← locateTv0BioHarvardIhpNlPath
  let shaEnv? ← IO.getEnv "TINYSILICON_TV0BIO_HARVARD_IHP_SHA256"
  let expSha? := shaEnv?.bind fun s => if s.isEmpty then none else some s
  let _ ← certifyPostPnrZeroGap
    { targetNs := `Tv0BioHarvardIhpCert.Live
    , nlPath := nlPath
    , topModName := "tt_um_tv0bio_harvard"
    , cellLib := sg13g2Lib
    , modConst := ``qTv0BioHarvardSoc
    , pkg := tv0BioHarvardModPkg
    , pkgConst := ``tv0BioHarvardModPkg
    , calleesExpr := mkConst ``tv0BioHarvardSocCallees
    , hWfConst := ``qTv0BioHarvardSoc_wf
    , hCalleesConst := ``tv0BioHarvardModPkg_calleesOk
    , inW := Tv0HarvardSocIn.qtype.size
    , stateW := tv0HarvardSocStateTy.size
    , outW := Tv0HarvardSocOut.qtype.size
    , inSlices := tv0HarvardInSlices
    , outSlices := tv0HarvardOutSlices
    , bankLayout? := some (0, tv0HarvardGatedBankWMeta)
    , invGoldMask := tv0BioHarvardResetMask
    , connOutW? := some Tv0HarvardBoundaryOut.qtype.size
    , connOutSizeExpr? := some
        (mkApp (mkConst ``QType.size) (mkConst ``Tv0HarvardBoundaryOut.qtype))
    , projOutConst? := some ``tv0HarvardBoundaryPack
    , hProjBitConst? := some ``tv0HarvardBoundaryPack_bit_eq
    , shardSize? := some tv0BioHarvardIhpShardSize
    , expectedSha256? := expSha?
    , cecWorkCap := 0x8000000
    , cutBb := true
    , bbPinConstraints := tv0HarvardSramPinConstraints
    , structAudit? := some
        (mkTv0HarvardStructuralAuditCfg (some (0, tv0HarvardGatedBankWMeta)) true) }

certify_tv0bio_harvard_ihp_postpnr

/-! ## 2. Master Post-P&R Silicon Certificate & Lifted Safety + Foundry SRAM Theorems -/

public section

/-- **Kernel-Checked Static Blackbox Pin & Exhaustive `178/178` PO Partition Certificate:**
Proves in Lean's kernel (`<= std3` + `elabAig`/`emap` obs):
1. All `73` `A_BIST_{CLK,ADDR,DIN,BM}` POs are duplicate-free (`List.Nodup`) and evaluate
   unconditionally to `false` on `Live.elabWire`;
2. `A_DLY` carries AIG lit `1` and evaluates unconditionally to `true` on `Live.elabWire`;
3. `A_CLK` carries positive uninverted root-`clk` PI literal `2`;
4. `104` CEC-mitered POs + `74` static non-mitered POs form a `List.Nodup` `178/178` partition of
   `Live.elabWire.nPo`;
5. `Live.structural_audit_report` satisfies `StructuralAuditReportOk tv0HarvardSocStateTy.size
   tv0HarvardGatedBankW` (`1259/1088` banked or `1264/1093` Pass-5D, emitted by the
   non-skippable fail-closed pre-cut `PostPnrStructuralAudit` elaboration gate). -/
theorem Live.tv0bio_harvard_ihp_static_pin_cert :
    Tv0BioHarvardStaticPinCert Live.elabWire Live.emap
      Live.bbConstZeroPoSpecs Live.bbConstOnePoSpecs Live.bbRootClkPoSpecs
      Live.bbNonMiterStaticPoIdxs Live.structural_audit_report tv0HarvardGatedBankW :=
  { bist_count := rfl
  , bist_idxs_nodup := nodup_of_checkListNodup rfl
  , bist_names_nodup := nodup_of_checkListNodup rfl
  , bist_all_covered := subset_of_checkListSubset rfl
  , bist_eval_false := Live.bb_const_zero_pins_verified
  , a_dly_named := rfl
  , a_dly_eval_true := Live.bb_const_one_pins_verified
  , a_clk_named := rfl
  , a_clk_pos_pi := Live.bb_root_clk_pins_verified
  , all_pos_len := Live.all_pos_partitioned.1
  , all_pos_nodup := Live.all_pos_partitioned.2.1
  , all_pos_lt := Live.all_pos_partitioned.2.2
  , structural_audit_ok :=
      ⟨rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ }

/-- Master live IHP SG13G2 post-P&R Zero-Gap certificate for **`TV0Bio-Harvard`** (`4×2`,
strictly isolated `sg13g2Lib`, `cutBb := true` on `RM_IHPSG13_1P_256x32_c2_bm_bist`). -/
theorem Live.tv0bio_harvard_ihp_postpnr_verified :
    sha256Digest Live.nlBytes.toList = hexToBytes32 Live.nl_sha256_hex ∧
    Nonempty (BijectiveRMap tv0HarvardSocStateTy.size Live.rmap) ∧
    QSeqSiliconStepEquiv qTv0BioHarvardSoc (fun _ => True) tv0HarvardBoundaryPack
      Live.siliconStep Live.rmap Live.invBit ∧
    (∃ v : VerilogSpanWire,
      parseVerilogSpanWire Live.vspBytes.toList = some v ∧
      ∀ (inp : Bits Live.elabWire.nPi) (st : Bits Live.elabWire.nFlop),
        let ρ := encodeEnvRaw Live.elabWire.nPi Live.elabWire.nFlop inp st
        ByteSpanNetlistSat Live.nlBytes.toList Live.elabWire v
          (fun id => Live.elabWire.toAig.evalLit ρ (Live.elabWire.netToLit.getD id 0))) ∧
    MiterNonEquiv Live.mutantProb.toMiter ∧
    Tv0BioHarvardStaticPinCert Live.elabWire Live.emap
      Live.bbConstZeroPoSpecs Live.bbConstOnePoSpecs Live.bbRootClkPoSpecs
      Live.bbNonMiterStaticPoIdxs Live.structural_audit_report tv0HarvardGatedBankW :=
  ⟨ Live.nl_sha256_verified
  , ⟨Live.bijective_rmap⟩
  , Live.postpnr_step_equiv.1
  , Live.postpnr_step_equiv.2
  , Live.mutant_nonequiv
  , Live.tv0bio_harvard_ihp_static_pin_cert ⟩

/-- Full auditor-facing IHP SG13G2 `Tv0BioHarvardHardenedSiliconCert` uniting audited SG13G2 PDK
TCB bundle, honest 1-ICG + 1-SRAM assumptions, SHA-256 provenance, `BijectiveRMap`,
`QSeqSiliconStepEquiv`, `ByteSpanNetlistSat`, mutant non-vacuity, mandatory
`Tv0BioHarvardStaticPinCert`, multi-cycle trace equivalence, closed-loop SRAM execution
equivalence, and Silicon safety theorems. -/
theorem Live.tv0bio_harvard_ihp_silicon_cert :
    Tv0BioHarvardHardenedSiliconCert IhpPdkAuditBundle
      Live.nlBytes.toList (hexToBytes32 Live.nl_sha256_hex) Live.vspBytes.toList
      Live.elabWire Live.emap Live.bbConstZeroPoSpecs Live.bbConstOnePoSpecs
      Live.bbRootClkPoSpecs Live.bbNonMiterStaticPoIdxs Live.structural_audit_report
      tv0HarvardGatedBankW Live.mutantProb Live.siliconStep Live.rmap Live.invBit :=
  mkTv0BioHarvardIhpHardenedCert
    Live.nl_sha256_verified ⟨Live.bijective_rmap⟩
    Live.postpnr_step_equiv.1 Live.postpnr_step_equiv.2 Live.mutant_nonequiv
    Live.tv0bio_harvard_ihp_static_pin_cert

/-- **Post-P&R Silicon Multi-Cycle Trace Equivalence (`TV0Bio-Harvard`, IHP SG13G2).** -/
theorem Live.tv0bio_harvard_ihp_postpnr_trace_equiv (a0 : BitVec tv0HarvardSocStateTy.size) :
    ∃ q0 : tv0HarvardSocStateTy.interp,
      StatesRelated Live.rmap Live.invBit q0 a0 ∧
      ∀ (inputs : Nat → Tv0HarvardSocIn) (t : Nat),
        StatesRelated Live.rmap Live.invBit
          (qTv0BioHarvardSoc.stateAt q0 (fun k => (inputs k).toQ) t)
          (tv0HarvardSiliconStateAt Live.siliconStep a0 inputs t) ∧
        (Tv0HarvardSocOut.ofQ (qTv0BioHarvardSoc.outAt q0 (fun k => (inputs k).toQ) t)).toBoundary =
          tv0HarvardSiliconOutAt Live.siliconStep a0 inputs t :=
  tv0BioHarvard_silicon_traceEquiv Live.bijective_rmap Live.postpnr_step_equiv.1 a0

/-- **Closed-Loop Foundry SRAM Execution Transfer (`TV0Bio-Harvard`, IHP SG13G2).** -/
theorem Live.tv0bio_harvard_ihp_postpnr_sram_coupled_equiv
    (extSeq : Nat → Tv0SocIn) (n : Nat)
    (q0 : tv0HarvardSocStateTy.interp) (a0 : BitVec tv0HarvardSocStateTy.size)
    (ram0 : IhpSram1pState 8 32)
    (hInit : StatesRelated Live.rmap Live.invBit q0 a0) :
    let rQ := quartzSramCoupledRun extSeq n (q0, ram0)
    let rS := siliconSramCoupledRun Live.siliconStep extSeq n (a0, ram0)
    StatesRelated Live.rmap Live.invBit rQ.1 rS.1 ∧ rQ.2 = rS.2 :=
  tv0BioHarvard_silicon_sram_coupled_equiv
    Live.postpnr_step_equiv.1 extSeq n q0 a0 ram0 hInit

/-- **Silicon T2a (Active-Low Reset Releases Bidirectional Pads & Suppresses SRAM).** -/
theorem Live.tv0bio_harvard_ihp_postpnr_rst_releases_uio
    (a0 : BitVec tv0HarvardSocStateTy.size) (inputs : Nat → Tv0HarvardSocIn) (t : Nat)
    (hRst : (inputs t).rst_n = 0#1) :
    let out := tv0HarvardSiliconOutAt Live.siliconStep a0 inputs t
    out.uio_oe = 0#8 ∧ out.uio_out = 0#8 ∧ out.sram_wen = 0#1 ∧ out.sram_ren = 0#1 :=
  tv0BioHarvard_silicon_rst_releases_uio
    Live.bijective_rmap Live.postpnr_step_equiv.1 a0 inputs t hRst

/-- **Silicon T2b (Tile Deselect Releases Bidirectional Pads).** -/
theorem Live.tv0bio_harvard_ihp_postpnr_dis_releases_uio
    (a0 : BitVec tv0HarvardSocStateTy.size) (inputs : Nat → Tv0HarvardSocIn) (t : Nat)
    (hDis : (inputs t).ena = 0#1) :
    let out := tv0HarvardSiliconOutAt Live.siliconStep a0 inputs t
    out.uio_oe = 0#8 ∧ out.uio_out = 0#8 :=
  tv0BioHarvard_silicon_dis_releases_uio
    Live.bijective_rmap Live.postpnr_step_equiv.1 a0 inputs t hDis

/-- **Silicon Foundry SRAM Pin Contract (`A_DLY = 1`, All BIST Pins `= 0`).** -/
theorem Live.tv0bio_harvard_ihp_postpnr_sram_pins_ok
    (a0 : BitVec tv0HarvardSocStateTy.size) (inputs : Nat → Tv0HarvardSocIn) (t : Nat) :
    IhpSram1pPinsOk (tv0HarvardSiliconOutAt Live.siliconStep a0 inputs t).toSramFullPins :=
  tv0BioHarvard_silicon_sram_pins_ok
    Live.bijective_rmap Live.postpnr_step_equiv.1 a0 inputs t

/-- **Silicon T4 (Stock-QSPI Mode `00` / Safe-Boot Mode `11` Flash Strictly Read-Only).** -/
theorem Live.tv0bio_harvard_ihp_postpnr_flash_read_only
    (q0 : tv0HarvardSocStateTy.interp) (a0 : BitVec tv0HarvardSocStateTy.size)
    (hInit : StatesRelated Live.rmap Live.invBit q0 a0)
    (inputs : Nat → Tv0HarvardSocIn) (t : Nat)
    (hRst : (inputs t).rst_n = 1#1) (hEna : (inputs t).ena = 1#1)
    (hMode0 : tv0HBootPort (qTv0BioHarvardSoc.stateAt q0 (fun k => (inputs k).toQ) t) = 0#2 ∨
              tv0HBootPort (qTv0BioHarvardSoc.stateAt q0 (fun k => (inputs k).toQ) t) = 3#2)
    (hCs : (tv0HarvardSiliconOutAt Live.siliconStep a0 inputs t).uio_out.extractLsb' 0 1 = 0#1) :
    let stT := qTv0BioHarvardSoc.stateAt q0 (fun k => (inputs k).toQ) t
    let qst := QspiHarvardState.ofQ stT.2.2.2.2.1
    qst.isWrite = 0#1 ∧ qst.rawActQ = 0#1 :=
  tv0BioHarvard_silicon_flash_read_only
    Live.postpnr_step_equiv.1 q0 a0 hInit inputs t hRst hEna hMode0 hCs

end

/-! ## 3. Strict Axiom Hygiene Audit (`<= std3` + Pinned `_native_obs` Only) -/

#print axioms Live.bijective_rmap
#print axioms Live.nl_sha256_verified
#print axioms Live.postpnr_step_equiv
#print axioms Live.mutant_nonequiv
#print axioms Live.tv0bio_harvard_ihp_static_pin_cert
#print axioms Live.tv0bio_harvard_ihp_postpnr_verified
#print axioms Live.tv0bio_harvard_ihp_silicon_cert
#print axioms Live.tv0bio_harvard_ihp_postpnr_trace_equiv
#print axioms Live.tv0bio_harvard_ihp_postpnr_sram_coupled_equiv
#print axioms Live.tv0bio_harvard_ihp_postpnr_rst_releases_uio
#print axioms Live.tv0bio_harvard_ihp_postpnr_dis_releases_uio
#print axioms Live.tv0bio_harvard_ihp_postpnr_sram_pins_ok
#print axioms Live.tv0bio_harvard_ihp_postpnr_flash_read_only

run_meta do
  let imgs ← LeanQbe.Attest.loadedImages
  let fms ← LeanQbe.Attest.loadedFlatModules
  unless imgs == 6 && fms == 0 do
    let msg :=
      "Tv0BioHarvardIhpCert: expected 6 native x86-64 JIT images " ++
      s!"(sha256+wordAig+elabAig+vsp+shardCover+cec), got ({imgs},{fms})"
    throwError "{msg}"
  auditStd3PlusNativeObs [``Live.bijective_rmap, ``Live.mutant_nonequiv] 0 (some 0)
  let nOrigOuts := tv0HarvardSocStateTy.size + Tv0HarvardBoundaryOut.qtype.size
  let nShards := (nOrigOuts + tv0BioHarvardIhpShardSize - 1) / tv0BioHarvardIhpShardSize
  auditStd3PlusNativeObs [``Live.nl_sha256_verified] 0
  auditStd3PlusNativeObs [``Live.tv0bio_harvard_ihp_static_pin_cert] 0
  auditStd3PlusNativeObs
    [ ``Live.postpnr_step_equiv
    , ``Live.tv0bio_harvard_ihp_postpnr_trace_equiv
    , ``Live.tv0bio_harvard_ihp_postpnr_sram_coupled_equiv
    , ``Live.tv0bio_harvard_ihp_postpnr_rst_releases_uio
    , ``Live.tv0bio_harvard_ihp_postpnr_dis_releases_uio
    , ``Live.tv0bio_harvard_ihp_postpnr_sram_pins_ok
    , ``Live.tv0bio_harvard_ihp_postpnr_flash_read_only ] 0
  auditStd3PlusNativeObs
    [ ``Live.tv0bio_harvard_ihp_postpnr_verified
    , ``Live.tv0bio_harvard_ihp_silicon_cert ] 0
  let totObs ← countPinnedNativeObs ``Live.tv0bio_harvard_ihp_postpnr_verified
  IO.println <| s!"Tv0BioHarvardIhpCert AXIOM AUDIT OK: pdk=ihp-sg13g2, imgs={imgs}, " ++
    s!"flat={fms}, ffs={tv0HarvardSocStateTy.size}, gated_w={tv0HarvardGatedBankWMeta}, " ++
    s!"shards={nShards}, total_obs={totObs}, " ++
    "kernel_bijective_rmap=std3, kernel_mutant_nonequiv=std3, strictly_std3_plus_obs=true"

end Tv0BioHarvardIhpCert
