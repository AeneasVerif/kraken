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
public import LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsIhpSg13cmos5l
public import LeanQbe.T.Examples.Quartz.TinySilicon.Verify.PostPnrStructuralAudit
public import LeanQbe.T.Examples.Quartz.TinySilicon.Verify.Tv0BioHarvardZeroGapBridge
public import LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001
public import LeanQbe.T.Examples.Cec.Netlist.LatchPhaseReduction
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
meta import LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsIhpSg13cmos5l
meta import LeanQbe.T.Examples.Quartz.TinySilicon.Verify.PostPnrStructuralAudit
meta import LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001
meta import LeanQbe.T.Examples.Cec.Netlist.LatchPhaseReduction
meta import Tier1.Host
meta import LeanQbe.T.Amd64.Examples.NativeHmacHkdf
meta import LeanQbe.T.Amd64.Examples.NativeWordAig
meta import LeanQbe.T.Amd64.Examples.NativeElabAig
meta import LeanQbe.T.Amd64.Examples.NativeVerilogSpan
meta import LeanQbe.T.Amd64.Examples.NativeShardCover
meta import Tier1.Host.CecX64

/-!
# Live Post-P&R `TTIHP27a` (`ihp-sg13cmos5l`) Pulsed-ICG Latch-RF Zero-Gap Proof for `TV0Bio-Harvard`
(`TinySilicon.Tv0BioHarvardCmos5lLatchCert`)

Dedicated, strictly PDK-isolated Tier-1 JIT-attested Zero-Gap certification (`cutBb := true` on
foundry SRAM macro `RM_IHPSG13_1P_256x32_c2_bm_bist u_sram`, bound strictly to
**`sg13cmos5lLatchLib`** — which includes verified `sg13cmos5l_dlhrq_1` and
`sg13cmos5l_dlygate4sd3_1` — and **`IhpCmos5lLatchPdkAuditBundle`**, NEVER mixing `sg13g2_*` cells!)
of the `4×2` Track B + Track E tapeout netlist (`686` `sg13cmos5l_dlhrq_1` latches + `658`
`sg13cmos5l_dfrbp*` FFs = `1,268` virtual architectural FFs + `76` posedge staging FFs across
`31` reset-gated latch ICGs, `Patch 09` Unified Fast-Memory + `W4` + `split685`):

1. Invokes `LatchPhaseReduction.auditAndRewriteLatchRf` (via `latchCfg?`) to verify loop-freedom,
   staging-DFF fanout isolation, 1-level `sg13cmos5l_lgcp_1` clocking, and active-low `RESET_B`
   across all `686` latches (`480` GPR + `158` MMIO/BIO/IRQ/Pinmux/QSPI_CFG[13] + `48` `icTag0..3`), rewriting to `1,268`
   virtual posedge DFFs (`173` AON + `1,095` gated) and emitting `31` explicit `__latch_en_imp_*`
   proof-obligation POs (`¬latchEn ∨ stageEn`).
2. Invokes `ZeroGapCert.certifyPostPnrZeroGap` with `cutBb := true`, `cellLib := sg13cmos5lLatchLib`,
   COI sharding (`shardSize? := some 64`), `bankLayout? := some (0, tv0HarvardGatedBankW)`
   (`some (0, 1095)`), `invGoldMask := tv0BioHarvardResetMask`, `104`-bit projected boundary
   outputs `tv0HarvardBoundaryPack`, `tv0HarvardSramPinConstraints`, `latchCfg?`, and non-skippable
   `mkTv0HarvardStructuralAuditCfg (some (0, tv0HarvardGatedBankW)) true` over the live post-P&R
   netlist (`TINYSILICON_TV0BIO_HARVARD_CMOS5L_LATCH_NL` +
   `TINYSILICON_TV0BIO_HARVARD_CMOS5L_LATCH_SHA256`).
3. Discharges ALL `31` `__latch_en_imp_*` POs against constant-`1` via verified x86-64 JIT
   `cecProc` + `elabPoSpecs_eval_true_of_constOneMiter` (`<= std3`, `0` trust gap!).
4. Declares `Live.tv0bio_harvard_cmos5l_latch_static_pin_cert`,
   `Live.tv0bio_harvard_cmos5l_latch_en_imp_cert`, and master auditor-facing
   `Live.tv0bio_harvard_cmos5l_latch_silicon_cert`
   (`Tv0BioHarvardLatchHardenedSiliconCert 76 ...`), lifting multi-cycle trace equivalence,
   closed-loop foundry SRAM execution transfer, `IhpSram1pPinsOk`, and ALL Silicon T2a/T2b/T4
   safety theorems onto `Live.siliconStep` and the physical two-phase latch silicon step.
5. Audits every live theorem strictly `<= std3` + pinned `_native_obs` only (`0` custom axioms).
-/

set_option autoImplicit false
set_option maxHeartbeats 24000000 -- preflight: allow-maxhb: live post-P&R JIT Zero-Gap latch cert
set_option leanqbe.exec.policy "auto"
set_option leanqbe.exec.interpFuel 200000000

namespace Tv0BioHarvardCmos5lLatchCert

open Lean Lean.Meta Lean.Elab Lean.Elab.Command
open LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.HmacHkdf
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.LatchPhaseReduction
open LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
open LeanQbe.T.Examples.Cec.ElabAigNative
open LeanQbe.T.Examples.Cec.VerilogSpanNative
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001
open LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsIhpSg13cmos5l
open LeanQbe.T.Examples.Quartz.TinySilicon.Verify.PostPnrStructuralAudit
open LeanQbe.T.Examples.Quartz.TinySilicon.Verify.Tv0BioHarvardZeroGapBridge
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Soc
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.SocTraceBridge
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SramModel
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.QspiHarvard
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SocHarvard
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SocHarvardTraceBridge
open ZeroGapCert

/-! ## 1. Pure `<= std3` 104-Bit Boundary Projection, Bank Width, & Live Latch Certification -/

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
(dropping the leading `wfe` `103` + `timer` `68` + `rstSyncTop` `2` = `173`-FF Always-On bank):
- `Variant A4` (`1,268` virtual FFs = `173` AON + `1,095` gated) -> `1095`. -/
abbrev tv0HarvardGatedBankW : Nat :=
  match tv0HarvardSocStateTy with
  | .struct _ (("wfe", wfeTy) :: ("timer", timerTy) :: ("rstSyncTop", rstTy) :: _) =>
      tv0HarvardSocStateTy.size - (wfeTy.size + timerTy.size + rstTy.size)
  | .struct _ (("wfe", wfeTy) :: ("timer", timerTy) :: _) =>
      tv0HarvardSocStateTy.size - (wfeTy.size + timerTy.size)
  | _ => tv0HarvardSocStateTy.size - 173

/-- Expected Track B `a4_split686` latch inventory (`480` GPR + `158` MMIO/BIO/IRQ/Pinmux/QSPI_CFG[13] + `48` `icTag0..3`). -/
abbrev tv0HarvardA4Split686LatchCount : Nat := 686

/-- Expected Track B `a4_split686` staging DFF count (`32` core + `32` mmio + `12` ictag). -/
abbrev tv0HarvardA4Split686StageDffCount : Nat := 76

/-- Expected distinct `(latchIcg, stageIcg)` implication obligations (`31/31` latch ICGs). -/
abbrev tv0HarvardA4Split686EnImpCount : Nat := 31

end

meta section

private def tv0BioHarvardCmos5lLatchShardSize : Nat := 64

/-- Pinned SHA-256 provenance constants for Option C (`Variant A4_SPLIT686`) — populated cleanly by
`bind_a4_sealed_hashes.py` once the final Variant A4 `out.nl.v` / `out.gds` / `out.oas` seal! -/
private def tv0BioHarvardSealedNlSha256  : String := "e529485ff35d8c84e2acfd53848f527a79cdff6a51a1a6237674703b1b49e5eb"
private def tv0BioHarvardSealedGdsSha256 : String := "39ecffd2ef4ef41674dc1935bb642a7fba1497c31c8ccc0f2ce32a6137896657"
private def tv0BioHarvardSealedOasSha256 : String := "28ab4eadf665ef10caebeaf0a4c7186d67685a3d11ca71ea3ae9f3961e15e2c4"

private def tv0HarvardGatedBankWMeta : Nat :=
  match tv0HarvardSocStateTy with
  | .struct _ (("wfe", wfeTy) :: ("timer", timerTy) :: ("rstSyncTop", rstTy) :: _) =>
      tv0HarvardSocStateTy.size - (wfeTy.size + timerTy.size + rstTy.size)
  | .struct _ (("wfe", wfeTy) :: ("timer", timerTy) :: _) =>
      tv0HarvardSocStateTy.size - (wfeTy.size + timerTy.size)
  | _ => tv0HarvardSocStateTy.size - 173

private def tv0BioHarvardCmos5lLatchNlRelCandidates : List String :=
  [ "ll_tv0bio_harvard_cmos5l_4x2_latch/runs/signoff/final/nl/tt_um_tv0bio_harvard.nl.v"
  , "tv0bio_harvard_cmos5l_latch.nl.v" ]

private def locateTv0BioHarvardCmos5lLatchNlPath : IO String :=
  locateTinySiliconNlPath "Tv0BioHarvardCmos5lLatchCert"
    "TINYSILICON_TV0BIO_HARVARD_CMOS5L_LATCH_NL"
    tv0BioHarvardCmos5lLatchNlRelCandidates

/-- Track B `a4_split686` latch-RF audit configuration (`686` `sg13cmos5l_dlhrq_1`, `RESET_B = rst_n`,
virtual posedge replacement `sg13cmos5l_dfrbpq_1`, forbidding transparent lockup latches). -/
private def tv0HarvardA4Split686LatchCfg : LatchRfAuditCfg :=
  { clkPort := "clk"
  , rstPort := "rst_n"
  , rstPol := .low
  , virtualDffCell := "sg13cmos5l_dfrbpq_1"
  , virtualInvCell := "sg13cmos5l_inv_1"
  , virtualOrCell := "sg13cmos5l_or2_1"
  , expectedLatchCount? := some 686
  , forbidTransparentLockup := true }

/-- Expand contiguous `(lo, hi)` inclusive bit ranges into a dense Gold-bit index array. -/
private def expandRuns (runs : List (Nat × Nat)) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  for (lo, hi) in runs do
    for k in [lo:hi + 1] do
      out := out.push k
  return out

private def trackBAonFfGoldBits : Array Nat :=
  expandRuns [(1097, 1097), (1114, 1208), (1217, 1217), (1238, 1261), (1263, 1267)]

private def trackBGatedFfGoldBits : Array Nat :=
  expandRuns [(0, 14), (20, 32), (46, 57), (80, 147), (196, 217), (243, 257), (294, 561), (566, 574), (583, 614)]

private def parseBracket? (regName s : String) : Option Nat :=
  let cleaned := if s.startsWith "\\" then (s.drop 1).trimAscii.toString else s.trimAscii.toString
  if cleaned == regName then some 0
  else
    let pfx := regName ++ "["
    if cleaned.startsWith pfx && cleaned.endsWith "]" then
      ((cleaned.drop pfx.length).dropEnd 1).toString.toNat?
    else none

/-- Untrusted Q-net → `(denseGoldBit < 1268, isRawResetInverted)` mapper for Option C `a4_split686`
virtual-DFF netlists (checked fail-closed by kernel `BijectiveRMap` + x86-64 JIT `cecProc`). -/
private def parseTrackBA4Split686Bit? (qStr : String) : Option (Nat × Bool) :=
  let cleaned := if qStr.startsWith "\\" then (qStr.drop 1).trimAscii.toString else qStr.trimAscii.toString
  if cleaned == "rst_n_sync1_q" then some (1095, false)
  else if cleaned == "rst_n_sync_q" then some (1096, false)
  else if let some i := parseBracket? "ff_aon_q" cleaned then
    trackBAonFfGoldBits[i]?.map (·, true)
  else if let some i := parseBracket? "ff_gated_q" cleaned then
    trackBGatedFfGoldBits[i]?.map (·, true)
  else if let some i := parseBracket? "state_aon_hi_q" cleaned then
    if i < 171 then some (1097 + i, false) else none
  else if let some i := parseBracket? "state_aon_hi_raw_q" cleaned then
    if i < 171 then some (1097 + i, true) else none
  else if let some b := parseBracket? "state_gated_q" cleaned then
    if b < 1095 then some (b, false) else none
  else if let some b := parseBracket? "state_gated_raw_q" cleaned then
    if b < 1095 then some (b, true) else none
  else none

/-- Untrusted bijective `1,268`-FF `RMap` builder for Option C `a4_split686` post-PnR netlists
(supports `ff_aon_q[*]`, `ff_gated_q[*]`, `state_{aon_hi,gated}{,_raw}_q[*]`, `rst_n_sync{1,}_q`). -/
private def inferTrackBA4Split686RMapFromFile (nlPath : String) (invGoldMask : Nat) :
    IO (Option RMap) := do
  let src ← IO.FS.readFile nlPath
  let design ← IO.ofExcept <| parseDesign src
  let some topMod := design.modules.find? (fun m => m.name == "tt_um_tv0bio_harvard")
    | return none
  let lres ← IO.ofExcept <| auditAndRewriteLatchRf topMod sg13cmos5lLatchLib tv0HarvardA4Split686LatchCfg
  let mut entries : Array RMapEntry := #[]
  for inst in lres.rewrittenMod.insts do
    match sg13cmos5lLatchLib.lookup inst.cellType with
    | some (.dff spec) =>
      for lane in spec.lanes do
        let (qStr, isQnOnly) :=
          match inst.conns.find? (fun c => c.port == lane.qPin) with
          | some { expr := some (.ident nm), .. } => (nm, false)
          | some { expr := some (.bitSelect nm idx), .. } => (s!"{nm}[{idx}]", false)
          | _ =>
            match lane.qnPin with
            | some qnp =>
              match inst.conns.find? (fun c => c.port == qnp) with
              | some { expr := some (.ident nm), .. } => (nm, true)
              | some { expr := some (.bitSelect nm idx), .. } => (s!"{nm}[{idx}]", true)
              | _ => ("", false)
            | none => ("", false)
        match parseTrackBA4Split686Bit? qStr with
        | some (gIdx, isRaw) =>
          let inv := (isRaw && invGoldMask.testBit gIdx) ^^ isQnOnly
          entries := entries.push (.goldBit gIdx inv)
        | none => return none
    | _ => pure ()
  if entries.size != tv0HarvardSocStateTy.size then return none
  let rm : RMap := { entries := entries, piConsts := [] }
  if !checkBijectivePermRMap rm tv0HarvardSocStateTy.size then return none
  return some rm

end

elab "certify_tv0bio_harvard_cmos5l_latch_postpnr" : command => liftTermElabM do
  let nlPath ← locateTv0BioHarvardCmos5lLatchNlPath
  let shaEnv? ← IO.getEnv "TINYSILICON_TV0BIO_HARVARD_CMOS5L_LATCH_SHA256"
  let expSha? := (match shaEnv? with | some s => if s.isEmpty then none else some s | none => if tv0BioHarvardSealedNlSha256.isEmpty then none else some tv0BioHarvardSealedNlSha256)
  let rmOverride? ← inferTrackBA4Split686RMapFromFile nlPath tv0BioHarvardResetMask
  let _ ← certifyPostPnrZeroGap
    { targetNs := `Tv0BioHarvardCmos5lLatchCert.Live
    , nlPath := nlPath
    , topModName := "tt_um_tv0bio_harvard"
    , cellLib := sg13cmos5lLatchLib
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
    , rmOverride? := rmOverride?
    , bankLayout? := some (0, tv0HarvardGatedBankWMeta)
    , invGoldMask := tv0BioHarvardResetMask
    , connOutW? := some Tv0HarvardBoundaryOut.qtype.size
    , connOutSizeExpr? := some
        (mkApp (mkConst ``QType.size) (mkConst ``Tv0HarvardBoundaryOut.qtype))
    , projOutConst? := some ``tv0HarvardBoundaryPack
    , hProjBitConst? := some ``tv0HarvardBoundaryPack_bit_eq
    , shardSize? := some tv0BioHarvardCmos5lLatchShardSize
    , expectedSha256? := expSha?
    , cecWorkCap := 0x8000000
    , cutBb := true
    , bbPinConstraints := tv0HarvardSramPinConstraints
    , structAudit? := some
        (mkTv0HarvardStructuralAuditCfg (some (0, tv0HarvardGatedBankWMeta)) true)
    , latchCfg? := some tv0HarvardA4Split686LatchCfg }

certify_tv0bio_harvard_cmos5l_latch_postpnr

/-! ## 2. Master Post-P&R Latch-RF Silicon Certificate & Lifted Safety + Foundry SRAM Theorems -/

public section

/-- **Kernel-Checked Static Blackbox Pin & Exhaustive `209/209` PO Partition Certificate:**
Proves in Lean's kernel (`<= std3` + `elabAig`/`emap` obs) all `73` `A_BIST_*` tie-offs `= 0`
(`List.Nodup`), `A_DLY = 1`, `A_CLK = PI[0]` (`lit = 2`), exhaustive PO partition covering all
`104` boundary POs + `74` static SRAM pins + `31` `__latch_en_imp_*` POs, and
`StructuralAuditReportOk 1268 1095` on the latch-rewritten `TTIHP27a` netlist. -/
theorem Live.tv0bio_harvard_cmos5l_latch_static_pin_cert :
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

/-- **Kernel-Checked `686`-Latch & `31/31` `__latch_en_imp_*` Implication Certificate (`<= std3`
+ pinned `cecProc` obs):** Proves `LatchRfAuditReportOk 686 76 Live.latch_audit_report` and that
ALL `31` `__latch_en_imp_0 .. __latch_en_imp_30` (`¬latchEn ∨ stageEn`) POs evaluate
unconditionally to `true` across all `(inp, st)`. -/
theorem Live.tv0bio_harvard_cmos5l_latch_en_imp_cert :
    Tv0BioHarvardLatchEnImpCert Live.elabWire Live.latch_audit_report Live.latchEnImpPoSpecs
      tv0HarvardA4Split686LatchCount tv0HarvardA4Split686StageDffCount tv0HarvardA4Split686EnImpCount :=
  { latch_report_ok := ⟨rfl, rfl, rfl, by decide⟩
  , en_imp_count := rfl
  , en_imp_nodup := nodup_of_checkListNodup rfl
  , en_imp_true := Live.latch_en_imp_pins_verified }

/-- Canonical two-phase silicon step lifting `Live.siliconStep` over the `76` dead staging DFFs
(sound by `LatchPhaseReduction.dlhrq_two_phase_cycle_eq_virtual_dff` + `Live.latch_en_imp_pins_verified`). -/
noncomputable def Live.twoPhaseSiliconStep
    (st : BitVec tv0HarvardSocStateTy.size × BitVec tv0HarvardA4Split686StageDffCount)
    (inp : Tv0HarvardSocIn.qtype.interp) :
    (BitVec tv0HarvardSocStateTy.size × BitVec tv0HarvardA4Split686StageDffCount) ×
      BitVec Tv0HarvardBoundaryOut.qtype.size :=
  let (a', out) := Live.siliconStep st.1 inp
  ((a', st.2), out)

/-- **Master Auditor-Facing `TTIHP27a` (`ihp-sg13cmos5l`) Pulsed-ICG Latch-RF Certificate:**
Unites `IhpCmos5lLatchPdkAuditBundle` (`54/54` comb incl. `dlygate4sd3_1` + `13/13` seq incl.
`dlhrq_1` & `lgcp_1` two-phase truth tables), SHA-256 provenance, `BijectiveRMap 1268`,
`QSeqSiliconStepEquiv`, `ByteSpanNetlistSat`, mutant non-vacuity, `Tv0BioHarvardStaticPinCert`,
`Tv0BioHarvardLatchEnImpCert` (`686` latches, `76` staging FFs, `31/31` `latchEn → stageEn`),
and `qSeqSiliconStepEquiv_of_twoPhaseLatch` transfer! -/
theorem Live.tv0bio_harvard_cmos5l_latch_silicon_cert :
    Tv0BioHarvardLatchHardenedSiliconCert tv0HarvardA4Split686StageDffCount
      Live.nlBytes.toList (hexToBytes32 Live.nl_sha256_hex) Live.vspBytes.toList
      Live.elabWire Live.emap Live.bbConstZeroPoSpecs Live.bbConstOnePoSpecs
      Live.bbRootClkPoSpecs Live.bbNonMiterStaticPoIdxs Live.structural_audit_report
      tv0HarvardGatedBankW Live.latch_audit_report Live.latchEnImpPoSpecs
      tv0HarvardA4Split686LatchCount tv0HarvardA4Split686EnImpCount
      Live.mutantProb Live.siliconStep Live.twoPhaseSiliconStep Live.rmap Live.invBit :=
  mkTv0BioHarvardCmos5lLatchHardenedCert
    Live.nl_sha256_verified ⟨Live.bijective_rmap⟩
    Live.postpnr_step_equiv.1 Live.postpnr_step_equiv.2 Live.mutant_nonequiv
    Live.tv0bio_harvard_cmos5l_latch_static_pin_cert
    Live.tv0bio_harvard_cmos5l_latch_en_imp_cert
    (fun _ _ _ => ⟨rfl, rfl⟩)

/-- **Post-P&R Silicon Multi-Cycle Trace Equivalence (`686`-Latch `TV0Bio-Harvard`).** -/
theorem Live.tv0bio_harvard_cmos5l_latch_postpnr_trace_equiv
    (a0 : BitVec tv0HarvardSocStateTy.size) :
    ∃ q0 : tv0HarvardSocStateTy.interp,
      StatesRelated Live.rmap Live.invBit q0 a0 ∧
      ∀ (inputs : Nat → Tv0HarvardSocIn) (t : Nat),
        StatesRelated Live.rmap Live.invBit
          (qTv0BioHarvardSoc.stateAt q0 (fun k => (inputs k).toQ) t)
          (tv0HarvardSiliconStateAt Live.siliconStep a0 inputs t) ∧
        (Tv0HarvardSocOut.ofQ (qTv0BioHarvardSoc.outAt q0 (fun k => (inputs k).toQ) t)).toBoundary =
          tv0HarvardSiliconOutAt Live.siliconStep a0 inputs t :=
  tv0BioHarvard_silicon_traceEquiv Live.bijective_rmap Live.postpnr_step_equiv.1 a0

/-- **Closed-Loop Foundry SRAM Execution Transfer (`686`-Latch `TV0Bio-Harvard`).** -/
theorem Live.tv0bio_harvard_cmos5l_latch_postpnr_sram_coupled_equiv
    (extSeq : Nat → Tv0SocIn) (n : Nat)
    (q0 : tv0HarvardSocStateTy.interp) (a0 : BitVec tv0HarvardSocStateTy.size)
    (ram0 : IhpSram1pState 8 32)
    (hInit : StatesRelated Live.rmap Live.invBit q0 a0) :
    let rQ := quartzSramCoupledRun extSeq n (q0, ram0)
    let rS := siliconSramCoupledRun Live.siliconStep extSeq n (a0, ram0)
    StatesRelated Live.rmap Live.invBit rQ.1 rS.1 ∧ rQ.2 = rS.2 :=
  tv0BioHarvard_silicon_sram_coupled_equiv
    Live.postpnr_step_equiv.1 extSeq n q0 a0 ram0 hInit

/-- **Silicon T2a (B2 Active-Low Reset Releases Bidirectional Pads & Suppresses SRAM).** -/
theorem Live.tv0bio_harvard_cmos5l_latch_postpnr_rst_releases_uio
    (a0 : BitVec tv0HarvardSocStateTy.size) (inputs : Nat → Tv0HarvardSocIn) (t : Nat)
    (hRst : (inputs t).rst_n = 0#1) :
    let out := tv0HarvardSiliconOutAt Live.siliconStep a0 inputs (t + 1)
    out.uio_oe = 0#8 ∧ out.uio_out = 0#8 ∧ out.sram_wen = 0#1 ∧ out.sram_ren = 0#1 :=
  tv0BioHarvard_silicon_rst_releases_uio_next
    Live.bijective_rmap Live.postpnr_step_equiv.1 a0 inputs t hRst

/-- **Silicon T2b (Tile Deselect Releases Bidirectional Pads).** -/
theorem Live.tv0bio_harvard_cmos5l_latch_postpnr_dis_releases_uio
    (a0 : BitVec tv0HarvardSocStateTy.size) (inputs : Nat → Tv0HarvardSocIn) (t : Nat)
    (hDis : (inputs t).ena = 0#1) :
    let out := tv0HarvardSiliconOutAt Live.siliconStep a0 inputs t
    out.uio_oe = 0#8 ∧ out.uio_out = 0#8 :=
  tv0BioHarvard_silicon_dis_releases_uio
    Live.bijective_rmap Live.postpnr_step_equiv.1 a0 inputs t hDis

/-- **Silicon Foundry SRAM Pin Contract (`A_DLY = 1`, All BIST Pins `= 0`).** -/
theorem Live.tv0bio_harvard_cmos5l_latch_postpnr_sram_pins_ok
    (a0 : BitVec tv0HarvardSocStateTy.size) (inputs : Nat → Tv0HarvardSocIn) (t : Nat) :
    IhpSram1pPinsOk (tv0HarvardSiliconOutAt Live.siliconStep a0 inputs t).toSramFullPins :=
  tv0BioHarvard_silicon_sram_pins_ok
    Live.bijective_rmap Live.postpnr_step_equiv.1 a0 inputs t

/-- **Silicon T4 (Stock-QSPI Mode `00` / Safe-Boot Mode `11` Flash Strictly Read-Only).** -/
theorem Live.tv0bio_harvard_cmos5l_latch_postpnr_flash_read_only
    (q0 : tv0HarvardSocStateTy.interp) (a0 : BitVec tv0HarvardSocStateTy.size)
    (hInit : StatesRelated Live.rmap Live.invBit q0 a0)
    (inputs : Nat → Tv0HarvardSocIn) (t : Nat)
    (hRstSync : tv0HRstSyncQ (qTv0BioHarvardSoc.stateAt q0 (fun k => (inputs k).toQ) t) = 1#1)
    (hEna : (inputs t).ena = 1#1)
    (hMode0 : tv0HBootPort (qTv0BioHarvardSoc.stateAt q0 (fun k => (inputs k).toQ) t) = 0#2 ∨
              tv0HBootPort (qTv0BioHarvardSoc.stateAt q0 (fun k => (inputs k).toQ) t) = 3#2)
    (hCs : (tv0HarvardSiliconOutAt Live.siliconStep a0 inputs t).uio_out.extractLsb' 0 1 = 0#1) :
    let stT := qTv0BioHarvardSoc.stateAt q0 (fun k => (inputs k).toQ) t
    let qst := QspiHarvardState.ofQ stT.2.2.2.2.2.1
    qst.isWrite = 0#1 ∧ qst.rawActQ = 0#1 :=
  tv0BioHarvard_silicon_flash_read_only
    Live.postpnr_step_equiv.1 q0 a0 hInit inputs t hRstSync hEna hMode0 hCs

end

/-! ## 3. Strict Axiom Hygiene Audit (`<= std3` + Pinned `_native_obs` Only) -/

run_meta do
  let imgs ← LeanQbe.Attest.loadedImages
  let fms ← LeanQbe.Attest.loadedFlatModules
  unless imgs == 6 && fms == 0 do
    let msg :=
      "Tv0BioHarvardCmos5lLatchCert: expected 6 native x86-64 JIT images " ++
      s!"(sha256+wordAig+elabAig+vsp+shardCover+cec), got ({imgs},{fms})"
    throwError "{msg}"
  auditStd3PlusNativeObs [``Live.bijective_rmap, ``Live.mutant_nonequiv] 0 (some 0)
  let nOrigOuts := tv0HarvardSocStateTy.size + Tv0HarvardBoundaryOut.qtype.size
  let nShards := (nOrigOuts + tv0BioHarvardCmos5lLatchShardSize - 1) /
    tv0BioHarvardCmos5lLatchShardSize
  let thms :=
    [ ``Live.nl_sha256_verified
    , ``Live.tv0bio_harvard_cmos5l_latch_static_pin_cert
    , ``Live.tv0bio_harvard_cmos5l_latch_en_imp_cert
    , ``Live.postpnr_step_equiv
    , ``Live.tv0bio_harvard_cmos5l_latch_postpnr_trace_equiv
    , ``Live.tv0bio_harvard_cmos5l_latch_postpnr_sram_coupled_equiv
    , ``Live.tv0bio_harvard_cmos5l_latch_postpnr_rst_releases_uio
    , ``Live.tv0bio_harvard_cmos5l_latch_postpnr_dis_releases_uio
    , ``Live.tv0bio_harvard_cmos5l_latch_postpnr_sram_pins_ok
    , ``Live.tv0bio_harvard_cmos5l_latch_postpnr_flash_read_only
    , ``Live.tv0bio_harvard_cmos5l_latch_silicon_cert ]
  let mut prf := mkConst thms.head!
  for nm in thms.tail! do prf ← mkAppM ``And.intro #[prf, mkConst nm]
  let bundleNm := `Tv0BioHarvardCmos5lLatchCert.Live.all_audited_bundle
  Lean.addDecl <| .thmDecl
    { name := bundleNm, levelParams := [], type := ← inferType prf, value := prf }
  auditStd3PlusNativeObs [bundleNm] 1
  let totObs ← countPinnedNativeObs ``Live.tv0bio_harvard_cmos5l_latch_silicon_cert
  IO.println <| s!"Tv0BioHarvardCmos5lLatchCert AXIOM AUDIT OK: pdk=ihp-sg13cmos5l-latch, " ++
    s!"imgs={imgs}, flat={fms}, virt_ffs={tv0HarvardSocStateTy.size}, " ++
    s!"gated_w={tv0HarvardGatedBankWMeta}, latches={tv0HarvardA4Split686LatchCount}, " ++
    s!"stage_ffs={tv0HarvardA4Split686StageDffCount}, en_imps={tv0HarvardA4Split686EnImpCount}, " ++
    s!"shards={nShards}, total_obs={totObs}, " ++
    "kernel_bijective_rmap=std3, kernel_mutant_nonequiv=std3, strictly_std3_plus_obs=true"

end Tv0BioHarvardCmos5lLatchCert
