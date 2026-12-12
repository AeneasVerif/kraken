/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.RegFifo
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PioDivider
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBankProofs
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBankTheorems
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PclkGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HostSyncGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.FifoEventGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.GpioGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue

/-!
# Baochip-1x BIO Layer L4: Host SFR / FIFO / Event / IRQ / Quantum / GPIO Datasheet
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.SubsystemDatasheet`)

Composes verified `<= std3` models across S2 (`RegFifo`, `PioDivider`), S3 (`PicoRegsBio`),
S5 (`SfrBank*`), and S8 (`Prims`, `PclkGlue`, `HostSyncGlue`, `FifoEventGlue`, `GpioGlue`,
`PerCoreGlue`) into four compositional datasheet families:
1. Host-to-FIFO, FIFO-to-Host (`pclk ↔ aclk`), alias-page equivalence, disabled-core FIFO
   isolation, and FIFO threshold event bits (`aggregated_events[31:24]`).
2. Per-core masked event visibility (`x27`–`x30`) and silicon IRQ semantics + formal witness of
   the `bio_bdma.sv:1067` `irq_agg_q[0]` edge-suppression bug.
3. Quantum timing: period-`N` (`N ≥ 2`) internal `pio_divider` and external GPIO rising-edge
   wake-up for a core stalled on `x20`.
4. GPIO multi-core masked control (`x21`–`x26`), pad polarity inversion (`sfr_io_{o,oe,i}_inv`),
   input sync bypass (`sfr_sync_bypass`), and `scc_ff` hold-on-tie on simultaneous set & clear.

All headlines depend solely on `propext`, `Classical.choice`, `Quot.sound` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.SubsystemDatasheet

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.RegFifo
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PioDivider
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBankProofs
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBankTheorems
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PclkGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HostSyncGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.FifoEventGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.GpioGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue

public section

/-! ## 1. Host SFR / Alias Pages / FIFO Across Clock Domains (`<= std3`) -/

private theorem fin4_cases_ds (i : Fin 4) :
    i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ ∨ i = ⟨3, by decide⟩ := by
  rcases i with ⟨n, hn⟩
  match n with
  | 0 => left; rfl | 1 => right; left; rfl
  | 2 => right; right; left; rfl | 3 => right; right; right; rfl | n + 4 => omega

/-- **Alias-Page Exact Equivalence (`pages_p` TXF/RXF/EVENT_SET/EVENT_CLR/FLEVEL/EVENT_STATUS):**
Composes `qBioSfrBank_alias_exact_match`, `qBioAliasSfrBank_txf_rxf_effects`, and
`qBioAliasSfrBank_stepFn_eq`:
1. Status reads of `FLEVEL` (`0x00C`), `RXF[p]` (`0x020 + 4*p`), and `EVENT_STATUS` (`0x040`) on
   alias page `p` (`apbs_fifo[p]`) return the **exact same `ApbSlaveOut`** as on the main bus.
2. Writing `TXF[p]` on alias page `p` sets `fdinAlias = wdata`, pulses `pushAlias = 1#1` for 1
   cycle, and reads back `wdata`; reading `RXF[p]` returns `fdout` and pulses `pullAlias = 1#1`
   for 1 cycle.
3. Writing `EVENT_SET` (`0x038`) or `EVENT_CLR` (`0x03C`) on alias page `p` sets
   `pclkEventSetAlias` / `pclkEventClrAlias = wdata[23:0]` and asserts a 1-cycle
   `pclkEventSetValidAlias` / `pclkEventClrValidAlias` pulse (matching main-bus `sfr_event_set`
   and `sfr_event_clr`). -/
theorem bio_alias_page_equivalence (p : Fin 4)
    (bankSt : BioSfrBankState) (bankIn : BioSfrBankIn) (addr : BitVec 12)
    (hAddr : addr = BitVec.ofNat 12 addrFlevel ∨
             addr = BitVec.ofNat 12 (addrAliasRxf p.1) ∨
             addr = BitVec.ofNat 12 addrEventStatus)
    (hMain : bankIn.apbs = apbReadAccessRec addr)
    (hPage : bankIn.apbsFifo.getD apbIdleRec p.1 = apbReadAccessRec addr)
    (alSt : AliasSfrState) (aIn0 aIn1 aIn2 : AliasSfrIn) (wdata : BitVec 32)
    (hr0 : aIn0.resetn = 1#1) (hr1 : aIn1.resetn = 1#1) :
    let bankOut := BioSfrBankOut.ofQ (qBioSfrBank.stepFn bankSt.toQ bankIn.toQ).2
    let dOut := AliasSfrOut.ofQ (QType.default AliasSfrOut.qtype)
    (bankOut.pages.getD dOut p.1).apbxFifo = bankOut.main.apbx ∧
    (aIn0.apbsFifo = apbWriteAccessRec (BitVec.ofNat 12 (addrAliasTxf p.1)) wdata →
     aIn1.apbsFifo = apbReadAccessRec (BitVec.ofNat 12 (addrAliasTxf p.1)) →
     let r0 := (qBioAliasSfrBank p).stepFn alSt.toQ aIn0.toQ
     let r1 := (qBioAliasSfrBank p).stepFn r0.1 aIn1.toQ
     let o1 := AliasSfrOut.ofQ r1.2
     let o2 := AliasSfrOut.ofQ ((qBioAliasSfrBank p).stepFn r1.1 aIn2.toQ).2
     o1.apbxFifo.prdata = wdata ∧ o1.fdinAlias = wdata ∧
     o1.pushAlias = 1#1 ∧ o2.pushAlias = 0#1) ∧
    (aIn0.apbsFifo = apbReadAccessRec (BitVec.ofNat 12 (addrAliasRxf p.1)) →
     aIn1.apbsFifo = apbIdleRec →
     let r0 := (qBioAliasSfrBank p).stepFn alSt.toQ aIn0.toQ
     let r1 := (qBioAliasSfrBank p).stepFn r0.1 aIn1.toQ
     let o0 := AliasSfrOut.ofQ r0.2
     let o1 := AliasSfrOut.ofQ r1.2
     let o2 := AliasSfrOut.ofQ ((qBioAliasSfrBank p).stepFn r1.1 aIn2.toQ).2
     o0.apbxFifo.prdata = aIn0.fdout ∧ o1.pullAlias = 1#1 ∧ o2.pullAlias = 0#1) ∧
    (aIn0.apbsFifo = apbWriteAccessRec (BitVec.ofNat 12 addrEventSet) wdata →
     aIn1.apbsFifo = apbIdleRec →
     let r0 := (qBioAliasSfrBank p).stepFn alSt.toQ aIn0.toQ
     let r1 := (qBioAliasSfrBank p).stepFn r0.1 aIn1.toQ
     let o1 := AliasSfrOut.ofQ r1.2
     let o2 := AliasSfrOut.ofQ ((qBioAliasSfrBank p).stepFn r1.1 aIn2.toQ).2
     o1.pclkEventSetAlias = wdata.extractLsb' 0 24 ∧
     o1.pclkEventSetValidAlias = 1#1 ∧ o2.pclkEventSetValidAlias = 0#1) ∧
    (aIn0.apbsFifo = apbWriteAccessRec (BitVec.ofNat 12 addrEventClr) wdata →
     aIn1.apbsFifo = apbIdleRec →
     let r0 := (qBioAliasSfrBank p).stepFn alSt.toQ aIn0.toQ
     let r1 := (qBioAliasSfrBank p).stepFn r0.1 aIn1.toQ
     let o1 := AliasSfrOut.ofQ r1.2
     let o2 := AliasSfrOut.ofQ ((qBioAliasSfrBank p).stepFn r1.1 aIn2.toQ).2
     o1.pclkEventClrAlias = wdata.extractLsb' 0 24 ∧
     o1.pclkEventClrValidAlias = 1#1 ∧ o2.pclkEventClrValidAlias = 0#1) := by
  have hStatus := qBioSfrBank_alias_exact_match p bankSt bankIn addr hAddr hMain hPage
  have hTxfRxf := qBioAliasSfrBank_txf_rxf_effects p alSt aIn0 aIn1 aIn2 wdata hr0 hr1
  refine ⟨hStatus, hTxfRxf.1, hTxfRxf.2, ?_, ?_⟩
  · intro h0 h1
    dsimp only
    rw [qBioAliasSfrBank_stepFn_eq, qBioAliasSfrBank_stepFn_eq, qBioAliasSfrBank_stepFn_eq,
        AliasSfrOut.ofQ_toQ, AliasSfrOut.ofQ_toQ]
    dsimp only [pureAliasSfrStep]
    rw [hr0, hr1, h0, h1]
    simp [apbWriteAccessRec, apbAccessRec, apbIdleRec, isApbWr, updAcr, updReg,
      addrEventSet]
  · intro h0 h1
    dsimp only
    rw [qBioAliasSfrBank_stepFn_eq, qBioAliasSfrBank_stepFn_eq, qBioAliasSfrBank_stepFn_eq,
        AliasSfrOut.ofQ_toQ, AliasSfrOut.ofQ_toQ]
    dsimp only [pureAliasSfrStep]
    rw [hr0, hr1, h0, h1]
    simp [apbWriteAccessRec, apbAccessRec, apbIdleRec, isApbWr, updAcr, updReg,
      addrEventClr]

private theorem bv4_pack_bits_cast (b0 b1 b2 b3 : BitVec 1) :
    let v : BitVec 4 :=
      (b3 ++ (b2 ++ (b1 ++ b0).cast (Nat.add_comm 1 1)).cast (Nat.add_comm 1 2)).cast
        (Nat.add_comm 1 3)
    v.getLsbD 0 = (b0 == 1#1) ∧ v.getLsbD 1 = (b1 == 1#1) ∧
    v.getLsbD 2 = (b2 == 1#1) ∧ v.getLsbD 3 = (b3 == 1#1) := by
  revert b0 b1 b2 b3; decide

private theorem fifoHub_host_stb0 (a b c d : BitVec 1) :
    (((d ++ (c ++ (b ++ (a ++ 1#1).cast (Nat.add_comm 1 1)).cast (Nat.add_comm 1 2)).cast
      (Nat.add_comm 1 3)).cast (Nat.add_comm 1 4)).extractLsb' 0 1 != 0#1) = true := by
  revert a b c d; decide

/-- Helper: host push (`push_sync[k] = 1, push_alias_sync[k] = 0`) wins highest priority in
`qFifoHub`, unconditionally routing `fdin_sync[k]` to `regfifo_wdata[k]` and asserting
`regfifo_we[k] = 1` regardless of all 4 cores' `en_sync` and `mach_regfifo_wr`. -/
theorem fifoHub_host_push_wins (k : Fin 4) (inp : FifoHubIn)
    (hPush : inp.push_sync.getLsbD k.1 = true)
    (hNoAlias : inp.push_alias_sync.getLsbD k.1 = false) :
    let out := FifoHubOut.ofQ (evalQFns qFifoHub.body inp.toQ)
    out.regfifo_we.getLsbD k.1 = true ∧
    out.regfifo_wdata.getD 0#32 k.1 = inp.fdin_sync.getD 0#32 k.1 := by
  have hCh (m : Nat) (hm : m < 4)
      (hp : inp.push_sync.getLsbD m = true) (hna : inp.push_alias_sync.getLsbD m = false) :
      let ch := (qFifoHubChannel m (QExpr.var inp.toQ)).interp
      ch.1 = inp.fdin_sync.getD 0#32 m ∧ ch.2.1 = 1#1 := by
    cases inp with
    | mk en wr rd wd ps psa pl pla fd fda =>
      dsimp only at hp hna
      have hps : ps.extractLsb' m 1 = 1#1 := by rw [extractLsb1_eq_ofBool, hp]; rfl
      have hpsa : psa.extractLsb' m 1 = 0#1 := by rw [extractLsb1_eq_ofBool, hna]; rfl
      have hPushOr : (ps.extractLsb' m 1 ||| psa.extractLsb' m 1) = 1#1 := by
        rw [hps, hpsa]; decide
      have hCh1 :
          (qFifoHubChannel m
            (QExpr.var (FifoHubIn.mk en wr rd wd ps psa pl pla fd fda).toQ)).interp.1 =
          if (((((wr.getD 0#4 3).extractLsb' m 1 &&& en.extractLsb' 3 1) ++
                (((wr.getD 0#4 2).extractLsb' m 1 &&& en.extractLsb' 2 1) ++
                 (((wr.getD 0#4 1).extractLsb' m 1 &&& en.extractLsb' 1 1) ++
                  (((wr.getD 0#4 0).extractLsb' m 1 &&& en.extractLsb' 0 1) ++
                   (ps.extractLsb' m 1 ||| psa.extractLsb' m 1)).cast (Nat.add_comm 1 1)).cast
                    (Nat.add_comm 1 2)).cast (Nat.add_comm 1 3)).cast
                      (Nat.add_comm 1 4)).extractLsb' 0 1 != 0#1) = true
          then ((if (ps.extractLsb' m 1 != 0#1) = true
                 then fd.getD 0#32 (BitVec.ofNat 2 m).toNat else 0#32) |||
                (if (psa.extractLsb' m 1 != 0#1) = true
                 then fda.getD 0#32 (BitVec.ofNat 2 m).toNat else 0#32))
          else _ := rfl
      have hCh2 :
          (qFifoHubChannel m
            (QExpr.var (FifoHubIn.mk en wr rd wd ps psa pl pla fd fda).toQ)).interp.2.1 =
          if (((((wr.getD 0#4 3).extractLsb' m 1 &&& en.extractLsb' 3 1) ++
                (((wr.getD 0#4 2).extractLsb' m 1 &&& en.extractLsb' 2 1) ++
                 (((wr.getD 0#4 1).extractLsb' m 1 &&& en.extractLsb' 1 1) ++
                  (((wr.getD 0#4 0).extractLsb' m 1 &&& en.extractLsb' 0 1) ++
                   (ps.extractLsb' m 1 ||| psa.extractLsb' m 1)).cast (Nat.add_comm 1 1)).cast
                    (Nat.add_comm 1 2)).cast (Nat.add_comm 1 3)).cast
                      (Nat.add_comm 1 4)).extractLsb' 0 1 != 0#1) = true
          then (ps.extractLsb' m 1 ||| psa.extractLsb' m 1)
          else _ := rfl
      refine ⟨?_, ?_⟩
      · rw [hCh1, hPushOr, fifoHub_host_stb0, hps, hpsa]
        have hmNat : (BitVec.ofNat 2 m).toNat = m := by simp [Nat.mod_eq_of_lt hm]
        simp [hmNat, BitVec.or_zero]
      · rw [hCh2, hPushOr, fifoHub_host_stb0]; rfl
  have hwe :
      (FifoHubOut.ofQ (evalQFns qFifoHub.body inp.toQ)).regfifo_we =
      ((qFifoHubChannel 3 (QExpr.var inp.toQ)).interp.2.1 ++
       ((qFifoHubChannel 2 (QExpr.var inp.toQ)).interp.2.1 ++
        ((qFifoHubChannel 1 (QExpr.var inp.toQ)).interp.2.1 ++
         (qFifoHubChannel 0 (QExpr.var inp.toQ)).interp.2.1).cast
          (Nat.add_comm 1 1)).cast (Nat.add_comm 1 2)).cast (Nat.add_comm 1 3) := rfl
  have hwd :
      (FifoHubOut.ofQ (evalQFns qFifoHub.body inp.toQ)).regfifo_wdata =
      .cons (qFifoHubChannel 0 (QExpr.var inp.toQ)).interp.1
      (.cons (qFifoHubChannel 1 (QExpr.var inp.toQ)).interp.1
      (.cons (qFifoHubChannel 2 (QExpr.var inp.toQ)).interp.1
      (.cons (qFifoHubChannel 3 (QExpr.var inp.toQ)).interp.1 .nil))) := rfl
  dsimp only
  rcases fin4_cases_ds k with rfl | rfl | rfl | rfl
  · have hc := hCh 0 (by decide) hPush hNoAlias
    rw [hwe, hwd]; exact ⟨by rw [(bv4_pack_bits_cast _ _ _ _).1, hc.2]; rfl, hc.1⟩
  · have hc := hCh 1 (by decide) hPush hNoAlias
    rw [hwe, hwd]; exact ⟨by rw [(bv4_pack_bits_cast _ _ _ _).2.1, hc.2]; rfl, hc.1⟩
  · have hc := hCh 2 (by decide) hPush hNoAlias
    rw [hwe, hwd]; exact ⟨by rw [(bv4_pack_bits_cast _ _ _ _).2.2.1, hc.2]; rfl, hc.1⟩
  · have hc := hCh 3 (by decide) hPush hNoAlias
    rw [hwe, hwd]; exact ⟨by rw [(bv4_pack_bits_cast _ _ _ _).2.2.2, hc.2]; rfl, hc.1⟩

/-- Helper: host pull (`pull_sync[k] = 1`) wins highest priority in `qFifoHub`, unconditionally
asserting `regfifo_re[k] = 1`. -/
theorem fifoHub_host_pull_wins (k : Fin 4) (inp : FifoHubIn)
    (hPull : inp.pull_sync.getLsbD k.1 = true) :
    (FifoHubOut.ofQ (evalQFns qFifoHub.body inp.toQ)).regfifo_re.getLsbD k.1 = true := by
  have hCh (m : Nat) (hp : inp.pull_sync.getLsbD m = true) :
      (qFifoHubChannel m (QExpr.var inp.toQ)).interp.2.2 = 1#1 := by
    cases inp with
    | mk en wr rd wd ps psa pl pla fd fda =>
      dsimp only at hp
      have hpl : pl.extractLsb' m 1 = 1#1 := by rw [extractLsb1_eq_ofBool, hp]; rfl
      have hPullOr : ∀ a : BitVec 1, (1#1 ||| a) = 1#1 := by decide
      have hCh2 :
          (qFifoHubChannel m
            (QExpr.var (FifoHubIn.mk en wr rd wd ps psa pl pla fd fda).toQ)).interp.2.2 =
          if (((((rd.getD 0#4 3).extractLsb' m 1 &&& en.extractLsb' 3 1) ++
                (((rd.getD 0#4 2).extractLsb' m 1 &&& en.extractLsb' 2 1) ++
                 (((rd.getD 0#4 1).extractLsb' m 1 &&& en.extractLsb' 1 1) ++
                  (((rd.getD 0#4 0).extractLsb' m 1 &&& en.extractLsb' 0 1) ++
                   (pl.extractLsb' m 1 ||| pla.extractLsb' m 1)).cast (Nat.add_comm 1 1)).cast
                    (Nat.add_comm 1 2)).cast (Nat.add_comm 1 3)).cast
                      (Nat.add_comm 1 4)).extractLsb' 0 1 != 0#1) = true
          then (pl.extractLsb' m 1 ||| pla.extractLsb' m 1)
          else _ := rfl
      rw [hCh2, hpl, hPullOr, fifoHub_host_stb0]; rfl
  have hre :
      (FifoHubOut.ofQ (evalQFns qFifoHub.body inp.toQ)).regfifo_re =
      ((qFifoHubChannel 3 (QExpr.var inp.toQ)).interp.2.2 ++
       ((qFifoHubChannel 2 (QExpr.var inp.toQ)).interp.2.2 ++
        ((qFifoHubChannel 1 (QExpr.var inp.toQ)).interp.2.2 ++
         (qFifoHubChannel 0 (QExpr.var inp.toQ)).interp.2.2).cast
          (Nat.add_comm 1 1)).cast (Nat.add_comm 1 2)).cast (Nat.add_comm 1 3) := rfl
  rw [hre]
  rcases fin4_cases_ds k with rfl | rfl | rfl | rfl
  · rw [(bv4_pack_bits_cast _ _ _ _).1, hCh 0 hPull]; rfl
  · rw [(bv4_pack_bits_cast _ _ _ _).2.1, hCh 1 hPull]; rfl
  · rw [(bv4_pack_bits_cast _ _ _ _).2.2.1, hCh 2 hPull]; rfl
  · rw [(bv4_pack_bits_cast _ _ _ _).2.2.2, hCh 3 hPull]; rfl

/-- Helper: run `qCdcLevelToPulse` for 4 fast (`aclk`) ticks from settled-low state with input
level `inA`, returning `(out_cycle2, out_cycle3)`. -/
@[expose] def cdcL2pRun4Outs (rst0 rst1 rst2 rst3 inA : BitVec 1) : BitVec 1 × BitVec 1 :=
  let cdc0 : CdcL2pState := { slow := { in_a_d := 0#1 }, fast := { pulse := 0#3 } }
  let ci (r : BitVec 1) : CdcL2pIn :=
    { reset := r, tick_a := 0#1, tick_faster := 1#1, in_a := inA }
  let c0 := qCdcLevelToPulse.stepFn cdc0.toQ (ci rst0).toQ
  let c1 := qCdcLevelToPulse.stepFn c0.1 (ci rst1).toQ
  let c2 := qCdcLevelToPulse.stepFn c1.1 (ci rst2).toQ
  let c3 := qCdcLevelToPulse.stepFn c2.1 (ci rst3).toQ
  ((CdcL2pOut.ofQ c2.2).out_b, (CdcL2pOut.ofQ c3.2).out_b)

private theorem cdcL2pRun4Outs_one (rst0 rst1 rst2 rst3 : BitVec 1) :
    cdcL2pRun4Outs rst0 rst1 rst2 rst3 1#1 = (1#1, 0#1) := by
  have h := qCdcLevelToPulse_rising_edge_pulse rst0 rst1 rst2 rst3
  exact Prod.ext h.2.2.1 h.2.2.2

/-- **Host-to-FIFO Across Clock Domains (`pclk → aclk`, `<= std3`):**
Composes `qBioMainSfrBank_apb_protocol_txf_write_pulse` (S5) + `qCdcLevelToPulse` (`push_cdc[k]`,
S8) + `qHostAclkSync` (`fdin_sync[k]`, S8) + `qFifoHub` (S8) + `qRegFifo` (`qRegFifo_inv_preserved`,
`qRegFifo_absQueue_step`, `qRegFifo_level_eq_length`, S2):
1. A 2-cycle APB write of `wdata` to `sfr_txf{k}` (`0x010 + 4*k`) sets `fdin[k] = wdata` and
   asserts a 1-cycle `pclk` pulse `push = 1#4 <<< k`.
2. `qHostAclkSync` latches `fdin_sync[k] = wdata` in `aclk`, and `push_cdc[k]` generates an exact
   single-cycle `aclk` pulse `push_sync[k] = 1#1` on fast cycle 2 (`0#1` on cycle 3).
3. On the pulse cycle (with `push_alias_sync[k] = 0`), `qFifoHub` gives host highest priority and
   drives `regfifo_wdata[k] = wdata`, `regfifo_we[k] = 1#1`.
4. Feeding `(we = 1#1, wdata = wdata, re = 0#1, reset = 0#1)` into `qRegFifo` preserves
   `RegFifoInv`, appends `wdata` verbatim (`absQueue fifoSt' = absQueue fifoSt ++ [wdata]`), and
   increments the next-cycle `level` to `(absQueue fifoSt).length + 1`! -/
theorem bio_host_txf_write_pushes_fifo
    (k : Fin 4) (sfr0 : MainSfrState.qtype.interp) (sfrInps : Nat → MainSfrIn.qtype.interp)
    (t : Nat) (wdata : BitVec 32)
    (hr0 : (MainSfrIn.ofQ (sfrInps t)).resetn = 1#1)
    (h0 : (MainSfrIn.ofQ (sfrInps t)).apbs =
            apbWriteSetupRec (BitVec.ofNat 12 (addrTxf0 + 4 * k.1)) wdata)
    (hr1 : (MainSfrIn.ofQ (sfrInps (t + 1))).resetn = 1#1)
    (h1 : (MainSfrIn.ofQ (sfrInps (t + 1))).apbs =
            apbWriteAccessRec (BitVec.ofNat 12 (addrTxf0 + 4 * k.1)) wdata)
    (hr2 : (MainSfrIn.ofQ (sfrInps (t + 2))).resetn = 1#1)
    (h2 : (MainSfrIn.ofQ (sfrInps (t + 2))).apbs = apbIdleRec)
    (rst0 rst1 rst2 rst3 : BitVec 1)
    (hsSt : HostAclkSyncState) (hsIn : HostAclkSyncIn)
    (hubIn : FifoHubIn)
    (hNoAlias : hubIn.push_alias_sync.getLsbD k.1 = false)
    (fifoSt : RegFifoState) (hInv : RegFifoInv fifoSt) (hNotFull : fifoSt.level0 ≠ 8#4)
    (nextFifoIn : RegFifoIn) :
    let sfrOut2 := MainSfrOut.ofQ (qBioMainSfrBank.outAt sfr0 sfrInps (t + 2))
    let hsNext := HostAclkSyncState.ofQ (qHostAclkSync.stepFn hsSt.toQ
      ({ hsIn with fdin := sfrOut2.fdin } : HostAclkSyncIn).toQ).1
    let cdcOuts := cdcL2pRun4Outs rst0 rst1 rst2 rst3 (sfrOut2.push.extractLsb' k.1 1)
    let hubInEff : FifoHubIn :=
      { hubIn with
        push_sync := if cdcOuts.1 = 1#1 then (1#4 <<< k.1) else 0#4
      , fdin_sync := hsNext.fdin_sync }
    let hubOut := FifoHubOut.ofQ (evalQFns qFifoHub.body hubInEff.toQ)
    let fifoIn : RegFifoIn :=
      { reset := 0#1
      , wdata := hubOut.regfifo_wdata.getD 0#32 k.1
      , we    := hubOut.regfifo_we.extractLsb' k.1 1
      , re    := 0#1 }
    let fifoNext := RegFifoState.ofQ (qRegFifo.stepFn fifoSt.toQ fifoIn.toQ).1
    let fifoOutNext := RegFifoOut.ofQ (qRegFifo.stepFn fifoNext.toQ nextFifoIn.toQ).2
    sfrOut2.fdin.getD 0#32 k.1 = wdata ∧
    cdcOuts.1 = 1#1 ∧
    cdcOuts.2 = 0#1 ∧
    hubOut.regfifo_we.getLsbD k.1 = true ∧
    hubOut.regfifo_wdata.getD 0#32 k.1 = wdata ∧
    RegFifoInv fifoNext ∧
    absQueue fifoNext = absQueue fifoSt ++ [wdata] ∧
    fifoOutNext.level.toNat = (absQueue fifoSt).length + 1 := by
  have hApb := qBioMainSfrBank_apb_protocol_txf_write_pulse k sfr0 sfrInps t wdata
    hr0 h0 hr1 h1 hr2 h2
  dsimp only at hApb ⊢
  let sfrOut2 := MainSfrOut.ofQ (qBioMainSfrBank.outAt sfr0 sfrInps (t + 2))
  have hFdin : sfrOut2.fdin.getD 0#32 k.1 = wdata := hApb.2.1
  have hPushBit : sfrOut2.push.extractLsb' k.1 1 = 1#1 := by
    rw [hApb.2.2.1]
    rcases fin4_cases_ds k with rfl | rfl | rfl | rfl <;> decide
  have hCdcEq :
      cdcL2pRun4Outs rst0 rst1 rst2 rst3 (sfrOut2.push.extractLsb' k.1 1) = (1#1, 0#1) := by
    rw [hPushBit]; exact cdcL2pRun4Outs_one rst0 rst1 rst2 rst3
  have hPulse1 := congrArg Prod.fst hCdcEq
  have hPulse3 := congrArg Prod.snd hCdcEq
  have hHsFdin :
      (HostAclkSyncState.ofQ (qHostAclkSync.stepFn hsSt.toQ
        ({ hsIn with fdin := sfrOut2.fdin } : HostAclkSyncIn).toQ).1).fdin_sync =
      sfrOut2.fdin := rfl
  let hubInEff : FifoHubIn :=
    { hubIn with push_sync := 1#4 <<< k.1, fdin_sync := sfrOut2.fdin }
  have hPushLsb : (1#4 <<< k.1 : BitVec 4).getLsbD k.1 = true := by
    rcases fin4_cases_ds k with rfl | rfl | rfl | rfl <;> decide
  have hHub := fifoHub_host_push_wins k hubInEff (by dsimp only [hubInEff]; exact hPushLsb) hNoAlias
  have hWe1 :
      (FifoHubOut.ofQ (evalQFns qFifoHub.body hubInEff.toQ)).regfifo_we.extractLsb' k.1 1 =
      1#1 := by
    rw [extractLsb1_eq_ofBool, hHub.1]; rfl
  have hWdEq :
      (FifoHubOut.ofQ (evalQFns qFifoHub.body hubInEff.toQ)).regfifo_wdata.getD 0#32 k.1 =
      wdata := by
    rw [hHub.2]; exact hFdin
  let fifoIn : RegFifoIn := { reset := 0#1, wdata := wdata, we := 1#1, re := 0#1 }
  have hInvNext : RegFifoInv (RegFifoState.ofQ (qRegFifo.stepFn fifoSt.toQ fifoIn.toQ).1) :=
    qRegFifo_inv_preserved fifoSt fifoIn hInv
  have hAbsStep := (qRegFifo_absQueue_step fifoSt fifoIn hInv rfl).2
  have hWrit : (RegFifoOut.ofQ (qRegFifo.stepFn fifoSt.toQ fifoIn.toQ).2).writable = 1#1 := by
    rw [(qRegFifo_outputs fifoSt fifoIn).1, bne_iff_ne.mpr hNotFull]; rfl
  have hAbsEq : absQueue (RegFifoState.ofQ (qRegFifo.stepFn fifoSt.toQ fifoIn.toQ).1) =
      absQueue fifoSt ++ [wdata] := by
    simpa [fifoIn, hWrit] using hAbsStep
  have hLvlNext :
      (RegFifoOut.ofQ (qRegFifo.stepFn
        (RegFifoState.ofQ (qRegFifo.stepFn fifoSt.toQ fifoIn.toQ).1).toQ
        nextFifoIn.toQ).2).level.toNat =
      (absQueue fifoSt).length + 1 := by
    have hL := (qRegFifo_level_eq_length _ nextFifoIn hInvNext).1
    rw [hL, hAbsEq, List.length_append, List.length_singleton]
  have hHubEffEq :
      ({ hubIn with
          push_sync := if (cdcL2pRun4Outs rst0 rst1 rst2 rst3
            (sfrOut2.push.extractLsb' k.1 1)).1 = 1#1 then 1#4 <<< k.1 else 0#4
        , fdin_sync := (HostAclkSyncState.ofQ (qHostAclkSync.stepFn hsSt.toQ
            ({ hsIn with fdin := sfrOut2.fdin } : HostAclkSyncIn).toQ).1).fdin_sync } :
        FifoHubIn) = hubInEff := by
    rw [hPulse1, hHsFdin]; rfl
  refine ⟨hFdin, hPulse1, hPulse3, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hHubEffEq]; exact hHub.1
  · rw [hHubEffEq]; exact hWdEq
  · rw [hHubEffEq, hWe1, hWdEq]; exact hInvNext
  · rw [hHubEffEq, hWe1, hWdEq]; exact hAbsEq
  · rw [hHubEffEq, hWe1, hWdEq]; exact hLvlNext

/-- **FIFO-to-Host Across Clock Domains (`aclk → pclk → aclk`, `<= std3`):**
Composes `qRegFifo` (S2) + `qHostReadbackSync` (S8) + `qBioMainSfrBank_apb_protocol_rxf_read_pulse`
(S5) + `qCdcLevelToPulse` (`pull_cdc[k]`, S8) + `qFifoHub` (S8):
1. When `fifoSt` is readable (`RegFifoInv fifoSt`, `fifoSt.readable_1 = 1#1`), `qHostReadbackSync`
   captures `fifoOut.rdata` (= head of `absQueue fifoSt`) into `fdout[k]`.
2. A 2-cycle APB read of `sfr_rxf{k}` returns `prdata = fifoOut.rdata` and pulses
   `pull = 1#4 <<< k` for 1 `pclk` cycle.
3. `pull_cdc[k]` generates a single-cycle `aclk` pulse `pull_sync[k] = 1#1`, which wins highest
   priority in `qFifoHub` (`regfifo_re[k] = 1#1`) and pops the head word from `qRegFifo`
   (`absQueue fifoNext = (absQueue fifoSt).tail` when `we = 0#1`)! -/
theorem bio_fifo_to_host_rxf_read_pulls_fifo
    (k : Fin 4) (fifoSt : RegFifoState) (fifoProbeIn : RegFifoIn)
    (hInv : RegFifoInv fifoSt) (hRd : fifoSt.readable_1 = 1#1)
    (rbSt : HostReadbackSyncState) (rbIn : HostReadbackSyncIn)
    (hRbData : rbIn.regfifo_rdata.getD 0#32 k.1 =
      (RegFifoOut.ofQ (qRegFifo.stepFn fifoSt.toQ fifoProbeIn.toQ).2).rdata)
    (sfr0 : MainSfrState.qtype.interp) (sfrInps : Nat → MainSfrIn.qtype.interp) (t : Nat)
    (hr0 : (MainSfrIn.ofQ (sfrInps t)).resetn = 1#1)
    (h0 : (MainSfrIn.ofQ (sfrInps t)).apbs =
            apbReadSetupRec (BitVec.ofNat 12 (addrRxf0 + 4 * k.1)))
    (hr1 : (MainSfrIn.ofQ (sfrInps (t + 1))).resetn = 1#1)
    (h1 : (MainSfrIn.ofQ (sfrInps (t + 1))).apbs =
            apbReadAccessRec (BitVec.ofNat 12 (addrRxf0 + 4 * k.1)))
    (hFdoutLink : (MainSfrIn.ofQ (sfrInps (t + 1))).fdout =
      (HostReadbackSyncState.ofQ (qHostReadbackSync.stepFn rbSt.toQ rbIn.toQ).1).fdout)
    (hr2 : (MainSfrIn.ofQ (sfrInps (t + 2))).resetn = 1#1)
    (h2 : (MainSfrIn.ofQ (sfrInps (t + 2))).apbs = apbIdleRec)
    (rst0 rst1 rst2 rst3 : BitVec 1)
    (hubIn : FifoHubIn) :
    let fifoOut := RegFifoOut.ofQ (qRegFifo.stepFn fifoSt.toQ fifoProbeIn.toQ).2
    let sfrOut1 := MainSfrOut.ofQ (qBioMainSfrBank.outAt sfr0 sfrInps (t + 1))
    let sfrOut2 := MainSfrOut.ofQ (qBioMainSfrBank.outAt sfr0 sfrInps (t + 2))
    let cdcOuts := cdcL2pRun4Outs rst0 rst1 rst2 rst3 (sfrOut2.pull.extractLsb' k.1 1)
    let hubInEff : FifoHubIn :=
      { hubIn with pull_sync := if cdcOuts.1 = 1#1 then (1#4 <<< k.1) else 0#4 }
    let hubOut := FifoHubOut.ofQ (evalQFns qFifoHub.body hubInEff.toQ)
    let fifoPopIn : RegFifoIn :=
      { reset := 0#1, wdata := 0#32, we := 0#1, re := hubOut.regfifo_re.extractLsb' k.1 1 }
    let fifoNext := RegFifoState.ofQ (qRegFifo.stepFn fifoSt.toQ fifoPopIn.toQ).1
    (absQueue fifoSt).head? = some fifoOut.rdata ∧
    sfrOut1.apbx.prdata = fifoOut.rdata ∧
    cdcOuts.1 = 1#1 ∧
    cdcOuts.2 = 0#1 ∧
    hubOut.regfifo_re.getLsbD k.1 = true ∧
    RegFifoInv fifoNext ∧
    absQueue fifoNext = (absQueue fifoSt).tail := by
  have hApb := qBioMainSfrBank_apb_protocol_rxf_read_pulse k sfr0 sfrInps t
    hr0 h0 hr1 h1 hr2 h2
  dsimp only at hApb ⊢
  let sfrOut2 := MainSfrOut.ofQ (qBioMainSfrBank.outAt sfr0 sfrInps (t + 2))
  have hHead : (absQueue fifoSt).head? =
      some (RegFifoOut.ofQ (qRegFifo.stepFn fifoSt.toQ fifoProbeIn.toQ).2).rdata := by
    have hOut := qRegFifo_outputs fifoSt fifoProbeIn
    simp [absQueue, hRd, hOut.2.2.1]
  have hRbEq : (HostReadbackSyncState.ofQ (qHostReadbackSync.stepFn rbSt.toQ rbIn.toQ).1).fdout =
      rbIn.regfifo_rdata := rfl
  have hPrdata : (MainSfrOut.ofQ (qBioMainSfrBank.outAt sfr0 sfrInps (t + 1))).apbx.prdata =
      (RegFifoOut.ofQ (qRegFifo.stepFn fifoSt.toQ fifoProbeIn.toQ).2).rdata := by
    rw [hApb.2.1, hFdoutLink, hRbEq, hRbData]
  have hPullBit : sfrOut2.pull.extractLsb' k.1 1 = 1#1 := by
    rw [hApb.2.2.1]
    rcases fin4_cases_ds k with rfl | rfl | rfl | rfl <;> decide
  have hCdcEq :
      cdcL2pRun4Outs rst0 rst1 rst2 rst3 (sfrOut2.pull.extractLsb' k.1 1) = (1#1, 0#1) := by
    rw [hPullBit]; exact cdcL2pRun4Outs_one rst0 rst1 rst2 rst3
  have hPulse1 := congrArg Prod.fst hCdcEq
  have hPulse3 := congrArg Prod.snd hCdcEq
  let hubInEff : FifoHubIn := { hubIn with pull_sync := (1#4 <<< k.1) }
  have hPullLsb : (1#4 <<< k.1 : BitVec 4).getLsbD k.1 = true := by
    rcases fin4_cases_ds k with rfl | rfl | rfl | rfl <;> decide
  have hHubRe := fifoHub_host_pull_wins k hubInEff (by dsimp only [hubInEff]; exact hPullLsb)
  have hRe1 :
      (FifoHubOut.ofQ (evalQFns qFifoHub.body hubInEff.toQ)).regfifo_re.extractLsb' k.1 1 =
      1#1 := by
    rw [extractLsb1_eq_ofBool, hHubRe]; rfl
  let popIn : RegFifoIn := { reset := 0#1, wdata := 0#32, we := 0#1, re := 1#1 }
  have hInvNext : RegFifoInv (RegFifoState.ofQ (qRegFifo.stepFn fifoSt.toQ popIn.toQ).1) :=
    qRegFifo_inv_preserved fifoSt popIn hInv
  have hAbsStep := (qRegFifo_absQueue_step fifoSt popIn hInv rfl).2
  have hRdOut : (RegFifoOut.ofQ (qRegFifo.stepFn fifoSt.toQ popIn.toQ).2).readable = 1#1 := by
    rw [(qRegFifo_outputs fifoSt popIn).2.1, hRd]
  have hAbsPop : absQueue (RegFifoState.ofQ (qRegFifo.stepFn fifoSt.toQ popIn.toQ).1) =
      (absQueue fifoSt).tail := by
    simpa [popIn, hRdOut] using hAbsStep
  have hHubEffEq :
      ({ hubIn with
          pull_sync := if (cdcL2pRun4Outs rst0 rst1 rst2 rst3
            (sfrOut2.pull.extractLsb' k.1 1)).1 = 1#1 then 1#4 <<< k.1 else 0#4 } :
        FifoHubIn) = hubInEff := by
    rw [hPulse1]; rfl
  refine ⟨hHead, hPrdata, hPulse1, hPulse3, ?_, ?_, ?_⟩
  · rw [hHubEffEq]; exact hHubRe
  · rw [hHubEffEq, hRe1]; exact hInvNext
  · rw [hHubEffEq, hRe1]; exact hAbsPop

/-- **Disabled Cores Cannot Push or Pop Any FIFO (`<= std3`):**
Composes `fifoHub_disabled_no_ops` (S8) + `qRegFifo_inv_preserved` + `qRegFifo_absQueue_step` (S2):
when `en_sync = 0#4` and the host issues no push/pull, `qFifoHub` asserts `regfifo_we = 0#4` and
`regfifo_re = 0#4` regardless of all 4 cores' `mach_regfifo_wr`/`rd`, and every FIFO `k` satisfying
`RegFifoInv` (with `reset = 0#1`) preserves `RegFifoInv` and leaves its abstract queue `absQueue`
completely unchanged! -/
theorem bio_disabled_cores_cannot_op_fifo
    (hubIn : FifoHubIn)
    (hen : hubIn.en_sync = 0#4)
    (hpsh : hubIn.push_sync = 0#4) (hpsha : hubIn.push_alias_sync = 0#4)
    (hpul : hubIn.pull_sync = 0#4) (hpula : hubIn.pull_alias_sync = 0#4)
    (k : Fin 4) (fifoSt : RegFifoState) (hInv : RegFifoInv fifoSt) :
    let hubOut := FifoHubOut.ofQ (evalQFns qFifoHub.body hubIn.toQ)
    let fifoIn : RegFifoIn :=
      { reset := 0#1
      , wdata := hubOut.regfifo_wdata.getD 0#32 k.1
      , we    := hubOut.regfifo_we.extractLsb' k.1 1
      , re    := hubOut.regfifo_re.extractLsb' k.1 1 }
    let fifoNext := RegFifoState.ofQ (qRegFifo.stepFn fifoSt.toQ fifoIn.toQ).1
    hubOut.regfifo_we = 0#4 ∧ hubOut.regfifo_re = 0#4 ∧
    RegFifoInv fifoNext ∧ absQueue fifoNext = absQueue fifoSt := by
  have hHub := fifoHub_disabled_no_ops hubIn hen hpsh hpsha hpul hpula
  dsimp only at hHub ⊢
  have hWe0 :
      (FifoHubOut.ofQ (evalQFns qFifoHub.body hubIn.toQ)).regfifo_we.extractLsb' k.1 1 = 0#1 := by
    rw [hHub.1]; rcases fin4_cases_ds k with rfl | rfl | rfl | rfl <;> decide
  have hRe0 :
      (FifoHubOut.ofQ (evalQFns qFifoHub.body hubIn.toQ)).regfifo_re.extractLsb' k.1 1 = 0#1 := by
    rw [hHub.2]; rcases fin4_cases_ds k with rfl | rfl | rfl | rfl <;> decide
  let idleIn : RegFifoIn :=
    { reset := 0#1
    , wdata := (FifoHubOut.ofQ (evalQFns qFifoHub.body hubIn.toQ)).regfifo_wdata.getD 0#32 k.1
    , we := 0#1, re := 0#1 }
  have hInvN := qRegFifo_inv_preserved fifoSt idleIn hInv
  have hAbsN := (qRegFifo_absQueue_step fifoSt idleIn hInv rfl).2
  simp only [idleIn, BitVec.reduceEq, and_false, ↓reduceIte] at hAbsN
  refine ⟨hHub.1, hHub.2, ?_, ?_⟩
  · simpa only [hWe0, hRe0] using hInvN
  · simpa only [hWe0, hRe0] using hAbsN

private theorem bitvec4_ult_eq_decide (a b : BitVec 4) :
    a.ult b = decide (a.toNat < b.toNat) := rfl

/-- **FIFO Threshold Event Bits (`aggregated_events[31:24]`, `<= std3`):**
Composes `qRegFifo_event_thresholds` (S2) + `eventGlue_fifo_level_bits` (S8):
when all 4 FIFOs satisfy `RegFifoInv`, the 8 upper event bits `next.aggregated_events_hi[0..7]`
latched by `qEventGlue` agree bit-for-bit with exact `eq`/`lt`/`gt` comparisons between
`(absQueue fifos[m/2]).length` and the 8 configured 4-bit thresholds `t0..t7`! -/
theorem bio_fifo_threshold_events_exact
    (f0 f1 f2 f3 : RegFifoState) (fi0 fi1 fi2 fi3 : RegFifoIn)
    (hInv0 : RegFifoInv f0) (hInv1 : RegFifoInv f1)
    (hInv2 : RegFifoInv f2) (hInv3 : RegFifoInv f3)
    (evSt : EventGlueState) (evIn : EventGlueIn)
    (t0 t1 t2 t3 t4 t5 t6 t7 : BitVec 4)
    (hLvl : evIn.regfifo_level =
      .cons (RegFifoOut.ofQ (qRegFifo.stepFn f0.toQ fi0.toQ).2).level
      (.cons (RegFifoOut.ofQ (qRegFifo.stepFn f1.toQ fi1.toQ).2).level
      (.cons (RegFifoOut.ofQ (qRegFifo.stepFn f2.toQ fi2.toQ).2).level
      (.cons (RegFifoOut.ofQ (qRegFifo.stepFn f3.toQ fi3.toQ).2).level .nil))))
    (hThr : evIn.host_fifo_event_level =
      .cons t0 (.cons t1 (.cons t2 (.cons t3 (.cons t4 (.cons t5 (.cons t6 (.cons t7 .nil)))))))) :
    let next := EventGlueState.ofQ (qEventGlue.stepFn evSt.toQ evIn.toQ).1
    let absCmp (m : Nat) (q : List (BitVec 32)) (thr : BitVec 4) : Bool :=
      (evIn.host_fifo_event_eq_mask.getLsbD m && (q.length == thr.toNat)) ||
      (evIn.host_fifo_event_lt_mask.getLsbD m && decide (q.length < thr.toNat)) ||
      (evIn.host_fifo_event_gt_mask.getLsbD m && decide (thr.toNat < q.length))
    next.aggregated_events_hi.getLsbD 0 = absCmp 0 (absQueue f0) t0 ∧
    next.aggregated_events_hi.getLsbD 1 = absCmp 1 (absQueue f0) t1 ∧
    next.aggregated_events_hi.getLsbD 2 = absCmp 2 (absQueue f1) t2 ∧
    next.aggregated_events_hi.getLsbD 3 = absCmp 3 (absQueue f1) t3 ∧
    next.aggregated_events_hi.getLsbD 4 = absCmp 4 (absQueue f2) t4 ∧
    next.aggregated_events_hi.getLsbD 5 = absCmp 5 (absQueue f2) t5 ∧
    next.aggregated_events_hi.getLsbD 6 = absCmp 6 (absQueue f3) t6 ∧
    next.aggregated_events_hi.getLsbD 7 = absCmp 7 (absQueue f3) t7 := by
  have hEv := eventGlue_fifo_level_bits evSt evIn
    (RegFifoOut.ofQ (qRegFifo.stepFn f0.toQ fi0.toQ).2).level
    (RegFifoOut.ofQ (qRegFifo.stepFn f1.toQ fi1.toQ).2).level
    (RegFifoOut.ofQ (qRegFifo.stepFn f2.toQ fi2.toQ).2).level
    (RegFifoOut.ofQ (qRegFifo.stepFn f3.toQ fi3.toQ).2).level
    t0 t1 t2 t3 t4 t5 t6 t7 hLvl hThr
  have hConv (f : RegFifoState) (fi : RegFifoIn) (hi : RegFifoInv f) (m : Nat) (thr : BitVec 4) :
      let l := (RegFifoOut.ofQ (qRegFifo.stepFn f.toQ fi.toQ).2).level
      ((evIn.host_fifo_event_eq_mask.getLsbD m && (l == thr)) ||
       (evIn.host_fifo_event_lt_mask.getLsbD m && l.ult thr) ||
       (evIn.host_fifo_event_gt_mask.getLsbD m && thr.ult l)) =
      ((evIn.host_fifo_event_eq_mask.getLsbD m && ((absQueue f).length == thr.toNat)) ||
       (evIn.host_fifo_event_lt_mask.getLsbD m && decide ((absQueue f).length < thr.toNat)) ||
       (evIn.host_fifo_event_gt_mask.getLsbD m && decide (thr.toNat < (absQueue f).length))) := by
    have ht := qRegFifo_event_thresholds f fi hi
      (evIn.host_fifo_event_eq_mask.getLsbD m)
      (evIn.host_fifo_event_lt_mask.getLsbD m)
      (evIn.host_fifo_event_gt_mask.getLsbD m) thr
    dsimp only [fifoEventMatch] at ht
    simpa only [bitvec4_ult_eq_decide] using ht.2.2.2
  dsimp only at hEv ⊢
  rw [hEv.1, hEv.2.1, hEv.2.2.1, hEv.2.2.2.1, hEv.2.2.2.2.1, hEv.2.2.2.2.2.1,
      hEv.2.2.2.2.2.2.1, hEv.2.2.2.2.2.2.2]
  exact ⟨hConv f0 fi0 hInv0 0 t0, hConv f0 fi0 hInv0 1 t1,
         hConv f1 fi1 hInv1 2 t2, hConv f1 fi1 hInv1 3 t3,
         hConv f2 fi2 hInv2 4 t4, hConv f2 fi2 hInv2 5 t5,
         hConv f3 fi3 hInv3 6 t6, hConv f3 fi3 hInv3 7 t7⟩

/-! ## 2. Events & IRQ Silicon Quirk (`bio_bdma.sv:1067`, `<= std3`) -/

/-- **Per-Core Masked Event Visibility & Wait/Unblock Semantics (`<= std3`):**
Composes `qEventGlue` (`coreMaskedEvents_view`, S8) + `qPicoRegsBio` (`picoRegsBio_write_x27`,
`picoRegsBio_write_x28`, `picoRegsBio_write_x29`, `picoRegsBio_read1_x30`, S3):
1. Writing `mask` to `x27` updates `event_mask := mask` (without firing event set/clear strobes).
2. Writing `wdata` to `x28`/`x29` asserts `event_set_valid`/`event_clr_valid` with `wdata[23:0]`.
3. Reading `x30` (`raddr1 = 30#6, ren1 = 1#1`) wired to `qEventGlue`'s `aggregated_events`:
   - Returns `aggregated_events` (`aggregated_events_hi ++ event_aggregator.q`),
   - Asserts `stalling_for_event = 0#1` (unblocked) whenever `event_mask = 0#32` OR some bit
     selected in `event_mask` is active in `aggregated_events` (`coreMaskedEvents ≠ 0`),
   - Asserts `stalling_for_event = 1#1` (stalled) iff `event_mask ≠ 0#32` and
     `coreMaskedEvents event_mask aggregated_events = 0#32`! -/
theorem bio_core_masked_event_visibility
    (evSt : EventGlueState) (evIn : EventGlueIn)
    (regSt : PicoRegsBioState) (wrMaskIn rdEvIn : PicoRegsBioIn) (mask : BitVec 32)
    (hWrRst : wrMaskIn.reset_n = 1#1) (hWrEn : wrMaskIn.wen = 1#1)
    (hWrAddr : wrMaskIn.waddr = 27#6) (hWrData : wrMaskIn.wdata = mask)
    (hRdAddr : rdEvIn.raddr1 = 30#6) (hRdEn : rdEvIn.ren1 = 1#1)
    (hEvLink : rdEvIn.aggregated_events =
      (EventGlueOut.ofQ (qEventGlue.stepFn evSt.toQ evIn.toQ).2).aggregated_events) :
    let evOut := EventGlueOut.ofQ (qEventGlue.stepFn evSt.toQ evIn.toQ).2
    let regSt1 := PicoRegsBioState.ofQ (qPicoRegsBio.stepFn regSt.toQ wrMaskIn.toQ).1
    let rdOut := PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn regSt1.toQ rdEvIn.toQ).2
    regSt1.event_mask = mask ∧
    rdOut.rdata1 = evOut.aggregated_events ∧
    (∀ b : Nat, b < 32 →
      (coreMaskedEvents regSt1.event_mask rdOut.rdata1).getLsbD b =
        (mask.getLsbD b &&
          if b < 24 then evSt.event_aggregator.q.getLsbD b
          else evSt.aggregated_events_hi.getLsbD (b - 24))) ∧
    (rdOut.stalling_for_event = 1#1 ↔
      mask ≠ 0#32 ∧ coreMaskedEvents mask evOut.aggregated_events = 0#32) ∧
    (coreMaskedEvents mask evOut.aggregated_events ≠ 0#32 →
      rdOut.stalling_for_event = 0#1) := by
  have hW := picoRegsBio_write_x27 regSt wrMaskIn hWrRst hWrEn hWrAddr
  dsimp only at hW
  have hSt1 : PicoRegsBioState.ofQ (qPicoRegsBio.stepFn regSt.toQ wrMaskIn.toQ).1 =
      { regSt with event_mask := mask } := by rw [hW.1, hWrData]
  have hMask : (PicoRegsBioState.ofQ (qPicoRegsBio.stepFn regSt.toQ wrMaskIn.toQ).1).event_mask =
      mask := by rw [hSt1]
  have hR := picoRegsBio_read1_x30
    (PicoRegsBioState.ofQ (qPicoRegsBio.stepFn regSt.toQ wrMaskIn.toQ).1) rdEvIn hRdAddr
  dsimp only at hR
  have hStallEq :
      (PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn
        (PicoRegsBioState.ofQ (qPicoRegsBio.stepFn regSt.toQ wrMaskIn.toQ).1).toQ
        rdEvIn.toQ).2).stalling_for_event =
      BitVec.ofBool ((coreMaskedEvents mask
        (EventGlueOut.ofQ (qEventGlue.stepFn evSt.toQ evIn.toQ).2).aggregated_events == 0#32) &&
        (mask != 0#32)) := by
    rw [hR.2 hRdEn, hMask, hEvLink]; rfl
  have hView := coreMaskedEvents_view evSt evIn mask
  dsimp only at hView
  refine ⟨hMask, by rw [hR.1, hEvLink], ?_, ?_, ?_⟩
  · intro b hb
    rw [hMask, hR.1, hEvLink]
    exact hView.1 b hb
  · rw [hStallEq]
    constructor
    · intro h1
      let ev := (EventGlueOut.ofQ (qEventGlue.stepFn evSt.toQ evIn.toQ).2).aggregated_events
      have hb : ((coreMaskedEvents mask ev == 0#32) && (mask != 0#32)) = true := by
        cases h : ((coreMaskedEvents mask ev == 0#32) && (mask != 0#32))
        · rw [h] at h1; exact absurd h1 (by decide)
        · rfl
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hb
      exact ⟨hb.2, hb.1⟩
    · rintro ⟨hne, hzero⟩
      rw [hzero, bne_iff_ne.mpr hne]; rfl
  · intro hne
    rw [hStallEq]
    have hfalse : (coreMaskedEvents mask
        (EventGlueOut.ofQ (qEventGlue.stepFn evSt.toQ evIn.toQ).2).aggregated_events == 0#32) =
        false := beq_false_of_ne hne
    simp [hfalse]

/-- **Composed Silicon IRQ Semantics (`qBioMainSfrBank` + `qEventGlue` + `qIrqGlue`, `<= std3`):**
Wires `sfr_irqmask_0..3` & `sfr_irq_edge` from `qBioMainSfrBank` and `aggregated_events` from
`qEventGlue` into `qIrqGlue`, proving the exact per-channel IRQ next-state equation including the
silicon `bio_bdma.sv:1067` `irq_agg_q[0]` truncation across all 4 channels. -/
theorem bio_irq_silicon_spec
    (sfrSt : MainSfrState) (sfrIn : MainSfrIn)
    (evSt : EventGlueState) (evIn : EventGlueIn)
    (irqSt : IrqGlueState) :
    let sfrOut := MainSfrOut.ofQ (qBioMainSfrBank.stepFn sfrSt.toQ sfrIn.toQ).2
    let evOut := EventGlueOut.ofQ (qEventGlue.stepFn evSt.toQ evIn.toQ).2
    let irqIn : IrqGlueIn :=
      { reset_n           := 1#1
      , aggregated_events := evOut.aggregated_events
      , irqmask0          := sfrOut.irqmask.getD 0#32 0
      , irqmask1          := sfrOut.irqmask.getD 0#32 1
      , irqmask2          := sfrOut.irqmask.getD 0#32 2
      , irqmask3          := sfrOut.irqmask.getD 0#32 3
      , irq_edge          := sfrOut.irqEdge }
    let next := IrqGlueState.ofQ (qIrqGlue.stepFn irqSt.toQ irqIn.toQ).1
    let m0 := sfrSt.qdivIoIrq.irqmask.getD 0#32 0
    let m1 := sfrSt.qdivIoIrq.irqmask.getD 0#32 1
    let m2 := sfrSt.qdivIoIrq.irqmask.getD 0#32 2
    let m3 := sfrSt.qdivIoIrq.irqmask.getD 0#32 3
    let a0 := (m0 &&& evOut.aggregated_events) != 0#32
    let a1 := (m1 &&& evOut.aggregated_events) != 0#32
    let a2 := (m2 &&& evOut.aggregated_events) != 0#32
    let a3 := (m3 &&& evOut.aggregated_events) != 0#32
    let prev0 := irqSt.irq_agg_q.getLsbD 0
    let ed := sfrSt.qdivIoIrq.irqEdge
    next.irq_agg_q = BitVec.ofBool a0 ∧
    next.irq.getLsbD 0 = (if ed.getLsbD 0 then a0 && !prev0 else a0) ∧
    next.irq.getLsbD 1 = (if ed.getLsbD 1 then a1 && !prev0 else a1) ∧
    next.irq.getLsbD 2 = (if ed.getLsbD 2 then a2 && !prev0 else a2) ∧
    next.irq.getLsbD 3 = (if ed.getLsbD 3 then a3 && !prev0 else a3) := by
  dsimp only
  have hSfr :
      let o := MainSfrOut.ofQ (qBioMainSfrBank.stepFn sfrSt.toQ sfrIn.toQ).2
      o.irqmask.getD 0#32 0 = sfrSt.qdivIoIrq.irqmask.getD 0#32 0 ∧
      o.irqmask.getD 0#32 1 = sfrSt.qdivIoIrq.irqmask.getD 0#32 1 ∧
      o.irqmask.getD 0#32 2 = sfrSt.qdivIoIrq.irqmask.getD 0#32 2 ∧
      o.irqmask.getD 0#32 3 = sfrSt.qdivIoIrq.irqmask.getD 0#32 3 ∧
      o.irqEdge = sfrSt.qdivIoIrq.irqEdge := by
    dsimp only
    rw [qBioMainSfrBank_stepFn_eq, MainSfrOut.ofQ_toQ]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  dsimp only at hSfr
  rw [hSfr.1, hSfr.2.1, hSfr.2.2.1, hSfr.2.2.2.1, hSfr.2.2.2.2]
  exact qIrqGlue_step_spec irqSt _ rfl

/-- **Formal Silicon Bug Witness (`bio_bdma.sv:1067` `irq_agg_q[0]` truncation, `<= std3`):**
With `irqmask0 = 0x1`, `irqmask1 = 0x2`, `irq_edge = 0b0010` (channel 1 edge-triggered):
1. **Buggy suppression:** on cycle 0, `ev = 0x1` (`irq_agg[0] = 1, irq_agg[1] = 0`) latches
   `irq_agg_q = 1` and `irq[1] = 0`; on cycle 1, `ev = 0x3` causes `irq_agg[1]` to **rise `0 → 1`**
   while `irq_agg[0]` stays `1` — yet **`irq[1]` stays `0`** (suppressed) because `bio_bdma.sv:1067`
   masks `irq_agg[1]` with `~irq_agg_q[0]`!
2. **Contrast (when channel 0 is inactive):** starting from `ev = 0x0` (`irq_agg_q = 0`) and
   raising `ev = 0x3` (`irq_agg[1]` rises `0 → 1`), **`irq[1]` fires (`true`)**! -/
theorem bio_irq_silicon_bug_ch1_suppressed_witness :
    let mkIn (ev : BitVec 32) : IrqGlueIn :=
      { reset_n := 1#1, aggregated_events := ev,
        irqmask0 := 0x1#32, irqmask1 := 0x2#32, irqmask2 := 0#32, irqmask3 := 0#32,
        irq_edge := 0b0010#4 }
    let st0 : IrqGlueState := { irq_agg_q := 0#1, irq := 0#4 }
    -- Trace A: ch0 active on cycle 0 (0x1), then ch1 rises 0 → 1 on cycle 1 (0x3)
    let stA1 := IrqGlueState.ofQ (qIrqGlue.stepFn st0.toQ (mkIn 0x1#32).toQ).1
    let stA2 := IrqGlueState.ofQ (qIrqGlue.stepFn stA1.toQ (mkIn 0x3#32).toQ).1
    -- Trace B: ch0 inactive on cycle 0 (0x0), then ch1 rises 0 → 1 on cycle 1 (0x3)
    let stB1 := IrqGlueState.ofQ (qIrqGlue.stepFn st0.toQ (mkIn 0x0#32).toQ).1
    let stB2 := IrqGlueState.ofQ (qIrqGlue.stepFn stB1.toQ (mkIn 0x3#32).toQ).1
    stA1.irq_agg_q = 1#1 ∧ stA1.irq.getLsbD 1 = false ∧
    stA2.irq.getLsbD 1 = false ∧
    stB1.irq_agg_q = 0#1 ∧
    stB2.irq.getLsbD 1 = true := by
  decide

/-! ## 3. Quantum Timing: Exact Period-`N` Internal Divider & External GPIO Edge (`<= std3`) -/

/-- **Internal `pio_divider` Period-`N` Quantum Wake-Up (`<= std3`):**
Composes `qPioDivider_exact_period_int_ge2` (S2) + `qPicoRegsBio` (`x20`, S3) + `qPerCoreGlue`
(`perCoreGlue_quantum_resumes_on_first_tick`, `perCoreGlue_quantum_holds_without_tick`, S8):
For any integer divisor `di` with `N = di.toNat ≥ 2` (`div_frac = 0#8`, `use_extclk_aclk = 0#1`)
starting from `pioDividerResetState`, whenever core `j` is enabled (`en_sync = 1`, `quantum = 0`),
accessing `x20` (`raddr1 = 20#6` or `raddr2 = 20#6`, so `qPicoRegsBio` drives `quanta_halt = 1#1`):
1. For every divider cycle `k ≥ 2`, `penable(k) = 1#1` iff `k % N = 1` (exact period `N`).
2. On every non-tick cycle `k ≥ 2` with `k % N ≠ 1`, feeding `penable(k)` into `qPerCoreGlue`
   leaves `quantum' = 0#1` and keeps the core stalled (`stall = 1#1`).
3. On every tick cycle `k ≥ 2` with `k % N = 1` (with `cmatpg = 0#1`, `reset_n = 1#1`, `en_sync`
   preserved, and no FIFO/event stall on the next cycle), the core is stalled on cycle `k`
   (`stall = 1#1, core_clk_en = 0#1`) and resumes immediately on cycle `k + 1`
   (`quantum' = 1#1, stall' = 0#1, core_clk_en' = 1#1`)! -/
theorem bio_quantum_internal_divider_period_wakeup
    (di : BitVec 16) (hGe : 2 ≤ di.toNat)
    (regSt : PicoRegsBioState) (regIn : PicoRegsBioIn)
    (hX20 : regIn.raddr1 = 20#6 ∨ regIn.raddr2 = 20#6)
    (gSt : PerCoreGlueState) (gIn0 gIn1 : PerCoreGlueIn)
    (hEn0 : gSt.en_sync = 1#1) (hQ0 : gSt.quantum = 0#1)
    (hUseDiv : gIn0.use_extclk_aclk = 0#1)
    (hCm0 : gIn0.cmatpg = 0#1) (hRst0 : gIn0.reset_n = 1#1)
    (hKeepEn : gIn0.ctl_action_sync = 0#1 ∨ gIn0.en = 1#1)
    (hFrd1 : (gIn1.mach_regfifo_rd &&& ~~~gIn1.regfifo_readable) = 0#4)
    (hFwr1 : (gIn1.mach_regfifo_wr &&& ~~~gIn1.regfifo_writable) = 0#4)
    (hEv1 : gIn1.stalling_for_event = 0#1) (hCm1 : gIn1.cmatpg = 0#1) :
    let qh := (PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn regSt.toQ regIn.toQ).2).quanta_halt
    let penAt (k : Nat) :=
      (PioDividerOut.ofQ (qPioDivider.outAt pioDividerResetState.toQ
        (constDivInputs di 0#8) k)).penable
    qh = 1#1 ∧
    (∀ k, 2 ≤ k → penAt k = BitVec.ofBool (k % di.toNat == 1)) ∧
    (∀ k, 2 ≤ k → penAt (k + di.toNat) = penAt k) ∧
    (∀ k, 2 ≤ k → k % di.toNat ≠ 1 →
      let i0 : PerCoreGlueIn := { gIn0 with quanta_halt := qh, penable := penAt k }
      let i1 : PerCoreGlueIn := { gIn1 with quanta_halt := qh }
      let r0 := qPerCoreGlue.stepFn gSt.toQ i0.toQ
      let st1 := PerCoreGlueState.ofQ r0.1
      let out1 := PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn r0.1 i1.toQ).2
      st1.quantum = 0#1 ∧ out1.stall = 1#1) ∧
    (∀ k, 2 ≤ k → k % di.toNat = 1 →
      let i0 : PerCoreGlueIn := { gIn0 with quanta_halt := qh, penable := penAt k }
      let i1 : PerCoreGlueIn := { gIn1 with quanta_halt := qh }
      let r0 := qPerCoreGlue.stepFn gSt.toQ i0.toQ
      let st1 := PerCoreGlueState.ofQ r0.1
      let out0 := PerCoreGlueOut.ofQ r0.2
      let out1 := PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn r0.1 i1.toQ).2
      out0.stall = 1#1 ∧ out0.core_clk_en = 0#1 ∧
      st1.quantum = 1#1 ∧ out1.stall = 0#1 ∧ out1.core_clk_en = 1#1) := by
  have hQh : (PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn regSt.toQ regIn.toQ).2).quanta_halt = 1#1 :=
    picoRegsBio_quanta_halt_of_read_x20 regSt regIn hX20
  have hDiv := qPioDivider_exact_period_int_ge2 di hGe
  dsimp only at hDiv ⊢
  refine ⟨hQh, hDiv.2.2.1, hDiv.2.2.2, ?_, ?_⟩
  · intro k hk hne
    have hPen0 : (PioDividerOut.ofQ
        (qPioDivider.outAt pioDividerResetState.toQ (constDivInputs di 0#8) k)).penable = 0#1 := by
      rw [hDiv.2.2.1 k hk, beq_false_of_ne hne]; rfl
    have hNoTick : ¬ quantumSourceTicks gSt
        { gIn0 with
            quanta_halt :=
              (PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn regSt.toQ regIn.toQ).2).quanta_halt
          , penable := (PioDividerOut.ofQ (qPioDivider.outAt pioDividerResetState.toQ
              (constDivInputs di 0#8) k)).penable } := by
      rintro (⟨_, hp⟩ | ⟨hu, _, _⟩)
      · dsimp only at hp; rw [hPen0] at hp; exact absurd hp (by decide)
      · dsimp only at hu; rw [hUseDiv] at hu; exact absurd hu (by decide)
    exact perCoreGlue_quantum_holds_without_tick gSt _ _ hNoTick hQh
  · intro k hk heq
    have hPen1 : (PioDividerOut.ofQ
        (qPioDivider.outAt pioDividerResetState.toQ (constDivInputs di 0#8) k)).penable = 1#1 := by
      rw [hDiv.2.2.1 k hk, heq]; rfl
    have hTick : quantumSourceTicks gSt
        { gIn0 with
            quanta_halt :=
              (PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn regSt.toQ regIn.toQ).2).quanta_halt
          , penable := (PioDividerOut.ofQ (qPioDivider.outAt pioDividerResetState.toQ
              (constDivInputs di 0#8) k)).penable } :=
      Or.inl ⟨hUseDiv, hPen1⟩
    exact perCoreGlue_quantum_resumes_on_first_tick gSt _ _
      hEn0 hQ0 hQh hCm0 hRst0 hKeepEn hTick hFrd1 hFwr1 hEv1 hCm1

/-- **External GPIO Clock Rising-Edge Quantum Wake-Up (`<= std3`):**
Composes `qPicoRegsBio` (`x20`, S3) + `qGpioGlue` (`gpio_in_sync1`, S8) + `qPerCoreGlue` (S8):
with `use_extclk_aclk = 1#1` and pin `pin = gIn0.extclk_gpio_aclk`, a core stalled on `x20`
resumes immediately on the first rising edge of `gpio_in_sync1[pin]` (`extclk_selected_q = 0` →
`gpio_in_sync1[pin] = 1`), and remains stalled if `gpio_in_sync1[pin]` is `0` or was already `1`. -/
theorem bio_quantum_extclk_rising_edge_wakeup
    (regSt : PicoRegsBioState) (regIn : PicoRegsBioIn)
    (hX20 : regIn.raddr1 = 20#6 ∨ regIn.raddr2 = 20#6)
    (gpSt : GpioGlueState) (gpIn : GpioGlueIn)
    (gSt : PerCoreGlueState) (gIn0 gIn1 : PerCoreGlueIn)
    (hEn0 : gSt.en_sync = 1#1) (hQ0 : gSt.quantum = 0#1)
    (hUseExt : gIn0.use_extclk_aclk = 1#1)
    (hCm0 : gIn0.cmatpg = 0#1) (hRst0 : gIn0.reset_n = 1#1)
    (hKeepEn : gIn0.ctl_action_sync = 0#1 ∨ gIn0.en = 1#1)
    (hFrd1 : (gIn1.mach_regfifo_rd &&& ~~~gIn1.regfifo_readable) = 0#4)
    (hFwr1 : (gIn1.mach_regfifo_wr &&& ~~~gIn1.regfifo_writable) = 0#4)
    (hEv1 : gIn1.stalling_for_event = 0#1) (hCm1 : gIn1.cmatpg = 0#1) :
    let qh := (PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn regSt.toQ regIn.toQ).2).quanta_halt
    let gpOut := GpioGlueOut.ofQ (qGpioGlue.stepFn gpSt.toQ gpIn.toQ).2
    let i0 : PerCoreGlueIn :=
      { gIn0 with quanta_halt := qh, gpio_in_sync1 := gpOut.gpio_in_sync1 }
    let i1 : PerCoreGlueIn := { gIn1 with quanta_halt := qh }
    let r0 := qPerCoreGlue.stepFn gSt.toQ i0.toQ
    let st1 := PerCoreGlueState.ofQ r0.1
    let out0 := PerCoreGlueOut.ofQ r0.2
    let out1 := PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn r0.1 i1.toQ).2
    (gpSt.gpio_in_sync1.getLsbD gIn0.extclk_gpio_aclk.toNat = true →
     gSt.extclk_selected_q = 0#1 →
     out0.stall = 1#1 ∧ out0.core_clk_en = 0#1 ∧
     st1.quantum = 1#1 ∧ out1.stall = 0#1 ∧ out1.core_clk_en = 1#1) ∧
    ((gpSt.gpio_in_sync1.getLsbD gIn0.extclk_gpio_aclk.toNat = false ∨
      gSt.extclk_selected_q = 1#1) →
     st1.quantum = 0#1 ∧ out1.stall = 1#1) := by
  have hQh : (PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn regSt.toQ regIn.toQ).2).quanta_halt = 1#1 :=
    picoRegsBio_quanta_halt_of_read_x20 regSt regIn hX20
  have hGpSync : (GpioGlueOut.ofQ (qGpioGlue.stepFn gpSt.toQ gpIn.toQ).2).gpio_in_sync1 =
      gpSt.gpio_in_sync1 := rfl
  dsimp only
  rw [hGpSync]
  refine ⟨?_, ?_⟩
  · intro hPin hPrev
    exact perCoreGlue_quantum_resumes_on_first_tick gSt _ _
      hEn0 hQ0 hQh hCm0 hRst0 hKeepEn (Or.inr ⟨hUseExt, hPin, hPrev⟩)
      hFrd1 hFwr1 hEv1 hCm1
  · intro hNoEdge
    have hNoTick : ¬ quantumSourceTicks gSt
        { gIn0 with
            quanta_halt := (PicoRegsBioOut.ofQ
              (qPicoRegsBio.stepFn regSt.toQ regIn.toQ).2).quanta_halt
          , gpio_in_sync1 := gpSt.gpio_in_sync1 } := by
      rintro (⟨hu, _⟩ | ⟨_, hPin, hPrev⟩)
      · dsimp only at hu; rw [hUseExt] at hu; exact absurd hu (by decide)
      · rcases hNoEdge with hF | h1
        · dsimp only at hPin; rw [hF] at hPin; exact absurd hPin (by decide)
        · rw [h1] at hPrev; exact absurd hPrev (by decide)
    exact perCoreGlue_quantum_holds_without_tick gSt _ _ hNoTick hQh

/-! ## 4. GPIO Multi-Core Masked Control, Polarity Inversion & `scc_ff` Tie-Hold (`<= std3`) -/

/-- Wire 4 cores' `PicoRegsBioOut` outputs + `MainSfrOut` inversion/bypass config into a
`GpioGlueIn` input bundle (`bio_bdma.sv:866-964`). -/
@[expose] def mkGpioGlueInFromCores
    (sfrOut : MainSfrOut) (reset_n : BitVec 1) (bio_gpio_pi : BitVec 32)
    (penable : BitVec 4) (c0 c1 c2 c3 : PicoRegsBioOut) : GpioGlueIn :=
  let v4 (f : PicoRegsBioOut → BitVec 32) :=
    QVec.cons (f c0) (.cons (f c1) (.cons (f c2) (.cons (f c3) .nil)))
  let p4 (f : PicoRegsBioOut → BitVec 1) := f c3 ++ f c2 ++ f c1 ++ f c0
  { reset_n, bio_gpio_pi, penable
  , out_invert := sfrOut.outInvert, oe_invert := sfrOut.oeInvert, in_invert := sfrOut.inInvert
  , sync_bypass := sfrOut.syncBypass, snap_output_to_quantum := sfrOut.snapOutputToQuantum
  , snap_output_to_which := sfrOut.snapOutputToWhich
  , snap_input_to_quantum := sfrOut.snapInputToQuantum
  , snap_input_to_which := sfrOut.snapInputToWhich
  , gpio_set := v4 (·.gpio_set), gpio_clr := v4 (·.gpio_clr)
  , gpdir_set := v4 (·.gpdir_set), gpdir_clr := v4 (·.gpdir_clr)
  , gpio_set_valid := p4 (·.gpio_set_valid), gpio_clr_valid := p4 (·.gpio_clr_valid)
  , gpdir_set_valid := p4 (·.gpdir_set_valid), gpdir_clr_valid := p4 (·.gpdir_clr_valid) }

private theorem bv4_pack_bits (b0 b1 b2 b3 : BitVec 1) :
    let v : BitVec 4 := b3 ++ b2 ++ b1 ++ b0
    v.getLsbD 0 = (b0 == 1#1) ∧ v.getLsbD 1 = (b1 == 1#1) ∧
    v.getLsbD 2 = (b2 == 1#1) ∧ v.getLsbD 3 = (b3 == 1#1) := by
  revert b0 b1 b2 b3; decide

private theorem gpioAgg4_only0_false (v : BitVec 4) (v0 v1 v2 v3 : BitVec 1)
    (hv : v = v3 ++ v2 ++ v1 ++ v0) (x0 x1 x2 x3 : BitVec 32)
    (g : Nat) (h1 : v1 = 0#1) (h2 : v2 = 0#1) (h3 : v3 = 0#1)
    (hx : v0 = 0#1 ∨ x0.getLsbD g = false) :
    (gpioAgg4Spec v x0 x1 x2 x3).getLsbD g = false := by
  subst hv
  have hp := bv4_pack_bits v0 v1 v2 v3
  dsimp only [gpioAgg4Spec]
  rw [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, h1, h2, h3]
  rcases hx with rfl | h0
  · simp [BitVec.getLsbD_zero]
  · cases (v0 == 1#1) <;> simp [h0, BitVec.getLsbD_zero]

private theorem gpioAgg4_bit0_true (v : BitVec 4) (v0 v1 v2 v3 : BitVec 1)
    (hv : v = v3 ++ v2 ++ v1 ++ v0) (x0 x1 x2 x3 : BitVec 32)
    (g : Nat) (hv0 : v0 = 1#1) (hx : x0.getLsbD g = true) :
    (gpioAgg4Spec v x0 x1 x2 x3).getLsbD g = true := by
  subst hv
  have hp := bv4_pack_bits v0 v1 v2 v3
  dsimp only [gpioAgg4Spec]
  rw [hp.1, hv0]
  simp only [beq_self_eq_true, ↓reduceIte, BitVec.getLsbD_or, hx, Bool.true_or]

private theorem gpioAgg4_bit1_true (v : BitVec 4) (v0 v1 v2 v3 : BitVec 1)
    (hv : v = v3 ++ v2 ++ v1 ++ v0) (x0 x1 x2 x3 : BitVec 32)
    (g : Nat) (hv1 : v1 = 1#1) (hx : x1.getLsbD g = true) :
    (gpioAgg4Spec v x0 x1 x2 x3).getLsbD g = true := by
  subst hv
  have hp := bv4_pack_bits v0 v1 v2 v3
  dsimp only [gpioAgg4Spec]
  rw [hp.2.1, hv1]
  simp only [beq_self_eq_true, ↓reduceIte, BitVec.getLsbD_or, hx, Bool.or_true, Bool.true_or]

/-- **GPIO Multi-Core Mask Isolation & Top-Level Pad Polarity Inversion (`<= std3`):**
Composes `qPicoRegsBio` (`x22`/`x23`/`x24`/`x25`, S3) + `qGpioGlue` (`gpioGlue_step_agg_bit`,
`gpioGlue_pin_output_enable_step`, S8) + `qBioMainSfrBank` (`sfr_io_o_inv`, `sfr_io_oe_inv`,
`sfr_config`, S5):
1. **Mask isolation:** When core `0` writes ANY of `x22`/`x23`/`x24`/`x25` while cores `1..3` are
   idle (`wen = 0#1`), if `gpio_mask[g] = false` then both `gpio_aggregator[g]` and
   `gpdir_aggregator[g]` are completely unchanged!
2. **Active masked drive + pad polarity inversion:** Writing `x22` with `gpio_mask[g] = 1,
   wdata[g] = 1` sets `gpio_aggregator[g] = true` and (with `snap_output_to_quantum = 0#1`) drives
   `bio_gpio_po[g] = !sfr_io_o_inv[g]`; `x24` drives `bio_gpio_oe[g] = !sfr_io_oe_inv[g]`. -/
theorem bio_gpio_mask_isolation_and_polarity
    (sfrSt : MainSfrState) (sfrIn : MainSfrIn)
    (r0 r1 r2 r3 : PicoRegsBioState) (ri0 ri1 ri2 ri3 : PicoRegsBioIn)
    (gpSt : GpioGlueState) (pi0 pi1 pi2 : BitVec 32) (pen0 pen1 pen2 : BitVec 4)
    (g : Nat) (hg : g < 32)
    (hIdle1 : ri1.wen = 0#1) (hIdle2 : ri2.wen = 0#1) (hIdle3 : ri3.wen = 0#1)
    (hRst1 : ri1.reset_n = 1#1) (hRst2 : ri2.reset_n = 1#1) (hRst3 : ri3.reset_n = 1#1)
    (hNoSnap : sfrSt.coreFifo.config.extractLsb' 2 1 = 0#1) :
    let sfrOut := MainSfrOut.ofQ (qBioMainSfrBank.stepFn sfrSt.toQ sfrIn.toQ).2
    let c0 := PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn r0.toQ ri0.toQ).2
    let c1 := PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn r1.toQ ri1.toQ).2
    let c2 := PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn r2.toQ ri2.toQ).2
    let c3 := PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn r3.toQ ri3.toQ).2
    let gpIn0 := mkGpioGlueInFromCores sfrOut 1#1 pi0 pen0 c0 c1 c2 c3
    let gpSt1 := GpioGlueState.ofQ (qGpioGlue.stepFn gpSt.toQ gpIn0.toQ).1
    let gpIn1 := mkGpioGlueInFromCores sfrOut 1#1 pi1 pen1 c1 c1 c2 c3
    let gpSt2 := GpioGlueState.ofQ (qGpioGlue.stepFn gpSt1.toQ gpIn1.toQ).1
    let gpIn2 := mkGpioGlueInFromCores sfrOut 1#1 pi2 pen2 c1 c1 c2 c3
    let gpOut2 := GpioGlueOut.ofQ (qGpioGlue.stepFn gpSt2.toQ gpIn2.toQ).2
    (r0.gpio_mask.getLsbD g = false →
      gpSt1.gpio_aggregator.q.getLsbD g = gpSt.gpio_aggregator.q.getLsbD g ∧
      gpSt1.gpdir_aggregator.q.getLsbD g = gpSt.gpdir_aggregator.q.getLsbD g) ∧
    (ri0.reset_n = 1#1 → ri0.wen = 1#1 → ri0.waddr = 22#6 →
     r0.gpio_mask.getLsbD g = true → ri0.wdata.getLsbD g = true →
      gpSt1.gpio_aggregator.q.getLsbD g = true ∧
      gpOut2.bio_gpio_po.getLsbD g = !(sfrSt.qdivIoIrq.ioOInv.getLsbD g)) ∧
    (ri0.reset_n = 1#1 → ri0.wen = 1#1 → ri0.waddr = 24#6 →
     r0.gpio_mask.getLsbD g = true → ri0.wdata.getLsbD g = true →
      gpSt1.gpdir_aggregator.q.getLsbD g = true ∧
      gpOut2.bio_gpio_oe.getLsbD g = !(sfrSt.qdivIoIrq.ioOeInv.getLsbD g)) := by
  have hSfrFields :
      let o := MainSfrOut.ofQ (qBioMainSfrBank.stepFn sfrSt.toQ sfrIn.toQ).2
      o.outInvert = sfrSt.qdivIoIrq.ioOInv ∧
      o.oeInvert = sfrSt.qdivIoIrq.ioOeInv ∧
      o.snapOutputToQuantum = 0#1 := by
    dsimp only; rw [qBioMainSfrBank_stepFn_eq, MainSfrOut.ofQ_toQ]; exact ⟨rfl, rfl, hNoSnap⟩
  have hc1 := picoRegsBio_write_disabled r1 ri1 hRst1 hIdle1
  have hc2 := picoRegsBio_write_disabled r2 ri2 hRst2 hIdle2
  have hc3 := picoRegsBio_write_disabled r3 ri3 hRst3 hIdle3
  dsimp only at hc1 hc2 hc3 hSfrFields ⊢
  let sfrOut := MainSfrOut.ofQ (qBioMainSfrBank.stepFn sfrSt.toQ sfrIn.toQ).2
  let c0 := PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn r0.toQ ri0.toQ).2
  let c1 := PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn r1.toQ ri1.toQ).2
  let c2 := PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn r2.toQ ri2.toQ).2
  let c3 := PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn r3.toQ ri3.toQ).2
  let gpIn0 := mkGpioGlueInFromCores sfrOut 1#1 pi0 pen0 c0 c1 c2 c3
  have hStep0 := gpioGlue_step_agg_bit gpSt gpIn0 rfl
    c0.gpio_set c1.gpio_set c2.gpio_set c3.gpio_set
    c0.gpio_clr c1.gpio_clr c2.gpio_clr c3.gpio_clr
    c0.gpdir_set c1.gpdir_set c2.gpdir_set c3.gpdir_set
    c0.gpdir_clr c1.gpdir_clr c2.gpdir_clr c3.gpdir_clr
    rfl rfl rfl rfl g hg
  have hc0Out : c0 = picoRegsBioEvalOut r0 ri0 := qPicoRegsBio_stepFn_out r0 ri0
  have hPin1 := gpioGlue_pin_output_enable_step
    (GpioGlueState.ofQ (qGpioGlue.stepFn gpSt.toQ gpIn0.toQ).1)
    (mkGpioGlueInFromCores sfrOut 1#1 pi1 pen1 c1 c1 c2 c3)
  have hPin2 := gpioGlue_pin_output_enable_step
    (GpioGlueState.ofQ (qGpioGlue.stepFn
      (GpioGlueState.ofQ (qGpioGlue.stepFn gpSt.toQ gpIn0.toQ).1).toQ
      (mkGpioGlueInFromCores sfrOut 1#1 pi1 pen1 c1 c1 c2 c3).toQ).1)
    (mkGpioGlueInFromCores sfrOut 1#1 pi2 pen2 c1 c1 c2 c3)
  have hLat := hPin1.2.2.1 hSfrFields.2.2
  refine ⟨?_, ?_, ?_⟩
  · intro hMask0
    have hM : ∀ x : BitVec 32, (r0.gpio_mask &&& x).getLsbD g = false := fun x => by
      simp [BitVec.getLsbD_and, hMask0]
    have hgS := gpioAgg4_only0_false gpIn0.gpio_set_valid
      c0.gpio_set_valid c1.gpio_set_valid c2.gpio_set_valid c3.gpio_set_valid rfl
      c0.gpio_set c1.gpio_set c2.gpio_set c3.gpio_set g
      hc1.2.2.1 hc2.2.2.1 hc3.2.2.1 (Or.inr (by rw [hc0Out]; exact hM _))
    have hgC := gpioAgg4_only0_false gpIn0.gpio_clr_valid
      c0.gpio_clr_valid c1.gpio_clr_valid c2.gpio_clr_valid c3.gpio_clr_valid rfl
      c0.gpio_clr c1.gpio_clr c2.gpio_clr c3.gpio_clr g
      hc1.2.2.2.1 hc2.2.2.2.1 hc3.2.2.2.1 (Or.inr (by rw [hc0Out]; exact hM _))
    have hdS := gpioAgg4_only0_false gpIn0.gpdir_set_valid
      c0.gpdir_set_valid c1.gpdir_set_valid c2.gpdir_set_valid c3.gpdir_set_valid rfl
      c0.gpdir_set c1.gpdir_set c2.gpdir_set c3.gpdir_set g
      hc1.2.2.2.2.1 hc2.2.2.2.2.1 hc3.2.2.2.2.1 (Or.inr (by rw [hc0Out]; exact hM _))
    have hdC := gpioAgg4_only0_false gpIn0.gpdir_clr_valid
      c0.gpdir_clr_valid c1.gpdir_clr_valid c2.gpdir_clr_valid c3.gpdir_clr_valid rfl
      c0.gpdir_clr c1.gpdir_clr c2.gpdir_clr c3.gpdir_clr g
      hc1.2.2.2.2.2.1 hc2.2.2.2.2.2.1 hc3.2.2.2.2.2.1 (Or.inr (by rw [hc0Out]; exact hM _))
    exact ⟨by rw [hStep0.1, hgS, hgC]; rfl, by rw [hStep0.2, hdS, hdC]; rfl⟩
  · intro hr0 hw0 hwa0 hM0 hD0
    have h22 := picoRegsBio_write_x22 r0 ri0 hr0 hw0 hwa0; dsimp only at h22
    have hgS := gpioAgg4_bit0_true gpIn0.gpio_set_valid
      c0.gpio_set_valid c1.gpio_set_valid c2.gpio_set_valid c3.gpio_set_valid rfl
      c0.gpio_set c1.gpio_set c2.gpio_set c3.gpio_set g h22.2.1
      (by rw [h22.2.2.2.1, BitVec.getLsbD_and, hM0, hD0]; rfl)
    have hgC := gpioAgg4_only0_false gpIn0.gpio_clr_valid
      c0.gpio_clr_valid c1.gpio_clr_valid c2.gpio_clr_valid c3.gpio_clr_valid rfl
      c0.gpio_clr c1.gpio_clr c2.gpio_clr c3.gpio_clr g
      hc1.2.2.2.1 hc2.2.2.2.1 hc3.2.2.2.1 (Or.inl h22.2.2.1)
    have hAgg1 :
        (GpioGlueState.ofQ (qGpioGlue.stepFn gpSt.toQ gpIn0.toQ).1).gpio_aggregator.q.getLsbD g =
        true := by rw [hStep0.1, hgS, hgC]; rfl
    refine ⟨hAgg1, ?_⟩
    have hInv : (mkGpioGlueInFromCores sfrOut 1#1 pi2 pen2 c1 c1 c2 c3).out_invert =
        sfrSt.qdivIoIrq.ioOInv := hSfrFields.1
    rw [hPin2.1, hLat.1, BitVec.getLsbD_xor, hAgg1, hInv]; simp
  · intro hr0 hw0 hwa0 hM0 hD0
    have h24 := picoRegsBio_write_x24 r0 ri0 hr0 hw0 hwa0; dsimp only at h24
    have hdS := gpioAgg4_bit0_true gpIn0.gpdir_set_valid
      c0.gpdir_set_valid c1.gpdir_set_valid c2.gpdir_set_valid c3.gpdir_set_valid rfl
      c0.gpdir_set c1.gpdir_set c2.gpdir_set c3.gpdir_set g h24.2.1
      (by rw [h24.2.2.2.1, BitVec.getLsbD_and, hM0, hD0]; rfl)
    have hdC := gpioAgg4_only0_false gpIn0.gpdir_clr_valid
      c0.gpdir_clr_valid c1.gpdir_clr_valid c2.gpdir_clr_valid c3.gpdir_clr_valid rfl
      c0.gpdir_clr c1.gpdir_clr c2.gpdir_clr c3.gpdir_clr g
      hc1.2.2.2.2.2.1 hc2.2.2.2.2.2.1 hc3.2.2.2.2.2.1 (Or.inl h24.2.2.1)
    have hAgg1 :
        (GpioGlueState.ofQ (qGpioGlue.stepFn gpSt.toQ gpIn0.toQ).1).gpdir_aggregator.q.getLsbD g =
        true := by rw [hStep0.2, hdS, hdC]; rfl
    refine ⟨hAgg1, ?_⟩
    have hInv : (mkGpioGlueInFromCores sfrOut 1#1 pi2 pen2 c1 c1 c2 c3).oe_invert =
        sfrSt.qdivIoIrq.ioOeInv := hSfrFields.2.1
    rw [hPin2.2.1, hLat.2, BitVec.getLsbD_xor, hAgg1, hInv]; simp

/-- **Multi-Core Simultaneous Set & Clear Holds on Tie (`scc_ff`, `<= std3`):**
Composes `qPicoRegsBio` (`x22`–`x25`) + `qGpioGlue` (`gpioGlue_same_cycle_conflict_holds`,
`gpioGlue_step_agg_bit`):
1. If core `0` sets pin `g` via `x22` (`gpio_mask0[g] = 1, wdata0[g] = 1`) while core `1`
   simultaneously clears pin `g` via `x23` (`gpio_mask1[g] = 1, wdata1[g] = 0` — matching the
   silicon `gpio_clr = gpio_mask & ~wdata` encoding!), `gpio_aggregator.q[g]` **holds**.
2. If core `0` sets pin `g` OE via `x24` while core `1` simultaneously clears pin `g` OE via `x25`,
   `gpdir_aggregator.q[g]` **holds**. -/
theorem bio_gpio_multicore_simultaneous_set_clr_holds
    (sfrOut : MainSfrOut) (pi : BitVec 32) (pen : BitVec 4)
    (r0 r1 r2 r3 : PicoRegsBioState) (ri0 ri1 ri2 ri3 : PicoRegsBioIn)
    (gpSt : GpioGlueState) (g : Nat) (hg : g < 32)
    (hRst0 : ri0.reset_n = 1#1) (hRst1 : ri1.reset_n = 1#1)
    (hWen0 : ri0.wen = 1#1) (hWen1 : ri1.wen = 1#1)
    (hM0 : r0.gpio_mask.getLsbD g = true) (hM1 : r1.gpio_mask.getLsbD g = true) :
    let c0 := PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn r0.toQ ri0.toQ).2
    let c1 := PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn r1.toQ ri1.toQ).2
    let c2 := PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn r2.toQ ri2.toQ).2
    let c3 := PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn r3.toQ ri3.toQ).2
    let gpIn := mkGpioGlueInFromCores sfrOut 1#1 pi pen c0 c1 c2 c3
    let next := GpioGlueState.ofQ (qGpioGlue.stepFn gpSt.toQ gpIn.toQ).1
    (ri0.waddr = 22#6 → ri1.waddr = 23#6 →
     ri0.wdata.getLsbD g = true → ri1.wdata.getLsbD g = false →
     next.gpio_aggregator.q.getLsbD g = gpSt.gpio_aggregator.q.getLsbD g) ∧
    (ri0.waddr = 24#6 → ri1.waddr = 25#6 →
     ri0.wdata.getLsbD g = true → ri1.wdata.getLsbD g = true →
     next.gpdir_aggregator.q.getLsbD g = gpSt.gpdir_aggregator.q.getLsbD g) := by
  let c0 := PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn r0.toQ ri0.toQ).2
  let c1 := PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn r1.toQ ri1.toQ).2
  let c2 := PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn r2.toQ ri2.toQ).2
  let c3 := PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn r3.toQ ri3.toQ).2
  let gpIn := mkGpioGlueInFromCores sfrOut 1#1 pi pen c0 c1 c2 c3
  refine ⟨?_, ?_⟩
  · intro ha0 ha1 hd0 hd1
    have h22 := picoRegsBio_write_x22 r0 ri0 hRst0 hWen0 ha0; dsimp only at h22
    have h23 := picoRegsBio_write_x23 r1 ri1 hRst1 hWen1 ha1; dsimp only at h23
    have hSet := gpioAgg4_bit0_true gpIn.gpio_set_valid
      c0.gpio_set_valid c1.gpio_set_valid c2.gpio_set_valid c3.gpio_set_valid rfl
      c0.gpio_set c1.gpio_set c2.gpio_set c3.gpio_set g h22.2.1
      (by rw [h22.2.2.2.1, BitVec.getLsbD_and, hM0, hd0]; rfl)
    have hClr := gpioAgg4_bit1_true gpIn.gpio_clr_valid
      c0.gpio_clr_valid c1.gpio_clr_valid c2.gpio_clr_valid c3.gpio_clr_valid rfl
      c0.gpio_clr c1.gpio_clr c2.gpio_clr c3.gpio_clr g h23.2.2.1
      (by rw [h23.2.2.2.1, BitVec.getLsbD_and, BitVec.getLsbD_not, hM1, hd1]; simp [hg])
    exact gpioGlue_same_cycle_conflict_holds gpSt gpIn rfl
      c0.gpio_set c1.gpio_set c2.gpio_set c3.gpio_set
      c0.gpio_clr c1.gpio_clr c2.gpio_clr c3.gpio_clr
      c0.gpdir_set c1.gpdir_set c2.gpdir_set c3.gpdir_set
      c0.gpdir_clr c1.gpdir_clr c2.gpdir_clr c3.gpdir_clr
      rfl rfl rfl rfl g hg hSet hClr
  · intro ha0 ha1 hd0 hd1
    have h24 := picoRegsBio_write_x24 r0 ri0 hRst0 hWen0 ha0; dsimp only at h24
    have h25 := picoRegsBio_write_x25 r1 ri1 hRst1 hWen1 ha1; dsimp only at h25
    have hDSet := gpioAgg4_bit0_true gpIn.gpdir_set_valid
      c0.gpdir_set_valid c1.gpdir_set_valid c2.gpdir_set_valid c3.gpdir_set_valid rfl
      c0.gpdir_set c1.gpdir_set c2.gpdir_set c3.gpdir_set g h24.2.1
      (by rw [h24.2.2.2.1, BitVec.getLsbD_and, hM0, hd0]; rfl)
    have hDClr := gpioAgg4_bit1_true gpIn.gpdir_clr_valid
      c0.gpdir_clr_valid c1.gpdir_clr_valid c2.gpdir_clr_valid c3.gpdir_clr_valid rfl
      c0.gpdir_clr c1.gpdir_clr c2.gpdir_clr c3.gpdir_clr g h25.2.2.1
      (by rw [h25.2.2.2.1, BitVec.getLsbD_and, hM1, hd1]; rfl)
    have hStep := (gpioGlue_step_agg_bit gpSt gpIn rfl
      c0.gpio_set c1.gpio_set c2.gpio_set c3.gpio_set
      c0.gpio_clr c1.gpio_clr c2.gpio_clr c3.gpio_clr
      c0.gpdir_set c1.gpdir_set c2.gpdir_set c3.gpdir_set
      c0.gpdir_clr c1.gpdir_clr c2.gpdir_clr c3.gpdir_clr
      rfl rfl rfl rfl g hg).2
    rw [hStep, hDSet, hDClr]; rfl

/-- **GPIO Input Sync, Polarity Inversion & `x21` Readback (`<= std3`):**
Composes `qGpioGlue` (`gpioGlue_input_sync_latency`, S8) + `qPicoRegsBio` (`picoRegsBio_read1_x21`,
S3): external pad input `bio_gpio_pi` XORed with `in_invert` (`sfr_io_i_inv`) reaches `x21` with
1-cycle latency when `sync_bypass[m] = 1` and 2-cycle latency when `sync_bypass[m] = 0` (with
`snap_input_to_quantum = 0#1`). -/
theorem bio_gpio_input_sync_to_x21
    (gp0 : GpioGlueState) (gi0 gi1 gi2 : GpioGlueIn)
    (hNoSnap1 : gi1.snap_input_to_quantum = 0#1)
    (hNoSnap2 : gi2.snap_input_to_quantum = 0#1)
    (m : Nat) (hm : m < 32)
    (regSt : PicoRegsBioState) (regIn1 regIn2 : PicoRegsBioIn)
    (hr1 : regIn1.raddr1 = 21#6) (hr2 : regIn2.raddr1 = 21#6) :
    let r0 := qGpioGlue.stepFn gp0.toQ gi0.toQ
    let r1 := qGpioGlue.stepFn r0.1 gi1.toQ
    let r2 := qGpioGlue.stepFn r1.1 gi2.toQ
    let out1 := GpioGlueOut.ofQ r1.2
    let out2 := GpioGlueOut.ofQ r2.2
    let rd1 := PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn regSt.toQ
      ({ regIn1 with gpio_pins := out1.gpio_in_maybe_snapped } : PicoRegsBioIn).toQ).2
    let rd2 := PicoRegsBioOut.ofQ (qPicoRegsBio.stepFn regSt.toQ
      ({ regIn2 with gpio_pins := out2.gpio_in_maybe_snapped } : PicoRegsBioIn).toQ).2
    (gi1.sync_bypass.getLsbD m = true →
      rd1.rdata1.getLsbD m = (gi0.bio_gpio_pi ^^^ gi0.in_invert).getLsbD m) ∧
    (gi2.sync_bypass.getLsbD m = false →
      rd2.rdata1.getLsbD m = (gi0.bio_gpio_pi ^^^ gi0.in_invert).getLsbD m) := by
  have hLat := gpioGlue_input_sync_latency gp0 gi0 gi1 gi2 hNoSnap1 hNoSnap2 m hm
  have hX1 := picoRegsBio_read1_x21 regSt
    { regIn1 with gpio_pins := (GpioGlueOut.ofQ (qGpioGlue.stepFn
        (qGpioGlue.stepFn gp0.toQ gi0.toQ).1 gi1.toQ).2).gpio_in_maybe_snapped } hr1
  have hX2 := picoRegsBio_read1_x21 regSt
    { regIn2 with gpio_pins := (GpioGlueOut.ofQ (qGpioGlue.stepFn
        (qGpioGlue.stepFn (qGpioGlue.stepFn gp0.toQ gi0.toQ).1 gi1.toQ).1
        gi2.toQ).2).gpio_in_maybe_snapped } hr2
  dsimp only at hLat hX1 hX2 ⊢
  refine ⟨fun hsb => by rw [hX1]; exact hLat.1 hsb,
          fun hsb => by rw [hX2]; exact hLat.2 hsb⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.SubsystemDatasheet
