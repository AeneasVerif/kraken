/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaWiring
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdma
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaSfrProps
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Baochip-1x BIO Top-Level Structural & Silicon-Quirk Theorems (`<= std3`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaProps`)

Strictly O(N) DAG-preserving proofs (via `qPeel` + `QuartzSimp.{qLet, qBind, qSL, qSB}` — never
calling `dsimp only [QEExpr.interp]` across `let`/`bind` chains) of the top-level structural
properties of the `11,849`-FF `qBioBdmaOf` composition (`<= std3`, `0` `sorry`, `0` warnings):

1. **`stepBioBdmaOf_idle_frame`** (+ non-vacuity witness `stepBioBdmaOf_idle_frame_nonvacuous`):
   when all 4 clock ticks are `0` (`BioClockTicks.allZero`) and no async reset is active
   (`reset_n = 1#1` and `a_restart = 0#4`), the entire `11,849`-FF `BioBdmaState` is preserved
   identically.
2. **`stepBioBdmaOf_sfr_cfginfo_readback`**: reading the main APB port `apbs` at offset `0x004`
   returns `apbx = { prdata := 0x10000408, pready := 1, pslverr := 0 }`.
3. **`stepBioBdmaOf_host_imem_access`**: when core `j : Fin 4` is disabled (`en_sync[j] = 0#1`),
   `imem_cmd[j]` forwards host IMEM address/write-data/write-strobe/full-32b-mask directly, and
   core `j` is clock-gated off (`cores'[j] = cores[j]` when `cmatpg = 0, reset_n = 1,
   a_restart[j] = 0`).
4. **`stepBioBdmaOf_peri_filter_uses_disable_filter_mem`** &
   **`stepBioBdmaOf_disable_filter_peri_ignored`**: formally documents the real silicon wiring
   bug at `bio_bdma.sv:1478` — setting `sfr_config[7]` (`disable_filter_mem`) bypasses BOTH
   `mem_filter` (`axim`) and `peri_filter` (`bridge_cut`), while flipping `sfr_config[6]`
   (`disable_filter_peri`) has zero effect on `bridge_cut`, `axim`, `ahbm`, GPIO, IRQ, or IMEM.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaProps

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.RegFifo
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PioDivider
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.CdcBlinded
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Filter
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.SharedAclkGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PclkGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HclkGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HostSyncGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaWiring
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdma
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaSfrProps

public section

/-! ## 1. O(1) Leaf & Array-Stepper Lemmas -/

private theorem cdcL2pBank_idle (st : CdcL2pBankState.qtype.interp)
    (inp : CdcL2pBankIn.qtype.interp)
    (hP : qget(inp.tick_pclk) = 0#1) (hA : qget(inp.tick_aclk) = 0#1) :
    (qCdcL2pBank.stepFn st inp).1 = st := by
  rcases inp with ⟨rst, tp, ta, ctl, push, pull, evS, evC, fClr, evSA, evCA, pushA, pullA, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hP hA
  subst hP; subst hA
  rcases st with ⟨cCtl, cPsh, cPul, cEvS, cEvC, cFcl, cESA, cECA, cPsA, cPlA, ⟨⟩⟩
  rcases cCtl with ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩, ⟨⟩⟩
  rcases cEvS with ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩, ⟨⟩⟩
  rcases cEvC with ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩, ⟨⟩⟩
  rcases cFcl with ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩, ⟨⟩⟩
  cases cPsh with | cons p0 pt1 => cases pt1 with | cons p1 pt2 =>
  cases pt2 with | cons p2 pt3 => cases pt3 with | cons p3 pt4 => cases pt4 with | nil =>
  cases cPul with | cons u0 ut1 => cases ut1 with | cons u1 ut2 =>
  cases ut2 with | cons u2 ut3 => cases ut3 with | cons u3 ut4 => cases ut4 with | nil =>
  cases cESA with | cons a0 at1 => cases at1 with | cons a1 at2 =>
  cases at2 with | cons a2 at3 => cases at3 with | cons a3 at4 => cases at4 with | nil =>
  cases cECA with | cons b0 bt1 => cases bt1 with | cons b1 bt2 =>
  cases bt2 with | cons b2 bt3 => cases bt3 with | cons b3 bt4 => cases bt4 with | nil =>
  cases cPsA with | cons c0 ct1 => cases ct1 with | cons c1 ct2 =>
  cases ct2 with | cons c2 ct3 => cases ct3 with | cons c3 ct4 => cases ct4 with | nil =>
  cases cPlA with | cons d0 dt1 => cases dt1 with | cons d1 dt2 =>
  cases dt2 with | cons d2 dt3 => cases dt3 with | cons d3 dt4 => cases dt4 with | nil =>
  rcases p0 with ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩, ⟨⟩⟩; rcases p1 with ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩, ⟨⟩⟩
  rcases p2 with ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩, ⟨⟩⟩; rcases p3 with ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩, ⟨⟩⟩
  rcases u0 with ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩, ⟨⟩⟩; rcases u1 with ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩, ⟨⟩⟩
  rcases u2 with ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩, ⟨⟩⟩; rcases u3 with ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩, ⟨⟩⟩
  rcases a0 with ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩, ⟨⟩⟩; rcases a1 with ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩, ⟨⟩⟩
  rcases a2 with ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩, ⟨⟩⟩; rcases a3 with ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩, ⟨⟩⟩
  rcases b0 with ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩, ⟨⟩⟩; rcases b1 with ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩, ⟨⟩⟩
  rcases b2 with ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩, ⟨⟩⟩; rcases b3 with ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩, ⟨⟩⟩
  rcases c0 with ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩, ⟨⟩⟩; rcases c1 with ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩, ⟨⟩⟩
  rcases c2 with ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩, ⟨⟩⟩; rcases c3 with ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩, ⟨⟩⟩
  rcases d0 with ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩, ⟨⟩⟩; rcases d1 with ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩, ⟨⟩⟩
  rcases d2 with ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩, ⟨⟩⟩; rcases d3 with ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩, ⟨⟩⟩
  rfl

private theorem cdcBlinded_idle (st : CdcBlindedState.qtype.interp)
    (inp : CdcBlindedIn.qtype.interp)
    (hA : qget(inp.tick_a) = 0#1) (hB : qget(inp.tick_b) = 0#1) :
    (qCdcBlinded.stepFn st inp).1 = st := by
  rcases inp with ⟨rst, ta, tb, inA, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hA hB
  subst hA; subst hB
  rcases st with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, ⟨⟩⟩
  rfl

private theorem axilCdcWr_idle (st : Axil.CdcWr.AxilCdcWrState.qtype.interp)
    (clkmode : BitVec 2) (sReq : AxilWrReq.qtype.interp) (mRsp : AxilWrRsp.qtype.interp) :
    (Axil.CdcWr.qAxilCdcWr.stepFn st
      ((0#1, 0#1, ()), clkmode, (0#1, sReq, ()), (0#1, mRsp, ()), ())).1 = st := by
  rcases st with ⟨sd, md, ⟨⟩⟩
  rcases sd with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, ⟨⟩⟩
  rcases md with ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, ⟨⟩⟩
  rfl

private theorem axilCdcRd_idle (st : Axil.CdcRd.AxilCdcRdState.qtype.interp)
    (clkmode : BitVec 2) (sReq : AxilRdReq.qtype.interp) (mRsp : AxilRdRsp.qtype.interp) :
    (Axil.CdcRd.qAxilCdcRd.stepFn st
      ((0#1, 0#1, ()), clkmode, (0#1, sReq, ()), (0#1, mRsp, ()), ())).1 = st := by
  rcases st with ⟨sd, md, ⟨⟩⟩
  rcases sd with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, ⟨⟩⟩
  rcases md with ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, ⟨⟩⟩
  rfl

private theorem axilCdc_idle (st : AxilCdcState.qtype.interp)
    (clkmode : BitVec 2) (sReq : AxilReq.qtype.interp) (mRsp : AxilRsp.qtype.interp) :
    (qAxilCdc.stepFn st
      ((0#1, 0#1, ()), clkmode, (0#1, sReq, ()), (0#1, mRsp, ()), ())).1 = st := by
  dsimp only [QSeqModule.stepFn, qAxilCdc, mkSeq, axilCdcStepFn]
  rw [FastWf.bindQFns_interp, FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : (QType.pair AxilCdcState.qtype AxilCdcOut.qtype).interp => res.1 = st)
  intro Q hQ
  refine qFst fun st_ hSt => qSnd fun inp_ hInp =>
    qBind fun wrIn hWrIn => qBind fun rdIn hRdIn =>
    qLet fun wrTup hWrTup => qFst fun wrN hWrN => qSL fun _ =>
    qLet fun rdTup hRdTup => qFst fun rdN hRdN => qSL fun _ =>
    qSB fun _ => qBind fun stN hStN => ?_
  apply hQ
  rcases st with ⟨wr, rd, ⟨⟩⟩
  have hWrInEq :
      wrIn = ((0#1, 0#1, ()), clkmode,
        (0#1, (qget(sReq.aw), qget(sReq.w), qget(sReq.bready), ()), ()),
        (0#1, (qget(mRsp.awready), qget(mRsp.wready), qget(mRsp.b), ()), ()), ()) := by
    rw [hWrIn, hInp]; rfl
  have hRdInEq : rdIn = ((0#1, 0#1, ()), clkmode, (0#1, (qget(sReq.ar), qget(sReq.rready), ()), ()),
      (0#1, (qget(mRsp.arready), qget(mRsp.r), ()), ()), ()) := by rw [hRdIn, hInp]; rfl
  have hWrSt : wrN = wr := by
    rw [hWrN, hWrTup, hSt, hWrInEq]
    exact axilCdcWr_idle wr clkmode _ _
  have hRdSt : rdN = rd := by
    rw [hRdN, hRdTup, hSt, hRdInEq]
    exact axilCdcRd_idle rd clkmode _ _
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hStN]
  change (wrN, rdN, ()) = (wr, rd, ())
  rw [hWrSt, hRdSt]

private theorem stepDividers4Fn_idle (inp : Dividers4In.qtype.interp)
    (hTk : qget(inp.tick_aclk) = 0#1) :
    (evalQFns stepDividers4Fn inp).1 = qget(inp.states) := by
  dsimp only [evalQFns, stepDividers4Fn]
  rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : Dividers4Out.qtype.interp => res.1 = qget(inp.states))
  intro Q hQ
  refine qLet fun tk hTk' => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSB fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ =>
    qLet fun s0 hS0 => qLet fun s1 hS1 => qLet fun s2 hS2 => qLet fun s3 hS3 =>
    qBind fun out hOut => ?_
  apply hQ
  have hTk0 : tk = 0#1 := hTk'.trans hTk
  clear hTk'; subst hTk0
  have h0 : s0 = qget(inp.states).getD (QType.default PioDividerState.qtype) 0 := hS0
  have h1 : s1 = qget(inp.states).getD (QType.default PioDividerState.qtype) 1 := hS1
  have h2 : s2 = qget(inp.states).getD (QType.default PioDividerState.qtype) 2 := hS2
  have h3 : s3 = qget(inp.states).getD (QType.default PioDividerState.qtype) 3 := hS3
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hOut]
  change QVec.cons s0 (QVec.cons s1 (QVec.cons s2 (QVec.cons s3 .nil))) = qget(inp.states)
  rw [h0, h1, h2, h3]
  exact qvec4_eta (QType.default PioDividerState.qtype) qget(inp.states)

private theorem stepFifos4Fn_idle (inp : Fifos4In.qtype.interp)
    (hTk : qget(inp.tick_aclk) = 0#1) :
    evalQFns stepFifos4Fn inp = qget(inp.states) := by
  dsimp only [evalQFns, stepFifos4Fn]
  rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : (QType.array RegFifoState.qtype 4).interp => res = qget(inp.states))
  intro Q hQ
  refine qLet fun tk hTk' =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSB fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => ?_
  apply hQ
  have hTk0 : tk = 0#1 := hTk'.trans hTk
  clear hTk'; subst hTk0
  change QVec.cons (qget(inp.states).getD (QType.default RegFifoState.qtype) 0)
    (QVec.cons (qget(inp.states).getD (QType.default RegFifoState.qtype) 1)
      (QVec.cons (qget(inp.states).getD (QType.default RegFifoState.qtype) 2)
        (QVec.cons (qget(inp.states).getD (QType.default RegFifoState.qtype) 3) .nil))) =
    qget(inp.states)
  exact qvec4_eta (QType.default RegFifoState.qtype) qget(inp.states)

private theorem imemRam_idle (st : ImemRamState.qtype.interp)
    (inp : ImemRamIn.qtype.interp) (hTk : qget(inp.tick_clk_neg) = 0#1) :
    (qImemRam.stepFn st inp).1 = st := by
  dsimp only [QSeqModule.stepFn, qImemRam, mkSeq, stepImemRam, QFns.interp]
  apply qPeel (fun res : (QType.pair ImemRamState.qtype ImemRamOut.qtype).interp => res.1 = st)
  intro Q hQ
  refine qFst fun st_ hSt => qSnd fun inp_ hInp =>
    qSL fun _ => qLet fun flopEn hEn => qSL fun _ =>
    qBind fun st' hSt' => qSB fun _ => qSB fun _ => ?_
  apply hQ
  have hZ : ∀ x : BitVec 1, (0#1 &&& x) = 0#1 := by decide
  have hEn0 : flopEn = 0#1 := by
    have h : flopEn = (qget(inp_.tick_clk_neg) &&& BitVec.ofBool (qget(inp_.ce_n) == 0#1)) := hEn
    rw [h, hInp, hTk]; exact hZ _
  dsimp only [QEExpr.interp, QExpr.interp]
  rcases st with ⟨q, ⟨⟩⟩
  rw [hSt']
  change (if flopEn != 0#1 then _ else st_.1, ()) = (q, ())
  rw [hEn0, hSt]; rfl

theorem mkCoreSliceIn_eq (j : Nat) (inp : CoresAndGlue4In.qtype.interp) :
    (mkCoreSliceIn (var := QType.interp) (fn := QType.interpFn) j (.var inp)).interp =
      (BitVec.ofNat 2 j,
       qget(inp.tick_aclk), qget(inp.tick_aclk_neg), qget(inp.reset_n), qget(inp.cmatpg),
       qget(inp.ctl_action_sync), qget(inp.en).extractLsb' j 1,
       qget(inp.clkdiv_restart).extractLsb' j 1, qget(inp.a_restart).extractLsb' j 1,
       qget(inp.use_extclk_aclk).extractLsb' j 1,
       qget(inp.extclk_gpio_aclk).getD 0#5 (BitVec.ofNat 2 j).toNat,
       qget(inp.gpio_in_sync1), qget(inp.gpio_in_maybe_snapped), qget(inp.aggregated_events),
       qget(inp.penable).extractLsb' j 1,
       qget(inp.regfifo_rdata).getD 0#32 0, qget(inp.regfifo_rdata).getD 0#32 1,
       qget(inp.regfifo_rdata).getD 0#32 2, qget(inp.regfifo_rdata).getD 0#32 3,
       qget(inp.regfifo_readable), qget(inp.regfifo_writable),
       qget(inp.apbs_imem).getD (QType.default ApbSlaveIn.qtype) (BitVec.ofNat 2 j).toNat,
       qget(inp.rbif_ramtrm).getD 0#16 (BitVec.ofNat 2 j).toNat,
       qget(inp.imem_rb_q).getD 0#32 (BitVec.ofNat 2 j).toNat,
       qget(inp.dma_ready), qget(inp.dma_owner), qget(inp.dma_rdata),
       qget(inp.cores).getD (QType.default PicoRv32State.qtype) (BitVec.ofNat 2 j).toNat,
       qget(inp.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) (BitVec.ofNat 2 j).toNat,
       qget(inp.imemWrappers).getD (QType.default ImemRamState.qtype)
         (BitVec.ofNat 2 j).toNat, ()) := by
  dsimp only [mkCoreSliceIn]
  generalize CoreSliceIn.qtype.default = d
  rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  rfl

private theorem stepCoreSliceFn_idle (inp : CoreSliceIn.qtype.interp)
    (hTkA : qget(inp.tick_aclk) = 0#1)
    (hTkAN : qget(inp.tick_aclk_neg) = 0#1)
    (hRstN : qget(inp.reset_n) = 1#1)
    (hARst : qget(inp.a_restart) = 0#1) :
    (evalQFns stepCoreSliceFn inp).1 = qget(inp.coreSt) ∧
    (evalQFns stepCoreSliceFn inp).2.1 = qget(inp.pcGlueSt) ∧
    (evalQFns stepCoreSliceFn inp).2.2.1 = qget(inp.imemSt) := by
  dsimp only [evalQFns, stepCoreSliceFn]
  rw [FastWf.bindQFns_interp, FastWf.bindQFns_interp, FastWf.bindQFns_interp,
    FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : CoreSliceOut.qtype.interp =>
    res.1 = qget(inp.coreSt) ∧ res.2.1 = qget(inp.pcGlueSt) ∧ res.2.2.1 = qget(inp.imemSt))
  intro Q hQ
  refine qLet fun pcSt hPcSt => qLet fun cSt hCSt =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qLet fun coreRstn hCRstn =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qLet fun pcOut _ =>
    qLet fun coreTick hCTk => qLet fun cNext hCNext => qLet fun pcNext hPcNext =>
    qBind fun imemIn hImemIn => qLet fun imTup hImTup =>
    qFst fun imemRun hImRun => qSL fun _ => qSL fun _ =>
    qBind fun imemNext hImNext => qSB fun _ => qBind fun out hOut => ?_
  apply hQ
  have hZ : ∀ x : BitVec 1, (0#1 &&& x) = 0#1 := by decide
  have hO : ∀ x : BitVec 1,
      ((BitVec.ofBool ((0#1 : BitVec 1) == 0#1) &&& 1#1) ||| x) = 1#1 := by decide
  have hCTk0 : coreTick = 0#1 := by
    have h : coreTick = (qget(inp.tick_aclk) &&& qget(pcOut.core_clk_en)) := hCTk
    rw [h, hTkA]; exact hZ _
  have hCRstn1 : coreRstn = 1#1 := by
    have h : coreRstn =
        ((BitVec.ofBool (qget(inp.a_restart) == 0#1) &&& qget(inp.reset_n)) |||
          qget(inp.cmatpg)) := hCRstn
    rw [h, hRstN, hARst]; exact hO _
  clear hCTk; subst hCTk0
  clear hCRstn; subst hCRstn1
  have hC : cNext = qget(inp.coreSt) := hCNext.trans hCSt
  have hP : pcNext = qget(inp.pcGlueSt) := by
    have h : pcNext = (if qget(inp.tick_aclk) != 0#1 then _ else pcSt) := hPcNext
    rw [h, hTkA, hPcSt]; rfl
  have hI : imemNext = qget(inp.imemSt) := by
    have hRun : imemRun = qget(inp.imemSt) := by
      rw [hImRun, hImTup]
      have hImTk : qget(imemIn.tick_clk_neg) = 0#1 := by
        have h : qget(imemIn.tick_clk_neg) = qget(inp.tick_aclk_neg) := by rw [hImemIn]; rfl
        exact h.trans hTkAN
      exact imemRam_idle qget(inp.imemSt) imemIn hImTk
    have hAtpgTk : imemNext =
        (if (qget(inp.cmatpg) &&& qget(inp.tick_aclk_neg)) != 0#1 then _ else imemRun) := hImNext
    rw [hAtpgTk, hTkAN, BitVec.and_zero]
    exact hRun
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hOut]
  exact ⟨hC, hP, hI⟩

private theorem stepCoresAndGlue4Fn_idle (inp : CoresAndGlue4In.qtype.interp)
    (hTkA : qget(inp.tick_aclk) = 0#1)
    (hTkAN : qget(inp.tick_aclk_neg) = 0#1)
    (hRstN : qget(inp.reset_n) = 1#1)
    (hARst : qget(inp.a_restart) = 0#4) :
    (evalQFns stepCoresAndGlue4Fn inp).1 = qget(inp.cores) ∧
    (evalQFns stepCoresAndGlue4Fn inp).2.1 = qget(inp.perCoreGlue) ∧
    (evalQFns stepCoresAndGlue4Fn inp).2.2.1 = qget(inp.imemWrappers) := by
  dsimp only [evalQFns, stepCoresAndGlue4Fn]
  rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : CoresAndGlue4Out.qtype.interp =>
    res.1 = qget(inp.cores) ∧ res.2.1 = qget(inp.perCoreGlue) ∧ res.2.2.1 = qget(inp.imemWrappers))
  intro Q hQ
  refine qBind fun s0 hS0 => qBind fun s1 hS1 => qBind fun s2 hS2 => qBind fun s3 hS3 =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qBind fun out hOut => ?_
  apply hQ
  have mkIdle : ∀ (j : Nat) (s : CoreSliceOut.qtype.interp)
      (hS : s = (QEExpr.bind "anf_arg" (mkCoreSliceIn j (.var inp)) fun a =>
        .ret (.call (stepCoreSliceFn QType.interp QType.interpFn).interp (.var a))).interp),
      qget(s.coreSt) =
        qget(inp.cores).getD (QType.default PicoRv32State.qtype) (BitVec.ofNat 2 j).toNat ∧
      qget(s.pcGlueSt) =
        qget(inp.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) (BitVec.ofNat 2 j).toNat ∧
      qget(s.imemSt) =
        qget(inp.imemWrappers).getD
          (QType.default ImemRamState.qtype) (BitVec.ofNat 2 j).toNat := by
    intro j s hS
    rw [hS]
    dsimp only [QEExpr.interp, QExpr.interp]
    rw [mkCoreSliceIn_eq j inp]
    exact stepCoreSliceFn_idle
      (BitVec.ofNat 2 j,
       qget(inp.tick_aclk), qget(inp.tick_aclk_neg), qget(inp.reset_n), qget(inp.cmatpg),
       qget(inp.ctl_action_sync), qget(inp.en).extractLsb' j 1,
       qget(inp.clkdiv_restart).extractLsb' j 1, qget(inp.a_restart).extractLsb' j 1,
       qget(inp.use_extclk_aclk).extractLsb' j 1,
       qget(inp.extclk_gpio_aclk).getD 0#5 (BitVec.ofNat 2 j).toNat,
       qget(inp.gpio_in_sync1), qget(inp.gpio_in_maybe_snapped), qget(inp.aggregated_events),
       qget(inp.penable).extractLsb' j 1,
       qget(inp.regfifo_rdata).getD 0#32 0, qget(inp.regfifo_rdata).getD 0#32 1,
       qget(inp.regfifo_rdata).getD 0#32 2, qget(inp.regfifo_rdata).getD 0#32 3,
       qget(inp.regfifo_readable), qget(inp.regfifo_writable),
       qget(inp.apbs_imem).getD (QType.default ApbSlaveIn.qtype) (BitVec.ofNat 2 j).toNat,
       qget(inp.rbif_ramtrm).getD 0#16 (BitVec.ofNat 2 j).toNat,
       qget(inp.imem_rb_q).getD 0#32 (BitVec.ofNat 2 j).toNat,
       qget(inp.dma_ready), qget(inp.dma_owner), qget(inp.dma_rdata),
       qget(inp.cores).getD (QType.default PicoRv32State.qtype) (BitVec.ofNat 2 j).toNat,
       qget(inp.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) (BitVec.ofNat 2 j).toNat,
       qget(inp.imemWrappers).getD (QType.default ImemRamState.qtype) (BitVec.ofNat 2 j).toNat, ())
      hTkA hTkAN hRstN (by
        change qget(inp.a_restart).extractLsb' j 1 = 0#1
        rw [hARst]; ext i hi; simp)
  have h0 := mkIdle 0 s0 hS0
  have h1 := mkIdle 1 s1 hS1
  have h2 := mkIdle 2 s2 hS2
  have h3 := mkIdle 3 s3 hS3
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hOut]
  refine ⟨?_, ?_, ?_⟩
  · change QVec.cons qget(s0.coreSt) (QVec.cons qget(s1.coreSt)
      (QVec.cons qget(s2.coreSt) (QVec.cons qget(s3.coreSt) .nil))) = qget(inp.cores)
    rw [h0.1, h1.1, h2.1, h3.1]; exact qvec4_eta (QType.default PicoRv32State.qtype) qget(inp.cores)
  · change QVec.cons qget(s0.pcGlueSt) (QVec.cons qget(s1.pcGlueSt)
      (QVec.cons qget(s2.pcGlueSt) (QVec.cons qget(s3.pcGlueSt) .nil))) = qget(inp.perCoreGlue)
    rw [h0.2.1, h1.2.1, h2.2.1, h3.2.1]
    exact qvec4_eta (QType.default PerCoreGlueState.qtype) qget(inp.perCoreGlue)
  · change QVec.cons qget(s0.imemSt) (QVec.cons qget(s1.imemSt)
      (QVec.cons qget(s2.imemSt) (QVec.cons qget(s3.imemSt) .nil))) = qget(inp.imemWrappers)
    rw [h0.2.2, h1.2.2, h2.2.2, h3.2.2]
    exact qvec4_eta (QType.default ImemRamState.qtype) qget(inp.imemWrappers)

private theorem stepHostAxilTailFn_idle (inp : HostAxilTailIn.qtype.interp)
    (hTkA : qget(inp.tick_aclk) = 0#1)
    (hTkH : qget(inp.tick_hclk) = 0#1)
    (hRstN : qget(inp.reset_n) = 1#1) :
    (evalQFns stepHostAxilTailFn inp).1 = qget(inp.memCdcSt) ∧
    (evalQFns stepHostAxilTailFn inp).2.1 = qget(inp.periCdcSt) := by
  dsimp only [evalQFns, stepHostAxilTailFn]
  rw [FastWf.bindQFns_interp, FastWf.bindQFns_interp, FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : HostAxilTailOut.qtype.interp =>
    res.1 = qget(inp.memCdcSt) ∧ res.2.1 = qget(inp.periCdcSt))
  intro Q hQ
  refine qLet fun rst hRst => qBind fun cdcTks hTks =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSB fun _ => qSB fun _ => qSB fun _ =>
    qBind fun memIn hMemIn => qBind fun periIn hPeriIn =>
    qLet fun mTup hMTup => qFst fun mNext hMNext =>
    qLet fun pTup hPTup => qFst fun pNext hPNext =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSB fun _ => qSB fun _ => qSB fun _ =>
    qBind fun out hOut => ?_
  apply hQ
  have hRst0 : rst = 0#1 := by
    have h : rst = BitVec.ofBool (qget(inp.reset_n) == 0#1) := hRst
    rw [h, hRstN]; rfl
  have hTks0 : cdcTks = (0#1, 0#1, ()) := by
    rw [hTks]
    change (qget(inp.tick_aclk), qget(inp.tick_hclk), ()) = (0#1, 0#1, ())
    rw [hTkA, hTkH]
  have hM : mNext = qget(inp.memCdcSt) := by
    rw [hMNext, hMTup, hMemIn]
    change (qAxilCdc.stepFn qget(inp.memCdcSt)
      (cdcTks, qget(inp.clocking_mode), (rst, _, ()), (rst, _, ()), ())).1 = _
    rw [hTks0, hRst0]
    exact axilCdc_idle qget(inp.memCdcSt) _ _ _
  have hP : pNext = qget(inp.periCdcSt) := by
    rw [hPNext, hPTup, hPeriIn]
    change (qAxilCdc.stepFn qget(inp.periCdcSt)
      (cdcTks, qget(inp.clocking_mode), (rst, _, ()), (rst, _, ()), ())).1 = _
    rw [hTks0, hRst0]
    exact axilCdc_idle qget(inp.periCdcSt) _ _ _
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hOut]
  exact ⟨hM, hP⟩

private abbrev picoOutMemValid (o : PicoRv32Out.qtype.interp) : BitVec 1 := qget(o.mem_valid)
private abbrev pcOutRamAddr (o : PerCoreGlueOut.qtype.interp) : BitVec 10 := qget(o.ram_addr)
private abbrev pcOutRamWrData (o : PerCoreGlueOut.qtype.interp) : BitVec 32 := qget(o.ram_wr_data)
private abbrev pcOutImemWrN (o : PerCoreGlueOut.qtype.interp) : BitVec 1 := qget(o.imem_wr_n)
private abbrev pcOutImemWrMaskN (o : PerCoreGlueOut.qtype.interp) : BitVec 4 :=
  qget(o.imem_wr_mask_n)
private abbrev pcOutImemCeN (o : PerCoreGlueOut.qtype.interp) : BitVec 1 := qget(o.imem_ce_n)
private abbrev pcOutCoreClkEn (o : PerCoreGlueOut.qtype.interp) : BitVec 1 := qget(o.core_clk_en)

private theorem picoRv32_mem_valid_eq (st : PicoRv32State.qtype.interp)
    (inp : PicoRv32In.qtype.interp) :
    picoOutMemValid (qPicoRv32.stepFn st inp).2 = qget(st.core.mem.mem_valid) := by
  dsimp only [QSeqModule.stepFn, qPicoRv32, mkSeq, picoRv32StepFn]
  repeat rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : (QType.pair PicoRv32State.qtype PicoRv32Out.qtype).interp =>
    picoOutMemValid res.2 = qget(st.core.mem.mem_valid))
  intro Q hQ
  refine qFst fun st_ hSt => qSL fun _ =>
    qLet fun core hC => qLet fun m hM => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSB fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ =>
    qSB fun _ => qSB fun _ => qBind fun out hOut => ?_
  apply hQ
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hOut]
  change qget(m.mem_valid) = qget(st.core.mem.mem_valid)
  rw [hM, hC, hSt]; rfl

private theorem perCoreGlue_disabled_imem (st : PerCoreGlueState.qtype.interp)
    (inp : PerCoreGlueIn.qtype.interp) (hEn : qget(st.en_sync) = 0#1) :
    pcOutRamAddr (qPerCoreGlue.stepFn st inp).2 = qget(st.host_mem_addr_sync1) ∧
    pcOutRamWrData (qPerCoreGlue.stepFn st inp).2 = qget(st.host_mem_wdata) ∧
    pcOutImemWrN (qPerCoreGlue.stepFn st inp).2 = ~~~qget(st.host_mem_wr_stb) ∧
    pcOutImemWrMaskN (qPerCoreGlue.stepFn st inp).2 = 0x0#4 ∧
    pcOutImemCeN (qPerCoreGlue.stepFn st inp).2 = ~~~(qget(inp.mem_valid) ||| qget(st.psel_sync1)) ∧
    pcOutCoreClkEn (qPerCoreGlue.stepFn st inp).2 = qget(inp.cmatpg) := by
  dsimp only [QSeqModule.stepFn, qPerCoreGlue, mkSeq, perCoreGlueStepFn, stepPerCoreGlue,
    qIcgEnable, QFns.interp]
  apply qPeel (fun res : (QType.pair PerCoreGlueState.qtype PerCoreGlueOut.qtype).interp =>
    pcOutRamAddr res.2 = qget(st.host_mem_addr_sync1) ∧
    pcOutRamWrData res.2 = qget(st.host_mem_wdata) ∧
    pcOutImemWrN res.2 = ~~~qget(st.host_mem_wr_stb) ∧
    pcOutImemWrMaskN res.2 = 0x0#4 ∧
    pcOutImemCeN res.2 = ~~~(qget(inp.mem_valid) ||| qget(st.psel_sync1)) ∧
    pcOutCoreClkEn res.2 = qget(inp.cmatpg))
  intro Q hQ
  refine qFst fun st_ hSt => qSnd fun inp_ hInp =>
    qSL fun _ => qSL fun _ => qSL fun _ => qLet fun stall hStall =>
    qSL fun _ => qSL fun _ => qSL fun _ => qLet fun hmAddr hHmAddr => qSL fun _ =>
    qLet fun imMode hImMode => qSL fun _ =>
    qLet fun ramWrEn hRWe => qLet fun ramWrMask hRWm =>
    qLet fun ramWrData hRWd => qLet fun ramAddr hRAd =>
    qLet fun imWrN hIWrN => qLet fun imWmN hIWmN => qLet fun imCeN hICeN =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qLet fun clkEn hClkEn => qSB fun _ => qBind fun out hOut => ?_
  apply hQ
  have hIm0 : imMode = 0#1 := by
    have h : imMode = qget(st_.en_sync) := hImMode
    rw [h, hSt]; exact hEn
  have hStall1 : stall = 1#1 := by
    have h :
        stall = (_ ||| (_ ||| (_ ||| (_ ||| BitVec.ofBool (qget(st_.en_sync) == 0#1))))) := hStall
    rw [h, hSt, hEn]
    have hOr1 : ∀ a b c d : BitVec 1,
        (a ||| (b ||| (c ||| (d ||| BitVec.ofBool ((0#1 : BitVec 1) == 0#1))))) = 1#1 := by decide
    exact hOr1 _ _ _ _
  have hClk : clkEn = qget(inp.cmatpg) := by
    have h : clkEn = (BitVec.ofBool (stall == 0#1) ||| qget(inp_.cmatpg)) := hClkEn
    rw [h, hStall1, hInp]
    have h0 : ∀ x : BitVec 1, (BitVec.ofBool ((1#1 : BitVec 1) == 0#1) ||| x) = x := by decide
    exact h0 _
  have hRWe' : ramWrEn = qget(st.host_mem_wr_stb) := by
    have h : ramWrEn = (if imMode != 0#1 then _ else qget(st_.host_mem_wr_stb)) := hRWe
    rw [h, hIm0, hSt]; rfl
  have hRWm' : ramWrMask = 0xf#4 := by
    have h : ramWrMask = (if imMode != 0#1 then _ else 0xf#4) := hRWm
    rw [h, hIm0]; rfl
  have hRWd' : ramWrData = qget(st.host_mem_wdata) := by
    have h : ramWrData = (if imMode != 0#1 then _ else qget(st_.host_mem_wdata)) := hRWd
    rw [h, hIm0, hSt]; rfl
  have hRAd' : ramAddr = qget(st.host_mem_addr_sync1) := by
    have h : ramAddr = (if imMode != 0#1 then _ else hmAddr) := hRAd
    have hH : hmAddr = qget(st_.host_mem_addr_sync1) := hHmAddr
    rw [h, hIm0, hH, hSt]; rfl
  have hIWrN' : imWrN = ~~~qget(st.host_mem_wr_stb) := by
    have h : imWrN =
        BitVec.ofBool ((ramWrEn &&&
          (BitVec.ofBool (qget(st_.ext_addr) == 0#1) ||| BitVec.ofBool (imMode == 0#1))) == 0#1) :=
      hIWrN
    rw [h, hRWe', hIm0]
    have h1 : ∀ a b : BitVec 1,
        BitVec.ofBool ((a &&&
          (BitVec.ofBool (b == 0#1) ||| BitVec.ofBool ((0#1 : BitVec 1) == 0#1))) == 0#1) = ~~~a :=
      by decide
    exact h1 _ _
  have hIWmN' : imWmN = 0x0#4 := by
    have h : imWmN = ~~~ramWrMask := hIWmN
    rw [h, hRWm']; rfl
  have hICeN' : imCeN = ~~~(qget(inp.mem_valid) ||| qget(st.psel_sync1)) := by
    have h : imCeN =
        BitVec.ofBool ((qget(inp_.mem_valid) |||
          (qget(st_.psel_sync1) &&& BitVec.ofBool (imMode == 0#1))) == 0#1) := hICeN
    rw [h, hIm0, hSt, hInp]
    have h2 : ∀ a b : BitVec 1,
        BitVec.ofBool ((a ||| (b &&& BitVec.ofBool ((0#1 : BitVec 1) == 0#1))) == 0#1) =
          ~~~(a ||| b) := by decide
    exact h2 _ _
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hOut]
  exact ⟨hRAd', hRWd', hIWrN', hIWmN', hICeN', hClk⟩

private abbrev cagImemCmd (r : CoresAndGlue4Out.qtype.interp) := qget(r.imem_cmd)
private abbrev cagCores (r : CoresAndGlue4Out.qtype.interp) := qget(r.cores)
private abbrev csImemCmd (r : CoreSliceOut.qtype.interp) := qget(r.imemOut.mem)
private abbrev csCoreSt (r : CoreSliceOut.qtype.interp) := qget(r.coreSt)
abbrev pcEnSync (p : PerCoreGlueState.qtype.interp) := qget(p.en_sync)
abbrev pcAddrSync1 (p : PerCoreGlueState.qtype.interp) := qget(p.host_mem_addr_sync1)
abbrev pcWdata (p : PerCoreGlueState.qtype.interp) := qget(p.host_mem_wdata)
abbrev pcWrStb (p : PerCoreGlueState.qtype.interp) := qget(p.host_mem_wr_stb)
abbrev pcPselSync1 (p : PerCoreGlueState.qtype.interp) := qget(p.psel_sync1)
abbrev cmdA (c : Bioram1kx32Cmd.qtype.interp) := qget(c.a)
abbrev cmdD (c : Bioram1kx32Cmd.qtype.interp) := qget(c.d)
abbrev cmdGwen (c : Bioram1kx32Cmd.qtype.interp) := qget(c.gwen)
abbrev cmdWen (c : Bioram1kx32Cmd.qtype.interp) := qget(c.wen)
abbrev cmdCen (c : Bioram1kx32Cmd.qtype.interp) := qget(c.cen)
abbrev bioOutImemCmd (o : BioBdmaOut.qtype.interp) := qget(o.imem_cmd)
abbrev bioOutApbx (o : BioBdmaOut.qtype.interp) := qget(o.apbx)
abbrev bioOutBridgeCut (o : BioBdmaOut.qtype.interp) := qget(o.bridge_cut)
abbrev bioOutAxim (o : BioBdmaOut.qtype.interp) := qget(o.axim)
abbrev bioOutAhbm (o : BioBdmaOut.qtype.interp) := qget(o.ahbm)
abbrev bioOutGpioPo (o : BioBdmaOut.qtype.interp) := qget(o.bio_gpio_po)
abbrev bioOutGpioOe (o : BioBdmaOut.qtype.interp) := qget(o.bio_gpio_oe)
abbrev bioOutIrq (o : BioBdmaOut.qtype.interp) := qget(o.irq)

private theorem stepCoreSliceFn_host_imem_access (inp : CoreSliceIn.qtype.interp)
    (hEn : qget(inp.pcGlueSt.en_sync) = 0#1) :
    cmdA (csImemCmd (evalQFns stepCoreSliceFn inp)) = qget(inp.pcGlueSt.host_mem_addr_sync1) ∧
    cmdD (csImemCmd (evalQFns stepCoreSliceFn inp)) = qget(inp.pcGlueSt.host_mem_wdata) ∧
    cmdGwen (csImemCmd (evalQFns stepCoreSliceFn inp)) = ~~~qget(inp.pcGlueSt.host_mem_wr_stb) ∧
    cmdWen (csImemCmd (evalQFns stepCoreSliceFn inp)) = 0x00000000#32 ∧
    cmdCen (csImemCmd (evalQFns stepCoreSliceFn inp)) =
      ~~~(qget(inp.coreSt.core.mem.mem_valid) ||| qget(inp.pcGlueSt.psel_sync1)) ∧
    (qget(inp.cmatpg) = 0#1 → qget(inp.reset_n) = 1#1 → qget(inp.a_restart) = 0#1 →
      csCoreSt (evalQFns stepCoreSliceFn inp) = qget(inp.coreSt)) := by
  dsimp only [evalQFns, stepCoreSliceFn]
  rw [FastWf.bindQFns_interp, FastWf.bindQFns_interp, FastWf.bindQFns_interp,
    FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : CoreSliceOut.qtype.interp =>
    cmdA (csImemCmd res) = qget(inp.pcGlueSt.host_mem_addr_sync1) ∧
    cmdD (csImemCmd res) = qget(inp.pcGlueSt.host_mem_wdata) ∧
    cmdGwen (csImemCmd res) = ~~~qget(inp.pcGlueSt.host_mem_wr_stb) ∧
    cmdWen (csImemCmd res) = 0x00000000#32 ∧
    cmdCen (csImemCmd res) =
      ~~~(qget(inp.coreSt.core.mem.mem_valid) ||| qget(inp.pcGlueSt.psel_sync1)) ∧
    (qget(inp.cmatpg) = 0#1 → qget(inp.reset_n) = 1#1 → qget(inp.a_restart) = 0#1 →
      csCoreSt res = qget(inp.coreSt)))
  intro Q hQ
  refine qLet fun pcSt hPcSt => qLet fun cSt hCSt =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qLet fun coreRstn hCRstn =>
    qBind fun cIn _ => qLet fun cTup hCTup => qSL fun _ => qSnd fun cOut hCOut =>
    qBind fun pcIn hPcIn => qLet fun pcTup hPcTup => qSL fun _ => qSnd fun pcOut hPcOut =>
    qLet fun coreTick hCTk => qLet fun cNext hCNext => qSL fun _ =>
    qBind fun imemIn hImemIn => qLet fun imTup hImTup =>
    qSL fun _ => qSnd fun imemOut hImOut => qSL fun _ => qSB fun _ =>
    qSB fun _ => qBind fun out hOut => ?_
  apply hQ
  have hPcDis := perCoreGlue_disabled_imem pcSt pcIn (by rw [hPcSt]; exact hEn)
  have hPcOEq : pcOut = (qPerCoreGlue.stepFn pcSt pcIn).2 := by rw [hPcOut, hPcTup]; rfl
  rw [← hPcOEq] at hPcDis
  have hPcInMv : qget(pcIn.mem_valid) = qget(inp.coreSt.core.mem.mem_valid) := by
    have h1 : qget(pcIn.mem_valid) = qget(cOut.mem_valid) := by rw [hPcIn]; rfl
    rw [h1, hCOut, hCTup, hCSt]
    exact picoRv32_mem_valid_eq qget(inp.coreSt) cIn
  have hPcInAtpg : qget(pcIn.cmatpg) = qget(inp.cmatpg) := by rw [hPcIn]; rfl
  have hImCmd : imemOut.2.1 =
      (qget(imemIn.ce_n), qget(imemIn.wr_n),
       (qByteExpand4 (var := QType.interp) (fn := QType.interpFn)
         (.var qget(imemIn.wr_mask_n))).interp,
       qget(imemIn.addr), qget(imemIn.d), ()) := by
    rw [hImOut, hImTup]; rfl
  have hImInFields :
      qget(imemIn.addr) = pcOutRamAddr pcOut ∧
      qget(imemIn.d) = pcOutRamWrData pcOut ∧
      qget(imemIn.wr_n) = pcOutImemWrN pcOut ∧
      qget(imemIn.ce_n) = pcOutImemCeN pcOut ∧
      qget(imemIn.wr_mask_n) = pcOutImemWrMaskN pcOut := by
    rw [hImemIn]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hOut]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change imemOut.2.1.2.2.2.1 = qget(inp.pcGlueSt.host_mem_addr_sync1)
    rw [hImCmd]; change qget(imemIn.addr) = _
    rw [hImInFields.1, hPcDis.1, hPcSt]; rfl
  · change imemOut.2.1.2.2.2.2.1 = qget(inp.pcGlueSt.host_mem_wdata)
    rw [hImCmd]; change qget(imemIn.d) = _
    rw [hImInFields.2.1, hPcDis.2.1, hPcSt]; rfl
  · change imemOut.2.1.2.1 = ~~~qget(inp.pcGlueSt.host_mem_wr_stb)
    rw [hImCmd]; change qget(imemIn.wr_n) = _
    rw [hImInFields.2.2.1, hPcDis.2.2.1, hPcSt]; rfl
  · change imemOut.2.1.2.2.1 = 0x00000000#32
    rw [hImCmd]
    change (qByteExpand4 (var := QType.interp) (fn := QType.interpFn)
      (.var qget(imemIn.wr_mask_n))).interp = 0x00000000#32
    rw [hImInFields.2.2.2.2, hPcDis.2.2.2.1]; rfl
  · change imemOut.2.1.1 =
      ~~~(qget(inp.coreSt.core.mem.mem_valid) ||| qget(inp.pcGlueSt.psel_sync1))
    rw [hImCmd]; change qget(imemIn.ce_n) = _
    rw [hImInFields.2.2.2.1, hPcDis.2.2.2.2.1, hPcInMv, hPcSt]; rfl
  · intro hAtpg hRstN hARst
    change cNext = qget(inp.coreSt)
    have hTk0 : coreTick = 0#1 := by
      have h : coreTick = (qget(inp.tick_aclk) &&& pcOutCoreClkEn pcOut) := hCTk
      rw [h, hPcDis.2.2.2.2.2, hPcInAtpg, hAtpg, BitVec.and_zero]
    have hR1 : coreRstn = 1#1 := by
      have h : coreRstn =
          ((BitVec.ofBool (qget(inp.a_restart) == 0#1) &&& qget(inp.reset_n)) |||
            qget(inp.cmatpg)) := hCRstn
      rw [h, hRstN, hARst, hAtpg]; rfl
    clear hCTk; subst hTk0
    clear hCRstn; subst hR1
    exact hCNext.trans hCSt

private theorem stepCoresAndGlue4Fn_host_imem_access (inp : CoresAndGlue4In.qtype.interp)
    (j : Fin 4)
    (hEn :
      pcEnSync (qget(inp.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val) = 0#1) :
    let pcJ := qget(inp.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val
    let cJ  := qget(inp.cores).getD (QType.default PicoRv32State.qtype) j.val
    let cmd := (cagImemCmd (evalQFns stepCoresAndGlue4Fn inp)).getD
      (QType.default Bioram1kx32Cmd.qtype) j.val
    cmdA cmd = pcAddrSync1 pcJ ∧
    cmdD cmd = pcWdata pcJ ∧
    cmdGwen cmd = ~~~pcWrStb pcJ ∧
    cmdWen cmd = 0x00000000#32 ∧
    cmdCen cmd = ~~~(qget(cJ.core.mem.mem_valid) ||| pcPselSync1 pcJ) ∧
    (qget(inp.cmatpg) = 0#1 → qget(inp.reset_n) = 1#1 →
      qget(inp.a_restart).extractLsb' j.val 1 = 0#1 →
      (cagCores (evalQFns stepCoresAndGlue4Fn inp)).getD
        (QType.default PicoRv32State.qtype) j.val = cJ) := by
  dsimp only [evalQFns, stepCoresAndGlue4Fn]
  rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : CoresAndGlue4Out.qtype.interp =>
    let pcJ := qget(inp.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val
    let cJ  := qget(inp.cores).getD (QType.default PicoRv32State.qtype) j.val
    let cmd := (cagImemCmd res).getD (QType.default Bioram1kx32Cmd.qtype) j.val
    cmdA cmd = pcAddrSync1 pcJ ∧
    cmdD cmd = pcWdata pcJ ∧
    cmdGwen cmd = ~~~pcWrStb pcJ ∧
    cmdWen cmd = 0x00000000#32 ∧
    cmdCen cmd = ~~~(qget(cJ.core.mem.mem_valid) ||| pcPselSync1 pcJ) ∧
    (qget(inp.cmatpg) = 0#1 → qget(inp.reset_n) = 1#1 →
      qget(inp.a_restart).extractLsb' j.val 1 = 0#1 →
      (cagCores res).getD (QType.default PicoRv32State.qtype) j.val = cJ))
  intro Q hQ
  refine qBind fun s0 hS0 => qBind fun s1 hS1 => qBind fun s2 hS2 => qBind fun s3 hS3 =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qBind fun out hOut => ?_
  apply hQ
  have hMk : ∀ (k : Nat) (s : CoreSliceOut.qtype.interp)
      (hS : s = (QEExpr.bind "anf_arg" (mkCoreSliceIn k (.var inp)) fun a =>
        .ret (.call (stepCoreSliceFn QType.interp QType.interpFn).interp (.var a))).interp),
      let pcK := qget(inp.perCoreGlue).getD (QType.default PerCoreGlueState.qtype)
        (BitVec.ofNat 2 k).toNat
      pcEnSync pcK = 0#1 →
      let cK  := qget(inp.cores).getD (QType.default PicoRv32State.qtype) (BitVec.ofNat 2 k).toNat
      let cmd := csImemCmd s
      cmdA cmd = pcAddrSync1 pcK ∧
      cmdD cmd = pcWdata pcK ∧
      cmdGwen cmd = ~~~pcWrStb pcK ∧
      cmdWen cmd = 0x00000000#32 ∧
      cmdCen cmd = ~~~(qget(cK.core.mem.mem_valid) ||| pcPselSync1 pcK) ∧
      (qget(inp.cmatpg) = 0#1 → qget(inp.reset_n) = 1#1 →
        qget(inp.a_restart).extractLsb' k 1 = 0#1 → csCoreSt s = cK) := by
    intro k s hS pcK hEnK
    let sl : CoreSliceIn.qtype.interp :=
      (BitVec.ofNat 2 k,
       qget(inp.tick_aclk), qget(inp.tick_aclk_neg), qget(inp.reset_n), qget(inp.cmatpg),
       qget(inp.ctl_action_sync), qget(inp.en).extractLsb' k 1,
       qget(inp.clkdiv_restart).extractLsb' k 1, qget(inp.a_restart).extractLsb' k 1,
       qget(inp.use_extclk_aclk).extractLsb' k 1,
       qget(inp.extclk_gpio_aclk).getD 0#5 (BitVec.ofNat 2 k).toNat,
       qget(inp.gpio_in_sync1), qget(inp.gpio_in_maybe_snapped), qget(inp.aggregated_events),
       qget(inp.penable).extractLsb' k 1,
       qget(inp.regfifo_rdata).getD 0#32 0, qget(inp.regfifo_rdata).getD 0#32 1,
       qget(inp.regfifo_rdata).getD 0#32 2, qget(inp.regfifo_rdata).getD 0#32 3,
       qget(inp.regfifo_readable), qget(inp.regfifo_writable),
       qget(inp.apbs_imem).getD (QType.default ApbSlaveIn.qtype) (BitVec.ofNat 2 k).toNat,
       qget(inp.rbif_ramtrm).getD 0#16 (BitVec.ofNat 2 k).toNat,
       qget(inp.imem_rb_q).getD 0#32 (BitVec.ofNat 2 k).toNat,
       qget(inp.dma_ready), qget(inp.dma_owner), qget(inp.dma_rdata),
       qget(inp.cores).getD (QType.default PicoRv32State.qtype) (BitVec.ofNat 2 k).toNat,
       qget(inp.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) (BitVec.ofNat 2 k).toNat,
       qget(inp.imemWrappers).getD (QType.default ImemRamState.qtype) (BitVec.ofNat 2 k).toNat, ())
    have hSEq : s = evalQFns stepCoreSliceFn sl := by
      rw [hS]; dsimp only [QEExpr.interp, QExpr.interp, evalQFns]; rw [mkCoreSliceIn_eq k inp]
    have hR := stepCoreSliceFn_host_imem_access sl (by exact hEnK)
    rw [← hSEq] at hR
    exact hR
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hOut]
  generalize CoresAndGlue4Out.qtype.default = d
  rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  change let pcJ := qget(inp.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val
    let cJ := qget(inp.cores).getD (QType.default PicoRv32State.qtype) j.val
    let cmd := (QVec.cons (csImemCmd s0) (QVec.cons (csImemCmd s1)
      (QVec.cons (csImemCmd s2) (QVec.cons (csImemCmd s3) .nil)))).getD
      (QType.default Bioram1kx32Cmd.qtype) j.val
    cmdA cmd = pcAddrSync1 pcJ ∧
    cmdD cmd = pcWdata pcJ ∧
    cmdGwen cmd = ~~~pcWrStb pcJ ∧
    cmdWen cmd = 0x00000000#32 ∧
    cmdCen cmd = ~~~(qget(cJ.core.mem.mem_valid) ||| pcPselSync1 pcJ) ∧
    (qget(inp.cmatpg) = 0#1 → qget(inp.reset_n) = 1#1 →
      qget(inp.a_restart).extractLsb' j.val 1 = 0#1 →
      (QVec.cons (csCoreSt s0) (QVec.cons (csCoreSt s1)
        (QVec.cons (csCoreSt s2) (QVec.cons (csCoreSt s3) .nil)))).getD
        (QType.default PicoRv32State.qtype) j.val = cJ)
  match j with
  | ⟨0, _⟩ => exact hMk 0 s0 hS0 hEn
  | ⟨1, _⟩ => exact hMk 1 s1 hS1 hEn
  | ⟨2, _⟩ => exact hMk 2 s2 hS2 hEn
  | ⟨3, _⟩ => exact hMk 3 s3 hS3 hEn

private theorem axilFilter_bypass_when_disabled (inp : AxilFilterIn.qtype.interp)
    (hDis : qget(inp.cfg.disable_filter) = 1#1) :
    let out := (qAxilFilter.body QType.interp QType.interpFn).interp inp
    out.1.1.1 = qget(inp.s.aw.addr) ∧
    out.1.2.2.2.1.1 = qget(inp.s.ar.addr) ∧
    out.1.2.1.2.1 = qget(inp.s.w.strb) := by
  dsimp only [qAxilFilter, mkCombE, axilFilterBody, QFns.interp]
  apply qPeel (fun out : AxilFilterOut.qtype.interp =>
    out.1.1.1 = qget(inp.s.aw.addr) ∧
    out.1.2.2.2.1.1 = qget(inp.s.ar.addr) ∧
    out.1.2.1.2.1 = qget(inp.s.w.strb))
  intro Q hQ
  refine qVar fun inp_ hInp => qBind fun alW hAlW => qBind fun alR hAlR =>
    qLet fun awA hAwA => qLet fun arA hArA => qBind fun out hOut => ?_
  apply hQ
  have hAllow1 : ∀ (aE : QExpr QType.interp QType.interpFn (.bits 32))
      (cE : QExpr QType.interp QType.interpFn AxilFilterCfg.qtype),
      cE.interp.2.2.2.1 = 1#1 →
      (axilFilterAllowExpr (var := QType.interp) (fn := QType.interpFn) aE cE).interp = 1#1 := by
    intro aE cE hDisC
    dsimp only [axilFilterAllowExpr]
    apply qPeel (fun r : (QType.bits 1).interp => r = 1#1)
    intro Q' hQ'
    refine qSL fun _ => qLet fun c hC =>
      qSB fun _ => qSB fun _ => qSB fun _ => qSB fun _ => ?_
    apply hQ'
    change (_ ||| (_ ||| (_ ||| (_ ||| c.2.2.2.1)))) = 1#1
    rw [hC, hDisC]
    have hOr1 : ∀ a b c d : BitVec 1, (a ||| (b ||| (c ||| (d ||| 1#1)))) = 1#1 := by decide
    exact hOr1 _ _ _ _
  have hW1 : alW = 1#1 := by rw [hAlW]; exact hAllow1 _ _ (by rw [hInp]; exact hDis)
  have hR1 : alR = 1#1 := by rw [hAlR]; exact hAllow1 _ _ (by rw [hInp]; exact hDis)
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hOut]
  refine ⟨?_, ?_, ?_⟩
  · change awA = qget(inp.s.aw.addr)
    have h : awA = (if alW != 0#1 then qget(inp_.s.aw.addr) else _) := hAwA
    rw [h, hW1, hInp]; rfl
  · change arA = qget(inp.s.ar.addr)
    have h : arA = (if alR != 0#1 then qget(inp_.s.ar.addr) else _) := hArA
    rw [h, hR1, hInp]; rfl
  · change qget(inp_.s.w.strb) = qget(inp.s.w.strb)
    rw [hInp]

private theorem hclkGlue_aw_bodge_0xf (aw : BitVec 32) (hr : BitVec 1) :
    ((qHclkGlue.body QType.interp QType.interpFn).interp (aw, 0xf#4, hr, ())).2.2.1 = aw := rfl

private theorem stepHostAxilTailFn_bypass (inp : HostAxilTailIn.qtype.interp)
    (hDis : qget(inp.disable_filter_mem) = 1#1) :
    (evalQFns stepHostAxilTailFn inp).2.2.1.1.1.1 = qget(inp.memCdcSt.wr.mDom.m_axil_awaddr_reg) ∧
    (evalQFns stepHostAxilTailFn inp).2.2.1.1.2.2.2.1.1 =
      qget(inp.memCdcSt.rd.mDom.m_axil_araddr_reg) ∧
    (evalQFns stepHostAxilTailFn inp).2.2.2.2.1.2.2.2.2.2.2.2.2.1 =
      qget(inp.periCdcSt.rd.mDom.m_axil_araddr_reg) ∧
    (qget(inp.periCdcSt.wr.mDom.m_axil_wstrb_reg) = 0xf#4 →
      (evalQFns stepHostAxilTailFn inp).2.2.2.2.1.2.1 =
        qget(inp.periCdcSt.wr.mDom.m_axil_awaddr_reg)) := by
  dsimp only [evalQFns, stepHostAxilTailFn]
  rw [FastWf.bindQFns_interp, FastWf.bindQFns_interp, FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun out : HostAxilTailOut.qtype.interp =>
    out.2.2.1.1.1.1 = qget(inp.memCdcSt.wr.mDom.m_axil_awaddr_reg) ∧
    out.2.2.1.1.2.2.2.1.1 = qget(inp.memCdcSt.rd.mDom.m_axil_araddr_reg) ∧
    out.2.2.2.2.1.2.2.2.2.2.2.2.2.1 = qget(inp.periCdcSt.rd.mDom.m_axil_araddr_reg) ∧
    (qget(inp.periCdcSt.wr.mDom.m_axil_wstrb_reg) = 0xf#4 →
      out.2.2.2.2.1.2.1 = qget(inp.periCdcSt.wr.mDom.m_axil_awaddr_reg)))
  intro Q hQ
  refine qSL fun _ => qSB fun _ =>
    qBind fun memCdcM hMC => qBind fun periCdcM hPC =>
    qBind fun memCfg hMCfg => qBind fun memFilt hMFilt =>
    qBind fun periCfg hPCfg => qBind fun periFilt hPFilt =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qBind fun hclkO hHclk => qSB fun _ => qBind fun aximO hAximO =>
    qSB fun _ => qSB fun _ => qBind fun brO hBrO => qBind fun out hOut => ?_
  apply hQ
  have hMDis : qget(memCfg.disable_filter) = 1#1 := by rw [hMCfg]; exact hDis
  have hPDis : qget(periCfg.disable_filter) = 1#1 := by rw [hPCfg]; exact hDis
  have hMF : qget(memFilt.m.aw.addr) = qget(memCdcM.m.aw.addr) ∧
      qget(memFilt.m.ar.addr) = qget(memCdcM.m.ar.addr) := by
    rw [hMFilt]; dsimp only [QEExpr.interp, QExpr.interp]
    have h :=
      axilFilter_bypass_when_disabled (qget(memCdcM.m), qget(inp.axim_rsp), memCfg, ()) hMDis
    exact ⟨h.1, h.2.1⟩
  have hPF : qget(periFilt.m.aw.addr) = qget(periCdcM.m.aw.addr) ∧
      qget(periFilt.m.ar.addr) = qget(periCdcM.m.ar.addr) ∧
      qget(periFilt.m.w.strb) = qget(periCdcM.m.w.strb) := by
    rw [hPFilt]; dsimp only [QEExpr.interp, QExpr.interp]
    exact axilFilter_bypass_when_disabled
      (qget(periCdcM.m), qget(inp.bridge_cut_in.axiRsp), periCfg, ()) hPDis
  have hMCFields : qget(memCdcM.m.aw.addr) = qget(inp.memCdcSt.wr.mDom.m_axil_awaddr_reg) ∧
      qget(memCdcM.m.ar.addr) = qget(inp.memCdcSt.rd.mDom.m_axil_araddr_reg) := by
    rw [hMC]; exact ⟨rfl, rfl⟩
  have hPCFields : qget(periCdcM.m.aw.addr) = qget(inp.periCdcSt.wr.mDom.m_axil_awaddr_reg) ∧
      qget(periCdcM.m.ar.addr) = qget(inp.periCdcSt.rd.mDom.m_axil_araddr_reg) ∧
      qget(periCdcM.m.w.strb) = qget(inp.periCdcSt.wr.mDom.m_axil_wstrb_reg) := by
    rw [hPC]; exact ⟨rfl, rfl, rfl⟩
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hOut]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change qget(aximO.axil.aw.addr) = _
    rw [hAximO]; exact hMF.1.trans hMCFields.1
  · change qget(aximO.axil.ar.addr) = _
    rw [hAximO]; exact hMF.2.trans hMCFields.2
  · change qget(brO.araddr) = _
    rw [hBrO]; exact hPF.2.1.trans hPCFields.2.1
  · intro hStrb
    change qget(brO.awaddr) = _
    rw [hBrO]
    change hclkO.2.2.1 = _
    rw [hHclk]
    change ((qHclkGlue.body QType.interp QType.interpFn).interp
      (qget(periFilt.m.aw.addr), qget(periFilt.m.w.strb), qget(inp.ahbm_in.hready), ())).2.2.1 = _
    rw [hPF.1, hPF.2.2, hPCFields.1, hPCFields.2.2, hStrb]
    exact hclkGlue_aw_bodge_0xf _ _

/-! ## 2. Top-Level Theorems (`<= std3`, Strictly O(N) DAG-Preserving) -/

/-- **Idle-Frame State Preservation (`stepBioBdmaOf_idle_frame`, `<= std3`):**
When all four clock ticks are `0` (`BioClockTicks.allZero`) and no async reset is active
(`reset_n = 1#1` and `a_restart = 0#4`), the entire `11,849`-FF `BioBdmaState` is preserved
identically — for arbitrary S6a `adapterMod` and `crossbarMod`. -/
theorem stepBioBdmaOf_idle_frame
    (adapterMod : QSeqModule PicoAxilAdapterIn.qtype PicoAxilAdapterState.qtype
      PicoAxilAdapterOut.qtype)
    (crossbarMod : QSeqModule CrossbarIn.qtype CrossbarState.qtype CrossbarOut.qtype)
    (st : BioBdmaState.qtype.interp)
    (func : BioBdmaFuncIn.qtype.interp)
    (hRstN : qget(func.reset_n) = 1#1)
    (hARst : qget(st.sharedAclkGlue.hostSync.a_restart) = 0#4) :
    ((qBioBdmaOf adapterMod crossbarMod).stepFn st (BioClockTicks.allZero, func, ())).1 = st := by
  dsimp only [QSeqModule.stepFn, qBioBdmaOf, mkSeq, bioBdmaStepFnOf]
  repeat rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : (QType.pair BioBdmaState.qtype BioBdmaOut.qtype).interp => res.1 = st)
  intro Q hQ
  refine
    qFst fun st_ hSt => qSnd fun inp_ hInp =>
    qLet fun tks hTks => qLet fun f hF =>
    qLet fun tkA hTkA => qLet fun tkP hTkP => qLet fun tkH hTkH => qLet fun tkAN hTkAN =>
    qLet fun rstN hRstN' => qSL fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qLet fun sfrNext hSfrNext => qSL fun _ => qSL fun _ =>
    qBind fun cdcL2pIn hL2pIn => qLet fun l2pTup hL2pTup =>
    qFst fun cdcL2pNext hL2pNext => qSL fun _ =>
    qBind fun cdcBldIn hBldIn => qLet fun bldTup hBldTup =>
    qFst fun cdcBldNext hBldNext =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qLet fun pclkNext hPkNext =>
    qBind fun divsOut hDivsOut =>
    qSL fun _ => qSL fun _ => qSL fun _ => qLet fun hsSt hHsSt =>
    qBind fun coresOut hCoresOut =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qLet fun sharedNext hShNext =>
    qBind fun fifosNext hFifosNext =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qLet fun prvNext hPrvNext =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qLet fun cbNext hCbNext =>
    qBind fun tailOut hTailOut =>
    qBind fun stNext hStNext => qSB fun _ => qSB fun _ => ?_
  apply hQ
  have hSt' : st_ = st := hSt; clear hSt; subst st_
  have hInp' : inp_ = (BioClockTicks.allZero, func, ()) := hInp; clear hInp; subst inp_
  have hTks' : tks = BioClockTicks.allZero := hTks; clear hTks; subst tks
  have hF' : f = func := hF; clear hF; subst f
  have hTkA' : tkA = 0#1 := hTkA; clear hTkA; subst tkA
  have hTkP' : tkP = 0#1 := hTkP; clear hTkP; subst tkP
  have hTkH' : tkH = 0#1 := hTkH; clear hTkH; subst tkH
  have hTkAN' : tkAN = 0#1 := hTkAN; clear hTkAN; subst tkAN
  have hRstN1 : rstN = 1#1 := hRstN'.trans hRstN; clear hRstN'; subst rstN
  have hHsSt' : hsSt = qget(st.sharedAclkGlue.hostSync) := hHsSt
  have hSfr : sfrNext = qget(st.sfrBank) := hSfrNext
  have hPrv : prvNext = qget(st.prvAxil) := hPrvNext
  have hCb : cbNext = qget(st.axilDemux) := hCbNext
  have hSh : sharedNext = qget(st.sharedAclkGlue) := hShNext
  have hPk : pclkNext = qget(st.pclkGlue) := hPkNext
  have hL2p : cdcL2pNext = qget(st.cdcL2pBank) := by
    rw [hL2pNext, hL2pTup]
    exact cdcL2pBank_idle qget(st.cdcL2pBank) cdcL2pIn (by rw [hL2pIn]; rfl) (by rw [hL2pIn]; rfl)
  have hBld : cdcBldNext = qget(st.ctlActionAckCdc) := by
    rw [hBldNext, hBldTup]
    exact cdcBlinded_idle qget(st.ctlActionAckCdc) cdcBldIn
      (by rw [hBldIn]; rfl) (by rw [hBldIn]; rfl)
  have hDivs : qget(divsOut.states) = qget(st.dividers) := by
    rw [hDivsOut]
    apply qPeel (fun r : Dividers4Out.qtype.interp => qget(r.states) = qget(st.dividers))
    intro Q' hQ'
    refine qBind fun dIn hDIn => ?_
    apply hQ'
    have hTk : qget(dIn.tick_aclk) = 0#1 := by rw [hDIn]; rfl
    have hDSt : qget(dIn.states) = qget(st.dividers) := by rw [hDIn]; rfl
    exact (stepDividers4Fn_idle dIn hTk).trans hDSt
  have hFifs : fifosNext = qget(st.fifos) := by
    rw [hFifosNext]
    apply qPeel (fun r : (QType.array RegFifoState.qtype 4).interp => r = qget(st.fifos))
    intro Q' hQ'
    refine qBind fun fIn hFIn => ?_
    apply hQ'
    have hTk : qget(fIn.tick_aclk) = 0#1 := by rw [hFIn]; rfl
    have hFSt : qget(fIn.states) = qget(st.fifos) := by rw [hFIn]; rfl
    exact (stepFifos4Fn_idle fIn hTk).trans hFSt
  have hCors : qget(coresOut.cores) = qget(st.cores) ∧
      qget(coresOut.perCoreGlue) = qget(st.perCoreGlue) ∧
      qget(coresOut.imemWrappers) = qget(st.imemWrappers) := by
    rw [hCoresOut]
    apply qPeel (fun r : CoresAndGlue4Out.qtype.interp =>
      qget(r.cores) = qget(st.cores) ∧ qget(r.perCoreGlue) = qget(st.perCoreGlue) ∧
      qget(r.imemWrappers) = qget(st.imemWrappers))
    intro Q' hQ'
    refine qBind fun cIn hCIn => ?_
    apply hQ'
    have hCInF : qget(cIn.tick_aclk) = 0#1 ∧ qget(cIn.tick_aclk_neg) = 0#1 ∧
        qget(cIn.reset_n) = 1#1 ∧ qget(cIn.a_restart) = 0#4 ∧
        qget(cIn.cores) = qget(st.cores) ∧ qget(cIn.perCoreGlue) = qget(st.perCoreGlue) ∧
        qget(cIn.imemWrappers) = qget(st.imemWrappers) := by
      rw [hCIn]
      generalize CoresAndGlue4In.qtype.default = d
      rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, ⟨⟩⟩
      exact ⟨rfl, rfl, rfl,
        by change qget(hsSt.a_restart) = 0#4; rw [hHsSt']; exact hARst, rfl, rfl, rfl⟩
    have hR := stepCoresAndGlue4Fn_idle cIn hCInF.1 hCInF.2.1 hCInF.2.2.1 hCInF.2.2.2.1
    exact ⟨hR.1.trans hCInF.2.2.2.2.1, hR.2.1.trans hCInF.2.2.2.2.2.1,
      hR.2.2.trans hCInF.2.2.2.2.2.2⟩
  have hTail : qget(tailOut.memCdcSt) = qget(st.memCdc) ∧
      qget(tailOut.periCdcSt) = qget(st.periCdc) := by
    rw [hTailOut]
    apply qPeel (fun r : HostAxilTailOut.qtype.interp =>
      qget(r.memCdcSt) = qget(st.memCdc) ∧ qget(r.periCdcSt) = qget(st.periCdc))
    intro Q' hQ'
    refine qBind fun tIn hTIn => ?_
    apply hQ'
    have hTInF : qget(tIn.tick_aclk) = 0#1 ∧ qget(tIn.tick_hclk) = 0#1 ∧
        qget(tIn.reset_n) = 1#1 ∧ qget(tIn.memCdcSt) = qget(st.memCdc) ∧
        qget(tIn.periCdcSt) = qget(st.periCdc) := by
      rw [hTIn]
      generalize HostAxilTailIn.qtype.default = d
      rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hR := stepHostAxilTailFn_idle tIn hTInF.1 hTInF.2.1 hTInF.2.2.1
    exact ⟨hR.1.trans hTInF.2.2.2.1, hR.2.trans hTInF.2.2.2.2⟩
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hStNext]
  generalize BioBdmaState.qtype.default = d
  rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  rcases st with ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, ⟨⟩⟩
  change (qget(coresOut.cores), fifosNext, qget(divsOut.states), cdcBldNext,
    qget(coresOut.imemWrappers), sfrNext, prvNext, cbNext, qget(tailOut.memCdcSt),
    qget(tailOut.periCdcSt), qget(coresOut.perCoreGlue), sharedNext, pclkNext, cdcL2pNext, ()) =
    (c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, ())
  rw [hCors.1, hFifs, hDivs, hBld, hCors.2.2, hSfr, hPrv, hCb, hTail.1, hTail.2,
    hCors.2.1, hSh, hPk, hL2p]
  rfl

/-- Non-vacuity witness for `stepBioBdmaOf_idle_frame` (`<= std3`). -/
theorem stepBioBdmaOf_idle_frame_nonvacuous :
    ∃ (p : BioBdmaState.qtype.interp × BioBdmaFuncIn.qtype.interp),
      p.2.1 = 1#1 ∧
      p.1.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#4 := by
  refine ⟨(QType.default BioBdmaState.qtype,
    qupd(QType.default BioBdmaFuncIn.qtype with reset_n := 1#1)), rfl, rfl⟩

/-- **Top-Level `sfr_cfginfo` APB Readback (`stepBioBdmaOf_sfr_cfginfo_readback`, `<= std3`):**
Reading the main APB port `apbs` at offset `0x004` (`psel = 1, penable = 1, pwrite = 0`) returns
`apbx = { prdata := 0x10000408, pready := 1, pslverr := 0 }` (`4096 B IMEM, 4 cores, 8-deep FIFO`)
for any state, clock ticks, and S6a adapter/crossbar modules. -/
theorem stepBioBdmaOf_sfr_cfginfo_readback
    (adapterMod : QSeqModule PicoAxilAdapterIn.qtype PicoAxilAdapterState.qtype
      PicoAxilAdapterOut.qtype)
    (crossbarMod : QSeqModule CrossbarIn.qtype CrossbarState.qtype CrossbarOut.qtype)
    (st : BioBdmaState.qtype.interp)
    (inp : BioBdmaIn.qtype.interp)
    (hPsel : qget(inp.func.apbs.psel) = 1#1)
    (hPaddr : qget(inp.func.apbs.paddr) = 0x004#12)
    (hPenable : qget(inp.func.apbs.penable) = 1#1)
    (hPwrite : qget(inp.func.apbs.pwrite) = 0#1) :
    ((qBioBdmaOf adapterMod crossbarMod).stepFn st inp).2.2.2.2.1 =
      (0x10000408#32, 1#1, 0#1, ()) := by
  dsimp only [QSeqModule.stepFn, qBioBdmaOf, mkSeq, bioBdmaStepFnOf]
  repeat rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : (QType.pair BioBdmaState.qtype BioBdmaOut.qtype).interp =>
    res.2.2.2.2.1 = (0x10000408#32, 1#1, 0#1, ()))
  intro Q hQ
  refine
    qFst fun st_ hSt => qSnd fun inp_ hInp =>
    qSL fun _ => qLet fun f hF =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qBind fun sfrIn hSfrIn => qLet fun sfrTup hSfrTup =>
    qSL fun _ => qSnd fun sfrOut hSfrOut => qSL fun _ => qLet fun sm hSm => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ => qBind fun out hOut => ?_
  apply hQ
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hOut]
  generalize BioBdmaOut.qtype.default = d
  rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  change qget(sm.apbx) = (0x10000408#32, 1#1, 0#1, ())
  rw [hSm, hSfrOut, hSfrTup, hSt]
  have hApbs : sfrIn.2.1 = qget(inp.func.apbs) := by rw [hSfrIn, hF, hInp]; rfl
  exact bioSfrBank_cfginfo_readback qget(st.sfrBank) sfrIn
    (by change sfrIn.2.1.1 = 1#1; rw [hApbs]; exact hPsel)
    (by change sfrIn.2.1.2.1 = 0x004#12; rw [hApbs]; exact hPaddr)
    (by change sfrIn.2.1.2.2.1 = 1#1; rw [hApbs]; exact hPenable)
    (by change sfrIn.2.1.2.2.2.1 = 0#1; rw [hApbs]; exact hPwrite)

/-- **Top-Level Host IMEM Access & Core Isolation (`stepBioBdmaOf_host_imem_access`, `<= std3`):**
Whenever core `j : Fin 4` is disabled (`en_sync[j] = 0#1`):
1. The pre-`rbspmux` functional `qImemRam` command bus `imem_cmd[j]` drives host
   `host_mem_addr_sync1`, `host_mem_wdata`, active-low `host_mem_wr_stb`, full 32-bit write mask
   `wen = 0x00000000`, and chip-enable `cen = !(mem_valid[j] || psel_sync1)` (reaching the
   `bioram1kx32` hard macro in functional mode `cmatpg = 0#1 ∧ cmbist = 0#1`, as enforced in
   `BioBdmaClosedLoop.stepBioBdmaClosedLoop_host_imem_write`).
2. When `cmatpg = 0#1`, `reset_n = 1#1`, and `a_restart[j] = 0#1`, core `j`'s clock is gated off
   and its entire `1,202`-FF state is preserved identically on every tick. -/
theorem stepBioBdmaOf_host_imem_access
    (adapterMod : QSeqModule PicoAxilAdapterIn.qtype PicoAxilAdapterState.qtype
      PicoAxilAdapterOut.qtype)
    (crossbarMod : QSeqModule CrossbarIn.qtype CrossbarState.qtype CrossbarOut.qtype)
    (st : BioBdmaState.qtype.interp)
    (inp : BioBdmaIn.qtype.interp)
    (j : Fin 4)
    (hEn :
      pcEnSync (qget(st.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val) = 0#1) :
    let res := (qBioBdmaOf adapterMod crossbarMod).stepFn st inp
    let pcJ := qget(st.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val
    let cJ  := qget(st.cores).getD (QType.default PicoRv32State.qtype) j.val
    let cmd := (bioOutImemCmd res.2).getD (QType.default Bioram1kx32Cmd.qtype) j.val
    cmdA cmd = pcAddrSync1 pcJ ∧
    cmdD cmd = pcWdata pcJ ∧
    cmdGwen cmd = ~~~pcWrStb pcJ ∧
    cmdWen cmd = 0x00000000#32 ∧
    cmdCen cmd = ~~~(qget(cJ.core.mem.mem_valid) ||| pcPselSync1 pcJ) ∧
    (qget(inp.func.cmatpg) = 0#1 → qget(inp.func.reset_n) = 1#1 →
      qget(st.sharedAclkGlue.hostSync.a_restart).extractLsb' j.val 1 = 0#1 →
      res.1.1.getD (QType.default PicoRv32State.qtype) j.val = cJ) := by
  dsimp only [QSeqModule.stepFn, qBioBdmaOf, mkSeq, bioBdmaStepFnOf]
  repeat rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : (QType.pair BioBdmaState.qtype BioBdmaOut.qtype).interp =>
    let pcJ := qget(st.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val
    let cJ  := qget(st.cores).getD (QType.default PicoRv32State.qtype) j.val
    let cmd := (bioOutImemCmd res.2).getD (QType.default Bioram1kx32Cmd.qtype) j.val
    cmdA cmd = pcAddrSync1 pcJ ∧
    cmdD cmd = pcWdata pcJ ∧
    cmdGwen cmd = ~~~pcWrStb pcJ ∧
    cmdWen cmd = 0x00000000#32 ∧
    cmdCen cmd = ~~~(qget(cJ.core.mem.mem_valid) ||| pcPselSync1 pcJ) ∧
    (qget(inp.func.cmatpg) = 0#1 → qget(inp.func.reset_n) = 1#1 →
      qget(st.sharedAclkGlue.hostSync.a_restart).extractLsb' j.val 1 = 0#1 →
      res.1.1.getD (QType.default PicoRv32State.qtype) j.val = cJ))
  intro Q hQ
  refine
    qFst fun st_ hSt => qSnd fun inp_ hInp =>
    qSL fun _ => qLet fun f hF =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qLet fun rstN hRstN => qSL fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qLet fun hsSt hHsSt =>
    qBind fun coresOut hCoresOut =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qBind fun stNext hStNext => qSB fun _ => qBind fun out hOut => ?_
  apply hQ
  have hSt' : st_ = st := hSt; clear hSt; subst st_
  have hInp' : inp_ = inp := hInp; clear hInp; subst inp_
  have hF' : f = qget(inp.func) := hF; clear hF; subst f
  have hRstN' : rstN = qget(inp.func.reset_n) := hRstN; clear hRstN; subst rstN
  have hHsSt' : hsSt = qget(st.sharedAclkGlue.hostSync) := hHsSt; clear hHsSt; subst hsSt
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hStNext, hOut]
  generalize BioBdmaState.qtype.default = dSt
  rcases dSt with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  generalize BioBdmaOut.qtype.default = dOut
  rcases dOut with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  change let pcJ := qget(st.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val
    let cJ := qget(st.cores).getD (QType.default PicoRv32State.qtype) j.val
    let cmd := (cagImemCmd coresOut).getD (QType.default Bioram1kx32Cmd.qtype) j.val
    cmdA cmd = pcAddrSync1 pcJ ∧
    cmdD cmd = pcWdata pcJ ∧
    cmdGwen cmd = ~~~pcWrStb pcJ ∧
    cmdWen cmd = 0x00000000#32 ∧
    cmdCen cmd = ~~~(qget(cJ.core.mem.mem_valid) ||| pcPselSync1 pcJ) ∧
    (qget(inp.func.cmatpg) = 0#1 → qget(inp.func.reset_n) = 1#1 →
      qget(st.sharedAclkGlue.hostSync.a_restart).extractLsb' j.val 1 = 0#1 →
      (cagCores coresOut).getD (QType.default PicoRv32State.qtype) j.val = cJ)
  rw [hCoresOut]
  apply qPeel (fun r : CoresAndGlue4Out.qtype.interp =>
    let pcJ := qget(st.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val
    let cJ := qget(st.cores).getD (QType.default PicoRv32State.qtype) j.val
    let cmd := (cagImemCmd r).getD (QType.default Bioram1kx32Cmd.qtype) j.val
    cmdA cmd = pcAddrSync1 pcJ ∧
    cmdD cmd = pcWdata pcJ ∧
    cmdGwen cmd = ~~~pcWrStb pcJ ∧
    cmdWen cmd = 0x00000000#32 ∧
    cmdCen cmd = ~~~(qget(cJ.core.mem.mem_valid) ||| pcPselSync1 pcJ) ∧
    (qget(inp.func.cmatpg) = 0#1 → qget(inp.func.reset_n) = 1#1 →
      qget(st.sharedAclkGlue.hostSync.a_restart).extractLsb' j.val 1 = 0#1 →
      (cagCores r).getD (QType.default PicoRv32State.qtype) j.val = cJ))
  intro Q' hQ'
  refine qBind fun cIn hCIn => ?_
  apply hQ'
  have hCInF : qget(cIn.cmatpg) = qget(inp.func.cmatpg) ∧
      qget(cIn.reset_n) = qget(inp.func.reset_n) ∧
      qget(cIn.a_restart) = qget(st.sharedAclkGlue.hostSync.a_restart) ∧
      qget(cIn.cores) = qget(st.cores) ∧
      qget(cIn.perCoreGlue) = qget(st.perCoreGlue) := by
    rw [hCIn]
    generalize CoresAndGlue4In.qtype.default = d
    rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, ⟨⟩⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hH := stepCoresAndGlue4Fn_host_imem_access cIn j (by rw [hCInF.2.2.2.2]; exact hEn)
  rw [hCInF.1, hCInF.2.1, hCInF.2.2.1, hCInF.2.2.2.1, hCInF.2.2.2.2] at hH
  exact hH

/-- **Top-Level Silicon Wiring Quirk (`bio_bdma.sv:1478`, `<= std3`):**
Setting `disable_filter_mem` (`sfr_config[7] = 1#1`) simultaneously bypasses BOTH `mem_filter`
(on `axim`) AND `peri_filter` (on `bridge_cut`), independent of `disable_filter_peri`
(`sfr_config[6]`) and all four address ranges (`filter_base`, `filter_bounds`, gutters). -/
theorem stepBioBdmaOf_peri_filter_uses_disable_filter_mem
    (adapterMod : QSeqModule PicoAxilAdapterIn.qtype PicoAxilAdapterState.qtype
      PicoAxilAdapterOut.qtype)
    (crossbarMod : QSeqModule CrossbarIn.qtype CrossbarState.qtype CrossbarOut.qtype)
    (st : BioBdmaState.qtype.interp)
    (inp : BioBdmaIn.qtype.interp)
    (hDisMem : qget(st.sfrBank.main.coreFifo.config).extractLsb' 7 1 = 1#1) :
    let out := ((qBioBdmaOf adapterMod crossbarMod).stepFn st inp).2
    out.2.2.2.2.2.2.1.1.1.1 = qget(st.memCdc.wr.mDom.m_axil_awaddr_reg) ∧
    out.2.2.2.2.2.2.1.1.2.2.2.1.1 = qget(st.memCdc.rd.mDom.m_axil_araddr_reg) ∧
    out.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 = qget(st.periCdc.rd.mDom.m_axil_araddr_reg) ∧
    (qget(st.periCdc.wr.mDom.m_axil_wstrb_reg) = 0xf#4 →
      out.2.2.2.2.2.2.2.2.2.2.2.1.2.1 = qget(st.periCdc.wr.mDom.m_axil_awaddr_reg)) := by
  dsimp only [QSeqModule.stepFn, qBioBdmaOf, mkSeq, bioBdmaStepFnOf]
  repeat rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : (QType.pair BioBdmaState.qtype BioBdmaOut.qtype).interp =>
    let out := res.2
    out.2.2.2.2.2.2.1.1.1.1 = qget(st.memCdc.wr.mDom.m_axil_awaddr_reg) ∧
    out.2.2.2.2.2.2.1.1.2.2.2.1.1 = qget(st.memCdc.rd.mDom.m_axil_araddr_reg) ∧
    out.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 = qget(st.periCdc.rd.mDom.m_axil_araddr_reg) ∧
    (qget(st.periCdc.wr.mDom.m_axil_wstrb_reg) = 0xf#4 →
      out.2.2.2.2.2.2.2.2.2.2.2.1.2.1 = qget(st.periCdc.wr.mDom.m_axil_awaddr_reg)))
  intro Q hQ
  refine
    qFst fun st_ hSt => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qBind fun sfrIn _ => qLet fun sfrTup hSfrTup =>
    qSL fun _ => qSnd fun sfrOut hSfrOut => qSL fun _ => qLet fun sm hSm => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qBind fun tailOut hTailOut => qSB fun _ => qSB fun _ => qBind fun out hOut => ?_
  apply hQ
  have hSt' : st_ = st := hSt; clear hSt; subst st_
  have hDis : qget(sm.disableFilterMem) = 1#1 := by
    rw [hSm, hSfrOut, hSfrTup]
    exact (bioSfrBank_disableFilterMem qget(st.sfrBank) sfrIn).trans hDisMem
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hOut]
  generalize BioBdmaOut.qtype.default = d
  rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  change tailOut.2.2.1.1.1.1 = qget(st.memCdc.wr.mDom.m_axil_awaddr_reg) ∧
    tailOut.2.2.1.1.2.2.2.1.1 = qget(st.memCdc.rd.mDom.m_axil_araddr_reg) ∧
    tailOut.2.2.2.2.1.2.2.2.2.2.2.2.2.1 = qget(st.periCdc.rd.mDom.m_axil_araddr_reg) ∧
    (qget(st.periCdc.wr.mDom.m_axil_wstrb_reg) = 0xf#4 →
      tailOut.2.2.2.2.1.2.1 = qget(st.periCdc.wr.mDom.m_axil_awaddr_reg))
  rw [hTailOut]
  dsimp only [QEExpr.interp, QExpr.interp]
  generalize HostAxilTailIn.qtype.default = d
  rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  refine stepHostAxilTailFn_bypass _ ?_
  exact hDis

/-! ## Concrete `qBioBdma` Instantiations (`qPicoAxilAdapter` + `qCrossbar`, `<= std3`) -/

/-- **Concrete Top-Level Idle-Frame Preservation (`stepBioBdma_idle_frame`, `<= std3`):**
When all four clock ticks are `0`, `reset_n = 1#1`, and `a_restart = 0#4`, all `11,849` flip-flops
of the concrete `qBioBdma` module are preserved identically. -/
theorem stepBioBdma_idle_frame
    (st : BioBdmaState.qtype.interp)
    (func : BioBdmaFuncIn.qtype.interp)
    (hRstN : qget(func.reset_n) = 1#1)
    (hARst : qget(st.sharedAclkGlue.hostSync.a_restart) = 0#4) :
    (qBioBdma.stepFn st (BioClockTicks.allZero, func, ())).1 = st :=
  stepBioBdmaOf_idle_frame Axil.Adapter.qPicoAxilAdapter Axil.Crossbar.qCrossbar st func hRstN hARst

/-- Non-vacuity witness for `stepBioBdma_idle_frame`. -/
theorem stepBioBdma_idle_frame_nonvacuous :
    ∃ (st : BioBdmaState.qtype.interp) (func : BioBdmaFuncIn.qtype.interp),
      qget(func.reset_n) = 1#1 ∧
      qget(st.sharedAclkGlue.hostSync.a_restart) = 0#4 ∧
      (qBioBdma.stepFn st (BioClockTicks.allZero, func, ())).1 = st := by
  rcases stepBioBdmaOf_idle_frame_nonvacuous with ⟨⟨st, func⟩, hRstN, hARst⟩
  exact ⟨st, func, hRstN, hARst, stepBioBdma_idle_frame st func hRstN hARst⟩

/-- **Concrete Top-Level `sfr_cfginfo` APB Readback (`stepBioBdma_sfr_cfginfo_readback`,
`<= std3`):** Reading APB offset `0x004` returns `0x10000408` with `pready = 1`, `pslverr = 0`. -/
theorem stepBioBdma_sfr_cfginfo_readback
    (st : BioBdmaState.qtype.interp)
    (inp : BioBdmaIn.qtype.interp)
    (hPsel : qget(inp.func.apbs.psel) = 1#1)
    (hPaddr : qget(inp.func.apbs.paddr) = 0x004#12)
    (hPenable : qget(inp.func.apbs.penable) = 1#1)
    (hPwrite : qget(inp.func.apbs.pwrite) = 0#1) :
    bioOutApbx (qBioBdma.stepFn st inp).2 = (0x10000408#32, 1#1, 0#1, ()) :=
  stepBioBdmaOf_sfr_cfginfo_readback Axil.Adapter.qPicoAxilAdapter Axil.Crossbar.qCrossbar
    st inp hPsel hPaddr hPenable hPwrite

/-- **Concrete Top-Level Host IMEM Access & Core Isolation (`stepBioBdma_host_imem_access`,
`<= std3`):** Pre-`rbspmux` functional `imem_cmd[j]` forwarding plus core clock-gate isolation
(for closed-loop `bioram1kx32` writes under `cmatpg = 0#1 ∧ cmbist = 0#1`, see
`BioBdmaClosedLoop.stepBioBdmaClosedLoop_host_imem_write`). -/
theorem stepBioBdma_host_imem_access
    (st : BioBdmaState.qtype.interp)
    (inp : BioBdmaIn.qtype.interp)
    (j : Fin 4)
    (hEn :
      pcEnSync (qget(st.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val) = 0#1) :
    let res := qBioBdma.stepFn st inp
    let pcJ := qget(st.perCoreGlue).getD (QType.default PerCoreGlueState.qtype) j.val
    let cJ  := qget(st.cores).getD (QType.default PicoRv32State.qtype) j.val
    let cmd := (bioOutImemCmd res.2).getD (QType.default Bioram1kx32Cmd.qtype) j.val
    cmdA cmd = pcAddrSync1 pcJ ∧
    cmdD cmd = pcWdata pcJ ∧
    cmdGwen cmd = ~~~pcWrStb pcJ ∧
    cmdWen cmd = 0x00000000#32 ∧
    cmdCen cmd = ~~~(qget(cJ.core.mem.mem_valid) ||| pcPselSync1 pcJ) ∧
    (qget(inp.func.cmatpg) = 0#1 → qget(inp.func.reset_n) = 1#1 →
      qget(st.sharedAclkGlue.hostSync.a_restart).extractLsb' j.val 1 = 0#1 →
      res.1.1.getD (QType.default PicoRv32State.qtype) j.val = cJ) :=
  stepBioBdmaOf_host_imem_access Axil.Adapter.qPicoAxilAdapter Axil.Crossbar.qCrossbar
    st inp j hEn

/-- **Concrete Top-Level Silicon Wiring Quirk (`bio_bdma.sv:1478`, `<= std3`):**
Setting `disable_filter_mem` (`sfr_config[7] = 1#1`) simultaneously bypasses BOTH `mem_filter`
(on `axim`) AND `peri_filter` (on `bridge_cut`) in `qBioBdma`. -/
theorem stepBioBdma_peri_filter_uses_disable_filter_mem
    (st : BioBdmaState.qtype.interp)
    (inp : BioBdmaIn.qtype.interp)
    (hDisMem : qget(st.sfrBank.main.coreFifo.config).extractLsb' 7 1 = 1#1) :
    let out := (qBioBdma.stepFn st inp).2
    out.2.2.2.2.2.2.1.1.1.1 = qget(st.memCdc.wr.mDom.m_axil_awaddr_reg) ∧
    out.2.2.2.2.2.2.1.1.2.2.2.1.1 = qget(st.memCdc.rd.mDom.m_axil_araddr_reg) ∧
    out.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 = qget(st.periCdc.rd.mDom.m_axil_araddr_reg) ∧
    (qget(st.periCdc.wr.mDom.m_axil_wstrb_reg) = 0xf#4 →
      out.2.2.2.2.2.2.2.2.2.2.2.1.2.1 = qget(st.periCdc.wr.mDom.m_axil_awaddr_reg)) :=
  stepBioBdmaOf_peri_filter_uses_disable_filter_mem Axil.Adapter.qPicoAxilAdapter
    Axil.Crossbar.qCrossbar st inp hDisMem

abbrev ahbmCmdHsize (a : AhbmMasterOut.qtype.interp) := qget(a.cmd.hsize)

private theorem stepHostAxilTailFn_ahbm_hsize_bit2_zero (inp : HostAxilTailIn.qtype.interp) :
    let hsz := ahbmCmdHsize (evalQFns stepHostAxilTailFn inp).2.2.2.1
    hsz.extractLsb' 2 1 = 0#1 ∧
    hsz.extractLsb' 0 2 = qget(inp.bridge_cut_in.ahbCmd.hsize).extractLsb' 0 2 := by
  dsimp only [evalQFns, stepHostAxilTailFn]
  rw [FastWf.bindQFns_interp, FastWf.bindQFns_interp, FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun out : HostAxilTailOut.qtype.interp =>
    let hsz := ahbmCmdHsize out.2.2.2.1
    hsz.extractLsb' 2 1 = 0#1 ∧
    hsz.extractLsb' 0 2 = qget(inp.bridge_cut_in.ahbCmd.hsize).extractLsb' 0 2)
  intro Q hQ
  refine qSL fun _ => qSB fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSB fun _ => qSB fun _ => qSB fun _ =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ =>
    qBind fun ahbmCmd hCmd => qBind fun ahbmO hAhbmO =>
    qSB fun _ => qBind fun out hOut => ?_
  apply hQ
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hOut]
  change (ahbmCmdHsize ahbmO).extractLsb' 2 1 = 0#1 ∧
    (ahbmCmdHsize ahbmO).extractLsb' 0 2 = qget(inp.bridge_cut_in.ahbCmd.hsize).extractLsb' 0 2
  rw [hAhbmO]
  change (qget(ahbmCmd.hsize)).extractLsb' 2 1 = 0#1 ∧
    (qget(ahbmCmd.hsize)).extractLsb' 0 2 = qget(inp.bridge_cut_in.ahbCmd.hsize).extractLsb' 0 2
  rw [hCmd]
  have hMask : ∀ v : BitVec 3,
      (v &&& 0b011#3).extractLsb' 2 1 = 0#1 ∧
      (v &&& 0b011#3).extractLsb' 0 2 = v.extractLsb' 0 2 := by decide
  exact hMask qget(inp.bridge_cut_in.ahbCmd.hsize)

/-- **Top-Level Silicon `ahbm_hsize[2]` Mask (`stepBioBdmaOf_ahbm_hsize_bit2_zero`, `<= std3`):**
Fabricated silicon leaves `peri_axi2ahb.HSIZE[2]` unconnected (`FRONTEND_NOTES.md:194, 207`).
For EVERY state and EVERY input (including `bridge_cut.ahbCmd.hsize[2] = 1`), `ahbm.cmd.hsize[2]`
is masked to `0#1` while bits `[1:0]` pass through identically. -/
theorem stepBioBdmaOf_ahbm_hsize_bit2_zero
    (adapterMod : QSeqModule PicoAxilAdapterIn.qtype PicoAxilAdapterState.qtype
      PicoAxilAdapterOut.qtype)
    (crossbarMod : QSeqModule CrossbarIn.qtype CrossbarState.qtype CrossbarOut.qtype)
    (st : BioBdmaState.qtype.interp)
    (inp : BioBdmaIn.qtype.interp) :
    let hsz := ahbmCmdHsize (bioOutAhbm ((qBioBdmaOf adapterMod crossbarMod).stepFn st inp).2)
    hsz.extractLsb' 2 1 = 0#1 ∧
    hsz.extractLsb' 0 2 = qget(inp.func.bridge_cut.ahbCmd.hsize).extractLsb' 0 2 := by
  dsimp only [QSeqModule.stepFn, qBioBdmaOf, mkSeq, bioBdmaStepFnOf]
  repeat rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  apply qPeel (fun res : (QType.pair BioBdmaState.qtype BioBdmaOut.qtype).interp =>
    let hsz := ahbmCmdHsize (bioOutAhbm res.2)
    hsz.extractLsb' 2 1 = 0#1 ∧
    hsz.extractLsb' 0 2 = qget(inp.func.bridge_cut.ahbCmd.hsize).extractLsb' 0 2)
  intro Q hQ
  refine
    qSL fun _ => qSnd fun inp_ hInp =>
    qSL fun _ => qLet fun f hF =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ =>
    qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qSB fun _ => qSB fun _ => qSB fun _ => qSL fun _ => qSL fun _ => qSL fun _ => qSL fun _ =>
    qBind fun tailOut hTailOut => qSB fun _ => qSB fun _ => qBind fun out hOut => ?_
  apply hQ
  have hInp' : inp_ = inp := hInp; clear hInp; subst inp_
  have hF' : f = qget(inp.func) := hF; clear hF; subst f
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hOut]
  generalize BioBdmaOut.qtype.default = d
  rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  change (ahbmCmdHsize tailOut.2.2.2.1).extractLsb' 2 1 = 0#1 ∧
    (ahbmCmdHsize tailOut.2.2.2.1).extractLsb' 0 2 =
      qget(inp.func.bridge_cut.ahbCmd.hsize).extractLsb' 0 2
  rw [hTailOut]
  dsimp only [QEExpr.interp, QExpr.interp]
  generalize HostAxilTailIn.qtype.default = dT
  rcases dT with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  exact stepHostAxilTailFn_ahbm_hsize_bit2_zero _

/-- **Concrete Silicon `ahbm_hsize[2]` Mask (`stepBioBdma_ahbm_hsize_bit2_zero`, `<= std3`):**
For every state and input in `qBioBdma`, `ahbm.cmd.hsize[2] = 0#1` and bits `[1:0]` pass through
from `bridge_cut.ahbCmd.hsize[1:0]` identically (closing Audit R98 `P1-11`). -/
theorem stepBioBdma_ahbm_hsize_bit2_zero
    (st : BioBdmaState.qtype.interp)
    (inp : BioBdmaIn.qtype.interp) :
    let hsz := ahbmCmdHsize (bioOutAhbm (qBioBdma.stepFn st inp).2)
    hsz.extractLsb' 2 1 = 0#1 ∧
    hsz.extractLsb' 0 2 = qget(inp.func.bridge_cut.ahbCmd.hsize).extractLsb' 0 2 :=
  stepBioBdmaOf_ahbm_hsize_bit2_zero Axil.Adapter.qPicoAxilAdapter Axil.Crossbar.qCrossbar st inp

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaProps
