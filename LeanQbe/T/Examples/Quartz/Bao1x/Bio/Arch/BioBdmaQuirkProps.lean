/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.SharedAclkGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PclkGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaWiring
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdma
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaSfrProps
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaProps
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Baochip-1x BIO Silicon Quirk Proof (`sfr_config[6]` / `disable_filter_peri` Disconnected)
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaQuirkProps`)

Proves end-to-end across the full `11,849`-FF `qBioBdmaOf` and concrete `qBioBdma` top-level
models that flipping `sfr_config[6]` (`disable_filter_peri`, unconnected in fabricated silicon
at `bio_bdma.sv:1478`) has zero observable effect on `bridge_cut`, `axim`, `ahbm`, `bio_gpio_po`,
`bio_gpio_oe`, `irq`, or `imem_cmd` (`<= std3`, `0` `sorry`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaQuirkProps

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.SharedAclkGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PclkGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaWiring
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdma
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaSfrProps
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaProps

public section

private theorem qBind_same_congr {a b : QType} {nm : String}
    {x : QEExpr QType.interp QType.interpFn a}
    {k1 k2 : a.interp → QEExpr QType.interp QType.interpFn b}
    (hk : ∀ u, (k1 u).interp = (k2 u).interp) :
    (QEExpr.bind nm x k1).interp = (QEExpr.bind nm x k2).interp :=
  hk x.interp

private theorem qBind_call_congr {a b : QType} {nm : String}
    {x1 x2 : QEExpr QType.interp QType.interpFn a} {f : QType.interpFn a b}
    (hx : x1.interp = x2.interp) :
    (QEExpr.bind nm x1 fun v => .ret (.call f (.var v))).interp =
      (QEExpr.bind nm x2 fun v => .ret (.call f (.var v))).interp := by
  dsimp only [QEExpr.interp, QExpr.interp]; rw [hx]

private theorem qBind_upd_congr {t1 t3 : QType} {nm : String} {p : QPath}
    {idx : QExpr QType.interp QType.interpFn p.indices}
    {s : QExpr QType.interp QType.interpFn (p.plug t1)}
    {v1 v2 : QExpr QType.interp QType.interpFn t1}
    {k1 k2 : (p.plug t1).interp → QEExpr QType.interp QType.interpFn t3}
    (hk : ∀ u, (k1 u).interp = (k2 u).interp) (hv : v1.interp = v2.interp) :
    (QEExpr.bind nm (QEExpr.upd p idx s v1) k1).interp =
      (QEExpr.bind nm (QEExpr.upd p idx s v2) k2).interp := by
  dsimp only [QEExpr.interp]
  have hU : p.upd s.interp idx.interp (fun _ => v1.interp) =
            p.upd s.interp idx.interp (fun _ => v2.interp) := by rw [hv]
  rw [hU]; exact hk _

private theorem qUpd_congr {t1 : QType} {p : QPath}
    {idx : QExpr QType.interp QType.interpFn p.indices}
    {s : QExpr QType.interp QType.interpFn (p.plug t1)}
    {v1 v2 : QExpr QType.interp QType.interpFn t1}
    (hv : v1.interp = v2.interp) :
    (QEExpr.upd p idx s v1).interp = (QEExpr.upd p idx s v2).interp := by
  dsimp only [QEExpr.interp]; rw [hv]

/-- **Disconnected `sfr_config[6]` (`disable_filter_peri`, `bio_bdma.sv:1478`, `<= std3`):**
Flipping `sfr_config[6]` has zero effect on `bridge_cut`, `axim`, `ahbm`, `bio_gpio_po`,
`bio_gpio_oe`, `irq`, or `imem_cmd` for any state, input, and S6a adapter/crossbar modules. -/
theorem stepBioBdmaOf_disable_filter_peri_ignored
    (adapterMod : QSeqModule PicoAxilAdapterIn.qtype PicoAxilAdapterState.qtype
      PicoAxilAdapterOut.qtype)
    (crossbarMod : QSeqModule CrossbarIn.qtype CrossbarState.qtype CrossbarOut.qtype)
    (st : BioBdmaState.qtype.interp)
    (inp : BioBdmaIn.qtype.interp) :
    let cfg' := qget(st.sfrBank.main.coreFifo.config) ^^^ 0x040#10
    let st' : BioBdmaState.qtype.interp := qupd(st with sfrBank :=
      qupd(qget(st.sfrBank) with main :=
        qupd(qget(st.sfrBank.main) with coreFifo :=
          qupd(qget(st.sfrBank.main.coreFifo) with config := cfg'))))
    let o1 := ((qBioBdmaOf adapterMod crossbarMod).stepFn st  inp).2
    let o2 := ((qBioBdmaOf adapterMod crossbarMod).stepFn st' inp).2
    bioOutBridgeCut o2 = bioOutBridgeCut o1 ∧
    bioOutAxim o2 = bioOutAxim o1 ∧
    bioOutAhbm o2 = bioOutAhbm o1 ∧
    bioOutGpioPo o2 = bioOutGpioPo o1 ∧
    bioOutGpioOe o2 = bioOutGpioOe o1 ∧
    bioOutIrq o2 = bioOutIrq o1 ∧
    bioOutImemCmd o2 = bioOutImemCmd o1 := by
  intro cfg' st' o1 o2
  dsimp only [o1, o2]
  generalize hO2 : ((qBioBdmaOf adapterMod crossbarMod).stepFn st' inp).2 = o2'
  apply qPeelAny (fun res1 : (QType.pair BioBdmaState.qtype BioBdmaOut.qtype).interp =>
    let o1' := res1.2
    qget(o2'.bridge_cut) = qget(o1'.bridge_cut) ∧
    qget(o2'.axim) = qget(o1'.axim) ∧
    qget(o2'.ahbm) = qget(o1'.ahbm) ∧
    qget(o2'.bio_gpio_po) = qget(o1'.bio_gpio_po) ∧
    qget(o2'.bio_gpio_oe) = qget(o1'.bio_gpio_oe) ∧
    qget(o2'.irq) = qget(o1'.irq) ∧
    qget(o2'.imem_cmd) = qget(o1'.imem_cmd))
    ((qBioBdmaOf adapterMod crossbarMod).stepFn st inp)
  intro Q1 hQ1
  dsimp only [QSeqModule.stepFn, qBioBdmaOf, mkSeq, bioBdmaStepFnOf]
  repeat rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  refine
    qFst fun st1 hSt1 => qSnd fun inp1 hInp1 =>
    qLet fun tks1 hTks1 => qLet fun f1 hF1 =>
    qLet fun tkA1 hTkA1 => qLet fun tkP1 hTkP1 => qLet fun tkH1 hTkH1 => qLet fun tkAN1 hTkAN1 =>
    qLet fun rstN1 hRstN1 => qLet fun rst1 hRst1 =>
    qLet fun srEv1 hSrEv1 => qLet fun ctlAck1 hCtlAck1 => qLet fun trap1 hTrap1 =>
    qBind fun dbgPc1 hDbgPc1 => qBind fun fRd1 hFRd1 => qBind fun fLv1 hFLv1 =>
    qLet fun fRdb1 hFRdb1 => qLet fun fWrb1 hFWrb1 =>
    qLet fun agg1 hAgg1 => qLet fun cbM1 hCbM1 =>
    qLet fun dRdy1 hDRdy1 => qLet fun dRd1 hDRd1 => qLet fun dOwn1 hDOwn1 =>
    qBind fun sfrIn1 hSfrIn1 => qLet fun sfrTup1 hSfrTup1 =>
    qSL fun _ => qSnd fun sfrOut1 hSfrOut1 =>
    qSL fun _ => qLet fun sm1 hSm1 => qLet fun sp1 hSp1 =>
    qBind fun l2pIn1 hL2pIn1 => qLet fun l2pTup1 hL2pTup1 =>
    qSL fun _ => qSnd fun l2pOut1 hL2pOut1 =>
    qSB fun _ => qSL fun _ => qSL fun _ =>
    qBind fun pkIn1 hPkIn1 => qLet fun pkTup1 hPkTup1 =>
    qSL fun _ => qSnd fun pkOut1 hPkOut1 => qSL fun _ =>
    qBind fun divsOut1 hDivsOut1 =>
    qLet fun gpSt1 hGpSt1 => qLet fun gpCl1 hGpCl1 =>
    qLet fun gpSn1 hGpSn1 => qLet fun hsSt1 hHsSt1 =>
    qBind fun coresOut1 hCoresOut1 =>
    qBind fun hsIn1 hHsIn1 => qBind fun shIn1 hShIn1 =>
    qLet fun shTup1 hShTup1 => qSL fun _ => qSnd fun shOut1 hShOut1 => qSL fun _ =>
    qSB fun _ => qBind fun prvIn1 hPrvIn1 => qLet fun prvTup1 hPrvTup1 =>
    qSL fun _ => qSnd fun prvOut1 hPrvOut1 => qSL fun _ =>
    qBind fun mCdcM1 hMCdcM1 => qBind fun pCdcM1 hPCdcM1 =>
    qBind fun cbIn1 hCbIn1 => qLet fun cbTup1 hCbTup1 =>
    qSL fun _ => qSnd fun cbOut1 hCbOut1 => qSL fun _ =>
    qBind fun tailOut1 hTailOut1 =>
    qSB fun _ => qSB fun _ => qBind fun out1 hOut1 => ?_
  apply hQ1
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [← hO2]
  apply qPeelAny (fun res2 : (QType.pair BioBdmaState.qtype BioBdmaOut.qtype).interp =>
    let o2 := res2.2
    qget(o2.bridge_cut) = qget(out1.bridge_cut) ∧
    qget(o2.axim) = qget(out1.axim) ∧
    qget(o2.ahbm) = qget(out1.ahbm) ∧
    qget(o2.bio_gpio_po) = qget(out1.bio_gpio_po) ∧
    qget(o2.bio_gpio_oe) = qget(out1.bio_gpio_oe) ∧
    qget(o2.irq) = qget(out1.irq) ∧
    qget(o2.imem_cmd) = qget(out1.imem_cmd))
    ((qBioBdmaOf adapterMod crossbarMod).stepFn st' inp)
  intro Q2 hQ2
  dsimp only [QSeqModule.stepFn, qBioBdmaOf, mkSeq, bioBdmaStepFnOf]
  repeat rw [FastWf.bindQFns_interp]
  dsimp only [QFns.interp]
  refine
    qFst fun st2 hSt2 => qSnd fun inp2 hInp2 =>
    qLet fun tks2 hTks2 => qLet fun f2 hF2 =>
    qLet fun tkA2 hTkA2 => qLet fun tkP2 hTkP2 => qLet fun tkH2 hTkH2 => qLet fun tkAN2 hTkAN2 =>
    qLet fun rstN2 hRstN2 => qLet fun rst2 hRst2 =>
    qLet fun srEv2 hSrEv2 => qLet fun ctlAck2 hCtlAck2 => qLet fun trap2 hTrap2 =>
    qBind fun dbgPc2 hDbgPc2 => qBind fun fRd2 hFRd2 => qBind fun fLv2 hFLv2 =>
    qLet fun fRdb2 hFRdb2 => qLet fun fWrb2 hFWrb2 =>
    qLet fun agg2 hAgg2 => qLet fun cbM2 hCbM2 =>
    qLet fun dRdy2 hDRdy2 => qLet fun dRd2 hDRd2 => qLet fun dOwn2 hDOwn2 =>
    qBind fun sfrIn2 hSfrIn2 => qLet fun sfrTup2 hSfrTup2 =>
    qSL fun _ => qSnd fun sfrOut2 hSfrOut2 =>
    qSL fun _ => qLet fun sm2 hSm2 => qLet fun sp2 hSp2 =>
    qBind fun l2pIn2 hL2pIn2 => qLet fun l2pTup2 hL2pTup2 =>
    qSL fun _ => qSnd fun l2pOut2 hL2pOut2 =>
    qSB fun _ => qSL fun _ => qSL fun _ =>
    qBind fun pkIn2 hPkIn2 => qLet fun pkTup2 hPkTup2 =>
    qSL fun _ => qSnd fun pkOut2 hPkOut2 => qSL fun _ =>
    qBind fun divsOut2 hDivsOut2 =>
    qLet fun gpSt2 hGpSt2 => qLet fun gpCl2 hGpCl2 =>
    qLet fun gpSn2 hGpSn2 => qLet fun hsSt2 hHsSt2 =>
    qBind fun coresOut2 hCoresOut2 =>
    qBind fun hsIn2 hHsIn2 => qBind fun shIn2 hShIn2 =>
    qLet fun shTup2 hShTup2 => qSL fun _ => qSnd fun shOut2 hShOut2 => qSL fun _ =>
    qSB fun _ => qBind fun prvIn2 hPrvIn2 => qLet fun prvTup2 hPrvTup2 =>
    qSL fun _ => qSnd fun prvOut2 hPrvOut2 => qSL fun _ =>
    qBind fun mCdcM2 hMCdcM2 => qBind fun pCdcM2 hPCdcM2 =>
    qBind fun cbIn2 hCbIn2 => qLet fun cbTup2 hCbTup2 =>
    qSL fun _ => qSnd fun cbOut2 hCbOut2 => qSL fun _ =>
    qBind fun tailOut2 hTailOut2 =>
    qSB fun _ => qSB fun _ => qBind fun out2 hOut2 => ?_
  apply hQ2
  rcases st with ⟨c0, c1, c2, c3, c4, sfrSt, c6, c7, c8, c9, c10, c11, c12, c13, ⟨⟩⟩
  have hGetSfr1 : qget(st1.sfrBank) = sfrSt := by rw [hSt1]; rfl
  have hGetSfr2 : qget(st2.sfrBank) = qupd(sfrSt with main :=
      qupd(qget(sfrSt.main) with coreFifo :=
        qupd(qget(sfrSt.main.coreFifo) with config :=
          qget(sfrSt.main.coreFifo.config) ^^^ 0x040#10))) := by rw [hSt2]; rfl
  have hDmaMap : qget(st2.sfrBank.main.dmaFilter.dmareqMap) =
      qget(st1.sfrBank.main.dmaFilter.dmareqMap) := by
    rw [hSt2, hSt1]
    rcases sfrSt with ⟨⟨_, _, _, ⟨⟩⟩, _, ⟨⟩⟩; rfl
  have eSt1 : st1 = (c0, c1, c2, c3, c4, sfrSt, c6, c7, c8, c9, c10, c11, c12, c13, ()) := hSt1
  obtain ⟨s2, eSt2⟩ : ∃ s2 : BioSfrBankState.qtype.interp,
      st2 = (c0, c1, c2, c3, c4, s2, c6, c7, c8, c9, c10, c11, c12, c13, ()) := ⟨_, hSt2⟩
  clear hSt1 hSt2
  have eInp1 : inp1 = inp := hInp1; clear hInp1; subst inp1
  have eInp2 : inp2 = inp := hInp2; clear hInp2; subst inp2
  have eTks : tks2 = tks1 := hTks2.trans hTks1.symm; clear hTks1 hTks2; subst tks2
  have eF : f2 = f1 := hF2.trans hF1.symm; clear hF1 hF2; subst f2
  have eTkA : tkA2 = tkA1 := hTkA2.trans hTkA1.symm; clear hTkA1 hTkA2; subst tkA2
  have eTkP : tkP2 = tkP1 := hTkP2.trans hTkP1.symm; clear hTkP1 hTkP2; subst tkP2
  have eTkH : tkH2 = tkH1 := hTkH2.trans hTkH1.symm; clear hTkH1 hTkH2; subst tkH2
  have eTkAN : tkAN2 = tkAN1 := hTkAN2.trans hTkAN1.symm; clear hTkAN1 hTkAN2; subst tkAN2
  have eRstN : rstN2 = rstN1 := hRstN2.trans hRstN1.symm; clear hRstN1 hRstN2; subst rstN2
  have eRst : rst2 = rst1 := hRst2.trans hRst1.symm; clear hRst1 hRst2; subst rst2
  have eSrEv : srEv2 = srEv1 := by
    rw [hSrEv2, hSrEv1]
    exact congrArg (fun m => evalQFns bioDmareqStatFn (qget(f1.dmareq), m)) hDmaMap
  clear hSrEv1 hSrEv2 hDmaMap; subst srEv2
  have eCtlAck : ctlAck2 = ctlAck1 := by rw [hCtlAck2, hCtlAck1, eSt2, eSt1]; rfl
  clear hCtlAck1 hCtlAck2; subst ctlAck2
  have eTrap : trap2 = trap1 := by rw [hTrap2, hTrap1, eSt2, eSt1]; rfl
  clear hTrap1 hTrap2; subst trap2
  have eDbgPc : dbgPc2 = dbgPc1 := by
    rw [hDbgPc2, hDbgPc1, eSt2, eSt1]
    repeat (first | refine qBind_upd_congr (fun _ => ?_) rfl | exact qUpd_congr rfl | rfl)
  clear hDbgPc1 hDbgPc2; subst dbgPc2
  have eFRd : fRd2 = fRd1 := by
    rw [hFRd2, hFRd1, eSt2, eSt1]
    repeat (first | refine qBind_upd_congr (fun _ => ?_) rfl | exact qUpd_congr rfl | rfl)
  clear hFRd1 hFRd2; subst fRd2
  have eFLv : fLv2 = fLv1 := by
    rw [hFLv2, hFLv1, eSt2, eSt1]
    repeat (first | refine qBind_upd_congr (fun _ => ?_) rfl | exact qUpd_congr rfl | rfl)
  clear hFLv1 hFLv2; subst fLv2
  have eFRdb : fRdb2 = fRdb1 := by rw [hFRdb2, hFRdb1, eSt2, eSt1]; rfl
  clear hFRdb1 hFRdb2; subst fRdb2
  have eFWrb : fWrb2 = fWrb1 := by rw [hFWrb2, hFWrb1, eSt2, eSt1]; rfl
  clear hFWrb1 hFWrb2; subst fWrb2
  have eAgg : agg2 = agg1 := by rw [hAgg2, hAgg1, eSt2, eSt1]; rfl
  clear hAgg1 hAgg2; subst agg2
  have eCbM : cbM2 = cbM1 := by rw [hCbM2, hCbM1, eSt2, eSt1]; rfl
  clear hCbM1 hCbM2; subst cbM2
  have eDRdy : dRdy2 = dRdy1 := by rw [hDRdy2, hDRdy1, eSt2, eSt1]; rfl
  clear hDRdy1 hDRdy2; subst dRdy2
  have eDRd : dRd2 = dRd1 := hDRd2.trans hDRd1.symm; clear hDRd1 hDRd2; subst dRd2
  have eDOwn : dOwn2 = dOwn1 := by rw [hDOwn2, hDOwn1, eSt2, eSt1]; rfl
  clear hDOwn1 hDOwn2; subst dOwn2
  have eSfrIn : sfrIn2 = sfrIn1 := by
    rw [hSfrIn2, hSfrIn1, eSt2, eSt1]
    repeat (first | refine qBind_upd_congr (fun _ => ?_) rfl | exact qUpd_congr rfl | rfl)
  clear hSfrIn1 hSfrIn2; subst sfrIn2
  have hSfrIg := bioSfrBank_ignore_bit6 sfrSt sfrIn1
  dsimp only [] at hSfrIg
  have hSfrTup1' : sfrTup1 = qBioSfrBank.stepFn sfrSt sfrIn1 := by
    rw [hSfrTup1]
    change qBioSfrBank.stepFn qget(st1.sfrBank) sfrIn1 = _
    rw [hGetSfr1]
  have hSfrTup2' : sfrTup2 = qBioSfrBank.stepFn
      (qupd(sfrSt with main :=
        qupd(qget(sfrSt.main) with coreFifo :=
          qupd(qget(sfrSt.main.coreFifo) with config :=
            qget(sfrSt.main.coreFifo.config) ^^^ 0x040#10)))) sfrIn1 := by
    rw [hSfrTup2]
    change qBioSfrBank.stepFn qget(st2.sfrBank) sfrIn1 = _
    rw [hGetSfr2]
  have hSp1' : sp1 = sfrOut1.2.1 := hSp1
  have hSp2' : sp2 = sfrOut2.2.1 := hSp2
  have hSm1' : sm1 = sfrOut1.1 := hSm1
  have hSm2' : sm2 = sfrOut2.1 := hSm2
  rw [← hSfrTup1', ← hSfrTup2', ← hSfrOut1, ← hSfrOut2,
    ← hSp1', ← hSp2', ← hSm1', ← hSm2'] at hSfrIg
  rcases hSfrIg with ⟨hSpEq, hSmUpd⟩
  clear hSfrTup1 hSfrTup2 hSfrTup1' hSfrTup2' hSfrOut1 hSfrOut2
  clear hSp1 hSp2 hSp1' hSp2' hSm1 hSm2 hSm1' hSm2' hGetSfr1 hGetSfr2
  subst sp2
  generalize hSm2A : sm2.1 = a2
  generalize hSm2D : sm2.2.2.2.2.2.2.2.2.2.1 = d2
  rw [hSm2A, hSm2D] at hSmUpd
  clear hSm2A hSm2D
  rcases sm1 with ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17,
    m18, m19, m20, m21, m22, m23, m24, m25, m26, m27, m28, m29, m30, m31, m32, m33, m34, m35, m36,
    m37, m38, m39, m40, ⟨⟩⟩
  have hSm2Eq : sm2 = (a2, m1, m2, m3, m4, m5, m6, m7, m8, d2, m10, m11, m12, m13, m14, m15, m16,
      m17, m18, m19, m20, m21, m22, m23, m24, m25, m26, m27, m28, m29, m30, m31, m32, m33, m34,
      m35, m36, m37, m38, m39, m40, ()) := hSmUpd
  clear hSmUpd
  have eL2pIn : l2pIn2 = l2pIn1 := by
    rw [hL2pIn2, hL2pIn1, hSm2Eq]
    repeat (first | refine qBind_upd_congr (fun _ => ?_) rfl | refine qBind_same_congr fun _ => ?_
                  | exact qUpd_congr rfl | rfl)
  clear hL2pIn1 hL2pIn2; subst l2pIn2
  have eL2pOut : l2pOut2 = l2pOut1 := by
    rw [hL2pOut2, hL2pTup2, hL2pOut1, hL2pTup1]
    exact congrArg (fun s => (qCdcL2pBank.stepFn s l2pIn1).2) (by rw [eSt2, eSt1]; rfl)
  clear hL2pOut1 hL2pOut2 hL2pTup1 hL2pTup2; subst l2pOut2
  have ePkIn : pkIn2 = pkIn1 := by
    rw [hPkIn2, hPkIn1, hSm2Eq, eSt2, eSt1]
    repeat (first | refine qBind_upd_congr (fun _ => ?_) rfl | exact qUpd_congr rfl | rfl)
  clear hPkIn1 hPkIn2; subst pkIn2
  have ePkOut : pkOut2 = pkOut1 := by
    rw [hPkOut2, hPkTup2, hPkOut1, hPkTup1]
    exact congrArg (fun s => (qPclkGlue.stepFn s pkIn1).2) (by rw [eSt2, eSt1]; rfl)
  clear hPkOut1 hPkOut2 hPkTup1 hPkTup2; subst pkOut2
  have eDivsOut : divsOut2 = divsOut1 := by
    rw [hDivsOut2, hDivsOut1, hSm2Eq, eSt2, eSt1]
    refine qBind_call_congr ?_
    repeat (first | refine qBind_upd_congr (fun _ => ?_) rfl | exact qUpd_congr rfl | rfl)
  clear hDivsOut1 hDivsOut2; subst divsOut2
  have eGpSt : gpSt2 = gpSt1 := by rw [hGpSt2, hGpSt1, eSt2, eSt1]; rfl
  clear hGpSt1 hGpSt2; subst gpSt2
  have eGpCl : gpCl2 = gpCl1 := by rw [hGpCl2, hGpCl1, hSm2Eq]; rfl
  clear hGpCl1 hGpCl2; subst gpCl2
  have eGpSn : gpSn2 = gpSn1 := by rw [hGpSn2, hGpSn1, hSm2Eq]; rfl
  clear hGpSn1 hGpSn2; subst gpSn2
  have eHsSt : hsSt2 = hsSt1 := by rw [hHsSt2, hHsSt1, eSt2, eSt1]; rfl
  clear hHsSt1 hHsSt2; subst hsSt2
  have eCoresOut : coresOut2 = coresOut1 := by
    rw [hCoresOut2, hCoresOut1, hSm2Eq, eSt2, eSt1]
    refine qBind_call_congr ?_
    repeat (first | refine qBind_upd_congr (fun _ => ?_) rfl | exact qUpd_congr rfl | rfl)
  clear hCoresOut1 hCoresOut2; subst coresOut2
  have eHsIn : hsIn2 = hsIn1 := by
    rw [hHsIn2, hHsIn1, hSm2Eq]
    repeat (first | refine qBind_upd_congr (fun _ => ?_) rfl | refine qBind_same_congr fun _ => ?_
                  | exact qUpd_congr rfl | rfl)
  clear hHsIn1 hHsIn2; subst hsIn2
  have eShIn : shIn2 = shIn1 := by
    rw [hShIn2, hShIn1, hSm2Eq]
    repeat (first | refine qBind_upd_congr (fun _ => ?_) rfl | exact qUpd_congr rfl | rfl)
  clear hShIn1 hShIn2; subst shIn2
  have eShOut : shOut2 = shOut1 := by
    rw [hShOut2, hShTup2, hShOut1, hShTup1]
    exact congrArg (fun s => (qSharedAclkGlue.stepFn s shIn1).2) (by rw [eSt2, eSt1]; rfl)
  clear hShOut1 hShOut2 hShTup1 hShTup2; subst shOut2
  have ePrvIn : prvIn2 = prvIn1 := hPrvIn2.trans hPrvIn1.symm
  clear hPrvIn1 hPrvIn2; subst prvIn2
  have ePrvOut : prvOut2 = prvOut1 := by
    rw [hPrvOut2, hPrvTup2, hPrvOut1, hPrvTup1]
    exact congrArg (fun s => (adapterMod.stepFn s prvIn1).2) (by rw [eSt2, eSt1]; rfl)
  clear hPrvOut1 hPrvOut2 hPrvTup1 hPrvTup2; subst prvOut2
  have eMCdcM : mCdcM2 = mCdcM1 := by
    rw [hMCdcM2, hMCdcM1, eSt2, eSt1]
    repeat (first | refine qBind_upd_congr (fun _ => ?_) rfl | refine qBind_same_congr fun _ => ?_
                  | exact qUpd_congr rfl | rfl)
  clear hMCdcM1 hMCdcM2; subst mCdcM2
  have ePCdcM : pCdcM2 = pCdcM1 := by
    rw [hPCdcM2, hPCdcM1, eSt2, eSt1]
    repeat (first | refine qBind_upd_congr (fun _ => ?_) rfl | refine qBind_same_congr fun _ => ?_
                  | exact qUpd_congr rfl | rfl)
  clear hPCdcM1 hPCdcM2; subst pCdcM2
  have eCbIn : cbIn2 = cbIn1 := hCbIn2.trans hCbIn1.symm
  clear hCbIn1 hCbIn2; subst cbIn2
  have eCbOut : cbOut2 = cbOut1 := by
    rw [hCbOut2, hCbTup2, hCbOut1, hCbTup1]
    exact congrArg (fun s => (crossbarMod.stepFn s cbIn1).2) (by rw [eSt2, eSt1]; rfl)
  clear hCbOut1 hCbOut2 hCbTup1 hCbTup2; subst cbOut2
  have eTailOut : tailOut2 = tailOut1 := by
    rw [hTailOut2, hTailOut1, hSm2Eq, eSt2, eSt1]
    refine qBind_call_congr ?_
    repeat (first | refine qBind_upd_congr (fun _ => ?_) rfl | exact qUpd_congr rfl | rfl)
  clear hTailOut1 hTailOut2; subst tailOut2
  dsimp only [QEExpr.interp, QExpr.interp]
  rw [hOut1, hOut2]
  generalize BioBdmaOut.qtype.default = d
  rcases d with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Concrete Disconnected `sfr_config[6]` (`disable_filter_peri`, `bio_bdma.sv:1478`,
`<= std3`):** Flipping `sfr_config[6]` has zero effect on `bridge_cut`, `axim`, `ahbm`,
`bio_gpio_po`, `bio_gpio_oe`, `irq`, or `imem_cmd` in the concrete `11,849`-FF `qBioBdma`
top-level module. -/
theorem stepBioBdma_disable_filter_peri_ignored
    (st : BioBdmaState.qtype.interp)
    (inp : BioBdmaIn.qtype.interp) :
    let cfg' := qget(st.sfrBank.main.coreFifo.config) ^^^ 0x040#10
    let st' : BioBdmaState.qtype.interp := qupd(st with sfrBank :=
      qupd(qget(st.sfrBank) with main :=
        qupd(qget(st.sfrBank.main) with coreFifo :=
          qupd(qget(st.sfrBank.main.coreFifo) with config := cfg'))))
    let o1 := (qBioBdma.stepFn st  inp).2
    let o2 := (qBioBdma.stepFn st' inp).2
    bioOutBridgeCut o2 = bioOutBridgeCut o1 ∧
    bioOutAxim o2 = bioOutAxim o1 ∧
    bioOutAhbm o2 = bioOutAhbm o1 ∧
    bioOutGpioPo o2 = bioOutGpioPo o1 ∧
    bioOutGpioOe o2 = bioOutGpioOe o1 ∧
    bioOutIrq o2 = bioOutIrq o1 ∧
    bioOutImemCmd o2 = bioOutImemCmd o1 :=
  stepBioBdmaOf_disable_filter_peri_ignored Axil.Adapter.qPicoAxilAdapter Axil.Crossbar.qCrossbar
    st inp

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaQuirkProps
