/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.PipeStepPreserve
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.ICacheCoh
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.DCacheCoh
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

public section

/-!
# Baochip-1x Auxiliary Pipeline Invariant & Full Closed-Loop Core Invariant Preservation
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.PipeAuxPreserve`)

100% Kraken-free (`0` `Kraken.*` imports, `<= std3`, `0` `sorry`, `0` `native_decide`,
`0` `bv_decide`, `0` warnings) 1-step preservation of `PipeAuxInv` (`pipeAuxInv_preserve`)
and the bundled full closed-loop core inductive invariant `FullCoreInv`
(`fullCoreInv_of_cleanEntry`, `fullCoreInv_preserve`) across live `CoreBusStep`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

open LeanQbe.T.Examples.Quartz Elab Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc AxiTypes AxiFabric CramAxiSoc
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv Core
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify QuartzSimp SramModel
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs DecodeSpecs DatapathIsaSpecs CoreStageSpecs
  CacheSpecs DebugSpecs CsrMmuSpecs PipeArbFetchRegSpecs Rv32DatapathRef
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants Rv32IsaSpec CoreInv CoreBridge
  CoreInvConcrete CoreInvPreservation CoreRefinesStep

/-! ## 1. BitVec, `MulDiv`, and `DataCache` Unit Helpers -/

private theorem fin4_cases (w : Fin 4) :
    w = ⟨0, by decide⟩ ∨ w = ⟨1, by decide⟩ ∨ w = ⟨2, by decide⟩ ∨ w = ⟨3, by decide⟩ := by
  rcases w with ⟨n, hn⟩
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private theorem qvec4Get_eq_qvecGet {α : Type} : ∀ (v : QVec α 4) (w : Fin 4),
    qvec4Get v w = qvecGet v w
  | .cons _ (.cons _ (.cons _ (.cons _ .nil))), w => by
      rcases fin4_cases w with rfl | rfl | rfl | rfl <;> rfl

private theorem bv32_f3_lo2 (inst : BitVec 32) :
    (inst.extractLsb' 12 3).extractLsb' 0 2 = inst.extractLsb' 12 2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 3 by omega]

private theorem bv32_lo12_lo2 (addr : BitVec 32) :
    (addr.extractLsb' 0 12).extractLsb' 0 2 = addr.extractLsb' 0 2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem bv32_lo12_hi10 (addr : BitVec 32) :
    (addr.extractLsb' 0 12).extractLsb' 2 10 = addr.extractLsb' 2 10 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem bv32_set_word_eq_2_10 (addr : BitVec 32) :
    (addr.extractLsb' 5 7 ++ addr.extractLsb' 2 3) = addr.extractLsb' 2 10 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases h3 : i < 3
  · simp [h3]
  · simp [h3, show i - 3 < 7 by omega, show 5 + (i - 3) = 2 + i by omega]

private theorem bv32_wordAlign_extract (x : BitVec 32) (lo len : Nat) (hlo : 2 ≤ lo)
    (hhi : lo + len ≤ 32) : (wordAlign32 x).extractLsb' lo len = x.extractLsb' lo len := by
  unfold wordAlign32; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_and]
  have hM : (4294967292#32 : BitVec 32).getLsbD (lo + i) = true := by
    have hEq : (4294967292#32 : BitVec 32) = ~~~3#32 := by decide
    simp only [hEq, BitVec.getLsbD_not, show lo + i < 32 by omega, decide_true, Bool.true_and]
    have h3 : (3#32 : BitVec 32).getLsbD (lo + i) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat]
      exact Nat.testBit_lt_two_pow (by
        have : 2 ^ 2 ≤ 2 ^ (lo + i) := Nat.pow_le_pow_right (by omega) (by omega); omega)
    rw [h3]; rfl
  rw [hM, Bool.and_true]

private theorem wordAlign32_eq_of_parts {a b : BitVec 32}
    (hTag : a.extractLsb' 12 20 = b.extractLsb' 12 20)
    (hLo : a.extractLsb' 2 10 = b.extractLsb' 2 10) :
    wordAlign32 a = wordAlign32 b := by
  unfold wordAlign32; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and]
  by_cases h2 : i < 2
  · have hZ : (4294967292#32 : BitVec 32).getLsbD i = false := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide
    simp [hZ]
  · by_cases h12 : i < 12
    · have hb := congrArg (fun x : BitVec 10 => x.getLsbD (i - 2)) hLo
      simp only [BitVec.getLsbD_extractLsb', show i - 2 < 10 by omega, decide_true,
        Bool.true_and, show 2 + (i - 2) = i by omega] at hb
      rw [hb]
    · have hb := congrArg (fun x : BitVec 20 => x.getLsbD (i - 12)) hTag
      simp only [BitVec.getLsbD_extractLsb', show i - 12 < 20 by omega, decide_true,
        Bool.true_and, show 12 + (i - 12) = i by omega] at hb
      rw [hb]

private theorem lsuByteMask_ne_zero (vaLo2 sz : BitVec 2) :
    Lsu.lsuByteMaskMod.eval (vaLo2, sz, ()) ≠ 0#4 := by
  revert vaLo2 sz; decide

private theorem bv4_and_full_ne_zero (m : BitVec 4) (h : m ≠ 0#4) : (m &&& 0xF#4) ≠ 0#4 := by
  have hEq : (m &&& 0xF#4) = m := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_and, show (0xF#4 : BitVec 4).getLsbD i = true by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> decide]
  rw [hEq]; exact h

private theorem divSigns_eq_of_fields (a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : BitVec 1)
    (exDiv i13 s1 s2 : BitVec 1) (r1 r2 : BitVec 32) :
    (MulDiv.divSigns (var := QType.interp) (fn := QType.interpFn)
      (.var (a1, a2, a3, a4, a5, exDiv, i13, s1, s2, r1, r2, ()))).interp =
    (MulDiv.divSigns (var := QType.interp) (fn := QType.interpFn)
      (.const (b1, b2, b3, b4, b5, exDiv, i13, s1, s2, r1, r2, ()))).interp := by
  dsimp only [MulDiv.divSigns, MulDiv.DivRegsIn.qtype, MulDiv.DivSignsOut.qtype,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct, QType.interp]

private theorem dcacheMemCoherent_toBase {s : CoreBridge.CoreWithRams} {mem : PhysMem}
    (h : DCacheMemCoherent s mem true) : DCacheMemCoherent s mem false :=
  { validDataCoherent := h.validDataCoherent
    activeLoaderCoherent := h.activeLoaderCoherent
    s2mWriteInM2 := fun hV hW => ⟨(h.s2mWriteInM2 hV hW).1, fun hc => absurd hc (by decide)⟩
    m2sWriteInM2 := fun hV hW => ⟨(h.m2sWriteInM2 hV hW).1, fun hc => absurd hc (by decide)⟩ }

private theorem syncRam_unmasked_noWr {aW dW mW : Nat}
    {cmd : (Ram1w1rsCmd aW dW mW).interp} {r r' : SramModel.SyncRamState aW dW}
    (h : SramModel.SyncRamStep SramModel.expandUnmasked cmd r r')
    (hEn0 : qget(cmd.wr.wr_en) = 0#1) (a : BitVec aW) : r'.mem a = r.mem a := by
  have hm := h.1 a
  have hNe : ramWrEn (ramCmdWr cmd) ≠ 1#1 := by
    have h0 : ramWrEn (ramCmdWr cmd) = 0#1 := hEn0
    rw [h0]; decide
  simp [hNe] at hm; exact hm

private theorem dcacheWbComb_p2Ldr_invalid (inp : DataCache.DCacheWbCombIn.interp)
    (hWb0 : inp.2.1 = 0#1) : (DataCache.dcacheWbCombMod.eval inp).2.2.1.2.2.1 = 0#1 := by
  rcases inp with ⟨st, wbV, stData, mcRdy, mrV, mrD, mrE, ⟨⟩⟩; dsimp only at hWb0; subst hWb0
  change (0#1 &&& _) = 0#1; simp

private theorem dcacheWbComb_m2_p2Ldr_props (inp : DataCache.DCacheWbCombIn.interp)
    (hWbV : inp.2.1 = 1#1) (hNotIo : inp.1.2.1.2.1 = 0#1) (hNoPage : inp.1.2.1.2.2.1 = 0#1)
    (hAllowR : inp.1.2.1.2.2.2.1 = 1#1) (hAllowW : inp.1.2.1.2.2.2.2.1 = 1#1)
    (hNoExc : inp.1.2.1.2.2.2.2.2.1 = 0#1) (hNoRef : inp.1.2.1.2.2.2.2.2.2.1 = 0#1)
    (hNoLrsc : inp.1.2.2.1.2.1.2.2.1 = 0#1) (hNoAmo : inp.1.2.2.1.2.1.2.2.2.1 = 0#1)
    (hAligned : inp.1.2.2.1.2.2.2.2.1 = 0#1)
    (hNoTagErr : (inp.1.2.2.1.2.2.2.2.2.1 &&& inp.1.2.2.1.2.2.1) = 0#4)
    (hLdr0 : inp.1.2.2.2.1.2.2.2.2.2.2.2.1 = 0#1) :
    let out := DataCache.dcacheWbCombMod.eval inp
    (out.2.2.1.2.2.1 = 1#1 →
      inp.1.2.2.1.2.1.1 = 0#1 ∧ out.1.2.2.2.1 = 1#1 ∧ out.1.2.2.2.2.2.2.2.2.2.2.1 = 0#1) ∧
    (inp.1.2.2.1.2.1.1 = 1#1 →
      out.2.2.1.2.1 = 0#1 ∧ out.2.2.1.2.2.2.1 = 0#1 ∧ out.2.2.1.2.2.2.2.1 = 0#1) := by
  rcases inp with ⟨⟨sA, ⟨phys, isIo, isPg, aR, aW, mExc, mRef, ⟨⟩⟩,
    ⟨ways, ⟨wr, sz, lrsc, isAmo, aSwp, aAlu, ⟨⟩⟩, tErrs, cols, unal, wHits, mask, ⟨⟩⟩,
    ⟨amoR, amoV, flW, flC, flS, lrRes, mcS, lVld, lCnt, lWays, lErr, lVldP, ⟨⟩⟩, ⟨⟩⟩,
    wbV, stData, mcRdy, mrV, mrD, mrE, ⟨⟩⟩
  dsimp only at hWbV hNotIo hNoPage hAllowR hAllowW hNoExc hNoRef hNoLrsc hNoAmo hAligned
  dsimp only at hNoTagErr hLdr0
  subst hWbV hNotIo hNoPage hAllowR hAllowW hNoExc hNoRef hNoLrsc hNoAmo hAligned hLdr0
  dsimp only [QCombModule.eval, DataCache.dcacheWbCombMod, DataCache.dcacheWbCombFn,
    DataCache.dcacheWbCombBody, Mmu.dtlbFault, DataCache.DCacheWbCombIn,
    DataCache.DCacheWbCombInRec.qtype, DataCache.DCacheWbCombOut,
    DataCache.DCacheWbCombOutRec.qtype, DataCache.DCacheCpuOut, DataCache.DCacheCpuOutRec.qtype,
    DataCache.DCacheMemCmdOut, DataCache.DCacheMemCmdOutRec.qtype, DataCache.DCacheWbInternal,
    DataCache.DCacheWbInternalRec.qtype, DataCache.DataCacheState,
    DataCache.DataCacheStateRec.qtype, DataCache.DCacheStageA, DataCache.DCacheStageARec.qtype,
    DataCache.DCacheMmuRsp, DataCache.DCacheMmuRspRec.qtype, DataCache.DCacheStageB,
    DataCache.DCacheStageBRec.qtype, DataCache.DCacheCtrl, DataCache.DCacheCtrlRec.qtype,
    Lsu.LsuDcReq, Lsu.LsuDcReqRec.qtype, Mmu.DtlbFaultOut.qtype, QExpr.bfalse, QExpr.btrue,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct, QType.interp]
  rw [hNoTagErr]
  simp only [show (0#4 == 0#4) = true by decide, show (1#1 == 0#1) = false by decide,
    show (0#1 == 0#1) = true by decide, show (0#1 != 0#1) = false by decide, bv1_ofBool_true,
    bv1_ofBool_false, bv1_zero_and, bv1_and_zero, bv1_one_and, bv1_and_one, bv1_zero_or,
    bv1_or_zero, Bool.false_eq_true, ↓reduceIte]
  constructor
  · intro hLdr1
    rcases bv1_cases wr with rfl | rfl
    · have hMiss : wHits = 0#4 := by
        by_cases h0 : wHits = 0#4; exact h0
        simp [beq_false_of_ne h0] at hLdr1
      subst hMiss; simp
    · rw [bv1_or_one] at hLdr1; simp at hLdr1
  · intro hWr1; subst hWr1; exact ⟨by first | rfl | trivial, by first | rfl | trivial,
      by first | rfl | trivial⟩

private theorem dcacheNext_dataWr_of_ldr0 (inp : DataCache.DCacheNextIn.interp)
    (hRst0 : inp.1 = 0#1)
    (hLdr0 : (DataCache.DataCacheStateRec.ofQ inp.2.1).ctrl.loaderValid = 0#1) :
    let out := DataCache.dcacheNextMod.eval inp
    let st := DataCache.DataCacheStateRec.ofQ inp.2.1
    let p2 := inp.2.2.1
    let wb := inp.2.2.2.2.2.1
    let cpuCacheWr : BitVec 1 :=
      wb.1 &&& (BitVec.ofBool (st.stageBMmu.isIoAccess == 0#1) &&&
        (st.stageB.req.wr &&& (BitVec.ofBool (BitVec.ofBool (st.stageB.waysHits == 0#4) == 0#1) &&&
          (BitVec.ofBool (p2.2.2.2.1 == 0#1) &&& (BitVec.ofBool (p2.2.2.2.2.1 == 0#1) &&&
            BitVec.ofBool (p2.2.1 == 0#1))))))
    ∀ w : Fin 4,
      qget((qvecGet out.2.1.1 w) .wr.wr_en) =
        (cpuCacheWr &&& st.stageB.waysHits.extractLsb' w.val 1) ∧
      qget((qvecGet out.2.1.1 w) .wr.wr_addr) = st.stageBMmu.physicalAddress.extractLsb' 2 10 := by
  rcases inp with ⟨rst, ⟨sA, sBMmu, sB,
    ⟨aR, aV, flW, flC, flS, lrR, mcS, lV, lC, lW, lE, lVP, ⟨⟩⟩, ⟨⟩⟩,
    ⟨p2A, p2Ab, p2Ldr, p2Aw, p2Sc, p2Mc, p2Rd, ⟨⟩⟩,
    ⟨exV, exA, ⟨eWr, eSz, eLr, eAm, eSw, eAl, ⟨⟩⟩, ⟨⟩⟩,
    ⟨msV, msS, msA, msMmu, ⟨⟩⟩,
    ⟨wbV, wbS, wbF, wbStD, ⟨⟩⟩,
    ⟨fmFV, fmFS, fmFL, fmMR, fmRV, fmRD, fmRE, ⟨⟩⟩,
    ⟨rdD, rdT, ⟨⟩⟩, ⟨⟩⟩
  dsimp only [DataCache.DataCacheStateRec.ofQ, DataCache.DCacheCtrlRec.ofQ] at hRst0 hLdr0
  subst hRst0 hLdr0
  dsimp only; intro w
  rcases fin4_cases w with rfl | rfl | rfl | rfl <;>
    (dsimp only [DataCache.dcacheNextMod, DataCache.dcacheNextFn, DataCache.dcacheNextBody,
       DataCache.DataCacheStateRec.ofQ, DataCache.DCacheStageBRec.ofQ,
       DataCache.DCacheMmuRspRec.ofQ, Lsu.LsuDcReqRec.ofQ, QCombModule.eval, QFns.interp,
       QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
       QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct, QType.interp,
       QExpr.btrue, QExpr.bfalse, qvecGet];
     simp only [bv1_zero_and, bv1_zero_or, show (0#1 != 0#1) = false by decide,
       Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, rfl⟩)

private theorem dcacheNext_tagWr_of_cnt0 (inp : DataCache.DCacheNextIn.interp)
    (hRst0 : inp.1 = 0#1)
    (hFlDone : (dcCtrlFlusherCounter (dcCtrl inp.2.1)).extractLsb' 7 1 = 1#1)
    (hCnt0 : dcCtrlLoaderCounter (dcCtrl inp.2.1) = 0#3) :
    ∀ w : Fin 4, qget((qvecGet (DataCache.dcacheNextMod.eval inp).2.1.2.1 w) .wr.wr_en) = 0#1 := by
  rcases inp with ⟨rst, ⟨sA, sBMmu, sB,
    ⟨aR, aV, flW, flC, flS, lrR, mcS, lV, lC, lW, lE, lVP, ⟨⟩⟩, ⟨⟩⟩,
    p2, ex, ms, wb, fm, rd, ⟨⟩⟩
  dsimp only [dcCtrl, dcCtrlFlusherCounter, dcCtrlLoaderCounter, QPath.get,
    QType.structGetAt] at hRst0 hFlDone hCnt0
  subst hRst0 hCnt0
  have hFlAct0 : BitVec.ofBool (flC.extractLsb' 7 1 == 0#1) = 0#1 := by rw [hFlDone]; decide
  have hTW0 : (((lV &&& fm.2.2.2.2.1) &&& BitVec.ofBool (0#3 == 7#3)) |||
      (BitVec.ofBool (flC.extractLsb' 7 1 == 0#1) &&&
        BitVec.ofBool ((wb.1 &&& p2.2.1) == 0#1))) = 0#1 := by
    rw [hFlAct0]; simp
  intro w; rcases fin4_cases w with rfl | rfl | rfl | rfl <;>
    (change ((((lV &&& fm.2.2.2.2.1) &&& BitVec.ofBool (0#3 == 7#3)) |||
       (BitVec.ofBool (flC.extractLsb' 7 1 == 0#1) &&&
         BitVec.ofBool ((wb.1 &&& p2.2.1) == 0#1))) &&& _) = 0#1; rw [hTW0]; simp)

/-! ## 2. Per-Field `PipeAuxInv` Preservation Helpers -/

private theorem pipeAux_dcLoaderPipeInv_preserve {img : ByteArray} {baseAddr : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env env' : Bao1xBusEnvState}
    {inp : Core.CpuAclkIn.interp} {coreO : VexCoreOut.interp} {g : PipeGhost}
    (hInv : PipeGhostInv img baseAddr s env g) (hDc' : DCacheBusInv s' env')
    (v : PipeFullViewAt s.1 (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)) s'.1 coreO)
    (hW : PipeFullWave123 v) :
    let c := dcCtrl (cpuDCache s'.1)
    let st := StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)
    dcCtrlLoaderValid c = 1#1 →
      (dcCtrlLoaderValidPrev c = 1#1 →
        (st.mem.valid = 1#1 → st.mem.ctrl.wb.memEn = 0#1) ∧
        (st.wb.valid = 1#1 → st.wb.ctrl.memEn = 0#1)) ∧
      (dcCtrlLoaderValidPrev c = 0#1 →
        st.wb.valid = 1#1 ∧ st.wb.ctrl.memEn = 1#1 ∧ st.wb.ctrl.memWr = 0#1) := by
  intro c' st' hLv1'
  have hDcP := dcacheNext_stageAB_projs v.dcIn (v.hDc.2.2.1.trans hW.effRst0)
    (by rw [v.hDc.2.2.2.1]; exact hInv.bareMMode.dcFlushDone)
  constructor
  · intro hLvp1'
    rcases (hDc'.refillCoupling.2 hLv1').2.2.1 with ⟨hLvp0', _⟩ | ⟨hW0', hM0'⟩
    · exact absurd (hLvp0'.symm.trans hLvp1') (by decide)
    · exact ⟨fun h1 => absurd (hM0'.symm.trans h1) (by decide),
             fun h1 => absurd (hW0'.symm.trans h1) (by decide)⟩
  · intro hLvp0'
    have hLv0 : dcCtrlLoaderValid (dcCtrl (cpuDCache s.1)) = 0#1 := by
      have hPrev : dcCtrlLoaderValidPrev c' = dcCtrlLoaderValid (dcCtrl (cpuDCache s.1)) := by
        dsimp only [c']; rw [v.hDc.1]
        exact hDcP.1.trans (by rw [v.hDc.2.2.2.1]; rfl)
      exact hPrev.symm.trans hLvp0'
    have hDcCol := dcacheNext_collisions_and_loader_projs v.dcIn
      (v.hDc.2.2.1.trans hW.effRst0) (by rw [v.hDc.2.2.2.1]; exact hLv0)
    have hP2Ldr1 : v.dcComb.2.2.1.2.2.1 = 1#1 := by
      have hEq : dcCtrlLoaderValid c' = v.dcComb.2.2.1.2.2.1 := by
        dsimp only [c']; rw [v.hDc.1]
        exact hDcCol.2.2.trans (by rw [v.hDc.2.2.2.2.1])
      exact hEq.symm.trans hLv1'
    have hDcWbV1 : v.dcWbValid = 1#1 := by
      rcases bv1_cases v.dcWbValid with h0 | h1
      · exfalso
        have h0' : v.dcComb.2.2.1.2.2.1 = 0#1 := by
          rw [v.hW1.2.2.2]; exact dcacheWbComb_p2Ldr_invalid _ h0
        exact absurd (h0'.symm.trans hP2Ldr1) (by decide)
      · exact h1
    have hW1AndEn1 : (cpuStages s.1).2.2.1.1 = 1#1 ∧
        (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1 = 1#1 := by
      rw [v.hW1.2.2.1, hW.ptwWb0, bv1_or_zero] at hDcWbV1
      exact (bv1_and_eq_one_iff _ _).mp hDcWbV1
    obtain ⟨w, hWG⟩ := Option.isSome_iff_exists.mp (hInv.wbPresence.mpr hW1AndEn1.1)
    have hWs := hInv.stageSpec.wbSpec w hWG
    have hMem1 : w.ctrl.memEn = 1#1 := hWs.ctrlMatch.2.2.2.1.symm.trans hW1AndEn1.2
    have hMs := hWs.memStageBMatch hMem1
    have hLdrP := (dcacheWbComb_m2_p2Ldr_props
      (cpuDCache s.1, v.dcWbValid, (cpuStages s.1).2.2.1.2.2.2.2.2.1, v.axiOut.1,
       v.axiOut.2.1.1, v.axiOut.2.1.2.2.1, v.axiOut.2.1.2.1, ())
      hDcWbV1 hMs.2.2.2.2.1 hMs.2.2.2.2.2.1 hMs.2.2.2.2.2.2.1 hMs.2.2.2.2.2.2.2.1
      hMs.2.2.2.2.2.2.2.2.1 hMs.2.2.2.2.2.2.2.2.2.1 hMs.2.2.2.2.2.2.2.2.2.2.2.2.1
      hMs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hMs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hMs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hLv0).1 (v.hW1.2.2.2 ▸ hP2Ldr1)
    have hWr0 : w.ctrl.memWr = 0#1 := hMs.2.2.2.2.2.2.2.2.2.2.1.symm.trans hLdrP.1
    have hWbExc0 : (BitVec.ofBool (v.wbCommit.2.1 == 0#1) &&&
        ((cpuCsrTrap s.1).2.1.2.2.1.1.extractLsb' 3 1 ||| v.wbCommit.2.2.1)) = 0#1 := by
      have hE0 : (cpuCsrTrap s.1).2.1.2.2.1.1 = 0#4 := hInv.bareMMode.excValidsZero
      rw [hE0, hW.wbBusExc0]; simp
    let arbT : StageRegs.StageArbCtrl.interp :=
      (v.stitch.2.2.2.2.2.1, v.arbOut.1.2.2.2.2.1, v.arbOut.2.1.2.2.2.1,
       v.arbOut.2.1.2.2.2.2.1, v.arbOut.2.1.2.1, v.arbOut.2.2.1.2.2.2.1,
       v.arbOut.2.2.1.2.2.2.2.1, v.arbOut.2.2.1.2.1, v.arbOut.2.2.2.1.2.2.2.1,
       v.arbOut.2.2.2.1.2.1, (BitVec.ofBool (v.wbCommit.2.1 == 0#1) &&&
         ((cpuCsrTrap s.1).2.1.2.2.1.1.extractLsb' 3 1 ||| v.wbCommit.2.2.1)), ())
    have hStg := stageRegsNext_full_vals (cpuStages s.1) arbT v.stgDp hWbExc0
      (v.hStages.2.2.2.2.2.2.2.2.2.2.2.2.2 hW.mmuBypass.2)
    have hStgEq : st' = StageRegs.PipeStagesStateRec.ofQ (StageRegs.qStageRegsStep.stepFn
        (cpuStages s.1) (0#1, arbT, v.stgDp, ())).1 := by
      dsimp only [st']; rw [v.hStages.1, hW.effRst0]
    have hDcM := dcacheWbComb_m2_spec
      (cpuDCache s.1, v.dcWbValid, (cpuStages s.1).2.2.1.2.2.2.2.2.1, v.axiOut.1,
       v.axiOut.2.1.1, v.axiOut.2.1.2.2.1, v.axiOut.2.1.2.1, ())
      hDcWbV1 hMs.2.2.2.2.1 hMs.2.2.2.2.2.1 hMs.2.2.2.2.2.2.1 hMs.2.2.2.2.2.2.2.1
      hMs.2.2.2.2.2.2.2.2.1 hMs.2.2.2.2.2.2.2.2.2.1 hMs.2.2.2.2.2.2.2.2.2.2.2.2.1
      hMs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hMs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hMs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hWS1 : v.arbOut.2.2.2.1.2.2.2.1 = 1#1 := by
      rw [hW.wbStuckEq, v.hWbCommit.2]
      have hHalt1 : v.dcComb.1.2.2.2.1 = 1#1 := by rw [v.hW1.2.2.2]; exact hLdrP.2.1
      have hRedo0 : v.dcComb.1.2.2.2.2.2.2.2.2.2.2.1 = 0#1 := by rw [v.hW1.2.2.2]; exact hLdrP.2.2
      have hA0 : v.dcComb.1.2.2.2.2.2.2.2.2.1 = 0#1 := by rw [v.hW1.2.2.2]; exact hDcM.2.2.1
      have hM0 : v.dcComb.1.2.2.2.2.2.2.1 = 0#1 := by rw [v.hW1.2.2.2]; exact hDcM.1
      have hU0 : v.dcComb.1.2.2.2.2.2.2.2.1 = 0#1 := by rw [v.hW1.2.2.2]; exact hDcM.2.1
      have hCP := (wbCommit_eval_props ((cpuStages s.1).2.2.1.1,
        (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1, (cpuStages s.1).2.2.2.1.2.1,
        (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1, (cpuStages s.1).2.2.1.2.2.2.1.1,
        v.dcComb.1.2.2.2.2.2.2.2.2.2.2.1, v.dcComb.1.2.2.2.1, v.dcComb.1.2.2.2.2.2.2.2.2.1,
        v.dcComb.1.2.2.2.2.2.2.1, v.dcComb.1.2.2.2.2.2.2.2.1, ())).2.2.2.1
        hW1AndEn1.1 hW1AndEn1.2 hA0 hM0 hU0
      rcases bv1_cases (PipeArb.wbCommitEval.eval _).2.2.2.1 with h0 | h1
      · exact absurd (hHalt1.symm.trans (hCP.2.2.2 h0)) (by decide)
      · exact h1
    have hWR0 : v.arbOut.2.2.2.1.2.1 = 0#1 := by
      rw [hW.wbRemEq, v.hWbCommit.2]
      have hRedo0 : v.dcComb.1.2.2.2.2.2.2.2.2.2.2.1 = 0#1 := by rw [v.hW1.2.2.2]; exact hLdrP.2.2
      have hA0 : v.dcComb.1.2.2.2.2.2.2.2.2.1 = 0#1 := by rw [v.hW1.2.2.2]; exact hDcM.2.2.1
      have hM0 : v.dcComb.1.2.2.2.2.2.2.1 = 0#1 := by rw [v.hW1.2.2.2]; exact hDcM.1
      have hU0 : v.dcComb.1.2.2.2.2.2.2.2.1 = 0#1 := by rw [v.hW1.2.2.2]; exact hDcM.2.1
      have hR : ∀ (a b c d : BitVec 1) (e : BitVec 3) (f : BitVec 1),
          (PipeArb.wbCommitEval.eval (a, b, c, d, e, 0#1, f, 0#1, 0#1, 0#1, ())).2.1 = 0#1 :=
        fun _ _ _ _ _ _ => by
          dsimp only [QCombModule.eval, PipeArb.wbCommitEval, mkCombE, PipeArb.wbCommitBody,
            PipeArb.WbCommitIn, PipeArb.WbCommitInRec.qtype, PipeArb.WbCommit,
            PipeArb.WbCommitRec.qtype, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
            QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
            QType.default, QType.defaultStruct, QType.interp]
          simp
      rw [hRedo0, hA0, hM0, hU0]; exact hR _ _ _ _ _ _
    have hWbNext := hStg.2.2.2.2.2.2.2.2 hWS1
    refine ⟨?_, ?_, ?_⟩
    · rw [hStgEq, hStg.2.2.2.2.2.2.1]
      simp [StageRegs.StageArbCtrlRec.ofQ, arbT, hWS1, hWR0, StageRegs.PipeStagesStateRec.ofQ,
        StageRegs.WbStageRec.ofQ, hW1AndEn1.1]
    · rw [hStgEq, hWbNext.2.2.1]; exact hW1AndEn1.2
    · rw [hStgEq, hWbNext.2.2.1]; exact hWs.ctrlMatch.2.2.2.2.2.1.trans hWr0

set_option maxHeartbeats 400000 in
private theorem pipeAux_divCounterInv_preserve {img : ByteArray} {baseAddr : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState}
    {inp : Core.CpuAclkIn.interp} {coreO : VexCoreOut.interp} {g : PipeGhost}
    (hInv : PipeGhostInv img baseAddr s env g) (hAux : PipeAuxInv s g)
    (v : PipeFullViewAt s.1 (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)) s'.1 coreO)
    (hW : PipeFullWave123 v) :
    let g' := nextPipeGhost v g
    ∀ m, g'.memG = some m → m.ctrl.isDiv = 1#1 →
      let d := MulDiv.DivRegsState.ofQ (cpuMulDiv s'.1).1
      let sg := (MulDiv.divSigns (var := QType.interp) (fn := QType.interpFn)
        (.const (0#1, 0#1, 0#1, 0#1, 0#1, 1#1, m.inst.extractLsb' 13 1,
          m.ctrl.isRs1Signed, m.ctrl.isRs1Signed, m.rs1Val, m.rs2Val, ()))).interp
      (d.divDone = 0#1 →
        d.counter.toNat ≤ 32 ∧ d.rs2 = sg.2.1 ∧ d.needRevert = sg.2.2.1 ∧
        d.accumulator = (divIter sg.2.1 d.counter.toNat 0#32 sg.1).1 ∧
        d.rs1 = (divIter sg.2.1 d.counter.toNat 0#32 sg.1).2) ∧
      (d.divDone = 1#1 → d.counter = 33#6 ∧ d.divResult = m.wbData) := by
  let divIn : MulDiv.DivRegsIn.qtype.interp :=
    ((feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)).1, v.arbOut.2.2.2.1.2.2.2.1,
     (cpuStages s.1).2.1.1, (cpuStages s.1).2.1.2.2.2.1.2.2.2.1,
     (cpuStages s.1).2.1.2.2.1.2.2.2.1.extractLsb' 1 1, (cpuStages s.1).1.2.2.2.2.1.1.2.2.2.1,
     (cpuStages s.1).1.2.2.1.extractLsb' 13 1,
     (cpuStages s.1).1.2.2.2.2.1.2.2.2.2.2.2.2.2.1,
     (cpuStages s.1).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1,
     (cpuStages s.1).1.2.2.2.2.2.1, (cpuStages s.1).1.2.2.2.2.2.2.1, ())
  have hMdP := qMulDiv_step_projs (cpuMulDiv s.1) divIn v.arbOut.2.2.1.2.2.2.1
    ((cpuStages s.1).1.2.2.1.extractLsb' 12 2) ((cpuStages s.1).2.2.1.2.2.1.2.1.extractLsb' 0 2)
  have hDivC := stepDivRegs_cases (cpuMulDiv s.1).1 divIn hW.effRst0
  dsimp only; intro m hMG' hDiv1
  dsimp only [nextPipeGhost] at hMG'
  rcases bv1_cases v.arbOut.2.2.1.2.2.2.1 with hMS0 | hMS1
  · -- Case 1: `memStuck = 0#1`, `ex` launches into `mem'`
    simp only [hMS0, ↓reduceIte] at hMG'
    have hEM1 : v.arbOut.2.1.2.2.2.2.1 = 1#1 := by
      rcases bv1_cases v.arbOut.2.1.2.2.2.2.1 with h0 | h1; · simp [h0] at hMG'
      · exact h1
    simp only [hEM1, ↓reduceIte] at hMG'
    have hWS0 : v.arbOut.2.2.2.1.2.2.2.1 = 0#1 := by
      rw [hW.memStuckEq] at hMS0; rw [hW.wbStuckEq]
      rcases bv1_cases v.wbCommit.2.2.2.1 with h0 | h1; exact h0
      rw [h1, bv1_or_one] at hMS0; exact absurd hMS0 (by decide)
    have hNotIter : ((cpuStages s.1).2.1.1 &&& ((cpuStages s.1).2.1.2.2.2.1.2.2.2.1 &&&
        BitVec.ofBool ((cpuMulDiv s.1).1.2.2.2.2.1 == 0#1))) = 0#1 := by
      rw [hW.memStuckEq, v.hArb.2.2.2.2.1] at hMS0
      rcases bv1_cases ((cpuStages s.1).2.1.1 &&& ((cpuStages s.1).2.1.2.2.2.1.2.2.2.1 &&&
          BitVec.ofBool ((cpuMulDiv s.1).1.2.2.2.2.1 == 0#1))) with h0 | h1; exact h0
      rw [h1, bv1_one_or] at hMS0; exact absurd hMS0 (by decide)
    have hLaunch := hDivC.1 hWS0 hNotIter
    have hSM := (hInv.stageSpec.exSpec m hMG').stageMatch
    dsimp only [StageRegs.PipeStagesStateRec.ofQ] at hSM
    have hBare := hAux.exBareMMode m hMG'
    have hSgnEq : m.ctrl.isRs2Signed = m.ctrl.isRs1Signed :=
      (rv32Decode_bareMMode_props m.inst hBare).2.2.2.2.2.1 hDiv1 |>.2.2
    have hSgEq :
        (MulDiv.divSigns (var := QType.interp) (fn := QType.interpFn) (.var divIn)).interp =
        (MulDiv.divSigns (var := QType.interp) (fn := QType.interpFn)
          (.const (0#1, 0#1, 0#1, 0#1, 0#1, 1#1, m.inst.extractLsb' 13 1,
            m.ctrl.isRs1Signed, m.ctrl.isRs1Signed, m.rs1Val, m.rs2Val, ()))).interp := by
      dsimp only [divIn]
      have hI : (cpuStages s.1).1.2.2.1 = m.inst := hSM.2.1
      have hR1 : (cpuStages s.1).1.2.2.2.2.2.1 = m.rs1Val := hSM.2.2.2.2.1
      have hR2 : (cpuStages s.1).1.2.2.2.2.2.2.1 = m.rs2Val := hSM.2.2.2.2.2
      have hS1 : (cpuStages s.1).1.2.2.2.2.1.2.2.2.2.2.2.2.2.1 = m.ctrl.isRs1Signed := by
        have hC := hSM.2.2.2.1
        change (StageRegs.ExStageRec.ofQ (cpuStages s.1).1).ctrl.isRs1Signed = _; rw [hC]; rfl
      have hS2 : (cpuStages s.1).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1 = m.ctrl.isRs1Signed := by
        have hC := hSM.2.2.2.1
        change (StageRegs.ExStageRec.ofQ (cpuStages s.1).1).ctrl.isRs2Signed = _
        rw [hC, ← hSgnEq]; rfl
      have hD1 : (cpuStages s.1).1.2.2.2.2.1.1.2.2.2.1 = 1#1 := by
        have hC := hSM.2.2.2.1
        change (StageRegs.ExStageRec.ofQ (cpuStages s.1).1).ctrl.mem.isDiv = 1#1
        rw [hC]; exact hDiv1
      rw [hD1, hI, hR1, hR2, hS1, hS2]
      exact divSigns_eq_of_fields _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rw [v.hRfMd.2, hMdP.1]
    refine ⟨fun _ => ?_, fun h1 => absurd (hLaunch.1.symm.trans h1) (by decide)⟩
    rw [hLaunch.2.1, hLaunch.2.2.1, hLaunch.2.2.2.1, hLaunch.2.2.2.2.1, hLaunch.2.2.2.2.2, hSgEq]
    exact ⟨by decide, rfl, rfl, rfl, rfl⟩
  · -- Case 2: `memStuck = 1#1`, `mem` holds `g.memG`
    simp only [hMS1, show (1#1 : BitVec 1) ≠ 0#1 by decide, ↓reduceIte] at hMG'
    have hMR0 : v.arbOut.2.2.1.2.1 = 0#1 := by
      rcases bv1_cases v.arbOut.2.2.1.2.1 with h0 | h1; exact h0; simp [h1] at hMG'
    simp only [hMR0, ↓reduceIte] at hMG'
    have hDI := hAux.divCounterInv m hMG' hDiv1
    have hMs := hInv.stageSpec.memSpec m hMG'
    have hM1 : (cpuStages s.1).2.1.1 = 1#1 := hInv.memPresence.mp (by simp [hMG'])
    have hMDiv1 : (cpuStages s.1).2.1.2.2.2.1.2.2.2.1 = 1#1 :=
      hMs.stageMatch.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hDiv1
    rw [v.hRfMd.2, hMdP.1]
    rcases bv1_cases (MulDiv.DivRegsState.ofQ (cpuMulDiv s.1).1).divDone with hDD0 | hDD1
    · obtain ⟨hLe, hRs2, hRev, hAcc, hRs1⟩ := hDI.1 hDD0
      rcases Nat.lt_or_eq_of_le hLe with hLt | hEq32
      · have hIt := hDivC.2.1 hM1 hMDiv1 hDD0 hLt
        refine ⟨fun _ => ?_, fun h1 => absurd (hIt.1.symm.trans h1) (by decide)⟩
        refine ⟨by omega, hIt.2.2.1.trans hRs2, hIt.2.2.2.1.trans hRev, ?_, ?_⟩
        · rw [hIt.2.1, divIter_succ_right]; dsimp only; rw [← hRs2] at hAcc hRs1 ⊢
          rw [← hAcc, ← hRs1]; exact hIt.2.2.2.2.1
        · rw [hIt.2.1, divIter_succ_right]; dsimp only; rw [← hRs2] at hAcc hRs1 ⊢
          rw [← hAcc, ← hRs1]; exact hIt.2.2.2.2.2
      · have hC32 : (MulDiv.DivRegsState.ofQ (cpuMulDiv s.1).1).counter = 32#6 :=
          BitVec.eq_of_toNat_eq hEq32
        have hComp := hDivC.2.2.1 hM1 hMDiv1 hDD0 hC32
        refine ⟨fun h0 => absurd (hComp.1.symm.trans h0) (by decide), fun _ => ⟨hComp.2.1, ?_⟩⟩
        rw [hComp.2.2, hRev, hAcc, hRs1, hEq32]
        have hF3_1 : (cpuStages s.1).2.1.2.2.1.2.2.2.1.extractLsb' 1 1 =
            m.inst.extractLsb' 13 1 := by
          rw [show (cpuStages s.1).2.1.2.2.1.2.2.2.1 = m.inst.extractLsb' 12 3 from
            hMs.stageMatch.2.1]
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp [hi, show 1 + i < 3 by omega, show 12 + (1 + i) = 13 + i by omega]
        dsimp only [divIn]; rw [hF3_1]
        have hEx := hMs.execMatch.2; dsimp only [InstExecMatchesDatapath] at hEx
        have hDecP := rv32Decode_bareMMode_props m.inst hMs.execMatch.1
        have hM0 : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m.inst)).ctrl.memEn =
            0#1 := (hDecP.2.2.2.2.2.1 hDiv1).1
        have hMul0 : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m.inst)).ctrl.isMul =
            0#1 := (hDecP.2.2.2.2.2.1 hDiv1).2.1
        simp only [hM0, hMul0, show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte] at hEx
        rw [hEx.2.1, ← hMs.rs1Match, ← hMs.rs2Match]
        have hDiv1' : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m.inst)).ctrl.isDiv =
            1#1 := hDiv1
        have hMuxDiv : ∀ (shC : BitVec 2) (shR exD dR cR : BitVec 32),
            evalQFns AluBranchShift.memResultMuxFn
              (1#1, shC, 1#1, 0#1, shR, exD, dR, cR, ()) = dR :=
          fun _ _ _ _ _ => rfl
        rw [hDiv1']; dsimp only [AluBranchShift.MemResultMuxIn.toQ]
        exact (hMuxDiv _ _ _ _ _).symm
    · have hDD1_raw : (cpuMulDiv s.1).1.2.2.2.2.1 = 1#1 := hDD1
      have hWS1 : v.arbOut.2.2.2.1.2.2.2.1 = 1#1 := by
        rw [hW.memStuckEq, v.hArb.2.2.2.2.1, hDD1_raw] at hMS1
        rw [hW.wbStuckEq]; simp at hMS1; exact hMS1
      have hD4 := hDivC.2.2.2 hWS1 hDD1 (hDI.2 hDD1).1
      exact ⟨fun h0 => absurd (hD4.1.symm.trans h0) (by decide),
             fun _ => ⟨hD4.2.1, hD4.2.2.trans (hDI.2 hDD1).2⟩⟩

private theorem pipeAux_memStageAInv_hold {img : ByteArray} {baseAddr : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env env' : Bao1xBusEnvState}
    {inp : Core.CpuAclkIn.interp} {coreO : VexCoreOut.interp} {g : PipeGhost}
    (hInv : PipeGhostInv img baseAddr s env g) (hAux : PipeAuxInv s g)
    (hDc : DCacheBusInv s env) (hStep : CoreBusStep s env inp s' env')
    (hDc' : DCacheBusInv s' env')
    (v : PipeFullViewAt s.1 (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)) s'.1 coreO)
    (hW : PipeFullWave123 v)
    (hCpuCoreEq : coreO = (cpuAclkStepFn s.1
      (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp))).2)
    (hMS1 : v.arbOut.2.2.1.2.2.2.1 = 1#1)
    {m : StageGhostEntry} (hMG : g.memG = some m) (hMem1 : m.ctrl.memEn = 1#1)
    (hM1' : qget((cpuStages s'.1) .mem.valid) = 1#1) :
    let dc := DataCache.DataCacheStateRec.ofQ (cpuDCache s'.1)
    let set := m.storeAddr.extractLsb' 5 7
    let tag := m.storeAddr.extractLsb' 12 20
    m.storeAddr = (StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)).mem.rfData ∧
    dc.stageA.req.wr = m.ctrl.memWr ∧
    dc.stageA.req.size = m.inst.extractLsb' 12 2 ∧
    dc.stageA.req.isLrsc = 0#1 ∧ dc.stageA.req.isAmo = 0#1 ∧
    dc.stageA.mask = m.storeMask ∧
    (∀ w : Fin 4, (s'.2.dcacheTags w).rdReg = (s'.2.dcacheTags w).mem set) ∧
    (m.ctrl.memWr = 0#1 →
      ∀ w : Fin 4,
        dc.stageA.collisions.extractLsb' w.val 1 = 0#1 →
        tagWordValid ((s'.2.dcacheTags w).rdReg) = 1#1 →
        tagWordAddr ((s'.2.dcacheTags w).rdReg) = tag →
        (s'.2.dcacheData w).rdReg =
          (nextPipeGhost v g).archMem0.readWord32 (wordAlign32 m.storeAddr)) := by
  have hWbExc0 : (BitVec.ofBool (v.wbCommit.2.1 == 0#1) &&&
      ((cpuCsrTrap s.1).2.1.2.2.1.1.extractLsb' 3 1 ||| v.wbCommit.2.2.1)) = 0#1 := by
    have hE0 : (cpuCsrTrap s.1).2.1.2.2.1.1 = 0#4 := hInv.bareMMode.excValidsZero
    rw [hE0, hW.wbBusExc0]; simp
  let arbT : StageRegs.StageArbCtrl.interp :=
    (v.stitch.2.2.2.2.2.1, v.arbOut.1.2.2.2.2.1, v.arbOut.2.1.2.2.2.1,
      v.arbOut.2.1.2.2.2.2.1, v.arbOut.2.1.2.1, v.arbOut.2.2.1.2.2.2.1,
      v.arbOut.2.2.1.2.2.2.2.1, v.arbOut.2.2.1.2.1, v.arbOut.2.2.2.1.2.2.2.1,
      v.arbOut.2.2.2.1.2.1, (BitVec.ofBool (v.wbCommit.2.1 == 0#1) &&&
        ((cpuCsrTrap s.1).2.1.2.2.1.1.extractLsb' 3 1 ||| v.wbCommit.2.2.1)), ())
  have hStg := stageRegsNext_full_vals (cpuStages s.1) arbT v.stgDp hWbExc0
    (v.hStages.2.2.2.2.2.2.2.2.2.2.2.2.2 hW.mmuBypass.2)
  have hStgEq : StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1) =
      StageRegs.PipeStagesStateRec.ofQ (StageRegs.qStageRegsStep.stepFn (cpuStages s.1)
        (0#1, arbT, v.stgDp, ())).1 := by rw [v.hStages.1, hW.effRst0]
  have hDcP := dcacheNext_stageAB_projs v.dcIn (v.hDc.2.2.1.trans hW.effRst0)
    (by rw [v.hDc.2.2.2.1]; exact hInv.bareMMode.dcFlushDone)
  have hOld := hAux.memStageAInv m hMG hMem1
  have hMemN := hStg.2.2.2.2.2.1 hMS1
  have hRfEq : m.storeAddr = (StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)).mem.rfData := by
    rw [hStgEq, hMemN.2.2.2.2.2.1]; exact hOld.1
  have hME1' : qget((cpuStages s'.1) .mem.ctrl.wb.memEn) = 1#1 := by
    change (StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)).mem.ctrl.wb.memEn = 1#1
    rw [hStgEq, hMemN.2.2.1]
    exact (hInv.stageSpec.memSpec m hMG).stageMatch.2.2.2.2.2.2.1.trans hMem1
  have hDcHold : (DataCache.DataCacheStateRec.ofQ (cpuDCache s'.1)).stageA =
      (DataCache.DataCacheStateRec.ofQ (cpuDCache s.1)).stageA := by
    rw [v.hDc.1, hDcP.2.2.2.1 (by rw [v.hDc.2.2.2.2.2.2.1]; exact hMS1), v.hDc.2.2.2.1]
  have hTagRd' : ∀ w : Fin 4,
      (s'.2.dcacheTags w).rdReg = (s'.2.dcacheTags w).mem (m.storeAddr.extractLsb' 5 7) := by
    intro w; rw [hRfEq]; exact hDc'.memTagRdExact hM1' hME1' w
  refine ⟨hRfEq, by rw [hDcHold]; exact hOld.2.1, by rw [hDcHold]; exact hOld.2.2.1,
    by rw [hDcHold]; exact hOld.2.2.2.1, by rw [hDcHold]; exact hOld.2.2.2.2.1,
    by rw [hDcHold]; exact hOld.2.2.2.2.2.1, hTagRd', fun hWr0 w hCol0 hTagV' hTagA' => ?_⟩
  have hDataStep := hStep.1.2.2.2.2 w; rw [← hCpuCoreEq] at hDataStep
  have hDataCmdEq : (CoreBridge.projCmdsFromCoreOut coreO).dcacheData w =
      qvecGet (DataCache.dcacheNextMod.eval v.dcIn).2.1.1 w := by
    have h1 : qget(coreO.sramCmd.dcache) =
        (DataCache.dcacheNextMod.eval v.dcIn).2.1 := v.hDc.2.1
    change qvec4Get (qget(coreO.sramCmd.dcache)).1 w = _
    rw [h1]; exact qvec4Get_eq_qvecGet _ w
  rw [hDataCmdEq] at hDataStep
  have hRdEn0 : ramRdEn (ramCmdRd (qvecGet (DataCache.dcacheNextMod.eval v.dcIn).2.1.1 w)) =
      0#1 := by
    change qget((qvecGet (DataCache.dcacheNextMod.eval v.dcIn).2.1.1 w) .rd.rd_en) = 0#1
    rw [(hDcP.2.2.2.2.2.2.2.2 w).1, v.hDc.2.2.2.2.2.2.1, hMS1]; simp
  have hDataHold : (s'.2.dcacheData w).rdReg = (s.2.dcacheData w).rdReg := hDataStep.2.1 hRdEn0
  have hTagNoWr :
      qget((qvecGet (DataCache.dcacheNextMod.eval v.dcIn).2.1.2.1 w) .wr.wr_en) = 0#1 := by
    rcases bv1_cases (dcCtrlLoaderValid (dcCtrl (cpuDCache s.1))) with hLv0 | hLv1
    · exact hDcP.2.2.2.2.2.2.2.1 (by rw [v.hDc.2.2.2.1]; exact hLv0) w
    · have hM1 : (cpuStages s.1).2.1.1 = 1#1 := hInv.memPresence.mp (by simp [hMG])
      rcases (hDc.refillCoupling.2 hLv1).2.2.1 with ⟨_, _, hCnt0, _, _⟩ | ⟨_, hM0⟩
      · exact dcacheNext_tagWr_of_cnt0 v.dcIn (v.hDc.2.2.1.trans hW.effRst0)
          (by rw [v.hDc.2.2.2.1]; exact hInv.bareMMode.dcFlushDone)
          (by rw [v.hDc.2.2.2.1]; exact hCnt0) w
      · exact absurd (hM0.symm.trans hM1) (by decide)
  have hTagMemEq : (s'.2.dcacheTags w).mem (m.storeAddr.extractLsb' 5 7) =
      (s.2.dcacheTags w).mem (m.storeAddr.extractLsb' 5 7) := by
    have hTS := hStep.1.2.2.2.1 w; rw [← hCpuCoreEq] at hTS
    have hCmdEq : (CoreBridge.projCmdsFromCoreOut coreO).dcacheTags w =
        qvecGet (DataCache.dcacheNextMod.eval v.dcIn).2.1.2.1 w := by
      have h1 : qget(coreO.sramCmd.dcache) =
          (DataCache.dcacheNextMod.eval v.dcIn).2.1 := v.hDc.2.1
      change qvec4Get (qget(coreO.sramCmd.dcache)).2.1 w = _
      rw [h1]; exact qvec4Get_eq_qvecGet _ w
    rw [hCmdEq] at hTS; exact syncRam_unmasked_noWr hTS hTagNoWr _
  have hTagRdEq : (s'.2.dcacheTags w).rdReg = (s.2.dcacheTags w).rdReg := by
    rw [hTagRd' w, hTagMemEq, hOld.2.2.2.2.2.2.1 w]
  have hMs := hInv.stageSpec.memSpec m hMG
  have hDiv0 : (cpuStages s.1).2.1.2.2.2.1.2.2.2.1 = 0#1 := by
    have hD0 := (rv32Decode_bareMMode_props m.inst hMs.execMatch.1).2.2.2.1 hMem1 |>.2.1
    exact hMs.stageMatch.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hD0
  have hWbSt1 : v.wbCommit.2.2.2.1 = 1#1 := by
    rw [hW.memStuckEq, v.hArb.2.2.2.2.1, hDiv0] at hMS1; simpa using hMS1
  have hFire0 : v.wbCommit.1 = 0#1 := by
    rcases bv1_cases v.wbCommit.1 with h0 | h1; exact h0
    exfalso; rw [v.hWbCommit.2] at h1 hWbSt1
    exact absurd (((wbCommit_eval_props _).1 h1).2.2.2.symm.trans hWbSt1) (by decide)
  rw [hDataHold, hDcHold] at *
  rw [hTagRdEq] at hTagV' hTagA'
  have hOldVal := hOld.2.2.2.2.2.2.2 hWr0 w hCol0 hTagV' hTagA'
  dsimp only [nextPipeGhost]; rw [hFire0]; simp [hOldVal]

set_option maxHeartbeats 600000 in
private theorem pipeAux_memStageAInv_preserve {img : ByteArray} {baseAddr : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env env' : Bao1xBusEnvState}
    {inp : Core.CpuAclkIn.interp} {coreO : VexCoreOut.interp} {g : PipeGhost}
    (hInv : PipeGhostInv img baseAddr s env g) (hAux : PipeAuxInv s g)
    (hDc : DCacheBusInv s env) (hStep : CoreBusStep s env inp s' env')
    (hNoRst : qget(inp.rst) = 0#1) (hDbgIdle : DebugMooreQuiescent qget(inp.dbgMoore))
    (hSide : PipeStepSideConds s env g) (hBare' : CoreBareMModeInv s')
    (hDc' : DCacheBusInv s' env')
    (v : PipeFullViewAt s.1 (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)) s'.1 coreO)
    (hW : PipeFullWave123 v)
    (hCpuCoreEq : coreO = (cpuAclkStepFn s.1
      (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp))).2) :
    let g' := nextPipeGhost v g
    ∀ m, g'.memG = some m → m.ctrl.memEn = 1#1 →
      let dc := DataCache.DataCacheStateRec.ofQ (cpuDCache s'.1)
      let set := m.storeAddr.extractLsb' 5 7
      let tag := m.storeAddr.extractLsb' 12 20
      m.storeAddr = (StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)).mem.rfData ∧
      dc.stageA.req.wr = m.ctrl.memWr ∧
      dc.stageA.req.size = m.inst.extractLsb' 12 2 ∧
      dc.stageA.req.isLrsc = 0#1 ∧ dc.stageA.req.isAmo = 0#1 ∧
      dc.stageA.mask = m.storeMask ∧
      (∀ w : Fin 4, (s'.2.dcacheTags w).rdReg = (s'.2.dcacheTags w).mem set) ∧
      (m.ctrl.memWr = 0#1 →
        ∀ w : Fin 4,
          dc.stageA.collisions.extractLsb' w.val 1 = 0#1 →
          tagWordValid ((s'.2.dcacheTags w).rdReg) = 1#1 →
          tagWordAddr ((s'.2.dcacheTags w).rdReg) = tag →
          (s'.2.dcacheData w).rdReg = g'.archMem0.readWord32 (wordAlign32 m.storeAddr)) := by
  have hPres := pipeGhost_presence_and_arch_preserve hInv hStep hNoRst hDbgIdle hSide hBare' v hW
  have hWbExc0 : (BitVec.ofBool (v.wbCommit.2.1 == 0#1) &&&
      ((cpuCsrTrap s.1).2.1.2.2.1.1.extractLsb' 3 1 ||| v.wbCommit.2.2.1)) = 0#1 := by
    have hE0 : (cpuCsrTrap s.1).2.1.2.2.1.1 = 0#4 := hInv.bareMMode.excValidsZero
    rw [hE0, hW.wbBusExc0]; simp
  let arbT : StageRegs.StageArbCtrl.interp :=
    (v.stitch.2.2.2.2.2.1, v.arbOut.1.2.2.2.2.1, v.arbOut.2.1.2.2.2.1,
      v.arbOut.2.1.2.2.2.2.1, v.arbOut.2.1.2.1, v.arbOut.2.2.1.2.2.2.1,
      v.arbOut.2.2.1.2.2.2.2.1, v.arbOut.2.2.1.2.1, v.arbOut.2.2.2.1.2.2.2.1,
      v.arbOut.2.2.2.1.2.1, (BitVec.ofBool (v.wbCommit.2.1 == 0#1) &&&
        ((cpuCsrTrap s.1).2.1.2.2.1.1.extractLsb' 3 1 ||| v.wbCommit.2.2.1)), ())
  have hStg := stageRegsNext_full_vals (cpuStages s.1) arbT v.stgDp hWbExc0
    (v.hStages.2.2.2.2.2.2.2.2.2.2.2.2.2 hW.mmuBypass.2)
  have hStgEq : StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1) =
      StageRegs.PipeStagesStateRec.ofQ (StageRegs.qStageRegsStep.stepFn (cpuStages s.1)
        (0#1, arbT, v.stgDp, ())).1 := by rw [v.hStages.1, hW.effRst0]
  have hDcP := dcacheNext_stageAB_projs v.dcIn (v.hDc.2.2.1.trans hW.effRst0)
    (by rw [v.hDc.2.2.2.1]; exact hInv.bareMMode.dcFlushDone)
  dsimp only; intro m hMG' hMem1
  have hM1' : qget((cpuStages s'.1) .mem.valid) = 1#1 := hPres.2.2.2.1.mp (by simp [hMG'])
  dsimp only [nextPipeGhost] at hMG'
  rcases bv1_cases v.arbOut.2.2.1.2.2.2.1 with hMS0 | hMS1
  · -- Case 1: `memStuck = 0#1`, `ex` advances into `mem'`
    simp only [hMS0, ↓reduceIte] at hMG'
    have hEM1 : v.arbOut.2.1.2.2.2.2.1 = 1#1 := by
      rcases bv1_cases v.arbOut.2.1.2.2.2.2.1 with h0 | h1; · simp [h0] at hMG'
      · exact h1
    simp only [hEM1, ↓reduceIte] at hMG'
    have hEx1 : (cpuStages s.1).1.1 = 1#1 := hInv.exPresence.mp (by simp [hMG'])
    have hES0 : v.arbOut.2.1.2.2.2.1 = 0#1 := by
      rw [hW.exMovEq] at hEM1
      exact beq_iff_eq.mp ((bv1_ofBool_eq_one_iff _).mp ((bv1_and_eq_one_iff _ _).mp hEM1).1)
    have hLdr0 : dcCtrlLoaderValid (dcCtrl (cpuDCache s.1)) = 0#1 := by
      rcases bv1_cases (dcCtrlLoaderValid (dcCtrl (cpuDCache s.1))) with h0 | h1; exact h0
      exfalso
      have hRef1 : v.dcComb.1.2.1 = 1#1 := by rw [v.hW1.2.2.2]; exact h1
      have hSelf1 := v.hArb.2.2.1 hEx1 hRef1
      rw [hW.exStuckEq, hSelf1, bv1_one_or] at hES0; exact absurd hES0 (by decide)
    have hEs := hInv.stageSpec.exSpec m hMG'
    have hSM := hEs.stageMatch
    dsimp only [StageRegs.PipeStagesStateRec.ofQ] at hSM
    have hBare := hAux.exBareMMode m hMG'
    have hDecP := rv32Decode_bareMMode_props m.inst hBare
    have hExCtrl := hSM.2.2.2.1
    have hMkP : ∀ d : Decode.DecodedCtrlRec.qtype.interp,
        let e := StageRegs.ExCtrlRec.ofQ (Core.mkDecExCtrl (var := QType.interp)
          (fn := QType.interpFn) (.const d) (.const 0#1)).interp
        let c := Decode.DecodedCtrlRec.ofQ d
        e.src1Ctrl = c.src1Ctrl.toQ ∧ e.src2Ctrl = c.src2Ctrl.toQ ∧
        e.src2ForceZero = c.src2ForceZero ∧ e.srcLessUns = c.srcLessUns ∧
        e.srcUseSubLess = c.srcUseSubLess ∧ e.aluCtrl = c.aluCtrl.toQ := fun d =>
      ⟨by dsimp only [StageRegs.ExCtrlRec.ofQ, Decode.DecodedCtrlRec.ofQ]
          have h : ∀ x : BitVec 2, x = (Src1Ctrl.ofQ x).toQ := fun x => by
            rcases bv2_cases x with rfl | rfl | rfl | rfl <;> rfl
          exact h _,
       by dsimp only [StageRegs.ExCtrlRec.ofQ, Decode.DecodedCtrlRec.ofQ]
          have h : ∀ x : BitVec 2, x = (Src2Ctrl.ofQ x).toQ := fun x => by
            rcases bv2_cases x with rfl | rfl | rfl | rfl <;> rfl
          exact h _,
       rfl, rfl, rfl,
       by dsimp only [StageRegs.ExCtrlRec.ofQ, Decode.DecodedCtrlRec.ofQ]
          have h : ∀ x : BitVec 2, x = (AluCtrl.ofQ x).toQ := fun x => by
            rcases bv2_cases x with rfl | rfl | rfl | rfl <;> rfl
          exact h _⟩
    have hMP := hMkP (DecodeSpecs.rv32DecodeEval m.inst).2.2.2.1
    have hSrcEq : v.srcOut = evalQFns AluBranchShift.srcPluginFn
        (0#1, m.rs1Val, m.rs2Val, m.pc, m.inst.extractLsb' 7 25, m.ctrl.src1Ctrl.toQ,
         m.ctrl.src2Ctrl.toQ, m.ctrl.src2ForceZero, m.ctrl.srcLessUns,
         m.ctrl.srcUseSubLess, ()) := by
      rw [v.hDp2.1, hSM.1, hSM.2.1, hSM.2.2.1, hSM.2.2.2.2.1, hSM.2.2.2.2.2, hExCtrl]
      rw [hMP.1, hMP.2.1, hMP.2.2.1, hMP.2.2.2.1, hMP.2.2.2.2.1]; rfl
    have hStoreAddr : m.storeAddr = v.srcOut.2.2.1 := by
      rw [hSrcEq]; exact (hAux.storeDataDef m (Or.inl hMG')).2 hMem1
    have hAluAdd : v.exAluOut = v.srcOut.2.2.1 := by
      have hAC : (StageRegs.ExCtrlRec.ofQ (Core.mkDecExCtrl (var := QType.interp)
          (fn := QType.interpFn) (.const (DecodeSpecs.rv32DecodeEval m.inst).2.2.2.1)
          (.const 0#1)).interp).aluCtrl = AluCtrl.addSub.toQ :=
        hMP.2.2.2.2.2.trans (congrArg AluCtrl.toQ (hDecP.2.2.2.1 hMem1).2.2.2.1)
      rw [v.hDp2.2.1, hExCtrl, hAC]; exact qIntAlu_addSub _ _
    have hMemN := hStg.2.2.2.2.1 hMS0
    have hRfEq : m.storeAddr = (StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)).mem.rfData := by
      rw [hStgEq, hMemN.2.2.2.2.2.2.1,
        show (StageRegs.StageDatapathInRec.ofQ v.stgDp).exAluOut = v.exAluOut from
          v.hStages.2.2.2.2.2.2.2.1, hAluAdd, hStoreAddr]
    have hME1' : qget((cpuStages s'.1) .mem.ctrl.wb.memEn) = 1#1 := by
      change (StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)).mem.ctrl.wb.memEn = 1#1
      rw [hStgEq, hMemN.2.2.2.1]; dsimp only [StageRegs.PipeStagesStateRec.ofQ]
      rw [hExCtrl]; exact hMem1
    have hDcA := hDcP.2.2.2.2.1 (by rw [v.hDc.2.2.2.2.2.2.1]; exact hMS0)
    have hDcEx := v.hDc.2.2.2.2.2.1 hW.mmuBypass.2
    have hTagRd' : ∀ w : Fin 4,
        (s'.2.dcacheTags w).rdReg = (s'.2.dcacheTags w).mem (m.storeAddr.extractLsb' 5 7) := by
      intro w; rw [hRfEq]; exact hDc'.memTagRdExact hM1' hME1' w
    have hExInst : (cpuStages s.1).1.2.2.1 = m.inst := hSM.2.1
    refine ⟨hRfEq,
      by rw [v.hDc.1, hDcA.1, hDcEx]
         change (StageRegs.ExStageRec.ofQ (cpuStages s.1).1).ctrl.mem.wb.memWr = _
         rw [hExCtrl]; rfl,
      by rw [v.hDc.1, hDcA.1, hDcEx]; change (cpuStages s.1).1.2.2.1.extractLsb' 12 2 = _
         rw [hExInst],
      by rw [v.hDc.1, hDcA.1, hDcEx]
         change (StageRegs.ExStageRec.ofQ (cpuStages s.1).1).ctrl.mem.wb.memLrsc = 0#1
         rw [hExCtrl]; exact (hBare.2.2.2.2.1 hMem1).1,
      by rw [v.hDc.1, hDcA.1, hDcEx]
         change (StageRegs.ExStageRec.ofQ (cpuStages s.1).1).ctrl.memAmo = 0#1
         rw [hExCtrl]; exact (hBare.2.2.2.2.1 hMem1).2,
      by rw [v.hDc.1, hDcA.2, hDcEx]; dsimp only
         rw [← hStoreAddr, hExInst, bv32_lo12_lo2]; rfl,
      hTagRd', fun hWr0 w hCol0 hTagV' hTagA' => ?_⟩
    -- Load data coherence on `ex → mem'` launch:
    have hDcCol := dcacheNext_collisions_and_loader_projs v.dcIn
      (v.hDc.2.2.1.trans hW.effRst0) (by rw [v.hDc.2.2.2.1]; exact hLdr0)
    have hDcWr := dcacheNext_dataWr_of_ldr0 v.dcIn
      (v.hDc.2.2.1.trans hW.effRst0) (by rw [v.hDc.2.2.2.1]; exact hLdr0)
    have hTagMemEq : (s'.2.dcacheTags w).mem (m.storeAddr.extractLsb' 5 7) =
        (s.2.dcacheTags w).mem (m.storeAddr.extractLsb' 5 7) := by
      have hTS := hStep.1.2.2.2.1 w; rw [← hCpuCoreEq] at hTS
      have hCmdEq : (CoreBridge.projCmdsFromCoreOut coreO).dcacheTags w =
          qvecGet (DataCache.dcacheNextMod.eval v.dcIn).2.1.2.1 w := by
        have h1 : qget(coreO.sramCmd.dcache) =
            (DataCache.dcacheNextMod.eval v.dcIn).2.1 := v.hDc.2.1
        change qvec4Get (qget(coreO.sramCmd.dcache)).2.1 w = _
        rw [h1]; exact qvec4Get_eq_qvecGet _ w
      rw [hCmdEq] at hTS
      exact syncRam_unmasked_noWr hTS
        (hDcP.2.2.2.2.2.2.2.1 (by rw [v.hDc.2.2.2.1]; exact hLdr0) w) _
    have hTagV : tagWordValid ((s.2.dcacheTags w).mem (m.storeAddr.extractLsb' 5 7)) = 1#1 := by
      rw [hTagRd' w, hTagMemEq] at hTagV'; exact hTagV'
    have hTagA : tagWordAddr ((s.2.dcacheTags w).mem (m.storeAddr.extractLsb' 5 7)) =
        m.storeAddr.extractLsb' 12 20 := by
      rw [hTagRd' w, hTagMemEq] at hTagA'; exact hTagA'
    -- `col0Hit` must be 0 or `stageB.waysHits[w] = 0`, so `dcacheData w` has NO RDW!
    have hColEq := hDcCol.1 (by rw [v.hDc.2.2.2.2.2.2.1]; exact hMS0)
    rw [v.hDc.1, hColEq, v.hDc.2.2.2.1, hDcEx, ← hStoreAddr, hExInst, bv32_lo12_hi10,
      bv32_lo12_lo2] at hCol0
    have hDataStep := hStep.1.2.2.2.2 w; rw [← hCpuCoreEq] at hDataStep
    have hDataCmdEq : (CoreBridge.projCmdsFromCoreOut coreO).dcacheData w =
        qvecGet (DataCache.dcacheNextMod.eval v.dcIn).2.1.1 w := by
      have h1 : qget(coreO.sramCmd.dcache) =
          (DataCache.dcacheNextMod.eval v.dcIn).2.1 := v.hDc.2.1
      change qvec4Get (qget(coreO.sramCmd.dcache)).1 w = _
      rw [h1]; exact qvec4Get_eq_qvecGet _ w
    rw [hDataCmdEq] at hDataStep
    have hRdEn1 : ramRdEn (ramCmdRd (qvecGet (DataCache.dcacheNextMod.eval v.dcIn).2.1.1 w)) =
        1#1 := by
      change qget((qvecGet (DataCache.dcacheNextMod.eval v.dcIn).2.1.1 w) .rd.rd_en) = 1#1
      rw [(hDcP.2.2.2.2.2.2.2.2 w).1, hDcEx, v.hDc.2.2.2.2.2.2.1, hMS0, hEx1]
      have hExME : (cpuStages s.1).1.2.2.2.2.1.1.1.2.2.2.1 = 1#1 := by
        change (StageRegs.ExStageRec.ofQ (cpuStages s.1).1).ctrl.mem.wb.memEn = 1#1
        rw [hExCtrl]; exact hMem1
      rw [hExME]; dsimp only; decide
    have hRdAddr : ramRdAddr (ramCmdRd (qvecGet (DataCache.dcacheNextMod.eval v.dcIn).2.1.1 w)) =
        m.storeAddr.extractLsb' 2 10 := by
      change qget((qvecGet (DataCache.dcacheNextMod.eval v.dcIn).2.1.1 w) .rd.rd_addr) = _
      rw [(hDcP.2.2.2.2.2.2.2.2 w).2.1, hDcEx, ← hStoreAddr, bv32_lo12_hi10]
    have hNoRdw :
        ¬(ramWrEn (ramCmdWr (qvecGet (DataCache.dcacheNextMod.eval v.dcIn).2.1.1 w)) = 1#1 ∧
          ramWrAddr (ramCmdWr (qvecGet (DataCache.dcacheNextMod.eval v.dcIn).2.1.1 w)) =
          ramRdAddr (ramCmdRd (qvecGet (DataCache.dcacheNextMod.eval v.dcIn).2.1.1 w))) := by
      rintro ⟨hWr1, hAdrEq⟩
      change qget((qvecGet (DataCache.dcacheNextMod.eval v.dcIn).2.1.1 w) .wr.wr_en) = 1#1 at hWr1
      rw [hRdAddr] at hAdrEq
      change qget((qvecGet (DataCache.dcacheNextMod.eval v.dcIn).2.1.1 w) .wr.wr_addr) = _ at hAdrEq
      rw [(hDcWr w).1, v.hDc.2.2.2.1] at hWr1
      rw [(hDcWr w).2, v.hDc.2.2.2.1] at hAdrEq
      obtain ⟨hCpuWr1, hHitW1⟩ := (bv1_and_eq_one_iff _ _).mp hWr1
      have hDcWbV1 : v.dcWbValid = 1#1 := by
        have h := ((bv1_and_eq_one_iff _ _).mp hCpuWr1).1
        rw [v.hDc.2.2.2.2.2.2.2.1] at h; exact h
      have hW1En1 :
          (cpuStages s.1).2.2.1.1 = 1#1 ∧ (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1 = 1#1 := by
        rw [v.hW1.2.2.1, hW.ptwWb0, bv1_or_zero] at hDcWbV1
        exact (bv1_and_eq_one_iff _ _).mp hDcWbV1
      obtain ⟨wb0, hWb0⟩ := Option.isSome_iff_exists.mp (hInv.wbPresence.mpr hW1En1.1)
      have hWs0 := hInv.stageSpec.wbSpec wb0 hWb0
      have hWbEn1 : wb0.ctrl.memEn = 1#1 := hWs0.ctrlMatch.2.2.2.1.symm.trans hW1En1.2
      have hWbMs := hWs0.memStageBMatch hWbEn1
      have hWbWr1 : wb0.ctrl.memWr = 1#1 := by
        have h := ((bv1_and_eq_one_iff _ _).mp ((bv1_and_eq_one_iff _ _).mp
          ((bv1_and_eq_one_iff _ _).mp hCpuWr1).2).2).1
        exact hWbMs.2.2.2.2.2.2.2.2.2.2.1.symm.trans h
      have hWbTag := (hDc.wbWaysHitsExact hW1En1.1 hW1En1.2 w).mp hHitW1
      have hSetEq :
          (DataCache.DataCacheStateRec.ofQ (cpuDCache s.1)).stageBMmu.physicalAddress.extractLsb'
            5 7 = m.storeAddr.extractLsb' 5 7 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hb := congrArg (fun x : BitVec 10 => x.getLsbD (3 + i)) hAdrEq
        simp only [BitVec.getLsbD_extractLsb', show 3 + i < 10 by omega, decide_true,
          Bool.true_and, show 2 + (3 + i) = 5 + i by omega, hi] at hb ⊢; exact hb
      have hSameW : wordAlign32 m.storeAddr = wordAlign32 wb0.storeAddr := by
        rw [← hWbMs.2.2.2.1]
        exact wordAlign32_eq_of_parts
          (hTagA.symm.trans (by rw [← hSetEq]; exact hWbTag.2)) hAdrEq.symm
      have hMskNe :=
        (hSide.noSubwordStoreLoadAlias wb0 hWb0 hWbEn1 hWbWr1).2 m hMG' hMem1 hWr0 hSameW
      have hCol1 : (Lsu.wrCollides (var := QType.interp) (fn := QType.interpFn)
          (.const (v.dcIn.2.2.2.2.2.1.1 &&& (BitVec.ofBool
            ((DataCache.DataCacheStateRec.ofQ (cpuDCache s.1)).stageBMmu.isIoAccess == 0#1) &&&
            ((DataCache.DataCacheStateRec.ofQ (cpuDCache s.1)).stageB.req.wr &&&
              (BitVec.ofBool (BitVec.ofBool
                ((DataCache.DataCacheStateRec.ofQ (cpuDCache s.1)).stageB.waysHits == 0#4) ==
                  0#1) &&&
              (BitVec.ofBool (v.dcIn.2.2.1.2.2.2.1 == 0#1) &&&
                (BitVec.ofBool (v.dcIn.2.2.1.2.2.2.2.1 == 0#1) &&&
                  BitVec.ofBool (v.dcIn.2.2.1.2.1 == 0#1))))))))
          (.const ((DataCache.DataCacheStateRec.ofQ
            (cpuDCache s.1)).stageBMmu.physicalAddress.extractLsb' 2 10))
          (.const (m.storeAddr.extractLsb' 2 10))
          (.const (Lsu.lsuByteMaskMod.eval
            (m.storeAddr.extractLsb' 0 2, m.inst.extractLsb' 12 2, ())))
          (.const (DataCache.DataCacheStateRec.ofQ (cpuDCache s.1)).stageB.mask)).interp =
            1#1 := by
        dsimp only [Lsu.wrCollides, QExpr.interp, QBinop.interp, QUnop.interp]
        rw [hCpuWr1, hAdrEq, hWbMs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        have hMskEq :
            Lsu.lsuByteMaskMod.eval (m.storeAddr.extractLsb' 0 2, m.inst.extractLsb' 12 2, ()) =
            m.storeMask := rfl
        rw [hMskEq, beq_self_eq_true, beq_false_of_ne hMskNe]; decide
      rw [hCol1] at hCol0
      simp only [show (1#1 != 0#1) = true by decide, ↓reduceIte] at hCol0
      exact absurd (hHitW1.symm.trans hCol0) (by decide)
    have hRdData :
        (s'.2.dcacheData w).rdReg = (s.2.dcacheData w).mem (m.storeAddr.extractLsb' 2 10) := by
      rw [hDataStep.2.2 hRdEn1 (fun ⟨h1, h2⟩ => hNoRdw ⟨h1, h2.symm⟩), hRdAddr]
    have hER0 : v.arbOut.2.1.2.1 = 0#1 := by
      rw [hW.exMovEq] at hEM1
      exact beq_iff_eq.mp ((bv1_ofBool_eq_one_iff _).mp ((bv1_and_eq_one_iff _ _).mp hEM1).2)
    have hRd0 : v.wbCommit.2.1 = 0#1 := by
      rw [hW.exRemEq] at hER0
      rcases bv1_cases v.wbCommit.2.1 with h0 | h1; exact h0
      rw [h1, bv1_one_or] at hER0; exact absurd hER0 (by decide)
    have hMB0 : ((cpuStages s.1).2.1.1 &&& (cpuStages s.1).2.1.2.2.2.2.2.1) = 0#1 := by
      rw [hW.exRemEq, hRd0, bv1_zero_or] at hER0; exact hER0
    have hNonSpec : (((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid == 1#1) &&
        ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo == 1#1)) = false := by
      rcases bv1_cases (cpuStages s.1).2.1.1 with h0 | h1
      · simp [StageRegs.PipeStagesStateRec.ofQ, StageRegs.MemStageRec.ofQ, h0]
      · rw [h1, bv1_one_and] at hMB0
        simp [StageRegs.PipeStagesStateRec.ofQ, StageRegs.MemStageRec.ofQ, hMB0]
    have hM2Addr : InM2Addr (wordAlign32 m.storeAddr) := by
      have hEx := (hEs.nonSpecMatch hNonSpec).2.2.2.2.2
      dsimp only [InstExecMatchesDatapath] at hEx
      have hM1' :
          (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m.inst)).ctrl.memEn = 1#1 := hMem1
      simp only [hM1', ↓reduceIte] at hEx
      have hAddrEq : m.storeAddr = (evalQFns AluBranchShift.srcPluginFn (0#1,
          g.archReg2 ⟨(m.inst.extractLsb' 15 5).toNat, (m.inst.extractLsb' 15 5).isLt⟩,
          g.archReg2 ⟨(m.inst.extractLsb' 20 5).toNat, (m.inst.extractLsb' 20 5).isLt⟩,
          m.pc, m.inst.extractLsb' 7 25,
          (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m.inst)).ctrl.src1Ctrl.toQ,
          (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m.inst)).ctrl.src2Ctrl.toQ,
          (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m.inst)).ctrl.src2ForceZero,
          (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m.inst)).ctrl.srcLessUns,
          (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval m.inst)).ctrl.srcUseSubLess,
          ())).2.2.1 :=
        hStoreAddr.trans (by
          rw [hSrcEq, (hEs.nonSpecMatch hNonSpec).2.1, (hEs.nonSpecMatch hNonSpec).2.2.1]; rfl)
      have hM2 := hEx.2.1; rw [← hAddrEq] at hM2
      rcases hM2 with ⟨hLo, hHi⟩; unfold InM2Addr; rw [wordAlign32_toNat]; omega
    have hOldMem : (s.2.dcacheData w).mem (m.storeAddr.extractLsb' 2 10) =
        g.archMem0.readWord32 (wordAlign32 m.storeAddr) := by
      rw [← bv32_set_word_eq_2_10 m.storeAddr, hInv.archMem0Eq]
      have hCoh := hInv.dcacheCoherent.validDataCoherent w (m.storeAddr.extractLsb' 5 7)
        (m.storeAddr.extractLsb' 2 3) hTagV
        (by rw [hTagA, tag_set_word_eq_wordAlign32]; exact hM2Addr)
        (fun h => absurd (hLdr0.symm.trans h.1) (by decide))
      rw [hTagA, tag_set_word_eq_wordAlign32] at hCoh; exact hCoh.2
    rw [hRdData, hOldMem]; dsimp only [nextPipeGhost]
    rcases bv1_cases v.wbCommit.1 with hF0 | hF1
    · simp [hF0]
    · simp only [hF1, ↓reduceIte]
      cases hWbOld : g.wbG with
      | none => simp [PipeGhost.archMem1, hWbOld]
      | some wb0 =>
        simp only [PipeGhost.archMem1, hWbOld, Option.elim, StageGhostEntry.applyMem]
        cases hStB : wb0.isStore with
        | false => rfl
        | true =>
          by_cases hSameW : wordAlign32 m.storeAddr = wordAlign32 wb0.storeAddr
          · exfalso
            have hWs0 := hInv.stageSpec.wbSpec wb0 hWbOld
            have hStDef := hWs0.isStoreDef; rw [hStB] at hStDef
            have hWbEn1 : wb0.ctrl.memEn = 1#1 := by
              rcases bv1_cases wb0.ctrl.memEn with h0 | h1; · rw [h0] at hStDef; simp at hStDef
              · exact h1
            have hWbWr1 : wb0.ctrl.memWr = 1#1 := by
              rcases bv1_cases wb0.ctrl.memWr with h0 | h1; · rw [h0] at hStDef; simp at hStDef
              · exact h1
            have hWbMs := hWs0.memStageBMatch hWbEn1
            have hWbV1 : (cpuStages s.1).2.2.1.1 = 1#1 := hInv.wbPresence.mp (by simp [hWbOld])
            have hWbEnRaw : (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1 = 1#1 :=
              hWs0.ctrlMatch.2.2.2.1.trans hWbEn1
            have hDcV1 : v.dcWbValid = 1#1 := by
              rw [v.hW1.2.2.1, hWbV1, hWbEnRaw, hW.ptwWb0]; decide
            have hSetEq : wb0.storeAddr.extractLsb' 5 7 = m.storeAddr.extractLsb' 5 7 := by
              have h := congrArg (BitVec.extractLsb' 5 7) hSameW
              rw [bv32_wordAlign_extract _ 5 7 (by omega) (by omega),
                  bv32_wordAlign_extract _ 5 7 (by omega) (by omega)] at h; exact h.symm
            have hTagEq : wb0.storeAddr.extractLsb' 12 20 = m.storeAddr.extractLsb' 12 20 := by
              have h := congrArg (BitVec.extractLsb' 12 20) hSameW
              rw [bv32_wordAlign_extract _ 12 20 (by omega) (by omega),
                  bv32_wordAlign_extract _ 12 20 (by omega) (by omega)] at h; exact h.symm
            have hWbHitW := hAux.wbStageBHitsMatch wb0 hWbOld hWbEn1 hWbWr1 w
              (by rw [hSetEq]; exact hTagV) (by rw [hSetEq, hTagEq]; exact hTagA)
            have hHitsNe0 : (DataCache.DataCacheStateRec.ofQ (cpuDCache s.1)).stageB.waysHits ≠
                0#4 := fun h0 => by
              have h1 := congrArg (BitVec.extractLsb' w.val 1) h0
              have hZ : (0#4 : BitVec 4).extractLsb' w.val 1 = 0#1 := by
                apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
              rw [hWbHitW, hZ] at h1; exact absurd h1 (by decide)
            have hP2P := (dcacheWbComb_m2_p2Ldr_props
              (cpuDCache s.1, v.dcWbValid, (cpuStages s.1).2.2.1.2.2.2.2.2.1, v.axiOut.1,
               v.axiOut.2.1.1, v.axiOut.2.1.2.2.1, v.axiOut.2.1.2.1, ())
              hDcV1 hWbMs.2.2.2.2.1 hWbMs.2.2.2.2.2.1 hWbMs.2.2.2.2.2.2.1 hWbMs.2.2.2.2.2.2.2.1
              hWbMs.2.2.2.2.2.2.2.2.1 hWbMs.2.2.2.2.2.2.2.2.2.1 hWbMs.2.2.2.2.2.2.2.2.2.2.2.2.1
              hWbMs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hWbMs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              hWbMs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hLdr0).2
              (hWbMs.2.2.2.2.2.2.2.2.2.2.1.trans hWbWr1)
            have hCpuWr1 : (v.dcIn.2.2.2.2.2.1.1 &&& (BitVec.ofBool
                ((DataCache.DataCacheStateRec.ofQ (cpuDCache s.1)).stageBMmu.isIoAccess == 0#1) &&&
                ((DataCache.DataCacheStateRec.ofQ (cpuDCache s.1)).stageB.req.wr &&&
                  (BitVec.ofBool (BitVec.ofBool
                    ((DataCache.DataCacheStateRec.ofQ (cpuDCache s.1)).stageB.waysHits == 0#4) ==
                      0#1) &&&
                  (BitVec.ofBool (v.dcIn.2.2.1.2.2.2.1 == 0#1) &&&
                    (BitVec.ofBool (v.dcIn.2.2.1.2.2.2.2.1 == 0#1) &&&
                      BitVec.ofBool (v.dcIn.2.2.1.2.1 == 0#1))))))) = 1#1 := by
              rw [v.hDc.2.2.2.2.2.2.2.1, v.hDc.2.2.2.2.1, v.hW1.2.2.2,
                hP2P.1, hP2P.2.1, hP2P.2.2, hDcV1,
                hWbMs.2.2.2.2.1, hWbMs.2.2.2.2.2.2.2.2.2.2.1, hWbWr1,
                beq_false_of_ne hHitsNe0]; dsimp only; decide
            have hAdrEq :
                (DataCache.DataCacheStateRec.ofQ
                  (cpuDCache s.1)).stageBMmu.physicalAddress.extractLsb' 2 10 =
                m.storeAddr.extractLsb' 2 10 := by
              rw [hWbMs.2.2.2.1]
              have h := congrArg (BitVec.extractLsb' 2 10) hSameW
              rw [bv32_wordAlign_extract _ 2 10 (by omega) (by omega),
                  bv32_wordAlign_extract _ 2 10 (by omega) (by omega)] at h; exact h.symm
            have hMskNe :=
              (hSide.noSubwordStoreLoadAlias wb0 hWbOld hWbEn1 hWbWr1).2 m hMG' hMem1 hWr0 hSameW
            have hCol1 : (Lsu.wrCollides (var := QType.interp) (fn := QType.interpFn)
                (.const (v.dcIn.2.2.2.2.2.1.1 &&& (BitVec.ofBool
                  ((DataCache.DataCacheStateRec.ofQ
                    (cpuDCache s.1)).stageBMmu.isIoAccess == 0#1) &&&
                  ((DataCache.DataCacheStateRec.ofQ (cpuDCache s.1)).stageB.req.wr &&&
                    (BitVec.ofBool (BitVec.ofBool
                      ((DataCache.DataCacheStateRec.ofQ (cpuDCache s.1)).stageB.waysHits == 0#4) ==
                        0#1) &&&
                    (BitVec.ofBool (v.dcIn.2.2.1.2.2.2.1 == 0#1) &&&
                      (BitVec.ofBool (v.dcIn.2.2.1.2.2.2.2.1 == 0#1) &&&
                        BitVec.ofBool (v.dcIn.2.2.1.2.1 == 0#1))))))))
                (.const ((DataCache.DataCacheStateRec.ofQ
                  (cpuDCache s.1)).stageBMmu.physicalAddress.extractLsb' 2 10))
                (.const (m.storeAddr.extractLsb' 2 10))
                (.const (Lsu.lsuByteMaskMod.eval
                  (m.storeAddr.extractLsb' 0 2, m.inst.extractLsb' 12 2, ())))
                (.const (DataCache.DataCacheStateRec.ofQ (cpuDCache s.1)).stageB.mask)).interp =
                  1#1 := by
              dsimp only [Lsu.wrCollides, QExpr.interp, QBinop.interp, QUnop.interp]
              rw [hCpuWr1, hAdrEq, hWbMs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
              have hMskEq :
                  Lsu.lsuByteMaskMod.eval
                    (m.storeAddr.extractLsb' 0 2, m.inst.extractLsb' 12 2, ()) =
                  m.storeMask := rfl
              rw [hMskEq, beq_self_eq_true, beq_false_of_ne hMskNe]; decide
            rw [hCol1] at hCol0
            simp only [show (1#1 != 0#1) = true by decide, ↓reduceIte] at hCol0
            exact absurd (hWbHitW.symm.trans hCol0) (by decide)
          · symm; apply readWord32_congr; intro j hj
            apply PhysMem.writeMasked32_disjoint_byte; intro k hk _ hEq
            apply hSameW; apply BitVec.eq_of_toNat_eq
            have hn := congrArg BitVec.toNat hEq
            have ha1 := (wordAlign32 m.storeAddr).isLt
            have ha2 := (wordAlign32 wb0.storeAddr).isLt
            have hMod1 : (wordAlign32 m.storeAddr).toNat % 4 = 0 := by rw [wordAlign32_toNat]; omega
            have hMod2 : (wordAlign32 wb0.storeAddr).toNat % 4 = 0 := by
              rw [wordAlign32_toNat]; omega
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hn; omega
  · -- Case 2: `memStuck = 1#1`, `mem` holds `g.memG`
    simp only [hMS1, show (1#1 : BitVec 1) ≠ 0#1 by decide, ↓reduceIte] at hMG'
    have hMR0 : v.arbOut.2.2.1.2.1 = 0#1 := by
      rcases bv1_cases v.arbOut.2.2.1.2.1 with h0 | h1; exact h0; simp [h1] at hMG'
    simp only [hMR0, ↓reduceIte] at hMG'
    exact pipeAux_memStageAInv_hold hInv hAux hDc hStep hDc' v hW hCpuCoreEq hMS1 hMG' hMem1 hM1'

/-! ## 3. Main 1-Step `PipeAuxInv` Preservation (`pipeAuxInv_preserve`) -/

/-- **Main 1-Step `PipeAuxInv` Preservation Theorem (`pipeAuxInv_preserve`):**
Preserves all 7 fields of `PipeAuxInv s' (nextPipeGhost v g)` across live `CoreBusStep`. -/
theorem pipeAuxInv_preserve {img : ByteArray} {baseAddr : BitVec 32}
    {s s' : CoreBridge.CoreWithRams} {env env' : Bao1xBusEnvState}
    {inp : Core.CpuAclkIn.interp} {coreO : VexCoreOut.interp} {g : PipeGhost}
    (hInv : PipeGhostInv img baseAddr s env g) (hAux : PipeAuxInv s g)
    (hDc : DCacheBusInv s env) (hStep : CoreBusStep s env inp s' env')
    (hNoRst : qget(inp.rst) = 0#1) (hDbgIdle : DebugMooreQuiescent qget(inp.dbgMoore))
    (hSide : PipeStepSideConds s env g) (hBare' : CoreBareMModeInv s')
    (hDc' : DCacheBusInv s' env') (hCodeEq : env'.codeMem = env.codeMem)
    (v : PipeFullViewAt s.1 (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)) s'.1 coreO)
    (hW : PipeFullWave123 v)
    (hCpuCoreEq : coreO = (cpuAclkStepFn s.1
      (feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp))).2) :
    PipeAuxInv s' (nextPipeGhost v g) := by
  have hPres := pipeGhost_presence_and_arch_preserve hInv hStep hNoRst hDbgIdle hSide hBare' v hW
  have hWbSpec := wbStageSpec_preserve hInv hAux hStep hNoRst hDbgIdle hSide hBare' hCodeEq v hW
  exact
    { wbBufCoherent := by
        rw [v.hRfMd.1, hW.effRst0]
        exact regFileNext_wbBuf_preserve (cpuRegFile s.1) _ _ _ hInv.bareMMode.bootX0ClrZero
      exBareMMode := fun e hEG' => by
        dsimp only [nextPipeGhost] at hEG'
        rcases bv1_cases v.arbOut.2.1.2.2.2.1 with hES0 | hES1
        · simp only [hES0, ↓reduceIte] at hEG'
          have hDM : v.stitch.2.2.2.2.2.1 = 1#1 ∧ v.arbOut.1.2.2.2.2.1 = 1#1 := by
            by_cases h : v.stitch.2.2.2.2.2.1 = 1#1 ∧ v.arbOut.1.2.2.2.2.1 = 1#1
            · exact h
            · simp [h] at hEG'
          simp only [hDM.1, hDM.2, and_self, ↓reduceIte, Option.some.injEq] at hEG'
          subst hEG'
          have hSH := (bv1_and_eq_one_iff _ _).mp (hW.stitchV ▸ hDM.1)
          change IsBareMModeRv32imInst v.stitch.2.2.2.2.2.2.2.1
          rw [hW.stitchInst hDM.1]; exact (hSide.decInImg hSH.1 hSH.2).2.2
        · simp only [hES1, show (1#1 : BitVec 1) ≠ 0#1 by decide, ↓reduceIte] at hEG'
          rcases bv1_cases v.arbOut.2.1.2.1 with hER0 | hER1
          · simp only [hER0, ↓reduceIte] at hEG'; exact hAux.exBareMMode e hEG'
          · simp [hER1] at hEG'
      storeDataDef := fun e hOr => by
        rcases hOr with hEG' | hMG'
        · dsimp only [nextPipeGhost] at hEG'
          rcases bv1_cases v.arbOut.2.1.2.2.2.1 with hES0 | hES1
          · simp only [hES0, ↓reduceIte] at hEG'
            have hDM : v.stitch.2.2.2.2.2.1 = 1#1 ∧ v.arbOut.1.2.2.2.2.1 = 1#1 := by
              by_cases h : v.stitch.2.2.2.2.2.1 = 1#1 ∧ v.arbOut.1.2.2.2.2.1 = 1#1
              · exact h
              · simp [h] at hEG'
            simp only [hDM.1, hDM.2, and_self, ↓reduceIte, Option.some.injEq] at hEG'
            subst hEG'
            exact ⟨by dsimp only [mkDecodeGhostEntry]; rw [bv32_f3_lo2], fun _ => rfl⟩
          · simp only [hES1, show (1#1 : BitVec 1) ≠ 0#1 by decide, ↓reduceIte] at hEG'
            rcases bv1_cases v.arbOut.2.1.2.1 with hER0 | hER1
            · simp only [hER0, ↓reduceIte] at hEG'; exact hAux.storeDataDef e (Or.inl hEG')
            · simp [hER1] at hEG'
        · dsimp only [nextPipeGhost] at hMG'
          rcases bv1_cases v.arbOut.2.2.1.2.2.2.1 with hMS0 | hMS1
          · simp only [hMS0, ↓reduceIte] at hMG'
            rcases bv1_cases v.arbOut.2.1.2.2.2.2.1 with h0 | h1
            · simp [h0] at hMG'
            · simp only [h1, ↓reduceIte] at hMG'; exact hAux.storeDataDef e (Or.inl hMG')
          · simp only [hMS1, show (1#1 : BitVec 1) ≠ 0#1 by decide, ↓reduceIte] at hMG'
            rcases bv1_cases v.arbOut.2.2.1.2.1 with h0 | h1
            · simp only [h0, ↓reduceIte] at hMG'; exact hAux.storeDataDef e (Or.inr hMG')
            · simp [h1] at hMG'
      dcLoaderPipeInv := pipeAux_dcLoaderPipeInv_preserve hInv hDc' v hW
      divCounterInv := pipeAux_divCounterInv_preserve hInv hAux v hW
      memStageAInv := pipeAux_memStageAInv_preserve hInv hAux hDc hStep hNoRst hDbgIdle hSide
        hBare' hDc' v hW hCpuCoreEq
      wbStageBHitsMatch := fun w hWG' hMem1 _ way hV hA => by
        have hW1' : qget((cpuStages s'.1) .wb.valid) = 1#1 := hPres.2.2.1.mp (by simp [hWG'])
        have hWs' := hWbSpec w hWG'
        have hWE1' : qget((cpuStages s'.1) .wb.ctrl.memEn) = 1#1 :=
          hWs'.ctrlMatch.2.2.2.1.trans hMem1
        have hPhys : qget((cpuDCache s'.1) .stageBMmu.physicalAddress) = w.storeAddr :=
          (hWs'.memStageBMatch hMem1).2.2.2.1
        exact (hDc'.wbWaysHitsExact hW1' hWE1' way).mpr (by rw [hPhys]; exact ⟨hV, hA⟩) }

/-! ## 4. Full Closed-Loop Core Inductive Invariant (`FullCoreInv`) -/

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- **Full Closed-Loop Core Inductive Invariant (`FullCoreInv`):**
Bundles `PipeGhostInv`, `PipeAuxInv`, `ICacheBusInv`, `ICacheNoTagError`, and `DCacheBusInv`
into a single self-contained inductive invariant over `CoreBusStep`. -/
structure FullCoreInv (img : ByteArray) (baseAddr : BitVec 32)
    (s : CoreBridge.CoreWithRams) (env : Bao1xBusEnvState) (g : PipeGhost) : Prop where
  pipe    : PipeGhostInv img baseAddr s env g
  aux     : PipeAuxInv s g
  icBus   : ICacheBusInv img baseAddr s env
  icNoErr : ICacheNoTagError s
  dcBus   : DCacheBusInv s env

/-- **Clean Entry Establishes `FullCoreInv` (`fullCoreInv_of_cleanEntry`):** -/
theorem fullCoreInv_of_cleanEntry (img : ByteArray) (baseAddr : BitVec 32)
    (s : CoreBridge.CoreWithRams) (env : Bao1xBusEnvState) (pc0 : BitVec 32)
    (hClean : Bao1xCleanCoreEntry img baseAddr s env pc0)
    (hIcNoErr : ICacheNoTagError s) :
    ∃ g : PipeGhost, FullCoreInv img baseAddr s env g ∧
      g.wbG = none ∧ g.memG = none ∧ g.exG = none ∧ absPc s.1 = pc0 := by
  obtain ⟨g, hPipe, hWb, hMem, hEx, hPc⟩ := pipeGhostInv_of_cleanEntry img baseAddr s env pc0 hClean
  exact ⟨g,
    { pipe    := hPipe
      aux     := pipeAuxInv_of_cleanEntry img baseAddr s env pc0 g hClean hWb hMem hEx
      icBus   := icacheBusInv_of_cleanEntry img baseAddr s env pc0 hClean
      icNoErr := hIcNoErr
      dcBus   := dcacheBusInv_of_cleanEntry img baseAddr s env pc0 hClean },
    hWb, hMem, hEx, hPc⟩

/-- **Main 1-Step Closed-Loop Preservation of `FullCoreInv` (`fullCoreInv_preserve`):**
Automatically discharges `hIcTagUniq'`, `hDcTagUniq'`, `hIbusNoSpur`, `hExNoCsrMgmt`,
`dcacheUniqueTag`, `noSubwordStoreLoadAlias`, and `hS1TagNoErr` from `FullCoreInv`, requiring
only the 5 minimal semantic side conditions on decoded instructions and full-word M2 stores! -/
theorem fullCoreInv_preserve (img : ByteArray) (baseAddr : BitVec 32)
    (s s' : CoreBridge.CoreWithRams) (env env' : Bao1xBusEnvState)
    (inp : Core.CpuAclkIn.interp) (g : PipeGhost)
    (hFull : FullCoreInv img baseAddr s env g)
    (hStep : CoreBusStep s env inp s' env')
    (hNoRst : qget(inp.rst) = 0#1) (hDbgIdle : DebugMooreQuiescent qget(inp.dbgMoore))
    (hDecInImg :
      (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
      qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
      let pc := (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc
      let inst := qget((icDecode (cpuICache s.1)) .fetchData)
      pc.extractLsb' 0 2 = 0#2 ∧ env.codeMem.readWord32 pc = inst ∧ IsBareMModeRv32imInst inst)
    (hDecAccessOk :
      (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
      qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
      let pc := (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc
      let inst := qget((icDecode (cpuICache s.1)) .fetchData)
      let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl
      let rs1 := g.archReg3 ⟨(inst.extractLsb' 15 5).toNat, (inst.extractLsb' 15 5).isLt⟩
      let rs2 := g.archReg3 ⟨(inst.extractLsb' 20 5).toNat, (inst.extractLsb' 20 5).isLt⟩
      let srcOut := evalQFns AluBranchShift.srcPluginFn
        (0#1, rs1, rs2, pc, inst.extractLsb' 7 25, c.src1Ctrl.toQ, c.src2Ctrl.toQ,
         c.src2ForceZero, c.srcLessUns, c.srcUseSubLess, ())
      let brOut := AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
        (c.branchCtrl.toQ, 0#1, 0#1, rs1, pc.extractLsb' 1 31, inst.extractLsb' 7 25, srcOut, ()))
      (c.memEn = 1#1 →
        Lsu.lsuIsMisalignedMod.eval
          (srcOut.2.2.1.extractLsb' 0 2, inst.extractLsb' 12 2, ()) = 0#1 ∧
        InM2Addr srcOut.2.2.1) ∧
      (c.memEn = 0#1 → brOut.branchDo = 1#1 →
        (BitVec.cast (by decide : 31 + 1 = 32) (brOut.targetPcHi ++ 0#1)).extractLsb' 0 2 = 0#2))
    (hDecUnusedReg :
      (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
      qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
      let inst := qget((icDecode (cpuICache s.1)) .fetchData)
      let d := Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)
      let ex := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex
      let mem := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem
      (d.rs1Use = 0#1 →
        (ex.valid = 1#1 → ex.ctrl.mem.wb.rfWe = 1#1 →
          ex.inst.extractLsb' 7 5 = inst.extractLsb' 15 5 → ex.ctrl.bypEx = 1#1) ∧
        (mem.valid = 1#1 → mem.ctrl.wb.rfWe = 1#1 →
          mem.inst.rd = inst.extractLsb' 15 5 → mem.ctrl.bypMem = 1#1)) ∧
      (d.rs2Use = 0#1 →
        (ex.valid = 1#1 → ex.ctrl.mem.wb.rfWe = 1#1 →
          ex.inst.extractLsb' 7 5 = inst.extractLsb' 20 5 → ex.ctrl.bypEx = 1#1) ∧
        (mem.valid = 1#1 → mem.ctrl.wb.rfWe = 1#1 →
          mem.inst.rd = inst.extractLsb' 20 5 → mem.ctrl.bypMem = 1#1)))
    (hFullWord : ∀ w, g.wbG = some w → w.isStore = true →
      InM2Addr w.storeAddr ∧ w.storeMask = 0xF#4)
    (hBtfnAligned :
      (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
      qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
      (btfnPredNextPc (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc
        qget((icDecode (cpuICache s.1)) .fetchData)).extractLsb' 0 2 = 0#2) :
    ∃ g' : PipeGhost,
      FullCoreInv img baseAddr s' env' g' ∧
      (qget((coreWbCommit s.1) .fire) = 1#1 →
        ∃ w, g.wbG = some w ∧ g'.archReg0 = w.applyRegs g.archReg0 ∧
          g'.archMem0 = w.applyMem g.archMem0 ∧ absPc s'.1 = w.nextPc) ∧
      (qget((coreWbCommit s.1) .fire) = 0#1 →
        g'.archReg0 = g.archReg0 ∧ g'.archMem0 = g.archMem0 ∧ absPc s'.1 = absPc s.1) := by
  -- 1. Preserve ICacheNoTagError, ICacheBusInv, and DCacheBusInv
  have hIcNoErr' := icacheNoTagError_preserve img baseAddr s s' env env' inp
    hFull.pipe.bareMMode hFull.icBus hFull.icNoErr hStep hNoRst
  obtain ⟨hIcBus', hCodeEq⟩ := icacheBusInv_preserve img baseAddr s s' env env' inp
    hFull.pipe.bareMMode hFull.icBus hFull.pipe.codeMemHasImg hStep hNoRst hDbgIdle
    (s1TagNoErr_of_noTagError hFull.icNoErr)
  have hDcBus' := dcacheBusInv_preserve img baseAddr s s' env env' inp g
    hFull.pipe hFull.dcBus hStep hNoRst hDbgIdle hFullWord
  -- 2. Discharge `hExNoCsrMgmt` from `FullCoreInv` and preserve `CoreBareMModeInv`
  have hExNoCsrMgmt : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.ctrl.mem.isCsr = 0#1 ∧
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.ctrl.memMgmt = 0#1 := fun hEx1 => by
    obtain ⟨e, hEG⟩ := Option.isSome_iff_exists.mp (hFull.pipe.exPresence.mpr hEx1)
    have hBare := hFull.aux.exBareMMode e hEG
    have hCtrl := (hFull.pipe.stageSpec.exSpec e hEG).stageMatch.2.2.2.1
    rw [hCtrl]; exact ⟨hBare.2.2.1, hBare.2.2.2.2.2.1⟩
  obtain ⟨hBare', hAwFalse'⟩ := pipeGhostInv_preserve_bareMMode img baseAddr s s' env env' inp g
    hFull.pipe hStep hNoRst hDbgIdle hFull.icBus.idleNoBurst
    (fun hS2 hHv => ⟨(hDecInImg hS2 hHv).2.2, hBtfnAligned hS2 hHv⟩)
    hExNoCsrMgmt (icacheBusInv_hIcTagUniq hIcBus') (fun set _ => hDcBus'.tagUniq set)
  -- 3. Assemble `PipeStepSideConds` automatically from `hFullWord` + `hFull.dcBus.tagUniq`
  have hSide : PipeStepSideConds s env g :=
    { decInImg := hDecInImg
      decAccessOk := hDecAccessOk
      decUnusedRegNoUnbypConflict := hDecUnusedReg
      noSubwordStoreLoadAlias := fun w hWG hEn1 hWr1 => by
        have hSt : w.isStore = true := by
          rw [(hFull.pipe.stageSpec.wbSpec w hWG).isStoreDef, hEn1, hWr1]; decide
        have hMaskF : w.storeMask = 0xF#4 := (hFullWord w hWG hSt).2
        rw [hMaskF]
        exact ⟨fun m _ _ _ _ => bv4_and_full_ne_zero m.storeMask (lsuByteMask_ne_zero _ _),
               fun e _ _ _ _ => bv4_and_full_ne_zero e.storeMask (lsuByteMask_ne_zero _ _)⟩
      dcacheUniqueTag := fun set w1 w2 hv1 hv2 ha =>
        hFull.dcBus.tagUniq set _ w1 w2 hv1 rfl hv2 ha.symm }
  -- 4. Shared `PipeFullViewAt` for simultaneous `PipeGhostInv` + `PipeAuxInv` preservation
  let effIn := feedRamsToCpuAclk s.2 (feedCoreBusEnv env inp)
  obtain ⟨v⟩ := stepCpuAclk_fullView s.1 effIn
  have hCpuEq : s'.1 = (cpuAclkStepFn s.1 effIn).1 := hStep.1.1
  have hV : PipeFullViewAt s.1 effIn s'.1 (cpuAclkStepFn s.1 effIn).2 := hCpuEq ▸ v
  have hW := pipeGhostInv_fullWave123 hFull.pipe hFull.aux hNoRst hDbgIdle hSide hV
  have hPres := pipeGhost_presence_and_arch_preserve hFull.pipe hStep hNoRst hDbgIdle hSide
    hBare' hV hW
  have hWbSpec := wbStageSpec_preserve hFull.pipe hFull.aux hStep hNoRst hDbgIdle hSide hBare'
    hCodeEq hV hW
  have hMemSpec := memStageSpec_preserve hFull.pipe hFull.aux hStep hNoRst hDbgIdle hSide hBare'
    hCodeEq hV hW
  have hExSpec := exStageSpec_preserve hFull.pipe hFull.aux hStep hNoRst hDbgIdle hSide hBare'
    hCodeEq hV hW
  have hPcChain := pipePcChainInv_preserve hFull.pipe hFull.aux hNoRst hDbgIdle hSide hV hW
  let g' := nextPipeGhost hV g
  have hStageSpec : PipeStageSpec s' env' g' := ⟨hWbSpec, hMemSpec, hExSpec, hPcChain⟩
  have hAbsEq := absPcEq_preserve s' env' g' hBare' hPres.2.2.1 hPres.2.2.2.1 hPres.2.2.2.2.1
    hStageSpec
  have hPipe' : PipeGhostInv img baseAddr s' env' g' :=
    ⟨hBare', hIcBus'.coherent, dcacheMemCoherent_toBase hDcBus'.coherent,
     hCodeEq.symm ▸ hFull.pipe.codeMemHasImg, hAwFalse',
     hPres.1, hPres.2.1, hPres.2.2.1, hPres.2.2.2.1, hPres.2.2.2.2.1, hStageSpec, hAbsEq⟩
  have hAux' : PipeAuxInv s' g' :=
    pipeAuxInv_preserve hFull.pipe hFull.aux hFull.dcBus hStep hNoRst hDbgIdle hSide hBare'
      hDcBus' hCodeEq hV hW rfl
  have hDecNoExc : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
      qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
      IsBareMModeRv32imInst qget((icDecode (cpuICache s.1)) .fetchData) :=
    fun h1 h2 => (hDecInImg h1 h2).2.2
  refine ⟨g', ⟨hPipe', hAux', hIcBus', hIcNoErr', hDcBus'⟩, fun hFire1 => ?_, fun hFire0 => ?_⟩
  · have hW1 : (cpuStages s.1).2.2.1.1 = 1#1 := by
      rcases bv1_cases (cpuStages s.1).2.2.1.1 with h0 | h1
      · exfalso
        have hF0 : hV.wbCommit.1 = 0#1 := by
          rw [hV.hWbCommit.2, h0]; change (0#1 &&& _) = 0#1; simp
        exact absurd (hF0.symm.trans (hV.hWbCommit.1.symm ▸ hFire1)) (by decide)
      · exact h1
    cases hWG : g.wbG with
    | none => have := hFull.pipe.wbPresence.mpr hW1; simp [hWG] at this
    | some w =>
      have hCm := wb_commit_updates_arch_of_pipeGhostInv img baseAddr s s' env env' inp g w
        hFull.pipe hStep hNoRst hDbgIdle hWG hFire1 hDecNoExc hBare'.hadExcZero hBare'.excValidsZero
      refine ⟨w, rfl, hPres.1.trans hCm.2.1, hPres.2.1.trans hCm.2.2.1, hCm.2.2.2⟩
  · have hSt := wb_stutter_preserves_arch_of_pipeGhostInv img baseAddr s s' env env' inp g
      hFull.pipe hStep hNoRst hDbgIdle hFire0 hDecNoExc hBare'.hadExcZero hBare'.excValidsZero
    exact ⟨hPres.1.trans hSt.1, hPres.2.1.trans hSt.2.1, hSt.2.2⟩

/-! ## 5. Axiom Hygiene Audit (`<= std3`, Zero `sorry`, Zero `native_decide`, Zero `bv_decide`) -/

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.pipeAuxInv_preserve'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pipeAuxInv_preserve

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.fullCoreInv_of_cleanEntry'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fullCoreInv_of_cleanEntry

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.fullCoreInv_preserve'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fullCoreInv_preserve

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

end
