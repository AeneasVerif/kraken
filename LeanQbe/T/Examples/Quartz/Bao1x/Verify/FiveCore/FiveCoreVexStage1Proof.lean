/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreVexStage1Step
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.SocStepView
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# VexRiscv Stage-1 End-to-End Safety, Reachability, & M0 Pin Bridge (`FiveCoreVexStage1Proof`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreVexStage1Proof`)

Strictly Tier-0 (`<= std3`, zero `sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`),
building on `FiveCoreVexStage1Step` (`vexStage1_fetchDecode_at`, `vexStage1_load_verify_safety`,
`load_verify_loop_reaches`) to prove:

1. **Full End-to-End `vexStage1Bytes` Safety (`fiveCore_vexStage1_safety`,
   `fiveCore_vexStage1_done_correct`):**
   Parameterized over ANY `x : BitVec 32`, ANY arbitrary `initRams`, ANY `initLatch`, ANY
   `initPclkSnap`, and ANY `BioInv` satisfying `BioPipelineContract x BioInv`: every reachable
   state at `VEX_DONE_PC` satisfies `a0 = fiveCoreSpec x`, `memLoadU32 dmem
   FIVE_CORE_RESULT_ADDR (fiveCoreSpec x)`, and `FiveCoreMemLayout dmem x`.
2. **Constructive Reachability (`fiveCore_vexStage1_reaches_done`):**
   Given `BioProgressWitness x`, constructs an explicit `FiveCoreSteps` run from
   `VEX_STAGE1_ENTRY_PC` to `VEX_DONE_PC` for arbitrary `x`, `initRams`, `imemLatch`, and
   `pclkSnap`.
3. **M0 Hardware Fabric & Pin Bridges (`vexStage1BioM0Addrs_valid`,
   `fiveCore_vexStage1_m0_fabric_bridge`, `fiveCore_m0_read_roundtrip_to_pins_and_log`,
   `fiveCore_vexStage1_m0_pins_bridge`):**
   Proves all `29` touched BIO M0 addresses satisfy `IsBioM0Addr`, `InM0Addr`, 4-byte alignment,
   and `ValidRiscvWriteLane _ 0xF#4`, connects directly to `MmioFabricBridge` 9-cycle
   `qAxiCrossbar` + `adapter0` write/read round-trips (`audit_axioms --strict-std3` `bad = 0`),
   and connects directly to `SocStepView` `qCramAxiSoc` `p_axi_*` pin handshakes.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiFabric
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CramAxiSoc
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.CorrectnessSpec
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

/-! ## 3. Full End-to-End `vexStage1Bytes` Safety Under Conservative `AmbaBusStep` -/

private theorem int_ofBytes_toBytes4_bv32 (v : BitVec 32) :
    Int.ofBytes (Int.toBytes 4 v.toInt) = (v.toNat : Int) := by
  rw [ofBytes_toBytes]
  simp only [Int.take, BitVec.toInt]
  have hlt := v.isLt
  split <;> omega

private theorem fiveCoreMemLayout_store_result {dmem : Mem 32} {x v : BitVec 32}
    (hL : FiveCoreMemLayout dmem x) :
    let dmem' := Mem.storeInt dmem FIVE_CORE_RESULT_ADDR 4 v.toInt
    FiveCoreMemLayout dmem' x ∧ memLoadU32 dmem' FIVE_CORE_RESULT_ADDR v := by
  have hSpan : InSramSpan FIVE_CORE_RESULT_ADDR 4 := by
    unfold InSramSpan FIVE_CORE_RESULT_ADDR SRAM_BASE SRAM_TOP; decide
  have hBoot0' : Bao1xMmioMemLayout (Mem.storeInt dmem FIVE_CORE_RESULT_ADDR 4 v.toInt) :=
    sram_storeInt_preserves_layout hL.1 hSpan v.toInt
  have hStage1' : ∀ off, off + 4 ≤ vexStage1Bytes.size →
      Mem.loadInt (Mem.storeInt dmem FIVE_CORE_RESULT_ADDR 4 v.toInt)
        (BOOT1_START + BitVec.ofNat 32 off) 4 =
        some ((FiveCore.readU32LE vexStage1Bytes off).toNat : Int) := by
    intro off hoff
    have hSz : vexStage1Bytes.size = 1056 := vexStage1_partition_and_rodata_exact.2.2.2.1
    rw [loadInt_storeInt_disjoint_by_pred (by decide)]
    · exact hL.2.1 off hoff
    · intro i hi j hj hEq
      have hNat := congrArg BitVec.toNat hEq
      have hB1 : BOOT1_START.toNat = 0x6002_0000 := by decide
      have hRes : FIVE_CORE_RESULT_ADDR.toNat = 0x6101_0004 := by decide
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, bv32_add_ofNat_toNat (by omega),
          bv32_add_ofNat_toNat (by omega)] at hNat
      omega
  have hSeed' : Mem.loadInt (Mem.storeInt dmem FIVE_CORE_RESULT_ADDR 4 v.toInt)
      FIVE_CORE_SEED_ADDR 4 = some (x.toNat : Int) := by
    rw [loadInt_storeInt_disjoint_by_pred (by decide)]
    · exact hL.2.2.1
    · intro i hi j hj hEq
      have hNat := congrArg BitVec.toNat hEq
      have hS : FIVE_CORE_SEED_ADDR.toNat = 0x6002_0500 := by decide
      have hR : FIVE_CORE_RESULT_ADDR.toNat = 0x6101_0004 := by decide
      rw [bv32_add_ofNat_toNat (by omega), bv32_add_ofNat_toNat (by omega)] at hNat
      omega
  have hResLoad : memLoadU32 (Mem.storeInt dmem FIVE_CORE_RESULT_ADDR 4 v.toInt)
      FIVE_CORE_RESULT_ADDR v := by
    unfold memLoadU32
    rw [mem_loadInt_storeInt_self (by decide), int_ofBytes_toBytes4_bv32]
  exact ⟨⟨hBoot0', hStage1', hSeed', ⟨(v.toNat : Int), hResLoad⟩⟩, hResLoad⟩

private theorem bioDisabledFrame_trans {b0 b1 b2 : BioSystem}
    (h01 : BioDisabledFrame b0 b1) (h12 : BioDisabledFrame b1 b2) :
    BioDisabledFrame b0 b2 := by
  rcases h01 with ⟨_, hc1, hf1, he1, hfe1, hx1, hfl1, hi1,
    go1, gd1, goi1, goei1, gii1, gso1, gsi1, gsn1⟩
  rcases h12 with ⟨hd2, hc2, hf2, he2, hfe2, hx2, hfl2, hi2,
    go2, gd2, goi2, goei2, gii2, gso2, gsi2, gsn2⟩
  exact ⟨hd2, hc2.trans hc1, hf2.trans hf1, he2.trans he1, hfe2.trans hfe1, hx2.trans hx1,
    hfl2.trans hfl1, hi2.trans hi1, go2.trans go1, gd2.trans gd1, goi2.trans goi1,
    goei2.trans goei1, gii2.trans gii1, gso2.trans gso1, gsi2.trans gsi1, fun h0 =>
      let ⟨a1, b1⟩ := gsn1 h0
      let ⟨a2, b2⟩ := gsn2 (gso1.trans h0)
      ⟨a2.trans a1, b2.trans b1⟩⟩

private theorem bv32_and3_zero_bits {v : BitVec 32} (h : (v &&& 3#32) = 0#32) :
    v.getLsbD 0 = false ∧ v.getLsbD 1 = false := by
  constructor
  · have h0 := congrArg (fun x => x.getLsbD 0) h
    simpa [BitVec.getLsbD_and] using h0
  · have h1 := congrArg (fun x => x.getLsbD 1) h
    simpa [BitVec.getLsbD_and] using h1

private theorem bv32_and2_ne_zero_iff (v : BitVec 32) :
    (v &&& 2#32) ≠ 0#32 ↔ v.getLsbD 1 = true := by
  constructor
  · intro hNe
    cases hb : v.getLsbD 1
    · exfalso; apply hNe; apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases h1 : i = 1
      · subst h1; rw [hb]; rfl
      · have h2 : (2#32).getLsbD i = false := by
          simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
          cases i with
          | zero => decide
          | succ m =>
            have hp : 4 ≤ 2 ^ (m + 1) := by
              have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ m + 1); omega
            have hd : 2 / 2 ^ (m + 1) = 0 := Nat.div_eq_of_lt (by omega)
            simp [show 2 % 2 ^ 32 = 2 from rfl, hd]
        rw [h2, Bool.and_false]
    · rfl
  · intro hb hZ
    have h1 := congrArg (fun x => x.getLsbD 1) hZ
    rw [BitVec.getLsbD_and, hb, BitVec.getLsbD_zero] at h1
    exact absurd h1 (by decide)

private theorem bv32_and1_ne_zero_iff (v : BitVec 32) :
    (v &&& 1#32) ≠ 0#32 ↔ v.getLsbD 0 = true := by
  constructor
  · intro hNe
    cases hb : v.getLsbD 0
    · exfalso; apply hNe; apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      cases i with
      | zero => rw [hb]; rfl
      | succ m =>
        have h1 : (1#32).getLsbD (m + 1) = false := by
          simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hp : 2 ≤ 2 ^ (m + 1) := by
            have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ m + 1); omega
          have hd : 1 / 2 ^ (m + 1) = 0 := Nat.div_eq_of_lt (by omega)
          simp [show 1 % 2 ^ 32 = 1 from rfl, hd]
        rw [h1, Bool.and_false]
    · rfl
  · intro hb hZ
    have h0 := congrArg (fun x => x.getLsbD 0) hZ
    rw [BitVec.getLsbD_and, hb, BitVec.getLsbD_zero] at h0
    exact absurd h0 (by decide)

private def coreRodataWordOff (cid : CoreId) : Nat :=
  match cid.val with | 0 => 0 | 1 => 7 | 2 => 11 | _ => 17

private def coreRodataBase (cid : CoreId) : BitVec 32 :=
  VEX_RODATA_PC + BitVec.ofNat 32 (4 * coreRodataWordOff cid)

private def coreRetPc (cid : CoreId) : BitVec 32 :=
  match cid.val with
  | 0 => vexStage1Pc 10
  | 1 => vexStage1Pc 13
  | 2 => vexStage1Pc 16
  | _ => vexStage1Pc 19

private def coreJalImm (cid : CoreId) : Int64 :=
  match cid.val with | 0 => 100 | 1 => 88 | 2 => 76 | _ => 64

private theorem core_all_props (cid : CoreId) :
    0 < (bioProgWords cid).length ∧
    (bioProgWords cid).length ≤ 1024 ∧
    (coreRodataBase cid).toNat % 4 = 0 ∧
    (coreRodataBase cid).toNat + 4 * (bioProgWords cid).length < 2 ^ 32 ∧
    (coreRetPc cid).toNat % 2 = 0 ∧
    (coreRetPc cid).toNat ≤ 0x6002_034C ∧
    vexStage1Pc (7 + 3 * cid.val) + 4#32 = vexStage1Pc (8 + 3 * cid.val) ∧
    vexStage1Pc (8 + 3 * cid.val) + 4#32 = vexStage1Pc (9 + 3 * cid.val) ∧
    ((Int64.ofNat (0x50125 + cid.val)).toBitVec.setWidth 32) <<< 12 = imemWordAddr cid 0#10 ∧
    (Int64.ofNat (bioProgWords cid).length).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (bioProgWords cid).length ∧
    vexStage1Pc (9 + 3 * cid.val) + (coreJalImm cid).toBitVec.setWidth 32 = vexStage1Pc 34 ∧
    vexStage1Pc (9 + 3 * cid.val) + 4#32 = coreRetPc cid ∧
    pc64 (vexStage1Pc 34) ≠ pc64 (coreRetPc cid) := by
  revert cid; decide

private theorem core_rodataBase_toNat (cid : CoreId) :
    (coreRodataBase cid).toNat =
      BOOT1_START.toNat + VEX_RODATA_OFF + 4 * coreRodataWordOff cid := by
  revert cid; decide

private theorem core_rodata_next :
    coreRodataBase ⟨0, by decide⟩ + BitVec.ofNat 32 (4 * (bioProgWords ⟨0, by decide⟩).length) =
      coreRodataBase ⟨1, by decide⟩ ∧
    coreRodataBase ⟨1, by decide⟩ + BitVec.ofNat 32 (4 * (bioProgWords ⟨1, by decide⟩).length) =
      coreRodataBase ⟨2, by decide⟩ ∧
    coreRodataBase ⟨2, by decide⟩ + BitVec.ofNat 32 (4 * (bioProgWords ⟨2, by decide⟩).length) =
      coreRodataBase ⟨3, by decide⟩ := by
  decide

private theorem coreRodata_bound (c : CoreId) :
    coreRodataWordOff c + (bioProgWords c).length ≤ allBioProgWords.length := by
  revert c; decide

private theorem coreRodata_word_eq (c : CoreId) (k : Fin (bioProgWords c).length) :
    allBioProgWords[coreRodataWordOff c + k.val]'(by
      have := coreRodata_bound c; have := k.isLt; omega) = (bioProgWords c)[k.val] := by
  revert c k; decide

private theorem coreRodata_load {dmem : Mem 32} {x : BitVec 32}
    (hL : FiveCoreMemLayout dmem x) (cid : CoreId) :
    ∀ (j : Nat) (hj : j < (bioProgWords cid).length),
      Mem.loadInt dmem (coreRodataBase cid + BitVec.ofNat 32 (4 * j)) 4 =
        some ((bioProgWords cid)[j].toNat : Int) := by
  intro j hj
  have hSz : vexStage1Bytes.size = 1056 := vexStage1_partition_and_rodata_exact.2.2.2.1
  have hB1 : BOOT1_START.toNat = 0x6002_0000 := by decide
  have hRo : VEX_RODATA_OFF = 0x3BC := rfl
  have hBound := coreRodata_bound cid
  have hIdxLt : coreRodataWordOff cid + j < allBioProgWords.length := by omega
  have hOffEq : coreRodataBase cid + BitVec.ofNat 32 (4 * j) =
      BOOT1_START + BitVec.ofNat 32 (VEX_RODATA_OFF + 4 * (coreRodataWordOff cid + j)) := by
    apply BitVec.eq_of_toNat_eq
    have hBase := core_rodataBase_toNat cid
    have hLen := allBioProgWords_length
    rw [bv32_add_ofNat_toNat (by omega), bv32_add_ofNat_toNat (by omega), hBase]
    omega
  rw [hOffEq]
  have hMem := hL.2.1 (VEX_RODATA_OFF + 4 * (coreRodataWordOff cid + j))
    (by have := allBioProgWords_length; omega)
  rw [hMem, vexStage1_partition_and_rodata_exact.2.2.2.2.2 (coreRodataWordOff cid + j) hIdxLt]
  rw [coreRodata_word_eq cid ⟨j, hj⟩]

private def CoresLoadedBefore (n : Nat) (bio : BioSystem) : Prop :=
  ∀ (cid : CoreId), cid.val < n →
    ∀ (i : Nat) (hi : i < (bioProgWords cid).length),
      (bio.shared.imems.get cid).readWord (BitVec.ofNat 10 i) = (bioProgWords cid)[i]

private theorem coresLoadedBefore_succ {cid : CoreId} {bio0 bio1 : BioSystem}
    (hPrev : CoresLoadedBefore cid.val bio0)
    (hOther : ∀ c' : CoreId, c' ≠ cid → bio1.shared.imems.get c' = bio0.shared.imems.get c')
    (hCur : DonePrefix cid (bioProgWords cid) (bioProgWords cid).length bio1) :
    CoresLoadedBefore (cid.val + 1) bio1 := by
  intro c hc i hi
  by_cases hlt : c.val < cid.val
  · have hne : c ≠ cid := fun h => by rw [h] at hlt; omega
    rw [hOther c hne]; exact hPrev c hlt i hi
  · have hEq : c = cid := Fin.ext (by omega)
    subst hEq; exact hCur i hi hi

private theorem imemsLoaded_of_coresLoadedBefore4 {bio : BioSystem}
    (h : CoresLoadedBefore 4 bio) : ImemsLoadedWithFiveCoreProgs bio.shared.imems :=
  fun cid i hi => h cid cid.isLt i hi

private def wCtrlFF : BusOp :=
  .write { addr := HW_BIO_SFR_CTRL, data := 0xFF#32, strb := 0xF#4 }

private def wTxf0 (x : BitVec 32) : BusOp :=
  .write { addr := HW_BIO_SFR_TXF0, data := x, strb := 0xF#4 }

private def RunningPreSeed (BioInv : Bool → BioSystem → Prop)
    (bus : AmbaBusState) (bio : BioSystem) : Prop :=
  bus.wq = [] ∧ bus.restartActive = 0#4 ∧ bus.cfgTainted = false ∧ BioInv false bio ∧
  bus.pclkSnap.eventStatus.getLsbD 0 = false

private def Phase3BusBio (BioInv : Bool → BioSystem → Prop)
    (bus : AmbaBusState) (bio : BioSystem) : Prop :=
  ((∃ ctrl0s id, bus.wq = ctrl0s ++ [(id, wCtrlFF)] ∧ OnlyCtrl0Wq ctrl0s) ∧
   bus.restartActive = 0#4 ∧ bus.cfgTainted = false ∧ BioDisabledFrame BioSystem.init bio ∧
   ImemsLoadedWithFiveCoreProgs bio.shared.imems ∧
   (bus.pclkSnap.eventStatus &&& 3#32) = 0#32) ∨
  (bus.wq = [] ∧ bus.restartActive = 0xF#4 ∧ bus.cfgTainted = false ∧ BioLoadedReadyState bio ∧
   (bus.pclkSnap.eventStatus &&& 3#32) = 0#32) ∨
  RunningPreSeed BioInv bus bio

private def Phase4BusBio (x : BitVec 32) (BioInv : Bool → BioSystem → Prop)
    (bus : AmbaBusState) (bio : BioSystem) : Prop :=
  ((∃ id, bus.wq = [(id, wTxf0 x)]) ∧ bus.restartActive = 0#4 ∧ bus.cfgTainted = false ∧
   BioInv false bio ∧ bus.pclkSnap.eventStatus.getLsbD 0 = false) ∨
  (bus.wq = [] ∧ bus.restartActive = 0#4 ∧ bus.cfgTainted = false ∧ BioInv true bio ∧
   (bus.pclkSnap.eventStatus.getLsbD 0 = true →
     bio.shared.eventBits.getLsbD 0 = true ∧
     bus.pclkSnap.fdout ⟨0, by decide⟩ = fiveCoreSpec x))

private def ReadyForReadback (x : BitVec 32) (BioInv : Bool → BioSystem → Prop)
    (bus : AmbaBusState) (bio : BioSystem) : Prop :=
  bus.wq = [] ∧ bus.restartActive = 0#4 ∧ bus.cfgTainted = false ∧ BioInv true bio ∧
  bio.shared.eventBits.getLsbD 0 = true ∧
  bus.pclkSnap.fdout ⟨0, by decide⟩ = fiveCoreSpec x

private theorem bioLoadedReadyState_of_disabled_ctrlFF {bio : BioSystem}
    (hF : BioDisabledFrame BioSystem.init bio)
    (hIm : ImemsLoadedWithFiveCoreProgs bio.shared.imems) :
    BioLoadedReadyState (applyHostAction bio (.setCoreCtrl 0xF#4 0#4)) := by
  rcases hF with ⟨_, hC, hFif, hEv, hFe, hExt, hFlt, hIrq,
    hGo, hGd, hGoi, hGoei, hGii, hGso, hGsi, hGsn⟩
  have ⟨hGos, hGds⟩ := hGsn rfl
  have hCor : (applyHostAction bio (.setCoreCtrl 0xF#4 0#4)).cores = bio.cores := by
    cases h : bio.cores; simp [applyHostAction, Vec4.get, h]
  have hFif' : (applyHostAction bio (.setCoreCtrl 0xF#4 0#4)).shared.fifos = bio.shared.fifos := by
    cases h : bio.shared.fifos; simp [applyHostAction, Vec4.get, h]
  refine ⟨rfl, hCor.trans hC, hFif'.trans hFif, hEv, hFe, hExt, hFlt, hIrq,
    hGo, hGd, hGos, hGds, hGoi, hGoei, hGii, hGso, hGsi, hIm⟩

private theorem bioLoadedReadyState_applyRestart {bio : BioSystem}
    (hR : BioLoadedReadyState bio) (mask : BitVec 4) :
    BioLoadedReadyState
      (applyHostAction bio (.setCoreCtrl (packCoreEn bio.coreEnabled) mask)) := by
  rcases hR with ⟨hEn, hC, hFif, hEv, hFe, hExt, hFlt, hIrq,
    hGo, hGd, hGos, hGds, hGoi, hGoei, hGii, hGso, hGsi, hIm⟩
  have hPk : packCoreEn bio.coreEnabled = 0xF#4 := by rw [hEn]; rfl
  rw [hPk]
  have hItC : ∀ b : Bool,
      (if b then ({} : BioCoreState).reset.reset else ({} : BioCoreState).reset) =
        ({} : BioCoreState).reset := fun b => by cases b <;> rfl
  have hItF : ∀ b : Bool, (if b then ({} : BioFifo).clear else ({} : BioFifo)) = {} :=
    fun b => by cases b <;> rfl
  have hCor : (applyHostAction bio (.setCoreCtrl 0xF#4 mask)).cores =
      Vec4.replicate ({} : BioCoreState).reset := by
    simp only [applyHostAction, hC, Vec4.get, Vec4.replicate, hItC]
  have hFif' : (applyHostAction bio (.setCoreCtrl 0xF#4 mask)).shared.fifos =
      Vec4.replicate {} := by
    simp only [applyHostAction, hFif, Vec4.get, Vec4.replicate, hItF]
  exact ⟨rfl, hCor, hFif', hEv, hFe, hExt, hFlt, hIrq,
    hGo, hGd, hGos, hGds, hGoi, hGoei, hGii, hGso, hGsi, hIm⟩

private theorem bioLoadedReadyState_finishRestart {bio : BioSystem}
    (hR : BioLoadedReadyState bio) :
    BioLoadedReadyState
      (applyHostAction bio (.setCoreCtrl (packCoreEn bio.coreEnabled) 0xF#4)) :=
  bioLoadedReadyState_applyRestart hR 0xF#4

private theorem list_eraseIdx_append_lt {α : Type} {l l1 l2 : List α} {n : Nat}
    (hl : l = l1 ++ l2) (hlt : n < l1.length) :
    l.eraseIdx n = l1.eraseIdx n ++ l2 := by
  rw [hl, List.eraseIdx_append_of_lt_length hlt]

private theorem list_eraseIdx_singleton_zero {α : Type} {l : List α} {a : α} {n : Nat}
    (hl : l = [a]) (hn : n = 0) : l.eraseIdx n = [] := by
  rw [hl, hn]; rfl

private theorem fin_nil_absurd {α : Type} {l : List α} (hl : l = [])
    (i : Fin l.length) : False := by
  subst hl; exact Nat.not_lt_zero i.val i.isLt

private theorem fin_singleton_val_zero {α : Type} {l : List α} {a : α} (hl : l = [a])
    (i : Fin l.length) : i.val = 0 := by
  subst hl; have h := i.isLt; simp only [List.length_singleton] at h; omega

private theorem core_ins_exact (cid : CoreId) :
    vexStage1ExpectedInstrs[7 + 3 * cid.val]'(by
        have := cid.isLt; rw [vexStage1ExpectedInstrs_len]; omega) =
      ⟨.LUI .a0 (.int64 (Int64.ofNat (0x50125 + cid.val)))⟩ ∧
    vexStage1ExpectedInstrs[8 + 3 * cid.val]'(by
        have := cid.isLt; rw [vexStage1ExpectedInstrs_len]; omega) =
      ⟨.ADDI .a2 .x0 (.int64 (Int64.ofNat (bioProgWords cid).length))⟩ ∧
    vexStage1ExpectedInstrs[9 + 3 * cid.val]'(by
        have := cid.isLt; rw [vexStage1ExpectedInstrs_len]; omega) =
      ⟨.JAL .ra (.int64 (coreJalImm cid))⟩ := by
  revert cid; decide

private theorem coreId_cases (cid : CoreId) :
    cid = ⟨0, by decide⟩ ∨ cid = ⟨1, by decide⟩ ∨
    cid = ⟨2, by decide⟩ ∨ cid = ⟨3, by decide⟩ := by
  revert cid; decide

private theorem runningPreSeed_tau_step {x : BitVec 32} {BioInv : Bool → BioSystem → Prop}
    (hC : BioPipelineContract x BioInv)
    {b0 b1 : AmbaBusState} {bio0 bio1 : BioSystem}
    (hR : RunningPreSeed BioInv b0 bio0)
    (hTau : AmbaBusStep (b0, bio0) .tau (b1, bio1)) :
    RunningPreSeed BioInv b1 bio1 := by
  rcases hR with ⟨hWq, hRst, hTaint, hInv, hSnap0⟩
  cases hTau with
  | commitOp _ _ _ i _ _ _ _ => exact False.elim (fin_nil_absurd hWq i)
  | applyRestartReset _ _ mask hNz hSub =>
    exact False.elim (applyRestartReset_absurd_of_zero hNz (hRst ▸ hSub))
  | finishRestart _ _ hAct => exact absurd hRst hAct
  | refreshPclkSnap _ _ snap' hSnap =>
    have hRel := hSnap.resolve_left (by simp [hTaint])
    refine ⟨hWq, hRst, hTaint, hInv, ?_⟩
    rw [snapOfBioRel_eventStatus_getLsbD hRel (by decide),
      hostReadEvents_getLsbD_lt24 bio0 (by decide)]
    exact (hC.pre_seed_no_done bio0 hInv).1
  | bioStep _ _ ev hEnv =>
    have hEnv' := hEnv.resolve_left (by simp [hTaint])
    exact ⟨hWq, hRst, hTaint, hC.env_preserved false bio0 ev hInv ⟨b0, hEnv'⟩, hSnap0⟩

private theorem phase3_tau_step {x : BitVec 32} {BioInv : Bool → BioSystem → Prop}
    (hC : BioPipelineContract x BioInv)
    {b0 b1 : AmbaBusState} {bio0 bio1 : BioSystem}
    (hP3 : Phase3BusBio BioInv b0 bio0)
    (hTau : AmbaBusStep (b0, bio0) .tau (b1, bio1)) :
    Phase3BusBio BioInv b1 bio1 := by
  rcases hP3 with
    ⟨⟨ctrl0s, id, hWq, hOnly⟩, hRst, hTaint, hBioF, hIm, hSnap⟩ |
    ⟨hWq, hRst, hTaint, hReady, hSnap⟩ |
    hRun
  · -- Sub-phase 1: `pendingLaunch` (`ctrl0s ++ [(id, wCtrlFF)]`)
    cases hTau with
    | applyRestartReset _ _ mask hNz hSub =>
      exact False.elim (applyRestartReset_absurd_of_zero hNz (hRst ▸ hSub))
    | finishRestart _ _ hAct => exact absurd hRst hAct
    | refreshPclkSnap _ _ snap' hSnap' =>
      have hRel := hSnap'.resolve_left (by simp [hTaint])
      have hFe := hBioF.2.2.2.2.1
      have hZ := hostReadEvents_zero_of_reset hBioF.2.2.2.1 hFe
      exact Or.inl ⟨⟨ctrl0s, id, hWq, hOnly⟩, hRst, hTaint, hBioF, hIm,
        by change (snap'.eventStatus &&& 3#32) = 0#32; rw [hRel.2.2.2 hFe, hZ]; rfl⟩
    | bioStep _ _ ev hEnv =>
      have hEnv' := hEnv.resolve_left (by simp [hTaint])
      have ⟨hF', hIm'⟩ := bioStep_disabled_preserves hBioF hEnv'
      exact Or.inl ⟨⟨ctrl0s, id, hWq, hOnly⟩, hRst, hTaint, hF', by rw [hIm']; exact hIm, hSnap⟩
    | commitOp _ _ _ i imemLatch' restartActive' hFifo hSem =>
      have hLen : b0.wq.length = ctrl0s.length + 1 := by rw [hWq]; simp
      by_cases hLt : i.val < ctrl0s.length
      · have hAtI : b0.wq[i.val]'i.isLt = ctrl0s[i.val]'hLt := by
          simp only [hWq, List.getElem_append_left hLt]
        have hOp : (b0.wq[i]).2 = wCtrl0 := by
          change (b0.wq[i.val]'i.isLt).2 = wCtrl0
          rw [hAtI]; exact hOnly _ (List.getElem_mem hLt)
        have hMod : isModeledBusOp (b0.wq[i]).2 = true := by rw [hOp]; decide
        have hTaint' : (b0.cfgTainted || !isModeledBusOp (b0.wq[i]).2) = false := by
          rw [hTaint, hMod]; rfl
        unfold CommitOpSem at hSem; rw [hOp] at hSem; unfold wCtrl0 at hSem
        have hAl : (HW_BIO_SFR_CTRL &&& 3#32) = 0#32 := by decide
        have hDec : decodeBioWriteAddr HW_BIO_SFR_CTRL 0#32 = some (.setCoreCtrl 0#4 0#4) := rfl
        have hE15 : ((0#4 : BitVec 4) &&& ~~~0#4) = 0#4 := rfl
        simp only [hTaint, Bool.false_eq_true, hAl, hDec, hRst, hE15, and_self, ↓reduceIte] at hSem
        rcases hSem with ⟨hBio1, _, hR'⟩; subst hBio1
        have ⟨hF', hIm'⟩ := applyHostAction_ctrl0_preserves hBioF
        have hErase := list_eraseIdx_append_lt hWq hLt
        have hOnly' : OnlyCtrl0Wq (ctrl0s.eraseIdx i.val) :=
          fun e he => hOnly e (mem_of_mem_eraseIdx_local ctrl0s i.val e he)
        exact Or.inl ⟨⟨ctrl0s.eraseIdx i.val, id, hErase, hOnly'⟩, hR', hTaint', hF',
          by rw [hIm']; exact hIm, hSnap⟩
      · have hEqI : i.val = ctrl0s.length := by have := i.isLt; omega
        have hCtrlEmpty : ctrl0s = [] := by
          cases hC0 : ctrl0s with
          | nil => rfl
          | cons hd tl =>
            exfalso
            have h0Lt : 0 < b0.wq.length := by rw [hLen, hC0]; simp
            have hGt0 : 0 < i.val := by rw [hEqI, hC0]; simp
            have hNotSame := hFifo ⟨0, h0Lt⟩ hGt0
            have h0 : b0.wq[0]'h0Lt = hd := by simp [hWq, hC0]
            have hAt0 : (b0.wq[0]'h0Lt).2 = wCtrl0 := by
              rw [h0]; exact hOnly hd (by rw [hC0]; exact List.mem_cons_self ..)
            have hAtFF : (b0.wq[i.val]'i.isLt).2 = wCtrlFF := by simp [hWq, hEqI]
            change !(b0.wq[0]'h0Lt).2.sameKey (b0.wq[i.val]'i.isLt).2 = true at hNotSame
            rw [hAt0, hAtFF] at hNotSame
            have hSame : wCtrl0.sameKey wCtrlFF = true := by decide
            rw [hSame] at hNotSame; cases hNotSame
        have hWq1 : b0.wq = [(id, wCtrlFF)] := by rw [hWq, hCtrlEmpty]; rfl
        have hI0 : i.val = 0 := by rw [hEqI, hCtrlEmpty]; rfl
        have hOp : (b0.wq[i]).2 = wCtrlFF := by
          change (b0.wq[i.val]'i.isLt).2 = wCtrlFF; simp [hWq1, hI0]
        have hMod : isModeledBusOp (b0.wq[i]).2 = true := by rw [hOp]; decide
        have hTaint' : (b0.cfgTainted || !isModeledBusOp (b0.wq[i]).2) = false := by
          rw [hTaint, hMod]; rfl
        unfold CommitOpSem at hSem; rw [hOp] at hSem; unfold wCtrlFF at hSem
        have hAl : (HW_BIO_SFR_CTRL &&& 3#32) = 0#32 := by decide
        have hDec : decodeBioWriteAddr HW_BIO_SFR_CTRL 0xFF#32 =
            some (.setCoreCtrl 0xF#4 0xF#4) := rfl
        have hE15 : ((0xF#4 : BitVec 4) &&& ~~~0xF#4) = 0#4 := rfl
        simp only [hTaint, Bool.false_eq_true, hAl, hDec, hRst, hE15, and_self, ↓reduceIte] at hSem
        rcases hSem with ⟨hBio1, _, hR'⟩; subst hBio1
        have hErase0 := list_eraseIdx_singleton_zero hWq1 hI0
        exact Or.inr (Or.inl ⟨hErase0, hR', hTaint',
          bioLoadedReadyState_of_disabled_ctrlFF hBioF hIm, hSnap⟩)
  · -- Sub-phase 2: `restarting` (`restartActive = 0xF#4`, `wq = []`)
    cases hTau with
    | commitOp _ _ _ i _ _ _ _ => exact False.elim (fin_nil_absurd hWq i)
    | applyRestartReset _ _ mask _ _ =>
      exact Or.inr (Or.inl ⟨hWq, hRst, hTaint, bioLoadedReadyState_applyRestart hReady mask, hSnap⟩)
    | finishRestart _ _ _ =>
      have hReady' : BioLoadedReadyState
          (applyHostAction bio0 (.setCoreCtrl (packCoreEn bio0.coreEnabled) b0.restartActive)) := by
        rw [hRst]; exact bioLoadedReadyState_finishRestart hReady
      exact Or.inr (Or.inr ⟨hWq, rfl, hTaint, hC.init_ok _ hReady', (bv32_and3_zero_bits hSnap).1⟩)
    | refreshPclkSnap _ _ snap' hSnap' =>
      have hRel := hSnap'.resolve_left (by simp [hTaint])
      have hFe := hReady.2.2.2.2.1
      have hZ := hostReadEvents_zero_of_reset hReady.2.2.2.1 hFe
      exact Or.inr (Or.inl ⟨hWq, hRst, hTaint, hReady,
        by change (snap'.eventStatus &&& 3#32) = 0#32; rw [hRel.2.2.2 hFe, hZ]; rfl⟩)
    | bioStep _ _ ev hEnv =>
      have hEnv' := hEnv.resolve_left (by simp [hTaint])
      cases ev with
      | coreStep cid _ =>
        dsimp only [IsEnvBioEvent] at hEnv'; rw [hRst] at hEnv'
        have hAllT : ∀ c : CoreId, (0xF#4 : BitVec 4).getLsbD c.val = true := by decide
        rw [hAllT cid] at hEnv'; cases hEnv'
      | quantumTick mask clkCounts =>
        dsimp only [IsEnvBioEvent] at hEnv'; rw [hRst] at hEnv'
        have hM0 : mask = 0#4 := by
          apply BitVec.eq_of_getLsbD_eq; intro k hk
          have hk' := congrArg (fun v => v.getLsbD k) hEnv'
          have hf : ∀ j : Fin 4, (0xF#4 : BitVec 4).getLsbD j.val = true := by decide
          simpa [BitVec.getLsbD_and, hf ⟨k, hk⟩] using hk'
        subst hM0
        have hNoOp : (stepSystem bio0 (.quantumTick 0#4 clkCounts)).1 = bio0 := by
          unfold stepSystem updateGpioSnap releaseQuantumCore
          simp
        rw [hNoOp]; exact Or.inr (Or.inl ⟨hWq, hRst, hTaint, hReady, hSnap⟩)
      | pinChange _ => exact Or.inr (Or.inl ⟨hWq, hRst, hTaint, hReady, hSnap⟩)
      | dmaReqSet _ | host _ => exact False.elim hEnv'
  · -- Sub-phase 3: `runningPreSeed`
    exact Or.inr (Or.inr (runningPreSeed_tau_step hC hRun hTau))

private theorem phase4_tau_step {x : BitVec 32} {BioInv : Bool → BioSystem → Prop}
    (hC : BioPipelineContract x BioInv)
    {b0 b1 : AmbaBusState} {bio0 bio1 : BioSystem}
    (hP4 : Phase4BusBio x BioInv b0 bio0)
    (hTau : AmbaBusStep (b0, bio0) .tau (b1, bio1)) :
    Phase4BusBio x BioInv b1 bio1 := by
  rcases hP4 with ⟨⟨id, hWq⟩, hRst, hTaint, hInv, hSnap0⟩ | ⟨hWq, hRst, hTaint, hInv, hSnapImp⟩
  · -- Sub-phase 1: `pendingSeed` (`wq = [(id, wTxf0 x)]`)
    cases hTau with
    | applyRestartReset _ _ mask hNz hSub =>
      exact False.elim (applyRestartReset_absurd_of_zero hNz (hRst ▸ hSub))
    | finishRestart _ _ hAct => exact absurd hRst hAct
    | refreshPclkSnap _ _ snap' hSnap =>
      have hRel := hSnap.resolve_left (by simp [hTaint])
      refine Or.inl ⟨⟨id, hWq⟩, hRst, hTaint, hInv, ?_⟩
      rw [snapOfBioRel_eventStatus_getLsbD hRel (by decide),
        hostReadEvents_getLsbD_lt24 bio0 (by decide)]
      exact (hC.pre_seed_no_done bio0 hInv).1
    | bioStep _ _ ev hEnv =>
      have hEnv' := hEnv.resolve_left (by simp [hTaint])
      exact Or.inl ⟨⟨id, hWq⟩, hRst, hTaint,
        hC.env_preserved false bio0 ev hInv ⟨b0, hEnv'⟩, hSnap0⟩
    | commitOp _ _ _ i imemLatch' restartActive' _ hSem =>
      have hI0 : i.val = 0 := fin_singleton_val_zero hWq i
      have hOp : (b0.wq[i]).2 = wTxf0 x := by
        change (b0.wq[i.val]'i.isLt).2 = wTxf0 x; simp [hWq, hI0]
      have hAl : (HW_BIO_SFR_TXF0 &&& 3#32) = 0#32 := by decide
      have hDec : decodeBioWriteAddr HW_BIO_SFR_TXF0 x =
          some (.pushFifo ⟨0, by decide⟩ x) := rfl
      have hMod : isModeledBusOp (b0.wq[i]).2 = true := by
        rw [hOp]; dsimp only [wTxf0, isModeledBusOp]; simp [hAl, hDec]
      have hTaint' : (b0.cfgTainted || !isModeledBusOp (b0.wq[i]).2) = false := by
        rw [hTaint, hMod]; rfl
      have hCntLe : b0.wq.countP (isWriteToFifoId ⟨0, by decide⟩) ≤ 1 :=
        Nat.le_trans List.countP_le_length (by rw [hWq]; simp)
      unfold CommitOpSem at hSem; rw [hOp] at hSem; unfold wTxf0 at hSem
      have hRst0 : b0.restartActive.getLsbD 0 = false := by rw [hRst]; rfl
      have hWr : (bio0.shared.fifos.get ⟨0, by decide⟩).writable = true := by
        unfold BioFifo.writable bioFifoDepth
        rw [(hC.pre_seed_no_done bio0 hInv).2]; decide
      simp only [hTaint, Bool.false_eq_true, hAl, hDec, hRst0, hWr, hCntLe,
        and_self, ↓reduceIte] at hSem
      rcases hSem with ⟨hBio1, _, hR'⟩; subst hBio1
      have hErase0 := list_eraseIdx_singleton_zero hWq hI0
      refine Or.inr ⟨hErase0, hR'.trans hRst, hTaint', hC.push_seed bio0 hInv, fun hTr => ?_⟩
      change b0.pclkSnap.eventStatus.getLsbD 0 = true at hTr
      rw [hSnap0] at hTr; cases hTr
  · -- Sub-phase 2: `runningSeeded` (`wq = []`)
    cases hTau with
    | commitOp _ _ _ i _ _ _ _ => exact False.elim (fin_nil_absurd hWq i)
    | applyRestartReset _ _ mask hNz hSub =>
      exact False.elim (applyRestartReset_absurd_of_zero hNz (hRst ▸ hSub))
    | finishRestart _ _ hAct => exact absurd hRst hAct
    | refreshPclkSnap _ _ snap' hSnap =>
      have hRel := hSnap.resolve_left (by simp [hTaint])
      refine Or.inr ⟨hWq, hRst, hTaint, hInv, fun hTr => ?_⟩
      change snap'.eventStatus.getLsbD 0 = true at hTr
      rw [snapOfBioRel_eventStatus_getLsbD hRel (by decide),
        hostReadEvents_getLsbD_lt24 bio0 (by decide)] at hTr
      refine ⟨hTr, ?_⟩
      change snap'.fdout ⟨0, by decide⟩ = fiveCoreSpec x
      rw [hRel.2.1]
      exact (hC.done_implies_result bio0 hInv hTr).2
    | bioStep _ _ ev hEnv =>
      have hEnv' := hEnv.resolve_left (by simp [hTaint])
      refine Or.inr ⟨hWq, hRst, hTaint,
        hC.env_preserved true bio0 ev hInv ⟨b0, hEnv'⟩, fun hTr => ?_⟩
      have ⟨hEv0, hFd⟩ := hSnapImp hTr
      exact ⟨hC.done_mono bio0 ev hInv ⟨b0, hEnv'⟩ hEv0, hFd⟩

private theorem readyForReadback_tau_step {x : BitVec 32} {BioInv : Bool → BioSystem → Prop}
    (hC : BioPipelineContract x BioInv)
    {b0 b1 : AmbaBusState} {bio0 bio1 : BioSystem}
    (hR : ReadyForReadback x BioInv b0 bio0)
    (hTau : AmbaBusStep (b0, bio0) .tau (b1, bio1)) :
    ReadyForReadback x BioInv b1 bio1 := by
  rcases hR with ⟨hWq, hRst, hTaint, hInv, hEv0, hFd⟩
  cases hTau with
  | commitOp _ _ _ i _ _ _ _ => exact False.elim (fin_nil_absurd hWq i)
  | applyRestartReset _ _ mask hNz hSub =>
    exact False.elim (applyRestartReset_absurd_of_zero hNz (hRst ▸ hSub))
  | finishRestart _ _ hAct => exact absurd hRst hAct
  | refreshPclkSnap _ _ snap' hSnap =>
    have hRel := hSnap.resolve_left (by simp [hTaint])
    refine ⟨hWq, hRst, hTaint, hInv, hEv0, ?_⟩
    change snap'.fdout ⟨0, by decide⟩ = fiveCoreSpec x
    rw [hRel.2.1]
    exact (hC.done_implies_result bio0 hInv hEv0).2
  | bioStep _ _ ev hEnv =>
    have hEnv' := hEnv.resolve_left (by simp [hTaint])
    exact ⟨hWq, hRst, hTaint, hC.env_preserved true bio0 ev hInv ⟨b0, hEnv'⟩,
      hC.done_mono bio0 ev hInv ⟨b0, hEnv'⟩ hEv0, hFd⟩

private theorem pcInImage_implies_pc64_pc32 {base : BitVec 32} {sz : Nat} {st : MmioState 32}
    (hIn : pcInImage base sz st.mach.pc) : st.mach.pc = pc64 (pc32 st) := by
  have hLt : st.mach.pc.toUInt64.toNat < 2 ^ 32 := by
    unfold pcInImage at hIn; omega
  have hBv : st.mach.pc.toBitVec = (st.mach.pc.toBitVec.setWidth 32).zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    have hNat : st.mach.pc.toBitVec.toNat = st.mach.pc.toUInt64.toNat := rfl
    rw [hNat, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_setWidth, hNat]
    rw [Nat.mod_eq_of_lt hLt, Nat.mod_eq_of_lt (Nat.lt_trans hLt (by decide))]
  unfold pc64 pc32
  rw [← hBv]
  cases st.mach.pc; rfl

private theorem ambaBus_load_eventStatus {b b' : AmbaBusState} {bio bio' : BioSystem}
    {val : BitVec 32} {ok : Bool}
    (hTaint : b.cfgTainted = false)
    (hStep : AmbaBusStep (b, bio) (.load HW_BIO_SFR_EVENT_STATUS 32 val ok) (b', bio')) :
    ok = true ∧ val = b.pclkSnap.eventStatus ∧ b' = b ∧ bio' = bio := by
  cases hStep with
  | load _ _ _ _ _ _ _ _ _ hSem =>
    unfold LoadBioSem at hSem
    have hAl : (HW_BIO_SFR_EVENT_STATUS &&& 3#32) = 0#32 := by decide
    have hDec : decodeBioRead HW_BIO_SFR_EVENT_STATUS = .eventStatus := rfl
    simp only [hTaint, Bool.false_eq_true, hAl, hDec, and_self, ↓reduceIte] at hSem
    exact hSem

private theorem ambaBus_load_rxf0 {b b' : AmbaBusState} {bio bio' : BioSystem}
    {val : BitVec 32} {ok : Bool}
    (hTaint : b.cfgTainted = false)
    (hStep : AmbaBusStep (b, bio) (.load HW_BIO_SFR_RXF0 32 val ok) (b', bio')) :
    ok = true ∧
    ((bio.shared.fifos.get ⟨0, by decide⟩).readable = true ∧
      !hasPendingPop b.wq ⟨0, by decide⟩ → val = b.pclkSnap.fdout ⟨0, by decide⟩) := by
  cases hStep with
  | load _ _ _ _ _ _ _ _ _ hSem =>
    unfold LoadBioSem at hSem
    have hAl : (HW_BIO_SFR_RXF0 &&& 3#32) = 0#32 := by decide
    have hDec : decodeBioRead HW_BIO_SFR_RXF0 = .rxf ⟨0, by decide⟩ := rfl
    simp only [hTaint, Bool.false_eq_true, hAl, hDec, and_self, ↓reduceIte] at hSem
    exact ⟨hSem.1, hSem.2.2.2⟩

/-! ### Four-Phase Factored Global Safety Invariant (Zero Deep-`Or` Blowup) -/

private def Phase1Inv (fc : FiveCoreState) : Prop :=
  let (vex, bus, bio) := fc; let r := vex.mach.data.regs
  (vex.mach.pc = pc64 VEX_STAGE1_ENTRY_PC ∧
    OnlyCtrl0Wq bus.wq ∧ bus.restartActive = 0#4 ∧ bus.cfgTainted = false ∧
    BioDisabledFrame BioSystem.init bio) ∨
  (vex.mach.pc = pc64 (vexStage1Pc 0) ∧
    OnlyCtrl0Wq bus.wq ∧ bus.restartActive = 0#4 ∧ bus.cfgTainted = false ∧
    BioDisabledFrame BioSystem.init bio) ∨
  (vex.mach.pc = pc64 (vexStage1Pc 1) ∧ r.get .s0 = HW_BIO_BDMA_BASE ∧
    OnlyCtrl0Wq bus.wq ∧ bus.restartActive = 0#4 ∧ bus.cfgTainted = false ∧
    BioDisabledFrame BioSystem.init bio) ∨
  (vex.mach.pc = pc64 (vexStage1Pc 2) ∧ r.get .s0 = HW_BIO_BDMA_BASE ∧
    OnlyCtrl0Wq bus.wq ∧ bus.restartActive = 0#4 ∧ bus.cfgTainted = false ∧
    BioDisabledFrame BioSystem.init bio) ∨
  (vex.mach.pc = pc64 (vexStage1Pc 3) ∧ r.get .s0 = HW_BIO_BDMA_BASE ∧
    OnlyCtrl0Wq bus.wq ∧ bus.restartActive = 0#4 ∧ bus.cfgTainted = false ∧
    BioDisabledFrame BioSystem.init bio ∧
    ((r.get .t0 &&& 3#32) = 0#32 → (bus.pclkSnap.eventStatus &&& 3#32) = 0#32)) ∨
  (vex.mach.pc = pc64 (vexStage1Pc 4) ∧ r.get .s0 = HW_BIO_BDMA_BASE ∧
    OnlyCtrl0Wq bus.wq ∧ bus.restartActive = 0#4 ∧ bus.cfgTainted = false ∧
    BioDisabledFrame BioSystem.init bio ∧
    (r.get .t0 = 0#32 → (bus.pclkSnap.eventStatus &&& 3#32) = 0#32))

private def Phase2Inv (fc : FiveCoreState) : Prop :=
  let (vex, bus, bio) := fc; let r := vex.mach.data.regs
  (vex.mach.pc = pc64 (vexStage1Pc 5) ∧ r.get .s0 = HW_BIO_BDMA_BASE ∧
    OnlyCtrl0Wq bus.wq ∧ bus.restartActive = 0#4 ∧ bus.cfgTainted = false ∧
    BioDisabledFrame BioSystem.init bio ∧
    (bus.pclkSnap.eventStatus &&& 3#32) = 0#32) ∨
  (vex.mach.pc = pc64 (vexStage1Pc 6) ∧ r.get .s0 = HW_BIO_BDMA_BASE ∧
    r.get .a1 = BOOT1_START ∧
    OnlyCtrl0Wq bus.wq ∧ bus.restartActive = 0#4 ∧ bus.cfgTainted = false ∧
    BioDisabledFrame BioSystem.init bio ∧
    (bus.pclkSnap.eventStatus &&& 3#32) = 0#32) ∨
  (∃ (cid : CoreId),
    vex.mach.pc = pc64 (vexStage1Pc (7 + 3 * cid.val)) ∧
    r.get .s0 = HW_BIO_BDMA_BASE ∧ r.get .a1 = coreRodataBase cid ∧
    OnlyCtrl0Wq bus.wq ∧ bus.restartActive = 0#4 ∧ bus.cfgTainted = false ∧
    BioDisabledFrame BioSystem.init bio ∧
    CoresLoadedBefore cid.val bio ∧ (bus.pclkSnap.eventStatus &&& 3#32) = 0#32) ∨
  (∃ (cid : CoreId),
    vex.mach.pc = pc64 (vexStage1Pc (8 + 3 * cid.val)) ∧
    r.get .s0 = HW_BIO_BDMA_BASE ∧ r.get .a1 = coreRodataBase cid ∧
    r.get .a0 = imemWordAddr cid 0#10 ∧
    OnlyCtrl0Wq bus.wq ∧ bus.restartActive = 0#4 ∧ bus.cfgTainted = false ∧
    BioDisabledFrame BioSystem.init bio ∧
    CoresLoadedBefore cid.val bio ∧ (bus.pclkSnap.eventStatus &&& 3#32) = 0#32) ∨
  (∃ (cid : CoreId),
    vex.mach.pc = pc64 (vexStage1Pc (9 + 3 * cid.val)) ∧
    r.get .s0 = HW_BIO_BDMA_BASE ∧ r.get .a1 = coreRodataBase cid ∧
    r.get .a0 = imemWordAddr cid 0#10 ∧
    r.get .a2 = BitVec.ofNat 32 (bioProgWords cid).length ∧
    OnlyCtrl0Wq bus.wq ∧ bus.restartActive = 0#4 ∧ bus.cfgTainted = false ∧
    BioDisabledFrame BioSystem.init bio ∧
    CoresLoadedBefore cid.val bio ∧ (bus.pclkSnap.eventStatus &&& 3#32) = 0#32) ∨
  (∃ (cid : CoreId) (busCall : AmbaBusState) (bioCall : BioSystem),
    vex.mach.pc ≠ pc64 (coreRetPc cid) ∧
    BioDisabledFrame BioSystem.init bioCall ∧
    CoresLoadedBefore cid.val bioCall ∧
    (busCall.pclkSnap.eventStatus &&& 3#32) = 0#32 ∧
    LoadVerifyInv cid (bioProgWords cid) (coreRodataBase cid) (coreRetPc cid)
      vex.mach.data.dmem HW_BIO_BDMA_BASE (r.get .s1) busCall bioCall (vex, bus, bio))

private def Phase3Inv (x : BitVec 32) (BioInv : Bool → BioSystem → Prop)
    (fc : FiveCoreState) : Prop :=
  let (vex, bus, bio) := fc; let r := vex.mach.data.regs
  (vex.mach.pc = pc64 (vexStage1Pc 19) ∧ r.get .s0 = HW_BIO_BDMA_BASE ∧
    OnlyCtrl0Wq bus.wq ∧ bus.restartActive = 0#4 ∧ bus.cfgTainted = false ∧
    BioDisabledFrame BioSystem.init bio ∧
    ImemsLoadedWithFiveCoreProgs bio.shared.imems ∧
    (bus.pclkSnap.eventStatus &&& 3#32) = 0#32) ∨
  (vex.mach.pc = pc64 (vexStage1Pc 20) ∧ r.get .s0 = HW_BIO_BDMA_BASE ∧ r.get .t0 = 0xFF#32 ∧
    OnlyCtrl0Wq bus.wq ∧ bus.restartActive = 0#4 ∧ bus.cfgTainted = false ∧
    BioDisabledFrame BioSystem.init bio ∧
    ImemsLoadedWithFiveCoreProgs bio.shared.imems ∧
    (bus.pclkSnap.eventStatus &&& 3#32) = 0#32) ∨
  (vex.mach.pc = pc64 (vexStage1Pc 21) ∧ r.get .s0 = HW_BIO_BDMA_BASE ∧
    Phase3BusBio BioInv bus bio) ∨
  (vex.mach.pc = pc64 (vexStage1Pc 22) ∧ r.get .s0 = HW_BIO_BDMA_BASE ∧
    Phase3BusBio BioInv bus bio ∧
    ((r.get .t0).getLsbD 1 = true → RunningPreSeed BioInv bus bio)) ∨
  (vex.mach.pc = pc64 (vexStage1Pc 23) ∧ r.get .s0 = HW_BIO_BDMA_BASE ∧
    Phase3BusBio BioInv bus bio ∧
    (r.get .t0 ≠ 0#32 → RunningPreSeed BioInv bus bio)) ∨
  (vex.mach.pc = pc64 (vexStage1Pc 24) ∧ r.get .s0 = HW_BIO_BDMA_BASE ∧
    RunningPreSeed BioInv bus bio) ∨
  (vex.mach.pc = pc64 (vexStage1Pc 25) ∧ r.get .s0 = HW_BIO_BDMA_BASE ∧
    r.get .s1 = FIVE_CORE_RESULT_BASE ∧ RunningPreSeed BioInv bus bio) ∨
  (vex.mach.pc = pc64 (vexStage1Pc 26) ∧ r.get .s0 = HW_BIO_BDMA_BASE ∧
    r.get .s1 = FIVE_CORE_RESULT_BASE ∧ r.get .t1 = BOOT1_START ∧
    RunningPreSeed BioInv bus bio) ∨
  (vex.mach.pc = pc64 (vexStage1Pc 27) ∧ r.get .s0 = HW_BIO_BDMA_BASE ∧
    r.get .s1 = FIVE_CORE_RESULT_BASE ∧ r.get .t0 = x ∧ RunningPreSeed BioInv bus bio)

private def Phase4Inv (x : BitVec 32) (BioInv : Bool → BioSystem → Prop)
    (fc : FiveCoreState) : Prop :=
  let (vex, bus, bio) := fc; let r := vex.mach.data.regs
  (vex.mach.pc = pc64 (vexStage1Pc 28) ∧ r.get .s0 = HW_BIO_BDMA_BASE ∧
    r.get .s1 = FIVE_CORE_RESULT_BASE ∧ Phase4BusBio x BioInv bus bio) ∨
  (vex.mach.pc = pc64 (vexStage1Pc 29) ∧ r.get .s0 = HW_BIO_BDMA_BASE ∧
    r.get .s1 = FIVE_CORE_RESULT_BASE ∧ Phase4BusBio x BioInv bus bio ∧
    ((r.get .t0).getLsbD 0 = true → ReadyForReadback x BioInv bus bio)) ∨
  (vex.mach.pc = pc64 (vexStage1Pc 30) ∧ r.get .s0 = HW_BIO_BDMA_BASE ∧
    r.get .s1 = FIVE_CORE_RESULT_BASE ∧ Phase4BusBio x BioInv bus bio ∧
    (r.get .t0 ≠ 0#32 → ReadyForReadback x BioInv bus bio)) ∨
  (vex.mach.pc = pc64 (vexStage1Pc 31) ∧ r.get .s0 = HW_BIO_BDMA_BASE ∧
    r.get .s1 = FIVE_CORE_RESULT_BASE ∧ ReadyForReadback x BioInv bus bio) ∨
  (vex.mach.pc = pc64 (vexStage1Pc 32) ∧ r.get .s1 = FIVE_CORE_RESULT_BASE ∧
    r.get .a0 = fiveCoreSpec x) ∨
  (vex.mach.pc = pc64 (vexStage1Pc 33) ∧ r.get .a0 = fiveCoreSpec x ∧
    memLoadU32 vex.mach.data.dmem FIVE_CORE_RESULT_ADDR (fiveCoreSpec x))

private def FiveCoreStage1GlobalInv (x : BitVec 32) (BioInv : Bool → BioSystem → Prop)
    (fc : FiveCoreState) : Prop :=
  FiveCoreMemLayout fc.1.mach.data.dmem x ∧
  ((fc.1.mach.pc ≠ pc64 BOOT1_START ∧ pc32 fc.1 = BOOT1_START) ∨
   Phase1Inv fc ∨ Phase2Inv fc ∨ Phase3Inv x BioInv fc ∨ Phase4Inv x BioInv fc)

private theorem fiveCoreStage1GlobalInv_init {initRams : Vec4 Imem} {x : BitVec 32}
    {BioInv : Bool → BioSystem → Prop} {fc0 : FiveCoreState}
    (hInit : FiveCoreStage1Init initRams x fc0) :
    FiveCoreStage1GlobalInv x BioInv fc0 := by
  rcases fc0 with ⟨vex0, bus0, bio0⟩
  rcases hInit with ⟨⟨_, hPc32, _, _⟩, hLayout, hBusInit, hBio0⟩
  rcases (AmbaBusState.Init.iff bus0).mp hBusInit with ⟨hWq0, _, hRst0, hTaint0⟩
  refine ⟨hLayout, ?_⟩
  by_cases hCan : vex0.mach.pc = pc64 BOOT1_START
  · refine Or.inr (Or.inl (Or.inl
      ⟨hCan, (fun e he => by rw [hWq0] at he; cases he), hRst0, hTaint0, ?_⟩))
    rw [hBio0]
    exact ⟨fun ⟨n, hn⟩ => by match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  · exact Or.inl ⟨hCan, hPc32⟩

private theorem phase1_step {env : MmioEnv 32} {x : BitVec 32}
    {BioInv : Bool → BioSystem → Prop} {fc fc' : FiveCoreState}
    (hLayout : FiveCoreMemLayout fc.1.mach.data.dmem x)
    (hP1 : Phase1Inv fc) (hStep : FiveCoreStep env fc fc') :
    FiveCoreStage1GlobalInv x BioInv fc' := by
  rcases fc with ⟨vex, bus, bio⟩; rcases fc' with ⟨vex', bus', bio'⟩
  have hBioCtrl : IsBioM0Addr HW_BIO_SFR_CTRL := by unfold IsBioM0Addr HW_BIO_SFR_CTRL; decide
  have hAlCtrl : (HW_BIO_SFR_CTRL &&& 3#32) = 0#32 := by decide
  have hBioEv : IsBioM0Addr HW_BIO_SFR_EVENT_STATUS := by
    unfold IsBioM0Addr HW_BIO_SFR_EVENT_STATUS; decide
  have hAlEv : isAligned .W32 HW_BIO_SFR_EVENT_STATUS = true := by decide
  rcases hP1 with
    ⟨hPc, hWq, hRst, hTaint, hBioF⟩ |
    ⟨hPc, hWq, hRst, hTaint, hBioF⟩ |
    ⟨hPc, hS0, hWq, hRst, hTaint, hBioF⟩ |
    ⟨hPc, hS0, hWq, hRst, hTaint, hBioF⟩ |
    ⟨hPc, hS0, hWq, hRst, hTaint, hBioF, hEvImp⟩ |
    ⟨hPc, hS0, hWq, hRst, hTaint, hBioF, hT0Imp⟩
  · -- Entry trampoline (`0x6002_0000`): `JAL x0, +0x300` -> `vexStage1Pc 0` (`0x6002_0300`)
    rcases fiveCoreStep_elim_trampoline hPc hStep with
      ⟨rfl, hTau⟩ | ⟨hPc', _, hDm', _, rfl, rfl⟩
    · have ⟨hF', hR', hT', hWq', _, _, _⟩ := onlyCtrl0_tau_step hBioF hRst hTaint hWq hTau
      exact ⟨hLayout, Or.inr (Or.inl (Or.inl ⟨hPc, hWq', hR', hT', hF'⟩))⟩
    · exact ⟨by rw [hDm']; exact hLayout, Or.inr (Or.inl (Or.inr (Or.inl
        ⟨hPc'.trans (congrArg pc64 (by decide)), hWq, hRst, hTaint, hBioF⟩)))⟩
  · -- PC 0 (`0x300`): `LUI s0, 0x50124`
    have hFwd := fun envS => stage1Step_lui (env := envS) (i := 0) (by decide) hPc rfl
    rcases fiveCoreStep_elim_noMmio (by decide) hPc hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨hPc', hReg', hDm', _, rfl, rfl⟩
    · have ⟨hF', hR', hT', hWq', _, _, _⟩ := onlyCtrl0_tau_step hBioF hRst hTaint hWq hTau
      exact ⟨hLayout, Or.inr (Or.inl (Or.inr (Or.inl ⟨hPc, hWq', hR', hT', hF'⟩)))⟩
    · refine ⟨by rw [hDm']; exact hLayout,
        Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨hPc', ?_, hWq, hRst, hTaint, hBioF⟩))))⟩
      rw [hReg', regFile_get_set_same _ (by decide)]; decide
  · -- PC 1 (`0x304`): `SW x0, 0(s0)` (`SFR_CTRL := 0`)
    have hFwd := fun envS => stage1Step_mmio_sw (env := envS) (i := 1) (by decide) hLayout.1 hPc
      rfl (by rw [hS0]; decide) (by decide) hBioCtrl
    rcases fiveCoreStep_elim_bioWrite (by decide) hPc hBioCtrl hAlCtrl hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨hPc', hReg', hDm', _, hBusWr⟩
    · have ⟨hF', hR', hT', hWq', _, _, _⟩ := onlyCtrl0_tau_step hBioF hRst hTaint hWq hTau
      exact ⟨hLayout, Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨hPc, hS0, hWq', hR', hT', hF'⟩))))⟩
    · cases hBusWr with
      | store _ _ _ _ _ _ =>
        have hWq' : OnlyCtrl0Wq (bus.wq ++ [(bus.next, .write {
            addr := HW_BIO_SFR_CTRL, data := vex.mach.data.regs.get .x0, strb := 0xF#4 })]) := by
          intro e he; rw [List.mem_append, List.mem_singleton] at he
          rcases he with hO | rfl
          · exact hWq e hO
          · rw [regFile_get_x0]; rfl
        have hTaint' : (bus.cfgTainted || storeTaintsCfg {
            addr := HW_BIO_SFR_CTRL, data := vex.mach.data.regs.get .x0, strb := 0xF#4 }) =
            false := by
          rw [hTaint, storeTaintsCfg_aligned_full hAlCtrl]; rfl
        exact ⟨by rw [hDm']; exact hLayout, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hPc', by rw [hReg', hS0], hWq', hRst, hTaint', hBioF⟩)))))⟩
  · -- PC 2 (`0x308`, `scrub_poll`): `LW t0, 0x40(s0)` (`SFR_EVENT_STATUS`)
    have hFwd := fun envS => stage1Step_mmio_lw (env := envS) (i := 2) (by decide) hLayout.1 hPc
      rfl (by rw [hS0]; decide) hAlEv hBioEv
    rcases fiveCoreStep_elim_bioRead (by decide) hPc hBioEv hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨rv, hPc', hReg', hDm', _, hBusRd⟩
    · have ⟨hF', hR', hT', hWq', _, _, _⟩ := onlyCtrl0_tau_step hBioF hRst hTaint hWq hTau
      exact ⟨hLayout,
        Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hPc, hS0, hWq', hR', hT', hF'⟩)))))⟩
    · have ⟨_, hRv, hb', hbio'⟩ := ambaBus_load_eventStatus hTaint hBusRd
      subst hb'; subst hbio'
      exact ⟨by rw [hDm']; exact hLayout, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hPc', by rw [hReg', regFile_get_set_of_ne _ (by decide), hS0], hWq, hRst, hTaint, hBioF,
          fun h0 => by rw [hReg', regFile_get_set_same _ (by decide), hRv] at h0; exact h0⟩))))))⟩
  · -- PC 3 (`0x30C`): `ANDI t0, t0, 3`
    have hFwd := fun envS => stage1Step_andi (env := envS) (i := 3) (by decide) hPc rfl
    rcases fiveCoreStep_elim_noMmio (by decide) hPc hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨hPc', hReg', hDm', _, rfl, rfl⟩
    · have ⟨hF', hR', hT', hWq', _, _, hSn'⟩ := onlyCtrl0_tau_step hBioF hRst hTaint hWq hTau
      exact ⟨hLayout, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hPc, hS0, hWq', hR', hT', hF', fun h0 => hSn' ⟨rfl, rfl, hEvImp h0⟩⟩))))))⟩
    · exact ⟨by rw [hDm']; exact hLayout, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨hPc', by rw [hReg', regFile_get_set_of_ne _ (by decide), hS0], hWq, hRst, hTaint, hBioF,
          fun h0 => by rw [hReg', regFile_get_set_same _ (by decide)] at h0; exact hEvImp h0⟩))))))⟩
  · -- PC 4 (`0x310`): `BNE t0, x0, -8` (-> `2` if `t0 != 0`, else `5`)
    have hP4t : vexStage1Pc 4 + (-8 : Int64).toBitVec.setWidth 32 = vexStage1Pc 2 := by decide
    have hFwd := fun envS => stage1Step_br (env := envS) (i := 4) (by decide) .bne hPc rfl
      (fun _ => by rw [hP4t]; decide)
    rcases fiveCoreStep_elim_noMmio (by decide) hPc hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨hPc', hReg', hDm', _, rfl, rfl⟩
    · have ⟨hF', hR', hT', hWq', _, _, hSn'⟩ := onlyCtrl0_tau_step hBioF hRst hTaint hWq hTau
      exact ⟨hLayout, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨hPc, hS0, hWq', hR', hT', hF', fun h0 => hSn' ⟨rfl, rfl, hT0Imp h0⟩⟩))))))⟩
    · refine ⟨by rw [hDm']; exact hLayout, ?_⟩
      by_cases hZ : vex.mach.data.regs.get .t0 = 0#32
      · have hCond : BrKind.bne.eval (vex.mach.data.regs.get .t0) (vex.mach.data.regs.get .x0) =
            false := by rw [hZ, regFile_get_x0]; decide
        simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hPc'
        exact Or.inr (Or.inr (Or.inl (Or.inl
          ⟨hPc', by rw [hReg', hS0], hWq, hRst, hTaint, hBioF, hT0Imp hZ⟩)))
      · have hCond : BrKind.bne.eval (vex.mach.data.regs.get .t0) (vex.mach.data.regs.get .x0) =
            true := by rw [regFile_get_x0]; exact bne_iff_ne.mpr hZ
        simp only [hCond, ↓reduceIte, hP4t] at hPc'
        exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hPc', by rw [hReg', hS0], hWq, hRst, hTaint, hBioF⟩)))))

private theorem phase2_step {env : MmioEnv 32} {x : BitVec 32}
    {BioInv : Bool → BioSystem → Prop} {fc fc' : FiveCoreState}
    (hLayout : FiveCoreMemLayout fc.1.mach.data.dmem x)
    (hP2 : Phase2Inv fc) (hStep : FiveCoreStep env fc fc') :
    FiveCoreStage1GlobalInv x BioInv fc' := by
  rcases fc with ⟨vex, bus, bio⟩; rcases fc' with ⟨vex', bus', bio'⟩
  rcases hP2 with
    ⟨hPc, hS0, hWq, hRst, hTaint, hBioF, hSnap⟩ |
    ⟨hPc, hS0, hA1, hWq, hRst, hTaint, hBioF, hSnap⟩ |
    ⟨cid, hPc, hS0, hA1, hWq, hRst, hTaint, hBioF, hLd, hSnap⟩ |
    ⟨cid, hPc, hS0, hA1, hA0, hWq, hRst, hTaint, hBioF, hLd, hSnap⟩ |
    ⟨cid, hPc, hS0, hA1, hA0, hA2, hWq, hRst, hTaint, hBioF, hLd, hSnap⟩ |
    ⟨cid, busCall, bioCall, hNotRet, hCallF, hCallLd, hCallSn, hLv⟩
  · -- PC 5 (`0x14`): `LUI a1, 0x60020`
    have hFwd := fun envS => stage1Step_lui (env := envS) (i := 5) (by decide) hPc rfl
    rcases fiveCoreStep_elim_noMmio (by decide) hPc hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨hPc', hReg', hDm', _, rfl, rfl⟩
    · have ⟨hF', hR', hT', hWq', _, _, hSn'⟩ := onlyCtrl0_tau_step hBioF hRst hTaint hWq hTau
      exact ⟨hLayout, Or.inr (Or.inr (Or.inl (Or.inl
        ⟨hPc, hS0, hWq', hR', hT', hF', hSn' ⟨rfl, rfl, hSnap⟩⟩)))⟩
    · refine ⟨by rw [hDm']; exact hLayout, Or.inr (Or.inr (Or.inl (Or.inr (Or.inl
        ⟨hPc', by rw [hReg', regFile_get_set_of_ne _ (by decide), hS0], ?_,
          hWq, hRst, hTaint, hBioF, hSnap⟩))))⟩
      rw [hReg', regFile_get_set_same _ (by decide)]; decide
  · -- PC 6 (`0x318`): `ADDI a1, a1, 0x3BC` (`a1 := VEX_RODATA_PC = coreRodataBase 0`)
    have hFwd := fun envS => stage1Step_addi (env := envS) (i := 6) (by decide) hPc rfl
    rcases fiveCoreStep_elim_noMmio (by decide) hPc hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨hPc', hReg', hDm', _, rfl, rfl⟩
    · have ⟨hF', hR', hT', hWq', _, _, hSn'⟩ := onlyCtrl0_tau_step hBioF hRst hTaint hWq hTau
      exact ⟨hLayout, Or.inr (Or.inr (Or.inl (Or.inr (Or.inl
        ⟨hPc, hS0, hA1, hWq', hR', hT', hF', hSn' ⟨rfl, rfl, hSnap⟩⟩))))⟩
    · refine ⟨by rw [hDm']; exact hLayout, Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl
        ⟨⟨0, by decide⟩, hPc', by rw [hReg', regFile_get_set_of_ne _ (by decide), hS0], ?_,
          hWq, hRst, hTaint, hBioF, fun _ h0 => absurd h0 (Nat.not_lt_zero _), hSnap⟩)))))⟩
      rw [hReg', regFile_get_set_same _ (by decide), hA1]; decide
  · -- PC `7 + 3*cid`: `LUI a0, 0x50125 + cid`
    have hIdx : 7 + 3 * cid.val < 47 := by have := cid.isLt; omega
    have hFwd := fun envS =>
      stage1Step_lui (env := envS) (i := 7 + 3 * cid.val) hIdx hPc (core_ins_exact cid).1
    rcases fiveCoreStep_elim_noMmio hIdx hPc hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨hPc', hReg', hDm', _, rfl, rfl⟩
    · have ⟨hF', hR', hT', hWq', _, hIm', hSn'⟩ := onlyCtrl0_tau_step hBioF hRst hTaint hWq hTau
      exact ⟨hLayout, Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl
        ⟨cid, hPc, hS0, hA1, hWq', hR', hT', hF',
          fun c hc i hi => by rw [hIm']; exact hLd c hc i hi, hSn' ⟨rfl, rfl, hSnap⟩⟩)))))⟩
    · have hCP := core_all_props cid
      exact ⟨by rw [hDm']; exact hLayout, Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨cid, by rw [hPc', hCP.2.2.2.2.2.2.1],
          by rw [hReg', regFile_get_set_of_ne _ (by decide), hS0],
          by rw [hReg', regFile_get_set_of_ne _ (by decide), hA1],
          by rw [hReg', regFile_get_set_same _ (by decide), hCP.2.2.2.2.2.2.2.2.1],
          hWq, hRst, hTaint, hBioF, hLd, hSnap⟩))))))⟩
  · -- PC `8 + 3*cid`: `ADDI a2, x0, len`
    have hIdx : 8 + 3 * cid.val < 47 := by have := cid.isLt; omega
    have hFwd := fun envS =>
      stage1Step_addi (env := envS) (i := 8 + 3 * cid.val) hIdx hPc (core_ins_exact cid).2.1
    rcases fiveCoreStep_elim_noMmio hIdx hPc hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨hPc', hReg', hDm', _, rfl, rfl⟩
    · have ⟨hF', hR', hT', hWq', _, hIm', hSn'⟩ := onlyCtrl0_tau_step hBioF hRst hTaint hWq hTau
      exact ⟨hLayout, Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨cid, hPc, hS0, hA1, hA0, hWq', hR', hT', hF',
          fun c hc i hi => by rw [hIm']; exact hLd c hc i hi, hSn' ⟨rfl, rfl, hSnap⟩⟩))))))⟩
    · have hCP := core_all_props cid
      have hA2Val : vex.mach.data.regs.get .x0 +
          (Int64.ofNat (bioProgWords cid).length).toBitVec.setWidth 32 =
          BitVec.ofNat 32 (bioProgWords cid).length := by
        rw [regFile_get_x0, BitVec.zero_add, hCP.2.2.2.2.2.2.2.2.2.1]
      exact ⟨by rw [hDm']; exact hLayout, Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨cid, by rw [hPc', hCP.2.2.2.2.2.2.2.1],
          by rw [hReg', regFile_get_set_of_ne _ (by decide), hS0],
          by rw [hReg', regFile_get_set_of_ne _ (by decide), hA1],
          by rw [hReg', regFile_get_set_of_ne _ (by decide), hA0],
          by rw [hReg', regFile_get_set_same _ (by decide), hA2Val],
          hWq, hRst, hTaint, hBioF, hLd, hSnap⟩)))))))⟩
  · -- PC `9 + 3*cid`: `JAL ra, load_verify`
    have hIdx : 9 + 3 * cid.val < 47 := by have := cid.isLt; omega
    have hCP := core_all_props cid
    have hTgt := hCP.2.2.2.2.2.2.2.2.2.2.1
    have hLnk := hCP.2.2.2.2.2.2.2.2.2.2.2.1
    have hNotRet := hCP.2.2.2.2.2.2.2.2.2.2.2.2
    have hFwd := fun envS =>
      stage1Step_jal (env := envS) (i := 9 + 3 * cid.val) hIdx hPc (core_ins_exact cid).2.2
        (by rw [hTgt]; decide)
    rcases fiveCoreStep_elim_noMmio hIdx hPc hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨hPc', hReg', hDm', _, rfl, rfl⟩
    · have ⟨hF', hR', hT', hWq', _, hIm', hSn'⟩ := onlyCtrl0_tau_step hBioF hRst hTaint hWq hTau
      exact ⟨hLayout, Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨cid, hPc, hS0, hA1, hA0, hA2, hWq', hR', hT', hF',
          fun c hc i hi => by rw [hIm']; exact hLd c hc i hi, hSn' ⟨rfl, rfl, hSnap⟩⟩)))))))⟩
    · rw [hTgt] at hPc'
      refine ⟨by rw [hDm']; exact hLayout, Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨cid, bus', bio', by rw [hPc']; exact hNotRet, hBioF, hLd, hSnap, ?_⟩)))))))⟩
      refine ⟨⟨rfl, by rw [hReg', regFile_get_set_of_ne _ (by decide), hS0], rfl,
        by rw [hReg', regFile_get_set_same _ (by decide), hLnk],
        bioDisabledFrame_refl hBioF.1, hRst, hTaint, fun _ _ => rfl, fun h => h.2.2⟩,
        Or.inl ⟨0, hCP.1, hPc',
          by rw [hReg', regFile_get_set_of_ne _ (by decide), hA0],
          by rw [hReg', regFile_get_set_of_ne _ (by decide), hA1]; simp,
          by rw [hReg', regFile_get_set_of_ne _ (by decide), hA2]; simp,
          fun _ hj _ => absurd hj (Nat.not_lt_zero _), hWq⟩⟩
  · -- Active `load_verify` subroutine call (ALL 4 cores × ALL 13 PCs!)
    have hCP := core_all_props cid
    have hLv' := loadVerifyInv_step hCP.1 hCP.2.1 hLayout.1 hCP.2.2.1 hCP.2.2.2.1
      (coreRodata_load hLayout cid) hCP.2.2.2.2.1 hLv hNotRet hStep
    have hDm' : vex'.mach.data.dmem = vex.mach.data.dmem := hLv'.1.1
    have hS1' : vex'.mach.data.regs.get .s1 = vex.mach.data.regs.get .s1 := hLv'.1.2.2.1
    refine ⟨by rw [hDm']; exact hLayout, ?_⟩
    by_cases hAtRet : vex'.mach.pc = pc64 (coreRetPc cid)
    · rcases hLv' with ⟨⟨_, hS0', _, _, hBioF', hRst', hTaint', hOth', hSn'⟩, hPcSt'⟩
      have hBioInit' := bioDisabledFrame_trans hCallF hBioF'
      have hSnVal : (bus'.pclkSnap.eventStatus &&& 3#32) = 0#32 :=
        hSn' ⟨hCallF.2.2.2.1, hCallF.2.2.2.2.1, hCallSn⟩
      have hRetNe : ∀ j, 34 ≤ j → j < 47 → pc64 (coreRetPc cid) ≠ pc64 (vexStage1Pc j) := by
        intro j hj1 hj2 hEq
        have h32 := congrArg (fun p => p.toBitVec.setWidth 32) hEq
        rw [pc32_pc64, pc32_pc64] at h32
        have hN := congrArg BitVec.toNat h32
        rw [vexStage1Pc_toNat j hj2] at hN
        have hC : VEX_STAGE1_CODE_PC.toNat = 0x6002_0300 := by decide
        have hRetLt := hCP.2.2.2.2.2.1
        omega
      rcases hPcSt' with
        ⟨_, _, hP, _⟩ | ⟨_, _, hP, _⟩ | ⟨_, _, hP, _⟩ | ⟨_, _, hP, _⟩ |
        ⟨_, _, hP, _⟩ | ⟨_, _, _, hP, _⟩ | ⟨_, _, _, hP, _⟩ | ⟨_, _, _, hP, _⟩ |
        ⟨_, _, hP, _⟩ | ⟨_, _, hP, _⟩ | ⟨_, _, hP, _⟩ | ⟨_, _, hP, _⟩ |
        ⟨hP, _⟩ | ⟨_, hA1', _, hDone', hWq'⟩
      · exact absurd (hAtRet.symm.trans hP) (hRetNe 34 (by omega) (by omega))
      · exact absurd (hAtRet.symm.trans hP) (hRetNe 35 (by omega) (by omega))
      · exact absurd (hAtRet.symm.trans hP) (hRetNe 36 (by omega) (by omega))
      · exact absurd (hAtRet.symm.trans hP) (hRetNe 37 (by omega) (by omega))
      · exact absurd (hAtRet.symm.trans hP) (hRetNe 38 (by omega) (by omega))
      · exact absurd (hAtRet.symm.trans hP) (hRetNe 39 (by omega) (by omega))
      · exact absurd (hAtRet.symm.trans hP) (hRetNe 40 (by omega) (by omega))
      · exact absurd (hAtRet.symm.trans hP) (hRetNe 41 (by omega) (by omega))
      · exact absurd (hAtRet.symm.trans hP) (hRetNe 42 (by omega) (by omega))
      · exact absurd (hAtRet.symm.trans hP) (hRetNe 43 (by omega) (by omega))
      · exact absurd (hAtRet.symm.trans hP) (hRetNe 44 (by omega) (by omega))
      · exact absurd (hAtRet.symm.trans hP) (hRetNe 45 (by omega) (by omega))
      · exact absurd (hAtRet.symm.trans hP) (hRetNe 46 (by omega) (by omega))
      · have hLdNext := coresLoadedBefore_succ hCallLd hOth' hDone'
        rcases coreId_cases cid with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl
            ⟨⟨1, by decide⟩, hAtRet, hS0', hA1'.trans core_rodata_next.1,
              hWq', hRst', hTaint', hBioInit', hLdNext, hSnVal⟩)))))
        · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl
            ⟨⟨2, by decide⟩, hAtRet, hS0', hA1'.trans core_rodata_next.2.1,
              hWq', hRst', hTaint', hBioInit', hLdNext, hSnVal⟩)))))
        · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl
            ⟨⟨3, by decide⟩, hAtRet, hS0', hA1'.trans core_rodata_next.2.2,
              hWq', hRst', hTaint', hBioInit', hLdNext, hSnVal⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl
            ⟨hAtRet, hS0', hWq', hRst', hTaint', hBioInit',
              imemsLoaded_of_coresLoadedBefore4 hLdNext, hSnVal⟩))))
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨cid, busCall, bioCall, hAtRet, hCallF, hCallLd, hCallSn,
          by rw [hDm', hS1']; exact hLv'⟩)))))))

private theorem phase3_step {env : MmioEnv 32} {x : BitVec 32}
    {BioInv : Bool → BioSystem → Prop} (hC : BioPipelineContract x BioInv)
    {fc fc' : FiveCoreState}
    (hLayout : FiveCoreMemLayout fc.1.mach.data.dmem x)
    (hP3 : Phase3Inv x BioInv fc) (hStep : FiveCoreStep env fc fc') :
    FiveCoreStage1GlobalInv x BioInv fc' := by
  rcases fc with ⟨vex, bus, bio⟩; rcases fc' with ⟨vex', bus', bio'⟩
  have hBioCtrl : IsBioM0Addr HW_BIO_SFR_CTRL := by unfold IsBioM0Addr HW_BIO_SFR_CTRL; decide
  have hAlCtrl : (HW_BIO_SFR_CTRL &&& 3#32) = 0#32 := by decide
  have hBioEv : IsBioM0Addr HW_BIO_SFR_EVENT_STATUS := by
    unfold IsBioM0Addr HW_BIO_SFR_EVENT_STATUS; decide
  have hAlEv : isAligned .W32 HW_BIO_SFR_EVENT_STATUS = true := by decide
  have hBioTxf : IsBioM0Addr HW_BIO_SFR_TXF0 := by unfold IsBioM0Addr HW_BIO_SFR_TXF0; decide
  have hAlTxf : (HW_BIO_SFR_TXF0 &&& 3#32) = 0#32 := by decide
  rcases hP3 with
    ⟨hPc, hS0, hWq, hRst, hTaint, hBioF, hIm, hSnap⟩ |
    ⟨hPc, hS0, hT0, hWq, hRst, hTaint, hBioF, hIm, hSnap⟩ |
    ⟨hPc, hS0, hP3b⟩ |
    ⟨hPc, hS0, hP3b, hBit1⟩ |
    ⟨hPc, hS0, hP3b, hNe0⟩ |
    ⟨hPc, hS0, hRun⟩ |
    ⟨hPc, hS0, hS1, hRun⟩ |
    ⟨hPc, hS0, hS1, hT1, hRun⟩ |
    ⟨hPc, hS0, hS1, hT0, hRun⟩
  · -- PC 19 (`0x4C`): `ADDI t0, x0, 0xFF`
    have hFwd := fun envS => stage1Step_addi (env := envS) (i := 19) (by decide) hPc rfl
    rcases fiveCoreStep_elim_noMmio (by decide) hPc hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨hPc', hReg', hDm', _, rfl, rfl⟩
    · have ⟨hF', hR', hT', hWq', _, hIm', hSn'⟩ := onlyCtrl0_tau_step hBioF hRst hTaint hWq hTau
      exact ⟨hLayout, Or.inr (Or.inr (Or.inr (Or.inl (Or.inl
        ⟨hPc, hS0, hWq', hR', hT', hF', by rw [hIm']; exact hIm, hSn' ⟨rfl, rfl, hSnap⟩⟩))))⟩
    · refine ⟨by rw [hDm']; exact hLayout, Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl
        ⟨hPc', by rw [hReg', regFile_get_set_of_ne _ (by decide), hS0], ?_,
          hWq, hRst, hTaint, hBioF, hIm, hSnap⟩)))))⟩
      rw [hReg', regFile_get_set_same _ (by decide), regFile_get_x0]; decide
  · -- PC 20 (`0x50`): `SW t0, 0(s0)` (`SFR_CTRL := 0xFF` atomic launch!)
    have hFwd := fun envS => stage1Step_mmio_sw (env := envS) (i := 20) (by decide) hLayout.1 hPc
      rfl (by rw [hS0]; decide) (by decide) hBioCtrl
    rcases fiveCoreStep_elim_bioWrite (by decide) hPc hBioCtrl hAlCtrl hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨hPc', hReg', hDm', _, hBusWr⟩
    · have ⟨hF', hR', hT', hWq', _, hIm', hSn'⟩ := onlyCtrl0_tau_step hBioF hRst hTaint hWq hTau
      exact ⟨hLayout, Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl
        ⟨hPc, hS0, hT0, hWq', hR', hT', hF', by rw [hIm']; exact hIm, hSn' ⟨rfl, rfl, hSnap⟩⟩)))))⟩
    · cases hBusWr with
      | store _ _ _ _ _ _ =>
        have hTaint' : (bus.cfgTainted || storeTaintsCfg {
            addr := HW_BIO_SFR_CTRL, data := vex.mach.data.regs.get .t0, strb := 0xF#4 }) =
            false := by
          rw [hTaint, storeTaintsCfg_aligned_full hAlCtrl]; rfl
        refine ⟨by rw [hDm']; exact hLayout, Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl
          ⟨hPc', by rw [hReg', hS0], Or.inl ⟨⟨bus.wq, bus.next, ?_, hWq⟩,
            hRst, hTaint', hBioF, hIm, hSnap⟩⟩))))))⟩
        rw [hT0]; rfl
  · -- PC 21 (`0x54`, `ready_poll`): `LW t0, 0x40(s0)`
    have hFwd := fun envS => stage1Step_mmio_lw (env := envS) (i := 21) (by decide) hLayout.1 hPc
      rfl (by rw [hS0]; decide) hAlEv hBioEv
    rcases fiveCoreStep_elim_bioRead (by decide) hPc hBioEv hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨rv, hPc', hReg', hDm', _, hBusRd⟩
    · exact ⟨hLayout, Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl
        ⟨hPc, hS0, phase3_tau_step hC hP3b hTau⟩))))))⟩
    · have hTaint : bus.cfgTainted = false := by
        rcases hP3b with ⟨_, _, hT, _⟩ | ⟨_, _, hT, _⟩ | ⟨_, _, hT, _⟩ <;> exact hT
      have ⟨_, hRv, hb', hbio'⟩ := ambaBus_load_eventStatus hTaint hBusRd
      subst hb'; subst hbio'
      refine ⟨by rw [hDm']; exact hLayout, Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨hPc', by rw [hReg', regFile_get_set_of_ne _ (by decide), hS0], hP3b, ?_⟩)))))))⟩
      rw [hReg', regFile_get_set_same _ (by decide), hRv]
      intro hB1
      rcases hP3b with ⟨_, _, _, _, _, hSn⟩ | ⟨_, _, _, _, hSn⟩ | hRun
      · rw [(bv32_and3_zero_bits hSn).2] at hB1; cases hB1
      · rw [(bv32_and3_zero_bits hSn).2] at hB1; cases hB1
      · exact hRun
  · -- PC 22 (`0x58`): `ANDI t0, t0, 2`
    have hFwd := fun envS => stage1Step_andi (env := envS) (i := 22) (by decide) hPc rfl
    rcases fiveCoreStep_elim_noMmio (by decide) hPc hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨hPc', hReg', hDm', _, rfl, rfl⟩
    · exact ⟨hLayout, Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hPc, hS0, phase3_tau_step hC hP3b hTau,
          fun h1 => runningPreSeed_tau_step hC (hBit1 h1) hTau⟩)))))))⟩
    · refine ⟨by rw [hDm']; exact hLayout, Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨hPc', by rw [hReg', regFile_get_set_of_ne _ (by decide), hS0],
          hP3b, ?_⟩))))))))⟩
      rw [hReg', regFile_get_set_same _ (by decide)]
      intro hNe
      exact hBit1 ((bv32_and2_ne_zero_iff (vex.mach.data.regs.get .t0)).mp hNe)
  · -- PC 23 (`0x5C`): `BEQ t0, x0, -8` (-> `21` if `t0 == 0`, else `24`)
    have hP23t : vexStage1Pc 23 + (-8 : Int64).toBitVec.setWidth 32 = vexStage1Pc 21 := by decide
    have hFwd := fun envS => stage1Step_br (env := envS) (i := 23) (by decide) .beq hPc rfl
      (fun _ => by rw [hP23t]; decide)
    rcases fiveCoreStep_elim_noMmio (by decide) hPc hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨hPc', hReg', hDm', _, rfl, rfl⟩
    · exact ⟨hLayout, Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hPc, hS0, phase3_tau_step hC hP3b hTau,
          fun h => runningPreSeed_tau_step hC (hNe0 h) hTau⟩))))))))⟩
    · refine ⟨by rw [hDm']; exact hLayout, ?_⟩
      by_cases hZ : vex.mach.data.regs.get .t0 = 0#32
      · have hCond : BrKind.beq.eval (vex.mach.data.regs.get .t0) (vex.mach.data.regs.get .x0) =
            true := by rw [hZ, regFile_get_x0]; decide
        simp only [hCond, ↓reduceIte, hP23t] at hPc'
        exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl
          ⟨hPc', by rw [hReg', hS0], hP3b⟩))))))
      · have hCond : BrKind.beq.eval (vex.mach.data.regs.get .t0) (vex.mach.data.regs.get .x0) =
            false := by rw [regFile_get_x0]; exact beq_false_of_ne hZ
        simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hPc'
        exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hPc', by rw [hReg', hS0], hNe0 hZ⟩)))))))))
  · -- PC 24 (`0x360`): `LUI s1, 0x61010` (`FIVE_CORE_RESULT_BASE`)
    have hFwd := fun envS => stage1Step_lui (env := envS) (i := 24) (by decide) hPc rfl
    rcases fiveCoreStep_elim_noMmio (by decide) hPc hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨hPc', hReg', hDm', _, rfl, rfl⟩
    · exact ⟨hLayout, Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨hPc, hS0, runningPreSeed_tau_step hC hRun hTau⟩)))))))))⟩
    · refine ⟨by rw [hDm']; exact hLayout, Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨hPc',
          by rw [hReg', regFile_get_set_of_ne _ (by decide), hS0], ?_, hRun⟩))))))))))⟩
      rw [hReg', regFile_get_set_same _ (by decide)]; decide
  · -- PC 25 (`0x364`): `LUI t1, 0x60020` (`BOOT1_START`)
    have hFwd := fun envS => stage1Step_lui (env := envS) (i := 25) (by decide) hPc rfl
    rcases fiveCoreStep_elim_noMmio (by decide) hPc hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨hPc', hReg', hDm', _, rfl, rfl⟩
    · exact ⟨hLayout, Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨hPc, hS0, hS1, runningPreSeed_tau_step hC hRun hTau⟩))))))))))⟩
    · refine ⟨by rw [hDm']; exact hLayout, Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hPc',
          by rw [hReg', regFile_get_set_of_ne _ (by decide), hS0],
          by rw [hReg', regFile_get_set_of_ne _ (by decide), hS1], ?_, hRun⟩)))))))))))⟩
      rw [hReg', regFile_get_set_same _ (by decide)]; decide
  · -- PC 26 (`0x368`): `LW t0, 0x500(t1)` (load RRAM seed `x` from `FIVE_CORE_SEED_ADDR`)
    have hFwd := fun envS => stage1Step_mem_lw (env := envS) (i := 26) (by decide) hPc rfl
      (by rw [hT1]; decide) (by decide) hLayout.2.2.1
    rcases fiveCoreStep_elim_noMmio (by decide) hPc hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨hPc', hReg', hDm', _, rfl, rfl⟩
    · exact ⟨hLayout, Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl ⟨hPc, hS0, hS1, hT1,
          runningPreSeed_tau_step hC hRun hTau⟩)))))))))))⟩
    · exact ⟨by rw [hDm']; exact hLayout, Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hPc',
          by rw [hReg', regFile_get_set_of_ne _ (by decide), hS0],
          by rw [hReg', regFile_get_set_of_ne _ (by decide), hS1],
          by rw [hReg', regFile_get_set_same _ (by decide)], hRun⟩)))))))))))⟩
  · -- PC 27 (`0x36C`): `SW t0, 0x10(s0)` (`SFR_TXF0 := x`)
    have hFwd := fun envS => stage1Step_mmio_sw (env := envS) (i := 27) (by decide) hLayout.1 hPc
      rfl (by rw [hS0]; decide) (by decide) hBioTxf
    rcases fiveCoreStep_elim_bioWrite (by decide) hPc hBioTxf hAlTxf hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨hPc', hReg', hDm', _, hBusWr⟩
    · exact ⟨hLayout, Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr ⟨hPc, hS0, hS1, hT0,
          runningPreSeed_tau_step hC hRun hTau⟩)))))))))))⟩
    · cases hBusWr with
      | store _ _ _ _ _ _ =>
        rcases hRun with ⟨hWq0, hRst0, hTaint0, hInv0, hSn0⟩
        have hTaint' : (bus.cfgTainted || storeTaintsCfg {
            addr := HW_BIO_SFR_TXF0, data := vex.mach.data.regs.get .t0, strb := 0xF#4 }) =
            false := by
          rw [hTaint0, storeTaintsCfg_aligned_full hAlTxf]; rfl
        refine ⟨by rw [hDm']; exact hLayout, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hPc', by rw [hReg', hS0], by rw [hReg', hS1],
            Or.inl ⟨⟨bus.next, ?_⟩, hRst0, hTaint', hInv0, hSn0⟩⟩))))⟩
        rw [hWq0, hT0]; rfl

private theorem phase4_step {env : MmioEnv 32} {x : BitVec 32}
    {BioInv : Bool → BioSystem → Prop} (hC : BioPipelineContract x BioInv)
    {fc fc' : FiveCoreState}
    (hLayout : FiveCoreMemLayout fc.1.mach.data.dmem x)
    (hP4 : Phase4Inv x BioInv fc) (hStep : FiveCoreStep env fc fc') :
    FiveCoreStage1GlobalInv x BioInv fc' := by
  rcases fc with ⟨vex, bus, bio⟩; rcases fc' with ⟨vex', bus', bio'⟩
  have hBioEv : IsBioM0Addr HW_BIO_SFR_EVENT_STATUS := by
    unfold IsBioM0Addr HW_BIO_SFR_EVENT_STATUS; decide
  have hAlEv : isAligned .W32 HW_BIO_SFR_EVENT_STATUS = true := by decide
  have hBioRxf : IsBioM0Addr HW_BIO_SFR_RXF0 := by unfold IsBioM0Addr HW_BIO_SFR_RXF0; decide
  have hAlRxf : isAligned .W32 HW_BIO_SFR_RXF0 = true := by decide
  rcases hP4 with
    ⟨hPc, hS0, hS1, hP4b⟩ |
    ⟨hPc, hS0, hS1, hP4b, hBit0⟩ |
    ⟨hPc, hS0, hS1, hP4b, hNe0⟩ |
    ⟨hPc, hS0, hS1, hRdy⟩ |
    ⟨hPc, hS1, hA0⟩ |
    ⟨hPc, hA0, hRes⟩
  · -- PC 28 (`0x370`, `done_poll`): `LW t0, 0x40(s0)`
    have hFwd := fun envS => stage1Step_mmio_lw (env := envS) (i := 28) (by decide) hLayout.1 hPc
      rfl (by rw [hS0]; decide) hAlEv hBioEv
    rcases fiveCoreStep_elim_bioRead (by decide) hPc hBioEv hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨rv, hPc', hReg', hDm', _, hBusRd⟩
    · exact ⟨hLayout, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hPc, hS0, hS1, phase4_tau_step hC hP4b hTau⟩))))⟩
    · have hTaint : bus.cfgTainted = false := by
        rcases hP4b with ⟨_, _, hT, _⟩ | ⟨_, _, hT, _⟩ <;> exact hT
      have ⟨_, hRv, hb', hbio'⟩ := ambaBus_load_eventStatus hTaint hBusRd
      subst hb'; subst hbio'
      refine ⟨by rw [hDm']; exact hLayout, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hPc', by rw [hReg', regFile_get_set_of_ne _ (by decide), hS0],
          by rw [hReg', regFile_get_set_of_ne _ (by decide), hS1], hP4b, ?_⟩)))))⟩
      rw [hReg', regFile_get_set_same _ (by decide), hRv]
      intro hB0
      rcases hP4b with ⟨_, _, _, _, hSn0⟩ | ⟨hWq, hRst, hTaint', hInv, hSnImp⟩
      · rw [hSn0] at hB0; cases hB0
      · have ⟨hEv0, hFd⟩ := hSnImp hB0
        exact ⟨hWq, hRst, hTaint', hInv, hEv0, hFd⟩
  · -- PC 29 (`0x374`): `ANDI t0, t0, 1`
    have hFwd := fun envS => stage1Step_andi (env := envS) (i := 29) (by decide) hPc rfl
    rcases fiveCoreStep_elim_noMmio (by decide) hPc hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨hPc', hReg', hDm', _, rfl, rfl⟩
    · exact ⟨hLayout, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hPc, hS0, hS1, phase4_tau_step hC hP4b hTau,
          fun h0 => readyForReadback_tau_step hC (hBit0 h0) hTau⟩)))))⟩
    · refine ⟨by rw [hDm']; exact hLayout, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hPc', by rw [hReg', regFile_get_set_of_ne _ (by decide), hS0],
          by rw [hReg', regFile_get_set_of_ne _ (by decide), hS1], hP4b, ?_⟩))))))⟩
      rw [hReg', regFile_get_set_same _ (by decide)]
      intro hNe
      exact hBit0 ((bv32_and1_ne_zero_iff (vex.mach.data.regs.get .t0)).mp hNe)
  · -- PC 30 (`0x378`): `BEQ t0, x0, -8` (-> `28` if `t0 == 0`, else `31`)
    have hP30t : vexStage1Pc 30 + (-8 : Int64).toBitVec.setWidth 32 = vexStage1Pc 28 := by decide
    have hFwd := fun envS => stage1Step_br (env := envS) (i := 30) (by decide) .beq hPc rfl
      (fun _ => by rw [hP30t]; decide)
    rcases fiveCoreStep_elim_noMmio (by decide) hPc hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨hPc', hReg', hDm', _, rfl, rfl⟩
    · exact ⟨hLayout, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hPc, hS0, hS1, phase4_tau_step hC hP4b hTau,
          fun h => readyForReadback_tau_step hC (hNe0 h) hTau⟩))))))⟩
    · refine ⟨by rw [hDm']; exact hLayout, ?_⟩
      by_cases hZ : vex.mach.data.regs.get .t0 = 0#32
      · have hCond : BrKind.beq.eval (vex.mach.data.regs.get .t0) (vex.mach.data.regs.get .x0) =
            true := by rw [hZ, regFile_get_x0]; decide
        simp only [hCond, ↓reduceIte, hP30t] at hPc'
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hPc', by rw [hReg', hS0], by rw [hReg', hS1], hP4b⟩))))
      · have hCond : BrKind.beq.eval (vex.mach.data.regs.get .t0) (vex.mach.data.regs.get .x0) =
            false := by rw [regFile_get_x0]; exact beq_false_of_ne hZ
        simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hPc'
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hPc', by rw [hReg', hS0], by rw [hReg', hS1], hNe0 hZ⟩)))))))
  · -- PC 31 (`0x37C`, `readback`): `LW a0, 0x20(s0)` (`SFR_RXF0`)
    have hFwd := fun envS => stage1Step_mmio_lw (env := envS) (i := 31) (by decide) hLayout.1 hPc
      rfl (by rw [hS0]; decide) hAlRxf hBioRxf
    rcases fiveCoreStep_elim_bioRead (by decide) hPc hBioRxf hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨rv, hPc', hReg', hDm', _, hBusRd⟩
    · exact ⟨hLayout, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hPc, hS0, hS1, readyForReadback_tau_step hC hRdy hTau⟩)))))))⟩
    · rcases hRdy with ⟨hWq0, _, hTaint0, hInv0, hEv0, hFd0⟩
      have hRead := (ambaBus_load_rxf0 hTaint0 hBusRd).2
      have hRdb : (bio.shared.fifos.get ⟨0, by decide⟩).readable = true := by
        unfold BioFifo.readable; rw [(hC.done_implies_result bio hInv0 hEv0).1]; rfl
      have hNoPop : !hasPendingPop bus.wq ⟨0, by decide⟩ = true := by rw [hWq0]; rfl
      have hRvEq : rv = fiveCoreSpec x := (hRead ⟨hRdb, hNoPop⟩).trans hFd0
      exact ⟨by rw [hDm']; exact hLayout, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨hPc', by rw [hReg', regFile_get_set_of_ne _ (by decide), hS1],
          by rw [hReg', regFile_get_set_same _ (by decide), hRvEq]⟩))))))))⟩
  · -- PC 32 (`0x380`): `SW a0, 4(s1)` (`FIVE_CORE_RESULT_ADDR := fiveCoreSpec x`)
    rcases hLayout.2.2.2 with ⟨r0, hR0⟩
    have hFwd := fun envS => stage1Step_mem_sw (env := envS) (i := 32) (by decide) hPc rfl
      (by rw [hS1]; decide) (by decide) hR0
    rcases fiveCoreStep_elim_noMmio (by decide) hPc hFwd hStep with
      ⟨rfl, _⟩ | ⟨hPc', hReg', hDm', _, rfl, rfl⟩
    · exact ⟨hLayout, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hPc, hS1, hA0⟩))))))))⟩
    · rw [hA0] at hDm'
      have ⟨hL', hRes'⟩ := fiveCoreMemLayout_store_result (v := fiveCoreSpec x) hLayout
      exact ⟨by rw [hDm']; exact hL', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr ⟨hPc', by rw [hReg', hA0], by rw [hDm']; exact hRes'⟩))))))))⟩
  · -- PC 33 (`0x384`, `VEX_DONE_PC`): `BEQ x0, x0, 0` (clean park!)
    have hP33t : vexStage1Pc 33 + (0 : Int64).toBitVec.setWidth 32 = vexStage1Pc 33 := by decide
    have hFwd := fun envS => stage1Step_br (env := envS) (i := 33) (by decide) .beq hPc rfl
      (fun _ => by rw [hP33t]; decide)
    rcases fiveCoreStep_elim_noMmio (by decide) hPc hFwd hStep with
      ⟨rfl, _⟩ | ⟨hPc', hReg', hDm', _, rfl, rfl⟩
    · exact ⟨hLayout, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨hPc, hA0, hRes⟩))))))))⟩
    · have hCond : BrKind.beq.eval (vex.mach.data.regs.get .x0) (vex.mach.data.regs.get .x0) =
          true := by rw [regFile_get_x0]; decide
      simp only [hCond, ↓reduceIte, hP33t] at hPc'
      exact ⟨by rw [hDm']; exact hLayout, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr ⟨hPc', by rw [hReg', hA0], by rw [hDm']; exact hRes⟩))))))))⟩

private theorem fiveCoreStage1GlobalInv_step {env : MmioEnv 32} {x : BitVec 32}
    {BioInv : Bool → BioSystem → Prop} (hC : BioPipelineContract x BioInv)
    {fc fc' : FiveCoreState}
    (hInv : FiveCoreStage1GlobalInv x BioInv fc)
    (hStep : FiveCoreStep env fc fc') :
    FiveCoreStage1GlobalInv x BioInv fc' := by
  rcases hInv with ⟨hLayout, hBody⟩
  rcases hBody with ⟨hNotCan, hPc32⟩ | hP1 | hP2 | hP3 | hP4
  · cases hStep with
    | busTau _ => exact ⟨hLayout, Or.inl ⟨hNotCan, hPc32⟩⟩
    | vexBoot0 _ hB _ _ =>
      exact absurd ((pcInImage_implies_pc64_pc32 hB.1).trans (congrArg pc64 hPc32)) hNotCan
    | vexStage1 _ hS _ _ =>
      exact absurd ((pcInImage_implies_pc64_pc32 hS.1).trans (congrArg pc64 hPc32)) hNotCan
  · exact phase1_step hLayout hP1 hStep
  · exact phase2_step hLayout hP2 hStep
  · exact phase3_step hC hLayout hP3 hStep
  · exact phase4_step hC hLayout hP4 hStep

/-- **Full End-to-End `vexStage1Bytes` Safety Theorem (`fiveCore_vexStage1_safety`):**
For ANY symbolic input `x : BitVec 32`, ANY arbitrary power-on BIO RAM contents `initRams`,
ANY arbitrary unreset `imemLatch` and `pclkSnap`, and ANY `BioInv` satisfying
`BioPipelineContract x BioInv`: across ALL possible `FiveCoreSteps` executions (arbitrary
posting delays, cross-address reordering, stale reads, poll iterations, and BIO core
interleavings), `FiveCoreMemLayout` is preserved at every step and arriving at `VEX_DONE_PC`
guarantees `a0 = fiveCoreSpec x` and `memLoadU32 dmem FIVE_CORE_RESULT_ADDR (fiveCoreSpec x)`. -/
public theorem fiveCore_vexStage1_safety {env : MmioEnv 32}
    {initRams : Vec4 Imem} {x : BitVec 32} {BioInv : Bool → BioSystem → Prop}
    (hC : BioPipelineContract x BioInv) {fc0 fc : FiveCoreState}
    (hInit : FiveCoreStage1Init initRams x fc0)
    (hSteps : FiveCoreSteps env fc0 fc) :
    FiveCoreMemLayout fc.1.mach.data.dmem x ∧
    (fc.1.mach.pc = pc64 VEX_DONE_PC →
      fc.1.mach.data.regs.get .a0 = fiveCoreSpec x ∧
      memLoadU32 fc.1.mach.data.dmem FIVE_CORE_RESULT_ADDR (fiveCoreSpec x)) := by
  have hInv : FiveCoreStage1GlobalInv x BioInv fc := by
    have hPres : ∀ {s0 s1 : FiveCoreState}, FiveCoreSteps env s0 s1 →
        FiveCoreStage1GlobalInv x BioInv s0 → FiveCoreStage1GlobalInv x BioInv s1 := by
      intro s0 s1 hs
      induction hs with
      | refl _ => exact id
      | step h1 _ ih => intro hi; exact ih (fiveCoreStage1GlobalInv_step hC hi h1)
    exact hPres hSteps (fiveCoreStage1GlobalInv_init hInit)
  rcases fc with ⟨vex, bus, bio⟩
  rcases hInv with ⟨hL, hB⟩
  refine ⟨hL, fun hDonePc => ?_⟩
  have hPcNe : ∀ i : Nat, i < 47 → i ≠ 33 → pc64 VEX_DONE_PC ≠ pc64 (vexStage1Pc i) := by
    intro i hi hne hEq
    have h32 := congrArg (fun p => p.toBitVec.setWidth 32) hEq
    rw [pc32_pc64, pc32_pc64] at h32
    have hN := congrArg BitVec.toNat h32
    rw [vexStage1Pc_toNat i hi] at hN
    have hD : VEX_DONE_PC.toNat = 0x6002_0384 := by decide
    have hC : VEX_STAGE1_CODE_PC.toNat = 0x6002_0300 := by decide
    omega
  rcases hB with ⟨_, hP32⟩ | hP1 | hP2 | hP3 | hP4
  · have hEq : VEX_DONE_PC = BOOT1_START := by
      rw [← hP32]; unfold pc32; rw [hDonePc, pc32_pc64]
    exact absurd hEq (by decide)
  · rcases hP1 with ⟨hP, _⟩ | ⟨hP, _⟩ | ⟨hP, _⟩ | ⟨hP, _⟩ | ⟨hP, _⟩ | ⟨hP, _⟩
    · exact absurd (hDonePc.symm.trans hP) (by decide)
    · exact absurd (hDonePc.symm.trans hP) (hPcNe 0 (by omega) (by omega))
    · exact absurd (hDonePc.symm.trans hP) (hPcNe 1 (by omega) (by omega))
    · exact absurd (hDonePc.symm.trans hP) (hPcNe 2 (by omega) (by omega))
    · exact absurd (hDonePc.symm.trans hP) (hPcNe 3 (by omega) (by omega))
    · exact absurd (hDonePc.symm.trans hP) (hPcNe 4 (by omega) (by omega))
  · rcases hP2 with ⟨hP, _⟩ | ⟨hP, _⟩ | ⟨cid, hP, _⟩ | ⟨cid, hP, _⟩ | ⟨cid, hP, _⟩ |
        ⟨_, _, _, hNR, _, _, _, _, hLvPc⟩
    · exact absurd (hDonePc.symm.trans hP) (hPcNe 5 (by omega) (by omega))
    · exact absurd (hDonePc.symm.trans hP) (hPcNe 6 (by omega) (by omega))
    · exact absurd (hDonePc.symm.trans hP)
        (hPcNe (7 + 3 * cid.val) (by have := cid.isLt; omega) (by have := cid.isLt; omega))
    · exact absurd (hDonePc.symm.trans hP)
        (hPcNe (8 + 3 * cid.val) (by have := cid.isLt; omega) (by have := cid.isLt; omega))
    · exact absurd (hDonePc.symm.trans hP)
        (hPcNe (9 + 3 * cid.val) (by have := cid.isLt; omega) (by have := cid.isLt; omega))
    · rcases hLvPc with
        ⟨_, _, hP, _⟩ | ⟨_, _, hP, _⟩ | ⟨_, _, hP, _⟩ | ⟨_, _, hP, _⟩ |
        ⟨_, _, hP, _⟩ | ⟨_, _, _, hP, _⟩ | ⟨_, _, _, hP, _⟩ | ⟨_, _, _, hP, _⟩ |
        ⟨_, _, hP, _⟩ | ⟨_, _, hP, _⟩ | ⟨_, _, hP, _⟩ | ⟨_, _, hP, _⟩ |
        ⟨hP, _⟩ | ⟨hP, _⟩
      · exact absurd (hDonePc.symm.trans hP) (hPcNe 34 (by omega) (by omega))
      · exact absurd (hDonePc.symm.trans hP) (hPcNe 35 (by omega) (by omega))
      · exact absurd (hDonePc.symm.trans hP) (hPcNe 36 (by omega) (by omega))
      · exact absurd (hDonePc.symm.trans hP) (hPcNe 37 (by omega) (by omega))
      · exact absurd (hDonePc.symm.trans hP) (hPcNe 38 (by omega) (by omega))
      · exact absurd (hDonePc.symm.trans hP) (hPcNe 39 (by omega) (by omega))
      · exact absurd (hDonePc.symm.trans hP) (hPcNe 40 (by omega) (by omega))
      · exact absurd (hDonePc.symm.trans hP) (hPcNe 41 (by omega) (by omega))
      · exact absurd (hDonePc.symm.trans hP) (hPcNe 42 (by omega) (by omega))
      · exact absurd (hDonePc.symm.trans hP) (hPcNe 43 (by omega) (by omega))
      · exact absurd (hDonePc.symm.trans hP) (hPcNe 44 (by omega) (by omega))
      · exact absurd (hDonePc.symm.trans hP) (hPcNe 45 (by omega) (by omega))
      · exact absurd (hDonePc.symm.trans hP) (hPcNe 46 (by omega) (by omega))
      · exact absurd hP hNR
  · rcases hP3 with
      ⟨hP, _⟩ | ⟨hP, _⟩ | ⟨hP, _⟩ | ⟨hP, _⟩ | ⟨hP, _⟩ | ⟨hP, _⟩ | ⟨hP, _⟩ | ⟨hP, _⟩ | ⟨hP, _⟩
    · exact absurd (hDonePc.symm.trans hP) (hPcNe 19 (by omega) (by omega))
    · exact absurd (hDonePc.symm.trans hP) (hPcNe 20 (by omega) (by omega))
    · exact absurd (hDonePc.symm.trans hP) (hPcNe 21 (by omega) (by omega))
    · exact absurd (hDonePc.symm.trans hP) (hPcNe 22 (by omega) (by omega))
    · exact absurd (hDonePc.symm.trans hP) (hPcNe 23 (by omega) (by omega))
    · exact absurd (hDonePc.symm.trans hP) (hPcNe 24 (by omega) (by omega))
    · exact absurd (hDonePc.symm.trans hP) (hPcNe 25 (by omega) (by omega))
    · exact absurd (hDonePc.symm.trans hP) (hPcNe 26 (by omega) (by omega))
    · exact absurd (hDonePc.symm.trans hP) (hPcNe 27 (by omega) (by omega))
  · rcases hP4 with ⟨hP, _⟩ | ⟨hP, _⟩ | ⟨hP, _⟩ | ⟨hP, _⟩ | ⟨hP, _⟩ | ⟨_, hA0, hRes⟩
    · exact absurd (hDonePc.symm.trans hP) (hPcNe 28 (by omega) (by omega))
    · exact absurd (hDonePc.symm.trans hP) (hPcNe 29 (by omega) (by omega))
    · exact absurd (hDonePc.symm.trans hP) (hPcNe 30 (by omega) (by omega))
    · exact absurd (hDonePc.symm.trans hP) (hPcNe 31 (by omega) (by omega))
    · exact absurd (hDonePc.symm.trans hP) (hPcNe 32 (by omega) (by omega))
    · exact ⟨hA0, hRes⟩

/-- **Master Safety Theorem (`fiveCore_vexStage1_done_correct`):**
For EVERY reachable state `fc` from `FiveCoreStage1Init initRams x fc0` (arbitrary `x`,
arbitrary power-on `initRams`, arbitrary `imemLatch`, arbitrary `pclkSnap`, arbitrary
`AmbaBusStep` & BIO interleavings) with `fc.1.mach.pc = pc64 VEX_DONE_PC`:
`fc.1.mach.data.regs.get .a0 = fiveCoreSpec x ∧
 memLoadU32 fc.1.mach.data.dmem FIVE_CORE_RESULT_ADDR (fiveCoreSpec x)`. -/
public theorem fiveCore_vexStage1_done_correct {env : MmioEnv 32}
    {initRams : Vec4 Imem} {x : BitVec 32} {BioInv : Bool → BioSystem → Prop}
    (hC : BioPipelineContract x BioInv) {fc0 fc : FiveCoreState}
    (hInit : FiveCoreStage1Init initRams x fc0)
    (hSteps : FiveCoreSteps env fc0 fc)
    (hDone : fc.1.mach.pc = pc64 VEX_DONE_PC) :
    fc.1.mach.data.regs.get .a0 = fiveCoreSpec x ∧
    memLoadU32 fc.1.mach.data.dmem FIVE_CORE_RESULT_ADDR (fiveCoreSpec x) :=
  (fiveCore_vexStage1_safety hC hInit hSteps).2 hDone


/-! ## 4. Constructive Reachability Witness (`fiveCore_vexStage1_reaches_done`) -/

private theorem load_core_call_reaches {env : MmioEnv 32} {x : BitVec 32}
    (cid : CoreId) {vex : MmioState 32} {bus : AmbaBusState} {bio : BioSystem}
    (hLayout : FiveCoreMemLayout vex.mach.data.dmem x)
    (hPc : vex.mach.pc = pc64 (vexStage1Pc (7 + 3 * cid.val)))
    (hS0 : vex.mach.data.regs.get .s0 = HW_BIO_BDMA_BASE)
    (hA1 : vex.mach.data.regs.get .a1 = coreRodataBase cid)
    (hWq : bus.wq = []) (hRst : bus.restartActive = 0#4) (hTaint : bus.cfgTainted = false)
    (hBioF : BioDisabledFrame BioSystem.init bio)
    (hLd : CoresLoadedBefore cid.val bio) :
    ∃ vex' bus' bio',
      FiveCoreSteps env (vex, bus, bio) (vex', bus', bio') ∧
      vex'.mach.pc = pc64 (coreRetPc cid) ∧
      vex'.mach.data.dmem = vex.mach.data.dmem ∧
      vex'.mach.data.regs.get .s0 = HW_BIO_BDMA_BASE ∧
      vex'.mach.data.regs.get .a1 =
        coreRodataBase cid + BitVec.ofNat 32 (4 * (bioProgWords cid).length) ∧
      bus'.wq = [] ∧ bus'.restartActive = 0#4 ∧ bus'.cfgTainted = false ∧
      BioDisabledFrame BioSystem.init bio' ∧
      CoresLoadedBefore (cid.val + 1) bio' := by
  have hCP := core_all_props cid
  have hI7 : 7 + 3 * cid.val < 47 := by have := cid.isLt; omega
  have hI8 : 8 + 3 * cid.val < 47 := by have := cid.isLt; omega
  have hI9 : 9 + 3 * cid.val < 47 := by have := cid.isLt; omega
  obtain ⟨v1, hS1, hPc1, hReg1, hDm1⟩ := step_noMmio_ex (bus := bus) (bio := bio)
    (stage1Step_lui hI7 hPc (core_ins_exact cid).1)
  rw [hCP.2.2.2.2.2.2.1] at hPc1
  obtain ⟨v2, hS2, hPc2, hReg2, hDm2⟩ := step_noMmio_ex (bus := bus) (bio := bio)
    (stage1Step_addi hI8 hPc1 (core_ins_exact cid).2.1)
  rw [hCP.2.2.2.2.2.2.2.1] at hPc2
  have hTgt := hCP.2.2.2.2.2.2.2.2.2.2.1
  have hLnk := hCP.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨v3, hS3, hPc3, hReg3, hDm3⟩ := step_noMmio_ex (bus := bus) (bio := bio)
    (stage1Step_jal hI9 hPc2 (core_ins_exact cid).2.2 (by rw [hTgt]; decide))
  rw [hTgt] at hPc3
  have hDm3Eq : v3.mach.data.dmem = vex.mach.data.dmem := hDm3.trans (hDm2.trans hDm1)
  obtain ⟨vex', bus', bio', hLoop, hPc', hDm', hA1', hS0', _, hWq', hRst', hTaint', _,
    hF', hD', hO'⟩ :=
    load_verify_loop_reaches (env := env) (cid := cid) (words := bioProgWords cid)
      (srcBase := coreRodataBase cid) (retPc := coreRetPc cid)
      (s0v := HW_BIO_BDMA_BASE) (s1v := vex.mach.data.regs.get .s1)
      hCP.2.1 hCP.2.2.1 hCP.2.2.2.1 hCP.2.2.2.2.1
      (bioProgWords cid).length 0 v3 bus bio bio hCP.1 (Nat.zero_add _)
      (by rw [hDm3Eq]; exact hLayout.1) (by rw [hDm3Eq]; exact coreRodata_load hLayout cid) hPc3
      (by
        rw [hReg3, regFile_get_set_of_ne _ (by decide), hReg2, regFile_get_set_of_ne _ (by decide),
            hReg1, regFile_get_set_same _ (by decide), hCP.2.2.2.2.2.2.2.2.1])
      (by
        rw [hReg3, regFile_get_set_of_ne _ (by decide), hReg2, regFile_get_set_of_ne _ (by decide),
            hReg1, regFile_get_set_of_ne _ (by decide), hA1]; simp)
      (by
        rw [hReg3, regFile_get_set_of_ne _ (by decide), hReg2, regFile_get_set_same _ (by decide),
            regFile_get_x0, BitVec.zero_add, hCP.2.2.2.2.2.2.2.2.2.1])
      (by
        rw [hReg3, regFile_get_set_of_ne _ (by decide), hReg2, regFile_get_set_of_ne _ (by decide),
            hReg1, regFile_get_set_of_ne _ (by decide), hS0])
      (by
        rw [hReg3, regFile_get_set_of_ne _ (by decide), hReg2, regFile_get_set_of_ne _ (by decide),
            hReg1, regFile_get_set_of_ne _ (by decide)])
      (by rw [hReg3, regFile_get_set_same _ (by decide), hLnk])
      hWq hRst hTaint (bioDisabledFrame_refl hBioF.1) (fun _ hj _ => absurd hj (Nat.not_lt_zero _))
      (fun _ _ => rfl)
  exact ⟨vex', bus', bio', .step hS1 (.step hS2 (.step hS3 hLoop)), hPc', hDm'.trans hDm3Eq,
    hS0', hA1', hWq', hRst', hTaint', bioDisabledFrame_trans hBioF hF',
    coresLoadedBefore_succ hLd hO' hD'⟩

private theorem reaches_phase1_to_core0 {env : MmioEnv 32} {initRams : Vec4 Imem} {x : BitVec 32}
    {vex0 : MmioState 32} {bus0 : AmbaBusState} {bio0 : BioSystem}
    (hLayout : FiveCoreMemLayout vex0.mach.data.dmem x)
    (hPc0 : vex0.mach.pc = pc64 VEX_STAGE1_ENTRY_PC)
    (hWq0 : bus0.wq = []) (hRst0 : bus0.restartActive = 0#4) (hTaint0 : bus0.cfgTainted = false)
    (hBio0 : bio0 =
      { BioSystem.init with shared := { BioSystem.init.shared with imems := initRams } }) :
    ∃ vex7 bus4 bio1,
      FiveCoreSteps env (vex0, bus0, bio0) (vex7, bus4, bio1) ∧
      vex7.mach.pc = pc64 (vexStage1Pc 7) ∧
      vex7.mach.data.dmem = vex0.mach.data.dmem ∧
      vex7.mach.data.regs.get .s0 = HW_BIO_BDMA_BASE ∧
      vex7.mach.data.regs.get .a1 = coreRodataBase ⟨0, by decide⟩ ∧
      bus4.wq = [] ∧ bus4.restartActive = 0#4 ∧ bus4.cfgTainted = false ∧
      BioDisabledFrame BioSystem.init bio1 := by
  have hBioCtrl : IsBioM0Addr HW_BIO_SFR_CTRL := by unfold IsBioM0Addr HW_BIO_SFR_CTRL; decide
  have hAlCtrl : (HW_BIO_SFR_CTRL &&& 3#32) = 0#32 := by decide
  have hBioEv : IsBioM0Addr HW_BIO_SFR_EVENT_STATUS := by
    unfold IsBioM0Addr HW_BIO_SFR_EVENT_STATUS; decide
  have hAlEv : isAligned .W32 HW_BIO_SFR_EVENT_STATUS = true := by decide
  have hBioF0 : BioDisabledFrame BioSystem.init bio0 := by
    rw [hBio0]
    exact ⟨fun ⟨n, hn⟩ => by match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  obtain ⟨v0, hStepTr, hPcTr, _, hDm0⟩ := step_noMmio_ex (bus := bus0) (bio := bio0)
    (stage1Step_trampoline hPc0)
  have hPc0' : v0.mach.pc = pc64 (vexStage1Pc 0) := by
    rw [hPcTr]; exact congrArg pc64 (by decide)
  obtain ⟨v1, hStep0, hPc1, hReg1, hDm1⟩ := step_noMmio_ex (bus := bus0) (bio := bio0)
    (stage1Step_lui (i := 0) (by decide) hPc0' rfl)
  have hPc1' : v1.mach.pc = pc64 (vexStage1Pc 1) := by rw [hPc1]; exact congrArg pc64 (by decide)
  have hV1S0 : v1.mach.data.regs.get .s0 = HW_BIO_BDMA_BASE := by
    rw [hReg1, regFile_get_set_same _ (by decide)]; decide
  have hM1 := stage1Step_mmio_sw (env := env) (st := v1) (i := 1) (by decide)
    (by rw [hDm1, hDm0]; exact hLayout.1) hPc1' rfl (by rw [hV1S0]; decide) (by decide) hBioCtrl
  rw [regFile_get_x0] at hM1
  obtain ⟨v2, b2, hStep1, hPc2, hReg2, hDm2, hB2Wq0, hB2Rst, hB2Taint, _, _⟩ :=
    step_bioWrite_ex (bus := bus0) (bio := bio0) hBioCtrl hAlCtrl hM1
  have hPc2' : v2.mach.pc = pc64 (vexStage1Pc 2) := by rw [hPc2]; exact congrArg pc64 (by decide)
  have hB2Wq : b2.wq =
      [(bus0.next, .write { addr := HW_BIO_SFR_CTRL, data := 0#32, strb := 0xF#4 })] :=
    by rw [hB2Wq0, hWq0]; rfl
  have hB2TaintF : b2.cfgTainted = false := hB2Taint.trans hTaint0
  let bio1 := applyHostAction bio0 (.setCoreCtrl 0#4 0#4)
  let b3 : AmbaBusState := { b2 with wq := b2.wq.eraseIdx 0, restartActive := 0#4 }
  have hStepC0 : FiveCoreStep env (v2, b2, bio0) (v2, b3, bio1) := by
    have hPos : 0 < b2.wq.length := by rw [hB2Wq]; simp
    let idx0 : Fin b2.wq.length := ⟨0, hPos⟩
    have hAt0 : (b2.wq[idx0]).2 =
        BusOp.write { addr := HW_BIO_SFR_CTRL, data := 0#32, strb := 0xF#4 } := by
      change (b2.wq[0]'hPos).2 = _; simp [hB2Wq]
    have hMod : isModeledBusOp (b2.wq[idx0]).2 = true := by rw [hAt0]; decide
    have hTEq : (b2.cfgTainted || !isModeledBusOp (b2.wq[idx0]).2) = b2.cfgTainted := by
      rw [hMod]; simp
    have hCm : AmbaBusStep (b2, bio0) .tau (b3, bio1) := by
      have h := AmbaBusStep.commitOp b2 bio0 bio1 idx0 b2.imemLatch 0#4
        (canCommit_head b2.wq hPos) (by
          unfold CommitOpSem; rw [hAt0]
          have hDec : decodeBioWriteAddr HW_BIO_SFR_CTRL 0#32 = some (.setCoreCtrl 0#4 0#4) := rfl
          simp [hB2TaintF, hAlCtrl, hDec, hB2Rst, hRst0, bio1])
      rw [hTEq] at h
      exact h
    exact .busTau hCm
  have hBioF1 : BioDisabledFrame BioSystem.init bio1 := (applyHostAction_ctrl0_preserves hBioF0).1
  have hB3Wq : b3.wq = [] := by dsimp only [b3]; rw [hB2Wq]; rfl
  let b4 : AmbaBusState := { b3 with pclkSnap := snapOfBio bio1 }
  have hStepSn1 : FiveCoreStep env (v2, b3, bio1) (v2, b4, bio1) :=
    .busTau (.refreshPclkSnap b3 bio1 (snapOfBio bio1) (Or.inr (snapOfBio_rel bio1)))
  have hEvZ1 : b4.pclkSnap.eventStatus = 0#32 :=
    hostReadEvents_zero_of_reset hBioF1.2.2.2.1 hBioF1.2.2.2.2.1
  have hM2 := stage1Step_mmio_lw (env := overrideBioRead env 0#32) (st := v2) (i := 2) (by decide)
    (by rw [hDm2, hDm1, hDm0]; exact hLayout.1) hPc2' rfl (by rw [hReg2, hV1S0]; decide)
    hAlEv hBioEv
  rw [overrideBioRead_bio32 env 0#32 v2.tick hBioEv] at hM2
  have hBusRd2 : AmbaBusStep (b4, bio1)
      (.load HW_BIO_SFR_EVENT_STATUS 32 0#32 true) (b4, bio1) := by
    refine .load _ _ _ _ _ _ _ _ hBioEv ?_
    have hDec : decodeBioRead HW_BIO_SFR_EVENT_STATUS = .eventStatus := rfl
    have hAl : (HW_BIO_SFR_EVENT_STATUS &&& 3#32) = 0#32 := by decide
    have hT4 : b4.cfgTainted = false := hB2TaintF
    simp [LoadBioSem, hT4, hAl, hDec, hEvZ1]
  obtain ⟨v3, hStep2, hPc3, hReg3, hDm3⟩ := step_bioRead_ex hBioEv hM2 hBusRd2
  have hPc3' : v3.mach.pc = pc64 (vexStage1Pc 3) := by rw [hPc3]; exact congrArg pc64 (by decide)
  obtain ⟨v4, hStep3, hPc4, hReg4, hDm4⟩ := step_noMmio_ex (bus := b4) (bio := bio1)
    (stage1Step_andi (i := 3) (by decide) hPc3' rfl)
  have hPc4' : v4.mach.pc = pc64 (vexStage1Pc 4) := by rw [hPc4]; exact congrArg pc64 (by decide)
  have hV4T0 : v4.mach.data.regs.get .t0 = 0#32 := by
    rw [hReg4, regFile_get_set_same _ (by decide), hReg3, regFile_get_set_same _ (by decide)]
    decide
  have hP4t : vexStage1Pc 4 + (-8 : Int64).toBitVec.setWidth 32 = vexStage1Pc 2 := by decide
  have hP4f : vexStage1Pc 4 + 4#32 = vexStage1Pc 5 := by decide
  have hM4 := stage1Step_br (env := env) (st := v4) (i := 4) (by decide) .bne hPc4' rfl
    (fun _ => by rw [hP4t]; decide)
  have hCond4 : BrKind.bne.eval (v4.mach.data.regs.get .t0) (v4.mach.data.regs.get .x0) = false :=
    by rw [hV4T0, regFile_get_x0]; decide
  simp only [hCond4, Bool.false_eq_true, ↓reduceIte, hP4f] at hM4
  obtain ⟨v5, hStep4, hPc5, hReg5, hDm5⟩ := step_noMmio_ex (bus := b4) (bio := bio1) hM4
  obtain ⟨v6, hStep5, hPc6, hReg6, hDm6⟩ := step_noMmio_ex (bus := b4) (bio := bio1)
    (stage1Step_lui (i := 5) (by decide) hPc5 rfl)
  have hPc6' : v6.mach.pc = pc64 (vexStage1Pc 6) := by rw [hPc6]; exact congrArg pc64 (by decide)
  obtain ⟨v7, hStep6, hPc7, hReg7, hDm7⟩ := step_noMmio_ex (bus := b4) (bio := bio1)
    (stage1Step_addi (i := 6) (by decide) hPc6' rfl)
  refine ⟨v7, b4, bio1,
    .step hStepTr (.step hStep0 (.step hStep1 (.step hStepC0 (.step hStepSn1
      (.step hStep2 (.step hStep3 (.step hStep4 (.step hStep5 (.step hStep6 (.refl _)))))))))),
    by rw [hPc7]; exact congrArg pc64 (by decide),
    hDm7.trans (hDm6.trans (hDm5.trans (hDm4.trans (hDm3.trans (hDm2.trans (hDm1.trans hDm0)))))),
    by
      rw [hReg7, regFile_get_set_of_ne _ (by decide), hReg6, regFile_get_set_of_ne _ (by decide),
          hReg5, hReg4, regFile_get_set_of_ne _ (by decide), hReg3,
          regFile_get_set_of_ne _ (by decide), hReg2, hV1S0],
    by
      rw [hReg7, regFile_get_set_same _ (by decide), hReg6, regFile_get_set_same _ (by decide)]
      decide,
    hB3Wq, rfl, hB2TaintF, hBioF1⟩

private theorem reaches_phase34_to_done {env : MmioEnv 32} {x : BitVec 32}
    {v19 : MmioState 32} {b19 : AmbaBusState} {bio19 : BioSystem}
    (hLay19 : FiveCoreMemLayout v19.mach.data.dmem x)
    (hPc19 : v19.mach.pc = pc64 (vexStage1Pc 19))
    (hS0_19 : v19.mach.data.regs.get .s0 = HW_BIO_BDMA_BASE)
    (hWq19 : b19.wq = []) (hRst19 : b19.restartActive = 0#4) (hTaint19 : b19.cfgTainted = false)
    (hF19 : BioDisabledFrame BioSystem.init bio19)
    (hLd4 : CoresLoadedBefore 4 bio19)
    (hProg : BioProgressWitness x) :
    ∃ fc : FiveCoreState,
      FiveCoreSteps env (v19, b19, bio19) fc ∧
      fc.1.mach.pc = pc64 VEX_DONE_PC ∧
      fc.1.mach.data.regs.get .a0 = fiveCoreSpec x ∧
      memLoadU32 fc.1.mach.data.dmem FIVE_CORE_RESULT_ADDR (fiveCoreSpec x) ∧
      FiveCoreMemLayout fc.1.mach.data.dmem x := by
  have hBioCtrl : IsBioM0Addr HW_BIO_SFR_CTRL := by unfold IsBioM0Addr HW_BIO_SFR_CTRL; decide
  have hAlCtrl : (HW_BIO_SFR_CTRL &&& 3#32) = 0#32 := by decide
  have hBioEv : IsBioM0Addr HW_BIO_SFR_EVENT_STATUS := by
    unfold IsBioM0Addr HW_BIO_SFR_EVENT_STATUS; decide
  have hAlEv : isAligned .W32 HW_BIO_SFR_EVENT_STATUS = true := by decide
  have hBioTxf : IsBioM0Addr HW_BIO_SFR_TXF0 := by unfold IsBioM0Addr HW_BIO_SFR_TXF0; decide
  have hAlTxf : (HW_BIO_SFR_TXF0 &&& 3#32) = 0#32 := by decide
  have hBioRxf : IsBioM0Addr HW_BIO_SFR_RXF0 := by unfold IsBioM0Addr HW_BIO_SFR_RXF0; decide
  have hAlRxf : isAligned .W32 HW_BIO_SFR_RXF0 = true := by decide
  -- PC 19..20: `ADDI t0, 0xFF`, `SW SFR_CTRL, 0xFF`, commit, `finishRestart`
  obtain ⟨v20, hStep19, hPc20, hReg20, hDm20⟩ := step_noMmio_ex (bus := b19) (bio := bio19)
    (stage1Step_addi (i := 19) (by decide) hPc19 rfl)
  have hPc20' : v20.mach.pc = pc64 (vexStage1Pc 20) := by
    rw [hPc20]; exact congrArg pc64 (by decide)
  have hV20S0 : v20.mach.data.regs.get .s0 = HW_BIO_BDMA_BASE := by
    rw [hReg20, regFile_get_set_of_ne _ (by decide), hS0_19]
  have hV20T0 : v20.mach.data.regs.get .t0 = 0xFF#32 := by
    rw [hReg20, regFile_get_set_same _ (by decide), regFile_get_x0]; decide
  have hM20 := stage1Step_mmio_sw (env := env) (st := v20) (i := 20) (by decide)
    (by rw [hDm20]; exact hLay19.1) hPc20' rfl (by rw [hV20S0]; decide) (by decide) hBioCtrl
  rw [hV20T0] at hM20
  obtain ⟨v21, b21, hStep20, hPc21, hReg21, hDm21, hB21Wq0, hB21Rst, hB21Taint, _, _⟩ :=
    step_bioWrite_ex (bus := b19) (bio := bio19) hBioCtrl hAlCtrl hM20
  have hPc21' : v21.mach.pc = pc64 (vexStage1Pc 21) := by
    rw [hPc21]; exact congrArg pc64 (by decide)
  have hB21Wq : b21.wq =
      [(b19.next, .write { addr := HW_BIO_SFR_CTRL, data := 0xFF#32, strb := 0xF#4 })] :=
    by rw [hB21Wq0, hWq19]; rfl
  have hB21TaintF : b21.cfgTainted = false := hB21Taint.trans hTaint19
  let bioEn := applyHostAction bio19 (.setCoreCtrl 0xF#4 0#4)
  let bEn : AmbaBusState := { b21 with wq := b21.wq.eraseIdx 0, restartActive := 0xF#4 }
  have hStepCFF : FiveCoreStep env (v21, b21, bio19) (v21, bEn, bioEn) := by
    have hPos : 0 < b21.wq.length := by rw [hB21Wq]; simp
    let idx0 : Fin b21.wq.length := ⟨0, hPos⟩
    have hAt0 : (b21.wq[idx0]).2 =
        BusOp.write { addr := HW_BIO_SFR_CTRL, data := 0xFF#32, strb := 0xF#4 } := by
      change (b21.wq[0]'hPos).2 = _; simp [hB21Wq]
    have hMod : isModeledBusOp (b21.wq[idx0]).2 = true := by rw [hAt0]; decide
    have hTEq : (b21.cfgTainted || !isModeledBusOp (b21.wq[idx0]).2) = b21.cfgTainted := by
      rw [hMod]; simp
    have hCm : AmbaBusStep (b21, bio19) .tau (bEn, bioEn) := by
      have h := AmbaBusStep.commitOp b21 bio19 bioEn idx0 b21.imemLatch 0xF#4
        (canCommit_head b21.wq hPos) (by
          unfold CommitOpSem; rw [hAt0]
          have hDec : decodeBioWriteAddr HW_BIO_SFR_CTRL 0xFF#32 =
              some (.setCoreCtrl 0xF#4 0xF#4) := rfl
          simp [hB21TaintF, hAlCtrl, hDec, hB21Rst, hRst19, bioEn])
      rw [hTEq] at h
      exact h
    exact .busTau hCm
  let bRdy : AmbaBusState := { bEn with restartActive := 0#4 }
  let bioRdy := applyHostAction bioEn (.setCoreCtrl (packCoreEn bioEn.coreEnabled) 0xF#4)
  have hStepFinRst : FiveCoreStep env (v21, bEn, bioEn) (v21, bRdy, bioRdy) :=
    .busTau (.finishRestart bEn bioEn (show (0xF#4 : BitVec 4) ≠ 0#4 from by decide))
  have hBioRdyState : BioLoadedReadyState bioRdy :=
    bioLoadedReadyState_finishRestart
      (bioLoadedReadyState_of_disabled_ctrlFF hF19 (imemsLoaded_of_coresLoadedBefore4 hLd4))
  obtain ⟨evsReady, evsDone, hActR, hActD, hEv1, hWr0, hEv0, hFif0⟩ :=
    hProg.pipeline_runs bioRdy hBioRdyState
  let bio2 := runTrace bioRdy evsReady
  have hTraceR : FiveCoreSteps env (v21, bRdy, bioRdy) (v21, bRdy, bio2) :=
    fiveCoreSteps_of_bioTrace rfl evsReady bioRdy hActR
  let bSnR : AmbaBusState := { bRdy with pclkSnap := snapOfBio bio2 }
  have hStepSnR : FiveCoreStep env (v21, bRdy, bio2) (v21, bSnR, bio2) :=
    .busTau (.refreshPclkSnap bRdy bio2 (snapOfBio bio2) (Or.inr (snapOfBio_rel bio2)))
  -- `ready_poll` exit: PC 21..23
  let evR := hostReadEvents bio2
  have hDm21Eq : v21.mach.data.dmem = v19.mach.data.dmem := hDm21.trans hDm20
  have hM21 := stage1Step_mmio_lw (env := overrideBioRead env evR) (st := v21) (i := 21) (by decide)
    (by rw [hDm21Eq]; exact hLay19.1) hPc21' rfl (by rw [hReg21, hV20S0]; decide) hAlEv hBioEv
  rw [overrideBioRead_bio32 env evR v21.tick hBioEv] at hM21
  have hBusRd21 : AmbaBusStep (bSnR, bio2)
      (.load HW_BIO_SFR_EVENT_STATUS 32 evR true) (bSnR, bio2) := by
    refine .load _ _ _ _ _ _ _ _ hBioEv ?_
    have hDec : decodeBioRead HW_BIO_SFR_EVENT_STATUS = .eventStatus := rfl
    have hAl : (HW_BIO_SFR_EVENT_STATUS &&& 3#32) = 0#32 := by decide
    simp [LoadBioSem, hAl, hDec, bSnR, snapOfBio, evR]
  obtain ⟨v22, hStep21, hPc22, hReg22, hDm22⟩ := step_bioRead_ex hBioEv hM21 hBusRd21
  have hPc22' : v22.mach.pc = pc64 (vexStage1Pc 22) := by
    rw [hPc22]; exact congrArg pc64 (by decide)
  obtain ⟨v23, hStep22, hPc23, hReg23, hDm23⟩ := step_noMmio_ex (bus := bSnR) (bio := bio2)
    (stage1Step_andi (i := 22) (by decide) hPc22' rfl)
  have hPc23' : v23.mach.pc = pc64 (vexStage1Pc 23) := by
    rw [hPc23]; exact congrArg pc64 (by decide)
  have hV23Ne0 : v23.mach.data.regs.get .t0 ≠ 0#32 := by
    rw [hReg23, regFile_get_set_same _ (by decide), hReg22, regFile_get_set_same _ (by decide)]
    exact (bv32_and2_ne_zero_iff evR).mpr
      ((hostReadEvents_getLsbD_lt24 bio2 (by decide)).trans hEv1)
  have hP23t : vexStage1Pc 23 + (-8 : Int64).toBitVec.setWidth 32 = vexStage1Pc 21 := by decide
  have hP23f : vexStage1Pc 23 + 4#32 = vexStage1Pc 24 := by decide
  have hM23 := stage1Step_br (env := env) (st := v23) (i := 23) (by decide) .beq hPc23' rfl
    (fun _ => by rw [hP23t]; decide)
  have hCond23 : BrKind.beq.eval (v23.mach.data.regs.get .t0) (v23.mach.data.regs.get .x0) =
      false := by rw [regFile_get_x0]; exact beq_false_of_ne hV23Ne0
  simp only [hCond23, Bool.false_eq_true, ↓reduceIte, hP23f] at hM23
  obtain ⟨v24, hStep23, hPc24, hReg24, hDm24⟩ := step_noMmio_ex (bus := bSnR) (bio := bio2) hM23
  -- Seed load & push: PC 24..27 + commit `SFR_TXF0 := x`
  obtain ⟨v25, hStep24, hPc25, hReg25, hDm25⟩ := step_noMmio_ex (bus := bSnR) (bio := bio2)
    (stage1Step_lui (i := 24) (by decide) hPc24 rfl)
  have hPc25' : v25.mach.pc = pc64 (vexStage1Pc 25) := by
    rw [hPc25]; exact congrArg pc64 (by decide)
  have hV25S1 : v25.mach.data.regs.get .s1 = FIVE_CORE_RESULT_BASE := by
    rw [hReg25, regFile_get_set_same _ (by decide)]; decide
  obtain ⟨v25b, hStep25, hPc26, hReg25b, hDm25b⟩ := step_noMmio_ex (bus := bSnR) (bio := bio2)
    (stage1Step_lui (i := 25) (by decide) hPc25' rfl)
  have hPc26' : v25b.mach.pc = pc64 (vexStage1Pc 26) := by
    rw [hPc26]; exact congrArg pc64 (by decide)
  have hV25bT1 : v25b.mach.data.regs.get .t1 = BOOT1_START := by
    rw [hReg25b, regFile_get_set_same _ (by decide)]; decide
  have hDm25bEq : v25b.mach.data.dmem = v19.mach.data.dmem :=
    hDm25b.trans (hDm25.trans (hDm24.trans (hDm23.trans (hDm22.trans hDm21Eq))))
  obtain ⟨v26, hStep26, hPc27, hReg26, hDm26⟩ := step_noMmio_ex (bus := bSnR) (bio := bio2)
    (stage1Step_mem_lw (i := 26) (by decide) (addr := FIVE_CORE_SEED_ADDR) hPc26' rfl
      (by rw [hV25bT1]; decide) (by decide) (by rw [hDm25bEq]; exact hLay19.2.2.1))
  have hPc27' : v26.mach.pc = pc64 (vexStage1Pc 27) := by
    rw [hPc27]; exact congrArg pc64 (by decide)
  have hV26S0 : v26.mach.data.regs.get .s0 = HW_BIO_BDMA_BASE := by
    rw [hReg26, regFile_get_set_of_ne _ (by decide), hReg25b, regFile_get_set_of_ne _ (by decide),
        hReg25, regFile_get_set_of_ne _ (by decide), hReg24, hReg23,
        regFile_get_set_of_ne _ (by decide), hReg22, regFile_get_set_of_ne _ (by decide),
        hReg21, hV20S0]
  have hV26S1 : v26.mach.data.regs.get .s1 = FIVE_CORE_RESULT_BASE := by
    rw [hReg26, regFile_get_set_of_ne _ (by decide), hReg25b, regFile_get_set_of_ne _ (by decide),
        hV25S1]
  have hV26T0 : v26.mach.data.regs.get .t0 = x := by
    rw [hReg26, regFile_get_set_same _ (by decide)]
  have hDm26Eq : v26.mach.data.dmem = v19.mach.data.dmem := hDm26.trans hDm25bEq
  have hM27 := stage1Step_mmio_sw (env := env) (st := v26) (i := 27) (by decide)
    (by rw [hDm26Eq]; exact hLay19.1) hPc27' rfl (by rw [hV26S0]; decide) (by decide) hBioTxf
  rw [hV26T0] at hM27
  obtain ⟨v27, b27, hStep27, hPc28, hReg27, hDm27, hB27Wq0, hB27Rst, hB27Taint, _, _⟩ :=
    step_bioWrite_ex (bus := bSnR) (bio := bio2) hBioTxf hAlTxf hM27
  have hPc28' : v27.mach.pc = pc64 (vexStage1Pc 28) := by
    rw [hPc28]; exact congrArg pc64 (by decide)
  have hBSnRWq : bSnR.wq = [] := by dsimp only [bSnR, bRdy, bEn]; rw [hB21Wq]; rfl
  have hB27Wq : b27.wq =
      [(bSnR.next, .write { addr := HW_BIO_SFR_TXF0, data := x, strb := 0xF#4 })] :=
    by rw [hB27Wq0, hBSnRWq]; rfl
  have hB27TaintF : b27.cfgTainted = false := hB27Taint.trans hB21TaintF
  let bio3 := applyHostAction bio2 (.pushFifo ⟨0, by decide⟩ x)
  let b28 : AmbaBusState := { b27 with wq := b27.wq.eraseIdx 0 }
  have hStepCTx : FiveCoreStep env (v27, b27, bio2) (v27, b28, bio3) := by
    have hPos : 0 < b27.wq.length := by rw [hB27Wq]; simp
    let idx0 : Fin b27.wq.length := ⟨0, hPos⟩
    have hAt0 : (b27.wq[idx0]).2 =
        BusOp.write { addr := HW_BIO_SFR_TXF0, data := x, strb := 0xF#4 } := by
      change (b27.wq[0]'hPos).2 = _; simp [hB27Wq]
    have hDec : decodeBioWriteAddr HW_BIO_SFR_TXF0 x = some (.pushFifo ⟨0, by decide⟩ x) := rfl
    have hMod : isModeledBusOp (b27.wq[idx0]).2 = true := by
      rw [hAt0]; dsimp only [isModeledBusOp]; simp [hAlTxf, hDec]
    have hTEq : (b27.cfgTainted || !isModeledBusOp (b27.wq[idx0]).2) = b27.cfgTainted := by
      rw [hMod]; simp
    have hCntLe : b27.wq.countP (isWriteToFifoId ⟨0, by decide⟩) ≤ 1 :=
      Nat.le_trans List.countP_le_length (by rw [hB27Wq]; simp)
    have hCm : AmbaBusStep (b27, bio2) .tau (b28, bio3) := by
      have h := AmbaBusStep.commitOp b27 bio2 bio3 idx0 b27.imemLatch b27.restartActive
        (canCommit_head b27.wq hPos) (by
          unfold CommitOpSem; rw [hAt0]
          have hRst0' : b27.restartActive.getLsbD 0 = false := by
            rw [hB27Rst]; dsimp only [bSnR, bRdy]; rfl
          have hWr2 : (bio2.shared.fifos.get ⟨0, by decide⟩).writable = true := hWr0
          simp only [hB27TaintF, Bool.false_eq_true, hAlTxf, hDec, hRst0', hWr2, hCntLe,
            and_self, ↓reduceIte, bio3])
      rw [hTEq] at h
      exact h
    exact .busTau hCm
  -- Phase 4: `evsDone`, `refreshPclkSnap`, `done_poll`, `LW RXF0`, `SW RESULT`, park at `DONE`
  let bio4 := runTrace bio3 evsDone
  have hB28Rst : b28.restartActive = 0#4 := hB27Rst
  have hTraceD : FiveCoreSteps env (v27, b28, bio3) (v27, b28, bio4) :=
    fiveCoreSteps_of_bioTrace hB28Rst evsDone bio3 hActD
  let bSnD : AmbaBusState := { b28 with pclkSnap := snapOfBio bio4 }
  have hStepSnD : FiveCoreStep env (v27, b28, bio4) (v27, bSnD, bio4) :=
    .busTau (.refreshPclkSnap b28 bio4 (snapOfBio bio4) (Or.inr (snapOfBio_rel bio4)))
  let evD := hostReadEvents bio4
  have hDm27Eq : v27.mach.data.dmem = v19.mach.data.dmem := hDm27.trans hDm26Eq
  have hM28 := stage1Step_mmio_lw (env := overrideBioRead env evD) (st := v27) (i := 28) (by decide)
    (by rw [hDm27Eq]; exact hLay19.1) hPc28' rfl (by rw [hReg27, hV26S0]; decide) hAlEv hBioEv
  rw [overrideBioRead_bio32 env evD v27.tick hBioEv] at hM28
  have hBusRd28 : AmbaBusStep (bSnD, bio4)
      (.load HW_BIO_SFR_EVENT_STATUS 32 evD true) (bSnD, bio4) := by
    refine .load _ _ _ _ _ _ _ _ hBioEv ?_
    have hDec : decodeBioRead HW_BIO_SFR_EVENT_STATUS = .eventStatus := rfl
    have hAl : (HW_BIO_SFR_EVENT_STATUS &&& 3#32) = 0#32 := by decide
    simp [LoadBioSem, hAl, hDec, bSnD, snapOfBio, evD]
  obtain ⟨v28, hStep28, hPc29, hReg28, hDm28⟩ := step_bioRead_ex hBioEv hM28 hBusRd28
  have hPc29' : v28.mach.pc = pc64 (vexStage1Pc 29) := by
    rw [hPc29]; exact congrArg pc64 (by decide)
  obtain ⟨v29, hStep29, hPc30, hReg29, hDm29⟩ := step_noMmio_ex (bus := bSnD) (bio := bio4)
    (stage1Step_andi (i := 29) (by decide) hPc29' rfl)
  have hPc30' : v29.mach.pc = pc64 (vexStage1Pc 30) := by
    rw [hPc30]; exact congrArg pc64 (by decide)
  have hV29Ne0 : v29.mach.data.regs.get .t0 ≠ 0#32 := by
    rw [hReg29, regFile_get_set_same _ (by decide), hReg28, regFile_get_set_same _ (by decide)]
    exact (bv32_and1_ne_zero_iff evD).mpr
      ((hostReadEvents_getLsbD_lt24 bio4 (by decide)).trans hEv0)
  have hP30t : vexStage1Pc 30 + (-8 : Int64).toBitVec.setWidth 32 = vexStage1Pc 28 := by decide
  have hP30f : vexStage1Pc 30 + 4#32 = vexStage1Pc 31 := by decide
  have hM30 := stage1Step_br (env := env) (st := v29) (i := 30) (by decide) .beq hPc30' rfl
    (fun _ => by rw [hP30t]; decide)
  have hCond30 : BrKind.beq.eval (v29.mach.data.regs.get .t0) (v29.mach.data.regs.get .x0) =
      false := by rw [regFile_get_x0]; exact beq_false_of_ne hV29Ne0
  simp only [hCond30, Bool.false_eq_true, ↓reduceIte, hP30f] at hM30
  obtain ⟨v30, hStep30, hPc31, hReg30, hDm30⟩ := step_noMmio_ex (bus := bSnD) (bio := bio4) hM30
  have hV30S0 : v30.mach.data.regs.get .s0 = HW_BIO_BDMA_BASE := by
    rw [hReg30, hReg29, regFile_get_set_of_ne _ (by decide), hReg28,
        regFile_get_set_of_ne _ (by decide), hReg27, hV26S0]
  have hV30S1 : v30.mach.data.regs.get .s1 = FIVE_CORE_RESULT_BASE := by
    rw [hReg30, hReg29, regFile_get_set_of_ne _ (by decide), hReg28,
        regFile_get_set_of_ne _ (by decide), hReg27, hV26S1]
  have hDm30Eq : v30.mach.data.dmem = v19.mach.data.dmem :=
    hDm30.trans (hDm29.trans (hDm28.trans hDm27Eq))
  let res := fiveCoreSpec x
  have hM31 := stage1Step_mmio_lw (env := overrideBioRead env res) (st := v30) (i := 31) (by decide)
    (by rw [hDm30Eq]; exact hLay19.1) hPc31 rfl (by rw [hV30S0]; decide) hAlRxf hBioRxf
  rw [overrideBioRead_bio32 env res v30.tick hBioRxf] at hM31
  let b31 : AmbaBusState :=
    { bSnD with wq := bSnD.wq ++ [(bSnD.next, .fifoPop ⟨0, by decide⟩)], next := bSnD.next + 1 }
  have hBusRd31 : AmbaBusStep (bSnD, bio4) (.load HW_BIO_SFR_RXF0 32 res true) (b31, bio4) := by
    refine .load _ _ _ _ _ _ _ _ hBioRxf ?_
    have hDec : decodeBioRead HW_BIO_SFR_RXF0 = .rxf ⟨0, by decide⟩ := rfl
    have hAl : (HW_BIO_SFR_RXF0 &&& 3#32) = 0#32 := by decide
    have hTSnD : bSnD.cfgTainted = false := hB27TaintF
    simp only [LoadBioSem, hTSnD, Bool.false_eq_true, hAl, hDec, and_self, ↓reduceIte]
    refine ⟨trivial, by simp [b31, hTSnD], trivial, fun _ => ?_⟩
    change res = (bio4.shared.fifos.get ⟨0, by decide⟩).peek
    unfold BioFifo.peek; rw [hFif0]
  obtain ⟨v31, hStep31, hPc32, hReg31, hDm31⟩ := step_bioRead_ex hBioRxf hM31 hBusRd31
  have hPc32' : v31.mach.pc = pc64 (vexStage1Pc 32) := by
    rw [hPc32]; exact congrArg pc64 (by decide)
  have hV31A0 : v31.mach.data.regs.get .a0 = res := by
    rw [hReg31, regFile_get_set_same _ (by decide)]
  have hV31S1 : v31.mach.data.regs.get .s1 = FIVE_CORE_RESULT_BASE := by
    rw [hReg31, regFile_get_set_of_ne _ (by decide), hV30S1]
  have hDm31Eq : v31.mach.data.dmem = v19.mach.data.dmem := hDm31.trans hDm30Eq
  rcases hLay19.2.2.2 with ⟨r0, hR0⟩
  have hM32 := stage1Step_mem_sw (env := env) (st := v31) (i := 32) (by decide)
    (addr := FIVE_CORE_RESULT_ADDR) hPc32' rfl (by rw [hV31S1]; decide) (by decide)
    (by rw [hDm31Eq]; exact hR0)
  rw [hV31A0] at hM32
  obtain ⟨v32, hStep32, hPc33, hReg32, hDm32⟩ := step_noMmio_ex (bus := b31) (bio := bio4) hM32
  have ⟨hLay32, hRes32⟩ := fiveCoreMemLayout_store_result (v := res) hLay19
  refine ⟨(v32, b31, bio4),
    .step hStep19 (.step hStep20 (.step hStepCFF (.step hStepFinRst
      (hTraceR.trans (.step hStepSnR (.step hStep21 (.step hStep22 (.step hStep23
        (.step hStep24 (.step hStep25 (.step hStep26 (.step hStep27 (.step hStepCTx
          (hTraceD.trans (.step hStepSnD (.step hStep28 (.step hStep29 (.step hStep30
            (.step hStep31 (.step hStep32 (.refl _))))))))))))))))))))),
    by rw [hPc33]; exact congrArg pc64 (by decide),
    by rw [hReg32, hV31A0],
    by rw [hDm32, hDm31Eq]; exact hRes32,
    by rw [hDm32, hDm31Eq]; exact hLay32⟩

/-- **Constructive Reachability Witness (`fiveCore_vexStage1_reaches_done`):**
Given a `BioProgressWitness x` (supplied by Wave 2A), constructively exhibits a concrete
`FiveCoreSteps` execution from `VEX_STAGE1_ENTRY_PC` to `VEX_DONE_PC` for **ANY** `x : BitVec 32`,
**ANY** arbitrary power-on BIO RAM `initRams` (handling both `init == target` and `init ≠ target`),
**ANY** arbitrary unreset `imemLatch`, and **ANY** arbitrary unreset `pclkSnap`! -/
public theorem fiveCore_vexStage1_reaches_done {env : MmioEnv 32}
    {initRams : Vec4 Imem} {x : BitVec 32} {fc0 : FiveCoreState}
    (hInit : FiveCoreStage1Init initRams x fc0)
    (hPc0 : fc0.1.mach.pc = pc64 VEX_STAGE1_ENTRY_PC)
    (hProg : BioProgressWitness x) :
    ∃ fc : FiveCoreState,
      FiveCoreSteps env fc0 fc ∧
      fc.1.mach.pc = pc64 VEX_DONE_PC ∧
      fc.1.mach.data.regs.get .a0 = fiveCoreSpec x ∧
      memLoadU32 fc.1.mach.data.dmem FIVE_CORE_RESULT_ADDR (fiveCoreSpec x) ∧
      FiveCoreMemLayout fc.1.mach.data.dmem x := by
  rcases fc0 with ⟨vex0, bus0, bio0⟩
  rcases hInit with ⟨_, hLayout, hBusInit, hBio0⟩
  rcases (AmbaBusState.Init.iff bus0).mp hBusInit with ⟨hWq0, _, hRst0, hTaint0⟩
  obtain ⟨v7, b4, bio1, hRun7, hPc7, hDm7, hS0_7, hA1_7, hWq4, hRst4, hTaint4, hF1⟩ :=
    reaches_phase1_to_core0 hLayout hPc0 hWq0 hRst0 hTaint0 hBio0
  obtain ⟨v10, b10, bio10, hC0, hPc10, hDm10, hS0_10, hA1_10, hWq10, hRst10,
      hTaint10, hF10, hLd1⟩ :=
    load_core_call_reaches (env := env) ⟨0, by decide⟩ (by rw [hDm7]; exact hLayout) hPc7
      hS0_7 hA1_7 hWq4 hRst4 hTaint4 hF1 (fun _ h0 => absurd h0 (Nat.not_lt_zero _))
  obtain ⟨v13, b13, bio13, hC1, hPc13, hDm13, hS0_13, hA1_13, hWq13, hRst13,
      hTaint13, hF13, hLd2⟩ :=
    load_core_call_reaches (env := env) ⟨1, by decide⟩ (by rw [hDm10, hDm7]; exact hLayout) hPc10
      hS0_10 (hA1_10.trans core_rodata_next.1) hWq10 hRst10 hTaint10 hF10 hLd1
  obtain ⟨v16, b16, bio16, hC2, hPc16, hDm16, hS0_16, hA1_16, hWq16, hRst16,
      hTaint16, hF16, hLd3⟩ :=
    load_core_call_reaches (env := env) ⟨2, by decide⟩
      (by rw [hDm13, hDm10, hDm7]; exact hLayout) hPc13
      hS0_13 (hA1_13.trans core_rodata_next.2.1) hWq13 hRst13 hTaint13 hF13 hLd2
  obtain ⟨v19, b19, bio19, hC3, hPc19, hDm19, hS0_19, _, hWq19, hRst19, hTaint19, hF19, hLd4⟩ :=
    load_core_call_reaches (env := env) ⟨3, by decide⟩
      (by rw [hDm16, hDm13, hDm10, hDm7]; exact hLayout) hPc16
      hS0_16 (hA1_16.trans core_rodata_next.2.2) hWq16 hRst16 hTaint16 hF16 hLd3
  have hDm19Eq : v19.mach.data.dmem = vex0.mach.data.dmem :=
    hDm19.trans (hDm16.trans (hDm13.trans (hDm10.trans hDm7)))
  obtain ⟨fc, hEnd, hDonePc, hA0, hRes, hLay⟩ :=
    reaches_phase34_to_done (by rw [hDm19Eq]; exact hLayout) hPc19 hS0_19 hWq19 hRst19 hTaint19
      hF19 hLd4 hProg
  exact ⟨fc, hRun7.trans (hC0.trans (hC1.trans (hC2.trans (hC3.trans hEnd)))),
    hDonePc, hA0, hRes, hLay⟩


/-! ## 5. M0 Hardware Pin Bridge (`fiveCore_vexStage1_m0_pins_bridge`) -/

/-- Exact count of the `29` physical BIO M0 addresses touched by `vexStage1Bytes`. -/
public theorem vexStage1BioM0Addrs_length : vexStage1BioM0Addrs.length = 29 := by decide

/-- Every physical BIO M0 address touched by `vexStage1Bytes` (`4` main-bank SFRs + all `25`
BIO IMEM words, and in fact every word across all `4` BIO IMEM pages) lies in `IsBioM0Addr`
and `InM0Addr`, is 4-byte aligned, and satisfies `ValidRiscvWriteLane _ 0xF#4`. -/
public theorem vexStage1BioM0Addrs_valid :
    (∀ a ∈ vexStage1BioM0Addrs,
      IsBioM0Addr a ∧ InM0Addr a ∧ (a &&& 3#32) = 0#32 ∧ ValidRiscvWriteLane a 0xF#4) ∧
    (∀ (cid : CoreId) (word : BitVec 10),
      IsBioM0Addr (imemWordAddr cid word) ∧ InM0Addr (imemWordAddr cid word) ∧
      (imemWordAddr cid word &&& 3#32) = 0#32 ∧
      ValidRiscvWriteLane (imemWordAddr cid word) 0xF#4) := by
  have hList : vexStage1BioM0Addrs.all
      (fun a => isBioM0AddrB a && ((a &&& 3#32) == 0#32)) = true := by decide
  refine ⟨fun a ha => ?_, fun cid word => ?_⟩
  · have hB := List.all_eq_true.mp hList a ha
    simp only [Bool.and_eq_true, beq_iff_eq] at hB
    have hBio := (isBioM0AddrB_eq_true a).mp hB.1
    exact ⟨hBio, (bioM0Addr_in_m0 a hBio).2, hB.2,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hB.2⟩)))))⟩
  · have hP := imemWordAddr_props cid word
    exact ⟨hP.1, (bioM0Addr_in_m0 _ hP.1).2, hP.2.1,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hP.2.1⟩)))))⟩

/-- **M0 Hardware Fabric Round-Trip Bridge (`fiveCore_vexStage1_m0_fabric_bridge`):**
Directly connects EVERY physical BIO M0 address touched by `vexStage1Bytes` (`29` addresses:
`4` main-bank SFRs + all `25` BIO IMEM words) to `MmioFabricBridge`'s 9-cycle `qAxiCrossbar` +
`adapter0` AXI4-Lite M0 write & read round-trips (`mAw`/`mW`/`mBready`/`mAr`/`mRready` +
`ExtSocPeriphsState.m0Log`). Passes `audit_axioms --strict-std3` with `bad = 0`. -/
public theorem fiveCore_vexStage1_m0_fabric_bridge
    (a : BitVec 32) (ha : a ∈ vexStage1BioM0Addrs) :
    (IsBioM0Addr a ∧ InM0Addr a ∧ (a &&& 3#32) = 0#32 ∧ ValidRiscvWriteLane a 0xF#4) ∧
    (∀ (wr0 : CrossbarWrState.qtype.interp) (ad0 : AdapterWrState.qtype.interp)
       (ext0 : ExtSocPeriphsState) (sAw : AxiSlaveAddrChan.qtype.interp)
       (sW : AxiWChan.qtype.interp) (p1 p2 : AxiMasterWrIn.qtype.interp),
      qget(sAw.addr) = a →
      CrossbarWrM2IdleInv wr0 → AdapterWrIdleInv ad0 → ExtPeriphsDrained ext0 →
      qget(sAw.valid) = 1#1 → qget(sAw.len) = 0#8 →
      qget(sW.valid) = 1#1 → qget(sW.payload.last) = 1#1 →
      qget(sW.payload.strb) = 0xF#4 →
      qget(p1.bvalid) = 0#1 → qget(p2.bvalid) = 0#1 →
      let sAwI : AxiSlaveAddrChan.qtype.interp := qupd(sAw with valid := 0#1)
      let sWI  : AxiWChan.qtype.interp := qupd(sW with valid := 0#1)
      let c0 := stepM0WrSys p1 p2 sAw sW (wr0, ad0, ext0)
      let c1 := stepM0WrSys p1 p2 sAw sW c0.1; let c2 := stepM0WrSys p1 p2 sAw sW c1.1
      let c3 := stepM0WrSys p1 p2 sAw sW c2.1; let c4 := stepM0WrSys p1 p2 sAwI sWI c3.1
      let c5 := stepM0WrSys p1 p2 sAwI sWI c4.1; let c6 := stepM0WrSys p1 p2 sAwI sWI c5.1
      let c7 := stepM0WrSys p1 p2 sAwI sWI c6.1; let c8 := stepM0WrSys p1 p2 sAwI sWI c7.1
      qget(c3.1.2.1 .mAw.valid) = 1#1 ∧ qget(c3.1.2.1 .mAw.addr) = a ∧
      qget(c4.1.2.1 .mW.valid) = 1#1 ∧ qget(c4.1.2.1 .mW.data) = qget(sW.payload.data) ∧
      qget(c4.1.2.1 .mW.strb) = 0xF#4 ∧ qget(c5.1.2.1 .mBready) = 1#1 ∧
      c8.1.2.2.m0Log = MmioEvent.write a qget(sW.payload.data) 32 :: ext0.m0Log ∧
      ExtPeriphsDrained c8.1.2.2) ∧
    (∀ (rd0 : CrossbarRdState.qtype.interp) (ad0 : AdapterRdState.qtype.interp)
       (ext0 : ExtSocPeriphsState) (sAr : AxiSlaveAddrChan.qtype.interp)
       (p1 p2 : AxiMasterRdIn.qtype.interp),
      qget(sAr.addr) = a →
      CrossbarRdM2IdleInv rd0 → AdapterRdIdleInv ad0 → ExtPeriphsDrained ext0 →
      qget(sAr.valid) = 1#1 → qget(sAr.len) = 0#8 →
      qget(p1.rvalid) = 0#1 → qget(p2.rvalid) = 0#1 →
      let sI : AxiSlaveAddrChan.qtype.interp := qupd(sAr with valid := 0#1)
      let c0 := stepM0RdSys p1 p2 sAr (rd0, ad0, ext0)
      let c1 := stepM0RdSys p1 p2 sAr c0.1; let c2 := stepM0RdSys p1 p2 sAr c1.1
      let c3 := stepM0RdSys p1 p2 sAr c2.1; let c4 := stepM0RdSys p1 p2 sI  c3.1
      let c5 := stepM0RdSys p1 p2 sI  c4.1; let c6 := stepM0RdSys p1 p2 sI  c5.1
      let c7 := stepM0RdSys p1 p2 sI  c6.1; let c8 := stepM0RdSys p1 p2 sI  c7.1
      let rv := ext0.readResp ext0.regs a
      qget(c3.1.2.1 .mAr.valid) = 1#1 ∧ qget(c3.1.2.1 .mAr.addr) = a ∧
      qget(c5.1.2.1 .mRready) = 1#1 ∧ qget(c8.2 .sR.data) = rv ∧
      c8.1.2.2.m0Log = MmioEvent.read a rv 32 :: ext0.m0Log ∧ c8.1.2.2.rValid = 0#1) := by
  have hProps := vexStage1BioM0Addrs_valid.1 a ha
  refine ⟨hProps, ?_, ?_⟩
  · intro wr0 ad0 ext0 sAw sW p1 p2 hAddr hCb hAd hExt hAwV hLen hWV hWL hStrb hP1 hP2
    have hM0 : InM0Addr qget(sAw.addr) := by rw [hAddr]; exact hProps.2.1
    have hRt := qAxiCrossbar_m0_axilite_write_roundtrip wr0 ad0 ext0 sAw sW p1 p2
      hCb hAd hExt hAwV hLen hM0 hWV hWL hP1 hP2
    dsimp only at hRt ⊢
    obtain ⟨_, _, hAwV3, hAwA3, _, hWV4, hWD4, hWS4, _, hBr5, _, _, _, _, _,
      hAwP8, hWP8, hBV8, hRV8, hLog8, _, _, _⟩ := hRt
    rw [hAddr] at hAwA3 hLog8
    rw [hStrb, m0WriteEvent_full] at hLog8
    exact ⟨hAwV3, hAwA3, hWV4, hWD4, hWS4.trans hStrb, hBr5, hLog8, hAwP8, hWP8, hBV8, hRV8⟩
  · intro rd0 ad0 ext0 sAr p1 p2 hAddr hCb hAd hExt hVal hLen hP1 hP2
    have hM0 : InM0Addr qget(sAr.addr) := by rw [hAddr]; exact hProps.2.1
    have hRt := qAxiCrossbar_m0_axilite_read_roundtrip rd0 ad0 ext0 sAr p1 p2
      hCb hAd hExt hVal hLen hM0 hP1 hP2
    dsimp only at hRt ⊢
    obtain ⟨_, hArV3, hArA3, _, hRr5, _, _, _, hSD8, _, _, _, _, hRV8, hLog8, _, _, _⟩ := hRt
    rw [hAddr] at hArA3 hSD8 hLog8
    exact ⟨hArV3, hArA3, hRr5, hSD8, hLog8, hRV8⟩

/-- Public 9-cycle M0 AXI4-Lite read round-trip → physical `p_axi_*` pin handshake,
`M0LogBackedByPins` extension, and `rValid = 0#1` (direct public companion to
`SocStepView.m0_write_roundtrip_to_pins_and_log`, built from
`MmioFabricBridge.qAxiCrossbar_m0_axilite_read_roundtrip`). -/
public theorem fiveCore_m0_read_roundtrip_to_pins_and_log
    (inps : Nat → Baochip1xSiliconWrapIn.interp) (outs : Nat → BitVec 2319)
    (rd0 : CrossbarRdState.qtype.interp) (ad0 : AdapterRdState.qtype.interp)
    (ext0 : ExtSocPeriphsState) (sAr : AxiSlaveAddrChan.qtype.interp)
    (p1 p2 : AxiMasterRdIn.qtype.interp) (t : Nat)
    (hCb : CrossbarRdM2IdleInv rd0) (hAd : AdapterRdIdleInv ad0) (hExt : ExtPeriphsDrained ext0)
    (hVal : qget(sAr.valid) = 1#1) (hLen : qget(sAr.len) = 0#8) (hM0 : InM0Addr qget(sAr.addr))
    (hP1 : qget(p1.rvalid) = 0#1) (hP2 : qget(p2.rvalid) = 0#1)
    (hBack0 : M0LogBackedByPins inps outs 0 t ext0.m0Log) :
    let sI : AxiSlaveAddrChan.qtype.interp := qupd(sAr with valid := 0#1)
    let c0 := stepM0RdSys p1 p2 sAr (rd0, ad0, ext0)
    let c1 := stepM0RdSys p1 p2 sAr c0.1; let c2 := stepM0RdSys p1 p2 sAr c1.1
    let c3 := stepM0RdSys p1 p2 sAr c2.1; let c4 := stepM0RdSys p1 p2 sI  c3.1
    let c5 := stepM0RdSys p1 p2 sI  c4.1; let c6 := stepM0RdSys p1 p2 sI  c5.1
    let c7 := stepM0RdSys p1 p2 sI  c6.1; let c8 := stepM0RdSys p1 p2 sI  c7.1
    let rv := ext0.readResp ext0.regs qget(sAr.addr)
    (MMode.siliconOutPAxiAr (outs (t + 4)) = projSiliconAxiLiteAddr qget(c3.1.2.1 .mAr) ∧
     qget((inps (t + 4)) .func.pAxiRsp.arready) = qget((c3.1.2.2.pAxiRsp) .arready) ∧
     MMode.siliconOutPAxiRready (outs (t + 6)) = qget(c5.1.2.1 .mRready) ∧
     qget((inps (t + 6)) .func.pAxiRsp.r) = qget((c5.1.2.2.pAxiRsp) .r)) →
    MMode.pAxiReadHandshakeAt inps outs (t + 4) (t + 6) qget(sAr.addr) rv 0#2 ∧
    M0LogBackedByPins inps outs 0 (t + 9) c8.1.2.2.m0Log ∧ c8.1.2.2.rValid = 0#1 := by
  have hRt := qAxiCrossbar_m0_axilite_read_roundtrip rd0 ad0 ext0 sAr p1 p2
    hCb hAd hExt hVal hLen hM0 hP1 hP2
  dsimp only at hRt ⊢
  let sI : AxiSlaveAddrChan.qtype.interp := qupd(sAr with valid := 0#1)
  generalize stepM0RdSys p1 p2 sAr (rd0, ad0, ext0) = k0 at hRt ⊢
  generalize stepM0RdSys p1 p2 sAr k0.1 = k1 at hRt ⊢
  generalize stepM0RdSys p1 p2 sAr k1.1 = k2 at hRt ⊢
  generalize stepM0RdSys p1 p2 sAr k2.1 = k3 at hRt ⊢
  generalize stepM0RdSys p1 p2 sI  k3.1 = k4 at hRt ⊢
  generalize stepM0RdSys p1 p2 sI  k4.1 = k5 at hRt ⊢
  generalize stepM0RdSys p1 p2 sI  k5.1 = k6 at hRt ⊢
  generalize stepM0RdSys p1 p2 sI  k6.1 = k7 at hRt ⊢
  generalize stepM0RdSys p1 p2 sI  k7.1 = k8 at hRt ⊢
  rintro ⟨hP1', hP2', hP3', hP4'⟩
  obtain ⟨_, hArV3, hArA3, hArR3, hRr5, hRV5, hRD5, _, _, _, _, _, _, hRV8, hLog8, _, _, _⟩ := hRt
  have hRdHs : MMode.pAxiReadHandshakeAt inps outs (t + 4) (t + 6) qget(sAr.addr)
      (ext0.readResp ext0.regs qget(sAr.addr)) 0#2 := by
    unfold MMode.pAxiReadHandshakeAt MMode.pAxiArHandshakeAt MMode.pAxiRHandshakeAt
    rw [hP1', hP2', hP3']
    dsimp only [projSiliconAxiLiteAddr, QPath.get, QType.structGetAt] at hArV3 hArA3 ⊢
    exact ⟨by omega, ⟨hArV3, hArR3, hArA3⟩,
      ⟨hRr5, (congrArg (fun r : AxiLiteR.qtype.interp => r.2.2.1) hP4').trans hRV5,
       (congrArg (fun r : AxiLiteR.qtype.interp => r.1) hP4').trans hRD5,
       (congrArg (fun r : AxiLiteR.qtype.interp => r.2.1) hP4').trans rfl⟩⟩
  refine ⟨hRdHs, ?_, hRV8⟩
  rw [hLog8]; dsimp only [M0LogBackedByPins]
  simp only [(inM0AddrBool_eq_true_iff qget(sAr.addr)).mpr hM0, ↓reduceIte]
  exact ⟨t, t + 4, t + 6, ext0.readResp ext0.regs qget(sAr.addr),
    Nat.zero_le t, by omega, by omega, Or.inl ⟨rfl, rfl⟩, hRdHs, hBack0⟩

/-- **M0 Hardware Pin Bridge (`fiveCore_vexStage1_m0_pins_bridge`):**
Connects EVERY physical BIO M0 address touched by `vexStage1Bytes` (`HW_BIO_SFR_CTRL`,
`HW_BIO_SFR_TXF0`, `HW_BIO_SFR_RXF0`, `HW_BIO_SFR_EVENT_STATUS`, and all `25` `imemWordAddr`s)
directly to:
1. `IsBioM0Addr`, `InM0Addr`, 4-byte alignment, and `ValidRiscvWriteLane _ 0xF#4`,
2. Exact 9-cycle `qAxiCrossbar` + `adapter0` M0 AXI4-Lite write round-trips onto silicon
   `p_axi_*` pins (`SocStepView.m0_write_roundtrip_to_pins_and_log`),
3. Exact 9-cycle `qAxiCrossbar` + `adapter0` M0 AXI4-Lite read round-trips onto silicon
   `p_axi_*` pins (`fiveCore_m0_read_roundtrip_to_pins_and_log`),
4. Single-peel `qCramAxiSoc` (`11,548`-FF SoC top) Moore `p_axi_*` pin wiring
   (`SocStepView.qCramAxiSoc_step_view` / `SocPAxiReqMatch`). -/
public theorem fiveCore_vexStage1_m0_pins_bridge
    (a : BitVec 32) (ha : a ∈ vexStage1BioM0Addrs) :
    (IsBioM0Addr a ∧ InM0Addr a ∧ (a &&& 3#32) = 0#32 ∧ ValidRiscvWriteLane a 0xF#4) ∧
    (∀ (inps : Nat → Baochip1xSiliconWrapIn.interp) (outs : Nat → BitVec 2319)
       (wr0 : CrossbarWrState.qtype.interp) (ad0 : AdapterWrState.qtype.interp)
       (ext0 : ExtSocPeriphsState) (sAw : AxiSlaveAddrChan.qtype.interp)
       (sW : AxiWChan.qtype.interp) (p1 p2 : AxiMasterWrIn.qtype.interp)
       (t : Nat) (regs0 : BitVec 32 → BitVec 32),
      qget(sAw.addr) = a →
      CrossbarWrM2IdleInv wr0 → AdapterWrIdleInv ad0 → ExtPeriphsDrained ext0 →
      qget(sAw.valid) = 1#1 → qget(sAw.len) = 0#8 →
      qget(sW.valid) = 1#1 → qget(sW.payload.last) = 1#1 →
      qget(sW.payload.strb) = 0xF#4 →
      qget(p1.bvalid) = 0#1 → qget(p2.bvalid) = 0#1 →
      M0LogBackedByPins inps outs 0 t ext0.m0Log →
      ext0.regs = applyM0LogWrites regs0 ext0.m0Log →
      let sAwI : AxiSlaveAddrChan.qtype.interp := qupd(sAw with valid := 0#1)
      let sWI  : AxiWChan.qtype.interp := qupd(sW with valid := 0#1)
      let c0 := stepM0WrSys p1 p2 sAw sW (wr0, ad0, ext0)
      let c1 := stepM0WrSys p1 p2 sAw sW c0.1; let c2 := stepM0WrSys p1 p2 sAw sW c1.1
      let c3 := stepM0WrSys p1 p2 sAw sW c2.1; let c4 := stepM0WrSys p1 p2 sAwI sWI c3.1
      let c5 := stepM0WrSys p1 p2 sAwI sWI c4.1; let c6 := stepM0WrSys p1 p2 sAwI sWI c5.1
      let c7 := stepM0WrSys p1 p2 sAwI sWI c6.1; let c8 := stepM0WrSys p1 p2 sAwI sWI c7.1
      (MMode.siliconOutPAxiAw (outs (t + 4)) = projSiliconAxiLiteAddr qget(c3.1.2.1 .mAw) ∧
       qget((inps (t + 4)) .func.pAxiRsp.awready) = qget((c3.1.2.2.pAxiRsp) .awready) ∧
       MMode.siliconOutPAxiW (outs (t + 5)) = qget(c4.1.2.1 .mW) ∧
       qget((inps (t + 5)) .func.pAxiRsp.wready) = qget((c4.1.2.2.pAxiRsp) .wready) ∧
       MMode.siliconOutPAxiBready (outs (t + 6)) = qget(c5.1.2.1 .mBready) ∧
       qget((inps (t + 6)) .func.pAxiRsp.b) = qget((c5.1.2.2.pAxiRsp) .b)) →
      MMode.pAxiWriteHandshakeAt inps outs (t + 4) (t + 5) (t + 6)
        a qget(sW.payload.data) 0xF#4 0#2 ∧
      M0LogBackedByPins inps outs 0 (t + 9) c8.1.2.2.m0Log ∧
      c8.1.2.2.regs = applyM0LogWrites regs0 c8.1.2.2.m0Log ∧ ExtPeriphsDrained c8.1.2.2) ∧
    (∀ (inps : Nat → Baochip1xSiliconWrapIn.interp) (outs : Nat → BitVec 2319)
       (rd0 : CrossbarRdState.qtype.interp) (ad0 : AdapterRdState.qtype.interp)
       (ext0 : ExtSocPeriphsState) (sAr : AxiSlaveAddrChan.qtype.interp)
       (p1 p2 : AxiMasterRdIn.qtype.interp) (t : Nat),
      qget(sAr.addr) = a →
      CrossbarRdM2IdleInv rd0 → AdapterRdIdleInv ad0 → ExtPeriphsDrained ext0 →
      qget(sAr.valid) = 1#1 → qget(sAr.len) = 0#8 →
      qget(p1.rvalid) = 0#1 → qget(p2.rvalid) = 0#1 →
      M0LogBackedByPins inps outs 0 t ext0.m0Log →
      let sI : AxiSlaveAddrChan.qtype.interp := qupd(sAr with valid := 0#1)
      let c0 := stepM0RdSys p1 p2 sAr (rd0, ad0, ext0)
      let c1 := stepM0RdSys p1 p2 sAr c0.1; let c2 := stepM0RdSys p1 p2 sAr c1.1
      let c3 := stepM0RdSys p1 p2 sAr c2.1; let c4 := stepM0RdSys p1 p2 sI  c3.1
      let c5 := stepM0RdSys p1 p2 sI  c4.1; let c6 := stepM0RdSys p1 p2 sI  c5.1
      let c7 := stepM0RdSys p1 p2 sI  c6.1; let c8 := stepM0RdSys p1 p2 sI  c7.1
      let rv := ext0.readResp ext0.regs a
      (MMode.siliconOutPAxiAr (outs (t + 4)) = projSiliconAxiLiteAddr qget(c3.1.2.1 .mAr) ∧
       qget((inps (t + 4)) .func.pAxiRsp.arready) = qget((c3.1.2.2.pAxiRsp) .arready) ∧
       MMode.siliconOutPAxiRready (outs (t + 6)) = qget(c5.1.2.1 .mRready) ∧
       qget((inps (t + 6)) .func.pAxiRsp.r) = qget((c5.1.2.2.pAxiRsp) .r)) →
      MMode.pAxiReadHandshakeAt inps outs (t + 4) (t + 6) a rv 0#2 ∧
      M0LogBackedByPins inps outs 0 (t + 9) c8.1.2.2.m0Log ∧ c8.1.2.2.rValid = 0#1) ∧
    (∀ (st : CramAxiSocState.interp) (inp : CramAxiSocIn.interp),
      SocPAxiReqMatch st (qCramAxiSoc.stepFn st inp).2) := by
  have hProps := vexStage1BioM0Addrs_valid.1 a ha
  refine ⟨hProps, ?_, ?_, ?_⟩
  · intro inps outs wr0 ad0 ext0 sAw sW p1 p2 t regs0 hAddr
      hCb hAd hExt hAwV hLen hWV hWL hStrb hP1 hP2 hBack0 hRegs0
    dsimp only; intro hPins
    have hM0 : InM0Addr qget(sAw.addr) := by rw [hAddr]; exact hProps.2.1
    have hAl : qget(sAw.addr) &&& 3#32 = 0#32 := by rw [hAddr]; exact hProps.2.2.1
    have hRes := m0_write_roundtrip_to_pins_and_log inps outs wr0 ad0 ext0 sAw sW p1 p2 t regs0
      hCb hAd hExt hAwV hLen hM0 hAl hWV hWL hStrb hP1 hP2 hBack0 hRegs0 hPins
    rw [hAddr] at hRes
    exact hRes
  · intro inps outs rd0 ad0 ext0 sAr p1 p2 t hAddr
      hCb hAd hExt hVal hLen hP1 hP2 hBack0
    dsimp only; intro hPins
    have hM0 : InM0Addr qget(sAr.addr) := by rw [hAddr]; exact hProps.2.1
    have hRes := fiveCore_m0_read_roundtrip_to_pins_and_log inps outs rd0 ad0 ext0 sAr p1 p2 t
      hCb hAd hExt hVal hLen hM0 hP1 hP2 hBack0 hPins
    rw [hAddr] at hRes
    exact hRes
  · intro st inp
    obtain ⟨v⟩ := qCramAxiSoc_step_view st inp
    exact v.hPAxiReq

/-! ## 6. Tier-0 Axiom Hygiene Certificates (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.vexStage1_fetchDecode_at' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.vexStage1_fetchDecode_at

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.vexStage1_load_verify_safety' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.vexStage1_load_verify_safety

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_vexStage1_safety' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_vexStage1_safety

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_vexStage1_done_correct'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_vexStage1_done_correct

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_vexStage1_reaches_done'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_vexStage1_reaches_done

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_vexStage1_m0_fabric_bridge'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_vexStage1_m0_fabric_bridge

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_vexStage1_m0_pins_bridge'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_vexStage1_m0_pins_bridge

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
