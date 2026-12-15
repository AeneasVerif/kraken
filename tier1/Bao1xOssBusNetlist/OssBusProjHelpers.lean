/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Bao1xOssBusNetlist.OssBusZeroGap
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Pure `<= std3` Projected Bit-Offset Lemmas (`OssBusProjHelpers`)

Bridges `AxilCdcClkModeInv` (`axil_cdc_gl.v` `322`/`330` FF) and `BioChanDeadBitsInv`
(`oss_bio_chan_gl.v` `2,607`/`2,842` FF) directly into `OssBusZeroGap.mwwRootInSt_proj_of_slice`
with ZERO open hypotheses and `<= std3`.
-/

set_option autoImplicit false

namespace Bao1xOssBusNetlist.OssBusProjHelpers

open LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcWr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcRd
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Ahb2Apb
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Axi2Ahb
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.BioChannel
open Bao1xOssBusNetlist.OssBusWordPkgs
open Bao1xOssBusNetlist.OssBusZeroGap

/-! ## 1. `PackedPerm16k` Reverse Lookup & Bit-Peeling Lemmas (`<= std3`) -/

@[expose] public section

def findIdxInPackedAux (p : PackedPerm16k) (target : Nat) : Nat → Nat → Option Nat
  | _, 0 => none
  | idx, rem + 1 =>
    if p.get idx == target then some idx else findIdxInPackedAux p target (idx + 1) rem

def findIdxInPacked (n : Nat) (p : PackedPerm16k) (target : Nat) : Option Nat :=
  findIdxInPackedAux p target 0 n

/-- `axil_cdc_gl.v` (`322`/`330` FF): merged `wr.{m,s}_clkmode_{0,1}` → `rd.{m,s}_clkmode_{0,1}`.
-/
def axilCdcMergedTgt (projFwd : PackedPerm16k) (g : Nat) : Option Nat :=
  if 160 ≤ g ∧ g < 164 then findIdxInPacked 322 projFwd (g - 160)
  else if 245 ≤ g ∧ g < 249 then findIdxInPacked 322 projFwd (g - 165)
  else none

/-- `oss_bio_chan_gl.v` (`2,607`/`2,842` FF): exact 45 constant-0 bits from `BioChanDeadBitsInv`. -/
def bioChanIsConst0 (g : Nat) : Bool :=
  g == 67 || g == 2453 || (2454 ≤ g && g ≤ 2456) || g == 2469 ||
  (2470 ≤ g && g ≤ 2473) || (2506 ≤ g && g ≤ 2509) ||
  (2512 ≤ g && g ≤ 2515) || g == 2519 || (2554 ≤ g && g ≤ 2556) ||
  (2592 ≤ g && g ≤ 2595) || g == 2599 || (2634 ≤ g && g ≤ 2636) ||
  (2672 ≤ g && g ≤ 2675) || g == 2679 || (2719 ≤ g && g ≤ 2721) ||
  (2757 ≤ g && g ≤ 2760) || g == 2764 || (2804 ≤ g && g ≤ 2806)

/-- `oss_bio_chan_gl.v`: `cmdAddr[0]` (bit `2474`) merged with `cmdErr[0]` (bit `2466`). -/
def bioChanMergedTgt (projFwd : PackedPerm16k) (g : Nat) : Option Nat :=
  if g == 2474 then findIdxInPacked 2607 projFwd 2466 else none

end

public section

private theorem findIdxInPackedAux_sound (p : PackedPerm16k) (target : Nat) :
    ∀ (rem idx u : Nat), findIdxInPackedAux p target idx rem = some u →
      u < idx + rem ∧ p.get u = target
  | 0, _, _, h => by simp [findIdxInPackedAux] at h
  | rem + 1, idx, u, h => by
    unfold findIdxInPackedAux at h
    split at h
    · next hEq =>
      cases h
      exact ⟨by omega, beq_iff_eq.mp hEq⟩
    · have ih := findIdxInPackedAux_sound p target rem (idx + 1) u h
      exact ⟨by omega, ih.2⟩

theorem findIdxInPacked_sound {n : Nat} {p : PackedPerm16k} {target u : Nat}
    (h : findIdxInPacked n p target = some u) : u < n ∧ p.get u = target := by
  have h' := findIdxInPackedAux_sound p target n 0 u h
  exact ⟨by omega, h'.2⟩

private theorem getLsbD_app_lo {w1 w2 : Nat} (a : BitVec w1) (b : BitVec w2) {i : Nat}
    (h : i < w2) : (a ++ b).getLsbD i = b.getLsbD i := by
  rw [BitVec.getLsbD_append]; simp [h]

private theorem getLsbD_app_hi {w1 w2 : Nat} (a : BitVec w1) (b : BitVec w2) {i : Nat}
    (h : w2 ≤ i) : (a ++ b).getLsbD i = a.getLsbD (i - w2) := by
  rw [BitVec.getLsbD_append]; simp [Nat.not_lt.mpr h]

private theorem getLsbD_app_nil {w : Nat} (a : BitVec w) (i : Nat) :
    (a ++ 0#0).getLsbD i = a.getLsbD i := by
  rw [BitVec.getLsbD_append]; simp

private theorem getLsbD_eq_false_of_eq_zero {w : Nat} {x : BitVec w} (h : x = 0#w) (i : Nat) :
    x.getLsbD i = false := by
  rw [h]; exact BitVec.getLsbD_zero

private theorem getLsbD_eq_false_of_ext0 {w : Nat} {x : BitVec w}
    (h : x.extractLsb' 0 1 = 0#1) : x.getLsbD 0 = false := by
  have hb := congrArg (fun b : BitVec 1 => b.getLsbD 0) h
  simpa [BitVec.getLsbD_extractLsb'] using hb

private theorem getLsbD_eq_false_of_ext1 {w : Nat} {x : BitVec w}
    (h : x.extractLsb' 1 1 = 0#1) : x.getLsbD 1 = false := by
  have hb := congrArg (fun b : BitVec 1 => b.getLsbD 0) h
  simpa [BitVec.getLsbD_extractLsb'] using hb

private theorem getLsbD_eq_false_of_ext2 {w : Nat} {x : BitVec w}
    (h : x.extractLsb' 2 1 = 0#1) : x.getLsbD 2 = false := by
  have hb := congrArg (fun b : BitVec 1 => b.getLsbD 0) h
  simpa [BitVec.getLsbD_extractLsb'] using hb

/-! ## 2. `AxilCdcState` Bit-Peeling & `axilCdc_hMerged` (`<= std3`) -/

private theorem cdc_bit_rdM (st : AxilCdcState) {i : Nat} (hi : i < 80) :
    (AxilCdcState.qtype.pack st.toQ).getLsbD i =
      (AxilCdcRdMDomState.qtype.pack st.rd.mDom.toQ).getLsbD i := by
  change (AxilCdcWrState.qtype.pack st.wr.toQ ++
    (AxilCdcRdState.qtype.pack st.rd.toQ ++ 0#0)).getLsbD i = _
  rw [getLsbD_app_lo _ _ (by change i < 160 + 0; omega), getLsbD_app_nil]
  change (AxilCdcRdSDomState.qtype.pack st.rd.sDom.toQ ++
    (AxilCdcRdMDomState.qtype.pack st.rd.mDom.toQ ++ 0#0)).getLsbD i = _
  rw [getLsbD_app_lo _ _ (by change i < 80 + 0; omega), getLsbD_app_nil]

private theorem cdc_bit_rdS (st : AxilCdcState) {i : Nat} (hlo : 80 ≤ i) (hhi : i < 160) :
    (AxilCdcState.qtype.pack st.toQ).getLsbD i =
      (AxilCdcRdSDomState.qtype.pack st.rd.sDom.toQ).getLsbD (i - 80) := by
  change (AxilCdcWrState.qtype.pack st.wr.toQ ++
    (AxilCdcRdState.qtype.pack st.rd.toQ ++ 0#0)).getLsbD i = _
  rw [getLsbD_app_lo _ _ (by change i < 160 + 0; omega), getLsbD_app_nil]
  change (AxilCdcRdSDomState.qtype.pack st.rd.sDom.toQ ++
    (AxilCdcRdMDomState.qtype.pack st.rd.mDom.toQ ++ 0#0)).getLsbD i = _
  rw [getLsbD_app_hi _ _ (by change 80 + 0 ≤ i; omega)]
  rfl

private theorem cdc_bit_wrM (st : AxilCdcState) {i : Nat} (hlo : 160 ≤ i) (hhi : i < 245) :
    (AxilCdcState.qtype.pack st.toQ).getLsbD i =
      (AxilCdcWrMDomState.qtype.pack st.wr.mDom.toQ).getLsbD (i - 160) := by
  change (AxilCdcWrState.qtype.pack st.wr.toQ ++
    (AxilCdcRdState.qtype.pack st.rd.toQ ++ 0#0)).getLsbD i = _
  rw [getLsbD_app_hi _ _ (by change 160 + 0 ≤ i; omega)]
  change (AxilCdcWrSDomState.qtype.pack st.wr.sDom.toQ ++
    (AxilCdcWrMDomState.qtype.pack st.wr.mDom.toQ ++ 0#0)).getLsbD (i - 160) = _
  rw [getLsbD_app_lo _ _ (by change i - 160 < 85 + 0; omega), getLsbD_app_nil]

private theorem cdc_bit_wrS (st : AxilCdcState) {i : Nat} (hlo : 245 ≤ i) :
    (AxilCdcState.qtype.pack st.toQ).getLsbD i =
      (AxilCdcWrSDomState.qtype.pack st.wr.sDom.toQ).getLsbD (i - 245) := by
  change (AxilCdcWrState.qtype.pack st.wr.toQ ++
    (AxilCdcRdState.qtype.pack st.rd.toQ ++ 0#0)).getLsbD i = _
  rw [getLsbD_app_hi _ _ (by change 160 + 0 ≤ i; omega)]
  change (AxilCdcWrSDomState.qtype.pack st.wr.sDom.toQ ++
    (AxilCdcWrMDomState.qtype.pack st.wr.mDom.toQ ++ 0#0)).getLsbD (i - 160) = _
  rw [getLsbD_app_hi _ _ (by change 85 + 0 ≤ i - 160; omega)]
  exact congrArg _ (by change i - (160 + 0) - (85 + 0) = i - 245; omega)

private theorem rdM_clk01 (m : AxilCdcRdMDomState) :
    (∀ k < 2, (AxilCdcRdMDomState.qtype.pack m.toQ).getLsbD k = m.s_clkmode_1.getLsbD k) ∧
    (∀ k < 2, (AxilCdcRdMDomState.qtype.pack m.toQ).getLsbD (2 + k) = m.s_clkmode_0.getLsbD k) := by
  have hP : ∀ j, (AxilCdcRdMDomState.qtype.pack m.toQ).getLsbD j =
      (m.m_state_reg ++ (m.m_flag_reg ++ (m.m_axil_araddr_reg ++ (m.m_axil_arprot_reg ++
      (m.m_axil_arvalid_reg ++ (m.m_axil_rdata_reg ++ (m.m_axil_rresp_reg ++
      (m.m_axil_rvalid_reg ++ (m.s_flag_sync_reg_1 ++ (m.s_flag_sync_reg_2 ++
      (m.s_clkmode_0 ++ (m.s_clkmode_1 ++ 0#0)))))))))))).getLsbD j := fun _ => rfl
  constructor <;> intro k hk
  · rw [hP]; repeat rw [getLsbD_app_lo _ _ (by omega)]
    rw [getLsbD_app_nil]
  · rw [hP]; repeat rw [getLsbD_app_lo _ _ (by omega)]
    rw [getLsbD_app_hi _ _ (by omega)]; congr 1; omega

private theorem rdS_clk01 (s : AxilCdcRdSDomState) :
    (∀ k < 2, (AxilCdcRdSDomState.qtype.pack s.toQ).getLsbD k = s.m_clkmode_1.getLsbD k) ∧
    (∀ k < 2, (AxilCdcRdSDomState.qtype.pack s.toQ).getLsbD (2 + k) = s.m_clkmode_0.getLsbD k) := by
  have hP : ∀ j, (AxilCdcRdSDomState.qtype.pack s.toQ).getLsbD j =
      (s.s_state_reg ++ (s.s_flag_reg ++ (s.s_axil_araddr_reg ++ (s.s_axil_arprot_reg ++
      (s.s_axil_arvalid_reg ++ (s.s_axil_rdata_reg ++ (s.s_axil_rresp_reg ++
      (s.s_axil_rvalid_reg ++ (s.m_flag_sync_reg_1 ++ (s.m_flag_sync_reg_2 ++
      (s.m_clkmode_0 ++ (s.m_clkmode_1 ++ 0#0)))))))))))).getLsbD j := fun _ => rfl
  constructor <;> intro k hk
  · rw [hP]; repeat rw [getLsbD_app_lo _ _ (by omega)]
    rw [getLsbD_app_nil]
  · rw [hP]; repeat rw [getLsbD_app_lo _ _ (by omega)]
    rw [getLsbD_app_hi _ _ (by omega)]; congr 1; omega

private theorem wrM_clk01 (m : AxilCdcWrMDomState) :
    (∀ k < 2, (AxilCdcWrMDomState.qtype.pack m.toQ).getLsbD k = m.s_clkmode_1.getLsbD k) ∧
    (∀ k < 2, (AxilCdcWrMDomState.qtype.pack m.toQ).getLsbD (2 + k) = m.s_clkmode_0.getLsbD k) := by
  have hP : ∀ j, (AxilCdcWrMDomState.qtype.pack m.toQ).getLsbD j =
      (m.m_state_reg ++ (m.m_flag_reg ++ (m.m_axil_awaddr_reg ++ (m.m_axil_awprot_reg ++
      (m.m_axil_awvalid_reg ++ (m.m_axil_wdata_reg ++ (m.m_axil_wstrb_reg ++
      (m.m_axil_wvalid_reg ++ (m.m_axil_bresp_reg ++ (m.m_axil_bvalid_reg ++
      (m.s_flag_sync_reg_1 ++ (m.s_flag_sync_reg_2 ++
      (m.s_clkmode_0 ++ (m.s_clkmode_1 ++ 0#0)))))))))))))).getLsbD j := fun _ => rfl
  constructor <;> intro k hk
  · rw [hP]; repeat rw [getLsbD_app_lo _ _ (by omega)]
    rw [getLsbD_app_nil]
  · rw [hP]; repeat rw [getLsbD_app_lo _ _ (by omega)]
    rw [getLsbD_app_hi _ _ (by omega)]; congr 1; omega

private theorem wrS_clk01 (s : AxilCdcWrSDomState) :
    (∀ k < 2, (AxilCdcWrSDomState.qtype.pack s.toQ).getLsbD k = s.m_clkmode_1.getLsbD k) ∧
    (∀ k < 2, (AxilCdcWrSDomState.qtype.pack s.toQ).getLsbD (2 + k) = s.m_clkmode_0.getLsbD k) := by
  have hP : ∀ j, (AxilCdcWrSDomState.qtype.pack s.toQ).getLsbD j =
      (s.s_state_reg ++ (s.s_flag_reg ++ (s.s_axil_awaddr_reg ++ (s.s_axil_awprot_reg ++
      (s.s_axil_awvalid_reg ++ (s.s_axil_wdata_reg ++ (s.s_axil_wstrb_reg ++
      (s.s_axil_wvalid_reg ++ (s.s_axil_bresp_reg ++ (s.s_axil_bvalid_reg ++
      (s.m_flag_sync_reg_1 ++ (s.m_flag_sync_reg_2 ++
      (s.m_clkmode_0 ++ (s.m_clkmode_1 ++ 0#0)))))))))))))).getLsbD j := fun _ => rfl
  constructor <;> intro k hk
  · rw [hP]; repeat rw [getLsbD_app_lo _ _ (by omega)]
    rw [getLsbD_app_nil]
  · rw [hP]; repeat rw [getLsbD_app_lo _ _ (by omega)]
    rw [getLsbD_app_hi _ _ (by omega)]; congr 1; omega

theorem axilCdc_hConst0_vacuous :
    ∀ (q : AxilCdcState.qtype.interp), AxilCdcClkModeInv (AxilCdcState.ofQ q) →
      ∀ g < AxilCdcState.qtype.size, (fun _ : Nat => false) g = true →
        (AxilCdcState.qtype.pack q).getLsbD g = false :=
  fun _ _ _ _ h => by cases h

theorem axilCdc_hMerged (projFwd : PackedPerm16k)
    (hProjBd : checkPackedLt 322 AxilCdcState.qtype.size projFwd = true)
    (q : AxilCdcState.qtype.interp) (hInv : AxilCdcClkModeInv (AxilCdcState.ofQ q))
    (g : Nat) (_hg : g < AxilCdcState.qtype.size) (u : Nat)
    (hM : axilCdcMergedTgt projFwd g = some u) :
    ∃ hu : u < 322,
      (AxilCdcState.qtype.pack q).getLsbD (packedProjFn hProjBd ⟨u, hu⟩).val =
        (AxilCdcState.qtype.pack q).getLsbD g := by
  let st := AxilCdcState.ofQ q
  have hq : q = st.toQ := (AxilCdcState.toQ_ofQ q).symm
  rw [hq]
  unfold axilCdcMergedTgt at hM
  split at hM
  · next h1 =>
    obtain ⟨hu, hPg⟩ := findIdxInPacked_sound hM
    refine ⟨hu, ?_⟩
    dsimp only [packedProjFn]; rw [hPg]
    rw [cdc_bit_rdM st (by omega), cdc_bit_wrM st h1.1 (by omega)]
    rcases hInv with ⟨_, _, hM0, hM1⟩
    by_cases h2 : g - 160 < 2
    · rw [(rdM_clk01 st.rd.mDom).1 (g - 160) h2, (wrM_clk01 st.wr.mDom).1 (g - 160) h2, hM1]
    · have hk : g - 160 = 2 + (g - 162) := by omega
      rw [hk, (rdM_clk01 st.rd.mDom).2 (g - 162) (by omega),
          (wrM_clk01 st.wr.mDom).2 (g - 162) (by omega), hM0]
  · split at hM
    · next h2 =>
      obtain ⟨hu, hPg⟩ := findIdxInPacked_sound hM
      refine ⟨hu, ?_⟩
      dsimp only [packedProjFn]; rw [hPg]
      rw [cdc_bit_rdS st (by omega) (by omega), cdc_bit_wrS st h2.1]
      have hSub : g - 165 - 80 = g - 245 := by omega
      rw [hSub]
      rcases hInv with ⟨hS0, hS1, _, _⟩
      by_cases h3 : g - 245 < 2
      · rw [(rdS_clk01 st.rd.sDom).1 (g - 245) h3, (wrS_clk01 st.wr.sDom).1 (g - 245) h3, hS1]
      · have hk : g - 245 = 2 + (g - 247) := by omega
        rw [hk, (rdS_clk01 st.rd.sDom).2 (g - 247) (by omega),
            (wrS_clk01 st.wr.sDom).2 (g - 247) (by omega), hS0]
    · cases hM

/-! ## 3. `BioChanState` Bit-Peeling & `bioChan_hConst0` / `bioChan_hMerged` (`<= std3`) -/

private theorem bioChan_bit_apb (st : BioChanState) {i : Nat} (hi : i < 84) :
    (BioChanState.qtype.pack st.toQ).getLsbD i =
      (Ahb2ApbState.qtype.pack st.apb.toQ).getLsbD i := by
  change (AxilCdcState.qtype.pack st.cdc.toQ ++
    (Axi2AhbState.qtype.pack st.a2a.toQ ++ (Ahb2ApbState.qtype.pack st.apb.toQ ++ 0#0))).getLsbD i
    = _
  rw [getLsbD_app_lo _ _ (by change i < 2428 + (84 + 0); omega),
      getLsbD_app_lo _ _ (by change i < 84 + 0; omega), getLsbD_app_nil]

private theorem bioChan_bit_a2a (st : BioChanState) {i : Nat} (hlo : 84 ≤ i) (hhi : i < 2512) :
    (BioChanState.qtype.pack st.toQ).getLsbD i =
      (Axi2AhbState.qtype.pack st.a2a.toQ).getLsbD (i - 84) := by
  change (AxilCdcState.qtype.pack st.cdc.toQ ++
    (Axi2AhbState.qtype.pack st.a2a.toQ ++ (Ahb2ApbState.qtype.pack st.apb.toQ ++ 0#0))).getLsbD i
    = _
  rw [getLsbD_app_lo _ _ (by change i < 2428 + (84 + 0); omega),
      getLsbD_app_hi _ _ (by change 84 + 0 ≤ i; omega)]
  rfl

private theorem bioChan_bit_cdc (st : BioChanState) {i : Nat} (hlo : 2512 ≤ i) :
    (BioChanState.qtype.pack st.toQ).getLsbD i =
      (AxilCdcState.qtype.pack st.cdc.toQ).getLsbD (i - 2512) := by
  change (AxilCdcState.qtype.pack st.cdc.toQ ++
    (Axi2AhbState.qtype.pack st.a2a.toQ ++ (Ahb2ApbState.qtype.pack st.apb.toQ ++ 0#0))).getLsbD i
    = _
  rw [getLsbD_app_hi _ _ (by change 2428 + (84 + 0) ≤ i; omega)]
  rfl

private theorem a2a_bit_ctrl (a : Axi2AhbState) {j : Nat} (hlo : 2335 ≤ j) (hhi : j < 2382) :
    (Axi2AhbState.qtype.pack a.toQ).getLsbD j =
      (Axi2AhbCtrlState.qtype.pack a.ctrl.toQ).getLsbD (j - 2335) := by
  change (Axi2AhbCmdState.qtype.pack a.cmd.toQ ++ (Axi2AhbCtrlState.qtype.pack a.ctrl.toQ ++
    (Axi2AhbWrFifoState.qtype.pack a.wr.toQ ++
      (Axi2AhbRdFifoState.qtype.pack a.rd.toQ ++ 0#0)))).getLsbD j = _
  rw [getLsbD_app_lo _ _ (by change j < 47 + (1074 + (1261 + 0)); omega),
      getLsbD_app_hi _ _ (by change 1074 + (1261 + 0) ≤ j; omega)]
  rfl

private theorem a2a_bit_cmd (a : Axi2AhbState) {j : Nat} (hlo : 2382 ≤ j) :
    (Axi2AhbState.qtype.pack a.toQ).getLsbD j =
      (Axi2AhbCmdState.qtype.pack a.cmd.toQ).getLsbD (j - 2382) := by
  change (Axi2AhbCmdState.qtype.pack a.cmd.toQ ++ (Axi2AhbCtrlState.qtype.pack a.ctrl.toQ ++
    (Axi2AhbWrFifoState.qtype.pack a.wr.toQ ++
      (Axi2AhbRdFifoState.qtype.pack a.rd.toQ ++ 0#0)))).getLsbD j = _
  rw [getLsbD_app_hi _ _ (by change 47 + (1074 + (1261 + 0)) ≤ j; omega)]
  rfl

private theorem rdM_dead (m : AxilCdcRdMDomState)
    (hC0 : m.s_clkmode_0 = 0#2) (hC1 : m.s_clkmode_1 = 0#2)
    (hRr0 : m.m_axil_rresp_reg.extractLsb' 0 1 = 0#1) (hPr : m.m_axil_arprot_reg = 0#3)
    {j : Nat} (hJ : j ≤ 3 ∨ j = 7 ∨ (42 ≤ j ∧ j ≤ 44)) :
    (AxilCdcRdMDomState.qtype.pack m.toQ).getLsbD j = false := by
  have hP : (AxilCdcRdMDomState.qtype.pack m.toQ).getLsbD j =
      (m.m_state_reg ++ (m.m_flag_reg ++ (m.m_axil_araddr_reg ++ (m.m_axil_arprot_reg ++
      (m.m_axil_arvalid_reg ++ (m.m_axil_rdata_reg ++ (m.m_axil_rresp_reg ++
      (m.m_axil_rvalid_reg ++ (m.s_flag_sync_reg_1 ++ (m.s_flag_sync_reg_2 ++
      (m.s_clkmode_0 ++ (m.s_clkmode_1 ++ 0#0)))))))))))).getLsbD j := rfl
  rw [hP]
  rcases hJ with h3 | rfl | ⟨h42, h44⟩
  · by_cases h2 : j < 2
    · repeat rw [getLsbD_app_lo _ _ (by omega)]
      rw [getLsbD_app_nil]; exact getLsbD_eq_false_of_eq_zero hC1 _
    · repeat rw [getLsbD_app_lo _ _ (by omega)]
      rw [getLsbD_app_hi _ _ (by omega)]; exact getLsbD_eq_false_of_eq_zero hC0 _
  · repeat rw [getLsbD_app_lo _ _ (by omega)]
    rw [getLsbD_app_hi _ _ (by omega)]
    exact getLsbD_eq_false_of_ext0 hRr0
  · repeat rw [getLsbD_app_lo _ _ (by omega)]
    rw [getLsbD_app_hi _ _ (by omega)]
    exact getLsbD_eq_false_of_eq_zero hPr _

private theorem rdS_dead (s : AxilCdcRdSDomState)
    (hC0 : s.m_clkmode_0 = 0#2) (hC1 : s.m_clkmode_1 = 0#2)
    (hRr0 : s.s_axil_rresp_reg.extractLsb' 0 1 = 0#1) (hPr : s.s_axil_arprot_reg = 0#3)
    {j : Nat} (hJ : j ≤ 3 ∨ j = 7 ∨ (42 ≤ j ∧ j ≤ 44)) :
    (AxilCdcRdSDomState.qtype.pack s.toQ).getLsbD j = false := by
  have hP : (AxilCdcRdSDomState.qtype.pack s.toQ).getLsbD j =
      (s.s_state_reg ++ (s.s_flag_reg ++ (s.s_axil_araddr_reg ++ (s.s_axil_arprot_reg ++
      (s.s_axil_arvalid_reg ++ (s.s_axil_rdata_reg ++ (s.s_axil_rresp_reg ++
      (s.s_axil_rvalid_reg ++ (s.m_flag_sync_reg_1 ++ (s.m_flag_sync_reg_2 ++
      (s.m_clkmode_0 ++ (s.m_clkmode_1 ++ 0#0)))))))))))).getLsbD j := rfl
  rw [hP]
  rcases hJ with h3 | rfl | ⟨h42, h44⟩
  · by_cases h2 : j < 2
    · repeat rw [getLsbD_app_lo _ _ (by omega)]
      rw [getLsbD_app_nil]; exact getLsbD_eq_false_of_eq_zero hC1 _
    · repeat rw [getLsbD_app_lo _ _ (by omega)]
      rw [getLsbD_app_hi _ _ (by omega)]; exact getLsbD_eq_false_of_eq_zero hC0 _
  · repeat rw [getLsbD_app_lo _ _ (by omega)]
    rw [getLsbD_app_hi _ _ (by omega)]
    exact getLsbD_eq_false_of_ext0 hRr0
  · repeat rw [getLsbD_app_lo _ _ (by omega)]
    rw [getLsbD_app_hi _ _ (by omega)]
    exact getLsbD_eq_false_of_eq_zero hPr _

private theorem wrM_dead (m : AxilCdcWrMDomState)
    (hC0 : m.s_clkmode_0 = 0#2) (hC1 : m.s_clkmode_1 = 0#2)
    (hBr0 : m.m_axil_bresp_reg.extractLsb' 0 1 = 0#1) (hPr : m.m_axil_awprot_reg = 0#3)
    {j : Nat} (hJ : j ≤ 3 ∨ j = 7 ∨ (47 ≤ j ∧ j ≤ 49)) :
    (AxilCdcWrMDomState.qtype.pack m.toQ).getLsbD j = false := by
  have hP : (AxilCdcWrMDomState.qtype.pack m.toQ).getLsbD j =
      (m.m_state_reg ++ (m.m_flag_reg ++ (m.m_axil_awaddr_reg ++ (m.m_axil_awprot_reg ++
      (m.m_axil_awvalid_reg ++ (m.m_axil_wdata_reg ++ (m.m_axil_wstrb_reg ++
      (m.m_axil_wvalid_reg ++ (m.m_axil_bresp_reg ++ (m.m_axil_bvalid_reg ++
      (m.s_flag_sync_reg_1 ++ (m.s_flag_sync_reg_2 ++
      (m.s_clkmode_0 ++ (m.s_clkmode_1 ++ 0#0)))))))))))))).getLsbD j := rfl
  rw [hP]
  rcases hJ with h3 | rfl | ⟨h47, h49⟩
  · by_cases h2 : j < 2
    · repeat rw [getLsbD_app_lo _ _ (by omega)]
      rw [getLsbD_app_nil]; exact getLsbD_eq_false_of_eq_zero hC1 _
    · repeat rw [getLsbD_app_lo _ _ (by omega)]
      rw [getLsbD_app_hi _ _ (by omega)]; exact getLsbD_eq_false_of_eq_zero hC0 _
  · repeat rw [getLsbD_app_lo _ _ (by omega)]
    rw [getLsbD_app_hi _ _ (by omega)]
    exact getLsbD_eq_false_of_ext0 hBr0
  · repeat rw [getLsbD_app_lo _ _ (by omega)]
    rw [getLsbD_app_hi _ _ (by omega)]
    exact getLsbD_eq_false_of_eq_zero hPr _

private theorem wrS_dead (s : AxilCdcWrSDomState)
    (hC0 : s.m_clkmode_0 = 0#2) (hC1 : s.m_clkmode_1 = 0#2)
    (hBr0 : s.s_axil_bresp_reg.extractLsb' 0 1 = 0#1) (hPr : s.s_axil_awprot_reg = 0#3)
    {j : Nat} (hJ : j ≤ 3 ∨ j = 7 ∨ (47 ≤ j ∧ j ≤ 49)) :
    (AxilCdcWrSDomState.qtype.pack s.toQ).getLsbD j = false := by
  have hP : (AxilCdcWrSDomState.qtype.pack s.toQ).getLsbD j =
      (s.s_state_reg ++ (s.s_flag_reg ++ (s.s_axil_awaddr_reg ++ (s.s_axil_awprot_reg ++
      (s.s_axil_awvalid_reg ++ (s.s_axil_wdata_reg ++ (s.s_axil_wstrb_reg ++
      (s.s_axil_wvalid_reg ++ (s.s_axil_bresp_reg ++ (s.s_axil_bvalid_reg ++
      (s.m_flag_sync_reg_1 ++ (s.m_flag_sync_reg_2 ++
      (s.m_clkmode_0 ++ (s.m_clkmode_1 ++ 0#0)))))))))))))).getLsbD j := rfl
  rw [hP]
  rcases hJ with h3 | rfl | ⟨h47, h49⟩
  · by_cases h2 : j < 2
    · repeat rw [getLsbD_app_lo _ _ (by omega)]
      rw [getLsbD_app_nil]; exact getLsbD_eq_false_of_eq_zero hC1 _
    · repeat rw [getLsbD_app_lo _ _ (by omega)]
      rw [getLsbD_app_hi _ _ (by omega)]; exact getLsbD_eq_false_of_eq_zero hC0 _
  · repeat rw [getLsbD_app_lo _ _ (by omega)]
    rw [getLsbD_app_hi _ _ (by omega)]
    exact getLsbD_eq_false_of_ext0 hBr0
  · repeat rw [getLsbD_app_lo _ _ (by omega)]
    rw [getLsbD_app_hi _ _ (by omega)]
    exact getLsbD_eq_false_of_eq_zero hPr _

theorem bioChan_hConst0 (q : BioChanState.qtype.interp)
    (hInv : BioChanDeadBitsInv (BioChanState.ofQ q))
    (g : Nat) (_hg : g < BioChanState.qtype.size) (hC : bioChanIsConst0 g = true) :
    (BioChanState.qtype.pack q).getLsbD g = false := by
  let st := BioChanState.ofQ q
  have hq : q = st.toQ := (BioChanState.toQ_ofQ q).symm
  rw [hq]
  rcases hInv with ⟨⟨hCwS0, hCwS1, hCwM0, hCwM1⟩, ⟨hCrS0, hCrS1, hCrM0, hCrM1⟩,
    hAwpS, hAwpM, hArpS, hArpM, hBrS, hBrM, hRrS, hRrM,
    hCid, hClen, hCsz1, _, hHbr, hHsz1, _, hPstrb2⟩
  unfold bioChanIsConst0 at hC
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, or_assoc] at hC
  rcases hC with rfl | rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩
  · -- g = 67: apb.pstrbLo[2]
    rw [bioChan_bit_apb st (by omega)]
    have hP : (Ahb2ApbState.qtype.pack st.apb.toQ).getLsbD 67 =
        (st.apb.fsm ++ (st.apb.paddr ++ (st.apb.penable ++ (st.apb.psel ++ (st.apb.pstrbLo ++
        (st.apb.pwdata ++ (st.apb.pwrite ++ (st.apb.rdata ++ 0#0)))))))).getLsbD 67 := rfl
    rw [hP]; repeat rw [getLsbD_app_lo _ _ (by omega)]
    rw [getLsbD_app_hi _ _ (by omega)]
    exact getLsbD_eq_false_of_ext2 hPstrb2
  · -- g = 2453: a2a.ctrl.hsize[1]
    rw [bioChan_bit_a2a st (by omega) (by omega), a2a_bit_ctrl st.a2a (by omega) (by omega)]
    have hP : (Axi2AhbCtrlState.qtype.pack st.a2a.ctrl.toQ).getLsbD (2453 - 84 - 2335) =
        (st.a2a.ctrl.cmdCounter ++ (st.a2a.ctrl.rdataPhase ++ (st.a2a.ctrl.wdataPhase ++
        (st.a2a.ctrl.htrans ++ (st.a2a.ctrl.hburst ++ (st.a2a.ctrl.hsize ++
        (st.a2a.ctrl.hwrite ++ (st.a2a.ctrl.haddr ++ 0#0)))))))).getLsbD 34 := rfl
    rw [hP]; repeat rw [getLsbD_app_lo _ _ (by omega)]
    rw [getLsbD_app_hi _ _ (by omega)]
    exact getLsbD_eq_false_of_ext1 hHsz1
  · -- g ∈ [2454, 2456]: a2a.ctrl.hburst[0..2]
    rw [bioChan_bit_a2a st (by omega) (by omega), a2a_bit_ctrl st.a2a (by omega) (by omega)]
    have hP : (Axi2AhbCtrlState.qtype.pack st.a2a.ctrl.toQ).getLsbD (g - 84 - 2335) =
        (st.a2a.ctrl.cmdCounter ++ (st.a2a.ctrl.rdataPhase ++ (st.a2a.ctrl.wdataPhase ++
        (st.a2a.ctrl.htrans ++ (st.a2a.ctrl.hburst ++ (st.a2a.ctrl.hsize ++
        (st.a2a.ctrl.hwrite ++ (st.a2a.ctrl.haddr ++ 0#0)))))))).getLsbD (g - 84 - 2335) := rfl
    rw [hP]; repeat rw [getLsbD_app_lo _ _ (by omega)]
    rw [getLsbD_app_hi _ _ (by omega)]
    exact getLsbD_eq_false_of_eq_zero hHbr _
  · -- g = 2469: a2a.cmd.cmdSize[1]
    rw [bioChan_bit_a2a st (by omega) (by omega), a2a_bit_cmd st.a2a (by omega)]
    have hP : (Axi2AhbCmdState.qtype.pack st.a2a.cmd.toQ).getLsbD (2469 - 84 - 2382) =
        (st.a2a.cmd.read ++ (st.a2a.cmd.cmdEmpty ++ (st.a2a.cmd.cmdId ++ (st.a2a.cmd.cmdAddr ++
        (st.a2a.cmd.cmdLen ++ (st.a2a.cmd.cmdSize ++ (st.a2a.cmd.cmdRead ++
        (st.a2a.cmd.cmdErr ++ 0#0)))))))).getLsbD 3 := rfl
    rw [hP]; repeat rw [getLsbD_app_lo _ _ (by omega)]
    rw [getLsbD_app_hi _ _ (by omega)]
    exact getLsbD_eq_false_of_ext1 hCsz1
  · -- g ∈ [2470, 2473]: a2a.cmd.cmdLen[0..3]
    rw [bioChan_bit_a2a st (by omega) (by omega), a2a_bit_cmd st.a2a (by omega)]
    have hP : (Axi2AhbCmdState.qtype.pack st.a2a.cmd.toQ).getLsbD (g - 84 - 2382) =
        (st.a2a.cmd.read ++ (st.a2a.cmd.cmdEmpty ++ (st.a2a.cmd.cmdId ++ (st.a2a.cmd.cmdAddr ++
        (st.a2a.cmd.cmdLen ++ (st.a2a.cmd.cmdSize ++ (st.a2a.cmd.cmdRead ++
        (st.a2a.cmd.cmdErr ++ 0#0)))))))).getLsbD (g - 84 - 2382) := rfl
    rw [hP]; repeat rw [getLsbD_app_lo _ _ (by omega)]
    rw [getLsbD_app_hi _ _ (by omega)]
    exact getLsbD_eq_false_of_eq_zero hClen _
  · -- g ∈ [2506, 2509]: a2a.cmd.cmdId[0..3]
    rw [bioChan_bit_a2a st (by omega) (by omega), a2a_bit_cmd st.a2a (by omega)]
    have hP : (Axi2AhbCmdState.qtype.pack st.a2a.cmd.toQ).getLsbD (g - 84 - 2382) =
        (st.a2a.cmd.read ++ (st.a2a.cmd.cmdEmpty ++ (st.a2a.cmd.cmdId ++ (st.a2a.cmd.cmdAddr ++
        (st.a2a.cmd.cmdLen ++ (st.a2a.cmd.cmdSize ++ (st.a2a.cmd.cmdRead ++
        (st.a2a.cmd.cmdErr ++ 0#0)))))))).getLsbD (g - 84 - 2382) := rfl
    rw [hP]; repeat rw [getLsbD_app_lo _ _ (by omega)]
    rw [getLsbD_app_hi _ _ (by omega)]
    exact getLsbD_eq_false_of_eq_zero hCid _
  · -- cdc.rd.mDom clkmode (2512..2515)
    rw [bioChan_bit_cdc st (by omega), cdc_bit_rdM st.cdc (by omega)]
    exact rdM_dead st.cdc.rd.mDom hCrM0 hCrM1 hRrM hArpM (Or.inl (by omega))
  · -- cdc.rd.mDom rresp[0] (2519)
    rw [bioChan_bit_cdc st (by omega), cdc_bit_rdM st.cdc (by omega)]
    exact rdM_dead st.cdc.rd.mDom hCrM0 hCrM1 hRrM hArpM (Or.inr (Or.inl rfl))
  · -- cdc.rd.mDom arprot (2554..2556)
    rw [bioChan_bit_cdc st (by omega), cdc_bit_rdM st.cdc (by omega)]
    exact rdM_dead st.cdc.rd.mDom hCrM0 hCrM1 hRrM hArpM (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · -- cdc.rd.sDom clkmode (2592..2595)
    rw [bioChan_bit_cdc st (by omega), cdc_bit_rdS st.cdc (by omega) (by omega)]
    exact rdS_dead st.cdc.rd.sDom hCrS0 hCrS1 hRrS hArpS (Or.inl (by omega))
  · -- cdc.rd.sDom rresp[0] (2599)
    rw [bioChan_bit_cdc st (by omega), cdc_bit_rdS st.cdc (by omega) (by omega)]
    exact rdS_dead st.cdc.rd.sDom hCrS0 hCrS1 hRrS hArpS (Or.inr (Or.inl rfl))
  · -- cdc.rd.sDom arprot (2634..2636)
    rw [bioChan_bit_cdc st (by omega), cdc_bit_rdS st.cdc (by omega) (by omega)]
    exact rdS_dead st.cdc.rd.sDom hCrS0 hCrS1 hRrS hArpS (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · -- cdc.wr.mDom clkmode (2672..2675)
    rw [bioChan_bit_cdc st (by omega), cdc_bit_wrM st.cdc (by omega) (by omega)]
    exact wrM_dead st.cdc.wr.mDom hCwM0 hCwM1 hBrM hAwpM (Or.inl (by omega))
  · -- cdc.wr.mDom bresp[0] (2679)
    rw [bioChan_bit_cdc st (by omega), cdc_bit_wrM st.cdc (by omega) (by omega)]
    exact wrM_dead st.cdc.wr.mDom hCwM0 hCwM1 hBrM hAwpM (Or.inr (Or.inl rfl))
  · -- cdc.wr.mDom awprot (2719..2721)
    rw [bioChan_bit_cdc st (by omega), cdc_bit_wrM st.cdc (by omega) (by omega)]
    exact wrM_dead st.cdc.wr.mDom hCwM0 hCwM1 hBrM hAwpM (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · -- cdc.wr.sDom clkmode (2757..2760)
    rw [bioChan_bit_cdc st (by omega), cdc_bit_wrS st.cdc (by omega)]
    exact wrS_dead st.cdc.wr.sDom hCwS0 hCwS1 hBrS hAwpS (Or.inl (by omega))
  · -- cdc.wr.sDom bresp[0] (2764)
    rw [bioChan_bit_cdc st (by omega), cdc_bit_wrS st.cdc (by omega)]
    exact wrS_dead st.cdc.wr.sDom hCwS0 hCwS1 hBrS hAwpS (Or.inr (Or.inl rfl))
  · -- cdc.wr.sDom awprot (2804..2806)
    rw [bioChan_bit_cdc st (by omega), cdc_bit_wrS st.cdc (by omega)]
    exact wrS_dead st.cdc.wr.sDom hCwS0 hCwS1 hBrS hAwpS (Or.inr (Or.inr ⟨by omega, by omega⟩))

theorem bioChan_hMerged (projFwd : PackedPerm16k)
    (hProjBd : checkPackedLt 2607 BioChanState.qtype.size projFwd = true)
    (q : BioChanState.qtype.interp) (hInv : BioChanDeadBitsInv (BioChanState.ofQ q))
    (g : Nat) (_hg : g < BioChanState.qtype.size) (u : Nat)
    (hM : bioChanMergedTgt projFwd g = some u) :
    ∃ hu : u < 2607,
      (BioChanState.qtype.pack q).getLsbD (packedProjFn hProjBd ⟨u, hu⟩).val =
        (BioChanState.qtype.pack q).getLsbD g := by
  let st := BioChanState.ofQ q
  have hq : q = st.toQ := (BioChanState.toQ_ofQ q).symm
  rw [hq]
  unfold bioChanMergedTgt at hM
  split at hM
  · next hEq =>
    have hg : g = 2474 := beq_iff_eq.mp hEq
    subst hg
    obtain ⟨hu, hPg⟩ := findIdxInPacked_sound hM
    refine ⟨hu, ?_⟩
    dsimp only [packedProjFn]; rw [hPg]
    rw [bioChan_bit_a2a st (by omega) (by omega), a2a_bit_cmd st.a2a (by omega),
        bioChan_bit_a2a st (by omega) (by omega), a2a_bit_cmd st.a2a (by omega)]
    have hP : ∀ j, (Axi2AhbCmdState.qtype.pack st.a2a.cmd.toQ).getLsbD j =
        (st.a2a.cmd.read ++ (st.a2a.cmd.cmdEmpty ++ (st.a2a.cmd.cmdId ++ (st.a2a.cmd.cmdAddr ++
        (st.a2a.cmd.cmdLen ++ (st.a2a.cmd.cmdSize ++ (st.a2a.cmd.cmdRead ++
        (st.a2a.cmd.cmdErr ++ 0#0)))))))).getLsbD j := fun _ => rfl
    rw [hP, hP]
    have hL : (st.a2a.cmd.read ++ (st.a2a.cmd.cmdEmpty ++ (st.a2a.cmd.cmdId ++
        (st.a2a.cmd.cmdAddr ++ (st.a2a.cmd.cmdLen ++ (st.a2a.cmd.cmdSize ++
        (st.a2a.cmd.cmdRead ++ (st.a2a.cmd.cmdErr ++ 0#0)))))))).getLsbD (2466 - 84 - 2382) =
        st.a2a.cmd.cmdErr.getLsbD 0 := by
      repeat rw [getLsbD_app_lo _ _ (by omega)]
      rw [getLsbD_app_nil]
    have hR : (st.a2a.cmd.read ++ (st.a2a.cmd.cmdEmpty ++ (st.a2a.cmd.cmdId ++
        (st.a2a.cmd.cmdAddr ++ (st.a2a.cmd.cmdLen ++ (st.a2a.cmd.cmdSize ++
        (st.a2a.cmd.cmdRead ++ (st.a2a.cmd.cmdErr ++ 0#0)))))))).getLsbD (2474 - 84 - 2382) =
        st.a2a.cmd.cmdAddr.getLsbD 0 := by
      repeat rw [getLsbD_app_lo _ _ (by omega)]
      rw [getLsbD_app_hi _ _ (by omega)]
    rw [hL, hR]
    have hAddrErr := hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hb := congrArg (fun b : BitVec 1 => b.getLsbD 0) hAddrErr
    simpa [BitVec.getLsbD_extractLsb'] using hb.symm
  · cases hM

#assert_std3 axilCdc_hConst0_vacuous
#assert_std3 axilCdc_hMerged
#assert_std3 bioChan_hConst0
#assert_std3 bioChan_hMerged

end

end Bao1xOssBusNetlist.OssBusProjHelpers
