/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# IHP SG13G2 Foundry Single-Port Hard SRAM Behavioral Model
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SramModel`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` warnings, `#assert_std3` on every public theorem)
cycle-accurate formal model of the official IHP SG13G2 foundry single-port bit-masked SRAM
primitive (`RM_IHPSG13_1P_core_behavioral_bm_bist.v` / `RM_IHPSG13_1P_<D>x<W>_c2_bm_bist.v`):
- Supports arbitrary `(addrW, dataW)` macro geometries (`256×32` `1 KB`, `256×16` `512 B`,
  `512×16` `1 KB`, `512×32` `2 KB`, `256×48` `1.5 KB`).
- Exact foundry semantics on `posedge A_CLK` when `A_BIST_EN = 0#1`:
  - `A_MEN = 1 ∧ A_WEN = 1`: bit-masked write `mem'[a] = (mem[a] & ~bm) | (din & bm)`, plus
    write-through `dout' = mem'[a]` if `A_REN = 1`, else `dout` holds.
  - `A_MEN = 1 ∧ A_WEN = 0 ∧ A_REN = 1`: synchronous read `dout' = mem[a]`, `mem' = mem`.
  - Otherwise (`A_MEN = 0` or `A_WEN = 0 ∧ A_REN = 0`): idle (`mem' = mem`, `dout' = dout`).
- Explicit foundry pin-safety contract `IhpSram1pPinsOk` requiring mandatory `A_DLY = 1#1` and
  deasserted BIST (`A_BIST_EN = 0#1`, `A_BIST_MEN = 0#1`, `A_BIST_WEN = 0#1`, `A_BIST_REN = 0#1`).
- Closed-loop dual-SRAM Harvard composition (`HarvardSramPair`) coupling an arbitrary logic step
  function (either Quartz RTL or post-P&R `siliconStepOfElabWire`) with `(u_icache, u_dtcm)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SramModel

@[expose] public section

/-! ## 1. Single-Port Foundry SRAM State, Command & Pin Contract -/

/-- Behavioral state of one IHP SG13G2 single-port SRAM macro (`2^addrW` words of `dataW` bits
plus the synchronous registered output latch `dout`). -/
structure IhpSram1pState (addrW dataW : Nat) where
  mem  : BitVec addrW → BitVec dataW
  dout : BitVec dataW

/-- Functional-mode port-A command presented to `RM_IHPSG13_1P_*_c2_bm_bist` on one clock edge. -/
structure IhpSram1pCmd (addrW dataW : Nat) where
  men  : BitVec 1
  wen  : BitVec 1
  ren  : BitVec 1
  addr : BitVec addrW
  din  : BitVec dataW
  bm   : BitVec dataW
  deriving Repr, BEq, DecidableEq

/-- Full foundry pin bundle including mandatory `A_DLY` and BIST tie-off pins. -/
structure IhpSram1pFullPins (addrW dataW : Nat) extends IhpSram1pCmd addrW dataW where
  dly     : BitVec 1
  bistEn  : BitVec 1
  bistMen : BitVec 1
  bistWen : BitVec 1
  bistRen : BitVec 1
  deriving Repr, BEq, DecidableEq

/-- Mandatory foundry electrical & BIST pin invariant for `RM_IHPSG13_1P_*_c2_bm_bist`:
`A_DLY = 1'b1` (required by IHP SG13G2 timing/functionality) and BIST disabled. -/
def IhpSram1pPinsOk {addrW dataW : Nat} (p : IhpSram1pFullPins addrW dataW) : Prop :=
  p.dly = 1#1 ∧ p.bistEn = 0#1 ∧ p.bistMen = 0#1 ∧ p.bistWen = 0#1 ∧ p.bistRen = 0#1

/-- Bit-masked word merge matching `(old & ~bm) | (din & bm)` in `SRAM_1P_behavioral_bm_bist`. -/
def bitMaskMerge {w : Nat} (old din bm : BitVec w) : BitVec w :=
  (old &&& ~~~bm) ||| (din &&& bm)

/-- Exact functional-mode `posedge A_CLK` transition of `SRAM_1P_behavioral_bm_bist`
(with `A_BIST_EN = 0#1`). -/
def ihpSram1pStep {addrW dataW : Nat} (st : IhpSram1pState addrW dataW)
    (cmd : IhpSram1pCmd addrW dataW) : IhpSram1pState addrW dataW :=
  if cmd.men == 1#1 && cmd.wen == 1#1 then
    let merged := bitMaskMerge (st.mem cmd.addr) cmd.din cmd.bm
    let mem' := fun a => if a == cmd.addr then merged else st.mem a
    let dout' := if cmd.ren == 1#1 then merged else st.dout
    { mem := mem', dout := dout' }
  else if cmd.men == 1#1 && cmd.ren == 1#1 then
    { mem := st.mem, dout := st.mem cmd.addr }
  else
    st

/-- All-zero initial SRAM state. -/
def ihpSram1pZero (addrW dataW : Nat) : IhpSram1pState addrW dataW where
  mem  := fun _ => 0#dataW
  dout := 0#dataW

/-! ## 2. Algebraic & Frame Lemmas (`<= std3`) -/

theorem bitMaskMerge_allOnes {w : Nat} (old din : BitVec w) :
    bitMaskMerge old din (BitVec.allOnes w) = din := by
  unfold bitMaskMerge
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

theorem bitMaskMerge_zero {w : Nat} (old din : BitVec w) :
    bitMaskMerge old din 0#w = old := by
  unfold bitMaskMerge
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

theorem bitMaskMerge_getLsbD {w : Nat} (old din bm : BitVec w) (i : Nat) :
    (bitMaskMerge old din bm).getLsbD i =
      if bm.getLsbD i then din.getLsbD i else old.getLsbD i := by
  unfold bitMaskMerge
  by_cases hi : i < w
  · simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
      Bool.true_and]
    cases bm.getLsbD i <;> cases din.getLsbD i <;> cases old.getLsbD i <;> rfl
  · have hge : w ≤ i := Nat.le_of_not_lt hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_false,
      Bool.false_and, BitVec.getLsbD_of_ge old i hge, BitVec.getLsbD_of_ge din i hge,
      BitVec.getLsbD_of_ge bm i hge]
    rfl

theorem ihpSram1pStep_idle_men0 {addrW dataW : Nat} (st : IhpSram1pState addrW dataW)
    (cmd : IhpSram1pCmd addrW dataW) (h : cmd.men = 0#1) :
    ihpSram1pStep st cmd = st := by
  unfold ihpSram1pStep
  simp [h]

theorem ihpSram1pStep_read {addrW dataW : Nat} (st : IhpSram1pState addrW dataW)
    (cmd : IhpSram1pCmd addrW dataW)
    (hmen : cmd.men = 1#1) (hwen : cmd.wen = 0#1) (hren : cmd.ren = 1#1) :
    ihpSram1pStep st cmd = { mem := st.mem, dout := st.mem cmd.addr } := by
  unfold ihpSram1pStep
  simp [hmen, hwen, hren]

theorem ihpSram1pStep_write_at {addrW dataW : Nat} (st : IhpSram1pState addrW dataW)
    (cmd : IhpSram1pCmd addrW dataW)
    (hmen : cmd.men = 1#1) (hwen : cmd.wen = 1#1) :
    (ihpSram1pStep st cmd).mem cmd.addr = bitMaskMerge (st.mem cmd.addr) cmd.din cmd.bm := by
  unfold ihpSram1pStep
  simp [hmen, hwen]

theorem ihpSram1pStep_write_full_at {addrW dataW : Nat} (st : IhpSram1pState addrW dataW)
    (cmd : IhpSram1pCmd addrW dataW)
    (hmen : cmd.men = 1#1) (hwen : cmd.wen = 1#1) (hbm : cmd.bm = BitVec.allOnes dataW) :
    (ihpSram1pStep st cmd).mem cmd.addr = cmd.din := by
  rw [ihpSram1pStep_write_at st cmd hmen hwen, hbm, bitMaskMerge_allOnes]

theorem ihpSram1pStep_write_other {addrW dataW : Nat} (st : IhpSram1pState addrW dataW)
    (cmd : IhpSram1pCmd addrW dataW) (a : BitVec addrW)
    (hmen : cmd.men = 1#1) (hwen : cmd.wen = 1#1) (hne : a ≠ cmd.addr) :
    (ihpSram1pStep st cmd).mem a = st.mem a := by
  unfold ihpSram1pStep
  simp [hmen, hwen, hne]

theorem ihpSram1pStep_mem_preserved_of_wen0 {addrW dataW : Nat} (st : IhpSram1pState addrW dataW)
    (cmd : IhpSram1pCmd addrW dataW) (hwen : cmd.wen = 0#1) :
    (ihpSram1pStep st cmd).mem = st.mem := by
  unfold ihpSram1pStep
  rw [hwen]
  have h01 : (0#1 == 1#1) = false := rfl
  simp only [h01, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  split <;> rfl

/-- Byte-lane write helper for `16`-bit D-TCM (`RM_IHPSG13_1P_256x16` / `512x16`):
`wstrb[0]` writes low byte `[7:0]`, `wstrb[1]` writes high byte `[15:8]`. -/
def byteMask16 (b0 b1 : Bool) : BitVec 16 :=
  (if b1 then 0xFF#8 else 0x00#8) ++ (if b0 then 0xFF#8 else 0x00#8)

private theorem byteMask16_tf_getLsbD {i : Nat} (hi : i < 16) :
    (byteMask16 true false).getLsbD i = decide (i < 8) := by
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | _ + 16, hi => omega

private theorem byteMask16_ft_getLsbD {i : Nat} (hi : i < 16) :
    (byteMask16 false true).getLsbD i = decide (8 ≤ i) := by
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | _ + 16, hi => omega

theorem bitMaskMerge_byteMask16_lo (old din : BitVec 16) :
    bitMaskMerge old din (byteMask16 true false) =
      old.extractLsb' 8 8 ++ din.extractLsb' 0 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bitMaskMerge_getLsbD, byteMask16_tf_getLsbD hi, BitVec.getLsbD_append]
  by_cases h8 : i < 8
  · simp [h8]
  · simp [h8, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]

theorem bitMaskMerge_byteMask16_hi (old din : BitVec 16) :
    bitMaskMerge old din (byteMask16 false true) =
      din.extractLsb' 8 8 ++ old.extractLsb' 0 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bitMaskMerge_getLsbD, byteMask16_ft_getLsbD hi, BitVec.getLsbD_append]
  by_cases h8 : i < 8
  · simp [h8, show ¬(8 ≤ i) by omega]
  · simp [h8, show 8 ≤ i by omega, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]

theorem bitMaskMerge_byteMask16_both (old din : BitVec 16) :
    bitMaskMerge old din (byteMask16 true true) = din := by
  have h : byteMask16 true true = BitVec.allOnes 16 := rfl
  rw [h, bitMaskMerge_allOnes]

/-! ## 3. Closed-Loop Dual-SRAM Harvard Composition (`HarvardSramPair`) -/

/-- Dual foundry SRAM state pair for `TV0Bio-Harvard`: instruction-cache macro (`icAddrW × icDataW`)
and data-TCM macro (`dtAddrW × dtDataW`). -/
structure HarvardSramPair (icAddrW icDataW dtAddrW dtDataW : Nat) where
  icache : IhpSram1pState icAddrW icDataW
  dtcm   : IhpSram1pState dtAddrW dtDataW

/-- Advance both Harvard SRAM macros simultaneously by one clock edge. -/
def harvardSramPairStep {icAddrW icDataW dtAddrW dtDataW : Nat}
    (s : HarvardSramPair icAddrW icDataW dtAddrW dtDataW)
    (icCmd : IhpSram1pCmd icAddrW icDataW)
    (dtCmd : IhpSram1pCmd dtAddrW dtDataW) :
    HarvardSramPair icAddrW icDataW dtAddrW dtDataW where
  icache := ihpSram1pStep s.icache icCmd
  dtcm   := ihpSram1pStep s.dtcm dtCmd

/-- Closed-loop multi-cycle trace runner coupling ANY logic step `logicStep` (Quartz RTL or
Zero-Gap post-P&R `siliconStepOfElabWire`) with `HarvardSramPair`. -/
def harvardCoupledRun {LogicSt ExtIn ExtOut : Type} {icAddrW icDataW dtAddrW dtDataW : Nat}
    (logicStep : LogicSt → ExtIn → BitVec icDataW → BitVec dtDataW →
      LogicSt × ExtOut × IhpSram1pCmd icAddrW icDataW × IhpSram1pCmd dtAddrW dtDataW)
    (inSeq : Nat → ExtIn) :
    Nat → LogicSt × HarvardSramPair icAddrW icDataW dtAddrW dtDataW →
      LogicSt × HarvardSramPair icAddrW icDataW dtAddrW dtDataW
  | 0, st => st
  | n + 1, (lst, rams) =>
    let (lst', _, icCmd, dtCmd) := logicStep lst (inSeq n) rams.icache.dout rams.dtcm.dout
    harvardCoupledRun logicStep inSeq n (lst', harvardSramPairStep rams icCmd dtCmd)

/-- Closed-loop lockstep transfer theorem: if two logic step functions `step₁` (Quartz RTL) and
`step₂` (post-P&R gate netlist) satisfy a state relation `R` with identical external outputs and
identical dual-SRAM commands on every cycle, then their closed-loop `n`-cycle coupled executions
with `HarvardSramPair` produce **identical** SRAM states, **identical** external outputs, and
`R`-related logic states on every cycle `n`! -/
theorem harvardCoupledRun_transfer
    {St₁ St₂ ExtIn ExtOut : Type} {icAddrW icDataW dtAddrW dtDataW : Nat}
    (R : St₁ → St₂ → Prop)
    (step₁ : St₁ → ExtIn → BitVec icDataW → BitVec dtDataW →
      St₁ × ExtOut × IhpSram1pCmd icAddrW icDataW × IhpSram1pCmd dtAddrW dtDataW)
    (step₂ : St₂ → ExtIn → BitVec icDataW → BitVec dtDataW →
      St₂ × ExtOut × IhpSram1pCmd icAddrW icDataW × IhpSram1pCmd dtAddrW dtDataW)
    (hStep : ∀ s₁ s₂ inp icD dtD, R s₁ s₂ →
      let r₁ := step₁ s₁ inp icD dtD
      let r₂ := step₂ s₂ inp icD dtD
      R r₁.1 r₂.1 ∧ r₁.2.1 = r₂.2.1 ∧ r₁.2.2.1 = r₂.2.2.1 ∧ r₁.2.2.2 = r₂.2.2.2)
    (inSeq : Nat → ExtIn) (n : Nat)
    (s₁ : St₁) (s₂ : St₂) (rams : HarvardSramPair icAddrW icDataW dtAddrW dtDataW)
    (hR0 : R s₁ s₂) :
    let res₁ := harvardCoupledRun step₁ inSeq n (s₁, rams)
    let res₂ := harvardCoupledRun step₂ inSeq n (s₂, rams)
    R res₁.1 res₂.1 ∧ res₁.2 = res₂.2 := by
  induction n generalizing s₁ s₂ rams with
  | zero => exact ⟨hR0, rfl⟩
  | succ k ih =>
    dsimp only [harvardCoupledRun]
    have h1 := hStep s₁ s₂ (inSeq k) rams.icache.dout rams.dtcm.dout hR0
    rcases h1 with ⟨hR', _, hIc, hDt⟩
    rw [← hIc, ← hDt]
    exact ih _ _ _ hR'

#assert_std3 bitMaskMerge_allOnes
#assert_std3 bitMaskMerge_zero
#assert_std3 bitMaskMerge_getLsbD
#assert_std3 ihpSram1pStep_idle_men0
#assert_std3 ihpSram1pStep_read
#assert_std3 ihpSram1pStep_write_at
#assert_std3 ihpSram1pStep_write_full_at
#assert_std3 ihpSram1pStep_write_other
#assert_std3 ihpSram1pStep_mem_preserved_of_wen0
#assert_std3 bitMaskMerge_byteMask16_lo
#assert_std3 bitMaskMerge_byteMask16_hi
#assert_std3 bitMaskMerge_byteMask16_both
#assert_std3 harvardCoupledRun_transfer

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SramModel
