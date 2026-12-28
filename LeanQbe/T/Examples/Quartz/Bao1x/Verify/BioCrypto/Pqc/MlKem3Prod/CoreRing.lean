/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.CoreBlock
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Barriers, FIFO-Empty Wait, and Ring/Control Commands (`MlKem3Prod.CoreRing`)

Complete proofs over `BioIsa.stepCore` (`CoreIoExec` + `CoreStreamExec`) for BOTH
`k4_mlkem3_768_prod_c1` (Core 1) and `k4_mlkem3_768_prod_c2` (Core 2):

1. Zero-overhead `rfl` register accessors (`bioGetReg_x0..x27`, `bioSetReg_x0..x27`) for O(1)
   symbolic evaluation of `evalBioBlockSafe`.
2. `.L_wait_fifo_empty` (`0x4c → 0x20`, Core 1 `ev[26]` and Core 2 `ev[28]`).
3. `.L_do_barrier` (Core 1 1-phase `0x58 → ra` and Core 2 2-phase `0x64 → ra`).
4. **CMD 1 (`barrier`)**, **CMD 2 (`timer_start`)**, **CMD 3 (`timer_stop`)**,
   **CMD 12 (`v_finalize`)**.
5. **CMD 5 (`rotate_vec`)**: per-word depth-1 systolic ring rotation `CoreIoExec` + full 128-word
   end-to-end `CoreStreamExec` preserving `MlKemCoreInv`.
6. **CMD 11 (`ring_sum_intt3`)**: Core 1 sender + Core 2 forwarder (`mode ≠ 3`) / adder
   (`mode = 3`) per-word `CoreIoExec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken.RISCV
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 0. Zero-Overhead `rfl` Register & `Vec4` Helpers -/

theorem bioGetReg_x1 (c : BioCoreState) : bioGetReg c .x1 = c.regs.X1 := rfl
theorem bioGetReg_x2 (c : BioCoreState) : bioGetReg c .x2 = c.regs.X2 := rfl
theorem bioGetReg_x3 (c : BioCoreState) : bioGetReg c .x3 = c.regs.X3 := rfl
theorem bioGetReg_x4 (c : BioCoreState) : bioGetReg c .x4 = c.regs.X4 := rfl
theorem bioGetReg_x5 (c : BioCoreState) : bioGetReg c .x5 = c.regs.X5 := rfl
theorem bioGetReg_x6 (c : BioCoreState) : bioGetReg c .x6 = c.regs.X6 := rfl
theorem bioGetReg_x7 (c : BioCoreState) : bioGetReg c .x7 = c.regs.X7 := rfl
theorem bioGetReg_x8 (c : BioCoreState) : bioGetReg c .x8 = c.regs.X8 := rfl
theorem bioGetReg_x9 (c : BioCoreState) : bioGetReg c .x9 = c.regs.X9 := rfl
theorem bioGetReg_x10 (c : BioCoreState) : bioGetReg c .x10 = c.regs.X10 := rfl
theorem bioGetReg_x11 (c : BioCoreState) : bioGetReg c .x11 = c.regs.X11 := rfl
theorem bioGetReg_x12 (c : BioCoreState) : bioGetReg c .x12 = c.regs.X12 := rfl
theorem bioGetReg_x13 (c : BioCoreState) : bioGetReg c .x13 = c.regs.X13 := rfl
theorem bioGetReg_x14 (c : BioCoreState) : bioGetReg c .x14 = c.regs.X14 := rfl
theorem bioGetReg_x15 (c : BioCoreState) : bioGetReg c .x15 = c.regs.X15 := rfl
theorem bioGetReg_x26 (c : BioCoreState) : bioGetReg c .x26 = c.gpioMask := rfl
theorem bioGetReg_x27 (c : BioCoreState) : bioGetReg c .x27 = c.eventMask := rfl

theorem bioSetReg_x1 (c : BioCoreState) (v : BitVec 32) :
    bioSetReg c .x1 v = { c with regs := c.regs.set .x1 v } := rfl
theorem bioSetReg_x2 (c : BioCoreState) (v : BitVec 32) :
    bioSetReg c .x2 v = { c with regs := c.regs.set .x2 v } := rfl
theorem bioSetReg_x3 (c : BioCoreState) (v : BitVec 32) :
    bioSetReg c .x3 v = { c with regs := c.regs.set .x3 v } := rfl
theorem bioSetReg_x4 (c : BioCoreState) (v : BitVec 32) :
    bioSetReg c .x4 v = { c with regs := c.regs.set .x4 v } := rfl
theorem bioSetReg_x5 (c : BioCoreState) (v : BitVec 32) :
    bioSetReg c .x5 v = { c with regs := c.regs.set .x5 v } := rfl
theorem bioSetReg_x6 (c : BioCoreState) (v : BitVec 32) :
    bioSetReg c .x6 v = { c with regs := c.regs.set .x6 v } := rfl
theorem bioSetReg_x7 (c : BioCoreState) (v : BitVec 32) :
    bioSetReg c .x7 v = { c with regs := c.regs.set .x7 v } := rfl
theorem bioSetReg_x8 (c : BioCoreState) (v : BitVec 32) :
    bioSetReg c .x8 v = { c with regs := c.regs.set .x8 v } := rfl
theorem bioSetReg_x9 (c : BioCoreState) (v : BitVec 32) :
    bioSetReg c .x9 v = { c with regs := c.regs.set .x9 v } := rfl
theorem bioSetReg_x10 (c : BioCoreState) (v : BitVec 32) :
    bioSetReg c .x10 v = { c with regs := c.regs.set .x10 v } := rfl
theorem bioSetReg_x11 (c : BioCoreState) (v : BitVec 32) :
    bioSetReg c .x11 v = { c with regs := c.regs.set .x11 v } := rfl
theorem bioSetReg_x12 (c : BioCoreState) (v : BitVec 32) :
    bioSetReg c .x12 v = { c with regs := c.regs.set .x12 v } := rfl
theorem bioSetReg_x13 (c : BioCoreState) (v : BitVec 32) :
    bioSetReg c .x13 v = { c with regs := c.regs.set .x13 v } := rfl
theorem bioSetReg_x14 (c : BioCoreState) (v : BitVec 32) :
    bioSetReg c .x14 v = { c with regs := c.regs.set .x14 v } := rfl
theorem bioSetReg_x15 (c : BioCoreState) (v : BitVec 32) :
    bioSetReg c .x15 v = { c with regs := c.regs.set .x15 v } := rfl
theorem bioSetReg_x26 (c : BioCoreState) (v : BitVec 32) :
    bioSetReg c .x26 v = { c with gpioMask := v } := rfl
theorem bioSetReg_x27 (c : BioCoreState) (v : BitVec 32) :
    bioSetReg c .x27 v = { c with eventMask := v } := rfl

theorem bv32_nextPc_even (pc sz : Nat) (h1 : pc % 2 = 0) (h2 : sz % 2 = 0) (hlt : pc +
  sz < 2 ^ 32) :
    (BitVec.ofNat 32 pc + BitVec.ofNat 32 sz) &&& ~~~1#32 = BitVec.ofNat 32 (pc + sz) := by
  rw [← BitVec.ofNat_add]
  have hmod : (BitVec.ofNat 32 (pc + sz)).toNat % 2 = 0 := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    omega
  wnf_omega

theorem bv32_pc_sub_imm (pc k : Nat) (hge : k ≤ pc) (hpe : pc % 2 = 0) (hke : k % 2 = 0)
    (hlt : pc < 2 ^ 32) :
    (BitVec.ofNat 32 pc + (-(Int64.ofNat k)).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 (pc - k) := by
  have hneg : (-(Int64.ofNat k)).toBitVec.setWidth 32 = -(BitVec.ofNat 32 k) := by
    rw [Int64.toBitVec_neg]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_neg, Int64.toBitVec,
      Int64.ofNat, BitVec.toNat_ofNat]
    have hlt64 : k < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)]
    by_cases hk0 : k = 0
    · subst hk0; decide
    · have h1 : (2 ^ 64 - k) % 2 ^ 64 = 2 ^ 64 - k := Nat.mod_eq_of_lt (by omega)
      have h2 : (2 ^ 64 - k) % 2 ^ 32 = 2 ^ 32 - k := by omega
      have h3 : (2 ^ 32 - k) % 2 ^ 32 = 2 ^ 32 - k := Nat.mod_eq_of_lt (by omega)
      rw [h1, h2, h3]
  have hadd : BitVec.ofNat 32 pc + (-(BitVec.ofNat 32 k)) = BitVec.ofNat 32 (pc - k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat]
    omega
  rw [hneg, hadd]
  have hmod : (BitVec.ofNat 32 (pc - k)).toNat % 2 = 0 := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pc - k < 2 ^ 32)]
    omega
  wnf_omega

theorem bv32_pc_sub12 (pc : Nat) (hge : 12 ≤ pc) (heven : pc % 2 = 0) (hlt : pc < 2 ^ 32) :
    (BitVec.ofNat 32 pc + ((-12 : Int64).toBitVec.setWidth 32)) &&& ~~~1#32 =
      BitVec.ofNat 32 (pc - 12) :=
  bv32_pc_sub_imm pc 12 hge heven (by omega) hlt

theorem evalBioBlockSafe_nil (cid : CoreId) (minStore : Nat) (c : BioCoreState)
    (sh : BioSharedState) :
    evalBioBlockSafe cid minStore [] c sh = some (c, sh) := rfl

theorem evalBioBlockSafe_cons {cid : CoreId} {minStore pc sz : Nat} {op : Operation}
    {rest : List (Nat × Operation × Nat)} {c₀ c₁ c₂ : BioCoreState}
    {sh₀ sh₁ sh₂ : BioSharedState}
    (hpc : c₀.pc = BitVec.ofNat 32 pc)
    (h1 : evalBioOpSafe cid minStore op sz c₀ sh₀ = some (c₁, sh₁))
    (h2 : evalBioBlockSafe cid minStore rest c₁ sh₁ = some (c₂, sh₂)) :
    evalBioBlockSafe cid minStore ((pc, op, sz) :: rest) c₀ sh₀ = some (c₂, sh₂) := by
  unfold evalBioBlockSafe
  rw [beq_iff_eq.mpr hpc]
  simp only [↓reduceIte, h1]
  exact h2

theorem vec4_get_set_ne {α : Type} (v : Vec4 α) {i j : Fin 4} (hne : i ≠ j) (x : α) :
    (v.set i x).get j = v.get j := by
  rcases i with ⟨a, ha⟩
  rcases j with ⟨b, hb⟩
  have hab : a ≠ b := fun h => hne (Fin.ext h)
  cases v
  match a, ha, b, hb with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ => exact absurd rfl hab
  | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _ | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ => rfl

/-! ## 1. `.L_wait_fifo_empty` (`0x4c → 0x20`, Core 1 & Core 2) -/

/-- Exact 4-step `CoreIoExec` for `.L_wait_fifo_empty` (`0x4c → 0x20`) on BOTH Core 1 (`ev[26]`)
and Core 2 (`ev[28]`) when the FIFO-empty event bit is asserted. -/
theorem wait_fifo_empty_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c₀ : BioCoreState} {sh₀ : BioSharedState}
    (hpc : c₀.pc = 0x4c#32) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hready : (cfg.waitMask &&& sh₀.aggregatedEvents) ≠ 0#32)
    (h0 : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes
      0x4c (.LUI .x10 (.int64 cfg.waitImm)) 4 = true)
    (h1 : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes
      0x50 (.ADDI .x27 .x10 (.int64 0)) 4 = true)
    (h2 : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes
      0x54 (.ADD .x10 .x0 .x30) 2 = true)
    (h3 : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes
      0x56 (.JAL .x0 (.int64 (-54))) 2 = true) :
    ∃ c₁ : BioCoreState,
      (∀ clks : List (BitVec 30), clks.length = 4 →
        CoreIoExec cfg.cid c₀ sh₀ clks c₁ sh₀
          [.evWait cfg.waitMask sh₀.aggregatedEvents]
          [0x4c#32, 0x50#32, 0x54#32, 0x56#32]) ∧
      c₁.pc = 0x20#32 ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = c₀.regs.X2 ∧ c₁.regs.X3 = c₀.regs.X3 ∧
      c₁.regs.X4 = c₀.regs.X4 ∧ c₁.regs.X8 = c₀.regs.X8 ∧ c₁.regs.X9 = c₀.regs.X9 := by
  let cA : BioCoreState := { c₀ with pc := 0x50#32, regs := c₀.regs.set .x10 cfg.waitMask }
  let cB : BioCoreState := { cA with pc := 0x54#32, eventMask := cfg.waitMask }
  let cC : BioCoreState := { cB with pc := 0x56#32, regs := cB.regs.set .x10 sh₀.aggregatedEvents }
  let cD : BioCoreState := { cC with pc := 0x20#32 }
  have hs0 : ∀ clks, clks.length = 1 →
      CoreIoExec cfg.cid c₀ sh₀ clks cA sh₀ [] [0x4c#32] :=
    coreIoExec_pureStep_at hok 0x4c _ 4 hpc hnt hnp him h0 (by
      dsimp only [evalBioOp]
      rw [hpc, hok.waitMaskEq, bioSetReg_x10]
      rfl)
  have hs1 : ∀ clks, clks.length = 1 →
      CoreIoExec cfg.cid cA sh₀ clks cB sh₀ [] [0x50#32] :=
    coreIoExec_pureStep_at hok 0x50 _ 4 rfl hnt hnp him h1 (by
      dsimp only [evalBioOp]
      rw [bioGetReg_x10]
      dsimp only [cA, BioRegs.set]
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero, bioSetReg_x27]
      rfl)
  have hs2 : ∀ clks, clks.length = 1 →
      CoreIoExec cfg.cid cB sh₀ clks cC sh₀
        [.evWait cfg.waitMask sh₀.aggregatedEvents] [0x54#32] :=
    coreIoExec_evWait_at hok 0x54 2 (c := cB) (sh := sh₀) (rd := .x10)
      rfl hnt hnp him (by decide) (by decide) (Or.inr hready) h2
  have hs3 : ∀ clks, clks.length = 1 →
      CoreIoExec cfg.cid cC sh₀ clks cD sh₀ [] [0x56#32] :=
    coreIoExec_pureStep_at hok 0x56 _ 2 rfl hnt hnp him h3 (by
      dsimp only [evalBioOp]
      rw [bioSetReg_x0]
      change some ({ cC with pc := (0x56#32 + (-54 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 },
        sh₀) =
        some (cD, sh₀)
      rw [show (0x56#32 + (-54 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 = 0x20#32 from
        bv32_pc_sub_imm 0x56 54 (by omega) (by omega) (by omega) (by omega)])
  refine ⟨cD, fun clks hcl => ?_, rfl, hnt, hnp, rfl, rfl, rfl, rfl, rfl⟩
  have h01 := coreIoExec_seq hs0 hs1
  have h23 := coreIoExec_seq hs2 hs3
  simpa using coreIoExec_seq h01 h23 clks hcl

theorem c1_wait_fifo_empty_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    (hpc : c₀.pc = 0x4c#32) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (him : ImemMatchesImage (sh₀.imems.get c1Cfg.cid) c1Cfg.img)
    (hready : (c1Cfg.waitMask &&& sh₀.aggregatedEvents) ≠ 0#32) :
    ∃ c₁ : BioCoreState,
      (∀ clks : List (BitVec 30), clks.length = 4 →
        CoreIoExec c1Cfg.cid c₀ sh₀ clks c₁ sh₀
          [.evWait c1Cfg.waitMask sh₀.aggregatedEvents]
          [0x4c#32, 0x50#32, 0x54#32, 0x56#32]) ∧
      c₁.pc = 0x20#32 ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = c₀.regs.X2 ∧ c₁.regs.X3 = c₀.regs.X3 ∧
      c₁.regs.X4 = c₀.regs.X4 ∧ c₁.regs.X8 = c₀.regs.X8 ∧ c₁.regs.X9 = c₀.regs.X9 :=
  wait_fifo_empty_exec c1Cfg_ok hpc hnt hnp him hready
    (by decide) (by decide) (by decide) (by decide)

theorem c2_wait_fifo_empty_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    (hpc : c₀.pc = 0x4c#32) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (him : ImemMatchesImage (sh₀.imems.get c2Cfg.cid) c2Cfg.img)
    (hready : (c2Cfg.waitMask &&& sh₀.aggregatedEvents) ≠ 0#32) :
    ∃ c₁ : BioCoreState,
      (∀ clks : List (BitVec 30), clks.length = 4 →
        CoreIoExec c2Cfg.cid c₀ sh₀ clks c₁ sh₀
          [.evWait c2Cfg.waitMask sh₀.aggregatedEvents]
          [0x4c#32, 0x50#32, 0x54#32, 0x56#32]) ∧
      c₁.pc = 0x20#32 ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = c₀.regs.X2 ∧ c₁.regs.X3 = c₀.regs.X3 ∧
      c₁.regs.X4 = c₀.regs.X4 ∧ c₁.regs.X8 = c₀.regs.X8 ∧ c₁.regs.X9 = c₀.regs.X9 :=
  wait_fifo_empty_exec c2Cfg_ok hpc hnt hnp him hready
    (by decide) (by decide) (by decide) (by decide)

/-! ## 2. `.L_do_barrier` (Core 1 1-Phase `0x58` & Core 2 2-Phase `0x64`) -/

/-- Exact 11-step `CoreIoExec` for Core 1's `.L_do_barrier` (`0x58 → ra`), asserting
`evSet (1 <<< p)`, waiting on `evWait (4 <<< p)`, and flipping `phase := p ^^^ 3` at `0(sp)`. -/
theorem c1_do_barrier_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    (hpc : c₀.pc = 0x58#32) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit)
    (him : ImemMatchesImage (sh₀.imems.get c1Cfg.cid) c1Cfg.img)
    (hph : phase = 0 ∨ phase = 3)
    (hsp : bioReadWord32 c1Cfg.cid sh₀ spInit = BitVec.ofNat 32 phase)
    (hwait : ((4#32 <<< phase) &&&
      ({ sh₀ with eventBits := sh₀.eventBits ||| (1#24 <<< phase) }).aggregatedEvents) ≠ 0#32) :
    let m1 : BitVec 24 := 1#24 <<< phase
    let m4 : BitVec 32 := 4#32 <<< phase
    let shSet := { sh₀ with eventBits := sh₀.eventBits ||| m1 }
    let sh₁ := bioWriteWord32 c1Cfg.cid shSet spInit (BitVec.ofNat 32 (phase ^^^ 3))
    ∃ c₁ : BioCoreState,
      (∀ clks : List (BitVec 30), clks.length = 11 →
        CoreIoExec c1Cfg.cid c₀ sh₀ clks c₁ sh₁
          [.evSet m1, .evWait m4 shSet.aggregatedEvents]
          [0x58#32, 0x5a#32, 0x5c#32, 0x60#32, 0x62#32, 0x64#32, 0x68#32,
           0x6a#32, 0x6c#32, 0x70#32, 0x72#32]) ∧
      c₁.pc = c₀.regs.X1 &&& ~~~1#32 ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X1 = c₀.regs.X1 ∧ c₁.regs.X2 = spInit ∧ c₁.regs.X3 = c₀.regs.X3 ∧
      c₁.regs.X4 = c₀.regs.X4 ∧ c₁.regs.X8 = c₀.regs.X8 ∧ c₁.regs.X9 = c₀.regs.X9 ∧
      ImemMatchesImage (sh₁.imems.get c1Cfg.cid) c1Cfg.img ∧
      bioReadWord32 c1Cfg.cid sh₁ spInit = BitVec.ofNat 32 (phase ^^^ 3) ∧
      readBioWords c1Cfg.cid sh₁ polyABase 128 = readBioWords c1Cfg.cid sh₀ polyABase 128 ∧
      readBioWords c1Cfg.cid sh₁ vecBufBase 128 = readBioWords c1Cfg.cid sh₀ vecBufBase 128 := by
  dsimp only
  have hpm : phase % 32 = phase := by rcases hph with rfl | rfl <;> decide
  have hm1 : (1#32 <<< phase).extractLsb' 0 24 = 1#24 <<< phase := by
    rcases hph with rfl | rfl <;> decide
  have hxor : BitVec.ofNat 32 phase ^^^ 3#32 = BitVec.ofNat 32 (phase ^^^ 3) := by
    rcases hph with rfl | rfl <;> decide
  let preOps : List (Nat × Operation × Nat) :=
    [(0x58, .LW .x10 ⟨.x2, .int64 0⟩, 2),
     (0x5a, .ADDI .x11 .x0 (.int64 1), 2),
     (0x5c, .SLL .x11 .x11 .x10, 4)]
  let midOps : List (Nat × Operation × Nat) :=
    [(0x62, .ADDI .x11 .x0 (.int64 4), 2),
     (0x64, .SLL .x11 .x11 .x10, 4),
     (0x68, .ADD .x27 .x0 .x11, 2)]
  let postOps : List (Nat × Operation × Nat) :=
    [(0x6c, .XORI .x10 .x10 (.int64 3), 4),
     (0x70, .SW .x10 ⟨.x2, .int64 0⟩, 2),
     (0x72, .JALR .x0 .x1 (.int64 0), 2)]
  have hpm' : (BitVec.ofNat 32 phase).toNat % 32 = phase := by
    rcases hph with rfl | rfl <;> decide
  let cP1 : BioCoreState :=
    { c₀ with pc := 0x5a#32, regs := { c₀.regs with X10 := BitVec.ofNat 32 phase } }
  let cP2 : BioCoreState :=
    { c₀ with pc := 0x5c#32, regs := { c₀.regs with X10 := BitVec.ofNat 32 phase, X11 := 1#32 } }
  let cPre : BioCoreState :=
    { c₀ with
      pc := 0x60#32,
      regs := { c₀.regs with X10 := BitVec.ofNat 32 phase, X11 := 1#32 <<< phase } }
  have hPreEv : evalBioBlockSafe c1Cfg.cid spInit.toNat preOps c₀ sh₀ = some (cPre, sh₀) :=
    evalBioBlockSafe_cons (c₁ := cP1) hpc (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpc, bioGetReg_x2, hx2, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
        BitVec.add_zero, hsp, bioSetReg_x10,
        show (0x58#32 + 2#32 &&& ~~~1#32) = 0x5a#32 by decide]; rfl) <|
    evalBioBlockSafe_cons (c₁ := cP2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, show (0#32 + (1 : Int64).toBitVec.setWidth 32) = 1#32 by decide,
        bioSetReg_x11, show (0x5a#32 + 2#32 &&& ~~~1#32) = 0x5c#32 by decide]; rfl) <|
    evalBioBlockSafe_cons (c₁ := cPre) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x11, bioGetReg_x10]
      have h10 : cP2.regs.X10 = BitVec.ofNat 32 phase := rfl
      have h11 : cP2.regs.X11 = 1#32 := rfl
      rw [h10, h11, hpm', bioSetReg_x11,
        show (0x5c#32 + 4#32 &&& ~~~1#32) = 0x60#32 by decide]; rfl)
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hPre, _, _, _⟩ := coreIoExec_bioBlock c1Cfg_ok preOps hnt hnp him (by decide) hPreEv
  let shSet : BioSharedState := { sh₀ with eventBits := sh₀.eventBits ||| (1#24 <<< phase) }
  let cAfterSet : BioCoreState := { cPre with pc := 0x62#32 }
  have hSet : ∀ clks, clks.length = 1 →
      CoreIoExec c1Cfg.cid cPre sh₀ clks cAfterSet shSet
        [.evSet (1#24 <<< phase)] [0x60#32] := by
    have h := coreIoExec_evSet_at c1Cfg_ok 0x60 2 (c := cPre) (sh := sh₀) (rs := .x11)
      rfl hnt hnp him (by decide) (by decide)
    have hr11 : cPre.regs.get .x11 = 1#32 <<< phase := rfl
    rw [hr11, hm1] at h
    exact h
  let cM1 : BioCoreState :=
    { c₀ with pc := 0x64#32, regs := { c₀.regs with X10 := BitVec.ofNat 32 phase, X11 := 4#32 } }
  let cM2 : BioCoreState :=
    { c₀ with
      pc := 0x68#32,
      regs := { c₀.regs with X10 := BitVec.ofNat 32 phase, X11 := 4#32 <<< phase } }
  let cMid : BioCoreState :=
    { c₀ with
      pc := 0x6a#32,
      regs := { c₀.regs with X10 := BitVec.ofNat 32 phase, X11 := 4#32 <<< phase }, eventMask :=
        4#32 <<< phase }
  have himSet : ImemMatchesImage (shSet.imems.get c1Cfg.cid) c1Cfg.img := him
  have hMidEv : evalBioBlockSafe c1Cfg.cid spInit.toNat midOps cAfterSet shSet =
    some (cMid, shSet) :=
    evalBioBlockSafe_cons (c₁ := cM1) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, show (0#32 + (4 : Int64).toBitVec.setWidth 32) = 4#32 by decide,
        bioSetReg_x11, show (0x62#32 + 2#32 &&& ~~~1#32) = 0x64#32 by decide]; rfl) <|
    evalBioBlockSafe_cons (c₁ := cM2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x11, bioGetReg_x10]
      have h10 : cM1.regs.X10 = BitVec.ofNat 32 phase := rfl
      have h11 : cM1.regs.X11 = 4#32 := rfl
      rw [h10, h11, hpm', bioSetReg_x11,
        show (0x64#32 + 4#32 &&& ~~~1#32) = 0x68#32 by decide]; rfl) <|
    evalBioBlockSafe_cons (c₁ := cMid) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, bioGetReg_x11]
      have h11 : cM2.regs.X11 = 4#32 <<< phase := rfl
      rw [h11, BitVec.zero_add, bioSetReg_x27,
        show (0x68#32 + 2#32 &&& ~~~1#32) = 0x6a#32 by decide])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hMid, _, _, _⟩ :=
    coreIoExec_bioBlock c1Cfg_ok midOps (c₀ := cAfterSet) hnt hnp himSet (by decide) hMidEv
  let cAfterWait : BioCoreState :=
    { c₀ with pc := 0x6c#32,
              regs := { c₀.regs with X10 := BitVec.ofNat 32 phase, X11 := 4#32 <<< phase,
                                     X12 := shSet.aggregatedEvents },
              eventMask := 4#32 <<< phase }
  have hWait : ∀ clks, clks.length = 1 →
      CoreIoExec c1Cfg.cid cMid shSet clks cAfterWait shSet
        [.evWait (4#32 <<< phase) shSet.aggregatedEvents] [0x6a#32] :=
    coreIoExec_evWait_at c1Cfg_ok 0x6a 2 (c := cMid) (sh := shSet) (rd := .x12)
      rfl hnt hnp himSet (by decide) (by decide) (Or.inr hwait) (by decide)
  let sh₁ := bioWriteWord32 c1Cfg.cid shSet spInit (BitVec.ofNat 32 (phase ^^^ 3))
  let cPo1 : BioCoreState :=
    { c₀ with pc := 0x70#32,
              regs := { c₀.regs with X10 := BitVec.ofNat 32 (phase ^^^ 3), X11 := 4#32 <<< phase,
                                     X12 := shSet.aggregatedEvents },
              eventMask := 4#32 <<< phase }
  let cPo2 : BioCoreState := { cPo1 with pc := 0x72#32 }
  let c₁ : BioCoreState := { cPo1 with pc := c₀.regs.X1 &&& ~~~1#32 }
  have hPostEv : evalBioBlockSafe c1Cfg.cid spInit.toNat postOps cAfterWait shSet =
    some (c₁, sh₁) :=
    evalBioBlockSafe_cons (c₁ := cPo1) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x10]
      have h10 : cAfterWait.regs.X10 = BitVec.ofNat 32 phase := rfl
      rw [h10, show (3 : Int64).toBitVec.setWidth 32 = 3#32 from rfl, hxor, bioSetReg_x10,
        show (0x6c#32 + 4#32 &&& ~~~1#32) = 0x70#32 by decide]; rfl) <|
    evalBioBlockSafe_cons (c₁ := cPo2) (sh₁ := sh₁) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x2, bioGetReg_x10]
      have h2 : cPo1.regs.X2 = spInit := hx2
      have h10 : cPo1.regs.X10 = BitVec.ofNat 32 (phase ^^^ 3) := rfl
      rw [h2, h10, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
        ite_eq_left (Nat.le_refl _), ite_eq_left (by decide : spInit.toNat < 0x1000),
        show (0x70#32 + 2#32 &&& ~~~1#32) = 0x72#32 by decide]) <|
    evalBioBlockSafe_cons (c₁ := c₁) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x1]
      have h1 : cPo2.regs.X1 = c₀.regs.X1 := rfl
      rw [h1, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
        bioSetReg_x0])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hPost, _, _, him₁⟩ :=
    coreIoExec_bioBlock c1Cfg_ok postOps (c₀ := cAfterWait) hnt hnp himSet (by decide) hPostEv
  have hsp₁ : bioReadWord32 c1Cfg.cid sh₁ spInit = BitVec.ofNat 32 (phase ^^^ 3) :=
    bioReadWord32_bioWriteWord32_eq c1Cfg.cid shSet spInit _ (by decide)
  have hpa₁ : readBioWords c1Cfg.cid sh₁ polyABase 128 =
    readBioWords c1Cfg.cid sh₀ polyABase 128 := by
    have h1 := readBioWords_bioWriteWord32_disjoint c1Cfg.cid shSet spInit
      (BitVec.ofNat 32 (phase ^^^ 3)) polyABase 128 (by decide) (by decide) (by decide)
    exact h1.trans
      (readBioWords_withFifoAndEvents c1Cfg.cid sh₀ sh₀.fifos _ polyABase 128 (by decide))
  have hvb₁ : readBioWords c1Cfg.cid sh₁ vecBufBase 128 =
    readBioWords c1Cfg.cid sh₀ vecBufBase 128 := by
    have h1 := readBioWords_bioWriteWord32_disjoint c1Cfg.cid shSet spInit
      (BitVec.ofNat 32 (phase ^^^ 3)) vecBufBase 128 (by decide) (by decide) (by decide)
    exact h1.trans
      (readBioWords_withFifoAndEvents c1Cfg.cid sh₀ sh₀.fifos _ vecBufBase 128 (by decide))
  refine ⟨c₁, fun clks hcl => ?_, rfl, hnt, hnp, rfl, hx2, rfl, rfl, rfl, rfl,
    him₁, hsp₁, hpa₁, hvb₁⟩
  have h12 := coreIoExec_seq hPre hSet
  have h123 := coreIoExec_seq h12 hMid
  have h1234 := coreIoExec_seq h123 hWait
  exact coreIoExec_seq h1234 hPost clks hcl

/-- Exact 15-step `CoreIoExec` for Core 2's `.L_do_barrier` (`0x64 → ra`), waiting on
`evWait (1 <<< p)`, asserting `evSet (2 <<< p)`, waiting on `evWait (4 <<< p)`, and flipping
`phase := p ^^^ 3` at `0(sp)`. -/
theorem c2_do_barrier_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    (hpc : c₀.pc = 0x64#32) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit)
    (him : ImemMatchesImage (sh₀.imems.get c2Cfg.cid) c2Cfg.img)
    (hph : phase = 0 ∨ phase = 3)
    (hsp : bioReadWord32 c2Cfg.cid sh₀ spInit = BitVec.ofNat 32 phase)
    (hwait1 : ((1#32 <<< phase) &&& sh₀.aggregatedEvents) ≠ 0#32)
    (hwait4 : ((4#32 <<< phase) &&&
      ({ sh₀ with eventBits := sh₀.eventBits ||| (2#24 <<< phase) }).aggregatedEvents) ≠ 0#32) :
    let m1 : BitVec 32 := 1#32 <<< phase
    let m2 : BitVec 24 := 2#24 <<< phase
    let m4 : BitVec 32 := 4#32 <<< phase
    let shSet := { sh₀ with eventBits := sh₀.eventBits ||| m2 }
    let sh₁ := bioWriteWord32 c2Cfg.cid shSet spInit (BitVec.ofNat 32 (phase ^^^ 3))
    ∃ c₁ : BioCoreState,
      (∀ clks : List (BitVec 30), clks.length = 15 →
        CoreIoExec c2Cfg.cid c₀ sh₀ clks c₁ sh₁
          [.evWait m1 sh₀.aggregatedEvents, .evSet m2, .evWait m4 shSet.aggregatedEvents]
          [0x64#32, 0x66#32, 0x68#32, 0x6c#32, 0x70#32, 0x72#32, 0x74#32, 0x78#32,
           0x7a#32, 0x7c#32, 0x80#32, 0x82#32, 0x84#32, 0x88#32, 0x8a#32]) ∧
      c₁.pc = c₀.regs.X1 &&& ~~~1#32 ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X1 = c₀.regs.X1 ∧ c₁.regs.X2 = spInit ∧ c₁.regs.X3 = c₀.regs.X3 ∧
      c₁.regs.X4 = c₀.regs.X4 ∧ c₁.regs.X8 = c₀.regs.X8 ∧ c₁.regs.X9 = c₀.regs.X9 ∧
      ImemMatchesImage (sh₁.imems.get c2Cfg.cid) c2Cfg.img ∧
      bioReadWord32 c2Cfg.cid sh₁ spInit = BitVec.ofNat 32 (phase ^^^ 3) ∧
      readBioWords c2Cfg.cid sh₁ polyABase 128 = readBioWords c2Cfg.cid sh₀ polyABase 128 ∧
      readBioWords c2Cfg.cid sh₁ vecBufBase 128 = readBioWords c2Cfg.cid sh₀ vecBufBase 128 := by
  dsimp only
  have hpm : phase % 32 = phase := by rcases hph with rfl | rfl <;> decide
  have hm2 : (2#32 <<< phase).extractLsb' 0 24 = 2#24 <<< phase := by
    rcases hph with rfl | rfl <;> decide
  have hxor : BitVec.ofNat 32 phase ^^^ 3#32 = BitVec.ofNat 32 (phase ^^^ 3) := by
    rcases hph with rfl | rfl <;> decide
  let b1Ops : List (Nat × Operation × Nat) :=
    [(0x64, .LW .x10 ⟨.x2, .int64 0⟩, 2),
     (0x66, .ADDI .x11 .x0 (.int64 1), 2),
     (0x68, .SLL .x11 .x11 .x10, 4),
     (0x6c, .ADDI .x27 .x11 (.int64 0), 4)]
  let b2Ops : List (Nat × Operation × Nat) :=
    [(0x72, .ADDI .x11 .x0 (.int64 2), 2),
     (0x74, .SLL .x11 .x11 .x10, 4)]
  let b3Ops : List (Nat × Operation × Nat) :=
    [(0x7a, .ADDI .x11 .x0 (.int64 4), 2),
     (0x7c, .SLL .x11 .x11 .x10, 4),
     (0x80, .ADD .x27 .x0 .x11, 2)]
  let b4Ops : List (Nat × Operation × Nat) :=
    [(0x84, .XORI .x10 .x10 (.int64 3), 4),
     (0x88, .SW .x10 ⟨.x2, .int64 0⟩, 2),
     (0x8a, .JALR .x0 .x1 (.int64 0), 2)]
  have hpm' : (BitVec.ofNat 32 phase).toNat % 32 = phase := by
    rcases hph with rfl | rfl <;> decide
  let c1a : BioCoreState :=
    { c₀ with pc := 0x66#32, regs := { c₀.regs with X10 := BitVec.ofNat 32 phase } }
  let c1b : BioCoreState :=
    { c₀ with pc := 0x68#32, regs := { c₀.regs with X10 := BitVec.ofNat 32 phase, X11 := 1#32 } }
  let c1c : BioCoreState :=
    { c₀ with
      pc := 0x6c#32,
      regs := { c₀.regs with X10 := BitVec.ofNat 32 phase, X11 := 1#32 <<< phase } }
  let cB1 : BioCoreState :=
    { c₀ with
      pc := 0x70#32,
      regs := { c₀.regs with X10 := BitVec.ofNat 32 phase, X11 := 1#32 <<< phase }, eventMask :=
        1#32 <<< phase }
  have hB1Ev : evalBioBlockSafe c2Cfg.cid spInit.toNat b1Ops c₀ sh₀ = some (cB1, sh₀) :=
    evalBioBlockSafe_cons (c₁ := c1a) hpc (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [hpc, bioGetReg_x2, hx2, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
        BitVec.add_zero, hsp, bioSetReg_x10,
        show (0x64#32 + 2#32 &&& ~~~1#32) = 0x66#32 by decide]; rfl) <|
    evalBioBlockSafe_cons (c₁ := c1b) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, show (0#32 + (1 : Int64).toBitVec.setWidth 32) = 1#32 by decide,
        bioSetReg_x11, show (0x66#32 + 2#32 &&& ~~~1#32) = 0x68#32 by decide]; rfl) <|
    evalBioBlockSafe_cons (c₁ := c1c) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x11, bioGetReg_x10]
      have h10 : c1b.regs.X10 = BitVec.ofNat 32 phase := rfl
      have h11 : c1b.regs.X11 = 1#32 := rfl
      rw [h10, h11, hpm', bioSetReg_x11,
        show (0x68#32 + 4#32 &&& ~~~1#32) = 0x6c#32 by decide]; rfl) <|
    evalBioBlockSafe_cons (c₁ := cB1) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x11]
      have h11 : c1c.regs.X11 = 1#32 <<< phase := rfl
      rw [h11, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
        bioSetReg_x27, show (0x6c#32 + 4#32 &&& ~~~1#32) = 0x70#32 by decide])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hB1, _, _, _⟩ := coreIoExec_bioBlock c2Cfg_ok b1Ops hnt hnp him (by decide) hB1Ev
  let cW1 : BioCoreState :=
    { c₀ with pc := 0x72#32,
              regs := { c₀.regs with X10 := BitVec.ofNat 32 phase, X11 := 1#32 <<< phase,
                                     X12 := sh₀.aggregatedEvents },
              eventMask := 1#32 <<< phase }
  have hW1 : ∀ clks, clks.length = 1 →
      CoreIoExec c2Cfg.cid cB1 sh₀ clks cW1 sh₀
        [.evWait (1#32 <<< phase) sh₀.aggregatedEvents] [0x70#32] :=
    coreIoExec_evWait_at c2Cfg_ok 0x70 2 (c := cB1) (sh := sh₀) (rd := .x12)
      rfl hnt hnp him (by decide) (by decide) (Or.inr hwait1) (by decide)
  let c2a : BioCoreState :=
    { c₀ with pc := 0x74#32,
              regs := { c₀.regs with X10 := BitVec.ofNat 32 phase, X11 := 2#32,
                                     X12 := sh₀.aggregatedEvents },
              eventMask := 1#32 <<< phase }
  let cB2 : BioCoreState :=
    { c₀ with pc := 0x78#32,
              regs := { c₀.regs with X10 := BitVec.ofNat 32 phase, X11 := 2#32 <<< phase,
                                     X12 := sh₀.aggregatedEvents },
              eventMask := 1#32 <<< phase }
  have hB2Ev : evalBioBlockSafe c2Cfg.cid spInit.toNat b2Ops cW1 sh₀ = some (cB2, sh₀) :=
    evalBioBlockSafe_cons (c₁ := c2a) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, show (0#32 + (2 : Int64).toBitVec.setWidth 32) = 2#32 by decide,
        bioSetReg_x11, show (0x72#32 + 2#32 &&& ~~~1#32) = 0x74#32 by decide]; rfl) <|
    evalBioBlockSafe_cons (c₁ := cB2) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x11, bioGetReg_x10]
      have h10 : c2a.regs.X10 = BitVec.ofNat 32 phase := rfl
      have h11 : c2a.regs.X11 = 2#32 := rfl
      rw [h10, h11, hpm', bioSetReg_x11,
        show (0x74#32 + 4#32 &&& ~~~1#32) = 0x78#32 by decide]; rfl)
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hB2, _, _, _⟩ :=
    coreIoExec_bioBlock c2Cfg_ok b2Ops (c₀ := cW1) hnt hnp him (by decide) hB2Ev
  let shSet : BioSharedState := { sh₀ with eventBits := sh₀.eventBits ||| (2#24 <<< phase) }
  let cS2 : BioCoreState := { cB2 with pc := 0x7a#32 }
  have hS2 : ∀ clks, clks.length = 1 →
      CoreIoExec c2Cfg.cid cB2 sh₀ clks cS2 shSet [.evSet (2#24 <<< phase)] [0x78#32] := by
    have h := coreIoExec_evSet_at c2Cfg_ok 0x78 2 (c := cB2) (sh := sh₀) (rs := .x11)
      rfl hnt hnp him (by decide) (by decide)
    have hr11 : cB2.regs.get .x11 = 2#32 <<< phase := rfl
    rw [hr11, hm2] at h
    exact h
  have himSet : ImemMatchesImage (shSet.imems.get c2Cfg.cid) c2Cfg.img := him
  let c3a : BioCoreState :=
    { c₀ with pc := 0x7c#32,
              regs := { c₀.regs with X10 := BitVec.ofNat 32 phase, X11 := 4#32,
                                     X12 := sh₀.aggregatedEvents },
              eventMask := 1#32 <<< phase }
  let c3b : BioCoreState :=
    { c₀ with pc := 0x80#32,
              regs := { c₀.regs with X10 := BitVec.ofNat 32 phase, X11 := 4#32 <<< phase,
                                     X12 := sh₀.aggregatedEvents },
              eventMask := 1#32 <<< phase }
  let cB3 : BioCoreState :=
    { c₀ with pc := 0x82#32,
              regs := { c₀.regs with X10 := BitVec.ofNat 32 phase, X11 := 4#32 <<< phase,
                                     X12 := sh₀.aggregatedEvents },
              eventMask := 4#32 <<< phase }
  have hB3Ev : evalBioBlockSafe c2Cfg.cid spInit.toNat b3Ops cS2 shSet = some (cB3, shSet) :=
    evalBioBlockSafe_cons (c₁ := c3a) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, show (0#32 + (4 : Int64).toBitVec.setWidth 32) = 4#32 by decide,
        bioSetReg_x11, show (0x7a#32 + 2#32 &&& ~~~1#32) = 0x7c#32 by decide]; rfl) <|
    evalBioBlockSafe_cons (c₁ := c3b) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x11, bioGetReg_x10]
      have h10 : c3a.regs.X10 = BitVec.ofNat 32 phase := rfl
      have h11 : c3a.regs.X11 = 4#32 := rfl
      rw [h10, h11, hpm', bioSetReg_x11,
        show (0x7c#32 + 4#32 &&& ~~~1#32) = 0x80#32 by decide]; rfl) <|
    evalBioBlockSafe_cons (c₁ := cB3) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x0, bioGetReg_x11]
      have h11 : c3b.regs.X11 = 4#32 <<< phase := rfl
      rw [h11, BitVec.zero_add, bioSetReg_x27,
        show (0x80#32 + 2#32 &&& ~~~1#32) = 0x82#32 by decide])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hB3, _, _, _⟩ :=
    coreIoExec_bioBlock c2Cfg_ok b3Ops (c₀ := cS2) hnt hnp himSet (by decide) hB3Ev
  let cW4 : BioCoreState :=
    { c₀ with pc := 0x84#32,
              regs := { c₀.regs with X10 := BitVec.ofNat 32 phase, X11 := 4#32 <<< phase,
                                     X12 := shSet.aggregatedEvents },
              eventMask := 4#32 <<< phase }
  have hW4 : ∀ clks, clks.length = 1 →
      CoreIoExec c2Cfg.cid cB3 shSet clks cW4 shSet
        [.evWait (4#32 <<< phase) shSet.aggregatedEvents] [0x82#32] :=
    coreIoExec_evWait_at c2Cfg_ok 0x82 2 (c := cB3) (sh := shSet) (rd := .x12)
      rfl hnt hnp himSet (by decide) (by decide) (Or.inr hwait4) (by decide)
  let sh₁ := bioWriteWord32 c2Cfg.cid shSet spInit (BitVec.ofNat 32 (phase ^^^ 3))
  let c4a : BioCoreState :=
    { c₀ with pc := 0x88#32,
              regs := { c₀.regs with X10 := BitVec.ofNat 32 (phase ^^^ 3), X11 := 4#32 <<< phase,
                                     X12 := shSet.aggregatedEvents },
              eventMask := 4#32 <<< phase }
  let c4b : BioCoreState := { c4a with pc := 0x8a#32 }
  let c₁ : BioCoreState := { c4a with pc := c₀.regs.X1 &&& ~~~1#32 }
  have hB4Ev : evalBioBlockSafe c2Cfg.cid spInit.toNat b4Ops cW4 shSet = some (c₁, sh₁) :=
    evalBioBlockSafe_cons (c₁ := c4a) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x10]
      have h10 : cW4.regs.X10 = BitVec.ofNat 32 phase := rfl
      rw [h10, show (3 : Int64).toBitVec.setWidth 32 = 3#32 from rfl, hxor, bioSetReg_x10,
        show (0x84#32 + 4#32 &&& ~~~1#32) = 0x88#32 by decide]; rfl) <|
    evalBioBlockSafe_cons (c₁ := c4b) (sh₁ := sh₁) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x2, bioGetReg_x10]
      have h2 : c4a.regs.X2 = spInit := hx2
      have h10 : c4a.regs.X10 = BitVec.ofNat 32 (phase ^^^ 3) := rfl
      rw [h2, h10, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
        ite_eq_left (Nat.le_refl _), ite_eq_left (by decide : spInit.toNat < 0x1000),
        show (0x88#32 + 2#32 &&& ~~~1#32) = 0x8a#32 by decide]) <|
    evalBioBlockSafe_cons (c₁ := c₁) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x1]
      have h1 : c4b.regs.X1 = c₀.regs.X1 := rfl
      rw [h1, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
        bioSetReg_x0])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hB4, _, _, him₁⟩ :=
    coreIoExec_bioBlock c2Cfg_ok b4Ops (c₀ := cW4) hnt hnp himSet (by decide) hB4Ev
  have hsp₁ : bioReadWord32 c2Cfg.cid sh₁ spInit = BitVec.ofNat 32 (phase ^^^ 3) :=
    bioReadWord32_bioWriteWord32_eq c2Cfg.cid shSet spInit _ (by decide)
  have hpa₁ : readBioWords c2Cfg.cid sh₁ polyABase 128 =
    readBioWords c2Cfg.cid sh₀ polyABase 128 := by
    have h1 := readBioWords_bioWriteWord32_disjoint c2Cfg.cid shSet spInit
      (BitVec.ofNat 32 (phase ^^^ 3)) polyABase 128 (by decide) (by decide) (by decide)
    exact h1.trans
      (readBioWords_withFifoAndEvents c2Cfg.cid sh₀ sh₀.fifos _ polyABase 128 (by decide))
  have hvb₁ : readBioWords c2Cfg.cid sh₁ vecBufBase 128 =
    readBioWords c2Cfg.cid sh₀ vecBufBase 128 := by
    have h1 := readBioWords_bioWriteWord32_disjoint c2Cfg.cid shSet spInit
      (BitVec.ofNat 32 (phase ^^^ 3)) vecBufBase 128 (by decide) (by decide) (by decide)
    exact h1.trans
      (readBioWords_withFifoAndEvents c2Cfg.cid sh₀ sh₀.fifos _ vecBufBase 128 (by decide))
  refine ⟨c₁, fun clks hcl => ?_, rfl, hnt, hnp, rfl, hx2, rfl, rfl, rfl, rfl,
    him₁, hsp₁, hpa₁, hvb₁⟩
  have h1 := coreIoExec_seq hB1 hW1
  have h2 := coreIoExec_seq h1 hB2
  have h3 := coreIoExec_seq h2 hS2
  have h4 := coreIoExec_seq h3 hB3
  have h5 := coreIoExec_seq h4 hW4
  exact coreIoExec_seq h5 hB4 clks hcl

/-! ## 3. CMD 1 (`barrier`), CMD 2/3 (`timer`), CMD 12 (`v_finalize`) -/

/-- **Core 1 CMD 1 (`barrier`, `0x69c → 0x20`, 13 steps):** executes `.L_do_barrier`, flips
`phase := phase ^^^ 3`, and preserves `MlKemCoreInv`. -/
theorem c1_cmd_barrier_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {polyA vecBuf : List (BitVec 32)}
    (hpc : c₀.pc = c1CmdTarget ⟨1, by decide⟩)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = c1RodataBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get c1Cfg.cid) c1Cfg.img)
    (hph : phase = 0 ∨ phase = 3)
    (hsp : bioReadWord32 c1Cfg.cid sh₀ spInit = BitVec.ofNat 32 phase)
    (hpaL : polyA.length = 128) (hvbL : vecBuf.length = 128)
    (hpa : readBioWords c1Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c1Cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hwait : ((4#32 <<< phase) &&&
      ({ sh₀ with eventBits := sh₀.eventBits ||| (1#24 <<< phase) }).aggregatedEvents) ≠ 0#32) :
    let m1 : BitVec 24 := 1#24 <<< phase
    let m4 : BitVec 32 := 4#32 <<< phase
    let shSet := { sh₀ with eventBits := sh₀.eventBits ||| m1 }
    let sh₁ := bioWriteWord32 c1Cfg.cid shSet spInit (BitVec.ofNat 32 (phase ^^^ 3))
    ∃ c₁ : BioCoreState,
      (∀ clks : List (BitVec 30), clks.length = 13 →
        CoreIoExec c1Cfg.cid c₀ sh₀ clks c₁ sh₁
          [.evSet m1, .evWait m4 shSet.aggregatedEvents]
          ([0x69c#32, 0x58#32, 0x5a#32, 0x5c#32, 0x60#32, 0x62#32, 0x64#32, 0x68#32,
            0x6a#32, 0x6c#32, 0x70#32, 0x72#32, 0x6a0#32])) ∧
      MlKemCoreInv c1Cfg.cid c1Cfg.img c1RodataBase c₁ sh₁ (phase ^^^ 3) polyA vecBuf := by
  dsimp only
  let cCall : BioCoreState := { c₀ with pc := 0x58#32, regs := c₀.regs.set .x1 0x6a0#32 }
  have hCall : ∀ clks, clks.length = 1 →
      CoreIoExec c1Cfg.cid c₀ sh₀ clks cCall sh₀ [] [0x69c#32] :=
    coreIoExec_pureStep_at c1Cfg_ok 0x69c (.JAL .x1 (.int64 (-1604))) 4 hpc hnt hnp him
      (by decide) (by dsimp only [evalBioOp]; rw [hpc, bioSetReg_x1]; rfl)
  obtain ⟨cRet, hBar, hpcR, hntR, hnpR, _, hx2R, hx3R, hx4R, hx8R, hx9R, himR, hspR, hpaR, hvbR⟩ :=
    c1_do_barrier_exec (c₀ := cCall) rfl hnt hnp hx2 him hph hsp hwait
  have hpc6a0 : cRet.pc = 0x6a0#32 := by
    rw [hpcR]; dsimp only [cCall, BioRegs.set]; decide
  let sh₁ := bioWriteWord32 c1Cfg.cid { sh₀ with eventBits := sh₀.eventBits ||| (1#24 <<< phase) }
    spInit (BitVec.ofNat 32 (phase ^^^ 3))
  let c₁ : BioCoreState := { cRet with pc := 0x20#32 }
  have hJmp : ∀ clks, clks.length = 1 →
      CoreIoExec c1Cfg.cid cRet sh₁ clks c₁ sh₁ [] [0x6a0#32] :=
    coreIoExec_pureStep_at c1Cfg_ok 0x6a0 (.JAL .x0 (.int64 (-1664))) 4 hpc6a0 hntR hnpR himR
      (by decide) (by dsimp only [evalBioOp]; rw [hpc6a0, bioSetReg_x0]; rfl)
  refine ⟨c₁, fun clks hcl => ?_, rfl, hntR, hnpR, hx2R, hx3R.trans hx3, hx4R.trans hx4,
    hx8R.trans hx8, hx9R.trans hx9, himR, by rcases hph with rfl | rfl <;> decide,
    hspR, hpaL, hvbL, hpaR.trans hpa, hvbR.trans hvb⟩
  have h12 := coreIoExec_seq hCall hBar
  exact coreIoExec_seq h12 hJmp clks hcl

/-- **Core 2 CMD 1 (`barrier`, `0x6b4 → 0x20`, 17 steps):** executes Core 2's 2-phase
`.L_do_barrier`, flips `phase := phase ^^^ 3`, and preserves `MlKemCoreInv`. -/
theorem c2_cmd_barrier_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {polyA vecBuf : List (BitVec 32)}
    (hpc : c₀.pc = c2CmdTarget ⟨1, by decide⟩)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = c2RodataBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get c2Cfg.cid) c2Cfg.img)
    (hph : phase = 0 ∨ phase = 3)
    (hsp : bioReadWord32 c2Cfg.cid sh₀ spInit = BitVec.ofNat 32 phase)
    (hpaL : polyA.length = 128) (hvbL : vecBuf.length = 128)
    (hpa : readBioWords c2Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c2Cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hwait1 : ((1#32 <<< phase) &&& sh₀.aggregatedEvents) ≠ 0#32)
    (hwait4 : ((4#32 <<< phase) &&&
      ({ sh₀ with eventBits := sh₀.eventBits ||| (2#24 <<< phase) }).aggregatedEvents) ≠ 0#32) :
    let m1 : BitVec 32 := 1#32 <<< phase
    let m2 : BitVec 24 := 2#24 <<< phase
    let m4 : BitVec 32 := 4#32 <<< phase
    let shSet := { sh₀ with eventBits := sh₀.eventBits ||| m2 }
    let sh₁ := bioWriteWord32 c2Cfg.cid shSet spInit (BitVec.ofNat 32 (phase ^^^ 3))
    ∃ c₁ : BioCoreState,
      (∀ clks : List (BitVec 30), clks.length = 17 →
        CoreIoExec c2Cfg.cid c₀ sh₀ clks c₁ sh₁
          [.evWait m1 sh₀.aggregatedEvents, .evSet m2, .evWait m4 shSet.aggregatedEvents]
          ([0x6b4#32, 0x64#32, 0x66#32, 0x68#32, 0x6c#32, 0x70#32, 0x72#32, 0x74#32, 0x78#32,
            0x7a#32, 0x7c#32, 0x80#32, 0x82#32, 0x84#32, 0x88#32, 0x8a#32, 0x6b8#32])) ∧
      MlKemCoreInv c2Cfg.cid c2Cfg.img c2RodataBase c₁ sh₁ (phase ^^^ 3) polyA vecBuf := by
  dsimp only
  let cCall : BioCoreState := { c₀ with pc := 0x64#32, regs := c₀.regs.set .x1 0x6b8#32 }
  have hCall : ∀ clks, clks.length = 1 →
      CoreIoExec c2Cfg.cid c₀ sh₀ clks cCall sh₀ [] [0x6b4#32] :=
    coreIoExec_pureStep_at c2Cfg_ok 0x6b4 (.JAL .x1 (.int64 (-1616))) 4 hpc hnt hnp him
      (by decide) (by dsimp only [evalBioOp]; rw [hpc, bioSetReg_x1]; rfl)
  obtain ⟨cRet, hBar, hpcR, hntR, hnpR, _, hx2R, hx3R, hx4R, hx8R, hx9R, himR, hspR, hpaR, hvbR⟩ :=
    c2_do_barrier_exec (c₀ := cCall) rfl hnt hnp hx2 him hph hsp hwait1 hwait4
  have hpc6b8 : cRet.pc = 0x6b8#32 := by
    rw [hpcR]; dsimp only [cCall, BioRegs.set]; decide
  let sh₁ := bioWriteWord32 c2Cfg.cid { sh₀ with eventBits := sh₀.eventBits ||| (2#24 <<< phase) }
    spInit (BitVec.ofNat 32 (phase ^^^ 3))
  let c₁ : BioCoreState := { cRet with pc := 0x20#32 }
  have hJmp : ∀ clks, clks.length = 1 →
      CoreIoExec c2Cfg.cid cRet sh₁ clks c₁ sh₁ [] [0x6b8#32] :=
    coreIoExec_pureStep_at c2Cfg_ok 0x6b8 (.JAL .x0 (.int64 (-1688))) 4 hpc6b8 hntR hnpR himR
      (by decide) (by dsimp only [evalBioOp]; rw [hpc6b8, bioSetReg_x0]; rfl)
  refine ⟨c₁, fun clks hcl => ?_, rfl, hntR, hnpR, hx2R, hx3R.trans hx3, hx4R.trans hx4,
    hx8R.trans hx8, hx9R.trans hx9, himR, by rcases hph with rfl | rfl <;> decide,
    hspR, hpaL, hvbL, hpaR.trans hpa, hvbR.trans hvb⟩
  have h12 := coreIoExec_seq hCall hBar
  exact coreIoExec_seq h12 hJmp clks hcl

/-- Generic 1-step no-op jump back to `.L_cmd_loop` (`0x20`), proving CMD 2 (`timer_start`),
CMD 3 (`timer_stop`), and CMD 12 (`v_finalize`) on both Core 1 and Core 2. -/
theorem cmd_noop_jmp_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {polyA vecBuf : List (BitVec 32)} (pc : Nat) (imm : Int64)
    (hpc : c₀.pc = BitVec.ofNat 32 pc) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = cfg.roBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hph : phase = 0 ∨ phase = 3)
    (hsp : bioReadWord32 cfg.cid sh₀ spInit = BitVec.ofNat 32 phase)
    (hpaL : polyA.length = 128) (hvbL : vecBuf.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hchk : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes
      pc (.JAL .x0 (.int64 imm)) 4 = true)
    (htgt : (BitVec.ofNat 32 pc + imm.toBitVec.setWidth 32) &&& ~~~1#32 = 0x20#32) :
    let c₁ := { c₀ with pc := 0x20#32 }
    (∀ clks : List (BitVec 30), clks.length = 1 →
      CoreIoExec cfg.cid c₀ sh₀ clks c₁ sh₀ [] [BitVec.ofNat 32 pc]) ∧
    MlKemCoreInv cfg.cid cfg.img cfg.roBase c₁ sh₀ phase polyA vecBuf := by
  refine ⟨coreIoExec_pureStep_at hok pc (.JAL .x0 (.int64 imm)) 4 hpc hnt hnp him hchk
    (by simp only [evalBioOp, hpc, htgt, bioSetReg_x0]),
    rfl, hnt, hnp, hx2, hx3, hx4, hx8, hx9, him, hph, hsp, hpaL, hvbL, hpa, hvb⟩

/-! ## 4. CMD 5 (`rotate_vec`, Systolic Depth-1 Ring Rotation) -/

/-- Single-word systolic ring-rotation iteration `k → k + 1` (`0 ≤ k < 128`) on EITHER Core 1
or Core 2: reads `VEC_BUF[k]`, pushes it to `cfg.fifoId`, pops `wIn` from `cfg.ringInId`,
writes `VEC_BUF[k] := wIn`, advances pointer `x11 += 4`, and branches back iff `k + 1 < 128`. -/
theorem rotate_vec_iter_exec {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {k : Nat}
    {polyA vecBuf : List (BitVec 32)} {wIn : BitVec 32} {restIn : List (BitVec 32)}
    (hk : k < 128)
    (hpc : c₀.pc = BitVec.ofNat 32 (0x710 + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx11 : c₀.regs.X11 = vecBufBase + BitVec.ofNat 32 (4 * k))
    (hx12 : c₀.regs.X12 = 0x1000#32)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hvbL : vecBuf.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hwOut : (sh₀.fifos.get cfg.fifoId).writable = true)
    (hentIn : (sh₀.fifos.get cfg.ringInId).entries = wIn :: restIn)
    (h0 : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes
      (0x710 + cfg.subrOff) (.LW .x10 ⟨.x11, .int64 0⟩) 4 = true)
    (h1 : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes
      (0x714 + cfg.subrOff) (.ADD (fifoReg cfg.fifoId) .x0 .x10) 2 = true)
    (h2 : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes
      (0x716 + cfg.subrOff) (.ADD .x10 .x0 (fifoReg cfg.ringInId)) 2 = true)
    (h3 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x718 + cfg.subrOff, .SW .x10 ⟨.x11, .int64 0⟩, 2),
       (0x71a + cfg.subrOff, .ADDI .x11 .x11 (.int64 4), 2),
       (0x71c + cfg.subrOff, .BNE .x11 .x12 (.int64 (-12)), 4)] = true) :
    let wOut := vecBuf[k]'(by omega)
    let shPush :=
      { sh₀ with fifos := sh₀.fifos.set cfg.fifoId ((sh₀.fifos.get cfg.fifoId).push wOut) }
    let shPop :=
      { shPush with fifos := shPush.fifos.set cfg.ringInId (shPush.fifos.get cfg.ringInId).pop.2 }
    let sh₁ := bioWriteWord32 cfg.cid shPop (vecBufBase + BitVec.ofNat 32 (4 * k)) wIn
    let nextPc := BitVec.ofNat 32 (if k + 1 < 128 then 0x710 + cfg.subrOff else 0x720 + cfg.subrOff)
    ∃ c₁ : BioCoreState,
      (∀ clks : List (BitVec 30), clks.length = 6 →
        CoreIoExec cfg.cid c₀ sh₀ clks c₁ sh₁
          [.fifoPush cfg.fifoId wOut, .fifoPop cfg.ringInId wIn]
          [BitVec.ofNat 32 (0x710 + cfg.subrOff), BitVec.ofNat 32 (0x714 + cfg.subrOff),
           BitVec.ofNat 32 (0x716 + cfg.subrOff), BitVec.ofNat 32 (0x718 + cfg.subrOff),
           BitVec.ofNat 32 (0x71a + cfg.subrOff), BitVec.ofNat 32 (0x71c + cfg.subrOff)]) ∧
      c₁.pc = nextPc ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = c₀.regs.X3 ∧ c₁.regs.X4 = c₀.regs.X4 ∧
      c₁.regs.X8 = c₀.regs.X8 ∧ c₁.regs.X9 = c₀.regs.X9 ∧
      c₁.regs.X11 = vecBufBase + BitVec.ofNat 32 (4 * (k + 1)) ∧ c₁.regs.X12 = 0x1000#32 ∧
      ImemMatchesImage (sh₁.imems.get cfg.cid) cfg.img ∧
      bioReadWord32 cfg.cid sh₁ spInit = bioReadWord32 cfg.cid sh₀ spInit ∧
      readBioWords cfg.cid sh₁ polyABase 128 = polyA ∧
      readBioWords cfg.cid sh₁ vecBufBase 128 = vecBuf.set k wIn := by
  dsimp only
  have hSubLt : cfg.subrOff < 0x1000 := by
    have htf := hok.textFit
    rw [packHalfwordsToWords32_length] at htf
    have := hok.maxBytesEq
    unfold checkBioOpAt at h0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
    omega
  have hEv : ∀ d, d % 2 = 0 → d < 32 →
      (BitVec.ofNat 32 (0x710 + cfg.subrOff + d) &&& ~~~1#32) =
        BitVec.ofNat 32 (0x710 + cfg.subrOff + d) := fun d hd hdlt => by
    have hse := hok.subrOffEven
    have hmod : (BitVec.ofNat 32 (0x710 + cfg.subrOff + d)).toNat % 2 = 0 := by
      simp [BitVec.toNat_ofNat]; omega
    wnf_omega
  have hAddrK : (vecBufBase + BitVec.ofNat 32 (4 * k)).toNat = 0xe00 + 4 * k := by
    simp [vecBufBase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hReadK : bioReadWord32 cfg.cid sh₀ (vecBufBase + BitVec.ofNat 32 (4 * k)) =
      vecBuf[k]'(by omega) := by
    rw [← readBioWords_getElem cfg.cid sh₀ vecBufBase hk]
    simp [hvb]
  let wOut := vecBuf[k]'(by omega)
  let cA : BioCoreState :=
    { c₀ with pc := BitVec.ofNat 32 (0x714 + cfg.subrOff), regs := c₀.regs.set .x10 wOut }
  have hs0 : ∀ clks, clks.length = 1 →
      CoreIoExec cfg.cid c₀ sh₀ clks cA sh₀ [] [BitVec.ofNat 32 (0x710 + cfg.subrOff)] :=
    coreIoExec_pureStep_at hok (0x710 + cfg.subrOff) _ 4 hpc hnt hnp him h0 (by
      have hpc1 : (BitVec.ofNat 32 (0x710 + cfg.subrOff) + 4#32) &&& ~~~1#32 =
          BitVec.ofNat 32 (0x714 + cfg.subrOff) := by
        rw [← BitVec.ofNat_add, hEv 4 (by decide) (by decide)]
        congr 1; omega
      dsimp only [evalBioOp]
      rw [hpc, hpc1, bioGetReg_x11, hx11,
        show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero, hReadK,
        bioSetReg_x10])
  let shPush :=
    { sh₀ with fifos := sh₀.fifos.set cfg.fifoId ((sh₀.fifos.get cfg.fifoId).push wOut) }
  let cB : BioCoreState := { cA with pc := BitVec.ofNat 32 (0x716 + cfg.subrOff) }
  have hs1 : ∀ clks, clks.length = 1 →
      CoreIoExec cfg.cid cA sh₀ clks cB shPush
        [.fifoPush cfg.fifoId wOut] [BitVec.ofNat 32 (0x714 + cfg.subrOff)] := by
    have h := coreIoExec_fifoPush_cmv_at hok (0x714 + cfg.subrOff) 2 (c := cA) (sh := sh₀)
      (fid := cfg.fifoId) (rs := .x10) rfl hnt hnp him (by decide) hwOut h1
    have hpc2 : ((BitVec.ofNat 32 (0x714 + cfg.subrOff) &&& ~~~1#32) + 2#32) &&& ~~~1#32 =
        BitVec.ofNat 32 (0x716 + cfg.subrOff) := by
      rw [show 0x714 + cfg.subrOff = 0x710 + cfg.subrOff + 4 by omega,
        hEv 4 (by decide) (by decide), ← BitVec.ofNat_add,
        show 0x710 + cfg.subrOff + 4 + 2 = 0x710 + cfg.subrOff + 6 by omega,
        hEv 6 (by decide) (by decide)]
      congr 1; omega
    have hr10 : cA.regs.get .x10 = wOut := rfl
    rw [hpc2, hr10] at h
    exact h
  have hentInP : (shPush.fifos.get cfg.ringInId).entries = wIn :: restIn := by
    dsimp only [shPush]
    rw [vec4_get_set_ne sh₀.fifos hok.fifoNeRing]
    exact hentIn
  let shPop :=
    { shPush with fifos := shPush.fifos.set cfg.ringInId (shPush.fifos.get cfg.ringInId).pop.2 }
  let cC : BioCoreState :=
    { c₀ with pc := BitVec.ofNat 32 (0x718 + cfg.subrOff), regs := { c₀.regs with X10 := wIn } }
  have hs2 : ∀ clks, clks.length = 1 →
      CoreIoExec cfg.cid cB shPush clks cC shPop
        [.fifoPop cfg.ringInId wIn] [BitVec.ofNat 32 (0x716 + cfg.subrOff)] := by
    have h := coreIoExec_fifoPop_cmv_at hok (0x716 + cfg.subrOff) 2 (c := cB) (sh := shPush)
      (fid := cfg.ringInId) (rd := .x10) rfl hnt hnp him (by decide) (by decide) hentInP h2
    have hpc3 : ((BitVec.ofNat 32 (0x716 + cfg.subrOff) &&& ~~~1#32) + 2#32) &&& ~~~1#32 =
        BitVec.ofNat 32 (0x718 + cfg.subrOff) := by
      rw [show 0x716 + cfg.subrOff = 0x710 + cfg.subrOff + 6 by omega,
        hEv 6 (by decide) (by decide), ← BitVec.ofNat_add,
        show 0x710 + cfg.subrOff + 6 + 2 = 0x710 + cfg.subrOff + 8 by omega,
        hEv 8 (by decide) (by decide)]
      congr 1; omega
    rw [hpc3] at h
    exact h
  let tailOps : List (Nat × Operation × Nat) :=
    [(0x718 + cfg.subrOff, .SW .x10 ⟨.x11, .int64 0⟩, 2),
     (0x71a + cfg.subrOff, .ADDI .x11 .x11 (.int64 4), 2),
     (0x71c + cfg.subrOff, .BNE .x11 .x12 (.int64 (-12)), 4)]
  let sh₁ := bioWriteWord32 cfg.cid shPop (vecBufBase + BitVec.ofNat 32 (4 * k)) wIn
  let nextPc := BitVec.ofNat 32 (if k + 1 < 128 then 0x710 + cfg.subrOff else 0x720 + cfg.subrOff)
  have hAdd4 : vecBufBase + BitVec.ofNat 32 (4 * k) + 4#32 =
      vecBufBase + BitVec.ofNat 32 (4 * (k + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp [vecBufBase, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hBne : (vecBufBase + BitVec.ofNat 32 (4 * (k + 1)) != 0x1000#32) = decide (k + 1 < 128) := by
    by_cases hlt : k + 1 < 128
    · simp only [hlt, decide_true, bne_iff_ne, ne_eq]
      intro h
      have h1 := congrArg BitVec.toNat h
      simp [vecBufBase, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
      omega
    · have heq : k = 127 := by omega
      subst heq
      decide
  let cT1 : BioCoreState := { cC with pc := BitVec.ofNat 32 (0x71a + cfg.subrOff) }
  let cT2 : BioCoreState :=
    { c₀ with pc := BitVec.ofNat 32 (0x71c + cfg.subrOff),
              regs :=
                { c₀.regs with
                  X10 := wIn, X11 := vecBufBase +
                  BitVec.ofNat 32 (4 * (k + 1)) } }
  let c₁ : BioCoreState := { cT2 with pc := nextPc }
  have hTailEv : evalBioBlockSafe cfg.cid spInit.toNat tailOps cC shPop = some (c₁, sh₁) := by
    have hse := hok.subrOffEven
    have hpc8a : (BitVec.ofNat 32 (0x718 + cfg.subrOff) + 2#32) &&& ~~~1#32 =
        BitVec.ofNat 32 (0x71a + cfg.subrOff) := by
      have h := bv32_nextPc_even (0x718 + cfg.subrOff) 2 (by omega) (by decide) (by omega)
      simpa [show 0x718 + cfg.subrOff + 2 = 0x71a + cfg.subrOff by omega] using h
    have hpcac : (BitVec.ofNat 32 (0x71a + cfg.subrOff) + 2#32) &&& ~~~1#32 =
        BitVec.ofNat 32 (0x71c + cfg.subrOff) := by
      have h := bv32_nextPc_even (0x71a + cfg.subrOff) 2 (by omega) (by decide) (by omega)
      simpa [show 0x71a + cfg.subrOff + 2 = 0x71c + cfg.subrOff by omega] using h
    have hpcT : (BitVec.ofNat 32 (0x71c + cfg.subrOff) +
        ((-12 : Int64).toBitVec.setWidth 32)) &&& ~~~1#32 =
        BitVec.ofNat 32 (0x710 + cfg.subrOff) := by
      have h := bv32_pc_sub12 (0x71c + cfg.subrOff) (by omega) (by omega) (by omega)
      simpa [show 0x71c + cfg.subrOff - 12 = 0x710 + cfg.subrOff by omega] using h
    have hpcF : (BitVec.ofNat 32 (0x71c + cfg.subrOff) + 4#32) &&& ~~~1#32 =
        BitVec.ofNat 32 (0x720 + cfg.subrOff) := by
      have h := bv32_nextPc_even (0x71c + cfg.subrOff) 4 (by omega) (by decide) (by omega)
      simpa [show 0x71c + cfg.subrOff + 4 = 0x720 + cfg.subrOff by omega] using h
    have hS1 : evalBioOpSafe cfg.cid spInit.toNat (.SW .x10 ⟨.x11, .int64 0⟩) 2 cC shPop =
        some (cT1, sh₁) := by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x11, bioGetReg_x10]
      have h11 : cC.regs.X11 = vecBufBase + BitVec.ofNat 32 (4 * k) := hx11
      have h10 : cC.regs.X10 = wIn := rfl
      rw [h11, h10, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
        ite_eq_left (by rw [hAddrK]; simp [spInit]; omega),
        ite_eq_left (by rw [hAddrK]; omega),
        show cC.pc = BitVec.ofNat 32 (0x718 + cfg.subrOff) from rfl, hpc8a]
    have hS2 : evalBioOpSafe cfg.cid spInit.toNat (.ADDI .x11 .x11 (.int64 4)) 2 cT1 sh₁ =
        some (cT2, sh₁) := by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x11]
      have h11 : cT1.regs.X11 = vecBufBase + BitVec.ofNat 32 (4 * k) := hx11
      rw [h11, show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl, hAdd4, bioSetReg_x11,
        show cT1.pc = BitVec.ofNat 32 (0x71a + cfg.subrOff) from rfl, hpcac]
      rfl
    have hS3 : evalBioOpSafe cfg.cid spInit.toNat (.BNE .x11 .x12 (.int64 (-12))) 4 cT2 sh₁ =
        some (c₁, sh₁) := by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x11, bioGetReg_x12]
      have h11 : cT2.regs.X11 = vecBufBase + BitVec.ofNat 32 (4 * (k + 1)) := rfl
      have h12 : cT2.regs.X12 = 0x1000#32 := hx12
      rw [h11, h12, hBne, show cT2.pc = BitVec.ofNat 32 (0x71c + cfg.subrOff) from rfl]
      by_cases hlt : k + 1 < 128
      · simp only [hlt, decide_true, ↓reduceIte, hpcT, c₁, nextPc]
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, hpcF, c₁, nextPc]
    exact evalBioBlockSafe_cons (c₁ := cT1) (sh₁ := sh₁) rfl hS1 <|
      evalBioBlockSafe_cons (c₁ := cT2) (sh₁ := sh₁) rfl hS2 <|
      evalBioBlockSafe_cons (c₁ := c₁) (sh₁ := sh₁) rfl hS3
      (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hTail, _, _, him₁⟩ :=
    coreIoExec_bioBlock hok tailOps (c₀ := cC) (sh₀ := shPop) hnt hnp him h3 hTailEv
  have hsp₁ : bioReadWord32 cfg.cid sh₁ spInit = bioReadWord32 cfg.cid sh₀ spInit :=
    (bioReadWord32_bioWriteWord32_ne cfg.cid shPop (vecBufBase + BitVec.ofNat 32 (4 * k))
      spInit wIn (by rw [hAddrK]; omega) (by decide)
      (by rw [hAddrK]; simp [spInit]; omega)).trans
      (bioReadWord32_withFifoAndEvents cfg.cid sh₀ shPop.fifos sh₀.eventBits spInit (by decide))
  have hpa₁ : readBioWords cfg.cid sh₁ polyABase 128 = polyA := by
    have h1 := readBioWords_bioWriteWord32_disjoint cfg.cid shPop
      (vecBufBase + BitVec.ofNat 32 (4 * k)) wIn polyABase 128
      (by rw [hAddrK]; omega) (by decide) (by rw [hAddrK]; simp [polyABase]; omega)
    exact h1.trans
      ((readBioWords_withFifoAndEvents cfg.cid sh₀ shPop.fifos sh₀.eventBits polyABase 128
      (by decide)).trans hpa)
  have hvb₁ : readBioWords cfg.cid sh₁ vecBufBase 128 = vecBuf.set k wIn := by
    have h1 := readBioWords_bioWriteWord32_set cfg.cid shPop vecBufBase 128 k wIn
      (by decide) (by decide) hk
    have h2 : readBioWords cfg.cid shPop vecBufBase 128 = vecBuf :=
      (readBioWords_withFifoAndEvents cfg.cid sh₀ shPop.fifos sh₀.eventBits vecBufBase 128
        (by decide)).trans hvb
    rw [h1, h2]
  refine ⟨c₁, fun clks hcl => ?_, rfl, hnt, hnp, hx2, rfl, rfl, rfl, rfl, rfl, hx12,
    him₁, hsp₁, hpa₁, hvb₁⟩
  have h01 := coreIoExec_seq hs0 hs1
  have h012 := coreIoExec_seq h01 hs2
  exact coreIoExec_seq h012 hTail clks hcl

/-- Full 128-word systolic ring-rotation loop (`CoreStreamExec`) on Core 1 or Core 2:
streams out all 128 old words of `VEC_BUF` to `cfg.fifoId` and replaces `VEC_BUF` with `inWords`. -/
theorem rotate_vec_loop_stream {cfg : MlKemCoreCfg} (hok : MlKemCfgOk cfg)
    (k : Nat) (hk : k ≤ 128)
    {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {polyA curVec inWords : List (BitVec 32)}
    (hpc : c₀.pc = BitVec.ofNat 32 (0x710 + cfg.subrOff))
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx11 : c₀.regs.X11 = vecBufBase + BitVec.ofNat 32 (4 * k))
    (hx12 : c₀.regs.X12 = 0x1000#32)
    (him : ImemMatchesImage (sh₀.imems.get cfg.cid) cfg.img)
    (hcurL : curVec.length = 128) (hinL : inWords.length = 128)
    (hpa : readBioWords cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords cfg.cid sh₀ vecBufBase 128 = curVec)
    (h0 : checkBioOpAt (imgHwChunks cfg.img) cfg.maxBytes
      (0x710 + cfg.subrOff) (.LW .x10 ⟨.x11, .int64 0⟩) 4 = true)
    (h1 : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes
      (0x714 + cfg.subrOff) (.ADD (fifoReg cfg.fifoId) .x0 .x10) 2 = true)
    (h2 : checkBioIoAt (imgHwChunks cfg.img) cfg.maxBytes
      (0x716 + cfg.subrOff) (.ADD .x10 .x0 (fifoReg cfg.ringInId)) 2 = true)
    (h3 : checkBioBlock (imgHwChunks cfg.img) cfg.maxBytes
      [(0x718 + cfg.subrOff, .SW .x10 ⟨.x11, .int64 0⟩, 2),
       (0x71a + cfg.subrOff, .ADDI .x11 .x11 (.int64 4), 2),
       (0x71c + cfg.subrOff, .BNE .x11 .x12 (.int64 (-12)), 4)] = true) :
    let rem := 128 - k
    let ioOps := ((List.range rem).map fun j =>
      [BioIoOp.fifoPush cfg.fifoId (curVec.getD (k + j) 0#32),
       BioIoOp.fifoPop cfg.ringInId (inWords.getD (k + j) 0#32)]).flatten
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      CoreStreamExec cfg.cid c₀ sh₀ ioOps c₁ sh₁ ∧
      (k = 128 → c₁ = c₀ ∧ sh₁ = sh₀) ∧
      (k < 128 → c₁.pc = BitVec.ofNat 32 (0x720 + cfg.subrOff)) ∧
      c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = c₀.regs.X3 ∧ c₁.regs.X4 = c₀.regs.X4 ∧
      c₁.regs.X8 = c₀.regs.X8 ∧ c₁.regs.X9 = c₀.regs.X9 ∧
      ImemMatchesImage (sh₁.imems.get cfg.cid) cfg.img ∧
      bioReadWord32 cfg.cid sh₁ spInit = bioReadWord32 cfg.cid sh₀ spInit ∧
      readBioWords cfg.cid sh₁ polyABase 128 = polyA ∧
      readBioWords cfg.cid sh₁ vecBufBase 128 = curVec.take k ++ inWords.drop k := by
  dsimp only
  induction hrem : 128 - k generalizing k c₀ sh₀ curVec with
  | zero =>
    have hkEq : k = 128 := by omega
    subst hkEq
    refine ⟨c₀, sh₀, .refl _ _, fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by omega),
      hnt, hnp, hx2, rfl, rfl, rfl, rfl, him, rfl, hpa, ?_⟩
    rw [hvb, List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil]
  | succ r ih =>
    have hkLt : k < 128 := by omega
    let wIn := inWords[k]'(by omega)
    let shPrep := withFifoAndEvents sh₀ (fifoWithWord cfg.ringInId wIn) sh₀.eventBits
    have himP : ImemMatchesImage (shPrep.imems.get cfg.cid) cfg.img := him
    have hpaP : readBioWords cfg.cid shPrep polyABase 128 = polyA :=
      (readBioWords_withFifoAndEvents cfg.cid sh₀ _ _ polyABase 128 (by decide)).trans hpa
    have hvbP : readBioWords cfg.cid shPrep vecBufBase 128 = curVec :=
      (readBioWords_withFifoAndEvents cfg.cid sh₀ _ _ vecBufBase 128 (by decide)).trans hvb
    have hwOutP : (shPrep.fifos.get cfg.fifoId).writable = true :=
      fifoWithWord_writable_ne hok.fifoNeRing.symm wIn
    have hentInP : (shPrep.fifos.get cfg.ringInId).entries = [wIn] :=
      fifoWithWord_entries cfg.ringInId wIn
    obtain ⟨cM, hIter, hpcM, hntM, hnpM, hx2M, hx3M, hx4M, hx8M, hx9M, hx11M, hx12M,
      himM, hspM, hpaM, hvbM⟩ :=
      rotate_vec_iter_exec hok hkLt hpc hnt hnp hx2 hx11 hx12 himP hcurL hpaP hvbP
        hwOutP hentInP h0 h1 h2 h3
    have hspM' : bioReadWord32 cfg.cid _ spInit = bioReadWord32 cfg.cid sh₀ spInit :=
      hspM.trans (bioReadWord32_withFifoAndEvents cfg.cid sh₀ _ _ spInit (by decide))
    cases r with
    | zero =>
      have hk127 : k = 127 := by omega
      subst hk127
      have hpcExit : cM.pc = BitVec.ofNat 32 (0x720 + cfg.subrOff) := by simpa using hpcM
      have hOps1 : [BioIoOp.fifoPush cfg.fifoId (curVec[127]'(by omega)),
          BioIoOp.fifoPop cfg.ringInId wIn] =
          ((List.range (0 + 1)).map fun j =>
            [BioIoOp.fifoPush cfg.fifoId (curVec.getD (127 + j) 0#32),
             BioIoOp.fifoPop cfg.ringInId (inWords.getD (127 + j) 0#32)]).flatten := by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : 127 < curVec.length),
          List.getElem?_eq_getElem (by omega : 127 < inWords.length), wIn]
      refine ⟨cM, _, .env (sh₀' := shPrep) rfl rfl (by rw [← hOps1]; exact .of_coreIoExec hIter),
        fun h => absurd h (by omega),
        fun _ => hpcExit, hntM, hnpM, hx2M, hx3M, hx4M, hx8M, hx9M, himM, hspM', hpaM, ?_⟩
      rw [hvbM]
      apply List.ext_getElem (by simp [hcurL, hinL])
      intro i hi _
      simp only [List.length_set, hcurL] at hi
      by_cases hi127 : i = 127
      · subst hi127
        simp [List.getElem_append_right, hcurL, wIn]
      · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by simp [hcurL]; omega),
          List.getElem_take]
    | succ r' =>
      have hk1Lt : k + 1 < 128 := by omega
      have hpcLoop : cM.pc = BitVec.ofNat 32 (0x710 + cfg.subrOff) := by
        simpa [hk1Lt] using hpcM
      obtain ⟨c₁, sh₁, hRest, _, hpc1, hnt1, hnp1, hx21, hx31, hx41, hx81, hx91,
        him1, hsp1, hpa1, hvb1⟩ :=
        ih (k + 1) (by omega) hpcLoop hntM hnpM hx2M hx11M hx12M himM (by simp [hcurL])
          hpaM hvbM (by omega)
      have hOpsEq : ([BioIoOp.fifoPush cfg.fifoId (curVec[k]'(by omega)),
            BioIoOp.fifoPop cfg.ringInId wIn] ++
          ((List.range (r' + 1)).map fun j =>
            [BioIoOp.fifoPush cfg.fifoId ((curVec.set k wIn).getD (k + 1 + j) 0#32),
             BioIoOp.fifoPop cfg.ringInId (inWords.getD (k + 1 + j) 0#32)]).flatten) =
          ((List.range (r' + 1 + 1)).map fun j =>
            [BioIoOp.fifoPush cfg.fifoId (curVec.getD (k + j) 0#32),
             BioIoOp.fifoPop cfg.ringInId (inWords.getD (k + j) 0#32)]).flatten := by
        rw [List.range_succ_eq_map (n := r' + 1), List.map_cons, List.flatten_cons]
        congr 1
        · simp [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : k < curVec.length),
            List.getElem?_eq_getElem (by omega : k < inWords.length), wIn]
        · congr 1
          rw [List.map_map]
          apply List.map_congr_left
          intro j hj
          simp only [List.mem_range] at hj
          have hne : k ≠ k + 1 + j := by omega
          have h1 : (curVec.set k wIn).getD (k + 1 + j) 0#32 = curVec.getD (k + (j + 1)) 0#32 := by
            simp only [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by simp [hcurL]; omega : k + 1 +
                j < (curVec.set k wIn).length),
              List.getElem?_eq_getElem (by omega : k + (j + 1) < curVec.length),
              Option.getD_some, List.getElem_set_ne hne]
            congr 1; omega
          have h2 : inWords.getD (k + 1 + j) 0#32 = inWords.getD (k + (j + 1)) 0#32 := by
            rw [Nat.add_assoc, Nat.add_comm 1 j]
          simp only [Function.comp, h1, h2]
      have hCore := CoreStreamExec.core hIter hRest
      rw [hOpsEq] at hCore
      have hStream : CoreStreamExec cfg.cid c₀ sh₀
          ((List.range (r' + 1 + 1)).map fun j =>
            [BioIoOp.fifoPush cfg.fifoId (curVec.getD (k + j) 0#32),
             BioIoOp.fifoPop cfg.ringInId (inWords.getD (k + j) 0#32)]).flatten c₁ sh₁ :=
        .env (sh₀' := shPrep) rfl rfl hCore
      refine ⟨c₁, sh₁, hStream, fun h => absurd h (by omega),
        fun _ => hpc1 hk1Lt, hnt1, hnp1, hx21, hx31.trans hx3M, hx41.trans hx4M,
        hx81.trans hx8M, hx91.trans hx9M, him1, hsp1.trans hspM', hpa1, ?_⟩
      rw [hvb1]
      apply List.ext_getElem (by simp [hcurL, hinL]; omega)
      intro i hi _
      simp only [List.length_append, List.length_take, List.length_drop, List.length_set,
        hcurL, hinL] at hi
      by_cases hik : i < k
      · rw [List.getElem_append_left (by simp [hcurL]; omega), List.getElem_take,
          List.getElem_set_ne (by omega), List.getElem_append_left (by simp [hcurL]; omega),
          List.getElem_take]
      · by_cases hikEq : i = k
        · subst hikEq
          rw [List.getElem_append_left (by simp [hcurL]; omega), List.getElem_take,
            List.getElem_set_self, List.getElem_append_right (by simp [hcurL]; omega),
            List.getElem_drop]
          simp [hcurL, wIn, show min i 128 = i by omega]
        · rw [List.getElem_append_right (by simp [hcurL]; omega), List.getElem_drop,
            List.getElem_append_right (by simp [hcurL]; omega), List.getElem_drop]
          congr 1
          simp [hcurL]
          omega

/-! ## 5. CMD 11 (`ring_sum_intt3`, Core 1 Sender & Core 2 Forwarder/Adder) -/

/-- Core 1 CMD 11 per-word loop iteration (`0x8a8`, `k = 0..127`): loads `POLY_A[k]` and
pushes it to `FIFO1` (`x17`). -/
theorem c1_ring_sum_iter_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {k : Nat}
    {polyA vecBuf : List (BitVec 32)} (hk : k < 128)
    (hpc : c₀.pc = 0x8a8#32) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx11 : c₀.regs.X11 = polyABase + BitVec.ofNat 32 (4 * k))
    (hx12 : c₀.regs.X12 = vecBufBase)
    (him : ImemMatchesImage (sh₀.imems.get c1Cfg.cid) c1Cfg.img)
    (hpaL : polyA.length = 128)
    (hpa : readBioWords c1Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c1Cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hwOut : (sh₀.fifos.get c1Cfg.fifoId).writable = true) :
    let w := polyA[k]'(by omega)
    let sh₁ :=
      { sh₀ with fifos := sh₀.fifos.set c1Cfg.fifoId ((sh₀.fifos.get c1Cfg.fifoId).push w) }
    let nextPc : BitVec 32 := if k + 1 < 128 then 0x8a8#32 else 0x8b4#32
    ∃ c₁ : BioCoreState,
      (∀ clks : List (BitVec 30), clks.length = 4 →
        CoreIoExec c1Cfg.cid c₀ sh₀ clks c₁ sh₁ [.fifoPush c1Cfg.fifoId w]
          [0x8a8#32, 0x8ac#32, 0x8ae#32, 0x8b0#32]) ∧
      c₁.pc = nextPc ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = c₀.regs.X3 ∧ c₁.regs.X4 = c₀.regs.X4 ∧
      c₁.regs.X8 = c₀.regs.X8 ∧ c₁.regs.X9 = c₀.regs.X9 ∧
      c₁.regs.X11 = polyABase + BitVec.ofNat 32 (4 * (k + 1)) ∧ c₁.regs.X12 = vecBufBase ∧
      ImemMatchesImage (sh₁.imems.get c1Cfg.cid) c1Cfg.img ∧
      bioReadWord32 c1Cfg.cid sh₁ spInit = bioReadWord32 c1Cfg.cid sh₀ spInit ∧
      readBioWords c1Cfg.cid sh₁ polyABase 128 = polyA ∧
      readBioWords c1Cfg.cid sh₁ vecBufBase 128 = vecBuf := by
  dsimp only
  have hReadK : bioReadWord32 c1Cfg.cid sh₀ (polyABase + BitVec.ofNat 32 (4 * k)) =
      polyA[k]'(by omega) := by
    rw [← readBioWords_getElem c1Cfg.cid sh₀ polyABase hk]
    simp [hpa]
  let w := polyA[k]'(by omega)
  let cA : BioCoreState := { c₀ with pc := 0x8ac#32, regs := c₀.regs.set .x10 w }
  have hs0 : ∀ clks, clks.length = 1 →
      CoreIoExec c1Cfg.cid c₀ sh₀ clks cA sh₀ [] [0x8a8#32] :=
    coreIoExec_pureStep_at c1Cfg_ok 0x8a8 (.LW .x10 ⟨.x11, .int64 0⟩) 4 hpc hnt hnp him
      (by decide) (by
        dsimp only [evalBioOp]
        rw [hpc, bioGetReg_x11, hx11,
          show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero, hReadK,
          bioSetReg_x10]
        rfl)
  let sh₁ := { sh₀ with fifos := sh₀.fifos.set c1Cfg.fifoId ((sh₀.fifos.get c1Cfg.fifoId).push w) }
  let cB : BioCoreState := { cA with pc := 0x8ae#32 }
  have hs1 : ∀ clks, clks.length = 1 →
      CoreIoExec c1Cfg.cid cA sh₀ clks cB sh₁ [.fifoPush c1Cfg.fifoId w] [0x8ac#32] := by
    have h := coreIoExec_fifoPush_cmv_at c1Cfg_ok 0x8ac 2 (c := cA) (sh := sh₀)
      (fid := c1Cfg.fifoId) (rs := .x10) rfl hnt hnp him (by decide) hwOut (by decide)
    have hr10 : cA.regs.get .x10 = w := rfl
    rw [hr10] at h
    exact h
  let tailOps : List (Nat × Operation × Nat) :=
    [(0x8ae, .ADDI .x11 .x11 (.int64 4), 2),
     (0x8b0, .BNE .x11 .x12 (.int64 (-8)), 4)]
  let nextPc : BitVec 32 := if k + 1 < 128 then 0x8a8#32 else 0x8b4#32
  let c₁ : BioCoreState :=
    { cB with pc := nextPc, regs := cB.regs.set .x11 (polyABase + BitVec.ofNat 32 (4 * (k + 1))) }
  have hAdd4 : polyABase + BitVec.ofNat 32 (4 * k) + 4#32 =
      polyABase + BitVec.ofNat 32 (4 * (k + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hBne : (polyABase + BitVec.ofNat 32 (4 * (k + 1)) != vecBufBase) = decide (k + 1 < 128) := by
    by_cases hlt : k + 1 < 128
    · simp only [hlt, decide_true, bne_iff_ne, ne_eq]
      intro h
      have h1 := congrArg BitVec.toNat h
      simp [polyABase, vecBufBase, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
      omega
    · have heq : k = 127 := by omega
      subst heq
      decide
  have hTailEv : evalBioBlockSafe c1Cfg.cid spInit.toNat tailOps cB sh₁ = some (c₁, sh₁) := by
    simp only [tailOps, evalBioBlockSafe, evalBioOpSafe, evalBioOp, cB, cA,
      beq_self_eq_true, ↓reduceIte, bioGetReg_x11, bioGetReg_x12, bioSetReg_x11,
      show (c₀.regs.set .x10 w).X11 = c₀.regs.X11 from rfl,
      show ((c₀.regs.set .x10 w).set .x11 (polyABase + BitVec.ofNat 32 (4 * (k + 1)))).X11 =
        polyABase + BitVec.ofNat 32 (4 * (k + 1)) from rfl,
      show ((c₀.regs.set .x10 w).set .x11 (polyABase + BitVec.ofNat 32 (4 * (k + 1)))).X12 =
        c₀.regs.X12 from rfl,
      hx11, hx12, hAdd4, show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
      show (0x8ae#32 + 2#32 &&& ~~~1#32) = 0x8b0#32 by decide,
      show (0x8b0#32 + (-8 : Int64).toBitVec.setWidth 32 &&& ~~~1#32) = 0x8a8#32 from
        bv32_pc_sub_imm 0x8b0 8 (by omega) (by omega) (by omega) (by omega),
      show (0x8b0#32 + 4#32 &&& ~~~1#32) = 0x8b4#32 by decide, hBne]
    by_cases hlt : k + 1 < 128
    · simp only [hlt, decide_true, ↓reduceIte, c₁, nextPc]
      rfl
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, c₁, nextPc]
      rfl
  have ⟨hTail, _, _, him₁⟩ :=
    coreIoExec_bioBlock c1Cfg_ok tailOps (c₀ := cB) (sh₀ := sh₁) hnt hnp him (by decide) hTailEv
  refine ⟨c₁, fun clks hcl => ?_, rfl, hnt, hnp, hx2, rfl, rfl, rfl, rfl, rfl, hx12, him₁,
    bioReadWord32_withFifoAndEvents c1Cfg.cid sh₀ _ _ spInit (by decide),
    (readBioWords_withFifoAndEvents c1Cfg.cid sh₀ _ _ polyABase 128 (by decide)).trans hpa,
    (readBioWords_withFifoAndEvents c1Cfg.cid sh₀ _ _ vecBufBase 128 (by decide)).trans hvb⟩
  have h01 := coreIoExec_seq hs0 hs1
  exact coreIoExec_seq h01 hTail clks hcl

/-- Core 2 CMD 11 per-word forwarder iteration (`0x8c8`, `mode ≠ 3`, `k = 0..127`):
pops `wIn` from `FIFO1` (`x17`) and forwards it unchanged to `FIFO2` (`x18`). -/
theorem c2_ring_sum_fwd_iter_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {k : Nat}
    {polyA vecBuf : List (BitVec 32)} {wIn : BitVec 32} {restIn : List (BitVec 32)}
    (hk : k < 128) (hpc : c₀.pc = 0x8c8#32)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx11 : c₀.regs.X11 = polyABase + BitVec.ofNat 32 (4 * k))
    (hx12 : c₀.regs.X12 = vecBufBase)
    (him : ImemMatchesImage (sh₀.imems.get c2Cfg.cid) c2Cfg.img)
    (hpa : readBioWords c2Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c2Cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hentIn : (sh₀.fifos.get c2Cfg.ringInId).entries = wIn :: restIn)
    (hwOut : (sh₀.fifos.get c2Cfg.fifoId).writable = true) :
    let shPop :=
      { sh₀ with fifos := sh₀.fifos.set c2Cfg.ringInId (sh₀.fifos.get c2Cfg.ringInId).pop.2 }
    let sh₁ :=
      { shPop with fifos := shPop.fifos.set c2Cfg.fifoId ((shPop.fifos.get c2Cfg.fifoId).push wIn) }
    let nextPc : BitVec 32 := if k + 1 < 128 then 0x8c8#32 else 0x8d4#32
    ∃ c₁ : BioCoreState,
      (∀ clks : List (BitVec 30), clks.length = 4 →
        CoreIoExec c2Cfg.cid c₀ sh₀ clks c₁ sh₁
          [.fifoPop c2Cfg.ringInId wIn, .fifoPush c2Cfg.fifoId wIn]
          [0x8c8#32, 0x8cc#32, 0x8ce#32, 0x8d0#32]) ∧
      c₁.pc = nextPc ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = c₀.regs.X3 ∧ c₁.regs.X4 = c₀.regs.X4 ∧
      c₁.regs.X8 = c₀.regs.X8 ∧ c₁.regs.X9 = c₀.regs.X9 ∧
      c₁.regs.X11 = polyABase + BitVec.ofNat 32 (4 * (k + 1)) ∧ c₁.regs.X12 = vecBufBase ∧
      ImemMatchesImage (sh₁.imems.get c2Cfg.cid) c2Cfg.img ∧
      bioReadWord32 c2Cfg.cid sh₁ spInit = bioReadWord32 c2Cfg.cid sh₀ spInit ∧
      readBioWords c2Cfg.cid sh₁ polyABase 128 = polyA ∧
      readBioWords c2Cfg.cid sh₁ vecBufBase 128 = vecBuf := by
  dsimp only
  let shPop :=
    { sh₀ with fifos := sh₀.fifos.set c2Cfg.ringInId (sh₀.fifos.get c2Cfg.ringInId).pop.2 }
  let cA : BioCoreState := { c₀ with pc := 0x8cc#32, regs := c₀.regs.set .x10 wIn }
  have hs0 : ∀ clks, clks.length = 1 →
      CoreIoExec c2Cfg.cid c₀ sh₀ clks cA shPop [.fifoPop c2Cfg.ringInId wIn] [0x8c8#32] :=
    coreIoExec_fifoPop_addi_at c2Cfg_ok 0x8c8 4 (c := c₀) (sh := sh₀)
      (fid := c2Cfg.ringInId) (rd := .x10) hpc hnt hnp him (by decide) (by decide) hentIn
        (by decide)
  have hwOutP : (shPop.fifos.get c2Cfg.fifoId).writable = true := by
    dsimp only [shPop]
    rw [vec4_get_set_ne sh₀.fifos (by decide : c2Cfg.ringInId ≠ c2Cfg.fifoId)]
    exact hwOut
  let sh₁ :=
    { shPop with fifos := shPop.fifos.set c2Cfg.fifoId ((shPop.fifos.get c2Cfg.fifoId).push wIn) }
  let cB : BioCoreState := { cA with pc := 0x8ce#32 }
  have hs1 : ∀ clks, clks.length = 1 →
      CoreIoExec c2Cfg.cid cA shPop clks cB sh₁ [.fifoPush c2Cfg.fifoId wIn] [0x8cc#32] := by
    have h := coreIoExec_fifoPush_cmv_at c2Cfg_ok 0x8cc 2 (c := cA) (sh := shPop)
      (fid := c2Cfg.fifoId) (rs := .x10) rfl hnt hnp him (by decide) hwOutP (by decide)
    have hr10 : cA.regs.get .x10 = wIn := rfl
    rw [hr10] at h
    exact h
  let tailOps : List (Nat × Operation × Nat) :=
    [(0x8ce, .ADDI .x11 .x11 (.int64 4), 2),
     (0x8d0, .BNE .x11 .x12 (.int64 (-8)), 4)]
  let nextPc : BitVec 32 := if k + 1 < 128 then 0x8c8#32 else 0x8d4#32
  let c₁ : BioCoreState :=
    { cB with pc := nextPc, regs := cB.regs.set .x11 (polyABase + BitVec.ofNat 32 (4 * (k + 1))) }
  have hAdd4 : polyABase + BitVec.ofNat 32 (4 * k) + 4#32 =
      polyABase + BitVec.ofNat 32 (4 * (k + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hBne : (polyABase + BitVec.ofNat 32 (4 * (k + 1)) != vecBufBase) = decide (k + 1 < 128) := by
    by_cases hlt : k + 1 < 128
    · simp only [hlt, decide_true, bne_iff_ne, ne_eq]
      intro h
      have h1 := congrArg BitVec.toNat h
      simp [polyABase, vecBufBase, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
      omega
    · have heq : k = 127 := by omega
      subst heq
      decide
  have hTailEv : evalBioBlockSafe c2Cfg.cid spInit.toNat tailOps cB sh₁ = some (c₁, sh₁) := by
    simp only [tailOps, evalBioBlockSafe, evalBioOpSafe, evalBioOp, cB, cA,
      beq_self_eq_true, ↓reduceIte, bioGetReg_x11, bioGetReg_x12, bioSetReg_x11,
      show (c₀.regs.set .x10 wIn).X11 = c₀.regs.X11 from rfl,
      show ((c₀.regs.set .x10 wIn).set .x11 (polyABase + BitVec.ofNat 32 (4 * (k + 1)))).X11 =
        polyABase + BitVec.ofNat 32 (4 * (k + 1)) from rfl,
      show ((c₀.regs.set .x10 wIn).set .x11 (polyABase + BitVec.ofNat 32 (4 * (k + 1)))).X12 =
        c₀.regs.X12 from rfl,
      hx11, hx12, hAdd4, show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
      show (0x8ce#32 + 2#32 &&& ~~~1#32) = 0x8d0#32 by decide,
      show (0x8d0#32 + (-8 : Int64).toBitVec.setWidth 32 &&& ~~~1#32) = 0x8c8#32 from
        bv32_pc_sub_imm 0x8d0 8 (by omega) (by omega) (by omega) (by omega),
      show (0x8d0#32 + 4#32 &&& ~~~1#32) = 0x8d4#32 by decide, hBne]
    by_cases hlt : k + 1 < 128
    · simp only [hlt, decide_true, ↓reduceIte, c₁, nextPc]
      rfl
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, c₁, nextPc]
      rfl
  have ⟨hTail, _, _, him₁⟩ :=
    coreIoExec_bioBlock c2Cfg_ok tailOps (c₀ := cB) (sh₀ := sh₁) hnt hnp him (by decide) hTailEv
  refine ⟨c₁, fun clks hcl => ?_, rfl, hnt, hnp, hx2, rfl, rfl, rfl, rfl, rfl, hx12, him₁,
    bioReadWord32_withFifoAndEvents c2Cfg.cid sh₀ _ _ spInit (by decide),
    (readBioWords_withFifoAndEvents c2Cfg.cid sh₀ _ _ polyABase 128 (by decide)).trans hpa,
    (readBioWords_withFifoAndEvents c2Cfg.cid sh₀ _ _ vecBufBase 128 (by decide)).trans hvb⟩
  have h01 := coreIoExec_seq hs0 hs1
  exact coreIoExec_seq h01 hTail clks hcl

/-- Core 2 CMD 11 per-word adder iteration (`0x8dc`, `mode = 3`, `k = 0..127`):
pops `wIn` from `FIFO1` (`x17`), adds `POLY_A[k]` (32-bit word add), and pushes to `FIFO2`. -/
theorem c2_ring_sum_add_iter_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {k : Nat}
    {polyA vecBuf : List (BitVec 32)} {wIn : BitVec 32} {restIn : List (BitVec 32)}
    (hk : k < 128) (hpc : c₀.pc = 0x8dc#32)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx11 : c₀.regs.X11 = polyABase + BitVec.ofNat 32 (4 * k))
    (hx12 : c₀.regs.X12 = vecBufBase)
    (him : ImemMatchesImage (sh₀.imems.get c2Cfg.cid) c2Cfg.img)
    (hpaL : polyA.length = 128)
    (hpa : readBioWords c2Cfg.cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords c2Cfg.cid sh₀ vecBufBase 128 = vecBuf)
    (hentIn : (sh₀.fifos.get c2Cfg.ringInId).entries = wIn :: restIn)
    (hwOut : (sh₀.fifos.get c2Cfg.fifoId).writable = true) :
    let wSum := wIn + polyA[k]'(by omega)
    let shPop :=
      { sh₀ with fifos := sh₀.fifos.set c2Cfg.ringInId (sh₀.fifos.get c2Cfg.ringInId).pop.2 }
    let sh₁ :=
      { shPop with
        fifos := shPop.fifos.set c2Cfg.fifoId ((shPop.fifos.get c2Cfg.fifoId).push wSum)
        }
    let nextPc : BitVec 32 := if k + 1 < 128 then 0x8dc#32 else 0x8ec#32
    ∃ c₁ : BioCoreState,
      (∀ clks : List (BitVec 30), clks.length = 6 →
        CoreIoExec c2Cfg.cid c₀ sh₀ clks c₁ sh₁
          [.fifoPop c2Cfg.ringInId wIn, .fifoPush c2Cfg.fifoId wSum]
          [0x8dc#32, 0x8e0#32, 0x8e2#32, 0x8e4#32, 0x8e6#32, 0x8e8#32]) ∧
      c₁.pc = nextPc ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = c₀.regs.X3 ∧ c₁.regs.X4 = c₀.regs.X4 ∧
      c₁.regs.X8 = c₀.regs.X8 ∧ c₁.regs.X9 = c₀.regs.X9 ∧
      c₁.regs.X11 = polyABase + BitVec.ofNat 32 (4 * (k + 1)) ∧ c₁.regs.X12 = vecBufBase ∧
      ImemMatchesImage (sh₁.imems.get c2Cfg.cid) c2Cfg.img ∧
      bioReadWord32 c2Cfg.cid sh₁ spInit = bioReadWord32 c2Cfg.cid sh₀ spInit ∧
      readBioWords c2Cfg.cid sh₁ polyABase 128 = polyA ∧
      readBioWords c2Cfg.cid sh₁ vecBufBase 128 = vecBuf := by
  dsimp only
  let shPop :=
    { sh₀ with fifos := sh₀.fifos.set c2Cfg.ringInId (sh₀.fifos.get c2Cfg.ringInId).pop.2 }
  let cA : BioCoreState := { c₀ with pc := 0x8e0#32, regs := c₀.regs.set .x10 wIn }
  have hs0 : ∀ clks, clks.length = 1 →
      CoreIoExec c2Cfg.cid c₀ sh₀ clks cA shPop [.fifoPop c2Cfg.ringInId wIn] [0x8dc#32] :=
    coreIoExec_fifoPop_addi_at c2Cfg_ok 0x8dc 4 (c := c₀) (sh := sh₀)
      (fid := c2Cfg.ringInId) (rd := .x10) hpc hnt hnp him (by decide) (by decide) hentIn
        (by decide)
  have hReadK : bioReadWord32 c2Cfg.cid shPop (polyABase + BitVec.ofNat 32 (4 * k)) =
      polyA[k]'(by omega) := by
    have h1 : readBioWords c2Cfg.cid shPop polyABase 128 = polyA :=
      (readBioWords_withFifoAndEvents c2Cfg.cid sh₀ shPop.fifos sh₀.eventBits polyABase 128
        (by decide)).trans hpa
    rw [← readBioWords_getElem c2Cfg.cid shPop polyABase hk]
    simp [h1]
  let wSum := wIn + polyA[k]'(by omega)
  let midOps : List (Nat × Operation × Nat) :=
    [(0x8e0, .LW .x13 ⟨.x11, .int64 0⟩, 2),
     (0x8e2, .ADD .x10 .x10 .x13, 2)]
  let cB : BioCoreState :=
    { c₀ with pc := 0x8e4#32,
              regs := { c₀.regs with X10 := wSum, X13 := polyA[k]'(by omega) } }
  let cM1 : BioCoreState :=
    { c₀ with pc := 0x8e2#32,
              regs := { c₀.regs with X10 := wIn, X13 := polyA[k]'(by omega) } }
  have hMidEv : evalBioBlockSafe c2Cfg.cid spInit.toNat midOps cA shPop = some (cB, shPop) :=
    evalBioBlockSafe_cons (c₁ := cM1) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x11, show cA.regs.X11 = polyABase + BitVec.ofNat 32 (4 * k) from hx11,
        show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero, hReadK,
        bioSetReg_x13, show (0x8e0#32 + 2#32 &&& ~~~1#32) = 0x8e2#32 by decide]; rfl) <|
    evalBioBlockSafe_cons (c₁ := cB) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x10, bioGetReg_x13]
      have h10 : cM1.regs.X10 = wIn := rfl
      have h13 : cM1.regs.X13 = polyA[k]'(by omega) := rfl
      rw [h10, h13, bioSetReg_x10, show (0x8e2#32 + 2#32 &&& ~~~1#32) = 0x8e4#32 by decide]; rfl)
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hMid, _, _, _⟩ :=
    coreIoExec_bioBlock c2Cfg_ok midOps (c₀ := cA) (sh₀ := shPop) hnt hnp him (by decide) hMidEv
  have hwOutP : (shPop.fifos.get c2Cfg.fifoId).writable = true := by
    dsimp only [shPop]
    rw [vec4_get_set_ne sh₀.fifos (by decide : c2Cfg.ringInId ≠ c2Cfg.fifoId)]
    exact hwOut
  let sh₁ :=
    { shPop with fifos := shPop.fifos.set c2Cfg.fifoId ((shPop.fifos.get c2Cfg.fifoId).push wSum) }
  let cC : BioCoreState := { cB with pc := 0x8e6#32 }
  have hs2 : ∀ clks, clks.length = 1 →
      CoreIoExec c2Cfg.cid cB shPop clks cC sh₁ [.fifoPush c2Cfg.fifoId wSum] [0x8e4#32] := by
    have h := coreIoExec_fifoPush_cmv_at c2Cfg_ok 0x8e4 2 (c := cB) (sh := shPop)
      (fid := c2Cfg.fifoId) (rs := .x10) rfl hnt hnp him (by decide) hwOutP (by decide)
    have hr10 : cB.regs.get .x10 = wSum := rfl
    rw [hr10] at h
    exact h
  let tailOps : List (Nat × Operation × Nat) :=
    [(0x8e6, .ADDI .x11 .x11 (.int64 4), 2),
     (0x8e8, .BNE .x11 .x12 (.int64 (-12)), 4)]
  let nextPc : BitVec 32 := if k + 1 < 128 then 0x8dc#32 else 0x8ec#32
  let cT1 : BioCoreState :=
    { c₀ with pc := 0x8e8#32,
              regs := { c₀.regs with X10 := wSum, X11 := polyABase + BitVec.ofNat 32 (4 * (k + 1)),
                                     X13 := polyA[k]'(by omega) } }
  let c₁ : BioCoreState := { cT1 with pc := nextPc }
  have hAdd4 : polyABase + BitVec.ofNat 32 (4 * k) + 4#32 =
      polyABase + BitVec.ofNat 32 (4 * (k + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp [polyABase, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hBne : (polyABase + BitVec.ofNat 32 (4 * (k + 1)) != vecBufBase) = decide (k + 1 < 128) := by
    by_cases hlt : k + 1 < 128
    · simp only [hlt, decide_true, bne_iff_ne, ne_eq]
      intro h
      have h1 := congrArg BitVec.toNat h
      simp [polyABase, vecBufBase, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
      omega
    · have heq : k = 127 := by omega
      subst heq
      decide
  have hTailEv : evalBioBlockSafe c2Cfg.cid spInit.toNat tailOps cC sh₁ = some (c₁, sh₁) :=
    evalBioBlockSafe_cons (c₁ := cT1) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x11, show cC.regs.X11 = polyABase + BitVec.ofNat 32 (4 * k) from hx11,
        show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl, hAdd4, bioSetReg_x11,
        show (0x8e6#32 + 2#32 &&& ~~~1#32) = 0x8e8#32 by decide]; rfl) <|
    evalBioBlockSafe_cons (c₁ := c₁) rfl (by
      dsimp only [evalBioOpSafe, evalBioOp]
      rw [bioGetReg_x11, bioGetReg_x12]
      have h11 : cT1.regs.X11 = polyABase + BitVec.ofNat 32 (4 * (k + 1)) := rfl
      have h12 : cT1.regs.X12 = vecBufBase := hx12
      rw [h11, h12, hBne, show cT1.pc = 0x8e8#32 from rfl]
      by_cases hlt : k + 1 < 128
      · simp only [hlt, decide_true, ↓reduceIte,
          show (0x8e8#32 + (-12 : Int64).toBitVec.setWidth 32 &&& ~~~1#32) = 0x8dc#32 from
            bv32_pc_sub_imm 0x8e8 12 (by omega) (by omega) (by omega) (by omega),
          c₁, nextPc]
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
          show (0x8e8#32 + 4#32 &&& ~~~1#32) = 0x8ec#32 by decide, c₁, nextPc])
    (evalBioBlockSafe_nil _ _ _ _)
  have ⟨hTail, _, _, him₁⟩ :=
    coreIoExec_bioBlock c2Cfg_ok tailOps (c₀ := cC) (sh₀ := sh₁) hnt hnp him (by decide) hTailEv
  refine ⟨c₁, fun clks hcl => ?_, rfl, hnt, hnp, hx2, rfl, rfl, rfl, rfl, rfl, hx12, him₁,
    bioReadWord32_withFifoAndEvents c2Cfg.cid sh₀ _ _ spInit (by decide),
    (readBioWords_withFifoAndEvents c2Cfg.cid sh₀ _ _ polyABase 128 (by decide)).trans hpa,
    (readBioWords_withFifoAndEvents c2Cfg.cid sh₀ _ _ vecBufBase 128 (by decide)).trans hvb⟩
  have h01 := coreIoExec_seq hs0 hMid
  have h012 := coreIoExec_seq h01 hs2
  exact coreIoExec_seq h012 hTail clks hcl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
