/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0SubrLift
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0IoCbd
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0IoDecomp
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0IoEnc12
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0IoComp
import Kraken.RISCV.Regs

/-!
# Core 0 Command Handlers — Basic & NTT/INTT/CBD Commands (`MlKem3Prod.Core0CmdsBasic`)

Zero-Kraken-TCB `CoreIoExec 0` / `Core0HostExec` theorems for 6 Core 0 commands of
`k4_mlkem3_768_prod_c0` (CMD 9 is in `Core0SubrLift`; CMD 5 & 11 are in `Core0CmdsRing`):
1. **CMD 1** `.L_cmd_barrier` (`0x6b0..0x6b8`): `c0_cmd_barrier_exec`.
2. **CMD 2** `.L_cmd_timer_start` (`0x6b8..0x6bc`): `c0_cmd_timer_start_exec`.
3. **CMD 3** `.L_cmd_timer_stop` (`0x6bc..0x6c0`): `c0_cmd_timer_stop_exec`.
4. **CMD 4** `.L_cmd_cbd_ntt` (`0x6c0..0x718`): `c0_cbd_done_exec` & `c0_cmd_cbd_ntt_exec`.
5. **CMD 10** `.L_cmd_intt_cbd_comp` (`0x894..0x8ac`): `c0_cmd_intt_cbd_comp_exec`.
6. **CMD 14** `.L_cmd_decomp_du_ntt_pin` (`0x9f4..0xa04`): `c0_cmd_decomp_du_ntt_pin_exec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Reusable Single-`JAL` Lifter & Address/List Helpers -/

/-- Lift any single `JAL rd off` instruction at `pcNat` (`sz ∈ {2, 4}`, `rd ∈ {x0, x1}`) into
`CoreIoExec 0`, preserving `Core0SramState`, `Core0RegInv`, and all registers `≠ rd`. -/
theorem c0_jal_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st polyA vecBuf : List (BitVec 32)} {pcNat sz tgt : Nat} {off : Int64} {rd : Reg}
    (hs₀ : Core0SramState c₀ sh₀ st polyA vecBuf) (hreg₀ : Core0RegInv c₀.regs)
    (hpc : c₀.pc = BitVec.ofNat 32 pcNat)
    (hsz : sz = 2 ∨ sz = 4) (hhi : pcNat + sz ≤ 2564) (hev : pcNat % 2 = 0)
    (hrd : rd = .x0 ∨ rd = .x1) (htgt : tgt < 2 ^ 32) (htgtEv : tgt % 2 = 0)
    (hpure : c0PcPure (BitVec.ofNat 32 pcNat) = true)
    (hfd : fetchDecode Config.rv32imc (c0Subr pcNat (pcNat + sz)) (BitVec.ofNat 32 pcNat)
      (Int64.ofNat pcNat) = some (sz, ⟨.JAL rd (.int64 off)⟩))
    (heval : @ConstExpr.evalBranchTarget ⟨fun _ => none⟩ (.int64 off)
      ⟨Int64.ofNat pcNat, Int64.ofNat (pcNat + sz)⟩ = Int64.ofNat tgt) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      (∀ clk : BitVec 30, CoreIoExec 0 c₀ sh₀ [clk] c₁ sh₁ [] [BitVec.ofNat 32 pcNat]) ∧
      Core0SramState c₁ sh₁ st polyA vecBuf ∧ Core0RegInv c₁.regs ∧
      c₁.pc = BitVec.ofNat 32 tgt ∧
      (rd = .x1 → c₁.regs.X1 = BitVec.ofNat 32 (pcNat + sz)) ∧
      (∀ r : Reg, r.toNat < 16 → r ≠ rd → c₁.regs.get r = c₀.regs.get r) ∧
      c₁.gpioMask = c₀.gpioMask ∧ c₁.eventMask = c₀.eventMask ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  have hstL := hs₀.2.2.2.1; have hpL := hs₀.2.2.2.2.1; have hvL := hs₀.2.2.2.2.2.1
  have hszLt : pcNat + sz < 2 ^ 32 := by omega
  obtain ⟨c₁, sh₁, st₁, p₁, vb₁, rf₁, hExec, hs₁, hpc₁, hreg₁, hgp₁, hev₁,
      ⟨hstEq, hpEq, hvbEq, hrf1, hrfPres⟩, hf₁, he₁, hfe₁⟩ :=
    c0_lift_subr_pcs (lo := pcNat) (hi := pcNat + sz) (pc₀ := pcNat)
      (ra := BitVec.ofNat 32 tgt) (L := [.fetch (BitVec.ofNat 32 pcNat) sz, .jump])
      (fun rf st₁ p₁ vb₁ => st₁ = st ∧ p₁ = polyA ∧ vb₁ = vecBuf ∧
        (rd = .x1 → rf.get .x1 = BitVec.ofNat 32 (pcNat + sz)) ∧
        ∀ r : Reg, r ≠ rd → rf.get r = c₀.toScratchRegFile.get r)
      (by omega) hhi (by omega) hev
      (fun pc hpc' => by
        simp only [fetchPcsOfLeak, List.mem_singleton] at hpc'
        rwa [hpc'])
      hs₀ hpc
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩
        dsimp only at hregs hmem ⊢
        refine byteStepCT_fetch_nat_step (sz := sz) (ins := ⟨.JAL rd (.int64 off)⟩)
          rfl (by omega) hfd ?_
        bct_norm
        have hbt : (BitVec.setWidth 32 (Int64.ofNat tgt).toBitVec).toNat % 2 = 0 := by
          rw [int64_ofNat_toBitVec, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : tgt < 2 ^ 64), Nat.mod_eq_of_lt htgt]; exact htgtEv
        have hze : Int64.ofBitVec
            (BitVec.zeroExtend 64 (BitVec.setWidth 32 (Int64.ofNat tgt).toBitVec)) =
            Int64.ofNat tgt := by
          apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
          rw [int64_ofNat_toBitVec]
          change ((BitVec.setWidth 32 (BitVec.ofNat 64 tgt)).zeroExtend 64).toNat =
            (BitVec.ofNat 64 tgt).toNat
          simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : tgt < 2 ^ 64), Nat.mod_eq_of_lt htgt]
        have hret : BitVec.setWidth 32 (Int64.ofNat (pcNat + sz)).toBitVec =
            BitVec.ofNat 32 (pcNat + sz) := by
          apply BitVec.eq_of_toNat_eq
          rw [int64_ofNat_toBitVec, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : pcNat + sz < 2 ^ 64), Nat.mod_eq_of_lt hszLt]
        simp only [heval, hbt, ↓reduceIte, hze, Kraken.Effects.All]
        refine .done _ ⟨(int64_ofNat_eq_zeroExtend tgt htgt).symm,
          ⟨st, polyA, vecBuf, hstL, hpL, hvL, hmem, rfl, rfl, rfl,
            fun h1 => by
              subst h1; dsimp only
              rw [RegFile.get_set_same _ (by decide), hret],
            fun r hr => by
              dsimp only
              rw [RegFile.get_set_of_ne _ (Ne.symm hr), hregs]⟩, rfl⟩)
  rw [hstEq, hpEq, hvbEq] at hs₁
  have hrc : ∀ r : Reg, r.toNat < 16 → r ≠ rd → c₁.regs.get r = c₀.regs.get r := fun r hr hne => by
    rw [hreg₁ r hr, hrfPres r hne, c₀.toScratchRegFile_get_lt16 hr]
  have hne : ∀ r : Reg, r.toNat ∈ [2, 3, 4, 8, 9] → r ≠ rd := fun r hr => by
    rcases hrd with rfl | rfl <;> (intro h; subst h; exact absurd hr (by decide))
  exact ⟨c₁, sh₁, fun clk => by simpa [fetchPcsOfLeak] using hExec [clk] rfl, hs₁,
    ⟨(hrc .x2 (by decide) (hne .x2 (by decide))).trans hreg₀.1,
     (hrc .x3 (by decide) (hne .x3 (by decide))).trans hreg₀.2.1,
     (hrc .x4 (by decide) (hne .x4 (by decide))).trans hreg₀.2.2.1,
     (hrc .x8 (by decide) (hne .x8 (by decide))).trans hreg₀.2.2.2.1,
     (hrc .x9 (by decide) (hne .x9 (by decide))).trans hreg₀.2.2.2.2⟩,
    hpc₁, fun h1 => by change c₁.regs.get .x1 = _; rw [hreg₁ .x1 (by decide)]; exact hrf1 h1,
    hrc,
    hgp₁.trans ((hrfPres .x26 (by rcases hrd with rfl | rfl <;> decide)).trans
      c₀.toScratchRegFile_get_x26),
    hev₁.trans ((hrfPres .x27 (by rcases hrd with rfl | rfl <;> decide)).trans
      c₀.toScratchRegFile_get_x27),
    hf₁, he₁, hfe₁⟩

theorem c0_jal32_fd (pcNat : Nat) (off : Int64) (rd : Reg)
    (hhi : pcNat + 4 ≤ 2564) (hev : pcNat % 2 = 0)
    (hlo : ((c0HwAt (pcNat / 2)).extractLsb' 0 2 == 3#2) = true)
    (hdec : decode32 .RV32 (c0HwAt (pcNat / 2 + 1) ++ c0HwAt (pcNat / 2)) =
      some ⟨.JAL rd (.int64 off)⟩) :
    fetchDecode Config.rv32imc (c0Subr pcNat (pcNat + 4)) (BitVec.ofNat 32 pcNat)
      (Int64.ofNat pcNat) = some (4, ⟨.JAL rd (.int64 off)⟩) :=
  fetchDecode_c0Subr_32 pcNat (pcNat + 4) pcNat ⟨.JAL rd (.int64 off)⟩
    (Nat.le_refl _) (Nat.le_refl _) hhi hev hlo hdec

theorem c0_jal16_fd (pcNat : Nat) (off : Int64) (rd : Reg)
    (hhi : pcNat + 2 ≤ 2564) (hev : pcNat % 2 = 0)
    (hlo : ((c0HwAt (pcNat / 2)).extractLsb' 0 2 == 3#2) = false)
    (hdec : decode16 .RV32 (c0HwAt (pcNat / 2)) = some ⟨.JAL rd (.int64 off)⟩) :
    fetchDecode Config.rv32imc (c0Subr pcNat (pcNat + 2)) (BitVec.ofNat 32 pcNat)
      (Int64.ofNat pcNat) = some (2, ⟨.JAL rd (.int64 off)⟩) :=
  fetchDecode_c0Subr_16 pcNat (pcNat + 2) pcNat ⟨.JAL rd (.int64 off)⟩
    (Nat.le_refl _) (Nat.le_refl _) hhi hev hlo hdec

theorem c0_vecBuf_aligned (idx : Nat) (_h : idx < 128) :
    isAligned .W32 (c0VecBufBase + BitVec.ofNat 32 (4 * idx)) = true :=
  isAligned_W32_of_mod4 (by
    simp only [c0VecBufBase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

theorem c0_vecBuf_step (idx : Nat) :
    c0VecBufBase + BitVec.ofNat 32 (4 * idx) + 4#32 =
      c0VecBufBase + BitVec.ofNat 32 (4 * (idx + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2

theorem bne_vecBuf_eq (idx : Nat) (h : idx ≤ 128) :
    (c0VecBufBase + BitVec.ofNat 32 (4 * idx) != c0VecBufBase + 512#32) = (idx != 128) := by
  by_cases he : idx = 128
  · subst he; decide
  · rw [bne_iff_ne.mpr he, bne_iff_ne]
    intro hEq
    have hnat := congrArg BitVec.toNat hEq
    simp only [c0VecBufBase, BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
    omega

/-- Pointwise 32-bit word addition (`zipWith (· + ·)`). -/
def words32Add (a b : List (BitVec 32)) : List (BitVec 32) :=
  List.zipWith (· + ·) a b

theorem words32Add_length (a b : List (BitVec 32)) (ha : a.length = 128) (hb : b.length = 128) :
    (words32Add a b).length = 128 := by
  simp [words32Add, ha, hb]

theorem Core0HostExec.of_single {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    {ops : List BioIoOp} {pc : BitVec 32}
    (h : ∀ clk : BitVec 30, CoreIoExec 0 c₀ sh₀ [clk] c₁ sh₁ ops [pc]) :
    Core0HostExec c₀ sh₀ c₁ sh₁ ops [pc] :=
  Core0HostExec.of_coreIoExec fun clks hcl => by
    rcases clks with _ | ⟨k, _ | _⟩ <;> try (simp at hcl; done)
    exact h k

/-! ## 2. CMD 1 (`.L_cmd_barrier`), CMD 2 (`.L_cmd_timer_start`), CMD 3 (`.L_cmd_timer_stop`) -/

/-- **CMD 1 `.L_cmd_barrier` (`0x6b0..0x6b8`) Pure `CoreIoExec 0` Theorem.** -/
theorem c0_cmd_barrier_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st polyA vecBuf : List (BitVec 32)} {phase : Nat}
    (hs₀ : Core0SramState c₀ sh₀ st polyA vecBuf) (hreg₀ : Core0RegInv c₀.regs)
    (hpc : c₀.pc = 0x6b0#32) (hph : phase = 0 ∨ phase = 3)
    (hst0 : st[0]'(by have := hs₀.2.2.2.1; omega) = BitVec.ofNat 32 phase)
    (hready : (BitVec.ofNat 32 (2 <<< phase) &&& sh₀.aggregatedEvents) ≠ 0#32) :
    let ph' := phase ^^^ 3
    let mClr := BitVec.ofNat 24 (7 <<< ph')
    let mSet := BitVec.ofNat 24 (4 <<< phase)
    let ops : List BioIoOp :=
      [.evWait (BitVec.ofNat 32 (2 <<< phase)) sh₀.aggregatedEvents, .evClr mClr, .evSet mSet]
    let pcs := [0x6b0#32] ++ c0BarrierPcs ++ [0x6b4#32]
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec 0 c₀ sh₀ clks c₁ sh₁ ops pcs) ∧
      Core0SramState c₁ sh₁ (st.set 0 (BitVec.ofNat 32 ph')) polyA vecBuf ∧
      Core0RegInv c₁.regs ∧ c₁.pc = 0x020#32 ∧
      sh₁.fifos = sh₀.fifos ∧
      sh₁.eventBits = (sh₀.eventBits &&& ~~~mClr) ||| mSet ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  dsimp only
  obtain ⟨c1, sh1, h1, hs1, hreg1, hpc1, h1x1, _, _, _, hf1, he1, hfe1⟩ :=
    c0_jal_exec (pcNat := 0x6b0) (sz := 4) (tgt := 0x060) (off := -1616) (rd := .x1)
      hs₀ hreg₀ hpc (Or.inr rfl) (by decide) (by decide) (Or.inr rfl) (by decide) (by decide)
      (by decide) (c0_jal32_fd 0x6b0 (-1616) .x1 (by decide) (by decide) (by decide) (by decide))
      (by decide)
  have hagg1 : sh1.aggregatedEvents = sh₀.aggregatedEvents := by
    unfold BioSharedState.aggregatedEvents; rw [hf1, he1, hfe1]
  obtain ⟨c2, sh2, h2, hs2, hreg2, hpc2, hf2, he2, hfe2⟩ :=
    c0_do_barrier_exec hs1 hreg1 hpc1 (h1x1 rfl) (by decide) hph hst0 (by rw [hagg1]; exact hready)
  obtain ⟨c3, sh3, h3, hs3, hreg3, hpc3, _, _, _, _, hf3, he3, hfe3⟩ :=
    c0_jal_exec (pcNat := 0x6b4) (sz := 4) (tgt := 0x020) (off := -1684) (rd := .x0)
      hs2 hreg2 hpc2 (Or.inr rfl) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide)
      (by decide) (c0_jal32_fd 0x6b4 (-1684) .x0 (by decide) (by decide) (by decide) (by decide))
      (by decide)
  refine ⟨c3, sh3, fun clks hcl => ?_, hs3, hreg3, hpc3,
    by rw [hf3, hf2, hf1], by rw [he3, he2, he1], by rw [hfe3, hfe2, hfe1]⟩
  have hsp : clks = clks.take 1 ++ (clks.drop 1).take c0BarrierPcs.length ++
      clks.drop (1 + c0BarrierPcs.length) := by
    have e1 := List.take_append_drop 1 clks
    have e2 := List.take_append_drop c0BarrierPcs.length (clks.drop 1)
    rw [List.drop_drop] at e2; rw [List.append_assoc, e2, e1]
  have hBlen : c0BarrierPcs.length = 14 := rfl
  have hlen : clks.length = 16 := by simpa [c0BarrierPcs] using hcl
  have hL1 : (clks.take 1).length = 1 := by rw [List.length_take]; omega
  have hL3 : (clks.drop (1 + c0BarrierPcs.length)).length = 1 := by
    rw [List.length_drop, hBlen]; omega
  rcases hT1 : clks.take 1 with _ | ⟨k0, _ | _⟩ <;> try (rw [hT1] at hL1; simp at hL1)
  rcases hT3 : clks.drop (1 + c0BarrierPcs.length) with _ | ⟨kE, _ | _⟩ <;>
    try (rw [hT3] at hL3; simp at hL3)
  rw [hsp, hT1, hT3]
  have h2' := h2 ((clks.drop 1).take c0BarrierPcs.length) (by
    rw [List.length_take, List.length_drop]; omega)
  rw [hagg1] at h2'
  simpa [List.append_assoc] using ((h1 k0).trans h2').trans (h3 kE)

/-- **CMD 2 `.L_cmd_timer_start` (`0x6b8..0x6bc`) Pure `CoreIoExec 0` Theorem.** -/
theorem c0_cmd_timer_start_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st polyA vecBuf : List (BitVec 32)}
    (hs₀ : Core0SramState c₀ sh₀ st polyA vecBuf) (hreg₀ : Core0RegInv c₀.regs)
    (hpc : c₀.pc = 0x6b8#32) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      (∀ clk : BitVec 30, CoreIoExec 0 c₀ sh₀ [clk] c₁ sh₁ [] [0x6b8#32]) ∧
      Core0SramState c₁ sh₁ st polyA vecBuf ∧ Core0RegInv c₁.regs ∧ c₁.pc = 0x020#32 ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  obtain ⟨c₁, sh₁, h1, hs₁, hreg₁, hpc₁, _, _, _, _, hf₁, he₁, hfe₁⟩ :=
    c0_jal_exec (pcNat := 0x6b8) (sz := 4) (tgt := 0x020) (off := -1688) (rd := .x0)
      hs₀ hreg₀ hpc (Or.inr rfl) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide)
      (by decide) (c0_jal32_fd 0x6b8 (-1688) .x0 (by decide) (by decide) (by decide) (by decide))
      (by decide)
  exact ⟨c₁, sh₁, h1, hs₁, hreg₁, hpc₁, hf₁, he₁, hfe₁⟩

/-- **CMD 3 `.L_cmd_timer_stop` (`0x6bc..0x6c0`) Pure `CoreIoExec 0` Theorem.** -/
theorem c0_cmd_timer_stop_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st polyA vecBuf : List (BitVec 32)}
    (hs₀ : Core0SramState c₀ sh₀ st polyA vecBuf) (hreg₀ : Core0RegInv c₀.regs)
    (hpc : c₀.pc = 0x6bc#32) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      (∀ clk : BitVec 30, CoreIoExec 0 c₀ sh₀ [clk] c₁ sh₁ [] [0x6bc#32]) ∧
      Core0SramState c₁ sh₁ st polyA vecBuf ∧ Core0RegInv c₁.regs ∧ c₁.pc = 0x020#32 ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  obtain ⟨c₁, sh₁, h1, hs₁, hreg₁, hpc₁, _, _, _, _, hf₁, he₁, hfe₁⟩ :=
    c0_jal_exec (pcNat := 0x6bc) (sz := 4) (tgt := 0x020) (off := -1692) (rd := .x0)
      hs₀ hreg₀ hpc (Or.inr rfl) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide)
      (by decide) (c0_jal32_fd 0x6bc (-1692) .x0 (by decide) (by decide) (by decide) (by decide))
      (by decide)
  exact ⟨c₁, sh₁, h1, hs₁, hreg₁, hpc₁, hf₁, he₁, hfe₁⟩

/-! ## 3. CMD 4 (`.L_cmd_cbd_ntt`) & Shared `.L_cbd_done` (`0x6cc..0x718`) -/

def cbdCopyIterPcs : List (BitVec 32) := [0x6e0#32, 0x6e2#32, 0x6e4#32, 0x6e6#32, 0x6e8#32]
def cbdAddIterPcs : List (BitVec 32) :=
  [0x6fc#32, 0x6fe#32, 0x700#32, 0x702#32, 0x704#32, 0x706#32, 0x708#32]

noncomputable def cbdDonePcs (flags : BitVec 32) : List (BitVec 32) :=
  [0x6cc#32] ++ fetchPcsOfLeak (nttPolyALeak 0x6ce#32) ++
  [0x6ce#32, 0x6d0#32, 0x6d4#32] ++
  (if (flags &&& 2#32) == 0#32 then []
   else [0x6d8#32, 0x6da#32, 0x6dc#32] ++ (List.replicate 128 cbdCopyIterPcs).flatten) ++
  [0x6ec#32, 0x6f0#32] ++
  (if (flags &&& 8#32) == 0#32 then []
   else [0x6f4#32, 0x6f6#32, 0x6f8#32] ++ (List.replicate 128 cbdAddIterPcs).flatten) ++
  [0x70c#32, 0x710#32] ++
  (if (flags &&& 4#32) == 0#32 then [] else [0x714#32] ++ enc12FullPcs)

private theorem c0_cbd_copy_step {c : BioCoreState} {sh : BioSharedState}
    {st polyA vb : List (BitVec 32)} {idx : Nat}
    (hs : Core0SramState c sh st polyA vb) (hreg : Core0RegInv c.regs) (hidx : idx < 128)
    (hpc : c.pc = 0x6e0#32) (hx11 : c.regs.X11 = c0PolyABase + BitVec.ofNat 32 (4 * idx))
    (hx12 : c.regs.X12 = c0VecBufBase + BitVec.ofNat 32 (4 * idx))
    (hx15 : c.regs.X15 = c0PolyABase + 512#32) :
    let vb' := vb.set idx (polyA[idx]'(by have := hs.2.2.2.2.1; omega))
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = cbdCopyIterPcs.length →
        CoreIoExec 0 c sh clks c₁ sh₁ [] cbdCopyIterPcs) ∧
      Core0SramState c₁ sh₁ st polyA vb' ∧ Core0RegInv c₁.regs ∧
      c₁.pc = (if idx + 1 != 128 then 0x6e0#32 else 0x6ec#32) ∧
      c₁.regs.X11 = c0PolyABase + BitVec.ofNat 32 (4 * (idx + 1)) ∧
      c₁.regs.X12 = c0VecBufBase + BitVec.ofNat 32 (4 * (idx + 1)) ∧
      c₁.regs.X7 = c.regs.X7 ∧ c₁.regs.X15 = c0PolyABase + 512#32 ∧
      sh₁.fifos = sh.fifos ∧ sh₁.eventBits = sh.eventBits ∧
      sh₁.fifoEvents = sh.fifoEvents := by
  dsimp only
  have hstL := hs.2.2.2.1; have hpL := hs.2.2.2.2.1; have hvL := hs.2.2.2.2.2.1
  let w := polyA[idx]'(by omega)
  let aP := c0PolyABase + BitVec.ofNat 32 (4 * idx)
  let aV := c0VecBufBase + BitVec.ofNat 32 (4 * idx)
  let outPc : BitVec 32 := if idx + 1 != 128 then 0x6e0#32 else 0x6ec#32
  let L : LeakTrace 32 :=
    [.fetch 0x6e0#32 2, .load aP .W32, .fetch 0x6e2#32 2, .store aV .W32,
     .fetch 0x6e4#32 2, .fetch 0x6e6#32 2, .fetch 0x6e8#32 4, .branch (idx + 1 != 128)]
  obtain ⟨c₁, sh₁, st₁, p₁, vb₁, rf₁, hExec, hs₁, hpc₁, hreg₁, _, _,
      ⟨hstE, hpE, hvbE, h1x11, h1x12, h1pres⟩, hf₁, he₁, hfe₁⟩ :=
    c0_lift_subr_pcs (lo := 0x6e0) (hi := 0x6ec) (pc₀ := 0x6e0) (ra := outPc) (L := L)
      (fun rf st₁ p₁ vb₁ => st₁ = st ∧ p₁ = polyA ∧ vb₁ = vb.set idx w ∧
        rf.get .x11 = c0PolyABase + BitVec.ofNat 32 (4 * (idx + 1)) ∧
        rf.get .x12 = c0VecBufBase + BitVec.ofNat 32 (4 * (idx + 1)) ∧
        ∀ r : Reg, r.toNat ∉ [10, 11, 12] → rf.get r = c.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide)
      (by
        have h : ∀ pc ∈ cbdCopyIterPcs, c0PcPure pc = true := fun pc hpc' =>
          List.all_eq_true.mp (by decide : cbdCopyIterPcs.all c0PcPure = true) pc hpc'
        simpa [L, fetchPcsOfLeak, cbdCopyIterPcs] using h)
      hs hpc
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩
        dsimp only at hregs hmem ⊢
        have hx11' : dr.get .x11 = aP := by
          rw [hregs, c.toScratchRegFile_get_lt16 (by decide)]; exact hx11
        have hx12' : dr.get .x12 = aV := by
          rw [hregs, c.toScratchRegFile_get_lt16 (by decide)]; exact hx12
        have hx15' : dr.get .x15 = c0PolyABase + 512#32 := by
          rw [hregs, c.toScratchRegFile_get_lt16 (by decide)]; exact hx15
        bct_step ⟨.LW .x10 ⟨.x11, .int64 0⟩⟩
        rw [hx11', words32_load32_sep (ws := polyA) (base := c0PolyABase) (i := idx)
          (by omega) (by omega) rfl (c0PolyA_aligned idx hidx) (by ecancel)]
        bct_step ⟨.SW .x10 ⟨.x12, .int64 0⟩⟩
        rw [hx12']
        refine words32_store32_sep_cont (ws := vb) (base := c0VecBufBase) (i := idx)
          (by omega) (by omega) rfl (c0_vecBuf_aligned idx hidx) (by ecancel) fun dm1 hdm1 => ?_
        bct_step ⟨.ADDI .x11 .x11 (.int64 4)⟩
        rw [hx11', c0PolyA_step_bv idx 1]
        bct_step ⟨.ADDI .x12 .x12 (.int64 4)⟩
        rw [hx12', c0_vecBuf_step idx]
        bct_step ⟨.BNE .x11 .x15 (.int64 (-8))⟩
        rw [hx15', bne_polyA_eq (idx + 1) 128 (by omega) (by decide)]
        have hpr : ∀ r : Reg, r.toNat ∉ [10, 11, 12] →
            (((dr.set .x10 w).set .x11 (c0PolyABase + BitVec.ofNat 32 (4 * (idx + 1)))).set .x12
              (c0VecBufBase + BitVec.ofNat 32 (4 * (idx + 1)))).get r = c.toScratchRegFile.get r :=
                by
          intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2)),
            RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
            RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)), hregs]
        by_cases hc : (idx + 1 != 128) = true
        · simp only [hc, ↓reduceIte]
          bct_jmp 0x6e8 0x6ec (-8) 0x6e0
          refine .done _ ⟨by
            simp only [outPc, hc,
              ↓reduceIte]; exact (int64_ofNat_eq_zeroExtend 0x6e0 (by decide)).symm,
            ⟨st, polyA, vb.set idx w, hstL, hpL, by simp [hvL],
              by dsimp only [w] at hdm1 ⊢; ecancel,
              rfl, rfl, rfl,
              by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
              by simp [RegFile.get_set_same], hpr⟩,
            by simp [L, aP, aV, hc]⟩
        · have hcf : (idx + 1 != 128) = false := Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
          refine .done _ ⟨by
            simp only [outPc, hcf, Bool.false_eq_true,
              ↓reduceIte]; exact (int64_ofNat_eq_zeroExtend 0x6ec (by decide)).symm,
            ⟨st, polyA, vb.set idx w, hstL, hpL, by simp [hvL],
              by dsimp only [w] at hdm1 ⊢; ecancel,
              rfl, rfl, rfl,
              by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
              by simp [RegFile.get_set_same], hpr⟩,
            by simp [L, aP, aV, hcf]⟩)
  rw [hstE, hpE, hvbE] at hs₁
  have hrc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [10, 11, 12] → c₁.regs.get r = c.regs.get r :=
    fun r hr hnm => by rw [hreg₁ r hr, h1pres r hnm, c.toScratchRegFile_get_lt16 hr]
  exact ⟨c₁, sh₁, fun clks hcl => by
      simpa [L, fetchPcsOfLeak, cbdCopyIterPcs] using hExec clks (by
        simpa [L, fetchPcsOfLeak, cbdCopyIterPcs] using hcl),
    hs₁, core0RegInv_of_pres hreg hrc (by decide) (by decide) (by decide) (by decide) (by decide),
    hpc₁, (hreg₁ .x11 (by decide)).trans h1x11, (hreg₁ .x12 (by decide)).trans h1x12,
    hrc .x7 (by decide) (by decide), (hrc .x15 (by decide) (by decide)).trans hx15, hf₁, he₁, hfe₁⟩

private theorem c0_cbd_add_step {c : BioCoreState} {sh : BioSharedState}
    {st pA vecBuf : List (BitVec 32)} {idx : Nat}
    (hs : Core0SramState c sh st pA vecBuf) (hreg : Core0RegInv c.regs) (hidx : idx < 128)
    (hpc : c.pc = 0x6fc#32) (hx11 : c.regs.X11 = c0PolyABase + BitVec.ofNat 32 (4 * idx))
    (hx12 : c.regs.X12 = c0VecBufBase + BitVec.ofNat 32 (4 * idx))
    (hx15 : c.regs.X15 = c0PolyABase + 512#32) :
    let w' := pA[idx]'(by have := hs.2.2.2.2.1; omega) + vecBuf[idx]'(by
      have :=
        hs.2.2.2.2.2.1; omega)
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = cbdAddIterPcs.length →
        CoreIoExec 0 c sh clks c₁ sh₁ [] cbdAddIterPcs) ∧
      Core0SramState c₁ sh₁ st (pA.set idx w') vecBuf ∧ Core0RegInv c₁.regs ∧
      c₁.pc = (if idx + 1 != 128 then 0x6fc#32 else 0x70c#32) ∧
      c₁.regs.X11 = c0PolyABase + BitVec.ofNat 32 (4 * (idx + 1)) ∧
      c₁.regs.X12 = c0VecBufBase + BitVec.ofNat 32 (4 * (idx + 1)) ∧
      c₁.regs.X7 = c.regs.X7 ∧ c₁.regs.X15 = c0PolyABase + 512#32 ∧
      sh₁.fifos = sh.fifos ∧ sh₁.eventBits = sh.eventBits ∧
      sh₁.fifoEvents = sh.fifoEvents := by
  dsimp only
  have hstL := hs.2.2.2.1; have hpL := hs.2.2.2.2.1; have hvL := hs.2.2.2.2.2.1
  let wA := pA[idx]'(by omega); let wV := vecBuf[idx]'(by omega); let w' := wA + wV
  let aP := c0PolyABase + BitVec.ofNat 32 (4 * idx)
  let aV := c0VecBufBase + BitVec.ofNat 32 (4 * idx)
  let outPc : BitVec 32 := if idx + 1 != 128 then 0x6fc#32 else 0x70c#32
  let L : LeakTrace 32 :=
    [.fetch 0x6fc#32 2, .load aP .W32, .fetch 0x6fe#32 2, .load aV .W32,
     .fetch 0x700#32 2, .fetch 0x702#32 2, .store aP .W32,
     .fetch 0x704#32 2, .fetch 0x706#32 2, .fetch 0x708#32 4, .branch (idx + 1 != 128)]
  obtain ⟨c₁, sh₁, st₁, p₁, vb₁, rf₁, hExec, hs₁, hpc₁, hreg₁, _, _,
      ⟨hstE, hpE, hvbE, h1x11, h1x12, h1pres⟩, hf₁, he₁, hfe₁⟩ :=
    c0_lift_subr_pcs (lo := 0x6fc) (hi := 0x70c) (pc₀ := 0x6fc) (ra := outPc) (L := L)
      (fun rf st₁ p₁ vb₁ => st₁ = st ∧ p₁ = pA.set idx w' ∧ vb₁ = vecBuf ∧
        rf.get .x11 = c0PolyABase + BitVec.ofNat 32 (4 * (idx + 1)) ∧
        rf.get .x12 = c0VecBufBase + BitVec.ofNat 32 (4 * (idx + 1)) ∧
        ∀ r : Reg, r.toNat ∉ [10, 11, 12, 14] → rf.get r = c.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide)
      (by
        have h : ∀ pc ∈ cbdAddIterPcs, c0PcPure pc = true := fun pc hpc' =>
          List.all_eq_true.mp (by decide : cbdAddIterPcs.all c0PcPure = true) pc hpc'
        simpa [L, fetchPcsOfLeak, cbdAddIterPcs] using h)
      hs hpc
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩
        dsimp only at hregs hmem ⊢
        have hx11' : dr.get .x11 = aP := by
          rw [hregs, c.toScratchRegFile_get_lt16 (by decide)]; exact hx11
        have hx12' : dr.get .x12 = aV := by
          rw [hregs, c.toScratchRegFile_get_lt16 (by decide)]; exact hx12
        have hx15' : dr.get .x15 = c0PolyABase + 512#32 := by
          rw [hregs, c.toScratchRegFile_get_lt16 (by decide)]; exact hx15
        bct_step ⟨.LW .x10 ⟨.x11, .int64 0⟩⟩
        rw [hx11', words32_load32_sep (ws := pA) (base := c0PolyABase) (i := idx)
          (by omega) (by omega) rfl (c0PolyA_aligned idx hidx) (by ecancel)]
        bct_step ⟨.LW .x14 ⟨.x12, .int64 0⟩⟩
        rw [hx12', words32_load32_sep (ws := vecBuf) (base := c0VecBufBase) (i := idx)
          (by omega) (by omega) rfl (c0_vecBuf_aligned idx hidx) (by ecancel)]
        bct_step ⟨.ADD .x10 .x10 .x14⟩
        bct_step ⟨.SW .x10 ⟨.x11, .int64 0⟩⟩
        rw [hx11']
        refine words32_store32_sep_cont (ws := pA) (base := c0PolyABase) (i := idx)
          (by omega) (by omega) rfl (c0PolyA_aligned idx hidx) (by ecancel) fun dm1 hdm1 => ?_
        bct_step ⟨.ADDI .x11 .x11 (.int64 4)⟩
        rw [hx11', c0PolyA_step_bv idx 1]
        bct_step ⟨.ADDI .x12 .x12 (.int64 4)⟩
        rw [hx12', c0_vecBuf_step idx]
        bct_step ⟨.BNE .x11 .x15 (.int64 (-12))⟩
        rw [hx15', bne_polyA_eq (idx + 1) 128 (by omega) (by decide)]
        have hpr : ∀ r : Reg, r.toNat ∉ [10, 11, 12, 14] →
            (((((dr.set .x10 wA).set .x14 wV).set .x10 w').set .x11
              (c0PolyABase + BitVec.ofNat 32 (4 * (idx + 1)))).set .x12
              (c0VecBufBase + BitVec.ofNat 32 (4 * (idx + 1)))).get r =
              c.toScratchRegFile.get r := by
          intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)),
            RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
            RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
            RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2)),
            RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)), hregs]
        have hdm1' : dm1 =⋆ Eq ((words32ToBytes (pA.set idx w')).At c0PolyABase) ⋆
            (Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
              (Eq ((words32ToBytes st).At c0StackBase) ⋆
                (Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ (R ⋆ Std.ExtHashMap.emp)))) := hdm1
        by_cases hc : (idx + 1 != 128) = true
        · simp only [hc, ↓reduceIte]
          bct_jmp 0x708 0x70c (-12) 0x6fc
          refine .done _ ⟨by
            simp only [outPc, hc,
              ↓reduceIte]; exact (int64_ofNat_eq_zeroExtend 0x6fc (by decide)).symm,
            ⟨st, pA.set idx w', vecBuf, hstL, by simp [hpL], hvL,
              by ecancel, rfl, rfl, rfl,
              by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
              by simp [RegFile.get_set_same], hpr⟩,
            by simp [L, aP, aV, hc]⟩
        · have hcf : (idx + 1 != 128) = false := Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
          refine .done _ ⟨by
            simp only [outPc, hcf, Bool.false_eq_true,
              ↓reduceIte]; exact (int64_ofNat_eq_zeroExtend 0x70c (by decide)).symm,
            ⟨st, pA.set idx w', vecBuf, hstL, by simp [hpL], hvL,
              by ecancel, rfl, rfl, rfl,
              by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
              by simp [RegFile.get_set_same], hpr⟩,
            by simp [L, aP, aV, hcf]⟩)
  rw [hstE, hpE, hvbE] at hs₁
  have hrc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [10, 11, 12, 14] → c₁.regs.get r = c.regs.get r :=
    fun r hr hnm => by rw [hreg₁ r hr, h1pres r hnm, c.toScratchRegFile_get_lt16 hr]
  exact ⟨c₁, sh₁, fun clks hcl => by
      simpa [L, fetchPcsOfLeak, cbdAddIterPcs] using hExec clks (by
        simpa [L, fetchPcsOfLeak, cbdAddIterPcs] using hcl),
    hs₁, core0RegInv_of_pres hreg hrc (by decide) (by decide) (by decide) (by decide) (by decide),
    hpc₁, (hreg₁ .x11 (by decide)).trans h1x11, (hreg₁ .x12 (by decide)).trans h1x12,
    hrc .x7 (by decide) (by decide), (hrc .x15 (by decide) (by decide)).trans hx15, hf₁, he₁, hfe₁⟩

private theorem c0_cbd_copy_loop_exec {stF pNtt : List (BitVec 32)} {flags : BitVec 32}
    (hpNttL : pNtt.length = 128) :
    ∀ (n idx : Nat) (vb : List (BitVec 32)) (c : BioCoreState) (sh : BioSharedState),
      (hsum : idx + n = 128) → 1 ≤ n →
      (hs : Core0SramState c sh stF pNtt vb) →
      (∀ (j : Nat) (hj : j < idx), vb[j]'(by have := hs.2.2.2.2.2.1; omega) =
        pNtt[j]'(by omega)) →
      Core0RegInv c.regs →
      c.pc = 0x6e0#32 → c.regs.X7 = flags →
      c.regs.X11 = c0PolyABase + BitVec.ofNat 32 (4 * idx) →
      c.regs.X12 = c0VecBufBase + BitVec.ofNat 32 (4 * idx) →
      c.regs.X15 = c0PolyABase + 512#32 →
      ∃ (cE : BioCoreState) (shE : BioSharedState),
        Core0HostExec c sh cE shE [] (List.replicate n cbdCopyIterPcs).flatten ∧
        Core0SramState cE shE stF pNtt pNtt ∧ Core0RegInv cE.regs ∧ cE.pc = 0x6ec#32 ∧
        cE.regs.X7 = flags ∧
        shE.fifos = sh.fifos ∧ shE.eventBits = sh.eventBits ∧
        shE.fifoEvents = sh.fifoEvents := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ h1; omega
  | succ m ih =>
    intro idx vb c sh hsum _ hs hpref hreg hpc' hx7' hx11' hx12' hx15'
    obtain ⟨c1, sh1, hStep, hs1, hreg1, hpc1, h1x11, h1x12, h1x7, h1x15, hf1, he1, hfe1⟩ :=
      c0_cbd_copy_step hs hreg (by omega) hpc' hx11' hx12' hx15'
    have hpref1 : ∀ (j : Nat) (hj : j < idx + 1),
        (vb.set idx (pNtt[idx]'(by omega)))[j]'(by simp [hs.2.2.2.2.2.1]; omega) =
          pNtt[j]'(by omega) := fun j hj => by
      by_cases heq : j = idx
      · subst heq; simp
      · rw [List.getElem_set_ne (Ne.symm heq)]; exact hpref j (by omega)
    cases m with
    | zero =>
      have hEq : vb.set idx (pNtt[idx]'(by omega)) = pNtt :=
        List.ext_getElem (by simp [hs.2.2.2.2.2.1, hpNttL]) fun j hj _ => by
          have hj' : j < idx + 1 := by simp [hs.2.2.2.2.2.1] at hj; omega
          exact hpref1 j hj'
      rw [hEq] at hs1
      have hEnd : (idx + 1 != 128) = false := by rw [show idx + 1 = 128 by omega]; rfl
      refine ⟨c1, sh1, by simpa using Core0HostExec.of_coreIoExec hStep, hs1, hreg1,
        by simpa [hEnd] using hpc1, h1x7.trans hx7', hf1, he1, hfe1⟩
    | succ m' =>
      have hCont : (idx + 1 != 128) = true := by simp only [bne_iff_ne, ne_eq]; omega
      obtain ⟨cE, shE, hRest, hsE, hregE, hpcE, hEx7, hfE, heE, hfeE⟩ :=
        ih (idx + 1) _ c1 sh1 (by omega) (by omega) hs1 hpref1 hreg1
          (by simpa [hCont] using hpc1) (h1x7.trans hx7') h1x11 h1x12 h1x15
      refine ⟨cE, shE, ?_, hsE, hregE, hpcE, hEx7, hfE.trans hf1, heE.trans he1,
        hfeE.trans hfe1⟩
      simpa [List.replicate_succ, List.flatten_cons] using
        (Core0HostExec.of_coreIoExec hStep).trans hRest

/-- **Shared `.L_cbd_done` (`0x6cc..0x718`) Full `Core0HostExec` Theorem (used by CMD 4 & CMD 14):**
runs `.L_ntt_poly_a`, optionally copies `polyA → vecBuf` (`flags & 2`), optionally SWAR-adds
`polyA += vecBuf` (`flags & 8`), and optionally tail-calls `.L_enc12_poly_a` (`flags & 4`),
returning to `.L_cmd_loop` (`0x020`). -/
theorem c0_cbd_done_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st polyA vecBuf : List (BitVec 32)} {flags : BitVec 32}
    (hs₀ : Core0SramState c₀ sh₀ st polyA vecBuf) (hreg₀ : Core0RegInv c₀.regs)
    (hpc : c₀.pc = 0x6cc#32)
    (hst2 : st[2]'(by have := hs₀.2.2.2.1; omega) = flags)
    (henc : (flags &&& 4#32) ≠ 0#32 →
      (sh₀.fifos.get ⟨0, by decide⟩).entries = [] ∧
      (0x01000000#32 &&& sh₀.aggregatedEvents) ≠ 0#32) :
    let pNtt := fwNttWords polyA
    let vb1 := if (flags &&& 2#32) == 0#32 then vecBuf else pNtt
    let p2 := if (flags &&& 8#32) == 0#32 then pNtt else words32Add pNtt vb1
    let ops := if (flags &&& 4#32) == 0#32 then []
      else (enc12Stream 0#32 0 p2).map (BioIoOp.fifoPush ⟨0, by decide⟩) ++
        [.evWait 0x01000000#32 sh₀.aggregatedEvents]
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (stF : List (BitVec 32)),
      Core0HostExec c₀ sh₀ c₁ sh₁ ops (cbdDonePcs flags) ∧
      Core0SramState c₁ sh₁ stF p2 vb1 ∧
      (∀ i < 6, stF.getD i 0#32 = st.getD i 0#32) ∧
      Core0RegInv c₁.regs ∧ c₁.pc = 0x020#32 ∧
      (sh₁.fifos.get ⟨0, by decide⟩).entries = (sh₀.fifos.get ⟨0, by decide⟩).entries ∧
      (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → sh₁.fifos.get fid = sh₀.fifos.get fid) ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  dsimp only
  have hstL := hs₀.2.2.2.1; have hvL := hs₀.2.2.2.2.2.1
  let pNtt := fwNttWords polyA
  have hpNttL : pNtt.length = 128 := fwNttWords_length polyA
  obtain ⟨cJ, shJ, hJ, hsJ, hregJ, hpcJ, hJx1, _, _, _, hfJ, heJ, hfeJ⟩ :=
    c0_jal_exec (pcNat := 0x6cc) (sz := 2) (tgt := 0x2fc) (off := -976) (rd := .x1)
      hs₀ hreg₀ hpc (Or.inl rfl) (by decide) (by decide) (Or.inr rfl) (by decide) (by decide)
      (by decide) (c0_jal16_fd 0x6cc (-976) .x1 (by decide) (by decide) (by decide) (by decide))
      (by decide)
  obtain ⟨cN, shN, stF, hNtt, hsN, hStPres, hregN, hpcN, hfN, heN, hfeN⟩ :=
    c0_ntt_poly_a_exec hsJ hregJ hpcJ (hJx1 rfl) (by decide)
  have hstFL := hsN.2.2.2.1
  have hstF2 : stF[2]'(by omega) = flags := by
    have h := hStPres 2 (by decide)
    rw [← getElem_eq_getD_of_lt stF 2 0#32 (by omega),
      ← getElem_eq_getD_of_lt st 2 0#32 (by omega)] at h
    exact h.trans hst2
  -- Phase A: check `flags & 2`, optional copy `pNtt → vecBuf`
  let vb1 := if (flags &&& 2#32) == 0#32 then vecBuf else pNtt
  have hvb1L : vb1.length = 128 := by
    dsimp only [vb1]; split <;> assumption
  have hPhaseA : ∃ (cA : BioCoreState) (shA : BioSharedState),
      Core0HostExec cN shN cA shA []
        ([0x6ce#32, 0x6d0#32, 0x6d4#32] ++
         if (flags &&& 2#32) == 0#32 then []
         else [0x6d8#32, 0x6da#32, 0x6dc#32] ++ (List.replicate 128 cbdCopyIterPcs).flatten) ∧
      Core0SramState cA shA stF pNtt vb1 ∧ Core0RegInv cA.regs ∧ cA.pc = 0x6ec#32 ∧
      cA.regs.X7 = flags ∧
      shA.fifos = shN.fifos ∧ shA.eventBits = shN.eventBits ∧
      shA.fifoEvents = shN.fifoEvents := by
    let chkPc : BitVec 32 := if (flags &&& 2#32) == 0#32 then 0x6ec#32 else 0x6e0#32
    let chkLk : LeakTrace 32 :=
      [.fetch 0x6ce#32 2, .load (c0StackBase + 8#32) .W32, .fetch 0x6d0#32 4, .fetch 0x6d4#32 4,
       .branch ((flags &&& 2#32) == 0#32)] ++
      if (flags &&& 2#32) == 0#32 then []
      else [.fetch 0x6d8#32 2, .fetch 0x6da#32 2, .fetch 0x6dc#32 4]
    obtain ⟨cC, shC, stC, pC, vbC, rfC, hChk, hsC, hpcC, hregC, _, _,
        ⟨hstC, hpC, hvbC, hCx7, hCx11, hCpres⟩, hfC, heC, hfeC⟩ :=
      c0_lift_subr_pcs (lo := 0x6ce) (hi := 0x6e0) (pc₀ := 0x6ce) (ra := chkPc) (L := chkLk)
        (fun rf st₁ p₁ vb₁ => st₁ = stF ∧ p₁ = pNtt ∧ vb₁ = vecBuf ∧ rf.get .x7 = flags ∧
          (((flags &&& 2#32) == 0#32) = false →
            rf.get .x11 = c0PolyABase ∧ rf.get .x12 = c0VecBufBase ∧
            rf.get .x15 = c0PolyABase + 512#32) ∧
          ∀ r : Reg, r.toNat ∉ [7, 10, 11, 12, 15] → rf.get r = cN.toScratchRegFile.get r)
        (by decide) (by decide) (by decide) (by decide)
        (by
          intro pc hpc'
          cases h2 : ((flags &&& 2#32) == 0#32)
          · simp only [chkLk, h2, Bool.false_eq_true, ↓reduceIte, fetchPcsOfLeak,
              List.cons_append, List.nil_append, List.mem_cons,
              List.not_mem_nil, or_false] at hpc'
            rcases hpc' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          · simp only [chkLk, h2, ↓reduceIte, fetchPcsOfLeak,
              List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hpc'
            rcases hpc' with rfl | rfl | rfl <;> decide)
        hsN hpcN
        (fun d R hregs hmem => by
          rcases d with ⟨dr, dm, dc⟩
          dsimp only at hregs hmem ⊢
          have hx2' : dr.get .x2 = c0StackBase := by
            rw [hregs, cN.toScratchRegFile_get_lt16 (by decide)]; exact hregN.1
          bct_step ⟨.LW .x7 ⟨.x2, .int64 8⟩⟩
          rw [hx2', show BitVec.setWidth 32 (Int64.toBitVec 8) = 8#32 by decide,
            words32_load32_sep (ws := stF) (base := c0StackBase) (i := 2)
              (by omega) (by omega) (by decide) (by decide) (by ecancel), hstF2]
          bct_step ⟨.ANDI .x10 .x7 (.int64 2)⟩
          bct_step ⟨.BEQ .x10 .x0 (.int64 24)⟩
          cases h2 : ((flags &&& 2#32) == 0#32)
          · simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
            bct_step ⟨.ADDI .x11 .x2 (.int64 64)⟩
            rw [hx2', show c0StackBase + BitVec.setWidth 32 (Int64.toBitVec 64) =
              c0PolyABase by decide]
            bct_step ⟨.ADDI .x12 .x2 (.int64 576)⟩
            rw [hx2', show c0StackBase + BitVec.setWidth 32 (Int64.toBitVec 576) =
              c0VecBufBase by decide]
            bct_step ⟨.ADDI .x15 .x11 (.int64 512)⟩
            rw [show BitVec.setWidth 32 (Int64.toBitVec 512) = 512#32 by decide]
            refine .done _ ⟨by
              simp only [chkPc, h2, Bool.false_eq_true,
                ↓reduceIte]; exact (int64_ofNat_eq_zeroExtend 0x6e0 (by decide)).symm,
              ⟨stF, pNtt, vecBuf, hstFL, hpNttL, hvL, hmem, rfl, rfl, rfl,
                by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
                fun _ => ⟨by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
                  by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
                  by simp [RegFile.get_set_same]⟩,
                fun r hr => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
                  dsimp only
                  rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2)),
                    RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.1)),
                    RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)),
                    RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
                    RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)), hregs]⟩,
              by simp [chkLk, h2]⟩
          · simp only [↓reduceIte]
            bct_jmp 0x6d4 0x6d8 24 0x6ec
            refine .done _ ⟨by
              simp only [chkPc, h2,
                ↓reduceIte]; exact (int64_ofNat_eq_zeroExtend 0x6ec (by decide)).symm,
              ⟨stF, pNtt, vecBuf, hstFL, hpNttL, hvL, hmem, rfl, rfl, rfl,
                by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
                (fun h => Bool.noConfusion h),
                fun r hr => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
                  dsimp only
                  rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
                    RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)), hregs]⟩,
              by simp [chkLk, h2]⟩)
    rw [hstC, hpC, hvbC] at hsC
    have hCrc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [7, 10, 11, 12, 15] →
        cC.regs.get r = cN.regs.get r := fun r hr hnm => by
      rw [hregC r hr, hCpres r hnm, cN.toScratchRegFile_get_lt16 hr]
    have hregC' :=
      core0RegInv_of_pres hregN hCrc (by decide) (by decide) (by decide) (by decide) (by decide)
    cases h2 : ((flags &&& 2#32) == 0#32)
    · have ⟨h11, h12, h15⟩ := hCx11 h2
      obtain ⟨cE, shE, hLp, hsE, hregE, hpcE, hEx7, hfE, heE, hfeE⟩ :=
        c0_cbd_copy_loop_exec hpNttL 128 0 vecBuf cC shC rfl (by decide) hsC (fun _ h => by omega)
          hregC' (by simpa [chkPc, h2] using hpcC) ((hregC .x7 (by decide)).trans hCx7)
          (by change cC.regs.get .x11 = _; rw [hregC .x11 (by decide), h11]; simp)
          (by change cC.regs.get .x12 = _; rw [hregC .x12 (by decide), h12]; simp)
          ((hregC .x15 (by decide)).trans h15)
      refine ⟨cE, shE, ?_, by simpa [vb1, h2] using hsE, hregE, hpcE, hEx7,
        hfE.trans hfC, heE.trans heC, hfeE.trans hfeC⟩
      have hAll := (Core0HostExec.of_coreIoExec hChk).trans hLp
      simp only [chkLk, h2, Bool.false_eq_true, ↓reduceIte, fetchPcsOfLeak, fetchPcsOfLeak_append,
        List.append_nil, List.append_assoc] at hAll ⊢
      exact hAll
    · refine ⟨cC, shC, ?_, by simpa [vb1, h2] using hsC, hregC',
        by simpa [chkPc, h2] using hpcC, (hregC .x7 (by decide)).trans hCx7, hfC, heC, hfeC⟩
      have hAll := Core0HostExec.of_coreIoExec hChk
      simp only [chkLk, h2, ↓reduceIte, fetchPcsOfLeak, List.append_nil] at hAll ⊢
      exact hAll
  obtain ⟨cA, shA, hExA, hsA, hregA, hpcA, hAx7, hfA, heA, hfeA⟩ := hPhaseA
  -- Phase B: check `flags & 8`, optional SWAR-add `pNtt += vb1`
  let p2 := if (flags &&& 8#32) == 0#32 then pNtt else words32Add pNtt vb1
  have hp2L : p2.length = 128 := by
    dsimp only [p2]; split
    · exact hpNttL
    · exact words32Add_length pNtt vb1 hpNttL hvb1L
  have hPhaseB : ∃ (cB : BioCoreState) (shB : BioSharedState),
      Core0HostExec cA shA cB shB []
        ([0x6ec#32, 0x6f0#32] ++
         if (flags &&& 8#32) == 0#32 then []
         else [0x6f4#32, 0x6f6#32, 0x6f8#32] ++ (List.replicate 128 cbdAddIterPcs).flatten) ∧
      Core0SramState cB shB stF p2 vb1 ∧ Core0RegInv cB.regs ∧ cB.pc = 0x70c#32 ∧
      cB.regs.X7 = flags ∧
      shB.fifos = shA.fifos ∧ shB.eventBits = shA.eventBits ∧
      shB.fifoEvents = shA.fifoEvents := by
    let chkPc : BitVec 32 := if (flags &&& 8#32) == 0#32 then 0x70c#32 else 0x6fc#32
    let chkLk : LeakTrace 32 :=
      [.fetch 0x6ec#32 4, .fetch 0x6f0#32 4, .branch ((flags &&& 8#32) == 0#32)] ++
      if (flags &&& 8#32) == 0#32 then []
      else [.fetch 0x6f4#32 2, .fetch 0x6f6#32 2, .fetch 0x6f8#32 4]
    obtain ⟨cC, shC, stC, pC, vbC, rfC, hChk, hsC, hpcC, hregC, _, _,
        ⟨hstC, hpC, hvbC, hCx11, hCpres⟩, hfC, heC, hfeC⟩ :=
      c0_lift_subr_pcs (lo := 0x6ec) (hi := 0x6fc) (pc₀ := 0x6ec) (ra := chkPc) (L := chkLk)
        (fun rf st₁ p₁ vb₁ => st₁ = stF ∧ p₁ = pNtt ∧ vb₁ = vb1 ∧
          (((flags &&& 8#32) == 0#32) = false →
            rf.get .x11 = c0PolyABase ∧ rf.get .x12 = c0VecBufBase ∧
            rf.get .x15 = c0PolyABase + 512#32) ∧
          ∀ r : Reg, r.toNat ∉ [10, 11, 12, 15] → rf.get r = cA.toScratchRegFile.get r)
        (by decide) (by decide) (by decide) (by decide)
        (by
          intro pc hpc'
          cases h8 : ((flags &&& 8#32) == 0#32)
          · simp only [chkLk, h8, Bool.false_eq_true, ↓reduceIte, fetchPcsOfLeak,
              List.cons_append, List.nil_append, List.mem_cons,
              List.not_mem_nil, or_false] at hpc'
            rcases hpc' with rfl | rfl | rfl | rfl | rfl <;> decide
          · simp only [chkLk, h8, ↓reduceIte, fetchPcsOfLeak,
              List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hpc'
            rcases hpc' with rfl | rfl <;> decide)
        hsA hpcA
        (fun d R hregs hmem => by
          rcases d with ⟨dr, dm, dc⟩
          dsimp only at hregs hmem ⊢
          have hx2' : dr.get .x2 = c0StackBase := by
            rw [hregs, cA.toScratchRegFile_get_lt16 (by decide)]; exact hregA.1
          have hx7' : dr.get .x7 = flags := by
            rw [hregs, cA.toScratchRegFile_get_lt16 (by decide)]; exact hAx7
          bct_step ⟨.ANDI .x10 .x7 (.int64 8)⟩
          rw [hx7', show BitVec.setWidth 32 (Int64.toBitVec 8) = 8#32 by decide]
          bct_step ⟨.BEQ .x10 .x0 (.int64 28)⟩
          cases h8 : ((flags &&& 8#32) == 0#32)
          · simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
            bct_step ⟨.ADDI .x11 .x2 (.int64 64)⟩
            rw [hx2', show c0StackBase + BitVec.setWidth 32 (Int64.toBitVec 64) =
              c0PolyABase by decide]
            bct_step ⟨.ADDI .x12 .x2 (.int64 576)⟩
            rw [hx2', show c0StackBase + BitVec.setWidth 32 (Int64.toBitVec 576) =
              c0VecBufBase by decide]
            bct_step ⟨.ADDI .x15 .x11 (.int64 512)⟩
            rw [show BitVec.setWidth 32 (Int64.toBitVec 512) = 512#32 by decide]
            refine .done _ ⟨by
              simp only [chkPc, h8, Bool.false_eq_true,
                ↓reduceIte]; exact (int64_ofNat_eq_zeroExtend 0x6fc (by decide)).symm,
              ⟨stF, pNtt, vb1, hstFL, hpNttL, hvb1L, hmem, rfl, rfl, rfl,
                fun _ => ⟨by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
                  by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
                  by simp [RegFile.get_set_same]⟩,
                fun r hr => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
                  dsimp only
                  rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2)),
                    RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)),
                    RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
                    RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)), hregs]⟩,
              by simp [chkLk, h8]⟩
          · simp only [↓reduceIte]
            bct_jmp 0x6f0 0x6f4 28 0x70c
            refine .done _ ⟨by
              simp only [chkPc, h8,
                ↓reduceIte]; exact (int64_ofNat_eq_zeroExtend 0x70c (by decide)).symm,
              ⟨stF, pNtt, vb1, hstFL, hpNttL, hvb1L, hmem, rfl, rfl, rfl,
                (fun h => Bool.noConfusion h),
                fun r hr => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
                  dsimp only
                  rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)), hregs]⟩,
              by simp [chkLk, h8]⟩)
    rw [hstC, hpC, hvbC] at hsC
    have hCrc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [10, 11, 12, 15] →
        cC.regs.get r = cA.regs.get r := fun r hr hnm => by
      rw [hregC r hr, hCpres r hnm, cA.toScratchRegFile_get_lt16 hr]
    have hregC' :=
      core0RegInv_of_pres hregA hCrc (by decide) (by decide) (by decide) (by decide) (by decide)
    have hCx7 : cC.regs.X7 = flags := (hCrc .x7 (by decide) (by decide)).trans hAx7
    cases h8 : ((flags &&& 8#32) == 0#32)
    · have hLoop : ∀ (n idx : Nat) (pA : List (BitVec 32)) (c : BioCoreState) (sh : BioSharedState),
          (hsum : idx + n = 128) → 1 ≤ n →
          (hs : Core0SramState c sh stF pA vb1) →
          (∀ (j : Nat) (hj : j < 128), pA[j]'(by have := hs.2.2.2.2.1; omega) =
            if j < idx then pNtt[j]'(by omega) + vb1[j]'(by omega) else pNtt[j]'(by omega)) →
          Core0RegInv c.regs →
          c.pc = 0x6fc#32 → c.regs.X7 = flags →
          c.regs.X11 = c0PolyABase + BitVec.ofNat 32 (4 * idx) →
          c.regs.X12 = c0VecBufBase + BitVec.ofNat 32 (4 * idx) →
          c.regs.X15 = c0PolyABase + 512#32 →
          ∃ (cE : BioCoreState) (shE : BioSharedState),
            Core0HostExec c sh cE shE [] (List.replicate n cbdAddIterPcs).flatten ∧
            Core0SramState cE shE stF (words32Add pNtt vb1) vb1 ∧ Core0RegInv cE.regs ∧
            cE.pc = 0x70c#32 ∧ cE.regs.X7 = flags ∧
            shE.fifos = sh.fifos ∧ shE.eventBits = sh.eventBits ∧
            shE.fifoEvents = sh.fifoEvents := by
        intro n
        induction n with
        | zero => intro _ _ _ _ _ h1; omega
        | succ m ih =>
          intro idx pA c sh hsum _ hs hinv hreg hpc' hx7' hx11' hx12' hx15'
          obtain ⟨c1, sh1, hStep, hs1, hreg1, hpc1, h1x11, h1x12, h1x7, h1x15, hf1, he1, hfe1⟩ :=
            c0_cbd_add_step hs hreg (by omega) hpc' hx11' hx12' hx15'
          have hpAt : pA[idx]'(by have := hs.2.2.2.2.1; omega) = pNtt[idx]'(by omega) := by
            simpa using hinv idx (by omega)
          have hinv1 : ∀ (j : Nat) (hj : j < 128),
              (pA.set idx (pA[idx]'(by have := hs.2.2.2.2.1; omega) +
                vb1[idx]'(by omega)))[j]'(by simp [hs.2.2.2.2.1]; omega) =
                if j < idx + 1 then pNtt[j]'(by omega) +
                  vb1[j]'(by omega) else pNtt[j]'(by omega) := by
            intro j hj
            by_cases heq : j = idx
            · subst heq; simp [hpAt]
            · rw [List.getElem_set_ne (Ne.symm heq), hinv j hj]
              by_cases hlt : j < idx <;> simp [hlt, show (j < idx + 1) ↔ (j < idx) by omega]
          cases m with
          | zero =>
            have hEq : pA.set idx (pA[idx]'(by have := hs.2.2.2.2.1; omega) + vb1[idx]'(by omega)) =
                words32Add pNtt vb1 :=
              List.ext_getElem (by simp [hs.2.2.2.2.1, words32Add, hpNttL, hvb1L]) fun j hj _ => by
                have hj' : j < 128 := by simp [hs.2.2.2.2.1] at hj; omega
                have h := hinv1 j hj'
                simp only [show j < idx + 1 by omega, ↓reduceIte] at h
                simpa [words32Add] using h
            rw [hEq] at hs1
            have hEnd : (idx + 1 != 128) = false := by rw [show idx + 1 = 128 by omega]; rfl
            refine ⟨c1, sh1, by simpa using Core0HostExec.of_coreIoExec hStep, hs1, hreg1,
              by simpa [hEnd] using hpc1, h1x7.trans hx7', hf1, he1, hfe1⟩
          | succ m' =>
            have hCont : (idx + 1 != 128) = true := by simp only [bne_iff_ne, ne_eq]; omega
            obtain ⟨cE, shE, hRest, hsE, hregE, hpcE, hEx7, hfE, heE, hfeE⟩ :=
              ih (idx + 1) _ c1 sh1 (by omega) (by omega) hs1 hinv1 hreg1
                (by simpa [hCont] using hpc1) (h1x7.trans hx7') h1x11 h1x12 h1x15
            refine ⟨cE, shE, ?_, hsE, hregE, hpcE, hEx7, hfE.trans hf1, heE.trans he1,
              hfeE.trans hfe1⟩
            simpa [List.replicate_succ, List.flatten_cons] using
              (Core0HostExec.of_coreIoExec hStep).trans hRest
      have ⟨h11, h12, h15⟩ := hCx11 h8
      obtain ⟨cE, shE, hLp, hsE, hregE, hpcE, hEx7, hfE, heE, hfeE⟩ :=
        hLoop 128 0 pNtt cC shC rfl (by decide) hsC (fun j _ => by simp) hregC'
          (by simpa [chkPc, h8] using hpcC) hCx7
          (by change cC.regs.get .x11 = _; rw [hregC .x11 (by decide), h11]; simp)
          (by change cC.regs.get .x12 = _; rw [hregC .x12 (by decide), h12]; simp)
          ((hregC .x15 (by decide)).trans h15)
      refine ⟨cE, shE, ?_, by simpa [p2, h8] using hsE, hregE, hpcE, hEx7,
        hfE.trans hfC, heE.trans heC, hfeE.trans hfeC⟩
      have hAll := (Core0HostExec.of_coreIoExec hChk).trans hLp
      simp only [chkLk, h8, Bool.false_eq_true, ↓reduceIte, fetchPcsOfLeak, fetchPcsOfLeak_append,
        List.append_nil, List.append_assoc] at hAll ⊢
      exact hAll
    · refine ⟨cC, shC, ?_, by simpa [p2, h8] using hsC, hregC',
        by simpa [chkPc, h8] using hpcC, hCx7, hfC, heC, hfeC⟩
      have hAll := Core0HostExec.of_coreIoExec hChk
      simp only [chkLk, h8, ↓reduceIte, fetchPcsOfLeak, List.append_nil] at hAll ⊢
      exact hAll
  obtain ⟨cB, shB, hExB, hsB, hregB, hpcB, hBx7, hfB, heB, hfeB⟩ := hPhaseB
  -- Phase C: check `flags & 4`, optional tail-call `.L_enc12_poly_a` (`0x5a8`)
  let tailPc : BitVec 32 := if (flags &&& 4#32) == 0#32 then 0x020#32 else 0x5a8#32
  let tailLk : LeakTrace 32 :=
    [.fetch 0x70c#32 4, .fetch 0x710#32 4, .branch ((flags &&& 4#32) == 0#32)] ++
    if (flags &&& 4#32) == 0#32 then [] else [.fetch 0x714#32 4, .jump]
  obtain ⟨cT, shT, stT, pT, vbT, rfT, hTail, hsT, hpcT, hregT, _, _,
      ⟨hstT, hpT, hvbT, hTpres⟩, hfT, heT, hfeT⟩ :=
    c0_lift_subr_pcs (lo := 0x70c) (hi := 0x718) (pc₀ := 0x70c) (ra := tailPc) (L := tailLk)
      (fun rf st₁ p₁ vb₁ => st₁ = stF ∧ p₁ = p2 ∧ vb₁ = vb1 ∧
        ∀ r : Reg, r ≠ .x10 → rf.get r = cB.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide)
      (by
        intro pc hpc'
        cases h4 : ((flags &&& 4#32) == 0#32)
        · simp only [tailLk, h4, Bool.false_eq_true, ↓reduceIte, fetchPcsOfLeak,
            List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at hpc'
          rcases hpc' with rfl | rfl | rfl <;> decide
        · simp only [tailLk, h4, ↓reduceIte, fetchPcsOfLeak,
            List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hpc'
          rcases hpc' with rfl | rfl <;> decide)
      hsB hpcB
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩
        dsimp only at hregs hmem ⊢
        have hx7' : dr.get .x7 = flags := by
          rw [hregs, cB.toScratchRegFile_get_lt16 (by decide)]; exact hBx7
        bct_step ⟨.ANDI .x10 .x7 (.int64 4)⟩
        rw [hx7']
        bct_step ⟨.BEQ .x10 .x0 (.int64 (-1776))⟩
        cases h4 : ((flags &&& 4#32) == 0#32)
        · simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
          bct_step ⟨.JAL .x0 (.int64 (-364))⟩
          bct_jmp 0x714 0x718 (-364) 0x5a8
          refine .done _ ⟨by
            simp only [tailPc, h4, Bool.false_eq_true,
              ↓reduceIte]; exact (int64_ofNat_eq_zeroExtend 0x5a8 (by decide)).symm,
            ⟨stF, p2, vb1, hstFL, hp2L, hvb1L, hmem, rfl, rfl, rfl,
              fun r hr => by dsimp only; rw [RegFile.get_set_of_ne _ (Ne.symm hr), hregs]⟩,
            by simp [tailLk, h4]⟩
        · simp only [↓reduceIte]
          bct_jmp 0x710 0x714 (-1776) 0x020
          refine .done _ ⟨by
            simp only [tailPc, h4,
              ↓reduceIte]; exact (int64_ofNat_eq_zeroExtend 0x020 (by decide)).symm,
            ⟨stF, p2, vb1, hstFL, hp2L, hvb1L, hmem, rfl, rfl, rfl,
              fun r hr => by dsimp only; rw [RegFile.get_set_of_ne _ (Ne.symm hr), hregs]⟩,
            by simp [tailLk, h4]⟩)
  rw [hstT, hpT, hvbT] at hsT
  have hTrc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [10] → cT.regs.get r = cB.regs.get r :=
    fun r hr hnm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
      rw [hregT r hr, hTpres r (reg_ne_of_toNat_ne hnm), cB.toScratchRegFile_get_lt16 hr]
  have hregT' :=
    core0RegInv_of_pres hregB hTrc (by decide) (by decide) (by decide) (by decide) (by decide)
  have hfT0 : shT.fifos = sh₀.fifos := by rw [hfT, hfB, hfA, hfN, hfJ]
  have heT0 : shT.eventBits = sh₀.eventBits := by rw [heT, heB, heA, heN, heJ]
  have hfeT0 : shT.fifoEvents = sh₀.fifoEvents := by rw [hfeT, hfeB, hfeA, hfeN, hfeJ]
  have hPre := ((((Core0HostExec.of_single hJ).trans (Core0HostExec.of_coreIoExec hNtt)).trans
    hExA).trans hExB).trans (Core0HostExec.of_coreIoExec hTail)
  cases h4 : ((flags &&& 4#32) == 0#32)
  · have hne4 : (flags &&& 4#32) ≠ 0#32 := by intro h; simp [h] at h4
    have ⟨hf0E, haggR⟩ := henc hne4
    have haggT : shT.aggregatedEvents = sh₀.aggregatedEvents := by
      unfold BioSharedState.aggregatedEvents; rw [hfT0, heT0, hfeT0]
    obtain ⟨cF, shF, hEnc, hsF, hregF, hpcF, hfF0, hfFOth, heF, hfeF⟩ :=
      c0_enc12_poly_a_exec hsT hregT' (by simpa [tailPc, h4] using hpcT)
        (by rw [hfT0]; exact hf0E) (by rw [haggT]; exact haggR)
    refine ⟨cF, shF, stF, ?_, hsF, hStPres, hregF, hpcF,
      hfF0.trans hf0E.symm, fun fid hne => (hfFOth fid hne).trans (by rw [hfT0]),
      heF.trans heT0, hfeF.trans hfeT0⟩
    rw [haggT] at hEnc
    have hAll := hPre.trans hEnc
    simp only [cbdDonePcs, tailLk, h4, Bool.false_eq_true, ↓reduceIte, fetchPcsOfLeak,
      fetchPcsOfLeak_append, List.append_nil, List.nil_append, List.append_assoc] at hAll ⊢
    exact hAll
  · refine ⟨cT, shT, stF, ?_, hsT, hStPres, hregT', by simpa [tailPc, h4] using hpcT,
      by rw [hfT0], fun fid _ => by rw [hfT0], heT0, hfeT0⟩
    simp only [cbdDonePcs, tailLk, h4, ↓reduceIte, fetchPcsOfLeak, List.append_nil,
      List.append_assoc] at hPre ⊢
    exact hPre

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

