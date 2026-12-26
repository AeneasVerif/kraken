/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.Core1Comb

/-!
# Complete `ed25519_1core.bin` Prologue, SafeGCD Setup & Epilogue (`Ed25519_1Bio.Core1Finish`)

Completes the remaining segments of `ed25519_1core.bin` around `Core1Comb` and `Core1SafeGcdRun`:
1. `core1_start_spec` (`0x000..0x4ee`): `_start` (`lui sp, 1; j main`), stack frame alloc (`-160`),
   `r[0]` pop, and start cycle-counter push (`pushClk 3` at `0x4ec`).
2. `core1_sg_setup_spec` (`0x614..0x658`): allocates `-48` (`sp = 4 * 972`), copies `Z → g`,
   initializes `f = p25519`, `d = 0`, `e = inv2_590` (from literal pool at `0x62c`), `δ = -1`, `s10
   = 20`.
3. `core1_encode_pre_clk_spec` (`0x6cc..0x6f8`): `pop_xy`, affine `x = X * Z⁻¹`, `y = Y * Z⁻¹`,
   sign-bit packing `y || ((x & 1) << 255)`, matching `Ed25519.edScalarmultBaseSpec`.
4. `core1_encode_post_clk_spec` (`0x6f8..0x708`): end cycle-counter read (`readClk` at `0x6f8`),
   30-bit elapsed cycle delta, `push8_x18` of encoded point to FIFO2, and cycle delta push to FIFO3.
5. `core1_full_exec_spec` (`0x000..0x708`): full compositional `Core1Exec` theorem for
   `ed25519_1core.bin` from `pc = 0` to `pc = 0x708` (`c.unimp`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
  (edPointEncode_congr edScalarmult_valid)
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
  (limbs32Val words32ToBytes wordToBytesLE SafeGcd590Assumptions inv2_590)

@[expose] public section

/-! ## 1. Prologue (`0x000..0x4ee`, Including Start `pushClk 3` at `0x4ec`) -/

private theorem execFastOp_addi_mem (cid : CoreId) (rd rs : SReg) (imm : BitVec 32) (sz : Nat)
    (s : FastState) :
    (execFastOp cid {} (.addi rd rs imm) sz s).mem = s.mem := by
  dsimp only [execFastOp]; rw [mem_with_pc, mem_setR]

private theorem execFastOp_addi_fifos (cid : CoreId) (rd rs : SReg) (imm : BitVec 32) (sz : Nat)
    (s : FastState) :
    (execFastOp cid {} (.addi rd rs imm) sz s).f0 = s.f0 ∧
    (execFastOp cid {} (.addi rd rs imm) sz s).f1 = s.f1 ∧
    (execFastOp cid {} (.addi rd rs imm) sz s).f2 = s.f2 ∧
    (execFastOp cid {} (.addi rd rs imm) sz s).f3 = s.f3 := by
  dsimp only [execFastOp]
  exact ⟨by rw [f0_with_pc, f0_setR], by rw [f1_with_pc, f1_setR],
    by rw [f2_with_pc, f2_setR], by rw [f3_with_pc, f3_setR]⟩

private theorem execFastOp_addi_getR_same (cid : CoreId) (rd rs : SReg) (imm : BitVec 32) (sz : Nat)
    (s : FastState)
    (hrd : rd ≠ .x0) :
    (execFastOp cid {} (.addi rd rs imm) sz s).getR rd = s.getR rs + imm := by
  dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_same _ _ _ hrd]

private theorem execFastOp_addi_pc (cid : CoreId) (rd rs : SReg) (imm : BitVec 32) (sz : Nat)
    (s : FastState) :
    (execFastOp cid {} (.addi rd rs imm) sz s).pc = (s.pc + BitVec.ofNat 32 sz) &&& ~~~1#32 := rfl

private theorem execFastOp_jal_pc (cid : CoreId) (rd : SReg) (imm : BitVec 32) (sz : Nat)
    (s : FastState) :
    (execFastOp cid {} (.jal rd imm) sz s).pc = (s.pc + imm) &&& ~~~1#32 := rfl

private theorem execFastOp_jal_mem (cid : CoreId) (rd : SReg) (imm : BitVec 32) (sz : Nat)
    (s : FastState) :
    (execFastOp cid {} (.jal rd imm) sz s).mem = s.mem := by
  dsimp only [execFastOp]; rw [mem_with_pc, mem_setR]

private theorem execFastOp_jal_fifos (cid : CoreId) (rd : SReg) (imm : BitVec 32) (sz : Nat)
    (s : FastState) :
    (execFastOp cid {} (.jal rd imm) sz s).f0 = s.f0 ∧
    (execFastOp cid {} (.jal rd imm) sz s).f1 = s.f1 ∧
    (execFastOp cid {} (.jal rd imm) sz s).f2 = s.f2 ∧
    (execFastOp cid {} (.jal rd imm) sz s).f3 = s.f3 := by
  dsimp only [execFastOp]
  exact ⟨by rw [f0_with_pc, f0_setR], by rw [f1_with_pc, f1_setR],
    by rw [f2_with_pc, f2_setR], by rw [f3_with_pc, f3_setR]⟩

private theorem execFastOp_jal_getR_same (cid : CoreId) (rd : SReg) (imm : BitVec 32) (sz : Nat)
    (s : FastState)
    (hrd : rd ≠ .x0) :
    (execFastOp cid {} (.jal rd imm) sz s).getR rd = (s.pc + BitVec.ofNat 32 sz) &&& ~~~1#32 := by
  dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_same _ _ _ hrd]

private theorem execFastOp_jal_getR_ne (cid : CoreId) (rd r : SReg) (imm : BitVec 32) (sz : Nat)
    (s : FastState)
    (hne : r ≠ rd) :
    (execFastOp cid {} (.jal rd imm) sz s).getR r = s.getR r := by
  dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (Ne.symm hne)]

private theorem core1_start_spec (cid : CoreId) (fs : FastState)
    (envs : List BioCoreEnv) (r : List (BitVec 32))
    (hLen : envs.length = 5) (hrL : r.length = 8)
    (hpc : fs.pc = 0#32)
    (hf0 : fs.f0.entries = r)
    (hf3 : fs.f3.entries.length ≤ 8) :
    ∃ fs', Core1Exec cid (core1StartPcs ++ [0x000004ec#32]) fs fs' envs ∧
      fs'.pc = 0x000004ee#32 ∧ fs'.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      fs'.getR .x13 = r.getD 0 0#32 ∧
      fs'.mem = fs.mem ∧ fs'.f0.entries = r.drop 1 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧
      fs'.f3.entries = fs.f3.entries ++ [BitVec.ofNat 2 cid.val ++ (envs.getD 4 {}).clkCount] := by
  rcases envs with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | _⟩⟩⟩⟩⟩ <;> simp at hLen
  have h0 := tail_ctrl_step cid 0 (by decide) 0x000 (.lui .x2 1#32) 4 fs rfl rfl hpc trivial
  obtain ⟨s1, hs1⟩ : ∃ x, x = execFastOp cid {} (.lui .x2 1#32) 4 fs := ⟨_, rfl⟩
  replace h0 := hs1 ▸ h0
  have hs1pc : s1.pc = 0x00000004#32 := by rw [hs1]; dsimp only [execFastOp]; rw [hpc]; decide
  have hs1x2 : s1.getR .x2 = BitVec.ofNat 32 (4 * 1024) := by
    rw [hs1]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_same _ _ _ (by decide)]; decide
  have hs1m : s1.mem = fs.mem := by rw [hs1]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR]
  have hs1f : s1.f0 = fs.f0 ∧ s1.f1 = fs.f1 ∧ s1.f2 = fs.f2 ∧ s1.f3 = fs.f3 := by
    rw [hs1]; dsimp only [execFastOp]
    exact ⟨by rw [f0_with_pc, f0_setR], by rw [f1_with_pc, f1_setR], by rw [f2_with_pc, f2_setR],
      by rw [f3_with_pc, f3_setR]⟩
  have h1 := tail_ctrl_step cid 1 (by decide) 0x004 (.jal .x0 0x4e4#32) 2 s1 rfl rfl hs1pc trivial
  have h1Eq : execFastOp cid {} (.jal .x0 0x4e4#32) 2 s1 = { s1 with pc := 0x000004e8#32 } := by
    dsimp only [execFastOp, FastState.setR]; rw [hs1pc]; congr 1
  rw [h1Eq] at h1
  obtain ⟨s2, hs2⟩ : ∃ x, x = { s1 with pc := 0x000004e8#32 } := ⟨_, rfl⟩
  replace h1 := hs2 ▸ h1
  have hs2pc : s2.pc = 0x000004e8#32 := by rw [hs2]
  have hs2x2 : s2.getR .x2 = BitVec.ofNat 32 (4 * 1024) := by rw [hs2, getR_with_pc, hs1x2]
  have hs2m : s2.mem = fs.mem := by rw [hs2, mem_with_pc, hs1m]
  have hs2f : s2.f0 = fs.f0 ∧ s2.f1 = fs.f1 ∧ s2.f2 = fs.f2 ∧ s2.f3 = fs.f3 := by
    rw [hs2]; exact ⟨hs1f.1, hs1f.2.1, hs1f.2.2.1, hs1f.2.2.2⟩
  have h2 :=
    core1_single_op_step cid 41 (by decide) 0x4e8
    (.addi .x2 .x2 0xffffff60#32) 2 s2 rfl hs2pc rfl trivial
  obtain ⟨s3, hs3⟩ : ∃ x, x = execFastOp cid {} (.addi .x2 .x2 0xffffff60#32) 2 s2 := ⟨_, rfl⟩
  replace h2 := hs3 ▸ h2
  have hs3pc : s3.pc = 0x000004ea#32 := by rw [hs3, execFastOp_addi_pc, hs2pc]; decide
  have hs3x2 : s3.getR .x2 = BitVec.ofNat 32 (4 * 984) := by
    rw [hs3, execFastOp_addi_getR_same _ _ _ _ _ _ (by decide), hs2x2]
    exact bv32_ptr_sub 1024 40 (by decide) (by decide)
  have hs3m : s3.mem = fs.mem := by rw [hs3, execFastOp_addi_mem, hs2m]
  have hs3f : s3.f0 = fs.f0 ∧ s3.f1 = fs.f1 ∧ s3.f2 = fs.f2 ∧ s3.f3 = fs.f3 := by
    have hf := execFastOp_addi_fifos cid .x2 .x2 0xffffff60#32 2 s2
    rw [← hs3] at hf
    exact ⟨hf.1.trans hs2f.1, hf.2.1.trans hs2f.2.1, hf.2.2.1.trans hs2f.2.2.1,
      hf.2.2.2.trans hs2f.2.2.2⟩
  rcases r with _ | ⟨r0, rRest⟩
  · simp at hrL
  have h3 := core1_single_op_step cid 42 (by decide) 0x4ea (.fifoPop .x13 0) 2 s3 rfl hs3pc rfl
    (by dsimp only [fastOpReady]; rw [getFifo_0, hs3f.1, BioFifo.readable, hf0]; rfl)
  obtain ⟨s4, hs4⟩ : ∃ x, x = execFastOp cid {} (.fifoPop .x13 0) 2 s3 := ⟨_, rfl⟩
  replace h3 := hs4 ▸ h3
  have hs4pc : s4.pc = 0x000004ec#32 := by rw [hs4]; dsimp only [execFastOp]; rw [hs3pc]; decide
  have hs4x2 : s4.getR .x2 = BitVec.ofNat 32 (4 * 984) := by
    rw [hs4]
    dsimp only [execFastOp]
    rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), getR_setFifo, hs3x2]
  have hs4x13 : s4.getR .x13 = r0 := by
    rw [hs4]
    dsimp only [execFastOp]
    rw [getR_with_pc, getR_setR_same _ _ _ (by decide), getFifo_0, hs3f.1, BioFifo.pop, hf0]
  have hs4m : s4.mem = fs.mem := by
    rw [hs4]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR, mem_setFifo, hs3m]
  have hs4f0 : s4.f0.entries = rRest := by
    rw [hs4]
    dsimp only [execFastOp]
    rw [f0_with_pc, f0_setR, f0_setFifo_0, getFifo_0, hs3f.1, BioFifo.pop, hf0]
  have hs4f1 : s4.f1 = fs.f1 := by
    rw [hs4]; dsimp only [execFastOp]; rw [f1_with_pc, f1_setR, f1_setFifo_0, hs3f.2.1]
  have hs4f2 : s4.f2 = fs.f2 := by
    rw [hs4]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, f2_setFifo_0, hs3f.2.2.1]
  have hs4f3 : s4.f3 = fs.f3 := by
    rw [hs4]; dsimp only [execFastOp]; rw [f3_with_pc, f3_setR, f3_setFifo_0, hs3f.2.2.2]
  have h4 := Core1Exec.of_step cid 0x4ec (.pushClk 3) 2 e4 s4
    (cert_ed_ctrl 43 (by decide) (0x4ec, .pushClk 3, 2) rfl) hs4pc
    (by simp only [fastOpReady, getFifo_3, hs4f3]; exact bioFifo_writable_of_lt hf3)
  obtain ⟨fs', hfs'⟩ : ∃ x, x = execFastOp cid e4 (.pushClk 3) 2 s4 := ⟨_, rfl⟩
  replace h4 := hfs' ▸ h4
  have hPure4 : Core1Pure cid core1StartPcs fs s4 := ((h0.trans h1).trans h2).trans h3
  have hExec := (hPure4 [e0, e1, e2, e3] rfl).trans h4
  refine ⟨fs', hExec,
    by rw [hfs']; dsimp only [execFastOp]; rw [hs4pc]; decide,
    by rw [hfs']; dsimp only [execFastOp]; rw [getR_with_pc, getR_setFifo, hs4x2],
    by rw [hfs']; dsimp only [execFastOp]; rw [getR_with_pc, getR_setFifo, hs4x13]; rfl,
    by rw [hfs']; dsimp only [execFastOp]; rw [mem_with_pc, mem_setFifo, hs4m],
    by rw [hfs']; dsimp only [execFastOp]; rw [f0_with_pc, f0_setFifo_3, hs4f0]; rfl,
    by rw [hfs']; dsimp only [execFastOp]; rw [f1_with_pc, f1_setFifo_3, hs4f1],
    by rw [hfs']; dsimp only [execFastOp]; rw [f2_with_pc, f2_setFifo_3, hs4f2],
    by rw [hfs']; dsimp only [execFastOp]; rw [f3_with_pc, f3_setFifo_3, getFifo_3, hs4f3]
       rw [bioFifo_push_entries_ed (bioFifo_writable_of_lt hf3)]; rfl⟩

/-! ## 2. SafeGCD Frame Setup (`0x614..0x658`) -/

private theorem core1_e0_word (i : Nat) (hi : i < 8) :
    core1Tree.get 10 (395 + i) = safeGcdE0Words.getD i 0#32 := by
  have hall : (List.range 8).all
      (fun j => core1Tree.get 10 (395 + j) == safeGcdE0Words.getD j 0#32) = true := by
    decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp hall i (List.mem_range.mpr hi))

private theorem core1_sg_setup_spec (cid : CoreId) (fs : FastState) (z : Nat)
    (him : Core1ImemOk fs)
    (hpc : fs.pc = 0x00000614#32)
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * 984))
    (hZ : memVal8 fs 1000 = z) :
    ∃ fs', Core1Pure cid core1SgSetupPcs fs fs' ∧
      fs'.pc = 0x00000658#32 ∧ fs'.getR .x2 = BitVec.ofNat 32 (4 * 972) ∧
      fs'.getR .x26 = 20#32 ∧
      fs'.mem (BitVec.ofNat 10 999) = 0xffffffff#32 ∧
      memVal8 fs' 990 = p25519 ∧ fs'.mem (BitVec.ofNat 10 998) = 0#32 ∧
      memVal8 fs' 972 = z ∧ fs'.mem (BitVec.ofNat 10 980) = 0#32 ∧
      memVal8 fs' 1000 = 0 ∧ memVal8 fs' 1008 = inv2_590 ∧
      (∀ a : BitVec 10, a.toNat < 972 → fs'.mem a = fs.mem a) ∧
      fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  -- 1. Block 0 (`0x614..0x61a`) + `0x61a`: `jal copy_w8` (`1000 -> 972`)
  have hC0 := cert_tail_blk 0 (by decide) _ _ _ _ rfl
  have hB0 := Core1Pure.of_straight cid _ 0x614 0x61a _ fs hC0.1 hC0.2.1 hC0.2.2 hpc
    (opsReady_of_alu _ _ _ rfl)
  obtain ⟨s0a, hs0a⟩ : ∃ x, x = execOpsPure [.addi .x2 .x2 0xffffffd0#32, .addi .x10 .x2 0x70#32,
      .add .x11 .x0 .x2] fs := ⟨_, rfl⟩
  obtain ⟨s0, hs0⟩ : ∃ x, x = { s0a with pc := 0x0000061a#32 } := ⟨_, rfl⟩
  replace hB0 : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x614 3)) fs s0 := by
    rw [hs0, hs0a]; exact hB0
  have hs0a' : s0a =
    ((fs.setR .x2 (BitVec.ofNat 32 (4 * 972))).setR .x10 (BitVec.ofNat 32 (4 * 1000))).setR
      .x11 (BitVec.ofNat 32 (4 * 972)) := by
    rw [hs0a]; dsimp only [execOpsPure, execOpPure]
    rw [hsp, show BitVec.ofNat 32 (4 * 984) + 0xffffffd0#32 = BitVec.ofNat 32 (4 * 972) by decide,
      getR_setR_same _ _ _ (by decide),
      show BitVec.ofNat 32 (4 * 972) + 0x70#32 = BitVec.ofNat 32 (4 * 1000) by decide,
      core1_getR_x0, BitVec.zero_add, getR_setR_ne _ _ _ _ (by decide),
        getR_setR_same _ _ _ (by decide)]
  have hJ1 :=
    tail_ctrl_step cid 2 (by decide) 0x61a (.jal .x1 0x212#32) 2 s0 rfl rfl (by rw [hs0]) trivial
  obtain ⟨s1, hs1⟩ : ∃ x, x = execFastOp cid {} (.jal .x1 0x212#32) 2 s0 := ⟨_, rfl⟩
  replace hJ1 := hs1 ▸ hJ1
  have hs1m : s1.mem = fs.mem := by
    rw [hs1]
    dsimp only [execFastOp]
    rw [mem_with_pc, mem_setR, hs0, mem_with_pc, hs0a', mem_setR, mem_setR, mem_setR]
  have hs1sp : s1.getR .x2 = BitVec.ofNat 32 (4 * 972) := by
    rw [hs1]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), hs0,
      getR_with_pc, hs0a', getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
      getR_setR_same _ _ _ (by decide)]
  have ⟨s2, hCp1, h2pc, h2sl, h2fm, h2sp, _, _, _, h2f0, h2f1, h2f2, h2f3⟩ :=
    core1_copy_w8_spec cid s1 1000 972 0x0000061c#32 (by decide) (by decide) (by decide)
      (Or.inr (by decide))
      (by rw [hs1]; dsimp only [execFastOp]; rw [hs0]; dsimp only; decide)
      (by rw [hs1]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
        hs0,
            getR_with_pc, hs0a', getR_setR_ne _ _ _ _ (by decide),
              getR_setR_same _ _ _ (by decide)])
      (by rw [hs1]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
        hs0,
            getR_with_pc, hs0a', getR_setR_same _ _ _ (by decide)])
      (by rw [hs1]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_same _ _ _ (by decide),
        hs0]; dsimp only; decide)
      (by decide)
  have h2sp' : s2.getR .x2 = BitVec.ofNat 32 (4 * 972) := h2sp.trans hs1sp
  -- 2. Block 1 (`0x61c..0x620`) + `0x620`: `jal init_p` (`f` at `990`)
  have hC1 := cert_tail_blk 1 (by decide) _ _ _ _ rfl
  have hsw32 : ed25519_1core.imageBytes ≤ (s2.getR .x2 + 0x20#32).toNat ∧
      (s2.getR .x2 + 0x20#32).toNat < 0x1000 ∧ (s2.getR .x2 + 0x20#32).extractLsb' 0 2 = 0#2 := by
    rw [h2sp']; exact bv32_sw_ready 972 32 (by rw [core1_imageBytes_eq]; decide) (by decide) rfl
  have hB1 := Core1Pure.of_straight cid _ 0x61c 0x620 _ s2 hC1.1 hC1.2.1 hC1.2.2 h2pc
    (by simp only [opsReady, fastOpReady]; exact ⟨hsw32, trivial, trivial⟩)
  obtain ⟨s3a, hs3a⟩ : ∃ x, x = execOpsPure [.sw .x0 .x2 0x20#32, .addi .x10 .x2 0x48#32] s2 :=
    ⟨_, rfl⟩
  obtain ⟨s3, hs3⟩ : ∃ x, x = { s3a with pc := 0x00000620#32 } := ⟨_, rfl⟩
  replace hB1 : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x61c 2)) s2 s3 := by
    rw [hs3, hs3a]; exact hB1
  have hs3a' : s3a =
    (s2.writeMem (BitVec.ofNat 10 980) 0#32).setR .x10 (BitVec.ofNat 32 (4 * 990)) := by
    rw [hs3a]; dsimp only [execOpsPure, execOpPure]
    rw [core1_getR_x0, h2sp', extractWordIdx_add 972 8 (by decide), getR_writeMem, h2sp',
      show BitVec.ofNat 32 (4 * 972) + 0x48#32 = BitVec.ofNat 32 (4 * 990) by decide]
  have hJ2 :=
    tail_ctrl_step cid 3 (by decide) 0x620 (.jal .x1 0x1f6#32) 2 s3 rfl rfl (by rw [hs3]) trivial
  obtain ⟨s4, hs4⟩ : ∃ x, x = execFastOp cid {} (.jal .x1 0x1f6#32) 2 s3 := ⟨_, rfl⟩
  replace hJ2 := hs4 ▸ hJ2
  have hs4sp : s4.getR .x2 = BitVec.ofNat 32 (4 * 972) := by
    rw [hs4]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), hs3,
      getR_with_pc, hs3a', getR_setR_ne _ _ _ _ (by decide), getR_writeMem, h2sp']
  have hs4m : s4.mem = (s2.writeMem (BitVec.ofNat 10 980) 0#32).mem := by
    rw [hs4]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR, hs3, mem_with_pc, hs3a', mem_setR]
  have ⟨s5, hInitP, h5pc, _, h5p, h5fm, h5sp, _, _, _, h5f0, h5f1, h5f2, h5f3⟩ :=
    core1_init_p_spec cid s4 990 0x00000622#32 (by decide) (by decide)
      (by rw [hs4]; dsimp only [execFastOp]; rw [hs3]; dsimp only; decide)
      (by rw [hs4]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
        hs3,
            getR_with_pc, hs3a', getR_setR_same _ _ _ (by decide)])
      (by rw [hs4]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_same _ _ _ (by decide),
        hs3]; dsimp only; decide)
      (by decide)
  have h5sp' : s5.getR .x2 = BitVec.ofNat 32 (4 * 972) := h5sp.trans hs4sp
  -- 3. Block 2 (`0x622..0x626`) + `0x626`: `jal zero_w8` (`d` at `1000`)
  have hC2 := cert_tail_blk 2 (by decide) _ _ _ _ rfl
  have hsw104 : ed25519_1core.imageBytes ≤ (s5.getR .x2 + 0x68#32).toNat ∧
      (s5.getR .x2 + 0x68#32).toNat < 0x1000 ∧ (s5.getR .x2 + 0x68#32).extractLsb' 0 2 = 0#2 := by
    rw [h5sp']; exact bv32_sw_ready 972 104 (by rw [core1_imageBytes_eq]; decide) (by decide) rfl
  have hB2 := Core1Pure.of_straight cid _ 0x622 0x626 _ s5 hC2.1 hC2.2.1 hC2.2.2 h5pc
    (by simp only [opsReady, fastOpReady]; exact ⟨hsw104, trivial, trivial⟩)
  obtain ⟨s6a, hs6a⟩ : ∃ x, x = execOpsPure [.sw .x0 .x2 0x68#32, .addi .x10 .x2 0x70#32] s5 :=
    ⟨_, rfl⟩
  obtain ⟨s6, hs6⟩ : ∃ x, x = { s6a with pc := 0x00000626#32 } := ⟨_, rfl⟩
  replace hB2 : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x622 2)) s5 s6 := by
    rw [hs6, hs6a]; exact hB2
  have hs6a' : s6a =
    (s5.writeMem (BitVec.ofNat 10 998) 0#32).setR .x10 (BitVec.ofNat 32 (4 * 1000)) := by
    rw [hs6a]; dsimp only [execOpsPure, execOpPure]
    rw [core1_getR_x0, h5sp', extractWordIdx_add 972 26 (by decide), getR_writeMem, h5sp',
      show BitVec.ofNat 32 (4 * 972) + 0x70#32 = BitVec.ofNat 32 (4 * 1000) by decide]
  have hJ3 :=
    tail_ctrl_step cid 4 (by decide) 0x626 (.jal .x1 0xfffffe06#32) 2 s6 rfl rfl
    (by rw [hs6]) trivial
  obtain ⟨s7, hs7⟩ : ∃ x, x = execFastOp cid {} (.jal .x1 0xfffffe06#32) 2 s6 := ⟨_, rfl⟩
  replace hJ3 := hs7 ▸ hJ3
  have hs7f := execFastOp_jal_fifos cid .x1 0xfffffe06#32 2 s6
  rw [← hs7] at hs7f
  have hs7sp : s7.getR .x2 = BitVec.ofNat 32 (4 * 972) := by
    rw [hs7, execFastOp_jal_getR_ne _ _ _ _ _ _ (by decide), hs6,
      getR_with_pc, hs6a', getR_setR_ne _ _ _ _ (by decide), getR_writeMem, h5sp']
  have hs7m : s7.mem = (s5.writeMem (BitVec.ofNat 10 998) 0#32).mem := by
    rw [hs7, execFastOp_jal_mem, hs6, mem_with_pc, hs6a', mem_setR]
  have ⟨s8, hZ8, h8pc, h8z, h8fm, h8sp, _, _, _, _, _, h8f0, h8f1, h8f2, h8f3⟩ :=
    core1_zero_w8_spec cid s7 1000 0x00000628#32 (by decide) (by decide)
      (by rw [hs7, execFastOp_jal_pc, hs6]; dsimp only; decide)
      (by rw [hs7, execFastOp_jal_getR_ne _ _ _ _ _ _ (by decide), hs6,
            getR_with_pc, hs6a', getR_setR_same _ _ _ (by decide)])
      (by rw [hs7, execFastOp_jal_getR_same _ _ _ _ _ (by decide), hs6]; dsimp only; decide)
      (by decide)
  have h8sp' : s8.getR .x2 = BitVec.ofNat 32 (4 * 972) := h8sp.trans hs7sp
  -- 4. `0x628`: `jal a0, .Lafter_e0` + `0x64c`: `addi a1, sp, 144` + `0x64e`: `jal copy_w8` (`395
  -- -> 1008`)
  have hJe0 := tail_ctrl_step cid 5 (by decide) 0x628 (.jal .x10 0x24#32) 4 s8 rfl rfl h8pc trivial
  obtain ⟨s9, hs9⟩ : ∃ x, x = execFastOp cid {} (.jal .x10 0x24#32) 4 s8 := ⟨_, rfl⟩
  replace hJe0 := hs9 ▸ hJe0
  have hA144 := tail_ctrl_step cid 6 (by decide) 0x64c (.addi .x11 .x2 0x90#32) 2 s9 rfl rfl
    (by rw [hs9]; dsimp only [execFastOp]; rw [h8pc]; decide) trivial
  obtain ⟨s10, hs10⟩ : ∃ x, x = execFastOp cid {} (.addi .x11 .x2 0x90#32) 2 s9 := ⟨_, rfl⟩
  replace hA144 := hs10 ▸ hA144
  have hJ4 := tail_ctrl_step cid 7 (by decide) 0x64e (.jal .x1 0x1de#32) 2 s10 rfl rfl
    (by rw [hs10]; dsimp only [execFastOp]; rw [hs9]; dsimp only [execFastOp]; rw
      [h8pc]; decide) trivial
  obtain ⟨s11, hs11⟩ : ∃ x, x = execFastOp cid {} (.jal .x1 0x1de#32) 2 s10 := ⟨_, rfl⟩
  replace hJ4 := hs11 ▸ hJ4
  have hs11sp : s11.getR .x2 = BitVec.ofNat 32 (4 * 972) := by
    rw [hs11]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), hs10]
    dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), hs9]
    dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), h8sp']
  have hs11m : s11.mem = s8.mem := by
    rw [hs11]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR, hs10]; dsimp only [execFastOp]
    rw [mem_with_pc, mem_setR, hs9]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR]
  have ⟨s12, hCp2, h12pc, h12sl, h12fm, h12sp, _, _, _, h12f0, h12f1, h12f2, h12f3⟩ :=
    core1_copy_w8_spec cid s11 395 1008 0x00000650#32 (by decide) (by decide) (by decide)
      (Or.inl (by decide))
      (by rw [hs11]; dsimp only [execFastOp]; rw [hs10]; dsimp only [execFastOp]; rw
        [hs9]; dsimp only [execFastOp]; rw [h8pc]; decide)
      (by rw [hs11]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
        hs10]
          dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), hs9]
          dsimp only [execFastOp]
          rw [getR_with_pc, getR_setR_same _ _ _ (by decide), h8pc]
          decide)
      (by rw [hs11]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
        hs10]
          dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_same _ _ _ (by decide), hs9]
          dsimp only [execFastOp]
          rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), h8sp']
          decide)
      (by rw [hs11]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_same _ _ _ (by decide),
        hs10]
          dsimp only [execFastOp]; rw [hs9]; dsimp only [execFastOp]; rw [h8pc]; decide)
      (by decide)
  have h12sp' : s12.getR .x2 = BitVec.ofNat 32 (4 * 972) := h12sp.trans hs11sp
  -- 5. Block 3 (`0x650..0x658`): `delta = -1` at `999`, `x26 = 20`
  have hC3 := cert_tail_blk 3 (by decide) _ _ _ _ rfl
  have hsw108 : ed25519_1core.imageBytes ≤ (s12.getR .x2 + 0x6c#32).toNat ∧
      (s12.getR .x2 + 0x6c#32).toNat < 0x1000 ∧ (s12.getR .x2 + 0x6c#32).extractLsb' 0 2 = 0#2 := by
    rw [h12sp']; exact bv32_sw_ready 972 108 (by rw [core1_imageBytes_eq]; decide) (by decide) rfl
  have hB3 := Core1Pure.of_straight cid _ 0x650 0x658 _ s12 hC3.1 hC3.2.1 hC3.2.2 h12pc
    (by simp only [opsReady, execOpPure, fastOpReady, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte]
        exact ⟨trivial, hsw108, trivial, trivial⟩)
  obtain ⟨fs'a, hfs'a⟩ : ∃ x, x = execOpsPure [.addi .x13 .x0 0xffffffff#32, .sw .x13 .x2 0x6c#32,
      .addi .x26 .x0 20#32] s12 := ⟨_, rfl⟩
  obtain ⟨fs', hfs'⟩ : ∃ x, x = { fs'a with pc := 0x00000658#32 } := ⟨_, rfl⟩
  replace hB3 : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x650 4)) s12 fs' := by
    rw [hfs', hfs'a]; exact hB3
  have hfs'a' : fs'a =
    ((s12.setR .x13 0xffffffff#32).writeMem (BitVec.ofNat 10 999) 0xffffffff#32).setR
      .x26 20#32 := by
    rw [hfs'a]; dsimp only [execOpsPure, execOpPure]
    rw [core1_getR_x0, BitVec.zero_add, getR_setR_ne _ _ _ _ (by decide), h12sp',
      extractWordIdx_add 972 27 (by decide), getR_setR_same _ _ _ (by decide),
      core1_getR_x0, BitVec.zero_add]
  have h'm : ∀ a : BitVec 10,
    fs'.mem a = if a = BitVec.ofNat 10 999 then 0xffffffff#32 else s12.mem a := fun a => by
    rw [hfs', mem_with_pc, hfs'a', mem_setR, core1_mem_writeMem_ite, mem_setR]
  have hLow12 : ∀ a : BitVec 10, a.toNat < 972 → s12.mem a = fs.mem a := fun a ha => by
    have hne998 : a ≠ BitVec.ofNat 10 998 := by intro h; rw [h, BitVec.toNat_ofNat] at ha; omega
    have hne980 : a ≠ BitVec.ofNat 10 980 := by intro h; rw [h, BitVec.toNat_ofNat] at ha; omega
    rw [h12fm a (Or.inl (by omega)), hs11m, h8fm a (Or.inl (by omega)), hs7m,
      core1_mem_writeMem_ite,
      ite_eq_right_of_eq_false _ _ (eq_false hne998), h5fm a (Or.inl (by omega)), hs4m,
        core1_mem_writeMem_ite,
      ite_eq_right_of_eq_false _ _ (eq_false hne980), h2fm a (Or.inl (by omega)), hs1m]
  have hPcs : ((((((((((fastBlockPcs (decodeRangeTree core1Tree 0x614 3) ++ [0x0000061a#32]) ++
    copyW8Pcs) ++
      fastBlockPcs (decodeRangeTree core1Tree 0x61c 2)) ++ [0x00000620#32]) ++ initPPcs) ++
      fastBlockPcs (decodeRangeTree core1Tree 0x622 2)) ++ [0x00000626#32]) ++ zeroW8Pcs) ++
      [0x00000628#32]) ++ [0x0000064c#32]) ++ [0x0000064e#32] ++ copyW8Pcs ++
      fastBlockPcs (decodeRangeTree core1Tree 0x650 4) = core1SgSetupPcs := by
    dsimp only [core1SgSetupPcs]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hChain := ((((((((((((hB0.trans hJ1).trans hCp1).trans hB1).trans hJ2).trans hInitP).trans
    hB2).trans hJ3).trans hZ8).trans hJe0).trans hA144).trans hJ4).trans hCp2).trans hB3
  refine ⟨fs', hPcs ▸ hChain, by rw [hfs'],
    by rw [hfs', getR_with_pc, hfs'a', getR_setR_ne _ _ _ _ (by decide), getR_writeMem,
         getR_setR_ne _ _ _ _ (by decide), h12sp'],
    by rw [hfs', getR_with_pc, hfs'a', getR_setR_same _ _ _ (by decide)],
    by rw [h'm]; rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    fun a ha => by
      rw [h'm,
        ite_eq_right_of_eq_false _ _ (eq_false (by
          intro h; rw [h, BitVec.toNat_ofNat] at ha; omega))]
      exact hLow12 a ha,
    ?_, ?_, ?_, ?_⟩
  · rw [← h5p]; unfold memVal8; apply congrArg limbs32Val
    simp only [memSlice8, h'm, show (990#10 : BitVec 10) ≠ 999#10 by decide,
      show (991#10 : BitVec 10) ≠ 999#10 by decide, show (992#10 : BitVec 10) ≠ 999#10 by decide,
      show (993#10 : BitVec 10) ≠ 999#10 by decide, show (994#10 : BitVec 10) ≠ 999#10 by decide,
      show (995#10 : BitVec 10) ≠ 999#10 by decide, show (996#10 : BitVec 10) ≠ 999#10 by decide,
      show (997#10 : BitVec 10) ≠ 999#10 by decide, ↓reduceIte]
    repeat rw [h12fm _ (Or.inl (by decide)), hs11m, h8fm _ (Or.inl (by decide)), hs7m,
      core1_mem_writeMem_ite]
    simp only [show (990#10 : BitVec 10) ≠ 998#10 by decide,
      show (991#10 : BitVec 10) ≠ 998#10 by decide,
      show (992#10 : BitVec 10) ≠ 998#10 by decide, show (993#10 : BitVec 10) ≠ 998#10 by decide,
      show (994#10 : BitVec 10) ≠ 998#10 by decide, show (995#10 : BitVec 10) ≠ 998#10 by decide,
      show (996#10 : BitVec 10) ≠ 998#10 by decide, show (997#10 : BitVec 10) ≠ 998#10 by decide,
        ↓reduceIte]
  · rw [h'm, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), h12fm _ (Or.inl (by decide)),
      hs11m, h8fm _ (Or.inl (by decide)), hs7m, core1_mem_writeMem_ite]; rfl
  · rw [← hZ]; unfold memVal8; apply congrArg limbs32Val
    have hEq : memSlice8 fs' 972 = memSlice8 s2 972 := by
      simp only [memSlice8, h'm, show (972#10 : BitVec 10) ≠ 999#10 by decide,
        show (973#10 : BitVec 10) ≠ 999#10 by decide, show (974#10 : BitVec 10) ≠ 999#10 by decide,
        show (975#10 : BitVec 10) ≠ 999#10 by decide, show (976#10 : BitVec 10) ≠ 999#10 by decide,
        show (977#10 : BitVec 10) ≠ 999#10 by decide, show (978#10 : BitVec 10) ≠ 999#10 by decide,
        show (979#10 : BitVec 10) ≠ 999#10 by decide, ↓reduceIte]
      repeat rw [h12fm _ (Or.inl (by decide)), hs11m, h8fm _ (Or.inl (by decide)), hs7m,
        core1_mem_writeMem_ite]
      simp only [show (972#10 : BitVec 10) ≠ 998#10 by decide,
        show (973#10 : BitVec 10) ≠ 998#10 by decide,
        show (974#10 : BitVec 10) ≠ 998#10 by decide, show (975#10 : BitVec 10) ≠ 998#10 by decide,
        show (976#10 : BitVec 10) ≠ 998#10 by decide, show (977#10 : BitVec 10) ≠ 998#10 by decide,
        show (978#10 : BitVec 10) ≠ 998#10 by decide, show (979#10 : BitVec 10) ≠ 998#10 by decide,
          ↓reduceIte]
      repeat rw [h5fm _ (Or.inl (by decide)), hs4m, core1_mem_writeMem_ite]
      simp only [show (972#10 : BitVec 10) ≠ 980#10 by decide,
        show (973#10 : BitVec 10) ≠ 980#10 by decide,
        show (974#10 : BitVec 10) ≠ 980#10 by decide, show (975#10 : BitVec 10) ≠ 980#10 by decide,
        show (976#10 : BitVec 10) ≠ 980#10 by decide, show (977#10 : BitVec 10) ≠ 980#10 by decide,
        show (978#10 : BitVec 10) ≠ 980#10 by decide, show (979#10 : BitVec 10) ≠ 980#10 by decide,
          ↓reduceIte]
    rw [hEq, h2sl]; simp only [memSlice8, hs1m]
  · rw [h'm, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), h12fm _ (Or.inl (by decide)),
      hs11m, h8fm _ (Or.inl (by decide)), hs7m, core1_mem_writeMem_ite,
      ite_eq_right_of_eq_false _ _ (eq_false (by decide)), h5fm _ (Or.inl (by decide)),
      hs4m, core1_mem_writeMem_ite]; rfl
  · have hEq : ∀ j < 8, fs'.mem (BitVec.ofNat 10 (1000 + j)) = 0#32 := by
      intro j hj
      have hne999 : BitVec.ofNat 10 (1000 + j) ≠ BitVec.ofNat 10 999 := by
        intro h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1000 + j < 1024)] at this; omega
      rw [h'm, ite_eq_right_of_eq_false _ _ (eq_false hne999),
        h12fm _ (Or.inl (by simp only [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 1000 + j < 1024)]; omega)),
        hs11m]; exact h8z j hj
    have h0 := hEq 0 (by decide); rw [Nat.add_zero] at h0
    simp only [memVal8, memSlice8, limbs32Val, h0, hEq 1 (by decide), hEq 2 (by decide),
      hEq 3 (by decide),
      hEq 4 (by decide), hEq 5 (by decide), hEq 6 (by decide), hEq 7 (by decide)]; decide
  · rw [← safeGcdE0Words_val]; unfold memVal8; apply congrArg limbs32Val
    have hEq : memSlice8 fs' 1008 = memSlice8 s12 1008 := by
      simp only [memSlice8, h'm, show (1008#10 : BitVec 10) ≠ 999#10 by decide,
        show (1009#10 : BitVec 10) ≠ 999#10 by decide,
          show (1010#10 : BitVec 10) ≠ 999#10 by decide,
        show (1011#10 : BitVec 10) ≠ 999#10 by decide,
          show (1012#10 : BitVec 10) ≠ 999#10 by decide,
        show (1013#10 : BitVec 10) ≠ 999#10 by decide,
          show (1014#10 : BitVec 10) ≠ 999#10 by decide,
        show (1015#10 : BitVec 10) ≠ 999#10 by decide, ↓reduceIte]
    rw [hEq, h12sl]
    have hIm11 : ∀ j < 8, s11.mem (BitVec.ofNat 10 (395 + j)) = safeGcdE0Words.getD j 0#32 :=
      fun j hj => by
      have hne998 : BitVec.ofNat 10 (395 + j) ≠ BitVec.ofNat 10 998 := by
        intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 395 + j < 1024)] at this
        omega
      have hne980 : BitVec.ofNat 10 (395 + j) ≠ BitVec.ofNat 10 980 := by
        intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 395 + j < 1024)] at this
        omega
      rw [hs11m,
        h8fm _ (Or.inl (by simp only [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 395 + j < 1024)]; omega)),
        hs7m, core1_mem_writeMem_ite, ite_eq_right_of_eq_false _ _ (eq_false hne998),
        h5fm _ (Or.inl (by simp only [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 395 + j < 1024)]; omega)),
        hs4m, core1_mem_writeMem_ite, ite_eq_right_of_eq_false _ _ (eq_false hne980),
        h2fm _ (Or.inl (by simp only [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 395 + j < 1024)]; omega)),
        hs1m, him (395 + j) (by omega), core1_e0_word j hj]
    have h0 := hIm11 0 (by decide); rw [Nat.add_zero] at h0
    simp only [memSlice8, h0, hIm11 1 (by decide), hIm11 2 (by decide), hIm11 3 (by decide),
      hIm11 4 (by decide), hIm11 5 (by decide), hIm11 6 (by decide), hIm11 7 (by decide)]; rfl
  · rw [hfs', f0_with_pc, hfs'a', f0_setR, f0_writeMem, f0_setR, h12f0, hs11]
    dsimp only [execFastOp]
    rw [f0_with_pc, f0_setR, hs10]
    dsimp only [execFastOp]
    rw [f0_with_pc, f0_setR, hs9]
    dsimp only [execFastOp]
    rw [f0_with_pc, f0_setR, h8f0, hs7f.1, hs6, f0_with_pc, hs6a',
      f0_setR, f0_writeMem, h5f0,
        hs4]; dsimp only [execFastOp]; rw [f0_with_pc, f0_setR, hs3, f0_with_pc, hs3a',
      f0_setR, f0_writeMem, h2f0,
        hs1]; dsimp only [execFastOp]; rw [f0_with_pc, f0_setR, hs0, f0_with_pc, hs0a',
      f0_setR, f0_setR, f0_setR]
  · rw [hfs', f1_with_pc, hfs'a', f1_setR, f1_writeMem, f1_setR, h12f1, hs11]
    dsimp only [execFastOp]
    rw [f1_with_pc, f1_setR, hs10]
    dsimp only [execFastOp]
    rw [f1_with_pc, f1_setR, hs9]
    dsimp only [execFastOp]
    rw [f1_with_pc, f1_setR, h8f1, hs7f.2.1, hs6, f1_with_pc, hs6a',
      f1_setR, f1_writeMem, h5f1,
        hs4]; dsimp only [execFastOp]; rw [f1_with_pc, f1_setR, hs3, f1_with_pc, hs3a',
      f1_setR, f1_writeMem, h2f1,
        hs1]; dsimp only [execFastOp]; rw [f1_with_pc, f1_setR, hs0, f1_with_pc, hs0a',
      f1_setR, f1_setR, f1_setR]
  · rw [hfs', f2_with_pc, hfs'a', f2_setR, f2_writeMem, f2_setR, h12f2, hs11]
    dsimp only [execFastOp]
    rw [f2_with_pc, f2_setR, hs10]
    dsimp only [execFastOp]
    rw [f2_with_pc, f2_setR, hs9]
    dsimp only [execFastOp]
    rw [f2_with_pc, f2_setR, h8f2, hs7f.2.2.1, hs6, f2_with_pc, hs6a',
      f2_setR, f2_writeMem, h5f2,
        hs4]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, hs3, f2_with_pc, hs3a',
      f2_setR, f2_writeMem, h2f2,
        hs1]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, hs0, f2_with_pc, hs0a',
      f2_setR, f2_setR, f2_setR]
  · rw [hfs', f3_with_pc, hfs'a', f3_setR, f3_writeMem, f3_setR, h12f3, hs11]
    dsimp only [execFastOp]
    rw [f3_with_pc, f3_setR, hs10]
    dsimp only [execFastOp]
    rw [f3_with_pc, f3_setR, hs9]
    dsimp only [execFastOp]
    rw [f3_with_pc, f3_setR, h8f3, hs7f.2.2.2, hs6, f3_with_pc, hs6a',
      f3_setR, f3_writeMem, h5f3,
        hs4]; dsimp only [execFastOp]; rw [f3_with_pc, f3_setR, hs3, f3_with_pc, hs3a',
      f3_setR, f3_writeMem, h2f3,
        hs1]; dsimp only [execFastOp]; rw [f3_with_pc, f3_setR, hs0, f3_with_pc, hs0a',
      f3_setR, f3_setR, f3_setR]

/-! ## 3. Point Encoding Helpers & Pre-Clock (`0x6cc..0x6f8`) -/

private theorem bv32_pack_sign_val (y : Nat) (x0 : BitVec 32) (ySlice : List (BitVec 32))
    (hyLt : y < p25519) (hyVal : limbs32Val ySlice = y) (hyLen : ySlice.length = 8) :
    let y7 := ySlice.getD 7 0#32
    let y7' := y7 ||| (x0 <<< 31)
    limbs32Val (ySlice.take 7 ++ [y7']) = y + (x0.toNat % 2) * 2 ^ 255 := by
  have hyLt255 : y < 2 ^ 255 := by
    have hp : p25519 < 2 ^ 255 := by decide
    omega
  have hSplit : ∀ (ws : List (BitVec 32)), ws.length = 8 →
      limbs32Val ws = limbs32Val (ws.take 7) + (ws.getD 7 0#32).toNat * 2 ^ 224 := by
    intro ws hlen
    rcases ws with _ | ⟨w0,
      _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at hlen
    simp only [limbs32Val, List.take, List.getD_cons_succ, List.getD_cons_zero]; grind
  have hSplit2 : ∀ (ws : List (BitVec 32)) (w : BitVec 32), ws.length = 8 →
      limbs32Val (ws.take 7 ++ [w]) = limbs32Val (ws.take 7) + w.toNat * 2 ^ 224 := by
    intro ws w hlen
    rcases ws with _ | ⟨w0,
      _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at hlen
    simp only [limbs32Val, List.take, List.cons_append, List.nil_append]; grind
  have hY7Lt : (ySlice.getD 7 0#32).toNat < 2 ^ 31 := by
    have hs := hSplit ySlice hyLen
    rw [hyVal] at hs
    have hmul : 2 ^ 31 * 2 ^ 224 = 2 ^ 255 := by decide
    omega
  have hOrEq : ((ySlice.getD 7 0#32) ||| (x0 <<< 31)).toNat =
      (ySlice.getD 7 0#32).toNat + (x0.toNat % 2) * 2 ^ 31 := by
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hsh : (x0.toNat * 2 ^ 31) % 2 ^ 32 = (x0.toNat % 2) * 2 ^ 31 := by
      have hdecomp : x0.toNat * 2 ^ 31 = (x0.toNat / 2) * 2 ^ 32 + (x0.toNat % 2) * 2 ^ 31 := by
        have hm : x0.toNat = 2 * (x0.toNat / 2) + x0.toNat % 2 := by omega
        have hp : 2 * 2 ^ 31 = 2 ^ 32 := by decide
        grind
      rw [hdecomp, Nat.mul_comm _ (2 ^ 32), Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hsh]
    by_cases hb : x0.toNat % 2 = 0
    · simp [hb]
    · have hb1 : x0.toNat % 2 = 1 := by omega
      rw [hb1, Nat.one_mul]
      have hdisj : ∀ a : Nat, a < 2 ^ 31 → a ||| 2 ^ 31 = a + 2 ^ 31 := by
        intro a ha
        have hba : BitVec.ofNat 32 a ||| (1#32 <<< 31) = BitVec.ofNat 32 (a + 2 ^ 31) := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi,
            decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
          by_cases hi31 : i < 31
          · have hpow : 2 ^ 31 = 2 * 2 ^ (30 - i) * 2 ^ i := by
              rw [Nat.mul_assoc, ← Nat.pow_add, show (30 - i) + i = 30 by omega]
            have hdiv : (a + 2 ^ 31) / 2 ^ i % 2 = a / 2 ^ i % 2 := by
              rw [hpow, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)),
                Nat.add_mul_mod_self_left]
            simp only [hi31, decide_true, Bool.not_true, Bool.false_and, Bool.or_false, hdiv]
          · have hiEq : i = 31 := by omega
            subst hiEq
            have hd1 : a / 2 ^ 31 = 0 := Nat.div_eq_of_lt ha
            have hd2 : (a + 2 ^ 31) / 2 ^ 31 = 1 := by omega
            simp only [Nat.lt_irrefl, decide_false, Bool.not_false, Bool.true_and, Nat.sub_self,
              show (0 : Nat) < 32 by decide, decide_true, hd1, hd2]; decide
        have htn := congrArg BitVec.toNat hba
        simp only [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
          Nat.mod_eq_of_lt (by omega : a < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : a + 2 ^ 31 < 2 ^ 32)] at htn
        simpa [show (1 * 2 ^ 31) % 2 ^ 32 = 2 ^ 31 by decide] using htn
      exact hdisj _ hY7Lt
  dsimp only
  rw [hSplit2 ySlice _ hyLen, hOrEq, Nat.add_mul, ← Nat.add_assoc, ← hSplit ySlice hyLen, hyVal,
    Nat.mul_assoc, show 2 ^ 31 * 2 ^ 224 = 2 ^ 255 by decide]

private theorem edPointEncode_from_inv (P Q : ExtPoint) (x y : Nat)
    (hP : P.Valid) (hQ : Q.Valid) (hEq : P.Equiv Q)
    (hx : x = feMul P.X (LeanQbe.T.Examples.Crypto.X25519.feInvChain P.Z))
    (hy : y = feMul P.Y (LeanQbe.T.Examples.Crypto.X25519.feInvChain P.Z)) :
    natToLEBytes 32 (y + (x % 2) * 2 ^ 255) = edPointEncode Q := by
  have hInv : LeanQbe.T.Examples.Crypto.X25519.feInvChain P.Z = feInv P.Z := by
    rw [LeanQbe.T.Examples.Crypto.X25519.feInvChain_eq_feInv, feInv_eq_pow]; rfl
  rw [← edPointEncode_congr hP hQ hEq]; simp only [edPointEncode, hx, hy, hInv]

private theorem words32ToBytes_eq_natToLEBytes (ws : List (BitVec 32)) (hLen : ws.length = 8) :
    words32ToBytes ws = natToLEBytes 32 (limbs32Val ws) := by
  have hBLen : (words32ToBytes ws).length = 32 := by
    have aux : ∀ l : List (BitVec 32), (words32ToBytes l).length = 4 * l.length := by
      intro l; induction l with
      | nil => rfl
      | cons w ws ih =>
        simp only [words32ToBytes, wordToBytesLE, List.length_append, List.length_map,
          List.length_cons, List.length_nil, ih]; omega
    rw [aux, hLen]
  rw [← leBytesToNat_words32ToBytes ws,
    show (32 : Nat) = (words32ToBytes ws).length from hBLen.symm]
  exact (natToLEBytes_leBytesToNat (words32ToBytes ws)).symm

private theorem bv32_mask30_sub (tag : BitVec 2) (c1 c2 : BitVec 30) :
    (((tag ++ c2) - (tag ++ c1)) <<< 2) >>> 2 = (0#2 : BitVec 2) ++ (c2 - c1) := by
  apply BitVec.eq_of_toNat_eq
  have hApp : ∀ (t : BitVec 2) (c : BitVec 30), (t ++ c).toNat = t.toNat * 2 ^ 30 + c.toNat := by
    intro t c
    rw [BitVec.toNat_append, Nat.shiftLeft_eq]
    have ht := t.isLt; have hc := c.isLt
    have hdisj : t.toNat * 2 ^ 30 ||| c.toNat = t.toNat * 2 ^ 30 + c.toNat := by
      have hba : (BitVec.ofNat 32 t.toNat <<< 30) ||| BitVec.ofNat 32 c.toNat =
          BitVec.ofNat 32 (t.toNat * 2 ^ 30 + c.toNat) := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi,
          decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
        by_cases hi30 : i < 30
        · have hpow : 2 ^ 30 = 2 * 2 ^ (29 - i) * 2 ^ i := by
            rw [Nat.mul_assoc, ← Nat.pow_add, show (29 - i) + i = 29 by omega]
          have hdiv : (t.toNat * 2 ^ 30 + c.toNat) / 2 ^ i % 2 = c.toNat / 2 ^ i % 2 := by
            rw [hpow, ← Nat.mul_assoc, Nat.add_comm,
              Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)),
              Nat.mul_comm t.toNat, Nat.mul_assoc, Nat.add_mul_mod_self_left]
          simp only [hi30, decide_true, Bool.not_true, Bool.false_and, Bool.false_or, hdiv]
        · have hd1 : c.toNat / 2 ^ i = 0 :=
            Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega) (by omega)))
          have hdiv : (t.toNat * 2 ^ 30 + c.toNat) / 2 ^ i = t.toNat / 2 ^ (i - 30) := by
            have hpow : 2 ^ i = 2 ^ 30 * 2 ^ (i - 30) := by
              rw [← Nat.pow_add, show 30 + (i - 30) = i by omega]
            rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm t.toNat,
              Nat.mul_add_div (by decide : 0 < 2 ^ 30), Nat.div_eq_of_lt hc, Nat.add_zero]
          simp only [hi30, decide_false, Bool.not_false, Bool.true_and, hd1, Nat.zero_mod,
            show (0 : Nat) ≠ 1 by decide, Bool.or_false, show i - 30 < 32 by omega, decide_true,
              hdiv]
      have htn := congrArg BitVec.toNat hba
      simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega : t.toNat < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : t.toNat * 2 ^ 30 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : t.toNat * 2 ^ 30 + c.toNat < 2 ^ 32)] at htn
      exact htn
    exact hdisj
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_sub, hApp,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have ht := tag.isLt; have h1 := c1.isLt; have h2 := c2.isLt
  omega

private def popXyStepPcs : List (BitVec 32) :=
  fastBlockPcs (decodeRangeTree core1Tree 0x6d0 6) ++ [0x000006dc#32]

private theorem core1_pop_xy_spec (cid : CoreId) (fs : FastState) (Xwords Ywords : List (BitVec 32))
    (hXlen : Xwords.length = 8) (hYlen : Ywords.length = 8)
    (hpc : fs.pc = 0x000006cc#32)
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * 984))
    (hf0 : fs.f0.entries = Xwords) (hf1 : fs.f1.entries = Ywords) (hf2 : fs.f2.entries = []) :
    ∃ fs', Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x6cc 2) ++
        (List.replicate 8 popXyStepPcs).flatten) fs fs' ∧
      fs'.pc = 0x000006de#32 ∧ fs'.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      memVal8 fs' 984 = limbs32Val Xwords ∧ memVal8 fs' 992 = limbs32Val Ywords ∧
      (∀ a : BitVec 10, a.toNat < 984 ∨ 1000 ≤ a.toNat → fs'.mem a = fs.mem a) ∧
      fs'.f0.entries = [] ∧ fs'.f1.entries = [] ∧ fs'.f2.entries = [] ∧ fs'.f3 = fs.f3 := by
  have hC4 := cert_tail_blk 4 (by decide) _ _ _ _ rfl
  have hC5 := cert_tail_blk 5 (by decide) _ _ _ _ rfl
  have hB4 :=
    Core1Pure.of_straight cid _ 0x6cc 0x6d0 _ fs hC4.1 hC4.2.1 hC4.2.2 hpc
    (opsReady_of_alu _ _ _ rfl)
  obtain ⟨s0a, hs0a⟩ : ∃ x, x = execOpsPure [.add .x10 .x0 .x2, .addi .x9 .x0 8#32] fs := ⟨_, rfl⟩
  obtain ⟨s0, hs0⟩ : ∃ x, x = { s0a with pc := 0x000006d0#32 } := ⟨_, rfl⟩
  replace hB4 : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x6cc 2)) fs s0 := by
    rw [hs0, hs0a]; exact hB4
  let PInv (i : Nat) (s : FastState) : Prop :=
    s.pc = (if i < 8 then 0x000006d0#32 else 0x000006de#32) ∧
    s.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
    s.getR .x10 = BitVec.ofNat 32 (4 * (984 + i)) ∧ s.getR .x9 = BitVec.ofNat 32 (8 - i) ∧
    (∀ j < i, s.mem (BitVec.ofNat 10 (984 + j)) = Xwords.getD j 0#32) ∧
    (∀ j < i, s.mem (BitVec.ofNat 10 (992 + j)) = Ywords.getD j 0#32) ∧
    (∀ a : BitVec 10, a.toNat < 984 ∨ 1000 ≤ a.toNat → s.mem a = fs.mem a) ∧
    s.f0.entries = Xwords.drop i ∧ s.f1.entries = Ywords.drop i ∧ s.f2.entries = [] ∧ s.f3 = fs.f3
  have hPStep : ∀ i < 8, ∀ s, PInv i s → ∃ s', Core1Pure cid popXyStepPcs s s' ∧ PInv (i + 1) s' :=
    by
    intro i hi s ⟨hpcI, hspI, hx10I, hx9I, hXm, hYm, hFm, hf0I, hf1I, hf2I, hf3I⟩
    have hpc0 : s.pc = 0x000006d0#32 := by simpa [hi] using hpcI
    have hXd : Xwords.drop i = Xwords.getD i 0#32 :: Xwords.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hYd : Ywords.drop i = Ywords.getD i 0#32 :: Ywords.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hsw0 : ed25519_1core.imageBytes ≤ (s.getR .x10 + 0#32).toNat ∧
        (s.getR .x10 + 0#32).toNat < 0x1000 ∧ (s.getR .x10 + 0#32).extractLsb' 0 2 = 0#2 := by
      rw [hx10I]
      exact bv32_sw_ready (984 + i) 0 (by rw [core1_imageBytes_eq]; omega) (by omega) rfl
    have hsw32 : ed25519_1core.imageBytes ≤ (s.getR .x10 + 0x20#32).toNat ∧
        (s.getR .x10 + 0x20#32).toNat < 0x1000 ∧ (s.getR .x10 + 0x20#32).extractLsb' 0 2 = 0#2 := by
      rw [hx10I]
      exact bv32_sw_ready (984 + i) 32 (by rw [core1_imageBytes_eq]; omega) (by omega) rfl
    have hI0 : (s.getR .x10 + 0#32).extractLsb' 2 10 = BitVec.ofNat 10 (984 + i) := by
      rw [hx10I, extractWordIdx_add (984 + i) 0 (by omega), Nat.add_zero]
    have hI32 : (s.getR .x10 + 0x20#32).extractLsb' 2 10 = BitVec.ofNat 10 (992 + i) := by
      rw [hx10I, extractWordIdx_add (984 + i) 8 (by omega), show 984 + i + 8 = 992 + i by omega]
    have hOps5 : ([.fifoPop .x13 0, .sw .x13 .x10 0#32, .fifoPop .x14 1, .sw .x14 .x10 0x20#32,
        .addi .x10 .x10 4#32, .addi .x9 .x9 0xffffffff#32] : List FastOp) =
        [.fifoPop .x13 0, .sw .x13 .x10 0#32] ++
        [.fifoPop .x14 1, .sw .x14 .x10 0x20#32, .addi .x10 .x10 4#32,
          .addi .x9 .x9 0xffffffff#32] := rfl
    obtain ⟨q1, hq1⟩ : ∃ x, x = execOpsPure [.fifoPop .x13 0, .sw .x13 .x10 0#32] s := ⟨_, rfl⟩
    obtain ⟨q2, hq2⟩ : ∃ x, x = execOpsPure [.fifoPop .x14 1, .sw .x14 .x10 0x20#32,
        .addi .x10 .x10 4#32, .addi .x9 .x9 0xffffffff#32] q1 := ⟨_, rfl⟩
    have hq1' : q1 = ((s.setFifo 0 (BioFifo.mk (Xwords.drop (i + 1)) (Xwords.getD i 0#32))).setR
        .x13 (Xwords.getD i 0#32)).writeMem (BitVec.ofNat 10 (984 + i)) (Xwords.getD i 0#32) := by
      rw [hq1]; dsimp only [execOpsPure, execOpPure]
      rw [getFifo_0, getR_setR_ne _ _ _ _ (by decide), getR_setFifo, hI0,
        getR_setR_same _ _ _ (by decide)]
      simp only [BioFifo.pop, hf0I, hXd]
    have hq1x10 : q1.getR .x10 = BitVec.ofNat 32 (4 * (984 + i)) := by
      rw [hq1', getR_writeMem, getR_setR_ne _ _ _ _ (by decide), getR_setFifo, hx10I]
    have hq1x9 : q1.getR .x9 = BitVec.ofNat 32 (8 - i) := by
      rw [hq1', getR_writeMem, getR_setR_ne _ _ _ _ (by decide), getR_setFifo, hx9I]
    have hq1f1 : q1.f1.entries = Ywords.drop i := by
      rw [hq1', f1_writeMem, f1_setR, f1_setFifo_0, hf1I]
    have hq2' : q2 =
        ((((q1.setFifo 1 (BioFifo.mk (Ywords.drop (i + 1)) (Ywords.getD i 0#32))).setR
        .x14 (Ywords.getD i 0#32)).writeMem (BitVec.ofNat 10 (992 + i)) (Ywords.getD i 0#32)).setR
        .x10 (BitVec.ofNat 32 (4 * (984 + (i + 1))))).setR .x9 (BitVec.ofNat 32 (8 - (i + 1))) := by
      rw [hq2]; dsimp only [execOpsPure, execOpPure]
      rw [getFifo_1, getR_setR_ne _ _ _ _ (by decide), getR_setFifo, hq1x10, ← hx10I, hI32,
        getR_setR_same _ _ _ (by decide), getR_writeMem, getR_setR_ne _ _ _ _ (by decide),
          getR_setFifo,
        hq1x10,
          show BitVec.ofNat 32 (4 * (984 + i)) + 4#32 = BitVec.ofNat 32 (4 * (984 + (i + 1))) by
            rw [show 984 + (i + 1) = (984 + i) + 1 by omega]
            exact bv32_ptr_add (984 + i) 1 (by omega),
        getR_setR_ne _ _ _ _ (by decide), getR_writeMem, getR_setR_ne _ _ _ _ (by decide),
          getR_setFifo,
        hq1x9, show BitVec.ofNat 32 (8 - i) + 0xffffffff#32 = BitVec.ofNat 32 (8 - (i + 1)) by
          rw [show 8 - (i + 1) = 8 - i - 1 by omega]; exact bv32_dec_ofNat 8 i hi (by decide)]
      simp only [BioFifo.pop, hq1f1, hYd]
    have hReady5 : opsReady ed25519_1core.imageBytes
        [.fifoPop .x13 0, .sw .x13 .x10 0#32, .fifoPop .x14 1, .sw .x14 .x10 0x20#32,
         .addi .x10 .x10 4#32, .addi .x9 .x9 0xffffffff#32] s := by
      rw [hOps5, opsReady_append, ← hq1]
      refine ⟨?_, ?_⟩
      · simp only [opsReady, execOpPure, fastOpReady, getFifo_0, BioFifo.readable, hf0I, hXd,
          core1_getR_setR_ite, getR_setFifo, reduceCtorEq, ↓reduceIte]
        exact ⟨rfl, hsw0, trivial⟩
      · simp only [opsReady, execOpPure, fastOpReady, getFifo_1, BioFifo.readable, hq1f1, hYd,
          core1_getR_setR_ite, getR_setFifo, reduceCtorEq, ↓reduceIte, hq1x10]
        exact ⟨rfl, by rw [← hx10I]; exact hsw32, trivial, trivial, trivial⟩
    have hB5 := Core1Pure.of_straight cid _ 0x6d0 0x6dc _ s hC5.1 hC5.2.1 hC5.2.2 hpc0 hReady5
    obtain ⟨t1, ht1⟩ : ∃ x, x = { q2 with pc := 0x000006dc#32 } := ⟨_, rfl⟩
    have ht1eq : execOpsPure [.fifoPop .x13 0, .sw .x13 .x10 0#32, .fifoPop .x14 1,
      .sw .x14 .x10 0x20#32,
        .addi .x10 .x10 4#32, .addi .x9 .x9 0xffffffff#32] s = q2 := by
          rw [hOps5, execOpsPure_append, ← hq1, ← hq2]
    replace hB5 : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x6d0 6)) s t1 := by
      rw [ht1, ← ht1eq]; exact hB5
    have hBr :=
      tail_ctrl_step cid 8 (by decide) 0x6dc (.bne .x9 .x0 0xfffffff4#32) 2 t1 rfl rfl
      (by rw [ht1]) trivial
    obtain ⟨s', hs'⟩ : ∃ x, x = execFastOp cid {} (.bne .x9 .x0 0xfffffff4#32) 2 t1 := ⟨_, rfl⟩
    replace hBr := hs' ▸ hBr
    have ht1x9 : t1.getR .x9 = BitVec.ofNat 32 (8 - (i + 1)) := by
      rw [ht1, getR_with_pc, hq2', getR_setR_same _ _ _ (by decide)]
    have hs'm : ∀ a : BitVec 10, s'.mem a =
        if a = BitVec.ofNat 10 (992 + i) then Ywords.getD i 0#32
        else if a = BitVec.ofNat 10 (984 + i) then Xwords.getD i 0#32 else s.mem a := fun a => by
      rw [hs']; dsimp only [execFastOp]; rw [ht1, mem_with_pc, hq2', mem_setR, mem_setR,
        core1_mem_writeMem_ite, mem_setR, mem_setFifo, hq1', core1_mem_writeMem_ite, mem_setR,
          mem_setFifo]
    refine ⟨s', hB5.trans hBr, ?_,
      by rw [hs']; dsimp only [execFastOp]; rw [getR_with_pc, ht1, getR_with_pc, hq2',
           getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide), getR_writeMem,
           getR_setR_ne _ _ _ _ (by decide), getR_setFifo, hq1', getR_writeMem,
           getR_setR_ne _ _ _ _ (by decide), getR_setFifo, hspI],
      by rw [hs']; dsimp only [execFastOp]; rw [getR_with_pc, ht1, getR_with_pc, hq2',
           getR_setR_ne _ _ _ _ (by decide), getR_setR_same _ _ _ (by decide)],
      by rw [hs']; dsimp only [execFastOp]; rw [getR_with_pc, ht1x9],
      fun j hj => by
        rw [hs'm]
        have hneY : BitVec.ofNat 10 (984 + j) ≠ BitVec.ofNat 10 (992 + i) := by
          intro h; have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 984 + j < 1024),
            Nat.mod_eq_of_lt (by omega : 992 + i < 1024)] at this; omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hneY)]
        by_cases hji : j = i
        · subst hji; simp only [↓reduceIte]
        · have hneX : BitVec.ofNat 10 (984 + j) ≠ BitVec.ofNat 10 (984 + i) := by
            intro h; have := congrArg BitVec.toNat h
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 984 + j < 1024),
              Nat.mod_eq_of_lt (by omega : 984 + i < 1024)] at this; omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hneX)]; exact hXm j (by omega),
      fun j hj => by
        rw [hs'm]
        by_cases hji : j = i
        · subst hji; simp only [↓reduceIte]
        · have hneY : BitVec.ofNat 10 (992 + j) ≠ BitVec.ofNat 10 (992 + i) := by
            intro h; have := congrArg BitVec.toNat h
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 992 + j < 1024),
              Nat.mod_eq_of_lt (by omega : 992 + i < 1024)] at this; omega
          have hneX : BitVec.ofNat 10 (992 + j) ≠ BitVec.ofNat 10 (984 + i) := by
            intro h; have := congrArg BitVec.toNat h
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 992 + j < 1024),
              Nat.mod_eq_of_lt (by omega : 984 + i < 1024)] at this; omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hneY),
            ite_eq_right_of_eq_false _ _ (eq_false hneX)]; exact hYm j (by omega),
      fun a ha => by
        rw [hs'm]
        have hneY : a ≠ BitVec.ofNat 10 (992 + i) := by
          intro h; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega
        have hneX : a ≠ BitVec.ofNat 10 (984 + i) := by
          intro h; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hneY),
          ite_eq_right_of_eq_false _ _ (eq_false hneX)]
        exact hFm a ha,
      by rw [hs']; dsimp only [execFastOp]; rw [ht1, f0_with_pc, hq2', f0_setR, f0_setR,
        f0_writeMem,
           f0_setR, f0_setFifo_1, hq1', f0_writeMem, f0_setR, f0_setFifo_0],
      by rw [hs']; dsimp only [execFastOp]; rw [ht1, f1_with_pc, hq2', f1_setR, f1_setR,
        f1_writeMem,
           f1_setR, f1_setFifo_1],
      by rw [hs']; dsimp only [execFastOp]; rw [ht1, f2_with_pc, hq2', f2_setR, f2_setR,
        f2_writeMem,
           f2_setR, f2_setFifo_1, hq1', f2_writeMem, f2_setR, f2_setFifo_0, hf2I],
      by rw [hs']; dsimp only [execFastOp]; rw [ht1, f3_with_pc, hq2', f3_setR, f3_setR,
        f3_writeMem,
           f3_setR, f3_setFifo_1, hq1', f3_writeMem, f3_setR, f3_setFifo_0, hf3I]⟩
    rw [hs']; dsimp only [execFastOp]; rw [ht1x9, core1_getR_x0, ht1]; dsimp only
    by_cases hlt : i + 1 < 8
    · have hne : (BitVec.ofNat 32 (8 - (i + 1)) != 0#32) = true := by
        rw [bne_iff_ne]; exact bv32_ofNat_ne_zero (8 - (i + 1)) (by omega) (by omega)
      simp only [hlt, hne, ↓reduceIte]; decide
    · have heq : (BitVec.ofNat 32 (8 - (i + 1)) != 0#32) = false := by
        rw [show 8 - (i + 1) = 0 by omega]; rfl
      simp only [hlt, heq, ↓reduceIte]; decide
  have hPLoop : ∀ k ≤ 8, ∃ s',
    Core1Pure cid (List.replicate k popXyStepPcs).flatten s0 s' ∧ PInv k s' := by
    intro k; induction k with
    | zero =>
      intro _
      have hs0a' : s0a = (fs.setR .x10 (BitVec.ofNat 32 (4 * 984))).setR .x9 8#32 := by
        rw [hs0a]; dsimp only [execOpsPure, execOpPure]
        rw [core1_getR_x0, BitVec.zero_add, hsp, core1_getR_x0, BitVec.zero_add]
      refine ⟨s0, Core1Pure.refl cid s0, by rw [hs0]; rfl,
        by rw [hs0, getR_with_pc, hs0a', getR_setR_ne _ _ _ _ (by decide),
          getR_setR_ne _ _ _ _ (by decide), hsp],
        by rw [hs0, getR_with_pc, hs0a', getR_setR_ne _ _ _ _ (by decide),
          getR_setR_same _ _ _ (by decide)],
        by rw [hs0, getR_with_pc, hs0a', getR_setR_same _ _ _ (by decide)],
        fun _ h => absurd h (by omega), fun _ h => absurd h (by omega),
        fun a _ => by rw [hs0, mem_with_pc, hs0a', mem_setR, mem_setR],
        by rw [hs0, f0_with_pc, hs0a', f0_setR, f0_setR, hf0]; rfl,
        by rw [hs0, f1_with_pc, hs0a', f1_setR, f1_setR, hf1]; rfl,
        by rw [hs0, f2_with_pc, hs0a', f2_setR, f2_setR, hf2],
        by rw [hs0, f3_with_pc, hs0a', f3_setR, f3_setR]⟩
    | succ k ih =>
      intro hk
      have ⟨sA, hEA, hIA⟩ := ih (by omega)
      have ⟨sB, hEB, hIB⟩ := hPStep k (by omega) sA hIA
      refine ⟨sB, ?_, hIB⟩
      rw [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.append_nil]
      exact hEA.trans hEB
  have ⟨s1, hPop, h1pc, h1sp, _, _, h1Xm, h1Ym, h1Fm, h1f0, h1f1, h1f2, h1f3⟩ :=
    hPLoop 8 (Nat.le_refl 8)
  have h1Xval : memVal8 s1 984 = limbs32Val Xwords := by
    unfold memVal8; apply congrArg limbs32Val
    have h0 := h1Xm 0 (by decide); rw [Nat.add_zero] at h0
    simp only [memSlice8, h0, h1Xm 1 (by decide), h1Xm 2 (by decide), h1Xm 3 (by decide),
      h1Xm 4 (by decide), h1Xm 5 (by decide), h1Xm 6 (by decide), h1Xm 7 (by decide)]
    rcases Xwords with _ | ⟨x0,
      _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at hXlen; rfl
  have h1Yval : memVal8 s1 992 = limbs32Val Ywords := by
    unfold memVal8; apply congrArg limbs32Val
    have h0 := h1Ym 0 (by decide); rw [Nat.add_zero] at h0
    simp only [memSlice8, h0, h1Ym 1 (by decide), h1Ym 2 (by decide), h1Ym 3 (by decide),
      h1Ym 4 (by decide), h1Ym 5 (by decide), h1Ym 6 (by decide), h1Ym 7 (by decide)]
    rcases Ywords with _ | ⟨y0,
      _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | ⟨y6, _ | ⟨y7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at hYlen; rfl
  exact ⟨s1, hB4.trans hPop, by simpa using h1pc, h1sp, h1Xval, h1Yval, h1Fm,
    by rw [h1f0, List.drop_eq_nil_iff.mpr (by omega)],
    by rw [h1f1, List.drop_eq_nil_iff.mpr (by omega)], h1f2, h1f3⟩

private theorem core1_encode_pre_clk_spec (cid : CoreId) (fs : FastState)
    (Xwords Ywords : List (BitVec 32)) (z : Nat) (Tghost : Nat) (r : List (BitVec 32))
    (hXlen : Xwords.length = 8) (hYlen : Ywords.length = 8)
    (hpc : fs.pc = 0x000006cc#32)
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * 984))
    (hZinv : memVal8 fs 1016 % p25519 = LeanQbe.T.Examples.Crypto.X25519.feInvChain z)
    (hPV : (ExtPoint.mk (limbs32Val Xwords % p25519) (limbs32Val Ywords % p25519) z Tghost).Valid)
    (hPEq : (ExtPoint.mk (limbs32Val Xwords % p25519) (limbs32Val Ywords % p25519) z Tghost).Equiv
      (edScalarmultBase (limbs32Val r)))
    (him : Core1ImemOk fs)
    (hf0 : fs.f0.entries = Xwords) (hf1 : fs.f1.entries = Ywords) (hf2 : fs.f2.entries = []) :
    ∃ fs', Core1Pure cid core1EncodePreClkPcs fs fs' ∧
      fs'.pc = 0x000006f8#32 ∧ fs'.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      words32ToBytes (memSlice8 fs' 992) = edScalarmultBaseSpec (words32ToBytes r) ∧
      Core1ImemOk fs' ∧ fs'.f0.entries = [] ∧ fs'.f1.entries = [] ∧
      fs'.f2.entries = [] ∧ fs'.f3 = fs.f3 := by
  have ⟨s1, hPopXY, h1pc, h1sp, h1Xval, h1Yval, h1Fm, h1f0, h1f1, h1f2, h1f3⟩ :=
    core1_pop_xy_spec cid fs Xwords Ywords hXlen hYlen hpc hsp hf0 hf1 hf2
  have h1Zinv : memVal8 s1 1016 = memVal8 fs 1016 := by
    unfold memVal8; apply congrArg limbs32Val
    simp only [memSlice8]; repeat rw [h1Fm _ (Or.inr (by decide))]
  have hC6 := cert_tail_blk 6 (by decide) _ _ _ _ rfl
  have hB6 :=
    Core1Pure.of_straight cid _ 0x6de 0x6e2 _ s1 hC6.1 hC6.2.1 hC6.2.2 h1pc
    (opsReady_of_alu _ _ _ rfl)
  obtain ⟨s2a, hs2a⟩ : ∃ x, x = execOpsPure [.add .x10 .x0 .x2, .addi .x12 .x2 0x80#32] s1 :=
    ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ x, x = { s2a with pc := 0x000006e2#32 } := ⟨_, rfl⟩
  replace hB6 : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x6de 2)) s1 s2 := by
    rw [hs2, hs2a]; exact hB6
  have hJmulX :=
    tail_ctrl_step cid 9 (by decide) 0x6e2 (.jal .x1 0xfffffa08#32) 2 s2 rfl rfl
    (by rw [hs2]) trivial
  obtain ⟨s2j, hs2j⟩ : ∃ x, x = execFastOp cid {} (.jal .x1 0xfffffa08#32) 2 s2 := ⟨_, rfl⟩
  replace hJmulX := hs2j ▸ hJmulX
  have hs2jm : s2j.mem = s1.mem := by
    rw [hs2j, execFastOp_jal_mem, hs2, mem_with_pc, hs2a]
    dsimp only [execOpsPure, execOpPure]
    rw [mem_setR, mem_setR]
  have hs2jsp : s2j.getR .x2 = BitVec.ofNat 32 (4 * 984) := by
    rw [hs2j, execFastOp_jal_getR_ne _ _ _ _ _ _ (by decide), hs2, getR_with_pc, hs2a]
    dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide), h1sp]
  have hs2jf := execFastOp_jal_fifos cid .x1 0xfffffa08#32 2 s2
  rw [← hs2j] at hs2jf
  have ⟨s3, hMulX, h3pc, h3v, h3fm, h3sp, _, _, h3f0, h3f1, h3f2, h3f3⟩ :=
    core1_fe_mul_ip_spec cid s2j 984 984 1016 0x000006e4#32 (by decide) (by decide) (by decide)
      (by decide)
      (by decide) (by decide) (Or.inl (by decide))
      (by rw [hs2j, execFastOp_jal_pc, hs2]; dsimp only; decide) hs2jsp
      (by rw [hs2j, execFastOp_jal_getR_ne _ _ _ _ _ _ (by decide), hs2, getR_with_pc, hs2a]
          dsimp only [execOpsPure, execOpPure]
          rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_same _ _ _ (by decide),
            core1_getR_x0, BitVec.zero_add, h1sp])
      (by rw [hs2j, execFastOp_jal_getR_ne _ _ _ _ _ _ (by decide), hs2, getR_with_pc, hs2a]
          dsimp only [execOpsPure, execOpPure]
          rw [getR_setR_same _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
            h1sp, bv32_sp984_128])
      (by rw [hs2j, execFastOp_jal_getR_same _ _ _ _ _ (by decide), hs2]; dsimp only; decide)
      (by decide)
      (by
        rw [hs2jf.2.2.1, hs2, f2_with_pc, hs2a]
        dsimp only [execOpsPure, execOpPure]; rw [f2_setR, f2_setR, h1f2])
  have h3sp' : s3.getR .x2 = BitVec.ofNat 32 (4 * 984) := h3sp.trans hs2jsp
  have hA3 := tail_ctrl_step cid 10 (by decide) 0x6e4 (.add .x10 .x0 .x2) 2 s3 rfl rfl h3pc trivial
  obtain ⟨s3a, hs3a⟩ : ∃ x, x = execFastOp cid {} (.add .x10 .x0 .x2) 2 s3 := ⟨_, rfl⟩
  replace hA3 := hs3a ▸ hA3
  have hJfrzX := tail_ctrl_step cid 11 (by decide) 0x6e6 (.jal .x1 0x24#32) 2 s3a rfl rfl
    (by rw [hs3a]; dsimp only [execFastOp]; rw [h3pc]; decide) trivial
  obtain ⟨s3b, hs3b⟩ : ∃ x, x = execFastOp cid {} (.jal .x1 0x24#32) 2 s3a := ⟨_, rfl⟩
  replace hJfrzX := hs3b ▸ hJfrzX
  have hs3bm : s3b.mem = s3.mem := by
    rw [hs3b]
    dsimp only [execFastOp]
    rw [mem_with_pc, mem_setR, hs3a]
    dsimp only [execFastOp]
    rw [mem_with_pc, mem_setR]
  have hs3bsp : s3b.getR .x2 = BitVec.ofNat 32 (4 * 984) := by
    rw [hs3b]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), hs3a]
    dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), h3sp']
  have ⟨s4, hFrzX, h4pc, h4xVal, _, h4a0, h4f2, h4fm, h4sp, _, _, h4f0, h4f1, h4f3⟩ :=
    core1_fe_freeze_spec cid s3b 984 0x000006e8#32 (by decide) (by decide)
      (by rw [hs3b]; dsimp only [execFastOp]; rw [hs3a]; dsimp only [execFastOp]; rw [h3pc]; decide)
      (by rw [hs3b]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
        hs3a]
          dsimp only [execFastOp]
          rw [getR_with_pc, getR_setR_same _ _ _ (by decide), core1_getR_x0, BitVec.zero_add,
            h3sp'])
      (by rw [hs3b]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR,
        hs3a]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, h3f2])
      (by rw [hs3b]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_same _ _ _ (by decide),
        hs3a]
          dsimp only [execFastOp]; rw [h3pc]; decide) (by decide)
  have h4sp' : s4.getR .x2 = BitVec.ofNat 32 (4 * 984) := h4sp.trans hs3bsp
  have hA4 :=
    tail_ctrl_step cid 12 (by decide) 0x6e8 (.addi .x12 .x2 0x80#32) 2 s4 rfl rfl h4pc trivial
  obtain ⟨s4a, hs4a⟩ : ∃ x, x = execFastOp cid {} (.addi .x12 .x2 0x80#32) 2 s4 := ⟨_, rfl⟩
  replace hA4 := hs4a ▸ hA4
  have hJmulY := tail_ctrl_step cid 13 (by decide) 0x6ea (.jal .x1 0xfffffa00#32) 2 s4a rfl rfl
    (by rw [hs4a]; dsimp only [execFastOp]; rw [h4pc]; decide) trivial
  obtain ⟨s4b, hs4b⟩ : ∃ x, x = execFastOp cid {} (.jal .x1 0xfffffa00#32) 2 s4a := ⟨_, rfl⟩
  replace hJmulY := hs4b ▸ hJmulY
  have hs4bm : s4b.mem = s4.mem := by
    rw [hs4b, execFastOp_jal_mem, hs4a]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR]
  have hs4bsp : s4b.getR .x2 = BitVec.ofNat 32 (4 * 984) := by
    rw [hs4b, execFastOp_jal_getR_ne _ _ _ _ _ _ (by decide), hs4a]
    dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), h4sp']
  have hs4ba0 : s4b.getR .x10 = BitVec.ofNat 32 (4 * 992) := by
    rw [hs4b, execFastOp_jal_getR_ne _ _ _ _ _ _ (by decide), hs4a]
    dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), h4a0]
  have hs4bf := execFastOp_jal_fifos cid .x1 0xfffffa00#32 2 s4a
  rw [← hs4b] at hs4bf
  have ⟨s5, hMulY, h5pc, h5v, h5fm, h5sp, _, h5a0, h5f0, h5f1, h5f2, h5f3⟩ :=
    core1_fe_mul_ip_spec cid s4b 984 992 1016 0x000006ec#32 (by decide) (by decide) (by decide)
      (by decide)
      (by decide) (by decide) (Or.inl (by decide))
      (by rw [hs4b, execFastOp_jal_pc, hs4a]; dsimp only [execFastOp]; rw [h4pc]; decide) hs4bsp
      hs4ba0
      (by rw [hs4b, execFastOp_jal_getR_ne _ _ _ _ _ _ (by decide), hs4a]
          dsimp only [execFastOp]
          rw [getR_with_pc, getR_setR_same _ _ _ (by decide), h4sp', bv32_sp984_128])
      (by rw [hs4b, execFastOp_jal_getR_same _ _ _ _ _ (by decide), hs4a]
          dsimp only [execFastOp]; rw [h4pc]; decide) (by decide)
      (by rw [hs4bf.2.2.1, hs4a]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, h4f2])
  have h5sp' : s5.getR .x2 = BitVec.ofNat 32 (4 * 984) := h5sp.trans hs4bsp
  have h5a0' : s5.getR .x10 = BitVec.ofNat 32 (4 * 992) := h5a0.trans hs4ba0
  have hJfrzY :=
    tail_ctrl_step cid 14 (by decide) 0x6ec (.jal .x1 0x1e#32) 2 s5 rfl rfl h5pc trivial
  obtain ⟨s5b, hs5b⟩ : ∃ x, x = execFastOp cid {} (.jal .x1 0x1e#32) 2 s5 := ⟨_, rfl⟩
  replace hJfrzY := hs5b ▸ hJfrzY
  have hs5bm : s5b.mem = s5.mem := by rw [hs5b]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR]
  have hs5bsp : s5b.getR .x2 = BitVec.ofNat 32 (4 * 984) := by
    rw [hs5b]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), h5sp']
  have ⟨s6, hFrzY, h6pc, h6yVal, h6yLt, _, h6f2, h6fm, h6sp, _, _, h6f0, h6f1, h6f3⟩ :=
    core1_fe_freeze_spec cid s5b 992 0x000006ee#32 (by decide) (by decide)
      (by rw [hs5b]; dsimp only [execFastOp]; rw [h5pc]; decide)
      (by rw [hs5b]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
        h5a0'])
      (by rw [hs5b]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, h5f2])
      (by rw [hs5b]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_same _ _ _ (by decide),
        h5pc]; decide) (by decide)
  have h6sp' : s6.getR .x2 = BitVec.ofNat 32 (4 * 984) := h6sp.trans hs5bsp
  have hC7 := cert_tail_blk 7 (by decide) _ _ _ _ rfl
  have hlw0 : (s6.getR .x2 + 0#32).toNat < 0x1000 ∧ (s6.getR .x2 + 0#32).extractLsb' 0 2 = 0#2 := by
    rw [h6sp']; exact bv32_lw_ready 984 0 (by decide) rfl
  have hlw60 : (s6.getR .x2 + 0x3c#32).toNat < 0x1000 ∧
    (s6.getR .x2 + 0x3c#32).extractLsb' 0 2 = 0#2 := by
    rw [h6sp']; exact bv32_lw_ready 984 60 (by decide) rfl
  have hsw60 : ed25519_1core.imageBytes ≤ (s6.getR .x2 + 0x3c#32).toNat ∧
      (s6.getR .x2 + 0x3c#32).toNat < 0x1000 ∧ (s6.getR .x2 + 0x3c#32).extractLsb' 0 2 = 0#2 := by
    rw [h6sp']; exact bv32_sw_ready 984 60 (by rw [core1_imageBytes_eq]; decide) (by decide) rfl
  have hB7 := Core1Pure.of_straight cid _ 0x6ee 0x6f8 _ s6 hC7.1 hC7.2.1 hC7.2.2 h6pc
    (by simp only [opsReady, execOpPure, fastOpReady, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte]
        exact ⟨hlw0, trivial, hlw60, trivial, hsw60, trivial⟩)
  obtain ⟨fs'a, hfs'a⟩ : ∃ x, x = execOpsPure [.lw .x13 .x2 0#32, .slli .x13 .x13 31,
      .lw .x14 .x2 0x3c#32, .or_ .x14 .x14 .x13, .sw .x14 .x2 0x3c#32] s6 := ⟨_, rfl⟩
  obtain ⟨fs', hfs'⟩ : ∃ x, x = { fs'a with pc := 0x000006f8#32 } := ⟨_, rfl⟩
  replace hB7 : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x6ee 5)) s6 fs' := by
    rw [hfs', hfs'a]; exact hB7
  have hIdx0 : (s6.getR .x2 + 0#32).extractLsb' 2 10 = BitVec.ofNat 10 984 := by
    rw [h6sp', extractWordIdx_add 984 0 (by decide)]
  have hIdx60 : (s6.getR .x2 + 0x3c#32).extractLsb' 2 10 = BitVec.ofNat 10 999 := by
    rw [h6sp', extractWordIdx_add 984 15 (by decide)]
  have hfs'a' : fs'a = ((((s6.setR .x13 (s6.mem (BitVec.ofNat 10 984))).setR .x13
      (s6.mem (BitVec.ofNat 10 984) <<< 31)).setR .x14 (s6.mem (BitVec.ofNat 10 999))).setR
      .x14 (s6.mem (BitVec.ofNat 10 999) ||| (s6.mem (BitVec.ofNat 10 984) <<< 31))).writeMem
      (BitVec.ofNat 10 999)
        (s6.mem (BitVec.ofNat 10 999) ||| (s6.mem (BitVec.ofNat 10 984) <<< 31)) := by
    rw [hfs'a]; dsimp only [execOpsPure, execOpPure]
    rw [hIdx0, getR_setR_same _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
      getR_setR_ne _ _ _ _ (by decide), hIdx60, mem_setR, mem_setR,
      getR_setR_same _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
      getR_setR_same _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
      getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
      getR_setR_ne _ _ _ _ (by decide), hIdx60, getR_setR_same _ _ _ (by decide)]
  have hxEq : memVal8 s6 984 =
    feMul (limbs32Val Xwords % p25519) (LeanQbe.T.Examples.Crypto.X25519.feInvChain z) := by
    have h6eq4 : memVal8 s6 984 = memVal8 s4 984 :=
      (@memVal8_frame s6 s5b 984 992 1000 (by decide) (by decide) h6fm).trans
        ((memVal8_eq_of_mem_eq hs5bm 984).trans
          ((@memVal8_keep_mul s5 s4b 984 992 (by decide) (by decide) (by decide) h5fm).trans
            (memVal8_eq_of_mem_eq hs4bm 984)))
    rw [h6eq4, h4xVal, memVal8_eq_of_mem_eq hs3bm, h3v, memVal8_eq_of_mem_eq hs2jm,
      memVal8_eq_of_mem_eq hs2jm, h1Xval, h1Zinv]
    simp only [feMul, Nat.mul_mod, hZinv, Nat.mod_mod]
  have hyEq : memVal8 s6 992 =
    feMul (limbs32Val Ywords % p25519) (LeanQbe.T.Examples.Crypto.X25519.feInvChain z) := by
    have h4Y : memVal8 s4b 992 = limbs32Val Ywords := by
      rw [memVal8_eq_of_mem_eq hs4bm,
        @memVal8_frame s4 s3b 992 984 992 (by decide) (by decide) h4fm, memVal8_eq_of_mem_eq hs3bm,
        @memVal8_keep_mul s3 s2j 992 984 (by decide) (by decide) (by decide) h3fm,
        memVal8_eq_of_mem_eq hs2jm, h1Yval]
    have h4Zinv : memVal8 s4b 1016 = memVal8 fs 1016 := by
      rw [memVal8_eq_of_mem_eq hs4bm,
        @memVal8_frame s4 s3b 1016 984 992 (by decide) (by decide) h4fm, memVal8_eq_of_mem_eq hs3bm,
        @memVal8_keep_mul s3 s2j 1016 984 (by decide) (by decide) (by decide) h3fm,
        memVal8_eq_of_mem_eq hs2jm, h1Zinv]
    rw [h6yVal, memVal8_eq_of_mem_eq hs5bm, h5v, h4Y, h4Zinv]
    simp only [feMul, Nat.mul_mod, hZinv, Nat.mod_mod]
  have hPackVal : memVal8 fs' 992 = memVal8 s6 992 + (memVal8 s6 984 % 2) * 2 ^ 255 := by
    have hSl' : memSlice8 fs' 992 = (memSlice8 s6 992).take 7 ++
        [s6.mem (BitVec.ofNat 10 999) ||| (s6.mem (BitVec.ofNat 10 984) <<< 31)] := by
      simp only [memSlice8, hfs', mem_with_pc, hfs'a', core1_mem_writeMem_ite, mem_setR,
        show (992#10 : BitVec 10) ≠ 999#10 by decide, show (993#10 : BitVec 10) ≠ 999#10 by decide,
        show (994#10 : BitVec 10) ≠ 999#10 by decide, show (995#10 : BitVec 10) ≠ 999#10 by decide,
        show (996#10 : BitVec 10) ≠ 999#10 by decide, show (997#10 : BitVec 10) ≠ 999#10 by decide,
        show (998#10 : BitVec 10) ≠ 999#10 by decide, ↓reduceIte, List.take, List.cons_append,
          List.nil_append]
    have hX0mod : (s6.mem (BitVec.ofNat 10 984)).toNat % 2 = memVal8 s6 984 % 2 := by
      simp only [memVal8, memSlice8, limbs32Val]
      rw [show (2 ^ 32 : Nat) = 2 * 2 ^ 31 by decide, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    rw [← hX0mod]; unfold memVal8; rw [hSl']
    exact bv32_pack_sign_val (memVal8 s6 992) (s6.mem (BitVec.ofNat 10 984))
      (memSlice8 s6 992) h6yLt rfl rfl
  have hBytesEq : words32ToBytes (memSlice8 fs' 992) = edScalarmultBaseSpec (words32ToBytes r) := by
    rw [words32ToBytes_eq_natToLEBytes (memSlice8 fs' 992) rfl,
      show limbs32Val (memSlice8 fs' 992) = memVal8 fs' 992 from rfl, hPackVal]
    unfold edScalarmultBaseSpec; rw [leBytesToNat_words32ToBytes]
    exact edPointEncode_from_inv _ _ _ _ hPV (edScalarmult_valid edPointBase_valid _) hPEq hxEq hyEq
  have hIm' : Core1ImemOk fs' := by
    intro w hw
    have hwlt : (BitVec.ofNat 10 w).toNat = w := by
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : w < 1024)]
    have hne999 : BitVec.ofNat 10 w ≠ BitVec.ofNat 10 999 := by
      intro h
      have := congrArg BitVec.toNat h
      rw [hwlt] at this
      simp only [BitVec.toNat_ofNat] at this
      omega
    rw [hfs', mem_with_pc, hfs'a', core1_mem_writeMem_ite,
      ite_eq_right_of_eq_false _ _ (eq_false hne999),
      mem_setR, mem_setR, mem_setR, mem_setR, h6fm _ (Or.inl (by omega)), hs5bm,
      h5fm _ (Or.inl (by omega)) (Or.inl (by omega)), hs4bm, h4fm _ (Or.inl (by omega)), hs3bm,
      h3fm _ (Or.inl (by omega)) (Or.inl (by omega)), hs2jm, h1Fm _ (Or.inl (by omega))]
    exact him w hw
  have hPcs : (fastBlockPcs (decodeRangeTree core1Tree 0x6cc 2) ++
      (List.replicate 8 popXyStepPcs).flatten) ++
        fastBlockPcs (decodeRangeTree core1Tree 0x6de 2) ++
      [0x000006e2#32] ++ feMulIpPcs ++ [0x000006e4#32] ++ [0x000006e6#32] ++ feFreezePcs ++
      [0x000006e8#32] ++ [0x000006ea#32] ++ feMulIpPcs ++ [0x000006ec#32] ++ feFreezePcs ++
      fastBlockPcs (decodeRangeTree core1Tree 0x6ee 5) = core1EncodePreClkPcs := by
    dsimp only [core1EncodePreClkPcs]
    have hPopEq : (List.replicate 8 popXyStepPcs).flatten =
        (List.replicate 8 (fastBlockPcs (decodeRangeTree core1Tree 0x6d0 6) ++
          [0x000006dc#32])).flatten := rfl
    rw [hPopEq]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hChain := (((((((((((hPopXY.trans hB6).trans hJmulX).trans hMulX).trans hA3).trans
    hJfrzX).trans hFrzX).trans hA4).trans hJmulY).trans hMulY).trans hJfrzY).trans hFrzY).trans hB7
  refine ⟨fs', hPcs ▸ hChain, by rw [hfs'],
    by rw [hfs', getR_with_pc, hfs'a', getR_writeMem, getR_setR_ne _ _ _ _ (by decide),
         getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
         getR_setR_ne _ _ _ _ (by decide), h6sp'],
    hBytesEq, hIm', ?_, ?_, ?_, ?_⟩
  · rw [hfs', f0_with_pc, hfs'a', f0_writeMem, f0_setR, f0_setR, f0_setR, f0_setR, h6f0, hs5b]
    dsimp only [execFastOp]; rw [f0_with_pc, f0_setR, h5f0, hs4bf.1, hs4a]; dsimp only [execFastOp]
    rw [f0_with_pc, f0_setR, h4f0, hs3b]
    dsimp only [execFastOp]
    rw [f0_with_pc, f0_setR, hs3a]
    dsimp only [execFastOp]
    rw [f0_with_pc, f0_setR, h3f0, hs2jf.1, hs2, f0_with_pc, hs2a]
    dsimp only [execOpsPure, execOpPure]; rw [f0_setR, f0_setR, h1f0]
  · rw [hfs', f1_with_pc, hfs'a', f1_writeMem, f1_setR, f1_setR, f1_setR, f1_setR, h6f1, hs5b]
    dsimp only [execFastOp]
    rw [f1_with_pc, f1_setR, h5f1, hs4bf.2.1, hs4a]
    dsimp only [execFastOp]
    rw [f1_with_pc, f1_setR, h4f1, hs3b]
    dsimp only [execFastOp]
    rw [f1_with_pc, f1_setR, hs3a]
    dsimp only [execFastOp]
    rw [f1_with_pc, f1_setR, h3f1, hs2jf.2.1, hs2, f1_with_pc, hs2a]
    dsimp only [execOpsPure, execOpPure]; rw [f1_setR, f1_setR, h1f1]
  · rw [hfs', f2_with_pc, hfs'a', f2_writeMem, f2_setR, f2_setR, f2_setR, f2_setR, h6f2]
  · rw [hfs', f3_with_pc, hfs'a', f3_writeMem, f3_setR, f3_setR, f3_setR, f3_setR, h6f3, hs5b]
    dsimp only [execFastOp]
    rw [f3_with_pc, f3_setR, h5f3, hs4bf.2.2.2, hs4a]
    dsimp only [execFastOp]
    rw [f3_with_pc, f3_setR, h4f3, hs3b]
    dsimp only [execFastOp]
    rw [f3_with_pc, f3_setR, hs3a]
    dsimp only [execFastOp]
    rw [f3_with_pc, f3_setR, h3f3, hs2jf.2.2.2, hs2, f3_with_pc, hs2a]
    dsimp only [execOpsPure, execOpPure]; rw [f3_setR, f3_setR, h1f3]

private theorem push8_x18_keep_x13 (cid : CoreId) (fs : FastState) (baseW : Nat) (retPc : BitVec 32)
    (hpc : fs.pc = 0x000000da#32)
    (ha0 : fs.getR .x10 = BitVec.ofNat 32 (4 * baseW))
    (hra : fs.getR .x1 = retPc) (hretAl : retPc &&& ~~~1#32 = retPc)
    (hb : baseW + 8 ≤ 1024) (hf2 : fs.f2.entries = []) :
    ∃ fs', Core1Pure cid push8Pcs fs fs' ∧
      fs'.pc = retPc ∧
      fs'.f2.entries = memSlice8 fs baseW ∧
      fs'.getR .x13 = fs.getR .x13 ∧
      fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f3 = fs.f3 ∧ fs'.mem = fs.mem := by
  have h1 := Core1Pure.of_step cid 0xda (.addi .x9 .x0 8#32) 2 fs
    core1_util_ctrl_cert.2.2.2.2.2.2.2.2.1 rfl hpc trivial
  obtain ⟨fs1, hfs1⟩ : ∃ x, x = execFastOp cid {} (.addi .x9 .x0 8#32) 2 fs := ⟨_, rfl⟩
  replace h1 := hfs1 ▸ h1
  let Inv : Nat → FastState → Prop := fun i s =>
    s.pc = BitVec.ofNat 32 (if i = 8 then 0xe6 else 0xdc) ∧
    s.getR .x10 = BitVec.ofNat 32 (4 * (baseW + i)) ∧ s.getR .x9 = BitVec.ofNat 32 (8 - i) ∧
    s.f2.entries = (List.range i).map (fun k => fs.mem (BitVec.ofNat 10 (baseW + k))) ∧
    s.getR .x1 = fs.getR .x1 ∧ s.getR .x13 = fs.getR .x13 ∧
    s.f0 = fs.f0 ∧ s.f1 = fs.f1 ∧ s.f3 = fs.f3 ∧ s.mem = fs.mem
  have hStep : ∀ i < 8, ∀ s, Inv i s →
      ∃ s',
        Core1Pure cid (fastBlockPcs core1Push8BodyBlk ++ [0x000000e4#32]) s s' ∧ Inv (i + 1) s' :=
        by
    intro i hi s ⟨hspc, hs10, hs9, hsf2, hs1, hs13, hsf0, hsf1, hsf3, hsm⟩
    have hpc0 : s.pc = 0x000000dc#32 := by simpa [show i ≠ 8 by omega] using hspc
    have hwr : s.f2.writable = true :=
      bioFifo_writable_of_lt (by rw [hsf2, List.length_map, List.length_range]; omega)
    have hB := Core1Pure.of_straight cid core1Push8BodyBlk 0xdc 0xe4 _ s
      core1_util_tree_cert.1 core1_util_straight_cert.1 core1_util_ops_cert.1 hpc0
      (by dsimp only [opsReady, execOpPure, fastOpReady]; refine ⟨?_, ?_, trivial, trivial, trivial⟩
          · rw [hs10]; exact bv32_lw_ready (baseW + i) 0 (by omega) rfl
          · rw [getFifo_2, f2_setR]; exact hwr)
    obtain ⟨sm, hsm_eq⟩ : ∃ x, x = execOpsPure
        [.lw .x14 .x10 0#32, .fifoPush 2 .x14, .addi .x10 .x10 4#32,
          .addi .x9 .x9 0xffffffff#32] s := ⟨_, rfl⟩
    obtain ⟨sm1, hsm1⟩ : ∃ x, x = { sm with pc := 0x000000e4#32 } := ⟨_, rfl⟩
    replace hB : Core1Pure cid (fastBlockPcs core1Push8BodyBlk) s sm1 := by
      rw [hsm1, hsm_eq]; exact hB
    have hsm' : sm = (((s.setR .x14 (fs.mem (BitVec.ofNat 10 (baseW + i)))).setFifo 2
        (s.f2.push (fs.mem (BitVec.ofNat 10 (baseW + i))))).setR
        .x10 (BitVec.ofNat 32 (4 * (baseW + (i + 1))))).setR .x9 (BitVec.ofNat 32 (8 - (i + 1))) :=
          by
      rw [hsm_eq]; dsimp only [execOpsPure, execOpPure]
      rw [hs10, extractWordIdx_add (baseW + i) 0 (by omega), Nat.add_zero, hsm,
        getR_setR_same _ _ _ (by decide), getFifo_2, f2_setR, getR_setFifo,
        getR_setR_ne _ _ _ _ (by decide), hs10,
        show BitVec.ofNat 32 (4 * (baseW + i)) + 4#32 = BitVec.ofNat 32 (4 * (baseW + (i + 1))) by
          rw [show baseW + (i + 1) =
            (baseW + i) + 1 by omega]; exact bv32_ptr_add (baseW + i) 1 (by omega),
        getR_setR_ne _ _ _ _ (by decide), getR_setFifo, getR_setR_ne _ _ _ _ (by decide), hs9,
        show BitVec.ofNat 32 (8 - i) + 0xffffffff#32 = BitVec.ofNat 32 (8 - (i + 1)) by
          rw [show 8 - (i + 1) = 8 - i - 1 by omega]; exact bv32_dec_ofNat 8 i hi (by decide)]
    have hBr := Core1Pure.of_step cid 0xe4 (.bne .x9 .x0 0xfffffff8#32) 2 sm1
      core1_util_ctrl_cert.2.2.2.2.2.2.2.2.2.1 rfl (by rw [hsm1]) trivial
    obtain ⟨s', hs'⟩ : ∃ x, x = execFastOp cid {} (.bne .x9 .x0 0xfffffff8#32) 2 sm1 := ⟨_, rfl⟩
    replace hBr := hs' ▸ hBr
    have hsm1x9 : sm1.getR .x9 = BitVec.ofNat 32 (8 - (i + 1)) := by
      rw [hsm1, getR_with_pc, hsm', getR_setR_same _ _ _ (by decide)]
    refine ⟨s', hB.trans hBr, ?_,
      by rw [hs']; dsimp only [execFastOp]; rw [getR_with_pc, hsm1, getR_with_pc, hsm',
           getR_setR_ne _ _ _ _ (by decide), getR_setR_same _ _ _ (by decide)],
      by rw [hs']; dsimp only [execFastOp]; rw [getR_with_pc, hsm1x9],
      by rw [hs']; dsimp only [execFastOp]; rw [hsm1, f2_with_pc, hsm', f2_setR, f2_setR,
        f2_setFifo_2,
           bioFifo_push_entries_ed hwr, hsf2, List.range_succ, List.map_append, List.map_cons,
             List.map_nil],
      by rw [hs']; dsimp only [execFastOp]; rw [getR_with_pc, hsm1, getR_with_pc, hsm',
           getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide), getR_setFifo,
           getR_setR_ne _ _ _ _ (by decide), hs1],
      by rw [hs']; dsimp only [execFastOp]; rw [getR_with_pc, hsm1, getR_with_pc, hsm',
           getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide), getR_setFifo,
           getR_setR_ne _ _ _ _ (by decide), hs13],
      by rw [hs']; dsimp only [execFastOp]; rw [hsm1, f0_with_pc, hsm', f0_setR, f0_setR,
        f0_setFifo_2, f0_setR, hsf0],
      by rw [hs']; dsimp only [execFastOp]; rw [hsm1, f1_with_pc, hsm', f1_setR, f1_setR,
        f1_setFifo_2, f1_setR, hsf1],
      by rw [hs']; dsimp only [execFastOp]; rw [hsm1, f3_with_pc, hsm', f3_setR, f3_setR,
        f3_setFifo_2, f3_setR, hsf3],
      by rw [hs']; dsimp only [execFastOp]; rw [hsm1, mem_with_pc, hsm', mem_setR, mem_setR,
        mem_setFifo, mem_setR, hsm]⟩
    rw [hs']; dsimp only [execFastOp]; rw [hsm1x9, core1_getR_x0, hsm1]; dsimp only
    by_cases h8 : i + 1 = 8
    · have heq : (BitVec.ofNat 32 (8 - (i + 1)) != 0#32) = false := by
        rw [show 8 - (i + 1) = 0 by omega]; rfl
      rw [heq]; simp only [h8, ↓reduceIte]; decide
    · have hne : (BitVec.ofNat 32 (8 - (i + 1)) != 0#32) = true := by
        rw [bne_iff_ne]; exact bv32_ofNat_ne_zero (8 - (i + 1)) (by omega) (by omega)
      simp only [h8, hne, ↓reduceIte]; decide
  have hLoop : ∀ k ≤ 8, ∃ s', Core1Pure cid ((List.range k).flatMap (fun _ =>
    fastBlockPcs core1Push8BodyBlk ++ [0x000000e4#32])) fs1 s' ∧ Inv k s' := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨fs1, Core1Pure.refl cid fs1,
        by rw [hfs1]; dsimp only [execFastOp]; rw [hpc]; decide,
        by rw [hfs1]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide),
          ha0]; rfl,
        by rw [hfs1]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_same _ _ _ (by decide),
          core1_getR_x0]; decide,
        by rw [hfs1]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, hf2]; rfl,
        by rw [hfs1]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide)],
        by rw [hfs1]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide)],
        by rw [hfs1]; dsimp only [execFastOp]; rw [f0_with_pc, f0_setR],
        by rw [hfs1]; dsimp only [execFastOp]; rw [f1_with_pc, f1_setR],
        by rw [hfs1]; dsimp only [execFastOp]; rw [f3_with_pc, f3_setR],
        by rw [hfs1]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR]⟩
    | succ k ih =>
      intro hk
      have ⟨sA, hEA, hIA⟩ := ih (by omega)
      have ⟨sB, hEB, hIB⟩ := hStep k (by omega) sA hIA
      refine ⟨sB, ?_, hIB⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      exact hEA.trans hEB
  have ⟨s8, hL8, h8pc, _, _, h8f2, h8x1, h8x13, h8f0, h8f1, h8f3, h8m⟩ := hLoop 8 (Nat.le_refl 8)
  have hRet := Core1Pure.of_step cid 0xe6 (.jalr .x0 .x1 0#32) 2 s8
    core1_util_ctrl_cert.2.2.2.2.2.2.2.2.2.2.1 rfl (by simpa using h8pc) trivial
  have hRetEq : execFastOp cid {} (.jalr .x0 .x1 0#32) 2 s8 = { s8 with pc := retPc } := by
    dsimp only [execFastOp, FastState.setR]; rw [h8x1, hra, BitVec.add_zero, hretAl]
  rw [hRetEq] at hRet
  exact ⟨{ s8 with pc := retPc }, (h1.trans hL8).trans hRet, rfl,
    by rw [f2_with_pc, h8f2]; rfl, by rw [getR_with_pc, h8x13],
    h8f0, h8f1, h8f3, h8m⟩

private theorem core1_encode_post_clk_spec (cid : CoreId) (fs : FastState)
    (eEnd : BioCoreEnv) (envPost : List BioCoreEnv) (cStart : BitVec 30)
    (hLen : envPost.length = core1EncodePostClkPcs.length)
    (hpc : fs.pc = 0x000006f8#32)
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * 984))
    (hf2 : fs.f2.entries = [])
    (hf3 : fs.f3.entries = [BitVec.ofNat 2 cid.val ++ cStart]) :
    ∃ fs', Core1Exec cid ([0x000006f8#32] ++ core1EncodePostClkPcs) fs fs' (eEnd :: envPost) ∧
      fs'.pc = 0x00000708#32 ∧
      fs'.mem = fs.mem ∧ fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧
      fs'.f2.entries = memSlice8 fs 992 ∧
      fs'.f3.entries = [(0#2 : BitVec 2) ++ (eEnd.clkCount - cStart)] := by
  have hClk := Core1Exec.of_step cid 0x6f8 (.readClk .x13) 2 eEnd fs
    (cert_tail_ctrl 15 (by decide) (0x6f8, .readClk .x13, 2) rfl) hpc trivial
  obtain ⟨s1, hs1⟩ : ∃ x, x = execFastOp cid eEnd (.readClk .x13) 2 fs := ⟨_, rfl⟩
  replace hClk := hs1 ▸ hClk
  have hC8 := cert_tail_blk 8 (by decide) _ _ _ _ rfl
  have hs1f3 : s1.f3.entries = [BitVec.ofNat 2 cid.val ++ cStart] := by
    rw [hs1]; dsimp only [execFastOp]; rw [f3_with_pc, f3_setR, hf3]
  have hs1pc : s1.pc = 0x000006fa#32 := by rw [hs1]; dsimp only [execFastOp]; rw [hpc]; decide
  have hB8 := Core1Pure.of_straight cid _ 0x6fa 0x704 _ s1 hC8.1 hC8.2.1 hC8.2.2 hs1pc
    (by simp only [opsReady, fastOpReady, getFifo_3, BioFifo.readable, hs1f3]; exact ⟨rfl, trivial,
      trivial, trivial, trivial, trivial⟩)
  obtain ⟨s2a, hs2a⟩ : ∃ x, x = execOpsPure [.fifoPop .x14 3, .sub .x13 .x13 .x14,
      .slli .x13 .x13 2, .srli .x13 .x13 2, .addi .x10 .x2 0x20#32] s1 := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ x, x = { s2a with pc := 0x00000704#32 } := ⟨_, rfl⟩
  replace hB8 : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x6fa 5)) s1 s2 := by
    rw [hs2, hs2a]; exact hB8
  have hs1x13 : s1.getR .x13 = BitVec.ofNat 2 cid.val ++ eEnd.clkCount := by
    rw [hs1]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_same _ _ _ (by decide)]
  have hs1x2 : s1.getR .x2 = BitVec.ofNat 32 (4 * 984) := by
    rw [hs1]; dsimp only [execFastOp]; rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), hsp]
  have hs2a' : s2a = (((((s1.setFifo 3 (BioFifo.mk [] (BitVec.ofNat 2 cid.val ++ cStart))).setR
      .x14 (BitVec.ofNat 2 cid.val ++
        cStart)).setR .x13 ((BitVec.ofNat 2 cid.val ++ eEnd.clkCount) - (BitVec.ofNat 2 cid.val ++
        cStart))).setR
      .x13 (((BitVec.ofNat 2 cid.val ++ eEnd.clkCount) - (BitVec.ofNat 2 cid.val ++
        cStart)) <<< 2)).setR
      .x13 ((0#2 : BitVec 2) ++ (eEnd.clkCount - cStart))).setR .x10 (BitVec.ofNat 32 (4 * 992)) :=
        by
    rw [hs2a]; dsimp only [execOpsPure, execOpPure]
    rw [getFifo_3, getR_setR_ne _ _ _ _ (by decide), getR_setFifo, hs1x13,
      getR_setR_same _ _ _ (by decide), getR_setR_same _ _ _ (by decide),
      getR_setR_same _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
      getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
      getR_setR_ne _ _ _ _ (by decide), getR_setFifo, hs1x2, bv32_sp984_32]
    simp only [BioFifo.pop, hs1f3, bv32_mask30_sub]
  have hJp8 :=
    tail_ctrl_step cid 16 (by decide) 0x704 (.jal .x1 0xfffff9d6#32) 2 s2 rfl rfl
    (by rw [hs2]) trivial
  obtain ⟨s3, hs3⟩ : ∃ x, x = execFastOp cid {} (.jal .x1 0xfffff9d6#32) 2 s2 := ⟨_, rfl⟩
  replace hJp8 := hs3 ▸ hJp8
  have hs3f := execFastOp_jal_fifos cid .x1 0xfffff9d6#32 2 s2
  rw [← hs3] at hs3f
  have hs3m : s3.mem = fs.mem := by
    rw [hs3, execFastOp_jal_mem, hs2, mem_with_pc, hs2a',
      mem_setR, mem_setR, mem_setR, mem_setR, mem_setR, mem_setFifo,
        hs1]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR]
  have hs3x13 : s3.getR .x13 = (0#2 : BitVec 2) ++ (eEnd.clkCount - cStart) := by
    rw [hs3, execFastOp_jal_getR_ne _ _ _ _ _ _ (by decide), hs2,
      getR_with_pc, hs2a', getR_setR_ne _ _ _ _ (by decide), getR_setR_same _ _ _ (by decide)]
  have hs3f3 : s3.f3.entries = [] := by
    rw [hs3f.2.2.2, hs2, f3_with_pc, hs2a', f3_setR, f3_setR, f3_setR, f3_setR, f3_setR,
      f3_setFifo_3]
  have ⟨s4, hPush8, h4pc, h4f2, h4x13, h4f0, h4f1, h4f3, h4m⟩ :=
    push8_x18_keep_x13 cid s3 992 0x00000706#32
      (by rw [hs3, execFastOp_jal_pc, hs2]; dsimp only; decide)
      (by rw [hs3, execFastOp_jal_getR_ne _ _ _ _ _ _ (by decide), hs2,
            getR_with_pc, hs2a', getR_setR_same _ _ _ (by decide)])
      (by rw [hs3, execFastOp_jal_getR_same _ _ _ _ _ (by decide), hs2]; dsimp only; decide)
      (by decide) (by decide)
      (by rw [hs3f.2.2.1, hs2, f2_with_pc, hs2a',
            f2_setR, f2_setR, f2_setR, f2_setR, f2_setR, f2_setFifo_3,
              hs1]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, hf2])
  have hPushClk := tail_ctrl_step cid 17 (by decide) 0x706 (.fifoPush 3 .x13) 2 s4 rfl rfl h4pc
    (by simp only [fastOpReady, getFifo_3,
      h4f3]; exact bioFifo_writable_of_lt (by rw [hs3f3]; decide))
  obtain ⟨fs', hfs'⟩ : ∃ x, x = execFastOp cid {} (.fifoPush 3 .x13) 2 s4 := ⟨_, rfl⟩
  replace hPushClk := hfs' ▸ hPushClk
  have hPostPcs : (((fastBlockPcs (decodeRangeTree core1Tree 0x6fa 5) ++ [BitVec.ofNat 32 0x704]) ++
      push8Pcs) ++ [BitVec.ofNat 32 0x706]) = core1EncodePostClkPcs := by
    unfold core1EncodePostClkPcs
    simp only [List.append_assoc]
  have hPurePost : Core1Pure cid core1EncodePostClkPcs s1 fs' :=
    hPostPcs ▸ (((hB8.trans hJp8).trans hPush8).trans hPushClk)
  refine ⟨fs', hClk.trans (hPurePost envPost hLen),
    by rw [hfs']; dsimp only [execFastOp]; rw [h4pc]; decide,
    by rw [hfs']; dsimp only [execFastOp]; rw [mem_with_pc, mem_setFifo, h4m, hs3m],
    by rw [hfs']; dsimp only [execFastOp]; rw [f0_with_pc, f0_setFifo_3, h4f0, hs3f.1, hs2,
      f0_with_pc, hs2a',
         f0_setR, f0_setR, f0_setR, f0_setR, f0_setR, f0_setFifo_3,
           hs1]; dsimp only [execFastOp]; rw [f0_with_pc, f0_setR],
    by rw [hfs']; dsimp only [execFastOp]; rw [f1_with_pc, f1_setFifo_3, h4f1, hs3f.2.1, hs2,
      f1_with_pc, hs2a',
         f1_setR, f1_setR, f1_setR, f1_setR, f1_setR, f1_setFifo_3,
           hs1]; dsimp only [execFastOp]; rw [f1_with_pc, f1_setR],
    by rw [hfs']; dsimp only [execFastOp]; rw [f2_with_pc, f2_setFifo_3,
      h4f2]; simp only [memSlice8, hs3m],
    by rw [hfs']; dsimp only [execFastOp]; rw [f3_with_pc, f3_setFifo_3, getFifo_3, h4f3,
         bioFifo_push_entries_ed (bioFifo_writable_of_lt (by rw [hs3f3]; decide)), hs3f3, h4x13,
           hs3x13]; rfl⟩

/-! ## 4. Full End-to-End `Core1Exec` Theorem (`0x000..0x708`) -/

private theorem core1_body_pcs_eq :
    ((((core1OddAdjPcs ++ core1KShrPcs ++ core1PushKPcs ++ core1J31InitPcs ++
      core1CombLoopPcs ++ core1PostCombPcs) ++ core1SgSetupPcs) ++ safeGcdPcs) ++
      core1EncodePreClkPcs) = core1BodyPcs := rfl

private theorem core1_pretrap_pcs_eq :
    ((core1StartPcs ++ [0x000004ec#32]) ++ core1BodyPcs) ++
      ([0x000006f8#32] ++ core1EncodePostClkPcs) = core1PreTrapPcs :=
  (List.append_assoc ((core1StartPcs ++ [0x000004ec#32]) ++ core1BodyPcs)
    [0x000006f8#32] core1EncodePostClkPcs).symm

private theorem core1_pretrap_len_eq :
    core1PreTrapPcs.length = 5 + core1BodyPcs.length + (1 + core1EncodePostClkPcs.length) := by
  rw [← core1_pretrap_pcs_eq, List.length_append, List.length_append, List.length_append,
    List.length_append]
  have h1 : core1StartPcs.length = 4 := rfl
  have h2 : ([0x000004ec#32] : List (BitVec 32)).length = 1 := rfl
  have h3 : ([0x000006f8#32] : List (BitVec 32)).length = 1 := rfl
  rw [h1, h2, h3, show (4 : Nat) + 1 = 5 from rfl]

theorem core1_full_exec_spec (cid : CoreId) (hSG : SafeGcd590Assumptions)
    (fs₀ : FastState) (envs : List BioCoreEnv) (r : List (BitVec 32))
    (hrL : r.length = 8) (hValid : ValidCombScalar (limbs32Val r))
    (hLen : envs.length = core1PreTrapPcs.length)
    (him : Core1ImemOk fs₀) (hpc : fs₀.pc = 0#32)
    (hf0 : fs₀.f0.entries = r) (hf1 : fs₀.f1.entries = [])
    (hf2 : fs₀.f2.entries = []) (hf3 : fs₀.f3.entries = []) :
    ∃ fs', Core1Exec cid core1PreTrapPcs fs₀ fs' envs ∧
      fs'.pc = 0x00000708#32 ∧
      fs'.f0.entries = [] ∧ fs'.f1.entries = [] ∧
      fs'.f2.entries.length = 8 ∧
      words32ToBytes fs'.f2.entries = edScalarmultBaseSpec (words32ToBytes r) ∧
      fs'.f3.entries = [(0#2 : BitVec 2) ++
        ((envs.getD (5 + core1BodyPcs.length) {}).clkCount - (envs.getD 4 {}).clkCount)] ∧
      Core1ImemOk fs' := by
  obtain ⟨nBody, hnBody⟩ : ∃ n : Nat, n = core1BodyPcs.length := ⟨_, rfl⟩
  obtain ⟨nPost, hnPost⟩ : ∃ n : Nat, n = core1EncodePostClkPcs.length := ⟨_, rfl⟩
  have hPreLen : core1PreTrapPcs.length = 5 + nBody + (1 + nPost) := by
    rw [hnBody, hnPost]; exact core1_pretrap_len_eq
  obtain ⟨eStart, heStart⟩ : ∃ xs, xs = envs.take 5 := ⟨_, rfl⟩
  obtain ⟨eMid, heMid⟩ : ∃ xs, xs = (envs.drop 5).take nBody := ⟨_, rfl⟩
  obtain ⟨eTail, heTail⟩ : ∃ xs, xs = envs.drop (5 + nBody) := ⟨_, rfl⟩
  have hSplit : envs = (eStart ++ eMid) ++ eTail := by
    rw [heStart, heMid, heTail]
    have h1 := (List.take_append_drop 5 envs).symm
    have h2 := (List.take_append_drop nBody (envs.drop 5)).symm
    rw [List.drop_drop, Nat.add_comm] at h2
    rw [List.append_assoc, show 5 + nBody = nBody + 5 by omega, ← h2, ← h1]
  have hStartL : eStart.length = 5 := by rw [heStart, List.length_take]; omega
  have hMidL : eMid.length = core1BodyPcs.length := by
    rw [heMid, List.length_take, List.length_drop, ← hnBody]; omega
  have hTailL : eTail.length = 1 + nPost := by
    rw [heTail, List.length_drop]; omega
  rcases hT : eTail with _ | ⟨eEnd, envPost⟩
  · simp only [hT, List.length_nil] at hTailL; omega
  have hPostL : envPost.length = core1EncodePostClkPcs.length := by
    rw [← hnPost]; simp only [hT, List.length_cons] at hTailL; omega
  -- 1. Prologue (`0x000..0x4ee`)
  have ⟨s1, h1, h1pc, h1sp, h1x13, h1m, h1f0, h1f1, h1f2, h1f3⟩ :=
    core1_start_spec cid fs₀ eStart r hStartL hrL hpc hf0 (by rw [hf3]; decide)
  have h1im : Core1ImemOk s1 := fun w hw => by rw [h1m]; exact him w hw
  have h1f3' : s1.f3.entries = [BitVec.ofNat 2 cid.val ++ (eStart.getD 4 {}).clkCount] := by
    rw [h1f3, hf3]; rfl
  -- 2. Comb phase (`0x4ee..0x614`)
  have ⟨s2, T2, h2, h2pc, h2sp, h2Zlt, h2Zne, h2f0L, h2f1L, h2V, h2Eq, h2im, h2f2, h2f3⟩ :=
    core1_comb_phase_spec cid s1 r hrL hValid h1im h1pc h1sp h1x13 h1f0 (by rw [h1f1,
      hf1]) (by rw [h1f2, hf2])
  -- 3. SafeGCD setup (`0x614..0x658`)
  have ⟨s3, h3, h3pc, h3sp, h3x26, h3del, h3F, h3Ftop, h3G, h3Gtop, h3D, h3E, h3Low, h3f0, h3f1,
    h3f2, h3f3⟩ :=
    core1_sg_setup_spec cid s2 (memVal8 s2 1000) h2im h2pc h2sp rfl
  -- 4. 20-round SafeGCD (`0x658..0x6cc`)
  have ⟨s4, h4, h4pc, h4sp, h4Zinv, h4Low, h4f0, h4f1, h4f2, h4f3⟩ :=
    core1_safegcd_spec cid hSG s3 (memVal8 s2 1000) h2Zlt h2Zne h3pc h3sp h3x26 h3del h3F h3Ftop
      h3G h3Gtop h3D h3E (by rw [h3f2, h2f2])
  have h4im : Core1ImemOk s4 := fun w hw => by
    rw [h4Low _ (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : w < 1024)]; omega),
      h3Low _ (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : w < 1024)]; omega)]
    exact h2im w hw
  -- 5. Point encoding pre-clock (`0x6cc..0x6f8`)
  have ⟨s5, h5, h5pc, h5sp, h5Bytes, h5im, h5f0, h5f1, h5f2, h5f3⟩ :=
    core1_encode_pre_clk_spec cid s4 s2.f0.entries s2.f1.entries (memVal8 s2 1000) T2 r h2f0L h2f1L
      h4pc h4sp h4Zinv h2V h2Eq h4im (by rw [h4f0, h3f0]) (by rw [h4f1, h3f1]) h4f2
  -- 6. Post-clock (`0x6f8..0x708`)
  have ⟨fs', h6, h'pc, h'm, h'f0, h'f1, h'f2, h'f3⟩ :=
    core1_encode_post_clk_spec cid s5 eEnd envPost (eStart.getD 4 {}).clkCount hPostL h5pc h5sp h5f2
      (by rw [h5f3, h4f3, h3f3, h2f3, h1f3'])
  have hBodyPure : Core1Pure cid core1BodyPcs s1 s5 := by
    rw [← core1_body_pcs_eq]
    exact (((h2.trans h3).trans h4).trans h5)
  have hExec : Core1Exec cid core1PreTrapPcs fs₀ fs' envs := by
    rw [hSplit, hT, ← core1_pretrap_pcs_eq]
    exact ((h1.trans (hBodyPure eMid hMidL)).trans h6)
  have hClkStart : eStart.getD 4 {} = envs.getD 4 {} := by
    rw [heStart]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by decide : 4 < 5)]
  have hClkEnd : eEnd = envs.getD (5 + core1BodyPcs.length) {} := by
    have h1 := List.getElem?_drop (i := 5 + nBody) (j := 0) (xs := envs)
    rw [Nat.add_zero] at h1
    have h2 : (envs.drop (5 + nBody))[0]? = some eEnd := by
      rw [← heTail, hT]; rfl
    rw [← hnBody, List.getD_eq_getElem?_getD, ← h1, h2]; rfl
  exact ⟨fs', hExec, h'pc, by rw [h'f0, h5f0], by rw [h'f1, h5f1],
    by rw [h'f2]; rfl, by rw [h'f2]; exact h5Bytes,
    by rw [h'f3, hClkStart, hClkEnd], fun w hw => by rw [h'm]; exact h5im w hw⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
