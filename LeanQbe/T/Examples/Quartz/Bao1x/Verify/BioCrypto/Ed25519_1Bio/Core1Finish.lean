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

local syntax "fstep" : tactic
local macro_rules
  | `(tactic| fstep) =>
    `(tactic| (
      try dsimp only [execFastOp]
      simp only [execOpsPure, execOpPure, ↓getR_with_pc, ↓mem_with_pc,
        ↓f0_with_pc, ↓f1_with_pc, ↓f2_with_pc, ↓f3_with_pc, core1_getR_setR_ite,
        core1_getR_x0, getR_setFifo, getR_writeMem, mem_setR, mem_setFifo,
        f0_setR, f1_setR, f2_setR, f3_setR, f0_writeMem, f1_writeMem, f2_writeMem, f3_writeMem,
        f0_setFifo_0, f1_setFifo_0, f2_setFifo_0, f3_setFifo_0,
        f0_setFifo_1, f1_setFifo_1, f2_setFifo_1, f3_setFifo_1,
        f0_setFifo_2, f1_setFifo_2, f2_setFifo_2, f3_setFifo_2,
        f0_setFifo_3, f1_setFifo_3, f2_setFifo_3, f3_setFifo_3,
        getFifo_0, getFifo_1, getFifo_2, getFifo_3,
        BitVec.zero_add, eq_self, reduceCtorEq, ↓reduceIte, ite_true, ite_false]))

private theorem tail_blk (cid : CoreId) (k : Nat) (hk : k < core1TailBlockSpecs.length)
    (off len endOff : Nat) (ops : List FastOp) (s : FastState)
    (hget : core1TailBlockSpecs[k]'hk = (off, len, endOff, ops))
    (hpc : s.pc = BitVec.ofNat 32 off)
    (hr : opsReady ed25519_1core.imageBytes ops s) :
    ∃ s', Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree off len)) s s' ∧
      s'.pc = BitVec.ofNat 32 endOff ∧ (∀ r, s'.getR r = (execOpsPure ops s).getR r) ∧
      s'.mem = (execOpsPure ops s).mem ∧ FifosEq s' (execOpsPure ops s) := by
  have hC := cert_tail_blk k hk off len endOff ops hget
  exact ⟨_, Core1Pure.of_straight cid _ off endOff ops s hC.1 hC.2.1 hC.2.2 hpc hr,
    rfl, fun _ => rfl, rfl, FifosEq.refl _⟩

private theorem tail_step (cid : CoreId) (k : Nat) (hk : k < core1TailCtrlSpecs.length)
    (off : Nat) (op : FastOp) (sz : Nat) (s : FastState)
    (hget : core1TailCtrlSpecs[k]'hk = (off, op, sz))
    (hcf : op.isClockFree = true) (hpc : s.pc = BitVec.ofNat 32 off)
    (hr : fastOpReady ed25519_1core.imageBytes op s) :
    ∃ s', Core1Pure cid [BitVec.ofNat 32 off] s s' ∧ s' = execFastOp cid {} op sz s :=
  ⟨_, tail_ctrl_step cid k hk off op sz s hget hcf hpc hr, rfl⟩

private theorem tail_jal (cid : CoreId) (k : Nat) (hk : k < core1TailCtrlSpecs.length)
    (off : Nat) (joff tgt ret : BitVec 32) (s : FastState)
    (hget : core1TailCtrlSpecs[k]'hk = (off, .jal .x1 joff, 2))
    (hpc : s.pc = BitVec.ofNat 32 off)
    (htgt : (BitVec.ofNat 32 off + joff) &&& ~~~1#32 = tgt)
    (hret : (BitVec.ofNat 32 off + BitVec.ofNat 32 2) &&& ~~~1#32 = ret) :
    ∃ s', Core1Pure cid [BitVec.ofNat 32 off] s s' ∧
      s'.pc = tgt ∧ s'.getR .x1 = ret ∧ RegsFrame [.x1] s' s ∧ s'.mem = s.mem ∧ FifosEq s' s :=
  ⟨_, tail_ctrl_step cid k hk off (.jal .x1 joff) 2 s hget rfl hpc trivial,
    by
      dsimp only [execFastOp]
      rw [hpc, htgt],
    by
      fstep
      rw [hpc, hret],
    fun r hr => execFastOp_getR_of_ne _ _ _ _ _ r (by
        simp [FastOp.dstReg?] at hr ⊢
        exact Ne.symm hr),
    by fstep, ⟨by fstep, by fstep, by fstep, by fstep⟩⟩

private theorem core1_start_spec (cid : CoreId) (fs : FastState)
    (envs : List BioCoreEnv) (r : List (BitVec 32))
    (hLen : envs.length = 5) (hrL : r.length = 8)
    (hpc : fs.pc = 0#32)
    (hf0 : fs.f0.entries = r)
    (hf3 : fs.f3.entries.length ≤ 8) :
    ∃ fs', Core1Exec cid (core1StartPcs ++ [0x000004ec#32]) fs fs' envs ∧
      fs'.pc = 0x000004ee#32 ∧ fs'.getR .x2 = w32 984 ∧
      fs'.getR .x13 = r.getD 0 0#32 ∧
      fs'.mem = fs.mem ∧ fs'.f0.entries = r.drop 1 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧
      fs'.f3.entries = fs.f3.entries ++ [BitVec.ofNat 2 cid.val ++ (envs.getD 4 {}).clkCount] := by
  rcases envs with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | _⟩⟩⟩⟩⟩ <;> simp at hLen
  rcases r with _ | ⟨r0, rRest⟩
  · simp at hrL
  have ⟨s1, h0, hs1⟩ := tail_step cid 0 (by decide) 0x000 (.lui .x2 1#32) 4 fs rfl rfl hpc trivial
  have hs1pc : s1.pc = 0x00000004#32 := by
    rw [hs1]
    dsimp only [execFastOp]
    rw [hpc]
    decide
  have ⟨s2, h1, hs2⟩ :=
    tail_step cid 1 (by decide) 0x004 (.jal .x0 0x4e4#32) 2 s1 rfl rfl hs1pc trivial
  have hs2pc : s2.pc = 0x000004e8#32 := by
    rw [hs2]
    dsimp only [execFastOp]
    rw [hs1pc]
    decide
  have h2 := core1_single_op_step cid 41 (by decide) 0x4e8 (.addi .x2 .x2 0xffffff60#32) 2 s2
    rfl hs2pc rfl trivial
  obtain ⟨s3, hs3⟩ : ∃ x, x = execFastOp cid {} (.addi .x2 .x2 0xffffff60#32) 2 s2 := ⟨_, rfl⟩
  rw [← hs3] at h2
  have hs3pc : s3.pc = 0x000004ea#32 := by
    rw [hs3]
    dsimp only [execFastOp]
    rw [hs2pc]
    decide
  have hs3f : FifosEq s3 fs :=
    (hs3.symm ▸ execFastOp_fifos_of_noFifo cid {} _ 2 s2 rfl).trans <|
    (hs2.symm ▸ execFastOp_fifos_of_noFifo cid {} _ 2 s1 rfl).trans
      (hs1.symm ▸ execFastOp_fifos_of_noFifo cid {} _ 4 fs rfl)
  have hs3m : s3.mem = fs.mem := by
    rw [hs3, execFastOp_mem_of_noMem _ _ _ _ _ rfl, hs2, execFastOp_mem_of_noMem _ _ _ _ _ rfl,
      hs1, execFastOp_mem_of_noMem _ _ _ _ _ rfl]
  have hs3x2 : s3.getR .x2 = w32 984 := by
    rw [hs3]
    fstep
    rw [hs2]
    fstep
    rw [hs1]
    fstep
    decide
  have h3 := core1_single_op_step cid 42 (by decide) 0x4ea (.fifoPop .x13 0) 2 s3 rfl hs3pc rfl
    (by
      dsimp only [fastOpReady]
      rw [getFifo_0, hs3f.1, BioFifo.readable, hf0]
      rfl)
  obtain ⟨s4, hs4⟩ : ∃ x, x = execFastOp cid {} (.fifoPop .x13 0) 2 s3 := ⟨_, rfl⟩
  rw [← hs4] at h3
  have hs4pc : s4.pc = 0x000004ec#32 := by
    rw [hs4]
    dsimp only [execFastOp]
    rw [hs3pc]
    decide
  have hs4f3 : s4.f3 = fs.f3 := by
    rw [hs4]
    fstep
    exact hs3f.2.2.2
  have h4 := Core1Exec.of_step cid 0x4ec (.pushClk 3) 2 e4 s4
    (cert_ed_ctrl 43 (by decide) (0x4ec, .pushClk 3, 2) rfl) hs4pc
    (by
      simp only [fastOpReady, getFifo_3, hs4f3]
      exact bioFifo_writable_of_lt hf3)
  obtain ⟨fs', hfs'⟩ : ∃ x, x = execFastOp cid e4 (.pushClk 3) 2 s4 := ⟨_, rfl⟩
  rw [← hfs'] at h4
  refine ⟨fs', ((((h0.trans h1).trans h2).trans h3) [e0, e1, e2, e3] rfl).trans h4,
    by
      rw [hfs']
      dsimp only [execFastOp]
      rw [hs4pc]
      decide,
    by
      rw [hfs']
      fstep
      rw [hs4]
      fstep
      exact hs3x2,
    by
      rw [hfs']
      fstep
      rw [hs4]
      fstep
      simp only [hs3f.1, BioFifo.pop, hf0]
      rfl,
    by
      rw [hfs']
      fstep
      rw [hs4]
      fstep
      exact hs3m,
    by
      rw [hfs']
      fstep
      rw [hs4]
      fstep
      simp only [hs3f.1, BioFifo.pop, hf0]
      rfl,
    by
      rw [hfs']
      fstep
      rw [hs4]
      fstep
      exact hs3f.2.1,
    by
      rw [hfs']
      fstep
      rw [hs4]
      fstep
      exact hs3f.2.2.1,
    by
      rw [hfs']
      fstep
      rw [hs4f3, bioFifo_push_entries_ed (bioFifo_writable_of_lt hf3)]
      rfl⟩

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
    (hsp : fs.getR .x2 = w32 984)
    (hZ : memVal8 fs 1000 = z) :
    ∃ fs', Core1Pure cid core1SgSetupPcs fs fs' ∧
      fs'.pc = 0x00000658#32 ∧ fs'.getR .x2 = w32 972 ∧
      fs'.getR .x26 = 20#32 ∧ fs'.mem (a10 999) = 0xffffffff#32 ∧
      memVal8 fs' 990 = p25519 ∧ fs'.mem (a10 998) = 0#32 ∧
      memVal8 fs' 972 = z ∧ fs'.mem (a10 980) = 0#32 ∧
      memVal8 fs' 1000 = 0 ∧ memVal8 fs' 1008 = inv2_590 ∧
      (∀ a : BitVec 10, a.toNat < 972 → fs'.mem a = fs.mem a) ∧ FifosEq fs' fs := by
  -- 1. `0x614..0x61a`: `sp -= 48`, `jal copy_w8` (`1000 -> 972`)
  have ⟨s0, hB0, hs0pc, hs0R, hs0m, hs0f⟩ := tail_blk cid 0 (by decide) 0x614 3 0x61a _ fs rfl hpc
    (opsReady_of_alu _ _ _ rfl)
  have ⟨s1, hJ1, hs1pc, hs1ra, hs1R, hs1m0, hs1f0⟩ :=
    tail_jal cid 2 (by decide) 0x61a 0x212#32 0x0000082c#32 0x0000061c#32 s0 rfl hs0pc
      (by decide) (by decide)
  have hs1m : s1.mem = fs.mem := hs1m0.trans (hs0m.trans (execOpsPure_mem_of_noMem _ fs rfl))
  have hs1f : FifosEq s1 fs := hs1f0.trans (hs0f.trans (execOpsPure_fifos_of_noFifo _ fs rfl))
  have hs1sp : s1.getR .x2 = w32 972 := by
    rw [hs1R .x2 (by decide), hs0R]
    fstep
    rw [hsp]
    decide
  have ⟨s2, hCp1, h2pc, h2sl, h2fm, h2sp, _, _, _, h2f0, h2f1, h2f2, h2f3⟩ :=
    core1_copy_w8_spec cid s1 1000 972 0x0000061c#32 (by decide) (by decide) (by decide)
      (Or.inr (by decide)) hs1pc
      (by
        rw [hs1R .x10 (by decide), hs0R]
        fstep
        rw [hsp]
        decide)
      (by
        rw [hs1R .x11 (by decide), hs0R]
        fstep
        rw [hsp]
        decide) hs1ra (by decide)
  have h2sp' : s2.getR .x2 = w32 972 := h2sp.trans hs1sp
  have h2f : FifosEq s2 fs := FifosEq.trans ⟨h2f0, h2f1, h2f2, h2f3⟩ hs1f
  -- 2. `0x61c..0x620`: `g[8] = 0`, `jal init_p` (`f` at `990`)
  have ⟨s3, hB1, hs3pc, hs3R, hs3m0, hs3f0⟩ :=
    tail_blk cid 1 (by decide) 0x61c 2 0x620 _ s2 rfl h2pc
    (by simp only [opsReady, fastOpReady, h2sp']
        exact ⟨bv32_sw_ready 972 32 (core1_imageBytes_eq ▸ by decide) (by decide) rfl, trivial,
          trivial⟩)
  have ⟨s4, hJ2, hs4pc, hs4ra, hs4R, hs4m0, hs4f0⟩ :=
    tail_jal cid 3 (by decide) 0x620 0x1f6#32 0x00000816#32 0x00000622#32 s3 rfl hs3pc
      (by decide) (by decide)
  have hs4sp : s4.getR .x2 = w32 972 := by
    rw [hs4R .x2 (by decide), hs3R]
    fstep
    exact h2sp'
  have hs4m : ∀ a, s4.mem a = if a = a10 980 then 0#32 else s2.mem a := fun a => by
    rw [hs4m0, hs3m0]
    fstep
    rw [h2sp', extractWordIdx_add 972 8 (by decide), core1_mem_writeMem_ite]
  have hs4f : FifosEq s4 fs :=
    (hs4f0.trans (hs3f0.trans (execOpsPure_fifos_of_noFifo _ s2 rfl))).trans h2f
  have ⟨s5, hInitP, h5pc, _, h5p, h5fm, h5sp, _, _, _, h5f0, h5f1, h5f2, h5f3⟩ :=
    core1_init_p_spec cid s4 990 0x00000622#32 (by decide) (by decide) hs4pc
      (by
        rw [hs4R .x10 (by decide), hs3R]
        fstep
        rw [h2sp']
        decide) hs4ra (by decide)
  have h5sp' : s5.getR .x2 = w32 972 := h5sp.trans hs4sp
  have h5f : FifosEq s5 fs := FifosEq.trans ⟨h5f0, h5f1, h5f2, h5f3⟩ hs4f
  -- 3. `0x622..0x626`: `f[8] = 0`, `jal zero_w8` (`d` at `1000`)
  have ⟨s6, hB2, hs6pc, hs6R, hs6m0, hs6f0⟩ :=
    tail_blk cid 2 (by decide) 0x622 2 0x626 _ s5 rfl h5pc
    (by simp only [opsReady, fastOpReady, h5sp']
        exact ⟨bv32_sw_ready 972 104 (core1_imageBytes_eq ▸ by decide) (by decide) rfl, trivial,
          trivial⟩)
  have ⟨s7, hJ3, hs7pc, hs7ra, hs7R, hs7m0, hs7f0⟩ :=
    tail_jal cid 4 (by decide) 0x626 0xfffffe06#32 0x0000042c#32 0x00000628#32 s6 rfl hs6pc
      (by decide) (by decide)
  have hs7sp : s7.getR .x2 = w32 972 := by
    rw [hs7R .x2 (by decide), hs6R]
    fstep
    exact h5sp'
  have hs7m : ∀ a, s7.mem a = if a = a10 998 then 0#32 else s5.mem a := fun a => by
    rw [hs7m0, hs6m0]
    fstep
    rw [h5sp', extractWordIdx_add 972 26 (by decide), core1_mem_writeMem_ite]
  have hs7f : FifosEq s7 fs :=
    (hs7f0.trans (hs6f0.trans (execOpsPure_fifos_of_noFifo _ s5 rfl))).trans h5f
  have ⟨s8, hZ8, h8pc, h8z, h8fm, h8sp, _, _, _, _, _, h8f0, h8f1, h8f2, h8f3⟩ :=
    core1_zero_w8_spec cid s7 1000 0x00000628#32 (by decide) (by decide) hs7pc
      (by
        rw [hs7R .x10 (by decide), hs6R]
        fstep
        rw [h5sp']
        decide) hs7ra (by decide)
  have h8sp' : s8.getR .x2 = w32 972 := h8sp.trans hs7sp
  have h8f : FifosEq s8 fs := FifosEq.trans ⟨h8f0, h8f1, h8f2, h8f3⟩ hs7f
  -- 4. `0x628`, `0x64c`, `0x64e`: `jal copy_w8` (`395 -> 1008`)
  have ⟨s9, hJe0, hs9⟩ :=
    tail_step cid 5 (by decide) 0x628 (.jal .x10 0x24#32) 4 s8 rfl rfl h8pc trivial
  have hs9pc : s9.pc = 0x0000064c#32 := by
    rw [hs9]
    dsimp only [execFastOp]
    rw [h8pc]
    decide
  have ⟨s10, hA144, hs10⟩ := tail_step cid 6 (by decide) 0x64c (.addi .x11 .x2 0x90#32) 2 s9 rfl rfl
    hs9pc trivial
  have hs10pc : s10.pc = 0x0000064e#32 := by
    rw [hs10]
    dsimp only [execFastOp]
    rw [hs9pc]
    decide
  have ⟨s11, hJ4, hs11pc, hs11ra, hs11R, hs11m0, hs11f0⟩ :=
    tail_jal cid 7 (by decide) 0x64e 0x1de#32 0x0000082c#32 0x00000650#32 s10 rfl hs10pc
      (by decide) (by decide)
  have hs11sp : s11.getR .x2 = w32 972 := by
    rw [hs11R .x2 (by decide), hs10]
    fstep
    rw [hs9]
    fstep
    exact h8sp'
  have hs11m : s11.mem = s8.mem := by
    rw [hs11m0, hs10, execFastOp_mem_of_noMem _ _ _ _ _ rfl, hs9,
      execFastOp_mem_of_noMem _ _ _ _ _ rfl]
  have hs11f : FifosEq s11 fs :=
    (hs11f0.trans <| (hs10.symm ▸ execFastOp_fifos_of_noFifo cid {} _ 2 s9 rfl).trans
      (hs9.symm ▸ execFastOp_fifos_of_noFifo cid {} _ 4 s8 rfl)).trans h8f
  have ⟨s12, hCp2, h12pc, h12sl, h12fm, h12sp, _, _, _, h12f0, h12f1, h12f2, h12f3⟩ :=
    core1_copy_w8_spec cid s11 395 1008 0x00000650#32 (by decide) (by decide) (by decide)
      (Or.inl (by decide)) hs11pc
      (by
        rw [hs11R .x10 (by decide), hs10]
        fstep
        rw [hs9]
        fstep
        rw [h8pc]
        decide)
      (by
        rw [hs11R .x11 (by decide), hs10]
        fstep
        rw [hs9]
        fstep
        rw [h8sp']
        decide)
      hs11ra (by decide)
  have h12sp' : s12.getR .x2 = w32 972 := h12sp.trans hs11sp
  have h12f : FifosEq s12 fs := FifosEq.trans ⟨h12f0, h12f1, h12f2, h12f3⟩ hs11f
  -- 5. `0x650..0x658`: `delta = -1` at `999`, `x26 = 20`
  have ⟨fs', hB3, h'pc, h'R, h'm0, h'f0⟩ := tail_blk cid 3 (by decide) 0x650 4 0x658 _ s12 rfl h12pc
    (by simp only [opsReady, execOpPure, fastOpReady, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte,
          h12sp']
        exact ⟨trivial, bv32_sw_ready 972 108 (core1_imageBytes_eq ▸ by decide) (by decide) rfl,
          trivial, trivial⟩)
  have h'm : ∀ a : BitVec 10, fs'.mem a = if a = a10 999 then 0xffffffff#32 else s12.mem a :=
    fun a => by
    rw [h'm0]
    fstep
    rw [h12sp', extractWordIdx_add 972 27 (by decide), core1_mem_writeMem_ite, mem_setR]
  have hLow : ∀ a : BitVec 10, a.toNat < 972 → s12.mem a = fs.mem a := fun a ha => by
    have hne998 : a ≠ a10 998 := fun h => by
      rw [h, a10, BitVec.toNat_ofNat] at ha
      omega
    have hne980 : a ≠ a10 980 := fun h => by
      rw [h, a10, BitVec.toNat_ofNat] at ha
      omega
    rw [h12fm a (Or.inl (by omega)), hs11m, h8fm a (Or.inl (by omega)), hs7m,
      ite_eq_right_of_eq_false _ _ (eq_false hne998), h5fm a (Or.inl (by omega)), hs4m,
      ite_eq_right_of_eq_false _ _ (eq_false hne980), h2fm a (Or.inl (by omega)), hs1m]
  have hlt10 {a b : Nat} (ha : a < 1024) (hab : a < b) : (BitVec.ofNat 10 a).toNat < b := by
    simp only [BitVec.toNat_ofNat]
    omega
  refine ⟨fs', by simpa only [core1SgSetupPcs, List.append_assoc, List.cons_append, List.nil_append]
      using ((((((((((((hB0.trans hJ1).trans hCp1).trans hB1).trans hJ2).trans hInitP).trans
        hB2).trans hJ3).trans hZ8).trans hJe0).trans hA144).trans hJ4).trans hCp2).trans hB3,
    h'pc,
    by
      rw [h'R]
      fstep
      exact h12sp',
    by
      rw [h'R]
      fstep,
    by
      rw [h'm]
      rfl,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    fun a ha => by
      rw [h'm, ite_eq_right_of_eq_false _ _ (eq_false (fun h => by
          rw [h, a10, BitVec.toNat_ofNat] at ha
          omega))]
      exact hLow a ha,
    (h'f0.trans (execOpsPure_fifos_of_noFifo _ s12 rfl)).trans h12f⟩
  · rw [← h5p]
    apply congrArg limbs32Val
    exact memSlice8_congr fun j hj => by
      rw [h'm, ite_eq_right_of_eq_false _ _ (eq_false (bv10_ne (by omega) (by decide) (by omega))),
        h12fm _ (Or.inl (hlt10 (by omega) (by omega))), hs11m,
        h8fm _ (Or.inl (hlt10 (by omega) (by omega))), hs7m,
        ite_eq_right_of_eq_false _ _ (eq_false (bv10_ne (by omega) (by decide) (by omega)))]
  · rw [h'm, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), h12fm _ (Or.inl (by decide)),
      hs11m, h8fm _ (Or.inl (by decide)), hs7m]
    rfl
  · rw [← hZ]
    apply congrArg limbs32Val
    have hEq : memSlice8 fs' 972 = memSlice8 s2 972 := memSlice8_congr fun j hj => by
      rw [h'm, ite_eq_right_of_eq_false _ _ (eq_false (bv10_ne (by omega) (by decide) (by omega))),
        h12fm _ (Or.inl (hlt10 (by omega) (by omega))), hs11m,
        h8fm _ (Or.inl (hlt10 (by omega) (by omega))), hs7m,
        ite_eq_right_of_eq_false _ _ (eq_false (bv10_ne (by omega) (by decide) (by omega))),
        h5fm _ (Or.inl (hlt10 (by omega) (by omega))), hs4m,
        ite_eq_right_of_eq_false _ _ (eq_false (bv10_ne (by omega) (by decide) (by omega)))]
    rw [hEq, h2sl]
    simp only [memSlice8, hs1m]
  · rw [h'm, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), h12fm _ (Or.inl (by decide)),
      hs11m, h8fm _ (Or.inl (by decide)), hs7m, ite_eq_right_of_eq_false _ _ (eq_false (by decide)),
      h5fm _ (Or.inl (by decide)), hs4m]
    rfl
  · have hEq (j : Nat) (hj : j < 8) : fs'.mem (a10 (1000 + j)) = 0#32 := by
      rw [h'm, ite_eq_right_of_eq_false _ _ (eq_false (bv10_ne (by omega) (by decide) (by omega))),
        h12fm _ (Or.inl (hlt10 (by omega) (by omega))), hs11m]
      exact h8z j hj
    have h0 := hEq 0 (by decide)
    rw [Nat.add_zero] at h0
    simp only [memVal8, memSlice8, limbs32Val, h0, hEq 1 (by decide), hEq 2 (by decide),
      hEq 3 (by decide), hEq 4 (by decide), hEq 5 (by decide), hEq 6 (by decide), hEq 7 (by decide)]
    decide
  · rw [← safeGcdE0Words_val]
    apply congrArg limbs32Val
    have hEq : memSlice8 fs' 1008 = memSlice8 s12 1008 := memSlice8_congr fun j hj => by
      rw [h'm, ite_eq_right_of_eq_false _ _ (eq_false (bv10_ne (by omega) (by decide) (by omega)))]
    rw [hEq, h12sl]
    have hIm11 (j : Nat) (hj : j < 8) : s11.mem (a10 (395 + j)) = safeGcdE0Words.getD j 0#32 := by
      rw [hs11m, h8fm _ (Or.inl (hlt10 (by omega) (by omega))), hs7m,
        ite_eq_right_of_eq_false _ _ (eq_false (bv10_ne (by omega) (by decide) (by omega))),
        h5fm _ (Or.inl (hlt10 (by omega) (by omega))), hs4m,
        ite_eq_right_of_eq_false _ _ (eq_false (bv10_ne (by omega) (by decide) (by omega))),
        h2fm _ (Or.inl (hlt10 (by omega) (by omega))), hs1m, him (395 + j) (by omega),
          core1_e0_word j hj]
    have h0 := hIm11 0 (by decide)
    rw [Nat.add_zero] at h0
    simp only [memSlice8, h0, hIm11 1 (by decide), hIm11 2 (by decide), hIm11 3 (by decide),
      hIm11 4 (by decide),
      hIm11 5 (by decide),
      hIm11 6 (by decide),
      hIm11 7 (by decide)]
    rfl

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
    simp only [limbs32Val, List.take, List.getD_cons_succ, List.getD_cons_zero]
    grind
  have hSplit2 : ∀ (ws : List (BitVec 32)) (w : BitVec 32), ws.length = 8 →
      limbs32Val (ws.take 7 ++ [w]) = limbs32Val (ws.take 7) + w.toNat * 2 ^ 224 := by
    intro ws w hlen
    rcases ws with _ | ⟨w0,
      _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at hlen
    simp only [limbs32Val, List.take, List.cons_append, List.nil_append]
    grind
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
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_or, Nat.add_comm, Nat.testBit_two_pow,
        show 2 ^ 31 + (ySlice.getD 7 0#32).toNat = 2 ^ 31 * 1 + (ySlice.getD 7 0#32).toNat by omega,
        Nat.testBit_two_pow_mul_add _ hY7Lt]
      by_cases hi : i < 31
      · simp [hi, show 31 ≠ i by omega]
      · have hf : (ySlice.getD 7 0#32).toNat.testBit i = false :=
          Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le hY7Lt (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [hf, Bool.false_or]
        by_cases he : 31 = i
        · subst he
          simp
        · have hgt : 0 < i - 31 := by omega
          have h1 : (1 : Nat).testBit (i - 31) = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide)
              (Nat.pow_le_pow_right (by decide) hgt))
          simp [hi, he, h1]
  dsimp only
  rw [hSplit2 ySlice _ hyLen, hOrEq, Nat.add_mul, ← Nat.add_assoc, ← hSplit ySlice hyLen, hyVal,
    Nat.mul_assoc, show 2 ^ 31 * 2 ^ 224 = 2 ^ 255 by decide]

private theorem edPointEncode_from_inv (P Q : ExtPoint) (x y : Nat)
    (hP : P.Valid) (hQ : Q.Valid) (hEq : P.Equiv Q)
    (hx : x = feMul P.X (LeanQbe.T.Examples.Crypto.X25519.feInvChain P.Z))
    (hy : y = feMul P.Y (LeanQbe.T.Examples.Crypto.X25519.feInvChain P.Z)) :
    natToLEBytes 32 (y + (x % 2) * 2 ^ 255) = edPointEncode Q := by
  have hInv : LeanQbe.T.Examples.Crypto.X25519.feInvChain P.Z = feInv P.Z := by
    rw [LeanQbe.T.Examples.Crypto.X25519.feInvChain_eq_feInv, feInv_eq_pow]
    rfl
  rw [← edPointEncode_congr hP hQ hEq]
  simp only [edPointEncode, hx, hy, hInv]

private theorem words32ToBytes_eq_natToLEBytes (ws : List (BitVec 32)) (hLen : ws.length = 8) :
    words32ToBytes ws = natToLEBytes 32 (limbs32Val ws) := by
  have hBLen : (words32ToBytes ws).length = 32 := by
    have aux (l : List (BitVec 32)) : (words32ToBytes l).length = 4 * l.length := by
      induction l with
      | nil => rfl
      | cons w ws ih =>
        simp only [words32ToBytes, wordToBytesLE, List.length_append, List.length_map,
          List.length_cons, List.length_nil, ih]
        omega
    rw [aux, hLen]
  rw [← leBytesToNat_words32ToBytes ws,
    show (32 : Nat) = (words32ToBytes ws).length from hBLen.symm]
  exact (natToLEBytes_leBytesToNat (words32ToBytes ws)).symm

private theorem bv32_mask30_sub (tag : BitVec 2) (c1 c2 : BitVec 30) :
    (((tag ++ c2) - (tag ++ c1)) <<< 2) >>> 2 = (0#2 : BitVec 2) ++ (c2 - c1) :=
  core1_clk_delta_30bit tag c1 c2

private def popXyStepPcs : List (BitVec 32) :=
  fastBlockPcs (decodeRangeTree core1Tree 0x6d0 6) ++ [0x000006dc#32]

private theorem core1_pop_xy_spec (cid : CoreId) (fs : FastState) (Xwords Ywords : List (BitVec 32))
    (hXlen : Xwords.length = 8) (hYlen : Ywords.length = 8)
    (hpc : fs.pc = 0x000006cc#32) (hsp : fs.getR .x2 = w32 984)
    (hf0 : fs.f0.entries = Xwords) (hf1 : fs.f1.entries = Ywords) (hf2 : fs.f2.entries = []) :
    ∃ fs', Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x6cc 2) ++
        (List.replicate 8 popXyStepPcs).flatten) fs fs' ∧
      fs'.pc = 0x000006de#32 ∧ fs'.getR .x2 = w32 984 ∧
      memVal8 fs' 984 = limbs32Val Xwords ∧ memVal8 fs' 992 = limbs32Val Ywords ∧
      (∀ a : BitVec 10, a.toNat < 984 ∨ 1000 ≤ a.toNat → fs'.mem a = fs.mem a) ∧
      fs'.f0.entries = [] ∧ fs'.f1.entries = [] ∧ fs'.f2.entries = [] ∧ fs'.f3 = fs.f3 := by
  have ⟨s0, hB4, hs0pc, hs0R, hs0m, hs0f⟩ := tail_blk cid 4 (by decide) 0x6cc 2 0x6d0 _ fs rfl hpc
    (opsReady_of_alu _ _ _ rfl)
  let PInv (i : Nat) (s : FastState) : Prop :=
    s.pc = (if i < 8 then 0x000006d0#32 else 0x000006de#32) ∧ s.getR .x2 = w32 984 ∧
    s.getR .x10 = w32 (984 + i) ∧ s.getR .x9 = BitVec.ofNat 32 (8 - i) ∧
    (∀ j < i, s.mem (a10 (984 + j)) = Xwords.getD j 0#32) ∧
    (∀ j < i, s.mem (a10 (992 + j)) = Ywords.getD j 0#32) ∧
    (∀ a : BitVec 10, a.toNat < 984 ∨ 1000 ≤ a.toNat → s.mem a = fs.mem a) ∧
    s.f0.entries = Xwords.drop i ∧ s.f1.entries = Ywords.drop i ∧ s.f2.entries = [] ∧ s.f3 = fs.f3
  have hPStep : ∀ i < 8, ∀ s, PInv i s → ∃ s',
    Core1Pure cid popXyStepPcs s s' ∧ PInv (i + 1) s' := by
    intro i hi s ⟨hpcI, hspI, hx10I, hx9I, hXm, hYm, hFm, hf0I, hf1I, hf2I, hf3I⟩
    have hpc0 : s.pc = 0x000006d0#32 := by simpa [hi] using hpcI
    have hXd : Xwords.drop i = Xwords.getD i 0#32 :: Xwords.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hYd : Ywords.drop i = Ywords.getD i 0#32 :: Ywords.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hI0 : (w32 (984 + i) + 0#32).extractLsb' 2 10 = a10 (984 + i) := by
      rw [extractWordIdx_add (984 + i) 0 (by omega), Nat.add_zero]
    have hI32 : (w32 (984 + i) + 0x20#32).extractLsb' 2 10 = a10 (992 + i) := by
      rw [extractWordIdx_add (984 + i) 8 (by omega), show 984 + i + 8 = 992 + i by omega]
    have ⟨t1, hB5, ht1pc, ht1R, ht1m, ht1f⟩ :=
      tail_blk cid 5 (by decide) 0x6d0 6 0x6dc _ s rfl hpc0 (by
      simp only [opsReady, execOpPure, fastOpReady, core1_getR_setR_ite, getR_setFifo,
        getR_writeMem,
        getFifo_0, getFifo_1, f1_writeMem, f1_setR, f1_setFifo_0, BioFifo.readable, BioFifo.pop,
        hf0I, hf1I, hXd, hYd, hx10I, reduceCtorEq, ↓reduceIte]
      exact ⟨rfl, bv32_sw_ready (984 + i) 0 (core1_imageBytes_eq ▸ by omega) (by omega) rfl,
        rfl, bv32_sw_ready (984 + i) 32 (core1_imageBytes_eq ▸ by omega) (by omega) rfl, trivial,
          trivial, trivial⟩)
    have ⟨s', hBr, hs'⟩ :=
      tail_step cid 8 (by decide) 0x6dc (.bne .x9 .x0 0xfffffff4#32) 2 t1 rfl rfl ht1pc trivial
    have ht1x9 : t1.getR .x9 = BitVec.ofNat 32 (8 - (i + 1)) := by
      rw [ht1R]
      fstep
      rw [hx9I, show 8 - (i + 1) = 8 - i - 1 by omega]
      exact bv32_dec_ofNat 8 i hi (by decide)
    have hs'm : ∀ a : BitVec 10, s'.mem a =
        if a = a10 (992 + i) then Ywords.getD i 0#32
        else if a = a10 (984 + i) then Xwords.getD i 0#32 else s.mem a := fun a => by
      rw [hs', execFastOp_mem_of_noMem _ _ _ _ _ rfl, ht1m]
      fstep
      rw [hx10I, hI0, hI32, core1_mem_writeMem_ite]
      simp only [mem_setR, mem_setFifo, core1_mem_writeMem_ite, BioFifo.pop, hf0I, hf1I, hXd, hYd]
    have hs'f : FifosEq s' t1 := hs'.symm ▸ execFastOp_fifos_of_noFifo cid {} _ 2 t1 rfl
    refine ⟨s', hB5.trans hBr, ?_,
      by rw [hs', execFastOp_getR_of_ne _ _ _ _ _ _ rfl, ht1R,
        execOpsPure_getR_of_noWrite _ s _ rfl, hspI],
      by
        rw [hs', execFastOp_getR_of_ne _ _ _ _ _ _ rfl, ht1R]
        fstep
        rw [hx10I, show 984 + (i + 1) = (984 + i) + 1 by omega]
        exact bv32_ptr_add (984 + i) 1 (by omega),
      by rw [hs', execFastOp_getR_of_ne _ _ _ _ _ _ rfl, ht1x9],
      fun j hj => by
        rw [hs'm,
          ite_eq_right_of_eq_false _ _ (eq_false (bv10_ne (by omega) (by omega) (by omega)))]
        by_cases hji : j = i
        · subst hji
          simp only [↓reduceIte]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (bv10_ne (by omega) (by omega) (by omega)))]
          exact hXm j (by omega),
      fun j hj => by
        rw [hs'm]
        by_cases hji : j = i
        · subst hji
          simp only [↓reduceIte]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (bv10_ne (by omega) (by omega) (by omega))),
            ite_eq_right_of_eq_false _ _ (eq_false (bv10_ne (by omega) (by omega) (by omega)))]
          exact hYm j (by omega),
      fun a ha => by
        have hne (k : Nat) (hk : 984 ≤ k ∧ k < 1000) : a ≠ a10 k := fun h => by
          rw [h, a10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha
          omega
        rw [hs'm, ite_eq_right_of_eq_false _ _ (eq_false (hne _ ⟨by omega, by omega⟩)),
          ite_eq_right_of_eq_false _ _ (eq_false (hne _ ⟨by omega, by omega⟩))]
        exact hFm a ha,
      by
        rw [hs'f.1, ht1f.1]
        fstep
        simp only [BioFifo.pop, hf0I, hXd],
      by
        rw [hs'f.2.1, ht1f.2.1]
        fstep
        simp only [BioFifo.pop, hf1I, hYd],
      by
        rw [hs'f.2.2.1, ht1f.2.2.1]
        fstep
        exact hf2I,
      by
        rw [hs'f.2.2.2, ht1f.2.2.2]
        fstep
        exact hf3I⟩
    rw [hs']
    dsimp only [execFastOp]
    rw [ht1x9, core1_getR_x0, ht1pc]
    by_cases hlt : i + 1 < 8
    · have hne : (BitVec.ofNat 32 (8 - (i + 1)) != 0#32) = true :=
        bne_iff_ne.mpr (bv32_ofNat_ne_zero (8 - (i + 1)) (by omega) (by omega))
      simp only [hlt, hne, ↓reduceIte]
      decide
    · rw [show 8 - (i + 1) = 0 by omega]
      simp only [hlt, ↓reduceIte]
      decide
  have hPLoop : ∀ k ≤ 8, ∃ s',
      Core1Pure cid (List.replicate k popXyStepPcs).flatten s0 s' ∧ PInv k s' := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨s0, Core1Pure.refl cid s0, hs0pc,
        by
          rw [hs0R]
          fstep
          exact hsp,
        by
          rw [hs0R]
          fstep
          exact hsp,
        by
          rw [hs0R]
          fstep,
        fun _ h => absurd h (by omega), fun _ h => absurd h (by omega),
        fun a _ => by rw [hs0m, execOpsPure_mem_of_noMem _ fs rfl],
        by
          rw [hs0f.1]
          fstep
          exact hf0,
        by
          rw [hs0f.2.1]
          fstep
          exact hf1,
        by
          rw [hs0f.2.2.1]
          fstep
          exact hf2,
        by
          rw [hs0f.2.2.2]
          fstep⟩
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
  have hSliceEq : ∀ (ws : List (BitVec 32)) (b : Nat), ws.length = 8 →
      (∀ j < 8, s1.mem (a10 (b + j)) = ws.getD j 0#32) → memVal8 s1 b = limbs32Val ws := by
    intro ws b hL hm
    unfold memVal8
    apply congrArg limbs32Val
    have h0 := hm 0 (by decide)
    rw [Nat.add_zero] at h0
    simp only [memSlice8, h0, hm 1 (by decide), hm 2 (by decide), hm 3 (by decide),
      hm 4 (by decide), hm 5 (by decide), hm 6 (by decide), hm 7 (by decide)]
    rcases ws with _ |
      ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at hL
    rfl
  exact ⟨s1, hB4.trans hPop, by simpa using h1pc, h1sp,
    hSliceEq Xwords 984 hXlen h1Xm, hSliceEq Ywords 992 hYlen h1Ym, h1Fm,
    by rw [h1f0, List.drop_eq_nil_iff.mpr (by omega)],
    by rw [h1f1, List.drop_eq_nil_iff.mpr (by omega)], h1f2, h1f3⟩

private theorem core1_encode_pre_clk_spec (cid : CoreId) (fs : FastState)
    (Xwords Ywords : List (BitVec 32)) (z : Nat) (Tghost : Nat) (r : List (BitVec 32))
    (hXlen : Xwords.length = 8) (hYlen : Ywords.length = 8)
    (hpc : fs.pc = 0x000006cc#32) (hsp : fs.getR .x2 = w32 984)
    (hZinv : memVal8 fs 1016 % p25519 = LeanQbe.T.Examples.Crypto.X25519.feInvChain z)
    (hPV : (ExtPoint.mk (limbs32Val Xwords % p25519) (limbs32Val Ywords % p25519) z Tghost).Valid)
    (hPEq : (ExtPoint.mk (limbs32Val Xwords % p25519) (limbs32Val Ywords % p25519) z Tghost).Equiv
      (edScalarmultBase (limbs32Val r)))
    (him : Core1ImemOk fs)
    (hf0 : fs.f0.entries = Xwords) (hf1 : fs.f1.entries = Ywords) (hf2 : fs.f2.entries = []) :
    ∃ fs', Core1Pure cid core1EncodePreClkPcs fs fs' ∧
      fs'.pc = 0x000006f8#32 ∧ fs'.getR .x2 = w32 984 ∧
      words32ToBytes (memSlice8 fs' 992) = edScalarmultBaseSpec (words32ToBytes r) ∧
      Core1ImemOk fs' ∧ fs'.f0.entries = [] ∧ fs'.f1.entries = [] ∧
      fs'.f2.entries = [] ∧ fs'.f3 = fs.f3 := by
  have ⟨s1, hPopXY, h1pc, h1sp, h1Xval, h1Yval, h1Fm, h1f0, h1f1, h1f2, h1f3⟩ :=
    core1_pop_xy_spec cid fs Xwords Ywords hXlen hYlen hpc hsp hf0 hf1 hf2
  have h1Zinv : memVal8 s1 1016 = memVal8 fs 1016 := memVal8_frame (by decide) (by decide) h1Fm
  -- `0x6de..0x6e2`: `fe_mul_ip` (`X := X * Z⁻¹`)
  have ⟨s2, hB6, hs2pc, hs2R, hs2m0, hs2f0⟩ :=
    tail_blk cid 6 (by decide) 0x6de 2 0x6e2 _ s1 rfl h1pc
    (opsReady_of_alu _ _ _ rfl)
  have ⟨s2j, hJmulX, hs2jpc, hs2jra, hs2jR, hs2jm0, hs2jf0⟩ :=
    tail_jal cid 9 (by decide) 0x6e2 0xfffffa08#32 0x000000ea#32 0x000006e4#32 s2 rfl hs2pc
      (by decide) (by decide)
  have hs2jm : s2j.mem = s1.mem := hs2jm0.trans (hs2m0.trans (execOpsPure_mem_of_noMem _ s1 rfl))
  have hs2jf : FifosEq s2j s1 := hs2jf0.trans (hs2f0.trans (execOpsPure_fifos_of_noFifo _ s1 rfl))
  have hs2jsp : s2j.getR .x2 = w32 984 := by
    rw [hs2jR .x2 (by decide), hs2R]
    fstep
    exact h1sp
  have ⟨s3, hMulX, h3pc, h3v, h3fm, h3sp, _, _, h3f0, h3f1, h3f2, h3f3⟩ :=
    core1_fe_mul_ip_spec cid s2j 984 984 1016 0x000006e4#32 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inl (by decide)) hs2jpc hs2jsp
      (by
        rw [hs2jR .x10 (by decide), hs2R]
        fstep
        exact h1sp)
      (by
        rw [hs2jR .x12 (by decide), hs2R]
        fstep
        rw [h1sp, bv32_sp984_128])
      hs2jra (by decide) (by rw [hs2jf.2.2.1, h1f2])
  have h3sp' : s3.getR .x2 = w32 984 := h3sp.trans hs2jsp
  have h3f : F013Eq s3 s1 := F013Eq.trans ⟨h3f0, h3f1, h3f3⟩ hs2jf.f013
  -- `0x6e4..0x6e6`: `fe_freeze` (`X`)
  have ⟨s3a, hA3, hs3a⟩ :=
    tail_step cid 10 (by decide) 0x6e4 (.add .x10 .x0 .x2) 2 s3 rfl rfl h3pc trivial
  have hs3apc : s3a.pc = 0x000006e6#32 := by
    rw [hs3a]
    dsimp only [execFastOp]
    rw [h3pc]
    decide
  have ⟨s3b, hJfrzX, hs3bpc, hs3bra, hs3bR, hs3bm0, hs3bf0⟩ :=
    tail_jal cid 11 (by decide) 0x6e6 0x24#32 0x0000070a#32 0x000006e8#32 s3a rfl hs3apc
      (by decide) (by decide)
  have hs3bm : s3b.mem = s3.mem := hs3bm0.trans (hs3a.symm ▸ execFastOp_mem_of_noMem _ _ _ _ _ rfl)
  have hs3bf : FifosEq s3b s3 :=
    hs3bf0.trans (hs3a.symm ▸ execFastOp_fifos_of_noFifo cid {} _ 2 s3 rfl)
  have hs3bsp : s3b.getR .x2 = w32 984 := by
    rw [hs3bR .x2 (by decide), hs3a]
    fstep
    exact h3sp'
  have ⟨s4, hFrzX, h4pc, h4xVal, _, h4a0, h4f2, h4fm, h4sp, _, _, h4f0, h4f1, h4f3⟩ :=
    core1_fe_freeze_spec cid s3b 984 0x000006e8#32 (by decide) (by decide) hs3bpc
      (by
        rw [hs3bR .x10 (by decide), hs3a]
        fstep
        exact h3sp')
      (by rw [hs3bf.2.2.1, h3f2]) hs3bra (by decide)
  have h4sp' : s4.getR .x2 = w32 984 := h4sp.trans hs3bsp
  have h4f : F013Eq s4 s1 := (F013Eq.trans ⟨h4f0, h4f1, h4f3⟩ hs3bf.f013).trans h3f
  -- `0x6e8..0x6ea`: `fe_mul_ip` (`Y := Y * Z⁻¹`)
  have ⟨s4a, hA4, hs4a⟩ :=
    tail_step cid 12 (by decide) 0x6e8 (.addi .x12 .x2 0x80#32) 2 s4 rfl rfl h4pc trivial
  have hs4apc : s4a.pc = 0x000006ea#32 := by
    rw [hs4a]
    dsimp only [execFastOp]
    rw [h4pc]
    decide
  have ⟨s4b, hJmulY, hs4bpc, hs4bra, hs4bR, hs4bm0, hs4bf0⟩ :=
    tail_jal cid 13 (by decide) 0x6ea 0xfffffa00#32 0x000000ea#32 0x000006ec#32 s4a rfl hs4apc
      (by decide) (by decide)
  have hs4bm : s4b.mem = s4.mem := hs4bm0.trans (hs4a.symm ▸ execFastOp_mem_of_noMem _ _ _ _ _ rfl)
  have hs4bf : FifosEq s4b s4 :=
    hs4bf0.trans (hs4a.symm ▸ execFastOp_fifos_of_noFifo cid {} _ 2 s4 rfl)
  have hs4bsp : s4b.getR .x2 = w32 984 := by
    rw [hs4bR .x2 (by decide), hs4a]
    fstep
    exact h4sp'
  have hs4ba0 : s4b.getR .x10 = w32 992 := by
    rw [hs4bR .x10 (by decide), hs4a]
    fstep
    exact h4a0
  have ⟨s5, hMulY, h5pc, h5v, h5fm, h5sp, _, h5a0, h5f0, h5f1, h5f2, h5f3⟩ :=
    core1_fe_mul_ip_spec cid s4b 984 992 1016 0x000006ec#32 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inl (by decide)) hs4bpc hs4bsp hs4ba0
      (by
        rw [hs4bR .x12 (by decide), hs4a]
        fstep
        rw [h4sp', bv32_sp984_128])
      hs4bra (by decide) (by rw [hs4bf.2.2.1, h4f2])
  have h5f : F013Eq s5 s1 := (F013Eq.trans ⟨h5f0, h5f1, h5f3⟩ hs4bf.f013).trans h4f
  -- `0x6ec`: `fe_freeze` (`Y`) + `0x6ee..0x6f8`: pack sign bit
  have ⟨s5b, hJfrzY, hs5bpc, hs5bra, hs5bR, hs5bm, hs5bf⟩ :=
    tail_jal cid 14 (by decide) 0x6ec 0x1e#32 0x0000070a#32 0x000006ee#32 s5 rfl h5pc
      (by decide) (by decide)
  have ⟨s6, hFrzY, h6pc, h6yVal, h6yLt, _, h6f2, h6fm, h6sp, _, _, h6f0, h6f1, h6f3⟩ :=
    core1_fe_freeze_spec cid s5b 992 0x000006ee#32 (by decide) (by decide) hs5bpc
      ((hs5bR .x10 (by decide)).trans (h5a0.trans hs4ba0)) (by rw [hs5bf.2.2.1, h5f2]) hs5bra
        (by decide)
  have h6sp' : s6.getR .x2 = w32 984 :=
    h6sp.trans ((hs5bR .x2 (by decide)).trans (h5sp.trans hs4bsp))
  have h6f : F013Eq s6 s1 := (F013Eq.trans ⟨h6f0, h6f1, h6f3⟩ hs5bf.f013).trans h5f
  have ⟨fs', hB7, h'pc, h'R, h'm0, h'f0⟩ :=
    tail_blk cid 7 (by decide) 0x6ee 5 0x6f8 _ s6 rfl h6pc (by
    simp only [opsReady, execOpPure, fastOpReady, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte,
      h6sp']
    exact ⟨bv32_lw_ready 984 0 (by decide) rfl, trivial, bv32_lw_ready 984 60 (by decide) rfl,
      trivial, bv32_sw_ready 984 60 (core1_imageBytes_eq ▸ by decide) (by decide) rfl, trivial⟩)
  have h'm : ∀ a : BitVec 10, fs'.mem a =
      if a = a10 999 then s6.mem (a10 999) ||| (s6.mem (a10 984) <<< 31) else s6.mem a :=
        fun a => by
    rw [h'm0]
    fstep
    rw [h6sp', extractWordIdx_add 984 0 (by decide), extractWordIdx_add 984 15 (by decide),
      core1_mem_writeMem_ite]
    simp only [mem_setR]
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
        [s6.mem (a10 999) ||| (s6.mem (a10 984) <<< 31)] := by
      simp only [memSlice8, h'm, a10, show (992#10 : BitVec 10) ≠ 999#10 by decide,
        show (993#10 : BitVec 10) ≠ 999#10 by decide, show (994#10 : BitVec 10) ≠ 999#10 by decide,
        show (995#10 : BitVec 10) ≠ 999#10 by decide, show (996#10 : BitVec 10) ≠ 999#10 by decide,
        show (997#10 : BitVec 10) ≠ 999#10 by decide, show (998#10 : BitVec 10) ≠ 999#10 by decide,
        ↓reduceIte, List.take, List.cons_append, List.nil_append]
    have hX0mod : (s6.mem (a10 984)).toNat % 2 = memVal8 s6 984 % 2 := by
      simp only [memVal8, memSlice8, limbs32Val, a10]
      rw [show (2 ^ 32 : Nat) = 2 * 2 ^ 31 by decide, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    rw [← hX0mod, memVal8, hSl']
    exact bv32_pack_sign_val (memVal8 s6 992) (s6.mem (a10 984)) (memSlice8 s6 992) h6yLt rfl rfl
  have hBytesEq : words32ToBytes (memSlice8 fs' 992) = edScalarmultBaseSpec (words32ToBytes r) := by
    rw [words32ToBytes_eq_natToLEBytes (memSlice8 fs' 992) rfl,
      show limbs32Val (memSlice8 fs' 992) = memVal8 fs' 992 from rfl, hPackVal]
    unfold edScalarmultBaseSpec
    rw [leBytesToNat_words32ToBytes]
    exact edPointEncode_from_inv _ _ _ _ hPV (edScalarmult_valid edPointBase_valid _) hPEq hxEq hyEq
  have h'f : FifosEq fs' s6 := h'f0.trans (execOpsPure_fifos_of_noFifo _ s6 rfl)
  refine ⟨fs', by simpa only [core1EncodePreClkPcs, popXyStepPcs, List.append_assoc,
      List.cons_append, List.nil_append] using
      (((((((((((hPopXY.trans hB6).trans hJmulX).trans hMulX).trans hA3).trans hJfrzX).trans
        hFrzX).trans hA4).trans hJmulY).trans hMulY).trans hJfrzY).trans hFrzY).trans hB7,
    h'pc, by rw [h'R, execOpsPure_getR_of_noWrite _ s6 _ rfl, h6sp'], hBytesEq,
    fun w hw => by
      have hwlt : (BitVec.ofNat 10 w).toNat = w := by
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : w < 1024)]
      rw [h'm, ite_eq_right_of_eq_false _ _ (eq_false (bv10_ne (by omega) (by decide) (by omega))),
        h6fm _ (Or.inl (by omega)), hs5bm, h5fm _ (Or.inl (by omega)) (Or.inl (by omega)),
        hs4bm, h4fm _ (Or.inl (by omega)), hs3bm, h3fm _ (Or.inl (by omega)) (Or.inl (by omega)),
        hs2jm, h1Fm _ (Or.inl (by omega))]
      exact him w hw,
    by rw [h'f.1, h6f.1, h1f0], by rw [h'f.2.1, h6f.2.1, h1f1],
    by rw [h'f.2.2.1, h6f2], by rw [h'f.2.2.2, h6f.2.2, h1f3]⟩

private theorem push8_x18_keep_x13 (cid : CoreId) (fs : FastState) (baseW : Nat) (retPc : BitVec 32)
    (hpc : fs.pc = 0x000000da#32) (ha0 : fs.getR .x10 = w32 baseW)
    (hra : fs.getR .x1 = retPc) (hretAl : retPc &&& ~~~1#32 = retPc)
    (hb : baseW + 8 ≤ 1024) (hf2 : fs.f2.entries = []) :
    ∃ fs', Core1Pure cid push8Pcs fs fs' ∧ fs'.pc = retPc ∧
      fs'.f2.entries = memSlice8 fs baseW ∧ fs'.getR .x13 = fs.getR .x13 ∧
      F013Eq fs' fs ∧ fs'.mem = fs.mem := by
  have h1 := core1_util_ctrl cid 8 (by decide) 0xda (.addi .x9 .x0 8#32) 2 rfl fs rfl hpc trivial
  obtain ⟨fs1, hfs1⟩ : ∃ x, x = execFastOp cid {} (.addi .x9 .x0 8#32) 2 fs := ⟨_, rfl⟩
  rw [← hfs1] at h1
  let Inv : Nat → FastState → Prop := fun i s =>
    s.pc = BitVec.ofNat 32 (if i = 8 then 0xe6 else 0xdc) ∧
    s.getR .x10 = w32 (baseW + i) ∧ s.getR .x9 = BitVec.ofNat 32 (8 - i) ∧
    s.f2.entries = (List.range i).map (fun k => fs.mem (a10 (baseW + k))) ∧
    s.getR .x1 = fs.getR .x1 ∧ s.getR .x13 = fs.getR .x13 ∧ F013Eq s fs ∧ s.mem = fs.mem
  have hStep : ∀ i s, i < 8 → Inv i s →
      ∃ s', Core1Pure cid (fastBlockPcs core1Push8BodyBlk ++ [0x000000e4#32]) s s' ∧
        Inv (i + 1) s' := by
    intro i s hi ⟨hspc, hs10, hs9, hsf2, hs1, hs13, hsf, hsm⟩
    have hwr : s.f2.writable = true :=
      bioFifo_writable_of_lt (by
          rw [hsf2, List.length_map, List.length_range]
          omega)
    have hB := core1_util_straight cid 0 (by decide) 0xdc 4 0xe4
      [.lw .x14 .x10 0#32, .fifoPush 2 .x14, .addi .x10 .x10 4#32, .addi .x9 .x9 0xffffffff#32]
      rfl s (by simpa [show i ≠ 8 by omega] using hspc) (by
        dsimp only [opsReady, execOpPure, fastOpReady]
        exact ⟨hs10 ▸ bv32_lw_ready (baseW + i) 0 (by omega) rfl, by
            rw [getFifo_2, f2_setR]
            exact hwr,
          trivial, trivial, trivial⟩)
    obtain ⟨sm, hsm_eq⟩ : ∃ x, x = execOpsPure
        [.lw .x14 .x10 0#32, .fifoPush 2 .x14, .addi .x10 .x10 4#32, .addi .x9 .x9 0xffffffff#32]
          s :=
      ⟨_, rfl⟩
    rw [← hsm_eq] at hB
    have hsm9 : sm.getR .x9 = BitVec.ofNat 32 (8 - (i + 1)) := by
      rw [hsm_eq]
      fstep
      rw [hs9, show 8 - (i + 1) = 8 - i - 1 by omega]
      exact bv32_dec_ofNat 8 i hi (by decide)
    have hBr := core1_util_ctrl cid 9 (by decide) 0xe4 (.bne .x9 .x0 0xfffffff8#32) 2 rfl
      { sm with pc := 0x000000e4#32 } rfl rfl trivial
    rw [execFastOp_bne_countdown cid .x9 0xfffffff8#32 0xe4 0xe6 0xdc 8 i 2 sm hsm9 hi (by decide)
      (by decide) (by decide)] at hBr
    refine ⟨_, hB.trans hBr, rfl,
      by
        rw [getR_with_pc, hsm_eq]
        fstep
        rw [hs10, show baseW + (i + 1) = (baseW + i) + 1 by omega]
        exact bv32_ptr_add (baseW + i) 1 (by omega),
      by rw [getR_with_pc, hsm9],
      by
        rw [f2_with_pc, hsm_eq]
        fstep
        rw [hs10, extractWordIdx_add (baseW + i) 0 (by omega), Nat.add_zero, hsm,
          bioFifo_push_entries_ed hwr, hsf2, List.range_succ, List.map_append, List.map_cons,
            List.map_nil],
      by rw [getR_with_pc, hsm_eq, execOpsPure_getR_of_noWrite _ s _ rfl, hs1],
      by rw [getR_with_pc, hsm_eq, execOpsPure_getR_of_noWrite _ s _ rfl, hs13],
      (F013Eq.of_with_pc ..).trans
        ((hsm_eq.symm ▸ execOpsPure_f013_of_noFifo013 _ s rfl).trans hsf),
      by rw [mem_with_pc, hsm_eq, execOpsPure_mem_of_noMem _ s rfl, hsm]⟩
  have ⟨s8, hL8, h8pc, _, _, h8f2, h8x1, h8x13, h8f, h8m⟩ :=
    core1_range_loop cid _ Inv 8 fs1
      ⟨by
          rw [hfs1]
          dsimp only [execFastOp]
          rw [hpc]
          decide,
       by
         rw [hfs1]
         fstep
         exact ha0,
       by
         rw [hfs1]
         fstep,
       by
         rw [hfs1]
         fstep
         exact hf2,
       by
         rw [hfs1]
         fstep,
       by
         rw [hfs1]
         fstep,
       (hfs1.symm ▸ execFastOp_f013_of_noFifo013 cid {} _ 2 fs rfl),
       by rw [hfs1, execFastOp_mem_of_noMem _ _ _ _ _ rfl]⟩ hStep
  have hRet := core1_util_ctrl cid 10 (by decide) 0xe6 (.jalr .x0 .x1 0#32) 2 rfl s8 rfl
    (by simpa using h8pc) trivial
  rw [execFastOp_jalr_ret cid 2 s8 retPc (h8x1.trans hra) hretAl] at hRet
  exact ⟨{ s8 with pc := retPc }, (h1.trans hL8).trans hRet, rfl,
    by
      rw [f2_with_pc, h8f2]
      rfl,
    by rw [getR_with_pc, h8x13],
    h8f,
    h8m⟩

private theorem core1_encode_post_clk_spec (cid : CoreId) (fs : FastState)
    (eEnd : BioCoreEnv) (envPost : List BioCoreEnv) (cStart : BitVec 30)
    (hLen : envPost.length = core1EncodePostClkPcs.length)
    (hpc : fs.pc = 0x000006f8#32) (hsp : fs.getR .x2 = w32 984)
    (hf2 : fs.f2.entries = []) (hf3 : fs.f3.entries = [BitVec.ofNat 2 cid.val ++ cStart]) :
    ∃ fs', Core1Exec cid ([0x000006f8#32] ++ core1EncodePostClkPcs) fs fs' (eEnd :: envPost) ∧
      fs'.pc = 0x00000708#32 ∧ fs'.mem = fs.mem ∧ fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧
      fs'.f2.entries = memSlice8 fs 992 ∧
      fs'.f3.entries = [(0#2 : BitVec 2) ++ (eEnd.clkCount - cStart)] := by
  have hClk := Core1Exec.of_step cid 0x6f8 (.readClk .x13) 2 eEnd fs
    (cert_tail_ctrl 15 (by decide) (0x6f8, .readClk .x13, 2) rfl) hpc trivial
  obtain ⟨s1, hs1⟩ : ∃ x, x = execFastOp cid eEnd (.readClk .x13) 2 fs := ⟨_, rfl⟩
  rw [← hs1] at hClk
  have hs1pc : s1.pc = 0x000006fa#32 := by
    rw [hs1]
    dsimp only [execFastOp]
    rw [hpc]
    decide
  have hs1f : FifosEq s1 fs := hs1.symm ▸ execFastOp_fifos_of_noFifo cid eEnd _ 2 fs rfl
  have hs1m : s1.mem = fs.mem := hs1.symm ▸ execFastOp_mem_of_noMem cid eEnd _ 2 fs rfl
  have hs1x13 : s1.getR .x13 = BitVec.ofNat 2 cid.val ++ eEnd.clkCount := by
    rw [hs1]
    fstep
  have hs1x2 : s1.getR .x2 = w32 984 := by
    rw [hs1]
    fstep
    exact hsp
  have ⟨s2, hB8, hs2pc, hs2R, hs2m0, hs2f0⟩ :=
    tail_blk cid 8 (by decide) 0x6fa 5 0x704 _ s1 rfl hs1pc
    (by simp only [opsReady, fastOpReady, getFifo_3, BioFifo.readable, hs1f.2.2.2, hf3]
        exact ⟨rfl, trivial, trivial, trivial, trivial, trivial⟩)
  have ⟨s3, hJp8, hs3pc, hs3ra, hs3R, hs3m0, hs3f0⟩ :=
    tail_jal cid 16 (by decide) 0x704 0xfffff9d6#32 0x000000da#32 0x00000706#32 s2 rfl hs2pc
      (by decide) (by decide)
  have hs3m : s3.mem = fs.mem :=
    hs3m0.trans (hs2m0.trans ((execOpsPure_mem_of_noMem _ s1 rfl).trans hs1m))
  have hs3x13 : s3.getR .x13 = (0#2 : BitVec 2) ++ (eEnd.clkCount - cStart) := by
    rw [hs3R .x13 (by decide), hs2R]
    fstep
    simp only [hs1x13, hs1f.2.2.2, BioFifo.pop, hf3, bv32_mask30_sub]
  have hs3f3 : s3.f3.entries = [] := by
    rw [hs3f0.2.2.2, hs2f0.2.2.2]
    fstep
    simp only [hs1f.2.2.2, BioFifo.pop, hf3]
  have ⟨s4, hPush8, h4pc, h4f2, h4x13, h4f, h4m⟩ :=
    push8_x18_keep_x13 cid s3 992 0x00000706#32 hs3pc
      (by
        rw [hs3R .x10 (by decide), hs2R]
        fstep
        rw [hs1x2, bv32_sp984_32])
      hs3ra (by decide) (by decide) (by
          rw [hs3f0.2.2.1, hs2f0.2.2.1]
          fstep
          rw [hs1f.2.2.1, hf2])
  have ⟨fs', hPushClk, hfs'⟩ := tail_step cid 17 (by decide) 0x706 (.fifoPush 3 .x13) 2 s4 rfl rfl
    h4pc (by
        simp only [fastOpReady, getFifo_3, h4f.2.2]
        exact bioFifo_writable_of_lt (by
            rw [hs3f3]
            decide))
  have hPurePost : Core1Pure cid core1EncodePostClkPcs s1 fs' := by
    simpa only [core1EncodePostClkPcs, List.append_assoc] using
      ((hB8.trans hJp8).trans hPush8).trans hPushClk
  refine ⟨fs', hClk.trans (hPurePost envPost hLen),
    by
      rw [hfs']
      dsimp only [execFastOp]
      rw [h4pc]
      decide,
    by rw [hfs', execFastOp_mem_of_noMem _ _ _ _ _ rfl, h4m, hs3m],
    by
      rw [hfs']
      fstep
      rw [h4f.1, hs3f0.1, hs2f0.1]
      fstep
      exact hs1f.1,
    by
      rw [hfs']
      fstep
      rw [h4f.2.1, hs3f0.2.1, hs2f0.2.1]
      fstep
      exact hs1f.2.1,
    by
      rw [hfs']
      fstep
      rw [h4f2]
      simp only [memSlice8, hs3m],
    by
      rw [hfs']
      fstep
      rw [h4f.2.2, bioFifo_push_entries_ed (bioFifo_writable_of_lt (hs3f3.symm ▸ by decide)),
        hs3f3, h4x13, hs3x13]
      rfl⟩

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
    rw [hnBody, hnPost]
    exact core1_pretrap_len_eq
  obtain ⟨eStart, heStart⟩ : ∃ xs, xs = envs.take 5 := ⟨_, rfl⟩
  obtain ⟨eMid, heMid⟩ : ∃ xs, xs = (envs.drop 5).take nBody := ⟨_, rfl⟩
  obtain ⟨eTail, heTail⟩ : ∃ xs, xs = envs.drop (5 + nBody) := ⟨_, rfl⟩
  have hSplit : envs = (eStart ++ eMid) ++ eTail := by
    rw [heStart, heMid, heTail]
    have h1 := (List.take_append_drop 5 envs).symm
    have h2 := (List.take_append_drop nBody (envs.drop 5)).symm
    rw [List.drop_drop, Nat.add_comm] at h2
    rw [List.append_assoc, show 5 + nBody = nBody + 5 by omega, ← h2, ← h1]
  have hStartL : eStart.length = 5 := by
    rw [heStart, List.length_take]
    omega
  have hMidL : eMid.length = core1BodyPcs.length := by
    rw [heMid, List.length_take, List.length_drop, ← hnBody]
    omega
  have hTailL : eTail.length = 1 + nPost := by
    rw [heTail, List.length_drop]
    omega
  rcases hT : eTail with _ | ⟨eEnd, envPost⟩
  · simp only [hT, List.length_nil] at hTailL
    omega
  have hPostL : envPost.length = core1EncodePostClkPcs.length := by
    rw [← hnPost]
    simp only [hT, List.length_cons] at hTailL
    omega
  -- 1. Prologue (`0x000..0x4ee`)
  have ⟨s1, h1, h1pc, h1sp, h1x13, h1m, h1f0, h1f1, h1f2, h1f3⟩ :=
    core1_start_spec cid fs₀ eStart r hStartL hrL hpc hf0 (hf3.symm ▸ by decide)
  have h1im : Core1ImemOk s1 := fun w hw => h1m.symm ▸ him w hw
  have h1f3' : s1.f3.entries = [BitVec.ofNat 2 cid.val ++ (eStart.getD 4 {}).clkCount] := by
    rw [h1f3, hf3]
    rfl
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
    have hlt : (BitVec.ofNat 10 w).toNat < 972 := by
      simp only [BitVec.toNat_ofNat]
      omega
    rw [h4Low _ hlt, h3Low _ hlt]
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
      rw [← heTail, hT]
      rfl
    rw [← hnBody, List.getD_eq_getElem?_getD, ← h1, h2]
    rfl
  exact ⟨fs', hExec, h'pc, by rw [h'f0, h5f0], by rw [h'f1, h5f1], h'f2 ▸ rfl, h'f2 ▸ h5Bytes,
    by rw [h'f3, hClkStart, hClkEnd], fun w hw => h'm.symm ▸ h5im w hw⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
