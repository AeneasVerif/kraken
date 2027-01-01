/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.SubrFeCneg
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# FIFO0-Backed P-256 Field Subroutines (`fe_add`, `fe_freeze`, Shared 8-Pop Helper)

Exact `XyzzExec` machine-code proofs for:
1. **`xyzz_pop8_fifo0_to_regs`**: generic 8-step FIFO0 (`x16`) drain into
   `(s0, s1, gp, tp, x26, x27, a1, a2)`, shared by BOTH `fe_add` (`0x5aa..0x5ba`) and
   `fe_mul` (`.Le14_done`, `0x566..0x576`).
2. **`fe_add`** (`0x57c..0x5bc` → `.Llazy_fold_add_reg` `0x17c..0x1d8`, 137 steps):
   computes `feLazyAdd (evalStack8 st src1) (evalStack8 st src2) < 2^256`, alias-safe,
   preserving FIFO0 empty and FIFO1/2/3 untouched.
3. **`fe_freeze`** (`0x6d0..0x724`, 208 steps):
   computes `evalStack8 st src % p256 < p256`, alias-safe whenever `dst ≤ src ∨ src + 8 ≤ dst`
   (covering both in-place `dst = src` and `fe_freeze(sp+52, sp+64)` in Phase 2 setup!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Shared 8-Step FIFO0 (`x16`) Drain into `(s0, s1, gp, tp, x26, x27, a1, a2)` -/

private theorem seq_exec {c₀ c₁ c₂ : BioCoreState} {sh₀ sh₁ sh₂ : BioSharedState}
    {ops₁ ops₂ : List BioIoOp} {pcs₁ pcs₂ : List (BitVec 32)} {n₁ n₂ : Nat}
    (h1 : ∀ clks : List (BitVec 30), clks.length = n₁ → XyzzExec c₀ sh₀ clks c₁ sh₁ ops₁ pcs₁)
    (h2 : ∀ clks : List (BitVec 30), clks.length = n₂ → XyzzExec c₁ sh₁ clks c₂ sh₂ ops₂ pcs₂) :
    ∀ clks : List (BitVec 30), clks.length = n₁ + n₂ →
      XyzzExec c₀ sh₀ clks c₂ sh₂ (ops₁ ++ ops₂) (pcs₁ ++ pcs₂) := fun clks hlen => by
  rw [← List.take_append_drop n₁ clks]
  exact (h1 (clks.take n₁) (by simp [hlen])).trans (h2 (clks.drop n₁) (by simp [hlen]))

private theorem one_exec {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    {ops : List BioIoOp} {pcs : List (BitVec 32)}
    (h : ∀ clk : BitVec 30, XyzzExec c₀ sh₀ [clk] c₁ sh₁ ops pcs) :
    ∀ clks : List (BitVec 30), clks.length = 1 → XyzzExec c₀ sh₀ clks c₁ sh₁ ops pcs
  | [k], _ => h k

private theorem pure_ctrl_ok {pc : Nat} {ev : LeakEvent 32}
    (hp : checkPcsValidPureFast [pc] = true) (hpc : pc < 2 ^ 32)
    (hev : match ev with | .fetch _ _ => False | .store _ _ => False | _ => True) (sz : Nat := 2) :
    checkLeakValidPure [.fetch (BitVec.ofNat 32 pc) sz, ev] = true :=
  checkLeakValidPure_of_fetch_mem hp fun e he => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · simp [Nat.mod_eq_of_lt hpc]
    · cases e <;> first | exact hev | trivial

/-- Decrement a small `BitVec 32` counter via `addi rd, rd, -1`. -/
theorem bv_sub1_ofNat (n : Nat) (_hn : n + 1 < 2 ^ 32) :
    BitVec.ofNat 32 (n + 1) + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 n := by
  have hneg : (-1 : Int64).toBitVec.setWidth 32 = -1#32 := by decide
  rw [hneg, show BitVec.ofNat 32 (n + 1) = BitVec.ofNat 32 n + 1#32 from by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, Nat.add_mod]]
  rw [BitVec.add_assoc, show (1#32 : BitVec 32) + -1#32 = 0#32 from by decide, BitVec.add_zero]

/-- Exact 8-register pop target sequence shared by `fe_add` (`0x5aa`) and `fe_mul` (`0x566`). -/
noncomputable def pop8Regs : List Reg := [.x8, .x9, .x3, .x4, .x26, .x27, .x11, .x12]

/-- Single `c.mv rd, x16` (`ADD rd .x0 .x16`) step helper via `checkBioIoOp`. -/
theorem xyzz_step_mv_fifoPop {c : BioCoreState} {sh : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} {pc : Nat}
    {fid : FifoId} {rd : Reg} {v : BitVec 32} {rest : List (BitVec 32)}
    (hchk : checkBioIoOp pc 2 (.ADD rd .x0 (fifoReg fid)) = true)
    (hrd0 : rd ≠ .x0) (hrdSc : isRv32eScratchReg rd = true) (hnextLt : pc + 2 < 2780)
    (hrel : XyzzRel c sh regs st pc) (hent : (sh.fifos.get fid).entries = v :: rest) :
    let sh' := { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
    let c' := { writeScratchReg c rd v with pc := BitVec.ofNat 32 (pc + 2) }
    (∀ clk : BitVec 30, XyzzExec c sh [clk] c' sh' [.fifoPop fid v] [BitVec.ofNat 32 pc]) ∧
      XyzzRel c' sh' (regs.set rd v) st (pc + 2) ∧
      (sh'.fifos.get fid).entries = rest ∧
      (∀ f : FifoId, f ≠ fid → sh'.fifos.get f = sh.fifos.get f) := by
  obtain ⟨hv, d, hdec, hsz, hop, hwf⟩ := bioIoOp_of_check hchk
  have hpopR : ((sh.fifos.get fid).pop.2).entries = rest := by
    cases hf : sh.fifos.get fid with
    | mk es lr =>
      simp only [hf] at hent
      simp [BioFifo.pop, hent]
  have hx0 : regs.get .x0 + v = v := by simp [RegFile.get_x0]
  have h1 := xyzz_step_add_fifoPop (d := d) (fid := fid) (rd := rd) (rs1 := .x0) (v := v)
    (rest := rest) 0#30 hrel hv hdec hwf hop hrd0 hrdSc (by decide) hent
      (by rw [hsz]; exact hnextLt)
  rw [hsz, hx0] at h1
  refine ⟨fun clk => ?_, h1.2, by simp [Vec4.get_set_same, hpopR],
    fun f hf => by simp [Vec4.get_set_of_ne _ hf.symm]⟩
  have hclk := (xyzz_step_add_fifoPop (d := d) (fid := fid) (rd := rd) (rs1 := .x0) (v := v)
    (rest := rest) clk hrel hv hdec hwf hop hrd0 hrdSc (by decide) hent
    (by rw [hsz]; exact hnextLt)).1
  simpa [hsz, hx0] using hclk

/-- Single `c.mv x(16+fid), rs` (`ADD (fifoReg fid) .x0 rs`) step helper via `checkBioIoOp`. -/
theorem xyzz_step_mv_fifoPush {c : BioCoreState} {sh : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} {pc : Nat}
    {fid : FifoId} {rs : Reg}
    (hchk : checkBioIoOp pc 2 (.ADD (fifoReg fid) .x0 rs) = true)
    (hrsSc : isRv32eScratchReg rs = true) (hnextLt : pc + 2 < 2780)
    (hrel : XyzzRel c sh regs st pc) (hw : (sh.fifos.get fid).writable = true) :
    let v := regs.get rs
    let sh' := { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }
    let c' := { c with pc := BitVec.ofNat 32 (pc + 2) }
    (∀ clk : BitVec 30, XyzzExec c sh [clk] c' sh' [.fifoPush fid v] [BitVec.ofNat 32 pc]) ∧
      XyzzRel c' sh' regs st (pc + 2) ∧
      (sh'.fifos.get fid).entries = (sh.fifos.get fid).entries ++ [v] ∧
      (∀ f : FifoId, f ≠ fid → sh'.fifos.get f = sh.fifos.get f) := by
  obtain ⟨hv, d, hdec, hsz, hop, hwf⟩ := bioIoOp_of_check hchk
  have hpushE : ((sh.fifos.get fid).push (regs.get rs)).entries =
      (sh.fifos.get fid).entries ++ [regs.get rs] := by
    unfold BioFifo.push
    rw [ite_eq_left hw]
  have h1 := xyzz_step_fifoPush_add (d := d) (fid := fid) (rs := rs) 0#30 hrel hv hdec hwf hop
    hrsSc hw (by rw [hsz]; exact hnextLt)
  rw [hsz] at h1
  refine ⟨fun clk => ?_, h1.2, by simp [Vec4.get_set_same, hpushE],
    fun f hf => by simp [Vec4.get_set_of_ne _ hf.symm]⟩
  have hclk := (xyzz_step_fifoPush_add (d := d) (fid := fid) (rs := rs) clk hrel hv hdec hwf hop
    hrsSc hw (by rw [hsz]; exact hnextLt)).1
  simpa [hsz] using hclk

/-- Drain 8 words `[w0..w7]` from FIFO0 (`x16`) into `(s0, s1, gp, tp, x26, x27, a1, a2)` starting
at `pc0` (8 consecutive 2-byte `c.mv rd, x16` instructions). -/
theorem xyzz_pop8_fifo0_to_regs {c : BioCoreState} {sh : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} {pc0 : Nat}
    {w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32}
    (hfit : pc0 + 16 < 2780)
    (h0 : checkBioIoOp pc0 2 (.ADD .x8 .x0 .x16) = true)
    (h1 : checkBioIoOp (pc0 + 2) 2 (.ADD .x9 .x0 .x16) = true)
    (h2 : checkBioIoOp (pc0 + 4) 2 (.ADD .x3 .x0 .x16) = true)
    (h3 : checkBioIoOp (pc0 + 6) 2 (.ADD .x4 .x0 .x16) = true)
    (h4 : checkBioIoOp (pc0 + 8) 2 (.ADD .x26 .x0 .x16) = true)
    (h5 : checkBioIoOp (pc0 + 10) 2 (.ADD .x27 .x0 .x16) = true)
    (h6 : checkBioIoOp (pc0 + 12) 2 (.ADD .x11 .x0 .x16) = true)
    (h7 : checkBioIoOp (pc0 + 14) 2 (.ADD .x12 .x0 .x16) = true)
    (hrel : XyzzRel c sh regs st pc0)
    (hf0 : (sh.fifos.get 0).entries = [w0, w1, w2, w3, w4, w5, w6, w7]) :
    ∃ c' sh' regs',
      (∀ clks : List (BitVec 30), clks.length = 8 →
        XyzzExec c sh clks c' sh'
          ([w0, w1, w2, w3, w4, w5, w6, w7].map (.fifoPop 0))
          ([pc0, pc0 + 2, pc0 + 4, pc0 + 6, pc0 + 8, pc0 + 10, pc0 + 12, pc0 + 14].map
            (BitVec.ofNat 32))) ∧
      XyzzRel c' sh' regs' st (pc0 + 16) ∧
      regs'.get .x8 = w0 ∧ regs'.get .x9 = w1 ∧ regs'.get .x3 = w2 ∧ regs'.get .x4 = w3 ∧
      regs'.get .x26 = w4 ∧ regs'.get .x27 = w5 ∧ regs'.get .x11 = w6 ∧ regs'.get .x12 = w7 ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x10 ∨ r = .x15 → regs'.get r = regs.get r) ∧
      (sh'.fifos.get 0).entries = [] ∧
      (∀ f : FifoId, f ≠ 0 → sh'.fifos.get f = sh.fifos.get f) := by
  obtain ⟨e0, r0, f0, o0⟩ := xyzz_step_mv_fifoPop (fid := 0) h0 (by decide) (by decide)
    (by omega) hrel hf0
  obtain ⟨e1, r1, f1, o1⟩ := xyzz_step_mv_fifoPop (fid := 0) h1 (by decide) (by decide)
    (by omega) r0 f0
  obtain ⟨e2, r2, f2, o2⟩ := xyzz_step_mv_fifoPop (fid := 0) h2 (by decide) (by decide)
    (by omega) r1 f1
  obtain ⟨e3, r3, f3, o3⟩ := xyzz_step_mv_fifoPop (fid := 0) h3 (by decide) (by decide)
    (by omega) r2 f2
  obtain ⟨e4, r4, f4, o4⟩ := xyzz_step_mv_fifoPop (fid := 0) h4 (by decide) (by decide)
    (by omega) r3 f3
  obtain ⟨e5, r5, f5, o5⟩ := xyzz_step_mv_fifoPop (fid := 0) h5 (by decide) (by decide)
    (by omega) r4 f4
  obtain ⟨e6, r6, f6, o6⟩ := xyzz_step_mv_fifoPop (fid := 0) h6 (by decide) (by decide)
    (by omega) r5 f5
  obtain ⟨e7, r7, f7, o7⟩ := xyzz_step_mv_fifoPop (fid := 0) h7 (by decide) (by decide)
    (by omega) r6 f6
  refine ⟨_, _, _, fun clks hcl => ?_, r7,
    by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
    by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
    by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
    by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
    by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
    by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
    by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
    by simp [RegFile.get_set_same],
    fun r hr => by rcases hr with rfl | rfl | rfl | rfl <;> simp [RegFile.get_set_of_ne],
    f7, fun f hf => (o7 f hf).trans ((o6 f hf).trans ((o5 f hf).trans ((o4 f hf).trans
      ((o3 f hf).trans ((o2 f hf).trans ((o1 f hf).trans (o0 f hf)))))))⟩
  rcases clks with _ | ⟨k0, _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | ⟨k4, _ | ⟨k5, _ | ⟨k6, _ | ⟨k7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hcl
  exact (((((((e0 k0).trans (e1 k1)).trans (e2 k2)).trans (e3 k3)).trans (e4 k4)).trans
    (e5 k5)).trans (e6 k6)).trans (e7 k7)

/-! ## 2. `fe_add` (`0x57c..0x5bc` → `.Llazy_fold_add_reg` `0x17c..0x1d8`, 137 Steps) -/

noncomputable def feAddPreSpecs : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .x8 .x0 (.int64 0)⟩)
  , (2, ⟨.ADDI .x9 .x0 (.int64 8)⟩) ]

noncomputable def feAddLpPreSpecs : List (Nat × Instr) :=
  [ (2, ⟨.LW .x13 { base := .x11, offset := .int64 0 }⟩)
  , (2, ⟨.LW .x14 { base := .x12, offset := .int64 0 }⟩)
  , (4, ⟨.ADD .x14 .x14 .x8⟩)
  , (4, ⟨.SLTU .x15 .x14 .x8⟩)
  , (4, ⟨.ADD .x13 .x13 .x14⟩)
  , (4, ⟨.SLTU .x8 .x13 .x14⟩) ]

noncomputable def feAddLpPostSpecs : List (Nat × Instr) :=
  [ (2, ⟨.ADD .x8 .x8 .x15⟩)
  , (2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)
  , (2, ⟨.ADDI .x12 .x12 (.int64 4)⟩)
  , (2, ⟨.ADDI .x9 .x9 (.int64 (-1))⟩) ]

noncomputable def feAddMidSpecs : List (Nat × Instr) :=
  [ (4, ⟨.ADD .x14 .x13 .x8⟩)
  , (4, ⟨.SLTU .x15 .x14 .x8⟩)
  , (2, ⟨.ADD .x15 .x15 .x8⟩) ]

theorem feAdd_pre_ok : checkHalfSpecs 0x57c feAddPreSpecs = true := by decide +kernel
theorem feAdd_lpPre_ok : checkHalfSpecs 0x580 feAddLpPreSpecs = true := by decide +kernel
theorem feAdd_lpPost_ok : checkHalfSpecs 0x596 feAddLpPostSpecs = true := by decide +kernel
theorem feAdd_bne_ok : checkHalfSpecs 0x59e [(2, ⟨.BNE .x9 .x0 (.int64 (-30))⟩)] = true := by
  decide +kernel
theorem feAdd_mid_ok : checkHalfSpecs 0x5a0 feAddMidSpecs = true := by decide +kernel
theorem feAdd_jmp_ok : checkHalfSpecs 0x5ba [(2, ⟨.JAL .x0 (.int64 (-1086))⟩)] = true := by
  decide +kernel

private theorem feAdd_pcs_pure :
    checkPcsValidPureFast ([0x57c, 0x57e] ++ blockPcs 0x580 feAddLpPreSpecs ++
      blockPcs 0x596 feAddLpPostSpecs ++ [0x59e] ++ blockPcs 0x5a0 feAddMidSpecs ++ [0x5ba]) =
      true := by decide +kernel

private theorem feAdd_io594 : checkBioIoOp 0x594 2 (.ADD .x16 .x0 .x13) = true := by decide +kernel
private theorem feAdd_io5aa : checkBioIoOp 0x5aa 2 (.ADD .x8 .x0 .x16) = true := by decide +kernel
private theorem feAdd_io5ac : checkBioIoOp 0x5ac 2 (.ADD .x9 .x0 .x16) = true := by decide +kernel
private theorem feAdd_io5ae : checkBioIoOp 0x5ae 2 (.ADD .x3 .x0 .x16) = true := by decide +kernel
private theorem feAdd_io5b0 : checkBioIoOp 0x5b0 2 (.ADD .x4 .x0 .x16) = true := by decide +kernel
private theorem feAdd_io5b2 : checkBioIoOp 0x5b2 2 (.ADD .x26 .x0 .x16) = true := by decide +kernel
private theorem feAdd_io5b4 : checkBioIoOp 0x5b4 2 (.ADD .x27 .x0 .x16) = true := by decide +kernel
private theorem feAdd_io5b6 : checkBioIoOp 0x5b6 2 (.ADD .x11 .x0 .x16) = true := by decide +kernel
private theorem feAdd_io5b8 : checkBioIoOp 0x5b8 2 (.ADD .x12 .x0 .x16) = true := by decide +kernel

/-- Exact secret-independent PC trace of `fe_add` (137 steps). -/
noncomputable def feAddPcs : List (BitVec 32) :=
  [0x57c#32, 0x57e#32] ++
  (List.replicate 8
    ((blockPcs 0x580 feAddLpPreSpecs).map (BitVec.ofNat 32) ++ [0x594#32] ++
     (blockPcs 0x596 feAddLpPostSpecs).map (BitVec.ofNat 32) ++ [0x59e#32])).flatten ++
  (blockPcs 0x5a0 feAddMidSpecs).map (BitVec.ofNat 32) ++
  ([0x5aa, 0x5ac, 0x5ae, 0x5b0, 0x5b2, 0x5b4, 0x5b6, 0x5b8].map (BitVec.ofNat 32)) ++
  [0x5ba#32] ++ lazyFoldAddPcs

theorem feAddPcs_length : feAddPcs.length = 137 := by
  simp [feAddPcs, blockPcs, feAddLpPreSpecs, feAddLpPostSpecs, feAddMidSpecs, lazyFoldAddPcs_length]

/-- Single-limb add-with-carry step matching `fe_add` loop body. -/
noncomputable def adcStep (a b cin : BitVec 32) : BitVec 32 × BitVec 32 :=
  let bc := b + cin
  let c1 := if BitVec.ult bc cin then 1#32 else 0#32
  let s := a + bc
  let c2 := if BitVec.ult s bc then 1#32 else 0#32
  (s, c2 + c1)

private theorem adcStep_spec (a b cin : BitVec 32) (hc : cin.toNat ≤ 1) :
    (adcStep a b cin).2.toNat ≤ 1 ∧
    (adcStep a b cin).1.toNat + 2 ^ 32 * (adcStep a b cin).2.toNat =
      a.toNat + b.toNat + cin.toNat := by
  have h1 := adc32_spec b cin
  have h2 := adc32_spec a (b + cin)
  dsimp only [adcStep] at h1 h2 ⊢
  have := a.isLt
  have := b.isLt
  have := (b + cin).isLt
  have hnoBoth : ¬ ((if BitVec.ult (a + (b + cin)) (b + cin) then 1#32 else 0#32).toNat = 1 ∧
      (if BitVec.ult (b + cin) cin then 1#32 else 0#32).toNat = 1) := by omega
  have hadd : ((if BitVec.ult (a + (b + cin)) (b + cin) then 1#32 else 0#32) +
      (if BitVec.ult (b + cin) cin then 1#32 else 0#32)).toNat =
      (if BitVec.ult (a + (b + cin)) (b + cin) then 1#32 else 0#32).toNat +
      (if BitVec.ult (b + cin) cin then 1#32 else 0#32).toNat := by
    simp only [BitVec.toNat_add]
    omega
  rw [hadd]
  omega

/-- Recursively accumulate `m` limbs of `adcStep` on stack slices `src1`, `src2`. -/
noncomputable def feAddAcc (st : Fin 65 → BitVec 32) (src1 src2 : Nat)
    (h1 : src1 + 8 ≤ 65) (h2 : src2 + 8 ≤ 65) : Nat → List (BitVec 32) × BitVec 32 × BitVec 32
  | 0 => ([], 0#32, 0#32)
  | m + 1 =>
    let prev := feAddAcc st src1 src2 h1 h2 m
    if hm : m < 8 then
      let p := adcStep (st ⟨src1 + m, by omega⟩) (st ⟨src2 + m, by omega⟩) prev.2.1
      (prev.1 ++ [p.1], p.2, p.1)
    else prev

private theorem evalWords32_singleton (w : BitVec 32) : evalWords32 [w] = w.toNat := by
  simp [evalWords32, LimbGrind.evalRadix]

private theorem feAddAcc_spec (st : Fin 65 → BitVec 32) (src1 src2 : Nat)
    (h1 : src1 + 8 ≤ 65) (h2 : src2 + 8 ≤ 65) (m : Nat) (hm : m ≤ 8) :
    let res := feAddAcc st src1 src2 h1 h2 m
    res.1.length = m ∧ res.2.1.toNat ≤ 1 ∧
    evalWords32 res.1 + 2 ^ (32 * m) * res.2.1.toNat =
      evalWords32 (stackSlice st src1 m (by omega)) +
      evalWords32 (stackSlice st src2 m (by omega)) ∧
    (0 < m → res.1.getLast? = some res.2.2) := by
  induction m with
  | zero => simp [feAddAcc, stackSlice, evalWords32, LimbGrind.evalRadix]
  | succ k ih =>
    obtain ⟨hlen, hcin, heq, _⟩ := ih (by omega)
    have hk : k < 8 := by omega
    dsimp only [feAddAcc]
    rw [dite_eq_left hk]
    let prev := feAddAcc st src1 src2 h1 h2 k
    let p := adcStep (st ⟨src1 + k, by omega⟩) (st ⟨src2 + k, by omega⟩) prev.2.1
    have hp := adcStep_spec (st ⟨src1 + k, by omega⟩) (st ⟨src2 + k, by omega⟩) prev.2.1 hcin
    have hpow : 2 ^ (32 * (k + 1)) = 2 ^ (32 * k) * 2 ^ 32 := by
      rw [show 32 * (k + 1) = 32 * k + 32 by omega, Nat.pow_add]
    have hsl : ∀ (s : Nat) (hs : s + 8 ≤ 65),
        stackSlice st s (k + 1) (by omega) =
          stackSlice st s k (by omega) ++ [st ⟨s + k, by omega⟩] := fun s hs => by
      apply List.ext_getElem (by simp [stackSlice_length])
      intro j hj _
      rw [stackSlice_length] at hj
      rw [stackSlice_getElem _ _ _ _ hj]
      by_cases hjk : j < k
      · rw [List.getElem_append_left (by rw [stackSlice_length]; exact hjk),
          stackSlice_getElem _ _ _ _ hjk]
      · have : j = k := by omega
        subst this
        rw [List.getElem_append_right (by rw [stackSlice_length]; exact Nat.le_refl _)]
        simp [stackSlice_length]
    refine ⟨by simp [hlen], hp.1, ?_, fun _ => by simp⟩
    rw [evalWords32_append, hlen, evalWords32_singleton, hsl src1 h1, hsl src2 h2,
      evalWords32_append, evalWords32_append, stackSlice_length, stackSlice_length,
      evalWords32_singleton, evalWords32_singleton, hpow]
    have hmul : 2 ^ (32 * k) * p.1.toNat + 2 ^ (32 * k) * 2 ^ 32 * p.2.toNat =
        2 ^ (32 * k) * ((st ⟨src1 + k, by omega⟩).toNat + (st ⟨src2 + k, by omega⟩).toNat +
          prev.2.1.toNat) := by
      rw [← hp.2, Nat.mul_add, Nat.mul_assoc]
    lia

private theorem feAdd_iter_exec {c : BioCoreState} {sh : BioSharedState}
    {r : RegFile 32} {st : Fin 65 → BitVec 32} {src1 src2 k : Nat}
    (h1 : src1 + 8 ≤ 65) (h2 : src2 + 8 ≤ 65) (hk : k < 8)
    (hrel : XyzzRel c sh r st 0x580)
    (ha1 : r.get .x11 = 0x0efc#32 + BitVec.ofNat 32 (4 * (src1 + k)))
    (ha2 : r.get .x12 = 0x0efc#32 + BitVec.ofNat 32 (4 * (src2 + k)))
    (hs0 : r.get .x8 = (feAddAcc st src1 src2 h1 h2 k).2.1)
    (hs1 : r.get .x9 = BitVec.ofNat 32 (8 - k))
    (hf0 : (sh.fifos.get 0).entries = (feAddAcc st src1 src2 h1 h2 k).1) :
    let next := feAddAcc st src1 src2 h1 h2 (k + 1)
    ∃ c' sh' r',
      (∀ clks : List (BitVec 30), clks.length = 12 →
        XyzzExec c sh clks c' sh' [.fifoPush 0 next.2.2]
          ((blockPcs 0x580 feAddLpPreSpecs).map (BitVec.ofNat 32) ++ [0x594#32] ++
           (blockPcs 0x596 feAddLpPostSpecs).map (BitVec.ofNat 32) ++ [0x59e#32])) ∧
      XyzzRel c' sh' r' st (if k < 7 then 0x580 else 0x5a0) ∧
      (∀ reg : Reg, reg = .x2 ∨ reg = .x1 ∨ reg = .x10 → r'.get reg = r.get reg) ∧
      r'.get .x11 = 0x0efc#32 + BitVec.ofNat 32 (4 * (src1 + k + 1)) ∧
      r'.get .x12 = 0x0efc#32 + BitVec.ofNat 32 (4 * (src2 + k + 1)) ∧
      r'.get .x8 = next.2.1 ∧ r'.get .x9 = BitVec.ofNat 32 (7 - k) ∧
      r'.get .x13 = next.2.2 ∧
      (sh'.fifos.get 0).entries = next.1 ∧
      (∀ fid : FifoId, fid ≠ 0 → sh'.fifos.get fid = sh.fifos.get fid) := by
  have hpreLen : (feAddAcc st src1 src2 h1 h2 k).1.length = k :=
    (feAddAcc_spec st src1 src2 h1 h2 k (by omega)).1
  obtain ⟨cin, hcin⟩ : ∃ v, (feAddAcc st src1 src2 h1 h2 k).2.1 = v := ⟨_, rfl⟩
  let a := st ⟨src1 + k, by omega⟩
  let b := st ⟨src2 + k, by omega⟩
  let bc := b + cin
  let c1 := if BitVec.ult bc cin then 1#32 else 0#32
  let s := a + bc
  let c2 := if BitVec.ult s bc then 1#32 else 0#32
  have hs0' : r.get .x8 = cin := hs0.trans hcin
  have hrunPre : ∃ r1 L1,
      execPureBlock r st 0x580 feAddLpPreSpecs = some (r1, st, L1) ∧
      r1.get .x13 = s ∧ r1.get .x8 = c2 ∧ r1.get .x15 = c1 ∧
      r1.get .x11 = r.get .x11 ∧ r1.get .x12 = r.get .x12 ∧ r1.get .x9 = r.get .x9 ∧
      (∀ reg : Reg, reg = .x2 ∨ reg = .x1 ∨ reg = .x10 → r1.get reg = r.get reg) := by
    simp only [feAddLpPreSpecs, execPureBlock, execPureOp,
      RegFile.get_set_same, RegFile.get_set_of_ne, ha1, ha2, hs0',
      ne_eq, reduceCtorEq, not_false_eq_true,
      stackAddr_bounds (src1 + k) 0 0 rfl (by omega),
      stackAddr_bounds (src2 + k) 0 0 rfl (by omega),
      and_self, ↓reduceDIte,
      stackAddr_idx (src1 + k) 0 0 rfl (by omega),
      stackAddr_idx (src2 + k) 0 0 rfl (by omega)]
    refine ⟨_, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun reg hreg => ?_⟩
    · simp [RegFile.get_set_same, RegFile.get_set_of_ne, s, a, bc, b]
    · simp [RegFile.get_set_same, c2, s, a, bc, b]
    · simp [RegFile.get_set_same, RegFile.get_set_of_ne, c1, bc, b]
    · simp [RegFile.get_set_of_ne, ha1]
    · simp [RegFile.get_set_of_ne, ha2]
    · simp [RegFile.get_set_of_ne]
    · rcases hreg with rfl | rfl | rfl <;> simp [RegFile.get_set_of_ne]
  obtain ⟨r1, L1, hex1, h13_1, h8_1, h15_1, h11_1, h12_1, h9_1, hpres1⟩ := hrunPre
  have hbytes1 : instrsBytes feAddLpPreSpecs = 0x14 := by decide
  have hleak1 := execPureBlock_leak_spec (by rw [hbytes1]; decide)
    (by decide +kernel : checkPcsValidPureFast (blockPcs 0x580 feAddLpPreSpecs) = true) hex1
  have hct1 := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by rw [hbytes1]; decide)
      feAdd_lpPre_ok hex1)
    rfl (by rw [show 0x580 + instrsBytes feAddLpPreSpecs = 0x594 by rw [hbytes1]]) rfl
  obtain ⟨c1s, sh1, hEx1, hrel1, hfif1⟩ := xyzzExec_of_ctReach hrel hct1 hleak1.1
    (by decide) (by decide)
  have hw0 : (sh1.fifos.get 0).writable = true := by
    simp only [BioFifo.writable, hfif1, hf0, hpreLen, decide_eq_true_eq]
    unfold bioFifoDepth
    omega
  obtain ⟨hPush, hrel2, hf0_2, hoth2⟩ := xyzz_step_mv_fifoPush (fid := 0) feAdd_io594
    (by decide) (by decide) hrel1 hw0
  have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
  have hsub9 : BitVec.ofNat 32 (8 - k) + (-1 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (7 - k) := by
    rw [show 8 - k = (7 - k) + 1 by omega]
    exact bv_sub1_ofNat (7 - k) (by omega)
  have hrunPost : ∃ r3 L3,
      execPureBlock r1 st 0x596 feAddLpPostSpecs = some (r3, st, L3) ∧
      r3.get .x8 = c2 + c1 ∧
      r3.get .x11 = 0x0efc#32 + BitVec.ofNat 32 (4 * (src1 + k + 1)) ∧
      r3.get .x12 = 0x0efc#32 + BitVec.ofNat 32 (4 * (src2 + k + 1)) ∧
      r3.get .x9 = BitVec.ofNat 32 (7 - k) ∧ r3.get .x13 = s ∧
      (∀ reg : Reg, reg = .x2 ∨ reg = .x1 ∨ reg = .x10 → r3.get reg = r.get reg) := by
    simp only [feAddLpPostSpecs, execPureBlock, execPureOp,
      RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
      h8_1, h15_1, h11_1, h12_1, h9_1, ha1, ha2, hs1, h4, stackAddr_add4, hsub9]
    refine ⟨_, _, rfl, ?_, ?_, ?_, ?_, ?_, fun reg hreg => ?_⟩
    · simp [RegFile.get_set_same, RegFile.get_set_of_ne]
    · simp [RegFile.get_set_same, RegFile.get_set_of_ne]
    · simp [RegFile.get_set_same, RegFile.get_set_of_ne]
    · simp [RegFile.get_set_same]
    · simp [RegFile.get_set_of_ne, h13_1]
    · rcases hreg with rfl | rfl | rfl <;> simp [RegFile.get_set_of_ne, hpres1]
  obtain ⟨r3, L3, hex3, h8_3, h11_3, h12_3, h9_3, h13_3, hpres3⟩ := hrunPost
  have hbytes3 : instrsBytes feAddLpPostSpecs = 8 := by decide
  have hleak3 := execPureBlock_leak_spec (by rw [hbytes3]; decide)
    (by decide +kernel : checkPcsValidPureFast (blockPcs 0x596 feAddLpPostSpecs) = true) hex3
  have hct3 := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by rw [hbytes3]; decide)
      feAdd_lpPost_ok hex3)
    rfl (by rw [show 0x596 + instrsBytes feAddLpPostSpecs = 0x59e by rw [hbytes3]]) rfl
  have h59e := (fetchDecode_of_halfSpecs_head (by decide) (by decide) feAdd_bne_ok).1
  have hbrCond : (r3.get .x9 != r3.get .x0) = decide (k < 7) := by
    rw [h9_3, RegFile.get_x0]
    by_cases h7 : k < 7
    · simp only [h7, decide_true, bne_iff_ne]
      intro h0
      have := congrArg BitVec.toNat h0
      simp at this
      omega
    · have hk7 : k = 7 := by omega
      subst hk7
      decide
  have hbr := ct_step_branch (d := ⟨r3, mkXyzzKgMem st, {}⟩) (tgt := 0x580)
    (taken := decide (k < 7)) (by decide) (by decide) (by decide) h59e
    (Or.inr (Or.inl ⟨.x9, .x0, -30, rfl, hbrCond, by decide⟩))
  have hpcTgt : (if decide (k < 7) = true then 0x580 else 0x59e + 2) =
      (if k < 7 then 0x580 else 0x5a0) := by by_cases h7 : k < 7 <;> simp [h7]
  have hctPost := ctReach_cast (hct3.trans hbr) rfl (by rw [hpcTgt]) rfl
  have hbrPure := pure_ctrl_ok (ev := .branch (decide (k < 7)))
    (by decide +kernel : checkPcsValidPureFast [0x59e] = true) (by decide) trivial
  obtain ⟨c3, sh3, hEx3, hrel3, hfif3⟩ := xyzzExec_of_ctReach hrel2 hctPost
    (by rw [checkLeakValidPure_append, hleak3.1, hbrPure]; rfl)
    (by split <;> decide) (by split <;> decide)
  have hnextDef : feAddAcc st src1 src2 h1 h2 (k + 1) =
      ((feAddAcc st src1 src2 h1 h2 k).1 ++ [s], c2 + c1, s) := by
    simp only [feAddAcc, dite_eq_left hk, hcin, adcStep, a, b, bc, c1, s, c2]
  refine ⟨c3, sh3, r3, fun clks hcl => ?_, hrel3, hpres3, h11_3, h12_3,
    by rw [hnextDef]; exact h8_3, h9_3, by rw [hnextDef]; exact h13_3,
    by rw [hnextDef, hfif3, hf0_2, hfif1, hf0, h13_1],
    fun fid hne => by rw [hfif3, hoth2 fid hne, hfif1]⟩
  have hEx1' : ∀ ks : List (BitVec 30), ks.length = 6 →
      XyzzExec c sh ks c1s sh1 [] ((blockPcs 0x580 feAddLpPreSpecs).map (BitVec.ofNat 32)) :=
    fun ks hks => by
      rw [← hleak1.2.1]
      exact hEx1 ks (by rw [hleak1.2.2]; exact hks)
  have hEx3' : ∀ ks : List (BitVec 30), ks.length = 5 →
      XyzzExec _ _ ks c3 sh3 []
        ((blockPcs 0x596 feAddLpPostSpecs).map (BitVec.ofNat 32) ++ [0x59e#32]) :=
    fun ks hks => by
      have h := hEx3 ks (by rw [fetchPcsOfLeak_append, List.length_append, hleak3.2.2]; exact hks)
      rwa [fetchPcsOfLeak_append, hleak3.2.1] at h
  have hcomp := seq_exec (seq_exec hEx1' (one_exec hPush)) hEx3' clks hcl
  simp only [h13_1, hnextDef, List.nil_append, List.append_nil, List.append_assoc] at hcomp ⊢
  exact hcomp

private theorem feAdd_fold_arith (X Y : Nat) (w0 w1 w2 w3 w4 w5 w6 w7 accC : BitVec 32)
    (_hXlt : X < 2 ^ 256) (_hYlt : Y < 2 ^ 256) (hc8le : accC.toNat ≤ 1)
    (hsum : evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] + 2 ^ 256 * accC.toNat = X + Y) :
    let kVal := (if BitVec.ult (w7 + accC) accC then 1#32 else 0#32) + accC
    (evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] + kVal.toNat * p256Delta) % 2 ^ 256 =
      feLazyAdd X Y := by
  dsimp only
  have hWlt : evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] < 2 ^ 256 := evalWords32_8_lt rfl
  have hdiv : evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] / 2 ^ 224 = w7.toNat := by
    have := w0.isLt
    have := w1.isLt
    have := w2.isLt
    have := w3.isLt
    have := w4.isLt
    have := w5.isLt
    have := w6.isLt
    have := w7.isLt
    simp only [evalWords32, LimbGrind.evalRadix, List.map]
    lia
  have hc8 : accC.toNat = (X + Y) / 2 ^ 256 := by omega
  have hlo : evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] = (X + Y) % 2 ^ 256 := by omega
  have hw7lt := w7.isLt
  have hkEq : ((if BitVec.ult (w7 + accC) accC then 1#32 else 0#32) + accC).toNat =
      feLazyAddK X Y := by
    unfold feLazyAddK
    dsimp only
    rw [← hc8, ← hlo, hdiv, BitVec.toNat_add]
    have hult : (if BitVec.ult (w7 + accC) accC then 1#32 else 0#32).toNat =
        if 2 ^ 32 ≤ w7.toNat + accC.toNat then 1 else 0 := by
      by_cases hov : 2 ^ 32 ≤ w7.toNat + accC.toNat
      · rw [ite_eq_left hov]
        have h1' : (w7 + accC).toNat < accC.toNat := by
          simp only [BitVec.toNat_add]
          omega
        simp only [BitVec.ult, decide_eq_true h1', ↓reduceIte]
        rfl
      · rw [ite_eq_right hov]
        have h1' : ¬ ((w7 + accC).toNat < accC.toNat) := by
          simp only [BitVec.toNat_add]
          omega
        simp only [BitVec.ult, decide_eq_false h1', Bool.false_eq_true, ↓reduceIte]
        rfl
    rw [hult]
    by_cases hov : 2 ^ 32 ≤ w7.toNat + accC.toNat <;> simp [hov] <;> omega
  rw [hkEq, hlo]
  rfl

/-- Full `XyzzExec` spec for `fe_add(a0=dst, a1=src1, a2=src2)` (`0x57c` → `raPc`, 137 steps):
writes `feLazyAdd (evalStack8 st src1) (evalStack8 st src2) < 2^256` at `dst` (alias-safe!). -/
theorem feAdd_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} {dst src1 src2 raPc : Nat}
    (hdst : dst + 8 ≤ 65) (h1 : src1 + 8 ≤ 65) (h2 : src2 + 8 ≤ 65)
    (hraLt : raPc < 2780) (hraEv : raPc % 2 = 0)
    (hrel₀ : XyzzRel c₀ sh₀ regs st 0x57c)
    (ha0 : regs.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst))
    (ha1 : regs.get .x11 = 0x0efc#32 + BitVec.ofNat 32 (4 * src1))
    (ha2 : regs.get .x12 = 0x0efc#32 + BitVec.ofNat 32 (4 * src2))
    (hra : regs.get .x1 = BitVec.ofNat 32 raPc)
    (hf0 : (sh₀.fifos.get 0).entries = []) :
    ∃ c₁ sh₁ regs₁ outWs ops,
      outWs.length = 8 ∧
      evalWords32 outWs = feLazyAdd (evalStack8 st src1 h1) (evalStack8 st src2 h2) ∧
      (∀ clks : List (BitVec 30), clks.length = 137 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops feAddPcs) ∧
      XyzzRel c₁ sh₁ regs₁ (stackWriteSlice st dst outWs) raPc ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x10 → regs₁.get r = regs.get r) ∧
      (sh₁.fifos.get 0).entries = [] ∧
      (∀ fid : FifoId, fid ≠ 0 → sh₁.fifos.get fid = sh₀.fifos.get fid) := by
  have hrunPre : ∃ rA LA,
      execPureBlock regs st 0x57c feAddPreSpecs = some (rA, st, LA) ∧
      rA.get .x8 = 0#32 ∧ rA.get .x9 = 8#32 ∧
      rA.get .x11 = regs.get .x11 ∧ rA.get .x12 = regs.get .x12 ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x10 → rA.get r = regs.get r) := by
    simp only [feAddPreSpecs, execPureBlock, execPureOp, RegFile.get_x0]
    refine ⟨_, _, rfl, ?_, ?_, ?_, ?_, fun r hr => ?_⟩
    · simp [RegFile.get_set_same, RegFile.get_set_of_ne]
    · simp [RegFile.get_set_same]
    · simp [RegFile.get_set_of_ne]
    · simp [RegFile.get_set_of_ne]
    · rcases hr with rfl | rfl | rfl <;> simp [RegFile.get_set_of_ne]
  obtain ⟨rA, LA, hexA, h8A, h9A, h11A, h12A, hpresA⟩ := hrunPre
  have hleakA := execPureBlock_leak_spec (by decide)
    (by decide +kernel : checkPcsValidPureFast (blockPcs 0x57c feAddPreSpecs) = true) hexA
  have hctA := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) feAdd_pre_ok hexA)
    rfl (by rw [show 0x57c + instrsBytes feAddPreSpecs = 0x580 by decide]) rfl
  obtain ⟨cA, shA, hExA, hrelA, hfifA⟩ := xyzzExec_of_ctReach hrel₀ hctA hleakA.1
    (by decide) (by decide)
  let iterPcs := (blockPcs 0x580 feAddLpPreSpecs).map (BitVec.ofNat 32) ++ [0x594#32] ++
    (blockPcs 0x596 feAddLpPostSpecs).map (BitVec.ofNat 32) ++ [0x59e#32]
  have hLoop : ∀ (m : Nat) (hm : m ≤ 8),
      let acc := feAddAcc st src1 src2 h1 h2 m
      ∃ c' sh' r' opsL,
        (∀ clks : List (BitVec 30), clks.length = 12 * m →
          XyzzExec cA shA clks c' sh' opsL (List.replicate m iterPcs).flatten) ∧
        XyzzRel c' sh' r' st (if m < 8 then 0x580 else 0x5a0) ∧
        (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x10 → r'.get r = rA.get r) ∧
        r'.get .x11 = 0x0efc#32 + BitVec.ofNat 32 (4 * (src1 + m)) ∧
        r'.get .x12 = 0x0efc#32 + BitVec.ofNat 32 (4 * (src2 + m)) ∧
        r'.get .x8 = acc.2.1 ∧ r'.get .x9 = BitVec.ofNat 32 (8 - m) ∧
        (0 < m → r'.get .x13 = acc.2.2) ∧
        (sh'.fifos.get 0).entries = acc.1 ∧
        (∀ fid : FifoId, fid ≠ 0 → sh'.fifos.get fid = sh₀.fifos.get fid) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨cA, shA, rA, [], fun clks hcl => ?_, hrelA, fun _ _ => rfl,
        by rw [h11A, ha1]; rfl, by rw [h12A, ha2]; rfl, h8A, h9A, fun h => absurd h (by omega),
        by rw [hfifA, hf0]; rfl, fun fid _ => by rw [hfifA]⟩
      cases clks with | nil => exact XyzzExec.refl hrelA.1 | cons _ _ => simp at hcl
    | succ k ih =>
      obtain ⟨cK, shK, rK, opsK, hExK, hrelK, hpresK, h11K, h12K, h8K, h9K, _, hf0K, hothK⟩ :=
        ih (by omega)
      have hk8 : k < 8 := by omega
      simp only [hk8, ↓reduceIte] at hrelK
      obtain ⟨cN, shN, rN, hExN, hrelN, hpresN, h11N, h12N, h8N, h9N, h13N, hf0N, hothN⟩ :=
        feAdd_iter_exec h1 h2 hk8 hrelK h11K h12K h8K h9K hf0K
      have hpcEq : (if k < 7 then 0x580 else 0x5a0) = (if k + 1 < 8 then 0x580 else 0x5a0) := by
        by_cases h7 : k < 7 <;> simp [h7, show (k + 1 < 8) ↔ (k < 7) by omega]
      rw [hpcEq] at hrelN
      refine ⟨cN, shN, rN, opsK ++ [.fifoPush 0 (feAddAcc st src1 src2 h1 h2 (k + 1)).2.2],
        fun clks hcl => ?_, hrelN, fun r hr => (hpresN r hr).trans (hpresK r hr),
        h11N, h12N, h8N, by rw [h9N, show 7 - k = 8 - (k + 1) by omega], fun _ => h13N, hf0N,
        fun fid hne => (hothN fid hne).trans (hothK fid hne)⟩
      rw [show clks = clks.take (12 * k) ++ clks.drop (12 * k) from (List.take_append_drop ..).symm]
      have hrep : (List.replicate (k + 1) iterPcs).flatten =
          (List.replicate k iterPcs).flatten ++ iterPcs := by
        rw [List.replicate_succ', List.flatten_append]
        simp
      rw [hrep]
      exact (hExK (clks.take (12 * k)) (by simp [hcl])).trans
        (hExN (clks.drop (12 * k)) (by simp [hcl]; omega))
  obtain ⟨cL, shL, rL, opsL, hExL, hrelL, hpresL, _, _, h8L, _, h13L, hf0L, hothL⟩ :=
    hLoop 8 (Nat.le_refl _)
  simp only [Nat.lt_irrefl, ↓reduceIte] at hrelL
  have hAcc8 := feAddAcc_spec st src1 src2 h1 h2 8 (Nat.le_refl _)
  generalize feAddAcc st src1 src2 h1 h2 8 = acc8 at hAcc8 h8L h13L hf0L
  rcases acc8 with ⟨accWs, accC, accLast⟩
  dsimp only at hAcc8 h8L h13L hf0L
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, hws⟩ :
      ∃ w0 w1 w2 w3 w4 w5 w6 w7, accWs = [w0, w1, w2, w3, w4, w5, w6, w7] := by
    have hlen := hAcc8.1
    rcases accWs with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ |
      ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩
  have hw7eq : w7 = accLast := by
    have := hAcc8.2.2.2 (by decide)
    rw [hws] at this
    simpa using this
  have h13w7 : rL.get .x13 = w7 := by
    rw [hw7eq]
    exact h13L (by decide)
  -- Mid pure block `0x5a0..0x5aa`
  let kVal := (if BitVec.ult (w7 + accC) accC then 1#32 else 0#32) + accC
  have hrunMid : ∃ rM LM,
      execPureBlock rL st 0x5a0 feAddMidSpecs = some (rM, st, LM) ∧
      rM.get .x15 = kVal ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x10 → rM.get r = regs.get r) := by
    simp only [feAddMidSpecs, execPureBlock, execPureOp,
      RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
      h13w7, h8L]
    refine ⟨_, _, rfl, ?_, fun r hr => ?_⟩
    · simp [RegFile.get_set_same, kVal]
    · rcases hr with rfl | rfl | rfl <;> simp [RegFile.get_set_of_ne, hpresL, hpresA]
  obtain ⟨rM, LM, hexM, h15M, hpresM⟩ := hrunMid
  have hleakM := execPureBlock_leak_spec (by decide)
    (by decide +kernel : checkPcsValidPureFast (blockPcs 0x5a0 feAddMidSpecs) = true) hexM
  have hctM := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) feAdd_mid_ok hexM)
    rfl (by rw [show 0x5a0 + instrsBytes feAddMidSpecs = 0x5aa by decide]) rfl
  obtain ⟨cM, shM, hExM, hrelM, hfifM⟩ := xyzzExec_of_ctReach hrelL hctM hleakM.1
    (by decide) (by decide)
  -- 8 FIFO0 pops `0x5aa..0x5ba`
  obtain ⟨cP, shP, rP, hExP, hrelP, h8P, h9P, h3P, h4P, h26P, h27P, h11P, h12P, hpresP, hf0P,
    hothP⟩ := xyzz_pop8_fifo0_to_regs (pc0 := 0x5aa) (by decide)
    feAdd_io5aa feAdd_io5ac feAdd_io5ae feAdd_io5b0 feAdd_io5b2 feAdd_io5b4 feAdd_io5b6 feAdd_io5b8
    hrelM (by rw [hfifM, hf0L, hws])
  -- Jump `0x5ba` -> `.Llazy_fold_add_reg` (`0x17c`) + fold!
  have hfdJmp := (fetchDecode_of_halfSpecs_head (by decide) (by decide) feAdd_jmp_ok).1
  have hctJmp := ct_step_jal (d := ⟨rP, mkXyzzKgMem st, {}⟩) (tgt := 0x17c)
    (by decide) (by decide) (by decide) hfdJmp (by decide)
  have hset0 : rP.set .x0 (BitVec.ofNat 32 (0x5ba + 2)) = rP := by
    cases rP
    rfl
  have hctJmp' : CtReach ⟨⟨rP, mkXyzzKgMem st, {}⟩, Int64.ofNat 0x5ba⟩
      ⟨⟨rP, mkXyzzKgMem st, {}⟩, Int64.ofNat 0x17c⟩ [.fetch 0x5ba#32 2, .jump] :=
    ctReach_cast hctJmp rfl (by simp only [hset0]) rfl
  have hkLe2 : kVal.toNat ≤ 2 := by
    have hc := hAcc8.2.1
    have hult : (if BitVec.ult (w7 + accC) accC then 1#32 else 0#32).toNat ≤ 1 := by
      split <;> decide
    dsimp only [kVal]
    simp only [BitVec.toNat_add]
    omega
  obtain ⟨rFin, outWs, Lfold, houtL, houtV, hpresF, hLfold, hPcsFold, hctFold⟩ :=
    lazyFoldAdd_ct (regs := rP) (st := st) (csrs := {}) hdst hraLt hraEv
      (by rw [hpresP .x10 (Or.inr (Or.inr (Or.inl rfl))), hpresM .x10 (Or.inr (Or.inr rfl)), ha0])
      (by rw [hpresP .x1 (Or.inr (Or.inl rfl)), hpresM .x1 (Or.inr (Or.inl rfl)), hra])
      (by rw [hpresP .x15 (Or.inr (Or.inr (Or.inr rfl))), h15M]; omega)
  have hjmpPure := pure_ctrl_ok (ev := .jump)
    (by decide +kernel : checkPcsValidPureFast [0x5ba] = true) (by decide) trivial
  obtain ⟨cF, shF, hExF, hrelF, hfifF⟩ := xyzzExec_of_ctReach hrelP (hctJmp'.trans hctFold)
    (by rw [checkLeakValidPure_append, hjmpPure, hLfold]; rfl) hraLt hraEv
  have hArith : evalWords32 outWs = feLazyAdd (evalStack8 st src1 h1) (evalStack8 st src2 h2) := by
    rw [houtV, h8P, h9P, h3P, h4P, h26P, h27P, h11P, h12P,
      hpresP .x15 (Or.inr (Or.inr (Or.inr rfl))), h15M]
    have hsum := hAcc8.2.2.1
    rw [hws] at hsum
    exact feAdd_fold_arith (evalStack8 st src1 h1) (evalStack8 st src2 h2)
      w0 w1 w2 w3 w4 w5 w6 w7 accC (evalStack8_lt st src1 h1) (evalStack8_lt st src2 h2)
      hAcc8.2.1 hsum
  refine ⟨cF, shF, rFin, outWs, opsL ++ ([w0, w1, w2, w3, w4, w5, w6, w7].map (.fifoPop 0)),
    houtL, hArith, fun clks hcl => ?_, hrelF,
    fun r hr => (hpresF r hr).trans ((hpresP r (by rcases hr with rfl | rfl | rfl <;> simp)).trans
      (hpresM r hr)),
    by rw [hfifF, hf0P],
    fun fid hne => by rw [hfifF, hothP fid hne, hfifM, hothL fid hne]⟩
  have hExA' : ∀ ks : List (BitVec 30), ks.length = 2 →
      XyzzExec c₀ sh₀ ks cA shA [] [0x57c#32, 0x57e#32] :=
    fun ks hks => by
      have h := hExA ks (by rw [hleakA.2.2]; exact hks)
      rwa [hleakA.2.1] at h
  have hExM' : ∀ ks : List (BitVec 30), ks.length = 3 →
      XyzzExec cL shL ks cM shM [] ((blockPcs 0x5a0 feAddMidSpecs).map (BitVec.ofNat 32)) :=
    fun ks hks => by
      rw [← hleakM.2.1]
      exact hExM ks (by rw [hleakM.2.2]; exact hks)
  have hExF' : ∀ ks : List (BitVec 30), ks.length = 28 →
      XyzzExec cP shP ks cF shF [] ([0x5ba#32] ++ lazyFoldAddPcs) :=
    fun ks hks => by
      have h := hExF ks (by
        rw [fetchPcsOfLeak_append, hPcsFold, List.length_append, lazyFoldAddPcs_length]; exact hks)
      rwa [fetchPcsOfLeak_append, hPcsFold] at h
  have hcomp := seq_exec (seq_exec (seq_exec (seq_exec hExA' hExL) hExM') hExP) hExF' clks hcl
  simp only [feAddPcs, iterPcs, List.nil_append, List.append_nil, List.append_assoc] at hcomp ⊢
  exact hcomp


end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio
