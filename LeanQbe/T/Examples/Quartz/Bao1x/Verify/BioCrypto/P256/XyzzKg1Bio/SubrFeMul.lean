/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.SubrFeMulPass
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.SubrFeSub
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.SubrFeCneg
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Full Montgomery Multiplication (`fe_mul`, `fe_mul_ip`, `fe_sqr`) & `XyzzExec` Field Wrappers

Composes `e14ShPass_exec` (`SubrFeMulPass`), `montRed4_exec` (`SubrFeMulRedExec`), and
`lazyFoldAdd_ct` (`SubrFieldBase`) to prove exact `XyzzExec` specifications for:
- `fe_mul` (`0x23c`, 769 steps)
- `fe_mul_ip` (`0x23a`, 770 steps)
- `fe_sqr` (`0x234`, 771 steps)

Also provides uniform `XyzzExec` lifts for `fe_sub` (`0x5bc`, 85 steps), `fe_cneg_p` (`0x67c`,
37 steps), and a reusable `xyzz_step_jal` call helper.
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

/-! ## 1. Arithmetic & Calling Helpers -/

/-- Splitting an 8-word stack slice into its lower 4 limbs (`% 2^128`) and upper 4 limbs
(`/ 2^128`). -/
theorem evalStack8_split4 (st : Fin 65 → BitVec 32) (off : Nat) (h : off + 8 ≤ 65) :
    evalWords32 (stackSlice st off 4 (by omega)) = evalStack8 st off h % 2 ^ 128 ∧
    evalWords32 (stackSlice st (off + 4) 4 (by omega)) = evalStack8 st off h / 2 ^ 128 := by
  have hs4lo : stackSlice st off 4 (by omega) =
      [st ⟨off, by omega⟩, st ⟨off + 1, by omega⟩,
       st ⟨off + 2, by omega⟩, st ⟨off + 3, by omega⟩] := rfl
  have hs4hi : stackSlice st (off + 4) 4 (by omega) =
      [st ⟨off + 4, by omega⟩, st ⟨off + 5, by omega⟩,
       st ⟨off + 6, by omega⟩, st ⟨off + 7, by omega⟩] := rfl
  have hs8 : stackSlice st off 8 h =
      [st ⟨off, by omega⟩, st ⟨off + 1, by omega⟩,
       st ⟨off + 2, by omega⟩, st ⟨off + 3, by omega⟩,
       st ⟨off + 4, by omega⟩, st ⟨off + 5, by omega⟩,
       st ⟨off + 6, by omega⟩, st ⟨off + 7, by omega⟩] := rfl
  have hlo : evalWords32 (stackSlice st off 4 (by omega)) < 2 ^ 128 := by
    rw [hs4lo]
    simp only [evalWords32, LimbGrind.evalRadix, List.map]
    have := (st ⟨off, by omega⟩).isLt
    have := (st ⟨off + 1, by omega⟩).isLt
    have := (st ⟨off + 2, by omega⟩).isLt
    have := (st ⟨off + 3, by omega⟩).isLt
    omega
  have hcomb : evalStack8 st off h =
      evalWords32 (stackSlice st off 4 (by omega)) +
        2 ^ 128 * evalWords32 (stackSlice st (off + 4) 4 (by omega)) := by
    unfold evalStack8
    rw [hs8, hs4lo, hs4hi]
    simp only [evalWords32, LimbGrind.evalRadix, List.map]
    lia
  refine ⟨?_, ?_⟩
  · rw [hcomb, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
  · rw [hcomb, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 128),
      Nat.div_eq_of_lt hlo, Nat.zero_add]

/-- Single `jal rd, imm` step (2B or 4B) lifted to `XyzzExec`. -/
theorem xyzz_step_jal {c : BioCoreState} {sh : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {pc sz tgt : Nat} {rd : Reg} {imm : Int64}
    (_hsz : sz = 2 ∨ sz = 4) (hpcEv : pc % 2 = 0) (hpcLt : pc + sz ≤ 2780)
    (htgtLt : tgt < 2780) (htgtEv : tgt % 2 = 0)
    (hchk : checkHalfSpecs pc [(sz, ⟨.JAL rd (.int64 imm)⟩)] = true)
    (hp : checkPcsValidPureFast [pc] = true)
    (htgt : (Int64.ofNat pc + imm).toBitVec.setWidth 32 = BitVec.ofNat 32 tgt)
    (hrel : XyzzRel c sh regs st pc) :
    ∃ c₁ sh₁,
      (∀ clk : BitVec 30, XyzzExec c sh [clk] c₁ sh₁ [] [BitVec.ofNat 32 pc]) ∧
      XyzzRel c₁ sh₁ (regs.set rd (BitVec.ofNat 32 (pc + sz))) st tgt ∧
      sh₁.fifos = sh.fifos := by
  have hfd := (fetchDecode_of_halfSpecs_head hpcEv hpcLt hchk).1
  have hct := ct_step_jal (d := ⟨regs, mkXyzzKgMem st, {}⟩) (tgt := tgt)
    (by omega) (by omega) htgtEv hfd htgt
  have hL : checkLeakValidPure [.fetch (BitVec.ofNat 32 pc) sz, .jump] = true :=
    checkLeakValidPure_of_fetch_mem hp (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pc < 2 ^ 32),
          List.mem_singleton]
      · trivial)
  obtain ⟨c₁, sh₁, hEx, hrel₁, hfif₁⟩ := xyzzExec_of_ctReach hrel hct hL htgtLt htgtEv
  refine ⟨c₁, sh₁, fun clk => ?_, hrel₁, hfif₁⟩
  simpa only [fetchPcsOfLeak] using hEx [clk] rfl

/-- Single `jal x0, imm` unconditional jump (2B or 4B) preserving `regs`. -/
theorem xyzz_step_j {c : BioCoreState} {sh : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {pc sz tgt : Nat} {imm : Int64}
    (_hsz : sz = 2 ∨ sz = 4) (hpcEv : pc % 2 = 0) (hpcLt : pc + sz ≤ 2780)
    (htgtLt : tgt < 2780) (htgtEv : tgt % 2 = 0)
    (hchk : checkHalfSpecs pc [(sz, ⟨.JAL .x0 (.int64 imm)⟩)] = true)
    (hp : checkPcsValidPureFast [pc] = true)
    (htgt : (Int64.ofNat pc + imm).toBitVec.setWidth 32 = BitVec.ofNat 32 tgt)
    (hrel : XyzzRel c sh regs st pc) :
    ∃ c₁ sh₁,
      (∀ clk : BitVec 30, XyzzExec c sh [clk] c₁ sh₁ [] [BitVec.ofNat 32 pc]) ∧
      XyzzRel c₁ sh₁ regs st tgt ∧
      sh₁.fifos = sh.fifos := by
  obtain ⟨c₁, sh₁, hEx, hrel₁, hfif₁⟩ :=
    xyzz_step_jal _hsz hpcEv hpcLt htgtLt htgtEv hchk hp htgt hrel
  have hset0 : regs.set .x0 (BitVec.ofNat 32 (pc + sz)) = regs := by cases regs; rfl
  rw [hset0] at hrel₁
  exact ⟨c₁, sh₁, hEx, hrel₁, hfif₁⟩

/-- Existential wrapper around `xyzz_step_mv_fifoPush` keeping `c₁`, `sh₁` opaque FVars. -/
theorem xyzz_fifoPush_ex {c : BioCoreState} {sh : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} {pc : Nat}
    {fid : FifoId} {rs : Reg}
    (hchk : checkBioIoOp pc 2 (.ADD (fifoReg fid) .x0 rs) = true)
    (hrsSc : isRv32eScratchReg rs = true) (hnextLt : pc + 2 < 2780)
    (hrel : XyzzRel c sh regs st pc) (hLen : (sh.fifos.get fid).entries.length < bioFifoDepth) :
    ∃ c₁ sh₁,
      (∀ clk : BitVec 30,
        XyzzExec c sh [clk] c₁ sh₁ [.fifoPush fid (regs.get rs)] [BitVec.ofNat 32 pc]) ∧
      XyzzRel c₁ sh₁ regs st (pc + 2) ∧
      (sh₁.fifos.get fid).entries = (sh.fifos.get fid).entries ++ [regs.get rs] ∧
      (∀ f : FifoId, f ≠ fid → sh₁.fifos.get f = sh.fifos.get f) :=
  ⟨_, _, xyzz_step_mv_fifoPush hchk hrsSc hnextLt hrel
    (by simp [BioFifo.writable, hLen])⟩

/-- Existential wrapper around `xyzz_step_fifoPush_zero_chk` keeping `c₁`, `sh₁` opaque FVars. -/
theorem xyzz_fifoPush_zero_ex {c : BioCoreState} {sh : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} {pc : Nat} {fid : FifoId}
    (hchk : checkBioIoOp pc 2 (.ADDI (fifoReg fid) .x0 (.int64 0)) = true)
    (hnextLt : pc + 2 < 2780)
    (hrel : XyzzRel c sh regs st pc) (hLen : (sh.fifos.get fid).entries.length < bioFifoDepth) :
    ∃ c₁ sh₁,
      (∀ clk : BitVec 30,
        XyzzExec c sh [clk] c₁ sh₁ [.fifoPush fid 0#32] [BitVec.ofNat 32 pc]) ∧
      XyzzRel c₁ sh₁ regs st (pc + 2) ∧
      (sh₁.fifos.get fid).entries = (sh.fifos.get fid).entries ++ [0#32] ∧
      (∀ f : FifoId, f ≠ fid → sh₁.fifos.get f = sh.fifos.get f) :=
  ⟨_, _, xyzz_step_fifoPush_zero_chk hchk hnextLt hrel
    (by simp [BioFifo.writable, hLen])⟩

/-- Existential wrapper around `xyzz_step_mv_fifoPop` keeping `c₁`, `sh₁` opaque FVars. -/
theorem xyzz_fifoPop_ex {c : BioCoreState} {sh : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} {pc : Nat}
    {fid : FifoId} {rd : Reg} {v : BitVec 32} {rest : List (BitVec 32)}
    (hchk : checkBioIoOp pc 2 (.ADD rd .x0 (fifoReg fid)) = true)
    (hrd0 : rd ≠ .x0) (hrdSc : isRv32eScratchReg rd = true) (hnextLt : pc + 2 < 2780)
    (hrel : XyzzRel c sh regs st pc) (hent : (sh.fifos.get fid).entries = v :: rest) :
    ∃ c₁ sh₁,
      (∀ clk : BitVec 30, XyzzExec c sh [clk] c₁ sh₁ [.fifoPop fid v] [BitVec.ofNat 32 pc]) ∧
      XyzzRel c₁ sh₁ (regs.set rd v) st (pc + 2) ∧
      (sh₁.fifos.get fid).entries = rest ∧
      (∀ f : FifoId, f ≠ fid → sh₁.fifos.get f = sh.fifos.get f) :=
  ⟨_, _, xyzz_step_mv_fifoPop hchk hrd0 hrdSc hnextLt hrel hent⟩

/-! ## 2. Static Checks & PC Traces for `fe_mul` / `fe_mul_ip` / `fe_sqr` -/

private theorem feMul_io_checks :
    checkBioIoOp 0x23c 2 (.ADD .x18 .x0 .x11) = true ∧
    checkBioIoOp 0x23e 2 (.ADDI .x18 .x0 (.int64 0)) = true ∧
    checkBioIoOp 0x240 2 (.ADD .x18 .x0 .x10) = true ∧
    checkBioIoOp 0x242 2 (.ADD .x18 .x0 .x1) = true ∧
    checkBioIoOp 0x246 2 (.ADD .x16 .x0 .x13) = true ∧
    checkBioIoOp 0x248 2 (.ADD .x16 .x0 .x13) = true ∧
    checkBioIoOp 0x24a 2 (.ADD .x16 .x0 .x13) = true ∧
    checkBioIoOp 0x24c 2 (.ADD .x16 .x0 .x13) = true ∧
    checkBioIoOp 0x24e 2 (.ADD .x16 .x0 .x13) = true ∧
    checkBioIoOp 0x250 2 (.ADD .x16 .x0 .x13) = true ∧
    checkBioIoOp 0x252 2 (.ADD .x16 .x0 .x13) = true ∧
    checkBioIoOp 0x254 2 (.ADD .x16 .x0 .x13) = true ∧
    checkBioIoOp 0x566 2 (.ADD .x8 .x0 .x16) = true ∧
    checkBioIoOp 0x568 2 (.ADD .x9 .x0 .x16) = true ∧
    checkBioIoOp 0x56a 2 (.ADD .x3 .x0 .x16) = true ∧
    checkBioIoOp 0x56c 2 (.ADD .x4 .x0 .x16) = true ∧
    checkBioIoOp 0x56e 2 (.ADD .x26 .x0 .x16) = true ∧
    checkBioIoOp 0x570 2 (.ADD .x27 .x0 .x16) = true ∧
    checkBioIoOp 0x572 2 (.ADD .x11 .x0 .x16) = true ∧
    checkBioIoOp 0x574 2 (.ADD .x12 .x0 .x16) = true ∧
    checkBioIoOp 0x576 2 (.ADD .x10 .x0 .x18) = true ∧
    checkBioIoOp 0x578 2 (.ADD .x1 .x0 .x18) = true := by decide +kernel

private theorem feMul_pure_checks :
    checkHalfSpecs 0x234 [(2, ⟨.ADD .x12 .x0 .x11⟩)] = true ∧
    checkHalfSpecs 0x236 [(2, ⟨.JAL .x0 (.int64 6)⟩)] = true ∧
    checkHalfSpecs 0x23a [(2, ⟨.ADD .x11 .x0 .x10⟩)] = true ∧
    checkHalfSpecs 0x244 [(2, ⟨.ADDI .x13 .x0 (.int64 0)⟩)] = true ∧
    checkHalfSpecs 0x256 [(2, ⟨.ADDI .x27 .x0 (.int64 0)⟩)] = true ∧
    checkHalfSpecs 0x55c [(4, ⟨.BEQ .x11 .x0 (.int64 8)⟩)] = true ∧
    checkHalfSpecs 0x560 [(2, ⟨.ADDI .x11 .x11 (.int64 16)⟩)] = true ∧
    checkHalfSpecs 0x562 [(2, ⟨.JAL .x0 (.int64 (-778))⟩)] = true ∧
    checkHalfSpecs 0x564 [(2, ⟨.ADD .x15 .x0 .x27⟩)] = true ∧
    checkHalfSpecs 0x57a [(2, ⟨.JAL .x0 (.int64 (-1022))⟩)] = true := by decide +kernel

private theorem feMul_pcs_pure :
    checkPcsValidPureFast [0x234] = true ∧
    checkPcsValidPureFast [0x236] = true ∧
    checkPcsValidPureFast [0x23a] = true ∧
    checkPcsValidPureFast [0x244] = true ∧
    checkPcsValidPureFast [0x256] = true ∧
    checkPcsValidPureFast [0x55c] = true ∧
    checkPcsValidPureFast [0x560] = true ∧
    checkPcsValidPureFast [0x562] = true ∧
    checkPcsValidPureFast [0x564] = true ∧
    checkPcsValidPureFast [0x57a] = true := by decide +kernel

/-- Exact secret-independent PC trace of `fe_mul` (`0x23c..`, 769 steps). -/
noncomputable def feMulPcs : List (BitVec 32) :=
  [0x23c#32, 0x23e#32, 0x240#32, 0x242#32, 0x244#32,
   0x246#32, 0x248#32, 0x24a#32, 0x24c#32, 0x24e#32, 0x250#32, 0x252#32, 0x254#32, 0x256#32] ++
  shPassPcs ++ montRed4Pcs ++
  [0x55c#32, 0x560#32, 0x562#32] ++
  shPassPcs ++ montRed4Pcs ++
  [0x55c#32, 0x564#32, 0x566#32, 0x568#32, 0x56a#32, 0x56c#32, 0x56e#32, 0x570#32,
   0x572#32, 0x574#32, 0x576#32, 0x578#32, 0x57a#32] ++
  lazyFoldAddPcs

/-- Exact PC trace of `fe_mul_ip` (`0x23a..`, 770 steps). -/
noncomputable def feMulIpPcs : List (BitVec 32) := 0x23a#32 :: feMulPcs

/-- Exact PC trace of `fe_sqr` (`0x234..`, 771 steps). -/
noncomputable def feSqrPcs : List (BitVec 32) := 0x234#32 :: 0x236#32 :: feMulPcs

theorem feMulPcs_length : feMulPcs.length = 769 := by
  simp only [feMulPcs, List.length_append, List.length_cons, List.length_nil,
    shPassPcs_length, montRed4Pcs_length, lazyFoldAddPcs_length]

theorem feMulIpPcs_length : feMulIpPcs.length = 770 := by
  simp only [feMulIpPcs, List.length_cons, feMulPcs_length]

theorem feSqrPcs_length : feSqrPcs.length = 771 := by
  simp only [feSqrPcs, List.length_cons, feMulPcs_length]

/-! ## 3. Prologue Helper: Stash to FIFO2 + Zero-Fill FIFO0 (`0x23c..0x258`, 14 Steps) -/

private theorem feMul_prologue_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    (hrel : XyzzRel c₀ sh₀ regs st 0x23c)
    (hf0 : (sh₀.fifos.get 0).entries = [])
    (hf2 : (sh₀.fifos.get 2).entries = []) :
    ∃ c₁ sh₁ r₁ ops,
      (∀ clks : List (BitVec 30), clks.length = 14 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops
          [0x23c#32, 0x23e#32, 0x240#32, 0x242#32, 0x244#32,
           0x246#32, 0x248#32, 0x24a#32, 0x24c#32, 0x24e#32,
           0x250#32, 0x252#32, 0x254#32, 0x256#32]) ∧
      XyzzRel c₁ sh₁ r₁ st 0x258 ∧
      r₁.get .x11 = regs.get .x11 ∧ r₁.get .x12 = regs.get .x12 ∧
      r₁.get .x2 = regs.get .x2 ∧ r₁.get .x27 = 0#32 ∧
      (sh₁.fifos.get 0).entries = [0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32] ∧
      (sh₁.fifos.get 2).entries = [regs.get .x11, 0#32, regs.get .x10, regs.get .x1] ∧
      (∀ fid : FifoId, fid ≠ 0 → fid ≠ 2 → sh₁.fifos.get fid = sh₀.fifos.get fid) := by
  have hio := feMul_io_checks
  have hp := feMul_pure_checks
  have hpp := feMul_pcs_pure
  -- 4 FIFO2 pushes: a1, 0, a0, ra
  obtain ⟨c0, sh0', e0, r0, f2_0, o0⟩ := xyzz_fifoPush_ex (fid := 2) hio.1 (by decide) (by decide)
    hrel (by simp [hf2, bioFifoDepth])
  obtain ⟨c1, sh1', e1, r1, f2_1, o1⟩ := xyzz_fifoPush_zero_ex (fid := 2) hio.2.1 (by decide) r0
    (by simp [f2_0, hf2, bioFifoDepth])
  obtain ⟨c2, sh2', e2, r2, f2_2, o2⟩ := xyzz_fifoPush_ex (fid := 2) hio.2.2.1 (by decide)
    (by decide) r1 (by simp [f2_1, f2_0, hf2, bioFifoDepth])
  obtain ⟨c3, sh3', e3, r3, f2_3, o3⟩ := xyzz_fifoPush_ex (fid := 2) hio.2.2.2.1 (by decide)
    (by decide) r2 (by simp [f2_2, f2_1, f2_0, hf2, bioFifoDepth])
  -- `li a3, 0` (`0x244`)
  have hx244 : execPureBlock regs st 0x244 [(2, ⟨.ADDI .x13 .x0 (.int64 0)⟩)] =
      some (regs.set .x13 0#32, st, [.fetch 0x244#32 2]) := by
    simp only [execPureBlock, execPureOp, RegFile.get_x0, List.append_nil]
    rfl
  obtain ⟨c4, sh4, e4, r4, hfif4⟩ := xyzz_exec_pureBlock (pcEnd := 0x246) r3
    (by decide) (by decide) (by decide) (by decide) hp.2.2.2.1 hpp.2.2.2.1 hx244
  let rg4 := regs.set .x13 0#32
  have hrg4_13 : rg4.get .x13 = 0#32 := by simp [rg4, RegFile.get_set_same]
  have hf0_4 : (sh4.fifos.get 0).entries = [] := by
    rw [hfif4, o3 0 (by decide), o2 0 (by decide), o1 0 (by decide), o0 0 (by decide), hf0]
  -- 8 FIFO0 pushes of `a3 = 0` (`0x246..0x256`)
  obtain ⟨q0, t0, p0, rp0, f0_0, op0⟩ := xyzz_fifoPush_ex (fid := 0) hio.2.2.2.2.1 (by decide)
    (by decide) r4 (by simp [hf0_4, bioFifoDepth])
  obtain ⟨q1, t1, p1, rp1, f0_1, op1⟩ := xyzz_fifoPush_ex (fid := 0) hio.2.2.2.2.2.1 (by decide)
    (by decide) rp0 (by simp [f0_0, hf0_4, bioFifoDepth])
  obtain ⟨q2, t2, p2, rp2, f0_2, op2⟩ := xyzz_fifoPush_ex (fid := 0) hio.2.2.2.2.2.2.1 (by decide)
    (by decide) rp1 (by simp [f0_1, f0_0, hf0_4, bioFifoDepth])
  obtain ⟨q3, t3, p3, rp3, f0_3, op3⟩ := xyzz_fifoPush_ex (fid := 0) hio.2.2.2.2.2.2.2.1
    (by decide) (by decide) rp2 (by simp [f0_2, f0_1, f0_0, hf0_4, bioFifoDepth])
  obtain ⟨q4, t4, p4, rp4, f0_4, op4⟩ := xyzz_fifoPush_ex (fid := 0) hio.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) rp3 (by simp [f0_3, f0_2, f0_1, f0_0, hf0_4, bioFifoDepth])
  obtain ⟨q5, t5, p5, rp5, f0_5, op5⟩ := xyzz_fifoPush_ex (fid := 0) hio.2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) rp4 (by simp [f0_4, f0_3, f0_2, f0_1, f0_0, hf0_4, bioFifoDepth])
  obtain ⟨q6, t6, p6, rp6, f0_6, op6⟩ := xyzz_fifoPush_ex (fid := 0) hio.2.2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) rp5 (by simp [f0_5, f0_4, f0_3, f0_2, f0_1, f0_0, hf0_4, bioFifoDepth])
  obtain ⟨q7, t7, p7, rp7, f0_7, op7⟩ := xyzz_fifoPush_ex (fid := 0) hio.2.2.2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) rp6
    (by simp [f0_6, f0_5, f0_4, f0_3, f0_2, f0_1, f0_0, hf0_4, bioFifoDepth])
  -- `li x27, 0` (`0x256`)
  have hx256 : execPureBlock rg4 st 0x256 [(2, ⟨.ADDI .x27 .x0 (.int64 0)⟩)] =
      some (rg4.set .x27 0#32, st, [.fetch 0x256#32 2]) := by
    simp only [execPureBlock, execPureOp, RegFile.get_x0, List.append_nil]
    rfl
  obtain ⟨cF, shF, eF, rF, hfifF⟩ := xyzz_exec_pureBlock (pcEnd := 0x258) rp7
    (by decide) (by decide) (by decide) (by decide) hp.2.2.2.2.1 hpp.2.2.2.2.1 hx256
  refine ⟨cF, shF, rg4.set .x27 0#32,
    [.fifoPush 2 (regs.get .x11), .fifoPush 2 0#32, .fifoPush 2 (regs.get .x10),
     .fifoPush 2 (regs.get .x1), .fifoPush 0 0#32, .fifoPush 0 0#32, .fifoPush 0 0#32,
     .fifoPush 0 0#32, .fifoPush 0 0#32, .fifoPush 0 0#32, .fifoPush 0 0#32, .fifoPush 0 0#32],
    fun clks hcl => ?_, rF,
    by simp [rg4, RegFile.get_set_of_ne], by simp [rg4, RegFile.get_set_of_ne],
    by simp [rg4, RegFile.get_set_of_ne], by simp [RegFile.get_set_same],
    by rw [hfifF, f0_7, f0_6, f0_5, f0_4, f0_3, f0_2, f0_1, f0_0, hf0_4, hrg4_13]; rfl,
    by rw [hfifF, op7 2 (by decide), op6 2 (by decide), op5 2 (by decide), op4 2 (by decide),
        op3 2 (by decide), op2 2 (by decide), op1 2 (by decide), op0 2 (by decide), hfif4,
        f2_3, f2_2, f2_1, f2_0, hf2]; rfl,
    fun fid h0 h2 => by
      rw [hfifF, op7 fid h0, op6 fid h0, op5 fid h0, op4 fid h0, op3 fid h0, op2 fid h0,
        op1 fid h0, op0 fid h0, hfif4, o3 fid h2, o2 fid h2, o1 fid h2, o0 fid h2]⟩
  match clks, hcl with
  | [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13], _ =>
    have hcomp := (((((((((((((e0 k0).trans (e1 k1)).trans (e2 k2)).trans (e3 k3)).trans
      (e4 [k4] rfl)).trans (p0 k5)).trans (p1 k6)).trans (p2 k7)).trans (p3 k8)).trans
      (p4 k9)).trans (p5 k10)).trans (p6 k11)).trans (p7 k12)).trans (eF [k13] rfl)
    have hP4 : (blockPcs 0x244 [(2, ⟨.ADDI .x13 .x0 (.int64 0)⟩)]).map (BitVec.ofNat 32) =
        [0x244#32] := rfl
    have hP13 : (blockPcs 0x256 [(2, ⟨.ADDI .x27 .x0 (.int64 0)⟩)]).map (BitVec.ofNat 32) =
        [0x256#32] := rfl
    rw [hP4, hP13, hrg4_13] at hcomp
    simpa only [List.nil_append, List.append_nil, List.append_assoc, List.cons_append] using hcomp

/-! ## 4. Full `fe_mul` (`0x23c`), `fe_mul_ip` (`0x23a`), `fe_sqr` (`0x234`) -/

/-- Full `XyzzExec` spec for `fe_mul(a0=dst, a1=src1, a2=s2)` (`0x23c..`, 769 steps):
alias-safe 2×4-limb CIOS Montgomery multiplication producing `feLazyMul (evalStack8 st src1)
(s2.eval st) < 2^256`, congruent to `montMul` mod `p256`, with secret-independent `feMulPcs`. -/
theorem feMul_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {dst src1 raPc : Nat} {s2 : MemSrc}
    (hdst : dst + 8 ≤ 65) (hsrc1 : src1 + 8 ≤ 65)
    (hraLt : raPc < 2780) (hraEv : raPc % 2 = 0)
    (hrel₀ : XyzzRel c₀ sh₀ regs st 0x23c)
    (ha0 : regs.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst))
    (ha1 : regs.get .x11 = 0x0efc#32 + BitVec.ofNat 32 (4 * src1))
    (ha2 : regs.get .x12 = s2.baseAddr)
    (hra : regs.get .x1 = BitVec.ofNat 32 raPc)
    (hf0 : (sh₀.fifos.get 0).entries = [])
    (hf2 : (sh₀.fifos.get 2).entries = []) :
    ∃ c₁ sh₁ regs₁ outWs ops,
      outWs.length = 8 ∧
      evalWords32 outWs = feLazyMul (evalStack8 st src1 hsrc1) (s2.eval st) ∧
      (∀ clks : List (BitVec 30), clks.length = 769 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops feMulPcs) ∧
      XyzzRel c₁ sh₁ regs₁ (stackWriteSlice st dst outWs) raPc ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x10 → regs₁.get r = regs.get r) ∧
      (sh₁.fifos.get 0).entries = [] ∧
      (sh₁.fifos.get 2).entries = [] ∧
      (∀ fid : FifoId, fid ≠ 0 → fid ≠ 2 → sh₁.fifos.get fid = sh₀.fifos.get fid) := by
  have hio := feMul_io_checks
  have hp := feMul_pure_checks
  have hpp := feMul_pcs_pure
  -- Stage 1: prologue (`0x23c..0x258`, 14 steps)
  obtain ⟨c1, sh1, r1, ops1, hEx1, hrel1, h1_11, h1_12, h1_2, h1_27, hf0_1, hf2_1, ho1⟩ :=
    feMul_prologue_exec hrel₀ hf0 hf2
  -- Stage 2: Pass 1 (`0x258..0x460`, 272 steps)
  obtain ⟨c2, sh2, r2, s0, s1, s2v, s3, s4, s5, s6, s7, s8, s9, s10, s11, ops2, hAr2, hEx2,
    hrel2, h2_5, h2_6, h2_7, h2_26, h2_12, hp2, hf0_2, ho2⟩ :=
    e14ShPass_exec (aOff := src1) (s2 := s2) (by omega) hrel1
      (by rw [h1_11, ha1]) (by rw [h1_12, ha2]) hf0_1
  -- Stage 3: MontRed4 #1 (`0x460..0x55c`, 84 steps)
  have h2_27 : r2.get .x27 = 0#32 := by rw [hp2 .x27 (Or.inr rfl), h1_27]
  have hf2_2 : (sh2.fifos.get 2).entries =
      [regs.get .x11, 0#32, regs.get .x10, regs.get .x1] := by
    rw [ho2 2 (by decide), hf2_1]
  obtain ⟨c3, sh3, r3, w0, w1, w2, w3, w4, w5, w6, w7, w8_1, ops3, hAr3, hEx3, hrel3,
    h3_11, h3_27, hp3, hf0_3, hf2_3, ho3⟩ :=
    montRed4_exec (hw8p := by decide) hrel2 h2_5 h2_6 h2_7 h2_26 h2_27 hf0_2 hf2_2
  -- Arithmetic connection for Pass 1: `W1 = feLazyMulPass1 A B`, `w8_1 ≤ 1`
  have hSplit := evalStack8_split4 st src1 hsrc1
  have hZ0 : evalWords32 [0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32] = 0 := by decide
  have hW1eq : evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] + 2 ^ 256 * w8_1.toNat =
      feLazyMulPass1 (evalStack8 st src1 hsrc1) (s2.eval st) := by
    rw [hAr3, hAr2, hZ0, Nat.zero_add, hSplit.1]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.add_zero]
    rfl
  have hw8_1_le : w8_1.toNat ≤ 2 := by
    have ⟨_, hdiv⟩ := feLazyMulPass1_le_max (a := evalStack8 st src1 hsrc1) (s2.eval_lt st)
    have hlt : evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] < 2 ^ 256 := evalWords32_8_lt rfl
    omega
  -- Stage 4: Loop-back (`0x55c..0x564`, 3 steps: beqz not taken, addi a1 16, j 0x258)
  have hfd55c := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hp.2.2.2.2.2.1).1
  have ha1Ne : regs.get .x11 ≠ 0#32 := by
    rw [ha1]
    intro heq
    have h1 := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
    omega
  have hbr1 := ct_step_branch (d := ⟨r3, mkXyzzKgMem st, {}⟩) (tgt := 0x564) (taken := false)
    (by decide) (by decide) (by decide) hfd55c
    (Or.inl ⟨.x11, .x0, 8, rfl, by simp [h3_11, RegFile.get_x0, ha1Ne], by decide⟩)
  have hbr1P : checkLeakValidPure [.fetch 0x55c#32 4, .branch false] = true :=
    checkLeakValidPure_of_fetch_mem hpp.2.2.2.2.2.1 (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> first | decide | trivial)
  obtain ⟨c4a, sh4a, hEx4a, hrel4a, hfif4a⟩ := xyzzExec_of_ctReach hrel3 hbr1 hbr1P
    (by decide) (by decide)
  have hadd16 : 0x0efc#32 + BitVec.ofNat 32 (4 * src1) + (16 : Int64).toBitVec.setWidth 32 =
      0x0efc#32 + BitVec.ofNat 32 (4 * (src1 + 4)) := by
    have h16 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
    rw [h16]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hx560 : execPureBlock r3 st 0x560 [(2, ⟨.ADDI .x11 .x11 (.int64 16)⟩)] =
      some (r3.set .x11 (0x0efc#32 + BitVec.ofNat 32 (4 * (src1 + 4))), st,
        [.fetch 0x560#32 2]) := by
    simp only [execPureBlock, execPureOp, h3_11, ha1, hadd16, List.append_nil]
  obtain ⟨c4b, sh4b, hEx4b, hrel4b, hfif4b⟩ := xyzz_exec_pureBlock (pcEnd := 0x562) hrel4a
    (by decide) (by decide) (by decide) (by decide) hp.2.2.2.2.2.2.1 hpp.2.2.2.2.2.2.1 hx560
  let r4b := r3.set .x11 (0x0efc#32 + BitVec.ofNat 32 (4 * (src1 + 4)))
  obtain ⟨c4c, sh4c, hEx4c, hrel4c, hfif4c⟩ := xyzz_step_j (tgt := 0x258) (Or.inl rfl)
    (by decide) (by decide) (by decide) (by decide) hp.2.2.2.2.2.2.2.1 hpp.2.2.2.2.2.2.2.1
    (by decide) hrel4b
  -- Stage 5: Pass 2 (`0x258..0x460`, 272 steps)
  have hr4b12 : r4b.get .x12 = s2.baseAddr := by
    simp [r4b, RegFile.get_set_of_ne, hp3 .x12 (by simp), h2_12]
  obtain ⟨c5, sh5, r5, t0, t1, t2v, t3, t4, t5, t6, t7, t8, t9, t10, t11, ops5, hAr5, hEx5,
    hrel5, h5_5, h5_6, h5_7, h5_26, _, hp5, hf0_5, ho5⟩ :=
    e14ShPass_exec (aOff := src1 + 4) (s2 := s2) (by omega) hrel4c
      (by simp [RegFile.get_set_same]) hr4b12
      (by rw [hfif4c, hfif4b, hfif4a, hf0_3])
  -- Stage 6: MontRed4 #2 (`0x460..0x55c`, 84 steps)
  have h5_27 : r5.get .x27 = w8_1 := by
    rw [hp5 .x27 (Or.inr rfl)]
    simp [RegFile.get_set_of_ne, h3_27]
  have hf2_5 : (sh5.fifos.get 2).entries = [0#32, regs.get .x10, regs.get .x1] := by
    rw [ho5 2 (by decide), hfif4c, hfif4b, hfif4a, hf2_3]
  obtain ⟨c6, sh6, r6, u0, u1, u2, u3, u4, u5, u6, u7, w8_2, ops6, hAr6, hEx6, hrel6,
    h6_11, h6_27, hp6, hf0_6, hf2_6, ho6⟩ :=
    montRed4_exec (hw8p := hw8_1_le) hrel5 h5_5 h5_6 h5_7 h5_26 h5_27 hf0_5 hf2_5
  -- Arithmetic connection for Pass 2: `U2 = feLazyMulPass2 A B`, `w8_2 ≤ 1`
  have hU2eq : evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] + 2 ^ 256 * w8_2.toNat =
      feLazyMulPass2 (evalStack8 st src1 hsrc1) (s2.eval st) := by
    rw [hAr6, hAr5, hSplit.2]
    have hre : evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] +
        evalStack8 st src1 hsrc1 / 2 ^ 128 * s2.eval st + 2 ^ 256 * w8_1.toNat =
        evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] + 2 ^ 256 * w8_1.toNat +
        evalStack8 st src1 hsrc1 / 2 ^ 128 * s2.eval st := by omega
    rw [hre, hW1eq]
    rfl
  have hU2lt : evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] < 2 ^ 256 := evalWords32_8_lt rfl
  have hU2mod : feLazyMulPass2 (evalStack8 st src1 hsrc1) (s2.eval st) % 2 ^ 256 =
      evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] := by
    rw [← hU2eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hU2lt]
  have hU2div : feLazyMulPass2 (evalStack8 st src1 hsrc1) (s2.eval st) / 2 ^ 256 = w8_2.toNat := by
    rw [← hU2eq, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 256),
      Nat.div_eq_of_lt hU2lt, Nat.zero_add]
  have hMulSpec := feLazyMul_spec (evalStack8_lt st src1 hsrc1) (s2.eval_lt st)
  have hw8_2_le3 : w8_2.toNat ≤ 3 := by
    have ⟨_, _, hd⟩ := feLazyMulPass2_le_max (evalStack8_lt st src1 hsrc1) (s2.eval_lt st)
    omega
  -- Stage 7: Exit branch (`0x55c` taken -> `0x564`, 1 step)
  have hbr2 := ct_step_branch (d := ⟨r6, mkXyzzKgMem st, {}⟩) (tgt := 0x564) (taken := true)
    (by decide) (by decide) (by decide) hfd55c
    (Or.inl ⟨.x11, .x0, 8, rfl, by simp [h6_11, RegFile.get_x0], by decide⟩)
  have hbr2P : checkLeakValidPure [.fetch 0x55c#32 4, .branch true] = true :=
    checkLeakValidPure_of_fetch_mem hpp.2.2.2.2.2.1 (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> first | decide | trivial)
  obtain ⟨c7a, sh7a, hEx7a, hrel7a, hfif7a⟩ := xyzzExec_of_ctReach hrel6 hbr2 hbr2P
    (by decide) (by decide)
  -- Stage 8: `.Le14_done` (`0x564..0x57c`: mv a5 x27, pop8 FIFO0, pop a0/ra FIFO2, j 0x17c)
  have hx564 : execPureBlock r6 st 0x564 [(2, ⟨.ADD .x15 .x0 .x27⟩)] =
      some (r6.set .x15 w8_2, st, [.fetch 0x564#32 2]) := by
    simp only [execPureBlock, execPureOp, RegFile.get_x0, h6_27, BitVec.zero_add, List.append_nil]
  obtain ⟨c7b, sh7b, hEx7b, hrel7b, hfif7b⟩ := xyzz_exec_pureBlock (pcEnd := 0x566) hrel7a
    (by decide) (by decide) (by decide) (by decide) hp.2.2.2.2.2.2.2.2.1 hpp.2.2.2.2.2.2.2.2.1 hx564
  let r7b := r6.set .x15 w8_2
  obtain ⟨c8, sh8, r8, hEx8, hrel8, h8_8, h8_9, h8_3, h8_4, h8_26, h8_27, h8_11, h8_12,
    hp8, hf0_8, ho8⟩ := xyzz_pop8_fifo0_to_regs (pc0 := 0x566) (by decide)
    hio.2.2.2.2.2.2.2.2.2.2.2.2.1 hio.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hio.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hio.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hio.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hio.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hio.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hio.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hrel7b (by rw [hfif7b, hfif7a, hf0_6])
  have hf2_8 : (sh8.fifos.get 2).entries = [regs.get .x10, regs.get .x1] := by
    rw [ho8 2 (by decide), hfif7b, hfif7a, hf2_6]
  obtain ⟨c9a, sh9a, ePopA0, rPopA0, f2_A0, oPopA0⟩ := xyzz_fifoPop_ex (fid := 2)
    hio.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) hrel8 hf2_8
  obtain ⟨c9b, sh9b, ePopRa, rPopRa, f2_Ra, oPopRa⟩ := xyzz_fifoPop_ex (fid := 2)
    hio.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide) (by decide) (by decide) rPopA0 f2_A0
  let r9 := (r8.set .x10 (regs.get .x10)).set .x1 (regs.get .x1)
  obtain ⟨c10, sh10, hEx10, hrel10, hfif10⟩ := xyzz_step_j (tgt := 0x17c) (Or.inl rfl)
    (by decide) (by decide) (by decide) (by decide) hp.2.2.2.2.2.2.2.2.2 hpp.2.2.2.2.2.2.2.2.2
    (by decide) rPopRa
  -- Stage 9: `.Llazy_fold_add_reg` (`0x17c..0x1d8`, 27 steps)
  have hr9_15 : r9.get .x15 = w8_2 := by
    simp only [r9, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [hp8 .x15 (by decide)]
    simp [RegFile.get_set_same]
  obtain ⟨regs₁, outWs, Lfold, hOutLen, hOutEv, hpresF, hLFp, hLFpcs, hctF⟩ :=
    lazyFoldAdd_ct (regs := r9) (st := st) (csrs := {}) hdst hraLt hraEv
      (by simp [r9, RegFile.get_set_of_ne, RegFile.get_set_same, ha0])
      (by simp [r9, RegFile.get_set_same, hra]) (by rw [hr9_15]; exact hw8_2_le3)
  obtain ⟨c11, sh11, hEx11, hrel11, hfif11⟩ := xyzzExec_of_ctReach hrel10 hctF hLFp hraLt hraEv
  have hOutFinal : evalWords32 outWs = feLazyMul (evalStack8 st src1 hsrc1) (s2.eval st) := by
    have hr9limbs : [r9.get .x8, r9.get .x9, r9.get .x3, r9.get .x4,
        r9.get .x26, r9.get .x27, r9.get .x11, r9.get .x12] =
        [u0, u1, u2, u3, u4, u5, u6, u7] := by
      simp [r9, RegFile.get_set_of_ne, h8_8, h8_9, h8_3, h8_4, h8_26, h8_27, h8_11, h8_12]
    rw [hOutEv, hr9limbs, hr9_15, ← hU2mod, ← hU2div]
    exact Nat.mod_eq_of_lt hMulSpec.1
  have hpresAll : ∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x10 → regs₁.get r = regs.get r := by
    intro r hr
    rw [hpresF r hr]
    rcases hr with rfl | rfl | rfl
    · simp only [r9, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
      rw [hp8 .x2 (by decide)]
      simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
      rw [hp6 .x2 (by simp), hp5 .x2 (Or.inl rfl)]
      simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
      rw [hp3 .x2 (by simp), hp2 .x2 (Or.inl rfl), h1_2]
    · simp [r9, RegFile.get_set_same]
    · simp [r9, RegFile.get_set_of_ne, RegFile.get_set_same]
  refine ⟨c11, sh11, regs₁, outWs,
    ops1 ++ ops2 ++ ops3 ++ ops5 ++ ops6 ++
      [u0, u1, u2, u3, u4, u5, u6, u7].map (fun v => .fifoPop 0 v) ++
      [.fifoPop 2 (regs.get .x10), .fifoPop 2 (regs.get .x1)],
    hOutLen, hOutFinal, fun clks hcl => ?_, hrel11, hpresAll,
    by rw [hfif11, hfif10, oPopRa 0 (by decide), oPopA0 0 (by decide), hf0_8],
    by rw [hfif11, hfif10, f2_Ra],
    fun fid h0 h2 => by
      rw [hfif11, hfif10, oPopRa fid h2, oPopA0 fid h2, ho8 fid h0, hfif7b, hfif7a,
        ho6 fid h0 h2, ho5 fid h0, hfif4c, hfif4b, hfif4a, ho3 fid h0 h2, ho2 fid h0,
        ho1 fid h0 h2]⟩
  -- Compose all 15 execution stages
  have hsp : clks = clks.take 14 ++ (clks.drop 14).take 272 ++ (clks.drop 286).take 84 ++
      [clks[370]'(by omega)] ++ [clks[371]'(by omega)] ++ [clks[372]'(by omega)] ++
      (clks.drop 373).take 272 ++ (clks.drop 645).take 84 ++ [clks[729]'(by omega)] ++
      [clks[730]'(by omega)] ++ (clks.drop 731).take 8 ++ [clks[739]'(by omega)] ++
      [clks[740]'(by omega)] ++ [clks[741]'(by omega)] ++ clks.drop 742 := by
    have ht : ∀ a b : Nat, clks.drop a = (clks.drop a).take b ++ clks.drop (a + b) := fun a b => by
      simpa only [List.drop_drop] using (List.take_append_drop b (clks.drop a)).symm
    have hdrop : ∀ (n : Nat) (hn : n < clks.length),
      clks.drop n = clks[n]'hn :: clks.drop (n + 1) :=
      fun _ hn => List.drop_eq_getElem_cons hn
    have hch : clks.drop 0 = (clks.drop 0).take 14 ++ ((clks.drop 14).take 272 ++
        ((clks.drop 286).take 84 ++ (clks[370]'(by omega) :: clks[371]'(by omega) ::
        clks[372]'(by omega) :: ((clks.drop 373).take 272 ++ ((clks.drop 645).take 84 ++
        (clks[729]'(by omega) :: clks[730]'(by omega) :: ((clks.drop 731).take 8 ++
        (clks[739]'(by omega) :: clks[740]'(by omega) :: clks[741]'(by omega) ::
        clks.drop 742)))))))) := by
      conv =>
        lhs
        rw [ht 0 14, ht 14 272, ht 286 84, hdrop 370 (by omega), hdrop 371 (by omega),
          hdrop 372 (by omega), ht 373 272, ht 645 84, hdrop 729 (by omega), hdrop 730 (by omega),
          ht 731 8, hdrop 739 (by omega), hdrop 740 (by omega), hdrop 741 (by omega)]
    simpa only [List.drop_zero, List.append_assoc, List.cons_append, List.nil_append] using hch
  rw [hsp]
  have z1 := hEx1 (clks.take 14) (by simp [hcl])
  have z2 := hEx2 ((clks.drop 14).take 272) (by simp [hcl])
  have z3 := hEx3 ((clks.drop 286).take 84) (by simp [hcl])
  have z4a := hEx4a [clks[370]'(by omega)] rfl
  have z4b := hEx4b [clks[371]'(by omega)] rfl
  have z4c := hEx4c (clks[372]'(by omega))
  have z5 := hEx5 ((clks.drop 373).take 272) (by simp [hcl])
  have z6 := hEx6 ((clks.drop 645).take 84) (by simp [hcl])
  have z7a := hEx7a [clks[729]'(by omega)] rfl
  have z7b := hEx7b [clks[730]'(by omega)] rfl
  have z8 := hEx8 ((clks.drop 731).take 8) (by simp [hcl])
  have z9a := ePopA0 (clks[739]'(by omega))
  have z9b := ePopRa (clks[740]'(by omega))
  have z10 := hEx10 (clks[741]'(by omega))
  have z11 := hEx11 (clks.drop 742) (by rw [hLFpcs, lazyFoldAddPcs_length]; simp [hcl])
  have hcomp := (((((((((((((z1.trans z2).trans z3).trans z4a).trans z4b).trans z4c).trans
    z5).trans z6).trans z7a).trans z7b).trans z8).trans z9a).trans z9b).trans z10).trans z11
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd, hLFpcs] at hcomp
  have hPa : fetchPcsOfLeak [.fetch 0x55c#32 4, .branch false] = [0x55c#32] := rfl
  have hPb : (blockPcs 0x560 [(2, ⟨.ADDI .x11 .x11 (.int64 16)⟩)]).map (BitVec.ofNat 32) =
      [0x560#32] := rfl
  have hPc : fetchPcsOfLeak [.fetch 0x55c#32 4, .branch true] = [0x55c#32] := rfl
  have hPd : (blockPcs 0x564 [(2, ⟨.ADD .x15 .x0 .x27⟩)]).map (BitVec.ofNat 32) =
      [0x564#32] := rfl
  have hPe : [0x566, 0x568, 0x56a, 0x56c, 0x56e, 0x570, 0x572, 0x574].map (BitVec.ofNat 32) =
      [0x566#32, 0x568#32, 0x56a#32, 0x56c#32, 0x56e#32, 0x570#32, 0x572#32, 0x574#32] := rfl
  rw [hPa, hPb, hPc, hPd, hPe] at hcomp
  simpa only [feMulPcs, List.nil_append, List.append_nil, List.append_assoc, List.cons_append]
    using hcomp

/-- Full `XyzzExec` spec for `fe_mul_ip(a0=dst/src1, a2=s2)` (`0x23a..`, 770 steps). -/
theorem feMulIp_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {dst raPc : Nat} {s2 : MemSrc}
    (hdst : dst + 8 ≤ 65)
    (hraLt : raPc < 2780) (hraEv : raPc % 2 = 0)
    (hrel₀ : XyzzRel c₀ sh₀ regs st 0x23a)
    (ha0 : regs.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst))
    (ha2 : regs.get .x12 = s2.baseAddr)
    (hra : regs.get .x1 = BitVec.ofNat 32 raPc)
    (hf0 : (sh₀.fifos.get 0).entries = [])
    (hf2 : (sh₀.fifos.get 2).entries = []) :
    ∃ c₁ sh₁ regs₁ outWs ops,
      outWs.length = 8 ∧
      evalWords32 outWs = feLazyMul (evalStack8 st dst hdst) (s2.eval st) ∧
      (∀ clks : List (BitVec 30), clks.length = 770 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops feMulIpPcs) ∧
      XyzzRel c₁ sh₁ regs₁ (stackWriteSlice st dst outWs) raPc ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x10 → regs₁.get r = regs.get r) ∧
      (sh₁.fifos.get 0).entries = [] ∧
      (sh₁.fifos.get 2).entries = [] ∧
      (∀ fid : FifoId, fid ≠ 0 → fid ≠ 2 → sh₁.fifos.get fid = sh₀.fifos.get fid) := by
  have hp := feMul_pure_checks
  have hpp := feMul_pcs_pure
  have hx23a : execPureBlock regs st 0x23a [(2, ⟨.ADD .x11 .x0 .x10⟩)] =
      some (regs.set .x11 (regs.get .x10), st, [.fetch 0x23a#32 2]) := by
    simp only [execPureBlock, execPureOp, RegFile.get_x0, BitVec.zero_add, List.append_nil]
  obtain ⟨cA, shA, hExA, hrelA, hfifA⟩ := xyzz_exec_pureBlock (pcEnd := 0x23c) hrel₀
    (by decide) (by decide) (by decide) (by decide) hp.2.2.1 hpp.2.2.1 hx23a
  obtain ⟨c₁, sh₁, regs₁, outWs, ops, hLen, hEv, hExB, hrel₁, hpres, hf0', hf2', ho'⟩ :=
    feMul_exec (s2 := s2) hdst hdst hraLt hraEv hrelA
      (by simp [RegFile.get_set_of_ne, ha0]) (by simp [RegFile.get_set_same, ha0])
      (by simp [RegFile.get_set_of_ne, ha2]) (by simp [RegFile.get_set_of_ne, hra])
      (by rw [hfifA, hf0]) (by rw [hfifA, hf2])
  refine ⟨c₁, sh₁, regs₁, outWs, ops, hLen, hEv, fun clks hcl => ?_, hrel₁,
    fun r hr => by
      rw [hpres r hr]
      rcases hr with rfl | rfl | rfl <;> simp [RegFile.get_set_of_ne],
    hf0', hf2', fun fid h0 h2 => by rw [ho' fid h0 h2, hfifA]⟩
  match clks, hcl with
  | k0 :: rest, hlen =>
    have hcomp := (hExA [k0] rfl).trans (hExB rest (by simpa using hlen))
    have hP : (blockPcs 0x23a [(2, ⟨.ADD .x11 .x0 .x10⟩)]).map (BitVec.ofNat 32) =
        [0x23a#32] := rfl
    rw [hP] at hcomp
    simpa only [feMulIpPcs, List.nil_append, List.cons_append] using hcomp

/-- Full `XyzzExec` spec for `fe_sqr(a0=dst, a1=src)` (`0x234..`, 771 steps). -/
theorem feSqr_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {dst src raPc : Nat}
    (hdst : dst + 8 ≤ 65) (hsrc : src + 8 ≤ 65)
    (hraLt : raPc < 2780) (hraEv : raPc % 2 = 0)
    (hrel₀ : XyzzRel c₀ sh₀ regs st 0x234)
    (ha0 : regs.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst))
    (ha1 : regs.get .x11 = 0x0efc#32 + BitVec.ofNat 32 (4 * src))
    (hra : regs.get .x1 = BitVec.ofNat 32 raPc)
    (hf0 : (sh₀.fifos.get 0).entries = [])
    (hf2 : (sh₀.fifos.get 2).entries = []) :
    ∃ c₁ sh₁ regs₁ outWs ops,
      outWs.length = 8 ∧
      evalWords32 outWs = feLazyMul (evalStack8 st src hsrc) (evalStack8 st src hsrc) ∧
      (∀ clks : List (BitVec 30), clks.length = 771 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops feSqrPcs) ∧
      XyzzRel c₁ sh₁ regs₁ (stackWriteSlice st dst outWs) raPc ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x10 → regs₁.get r = regs.get r) ∧
      (sh₁.fifos.get 0).entries = [] ∧
      (sh₁.fifos.get 2).entries = [] ∧
      (∀ fid : FifoId, fid ≠ 0 → fid ≠ 2 → sh₁.fifos.get fid = sh₀.fifos.get fid) := by
  have hp := feMul_pure_checks
  have hpp := feMul_pcs_pure
  have hx234 : execPureBlock regs st 0x234 [(2, ⟨.ADD .x12 .x0 .x11⟩)] =
      some (regs.set .x12 (regs.get .x11), st, [.fetch 0x234#32 2]) := by
    simp only [execPureBlock, execPureOp, RegFile.get_x0, BitVec.zero_add, List.append_nil]
  obtain ⟨cA, shA, hExA, hrelA, hfifA⟩ := xyzz_exec_pureBlock (pcEnd := 0x236) hrel₀
    (by decide) (by decide) (by decide) (by decide) hp.1 hpp.1 hx234
  obtain ⟨cB, shB, hExB, hrelB, hfifB⟩ := xyzz_step_j (tgt := 0x23c) (Or.inl rfl)
    (by decide) (by decide) (by decide) (by decide) hp.2.1 hpp.2.1 (by decide) hrelA
  obtain ⟨c₁, sh₁, regs₁, outWs, ops, hLen, hEv, hExC, hrel₁, hpres, hf0', hf2', ho'⟩ :=
    feMul_exec (s2 := .stack src hsrc) hdst hsrc hraLt hraEv hrelB
      (by simp [RegFile.get_set_of_ne, ha0]) (by simp [RegFile.get_set_of_ne, ha1])
      (by simp [RegFile.get_set_same, ha1, MemSrc.baseAddr])
      (by simp [RegFile.get_set_of_ne, hra])
      (by rw [hfifB, hfifA, hf0]) (by rw [hfifB, hfifA, hf2])
  rw [MemSrc.eval_stack] at hEv
  refine ⟨c₁, sh₁, regs₁, outWs, ops, hLen, hEv, fun clks hcl => ?_, hrel₁,
    fun r hr => by
      rw [hpres r hr]
      rcases hr with rfl | rfl | rfl <;> simp [RegFile.get_set_of_ne],
    hf0', hf2', fun fid h0 h2 => by rw [ho' fid h0 h2, hfifB, hfifA]⟩
  match clks, hcl with
  | k0 :: k1 :: rest, hlen =>
    have hcomp := ((hExA [k0] rfl).trans (hExB k1)).trans (hExC rest (by simpa using hlen))
    have hP : (blockPcs 0x234 [(2, ⟨.ADD .x12 .x0 .x11⟩)]).map (BitVec.ofNat 32) =
        [0x234#32] := rfl
    rw [hP] at hcomp
    simpa only [feSqrPcs, List.nil_append, List.cons_append] using hcomp

/-! ## 5. Uniform `XyzzExec` Wrappers for Pure Field Subroutines (`fe_sub`, `fe_cneg_p`) -/

/-- Uniform `XyzzExec` lift of `fe_sub` (`0x5bc`, 85 steps, 0 FIFO I/O). -/
theorem feSub_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {dst raPc : Nat} {s1 s2 : MemSrc}
    (hdst : dst + 8 ≤ 65)
    (hraLt : raPc < 2780) (hraEv : raPc % 2 = 0)
    (hrel₀ : XyzzRel c₀ sh₀ regs st 0x5bc)
    (ha0 : regs.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst))
    (ha1 : regs.get .x11 = s1.baseAddr)
    (ha2 : regs.get .x12 = s2.baseAddr)
    (hra : regs.get .x1 = BitVec.ofNat 32 raPc) :
    ∃ c₁ sh₁ regs₁ outWs,
      outWs.length = 8 ∧
      evalWords32 outWs = feLazySub (s1.eval st) (s2.eval st) ∧
      (∀ clks : List (BitVec 30), clks.length = 85 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ [] feSubPcs) ∧
      XyzzRel c₁ sh₁ regs₁ (stackWriteSlice st dst outWs) raPc ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x10 → regs₁.get r = regs.get r) ∧
      sh₁.fifos = sh₀.fifos := by
  obtain ⟨regs₁, outWs, L, hLen, hEv, hpres, hLp, hLpcs, hct⟩ :=
    feSub_mem_ct (csrs := {}) hdst hraLt hraEv ha0 ha1 ha2 hra
  obtain ⟨c₁, sh₁, hEx, hrel₁, hfif₁⟩ := xyzzExec_of_ctReach hrel₀ hct hLp hraLt hraEv
  refine ⟨c₁, sh₁, regs₁, outWs, hLen, hEv, fun clks hcl => ?_, hrel₁, hpres, hfif₁⟩
  rw [← hLpcs]
  exact hEx clks (by rw [hLpcs, feSubPcs_length]; exact hcl)

/-- Uniform `XyzzExec` lift of `fe_cneg_p` (`0x67c`, 37 steps, 0 FIFO I/O). -/
theorem feCnegP_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {dst raPc : Nat} {s : MemSrc} {neg : Bool}
    (hdst : dst + 8 ≤ 65) (halias : s.noAlias dst) (hlt : s.eval st < p256)
    (hraLt : raPc < 2780) (hraEv : raPc % 2 = 0)
    (hrel₀ : XyzzRel c₀ sh₀ regs st 0x67c)
    (ha0 : regs.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst))
    (ha1 : regs.get .x11 = s.baseAddr)
    (ha2 : regs.get .x12 = if neg then 1#32 else 0#32)
    (hra : regs.get .x1 = BitVec.ofNat 32 raPc) :
    ∃ c₁ sh₁ regs₁ outWs,
      outWs.length = 8 ∧
      evalWords32 outWs = feCnegP (s.eval st) neg ∧
      (∀ clks : List (BitVec 30), clks.length = 37 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ [] feCnegPPcs) ∧
      XyzzRel c₁ sh₁ regs₁ (stackWriteSlice st dst outWs) raPc ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x10 → regs₁.get r = regs.get r) ∧
      sh₁.fifos = sh₀.fifos := by
  obtain ⟨regs₁, outWs, L, hLen, hEv, hpres, hLp, hLpcs, hct⟩ :=
    feCnegP_mem_ct (csrs := {}) hdst halias hlt hraLt hraEv ha0 ha1 ha2 hra
  obtain ⟨c₁, sh₁, hEx, hrel₁, hfif₁⟩ := xyzzExec_of_ctReach hrel₀ hct hLp hraLt hraEv
  refine ⟨c₁, sh₁, regs₁, outWs, hLen, hEv, fun clks hcl => ?_, hrel₁, hpres, hfif₁⟩
  rw [← hLpcs]
  exact hEx clks (by rw [hLpcs, feCnegPPcs_length]; exact hcl)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio
