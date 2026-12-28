/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core01FeMulRed
import Kraken.RISCV.Regs
import Kraken.SeparationTactics
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Shared Core 0 & Core 1 Complete `fe_mul` (`0x01c0`) Theorem (`Ecdsa4Bio.Core01FeMulTop`)

Chains `Core01FeMulPass.c01_fe_mul_passMul`, `Core01FeMulRed.c01_fe_mul_montRed4`, and
`Core01StepKit.c01_lazy_fold_add_reg_io` into the single unified `c01_fe_mul_io` theorem for both
`p256_4core_c0` (`cid = 0`, private FIFO `x16`) and `p256_4core_c1` (`cid = 1`, private FIFO
`x17`), discharging exact Montgomery multiplication (`evalWords32 (feMulWords as_ bs) = feLazyMul
...`),
constant-time PC trace `feMulPcs`, and arbitrary input/output aliasing.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C01

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. Constant-Time PC Trace & Private-FIFO I/O Trace of `fe_mul` -/

/-- Exact secret-independent PC trace of `fe_mul` (`0x01c0` → `ret`). -/
noncomputable def feMulPcs : List (BitVec 32) :=
  [0x1c0#32, 0x1c2#32, 0x1c4#32, 0x1c6#32, 0x1c8#32,
   0x1ca#32, 0x1cc#32, 0x1ce#32, 0x1d0#32, 0x1d2#32, 0x1d4#32, 0x1d6#32, 0x1d8#32, 0x1da#32] ++
  feMulPassMulPcs ++ feMulMontRed4Pcs ++
  [0x4ea#32, 0x4ec#32, 0x4f0#32, 0x4f4#32, 0x4f6#32, 0x4f8#32] ++
  feMulPassMulPcs ++ feMulMontRed4Pcs ++
  [0x4ea#32, 0x4ec#32, 0x4f0#32, 0x4fc#32,
   0x4fe#32, 0x500#32, 0x502#32, 0x504#32, 0x506#32, 0x508#32, 0x50a#32, 0x50c#32,
   0x50e#32, 0x510#32, 0x512#32, 0x514#32] ++
  fetchPcsOfLeak (lazyFoldAddLeak 0#32 0#32)

/-- Exact private-FIFO I/O trace emitted by `fe_mul` on `fid = c01PrivFifo cid` (0 external ops). -/
def feMulIoOps (fid : FifoId) (as_ bs : List (BitVec 32)) : List BioIoOp :=
  let (s1, c1) := c1m2PassMul
    (as_.getD 0 0#32) (as_.getD 1 0#32) (as_.getD 2 0#32) (as_.getD 3 0#32)
    bs (List.replicate 8 0#32)
  let (w1, w8_1) := montRed4Words
    (s1.getD 0 0#32) (s1.getD 1 0#32) (s1.getD 2 0#32) (s1.getD 3 0#32)
    (s1.getD 4 0#32) (s1.getD 5 0#32) (s1.getD 6 0#32) (s1.getD 7 0#32)
    (c1.getD 0 0#32) (c1.getD 1 0#32) (c1.getD 2 0#32) (c1.getD 3 0#32) 0#32
  let (s2, c2) := c1m2PassMul
    (as_.getD 4 0#32) (as_.getD 5 0#32) (as_.getD 6 0#32) (as_.getD 7 0#32) bs w1
  let (u2, _) := montRed4Words
    (s2.getD 0 0#32) (s2.getD 1 0#32) (s2.getD 2 0#32) (s2.getD 3 0#32)
    (s2.getD 4 0#32) (s2.getD 5 0#32) (s2.getD 6 0#32) (s2.getD 7 0#32)
    (c2.getD 0 0#32) (c2.getD 1 0#32) (c2.getD 2 0#32) (c2.getD 3 0#32) w8_1
  (List.replicate 8 (BioIoOp.fifoPush fid 0#32)) ++
  feMulPassIoOps fid (List.replicate 8 0#32) s1 ++
  feMulMontRed4IoOps fid (s1.getD 0 0#32) (s1.getD 1 0#32) (s1.getD 2 0#32) (s1.getD 3 0#32)
    (s1.getD 4 0#32) (s1.getD 5 0#32) (s1.getD 6 0#32) (s1.getD 7 0#32) w1 ++
  feMulPassIoOps fid w1 s2 ++
  feMulMontRed4IoOps fid (s2.getD 0 0#32) (s2.getD 1 0#32) (s2.getD 2 0#32) (s2.getD 3 0#32)
    (s2.getD 4 0#32) (s2.getD 5 0#32) (s2.getD 6 0#32) (s2.getD 7 0#32) u2 ++
  u2.map (BioIoOp.fifoPop fid)

private def feMulPrologueInsns : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .sp .sp (.int64 (-12))⟩),
    (2, ⟨.SW .ra ⟨.sp, .int64 0⟩⟩),
    (2, ⟨.SW .a0 ⟨.sp, .int64 4⟩⟩),
    (2, ⟨.SW .a1 ⟨.sp, .int64 8⟩⟩),
    (2, ⟨.ADDI .a3 .x0 (.int64 0)⟩) ]

private theorem c01_feMul_wrap_checks {cid : CoreId} (hcid : cid = 0 ∨ cid = 1) :
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 0x1c0) feMulPrologueInsns = true ∧
    ([0x1c0#32, 0x1c2#32, 0x1c4#32, 0x1c6#32, 0x1c8#32]).all
      (checkPurePcAt (c01TextWords cid) 0#32) = true ∧
    (List.range 8).all (fun i =>
      checkBioInsnAt (c01TextWords cid) (229 + i) 2
        (.ADD (fifoReg (c01PrivFifo cid)) .x0 .a3)) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 0x1da) [(2, ⟨.ADDI .a0 .x0 (.int64 0)⟩)] = true ∧
    ([0x1da#32]).all (checkPurePcAt (c01TextWords cid) 0#32) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 0x4ea) [(2, ⟨.LW .a1 ⟨.sp, .int64 8⟩⟩), (4, ⟨.SUB .a0 .ra .a5⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 0x4f0) =
      some (4, ⟨.BEQ .a1 .x0 (.int64 12)⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 0x4f4) [(2, ⟨.ADDI .a1 .a1 (.int64 16)⟩), (2, ⟨.SW .x0 ⟨.sp, .int64 8⟩⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 0x4f8) =
      some (4, ⟨.JAL .x0 (.int64 (-796))⟩) ∧
    ([0x4ea#32, 0x4ec#32, 0x4f0#32, 0x4f4#32, 0x4f6#32, 0x4f8#32]).all
      (checkPurePcAt (c01TextWords cid) 0#32) = true ∧
    ([0x4ea#32, 0x4ec#32, 0x4f0#32, 0x4fc#32]).all
      (checkPurePcAt (c01TextWords cid) 0#32) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 0x4fc) [(2, ⟨.ADD .a5 .x0 .a0⟩)] = true ∧
    ([ (639, Reg.s0), (640, Reg.s1), (641, Reg.gp), (642, Reg.tp),
       (643, Reg.x26), (644, Reg.x27), (645, Reg.a1), (646, Reg.a2) ]).all (fun (h, rd) =>
      checkBioInsnAt (c01TextWords cid) h 2 (.ADD rd .x0 (fifoReg (c01PrivFifo cid)))) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32
      (pcAt 0#32 0x50e)
      [(2, ⟨.LW .ra ⟨.sp, .int64 0⟩⟩), (2, ⟨.LW .a0 ⟨.sp, .int64 4⟩⟩),
       (2, ⟨.ADDI .sp .sp (.int64 12)⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 0x514) =
      some (4, ⟨.JAL .x0 (.int64 (-944))⟩) ∧
    ([0x50e#32, 0x510#32, 0x512#32, 0x514#32]).all
      (checkPurePcAt (c01TextWords cid) 0#32) = true := by
  rcases hcid with rfl | rfl <;>
    exact ⟨c01_sl_of_half (by decide) (by decide +kernel), by decide +kernel,
      by decide +kernel, c01_sl_of_half (by decide) (by decide +kernel), by decide +kernel,
      c01_sl_of_half (by decide) (by decide +kernel),
      c01_fd_of_half (by decide) (by decide +kernel),
      c01_sl_of_half (by decide) (by decide +kernel),
      c01_fd_of_half (by decide) (by decide +kernel),
      by decide +kernel, by decide +kernel,
      c01_sl_of_half (by decide) (by decide +kernel), by decide +kernel,
      c01_sl_of_half (by decide) (by decide +kernel),
      c01_fd_of_half (by decide) (by decide +kernel), by decide +kernel⟩

private theorem push8_zeros_io {cid : CoreId}
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c₀ sh₀ ks₀)
    (hpc₀ : ks₀.pc = pcAt 0#32 0x1ca)
    (ha3 : ks₀.data.regs.get .a3 = 0#32)
    (hfif : (sh₀.fifos.get (c01PrivFifo cid)).entries = [])
    (hchk : (List.range 8).all (fun i =>
      checkBioInsnAt (c01TextWords cid) (229 + i) 2
        (.ADD (fifoReg (c01PrivFifo cid)) .x0 .a3)) = true) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30),
        clks.length =
          [0x1ca#32, 0x1cc#32, 0x1ce#32, 0x1d0#32, 0x1d2#32, 0x1d4#32, 0x1d6#32, 0x1d8#32].length →
        CoreIoExec cid c₀ sh₀ clks c' sh'
          (List.replicate 8 (.fifoPush (c01PrivFifo cid) 0#32))
          [0x1ca#32, 0x1cc#32, 0x1ce#32, 0x1d0#32, 0x1d2#32, 0x1d4#32, 0x1d6#32, 0x1d8#32]) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = pcAt 0#32 0x1da ∧ ks'.data = ks₀.data ∧
      (sh'.fifos.get (c01PrivFifo cid)).entries = List.replicate 8 0#32 ∧
      (∀ f : FifoId, f ≠ c01PrivFifo cid → sh'.fifos.get f = sh₀.fifos.get f) ∧
      bioOffDmemPreserved cid ks₀.data.dmem sh₀ sh' := by
  let fid := c01PrivFifo cid
  have hgo : ∀ (k : Nat) (hk : k ≤ 8) (c : BioCoreState) (sh : BioSharedState)
      (ks : MachineState 32),
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c sh ks →
      ks.pc = pcAt 0#32 (0x1ca + 2 * k) → ks.data = ks₀.data →
      (sh.fifos.get fid).entries = List.replicate k 0#32 →
      ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
        (∀ clks : List (BitVec 30), clks.length = (8 - k) →
          CoreIoExec cid c sh clks c' sh'
            (List.replicate (8 - k) (.fifoPush fid 0#32))
            ((List.range (8 - k)).map fun j => BitVec.ofNat 32 (0x1ca + 2 * (k + j)))) ∧
        BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' ∧
        ks'.pc = pcAt 0#32 0x1da ∧ ks'.data = ks₀.data ∧
        (sh'.fifos.get fid).entries = List.replicate 8 0#32 ∧
        (∀ f : FifoId, f ≠ fid → sh'.fifos.get f = sh.fifos.get f) ∧
        bioOffDmemPreserved cid ks₀.data.dmem sh sh' := by
    intro k
    have hdesc : ∀ (m : Nat) (hm : m ≤ 8) (c : BioCoreState) (sh : BioSharedState)
        (ks : MachineState 32),
        BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c sh ks →
        ks.pc = pcAt 0#32 (0x1ca + 2 * (8 - m)) → ks.data = ks₀.data →
        (sh.fifos.get fid).entries = List.replicate (8 - m) 0#32 →
        ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
          (∀ clks : List (BitVec 30), clks.length = m →
            CoreIoExec cid c sh clks c' sh'
              (List.replicate m (.fifoPush fid 0#32))
              ((List.range m).map fun j => BitVec.ofNat 32 (0x1ca + 2 * ((8 - m) + j)))) ∧
          BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' ∧
          ks'.pc = pcAt 0#32 0x1da ∧ ks'.data = ks₀.data ∧
          (sh'.fifos.get fid).entries = List.replicate 8 0#32 ∧
          (∀ f : FifoId, f ≠ fid → sh'.fifos.get f = sh.fifos.get f) ∧
          bioOffDmemPreserved cid ks₀.data.dmem sh sh' := by
      intro m
      induction m with
      | zero =>
        intro _ c sh ks hrel hpc hd hent
        refine ⟨c, sh, ks, fun clks hcl => ?_, hrel, by simpa using hpc, hd, hent,
          fun _ _ => rfl, ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
        match clks, hcl with | [], _ => exact CoreIoExec.refl cid c sh
      | succ m ih =>
        intro hm c sh ks hrel hpc hd hent
        have hi : 8 - (m + 1) < 8 := by omega
        have hchki := (List.all_eq_true.mp hchk) (8 - (m + 1)) (List.mem_range.mpr hi)
        have hcpc : c.pc = BitVec.ofNat 32 (2 * (229 + (8 - (m + 1)))) := by
          rw [core_pc_of_pcAt hrel hpc]; congr 1; omega
        have hw : (sh.fifos.get fid).writable = true := by
          unfold BioFifo.writable bioFifoDepth
          rw [hent, List.length_replicate]
          exact decide_eq_true (by omega)
        have ⟨hE1, hrel1⟩ := step_pushFifo hrel hcpc (by decide) hchki (by decide) hw
        let c1 := { c with pc := c.pc + 2#32 }
        let sh1 :=
          { sh with
            fifos := sh.fifos.set fid ((sh.fifos.get fid).push (ks.data.regs.get .a3)) }
        let ks1 : MachineState 32 := { ks with pc := Int64.ofBitVec ((c.pc + 2#32).zeroExtend 64) }
        have ha3k : ks.data.regs.get .a3 = 0#32 := by rw [hd]; exact ha3
        have hpc1 : ks1.pc = pcAt 0#32 (0x1ca + 2 * (8 - m)) := by
          dsimp only [ks1, pcAt]
          rw [core_pc_of_pcAt hrel hpc, bv32_ofNat_add, BitVec.zero_add]
          congr 3
          omega
        have hent1 : (sh1.fifos.get fid).entries = List.replicate (8 - m) 0#32 := by
          dsimp only [sh1]
          rw [Vec4.get_set_same, ha3k, bioFifo_push_entries _ 0#32 hw, hent,
            show 8 - m = (8 - (m + 1)) + 1 by omega, List.replicate_succ']
        obtain ⟨c', sh', ks', hEr, hrel', hpc', hd', hent', hfoth', hoff'⟩ :=
          ih (by omega) c1 sh1 ks1 hrel1 hpc1 hd hent1
        refine ⟨c', sh', ks', fun clks hcl => ?_, hrel', hpc', hd', hent',
          fun f hf => (hfoth' f hf).trans (by dsimp only [sh1]; rw [Vec4.get_set_of_ne _ hf.symm]),
          bioOffDmemPreserved_trans (dm₁ := ks₀.data.dmem) (sh₁ := sh1) (fun _ => Iff.rfl) rfl
            bioOffDmemPreserved_fifo hoff'⟩
        match clks, hcl with
        | clk :: rest, hcl =>
          have h1 := hE1 clk
          have hr := hEr rest (by simpa using hcl)
          have htr := h1.trans hr
          rw [ha3k] at htr
          have hpcList : [c.pc] ++ (List.range m).map
              (fun j => BitVec.ofNat 32 (0x1ca + 2 * (8 - m + j))) =
              (List.range (m + 1)).map
                (fun j => BitVec.ofNat 32 (0x1ca + 2 * (8 - (m + 1) + j))) := by
            rw [List.range_succ_eq_map, List.map_cons, List.cons_append, List.nil_append]
            congr 1
            · rw [core_pc_of_pcAt hrel hpc]
              congr 1
            · rw [List.map_map]; apply List.map_congr_left
              intro j _; simp only [Function.comp_apply]; congr 1; omega
          rw [hpcList] at htr
          exact htr
    intro hk c sh ks hrel hpc hd hent
    have hres := hdesc (8 - k) (by omega) c sh ks hrel
      (by rw [show 8 - (8 - k) = k by omega]; exact hpc)
      hd (by rw [show 8 - (8 - k) = k by omega]; exact hent)
    simpa [show 8 - (8 - k) = k by omega] using hres
  have hres := hgo 0 (by decide) c₀ sh₀ ks₀ hrel₀ (by simpa using hpc₀) rfl hfif
  have hmap : (List.range (8 - 0)).map (fun j => BitVec.ofNat 32 (0x1ca + 2 * (0 + j))) =
      [0x1ca#32, 0x1cc#32, 0x1ce#32, 0x1d0#32, 0x1d2#32, 0x1d4#32, 0x1d6#32, 0x1d8#32] := by
    decide
  rw [hmap] at hres
  exact hres

private theorem pop8_regs_io {cid : CoreId}
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {u0 u1 u2 u3 u4 u5 u6 u7 : BitVec 32}
    (hrel₀ : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c₀ sh₀ ks₀)
    (hpc₀ : ks₀.pc = pcAt 0#32 0x4fe)
    (hfif : (sh₀.fifos.get (c01PrivFifo cid)).entries = [u0, u1, u2, u3, u4, u5, u6, u7])
    (hchk : ([ (639, Reg.s0), (640, Reg.s1), (641, Reg.gp), (642, Reg.tp),
       (643, Reg.x26), (644, Reg.x27), (645, Reg.a1), (646, Reg.a2) ]).all (fun (h, rd) =>
      checkBioInsnAt (c01TextWords cid) h 2 (.ADD rd .x0 (fifoReg (c01PrivFifo cid)))) = true) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30),
        clks.length =
          [0x4fe#32, 0x500#32, 0x502#32, 0x504#32, 0x506#32, 0x508#32, 0x50a#32, 0x50c#32].length →
        CoreIoExec cid c₀ sh₀ clks c' sh'
          ([u0, u1, u2, u3, u4, u5, u6, u7].map (BioIoOp.fifoPop (c01PrivFifo cid)))
          [0x4fe#32, 0x500#32, 0x502#32, 0x504#32, 0x506#32, 0x508#32, 0x50a#32, 0x50c#32]) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = pcAt 0#32 0x50e ∧ ks'.data.dmem = ks₀.data.dmem ∧ ks'.data.csrs = ks₀.data.csrs ∧
      ks'.data.regs.get .s0 = u0 ∧ ks'.data.regs.get .s1 = u1 ∧
      ks'.data.regs.get .gp = u2 ∧ ks'.data.regs.get .tp = u3 ∧
      ks'.data.regs.get .x26 = u4 ∧ ks'.data.regs.get .x27 = u5 ∧
      ks'.data.regs.get .a1 = u6 ∧ ks'.data.regs.get .a2 = u7 ∧
      ks'.data.regs.get .a5 = ks₀.data.regs.get .a5 ∧
      ks'.data.regs.get .sp = ks₀.data.regs.get .sp ∧
      (sh'.fifos.get (c01PrivFifo cid)).entries = [] ∧
      (∀ f : FifoId, f ≠ c01PrivFifo cid → sh'.fifos.get f = sh₀.fifos.get f) ∧
      bioOffDmemPreserved cid ks₀.data.dmem sh₀ sh' := by
  let fid := c01PrivFifo cid
  have h1s : ∀ (h : Nat) (rd : Reg) (v : BitVec 32) (rest : List (BitVec 32))
      (c : BioCoreState) (sh : BioSharedState) (ks : MachineState 32),
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c sh ks →
      ks.pc = pcAt 0#32 (2 * h) → rd ≠ .x0 → isRv32eScratchReg rd = true →
      checkBioInsnAt (c01TextWords cid) h 2 (.ADD rd .x0 (fifoReg fid)) = true →
      (sh.fifos.get fid).entries = v :: rest →
      ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
        (∀ clk : BitVec 30, CoreIoExec cid c sh [clk] c' sh' [.fifoPop fid v] [BitVec.ofNat 32
          (2 * h)]) ∧
        BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' ∧
        ks'.pc = pcAt 0#32 (2 * (h + 1)) ∧ ks'.data.dmem = ks.data.dmem ∧
        ks'.data.csrs = ks.data.csrs ∧ ks'.data.regs = ks.data.regs.set rd v ∧
        (sh'.fifos.get fid).entries = rest ∧
        (∀ f : FifoId, f ≠ fid → sh'.fifos.get f = sh.fifos.get f) ∧
        sh'.imems = sh.imems ∧ sh'.extMem = sh.extMem ∧ sh'.filter = sh.filter := by
    intro h rd v rest c sh ks hrel hpc hrd0 hrdSc hci hent
    have hcpc := core_pc_of_pcAt hrel hpc
    have ⟨hE, hrel'⟩ := step_popFifo_add hrel hcpc (by decide) hci (by decide) hrd0 hrdSc hent
    have hvx : ks.data.regs.get .x0 + v = v := by rw [RegFile.get_x0, BitVec.zero_add]
    refine ⟨_, _, _, fun clk => by simpa only [hcpc] using hE clk, hrel', ?_, rfl, rfl,
      congrArg (ks.data.regs.set rd) hvx,
      by rw [Vec4.get_set_same]; exact bioFifo_pop_entries _ v rest hent,
      fun f hf => Vec4.get_set_of_ne sh.fifos hf.symm _, rfl, rfl, rfl⟩
    dsimp only [pcAt]
    rw [hcpc, bv32_ofNat_add, BitVec.zero_add]
    congr 3
  have hcAll := List.all_eq_true.mp hchk
  obtain ⟨c1, sh1, ks1, hE1, hrel1, hpc1, hdm1, hcs1, hrf1, hf1, hfo1, him1, hex1, hfl1⟩ :=
    h1s 639 .s0 u0 [u1, u2, u3, u4, u5, u6, u7] c₀ sh₀ ks₀ hrel₀ hpc₀ (by decide) (by decide)
      (hcAll (639, .s0) (by simp)) hfif
  obtain ⟨c2, sh2, ks2, hE2, hrel2, hpc2, hdm2, hcs2, hrf2, hf2, hfo2, him2, hex2, hfl2⟩ :=
    h1s 640 .s1 u1 [u2, u3, u4, u5, u6, u7] c1 sh1 ks1 hrel1 hpc1 (by decide) (by decide)
      (hcAll (640, .s1) (by simp)) hf1
  obtain ⟨c3, sh3, ks3, hE3, hrel3, hpc3, hdm3, hcs3, hrf3, hf3, hfo3, him3, hex3, hfl3⟩ :=
    h1s 641 .gp u2 [u3, u4, u5, u6, u7] c2 sh2 ks2 hrel2 hpc2 (by decide) (by decide)
      (hcAll (641, .gp) (by simp)) hf2
  obtain ⟨c4, sh4, ks4, hE4, hrel4, hpc4, hdm4, hcs4, hrf4, hf4, hfo4, him4, hex4, hfl4⟩ :=
    h1s 642 .tp u3 [u4, u5, u6, u7] c3 sh3 ks3 hrel3 hpc3 (by decide) (by decide)
      (hcAll (642, .tp) (by simp)) hf3
  obtain ⟨c5, sh5, ks5, hE5, hrel5, hpc5, hdm5, hcs5, hrf5, hf5, hfo5, him5, hex5, hfl5⟩ :=
    h1s 643 .x26 u4 [u5, u6, u7] c4 sh4 ks4 hrel4 hpc4 (by decide) (by decide)
      (hcAll (643, .x26) (by simp)) hf4
  obtain ⟨c6, sh6, ks6, hE6, hrel6, hpc6, hdm6, hcs6, hrf6, hf6, hfo6, him6, hex6, hfl6⟩ :=
    h1s 644 .x27 u5 [u6, u7] c5 sh5 ks5 hrel5 hpc5 (by decide) (by decide)
      (hcAll (644, .x27) (by simp)) hf5
  obtain ⟨c7, sh7, ks7, hE7, hrel7, hpc7, hdm7, hcs7, hrf7, hf7, hfo7, him7, hex7, hfl7⟩ :=
    h1s 645 .a1 u6 [u7] c6 sh6 ks6 hrel6 hpc6 (by decide) (by decide)
      (hcAll (645, .a1) (by simp)) hf6
  obtain ⟨c8, sh8, ks8, hE8, hrel8, hpc8, hdm8, hcs8, hrf8, hf8, hfo8, him8, hex8, hfl8⟩ :=
    h1s 646 .a2 u7 [] c7 sh7 ks7 hrel7 hpc7 (by decide) (by decide)
      (hcAll (646, .a2) (by simp)) hf7
  have hEall := coreIoExec_forall_trans (coreIoExec_forall_trans (coreIoExec_forall_trans
    (coreIoExec_forall_trans (coreIoExec_forall_trans (coreIoExec_forall_trans
      (coreIoExec_forall_trans (coreIoExec_one hE1) (coreIoExec_one hE2)) (coreIoExec_one hE3))
      (coreIoExec_one hE4)) (coreIoExec_one hE5)) (coreIoExec_one hE6)) (coreIoExec_one hE7))
      (coreIoExec_one hE8)
  have him : sh8.imems = sh₀.imems :=
    him8.trans (him7.trans (him6.trans (him5.trans (him4.trans (him3.trans (him2.trans him1))))))
  have hex : sh8.extMem = sh₀.extMem :=
    hex8.trans (hex7.trans (hex6.trans (hex5.trans (hex4.trans (hex3.trans (hex2.trans hex1))))))
  have hfl : sh8.filter = sh₀.filter :=
    hfl8.trans (hfl7.trans (hfl6.trans (hfl5.trans (hfl4.trans (hfl3.trans (hfl2.trans hfl1))))))
  have hoff8 : bioOffDmemPreserved cid ks₀.data.dmem sh₀ sh8 :=
    ⟨fun a _ _ => by unfold bioReadByte bioReadWord32; rw [hfl, him, hex],
     fun _ _ => by rw [him], fun _ _ => by rw [hex]⟩
  have hget : ∀ r : Reg, r = .a5 ∨ r = .sp → ks8.data.regs.get r = ks₀.data.regs.get r := by
    intro r hr; rcases hr with rfl | rfl <;>
      rw [hrf8, RegFile.get_set_of_ne _ (by decide), hrf7, RegFile.get_set_of_ne _ (by decide),
        hrf6, RegFile.get_set_of_ne _ (by decide), hrf5, RegFile.get_set_of_ne _ (by decide),
        hrf4, RegFile.get_set_of_ne _ (by decide), hrf3, RegFile.get_set_of_ne _ (by decide),
        hrf2, RegFile.get_set_of_ne _ (by decide), hrf1, RegFile.get_set_of_ne _ (by decide)]
  refine ⟨c8, sh8, ks8, hEall, hrel8, hpc8,
    hdm8.trans (hdm7.trans (hdm6.trans (hdm5.trans (hdm4.trans (hdm3.trans (hdm2.trans hdm1)))))),
    hcs8.trans (hcs7.trans (hcs6.trans (hcs5.trans (hcs4.trans (hcs3.trans (hcs2.trans hcs1)))))),
    by rw [hrf8, RegFile.get_set_of_ne _ (by decide), hrf7, RegFile.get_set_of_ne _ (by decide),
        hrf6, RegFile.get_set_of_ne _ (by decide), hrf5, RegFile.get_set_of_ne _ (by decide),
        hrf4, RegFile.get_set_of_ne _ (by decide), hrf3, RegFile.get_set_of_ne _ (by decide),
        hrf2, RegFile.get_set_of_ne _ (by decide), hrf1, RegFile.get_set_same _ (by decide)],
    by rw [hrf8, RegFile.get_set_of_ne _ (by decide), hrf7, RegFile.get_set_of_ne _ (by decide),
        hrf6, RegFile.get_set_of_ne _ (by decide), hrf5, RegFile.get_set_of_ne _ (by decide),
        hrf4, RegFile.get_set_of_ne _ (by decide), hrf3, RegFile.get_set_of_ne _ (by decide),
        hrf2, RegFile.get_set_same _ (by decide)],
    by rw [hrf8, RegFile.get_set_of_ne _ (by decide), hrf7, RegFile.get_set_of_ne _ (by decide),
        hrf6, RegFile.get_set_of_ne _ (by decide), hrf5, RegFile.get_set_of_ne _ (by decide),
        hrf4, RegFile.get_set_of_ne _ (by decide), hrf3, RegFile.get_set_same _ (by decide)],
    by rw [hrf8, RegFile.get_set_of_ne _ (by decide), hrf7, RegFile.get_set_of_ne _ (by decide),
        hrf6, RegFile.get_set_of_ne _ (by decide), hrf5, RegFile.get_set_of_ne _ (by decide),
        hrf4, RegFile.get_set_same _ (by decide)],
    by rw [hrf8, RegFile.get_set_of_ne _ (by decide), hrf7, RegFile.get_set_of_ne _ (by decide),
        hrf6, RegFile.get_set_of_ne _ (by decide), hrf5, RegFile.get_set_same _ (by decide)],
    by rw [hrf8, RegFile.get_set_of_ne _ (by decide), hrf7, RegFile.get_set_of_ne _ (by decide),
        hrf6, RegFile.get_set_same _ (by decide)],
    by rw [hrf8, RegFile.get_set_of_ne _ (by decide), hrf7, RegFile.get_set_same _ (by decide)],
    by rw [hrf8, RegFile.get_set_same _ (by decide)],
    hget .a5 (Or.inl rfl), hget .sp (Or.inr rfl), hf8,
    fun f hf => (hfo8 f hf).trans ((hfo7 f hf).trans ((hfo6 f hf).trans ((hfo5 f hf).trans
      ((hfo4 f hf).trans ((hfo3 f hf).trans ((hfo2 f hf).trans (hfo1 f hf))))))),
    hoff8⟩

/-! ## 2. Headline Shared `fe_mul` (`0x01c0`) Theorem for Core 0 & Core 1 -/

private theorem c01_fe_mul_epilogue_io {cid : CoreId} (hcid : cid = 0 ∨ cid = 1)
    {c8 : BioCoreState} {sh8 : BioSharedState} {ks8 : MachineState 32}
    {a0 sp ra c8v u0 u1 u2' u3 u4 u5 u6 u7 : BitVec 32}
    {old : List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel8 : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c8 sh8 ks8)
    (hlocal8 : BioLocalSramDom ks8.data.dmem)
    (hpc8 : ks8.pc = pcAt 0#32 0x4ea)
    (holdLen : old.length = 8)
    (hc8_8 : ks8.data.regs.get .ra - ks8.data.regs.get .a5 = c8v)
    (hsp8 : ks8.data.regs.get .sp = sp + (-12#32))
    (hal0 : isAligned .W32 a0 = true) (halSp : isAligned .W32 sp = true)
    (hraEven : ra.getLsbD 0 = false)
    (hmem8 : ks8.data.dmem =⋆
      Eq ((UInt32.ofBitVec ra).At (sp + (-12#32))) ⋆
      Eq ((UInt32.ofBitVec a0).At (sp + (-8#32))) ⋆
      Eq ((UInt32.ofBitVec 0#32).At (sp + (-4#32))) ⋆ WordsAt a0 old ⋆ R)
    (hfif8 : (sh8.fifos.get (c01PrivFifo cid)).entries = [u0, u1, u2', u3, u4, u5, u6, u7]) :
    let fid := c01PrivFifo cid
    let pcs := [0x4ea#32, 0x4ec#32, 0x4f0#32, 0x4fc#32,
      0x4fe#32, 0x500#32, 0x502#32, 0x504#32, 0x506#32, 0x508#32, 0x50a#32, 0x50c#32,
      0x50e#32, 0x510#32, 0x512#32, 0x514#32] ++ fetchPcsOfLeak (lazyFoldAddLeak 0#32 0#32)
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec cid c8 sh8 clks c' sh'
          ([u0, u1, u2', u3, u4, u5, u6, u7].map (.fifoPop fid)) pcs) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      (ks'.data.dmem =⋆
        Eq ((UInt32.ofBitVec ra).At (sp + (-12#32))) ⋆
        Eq ((UInt32.ofBitVec a0).At (sp + (-8#32))) ⋆
        Eq ((UInt32.ofBitVec 0#32).At (sp + (-4#32))) ⋆
        WordsAt a0 (lazyFoldAddWords u0 u1 u2' u3 u4 u5 u6 u7 c8v) ⋆ R) ∧
      ks'.data.regs.get .a0 = a0 ∧ ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .ra = ra ∧
      (sh'.fifos.get fid).entries = [] ∧
      (∀ f : FifoId, f ≠ fid → sh'.fifos.get f = sh8.fifos.get f) ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks8.data.dmem) ∧
      bioOffDmemPreserved cid ks8.data.dmem sh8 sh' := by
  let fid := c01PrivFifo cid
  obtain ⟨_, _, _, _, _, hcLoopA, hfdBeq, _, _, _, hpLoop2, hcMv5, hcPop8, hcEpi, hfdJal2, hpEpi⟩ :=
    c01_feMul_wrap_checks hcid
  let sp' := sp + (-12#32)
  have halSp' : isAligned .W32 sp' = true := by
    have h12 : sp' = sp + BitVec.ofNat 32 (2 ^ 32 - 12) := by dsimp only [sp']; congr 1
    rw [h12]; exact isAligned_w32_add halSp (2 ^ 32 - 12) (by decide)
  have hsp4 : sp' + 4#32 = sp + (-8#32) := by dsimp only [sp']; wnf_omega
  have hsp8' : sp' + 8#32 = sp + (-4#32) := by dsimp only [sp']; wnf_omega
  have hsp12 : sp' + 12#32 = sp := by dsimp only [sp']; wnf_omega
  let Body : Mem 32 → Prop := WordsAt a0 old ⋆ R
  obtain ⟨c9, sh9, ks9, hE9, hrel9, hP9, hdom9, hoff9, hfif9⟩ :=
    step_pure_ev (L := [.fetch 0x4ea#32 2, .load (sp + (-4#32)) .W32, .fetch 0x4ec#32 4,
      .fetch 0x4f0#32 4, .branch true, .fetch 0x4fc#32 2])
      (pcs := [0x4ea#32, 0x4ec#32, 0x4f0#32, 0x4fc#32])
      (P := fun ks =>
        ks.pc = pcAt 0#32 0x4fe ∧ ks.data.dmem = ks8.data.dmem ∧
        ks.data.regs.get .a5 = c8v ∧ ks.data.regs.get .sp = sp')
      hrel8 hlocal8 (by
        rfl) hpLoop2 (by
        rcases hks8 : ks8 with ⟨⟨rf8, dm8, csrs8⟩, pc8⟩
        rw [hks8] at hpc8 hc8_8 hsp8 hmem8
        dsimp only at hpc8 hc8_8 hsp8 hmem8
        subst hpc8
        have h1 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes cid) 0#32)
            (fun st => st.ms.pc = pcAt 0#32 0x4f0 ∧ st.ms.data.dmem = dm8 ∧
              st.ms.data.regs.get .a1 = 0#32 ∧ st.ms.data.regs.get .a0 = c8v ∧
              st.ms.data.regs.get .sp = sp' ∧
              st.leak = [.fetch 0x4ea#32 2, .load (sp + (-4#32)) .W32, .fetch 0x4ec#32 4])
            ⟨⟨⟨rf8, dm8, csrs8⟩, pcAt 0#32 0x4ea⟩, []⟩ :=
          straightLineBlock_sound (cfg := Config.rv32imc) hcLoopA (by
            refine sl_lw (a := sp + (-4#32)) (v := 0#32)
              (R := Eq ((UInt32.ofBitVec ra).At sp') ⋆
                Eq ((UInt32.ofBitVec a0).At (sp + (-8#32))) ⋆ Body)
              (by rw [hsp8]; exact hsp8') (by dsimp only [Body, sp']; ecancel)
              (hsp8' ▸ isAligned_w32_add halSp' 8 (by decide)) fun r1 hr1 => ?_
            refine sl_sub (v := c8v) (by
              rw [hr1, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
                hc8_8]) fun r2 hr2 => ?_
            refine ⟨rfl, rfl, ?_, ?_, ?_, rfl⟩
            · rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_same _ (by decide)]
            · rw [hr2, RegFile.get_set_same _ (by decide)]
            · rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1,
                RegFile.get_set_of_ne _ (by decide), hsp8])
        refine eventually_trans _ _ _ _ h1 fun st ⟨hp, hdm, ha1', ha0', hsp', hl⟩ => ?_
        rcases st with ⟨⟨⟨rf', dm', csrs'⟩, pc'⟩, tr'⟩
        dsimp only at hp hdm ha1' ha0' hsp' hl
        rw [hp, hdm, hl]
        have heq : rf'.get .a1 = rf'.get .x0 := by rw [ha1', RegFile.get_x0]
        refine byteStepCT_beq_step (tgtOff := 0x4fc) hfdBeq (by decide) (by decide)
          (fun _ => straightLineBlock_sound (cfg := Config.rv32imc) hcMv5
            (sl_add (v := c8v) (by rw [RegFile.get_x0, ha0', BitVec.zero_add]) fun r1 hr1 => by
              refine ⟨⟨rfl, rfl, ?_, ?_⟩, rfl⟩
              · rw [hr1, RegFile.get_set_same _ (by decide)]
              · rw [hr1, RegFile.get_set_of_ne _ (by decide), hsp']))
          (fun hne => absurd heq hne))
  rcases hP9 with ⟨hpc9, hdm9, ha5_9, hsp9⟩
  obtain ⟨c10, sh10, ks10, hE10, hrel10, hpc10, hdm10, _, hs0_10, hs1_10, hgp_10, htp_10,
      hx26_10, hx27_10, ha1_10, ha2_10, ha5_10, hsp10, hfif10, hfoth10, hoff10⟩ :=
    pop8_regs_io hrel9 hpc9 (by rw [hfif9, hfif8]) hcPop8
  have hmem10 : ks10.data.dmem =⋆
      Eq ((UInt32.ofBitVec ra).At sp') ⋆ Eq ((UInt32.ofBitVec a0).At (sp + (-8#32))) ⋆
      Eq ((UInt32.ofBitVec 0#32).At (sp + (-4#32))) ⋆ Body := by
    rw [hdm10, hdm9]; dsimp only [Body, sp']; ecancel
  obtain ⟨c11, sh11, ks11, hE11, hrel11, hP11, hdom11, hoff11, hfif11⟩ :=
    step_pure_ev (L := [.fetch 0x50e#32 2, .load sp' .W32, .fetch 0x510#32 2,
      .load (sp + (-8#32)) .W32, .fetch 0x512#32 2, .fetch 0x514#32 4, .jump])
      (pcs := [0x50e#32, 0x510#32, 0x512#32, 0x514#32])
      (P := fun ks =>
        ks.pc = pcAt 0x0008#32 348 ∧ ks.data.dmem = ks8.data.dmem ∧
        ks.data.regs.get .a0 = a0 ∧ ks.data.regs.get .ra = ra ∧
        ks.data.regs.get .sp = sp ∧ ks.data.regs.get .a5 = c8v ∧
        ks.data.regs.get .s0 = u0 ∧ ks.data.regs.get .s1 = u1 ∧
        ks.data.regs.get .gp = u2' ∧ ks.data.regs.get .tp = u3 ∧
        ks.data.regs.get .x26 = u4 ∧ ks.data.regs.get .x27 = u5 ∧
        ks.data.regs.get .a1 = u6 ∧ ks.data.regs.get .a2 = u7)
      hrel10 (hdm10 ▸ hdm9 ▸ hlocal8) (by
        rfl) hpEpi (by
        rcases hks10 : ks10 with ⟨⟨rf10, dm10, csrs10⟩, pc10⟩
        rw [hks10] at hpc10 hdm10 hmem10 hs0_10 hs1_10 hgp_10 htp_10
        rw [hks10] at hx26_10 hx27_10 ha1_10 ha2_10 ha5_10 hsp10
        dsimp only at hpc10 hdm10 hmem10 hs0_10 hs1_10 hgp_10 htp_10
        dsimp only at hx26_10 hx27_10 ha1_10 ha2_10 ha5_10 hsp10
        subst hpc10
        have hsp10' : rf10.get .sp = sp' := hsp10.trans hsp9
        have ha5_10' : rf10.get .a5 = c8v := ha5_10.trans ha5_9
        have h1 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes cid) 0#32)
            (fun st => st.ms.pc = pcAt 0#32 0x514 ∧ st.ms.data.dmem = dm10 ∧
              st.ms.data.regs.get .a0 = a0 ∧ st.ms.data.regs.get .ra = ra ∧
              st.ms.data.regs.get .sp = sp ∧
              (∀ r : Reg, r ≠ .ra → r ≠ .a0 → r ≠ .sp → st.ms.data.regs.get r = rf10.get r) ∧
              st.leak = [.fetch 0x50e#32 2, .load sp' .W32, .fetch 0x510#32 2,
                .load (sp + (-8#32)) .W32, .fetch 0x512#32 2])
            ⟨⟨⟨rf10, dm10, csrs10⟩, pcAt 0#32 0x50e⟩, []⟩ :=
          straightLineBlock_sound (cfg := Config.rv32imc) hcEpi (by
            refine sl_lw (a := sp') (v := ra)
              (R := Eq ((UInt32.ofBitVec a0).At (sp + (-8#32))) ⋆
                Eq ((UInt32.ofBitVec 0#32).At (sp + (-4#32))) ⋆ Body)
              (by rw [hsp10', show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
                BitVec.add_zero]) (by ecancel) halSp' fun r1 hr1 => ?_
            refine sl_lw (a := sp + (-8#32)) (v := a0)
              (R := Eq ((UInt32.ofBitVec ra).At sp') ⋆
                Eq ((UInt32.ofBitVec 0#32).At (sp + (-4#32))) ⋆ Body)
              (by rw [hr1, RegFile.get_set_of_ne _ (by decide), hsp10']; exact hsp4)
              (by ecancel) (hsp4 ▸ isAligned_w32_add halSp' 4 (by decide)) fun r2 hr2 => ?_
            refine sl_addi (v := sp) (by
              rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1,
                RegFile.get_set_of_ne _ (by decide), hsp10']; exact hsp12) fun r3 hr3 => ?_
            refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, rfl⟩
            · rw [hr3, RegFile.get_set_of_ne _ (by decide), hr2, RegFile.get_set_same _ (by decide)]
            · rw [hr3, RegFile.get_set_of_ne _ (by decide), hr2,
                RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_same _ (by decide)]
            · rw [hr3, RegFile.get_set_same _ (by decide)]
            · intro r h1 h2 h3
              rw [hr3, RegFile.get_set_of_ne _ h3.symm, hr2, RegFile.get_set_of_ne _ h2.symm,
                hr1, RegFile.get_set_of_ne _ h1.symm])
        refine eventually_trans _ _ _ _ h1 fun st ⟨hp, hdm, ha0', hra', hsp', hoth', hl⟩ => ?_
        rcases st with ⟨⟨⟨rf', dm', csrs'⟩, pc'⟩, tr'⟩
        dsimp only at hp hdm ha0' hra' hsp' hoth' hl
        rw [hp, hdm, hl]
        refine byteStepCT_jal_step (tgtOff := 0x164) hfdJal2 (by decide) (by decide) ?_
        refine .done _ ⟨⟨by rfl, hdm10.trans hdm9,
          by rw [RegFile.set_x0]; exact ha0',
          by rw [RegFile.set_x0]; exact hra',
          by rw [RegFile.set_x0]; exact hsp',
          by rw [RegFile.set_x0, hoth' .a5 (by decide) (by decide) (by decide), ha5_10'],
          by rw [RegFile.set_x0, hoth' .s0 (by decide) (by decide) (by decide), hs0_10],
          by rw [RegFile.set_x0, hoth' .s1 (by decide) (by decide) (by decide), hs1_10],
          by rw [RegFile.set_x0, hoth' .gp (by decide) (by decide) (by decide), hgp_10],
          by rw [RegFile.set_x0, hoth' .tp (by decide) (by decide) (by decide), htp_10],
          by rw [RegFile.set_x0, hoth' .x26 (by decide) (by decide) (by decide), hx26_10],
          by rw [RegFile.set_x0, hoth' .x27 (by decide) (by decide) (by decide), hx27_10],
          by rw [RegFile.set_x0, hoth' .a1 (by decide) (by decide) (by decide), ha1_10],
          by rw [RegFile.set_x0, hoth' .a2 (by decide) (by decide) (by decide), ha2_10]⟩, rfl⟩)
  rcases hP11 with ⟨hpc11, hdm11, ha0_11, hra_11, hsp_11, ha5_11, hs0_11, hs1_11, hgp_11,
    htp_11, hx26_11, hx27_11, ha1_11, ha2_11⟩
  have hmem11 : ks11.data.dmem =⋆ WordsAt a0 old ⋆
      (Eq ((UInt32.ofBitVec ra).At sp') ⋆ Eq ((UInt32.ofBitVec a0).At (sp + (-8#32))) ⋆
        Eq ((UInt32.ofBitVec 0#32).At (sp + (-4#32))) ⋆ R) := by
    rw [hdm11]; dsimp only [sp']; ecancel
  obtain ⟨c12, sh12, ks12, hE12, hrel12, hpc12, hmem12, ha0_12, hoth12, hdom12, hoff12⟩ :=
    c01_lazy_fold_add_reg_io hrel11 (hdm11 ▸ hlocal8) hpc11 holdLen ha0_11 hra_11 ha5_11
      hs0_11 hs1_11 hgp_11 htp_11 hx26_11 hx27_11 ha1_11 ha2_11 hal0 hraEven hmem11
  have hEall := coreIoExec_forall_trans (coreIoExec_forall_trans (coreIoExec_forall_trans hE9 hE10)
    hE11) hE12
  have hflt : ∀ {ca cb sha shb ops pcs},
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec cid ca sha clks cb shb ops pcs) → shb.filter = sha.filter := fun h =>
    ((h (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.2.2.2.2.1).trans
      (applyBioIoOps_filter _ _)
  have hfif12 : sh12.fifos = sh11.fifos :=
    (hE12 (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.1
  have hoff8_12 : bioOffDmemPreserved cid ks8.data.dmem sh8 sh12 := by
    have h010 := bioOffDmemPreserved_trans (by rw [hdm9]; intro _; exact Iff.rfl)
      (hflt hE9) hoff9 hoff10
    have h011 := bioOffDmemPreserved_trans (by rw [hdm10, hdm9]; intro _; exact Iff.rfl)
      ((hflt hE10).trans (hflt hE9)) h010 hoff11
    exact bioOffDmemPreserved_trans (by rw [hdm11]; intro _; exact Iff.rfl)
      ((hflt hE11).trans ((hflt hE10).trans (hflt hE9))) h011 hoff12
  refine ⟨c12, sh12, ks12, ?_, hrel12, hpc12, by dsimp only [sp'] at hmem12; ecancel, ha0_12,
    (hoth12 .sp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hsp_11,
    (hoth12 .ra (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hra_11,
    by rw [hfif12, hfif11]; exact hfif10,
    fun f hf => by rw [hfif12, hfif11, hfoth10 f hf, hfif9],
    fun a => (hdom12 a).trans (by rw [hdm11]), hoff8_12⟩
  simpa only [List.nil_append, List.append_nil, List.append_assoc, List.cons_append] using hEall

/-- **Complete `fe_mul` (`0x01c0`) `CoreIoExec` + `BioKrakenRelScratch` Theorem** for both
`p256_4core_c0` (`cid = 0`, private FIFO `x16`) and `p256_4core_c1` (`cid = 1`, private FIFO
`x17`). Supports arbitrary aliasing among `a0`, `a1`, `a2` (including `fe_sqr` `a1 = a2` and
in-place `a0 = a1` / `a0 = a2`), starts and finishes with private FIFO empty, preserves `a0`, `sp`,
`ra`, and has exact secret-independent PC trace `feMulPcs`. -/
theorem c01_fe_mul_io {cid : CoreId} (hcid : cid = 0 ∨ cid = 1)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {a0 a1 a2 sp ra : BitVec 32} {old as_ bs : List (BitVec 32)}
    {oldStk0 oldStk1 oldStk2 : BitVec 32} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 0x1c0)
    (holdLen : old.length = 8) (haLen : as_.length = 8) (hbLen : bs.length = 8)
    (ha0 : ks₀.data.regs.get .a0 = a0) (ha1 : ks₀.data.regs.get .a1 = a1)
    (ha2 : ks₀.data.regs.get .a2 = a2) (hsp : ks₀.data.regs.get .sp = sp)
    (hra : ks₀.data.regs.get .ra = ra)
    (ha1Ne0 : a1 ≠ 0#32)
    (hal0 : isAligned .W32 a0 = true) (hal1 : isAligned .W32 a1 = true)
    (hal2 : isAligned .W32 a2 = true) (halSp : isAligned .W32 sp = true)
    (hraEven : ra.getLsbD 0 = false)
    (hmem : ks₀.data.dmem =⋆
      Eq ((UInt32.ofBitVec oldStk0).At (sp + (-12#32))) ⋆
      Eq ((UInt32.ofBitVec oldStk1).At (sp + (-8#32))) ⋆
      Eq ((UInt32.ofBitVec oldStk2).At (sp + (-4#32))) ⋆
      WordsAt a0 old ⋆ R)
    (hA : ∀ (v0 v1 v2 : BitVec 32) (dm : Mem 32),
      (dm =⋆ Eq ((UInt32.ofBitVec v0).At (sp + (-12#32))) ⋆
        Eq ((UInt32.ofBitVec v1).At (sp + (-8#32))) ⋆
        Eq ((UInt32.ofBitVec v2).At (sp + (-4#32))) ⋆ WordsAt a0 old ⋆ R) → Words8In dm a1 as_)
    (hB : ∀ (v0 v1 v2 : BitVec 32) (dm : Mem 32),
      (dm =⋆ Eq ((UInt32.ofBitVec v0).At (sp + (-12#32))) ⋆
        Eq ((UInt32.ofBitVec v1).At (sp + (-8#32))) ⋆
        Eq ((UInt32.ofBitVec v2).At (sp + (-4#32))) ⋆ WordsAt a0 old ⋆ R) → Words8In dm a2 bs)
    (hfifEmpty : (sh₀.fifos.get (c01PrivFifo cid)).entries = []) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = feMulPcs.length →
        CoreIoExec cid c₀ sh₀ clks c' sh' (feMulIoOps (c01PrivFifo cid) as_ bs) feMulPcs) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      (ks'.data.dmem =⋆
        Eq ((UInt32.ofBitVec ra).At (sp + (-12#32))) ⋆
        Eq ((UInt32.ofBitVec a0).At (sp + (-8#32))) ⋆
        Eq ((UInt32.ofBitVec 0#32).At (sp + (-4#32))) ⋆
        WordsAt a0 (feMulWords as_ bs) ⋆ R) ∧
      ks'.data.regs.get .a0 = a0 ∧ ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .ra = ra ∧
      (sh'.fifos.get (c01PrivFifo cid)).entries = [] ∧
      (∀ f : FifoId, f ≠ c01PrivFifo cid → sh'.fifos.get f = sh₀.fifos.get f) ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem sh₀ sh' := by
  let fid := c01PrivFifo cid
  obtain ⟨hcPro, hpPro, hcPush8, hcLi0, hpLi0, hcLoopA, hfdBeq, hcLoopB, hfdJal1, hpLoop1,
      _, _, _, _, _, _⟩ := c01_feMul_wrap_checks hcid
  let sp' := sp + (-12#32)
  have halSp' : isAligned .W32 sp' = true := by
    have h12 : sp' = sp + BitVec.ofNat 32 (2 ^ 32 - 12) := by
      dsimp only [sp']; congr 1
    rw [h12]; exact isAligned_w32_add halSp (2 ^ 32 - 12) (by decide)
  have hsp4 : sp' + 4#32 = sp + (-8#32) := by dsimp only [sp']; wnf_omega
  have hsp8 : sp' + 8#32 = sp + (-4#32) := by dsimp only [sp']; wnf_omega
  have hsp12 : sp' + 12#32 = sp := by dsimp only [sp']; wnf_omega
  let Body : Mem 32 → Prop := WordsAt a0 old ⋆ R
  -- 1. Prologue pure block (`0x1c0..0x1ca`)
  rcases ks₀ with ⟨⟨rf0, dm0, csrs0⟩, pc0⟩
  dsimp only at hpc₀ ha0 ha1 ha2 hsp hra hmem hlocal₀
  subst hpc₀
  let LPro : LeakTrace 32 :=
    [ .fetch 0x1c0#32 2,
      .fetch 0x1c2#32 2, .store sp' .W32,
      .fetch 0x1c4#32 2, .store (sp + (-8#32)) .W32,
      .fetch 0x1c6#32 2, .store (sp + (-4#32)) .W32,
      .fetch 0x1c8#32 2 ]
  obtain ⟨c1, sh1, ks1, hE1, hrel1, hP1, hdom1, hoff1, hfif1⟩ :=
    step_pure_block (L := LPro)
      (pcs := [0x1c0#32, 0x1c2#32, 0x1c4#32, 0x1c6#32, 0x1c8#32])
      (P := fun ks =>
        ks.pc = pcAt 0#32 0x1ca ∧
        (ks.data.dmem =⋆
          Eq ((UInt32.ofBitVec ra).At sp') ⋆ Eq ((UInt32.ofBitVec a0).At (sp + (-8#32))) ⋆
          Eq ((UInt32.ofBitVec a1).At (sp + (-4#32))) ⋆ Body) ∧
        ks.data.regs.get .sp = sp' ∧ ks.data.regs.get .a1 = a1 ∧
        ks.data.regs.get .a2 = a2 ∧ ks.data.regs.get .a3 = 0#32)
      hrel₀ hlocal₀ (by
        rfl) hpPro hcPro (by
        unfold feMulPrologueInsns
        refine sl_addi (v := sp') (by rw [hsp]; rfl) fun r1 hr1 => ?_
        refine sl_sw (a := sp') (val := ra) (old := oldStk0)
          (R := Eq ((UInt32.ofBitVec oldStk1).At (sp + (-8#32))) ⋆
            Eq ((UInt32.ofBitVec oldStk2).At (sp + (-4#32))) ⋆ Body)
          (by rw [hr1, RegFile.get_set_same _ (by decide),
            show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero])
          (by rw [hr1, RegFile.get_set_of_ne _ (by decide), hra])
          (by dsimp only [Body, sp']; ecancel) halSp' fun dm1 hdm1 => ?_
        refine sl_sw (a := sp + (-8#32)) (val := a0) (old := oldStk1)
          (R := Eq ((UInt32.ofBitVec ra).At sp') ⋆
            Eq ((UInt32.ofBitVec oldStk2).At (sp + (-4#32))) ⋆ Body)
          (by rw [hr1, RegFile.get_set_same _ (by decide)]; exact hsp4)
          (by rw [hr1, RegFile.get_set_of_ne _ (by decide), ha0])
          (by ecancel) (hsp4 ▸ isAligned_w32_add halSp' 4 (by decide)) fun dm2 hdm2 => ?_
        refine sl_sw (a := sp + (-4#32)) (val := a1) (old := oldStk2)
          (R := Eq ((UInt32.ofBitVec ra).At sp') ⋆ Eq ((UInt32.ofBitVec a0).At (sp + (-8#32))) ⋆
            Body)
          (by rw [hr1, RegFile.get_set_same _ (by decide)]; exact hsp8)
          (by rw [hr1, RegFile.get_set_of_ne _ (by decide), ha1])
          (by ecancel) (hsp8 ▸ isAligned_w32_add halSp' 8 (by decide)) fun dm3 hdm3 => ?_
        refine sl_addi (v := 0#32) (by rfl) fun r2 hr2 => ?_
        refine ⟨⟨rfl, by ecancel, ?_, ?_, ?_, ?_⟩, rfl⟩
        · rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_same _ (by decide)]
        · rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_of_ne _ (by decide),
            ha1]
        · rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_of_ne _ (by decide),
            ha2]
        · rw [hr2, RegFile.get_set_same _ (by decide)])
  rcases hP1 with ⟨hpc1, hmem1, hsp1, ha1_1, ha2_1, ha3_1⟩
  have hlocal1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀ hdom1
  -- 2. Push 8 zeros (`0x1ca..0x1da`)
  obtain ⟨c2, sh2, ks2, hE2, hrel2, hpc2, hd2, hfif2, hfoth2, hoff2⟩ :=
    push8_zeros_io hrel1 hpc1 ha3_1 (by rw [hfif1]; exact hfifEmpty) hcPush8
  -- 3. `0x1da`: `ADDI a0 x0 0`
  obtain ⟨c3, sh3, ks3, hE3, hrel3, hP3, hdom3, hoff3, hfif3⟩ :=
    step_pure_block (L := [.fetch 0x1da#32 2]) (pcs := [0x1da#32])
      (P := fun ks =>
        ks.pc = pcAt 0#32 0x1dc ∧ ks.data.dmem = ks1.data.dmem ∧
        ks.data.regs.get .a0 = 0#32 ∧ ks.data.regs.get .a1 = a1 ∧
        ks.data.regs.get .a2 = a2 ∧ ks.data.regs.get .sp = sp')
      hrel2 (by
        rw [hd2]; exact hlocal1) (by rfl) hpLi0 (by rw [hpc2]; exact hcLi0) (by
        rcases hks2 : ks2 with ⟨⟨rf2, dm2, csrs2⟩, pc2⟩
        rw [hks2] at hpc2 hd2
        dsimp only at hpc2 hd2
        subst hpc2
        refine sl_addi (v := 0#32) (by rfl) fun r1 hr1 => ?_
        have hdm2 : dm2 = ks1.data.dmem := congrArg MachineData.dmem hd2
        have hrf2 : rf2 = ks1.data.regs := congrArg MachineData.regs hd2
        refine ⟨⟨rfl, hdm2, ?_, ?_, ?_, ?_⟩, rfl⟩
        · rw [hr1, RegFile.get_set_same _ (by decide)]
        · rw [hr1, RegFile.get_set_of_ne _ (by decide), hrf2, ha1_1]
        · rw [hr1, RegFile.get_set_of_ne _ (by decide), hrf2, ha2_1]
        · rw [hr1, RegFile.get_set_of_ne _ (by decide), hrf2, hsp1])
  rcases hP3 with ⟨hpc3, hdm3, ha0_3, ha1_3, ha2_3, hsp3⟩
  -- Extract `Words8In` for `as_` and `bs` in `ks3.data.dmem`
  have hmem3 : ks3.data.dmem =⋆
      Eq ((UInt32.ofBitVec ra).At (sp + (-12#32))) ⋆ Eq ((UInt32.ofBitVec a0).At (sp + (-8#32))) ⋆
      Eq ((UInt32.ofBitVec a1).At (sp + (-4#32))) ⋆ WordsAt a0 old ⋆ R := by
    rw [hdm3]
    dsimp only [Body, sp'] at hmem1
    ecancel
  have hW8A3 : Words8In ks3.data.dmem a1 as_ := hA ra a0 a1 ks3.data.dmem hmem3
  have hW8B3 : Words8In ks3.data.dmem a2 bs := hB ra a0 a1 ks3.data.dmem hmem3
  obtain ⟨Ra0, hA0⟩ := words8In_at hW8A3 0 (by decide)
  obtain ⟨Ra1, hA1⟩ := words8In_at hW8A3 1 (by decide)
  obtain ⟨Ra2, hA2⟩ := words8In_at hW8A3 2 (by decide)
  obtain ⟨Ra3, hA3⟩ := words8In_at hW8A3 3 (by decide)
  have hA0' : ks3.data.dmem =⋆ Eq ((UInt32.ofBitVec (as_.getD 0 0#32)).At a1) ⋆ Ra0 := by
    simpa only [show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero] using hA0
  -- 4. Pass 1 multiply (`0x1dc..0x3e8`)
  have hP1Spec := c1m2PassMul_spec (as_.getD 0 0#32) (as_.getD 1 0#32) (as_.getD 2 0#32)
    (as_.getD 3 0#32) hbLen (show (List.replicate 8 0#32).length = 8 from rfl)
  rcases hp1 : c1m2PassMul (as_.getD 0 0#32) (as_.getD 1 0#32) (as_.getD 2 0#32)
    (as_.getD 3 0#32) bs (List.replicate 8 0#32) with ⟨s1, c1m⟩
  rw [hp1] at hP1Spec
  rcases hP1Spec with ⟨hs1L, hc1L, _⟩
  have hPass1 := c01_fe_mul_passMul hcid hrel3 (hdm3 ▸ hlocal1) hpc3 hbLen
    (show (List.replicate 8 0#32).length = 8 from rfl) ha1_3 ha2_3 hal1 hal2
    hA0' hA1 hA2 hA3 hW8B3 (by rw [hfif3]; exact hfif2)
  rw [hp1] at hPass1
  obtain ⟨c4, sh4, ks4, hE4, hrel4, hpc4, hdm4, ht0_4, ht1_4, ht2_4, hx26_4, ha0_4, ha2_4,
      hsp4', hfif4, hfoth4, hoff4⟩ := hPass1
  -- 5. Pass 1 montRed4 (`0x3e8..0x4ea`)
  match hs1Eq : s1, hs1L with
  | [s10, s11, s12, s13, s14, s15, s16, s17], _ =>
    have hR1Spec := montRed4Words_spec s10 s11 s12 s13 s14 s15 s16 s17
      (c1m.getD 0 0#32) (c1m.getD 1 0#32) (c1m.getD 2 0#32) (c1m.getD 3 0#32) 0#32 (by decide)
    rcases hr1 : montRed4Words s10 s11 s12 s13 s14 s15 s16 s17
      (c1m.getD 0 0#32) (c1m.getD 1 0#32) (c1m.getD 2 0#32) (c1m.getD 3 0#32) 0#32 with ⟨w1, w8_1⟩
    rw [hr1] at hR1Spec
    have hw1L : w1.length = 8 := hR1Spec.1
    have hRed1 := c01_fe_mul_montRed4 hcid hrel4 (hdm4 ▸ hdm3 ▸ hlocal1) hpc4
      ht0_4 ht1_4 ht2_4 hx26_4 (ha0_4.trans ha0_3) (by simpa [hs1Eq] using hfif4)
    rw [hr1] at hRed1
    obtain ⟨c5, sh5, ks5, hE5, hrel5, hpc5, hdm5, hw8_5, ha2_5, hsp5, hfif5, hfoth5, hoff5⟩ :=
      hRed1
    -- 6. Loop back (`0x4ea..0x4fc`: `a1 = a1 ≠ 0`, `a1 += 16`, `sw x0 8(sp')`, `j 0x1dc`)
    have hmem5 : ks5.data.dmem =⋆
        Eq ((UInt32.ofBitVec ra).At sp') ⋆ Eq ((UInt32.ofBitVec a0).At (sp + (-8#32))) ⋆
        Eq ((UInt32.ofBitVec a1).At (sp + (-4#32))) ⋆ Body := by
      rw [hdm5, hdm4, hdm3]; exact hmem1
    obtain ⟨c6, sh6, ks6, hE6, hrel6, hP6, hdom6, hoff6, hfif6⟩ :=
      step_pure_ev (L := [.fetch 0x4ea#32 2, .load (sp + (-4#32)) .W32, .fetch 0x4ec#32 4,
        .fetch 0x4f0#32 4, .branch false, .fetch 0x4f4#32 2, .fetch 0x4f6#32 2,
        .store (sp + (-4#32)) .W32, .fetch 0x4f8#32 4, .jump])
        (pcs := [0x4ea#32, 0x4ec#32, 0x4f0#32, 0x4f4#32, 0x4f6#32, 0x4f8#32])
        (P := fun ks =>
          ks.pc = pcAt 0#32 0x1dc ∧
          (ks.data.dmem =⋆
            Eq ((UInt32.ofBitVec ra).At sp') ⋆ Eq ((UInt32.ofBitVec a0).At (sp + (-8#32))) ⋆
            Eq ((UInt32.ofBitVec 0#32).At (sp + (-4#32))) ⋆ Body) ∧
          ks.data.regs.get .a0 = w8_1 ∧ ks.data.regs.get .a1 = a1 + 16#32 ∧
          ks.data.regs.get .a2 = a2 ∧ ks.data.regs.get .sp = sp')
        hrel5 (hdm5 ▸ hdm4 ▸ hdm3 ▸ hlocal1) (by
          rfl) hpLoop1 (by
          rcases hks5 : ks5 with ⟨⟨rf5, dm5, csrs5⟩, pc5⟩
          rw [hks5] at hpc5 hw8_5 ha2_5 hsp5 hmem5
          dsimp only at hpc5 hw8_5 ha2_5 hsp5 hmem5
          subst hpc5
          have hsp5' : rf5.get .sp = sp' := hsp5.trans (hsp4'.trans hsp3)
          have ha2_5' : rf5.get .a2 = a2 := ha2_5.trans ha2_4
          have h1 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes cid) 0#32)
              (fun st => st.ms.pc = pcAt 0#32 0x4f0 ∧ st.ms.data.dmem = dm5 ∧
                st.ms.data.regs.get .a1 = a1 ∧ st.ms.data.regs.get .a0 = w8_1 ∧
                st.ms.data.regs.get .a2 = a2 ∧ st.ms.data.regs.get .sp = sp' ∧
                st.leak = [.fetch 0x4ea#32 2, .load (sp + (-4#32)) .W32, .fetch 0x4ec#32 4])
              ⟨⟨⟨rf5, dm5, csrs5⟩, pcAt 0#32 0x4ea⟩, []⟩ :=
            straightLineBlock_sound (cfg := Config.rv32imc) hcLoopA (by
              refine sl_lw (a := sp + (-4#32)) (v := a1)
                (R := Eq ((UInt32.ofBitVec ra).At sp') ⋆
                  Eq ((UInt32.ofBitVec a0).At (sp + (-8#32))) ⋆ Body)
                (by rw [hsp5']; exact hsp8) (by ecancel)
                (hsp8 ▸ isAligned_w32_add halSp' 8 (by decide)) fun r1 hr1 => ?_
              refine sl_sub (v := w8_1) (by
                rw [hr1, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
                  hw8_5]) fun r2 hr2 => ?_
              refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, rfl⟩
              · rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1,
                  RegFile.get_set_same _ (by decide)]
              · rw [hr2, RegFile.get_set_same _ (by decide)]
              · rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1,
                  RegFile.get_set_of_ne _ (by decide), ha2_5']
              · rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1,
                  RegFile.get_set_of_ne _ (by decide), hsp5'])
          refine eventually_trans _ _ _ _ h1 fun st ⟨hp, hdm, ha1', ha0', ha2', hsp', hl⟩ => ?_
          rcases st with ⟨⟨⟨rf', dm', csrs'⟩, pc'⟩, tr'⟩
          dsimp only at hp hdm ha1' ha0' ha2' hsp' hl
          rw [hp, hdm, hl]
          have hne : rf'.get .a1 ≠ rf'.get .x0 := by rw [ha1', RegFile.get_x0]; exact ha1Ne0
          refine byteStepCT_beq_step (tgtOff := 0x4fc) hfdBeq (by decide) (by decide)
            (fun heq => absurd heq hne) fun _ => ?_
          have h2 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes cid) 0#32)
              (fun st => st.ms.pc = pcAt 0#32 0x4f8 ∧
                (st.ms.data.dmem =⋆
                  Eq ((UInt32.ofBitVec ra).At sp') ⋆ Eq ((UInt32.ofBitVec a0).At (sp + (-8#32))) ⋆
                  Eq ((UInt32.ofBitVec 0#32).At (sp + (-4#32))) ⋆ Body) ∧
                st.ms.data.regs.get .a0 = w8_1 ∧ st.ms.data.regs.get .a1 = a1 + 16#32 ∧
                st.ms.data.regs.get .a2 = a2 ∧ st.ms.data.regs.get .sp = sp' ∧
                st.leak = [.fetch 0x4ea#32 2, .load (sp + (-4#32)) .W32, .fetch 0x4ec#32 4,
                  .fetch 0x4f0#32 4, .branch false, .fetch 0x4f4#32 2, .fetch 0x4f6#32 2,
                  .store (sp + (-4#32)) .W32])
              ⟨⟨⟨rf', dm5, csrs'⟩, pcAt 0#32 0x4f4⟩,
                [.fetch 0x4ea#32 2, .load (sp + (-4#32)) .W32, .fetch 0x4ec#32 4,
                 .fetch 0x4f0#32 4, .branch false]⟩ :=
            straightLineBlock_sound (cfg := Config.rv32imc) hcLoopB (by
              refine sl_addi (v := a1 + 16#32) (by rw [ha1']; rfl) fun r1 hr1 => ?_
              refine sl_sw (a := sp + (-4#32)) (val := 0#32) (old := a1)
                (R := Eq ((UInt32.ofBitVec ra).At sp') ⋆
                  Eq ((UInt32.ofBitVec a0).At (sp + (-8#32))) ⋆ Body)
                (by rw [hr1, RegFile.get_set_of_ne _ (by decide), hsp']; exact hsp8)
                (by rw [hr1, RegFile.get_x0]) (by ecancel)
                (hsp8 ▸ isAligned_w32_add halSp' 8 (by decide)) fun dm6 hdm6 => ?_
              refine ⟨rfl, by ecancel, ?_, ?_, ?_, ?_, rfl⟩
              · rw [hr1, RegFile.get_set_of_ne _ (by decide), ha0']
              · rw [hr1, RegFile.get_set_same _ (by decide)]
              · rw [hr1, RegFile.get_set_of_ne _ (by decide), ha2']
              · rw [hr1, RegFile.get_set_of_ne _ (by decide), hsp'])
          refine eventually_trans _ _ _ _ h2 fun st2 ⟨hp2, hdm2, ha02, ha12, ha22, hsp2, hl2⟩ => ?_
          rcases st2 with ⟨⟨⟨rf2', dm2', csrs2'⟩, pc2'⟩, tr2'⟩
          dsimp only at hp2 hdm2 ha02 ha12 ha22 hsp2 hl2
          rw [hp2, hl2]
          refine byteStepCT_jal_step (tgtOff := 0x1dc) hfdJal1 (by decide) (by decide) ?_
          refine .done _ ⟨⟨rfl, hdm2, by rw [RegFile.set_x0]; exact ha02,
            by rw [RegFile.set_x0]; exact ha12, by rw [RegFile.set_x0]; exact ha22,
            by rw [RegFile.set_x0]; exact hsp2⟩, rfl⟩)
    rcases hP6 with ⟨hpc6, hmem6, ha0_6, ha1_6, ha2_6, hsp6⟩
    have hlocal6 : BioLocalSramDom ks6.data.dmem :=
      bioLocalSramDom_of_iff (hdm5 ▸ hdm4 ▸ hdm3 ▸ hlocal1) hdom6
    -- Extract `Words8In` for `as_` (hi limbs) and `bs` in `ks6.data.dmem`
    have hmem6' : ks6.data.dmem =⋆
        Eq ((UInt32.ofBitVec ra).At (sp + (-12#32))) ⋆ Eq ((UInt32.ofBitVec a0).At (sp + (-8#32))) ⋆
        Eq ((UInt32.ofBitVec 0#32).At (sp + (-4#32))) ⋆ WordsAt a0 old ⋆ R := by
      dsimp only [Body, sp'] at hmem6
      ecancel
    have hW8A6 : Words8In ks6.data.dmem a1 as_ := hA ra a0 0#32 ks6.data.dmem hmem6'
    have hW8B6 : Words8In ks6.data.dmem a2 bs := hB ra a0 0#32 ks6.data.dmem hmem6'
    obtain ⟨Ra4, hA4⟩ := words8In_at hW8A6 4 (by decide)
    obtain ⟨Ra5, hA5⟩ := words8In_at hW8A6 5 (by decide)
    obtain ⟨Ra6, hA6⟩ := words8In_at hW8A6 6 (by decide)
    obtain ⟨Ra7, hA7⟩ := words8In_at hW8A6 7 (by decide)
    have hA4' : ks6.data.dmem =⋆ Eq ((UInt32.ofBitVec (as_.getD 4 0#32)).At (a1 + 16#32)) ⋆ Ra4 :=
      hA4
    have hA5' : ks6.data.dmem =⋆ Eq ((UInt32.ofBitVec (as_.getD 5 0#32)).At (a1 + 16#32 + 4#32)) ⋆
      Ra5 := by
      rw [BitVec.add_assoc, show (16#32 : BitVec 32) + 4#32 =
        BitVec.ofNat 32 (4 * 5) from rfl]; exact hA5
    have hA6' : ks6.data.dmem =⋆ Eq ((UInt32.ofBitVec (as_.getD 6 0#32)).At (a1 + 16#32 + 8#32)) ⋆
      Ra6 := by
      rw [BitVec.add_assoc, show (16#32 : BitVec 32) + 8#32 =
        BitVec.ofNat 32 (4 * 6) from rfl]; exact hA6
    have hA7' : ks6.data.dmem =⋆ Eq ((UInt32.ofBitVec (as_.getD 7 0#32)).At (a1 + 16#32 + 12#32)) ⋆
      Ra7 := by
      rw [BitVec.add_assoc, show (16#32 : BitVec 32) + 12#32 =
        BitVec.ofNat 32 (4 * 7) from rfl]; exact hA7
    -- 7. Pass 2 multiply (`0x1dc..0x3e8`)
    have hP2Spec := c1m2PassMul_spec (as_.getD 4 0#32) (as_.getD 5 0#32) (as_.getD 6 0#32)
      (as_.getD 7 0#32) hbLen hw1L
    rcases hp2 : c1m2PassMul (as_.getD 4 0#32) (as_.getD 5 0#32) (as_.getD 6 0#32)
      (as_.getD 7 0#32) bs w1 with ⟨s2, c2m⟩
    rw [hp2] at hP2Spec
    rcases hP2Spec with ⟨hs2L, hc2L, _⟩
    have hPass2 := c01_fe_mul_passMul hcid hrel6 hlocal6 hpc6 hbLen hw1L
      ha1_6 ha2_6 (isAligned_w32_add hal1 16 (by decide)) hal2
      hA4' hA5' hA6' hA7' hW8B6 (by rw [hfif6]; exact hfif5)
    rw [hp2] at hPass2
    obtain ⟨c7, sh7, ks7, hE7, hrel7, hpc7, hdm7, ht0_7, ht1_7, ht2_7, hx26_7, ha0_7, ha2_7,
        hsp7, hfif7, hfoth7, hoff7⟩ := hPass2
    -- 8. Pass 2 montRed4 (`0x3e8..0x4ea`)
    match hs2Eq : s2, hs2L with
    | [s20, s21, s22, s23, s24, s25, s26, s27], _ =>
      have hR2Spec := montRed4Words_spec s20 s21 s22 s23 s24 s25 s26 s27
        (c2m.getD 0 0#32) (c2m.getD 1 0#32) (c2m.getD 2 0#32) (c2m.getD 3 0#32) w8_1 (by
          have h1 := c1m2PassMul_spec (as_.getD 0 0#32) (as_.getD 1 0#32) (as_.getD 2 0#32)
            (as_.getD 3 0#32) hbLen (show (List.replicate 8 0#32).length = 8 from rfl)
          rw [hp1] at h1
          have h2 := montRed4Words_spec s10 s11 s12 s13 s14 s15 s16 s17
            (c1m.getD 0 0#32) (c1m.getD 1 0#32) (c1m.getD 2 0#32) (c1m.getD 3 0#32) 0#32 (by decide)
          rw [hr1] at h2
          match hc1mEq : c1m, hc1L with
          | [c10, c11, c12, c13], _ =>
            dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.getD] at h2
            have hZ8 : evalWords32 (List.replicate 8 0#32) = 0 := by decide
            rw [hZ8, Nat.zero_add] at h1
            have haLo : evalWords32 [as_.getD 0 0#32, as_.getD 1 0#32, as_.getD 2 0#32,
                as_.getD 3 0#32] = evalWords32 as_ % 2 ^ 128 := by
              match as_, haLen with
              | [x0, x1, x2, x3, x4, x5, x6, x7], _ =>
                have := x0.isLt; have := x1.isLt; have := x2.isLt; have := x3.isLt
                simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
                  evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero]
                omega
            have hR1E : evalWords32 w1 + 2 ^ 256 * w8_1.toNat =
                feLazyMulPass1 (evalWords32 as_) (evalWords32 bs) := by
              have hEq := h2.2
              simp only [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero] at hEq
              have h1eq := h1.2.2
              rw [h1eq, haLo] at hEq
              exact hEq
            have ⟨_, hW1Lt⟩ := feLazyMulPass1_le_max (a := evalWords32 as_) (evalWords32_8_lt hbLen)
            omega)
      rcases hr2 : montRed4Words s20 s21 s22 s23 s24 s25 s26 s27
        (c2m.getD 0 0#32) (c2m.getD 1 0#32) (c2m.getD 2 0#32) (c2m.getD 3 0#32) w8_1 with ⟨u2, c8⟩
      rw [hr2] at hR2Spec
      have hu2L : u2.length = 8 := hR2Spec.1
      have hRed2 := c01_fe_mul_montRed4 hcid hrel7 (hdm7 ▸ hlocal6) hpc7
        ht0_7 ht1_7 ht2_7 hx26_7 (ha0_7.trans ha0_6) (by simpa [hs2Eq] using hfif7)
      rw [hr2] at hRed2
      obtain ⟨c8s, sh8, ks8, hE8, hrel8, hpc8, hdm8, hc8_8, ha2_8, hsp8', hfif8, hfoth8, hoff8⟩ :=
        hRed2
      -- 9..12. Loop exit + pop 8 limbs + epilogue + `.Llazy_fold_add_reg` (`0x4ea..ret`)
      have hmem8 : ks8.data.dmem =⋆
          Eq ((UInt32.ofBitVec ra).At (sp + (-12#32))) ⋆
          Eq ((UInt32.ofBitVec a0).At (sp + (-8#32))) ⋆
          Eq ((UInt32.ofBitVec 0#32).At (sp + (-4#32))) ⋆ WordsAt a0 old ⋆ R := by
        rw [hdm8, hdm7]; exact hmem6'
      match hu2Eq : u2, hu2L with
      | [u0, u1, u2', u3, u4, u5, u6, u7], _ =>
        obtain ⟨c12, sh12, ks12, hE9_12, hrel12, hpc12, hmem12, ha0_12, hsp_12, hra_12,
            hfif12, hfoth12, hdom9_12, hoff9_12⟩ :=
          c01_fe_mul_epilogue_io hcid hrel8 (hdm8 ▸ hdm7 ▸ hlocal6) hpc8 holdLen hc8_8
            (hsp8'.trans (hsp7.trans hsp6)) hal0 halSp hraEven hmem8 hfif8
        have hgd8 : ∀ (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 32),
            [x0, x1, x2, x3, x4, x5, x6, x7].getD 0 0#32 = x0 ∧
            [x0, x1, x2, x3, x4, x5, x6, x7].getD 1 0#32 = x1 ∧
            [x0, x1, x2, x3, x4, x5, x6, x7].getD 2 0#32 = x2 ∧
            [x0, x1, x2, x3, x4, x5, x6, x7].getD 3 0#32 = x3 ∧
            [x0, x1, x2, x3, x4, x5, x6, x7].getD 4 0#32 = x4 ∧
            [x0, x1, x2, x3, x4, x5, x6, x7].getD 5 0#32 = x5 ∧
            [x0, x1, x2, x3, x4, x5, x6, x7].getD 6 0#32 = x6 ∧
            [x0, x1, x2, x3, x4, x5, x6, x7].getD 7 0#32 = x7 :=
          fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        have hs1g := hgd8 s10 s11 s12 s13 s14 s15 s16 s17
        have hs2g := hgd8 s20 s21 s22 s23 s24 s25 s26 s27
        have hu2g := hgd8 u0 u1 u2' u3 u4 u5 u6 u7
        have hfeMulEq : feMulWords as_ bs = lazyFoldAddWords u0 u1 u2' u3 u4 u5 u6 u7 c8 := by
          unfold feMulWords
          rw [hp1]; dsimp only
          rw [hs1g.1, hs1g.2.1, hs1g.2.2.1, hs1g.2.2.2.1, hs1g.2.2.2.2.1, hs1g.2.2.2.2.2.1,
            hs1g.2.2.2.2.2.2.1, hs1g.2.2.2.2.2.2.2, hr1]; dsimp only
          rw [hp2]; dsimp only
          rw [hs2g.1, hs2g.2.1, hs2g.2.2.1, hs2g.2.2.2.1, hs2g.2.2.2.2.1, hs2g.2.2.2.2.2.1,
            hs2g.2.2.2.2.2.2.1, hs2g.2.2.2.2.2.2.2, hr2]; dsimp only
          rw [hu2g.1, hu2g.2.1, hu2g.2.2.1, hu2g.2.2.2.1, hu2g.2.2.2.2.1, hu2g.2.2.2.2.2.1,
            hu2g.2.2.2.2.2.2.1, hu2g.2.2.2.2.2.2.2]
        have hIoEq : feMulIoOps fid as_ bs =
            List.replicate 8 (.fifoPush fid 0#32) ++
            feMulPassIoOps fid (List.replicate 8 0#32) [s10, s11, s12, s13, s14, s15, s16, s17] ++
            feMulMontRed4IoOps fid s10 s11 s12 s13 s14 s15 s16 s17 w1 ++
            feMulPassIoOps fid w1 [s20, s21, s22, s23, s24, s25, s26, s27] ++
            feMulMontRed4IoOps fid s20 s21 s22 s23 s24 s25 s26 s27
              [u0, u1, u2', u3, u4, u5, u6, u7] ++
            [u0, u1, u2', u3, u4, u5, u6, u7].map (BioIoOp.fifoPop fid) := by
          unfold feMulIoOps
          rw [hp1]; dsimp only
          rw [hs1g.1, hs1g.2.1, hs1g.2.2.1, hs1g.2.2.2.1, hs1g.2.2.2.2.1, hs1g.2.2.2.2.2.1,
            hs1g.2.2.2.2.2.2.1, hs1g.2.2.2.2.2.2.2, hr1]; dsimp only
          rw [hp2]; dsimp only
          rw [hs2g.1, hs2g.2.1, hs2g.2.2.1, hs2g.2.2.2.1, hs2g.2.2.2.2.1, hs2g.2.2.2.2.2.1,
            hs2g.2.2.2.2.2.2.1, hs2g.2.2.2.2.2.2.2, hr2]
        have hE1_6 := coreIoExec_forall_trans (coreIoExec_forall_trans (coreIoExec_forall_trans
          (coreIoExec_forall_trans (coreIoExec_forall_trans hE1 hE2) hE3) hE4) hE5) hE6
        have hE7_12 := coreIoExec_forall_trans (coreIoExec_forall_trans hE7 hE8) hE9_12
        have hEall := coreIoExec_forall_trans hE1_6 hE7_12
        have hflt : ∀ {ca cb sha shb ops pcs},
            (∀ clks : List (BitVec 30), clks.length = pcs.length →
              CoreIoExec cid ca sha clks cb shb ops pcs) → shb.filter = sha.filter := fun h =>
          ((h (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.2.2.2.2.1).trans
            (applyBioIoOps_filter _ _)
        have hdom6_0 : ∀ a, a ∈ ks6.data.dmem ↔ a ∈ dm0 := fun a =>
          (hdom6 a).trans (by rw [hdm5, hdm4, hdm3]; exact hdom1 a)
        have hdomAll : ∀ a : BitVec 32, a ∈ ks12.data.dmem ↔ a ∈ dm0 := fun a =>
          (hdom9_12 a).trans (by rw [hdm8, hdm7]; exact hdom6_0 a)
        have hoffAll : bioOffDmemPreserved cid dm0 sh₀ sh12 := by
          have h02 := bioOffDmemPreserved_trans hdom1 (hflt hE1) hoff1 hoff2
          have h03 := bioOffDmemPreserved_trans (by rw [hd2]; exact hdom1)
            ((hflt hE2).trans (hflt hE1)) h02 hoff3
          have h04 := bioOffDmemPreserved_trans (by rw [hdm3]; exact hdom1)
            ((hflt hE3).trans ((hflt hE2).trans (hflt hE1))) h03 hoff4
          have h05 := bioOffDmemPreserved_trans (by rw [hdm4, hdm3]; exact hdom1)
            ((hflt hE4).trans ((hflt hE3).trans ((hflt hE2).trans (hflt hE1)))) h04 hoff5
          have h06 := bioOffDmemPreserved_trans (by rw [hdm5, hdm4, hdm3]; exact hdom1)
            ((hflt hE5).trans ((hflt hE4).trans ((hflt hE3).trans ((hflt hE2).trans (hflt hE1)))))
            h05 hoff6
          have h07 := bioOffDmemPreserved_trans hdom6_0 (hflt hE1_6) h06 hoff7
          have h08 := bioOffDmemPreserved_trans (by rw [hdm7]; exact hdom6_0)
            ((hflt hE7).trans (hflt hE1_6)) h07 hoff8
          exact bioOffDmemPreserved_trans (by rw [hdm8, hdm7]; exact hdom6_0)
            ((hflt hE8).trans ((hflt hE7).trans (hflt hE1_6))) h08 hoff9_12
        refine ⟨c12, sh12, ks12, ?_, hrel12, hpc12, by rw [hfeMulEq]; exact hmem12, ha0_12,
          hsp_12, hra_12, hfif12,
          fun f hf => by
            rw [hfoth12 f hf, hfoth8 f hf, hfoth7 f hf, hfif6,
              hfoth5 f hf, hfoth4 f hf, hfif3, hfoth2 f hf, hfif1],
          hdomAll, hoffAll⟩
        rw [hIoEq]
        simpa only [feMulPcs, hs1Eq, hs2Eq, List.nil_append, List.append_nil,
          List.append_assoc, List.cons_append] using hEall

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C01
