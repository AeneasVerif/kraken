/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0CmdsBasic
import Kraken.RISCV.Regs

/-!
# Core 0 Command Handlers — 3-Core Ring Rotation & Ring-Sum INTT (`MlKem3Prod.Core0CmdsRing`)

Zero-Kraken-TCB `CoreIoExec 0` / `Core0HostExec` theorems for the two 3-core ring commands of
`k4_mlkem3_768_prod_c0`:
1. **CMD 5** `.L_cmd_rotate_vec` (`0x718..0x73c`): `c0_rotate_vec_iter_exec` (per-word
   `CoreIoExec 0` for 3-core Kahn interleaving) & `c0_cmd_rotate_vec_exec` (full `Core0HostExec`).
2. **CMD 11** `.L_cmd_ring_sum_intt3` (`0x8ac..0x8d8`): `c0_ring_sum_iter_exec` (per-word
   `CoreIoExec 0`) & `c0_cmd_ring_sum_intt3_exec` (full `Core0HostExec`).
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

/-! ## 1. CMD 5 `.L_cmd_rotate_vec` (`0x718..0x73c`) -/

def c0RotateIterPcs : List (BitVec 32) :=
  [0x724#32, 0x728#32, 0x72a#32, 0x72c#32, 0x72e#32, 0x730#32]

noncomputable def c0CmdRotateVecPcs : List (BitVec 32) :=
  [0x718#32] ++ c0BarrierPcs ++ [0x71c#32, 0x720#32] ++
  (List.replicate 128 c0RotateIterPcs).flatten ++
  [0x734#32] ++ c0BarrierPcs ++ [0x738#32]

/-- Interleaved `FIFO0` push (`outWs`) and `FIFO2` pop (`inWs`) ops for `.L_cmd_rotate_vec`. -/
def rotateVecOps : List (BitVec 32) → List (BitVec 32) → List BioIoOp
  | [], _ | _, [] => []
  | o :: os, i :: is =>
    .fifoPush ⟨0, by decide⟩ o :: .fifoPop ⟨2, by decide⟩ i :: rotateVecOps os is

/-- Single-word iteration (`0x724..0x734`) of `.L_cmd_rotate_vec` as a pure `CoreIoExec 0` step. -/
theorem c0_rotate_vec_iter_exec {c : BioCoreState} {sh : BioSharedState}
    {st polyA vb rest2 : List (BitVec 32)} {idx : Nat} {inW : BitVec 32}
    (hs : Core0SramState c sh st polyA vb) (hreg : Core0RegInv c.regs) (hidx : idx < 128)
    (hpc : c.pc = 0x724#32)
    (hx11 : c.regs.X11 = c0VecBufBase + BitVec.ofNat 32 (4 * idx))
    (hx12 : c.regs.X12 = c0VecBufBase + 512#32)
    (hw0 : (sh.fifos.get ⟨0, by decide⟩).writable = true)
    (hf2 : (sh.fifos.get ⟨2, by decide⟩).entries = inW :: rest2) :
    let outW := vb[idx]'(by have := hs.2.2.2.2.2.1; omega)
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = c0RotateIterPcs.length →
        CoreIoExec 0 c sh clks c₁ sh₁
          [.fifoPush ⟨0, by decide⟩ outW, .fifoPop ⟨2, by decide⟩ inW] c0RotateIterPcs) ∧
      Core0SramState c₁ sh₁ st polyA (vb.set idx inW) ∧ Core0RegInv c₁.regs ∧
      c₁.pc = (if idx + 1 != 128 then 0x724#32 else 0x734#32) ∧
      c₁.regs.X11 = c0VecBufBase + BitVec.ofNat 32 (4 * (idx + 1)) ∧
      c₁.regs.X12 = c0VecBufBase + 512#32 ∧
      sh₁.fifos =
        (sh.fifos.set ⟨0, by decide⟩ ((sh.fifos.get ⟨0, by decide⟩).push outW)).set
          ⟨2, by decide⟩ (sh.fifos.get ⟨2, by decide⟩).pop.2 ∧
      sh₁.eventBits = sh.eventBits ∧ sh₁.fifoEvents = sh.fifoEvents := by
  dsimp only
  have hstL := hs.2.2.2.1; have hpL := hs.2.2.2.2.1; have hvL := hs.2.2.2.2.2.1
  obtain ⟨outW, houtW⟩ : ∃ w : BitVec 32, w = vb[idx]'(by omega) := ⟨_, rfl⟩
  let aV := c0VecBufBase + BitVec.ofNat 32 (4 * idx)
  obtain ⟨cA, shA, stA, pA, vbA, rfA, hLd, hsA, hpcA, hregA, _, _,
      ⟨hstA, hpA, hvbA, hAx10, hApres⟩, hfA, heA, hfeA⟩ :=
    c0_lift_subr_pcs (lo := 0x724) (hi := 0x728) (pc₀ := 0x724) (ra := 0x728#32)
      (L := [.fetch 0x724#32 4, .load aV .W32])
      (fun rf st₁ p₁ vb₁ => st₁ = st ∧ p₁ = polyA ∧ vb₁ = vb ∧ rf.get .x10 = outW ∧
        ∀ r : Reg, r ≠ .x10 → rf.get r = c.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide)
      (fun pc hpc' => by
        simp only [fetchPcsOfLeak, List.mem_singleton] at hpc'; rw [hpc']; decide)
      hs hpc
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
        have hx11' : dr.get .x11 = aV := by
          rw [hregs, c.toScratchRegFile_get_lt16 (by decide)]; exact hx11
        bct_step ⟨.LW .x10 ⟨.x11, .int64 0⟩⟩
        rw [hx11', words32_load32_sep (ws := vb) (base := c0VecBufBase) (i := idx)
          (by omega) (by omega) rfl (c0_vecBuf_aligned idx hidx) (by ecancel)]
        refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x728 (by decide)).symm,
          ⟨st, polyA, vb, hstL, hpL, hvL, hmem, rfl, rfl, rfl,
            by simp [RegFile.get_set_same, houtW],
            fun r hr => by dsimp only; rw [RegFile.get_set_of_ne _ (Ne.symm hr), hregs]⟩,
          by simp [aV]⟩)
  rw [hstA, hpA, hvbA] at hsA
  have hArc : ∀ r : Reg, r.toNat < 16 → r ≠ .x10 → cA.regs.get r = c.regs.get r := fun r hr h10 =>
    by
    rw [hregA r hr, hApres r h10, c.toScratchRegFile_get_lt16 hr]
  obtain ⟨d0, hdec0, hsz0, hop0, hwf0⟩ := c0_bioDecode_spec hsA.2.2.1 0x728 2
    (.ADD .x16 .x0 .x10) (Or.inl rfl) (by decide) (by decide) (by decide)
  rw [← hpcA] at hdec0
  let cP : BioCoreState := { cA with pc := 0x72a#32 }
  let shP : BioSharedState :=
    { shA with fifos := shA.fifos.set ⟨0, by decide⟩ ((shA.fifos.get ⟨0, by decide⟩).push outW) }
  have hPush : ∀ clk,
      CoreIoExec 0 cA shA [clk] cP shP [.fifoPush ⟨0, by decide⟩ outW] [0x728#32] := fun clk => by
    have h := c0_step_fifoPush (fid := ⟨0, by decide⟩) (rs := .x10) (isAdd := true) clk
      hsA.1 hsA.2.1 hdec0 hwf0 (by simpa [fifoReg] using hop0) (by decide) (by rw [hfA]; exact hw0)
    have hv10 : getBioScratch cA .x10 = outW := (hregA .x10 (by decide)).trans hAx10
    rw [hpcA, hsz0, hv10, show ((0x728#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 =
      0x72a#32 by decide] at h
    exact h
  obtain ⟨d1, hdec1, hsz1, hop1, hwf1⟩ := c0_bioDecode_spec (sh := shP) hsA.2.2.1 0x72a 2
    (.ADD .x10 .x0 .x18) (Or.inl rfl) (by decide) (by decide) (by decide)
  let cQ : BioCoreState := { setBioScratch cP .x10 inW with pc := 0x72c#32 }
  let shQ : BioSharedState :=
    { shP with fifos := shP.fifos.set ⟨2, by decide⟩ (shP.fifos.get ⟨2, by decide⟩).pop.2 }
  have hfP2 : (shP.fifos.get ⟨2, by decide⟩).entries = inW :: rest2 := by
    dsimp only [shP]; rw [Vec4.get_set_of_ne _ (by decide), hfA]; exact hf2
  have hPop : ∀ clk,
      CoreIoExec 0 cP shP [clk] cQ shQ [.fifoPop ⟨2, by decide⟩ inW] [0x72a#32] := fun clk => by
    have h := c0_step_fifoPop (c := cP) (sh := shP) (fid := ⟨2, by decide⟩) (rd := .x10) (isAdd :=
      true) clk
      hsA.1 hsA.2.1 hdec1 hwf1 (by simpa [fifoReg] using hop1) (by decide) (by decide) hfP2
    rw [hsz1, show ((0x72a#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 =
      0x72c#32 by decide] at h
    exact h
  have hsQ : Core0SramState cQ shQ st polyA vb :=
    ⟨hsA.1, hsA.2.1, hsA.2.2.1, hstL, hpL, hvL,
     hsA.2.2.2.2.2.2.1, hsA.2.2.2.2.2.2.2.1, hsA.2.2.2.2.2.2.2.2⟩
  let outPc : BitVec 32 := if idx + 1 != 128 then 0x724#32 else 0x734#32
  let postLk : LeakTrace 32 :=
    [.fetch 0x72c#32 2, .store aV .W32, .fetch 0x72e#32 2, .fetch 0x730#32 4,
     .branch (idx + 1 != 128)]
  obtain ⟨c2, sh2, st2, p2, vb2, rf2, hPost, hs2, hpc2, hreg2, _, _,
      ⟨hst2, hp2, hvb2, h2x11, h2pres⟩, hf2', he2, hfe2⟩ :=
    c0_lift_subr_pcs (lo := 0x72c) (hi := 0x734) (pc₀ := 0x72c) (ra := outPc) (L := postLk)
      (fun rf st₁ p₁ vb₁ => st₁ = st ∧ p₁ = polyA ∧ vb₁ = vb.set idx inW ∧
        rf.get .x11 = c0VecBufBase + BitVec.ofNat 32 (4 * (idx + 1)) ∧
        ∀ r : Reg, r ≠ .x11 → rf.get r = cQ.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide)
      (fun pc hpc' => List.all_eq_true.mp (by decide :
        ([0x72c#32, 0x72e#32, 0x730#32].all c0PcPure) = true) pc
        (by simpa [postLk, fetchPcsOfLeak] using hpc'))
      hsQ rfl
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
        have hx10' : dr.get .x10 = inW := by
          rw [hregs, cQ.toScratchRegFile_get_lt16 (by decide)]; rfl
        have hx11' : dr.get .x11 = aV := by
          rw [hregs, cQ.toScratchRegFile_get_lt16 (by decide)]
          exact (hArc .x11 (by decide) (by decide)).trans hx11
        have hx12' : dr.get .x12 = c0VecBufBase + 512#32 := by
          rw [hregs, cQ.toScratchRegFile_get_lt16 (by decide)]
          exact (hArc .x12 (by decide) (by decide)).trans hx12
        bct_step ⟨.SW .x10 ⟨.x11, .int64 0⟩⟩
        rw [hx10', hx11']
        refine words32_store32_sep_cont (ws := vb) (base := c0VecBufBase) (i := idx)
          (by omega) (by omega) rfl (c0_vecBuf_aligned idx hidx) (by ecancel) fun dm1 hdm1 => ?_
        bct_step ⟨.ADDI .x11 .x11 (.int64 4)⟩
        rw [hx11', c0_vecBuf_step idx]
        bct_step ⟨.BNE .x11 .x12 (.int64 (-12))⟩
        rw [hx12', bne_vecBuf_eq (idx + 1) (by omega)]
        by_cases hc : (idx + 1 != 128) = true
        · simp only [hc, ↓reduceIte]
          bct_jmp 0x730 0x734 (-12) 0x724
          refine .done _ ⟨by
            simp only [outPc, hc,
              ↓reduceIte]; exact (int64_ofNat_eq_zeroExtend 0x724 (by decide)).symm,
            ⟨st, polyA, vb.set idx inW, hstL, hpL, by simp [hvL], by ecancel, rfl, rfl, rfl,
              by simp [RegFile.get_set_same],
              fun r hr => by dsimp only; rw [RegFile.get_set_of_ne _ (Ne.symm hr), hregs]⟩,
            by simp [postLk, aV, hc]⟩
        · have hcf : (idx + 1 != 128) = false := Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
          refine .done _ ⟨by
            simp only [outPc, hcf, Bool.false_eq_true,
              ↓reduceIte]; exact (int64_ofNat_eq_zeroExtend 0x734 (by decide)).symm,
            ⟨st, polyA, vb.set idx inW, hstL, hpL, by simp [hvL], by ecancel, rfl, rfl, rfl,
              by simp [RegFile.get_set_same],
              fun r hr => by dsimp only; rw [RegFile.get_set_of_ne _ (Ne.symm hr), hregs]⟩,
            by simp [postLk, aV, hcf]⟩)
  rw [hst2, hp2, hvb2] at hs2
  have h2rc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [10, 11] → c2.regs.get r = c.regs.get r :=
    fun r hr hnm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnm
      rw [hreg2 r hr, h2pres r (reg_ne_of_toNat_ne hnm.2), cQ.toScratchRegFile_get_lt16 hr]
      have hQc : cQ.regs.get r = cA.regs.get r := by
        cases r <;> first | rfl | exact absurd rfl hnm.1 | exact absurd hr (by decide)
      rw [hQc, hArc r hr (reg_ne_of_toNat_ne hnm.1)]
  refine ⟨c2, sh2, fun clks hcl => ?_, hs2,
    core0RegInv_of_pres hreg h2rc (by decide) (by decide) (by decide) (by decide) (by decide),
    hpc2, (hreg2 .x11 (by decide)).trans h2x11, (h2rc .x12 (by decide) (by decide)).trans hx12,
    by rw [hf2']; dsimp only [shQ, shP]; rw [Vec4.get_set_of_ne _ (by decide), hfA, houtW],
    he2.trans heA, hfe2.trans hfeA⟩
  rcases clks with _ | ⟨k0, _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | ⟨k4, _ | ⟨k5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    try (simp [c0RotateIterPcs] at hcl; done)
  rw [← houtW]
  simpa [c0RotateIterPcs, postLk, fetchPcsOfLeak] using
    (((hLd [k0] rfl).trans (hPush k1)).trans (hPop k2)).trans (hPost [k3, k4, k5] rfl)

/-- **CMD 5 `.L_cmd_rotate_vec` (`0x718..0x73c`) Full `Core0HostExec` Theorem:**
executes entry barrier, streams all 128 words of `vecBuf` to `FIFO0` while receiving 128 words
`inVec` from `FIFO2` into `vecBuf`, executes exit barrier (restoring `phase`), and returns to
`.L_cmd_loop` (`0x020`). -/
theorem c0_cmd_rotate_vec_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st polyA vecBuf inVec rest2 : List (BitVec 32)} {phase : Nat}
    (hs₀ : Core0SramState c₀ sh₀ st polyA vecBuf) (hreg₀ : Core0RegInv c₀.regs)
    (hpc : c₀.pc = 0x718#32) (hph : phase = 0 ∨ phase = 3)
    (hst0 : st[0]'(by have := hs₀.2.2.2.1; omega) = BitVec.ofNat 32 phase)
    (hinL : inVec.length = 128)
    (hf0Empty : (sh₀.fifos.get ⟨0, by decide⟩).entries = [])
    (hf2 : (sh₀.fifos.get ⟨2, by decide⟩).entries = inVec ++ rest2)
    (hready1 : (BitVec.ofNat 32 (2 <<< phase) &&& sh₀.aggregatedEvents) ≠ 0#32)
    (hready2 : ∀ evMid : BitVec 24,
      evMid = (sh₀.eventBits &&& ~~~BitVec.ofNat 24 (7 <<< (phase ^^^ 3))) |||
        BitVec.ofNat 24 (4 <<< phase) →
      ∀ shMid : BioSharedState,
        shMid.eventBits = evMid → shMid.fifoEvents = sh₀.fifoEvents →
        (shMid.fifos.get ⟨0, by decide⟩).entries = [] →
        (shMid.fifos.get ⟨2, by decide⟩).entries = rest2 →
        (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → fid ≠ ⟨2, by decide⟩ →
          shMid.fifos.get fid = sh₀.fifos.get fid) →
        (BitVec.ofNat 32 (2 <<< (phase ^^^ 3)) &&& shMid.aggregatedEvents) ≠ 0#32) :
    let ph' := phase ^^^ 3
    let mClr1 := BitVec.ofNat 24 (7 <<< ph')
    let mSet1 := BitVec.ofNat 24 (4 <<< phase)
    let mClr2 := BitVec.ofNat 24 (7 <<< phase)
    let mSet2 := BitVec.ofNat 24 (4 <<< ph')
    let evMid := (sh₀.eventBits &&& ~~~mClr1) ||| mSet1
    let evFin := (evMid &&& ~~~mClr2) ||| mSet2
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (agg2 : BitVec 32),
      let ops :=
        [.evWait (BitVec.ofNat 32 (2 <<< phase)) sh₀.aggregatedEvents, .evClr mClr1,
          .evSet mSet1] ++
        rotateVecOps vecBuf inVec ++
        [.evWait (BitVec.ofNat 32 (2 <<< ph')) agg2, .evClr mClr2, .evSet mSet2]
      Core0HostExec c₀ sh₀ c₁ sh₁ ops c0CmdRotateVecPcs ∧
      Core0SramState c₁ sh₁ ((st.set 0 (BitVec.ofNat 32 ph')).set 0 (BitVec.ofNat 32 phase))
        polyA inVec ∧
      Core0RegInv c₁.regs ∧ c₁.pc = 0x020#32 ∧
      (sh₁.fifos.get ⟨0, by decide⟩).entries = [] ∧
      (sh₁.fifos.get ⟨2, by decide⟩).entries = rest2 ∧
      (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → fid ≠ ⟨2, by decide⟩ →
        sh₁.fifos.get fid = sh₀.fifos.get fid) ∧
      sh₁.eventBits = evFin ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  dsimp only
  have hstL := hs₀.2.2.2.1; have hpL := hs₀.2.2.2.2.1; have hvL := hs₀.2.2.2.2.2.1
  let ph' := phase ^^^ 3
  have hph' : ph' = 0 ∨ ph' = 3 := by rcases hph with rfl | rfl <;> simp [ph']
  have hphBack : ph' ^^^ 3 = phase := by rcases hph with rfl | rfl <;> decide
  obtain ⟨c1, sh1, hJ1, hs1, hreg1, hpc1, h1x1, _, _, _, hf1, he1, hfe1⟩ :=
    c0_jal_exec (pcNat := 0x718) (sz := 4) (tgt := 0x060) (off := -1720) (rd := .x1)
      hs₀ hreg₀ hpc (Or.inr rfl) (by decide) (by decide) (Or.inr rfl) (by decide) (by decide)
      (by decide) (c0_jal32_fd 0x718 (-1720) .x1 (by decide) (by decide) (by decide) (by decide))
      (by decide)
  have hagg1 : sh1.aggregatedEvents = sh₀.aggregatedEvents := by
    unfold BioSharedState.aggregatedEvents; rw [hf1, he1, hfe1]
  obtain ⟨c2, sh2, hBar1, hs2, hreg2, hpc2, hf2', he2, hfe2⟩ :=
    c0_do_barrier_exec hs1 hreg1 hpc1 (h1x1 rfl) (by decide) hph hst0 (by rw [hagg1]; exact hready1)
  let stB1 := st.set 0 (BitVec.ofNat 32 ph')
  obtain ⟨c3, sh3, st3, p3, vb3, rf3, hSetup, hs3, hpc3, hreg3, _, _,
      ⟨hst3, hp3, hvb3, h3x11, h3x12, h3pres⟩, hf3, he3, hfe3⟩ :=
    c0_lift_subr_pcs (lo := 0x71c) (hi := 0x724) (pc₀ := 0x71c) (ra := 0x724#32)
      (L := [.fetch 0x71c#32 4, .fetch 0x720#32 4])
      (fun rf st' p' vb' => st' = stB1 ∧ p' = polyA ∧ vb' = vecBuf ∧
        rf.get .x11 = c0VecBufBase ∧ rf.get .x12 = c0VecBufBase + 512#32 ∧
        ∀ r : Reg, r.toNat ∉ [11, 12] → rf.get r = c2.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide)
      (fun pc hpc' => List.all_eq_true.mp (by decide :
        ([0x71c#32, 0x720#32].all c0PcPure) = true) pc (by simpa [fetchPcsOfLeak] using hpc'))
      hs2 hpc2
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
        have hx2' : dr.get .x2 = c0StackBase := by
          rw [hregs, c2.toScratchRegFile_get_lt16 (by decide)]; exact hreg2.1
        bct_step ⟨.ADDI .x11 .x2 (.int64 576)⟩
        rw [hx2', show c0StackBase + BitVec.setWidth 32 (Int64.toBitVec 576) =
          c0VecBufBase by decide]
        bct_step ⟨.ADDI .x12 .x11 (.int64 512)⟩
        rw [show BitVec.setWidth 32 (Int64.toBitVec 512) = 512#32 by decide]
        refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x724 (by decide)).symm,
          ⟨stB1, polyA, vecBuf, by simp [stB1, hstL], hpL, hvL, hmem, rfl, rfl, rfl,
            by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
            by simp [RegFile.get_set_same],
            fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
              dsimp only
              rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2)),
                RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)), hregs]⟩, rfl⟩)
  rw [hst3, hp3, hvb3] at hs3
  have h3rc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [11, 12] → c3.regs.get r = c2.regs.get r :=
    fun r hr hnm => by rw [hreg3 r hr, h3pres r hnm, c2.toScratchRegFile_get_lt16 hr]
  have hreg3' :=
    core0RegInv_of_pres hreg2 h3rc (by decide) (by decide) (by decide) (by decide) (by decide)
  have hLoop : ∀ (n idx : Nat) (vb inRem : List (BitVec 32)) (c : BioCoreState)
    (sh : BioSharedState),
      idx + n = 128 → 1 ≤ n → inRem.length = n →
      (hs : Core0SramState c sh stB1 polyA vb) →
      (∀ (j : Nat) (hj : j < 128), vb[j]'(by have := hs.2.2.2.2.2.1; omega) =
        if j < idx then inVec[j]'(by omega) else vecBuf[j]'(by omega)) →
      inRem = inVec.drop idx → Core0RegInv c.regs →
      c.pc = 0x724#32 → c.regs.X11 = c0VecBufBase + BitVec.ofNat 32 (4 * idx) →
      c.regs.X12 = c0VecBufBase + 512#32 →
      (sh.fifos.get ⟨0, by decide⟩).entries = [] →
      (sh.fifos.get ⟨2, by decide⟩).entries = inRem ++ rest2 →
      ∃ (cE : BioCoreState) (shE : BioSharedState),
        Core0HostExec c sh cE shE (rotateVecOps (vecBuf.drop idx) inRem)
          (List.replicate n c0RotateIterPcs).flatten ∧
        Core0SramState cE shE stB1 polyA inVec ∧ Core0RegInv cE.regs ∧ cE.pc = 0x734#32 ∧
        (shE.fifos.get ⟨0, by decide⟩).entries = [] ∧
        (shE.fifos.get ⟨2, by decide⟩).entries = rest2 ∧
        (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → fid ≠ ⟨2, by decide⟩ →
          shE.fifos.get fid = sh.fifos.get fid) ∧
        shE.eventBits = sh.eventBits ∧ shE.fifoEvents = sh.fifoEvents := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ h1; omega
    | succ m ih =>
      intro idx vb inRem c sh hsum _ hinR hs hinv hdrop hreg hpc' hx11' hx12' hf0C hf2C
      match inRem, hinR, hdrop, hf2C with
      | [], hinR, _, _ => simp at hinR
      | wIn :: inRest, hinR, hdrop, hf2C =>
        have hwIn : wIn = inVec[idx]'(by omega) := by
          have h := congrArg List.head? hdrop
          rw [List.head?_drop, List.getElem?_eq_getElem (by omega)] at h
          simpa using h
        have hdropRest : inRest = inVec.drop (idx + 1) := by
          have h := congrArg List.tail hdrop
          simpa [List.tail_drop] using h
        have hvAt : vb[idx]'(by have := hs.2.2.2.2.2.1; omega) = vecBuf[idx]'(by omega) := by
          simpa using hinv idx (by omega)
        have hdropOut : vecBuf.drop idx = vecBuf[idx]'(by omega) :: vecBuf.drop (idx + 1) := by
          rw [List.drop_eq_getElem_cons (by omega)]
        have hw0 : (sh.fifos.get ⟨0, by decide⟩).writable = true := by
          unfold BioFifo.writable; rw [hf0C]; simp [bioFifoDepth]
        obtain ⟨c1, sh1, hIter, hs1, hreg1, hpc1, h1x11, h1x12, hf1', he1, hfe1⟩ :=
          c0_rotate_vec_iter_exec hs hreg (by omega) hpc' hx11' hx12' hw0 hf2C
        let shD : BioSharedState :=
          { sh1 with fifos := sh1.fifos.set ⟨0, by decide⟩ (sh1.fifos.get ⟨0, by decide⟩).pop.2 }
        have hf10 : (sh1.fifos.get ⟨0, by decide⟩).entries = [vb[idx]'(by
          have :=
            hs.2.2.2.2.2.1; omega)] := by
          rw [hf1', Vec4.get_set_of_ne _ (by decide), Vec4.get_set_same]
          unfold BioFifo.push BioFifo.writable; rw [hf0C]; simp [bioFifoDepth]
        have hD0 : (shD.fifos.get ⟨0, by decide⟩).entries = [] := by
          dsimp only [shD]; rw [Vec4.get_set_same]
          cases hf : sh1.fifos.get ⟨0, by decide⟩ with
          | mk es lr => simp only [hf] at hf10; simp [BioFifo.pop, hf10]
        have hD2 : (shD.fifos.get ⟨2, by decide⟩).entries = inRest ++ rest2 := by
          dsimp only [shD]
          rw [Vec4.get_set_of_ne _ (by decide), hf1', Vec4.get_set_same]
          cases hf : sh.fifos.get ⟨2, by decide⟩ with
          | mk es lr => simp only [hf] at hf2C; simp [BioFifo.pop, hf2C]
        have hDOth : ∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → fid ≠ ⟨2, by decide⟩ →
            shD.fifos.get fid = sh.fifos.get fid := fun fid h0 h2 => by
          dsimp only [shD]
          rw [Vec4.get_set_of_ne _ (Ne.symm h0), hf1', Vec4.get_set_of_ne _ (Ne.symm h2),
            Vec4.get_set_of_ne _ (Ne.symm h0)]
        have hsD : Core0SramState c1 shD stB1 polyA (vb.set idx wIn) :=
          ⟨hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2.1, hs1.2.2.2.2.1, hs1.2.2.2.2.2.1,
           hs1.2.2.2.2.2.2.1, hs1.2.2.2.2.2.2.2.1, hs1.2.2.2.2.2.2.2.2⟩
        have hEx1 := (Core0HostExec.of_coreIoExec hIter).trans
          (Core0HostExec.hostDrain0 hf10 (Core0HostExec.refl c1 shD))
        have hinv1 : ∀ (j : Nat) (hj : j < 128),
            (vb.set idx wIn)[j]'(by simp [hs.2.2.2.2.2.1]; omega) =
              if j < idx + 1 then inVec[j]'(by omega) else vecBuf[j]'(by omega) := fun j hj => by
          by_cases heq : j = idx
          · subst heq; simp [hwIn]
          · rw [List.getElem_set_ne (Ne.symm heq), hinv j hj]
            by_cases hlt : j < idx <;> simp [hlt, show (j < idx + 1) ↔ (j < idx) by omega]
        cases m with
        | zero =>
          have hinNil : inRest = [] := List.eq_nil_of_length_eq_zero (by
            simp only [List.length_cons] at hinR; omega)
          subst hinNil
          have hEq : vb.set idx wIn = inVec :=
            List.ext_getElem (by simp [hs.2.2.2.2.2.1, hinL]) fun j hj _ => by
              have hj' : j < 128 := by simp [hs.2.2.2.2.2.1] at hj; omega
              have h := hinv1 j hj'
              simp only [show j < idx + 1 by omega, ↓reduceIte] at h; exact h
          rw [hEq] at hsD
          have hEnd : (idx + 1 != 128) = false := by rw [show idx + 1 = 128 by omega]; rfl
          refine ⟨c1, shD, ?_, hsD, hreg1, by simpa [hEnd] using hpc1, hD0,
            by simpa using hD2, hDOth, he1, hfe1⟩
          rw [hvAt] at hEx1
          rw [hdropOut]
          simp only [rotateVecOps, show rotateVecOps (vecBuf.drop (idx + 1)) [] = [] by
            cases vecBuf.drop (idx + 1) <;> rfl]
          simpa using hEx1
        | succ m' =>
          have hCont : (idx + 1 != 128) = true := by simp only [bne_iff_ne, ne_eq]; omega
          obtain ⟨cE, shE, hRest, hsE, hregE, hpcE, hfE0, hfE2, hfEOth, heE, hfeE⟩ :=
            ih (idx + 1) _ inRest c1 shD (by omega) (by omega) (by simp at hinR; omega)
              hsD hinv1 hdropRest hreg1 (by simpa [hCont] using hpc1) h1x11 h1x12 hD0 hD2
          refine ⟨cE, shE, ?_, hsE, hregE, hpcE, hfE0, hfE2,
            fun fid h0 h2 => (hfEOth fid h0 h2).trans (hDOth fid h0 h2),
            heE.trans he1, hfeE.trans hfe1⟩
          rw [hvAt] at hEx1
          rw [hdropOut]
          simpa [rotateVecOps, List.replicate_succ, List.flatten_cons] using hEx1.trans hRest
  obtain ⟨c4, sh4, hLp, hs4, hreg4, hpc4, hf40, hf42, hf4Oth, he4, hfe4⟩ :=
    hLoop 128 0 vecBuf inVec c3 sh3 rfl (by decide) hinL hs3 (fun j _ => by simp) (by simp)
      hreg3' hpc3
      (by change c3.regs.get .x11 = _; rw [hreg3 .x11 (by decide), h3x11]; simp)
      ((hreg3 .x12 (by decide)).trans h3x12) (by rw [hf3, hf2', hf1]; exact hf0Empty)
      (by rw [hf3, hf2', hf1]; exact hf2)
  obtain ⟨c5, sh5, hJ2, hs5, hreg5, hpc5, h5x1, _, _, _, hf5, he5, hfe5⟩ :=
    c0_jal_exec (pcNat := 0x734) (sz := 4) (tgt := 0x060) (off := -1748) (rd := .x1)
      hs4 hreg4 hpc4 (Or.inr rfl) (by decide) (by decide) (Or.inr rfl) (by decide) (by decide)
      (by decide) (c0_jal32_fd 0x734 (-1748) .x1 (by decide) (by decide) (by decide) (by decide))
      (by decide)
  have he5Eq : sh5.eventBits =
      (sh₀.eventBits &&& ~~~BitVec.ofNat 24 (7 <<< ph')) ||| BitVec.ofNat 24 (4 <<< phase) := by
    rw [he5, he4, he3, he2, he1]
  have hfe5Eq : sh5.fifoEvents = sh₀.fifoEvents := by rw [hfe5, hfe4, hfe3, hfe2, hfe1]
  have hReady5 : (BitVec.ofNat 32 (2 <<< ph') &&& sh5.aggregatedEvents) ≠ 0#32 :=
    hready2 _ rfl sh5 he5Eq hfe5Eq (by rw [hf5]; exact hf40) (by rw [hf5]; exact hf42)
      (fun fid h0 h2 => by rw [hf5, hf4Oth fid h0 h2, hf3, hf2', hf1])
  obtain ⟨c6, sh6, hBar2, hs6, hreg6, hpc6, hf6, he6, hfe6⟩ :=
    c0_do_barrier_exec hs5 hreg5 hpc5 (h5x1 rfl) (by decide) hph' (by simp [stB1]) hReady5
  obtain ⟨c7, sh7, hJ3, hs7, hreg7, hpc7, _, _, _, _, hf7, he7, hfe7⟩ :=
    c0_jal_exec (pcNat := 0x738) (sz := 4) (tgt := 0x020) (off := -1816) (rd := .x0)
      hs6 hreg6 hpc6 (Or.inr rfl) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide)
      (by decide) (c0_jal32_fd 0x738 (-1816) .x0 (by decide) (by decide) (by decide) (by decide))
      (by decide)
  refine ⟨c7, sh7, sh5.aggregatedEvents, ?_, by simpa [stB1, hphBack] using hs7, hreg7, hpc7,
    by rw [hf7, hf6, hf5]; exact hf40, by rw [hf7, hf6, hf5]; exact hf42,
    fun fid h0 h2 => by rw [hf7, hf6, hf5, hf4Oth fid h0 h2, hf3, hf2', hf1],
    by rw [he7, he6, hphBack, he5Eq], by rw [hfe7, hfe6, hfe5Eq]⟩
  have hAll := (((((Core0HostExec.of_single hJ1).trans
    (Core0HostExec.of_coreIoExec (fun clks hcl => hBar1 clks hcl))).trans
    (Core0HostExec.of_coreIoExec hSetup)).trans hLp).trans
    ((Core0HostExec.of_single hJ2).trans
      (Core0HostExec.of_coreIoExec (fun clks hcl => hBar2 clks hcl)))).trans
    (Core0HostExec.of_single hJ3)
  rw [hagg1] at hAll
  simp only [c0CmdRotateVecPcs, hphBack, fetchPcsOfLeak, List.append_nil, List.nil_append,
    List.append_assoc] at hAll ⊢
  exact hAll

/-! ## 2. CMD 11 `.L_cmd_ring_sum_intt3` (`0x8ac..0x8d8`) -/

def c0RingSumIterPcs : List (BitVec 32) :=
  [0x8bc#32, 0x8c0#32, 0x8c2#32, 0x8c4#32, 0x8c6#32, 0x8c8#32]

noncomputable def c0CmdRingSumIntt3Pcs : List (BitVec 32) :=
  [0x8ac#32, 0x8b0#32] ++ c0BarrierPcs ++ [0x8b4#32, 0x8b8#32] ++
  (List.replicate 128 c0RingSumIterPcs).flatten ++
  [0x8cc#32] ++ fetchPcsOfLeak (intt1cLeak 0x8d0#32) ++
  [0x8d0#32] ++ c0BarrierPcs ++ [0x8d4#32]

/-- Single-word iteration (`0x8bc..0x8cc`) of `.L_cmd_ring_sum_intt3` as a pure
`CoreIoExec 0` step. -/
theorem c0_ring_sum_iter_exec {c : BioCoreState} {sh : BioSharedState}
    {st pA vecBuf rest2 : List (BitVec 32)} {idx : Nat} {inW : BitVec 32}
    (hs : Core0SramState c sh st pA vecBuf) (hreg : Core0RegInv c.regs) (hidx : idx < 128)
    (hpc : c.pc = 0x8bc#32)
    (hx11 : c.regs.X11 = c0PolyABase + BitVec.ofNat 32 (4 * idx))
    (hx12 : c.regs.X12 = c0PolyABase + 512#32)
    (hf2 : (sh.fifos.get ⟨2, by decide⟩).entries = inW :: rest2) :
    let w' := inW + pA[idx]'(by have := hs.2.2.2.2.1; omega)
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = c0RingSumIterPcs.length →
        CoreIoExec 0 c sh clks c₁ sh₁ [.fifoPop ⟨2, by decide⟩ inW] c0RingSumIterPcs) ∧
      Core0SramState c₁ sh₁ st (pA.set idx w') vecBuf ∧ Core0RegInv c₁.regs ∧
      c₁.pc = (if idx + 1 != 128 then 0x8bc#32 else 0x8cc#32) ∧
      c₁.regs.X11 = c0PolyABase + BitVec.ofNat 32 (4 * (idx + 1)) ∧
      c₁.regs.X12 = c0PolyABase + 512#32 ∧
      sh₁.fifos = sh.fifos.set ⟨2, by decide⟩ (sh.fifos.get ⟨2, by decide⟩).pop.2 ∧
      sh₁.eventBits = sh.eventBits ∧ sh₁.fifoEvents = sh.fifoEvents := by
  dsimp only
  have hstL := hs.2.2.2.1; have hpL := hs.2.2.2.2.1; have hvL := hs.2.2.2.2.2.1
  let wOld := pA[idx]'(by omega); let w' := inW + wOld
  let aP := c0PolyABase + BitVec.ofNat 32 (4 * idx)
  obtain ⟨d0, hdec0, hsz0, hop0, hwf0⟩ := c0_bioDecode_spec hs.2.2.1 0x8bc 4
    (.ADDI .x10 .x18 (.int64 0)) (Or.inr rfl) (by decide) (by decide) (by decide)
  rw [← hpc] at hdec0
  let cP : BioCoreState := { setBioScratch c .x10 inW with pc := 0x8c0#32 }
  let shP : BioSharedState :=
    { sh with fifos := sh.fifos.set ⟨2, by decide⟩ (sh.fifos.get ⟨2, by decide⟩).pop.2 }
  have hPop : ∀ clk,
      CoreIoExec 0 c sh [clk] cP shP [.fifoPop ⟨2, by decide⟩ inW] [0x8bc#32] := fun clk => by
    have h := c0_step_fifoPop (fid := ⟨2, by decide⟩) (rd := .x10) (isAdd := false) clk
      hs.1 hs.2.1 hdec0 hwf0 (by simpa [fifoReg] using hop0) (by decide) (by decide) hf2
    rw [hpc, hsz0, show ((0x8bc#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 =
      0x8c0#32 by decide] at h
    exact h
  have hsP : Core0SramState cP shP st pA vecBuf :=
    ⟨hs.1, hs.2.1, hs.2.2.1, hstL, hpL, hvL,
     hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2⟩
  let outPc : BitVec 32 := if idx + 1 != 128 then 0x8bc#32 else 0x8cc#32
  let postLk : LeakTrace 32 :=
    [.fetch 0x8c0#32 2, .load aP .W32, .fetch 0x8c2#32 2, .fetch 0x8c4#32 2, .store aP .W32,
     .fetch 0x8c6#32 2, .fetch 0x8c8#32 4, .branch (idx + 1 != 128)]
  obtain ⟨c2, sh2, st2, p2, vb2, rf2, hPost, hs2, hpc2, hreg2, _, _,
      ⟨hst2, hp2, hvb2, h2x11, h2pres⟩, hf2', he2, hfe2⟩ :=
    c0_lift_subr_pcs (lo := 0x8c0) (hi := 0x8cc) (pc₀ := 0x8c0) (ra := outPc) (L := postLk)
      (fun rf st₁ p₁ vb₁ => st₁ = st ∧ p₁ = pA.set idx w' ∧ vb₁ = vecBuf ∧
        rf.get .x11 = c0PolyABase + BitVec.ofNat 32 (4 * (idx + 1)) ∧
        ∀ r : Reg, r.toNat ∉ [10, 11, 13] → rf.get r = cP.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide)
      (fun pc hpc' => List.all_eq_true.mp (by decide :
        ([0x8c0#32, 0x8c2#32, 0x8c4#32, 0x8c6#32, 0x8c8#32].all c0PcPure) = true) pc
        (by simpa [postLk, fetchPcsOfLeak] using hpc'))
      hsP rfl
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
        have hx10' : dr.get .x10 = inW := by
          rw [hregs, cP.toScratchRegFile_get_lt16 (by decide)]; rfl
        have hx11' : dr.get .x11 = aP := by
          rw [hregs, cP.toScratchRegFile_get_lt16 (by decide)]; exact hx11
        have hx12' : dr.get .x12 = c0PolyABase + 512#32 := by
          rw [hregs, cP.toScratchRegFile_get_lt16 (by decide)]; exact hx12
        bct_step ⟨.LW .x13 ⟨.x11, .int64 0⟩⟩
        rw [hx11', words32_load32_sep (ws := pA) (base := c0PolyABase) (i := idx)
          (by omega) (by omega) rfl (c0PolyA_aligned idx hidx) (by ecancel)]
        bct_step ⟨.ADD .x10 .x10 .x13⟩
        rw [hx10']
        bct_step ⟨.SW .x10 ⟨.x11, .int64 0⟩⟩
        rw [hx11']
        refine words32_store32_sep_cont (ws := pA) (base := c0PolyABase) (i := idx)
          (by omega) (by omega) rfl (c0PolyA_aligned idx hidx) (by ecancel) fun dm1 hdm1 => ?_
        bct_step ⟨.ADDI .x11 .x11 (.int64 4)⟩
        rw [hx11', c0PolyA_step_bv idx 1]
        bct_step ⟨.BNE .x11 .x12 (.int64 (-12))⟩
        rw [hx12', bne_polyA_eq (idx + 1) 128 (by omega) (by decide)]
        have hpr : ∀ r : Reg, r.toNat ∉ [10, 11, 13] →
            (((dr.set .x13 wOld).set .x10 w').set .x11
              (c0PolyABase + BitVec.ofNat 32 (4 * (idx + 1)))).get r =
              cP.toScratchRegFile.get r := fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
            RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
            RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2)), hregs]
        have hdm1' : dm1 =⋆ Eq ((words32ToBytes (pA.set idx w')).At c0PolyABase) ⋆
            (Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
              (Eq ((words32ToBytes st).At c0StackBase) ⋆
                (Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ (R ⋆ Std.ExtHashMap.emp)))) := hdm1
        by_cases hc : (idx + 1 != 128) = true
        · simp only [hc, ↓reduceIte]
          bct_jmp 0x8c8 0x8cc (-12) 0x8bc
          refine .done _ ⟨by
            simp only [outPc, hc,
              ↓reduceIte]; exact (int64_ofNat_eq_zeroExtend 0x8bc (by decide)).symm,
            ⟨st, pA.set idx w', vecBuf, hstL, by simp [hpL], hvL,
              by ecancel, rfl, rfl, rfl,
              by simp [RegFile.get_set_same], hpr⟩, by simp [postLk, aP, hc]⟩
        · have hcf : (idx + 1 != 128) = false := Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
          refine .done _ ⟨by
            simp only [outPc, hcf, Bool.false_eq_true,
              ↓reduceIte]; exact (int64_ofNat_eq_zeroExtend 0x8cc (by decide)).symm,
            ⟨st, pA.set idx w', vecBuf, hstL, by simp [hpL], hvL,
              by ecancel, rfl, rfl, rfl,
              by simp [RegFile.get_set_same], hpr⟩, by simp [postLk, aP, hcf]⟩)
  rw [hst2, hp2, hvb2] at hs2
  have h2rc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [10, 11, 13] → c2.regs.get r = c.regs.get r :=
    fun r hr hnm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnm
      rw [hreg2 r hr, h2pres r (by simp [hnm.1, hnm.2.1, hnm.2.2]), cP.toScratchRegFile_get_lt16 hr]
      cases r <;> first | rfl | exact absurd rfl hnm.1 | exact absurd hr (by decide)
  refine ⟨c2, sh2, fun clks hcl => ?_, hs2,
    core0RegInv_of_pres hreg h2rc (by decide) (by decide) (by decide) (by decide) (by decide),
    hpc2, (hreg2 .x11 (by decide)).trans h2x11, (h2rc .x12 (by decide) (by decide)).trans hx12,
    hf2', he2, hfe2⟩
  rcases clks with _ | ⟨k0, _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | ⟨k4, _ | ⟨k5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    try (simp [c0RingSumIterPcs] at hcl; done)
  simpa [c0RingSumIterPcs, postLk, fetchPcsOfLeak] using (hPop k0).trans (hPost [k1, k2, k3, k4,
    k5] rfl)

/-- **CMD 11 `.L_cmd_ring_sum_intt3` (`0x8ac..0x8d8`) Full `Core0HostExec` Theorem:**
pops dummy `arg` from `FIFO0`, executes entry barrier, pops 128 words `inWs` from `FIFO2` and
SWAR-adds `polyA := inWs + polyA`, runs `.L_intt_1c` (`fwInttWords`), executes exit barrier,
and returns to `.L_cmd_loop` (`0x020`). -/
theorem c0_cmd_ring_sum_intt3_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st polyA vecBuf inWs rest0 rest2 : List (BitVec 32)} {arg : BitVec 32} {phase : Nat}
    (hs₀ : Core0SramState c₀ sh₀ st polyA vecBuf) (hreg₀ : Core0RegInv c₀.regs)
    (hpc : c₀.pc = 0x8ac#32) (hph : phase = 0 ∨ phase = 3)
    (hst0 : st[0]'(by have := hs₀.2.2.2.1; omega) = BitVec.ofNat 32 phase)
    (hinL : inWs.length = 128)
    (hf0 : (sh₀.fifos.get ⟨0, by decide⟩).entries = arg :: rest0)
    (hf2 : (sh₀.fifos.get ⟨2, by decide⟩).entries = inWs ++ rest2)
    (hready1 : ∀ sh1 : BioSharedState,
      sh1.eventBits = sh₀.eventBits → sh1.fifoEvents = sh₀.fifoEvents →
      (sh1.fifos.get ⟨0, by decide⟩).entries = rest0 →
      (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → sh1.fifos.get fid = sh₀.fifos.get fid) →
      (BitVec.ofNat 32 (2 <<< phase) &&& sh1.aggregatedEvents) ≠ 0#32)
    (hready2 : ∀ shMid : BioSharedState,
      shMid.eventBits = (sh₀.eventBits &&& ~~~BitVec.ofNat 24 (7 <<< (phase ^^^ 3))) |||
        BitVec.ofNat 24 (4 <<< phase) →
      shMid.fifoEvents = sh₀.fifoEvents →
      (shMid.fifos.get ⟨0, by decide⟩).entries = rest0 →
      (shMid.fifos.get ⟨2, by decide⟩).entries = rest2 →
      (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → fid ≠ ⟨2, by decide⟩ →
        shMid.fifos.get fid = sh₀.fifos.get fid) →
      (BitVec.ofNat 32 (2 <<< (phase ^^^ 3)) &&& shMid.aggregatedEvents) ≠ 0#32) :
    let ph' := phase ^^^ 3
    let mClr1 := BitVec.ofNat 24 (7 <<< ph')
    let mSet1 := BitVec.ofNat 24 (4 <<< phase)
    let mClr2 := BitVec.ofNat 24 (7 <<< phase)
    let mSet2 := BitVec.ofNat 24 (4 <<< ph')
    let evFin := (((sh₀.eventBits &&& ~~~mClr1) ||| mSet1) &&& ~~~mClr2) ||| mSet2
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (stF : List (BitVec 32)) (agg1 agg2 : BitVec 32),
      let ops :=
        [.fifoPop ⟨0, by decide⟩ arg, .evWait (BitVec.ofNat 32 (2 <<< phase)) agg1,
         .evClr mClr1, .evSet mSet1] ++
        inWs.map (BioIoOp.fifoPop ⟨2, by decide⟩) ++
        [.evWait (BitVec.ofNat 32 (2 <<< ph')) agg2, .evClr mClr2, .evSet mSet2]
      Core0HostExec c₀ sh₀ c₁ sh₁ ops c0CmdRingSumIntt3Pcs ∧
      Core0SramState c₁ sh₁ stF (fwInttWords (words32Add inWs polyA)) vecBuf ∧
      stF.getD 0 0#32 = BitVec.ofNat 32 phase ∧
      Core0RegInv c₁.regs ∧ c₁.pc = 0x020#32 ∧
      (sh₁.fifos.get ⟨0, by decide⟩).entries = rest0 ∧
      (sh₁.fifos.get ⟨2, by decide⟩).entries = rest2 ∧
      (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → fid ≠ ⟨2, by decide⟩ →
        sh₁.fifos.get fid = sh₀.fifos.get fid) ∧
      sh₁.eventBits = evFin ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  dsimp only
  have hstL := hs₀.2.2.2.1; have hpL := hs₀.2.2.2.2.1; have hvL := hs₀.2.2.2.2.2.1
  let ph' := phase ^^^ 3
  have hph' : ph' = 0 ∨ ph' = 3 := by rcases hph with rfl | rfl <;> simp [ph']
  have hphBack : ph' ^^^ 3 = phase := by rcases hph with rfl | rfl <;> decide
  obtain ⟨d0, hdec0, hsz0, hop0, hwf0⟩ := c0_bioDecode_spec hs₀.2.2.1 0x8ac 4
    (.ADDI .x15 .x16 (.int64 0)) (Or.inr rfl) (by decide) (by decide) (by decide)
  rw [← hpc] at hdec0
  let cP : BioCoreState := { setBioScratch c₀ .x15 arg with pc := 0x8b0#32 }
  let shP : BioSharedState :=
    { sh₀ with fifos := sh₀.fifos.set ⟨0, by decide⟩ (sh₀.fifos.get ⟨0, by decide⟩).pop.2 }
  have hPop0 : ∀ clk,
      CoreIoExec 0 c₀ sh₀ [clk] cP shP [.fifoPop ⟨0, by decide⟩ arg] [0x8ac#32] := fun clk => by
    have h := c0_step_fifoPop (fid := ⟨0, by decide⟩) (rd := .x15) (isAdd := false) clk
      hs₀.1 hs₀.2.1 hdec0 hwf0 (by simpa [fifoReg] using hop0) (by decide) (by decide) hf0
    rw [hpc, hsz0, show ((0x8ac#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 =
      0x8b0#32 by decide] at h
    exact h
  have hsP : Core0SramState cP shP st polyA vecBuf :=
    ⟨hs₀.1, hs₀.2.1, hs₀.2.2.1, hstL, hpL, hvL,
     hs₀.2.2.2.2.2.2.1, hs₀.2.2.2.2.2.2.2.1, hs₀.2.2.2.2.2.2.2.2⟩
  have hfP0 : (shP.fifos.get ⟨0, by decide⟩).entries = rest0 := by
    dsimp only [shP]; rw [Vec4.get_set_same]
    cases hf : sh₀.fifos.get ⟨0, by decide⟩ with
    | mk es lr => simp only [hf] at hf0; simp [BioFifo.pop, hf0]
  obtain ⟨c1, sh1, hJ1, hs1, hreg1, hpc1, h1x1, _, _, _, hf1, he1, hfe1⟩ :=
    c0_jal_exec (pcNat := 0x8b0) (sz := 4) (tgt := 0x060) (off := -2128) (rd := .x1)
      hsP hreg₀ rfl (Or.inr rfl) (by decide) (by decide) (Or.inr rfl) (by decide) (by decide)
      (by decide) (c0_jal32_fd 0x8b0 (-2128) .x1 (by decide) (by decide) (by decide) (by decide))
      (by decide)
  have hR1 : (BitVec.ofNat 32 (2 <<< phase) &&& sh1.aggregatedEvents) ≠ 0#32 :=
    hready1 sh1 he1 hfe1 (by rw [hf1]; exact hfP0)
      (fun fid hne => by rw [hf1]; dsimp only [shP]; exact Vec4.get_set_of_ne _ (Ne.symm hne) _)
  obtain ⟨c2, sh2, hBar1, hs2, hreg2, hpc2, hf2', he2, hfe2⟩ :=
    c0_do_barrier_exec hs1 hreg1 hpc1 (h1x1 rfl) (by decide) hph hst0 hR1
  let stB1 := st.set 0 (BitVec.ofNat 32 ph')
  obtain ⟨c3, sh3, st3, p3, vb3, rf3, hSetup, hs3, hpc3, hreg3, _, _,
      ⟨hst3, hp3, hvb3, h3x11, h3x12, h3pres⟩, hf3, he3, hfe3⟩ :=
    c0_lift_subr_pcs (lo := 0x8b4) (hi := 0x8bc) (pc₀ := 0x8b4) (ra := 0x8bc#32)
      (L := [.fetch 0x8b4#32 4, .fetch 0x8b8#32 4])
      (fun rf st' p' vb' => st' = stB1 ∧ p' = polyA ∧ vb' = vecBuf ∧
        rf.get .x11 = c0PolyABase ∧ rf.get .x12 = c0PolyABase + 512#32 ∧
        ∀ r : Reg, r.toNat ∉ [11, 12] → rf.get r = c2.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide)
      (fun pc hpc' => List.all_eq_true.mp (by decide :
        ([0x8b4#32, 0x8b8#32].all c0PcPure) = true) pc (by simpa [fetchPcsOfLeak] using hpc'))
      hs2 hpc2
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
        have hx2' : dr.get .x2 = c0StackBase := by
          rw [hregs, c2.toScratchRegFile_get_lt16 (by decide)]; exact hreg2.1
        bct_step ⟨.ADDI .x11 .x2 (.int64 64)⟩
        rw [hx2', show c0StackBase + BitVec.setWidth 32 (Int64.toBitVec 64) = c0PolyABase by decide]
        bct_step ⟨.ADDI .x12 .x11 (.int64 512)⟩
        rw [show BitVec.setWidth 32 (Int64.toBitVec 512) = 512#32 by decide]
        refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x8bc (by decide)).symm,
          ⟨stB1, polyA, vecBuf, by simp [stB1, hstL], hpL, hvL, hmem, rfl, rfl, rfl,
            by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
            by simp [RegFile.get_set_same],
            fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
              dsimp only
              rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2)),
                RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)), hregs]⟩, rfl⟩)
  rw [hst3, hp3, hvb3] at hs3
  have h3rc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [11, 12] → c3.regs.get r = c2.regs.get r :=
    fun r hr hnm => by rw [hreg3 r hr, h3pres r hnm, c2.toScratchRegFile_get_lt16 hr]
  have hreg3' :=
    core0RegInv_of_pres hreg2 h3rc (by decide) (by decide) (by decide) (by decide) (by decide)
  have hLoop : ∀ (n idx : Nat) (pA inRem : List (BitVec 32)) (c : BioCoreState)
    (sh : BioSharedState),
      idx + n = 128 → 1 ≤ n → inRem.length = n →
      (hs : Core0SramState c sh stB1 pA vecBuf) →
      (∀ (j : Nat) (hj : j < 128), pA[j]'(by have := hs.2.2.2.2.1; omega) =
        if j < idx then inWs[j]'(by omega) + polyA[j]'(by omega) else polyA[j]'(by omega)) →
      inRem = inWs.drop idx → Core0RegInv c.regs →
      c.pc = 0x8bc#32 → c.regs.X11 = c0PolyABase + BitVec.ofNat 32 (4 * idx) →
      c.regs.X12 = c0PolyABase + 512#32 →
      (sh.fifos.get ⟨2, by decide⟩).entries = inRem ++ rest2 →
      ∃ (cE : BioCoreState) (shE : BioSharedState),
        Core0HostExec c sh cE shE (inRem.map (BioIoOp.fifoPop ⟨2, by decide⟩))
          (List.replicate n c0RingSumIterPcs).flatten ∧
        Core0SramState cE shE stB1 (words32Add inWs polyA) vecBuf ∧ Core0RegInv cE.regs ∧
        cE.pc = 0x8cc#32 ∧
        (shE.fifos.get ⟨2, by decide⟩).entries = rest2 ∧
        (∀ fid : FifoId, fid ≠ ⟨2, by decide⟩ → shE.fifos.get fid = sh.fifos.get fid) ∧
        shE.eventBits = sh.eventBits ∧ shE.fifoEvents = sh.fifoEvents := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ h1; omega
    | succ m ih =>
      intro idx pA inRem c sh hsum _ hinR hs hinv hdrop hreg hpc' hx11' hx12' hf2C
      match inRem, hinR, hdrop, hf2C with
      | [], hinR, _, _ => simp at hinR
      | wIn :: inRest, hinR, hdrop, hf2C =>
        have hwIn : wIn = inWs[idx]'(by omega) := by
          have h := congrArg List.head? hdrop
          rw [List.head?_drop, List.getElem?_eq_getElem (by omega)] at h
          simpa using h
        have hdropRest : inRest = inWs.drop (idx + 1) := by
          have h := congrArg List.tail hdrop
          simpa [List.tail_drop] using h
        have hpAt : pA[idx]'(by have := hs.2.2.2.2.1; omega) = polyA[idx]'(by omega) := by
          simpa using hinv idx (by omega)
        obtain ⟨c1, sh1, hIter, hs1, hreg1, hpc1, h1x11, h1x12, hf1', he1, hfe1⟩ :=
          c0_ring_sum_iter_exec hs hreg (by omega) hpc' hx11' hx12' hf2C
        have hf12 : (sh1.fifos.get ⟨2, by decide⟩).entries = inRest ++ rest2 := by
          rw [hf1', Vec4.get_set_same]
          cases hf : sh.fifos.get ⟨2, by decide⟩ with
          | mk es lr => simp only [hf] at hf2C; simp [BioFifo.pop, hf2C]
        have hf1Oth : ∀ fid : FifoId, fid ≠ ⟨2, by decide⟩ → sh1.fifos.get fid = sh.fifos.get fid :=
          fun fid hne => by rw [hf1', Vec4.get_set_of_ne _ (Ne.symm hne)]
        have hinv1 : ∀ (j : Nat) (hj : j < 128),
            (pA.set idx (wIn + pA[idx]'(by
              have :=
                hs.2.2.2.2.1; omega)))[j]'(by simp [hs.2.2.2.2.1]; omega) =
              if j < idx + 1 then inWs[j]'(by omega) +
                polyA[j]'(by omega) else polyA[j]'(by omega) := by
          intro j hj
          by_cases heq : j = idx
          · subst heq; simp [hwIn, hpAt]
          · rw [List.getElem_set_ne (Ne.symm heq), hinv j hj]
            by_cases hlt : j < idx <;> simp [hlt, show (j < idx + 1) ↔ (j < idx) by omega]
        cases m with
        | zero =>
          have hinNil : inRest = [] := List.eq_nil_of_length_eq_zero (by
            simp only [List.length_cons] at hinR; omega)
          subst hinNil
          have hEq : pA.set idx (wIn + pA[idx]'(by have := hs.2.2.2.2.1; omega)) =
            words32Add inWs polyA :=
            List.ext_getElem (by simp [hs.2.2.2.2.1, words32Add, hinL, hpL]) fun j hj _ => by
              have hj' : j < 128 := by simp [hs.2.2.2.2.1] at hj; omega
              have h := hinv1 j hj'
              simp only [show j < idx + 1 by omega, ↓reduceIte] at h; simpa [words32Add] using h
          rw [hEq] at hs1
          have hEnd : (idx + 1 != 128) = false := by rw [show idx + 1 = 128 by omega]; rfl
          refine ⟨c1, sh1, by simpa using Core0HostExec.of_coreIoExec hIter, hs1, hreg1,
            by simpa [hEnd] using hpc1, by simpa using hf12, hf1Oth, he1, hfe1⟩
        | succ m' =>
          have hCont : (idx + 1 != 128) = true := by simp only [bne_iff_ne, ne_eq]; omega
          obtain ⟨cE, shE, hRest, hsE, hregE, hpcE, hfE2, hfEOth, heE, hfeE⟩ :=
            ih (idx + 1) _ inRest c1 sh1 (by omega) (by omega) (by simp at hinR; omega)
              hs1 hinv1 hdropRest hreg1 (by simpa [hCont] using hpc1) h1x11 h1x12 hf12
          refine ⟨cE, shE, ?_, hsE, hregE, hpcE, hfE2,
            fun fid hne => (hfEOth fid hne).trans (hf1Oth fid hne),
            heE.trans he1, hfeE.trans hfe1⟩
          simpa [List.replicate_succ, List.flatten_cons] using
            (Core0HostExec.of_coreIoExec hIter).trans hRest
  obtain ⟨c4, sh4, hLp, hs4, hreg4, hpc4, hf42, hf4Oth, he4, hfe4⟩ :=
    hLoop 128 0 polyA inWs c3 sh3 rfl (by decide) hinL hs3 (fun j _ => by simp) (by simp)
      hreg3' hpc3
      (by change c3.regs.get .x11 = _; rw [hreg3 .x11 (by decide), h3x11]; simp)
      ((hreg3 .x12 (by decide)).trans h3x12)
      (by rw [hf3, hf2', hf1]; dsimp only [shP]; rw [Vec4.get_set_of_ne _ (by decide)]; exact hf2)
  obtain ⟨c5, sh5, hJ2, hs5, hreg5, hpc5, h5x1, _, _, _, hf5, he5, hfe5⟩ :=
    c0_jal_exec (pcNat := 0x8cc) (sz := 4) (tgt := 0x44c) (off := -1152) (rd := .x1)
      hs4 hreg4 hpc4 (Or.inr rfl) (by decide) (by decide) (Or.inr rfl) (by decide) (by decide)
      (by decide) (c0_jal32_fd 0x8cc (-1152) .x1 (by decide) (by decide) (by decide) (by decide))
      (by decide)
  obtain ⟨c6, sh6, stI, hIntt, hs6, hStIPres, hreg6, hpc6, hf6, he6, hfe6⟩ :=
    c0_intt_1c_exec hs5 hreg5 hpc5 (h5x1 rfl) (by decide)
  have hstI0 : stI[0]'(by have := hs6.2.2.2.1; omega) = BitVec.ofNat 32 ph' := by
    have h := hStIPres 0 (by decide)
    rw [← getElem_eq_getD_of_lt stI 0 0#32 (by have := hs6.2.2.2.1; omega),
      ← getElem_eq_getD_of_lt stB1 0 0#32 (by simp [stB1, hstL])] at h
    simpa [stB1] using h
  obtain ⟨c7, sh7, hJ3, hs7, hreg7, hpc7, h7x1, _, _, _, hf7, he7, hfe7⟩ :=
    c0_jal_exec (pcNat := 0x8d0) (sz := 4) (tgt := 0x060) (off := -2160) (rd := .x1)
      hs6 hreg6 hpc6 (Or.inr rfl) (by decide) (by decide) (Or.inr rfl) (by decide) (by decide)
      (by decide) (c0_jal32_fd 0x8d0 (-2160) .x1 (by decide) (by decide) (by decide) (by decide))
      (by decide)
  have he7Eq : sh7.eventBits =
      (sh₀.eventBits &&& ~~~BitVec.ofNat 24 (7 <<< ph')) ||| BitVec.ofNat 24 (4 <<< phase) := by
    rw [he7, he6, he5, he4, he3, he2, he1]
  have hfe7Eq : sh7.fifoEvents = sh₀.fifoEvents := by rw [hfe7, hfe6, hfe5, hfe4, hfe3, hfe2, hfe1]
  have hf70 : (sh7.fifos.get ⟨0, by decide⟩).entries = rest0 := by
    rw [hf7, hf6, hf5, hf4Oth ⟨0, by decide⟩ (by decide), hf3, hf2', hf1]; exact hfP0
  have hf72 : (sh7.fifos.get ⟨2, by decide⟩).entries = rest2 := by
    rw [hf7, hf6, hf5]; exact hf42
  have hf7Oth : ∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → fid ≠ ⟨2, by decide⟩ →
      sh7.fifos.get fid = sh₀.fifos.get fid := fun fid h0 h2 => by
    rw [hf7, hf6, hf5, hf4Oth fid h2, hf3, hf2', hf1]
    dsimp only [shP]; exact Vec4.get_set_of_ne _ (Ne.symm h0) _
  have hR2 : (BitVec.ofNat 32 (2 <<< ph') &&& sh7.aggregatedEvents) ≠ 0#32 :=
    hready2 sh7 he7Eq hfe7Eq hf70 hf72 hf7Oth
  obtain ⟨c8, sh8, hBar2, hs8, hreg8, hpc8, hf8, he8, hfe8⟩ :=
    c0_do_barrier_exec hs7 hreg7 hpc7 (h7x1 rfl) (by decide) hph' hstI0 hR2
  obtain ⟨c9, sh9, hJ4, hs9, hreg9, hpc9, _, _, _, _, hf9, he9, hfe9⟩ :=
    c0_jal_exec (pcNat := 0x8d4) (sz := 4) (tgt := 0x020) (off := -2228) (rd := .x0)
      hs8 hreg8 hpc8 (Or.inr rfl) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide)
      (by decide) (c0_jal32_fd 0x8d4 (-2228) .x0 (by decide) (by decide) (by decide) (by decide))
      (by decide)
  refine ⟨c9, sh9, stI.set 0 (BitVec.ofNat 32 phase), sh1.aggregatedEvents, sh7.aggregatedEvents,
    ?_, by simpa [hphBack] using hs9,
    by rw [← getElem_eq_getD_of_lt _ 0 0#32 (by simp [hs6.2.2.2.1])]; simp,
    hreg9, hpc9,
    by rw [hf9, hf8]; exact hf70, by rw [hf9, hf8]; exact hf72,
    fun fid h0 h2 => by rw [hf9, hf8]; exact hf7Oth fid h0 h2,
    by rw [he9, he8, hphBack, he7Eq], by rw [hfe9, hfe8, hfe7Eq]⟩
  have hAll := ((((((Core0HostExec.of_single hPop0).trans (Core0HostExec.of_single hJ1)).trans
    (Core0HostExec.of_coreIoExec (fun clks hcl => hBar1 clks hcl))).trans
    (Core0HostExec.of_coreIoExec hSetup)).trans hLp).trans
    (((Core0HostExec.of_single hJ2).trans (Core0HostExec.of_coreIoExec hIntt)).trans
      ((Core0HostExec.of_single hJ3).trans
        (Core0HostExec.of_coreIoExec (fun clks hcl => hBar2 clks hcl))))).trans
    (Core0HostExec.of_single hJ4)
  simp only [c0CmdRingSumIntt3Pcs, hphBack, fetchPcsOfLeak, List.append_nil, List.nil_append,
    List.append_assoc] at hAll ⊢
  exact hAll

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
