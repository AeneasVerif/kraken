/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0CmdsBasic
import Kraken.RISCV.Regs

/-!
# Core 0 Command Handlers — CBD/NTT, INTT/CBD/Comp & Decomp/NTT (`MlKem3Prod.Core0CmdsComp`)

Zero-Kraken-TCB `Core0HostExec` theorems for 3 composite Core 0 commands of `k4_mlkem3_768_prod_c0`:
1. **CMD 4** `.L_cmd_cbd_ntt` (`0x6c0..0x718`): `c0_cmd_cbd_ntt_exec`.
2. **CMD 10** `.L_cmd_intt_cbd_comp` (`0x894..0x8ac`): `c0_cmd_intt_cbd_comp_exec`.
3. **CMD 14** `.L_cmd_decomp_du_ntt_pin` (`0x9f4..0xa04`): `c0_cmd_decomp_du_ntt_pin_exec`.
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

/-! ## 1. CMD 4 `.L_cmd_cbd_ntt` (`0x6c0..0x718`) -/

noncomputable def c0CmdCbdNttPcs (flags : BitVec 32) : List (BitVec 32) :=
  [0x6c0#32, 0x6c4#32, 0x6c6#32, 0x6c8#32] ++ cbd2FullPcs false 0x6cc#32 ++ cbdDonePcs flags

/-- **CMD 4 `.L_cmd_cbd_ntt` (`0x6c0..0x718`) Full `Core0HostExec` Theorem:**
pops `flags` + 32 CBD2 words from `FIFO0`, computes `CBD2` + `NTT`, applies optional `flags & 2`
(pin to `vecBuf`), `flags & 8` (add `vecBuf`), `flags & 4` (`ByteEncode_12` to `FIFO0`), and
returns to `.L_cmd_loop` (`0x020`). -/
theorem c0_cmd_cbd_ntt_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st polyA vecBuf ws rest : List (BitVec 32)} {flags : BitVec 32}
    (hs₀ : Core0SramState c₀ sh₀ st polyA vecBuf) (hreg₀ : Core0RegInv c₀.regs)
    (hpc : c₀.pc = 0x6c0#32) (hws : ws.length = 32)
    (hf0 : (sh₀.fifos.get ⟨0, by decide⟩).entries = flags :: (ws ++ rest))
    (henc : (flags &&& 4#32) ≠ 0#32 →
      rest = [] ∧
      (0x01000000#32 &&&
        ({ sh₀ with fifos := sh₀.fifos.set ⟨0, by decide⟩ {} }).aggregatedEvents) ≠ 0#32) :
    let pCbd := cbd2ApplyWords false polyA ws
    let pNtt := fwNttWords pCbd
    let vb1 := if (flags &&& 2#32) == 0#32 then vecBuf else pNtt
    let p2 := if (flags &&& 8#32) == 0#32 then pNtt else words32Add pNtt vb1
    let evEmpty := ({ sh₀ with fifos := sh₀.fifos.set ⟨0, by decide⟩ {} }).aggregatedEvents
    let ops := [.fifoPop ⟨0, by decide⟩ flags] ++ ws.map (BioIoOp.fifoPop ⟨0, by decide⟩) ++
      if (flags &&& 4#32) == 0#32 then []
      else (enc12Stream 0#32 0 p2).map (BioIoOp.fifoPush ⟨0, by decide⟩) ++
        [.evWait 0x01000000#32 evEmpty]
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (stF : List (BitVec 32)),
      Core0HostExec c₀ sh₀ c₁ sh₁ ops (c0CmdCbdNttPcs flags) ∧
      Core0SramState c₁ sh₁ stF p2 vb1 ∧
      (∀ i < 6, stF.getD i 0#32 = (st.set 2 flags).getD i 0#32) ∧
      Core0RegInv c₁.regs ∧ c₁.pc = 0x020#32 ∧
      (sh₁.fifos.get ⟨0, by decide⟩).entries = rest ∧
      (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → sh₁.fifos.get fid = sh₀.fifos.get fid) ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  dsimp only
  have hstL := hs₀.2.2.2.1; have hpL := hs₀.2.2.2.2.1; have hvL := hs₀.2.2.2.2.2.1
  obtain ⟨d0, hdec0, hsz0, hop0, hwf0⟩ := c0_bioDecode_spec hs₀.2.2.1 0x6c0 4
    (.ADDI .x15 .x16 (.int64 0)) (Or.inr rfl) (by decide) (by decide) (by decide)
  rw [← hpc] at hdec0
  let cP : BioCoreState := { setBioScratch c₀ .x15 flags with pc := 0x6c4#32 }
  let shP : BioSharedState :=
    { sh₀ with fifos := sh₀.fifos.set ⟨0, by decide⟩ (sh₀.fifos.get ⟨0, by decide⟩).pop.2 }
  have hPop : ∀ clk,
      CoreIoExec 0 c₀ sh₀ [clk] cP shP [.fifoPop ⟨0, by decide⟩ flags] [0x6c0#32] := fun clk => by
    have h := c0_step_fifoPop (fid := ⟨0, by decide⟩) (rd := .x15) (isAdd := false) clk
      hs₀.1 hs₀.2.1 hdec0 hwf0 (by simpa [fifoReg] using hop0) (by decide) (by decide) hf0
    rw [hpc, hsz0, show ((0x6c0#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 =
      0x6c4#32 by decide] at h
    exact h
  have hsP : Core0SramState cP shP st polyA vecBuf :=
    ⟨hs₀.1, hs₀.2.1, hs₀.2.2.1, hstL, hpL, hvL,
     hs₀.2.2.2.2.2.2.1, hs₀.2.2.2.2.2.2.2.1, hs₀.2.2.2.2.2.2.2.2⟩
  have hregP : Core0RegInv cP.regs := hreg₀
  let st1 := st.set 2 flags
  obtain ⟨c1, sh1, st1', p1, vb1', rf1, hSetup, hs1, hpc1, hreg1, _, _,
      ⟨hst1', hp1, hvb1', h1x1, h1x15, h1pres⟩, hf1, he1, hfe1⟩ :=
    c0_lift_subr_pcs (lo := 0x6c4) (hi := 0x6cc) (pc₀ := 0x6c4) (ra := 0x180#32)
      (L := [.fetch 0x6c4#32 2, .store (c0StackBase + 8#32) .W32,
             .fetch 0x6c6#32 2, .fetch 0x6c8#32 4, .jump])
      (fun rf st' p' vb' => st' = st1 ∧ p' = polyA ∧ vb' = vecBuf ∧
        rf.get .x1 = 0x6cc#32 ∧ rf.get .x15 = 0#32 ∧
        ∀ r : Reg, r.toNat ∉ [1, 15] → rf.get r = cP.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide)
      (fun pc hpc' => List.all_eq_true.mp (by decide :
        ([0x6c4#32, 0x6c6#32, 0x6c8#32].all c0PcPure) = true) pc
        (by simpa [fetchPcsOfLeak] using hpc'))
      hsP rfl
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩
        dsimp only at hregs hmem ⊢
        have hx2' : dr.get .x2 = c0StackBase := by
          rw [hregs, cP.toScratchRegFile_get_lt16 (by decide)]; exact hregP.1
        have hx15' : dr.get .x15 = flags := by
          rw [hregs, cP.toScratchRegFile_get_lt16 (by decide)]; rfl
        bct_step ⟨.SW .x15 ⟨.x2, .int64 8⟩⟩
        rw [hx2', hx15', show BitVec.setWidth 32 (Int64.toBitVec 8) = 8#32 by decide]
        refine words32_store32_sep_cont (ws := st) (base := c0StackBase) (i := 2)
          (by omega) (by omega) (by decide) (by decide) (by ecancel) fun dm1 hdm1 => ?_
        bct_step ⟨.ADDI .x15 .x0 (.int64 0)⟩
        bct_step ⟨.JAL .x1 (.int64 (-1352))⟩
        bct_jmp 0x6c8 0x6cc (-1352) 0x180
        refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x180 (by decide)).symm,
          ⟨st1, polyA, vecBuf, by simp [st1, hstL], hpL, hvL, by dsimp only [st1]; ecancel,
            rfl, rfl, rfl,
            by simp [RegFile.get_set_same],
            by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
            fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
              dsimp only
              rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
                RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2)), hregs]⟩,
          by simp⟩)
  rw [hst1', hp1, hvb1'] at hs1
  have h1rc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [1, 15] → c1.regs.get r = cP.regs.get r :=
    fun r hr hnm => by rw [hreg1 r hr, h1pres r hnm, cP.toScratchRegFile_get_lt16 hr]
  have hreg1' :=
    core0RegInv_of_pres hregP h1rc (by decide) (by decide) (by decide) (by decide) (by decide)
  have hf10 : (sh1.fifos.get ⟨0, by decide⟩).entries = ws ++ rest := by
    rw [hf1]; dsimp only [shP]; rw [Vec4.get_set_same]
    cases hf : sh₀.fifos.get ⟨0, by decide⟩ with
    | mk es lr => simp only [hf] at hf0; simp [BioFifo.pop, hf0]
  obtain ⟨c2, sh2, hCbd, hs2, hreg2, hpc2, hf20, hf2Oth, he2, hfe2⟩ :=
    c0_cbd2_poly_a_exec (mode := false) hs1 hreg1' hpc1 ((hreg1 .x1 (by decide)).trans h1x1)
      (by decide) ((hreg1 .x15 (by decide)).trans h1x15) hws hf10
  have hagg2 : (flags &&& 4#32) ≠ 0#32 →
      sh2.aggregatedEvents =
        ({ sh₀ with fifos := sh₀.fifos.set ⟨0, by decide⟩ {} }).aggregatedEvents := fun hne4 => by
    have hrNil := (henc hne4).1
    unfold BioSharedState.aggregatedEvents
    rw [he2, he1, hfe2, hfe1]
    congr 1; apply evalFifoEventBits_eq_of_len; intro fid
    by_cases h0 : fid = ⟨0, by decide⟩
    · subst h0; rw [hf20, hrNil, Vec4.get_set_same]
    · rw [hf2Oth fid h0, hf1]; dsimp only [shP]
      rw [Vec4.get_set_of_ne _ (Ne.symm h0), Vec4.get_set_of_ne _ (Ne.symm h0)]
  obtain ⟨c3, sh3, stF, hDone, hs3, hStPres, hreg3, hpc3, hf30, hf3Oth, he3, hfe3⟩ :=
    c0_cbd_done_exec hs2 hreg2 hpc2 (by simp [st1])
      (fun hne4 => ⟨hf20.trans (henc hne4).1, by rw [hagg2 hne4]; exact (henc hne4).2⟩)
  refine ⟨c3, sh3, stF, ?_, hs3, hStPres, hreg3, hpc3, hf30.trans hf20,
    fun fid hne => (hf3Oth fid hne).trans ((hf2Oth fid hne).trans
      (by rw [hf1]; dsimp only [shP]; exact Vec4.get_set_of_ne _ (Ne.symm hne) _)),
    he3.trans (he2.trans he1), hfe3.trans (hfe2.trans hfe1)⟩
  have hAll := (((Core0HostExec.of_single hPop).trans (Core0HostExec.of_coreIoExec hSetup)).trans
    (Core0HostExec.of_coreIoExec hCbd)).trans hDone
  cases h4 : ((flags &&& 4#32) == 0#32)
  · have hne4 : (flags &&& 4#32) ≠ 0#32 := by intro h; simp [h] at h4
    rw [hagg2 hne4] at hAll
    simp only [c0CmdCbdNttPcs, h4, Bool.false_eq_true, ↓reduceIte, fetchPcsOfLeak,
      List.append_nil, List.append_assoc] at hAll ⊢
    exact hAll
  · simp only [c0CmdCbdNttPcs, h4, ↓reduceIte, fetchPcsOfLeak, List.append_nil,
      List.append_assoc] at hAll ⊢
    exact hAll

/-! ## 2. CMD 10 `.L_cmd_intt_cbd_comp` (`0x894..0x8ac`) -/

noncomputable def c0CmdInttCbdCompPcs (bits : Nat) (fo : Bool) : List (BitVec 32) :=
  [0x894#32, 0x896#32, 0x898#32] ++ fetchPcsOfLeak (intt1cLeak 0x89a#32) ++
  [0x89a#32, 0x89c#32] ++ cbd2FullPcs true 0x8a0#32 ++
  [0x8a0#32, 0x8a4#32, 0x8a8#32, 0x8aa#32] ++ compFullPcs bits fo

/-- **CMD 10 `.L_cmd_intt_cbd_comp` (`0x894..0x8ac`) Full `Core0HostExec` Theorem:**
pops packed `arg = d ||| (fo <<< 8)`, executes `.L_intt_1c` (`fwInttWords`), pops 32 CBD2 words
in add-mode (`cbd2ApplyWords true`), and tail-calls `.L_comp_pack(d, fo)` back to `.L_cmd_loop`. -/
theorem c0_cmd_intt_cbd_comp_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st polyA vecBuf cbdWs expWs : List (BitVec 32)} {bits : Nat} {fo : Bool}
    (hs₀ : Core0SramState c₀ sh₀ st polyA vecBuf) (hreg₀ : Core0RegInv c₀.regs)
    (hpc : c₀.pc = 0x894#32) (hbits : bits = 4 ∨ bits = 10) (hcbd : cbdWs.length = 32)
    (hexp : fo = true → expWs.length = 8 * bits)
    (hf0 : (sh₀.fifos.get ⟨0, by decide⟩).entries =
      (BitVec.ofNat 32 (bits + if fo then 256 else 0)) :: (cbdWs ++ if !fo then [] else expWs))
    (hready : (0x01000000#32 &&&
      ({ sh₀ with fifos := sh₀.fifos.set ⟨0, by decide⟩ {} }).aggregatedEvents) ≠ 0#32) :
    let arg := BitVec.ofNat 32 (bits + if fo then 256 else 0)
    let p1 := cbd2ApplyWords true (fwInttWords polyA) cbdWs
    let res := compPackLoop bits fo p1 256 0 0#32 0 0#32 expWs
    let evEmpty := ({ sh₀ with fifos := sh₀.fifos.set ⟨0, by decide⟩ {} }).aggregatedEvents
    let ops := [.fifoPop ⟨0, by decide⟩ arg] ++ cbdWs.map (BioIoOp.fifoPop ⟨0, by decide⟩) ++
      res.1 ++ (if !fo then [] else [.fifoPush ⟨0, by decide⟩ res.2]) ++
      [.evWait 0x01000000#32 evEmpty]
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (stF : List (BitVec 32)),
      Core0HostExec c₀ sh₀ c₁ sh₁ ops (c0CmdInttCbdCompPcs bits fo) ∧
      Core0SramState c₁ sh₁ stF p1 vecBuf ∧
      (∀ i < 2, stF.getD i 0#32 = st.getD i 0#32) ∧
      Core0RegInv c₁.regs ∧ c₁.pc = 0x020#32 ∧
      (sh₁.fifos.get ⟨0, by decide⟩).entries = [] ∧
      (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → sh₁.fifos.get fid = sh₀.fifos.get fid) ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  dsimp only
  have hstL := hs₀.2.2.2.1; have hpL := hs₀.2.2.2.2.1; have hvL := hs₀.2.2.2.2.2.1
  let arg := BitVec.ofNat 32 (bits + if fo then 256 else 0)
  obtain ⟨d0, hdec0, hsz0, hop0, hwf0⟩ := c0_bioDecode_spec hs₀.2.2.1 0x894 2
    (.ADD .x10 .x0 .x16) (Or.inl rfl) (by decide) (by decide) (by decide)
  rw [← hpc] at hdec0
  let cP : BioCoreState := { setBioScratch c₀ .x10 arg with pc := 0x896#32 }
  let shP : BioSharedState :=
    { sh₀ with fifos := sh₀.fifos.set ⟨0, by decide⟩ (sh₀.fifos.get ⟨0, by decide⟩).pop.2 }
  have hPop : ∀ clk,
      CoreIoExec 0 c₀ sh₀ [clk] cP shP [.fifoPop ⟨0, by decide⟩ arg] [0x894#32] := fun clk => by
    have h := c0_step_fifoPop (fid := ⟨0, by decide⟩) (rd := .x10) (isAdd := true) clk
      hs₀.1 hs₀.2.1 hdec0 hwf0 (by simpa [fifoReg] using hop0) (by decide) (by decide) hf0
    rw [hpc, hsz0, show ((0x894#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 =
      0x896#32 by decide] at h
    exact h
  have hsP : Core0SramState cP shP st polyA vecBuf :=
    ⟨hs₀.1, hs₀.2.1, hs₀.2.2.1, hstL, hpL, hvL,
     hs₀.2.2.2.2.2.2.1, hs₀.2.2.2.2.2.2.2.1, hs₀.2.2.2.2.2.2.2.2⟩
  let st1 := st.set 2 arg
  obtain ⟨c1, sh1, st1', p1', vb1', rf1, hPre1, hs1, hpc1, hreg1, _, _,
      ⟨hst1', hp1', hvb1', h1x1, h1pres⟩, hf1, he1, hfe1⟩ :=
    c0_lift_subr_pcs (lo := 0x896) (hi := 0x89a) (pc₀ := 0x896) (ra := 0x44c#32)
      (L := [.fetch 0x896#32 2, .store (c0StackBase + 8#32) .W32, .fetch 0x898#32 2, .jump])
      (fun rf st' p' vb' => st' = st1 ∧ p' = polyA ∧ vb' = vecBuf ∧ rf.get .x1 = 0x89a#32 ∧
        ∀ r : Reg, r ≠ .x1 → rf.get r = cP.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide)
      (fun pc hpc' => List.all_eq_true.mp (by decide :
        ([0x896#32, 0x898#32].all c0PcPure) = true) pc (by simpa [fetchPcsOfLeak] using hpc'))
      hsP rfl
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
        have hx2' : dr.get .x2 = c0StackBase := by
          rw [hregs, cP.toScratchRegFile_get_lt16 (by decide)]; exact hreg₀.1
        have hx10' : dr.get .x10 = arg := by
          rw [hregs, cP.toScratchRegFile_get_lt16 (by decide)]; rfl
        bct_step ⟨.SW .x10 ⟨.x2, .int64 8⟩⟩
        rw [hx2', hx10', show BitVec.setWidth 32 (Int64.toBitVec 8) = 8#32 by decide]
        refine words32_store32_sep_cont (ws := st) (base := c0StackBase) (i := 2)
          (by omega) (by omega) (by decide) (by decide) (by ecancel) fun dm1 hdm1 => ?_
        bct_step ⟨.JAL .x1 (.int64 (-1100))⟩
        bct_jmp 0x898 0x89a (-1100) 0x44c
        refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x44c (by decide)).symm,
          ⟨st1, polyA, vecBuf, by simp [st1, hstL], hpL, hvL, by dsimp only [st1]; ecancel,
            rfl, rfl, rfl,
            by simp [RegFile.get_set_same],
            fun r hr => by dsimp only; rw [RegFile.get_set_of_ne _ (Ne.symm hr), hregs]⟩, by simp⟩)
  rw [hst1', hp1', hvb1'] at hs1
  have h1rc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [1] → c1.regs.get r = cP.regs.get r :=
    fun r hr hnm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
      rw [hreg1 r hr, h1pres r (reg_ne_of_toNat_ne hnm), cP.toScratchRegFile_get_lt16 hr]
  have hregP : Core0RegInv cP.regs := hreg₀
  have hreg1' :=
    core0RegInv_of_pres hregP h1rc (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨c2, sh2, st2, hIntt, hs2, hSt2Pres, hreg2, hpc2, hf2, he2, hfe2⟩ :=
    c0_intt_1c_exec hs1 hreg1' hpc1 ((hreg1 .x1 (by decide)).trans h1x1) (by decide)
  have hst2L := hs2.2.2.2.1; have hp2L := hs2.2.2.2.2.1
  have hst2_2 : st2[2]'(by omega) = arg := by
    have h := hSt2Pres 2 (by decide)
    rw [← getElem_eq_getD_of_lt st2 2 0#32 (by omega),
      ← getElem_eq_getD_of_lt st1 2 0#32 (by simp [st1, hstL])] at h
    simpa [st1] using h
  obtain ⟨c3, sh3, st3, p3, vb3, rf3, hPre2, hs3, hpc3, hreg3, _, _,
      ⟨hst3, hp3, hvb3, h3x1, h3x15, h3pres⟩, hf3, he3, hfe3⟩ :=
    c0_lift_subr_pcs (lo := 0x89a) (hi := 0x8a0) (pc₀ := 0x89a) (ra := 0x180#32)
      (L := [.fetch 0x89a#32 2, .fetch 0x89c#32 4, .jump])
      (fun rf st' p' vb' => st' = st2 ∧ p' = fwInttWords polyA ∧ vb' = vecBuf ∧
        rf.get .x1 = 0x8a0#32 ∧ rf.get .x15 = 1#32 ∧
        ∀ r : Reg, r.toNat ∉ [1, 15] → rf.get r = c2.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide)
      (fun pc hpc' => List.all_eq_true.mp (by decide :
        ([0x89a#32, 0x89c#32].all c0PcPure) = true) pc (by simpa [fetchPcsOfLeak] using hpc'))
      hs2 hpc2
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
        bct_step ⟨.ADDI .x15 .x0 (.int64 1)⟩
        bct_step ⟨.JAL .x1 (.int64 (-1820))⟩
        bct_jmp 0x89c 0x8a0 (-1820) 0x180
        refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x180 (by decide)).symm,
          ⟨st2, fwInttWords polyA, vecBuf, hst2L, hp2L, hvL, hmem, rfl, rfl, rfl,
            by simp [RegFile.get_set_same],
            by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
            fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
              dsimp only
              rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
                RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2)), hregs]⟩, rfl⟩)
  rw [hst3, hp3, hvb3] at hs3
  have h3rc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [1, 15] → c3.regs.get r = c2.regs.get r :=
    fun r hr hnm => by rw [hreg3 r hr, h3pres r hnm, c2.toScratchRegFile_get_lt16 hr]
  have hreg3' :=
    core0RegInv_of_pres hreg2 h3rc (by decide) (by decide) (by decide) (by decide) (by decide)
  have hf30 : (sh3.fifos.get ⟨0, by decide⟩).entries = cbdWs ++ if !fo then [] else expWs := by
    rw [hf3, hf2, hf1]; dsimp only [shP]; rw [Vec4.get_set_same]
    cases hf : sh₀.fifos.get ⟨0, by decide⟩ with
    | mk es lr => simp only [hf] at hf0; simp [BioFifo.pop, hf0]
  obtain ⟨c4, sh4, hCbd, hs4, hreg4, hpc4, hf40, hf4Oth, he4, hfe4⟩ :=
    c0_cbd2_poly_a_exec (mode := true) hs3 hreg3' hpc3 ((hreg3 .x1 (by decide)).trans h3x1)
      (by decide) ((hreg3 .x15 (by decide)).trans h3x15) hcbd hf30
  have hArgAnd : arg &&& BitVec.setWidth 32 (Int64.toBitVec 255) = BitVec.ofNat 32 bits := by
    dsimp only [arg]; rcases hbits with rfl | rfl <;> cases fo <;> decide
  have hArgShr : arg >>> 8 = if fo then 1#32 else 0#32 := by
    dsimp only [arg]; rcases hbits with rfl | rfl <;> cases fo <;> decide
  obtain ⟨c5, sh5, st5, p5, vb5, rf5, hPost, hs5, hpc5, hreg5, _, _,
      ⟨hst5, hp5, hvb5, h5x10, h5x11, h5pres⟩, hf5, he5, hfe5⟩ :=
    c0_lift_subr_pcs (lo := 0x8a0) (hi := 0x8ac) (pc₀ := 0x8a0) (ra := 0x614#32)
      (L := [.fetch 0x8a0#32 4, .load (c0StackBase + 8#32) .W32, .fetch 0x8a4#32 4,
             .fetch 0x8a8#32 2, .fetch 0x8aa#32 2, .jump])
      (fun rf st' p' vb' => st' = st2 ∧ p' = cbd2ApplyWords true (fwInttWords polyA) cbdWs ∧
        vb' = vecBuf ∧ rf.get .x10 = BitVec.ofNat 32 bits ∧
        rf.get .x11 = (if fo then 1#32 else 0#32) ∧
        ∀ r : Reg, r.toNat ∉ [10, 11] → rf.get r = c4.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide)
      (fun pc hpc' => List.all_eq_true.mp (by decide :
        ([0x8a0#32, 0x8a4#32, 0x8a8#32, 0x8aa#32].all c0PcPure) = true) pc
        (by simpa [fetchPcsOfLeak] using hpc'))
      hs4 hpc4
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
        have hx2' : dr.get .x2 = c0StackBase := by
          rw [hregs, c4.toScratchRegFile_get_lt16 (by decide)]; exact hreg4.1
        bct_step ⟨.LW .x11 ⟨.x2, .int64 8⟩⟩
        rw [hx2', show BitVec.setWidth 32 (Int64.toBitVec 8) = 8#32 by decide,
          words32_load32_sep (ws := st2) (base := c0StackBase) (i := 2)
            (by omega) (by omega) (by decide) (by decide) (by ecancel), hst2_2]
        bct_step ⟨.ANDI .x10 .x11 (.int64 255)⟩
        rw [hArgAnd]
        bct_step ⟨.SRLI .x11 .x11 8⟩
        rw [hArgShr]
        bct_step ⟨.JAL .x0 (.int64 (-662))⟩
        bct_jmp 0x8aa 0x8ac (-662) 0x614
        refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x614 (by decide)).symm,
          ⟨st2, cbd2ApplyWords true (fwInttWords polyA) cbdWs, vecBuf, hst2L, hs4.2.2.2.2.1, hvL,
            hmem, rfl, rfl, rfl,
            by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
            by simp [RegFile.get_set_same],
            fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
              dsimp only
              rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2)),
                RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
                RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2)), hregs]⟩,
          by simp⟩)
  rw [hst5, hp5, hvb5] at hs5
  have h5rc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [10, 11] → c5.regs.get r = c4.regs.get r :=
    fun r hr hnm => by rw [hreg5 r hr, h5pres r hnm, c4.toScratchRegFile_get_lt16 hr]
  have hreg5' :=
    core0RegInv_of_pres hreg4 h5rc (by decide) (by decide) (by decide) (by decide) (by decide)
  have hagg5 : ({ sh5 with fifos := sh5.fifos.set ⟨0, by decide⟩ {} }).aggregatedEvents =
      ({ sh₀ with fifos := sh₀.fifos.set ⟨0, by decide⟩ {} }).aggregatedEvents := by
    unfold BioSharedState.aggregatedEvents
    rw [he5, he4, he3, he2, he1, hfe5, hfe4, hfe3, hfe2, hfe1]
    congr 1; apply evalFifoEventBits_eq_of_len; intro fid
    by_cases h0 : fid = ⟨0, by decide⟩
    · subst h0; simp [Vec4.get_set_same]
    · rw [Vec4.get_set_of_ne _ (Ne.symm h0), Vec4.get_set_of_ne _ (Ne.symm h0),
        hf5, hf4Oth fid h0, hf3, hf2, hf1]; dsimp only [shP]
      rw [Vec4.get_set_of_ne _ (Ne.symm h0)]
  obtain ⟨c6, sh6, hComp, hs6, hreg6, hpc6, hf60, hf6Oth, he6, hfe6⟩ :=
    c0_comp_pack_exec hs5 hreg5' hpc5 hbits ((hreg5 .x10 (by decide)).trans h5x10)
      ((hreg5 .x11 (by decide)).trans h5x11) (by rw [hf5]; exact hf40) hexp
      (by rw [hagg5]; exact hready)
  refine ⟨c6, sh6, st2.set 3 (if fo then 1#32 else 0#32), ?_, hs6, ?_, hreg6, hpc6, hf60,
    fun fid hne => (hf6Oth fid hne).trans (by
      rw [hf5, hf4Oth fid hne, hf3, hf2, hf1]; dsimp only [shP]
      exact Vec4.get_set_of_ne _ (Ne.symm hne) _),
    he6.trans (he5.trans (he4.trans (he3.trans (he2.trans he1)))),
    hfe6.trans (hfe5.trans (hfe4.trans (hfe3.trans (hfe2.trans hfe1))))⟩
  · have hAll := (((((Core0HostExec.of_single hPop).trans (Core0HostExec.of_coreIoExec hPre1)).trans
      (Core0HostExec.of_coreIoExec hIntt)).trans (Core0HostExec.of_coreIoExec hPre2)).trans
      (Core0HostExec.of_coreIoExec hCbd)).trans ((Core0HostExec.of_coreIoExec hPost).trans hComp)
    rw [hagg5] at hAll
    simp only [c0CmdInttCbdCompPcs, fetchPcsOfLeak, List.append_nil, List.nil_append,
      List.append_assoc] at hAll ⊢
    exact hAll
  · intro i hi
    rw [← getElem_eq_getD_of_lt _ i 0#32 (by simp [hst2L]; omega),
      List.getElem_set_ne (by omega : 3 ≠ i), getElem_eq_getD_of_lt st2 i 0#32 (by omega),
      hSt2Pres i (by omega), ← getElem_eq_getD_of_lt st1 i 0#32 (by simp [st1, hstL]; omega)]
    simp [st1, List.getElem_set_ne (by omega : 2 ≠ i),
      getElem_eq_getD_of_lt st i 0#32 (by omega)]

/-! ## 3. CMD 14 `.L_cmd_decomp_du_ntt_pin` (`0x9f4..0xa04`) -/

noncomputable def c0CmdDecompDuNttPinPcs : List (BitVec 32) :=
  [0x9f4#32, 0x9f6#32, 0x9f8#32] ++ decompDFullPcs 10 false 0x9fc#32 ++
  [0x9fc#32, 0xa00#32, 0xa02#32] ++ cbdDonePcs 2#32

/-- **CMD 14 `.L_cmd_decomp_du_ntt_pin` (`0x9f4..0xa04`) Full `Core0HostExec` Theorem:**
pops 80 compressed `d_u = 10` words from `FIFO0`, decompresses into `polyA`, runs `.L_ntt_poly_a`,
pins the NTT result into `vecBuf`, and returns to `.L_cmd_loop` (`0x020`). -/
theorem c0_cmd_decomp_du_ntt_pin_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st polyA vecBuf ws rest : List (BitVec 32)}
    (hs₀ : Core0SramState c₀ sh₀ st polyA vecBuf) (hreg₀ : Core0RegInv c₀.regs)
    (hpc : c₀.pc = 0x9f4#32) (hws : ws.length = 80)
    (hf0 : (sh₀.fifos.get ⟨0, by decide⟩).entries = ws ++ rest) :
    let pDec := (decompDLoop 10 false 256 0 polyA 0#32 0 ws).1
    let pNtt := fwNttWords pDec
    let ops := ws.map (BioIoOp.fifoPop ⟨0, by decide⟩)
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (stF : List (BitVec 32)),
      Core0HostExec c₀ sh₀ c₁ sh₁ ops c0CmdDecompDuNttPinPcs ∧
      Core0SramState c₁ sh₁ stF pNtt pNtt ∧
      (∀ i < 2, stF.getD i 0#32 = st.getD i 0#32) ∧
      Core0RegInv c₁.regs ∧ c₁.pc = 0x020#32 ∧
      (sh₁.fifos.get ⟨0, by decide⟩).entries = rest ∧
      (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → sh₁.fifos.get fid = sh₀.fifos.get fid) ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  dsimp only
  have hstL := hs₀.2.2.2.1; have hpL := hs₀.2.2.2.2.1; have hvL := hs₀.2.2.2.2.2.1
  obtain ⟨c1, sh1, st1, p1, vb1, rf1, hPre, hs1, hpc1, hreg1, _, _,
      ⟨hst1, hp1, hvb1, h1x1, h1x10, h1x15, h1pres⟩, hf1, he1, hfe1⟩ :=
    c0_lift_subr_pcs (lo := 0x9f4) (hi := 0x9fc) (pc₀ := 0x9f4) (ra := 0x0f8#32)
      (L := [.fetch 0x9f4#32 2, .fetch 0x9f6#32 2, .fetch 0x9f8#32 4, .jump])
      (fun rf st' p' vb' => st' = st ∧ p' = polyA ∧ vb' = vecBuf ∧
        rf.get .x1 = 0x9fc#32 ∧ rf.get .x10 = BitVec.ofNat 32 10 ∧ rf.get .x15 = 0#32 ∧
        ∀ r : Reg, r.toNat ∉ [1, 10, 15] → rf.get r = c₀.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide)
      (fun pc hpc' => List.all_eq_true.mp (by decide :
        ([0x9f4#32, 0x9f6#32, 0x9f8#32].all c0PcPure) = true) pc
        (by simpa [fetchPcsOfLeak] using hpc'))
      hs₀ hpc
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
        bct_step ⟨.ADDI .x10 .x0 (.int64 10)⟩
        bct_step ⟨.ADDI .x15 .x0 (.int64 0)⟩
        bct_step ⟨.JAL .x1 (.int64 (-2304))⟩
        bct_jmp 0x9f8 0x9fc (-2304) 0x0f8
        refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x0f8 (by decide)).symm,
          ⟨st, polyA, vecBuf, hstL, hpL, hvL, hmem, rfl, rfl, rfl,
            by simp [RegFile.get_set_same],
            by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
            by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
            fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
              dsimp only
              rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
                RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2)),
                RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)), hregs]⟩, rfl⟩)
  rw [hst1, hp1, hvb1] at hs1
  have h1rc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [1, 10, 15] → c1.regs.get r = c₀.regs.get r :=
    fun r hr hnm => by rw [hreg1 r hr, h1pres r hnm, c₀.toScratchRegFile_get_lt16 hr]
  have hreg1' :=
    core0RegInv_of_pres hreg₀ h1rc (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨c2, sh2, hDec, hs2, hreg2, hpc2, hf20, hf2Oth, he2, hfe2⟩ :=
    c0_decomp_d_exec (bits := 10) (mode := false) hs1 hreg1' hpc1
      ((hreg1 .x1 (by decide)).trans h1x1) (by decide) (Or.inr rfl)
      ((hreg1 .x10 (by decide)).trans h1x10) ((hreg1 .x15 (by decide)).trans h1x15)
      hws (by rw [hf1]; exact hf0)
  let stD := (st.set 4 0#32).set 3 ((1#32 <<< 10) >>> 1)
  let stD2 := stD.set 2 2#32
  have hstDL : stD.length = 16 := by simp [stD, hstL]
  obtain ⟨c3, sh3, st3, p3, vb3, rf3, hMid, hs3, hpc3, hreg3, _, _,
      ⟨hst3, hp3, hvb3, h3pres⟩, hf3, he3, hfe3⟩ :=
    c0_lift_subr_pcs (lo := 0x9fc) (hi := 0xa04) (pc₀ := 0x9fc) (ra := 0x6cc#32)
      (L := [.fetch 0x9fc#32 4, .fetch 0xa00#32 2, .store (c0StackBase + 8#32) .W32,
             .fetch 0xa02#32 2, .jump])
      (fun rf st' p' vb' => st' = stD2 ∧ p' = (decompDLoop 10 false 256 0 polyA 0#32 0 ws).1 ∧
        vb' = vecBuf ∧ ∀ r : Reg, r ≠ .x10 → rf.get r = c2.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide)
      (fun pc hpc' => List.all_eq_true.mp (by decide :
        ([0x9fc#32, 0xa00#32, 0xa02#32].all c0PcPure) = true) pc
        (by simpa [fetchPcsOfLeak] using hpc'))
      hs2 hpc2
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
        have hx2' : dr.get .x2 = c0StackBase := by
          rw [hregs, c2.toScratchRegFile_get_lt16 (by decide)]; exact hreg2.1
        bct_step ⟨.ADDI .x10 .x0 (.int64 2)⟩
        rw [show (0#32 : BitVec 32) + 2#32 = 2#32 by decide]
        bct_step ⟨.SW .x10 ⟨.x2, .int64 8⟩⟩
        rw [hx2', show BitVec.setWidth 32 (Int64.toBitVec 8) = 8#32 by decide]
        have hmem' : dm =⋆ Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes stD).At c0StackBase) ⋆
            Eq ((words32ToBytes (decompDLoop 10 false 256 0 polyA 0#32 0 ws).1).At c0PolyABase) ⋆
            Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R := by
          simpa [stD] using hmem
        refine words32_store32_sep_cont (ws := stD) (base := c0StackBase) (i := 2)
          (by omega) (by omega) (by decide) (by decide) (by ecancel) fun dm1 hdm1 => ?_
        have hdm1' : dm1 =⋆ Eq ((words32ToBytes stD2).At c0StackBase) ⋆
            (Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
              (Eq ((words32ToBytes (decompDLoop 10 false 256 0 polyA 0#32 0 ws).1).At c0PolyABase) ⋆
                (Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ (R ⋆ Std.ExtHashMap.emp)))) := hdm1
        bct_step ⟨.JAL .x0 (.int64 (-822))⟩
        bct_jmp 0xa02 0xa04 (-822) 0x6cc
        refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x6cc (by decide)).symm,
          ⟨stD2, (decompDLoop 10 false 256 0 polyA 0#32 0 ws).1, vecBuf, by simp [stD2, hstDL],
            hs2.2.2.2.2.1, hvL, by ecancel, rfl, rfl, rfl,
            fun r hr => by dsimp only; rw [RegFile.get_set_of_ne _ (Ne.symm hr), hregs]⟩,
          by simp⟩)
  rw [hst3, hp3, hvb3] at hs3
  have h3rc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [10] → c3.regs.get r = c2.regs.get r :=
    fun r hr hnm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
      rw [hreg3 r hr, h3pres r (reg_ne_of_toNat_ne hnm), c2.toScratchRegFile_get_lt16 hr]
  have hreg3' :=
    core0RegInv_of_pres hreg2 h3rc (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨c4, sh4, stF, hDone, hs4, hStPres, hreg4, hpc4, hf40, hf4Oth, he4, hfe4⟩ :=
    c0_cbd_done_exec (flags := 2#32) hs3 hreg3' hpc3 (by simp [stD2]) (fun h => absurd rfl h)
  refine ⟨c4, sh4, stF, ?_, by simpa using hs4, ?_, hreg4, hpc4,
    hf40.trans (by rw [hf3]; exact hf20),
    fun fid hne => (hf4Oth fid hne).trans (by rw [hf3, hf2Oth fid hne, hf1]),
    he4.trans (he3.trans (he2.trans he1)), hfe4.trans (hfe3.trans (hfe2.trans hfe1))⟩
  · have hAll :=
      (((Core0HostExec.of_coreIoExec hPre).trans (Core0HostExec.of_coreIoExec hDec)).trans
      (Core0HostExec.of_coreIoExec hMid)).trans hDone
    simp only [c0CmdDecompDuNttPinPcs, show ((2#32 : BitVec 32) &&& 4#32 == 0#32) = true by decide,
      ↓reduceIte, fetchPcsOfLeak, List.append_nil, List.nil_append, List.append_assoc] at hAll ⊢
    exact hAll
  · intro i hi
    rw [hStPres i (by omega), ← getElem_eq_getD_of_lt stD2 i 0#32 (by simp [stD2, hstDL]; omega)]
    simp [stD2, stD, List.getElem_set_ne (by omega : 2 ≠ i),
      List.getElem_set_ne (by omega : 3 ≠ i), List.getElem_set_ne (by omega : 4 ≠ i),
      getElem_eq_getD_of_lt st i 0#32 (by omega)]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
