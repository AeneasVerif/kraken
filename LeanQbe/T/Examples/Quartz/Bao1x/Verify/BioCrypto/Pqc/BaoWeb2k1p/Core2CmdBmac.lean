/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2BmacSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2SubrBmacCbd
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section
/-- Exact PC trace of `.Lb16_rd_mac` (`0x490 → ra`). -/
noncomputable def c2B16RdMacPcs (src : Fin 3) (accumMode : Bool) (p : Nat) (ra : BitVec 32) :
    List (BitVec 32) :=
  [0x490#32] ++ c2ReadFifoSelPcs src ++
  [0x494#32, 0x498#32, 0x49c#32, 0x49e#32] ++
  fetchPcsOfLeak (c2BmacCoreLeak accumMode p ra)

/-- Streaming `Core2StreamExec` spec for `.Lb16_rd_mac` (`0x490 → ra`). -/
private theorem core2_b16_rd_mac_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st : Fin 392 → BitVec 32} {src : Fin 3} {accumMode : Bool} {p : Nat} (hp : p < 128)
    {ra : Nat} (hraLt : ra < 2 ^ 32) (hraEven : ra % 2 = 0) {zu w : BitVec 32}
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0x490#32)
    (hx1 : c₀.regs.get .x1 = BitVec.ofNat 32 ra)
    (hx2 : c₀.regs.get .x2 = 0x09e0#32) (hx3 : c₀.regs.get .x3 = 3329#32)
    (hx7 : c₀.regs.get .x7 = BitVec.ofNat 32 src.val)
    (hx10 : c₀.regs.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (8 + p)))
    (hx11 : c₀.regs.get .x11 = 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + 2 * p)))
    (hx27 : c₀.eventMask = zu)
    (hst1 : st ⟨1, by decide⟩ = if accumMode then 1#32 else 0#32)
    (him : Core2ImemLoaded sh₀.imems)
    (hst : readBioWords 2 sh₀ 0x09e0#32 392 = List.ofFn st)
    (hempty : (sh₀.fifos.get (core2SrcFifoId src)).entries = []) :
    let b0 := (w.extractLsb' 0 16).zeroExtend 32
    let b1 := (w.extractLsb' 16 16).zeroExtend 32
    let st' := swarBmacPairStack accumMode p hp zu b0 b1 st
    ∃ c₁ sh₁,
      Core2StreamExec c₀ sh₀ c₁ sh₁ [(core2SrcFifoId src, w)] []
        [.fifoPop (core2SrcFifoId src) w] (c2B16RdMacPcs src accumMode p (BitVec.ofNat 32 ra)) ∧
      c₁.trapped = false ∧ c₁.pendingWb = none ∧ c₁.pc = BitVec.ofNat 32 ra ∧
      c₁.regs.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (8 + (p + 1))) ∧
      c₁.regs.get .x11 = 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + 2 * (p + 1))) ∧
      (∀ r : Reg, r.toNat < 16 → r ≠ .x8 → r ≠ .x9 → r ≠ .x10 → r ≠ .x11 → r ≠ .x14 → r ≠ .x15 →
        c₁.regs.get r = c₀.regs.get r) ∧
      c₁.eventMask = zu ∧
      Core2ImemLoaded sh₁.imems ∧
      readBioWords 2 sh₁ 0x09e0#32 392 = List.ofFn st' ∧
      (sh₁.fifos.get (core2SrcFifoId src)).entries = [] ∧
      (∀ f' : FifoId, f' ≠ core2SrcFifoId src → sh₁.fifos.get f' = sh₀.fifos.get f') ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  intro b0 b1 st'
  -- 1. `0x490: jal x26, read_fifo_sel` (`0x0cc`, `x26 := 0x494`)
  have hJal := c2_step_jal (d := ⟨c₀.toScratchRegFile, mkCore2Mem st, {}⟩) (tgt := 0x0cc)
    (by decide) (by decide) (by decide)
    (c2_fd 0x490 4 ⟨.JAL .x26 (.int64 (-964))⟩ (by decide +kernel)) (by decide)
  obtain ⟨cA, shA, hExA, hntA, hnpA, hpcA, hregA, h26A, h27A, himA, hstA, hfifA, hevA, hfevA⟩ :=
    c2Reach_to_coreIoExec (by decide) (by decide) (by decide) hnt hnp hpc him hst hJal
      (c2LeakSafe_check_events _ (by decide +kernel))
  -- 2. Peer pushes `w` into `FIFO[src]`
  let shP : BioSharedState :=
    { shA with fifos := shA.fifos.set (core2SrcFifoId src) ((shA.fifos.get
      (core2SrcFifoId src)).push w) }
  have hPush : Core2StreamExec cA shA cA shP [(core2SrcFifoId src, w)] [] [] [] :=
    Core2StreamExec.peerPush (c := cA) (sh := shA) (fid := core2SrcFifoId src) (v :=
      w) (core2SrcFifoId_ne_3 src)
      (by rw [hfifA, hempty]; decide)
  have hEntP : (shP.fifos.get (core2SrcFifoId src)).entries = [w] := by
    dsimp only [shP]; rw [Vec4.get_set_same]; unfold BioFifo.push BioFifo.writable
    simp [hfifA, hempty, bioFifoDepth]
  -- 3. `read_fifo_sel` (`0x0cc → 0x494`)
  obtain ⟨cB, shB, hExB, hSafeB, hntB, hnpB, hpcB, h15B, hregB, _, h27B, himB, hstB, hEmpB,
      hOthB, hevB, hfevB⟩ :=
    core2_read_fifo_sel_exec (c₀ := cA) (sh₀ := shP) (st := st) (src := src) (v := w) (rest := [])
      (ra := 0x494) hntA hnpA hpcA
      (by rw [hregA .x7 (by decide), RegFile.get_set_of_ne _ (by decide),
          BioCoreState.toScratchRegFile_get_lt16 _ (by decide), hx7])
      (by rw [h26A, RegFile.get_set_same _ (by decide)]) (by decide) (by decide)
      himA hstA hEntP
  -- 4. Pure `0x494..0x49e → 0x4b0 → ra`
  have h15Eq : cB.toScratchRegFile.get .x15 = w := by
    rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide), h15B]
  have hHiEq : w >>> 16 = b1 := by dsimp only [b1]; wnf_bv
  have hLoEq : (w <<< 16) >>> 16 = b0 := by dsimp only [b0]; wnf_bv
  have u0 := c2_step_imm (d := ⟨cB.toScratchRegFile, mkCore2Mem st, {}⟩) (rd := .x14) (v := b1)
    (by decide) (c2_fd 0x494 4 ⟨.SRLI .x14 .x15 16⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x15, 16, rfl, by decide, by
      rw [h15Eq]; exact hHiEq.symm⟩))))))
  let ru1 := cB.toScratchRegFile.set .x14 b1
  have u1 := c2_step_imm (d := ⟨ru1, mkCore2Mem st, {}⟩) (rd := .x15) (v := w <<< 16) (by decide)
    (c2_fd 0x498 4 ⟨.SLLI .x15 .x15 16⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x15, 16, rfl, by decide, by
      dsimp only [ru1]; rw [RegFile.get_set_of_ne _ (by decide), h15Eq]⟩))))))
  let ru2 := ru1.set .x15 (w <<< 16)
  have u2 := c2_step_imm (d := ⟨ru2, mkCore2Mem st, {}⟩) (rd := .x15) (v := b0) (by decide)
    (c2_fd 0x49c 2 ⟨.SRLI .x15 .x15 16⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x15, 16, rfl, by decide, by
      dsimp only [ru2]; rw [RegFile.get_set_same _ (by decide)]; exact hLoEq.symm⟩))))))
  let ru3 := ru2.set .x15 b0
  have u3 := c2_step_jal (d := ⟨ru3, mkCore2Mem st, {}⟩) (tgt := 0x4b0) (by decide) (by decide)
    (by decide) (c2_fd 0x49e 2 ⟨.JAL .x0 (.int64 18)⟩ (by decide +kernel)) (by decide)
  rw [RegFile.set_x0] at u3
  have hru3Pres : ∀ r : Reg, r.toNat < 16 → r ≠ .x14 → r ≠ .x15 →
      ru3.get r = c₀.regs.get r := by
    intro r hlt h14 h15
    dsimp only [ru3, ru2, ru1]
    rw [RegFile.get_set_of_ne _ h15.symm, RegFile.get_set_of_ne _ h15.symm,
      RegFile.get_set_of_ne _ h14.symm, BioCoreState.toScratchRegFile_get_lt16 _ hlt,
      hregB r hlt h15, hregA r hlt, RegFile.get_set_of_ne _ (by intro h; subst h
                                                                exact absurd hlt (by decide)),
      BioCoreState.toScratchRegFile_get_lt16 _ hlt]
  have hru3_27 : ru3.get .x27 = zu := by
    dsimp only [ru3, ru2, ru1]; rw [RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      BioCoreState.toScratchRegFile_get_x27, h27B, h27A, RegFile.get_set_of_ne _ (by decide),
      BioCoreState.toScratchRegFile_get_x27, hx27]
  obtain ⟨ruF, hCore, hruF10, hruF11, hruFPres⟩ := c2_bmac_core_spec (regs := ru3) (st := st)
    (csrs := {}) (accumMode := accumMode) (p := p) hp (ra := BitVec.ofNat 32 ra) (zu := zu)
    (b0 := b0) (b1 := b1)
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hraLt]; exact hraEven)
    (by rw [hru3Pres .x1 (by decide) (by decide) (by decide), hx1])
    (by rw [hru3Pres .x2 (by decide) (by decide) (by decide), hx2])
    (by rw [hru3Pres .x3 (by decide) (by decide) (by decide), hx3])
    (by rw [hru3Pres .x10 (by decide) (by decide) (by decide), hx10])
    (by rw [hru3Pres .x11 (by decide) (by decide) (by decide), hx11])
    (by dsimp only [ru3, ru2, ru1]; rw [RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)])
    (RegFile.get_set_same _ (by decide) _) hru3_27 hst1
  have hRaCast : Int64.ofBitVec ((BitVec.ofNat 32 ra).zeroExtend 64) = Int64.ofNat ra := by
    apply Int64.toBitVec_inj.mp; change BitVec.zeroExtend 64 (BitVec.ofNat 32 ra) =
      BitVec.ofNat 64 ra
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.zeroExtend, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hraLt, Nat.mod_eq_of_lt (by omega : ra < 2 ^ 64)]
  rw [hRaCast] at hCore
  obtain ⟨cC, shC, hExC, hntC, hnpC, hpcC, hregC, _, h27C, himC, hstC, hfifC, hevC, hfevC⟩ :=
    c2Reach_to_coreIoExec (by decide) (by decide) hraLt hntB hnpB hpcB himB hstB
      ((((u0.trans u1).trans u2).trans u3).trans hCore)
      (c2LeakSafe_append (c2LeakSafe_check_events _ (by decide +kernel))
        (c2BmacCoreLeak_safe accumMode p hp (BitVec.ofNat 32 ra)))
  have hTot := ((Core2StreamExec.coreBurst hExA core2SafeOps_nil).trans hPush).trans
    ((Core2StreamExec.coreBurst hExB hSafeB).trans
      (Core2StreamExec.coreBurst hExC core2SafeOps_nil))
  refine ⟨cC, shC, ?_, hntC, hnpC, hpcC,
    by rw [hregC .x10 (by decide), hruF10], by rw [hregC .x11 (by decide), hruF11],
    fun r hlt h8 h9 h10 h11 h14 h15 => by
      rw [hregC r hlt, hruFPres r h8 h9 h10 h11 h14 h15 (by intro h; subst h
                                                            exact absurd hlt (by decide)),
        hru3Pres r hlt h14 h15],
    by rw [h27C, hruFPres .x27 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), hru3_27],
    himC, hstC, by rw [hfifC]; exact hEmpB,
    fun f' hf' => by
      rw [hfifC, hOthB f' hf']; dsimp only [shP]; rw [Vec4.get_set_of_ne _ hf'.symm, hfifA],
    hevC.trans (hevB.trans hevA), hfevC.trans (hfevB.trans hfevA)⟩
  simpa only [c2B16RdMacPcs, fetchPcsOfLeak_append, fetchPcsOfLeak, List.nil_append,
    List.append_nil, List.cons_append, List.append_assoc] using hTot

/-- Exact secret-independent PC trace of `.Lcmd_bmac` in 16-bit streaming mode (`src : Fin 3`). -/
noncomputable def c2CmdBmac16Pcs (src : Fin 3) (accumMode reduceMode scaleMode : Bool) :
    List (BitVec 32) :=
  [0x374#32, 0x378#32, 0x37a#32, 0x37c#32, 0x380#32, 0x384#32, 0x388#32, 0x38c#32, 0x390#32,
   0x392#32, 0x394#32, 0x396#32, 0x398#32, 0x39a#32, 0x39c#32, 0x3a0#32, 0x3a4#32, 0x3a6#32,
   0x3a8#32, 0x3ac#32, 0x3b0#32, 0x3b2#32, 0x3b4#32] ++
  ((List.range 64).map fun j =>
    [0x3b8#32, 0x3bc#32, 0x3c0#32, 0x3c4#32] ++
    c2B16RdMacPcs src accumMode (2 * j) 0x3c8#32 ++
    [0x3c8#32, 0x3cc#32, 0x3d0#32] ++
    c2B16RdMacPcs src accumMode (2 * j + 1) 0x3d2#32 ++
    [0x3d2#32, 0x3d4#32]).flatten ++
  [0x3d8#32] ++ fetchPcsOfLeak (c2BmacAfterLeak reduceMode scaleMode)

private noncomputable def bmac16StAt (accumMode : Bool) (bCoeffs : Nat → BitVec 32)
    (st : Fin 392 → BitVec 32) (j : Nat) (i : Fin 392) : BitVec 32 :=
  let st1 := c2StackSet (c2StackSet st ⟨1, by decide⟩ (if accumMode then 1#32 else 0#32))
    ⟨6, by decide⟩ (0x09e0#32 + 544#32)
  if h : 136 ≤ i.val ∧ i.val < 136 + 4 * j ∧ i.val < 392 then
    let p := (i.val - 136) / 2
    let aW := st ⟨8 + p, by omega⟩
    let r := bmacCorePair accumMode (bmacZu p) (bCoeffs (2 * p)) (bCoeffs (2 * p + 1)) aW
      (st ⟨136 + 2 * p, by omega⟩) (st ⟨136 + 2 * p + 1, by omega⟩)
    if (i.val - 136) % 2 = 0 then r.1 else r.2
  else st1 i

private theorem bmac16_stAt_step (accumMode : Bool) (ws : List (BitVec 32))
    (st : Fin 392 → BitVec 32) {j : Nat} (hj : j < 64) :
    let bCoeffs : Nat → BitVec 32 := fun i =>
      if i % 2 = 0 then ((ws.getD (i / 2) 0#32).extractLsb' 0 16).zeroExtend 32
      else ((ws.getD (i / 2) 0#32).extractLsb' 16 16).zeroExtend 32
    let stMid := swarBmacPairStack accumMode (2 * j) (by omega) (bmacZu (2 * j))
      (((ws.getD (2 * j) 0#32).extractLsb' 0 16).zeroExtend 32)
      (((ws.getD (2 * j) 0#32).extractLsb' 16 16).zeroExtend 32)
      (bmac16StAt accumMode bCoeffs st j)
    swarBmacPairStack accumMode (2 * j + 1) (by omega) (bmacZu (2 * j + 1))
      (((ws.getD (2 * j + 1) 0#32).extractLsb' 0 16).zeroExtend 32)
      (((ws.getD (2 * j + 1) 0#32).extractLsb' 16 16).zeroExtend 32) stMid =
      bmac16StAt accumMode bCoeffs st (j + 1) := by
  intro bCoeffs stMid
  funext i
  have hstAtOld : ∀ k : Fin 392, ¬(136 ≤ k.val ∧ k.val < 136 + 4 * j ∧ k.val < 392) →
      k.val ≠ 1 → k.val ≠ 6 → bmac16StAt accumMode bCoeffs st j k = st k := fun k hnot h1 h6 => by
    unfold bmac16StAt; rw [dite_eq_right (fun h => absurd h hnot)]
    rw [c2StackSet_ne _ (fun h => h6 (congrArg Fin.val h)),
      c2StackSet_ne _ (fun h => h1 (congrArg Fin.val h))]
  have ha1 : bmac16StAt accumMode bCoeffs st j ⟨8 + (2 * j), by omega⟩ =
      st ⟨8 + (2 * j), by omega⟩ :=
    hstAtOld _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  have ha2 : bmac16StAt accumMode bCoeffs st j ⟨8 + (2 * j + 1), by omega⟩ =
      st ⟨8 + (2 * j + 1), by omega⟩ :=
    hstAtOld _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  have hacc0 : bmac16StAt accumMode bCoeffs st j ⟨136 + 2 * (2 * j), by omega⟩ =
      st ⟨136 + 2 * (2 * j), by omega⟩ :=
    hstAtOld _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  have hacc1 : bmac16StAt accumMode bCoeffs st j ⟨136 + 2 * (2 * j) + 1, by omega⟩ =
      st ⟨136 + 2 * (2 * j) + 1, by omega⟩ :=
    hstAtOld _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  have hacc2 : bmac16StAt accumMode bCoeffs st j ⟨136 + 2 * (2 * j + 1), by omega⟩ =
      st ⟨136 + 2 * (2 * j + 1), by omega⟩ :=
    hstAtOld _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  have hacc3 : bmac16StAt accumMode bCoeffs st j ⟨136 + 2 * (2 * j + 1) + 1, by omega⟩ =
      st ⟨136 + 2 * (2 * j + 1) + 1, by omega⟩ :=
    hstAtOld _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  have hMidOld : ∀ k : Fin 392, k.val ≠ 136 + 4 * j → k.val ≠ 136 + 4 * j + 1 →
      stMid k = bmac16StAt accumMode bCoeffs st j k := fun k h0 h1 => by
    dsimp only [stMid, swarBmacPairStack]
    rw [c2StackSet_ne _ (fun h => h1 (by have := congrArg Fin.val h; dsimp only at this; omega)),
      c2StackSet_ne _ (fun h => h0 (by have := congrArg Fin.val h; dsimp only at this; omega))]
  have hmA2 : stMid ⟨8 + (2 * j + 1), by omega⟩ = st ⟨8 + (2 * j + 1), by omega⟩ := by
    rw [hMidOld _ (by dsimp only; omega) (by dsimp only; omega), ha2]
  have hmAcc2 : stMid ⟨136 + 2 * (2 * j + 1), by omega⟩ = st ⟨136 + 2 * (2 * j + 1), by omega⟩ := by
    rw [hMidOld _ (by dsimp only; omega) (by dsimp only; omega), hacc2]
  have hmAcc3 : stMid ⟨136 + 2 * (2 * j + 1) + 1, by omega⟩ =
      st ⟨136 + 2 * (2 * j + 1) + 1, by omega⟩ := by
    rw [hMidOld _ (by dsimp only; omega) (by dsimp only; omega), hacc3]
  dsimp only [swarBmacPairStack]
  by_cases hi3 : i = ⟨136 + 2 * (2 * j + 1) + 1, by omega⟩
  · subst hi3; rw [c2StackSet_same, hmA2, hmAcc2, hmAcc3]
    unfold bmac16StAt; dsimp only; rw [dite_eq_left (by omega)]
    simp only [show (136 + 2 * (2 * j + 1) + 1 - 136) / 2 = 2 * j + 1 by omega,
      show (136 + 2 * (2 * j + 1) + 1 - 136) % 2 = 1 by omega, show (1 : Nat) ≠ 0 by decide,
      ↓reduceIte, bCoeffs]
    simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      show (2 * (2 * j + 1) + 1) % 2 = 1 by omega, show (1 : Nat) ≠ 0 by decide,
      show (2 * (2 * j + 1) + 1) / 2 = 2 * j + 1 by omega]
  · rw [c2StackSet_ne _ hi3]
    by_cases hi2 : i = ⟨136 + 2 * (2 * j + 1), by omega⟩
    · subst hi2; rw [c2StackSet_same, hmA2, hmAcc2, hmAcc3]
      unfold bmac16StAt; dsimp only; rw [dite_eq_left (by omega)]
      simp only [show (136 + 2 * (2 * j + 1) - 136) / 2 = 2 * j + 1 by omega,
        show (136 + 2 * (2 * j + 1) - 136) % 2 = 0 by omega, ↓reduceIte, bCoeffs]
      simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
        show (2 * (2 * j + 1) + 1) % 2 = 1 by omega, show (1 : Nat) ≠ 0 by decide,
        show (2 * (2 * j + 1) + 1) / 2 = 2 * j + 1 by omega]
    · rw [c2StackSet_ne _ hi2]
      dsimp only [stMid, swarBmacPairStack]
      by_cases hi1 : i = ⟨136 + 2 * (2 * j) + 1, by omega⟩
      · subst hi1; rw [c2StackSet_same, ha1, hacc0, hacc1]
        unfold bmac16StAt; dsimp only; rw [dite_eq_left (by omega)]
        simp only [show (136 + 2 * (2 * j) + 1 - 136) / 2 = 2 * j by omega,
          show (136 + 2 * (2 * j) + 1 - 136) % 2 = 1 by omega, show (1 : Nat) ≠ 0 by decide,
          ↓reduceIte, bCoeffs]
        simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
          show (2 * (2 * j) + 1) % 2 = 1 by omega, show (1 : Nat) ≠ 0 by decide,
          show (2 * (2 * j) + 1) / 2 = 2 * j by omega]
      · rw [c2StackSet_ne _ hi1]
        by_cases hi0 : i = ⟨136 + 2 * (2 * j), by omega⟩
        · subst hi0; rw [c2StackSet_same, ha1, hacc0, hacc1]
          unfold bmac16StAt; dsimp only; rw [dite_eq_left (by omega)]
          simp only [show (136 + 2 * (2 * j) - 136) / 2 = 2 * j by omega,
            show (136 + 2 * (2 * j) - 136) % 2 = 0 by omega, ↓reduceIte, bCoeffs]
          simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
            show (2 * (2 * j) + 1) % 2 = 1 by omega, show (1 : Nat) ≠ 0 by decide,
            show (2 * (2 * j) + 1) / 2 = 2 * j by omega]
        · rw [c2StackSet_ne _ hi0]
          have hne0 : i.val ≠ 136 + 4 * j := fun h => hi0 (Fin.ext (by dsimp only; omega))
          have hne1 : i.val ≠ 136 + 4 * j + 1 := fun h => hi1 (Fin.ext (by dsimp only; omega))
          have hne2 : i.val ≠ 136 + 4 * j + 2 := fun h => hi2 (Fin.ext (by dsimp only; omega))
          have hne3 : i.val ≠ 136 + 4 * j + 3 := fun h => hi3 (Fin.ext (by dsimp only; omega))
          unfold bmac16StAt
          by_cases hc : 136 ≤ i.val ∧ i.val < 136 + 4 * j ∧ i.val < 392
          · rw [dite_eq_left hc, dite_eq_left (by omega)]
          · rw [dite_eq_right (fun h => absurd h hc), dite_eq_right (by omega)]

private def bmac16Inv (src : Fin 3) (accumMode : Bool) (bCoeffs : Nat → BitVec 32)
    (st : Fin 392 → BitVec 32) (sh₀ : BioSharedState)
    (j : Nat) (c : BioCoreState) (sh : BioSharedState) : Prop :=
  c.trapped = false ∧ c.pendingWb = none ∧
  c.pc = (if j = 64 then 0x3d8#32 else 0x3b8#32) ∧
  c.regs.get .x2 = 0x09e0#32 ∧ c.regs.get .x3 = 3329#32 ∧
  c.regs.get .x4 = 0x0758#32 + BitVec.ofNat 32 (2 * (116 + j)) ∧
  c.regs.get .x5 = 0x6ba8f301#32 ∧ c.regs.get .x7 = BitVec.ofNat 32 src.val ∧
  c.regs.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (8 + 2 * j)) ∧
  c.regs.get .x11 = 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + 4 * j)) ∧
  Core2ImemLoaded sh.imems ∧
  readBioWords 2 sh 0x09e0#32 392 = List.ofFn (bmac16StAt accumMode bCoeffs st j) ∧
  (sh.fifos.get (core2SrcFifoId src)).entries = [] ∧
  (∀ f' : FifoId, f' ≠ core2SrcFifoId src → sh.fifos.get f' = sh₀.fifos.get f') ∧
  sh.eventBits = sh₀.eventBits ∧ sh.fifoEvents = sh₀.fifoEvents

private theorem bmac16_loop_partA {src : Fin 3} {accumMode : Bool}
    {st : Fin 392 → BitVec 32} {ws : List (BitVec 32)} {sh₀ : BioSharedState}
    {j : Nat} (hj : j < 64) {c : BioCoreState} {sh : BioSharedState}
    (hInv : bmac16Inv src accumMode
      (fun i => if i % 2 = 0 then ((ws.getD (i / 2) 0#32).extractLsb' 0 16).zeroExtend 32
                else ((ws.getD (i / 2) 0#32).extractLsb' 16 16).zeroExtend 32)
      st sh₀ j c sh) :
    let bCoeffs : Nat → BitVec 32 := fun i =>
      if i % 2 = 0 then ((ws.getD (i / 2) 0#32).extractLsb' 0 16).zeroExtend 32
      else ((ws.getD (i / 2) 0#32).extractLsb' 16 16).zeroExtend 32
    let stAt := bmac16StAt accumMode bCoeffs st
    let zu0 := bmacZu (2 * j)
    let stMid := swarBmacPairStack accumMode (2 * j) (by omega) zu0
      (((ws.getD (2 * j) 0#32).extractLsb' 0 16).zeroExtend 32)
      (((ws.getD (2 * j) 0#32).extractLsb' 16 16).zeroExtend 32) (stAt j)
    ∃ c2 sh2,
      Core2StreamExec c sh c2 sh2
        [(core2SrcFifoId src, ws.getD (2 * j) 0#32)] []
        [.fifoPop (core2SrcFifoId src) (ws.getD (2 * j) 0#32)]
        ([0x3b8#32, 0x3bc#32, 0x3c0#32, 0x3c4#32] ++
          c2B16RdMacPcs src accumMode (2 * j) 0x3c8#32) ∧
      c2.trapped = false ∧ c2.pendingWb = none ∧ c2.pc = 0x3c8#32 ∧
      c2.regs.get .x2 = 0x09e0#32 ∧ c2.regs.get .x3 = 3329#32 ∧
      c2.regs.get .x4 = 0x0758#32 + BitVec.ofNat 32 (2 * (116 + (j + 1))) ∧
      c2.regs.get .x5 = 0x6ba8f301#32 ∧ c2.regs.get .x7 = BitVec.ofNat 32 src.val ∧
      c2.regs.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (8 + (2 * j + 1))) ∧
      c2.regs.get .x11 = 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + 2 * (2 * j + 1))) ∧
      c2.eventMask = zu0 ∧ Core2ImemLoaded sh2.imems ∧
      readBioWords 2 sh2 0x09e0#32 392 = List.ofFn stMid ∧
      (sh2.fifos.get (core2SrcFifoId src)).entries = [] ∧
      (∀ f' : FifoId, f' ≠ core2SrcFifoId src → sh2.fifos.get f' = sh₀.fifos.get f') ∧
      sh2.eventBits = sh₀.eventBits ∧ sh2.fifoEvents = sh₀.fifoEvents := by
  intro bCoeffs stAt zu0 stMid
  rcases hInv with ⟨hntJ, hnpJ, hpcJ, h2J, h3J, h4J, h5J, h7J, h10J, h11J, himJ, hstJ,
    hEmpJ, hOthJ, hevJ, hfevJ⟩
  simp only [show j ≠ 64 by omega, ↓reduceIte] at hpcJ
  have hZ16 : (c2RodataGet16 ⟨116 + j, by omega⟩).zeroExtend 32 =
      BitVec.ofNat 32 (core2ZetaU16 (64 + j)) := by
    have h1 := c2RodataGet16_zeta ⟨64 + j, by omega⟩
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      show (⟨116 + j, by omega⟩ : Fin 180) = ⟨52 + (64 + j), by omega⟩ from
        Fin.ext (by change 116 + j = 52 + (64 + j); omega), h1]
  have hZu0Eq : BitVec.ofNat 32 (core2ZetaU16 (64 + j)) * 0x6ba8f301#32 = zu0 := by
    dsimp only [zu0]; unfold bmacZu
    rw [show (2 * j) / 2 = j by omega, show (2 * j) % 2 = 0 by omega]
    simp only [↓reduceIte]
  have a0 := c2_step_lhu_rodata (regs := c.toScratchRegFile) (st := stAt j) (csrs := {})
    (h := ⟨116 + j, by omega⟩) (by decide)
    (c2_fd 0x3b8 4 ⟨.LHU .x27 { base := .x4, offset := .int64 0 }⟩ (by decide +kernel))
    (by rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide), h4J]; wnf_omega)
  rw [hZ16] at a0; let ra1 := c.toScratchRegFile.set .x27 (BitVec.ofNat 32 (core2ZetaU16 (64 + j)))
  have a1 := c2_step_imm (d := ⟨ra1, mkCore2Mem (stAt j), {}⟩) (rd := .x4)
    (v := 0x0758#32 + BitVec.ofNat 32 (2 * (116 + (j + 1)))) (by decide)
    (c2_fd 0x3bc 4 ⟨.ADDI .x4 .x4 (.int64 2)⟩ (by decide +kernel))
    (Or.inl ⟨.x4, 2, rfl, by
      dsimp only [ra1]; rw [RegFile.get_set_of_ne _ (by decide),
        BioCoreState.toScratchRegFile_get_lt16 _ (by decide), h4J]; wnf_omega⟩)
  let ra2 := ra1.set .x4 (0x0758#32 + BitVec.ofNat 32 (2 * (116 + (j + 1))))
  have a2 := c2_step_alu3 (d := ⟨ra2, mkCore2Mem (stAt j), {}⟩) (rd := .x27) (v := zu0)
    (by decide) (c2_fd 0x3c0 4 ⟨.MUL .x27 .x27 .x5⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x27, .x5, rfl, by
      dsimp only [ra2, ra1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
        h5J, hZu0Eq]⟩)))))))))
  let ra3 := ra2.set .x27 zu0
  have a3 := c2_step_jal (d := ⟨ra3, mkCore2Mem (stAt j), {}⟩) (tgt := 0x490) (by decide)
    (by decide) (by decide) (c2_fd 0x3c4 4 ⟨.JAL .x1 (.int64 204)⟩ (by decide +kernel)) (by decide)
  let ra4 := ra3.set .x1 0x3c8#32
  obtain ⟨c1, sh1, hEx1, hnt1, hnp1, hpc1, hreg1, _, h27_1, him1, hst1, hfif1, hev1, hfev1⟩ :=
    c2Reach_to_coreIoExec (by decide) (by decide) (by decide) hntJ hnpJ hpcJ himJ hstJ
      (a0.trans ((a1.trans a2).trans a3))
      (c2LeakSafe_append (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
        (c2LeakSafe_cons trivial c2LeakSafe_nil)) (c2LeakSafe_check_events _ (by decide +kernel)))
  have hra4Pres : ∀ r : Reg, r.toNat < 16 → r ≠ .x1 → r ≠ .x4 →
      c1.regs.get r = c.regs.get r := by
    intro r hlt h1 h4; rw [hreg1 r hlt]; dsimp only [ra4, ra3, ra2, ra1]
    rw [RegFile.get_set_of_ne _ h1.symm,
      RegFile.get_set_of_ne _ (by intro h; subst h; exact absurd hlt (by decide)),
      RegFile.get_set_of_ne _ h4.symm,
      RegFile.get_set_of_ne _ (by intro h; subst h; exact absurd hlt (by decide)),
      BioCoreState.toScratchRegFile_get_lt16 _ hlt]
  have hstAt1 : stAt j ⟨1, by decide⟩ = if accumMode then 1#32 else 0#32 := by
    dsimp only [stAt]; unfold bmac16StAt; dsimp only
    rw [dite_eq_right (by omega), c2StackSet_ne _ (by decide), c2StackSet_same]
  obtain ⟨c2, sh2, hEx2, hnt2, hnp2, hpc2, h10_2, h11_2, hreg2, h27_2, him2, hst2, hEmp2, hOth2,
      hev2, hfev2⟩ :=
    core2_b16_rd_mac_exec (c₀ := c1) (sh₀ := sh1) (st := stAt j) (src := src)
      (accumMode := accumMode) (p := 2 * j) (by omega) (ra := 0x3c8) (by decide) (by decide)
      (zu := zu0) (w := ws.getD (2 * j) 0#32) hnt1 hnp1 hpc1
      (by rw [hreg1 .x1 (by decide)]; exact RegFile.get_set_same _ (by decide) _)
      (by rw [hra4Pres .x2 (by decide) (by decide) (by decide), h2J])
      (by rw [hra4Pres .x3 (by decide) (by decide) (by decide), h3J])
      (by rw [hra4Pres .x7 (by decide) (by decide) (by decide), h7J])
      (by rw [hra4Pres .x10 (by decide) (by decide) (by decide), h10J])
      (by rw [hra4Pres .x11 (by decide) (by decide) (by decide), h11J]; congr 2; omega)
      (by rw [h27_1]; dsimp only [ra4, ra3]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide)])
      hstAt1 him1 hst1 (by rw [hfif1]; exact hEmpJ)
  exact ⟨c2, sh2,
    by simpa only [fetchPcsOfLeak_append, fetchPcsOfLeak, List.nil_append, List.append_nil,
      List.cons_append, List.append_assoc] using
      (Core2StreamExec.coreBurst hEx1 core2SafeOps_nil).trans hEx2,
    hnt2, hnp2, hpc2,
    by rw [hreg2 .x2 (by decide) (by decide) (by decide) (by
                                                            decide) (by decide) (by decide)
                                                                          (by decide),
        hra4Pres .x2 (by decide) (by decide) (by decide), h2J],
    by rw [hreg2 .x3 (by decide) (by decide) (by decide) (by
                                                            decide) (by decide) (by decide)
                                                                          (by decide),
        hra4Pres .x3 (by decide) (by decide) (by decide), h3J],
    by rw [hreg2 .x4 (by decide) (by decide) (by decide) (by
                                                            decide) (by decide) (by decide)
                                                                          (by decide),
        hreg1 .x4 (by decide)]; dsimp only [ra4, ra3, ra2]
       rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_same _ (by decide)],
    by rw [hreg2 .x5 (by decide) (by decide) (by decide) (by
                                                            decide) (by decide) (by decide)
                                                                          (by decide),
        hra4Pres .x5 (by decide) (by decide) (by decide), h5J],
    by rw [hreg2 .x7 (by decide) (by decide) (by decide) (by
                                                            decide) (by decide) (by decide)
                                                                          (by decide),
        hra4Pres .x7 (by decide) (by decide) (by decide), h7J],
    h10_2, h11_2, h27_2, him2, hst2, hEmp2,
    fun f' hf' => by rw [hOth2 f' hf', hfif1, hOthJ f' hf'],
    hev2.trans (hev1.trans hevJ), hfev2.trans (hfev1.trans hfevJ)⟩

private theorem bmac16_loop_partB {src : Fin 3} {accumMode : Bool}
    {stMid : Fin 392 → BitVec 32} {w1 zu0 zu1 : BitVec 32} {sh₀ : BioSharedState}
    {j : Nat} (hj : j < 64) (hZu1Eq : (0#32 - zu0) + 1#32 = zu1)
    {c2 : BioCoreState} {sh2 : BioSharedState}
    (hnt2 : c2.trapped = false) (hnp2 : c2.pendingWb = none) (hpc2 : c2.pc = 0x3c8#32)
    (h2_2 : c2.regs.get .x2 = 0x09e0#32) (h3_2 : c2.regs.get .x3 = 3329#32)
    (h4_2 : c2.regs.get .x4 = 0x0758#32 + BitVec.ofNat 32 (2 * (116 + (j + 1))))
    (h5_2 : c2.regs.get .x5 = 0x6ba8f301#32) (h7_2 : c2.regs.get .x7 = BitVec.ofNat 32 src.val)
    (h10_2 : c2.regs.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (8 + (2 * j + 1))))
    (h11_2 : c2.regs.get .x11 = 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + 2 * (2 * j + 1))))
    (h27_2 : c2.eventMask = zu0)
    (hstMid1 : stMid ⟨1, by decide⟩ = if accumMode then 1#32 else 0#32)
    (him2 : Core2ImemLoaded sh2.imems)
    (hst2 : readBioWords 2 sh2 0x09e0#32 392 = List.ofFn stMid)
    (hEmp2 : (sh2.fifos.get (core2SrcFifoId src)).entries = [])
    (hOth2 : ∀ f' : FifoId, f' ≠ core2SrcFifoId src → sh2.fifos.get f' = sh₀.fifos.get f')
    (hev2 : sh2.eventBits = sh₀.eventBits) (hfev2 : sh2.fifoEvents = sh₀.fifoEvents) :
    let stEnd := swarBmacPairStack accumMode (2 * j + 1) (by omega) zu1
      ((w1.extractLsb' 0 16).zeroExtend 32) ((w1.extractLsb' 16 16).zeroExtend 32) stMid
    ∃ c4 sh4,
      Core2StreamExec c2 sh2 c4 sh4
        [(core2SrcFifoId src, w1)] [] [.fifoPop (core2SrcFifoId src) w1]
        ([0x3c8#32, 0x3cc#32, 0x3d0#32] ++ c2B16RdMacPcs src accumMode (2 * j + 1) 0x3d2#32) ∧
      c4.trapped = false ∧ c4.pendingWb = none ∧ c4.pc = 0x3d2#32 ∧
      c4.regs.get .x2 = 0x09e0#32 ∧ c4.regs.get .x3 = 3329#32 ∧
      c4.regs.get .x4 = 0x0758#32 + BitVec.ofNat 32 (2 * (116 + (j + 1))) ∧
      c4.regs.get .x5 = 0x6ba8f301#32 ∧ c4.regs.get .x7 = BitVec.ofNat 32 src.val ∧
      c4.regs.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (8 + (2 * j + 1 + 1))) ∧
      c4.regs.get .x11 = 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + 2 * (2 * j + 1 + 1))) ∧
      Core2ImemLoaded sh4.imems ∧
      readBioWords 2 sh4 0x09e0#32 392 = List.ofFn stEnd ∧
      (sh4.fifos.get (core2SrcFifoId src)).entries = [] ∧
      (∀ f' : FifoId, f' ≠ core2SrcFifoId src → sh4.fifos.get f' = sh₀.fifos.get f') ∧
      sh4.eventBits = sh₀.eventBits ∧ sh4.fifoEvents = sh₀.fifoEvents := by
  have b0 := c2_step_alu3 (d := ⟨c2.toScratchRegFile, mkCore2Mem stMid, {}⟩) (rd := .x27)
    (v := 0#32 - zu0) (by decide) (c2_fd 0x3c8 4 ⟨.SUB .x27 .x0 .x27⟩ (by decide +kernel))
    (Or.inr (Or.inl ⟨.x0, .x27, rfl, by
      rw [RegFile.get_x0, BioCoreState.toScratchRegFile_get_x27, h27_2]⟩))
  let rb1 := c2.toScratchRegFile.set .x27 (0#32 - zu0)
  have b1 := c2_step_imm (d := ⟨rb1, mkCore2Mem stMid, {}⟩) (rd := .x27) (v := zu1) (by decide)
    (c2_fd 0x3cc 4 ⟨.ADDI .x27 .x27 (.int64 1)⟩ (by decide +kernel))
    (Or.inl ⟨.x27, 1, rfl, by
      dsimp only [rb1]; rw [RegFile.get_set_same _ (by decide)]
      rw [show BitVec.setWidth 32 (Int64.toBitVec 1) = 1#32 by decide]; exact hZu1Eq.symm⟩)
  let rb2 := rb1.set .x27 zu1
  have b2 := c2_step_jal (d := ⟨rb2, mkCore2Mem stMid, {}⟩) (tgt := 0x490) (by decide)
    (by decide) (by decide) (c2_fd 0x3d0 2 ⟨.JAL .x1 (.int64 192)⟩ (by decide +kernel)) (by decide)
  let rb3 := rb2.set .x1 0x3d2#32
  obtain ⟨c3, sh3, hEx3, hnt3, hnp3, hpc3, hreg3, _, h27_3, him3, hst3, hfif3, hev3, hfev3⟩ :=
    c2Reach_to_coreIoExec (by decide) (by decide) (by decide) hnt2 hnp2 hpc2 him2 hst2
      ((b0.trans b1).trans b2) (c2LeakSafe_check_events _ (by decide +kernel))
  have hrb3Pres : ∀ r : Reg, r.toNat < 16 → r ≠ .x1 → c3.regs.get r = c2.regs.get r := by
    intro r hlt h1; rw [hreg3 r hlt]; dsimp only [rb3, rb2, rb1]
    rw [RegFile.get_set_of_ne _ h1.symm,
      RegFile.get_set_of_ne _ (by intro h; subst h; exact absurd hlt (by decide)),
      RegFile.get_set_of_ne _ (by intro h; subst h; exact absurd hlt (by decide)),
      BioCoreState.toScratchRegFile_get_lt16 _ hlt]
  obtain ⟨c4, sh4, hEx4, hnt4, hnp4, hpc4, h10_4, h11_4, hreg4, _, him4, hst4M, hEmp4, hOth4,
      hev4, hfev4⟩ :=
    core2_b16_rd_mac_exec (c₀ := c3) (sh₀ := sh3) (st := stMid) (src := src)
      (accumMode := accumMode) (p := 2 * j + 1) (by omega) (ra := 0x3d2) (by decide) (by decide)
      (zu := zu1) (w := w1) hnt3 hnp3 hpc3
      (by rw [hreg3 .x1 (by decide)]; exact RegFile.get_set_same _ (by decide) _)
      (by rw [hrb3Pres .x2 (by decide) (by decide), h2_2])
      (by rw [hrb3Pres .x3 (by decide) (by decide), h3_2])
      (by rw [hrb3Pres .x7 (by decide) (by decide), h7_2])
      (by rw [hrb3Pres .x10 (by decide) (by decide), h10_2])
      (by rw [hrb3Pres .x11 (by decide) (by decide), h11_2])
      (by rw [h27_3]; dsimp only [rb3, rb2]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide)])
      hstMid1 him3 hst3 (by rw [hfif3]; exact hEmp2)
  exact ⟨c4, sh4,
    by simpa only [fetchPcsOfLeak_append, fetchPcsOfLeak, List.nil_append, List.append_nil,
      List.cons_append, List.append_assoc] using
      (Core2StreamExec.coreBurst hEx3 core2SafeOps_nil).trans hEx4,
    hnt4, hnp4, hpc4,
    by rw [hreg4 .x2 (by decide) (by decide) (by decide) (by
                                                            decide) (by decide) (by decide)
                                                                          (by decide),
        hrb3Pres .x2 (by decide) (by decide), h2_2],
    by rw [hreg4 .x3 (by decide) (by decide) (by decide) (by
                                                            decide) (by decide) (by decide)
                                                                          (by decide),
        hrb3Pres .x3 (by decide) (by decide), h3_2],
    by rw [hreg4 .x4 (by decide) (by decide) (by decide) (by
                                                            decide) (by decide) (by decide)
                                                                          (by decide),
        hrb3Pres .x4 (by decide) (by decide), h4_2],
    by rw [hreg4 .x5 (by decide) (by decide) (by decide) (by
                                                            decide) (by decide) (by decide)
                                                                          (by decide),
        hrb3Pres .x5 (by decide) (by decide), h5_2],
    by rw [hreg4 .x7 (by decide) (by decide) (by decide) (by
                                                            decide) (by decide) (by decide)
                                                                          (by decide),
        hrb3Pres .x7 (by decide) (by decide), h7_2],
    h10_4, h11_4, him4, hst4M, hEmp4,
    fun f' hf' => by rw [hOth4 f' hf', hfif3, hOth2 f' hf'],
    hev4.trans (hev3.trans hev2), hfev4.trans (hfev3.trans hfev2)⟩

private theorem bmac16_loop_partC {src : Fin 3} {stNext : Fin 392 → BitVec 32}
    {sh₀ : BioSharedState} {j : Nat} (hj : j < 64) {c4 : BioCoreState} {sh4 : BioSharedState}
    (hnt4 : c4.trapped = false) (hnp4 : c4.pendingWb = none) (hpc4 : c4.pc = 0x3d2#32)
    (h2_4 : c4.regs.get .x2 = 0x09e0#32)
    (h10_4 : c4.regs.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (8 + (2 * j + 1 + 1))))
    (hstAt6 : stNext ⟨6, by decide⟩ = 0x09e0#32 + 544#32)
    (him4 : Core2ImemLoaded sh4.imems)
    (hst4M : readBioWords 2 sh4 0x09e0#32 392 = List.ofFn stNext)
    (hEmp4 : (sh4.fifos.get (core2SrcFifoId src)).entries = [])
    (hOth4 : ∀ f' : FifoId, f' ≠ core2SrcFifoId src → sh4.fifos.get f' = sh₀.fifos.get f')
    (hev4 : sh4.eventBits = sh₀.eventBits) (hfev4 : sh4.fifoEvents = sh₀.fifoEvents) :
    ∃ c5 sh5,
      Core2StreamExec c4 sh4 c5 sh5 [] [] [] [0x3d2#32, 0x3d4#32] ∧
      c5.trapped = false ∧ c5.pendingWb = none ∧
      c5.pc = (if j + 1 = 64 then 0x3d8#32 else 0x3b8#32) ∧
      (∀ r : Reg, r.toNat < 16 → r ≠ .x14 → c5.regs.get r = c4.regs.get r) ∧
      Core2ImemLoaded sh5.imems ∧
      readBioWords 2 sh5 0x09e0#32 392 = List.ofFn stNext ∧
      (sh5.fifos.get (core2SrcFifoId src)).entries = [] ∧
      (∀ f' : FifoId, f' ≠ core2SrcFifoId src → sh5.fifos.get f' = sh₀.fifos.get f') ∧
      sh5.eventBits = sh₀.eventBits ∧ sh5.fifoEvents = sh₀.fifoEvents := by
  have e0 := c2_step_lw_stack (regs := c4.toScratchRegFile) (st := stNext) (csrs := {})
    (idx := ⟨6, by decide⟩) (by decide)
    (c2_fd 0x3d2 2 ⟨.LW .x14 { base := .x2, offset := .int64 24 }⟩ (by decide +kernel))
    (by rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide), h2_4]; decide)
  rw [hstAt6] at e0; let re1 := c4.toScratchRegFile.set .x14 (0x09e0#32 + 544#32)
  have hbne : (re1.get .x10 != re1.get .x14) = decide (j + 1 ≠ 64) := by
    dsimp only [re1]; rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
      BioCoreState.toScratchRegFile_get_lt16 _ (by decide), h10_4]
    by_cases he : j + 1 = 64
    · have h544 : 4 * (8 + (2 * j + 1 + 1)) = 544 := by omega
      rw [h544]; simp only [he, bne_self_eq_false, ne_eq, not_true_eq_false, decide_false]
    · have hne : 0x09e0#32 + BitVec.ofNat 32 (4 * (8 + (2 * j + 1 + 1))) ≠ 0x09e0#32 + 544#32 := by
        intro h; have h1 := congrArg BitVec.toNat h
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
      simp only [hne, he, bne_iff_ne, ne_eq, not_false_eq_true, decide_true]
  have e1 := c2_step_branch (d := ⟨re1, mkCore2Mem stNext, {}⟩) (tgt := 0x3b8)
    (taken := decide (j + 1 ≠ 64)) (by decide) (by decide) (by decide)
    (c2_fd 0x3d4 4 ⟨.BNE .x10 .x14 (.int64 (-28))⟩ (by decide +kernel))
    (Or.inr (Or.inl ⟨.x10, .x14, rfl, hbne⟩)) (by decide)
  have hPcE : (if decide (j + 1 ≠ 64) = true then 0x3b8 else 0x3d4 + 4) =
      if j + 1 = 64 then 0x3d8 else 0x3b8 := by by_cases h : j + 1 = 64 <;> simp [h]
  rw [hPcE] at e1
  obtain ⟨c5, sh5, hEx5, hnt5, hnp5, hpc5, hreg5, _, _, him5, hst5, hfif5, hev5, hfev5⟩ :=
    c2Reach_to_coreIoExec (by decide) (by decide) (by by_cases h : j + 1 = 64 <;> simp [h])
      hnt4 hnp4 hpc4 him4 hst4M (e0.trans e1)
      (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
        (c2LeakSafe_cons trivial
          (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
            (c2LeakSafe_cons trivial c2LeakSafe_nil))))
  exact ⟨c5, sh5,
    by simpa only [fetchPcsOfLeak_append, fetchPcsOfLeak, List.nil_append, List.append_nil,
      List.cons_append] using Core2StreamExec.coreBurst hEx5 core2SafeOps_nil,
    hnt5, hnp5, by rw [hpc5]; by_cases h : j + 1 = 64 <;> simp [h],
    fun r hlt h14 => by
      rw [hreg5 r hlt]; dsimp only [re1]
      rw [RegFile.get_set_of_ne _ h14.symm, BioCoreState.toScratchRegFile_get_lt16 _ hlt],
    him5, hst5, by rw [hfif5]; exact hEmp4, fun f' hf' => by rw [hfif5, hOth4 f' hf'],
    hev5.trans hev4, hfev5.trans hfev4⟩

private theorem bmac16_loop_step {src : Fin 3} {accumMode : Bool}
    {st : Fin 392 → BitVec 32} {ws : List (BitVec 32)} {sh₀ : BioSharedState}
    {j : Nat} (hj : j < 64) {c : BioCoreState} {sh : BioSharedState}
    (hInv : bmac16Inv src accumMode
      (fun i => if i % 2 = 0 then ((ws.getD (i / 2) 0#32).extractLsb' 0 16).zeroExtend 32
                else ((ws.getD (i / 2) 0#32).extractLsb' 16 16).zeroExtend 32)
      st sh₀ j c sh) :
    let bCoeffs : Nat → BitVec 32 := fun i =>
      if i % 2 = 0 then ((ws.getD (i / 2) 0#32).extractLsb' 0 16).zeroExtend 32
      else ((ws.getD (i / 2) 0#32).extractLsb' 16 16).zeroExtend 32
    ∃ c' sh', bmac16Inv src accumMode bCoeffs st sh₀ (j + 1) c' sh' ∧
      Core2StreamExec c sh c' sh'
        [(core2SrcFifoId src, ws.getD (2 * j) 0#32),
         (core2SrcFifoId src, ws.getD (2 * j + 1) 0#32)] []
        [.fifoPop (core2SrcFifoId src) (ws.getD (2 * j) 0#32),
         .fifoPop (core2SrcFifoId src) (ws.getD (2 * j + 1) 0#32)]
        ([0x3b8#32, 0x3bc#32, 0x3c0#32, 0x3c4#32] ++
          c2B16RdMacPcs src accumMode (2 * j) 0x3c8#32 ++
          [0x3c8#32, 0x3cc#32, 0x3d0#32] ++
          c2B16RdMacPcs src accumMode (2 * j + 1) 0x3d2#32 ++
          [0x3d2#32, 0x3d4#32]) := by
  intro bCoeffs
  let stAt := bmac16StAt accumMode bCoeffs st
  let zu0 := bmacZu (2 * j)
  let zu1 := bmacZu (2 * j + 1)
  have hZu1Eq : (0#32 - zu0) + 1#32 = zu1 := by
    dsimp only [zu1, zu0]; unfold bmacZu
    rw [show (2 * j) / 2 = j by omega, show (2 * j) % 2 = 0 by omega,
      show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega]
    simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide]
  obtain ⟨c2, sh2, hExA, hnt2, hnp2, hpc2, h2_2, h3_2, h4_2, h5_2, h7_2, h10_2, h11_2, h27_2,
      him2, hst2, hEmp2, hOth2, hev2, hfev2⟩ := bmac16_loop_partA hj hInv
  have hstAt1 : stAt j ⟨1, by decide⟩ = if accumMode then 1#32 else 0#32 := by
    dsimp only [stAt]; unfold bmac16StAt; dsimp only
    rw [dite_eq_right (by omega), c2StackSet_ne _ (by decide), c2StackSet_same]
  have hstMid1 : (swarBmacPairStack accumMode (2 * j) (by omega) zu0
      (((ws.getD (2 * j) 0#32).extractLsb' 0 16).zeroExtend 32)
      (((ws.getD (2 * j) 0#32).extractLsb' 16 16).zeroExtend 32) (stAt j)) ⟨1, by decide⟩ =
      if accumMode then 1#32 else 0#32 := by
    dsimp only [swarBmacPairStack]
    rw [c2StackSet_ne _ (by intro h; have := congrArg Fin.val h; dsimp only at this; omega),
      c2StackSet_ne _ (by intro h; have := congrArg Fin.val h; dsimp only at this; omega), hstAt1]
  obtain ⟨c4, sh4, hExB, hnt4, hnp4, hpc4, h2_4, h3_4, h4_4, h5_4, h7_4, h10_4, h11_4,
      him4, hst4M, hEmp4, hOth4, hev4, hfev4⟩ :=
    bmac16_loop_partB hj hZu1Eq hnt2 hnp2 hpc2 h2_2 h3_2 h4_2 h5_2 h7_2 h10_2 h11_2 h27_2
      hstMid1 him2 hst2 hEmp2 hOth2 hev2 hfev2
  have hst4M' : readBioWords 2 sh4 0x09e0#32 392 = List.ofFn (stAt (j + 1)) :=
    hst4M.trans (congrArg List.ofFn (bmac16_stAt_step accumMode ws st hj))
  have hstAt6 : stAt (j + 1) ⟨6, by decide⟩ = 0x09e0#32 + 544#32 := by
    dsimp only [stAt]; unfold bmac16StAt; dsimp only; rw [dite_eq_right (by omega), c2StackSet_same]
  obtain ⟨c5, sh5, hExC, hnt5, hnp5, hpc5, hPres5, him5, hst5, hEmp5, hOth5, hev5, hfev5⟩ :=
    bmac16_loop_partC hj hnt4 hnp4 hpc4 h2_4 h10_4 hstAt6 him4 hst4M' hEmp4 hOth4 hev4 hfev4
  exact ⟨c5, sh5, ⟨hnt5, hnp5, hpc5,
    by rw [hPres5 .x2 (by decide) (by decide), h2_4],
    by rw [hPres5 .x3 (by decide) (by decide), h3_4],
    by rw [hPres5 .x4 (by decide) (by decide), h4_4],
    by rw [hPres5 .x5 (by decide) (by decide), h5_4],
    by rw [hPres5 .x7 (by decide) (by decide), h7_4],
    by rw [hPres5 .x10 (by decide) (by decide), h10_4,
        show 4 * (8 + (2 * j + 1 + 1)) = 4 * (8 + 2 * (j + 1)) by omega],
    by rw [hPres5 .x11 (by decide) (by decide), h11_4,
        show 4 * (136 + 2 * (2 * j + 1 + 1)) = 4 * (136 + 4 * (j + 1)) by omega],
    him5, hst5, hEmp5, hOth5, hev5, hfev5⟩,
    by simpa only [List.nil_append, List.append_nil, List.cons_append, List.append_assoc] using
      (hExA.trans hExB).trans hExC⟩

/-- **Full `.Lcmd_bmac` (`0x374 → 0x070`) in 16-bit Streaming Mode (`src : Fin 3`, 128 words):**
Streams 128 packed 16-bit words `ws` from `FIFO[src]` (strictly `≠ FIFO3`), runs `.Lbmac16_fast`
+ `.Lbmac_after`, preserves `FIFO3`, `eventBits`, `Core2ImemLoaded`, and all stack slots outside
`{1, 6} ∪ ACC`, with exact secret-independent PC trace `c2CmdBmac16Pcs`. -/
theorem core2_cmd_bmac16_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st : Fin 392 → BitVec 32} {arg : BitVec 32} {ws : List (BitVec 32)}
    (hws : ws.length = 128)
    (hsrcLt : ((arg >>> 2) &&& 7#32).toNat < 3)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0x374#32)
    (hx2 : c₀.regs.get .x2 = 0x09e0#32) (hx3 : c₀.regs.get .x3 = 3329#32)
    (hx12 : c₀.regs.get .x12 = arg)
    (hst4 : st ⟨4, by decide⟩ = 0x0758#32) (hst7 : st ⟨7, by decide⟩ = arg)
    (him : Core2ImemLoaded sh₀.imems)
    (hst : readBioWords 2 sh₀ 0x09e0#32 392 = List.ofFn st)
    (hempty : (sh₀.fifos.get ⟨((arg >>> 2) &&& 7#32).toNat, by omega⟩).entries = []) :
    let src : Fin 3 := ⟨((arg >>> 2) &&& 7#32).toNat, hsrcLt⟩
    let accumMode := ((((arg &&& 3#32) >>> 1) ^^^ (arg &&& 3#32)) &&& 1#32) != 0#32
    let reduceMode := (arg &&& 2#32) != 0#32
    let scaleMode := (arg &&& 32#32) != 0#32
    let bCoeffs : Nat → BitVec 32 := fun i =>
      if i % 2 = 0 then ((ws.getD (i / 2) 0#32).extractLsb' 0 16).zeroExtend 32
      else ((ws.getD (i / 2) 0#32).extractLsb' 16 16).zeroExtend 32
    let st' := swarCmdBmacStack accumMode reduceMode scaleMode bCoeffs st
    ∃ c₁ sh₁ ops,
      Core2StreamExec c₀ sh₀ c₁ sh₁ (ws.map fun w => (core2SrcFifoId src, w)) [] ops
        (c2CmdBmac16Pcs src accumMode reduceMode scaleMode) ∧
      c₁.trapped = false ∧ c₁.pendingWb = none ∧ c₁.pc = 0x070#32 ∧
      c₁.regs.get .x2 = 0x09e0#32 ∧ c₁.regs.get .x3 = 3329#32 ∧
      Core2ImemLoaded sh₁.imems ∧
      readBioWords 2 sh₁ 0x09e0#32 392 = List.ofFn st' ∧
      (sh₁.fifos.get (core2SrcFifoId src)).entries = [] ∧
      (∀ f' : FifoId, f' ≠ core2SrcFifoId src → sh₁.fifos.get f' = sh₀.fifos.get f') ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  intro src accumMode reduceMode scaleMode bCoeffs st'
  have hnot5 : (((arg >>> 2) &&& 7#32) == 5#32) = false := by
    have hne : ((arg >>> 2) &&& 7#32) ≠ 5#32 := fun h => by
      have h1 := congrArg BitVec.toNat h; rw [show (5#32 : BitVec 32).toNat = 5 from rfl] at h1
      omega
    simp [hne]
  have hsrcBv : ((arg >>> 2) &&& 7#32) = BitVec.ofNat 32 src.val := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]
    have hlt := src.isLt; exact (Nat.mod_eq_of_lt (by omega)).symm
  -- 1. Prologue `0x374 → 0x3ac` + setup `0x3ac..0x3b4 → 0x3b8`
  obtain ⟨rP, lkP, hPro, hProS, hProPcs, hP2, hP3, hP4, _, _, hP7, hP10, hP11, _⟩ :=
    c2_bmac_prologue_spec (regs := c₀.toScratchRegFile) (st := st) (csrs := {}) (arg := arg)
      (by rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide), hx2])
      (by rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide), hx3])
      (by rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide), hx12]) hst4
  simp only [hnot5, Bool.false_eq_true, ↓reduceIte] at hPro
  let st1 := c2StackSet (c2StackSet st ⟨1, by decide⟩ (if accumMode then 1#32 else 0#32))
    ⟨6, by decide⟩ (0x09e0#32 + 544#32)
  have hst1_4 : st1 ⟨4, by decide⟩ = 0x0758#32 := by
    dsimp only [st1]; rw [c2StackSet_ne _ (by decide), c2StackSet_ne _ (by decide), hst4]
  have f0 := c2_step_lw_stack (regs := rP) (st := st1) (csrs := {}) (idx := ⟨4, by decide⟩)
    (by decide) (c2_fd 0x3ac 4 ⟨.LW .x5 { base := .x2, offset := .int64 16 }⟩ (by decide +kernel))
    (by rw [hP2]; decide)
  rw [hst1_4] at f0; let rf1 := rP.set .x5 0x0758#32
  have f1 := c2_step_imm (d := ⟨rf1, mkCore2Mem st1, {}⟩) (rd := .x12) (v := 0x10000#32) (by decide)
    (c2_fd 0x3b0 2 ⟨.LUI .x12 (.int64 16)⟩ (by decide +kernel))
    (Or.inr (Or.inl ⟨16, rfl, by decide⟩))
  let rf2 := rf1.set .x12 0x10000#32
  have f2 := c2_step_imm (d := ⟨rf2, mkCore2Mem st1, {}⟩) (rd := .x12) (v := 0xffff#32) (by decide)
    (c2_fd 0x3b2 2 ⟨.ADDI .x12 .x12 (.int64 (-1))⟩ (by decide +kernel))
    (Or.inl ⟨.x12, -1, rfl, by dsimp only [rf2]; rw [RegFile.get_set_same _ (by decide)]; decide⟩)
  let rf3 := rf2.set .x12 0xffff#32
  have f3 := c2_step_lw_rodata (regs := rf3) (st := st1) (csrs := {}) (idx := ⟨0, by decide⟩)
    (by decide) (c2_fd 0x3b4 4 ⟨.LW .x5 { base := .x5, offset := .int64 0 }⟩ (by decide +kernel))
    (by dsimp only [rf3, rf2, rf1]; rw [RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]; decide)
  rw [core2Rodata_header_ok.1] at f3; let rf4 := rf3.set .x5 0x6ba8f301#32
  obtain ⟨cA, shA, hExA, hntA, hnpA, hpcA, hregA, _, _, himA, hstA, hfifA, hevA, hfevA⟩ :=
    c2Reach_to_coreIoExec (by decide) (by decide) (by decide) hnt hnp hpc him hst
      (hPro.trans (((f0.trans f1).trans f2).trans f3))
      (c2LeakSafe_append hProS (c2LeakSafe_check_events _ (by decide +kernel)))
  -- 2. 64-iteration `.Lbmac16_fast` loop (`0x3b8 → 0x3d8`)
  obtain ⟨cL, shL, ⟨hntL, hnpL, hpcL, h2L, h3L, _, _, _, _, _, himL, hstL, hEmpL, hOthL,
      hevL, hfevL⟩, hLoop⟩ :=
    core2StreamExec_loop (n := 64) (Inv := bmac16Inv src accumMode bCoeffs st sh₀)
      (c₀ := cA) (sh₀ := shA)
      ⟨hntA, hnpA, hpcA,
        by rw [hregA .x2 (by decide)]; dsimp only [rf4, rf3, rf2, rf1]
           rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
             RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hP2],
        by rw [hregA .x3 (by decide)]; dsimp only [rf4, rf3, rf2, rf1]
           rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
             RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hP3],
        by rw [hregA .x4 (by decide)]; dsimp only [rf4, rf3, rf2, rf1]
           rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
             RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hP4],
        by rw [hregA .x5 (by decide)]; exact RegFile.get_set_same _ (by decide) _,
        by rw [hregA .x7 (by decide)]; dsimp only [rf4, rf3, rf2, rf1]
           rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
             RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hP7, hsrcBv],
        by rw [hregA .x10 (by decide)]; dsimp only [rf4, rf3, rf2, rf1]
           rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
             RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hP10],
        by rw [hregA .x11 (by decide)]; dsimp only [rf4, rf3, rf2, rf1]
           rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
             RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hP11],
        himA,
        by rw [hstA]; congr 1; funext i; unfold bmac16StAt; rw [dite_eq_right (by omega)],
        by rw [hfifA]; exact hempty, fun f' _ => by rw [hfifA], hevA, hfevA⟩
      (fun j hj _ _ hInv => bmac16_loop_step hj hInv)
  simp only [↓reduceIte] at hpcL
  -- 3. Epilogue: `0x3d8: j .Lbmac_after` + `c2_bmac_after_spec` (`0x400 → 0x070`)
  have hstAtEq : bmac16StAt accumMode bCoeffs st 64 = swarBmacAccStack accumMode bCoeffs st := by
    funext i; unfold bmac16StAt swarBmacAccStack; dsimp only
    by_cases h1 : i.val = 1
    · simp only [h1, ↓reduceIte, show ¬ (136 ≤ 1) by decide, false_and, ↓reduceDIte]
      have hne6 : i ≠ ⟨6, by decide⟩ := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      have heq1 : i = ⟨1, by decide⟩ := Fin.ext h1
      rw [c2StackSet_ne _ hne6, heq1, c2StackSet_same]
    · by_cases h6 : i.val = 6
      · simp only [h6, show (6 : Nat) ≠ 1 by decide, ↓reduceIte, show ¬ (136 ≤ 6) by decide,
                                               false_and, ↓reduceDIte]
        have heq6 : i = ⟨6, by decide⟩ := Fin.ext h6
        rw [heq6, c2StackSet_same]
      · by_cases h136 : 136 ≤ i.val
        · have hlt := i.isLt
          simp only [h1, h6, h136, ↓reduceIte, ↓reduceDIte, show i.val < 136 + 4 * 64 by omega,
            and_self]
        · have hne1 : i ≠ ⟨1, by decide⟩ := fun h => h1 (congrArg Fin.val h)
          have hne6 : i ≠ ⟨6, by decide⟩ := fun h => h6 (congrArg Fin.val h)
          simp only [h1, h6, h136, false_and, ↓reduceIte, ↓reduceDIte, c2StackSet_ne _ hne6,
            c2StackSet_ne _ hne1]
  rw [hstAtEq] at hstL
  have hstAcc4 : swarBmacAccStack accumMode bCoeffs st ⟨4, by decide⟩ = 0x0758#32 := by
    unfold swarBmacAccStack; dsimp only
    simp only [show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 6 by decide,
      show ¬(136 ≤ 4) by decide, ↓reduceIte, ↓reduceDIte]; exact hst4
  have hstAcc7 : swarBmacAccStack accumMode bCoeffs st ⟨7, by decide⟩ = arg := by
    unfold swarBmacAccStack; dsimp only
    simp only [show (7 : Nat) ≠ 1 by decide, show (7 : Nat) ≠ 6 by decide,
      show ¬(136 ≤ 7) by decide, ↓reduceIte, ↓reduceDIte]; exact hst7
  have jAfter := c2_step_jal (d := ⟨cL.toScratchRegFile,
      mkCore2Mem (swarBmacAccStack accumMode bCoeffs st), {}⟩) (tgt := 0x400) (by decide)
    (by decide) (by decide) (c2_fd 0x3d8 4 ⟨.JAL .x0 (.int64 40)⟩ (by decide +kernel)) (by decide)
  rw [RegFile.set_x0] at jAfter
  obtain ⟨rEnd, hAfter, hEnd2, hEnd3⟩ := c2_bmac_after_spec (regs := cL.toScratchRegFile)
    (st := swarBmacAccStack accumMode bCoeffs st) (csrs := {}) (arg := arg)
    (by rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide), h2L])
    (by rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide), h3L]) hstAcc4 hstAcc7
  obtain ⟨cE, shE, hExE, hntE, hnpE, hpcE, hregE, _, _, himE, hstE, hfifE, hevE, hfevE⟩ :=
    c2Reach_to_coreIoExec (by decide) (by decide) (by decide) hntL hnpL hpcL himL hstL
      (jAfter.trans hAfter)
      (c2LeakSafe_append (c2LeakSafe_check_events _ (by decide +kernel))
        (c2BmacAfterLeak_safe reduceMode scaleMode))
  have hInEq : ((List.range 64).map fun j =>
      [(core2SrcFifoId src, ws.getD (2 * j) 0#32),
       (core2SrcFifoId src, ws.getD (2 * j + 1) 0#32)]).flatten =
      ws.map fun w => (core2SrcFifoId src, w) := by
    have hgo : ∀ m ≤ 64, ((List.range m).map fun j =>
        [(core2SrcFifoId src, ws.getD (2 * j) 0#32),
         (core2SrcFifoId src, ws.getD (2 * j + 1) 0#32)]).flatten =
        (ws.take (2 * m)).map fun w => (core2SrcFifoId src, w) := by
      intro m hm; induction m with
      | zero => simp
      | succ r ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
          List.flatten_singleton, ih (by omega)]
        apply List.ext_getElem (by simp [hws]; omega)
        intro idx h1 h2
        rw [List.length_append, List.length_map, List.length_take, hws] at h1
        rw [List.length_map, List.length_take, hws] at h2
        have hmin : min (2 * r) 128 = 2 * r := by omega
        by_cases hlt : idx < 2 * r
        · rw [List.getElem_append_left (by simp [hws]; omega), List.getElem_map,
            List.getElem_map, List.getElem_take, List.getElem_take]
        · rw [List.getElem_append_right (by simp [hws]; omega)]
          have hsub : idx - ((List.take (2 * r) ws).map fun w => (core2SrcFifoId src, w)).length =
              idx - 2 * r := by simp [hws, hmin]
          rw [List.getElem_map, List.getElem_take]
          by_cases h0 : idx = 2 * r
          · subst h0; simp only [Nat.sub_self, hsub, List.getElem_cons_zero]
            exact congrArg (fun v => (core2SrcFifoId src, v))
              (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl)
          · have h1' : idx = 2 * r + 1 := by omega
            subst h1'
            simp only [hsub, show 2 * r + 1 - 2 * r = 1 by omega, List.getElem_cons_succ,
              List.getElem_cons_zero]
            exact congrArg (fun v => (core2SrcFifoId src, v))
              (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl)
    rw [hgo 64 (Nat.le_refl _), List.take_of_length_le (by omega)]
  have hOutNil : ((List.range 64).map fun _ : Nat => ([] : List (BitVec 32))).flatten = [] := by
    decide
  have hTot := ((Core2StreamExec.coreBurst hExA core2SafeOps_nil).trans hLoop).trans
    (Core2StreamExec.coreBurst hExE core2SafeOps_nil)
  rw [hInEq, hOutNil] at hTot
  exact ⟨cE, shE, _,
    by simpa only [c2CmdBmac16Pcs, fetchPcsOfLeak_append, hProPcs, fetchPcsOfLeak, List.nil_append,
      List.append_nil, List.cons_append, List.append_assoc] using hTot,
    hntE, hnpE, hpcE,
    by rw [hregE .x2 (by decide), hEnd2], by rw [hregE .x3 (by decide), hEnd3],
    himE, hstE, by rw [hfifE]; exact hEmpL, fun f' hf' => by rw [hfifE]; exact hOthL f' hf',
    hevE.trans hevL, hfevE.trans hfevL⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
