/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2Bmac12Subr
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

private noncomputable def bmac12StAt (accumMode : Bool) (bCoeffs : Nat → BitVec 32)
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

private theorem bmac12_stAt_step (accumMode : Bool) (bCoeffs : Nat → BitVec 32)
    (st : Fin 392 → BitVec 32) {j : Nat} (hj : j < 64) :
    let stMid := swarBmacPairStack accumMode (2 * j) (by omega) (bmacZu (2 * j))
      (bCoeffs (2 * (2 * j))) (bCoeffs (2 * (2 * j) + 1)) (bmac12StAt accumMode bCoeffs st j)
    swarBmacPairStack accumMode (2 * j + 1) (by omega) (bmacZu (2 * j + 1))
      (bCoeffs (2 * (2 * j + 1))) (bCoeffs (2 * (2 * j + 1) + 1)) stMid =
      bmac12StAt accumMode bCoeffs st (j + 1) := by
  intro stMid
  funext i
  have hstAtOld : ∀ k : Fin 392, ¬(136 ≤ k.val ∧ k.val < 136 + 4 * j ∧ k.val < 392) →
      k.val ≠ 1 → k.val ≠ 6 → bmac12StAt accumMode bCoeffs st j k = st k := fun k hnot h1 h6 => by
    unfold bmac12StAt; rw [dite_eq_right (fun h => absurd h hnot)]
    rw [c2StackSet_ne _ (fun h => h6 (congrArg Fin.val h)),
      c2StackSet_ne _ (fun h => h1 (congrArg Fin.val h))]
  have ha1 : bmac12StAt accumMode bCoeffs st j ⟨8 + (2 * j), by omega⟩ =
      st ⟨8 + (2 * j), by omega⟩ :=
    hstAtOld _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  have ha2 : bmac12StAt accumMode bCoeffs st j ⟨8 + (2 * j + 1), by omega⟩ =
      st ⟨8 + (2 * j + 1), by omega⟩ :=
    hstAtOld _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  have hacc0 : bmac12StAt accumMode bCoeffs st j ⟨136 + 2 * (2 * j), by omega⟩ =
      st ⟨136 + 2 * (2 * j), by omega⟩ :=
    hstAtOld _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  have hacc1 : bmac12StAt accumMode bCoeffs st j ⟨136 + 2 * (2 * j) + 1, by omega⟩ =
      st ⟨136 + 2 * (2 * j) + 1, by omega⟩ :=
    hstAtOld _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  have hacc2 : bmac12StAt accumMode bCoeffs st j ⟨136 + 2 * (2 * j + 1), by omega⟩ =
      st ⟨136 + 2 * (2 * j + 1), by omega⟩ :=
    hstAtOld _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  have hacc3 : bmac12StAt accumMode bCoeffs st j ⟨136 + 2 * (2 * j + 1) + 1, by omega⟩ =
      st ⟨136 + 2 * (2 * j + 1) + 1, by omega⟩ :=
    hstAtOld _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  have hMidOld : ∀ k : Fin 392, k.val ≠ 136 + 4 * j → k.val ≠ 136 + 4 * j + 1 →
      stMid k = bmac12StAt accumMode bCoeffs st j k := fun k h0 h1 => by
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
    unfold bmac12StAt; dsimp only; rw [dite_eq_left (by omega)]
    simp only [show (136 + 2 * (2 * j + 1) + 1 - 136) / 2 = 2 * j + 1 by omega,
      show (136 + 2 * (2 * j + 1) + 1 - 136) % 2 = 1 by omega, show (1 : Nat) ≠ 0 by decide,
      ↓reduceIte]
  · rw [c2StackSet_ne _ hi3]
    by_cases hi2 : i = ⟨136 + 2 * (2 * j + 1), by omega⟩
    · subst hi2; rw [c2StackSet_same, hmA2, hmAcc2, hmAcc3]
      unfold bmac12StAt; dsimp only; rw [dite_eq_left (by omega)]
      simp only [show (136 + 2 * (2 * j + 1) - 136) / 2 = 2 * j + 1 by omega,
        show (136 + 2 * (2 * j + 1) - 136) % 2 = 0 by omega, ↓reduceIte]
    · rw [c2StackSet_ne _ hi2]
      dsimp only [stMid, swarBmacPairStack]
      by_cases hi1 : i = ⟨136 + 2 * (2 * j) + 1, by omega⟩
      · subst hi1; rw [c2StackSet_same, ha1, hacc0, hacc1]
        unfold bmac12StAt; dsimp only; rw [dite_eq_left (by omega)]
        simp only [show (136 + 2 * (2 * j) + 1 - 136) / 2 = 2 * j by omega,
          show (136 + 2 * (2 * j) + 1 - 136) % 2 = 1 by omega, show (1 : Nat) ≠ 0 by decide,
          ↓reduceIte]
      · rw [c2StackSet_ne _ hi1]
        by_cases hi0 : i = ⟨136 + 2 * (2 * j), by omega⟩
        · subst hi0; rw [c2StackSet_same, ha1, hacc0, hacc1]
          unfold bmac12StAt; dsimp only; rw [dite_eq_left (by omega)]
          simp only [show (136 + 2 * (2 * j) - 136) / 2 = 2 * j by omega,
            show (136 + 2 * (2 * j) - 136) % 2 = 0 by omega, ↓reduceIte]
        · rw [c2StackSet_ne _ hi0]
          have hne0 : i.val ≠ 136 + 4 * j := fun h => hi0 (Fin.ext (by dsimp only; omega))
          have hne1 : i.val ≠ 136 + 4 * j + 1 := fun h => hi1 (Fin.ext (by dsimp only; omega))
          have hne2 : i.val ≠ 136 + 4 * j + 2 := fun h => hi2 (Fin.ext (by dsimp only; omega))
          have hne3 : i.val ≠ 136 + 4 * j + 3 := fun h => hi3 (Fin.ext (by dsimp only; omega))
          unfold bmac12StAt
          by_cases hc : 136 ≤ i.val ∧ i.val < 136 + 4 * j ∧ i.val < 392
          · rw [dite_eq_left hc, dite_eq_left (by omega)]
          · rw [dite_eq_right (fun h => absurd h hc), dite_eq_right (by omega)]

/-- Exact secret-independent PC trace of `.Lcmd_bmac` in 12-bit streaming mode (`src = 5`). -/
noncomputable def c2CmdBmac12Pcs (accumMode reduceMode scaleMode : Bool) : List (BitVec 32) :=
  [0x374#32, 0x378#32, 0x37a#32, 0x37c#32, 0x380#32, 0x384#32, 0x388#32, 0x38c#32, 0x390#32,
   0x392#32, 0x394#32, 0x396#32, 0x398#32, 0x39a#32, 0x39c#32, 0x3a0#32, 0x3a4#32, 0x3a6#32,
   0x3a8#32] ++
  ((List.range 64).map fun j =>
    [0x3dc#32, 0x3e0#32, 0x3e4#32, 0x3e6#32, 0x3e8#32, 0x3ec#32, 0x488#32, 0x48c#32, 0x4a0#32] ++
    c2Rd12RegPcs (4 * j) ++ [0x4a4#32, 0x4a8#32] ++ c2Rd12RegPcs (4 * j + 1) ++ [0x4ac#32] ++
    fetchPcsOfLeak (c2BmacCoreLeak accumMode (2 * j) 0x3f0#32) ++
    [0x3f0#32, 0x3f4#32, 0x3f8#32, 0x488#32, 0x48c#32, 0x4a0#32] ++
    c2Rd12RegPcs (4 * j + 2) ++ [0x4a4#32, 0x4a8#32] ++ c2Rd12RegPcs (4 * j + 3) ++ [0x4ac#32] ++
    fetchPcsOfLeak (c2BmacCoreLeak accumMode (2 * j + 1) 0x3fa#32) ++
    [0x3fa#32, 0x3fc#32]).flatten ++
  fetchPcsOfLeak (c2BmacAfterLeak reduceMode scaleMode)

/-- **Full `.Lcmd_bmac` (`0x374 → 0x070`) in 12-bit Streaming Mode (`src = 5`, 96 words from
`FIFO2`):**
Streams 96 32-bit packed words (`256 × 12` bits) from `FIFO2` via `.Lrd12_reg` + `.Lbmac_loop`
+ `.Lbmac_after`, proving exact `Core2StreamExec` + secret-independent PC trace `c2CmdBmac12Pcs`. -/
theorem core2_cmd_bmac12_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st : Fin 392 → BitVec 32} {arg : BitVec 32} {ws : List (BitVec 32)}
    (hws : ws.length = 96) (hsrc5 : ((arg >>> 2) &&& 7#32) = 5#32)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0x374#32)
    (hx2 : c₀.regs.get .x2 = 0x09e0#32) (hx3 : c₀.regs.get .x3 = 3329#32)
    (hx12 : c₀.regs.get .x12 = arg)
    (hst4 : st ⟨4, by decide⟩ = 0x0758#32) (hst7 : st ⟨7, by decide⟩ = arg)
    (him : Core2ImemLoaded sh₀.imems)
    (hst : readBioWords 2 sh₀ 0x09e0#32 392 = List.ofFn st)
    (hempty : (sh₀.fifos.get ⟨2, by decide⟩).entries = []) :
    let accumMode := ((((arg &&& 3#32) >>> 1) ^^^ (arg &&& 3#32)) &&& 1#32) != 0#32
    let reduceMode := (arg &&& 2#32) != 0#32
    let scaleMode := (arg &&& 32#32) != 0#32
    let bCoeffs : Nat → BitVec 32 := fun i => BitVec.ofNat 32 (rawDecodeCoeff 12 ws i)
    let st' := swarCmdBmacStack accumMode reduceMode scaleMode bCoeffs st
    ∃ c₁ sh₁ ops,
      Core2StreamExec c₀ sh₀ c₁ sh₁ (ws.map fun w => (⟨2, by decide⟩, w)) [] ops
        (c2CmdBmac12Pcs accumMode reduceMode scaleMode) ∧
      c₁.trapped = false ∧ c₁.pendingWb = none ∧ c₁.pc = 0x070#32 ∧
      c₁.regs.get .x2 = 0x09e0#32 ∧ c₁.regs.get .x3 = 3329#32 ∧
      Core2ImemLoaded sh₁.imems ∧
      readBioWords 2 sh₁ 0x09e0#32 392 = List.ofFn st' ∧
      (sh₁.fifos.get ⟨2, by decide⟩).entries = [] ∧
      (∀ f' : FifoId, f' ≠ ⟨2, by decide⟩ → sh₁.fifos.get f' = sh₀.fifos.get f') ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  intro accumMode reduceMode scaleMode bCoeffs st'
  -- 1. Prologue `0x374 → 0x3dc`
  obtain ⟨rP, lkP, hPro, hProS, hProPcs, hP2, hP3, hP4, hP5, hP6, hP7, hP10, hP11, hP12⟩ :=
    c2_bmac_prologue_spec (regs := c₀.toScratchRegFile) (st := st) (csrs := {}) (arg := arg)
      (by rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide), hx2])
      (by rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide), hx3])
      (by rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide), hx12]) hst4
  simp only [hsrc5, beq_self_eq_true, ↓reduceIte] at hPro hP7
  let st1 := c2StackSet (c2StackSet st ⟨1, by decide⟩ (if accumMode then 1#32 else 0#32))
    ⟨6, by decide⟩ (0x09e0#32 + 544#32)
  obtain ⟨cA, shA, hExA, hntA, hnpA, hpcA, hregA, _, _, himA, hstA, hfifA, hevA, hfevA⟩ :=
    c2Reach_to_coreIoExec (by decide) (by decide) (by decide) hnt hnp hpc him hst hPro hProS
  -- 2. 64-iteration `.Lbmac_loop` (`0x3dc → 0x400`)
  let stAt := bmac12StAt accumMode bCoeffs st
  let inC : Nat → List (FifoId × BitVec 32) := fun c =>
    if bitReaderNeedsPop 12 c then [(⟨2, by decide⟩, ws.getD (bitReaderWords 12 c) 0#32)] else []
  let inJ : Nat → List (FifoId × BitVec 32) := fun j =>
    (inC (4 * j) ++ inC (4 * j + 1)) ++ (inC (4 * j + 2) ++ inC (4 * j + 3))
  let Inv : Nat → BioCoreState → BioSharedState → Prop := fun j c sh =>
    ∃ rem,
      c.trapped = false ∧ c.pendingWb = none ∧
      c.pc = (if j = 64 then 0x400#32 else 0x3dc#32) ∧
      c.regs.get .x2 = 0x09e0#32 ∧ c.regs.get .x3 = 3329#32 ∧
      c.regs.get .x4 = 0x0758#32 + BitVec.ofNat 32 (2 * (116 + j)) ∧
      c.regs.get .x5 = rem ∧
      c.regs.get .x6 = BitVec.ofNat 32 (bitReaderNbits 12 (4 * j)) ∧
      c.regs.get .x7 = 5#32 ∧
      c.regs.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (8 + 2 * j)) ∧
      c.regs.get .x11 = 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + 4 * j)) ∧
      c.regs.get .x12 = 0xfff#32 ∧
      BitReaderInv 12 ws (4 * j) rem ∧
      Core2ImemLoaded sh.imems ∧
      readBioWords 2 sh 0x09e0#32 392 = List.ofFn (stAt j) ∧
      (sh.fifos.get ⟨2, by decide⟩).entries = [] ∧
      (∀ f' : FifoId, f' ≠ ⟨2, by decide⟩ → sh.fifos.get f' = sh₀.fifos.get f') ∧
      sh.eventBits = sh₀.eventBits ∧ sh.fifoEvents = sh₀.fifoEvents
  let pcsJ : Nat → List (BitVec 32) := fun j =>
    [0x3dc#32, 0x3e0#32, 0x3e4#32, 0x3e6#32, 0x3e8#32, 0x3ec#32, 0x488#32, 0x48c#32, 0x4a0#32] ++
    c2Rd12RegPcs (4 * j) ++ [0x4a4#32, 0x4a8#32] ++ c2Rd12RegPcs (4 * j + 1) ++ [0x4ac#32] ++
    fetchPcsOfLeak (c2BmacCoreLeak accumMode (2 * j) 0x3f0#32) ++
    [0x3f0#32, 0x3f4#32, 0x3f8#32, 0x488#32, 0x48c#32, 0x4a0#32] ++
    c2Rd12RegPcs (4 * j + 2) ++ [0x4a4#32, 0x4a8#32] ++ c2Rd12RegPcs (4 * j + 3) ++ [0x4ac#32] ++
    fetchPcsOfLeak (c2BmacCoreLeak accumMode (2 * j + 1) 0x3fa#32) ++
    [0x3fa#32, 0x3fc#32]
  have hStep : ∀ j < 64, ∀ c sh, Inv j c sh →
      ∃ c' sh' opsJ, Inv (j + 1) c' sh' ∧
        Core2StreamExec c sh c' sh' (inJ j) [] opsJ (pcsJ j) := by
    intro j hj c sh ⟨rem, hntJ, hnpJ, hpcJ, h2J, h3J, h4J, h5J, h6J, h7J, h10J, h11J, h12J,
      hbrJ, himJ, hstJ, hEmpJ, hOthJ, hevJ, hfevJ⟩
    simp only [show j ≠ 64 by omega, ↓reduceIte] at hpcJ
    let zu0 := bmacZu (2 * j)
    let zu1 := bmacZu (2 * j + 1)
    have hZ16 : (c2RodataGet16 ⟨116 + j, by omega⟩).zeroExtend 32 =
        BitVec.ofNat 32 (core2ZetaU16 (64 + j)) := by
      have h1 := c2RodataGet16_zeta ⟨64 + j, by omega⟩
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        show (⟨116 + j, by omega⟩ : Fin 180) = ⟨52 + (64 + j),
                             by omega⟩ from Fin.ext (by change 116 + j = 52 + (64 + j); omega), h1]
    have hZu0Eq : BitVec.ofNat 32 (core2ZetaU16 (64 + j)) * 0x6ba8f301#32 = zu0 := by
      dsimp only [zu0]; unfold bmacZu
      rw [show (2 * j) / 2 = j by omega, show (2 * j) % 2 = 0 by omega]
      simp only [↓reduceIte]
    have hZu1Eq : (0#32 - zu0) + 1#32 = zu1 := by
      dsimp only [zu1, zu0]; unfold bmacZu
      rw [show (2 * j) / 2 = j by omega, show (2 * j) % 2 = 0 by omega,
        show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega]
      simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide]
    have hstAt4 : stAt j ⟨4, by decide⟩ = 0x0758#32 := by
      dsimp only [stAt]; unfold bmac12StAt; dsimp only; rw [dite_eq_right (by omega),
        c2StackSet_ne _ (by decide), c2StackSet_ne _ (by decide)]; exact hst4
    have hstAt1 : stAt j ⟨1, by decide⟩ = if accumMode then 1#32 else 0#32 := by
      dsimp only [stAt]; unfold bmac12StAt; dsimp only; rw [dite_eq_right (by omega),
        c2StackSet_ne _ (by decide), c2StackSet_same]
    -- Part A: `0x3dc..0x3ec → 0x488`
    have a0 := c2_step_lhu_rodata (regs := c.toScratchRegFile) (st := stAt j) (csrs := {})
      (h := ⟨116 + j, by omega⟩) (by decide)
      (c2_fd 0x3dc 4 ⟨.LHU .x27 { base := .x4, offset := .int64 0 }⟩ (by decide +kernel))
      (by rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide), h4J]; wnf_omega)
    rw [hZ16] at a0; let ra1 := c.toScratchRegFile.set .x27 (BitVec.ofNat 32 (core2ZetaU16 (64 +
      j)))
    have a1 := c2_step_imm (d := ⟨ra1, mkCore2Mem (stAt j), {}⟩) (rd := .x4)
      (v := 0x0758#32 + BitVec.ofNat 32 (2 * (116 + (j + 1)))) (by decide)
      (c2_fd 0x3e0 4 ⟨.ADDI .x4 .x4 (.int64 2)⟩ (by decide +kernel))
      (Or.inl ⟨.x4, 2, rfl, by
        dsimp only [ra1]; rw [RegFile.get_set_of_ne _ (by decide),
          BioCoreState.toScratchRegFile_get_lt16 _ (by decide), h4J]; wnf_omega⟩)
    let ra2 := ra1.set .x4 (0x0758#32 + BitVec.ofNat 32 (2 * (116 + (j + 1))))
    have a2 := c2_step_lw_stack (regs := ra2) (st := stAt j) (csrs := {}) (idx := ⟨4, by decide⟩)
      (by decide) (c2_fd 0x3e4 2 ⟨.LW .x14
        { base := .x2, offset := .int64 16 }⟩ (by decide +kernel))
      (by dsimp only [ra2, ra1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
        h2J]; decide)
    rw [hstAt4] at a2; let ra3 := ra2.set .x14 0x0758#32
    have a3 := c2_step_lw_rodata (regs := ra3) (st := stAt j) (csrs := {}) (idx := ⟨0, by decide⟩)
      (by decide) (c2_fd 0x3e6 2 ⟨.LW .x14
        { base := .x14, offset := .int64 0 }⟩ (by decide +kernel))
      (by dsimp only [ra3]; rw [RegFile.get_set_same _ (by decide)]; decide)
    rw [core2Rodata_header_ok.1] at a3; let ra4 := ra3.set .x14 0x6ba8f301#32
    have a4 := c2_step_alu3 (d := ⟨ra4, mkCore2Mem (stAt j), {}⟩) (rd := .x27) (v := zu0)
      (by decide) (c2_fd 0x3e8 4 ⟨.MUL .x27 .x27 .x14⟩ (by decide +kernel))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x27, .x14, rfl, by
        dsimp only [ra4, ra3, ra2, ra1]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide), RegFile.get_set_same _ (by decide), hZu0Eq]⟩)))))))))
    let ra5 := ra4.set .x27 zu0
    have a5 := c2_step_jal (d := ⟨ra5, mkCore2Mem (stAt j), {}⟩) (tgt := 0x488) (by decide)
      (by decide) (by decide) (c2_fd 0x3ec 4 ⟨.JAL .x1 (.int64 156)⟩ (by decide +kernel))
            (by decide)
    let ra6 := ra5.set .x1 0x3f0#32
    obtain ⟨c1, sh1, hEx1, hnt1, hnp1, hpc1, hreg1, _, h27_1, him1, hst1, hfif1, hev1, hfev1⟩ :=
      c2Reach_to_coreIoExec (by decide) (by decide) (by decide) hntJ hnpJ hpcJ himJ hstJ
        (a0.trans ((((a1.trans a2).trans a3).trans a4).trans a5))
        (c2LeakSafe_append (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
          (c2LeakSafe_cons trivial c2LeakSafe_nil)) (c2LeakSafe_check_events _ (by decide +kernel)))
    have hra6Pres : ∀ r : Reg, r.toNat < 16 → r ≠ .x1 → r ≠ .x4 → r ≠ .x14 →
        c1.regs.get r = c.regs.get r := by
      intro r hlt h1 h4 h14; rw [hreg1 r hlt]; dsimp only [ra6, ra5, ra4, ra3, ra2, ra1]
      rw [RegFile.get_set_of_ne _ h1.symm, RegFile.get_set_of_ne _ (by intro h; subst h
                                                                       exact absurd hlt
                                                                         (by decide)),
        RegFile.get_set_of_ne _ h14.symm, RegFile.get_set_of_ne _ h14.symm,
        RegFile.get_set_of_ne _ h4.symm, RegFile.get_set_of_ne _ (by intro h; subst h
                                                                     exact absurd hlt (by decide)),
        BioCoreState.toScratchRegFile_get_lt16 _ hlt]
    -- Part B: pair `2 * j` via `h1p` (`0x488 → 0x3f0`)
    obtain ⟨c2, sh2, rem1, ops1, hEx2, hnt2, hnp2, hpc2, h2_2, h3_2, h4_2, h5_2, h6_2, h7_2,
        h10_2, h11_2, h12_2, h27_2, hbr2, him2, hst2, hEmp2, hOth2, hev2, hfev2⟩ :=
      core2_bmac12_pair_exec hws (c := c1) (sh := sh1) (stP := stAt j) (p := 2 * j) (ra :=
        0x3f0) (by omega)
        (by decide) (by decide) (zu := zu0) (rem := rem) hnt1 hnp1 hpc1
        (by rw [hreg1 .x1 (by decide)]; exact RegFile.get_set_same _ (by decide) _)
        (by rw [hra6Pres .x2 (by decide) (by decide) (by decide) (by decide), h2J])
        (by rw [hra6Pres .x3 (by decide) (by decide) (by decide) (by decide), h3J])
        (by rw [hra6Pres .x5 (by decide) (by decide) (by decide) (by decide), h5J])
        (by rw [hra6Pres .x6 (by decide) (by decide) (by decide) (by decide), h6J]; congr 2; omega)
        (by rw [hra6Pres .x7 (by decide) (by decide) (by decide) (by decide), h7J])
        (by rw [hra6Pres .x10 (by decide) (by decide) (by decide) (by decide), h10J])
        (by rw [hra6Pres .x11 (by decide) (by decide) (by decide) (by decide), h11J]; congr 2
            omega)
        (by rw [hra6Pres .x12 (by decide) (by decide) (by decide) (by decide), h12J])
        (by rw [h27_1]; dsimp only [ra6, ra5]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide)])
        (by rwa [show 2 * (2 * j) = 4 * j by omega]) hstAt1 him1 hst1 (by rw [hfif1]; exact hEmpJ)
    let stMid := swarBmacPairStack accumMode (2 * j) (by omega) zu0
      (bCoeffs (2 * (2 * j))) (bCoeffs (2 * (2 * j) + 1)) (stAt j)
    -- Part C: `0x3f0..0x3f8 → 0x488`
    have b0 := c2_step_alu3 (d := ⟨c2.toScratchRegFile, mkCore2Mem stMid, {}⟩) (rd := .x27)
      (v := 0#32 - zu0) (by decide) (c2_fd 0x3f0 4 ⟨.SUB .x27 .x0 .x27⟩ (by decide +kernel))
      (Or.inr (Or.inl ⟨.x0, .x27, rfl, by
        rw [RegFile.get_x0, BioCoreState.toScratchRegFile_get_x27, h27_2]⟩))
    let rb1 := c2.toScratchRegFile.set .x27 (0#32 - zu0)
    have b1 := c2_step_imm (d := ⟨rb1, mkCore2Mem stMid, {}⟩) (rd := .x27) (v := zu1) (by decide)
      (c2_fd 0x3f4 4 ⟨.ADDI .x27 .x27 (.int64 1)⟩ (by decide +kernel))
      (Or.inl ⟨.x27, 1, rfl, by
        dsimp only [rb1]; rw [RegFile.get_set_same _ (by decide)]
        rw [show BitVec.setWidth 32 (Int64.toBitVec 1) = 1#32 by decide]; exact hZu1Eq.symm⟩)
    let rb2 := rb1.set .x27 zu1
    have b2 := c2_step_jal (d := ⟨rb2, mkCore2Mem stMid, {}⟩) (tgt := 0x488) (by decide)
      (by decide) (by decide) (c2_fd 0x3f8 2 ⟨.JAL .x1 (.int64 144)⟩ (by decide +kernel))
            (by decide)
    let rb3 := rb2.set .x1 0x3fa#32
    obtain ⟨c3, sh3, hEx3, hnt3, hnp3, hpc3, hreg3, _, h27_3, him3, hst3, hfif3, hev3, hfev3⟩ :=
      c2Reach_to_coreIoExec (by decide) (by decide) (by decide) hnt2 hnp2 hpc2 him2 hst2
        ((b0.trans b1).trans b2) (c2LeakSafe_check_events _ (by decide +kernel))
    have hrb3Pres : ∀ r : Reg, r.toNat < 16 → r ≠ .x1 → c3.regs.get r = c2.regs.get r := by
      intro r hlt h1; rw [hreg3 r hlt]; dsimp only [rb3, rb2, rb1]
      rw [RegFile.get_set_of_ne _ h1.symm, RegFile.get_set_of_ne _ (by intro h; subst h
                                                                       exact absurd hlt
                                                                         (by decide)),
        RegFile.get_set_of_ne _ (by intro h; subst h; exact absurd hlt (by decide)),
        BioCoreState.toScratchRegFile_get_lt16 _ hlt]
    -- Part D: pair `2 * j + 1` via `h1p` (`0x488 → 0x3fa`)
    have hstMid1 : stMid ⟨1, by decide⟩ = if accumMode then 1#32 else 0#32 := by
      dsimp only [stMid, swarBmacPairStack]
      rw [c2StackSet_ne _ (by intro h; have := congrArg Fin.val h; dsimp only at this; omega),
        c2StackSet_ne _ (by intro h; have := congrArg Fin.val h; dsimp only at this; omega), hstAt1]
    obtain ⟨c4, sh4, rem2, ops2, hEx4, hnt4, hnp4, hpc4, h2_4, h3_4, h4_4, h5_4, h6_4, h7_4,
        h10_4, h11_4, h12_4, _, hbr4, him4, hst4M, hEmp4, hOth4, hev4, hfev4⟩ :=
      core2_bmac12_pair_exec hws (c := c3) (sh := sh3) (stP := stMid) (p := 2 * j + 1) (ra :=
        0x3fa) (by omega)
        (by decide) (by decide) (zu := zu1) (rem := rem1) hnt3 hnp3 hpc3
        (by rw [hreg3 .x1 (by decide)]; exact RegFile.get_set_same _ (by decide) _)
        (by rw [hrb3Pres .x2 (by decide) (by decide), h2_2])
        (by rw [hrb3Pres .x3 (by decide) (by decide), h3_2])
        (by rw [hrb3Pres .x5 (by decide) (by decide), h5_2])
        (by rw [hrb3Pres .x6 (by decide) (by decide), h6_2])
        (by rw [hrb3Pres .x7 (by decide) (by decide), h7_2])
        (by rw [hrb3Pres .x10 (by decide) (by decide), h10_2])
        (by rw [hrb3Pres .x11 (by decide) (by decide), h11_2])
        (by rw [hrb3Pres .x12 (by decide) (by decide), h12_2])
        (by rw [h27_3]; dsimp only [rb3, rb2]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide)])
        hbr2 hstMid1 him3 hst3 (by rw [hfif3]; exact hEmp2)
    have hst4M' : readBioWords 2 sh4 0x09e0#32 392 = List.ofFn (stAt (j + 1)) :=
      hst4M.trans (congrArg List.ofFn (bmac12_stAt_step accumMode bCoeffs st hj))
    -- Part E: `0x3fa..0x3fc → 0x3dc / 0x400`
    have hstAt6 : stAt (j + 1) ⟨6, by decide⟩ = 0x09e0#32 + 544#32 := by
      dsimp only [stAt]; unfold bmac12StAt; dsimp only; rw [dite_eq_right
        (by omega), c2StackSet_same]
    have e0 := c2_step_lw_stack (regs := c4.toScratchRegFile) (st := stAt (j + 1)) (csrs := {})
      (idx := ⟨6, by decide⟩) (by decide)
      (c2_fd 0x3fa 2 ⟨.LW .x14 { base := .x2, offset := .int64 24 }⟩ (by decide +kernel))
      (by rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide), h2_4]; decide)
    rw [hstAt6] at e0; let re1 := c4.toScratchRegFile.set .x14 (0x09e0#32 + 544#32)
    have hbne : (re1.get .x10 != re1.get .x14) = decide (j + 1 ≠ 64) := by
      dsimp only [re1]; rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
        BioCoreState.toScratchRegFile_get_lt16 _ (by decide), h10_4]
      by_cases he : j + 1 = 64
      · have h544 : 4 * (8 + (2 * j + 1 + 1)) = 544 := by omega
        rw [h544]; simp only [he, bne_self_eq_false, ne_eq, not_true_eq_false, decide_false]
      · have hne : 0x09e0#32 + BitVec.ofNat 32 (4 * (8 + (2 * j + 1 + 1))) ≠ 0x09e0#32 + 544#32 :=
          by
          intro h; have h1 := congrArg BitVec.toNat h
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
        simp only [hne, he, bne_iff_ne, ne_eq, not_false_eq_true, decide_true]
    have e1 := c2_step_branch (d := ⟨re1, mkCore2Mem (stAt (j + 1)), {}⟩) (tgt := 0x3dc)
      (taken := decide (j + 1 ≠ 64)) (by decide) (by decide) (by decide)
      (c2_fd 0x3fc 4 ⟨.BNE .x10 .x14 (.int64 (-32))⟩ (by decide +kernel))
      (Or.inr (Or.inl ⟨.x10, .x14, rfl, hbne⟩)) (by decide)
    have hPcE : (if decide (j + 1 ≠ 64) = true then 0x3dc else 0x3fc + 4) =
        if j + 1 = 64 then 0x400 else 0x3dc := by by_cases h : j + 1 = 64 <;> simp [h]
    rw [hPcE] at e1
    obtain ⟨c5, sh5, hEx5, hnt5, hnp5, hpc5, hreg5, _, _, him5, hst5, hfif5, hev5, hfev5⟩ :=
      c2Reach_to_coreIoExec (by decide) (by decide) (by by_cases h : j + 1 = 64 <;> simp [h])
        hnt4 hnp4 hpc4 him4 hst4M' (e0.trans e1)
        (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
          (c2LeakSafe_cons trivial
            (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
              (c2LeakSafe_cons trivial c2LeakSafe_nil))))
    have hpc5' : c5.pc = if j + 1 = 64 then 0x400#32 else 0x3dc#32 := by
      rw [hpc5]; by_cases h : j + 1 = 64 <;> simp [h]
    have hPres5 : ∀ r : Reg, r.toNat < 16 → r ≠ .x14 → c5.regs.get r = c4.regs.get r := by
      intro r hlt h14; rw [hreg5 r hlt]; dsimp only [re1]
      rw [RegFile.get_set_of_ne _ h14.symm, BioCoreState.toScratchRegFile_get_lt16 _ hlt]
    have h4j4 : 2 * (2 * j + 1 + 1) = 4 * (j + 1) := by omega
    have hExec := ((((Core2StreamExec.coreBurst hEx1 core2SafeOps_nil).trans hEx2).trans
      (Core2StreamExec.coreBurst hEx3 core2SafeOps_nil)).trans hEx4).trans
      (Core2StreamExec.coreBurst hEx5 core2SafeOps_nil)
    have h40 : 2 * (2 * j) = 4 * j := by omega
    have h41 : 2 * (2 * j) + 1 = 4 * j + 1 := by omega
    have h42 : 2 * (2 * j + 1) = 4 * j + 2 := by omega
    have h43 : 2 * (2 * j + 1) + 1 = 4 * j + 3 := by omega
    exact ⟨c5, sh5, _, ⟨rem2, hnt5, hnp5, hpc5',
      by rw [hPres5 .x2 (by decide) (by decide), h2_4],
      by rw [hPres5 .x3 (by decide) (by decide), h3_4],
      by rw [hPres5 .x4 (by decide) (by decide), h4_4, hrb3Pres .x4 (by decide) (by decide), h4_2,
          hreg1 .x4 (by decide)]; dsimp only [ra6, ra5, ra4, ra3, ra2]
         rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
           RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
           RegFile.get_set_same _ (by decide)],
      by rw [hPres5 .x5 (by decide) (by decide), h5_4],
      by rw [hPres5 .x6 (by decide) (by decide), h6_4, h4j4],
      by rw [hPres5 .x7 (by decide) (by decide), h7_4],
      by rw [hPres5 .x10 (by decide) (by decide), h10_4,
           show 4 * (8 + (2 * j + 1 + 1)) = 4 * (8 + 2 * (j + 1)) by omega],
      by rw [hPres5 .x11 (by decide) (by decide), h11_4,
           show 4 * (136 + 2 * (2 * j + 1 + 1)) = 4 * (136 + 4 * (j + 1)) by omega],
      by rw [hPres5 .x12 (by decide) (by decide), h12_4],
      by rwa [h4j4] at hbr4, him5, hst5, by rw [hfif5]; exact hEmp4,
      fun f' hf' => by rw [hfif5, hOth4 f' hf', hfif3, hOth2 f' hf', hfif1, hOthJ f' hf'],
      hev5.trans (hev4.trans (hev3.trans (hev2.trans (hev1.trans hevJ)))),
      hfev5.trans (hfev4.trans (hfev3.trans (hfev2.trans (hfev1.trans hfevJ))))⟩,
      by simpa only [inJ, inC, pcsJ, h40, h41, h42, h43, fetchPcsOfLeak_append, fetchPcsOfLeak,
        List.nil_append, List.append_nil, List.cons_append, List.append_assoc] using hExec⟩
  -- Run 64-iteration loop by induction (allowing existential `opsJ`)
  have hLoopAll : ∀ m ≤ 64, ∃ cM shM opsM, Inv m cM shM ∧
      Core2StreamExec cA shA cM shM ((List.range m).map inJ).flatten [] opsM
        ((List.range m).map pcsJ).flatten := by
    intro m hm; induction m with
    | zero =>
      refine ⟨cA, shA, [], ⟨0#32, hntA, hnpA, hpcA,
        by rw [hregA .x2 (by decide), hP2], by rw [hregA .x3 (by decide), hP3],
        by rw [hregA .x4 (by decide), hP4], by rw [hregA .x5 (by decide), hP5],
        by rw [hregA .x6 (by decide), hP6, bitReaderNbits_zero],
        by rw [hregA .x7 (by decide), hP7],
        by rw [hregA .x10 (by decide), hP10], by rw [hregA .x11 (by decide), hP11],
        by rw [hregA .x12 (by decide), hP12], bitReaderInv_zero 12 ws,
        himA, by rw [hstA]; congr 1; funext i; dsimp only [stAt]; unfold bmac12StAt
                 rw [dite_eq_right (by omega)],
        by rw [hfifA, hempty], fun f' _ => by rw [hfifA], hevA, hfevA⟩,
        Core2StreamExec.refl cA shA⟩
    | succ r ih =>
      obtain ⟨cM, shM, opsM, hInvM, hRunM⟩ := ih (by omega)
      obtain ⟨c', sh', opsR, hInv', hStepR⟩ := hStep r (by omega) cM shM hInvM
      refine ⟨c', sh', opsM ++ opsR, hInv', ?_⟩
      simpa only [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton, List.nil_append] using hRunM.trans hStepR
  obtain ⟨cL, shL, opsL, ⟨_, hntL, hnpL, hpcL, h2L, h3L, _, _, _, _, _, _, _, _, himL, hstL,
      hEmpL, hOthL, hevL, hfevL⟩, hLoop⟩ := hLoopAll 64 (Nat.le_refl _)
  simp only [↓reduceIte] at hpcL
  -- 3. Epilogue `.Lbmac_after` (`0x400 → 0x070`)
  have hstAtEq : stAt 64 = swarBmacAccStack accumMode bCoeffs st := by
    funext i; dsimp only [stAt]; unfold bmac12StAt swarBmacAccStack; dsimp only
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
  obtain ⟨rEnd, hAfter, hEnd2, hEnd3⟩ := c2_bmac_after_spec (regs := cL.toScratchRegFile)
    (st := swarBmacAccStack accumMode bCoeffs st) (csrs := {}) (arg := arg)
    (by rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide), h2L])
    (by rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide), h3L]) hstAcc4 hstAcc7
  obtain ⟨cE, shE, hExE, hntE, hnpE, hpcE, hregE, _, _, himE, hstE, hfifE, hevE, hfevE⟩ :=
    c2Reach_to_coreIoExec (by decide) (by decide) (by decide) hntL hnpL hpcL himL hstL
      hAfter (c2BmacAfterLeak_safe reduceMode scaleMode)
  -- Show `((List.range 64).map inJ).flatten = ws.map (⟨2, _⟩, ·)`
  have hInEq : ((List.range 64).map inJ).flatten = ws.map fun w => (⟨2, by decide⟩, w) := by
    have hgo : ∀ m ≤ 256, ((List.range m).map inC).flatten =
        (ws.take (bitReaderWords 12 m)).map fun w => (⟨2, by decide⟩, w) := by
      intro m hm; induction m with
      | zero => simp [bitReaderWords_zero]
      | succ r ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
          List.flatten_singleton, ih (by omega), bitReaderWords_succ 12 r (by decide) (by decide)]
        have hlt96 : bitReaderWords 12 r < 96 ∨ bitReaderNeedsPop 12 r = false := by
          unfold bitReaderNeedsPop bitReaderNbits
          by_cases h : 32 * bitReaderWords 12 r - 12 * r < 12
          · left; omega
          · right; simp [h]
        dsimp only [inC]
        cases hP : bitReaderNeedsPop 12 r
        · simp
        · simp only [↓reduceIte]
          have hlt : bitReaderWords 12 r < 96 := by
            rcases hlt96 with h | h; exact h; rw [hP] at h; cases h
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega : bitReaderWords 12 r <
                                                                ws.length),
            Option.toList_some, List.map_append, List.map_singleton]
          congr 1; simp [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : bitReaderWords 12 r < ws.length)]
    have h4 : ∀ n, ((List.range n).map inJ).flatten = ((List.range (4 * n)).map inC).flatten := by
      intro n; induction n with
      | zero => rfl
      | succ r ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
          List.flatten_singleton, ih, show 4 * (r + 1) = 4 * r + 1 + 1 + 1 + 1 by omega]
        simp only [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
          List.flatten_singleton, inJ, List.append_assoc]
    rw [h4 64, hgo 256 (Nat.le_refl _), bitReaderWords_256 12, List.take_of_length_le (by omega)]
  have hTot := ((Core2StreamExec.coreBurst hExA core2SafeOps_nil).trans hLoop).trans
    (Core2StreamExec.coreBurst hExE core2SafeOps_nil)
  rw [hInEq] at hTot
  exact ⟨cE, shE, _,
    by simpa only [c2CmdBmac12Pcs, pcsJ, fetchPcsOfLeak_append, hProPcs, fetchPcsOfLeak,
      List.nil_append, List.append_nil, List.cons_append, List.append_assoc] using hTot,
    hntE, hnpE, hpcE,
    by rw [hregE .x2 (by decide), hEnd2], by rw [hregE .x3 (by decide), hEnd3],
    himE, hstE, by rw [hfifE]; exact hEmpL, fun f' hf' => by rw [hfifE]; exact hOthL f' hf',
    hevE.trans hevL, hfevE.trans hfevL⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
