/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB.PhaseADriver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB.PhaseBMac
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Full-Binary Driver Proof for `p256_1core_phase_b_ecdsa` (`P256.PhaseB.Driver`)

Chains `_start` (`0x0000`) through `main` (`0x0d4c`) -> 600-step SafeGCD (`PhaseADriver`) ->
`mul_inv2_88_n` (`PhaseBArith`) -> FIFO pop of `(r, d, z)` -> `2× fe_mac_mod_n` (`PhaseBMac`) ->
30-bit cycle delta -> FIFO push of `s` & cycles -> halt trap (`0x0eca`).

Exports `phaseB_full_exec` with **ZERO Kraken types** in its theorem statement: pure `PhaseBExec`
(`CoreIoExec` + intermediate `PhaseBImemLoaded` + `StepPrecondStream`) matching
`Math.ecdsaP256PhaseBSpec` with exact secret-independent PC trace `phaseBTotalPcs`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Secret-Independent Full PC Trace Definitions -/

/-- Pre-`startCyc` PCs: `_start` (`0x0000..0x0008`), `main` prologue (`0x0d4c..0x0d6e`). -/
def phaseBPreStartClkPcs : List (BitVec 32) :=
  [0x0000#32, 0x0004#32, 0x0d4c#32, 0x0d4e#32, 0x0d52#32, 0x0d56#32, 0x0d58#32] ++
  (List.replicate 8
    [0x0d5a#32, 0x0d5c#32, 0x0d5e#32, 0x0d60#32, 0x0d62#32, 0x0d64#32, 0x0d66#32,
     0x0d68#32]).flatten ++
  [0x0d6a#32, 0x0d6c#32]

/-- Phase-B compute PCs between `startCyc` (`0x0d6e`) and `endCyc` (`0x0eae`). -/
noncomputable def phaseBMidBodyPcs : List (BitVec 32) :=
  fetchPcsOfLeak phaseADriverLeak ++
  mulInv288Pcs ++
  [0x0e82#32, 0x0e84#32, 0x0e86#32] ++
  (List.replicate 8
    [0x0e88#32, 0x0e8a#32, 0x0e8c#32, 0x0e8e#32, 0x0e90#32, 0x0e92#32, 0x0e94#32,
     0x0e96#32, 0x0e98#32]).flatten ++
  [0x0e9a#32, 0x0e9c#32, 0x0e9e#32, 0x0ea0#32, 0x0ea2#32] ++
  feMacModNPcs true ++
  [0x0ea4#32, 0x0ea6#32, 0x0ea8#32, 0x0eaa#32, 0x0eac#32] ++
  feMacModNPcs false

/-- Epilogue PCs after `endCyc` (`0x0eae`) up to (not including) the halt trap at `0x0eca`. -/
def phaseBPostEndClkPcs : List (BitVec 32) :=
  [0x0eb0#32, 0x0eb2#32, 0x0eb4#32, 0x0eb6#32, 0x0eb8#32, 0x0eba#32] ++
  (List.replicate 8 [0x0ebc#32, 0x0ebe#32, 0x0ec0#32, 0x0ec2#32, 0x0ec4#32]).flatten ++
  [0x0ec6#32, 0x0ec8#32]

/-- Complete secret-independent PC trace of `p256_1core_phase_b_ecdsa` from `0x0000` to `0x0eca`. -/
noncomputable def phaseBTotalPcs : List (BitVec 32) :=
  phaseBPreStartClkPcs ++ [0x0d6e#32] ++ phaseBMidBodyPcs ++ [0x0eae#32] ++
  phaseBPostEndClkPcs ++ [0x0eca#32]

/-- Exact clock-sample index of `c.mv a3, x31` (`0x0d6e`) reading the start cycle counter. -/
def phaseBStartClkIdx : Nat := phaseBPreStartClkPcs.length

/-- Exact clock-sample index of `c.mv a3, x31` (`0x0eae`) reading the end cycle counter. -/
noncomputable def phaseBEndClkIdx : Nat := phaseBPreStartClkPcs.length + 1 + phaseBMidBodyPcs.length

/-! ## 2. Frame Splitting & Arithmetic Helpers -/

private theorem bv32_addr_step4_drv (base : BitVec 32) (j : Nat) :
    base + BitVec.ofNat 32 (4 * j) + (4 : Int64).toBitVec.setWidth 32 =
      base + BitVec.ofNat 32 (4 * (j + 1)) := by
  have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  rw [h4, BitVec.add_assoc]
  congr 1
  wnf_omega

private theorem bv32_clk_delta (cEnd cStart : BitVec 30) :
    (((0#2 ++ cEnd) - (0#2 ++ cStart)) <<< 2) >>> 2 = (0#2 : BitVec 2) ++ (cEnd - cStart) := by
  wnf_omega

private theorem wordsAt_split_take_drop {a : BitVec 32} {ws : List (BitVec 32)} {n : Nat}
    (hn : n ≤ ws.length) (hfit : 4 * ws.length ≤ 2 ^ 32) :
    wordsAt a ws =
      wordsAt a (ws.take n) ⋆ wordsAt (a + BitVec.ofNat 32 (4 * n)) (ws.drop n) := by
  have h := wordsAt_append a (ws.take n) (ws.drop n) (by
    simp
    omega)
  rw [List.take_append_drop, List.length_take_of_le hn] at h
  exact h

private theorem list_slice_len {α : Type} (xs : List α) (a b : Nat) (h : a + b ≤ xs.length) :
    ((xs.drop a).take b).length = b := by
  rw [List.length_take, List.length_drop]
  omega

private theorem list_drop_eq_cons {α : Type} (xs : List α) (k : Nat) (d0 : α) (hk : k < xs.length) :
    xs.drop k = xs.getD k d0 :: xs.drop (k + 1) := by
  rw [List.drop_eq_getElem_cons hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

private theorem list_split_6 {α : Type} (xs : List α) (a b c : Nat) (d0 : α)
    (h : xs.length = a + 1 + b + 1 + c + 1) :
    xs = xs.take a ++ [xs.getD a d0] ++ (xs.drop (a + 1)).take b ++
      [xs.getD (a + 1 + b) d0] ++ (xs.drop (a + 1 + b + 1)).take c ++
      [xs.getD (a + 1 + b + 1 + c) d0] := by
  have h1 := (List.take_append_drop a xs).symm
  rw [list_drop_eq_cons xs a d0 (by omega)] at h1
  have h2 := (List.take_append_drop b (xs.drop (a + 1))).symm
  rw [List.drop_drop, list_drop_eq_cons xs (a + 1 + b) d0 (by omega)] at h2
  have h3 := (List.take_append_drop c (xs.drop (a + 1 + b + 1))).symm
  have hdropEnd : xs.drop (a + 1 + b + 1 + c + 1) = [] := List.drop_of_length_le (by omega)
  rw [List.drop_drop, list_drop_eq_cons xs (a + 1 + b + 1 + c) d0 (by omega), hdropEnd] at h3
  rw [h3] at h2
  rw [h2] at h1
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h1

private theorem list_split_6_lens {α : Type} (xs : List α) (a b c : Nat)
    (h : xs.length = a + 1 + b + 1 + c + 1) :
    (xs.take a).length = a ∧
    ((xs.drop (a + 1)).take b).length = b ∧
    ((xs.drop (a + 1 + b + 1)).take c).length = c := by
  simp only [List.length_take, List.length_drop]
  omega

private theorem aluBlockPure_bind_drv {off : Nat} {block : List (Nat × Instr)}
    {d : MachineData 32} {tr : LeakTrace 32} {Q : MachineStateCT 32 → Prop}
    {P : RegFile 32 → Prop}
    (hro : RodataInv d.dmem) (hblk : checkPhaseBAluBlock off block = true)
    (hP : P (evalAluBlock off block d.regs))
    (hcont : ∀ rf, P rf →
      Eventually byteStepCTPure Q
        ⟨⟨{ d with regs := rf }, Int64.ofNat (off + blockBytes block)⟩,
          tr ++ aluBlockLeak off block⟩) :
    Eventually byteStepCTPure Q ⟨⟨d, Int64.ofNat off⟩, tr⟩ :=
  aluBlockPure_sound hro hblk (hcont _ hP)

private theorem phaseB_init_scratch {core₀ : BioCoreState} {sh₀ : BioSharedState}
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none) (hpc : core₀.pc = 0#32)
    (him : PhaseBImemLoaded sh₀.imems) :
    let allWs := readBioWords 0 sh₀ 0x0ecc#32 77
    let dmem₀ := (words32ToBytes allWs).At 0x0ecc#32
    let ks₀ : MachineState 32 :=
      ⟨{ regs := core₀.toScratchRegFile, dmem := dmem₀, csrs := {} }, Int64.ofNat 0⟩
    BioKrakenRelScratch 0 phaseBTextImg 0#32 core₀ sh₀ ks₀ ∧
    BioLocalSramDom ks₀.data.dmem ∧
    RodataInv ks₀.data.dmem ∧
    ∃ (pad0 stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 : List (BitVec 32)),
      pad0.length = 1 ∧ stk4.length = 4 ∧ f0Ws.length = 9 ∧ f1Ws.length = 9 ∧ gWs.length = 9 ∧
      d0Ws.length = 8 ∧ d1Ws.length = 8 ∧ eWs.length = 8 ∧ metaWs.length = 8 ∧ pad1.length = 1 ∧
      (ks₀.data.dmem =⋆ phaseAFrame stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ wordsAt 0x0efc#32 pad0) := by
  intro allWs dmem₀ ks₀
  have hlen77 : allWs.length = 77 := readBioWords_length 0 sh₀ 0x0ecc#32 77
  have hcodeRo := phaseBImemLoaded_to_code_and_rodata him
  have hmemEq : bioMemAgrees 0 sh₀ dmem₀ :=
    bioMemAgrees_of_readBioWords 0 sh₀ 0x0ecc#32 77 (by decide) (by decide)
  have hloc : BioLocalSramDom dmem₀ :=
    bioLocalSramDom_wordsAt (by
      rw [hlen77]
      decide) rfl
  have hdisj : ∀ a : BitVec 32, a ∈ dmem₀ →
      ¬((0#32 : BitVec 32).toNat ≤ a.toNat ∧ a.toNat < (0#32 : BitVec 32).toNat +
        phaseBTextImg.size) := by
    intro a ha
    rw [_root_.mem_At_iff, words32ToBytes_length, hlen77] at ha
    rcases ha with ⟨off, hoff, rfl⟩
    rw [phaseBTextImg_size]
    have haNat : (0x0ecc#32 + BitVec.ofNat 32 off).toNat = 0x0ecc + off := by wnf_omega
    have h0Nat : (0#32 : BitVec 32).toNat = 0 := rfl
    rw [haNat, h0Nat]
    omega
  have hrel₀ : BioKrakenRelScratch 0 phaseBTextImg 0#32 core₀ sh₀ ks₀ :=
    ⟨⟨hnt, hnp, (by
      rw [hpc]
      rfl), by
        rw [hpc]
        rfl,
      fun _ hr => core₀.toScratchRegFile_get_lt16 hr,
      hmemEq, bioLocalSramDom_implies_noAliasDom hloc, hcodeRo.1, hdisj⟩,
      core₀.toScratchRegFile_get_x26, core₀.toScratchRegFile_get_x27⟩
  have htake12 : allWs.take 12 = phaseBRodataWords := by
    rw [← hcodeRo.2]
    apply List.ext_getElem (by simp [hlen77, readBioWords_length])
    intro i hi _
    have hi12 : i < 12 := by
      simp [hlen77] at hi
      omega
    rw [List.getElem_take, readBioWords_getElem 0 sh₀ 0x0ecc#32 (by omega),
      readBioWords_getElem 0 sh₀ 0x0ecc#32 hi12]
  have hsepAll : dmem₀ =⋆ wordsAt 0x0ecc#32 allWs := rfl
  let pad0 := (allWs.drop 12).take 1
  let stk4 := (allWs.drop 13).take 4
  let f0Ws := (allWs.drop 17).take 9
  let f1Ws := (allWs.drop 26).take 9
  let gWs := (allWs.drop 35).take 9
  let d0Ws := (allWs.drop 44).take 8
  let d1Ws := (allWs.drop 52).take 8
  let eWs := (allWs.drop 60).take 8
  let metaWs := (allWs.drop 68).take 8
  let pad1 := allWs.drop 76
  have hcat : allWs = phaseBRodataWords ++ pad0 ++ stk4 ++ f0Ws ++ f1Ws ++ gWs ++
      d0Ws ++ d1Ws ++ eWs ++ metaWs ++ pad1 := by
    have hsplit : ∀ (xs : List (BitVec 32)) (a b : Nat),
        xs.drop a = (xs.drop a).take b ++ xs.drop (a + b) := fun xs a b => by
      rw [← List.drop_drop, List.take_append_drop]
    rw [← htake12]
    have h1 := (List.take_append_drop 12 allWs).symm
    rw [hsplit allWs 12 1, hsplit allWs 13 4, hsplit allWs 17 9, hsplit allWs 26 9,
      hsplit allWs 35 9, hsplit allWs 44 8, hsplit allWs 52 8, hsplit allWs 60 8,
      hsplit allWs 68 8] at h1
    simpa only [pad0, stk4, f0Ws, f1Ws, gWs, d0Ws, d1Ws, eWs, metaWs, pad1,
      List.append_assoc] using h1
  have hsepSplit : dmem₀ =⋆ phaseAFrame stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ wordsAt 0x0efc#32 pad0 := by
    have hp0 : pad0.length = 1 := list_slice_len allWs 12 1 (by omega)
    have hst : stk4.length = 4 := list_slice_len allWs 13 4 (by omega)
    have hf0 : f0Ws.length = 9 := list_slice_len allWs 17 9 (by omega)
    have hf1 : f1Ws.length = 9 := list_slice_len allWs 26 9 (by omega)
    have hg : gWs.length = 9 := list_slice_len allWs 35 9 (by omega)
    have hd0 : d0Ws.length = 8 := list_slice_len allWs 44 8 (by omega)
    have hd1 : d1Ws.length = 8 := list_slice_len allWs 52 8 (by omega)
    have he : eWs.length = 8 := list_slice_len allWs 60 8 (by omega)
    have hm : metaWs.length = 8 := list_slice_len allWs 68 8 (by omega)
    have hp1 : pad1.length = 1 := by simp [pad1, hlen77]
    rw [hcat] at hsepAll
    simp only [List.append_assoc] at hsepAll
    rw [wordsAt_append _ phaseBRodataWords _ (by simp [phaseBRodataWords_len, hp0, hst, hf0, hf1,
      hg, hd0, hd1, he, hm, hp1]),
      phaseBRodataWords_len, show 0x0ecc#32 + BitVec.ofNat 32 (4 * 12) = 0x0efc#32 by
        decide] at hsepAll
    rw [wordsAt_append _ pad0 _ (by simp [hp0, hst, hf0, hf1, hg, hd0, hd1, he, hm, hp1]),
      hp0, show 0x0efc#32 + BitVec.ofNat 32 (4 * 1) = 0x0f00#32 by decide] at hsepAll
    rw [wordsAt_append _ stk4 _ (by simp [hst, hf0, hf1, hg, hd0, hd1, he, hm, hp1]),
      hst, show 0x0f00#32 + BitVec.ofNat 32 (4 * 4) = 0x0f10#32 by decide] at hsepAll
    rw [wordsAt_append _ f0Ws _ (by simp [hf0, hf1, hg, hd0, hd1, he, hm, hp1]),
      hf0, show 0x0f10#32 + BitVec.ofNat 32 (4 * 9) = 0x0f34#32 by decide] at hsepAll
    rw [wordsAt_append _ f1Ws _ (by simp [hf1, hg, hd0, hd1, he, hm, hp1]),
      hf1, show 0x0f34#32 + BitVec.ofNat 32 (4 * 9) = 0x0f58#32 by decide] at hsepAll
    rw [wordsAt_append _ gWs _ (by simp [hg, hd0, hd1, he, hm, hp1]),
      hg, show 0x0f58#32 + BitVec.ofNat 32 (4 * 9) = 0x0f7c#32 by decide] at hsepAll
    rw [wordsAt_append _ d0Ws _ (by simp [hd0, hd1, he, hm, hp1]),
      hd0, show 0x0f7c#32 + BitVec.ofNat 32 (4 * 8) = 0x0f9c#32 by decide] at hsepAll
    rw [wordsAt_append _ d1Ws _ (by simp [hd1, he, hm, hp1]),
      hd1, show 0x0f9c#32 + BitVec.ofNat 32 (4 * 8) = 0x0fbc#32 by decide] at hsepAll
    rw [wordsAt_append _ eWs _ (by simp [he, hm, hp1]),
      he, show 0x0fbc#32 + BitVec.ofNat 32 (4 * 8) = 0x0fdc#32 by decide] at hsepAll
    rw [wordsAt_append _ metaWs _ (by simp [hm, hp1]),
      hm, show 0x0fdc#32 + BitVec.ofNat 32 (4 * 8) = 0x0ffc#32 by decide] at hsepAll
    dsimp only [phaseAFrame]
    fperm hsepAll
  exact ⟨hrel₀, hloc, ⟨phaseAFrame stk4 f0Ws f1Ws gWs d0Ws d1Ws eWs metaWs pad1 ⋆
      wordsAt 0x0efc#32 pad0, fperm% hsepSplit⟩,
    pad0, stk4, f0Ws, f1Ws, gWs, d0Ws, d1Ws, eWs, metaWs, pad1,
    list_slice_len allWs 12 1 (by omega), list_slice_len allWs 13 4 (by omega),
    list_slice_len allWs 17 9 (by omega), list_slice_len allWs 26 9 (by omega),
    list_slice_len allWs 35 9 (by omega), list_slice_len allWs 44 8 (by omega),
    list_slice_len allWs 52 8 (by omega), list_slice_len allWs 60 8 (by omega),
    list_slice_len allWs 68 8 (by omega), by simp [pad1, hlen77], hsepSplit⟩

/-! ## 3. Prologue Load Loop (`0x0d5a..0x0d6a`: Copy `phaseBNWords` & Pop `k` from FIFO 0) -/

private theorem pro_cert_lw : phaseBFetchDecodeFast 0x0d5a =
    some (2, ⟨.LW .x13 ⟨.x11, .int64 0⟩⟩) := by decide
private theorem pro_cert_lw_p : checkPureAndPrecondAtPc (BitVec.ofNat 32 0x0d5a) = true := by decide
private theorem pro_cert_sw1 : phaseBFetchDecodeFast 0x0d5c =
    some (2, ⟨.SW .x13 ⟨.x10, .int64 0⟩⟩) := by decide
private theorem pro_cert_sw1_p : checkPureAndPrecondAtPc (BitVec.ofNat 32 0x0d5c) = true := by
  decide
private theorem pro_cert_pop : checkPhaseBIoAdd 0x0d5e 2 .x13 .x0 (fifoReg 0) = true := by decide
private theorem pro_cert_sw2 : phaseBFetchDecodeFast 0x0d60 =
    some (2, ⟨.SW .x13 ⟨.x10, .int64 72⟩⟩) := by decide
private theorem pro_cert_sw2_p : checkPureAndPrecondAtPc (BitVec.ofNat 32 0x0d60) = true := by
  decide
private noncomputable def proLoopInc : List (Nat × Instr) := [
  (2, ⟨.ADDI .x10 .x10 (.int64 4)⟩),
  (2, ⟨.ADDI .x11 .x11 (.int64 4)⟩),
  (2, ⟨.ADDI .x12 .x12 (.int64 (-1))⟩)
]
private theorem pro_cert_inc : checkPhaseBAluBlock 0x0d62 proLoopInc = true := by decide
private theorem pro_cert_bne : phaseBFetchDecodeFast 0x0d68 =
    some (2, ⟨.BNE .x12 .x0 (.int64 (-14))⟩) := by decide
private theorem pro_cert_bne_p : checkPureAndPrecondAtPc (BitVec.ofNat 32 0x0d68) = true := by
  decide

private theorem pro_load_loop {kWs : List (BitVec 32)} {R : Mem 32 → Prop} (hkL : kWs.length = 8) :
    ∀ (rem i : Nat) (core : BioCoreState) (sh : BioSharedState) (ks : MachineState 32)
      (f0Cur gCur : List (BitVec 32)),
      1 ≤ rem → i + rem = 8 → f0Cur.length = 9 → gCur.length = 9 →
      f0Cur.take i = phaseBNWords.take i → gCur.take i = kWs.take i →
      BioKrakenRelScratch 0 phaseBTextImg 0#32 core sh ks →
      BioLocalSramDom ks.data.dmem → RodataInv ks.data.dmem →
      ks.pc = Int64.ofNat 0x0d5a →
      ks.data.regs.get .x2 = 0x0f10#32 →
      ks.data.regs.get .x10 = 0x0f10#32 + BitVec.ofNat 32 (4 * i) →
      ks.data.regs.get .x11 = 0x0edc#32 + BitVec.ofNat 32 (4 * i) →
      ks.data.regs.get .x12 = BitVec.ofNat 32 rem →
      (sh.fifos.get 0).entries = kWs.drop i →
      (ks.data.dmem =⋆ wordsAt 0x0f10#32 f0Cur ⋆ wordsAt 0x0f58#32 gCur ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) →
      ∃ (core' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32)
        (ops : List BioIoOp) (f0Fin gFin : List (BitVec 32)),
        (∀ clks, clks.length = ((List.replicate rem
            [0x0d5a#32, 0x0d5c#32, 0x0d5e#32, 0x0d60#32, 0x0d62#32, 0x0d64#32, 0x0d66#32,
             0x0d68#32]).flatten).length →
          PhaseBExec core sh clks core' sh' ops
            (List.replicate rem
              [0x0d5a#32, 0x0d5c#32, 0x0d5e#32, 0x0d60#32, 0x0d62#32, 0x0d64#32, 0x0d66#32,
               0x0d68#32]).flatten) ∧
        BioKrakenRelScratch 0 phaseBTextImg 0#32 core' sh' ks' ∧
        BioLocalSramDom ks'.data.dmem ∧ RodataInv ks'.data.dmem ∧
        ks'.pc = Int64.ofNat 0x0d6a ∧
        ks'.data.regs.get .x2 = 0x0f10#32 ∧
        f0Fin.length = 9 ∧ gFin.length = 9 ∧
        f0Fin.take 8 = phaseBNWords ∧ gFin.take 8 = kWs ∧
        (ks'.data.dmem =⋆ wordsAt 0x0f10#32 f0Fin ⋆ wordsAt 0x0f58#32 gFin ⋆
          wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) ∧
        (sh'.fifos.get 0).entries = [] ∧
        (∀ f : FifoId, f ≠ 0 → sh'.fifos.get f = sh.fifos.get f) := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ _ _ _ _ h
    omega
  | succ m ih =>
    intro i core sh ks f0Cur gCur _ hi hfL hgL hfPre hgPre hrel hloc hro hpc hsp h10 h11 h12 hf0
      hmem
    have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have h72i : (72 : Int64).toBitVec.setWidth 32 = 72#32 := by decide
    have hnAl : isAligned .W32 (0x0ecc#32 + BitVec.ofNat 32 (4 * (4 + i))) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    have hfAl : isAligned .W32 (0x0f10#32 + BitVec.ofNat 32 (4 * i)) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    have hgAl : isAligned .W32 (0x0f58#32 + BitVec.ofNat 32 (4 * i)) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    have hnAddr : 0x0edc#32 + BitVec.ofNat 32 (4 * i) + 0#32 =
        0x0ecc#32 + BitVec.ofNat 32 (4 * (4 + i)) := by wnf_omega
    have hgAddr : 0x0f10#32 + BitVec.ofNat 32 (4 * i) + 72#32 =
        0x0f58#32 + BitVec.ofNat 32 (4 * i) := by wnf_omega
    have hnEq : phaseBRodataWords[4 + i]'(by
      simp [phaseBRodataWords_len]
      omega) =
        phaseBNWords[i]'(by
          simp [phaseBNWords]
          omega) := by
      simp only [phaseBRodataWords, List.getElem_append_right (show phaseBKnWords.length ≤ 4 + i by
        simp [phaseBKnWords])]
      simp [phaseBKnWords]
    let f0Next := f0Cur.set i (phaseBNWords[i]'(by
      simp [phaseBNWords]
      omega))
    -- 1. `0x0d5a..0x0d5e`: `lw x13, 0(x11); sw x13, 0(x10)`
    let L1 : LeakTrace 32 :=
      [.fetch 0x0d5a#32 2, .load (0x0ecc#32 + BitVec.ofNat 32 (4 * (4 + i))) .W32,
       .fetch 0x0d5c#32 2, .store (0x0f10#32 + BitVec.ofNat 32 (4 * i)) .W32]
    have hev1 : Eventually byteStepCTPure
        (fun st => st.ms.pc = Int64.ofNat 0x0d5e ∧
          (st.ms.data.regs = ks.data.regs.set .x13 (phaseBNWords[i]'(by
            simp [phaseBNWords]
            omega)) ∧
           (st.ms.data.dmem =⋆ wordsAt 0x0f10#32 f0Next ⋆ wordsAt 0x0f58#32 gCur ⋆
             wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
          st.leak = L1)
        ⟨{ data := ks.data, pc := Int64.ofNat 0x0d5a }, []⟩ := by
      refine pure_step_lw (sz := 2) (rd := .x13) (rs1 := .x11) (imm := 0)
        (base := 0x0ecc#32) (ws := phaseBRodataWords)
        (R := wordsAt 0x0f10#32 f0Cur ⋆ wordsAt 0x0f58#32 gCur ⋆ R) (i := 4 + i)
        (by decide) hro pro_cert_lw pro_cert_lw_p (by
          rw [h11, h0i]
          exact hnAddr)
        (by
          simp [phaseBRodataWords_len]
          omega) (by decide) hnAl (fperm% hmem) ?_
      refine pure_step_sw (sz := 2) (rs2 := .x13) (rs1 := .x10) (imm := 0)
        (base := 0x0f10#32) (ws := f0Cur)
        (R := wordsAt 0x0f58#32 gCur ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := i)
        (by decide) pro_cert_sw1 pro_cert_sw1_p (by rf_norm [h10, h0i, BitVec.add_zero])
        (by omega) (by omega) hfAl (fperm% hmem) fun dm1 hdm1 =>
        ⟨⟨wordsAt 0x0f10#32 _ ⋆ wordsAt 0x0f58#32 gCur ⋆ R, fperm% hdm1⟩, ?_⟩
      have h13 : (ks.data.regs.set .x13 (phaseBRodataWords[4 + i]'(by
          simp [phaseBRodataWords_len]
          omega))).get .x13 =
          phaseBNWords[i]'(by
            simp [phaseBNWords]
            omega) := by rf_norm [hnEq]
      rw [h13] at hdm1
      exact .done _ ⟨rfl, ⟨by rw [hnEq], fperm% hdm1⟩, rfl⟩
    rw [ms_eta hpc] at hev1
    obtain ⟨core1, sh1, ks1, hEx1, hrel1, hloc1, hro1, hpc1, ⟨hrf1, hdm1⟩, hfif1, _, _⟩ :=
      phaseB_pure_lift hrel hloc hro hev1
    dsimp only at hrf1 hdm1
    -- 2. `0x0d5e`: `c.mv x13, x16` (pop `kWs[i]` from FIFO 0)
    have hf0drop : kWs.drop i = kWs[i]'(by omega) :: kWs.drop (i + 1) :=
      List.drop_eq_getElem_cons (by omega)
    obtain ⟨core2, sh2, ks2, hEx2, hrel2, hloc2, hro2, hpc2, hdm2, hrf2, hf0_2, hfo_2⟩ :=
      phaseB_pop_ex (off := 0x0d5e) (sz := 2) (rd := .x13) (rs1 := .x0) (fid := 0)
        (v := kWs[i]'(by omega)) (rest := kWs.drop (i + 1)) hrel1 hloc1 hro1 hpc1
        (by decide) pro_cert_pop (by decide) (by decide) (by decide) (by rw [hfif1, hf0, hf0drop])
    -- 3. `0x0d60..0x0d6a`: `sw x13, 72(x10); proLoopInc; bne x12, x0, -14`
    let gNext := gCur.set i (kWs[i]'(by omega))
    have hk2_13 : ks2.data.regs.get .x13 = kWs[i]'(by omega) := by
      rw [hrf2]
      rf_norm [BitVec.zero_add]
    have hrfInc := evalAluBlock 0x0d62 proLoopInc ks2.data.regs
    have hspInc : (evalAluBlock 0x0d62 proLoopInc ks2.data.regs).get .x2 = 0x0f10#32 := by
      dsimp only [proLoopInc]
      rw [hrf2, hrf1]
      rf_norm [hsp]
    have h10Inc : (evalAluBlock 0x0d62 proLoopInc ks2.data.regs).get .x10 =
        0x0f10#32 + BitVec.ofNat 32 (4 * (i + 1)) := by
      dsimp only [proLoopInc]
      rw [hrf2, hrf1]
      rf_norm [h10]
      exact bv32_addr_step4_drv 0x0f10#32 i
    have h11Inc : (evalAluBlock 0x0d62 proLoopInc ks2.data.regs).get .x11 =
        0x0edc#32 + BitVec.ofNat 32 (4 * (i + 1)) := by
      dsimp only [proLoopInc]
      rw [hrf2, hrf1]
      rf_norm [h11]
      exact bv32_addr_step4_drv 0x0edc#32 i
    have h12Dec : (evalAluBlock 0x0d62 proLoopInc ks2.data.regs).get .x12 = BitVec.ofNat 32 m := by
      dsimp only [proLoopInc]
      rw [hrf2, hrf1]
      rf_norm [h12]
      exact bv32_add_neg1_eq (by omega) (by omega)
    have hfPre' : f0Next.take (i + 1) = phaseBNWords.take (i + 1) := by
      apply List.ext_getElem (by
        simp [f0Next, hfL, phaseBNWords]
        omega)
      intro j hj _
      have hjLt : j < i + 1 := by
        simp [f0Next, hfL] at hj
        omega
      by_cases hji : j = i
      · subst hji
        simp only [List.getElem_take, f0Next]
        exact List.getElem_set_self (by
          simp [hfL]
          omega)
      · simp only [List.getElem_take, f0Next, List.getElem_set_ne (by omega : i ≠ j)]
        have h := congrArg (fun l => l[j]?) hfPre
        rw [List.getElem?_eq_getElem (by
          simp [hfL]
          omega),
          List.getElem?_eq_getElem (by
            simp [phaseBNWords]
            omega)] at h
        simpa [List.getElem_take] using Option.some.inj h
    have hgPre' : gNext.take (i + 1) = kWs.take (i + 1) := by
      apply List.ext_getElem (by
        simp [gNext, hgL, hkL]
        omega)
      intro j hj _
      have hjLt : j < i + 1 := by
        simp [gNext, hgL] at hj
        omega
      by_cases hji : j = i
      · subst hji
        simp only [List.getElem_take, gNext]
        exact List.getElem_set_self (by
          simp [hgL]
          omega)
      · simp only [List.getElem_take, gNext, List.getElem_set_ne (by omega : i ≠ j)]
        have h := congrArg (fun l => l[j]?) hgPre
        rw [List.getElem?_eq_getElem (by
          simp [hgL]
          omega),
          List.getElem?_eq_getElem (by
            simp [hkL]
            omega)] at h
        simpa [List.getElem_take] using Option.some.inj h
    cases m with
    | zero =>
      let L3 : LeakTrace 32 :=
        [.fetch 0x0d60#32 2, .store (0x0f58#32 + BitVec.ofNat 32 (4 * i)) .W32] ++
        aluBlockLeak 0x0d62 proLoopInc ++ [.fetch 0x0d68#32 2, .branch false]
      have hev3 : Eventually byteStepCTPure
          (fun st => st.ms.pc = Int64.ofNat 0x0d6a ∧
            (st.ms.data.regs.get .x2 = 0x0f10#32 ∧
             (st.ms.data.dmem =⋆ wordsAt 0x0f10#32 f0Next ⋆ wordsAt 0x0f58#32 gNext ⋆
               wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
            st.leak = L3)
          ⟨{ data := ks2.data, pc := Int64.ofNat 0x0d60 }, []⟩ := by
        refine pure_step_sw (sz := 2) (rs2 := .x13) (rs1 := .x10) (imm := 72)
          (base := 0x0f58#32) (ws := gCur)
          (R := wordsAt 0x0f10#32 f0Next ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := i)
          (by decide) pro_cert_sw2 pro_cert_sw2_p
          (by
            rw [hrf2, hrf1]
            rf_norm [h10, h72i]
            exact hgAddr)
          (by omega) (by omega) hgAl (by
            rw [hdm2]
            fperm hdm1)
          fun dm3 hdm3 => ⟨⟨wordsAt 0x0f10#32 f0Next ⋆ wordsAt 0x0f58#32 _ ⋆ R,
            fperm% hdm3⟩, ?_⟩
        rw [hk2_13] at hdm3
        have hro3 : RodataInv dm3 := ⟨wordsAt 0x0f10#32 f0Next ⋆ wordsAt 0x0f58#32 gNext ⋆ R,
          fperm% hdm3⟩
        refine aluBlockPure_sound (block := proLoopInc) hro3 pro_cert_inc ?_
        rw [show blockBytes proLoopInc = 6 by decide]
        refine pure_step_branch (sz := 2) (op := .BNE .x12 .x0 (.int64 (-14)))
          (taken := false) (tgt := 0x0d5a) (by decide) hro3 pro_cert_bne pro_cert_bne_p
          ⟨.x12, .x0, Or.inr (Or.inl ⟨rfl, by
            rw [h12Dec, show (evalAluBlock 0x0d62 proLoopInc ks2.data.regs).get .x0 = 0#32 from by
              rf_norm [proLoopInc]]
            decide⟩)⟩
          (fun h => absurd h (by decide))
          (.done _ ⟨rfl, ⟨hspInc, fperm% hdm3⟩,
            by
              dsimp only [L3]
              simp only [List.cons_append, List.nil_append]⟩)
      rw [ms_eta hpc2] at hev3
      obtain ⟨core3, sh3, ks3, hEx3, hrel3, hloc3, hro3, hpc3, ⟨hsp3, hdm3⟩, hfif3, _, _⟩ :=
        phaseB_pure_lift hrel2 hloc2 hro2 hev3
      dsimp only at hsp3 hdm3
      have hExAll := phaseB_seq (phaseB_seq hEx1 hEx2) hEx3
      rw [show fetchPcsOfLeak L1 = [0x0d5a#32, 0x0d5c#32] from rfl,
        show fetchPcsOfLeak L3 = [0x0d60#32, 0x0d62#32, 0x0d64#32, 0x0d66#32, 0x0d68#32] from rfl]
        at hExAll
      change ∀ clks, clks.length = (List.replicate 1
          [0x0d5a#32, 0x0d5c#32, 0x0d5e#32, 0x0d60#32, 0x0d62#32, 0x0d64#32, 0x0d66#32,
           0x0d68#32]).flatten.length →
        PhaseBExec core sh clks core3 sh3 _ (List.replicate 1
          [0x0d5a#32, 0x0d5c#32, 0x0d5e#32, 0x0d60#32, 0x0d62#32, 0x0d64#32, 0x0d66#32,
           0x0d68#32]).flatten at hExAll
      have hi7 : i + 1 = 8 := by omega
      rw [hi7, List.take_of_length_le (by decide : phaseBNWords.length ≤ 8)] at hfPre'
      rw [hi7, List.take_of_length_le (by omega : kWs.length ≤ 8)] at hgPre'
      exact ⟨core3, sh3, ks3, _, f0Next, gNext, hExAll, hrel3, hloc3, hro3, hpc3, hsp3,
        by simp [f0Next, hfL], by simp [gNext, hgL], hfPre', hgPre', hdm3,
        by rw [hfif3, hf0_2, hi7, List.drop_of_length_le (by omega)],
        fun f hf => by rw [hfif3, hfo_2 f hf, hfif1]⟩
    | succ m' =>
      have hne0 : (BitVec.ofNat 32 (m' + 1) != 0#32) = true := by
        have hm8 : m' + 1 ≤ 8 := by omega
        match m', hm8 with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide
      let L3 : LeakTrace 32 :=
        [.fetch 0x0d60#32 2, .store (0x0f58#32 + BitVec.ofNat 32 (4 * i)) .W32] ++
        aluBlockLeak 0x0d62 proLoopInc ++ [.fetch 0x0d68#32 2, .branch true]
      have hev3 : Eventually byteStepCTPure
          (fun st => st.ms.pc = Int64.ofNat 0x0d5a ∧
            (st.ms.data.regs.get .x2 = 0x0f10#32 ∧
             st.ms.data.regs.get .x10 = 0x0f10#32 + BitVec.ofNat 32 (4 * (i + 1)) ∧
             st.ms.data.regs.get .x11 = 0x0edc#32 + BitVec.ofNat 32 (4 * (i + 1)) ∧
             st.ms.data.regs.get .x12 = BitVec.ofNat 32 (m' + 1) ∧
             (st.ms.data.dmem =⋆ wordsAt 0x0f10#32 f0Next ⋆ wordsAt 0x0f58#32 gNext ⋆
               wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
            st.leak = L3)
          ⟨{ data := ks2.data, pc := Int64.ofNat 0x0d60 }, []⟩ := by
        refine pure_step_sw (sz := 2) (rs2 := .x13) (rs1 := .x10) (imm := 72)
          (base := 0x0f58#32) (ws := gCur)
          (R := wordsAt 0x0f10#32 f0Next ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := i)
          (by decide) pro_cert_sw2 pro_cert_sw2_p
          (by
            rw [hrf2, hrf1]
            rf_norm [h10, h72i]
            exact hgAddr)
          (by omega) (by omega) hgAl (by
            rw [hdm2]
            fperm hdm1)
          fun dm3 hdm3 => ⟨⟨wordsAt 0x0f10#32 f0Next ⋆ wordsAt 0x0f58#32 _ ⋆ R,
            fperm% hdm3⟩, ?_⟩
        rw [hk2_13] at hdm3
        have hro3 : RodataInv dm3 := ⟨wordsAt 0x0f10#32 f0Next ⋆ wordsAt 0x0f58#32 gNext ⋆ R,
          fperm% hdm3⟩
        refine aluBlockPure_sound (block := proLoopInc) hro3 pro_cert_inc ?_
        rw [show blockBytes proLoopInc = 6 by decide]
        refine pure_step_branch (sz := 2) (op := .BNE .x12 .x0 (.int64 (-14)))
          (taken := true) (tgt := 0x0d5a) (by decide) hro3 pro_cert_bne pro_cert_bne_p
          ⟨.x12, .x0, Or.inr (Or.inl ⟨rfl, by
            rw [h12Dec, show (evalAluBlock 0x0d62 proLoopInc ks2.data.regs).get .x0 = 0#32 from by
              rf_norm [proLoopInc]]
            exact hne0.symm⟩)⟩
          (fun _ => ⟨by decide, by decide, by decide⟩)
          (.done _ ⟨rfl, ⟨hspInc, h10Inc, h11Inc, h12Dec, fperm% hdm3⟩,
            by
              dsimp only [L3]
              simp only [List.cons_append, List.nil_append]⟩)
      rw [ms_eta hpc2] at hev3
      obtain ⟨core3, sh3, ks3, hEx3, hrel3, hloc3, hro3, hpc3,
        ⟨hsp3, h10_3, h11_3, h12_3, hdm3⟩, hfif3, _, _⟩ :=
        phaseB_pure_lift hrel2 hloc2 hro2 hev3
      dsimp only at hsp3 h10_3 h11_3 h12_3 hdm3
      obtain ⟨coreF, shF, ksF, opsF, f0Fin, gFin, hExF, hrelF, hlocF, hroF, hpcF, hspF,
        hfFinL, hgFinL, hfFinT, hgFinT, hdmF, hf0F, hfoF⟩ :=
        ih (i + 1) core3 sh3 ks3 f0Next gNext (by omega) (by omega)
          (by simp [f0Next, hfL]) (by simp [gNext, hgL]) hfPre' hgPre'
          hrel3 hloc3 hro3 hpc3 hsp3 h10_3 h11_3 h12_3 (by rw [hfif3, hf0_2]) hdm3
      have hExAll := phaseB_seq (phaseB_seq (phaseB_seq hEx1 hEx2) hEx3) hExF
      rw [show fetchPcsOfLeak L1 = [0x0d5a#32, 0x0d5c#32] from rfl,
        show fetchPcsOfLeak L3 = [0x0d60#32, 0x0d62#32, 0x0d64#32, 0x0d66#32, 0x0d68#32] from rfl]
        at hExAll
      rw [show [0x0d5a#32, 0x0d5c#32] ++ [0x0d5e#32] ++
          [0x0d60#32, 0x0d62#32, 0x0d64#32, 0x0d66#32, 0x0d68#32] ++
          (List.replicate (m' + 1) [0x0d5a#32, 0x0d5c#32, 0x0d5e#32, 0x0d60#32, 0x0d62#32,
            0x0d64#32, 0x0d66#32, 0x0d68#32]).flatten =
          (List.replicate (m' + 1 + 1) [0x0d5a#32, 0x0d5c#32, 0x0d5e#32, 0x0d60#32, 0x0d62#32,
            0x0d64#32, 0x0d66#32, 0x0d68#32]).flatten from by
        rw [List.replicate_succ, List.flatten_cons]
        rfl] at hExAll
      exact ⟨coreF, shF, ksF, _, f0Fin, gFin, hExAll, hrelF, hlocF, hroF, hpcF, hspF,
        hfFinL, hgFinL, hfFinT, hgFinT, hdmF, hf0F,
        fun f hf => by rw [hfoF f hf, hfif3, hfo_2 f hf, hfif1]⟩

/-! ## 4. Phase-B FIFO Pop Loop (`0x0e88..0x0e9a`: Pop `r, d, z` from FIFOs 1, 2, 3) -/

private theorem pop3_cert_p1 : checkPhaseBIoAdd 0x0e88 2 .x13 .x0 (fifoReg 1) = true := by decide
private theorem pop3_cert_s1 : phaseBFetchDecodeFast 0x0e8a =
    some (2, ⟨.SW .x13 ⟨.x10, .int64 0⟩⟩) := by decide
private theorem pop3_cert_s1_p : checkPureAndPrecondAtPc (BitVec.ofNat 32 0x0e8a) = true := by
  decide
private theorem pop3_cert_p2 : checkPhaseBIoAdd 0x0e8c 2 .x13 .x0 (fifoReg 2) = true := by decide
private theorem pop3_cert_s2 : phaseBFetchDecodeFast 0x0e8e =
    some (2, ⟨.SW .x13 ⟨.x10, .int64 32⟩⟩) := by decide
private theorem pop3_cert_s2_p : checkPureAndPrecondAtPc (BitVec.ofNat 32 0x0e8e) = true := by
  decide
private theorem pop3_cert_p3 : checkPhaseBIoAdd 0x0e90 2 .x13 .x0 (fifoReg 3) = true := by decide
private theorem pop3_cert_s3 : phaseBFetchDecodeFast 0x0e92 =
    some (2, ⟨.SW .x13 ⟨.x10, .int64 64⟩⟩) := by decide
private theorem pop3_cert_s3_p : checkPureAndPrecondAtPc (BitVec.ofNat 32 0x0e92) = true := by
  decide
private noncomputable def pop3Inc : List (Nat × Instr) := [
  (2, ⟨.ADDI .x10 .x10 (.int64 4)⟩),
  (2, ⟨.ADDI .x11 .x11 (.int64 (-1))⟩)
]
private theorem pop3_cert_inc : checkPhaseBAluBlock 0x0e94 pop3Inc = true := by decide
private theorem pop3_cert_bne : phaseBFetchDecodeFast 0x0e98 =
    some (2, ⟨.BNE .x11 .x0 (.int64 (-16))⟩) := by decide
private theorem pop3_cert_bne_p : checkPureAndPrecondAtPc (BitVec.ofNat 32 0x0e98) = true := by
  decide

private theorem phaseB_pop3_loop {rWs dWs zWs : List (BitVec 32)} {R : Mem 32 → Prop}
    (hrL : rWs.length = 8) (hdL : dWs.length = 8) (hzL : zWs.length = 8) :
    ∀ (rem i : Nat) (core : BioCoreState) (sh : BioSharedState) (ks : MachineState 32)
      (rCur dCur zCur : List (BitVec 32)),
      1 ≤ rem → i + rem = 8 → rCur.length = 8 → dCur.length = 8 → zCur.length = 8 →
      rCur.take i = rWs.take i → dCur.take i = dWs.take i → zCur.take i = zWs.take i →
      BioKrakenRelScratch 0 phaseBTextImg 0#32 core sh ks →
      BioLocalSramDom ks.data.dmem → RodataInv ks.data.dmem →
      ks.pc = Int64.ofNat 0x0e88 →
      ks.data.regs.get .x2 = 0x0f70#32 →
      ks.data.regs.get .x10 = 0x0f70#32 + BitVec.ofNat 32 (4 * i) →
      ks.data.regs.get .x11 = BitVec.ofNat 32 rem →
      (sh.fifos.get 0).entries = [] →
      (sh.fifos.get 1).entries = rWs.drop i →
      (sh.fifos.get 2).entries = dWs.drop i →
      (sh.fifos.get 3).entries = zWs.drop i →
      (ks.data.dmem =⋆ wordsAt 0x0f70#32 rCur ⋆ wordsAt 0x0f90#32 dCur ⋆
        wordsAt 0x0fb0#32 zCur ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) →
      ∃ (core' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32) (ops : List BioIoOp),
        (∀ clks, clks.length = ((List.replicate rem
            [0x0e88#32, 0x0e8a#32, 0x0e8c#32, 0x0e8e#32, 0x0e90#32, 0x0e92#32, 0x0e94#32,
             0x0e96#32, 0x0e98#32]).flatten).length →
          PhaseBExec core sh clks core' sh' ops
            (List.replicate rem
              [0x0e88#32, 0x0e8a#32, 0x0e8c#32, 0x0e8e#32, 0x0e90#32, 0x0e92#32, 0x0e94#32,
               0x0e96#32, 0x0e98#32]).flatten) ∧
        BioKrakenRelScratch 0 phaseBTextImg 0#32 core' sh' ks' ∧
        BioLocalSramDom ks'.data.dmem ∧ RodataInv ks'.data.dmem ∧
        ks'.pc = Int64.ofNat 0x0e9a ∧
        ks'.data.regs.get .x2 = 0x0f70#32 ∧
        (ks'.data.dmem =⋆ wordsAt 0x0f70#32 rWs ⋆ wordsAt 0x0f90#32 dWs ⋆
          wordsAt 0x0fb0#32 zWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) ∧
        (sh'.fifos.get 0).entries = [] ∧ (sh'.fifos.get 1).entries = [] ∧
        (sh'.fifos.get 2).entries = [] ∧ (sh'.fifos.get 3).entries = [] := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ _ _ _ _ _ h
    omega
  | succ m ih =>
    intro i core sh ks rCur dCur zCur _ hi hrC hdC hzC hrP hdP hzP hrel hloc hro hpc hsp h10 h11
      hf0 hf1 hf2 hf3 hmem
    have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have h32i : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
    have h64i : (64 : Int64).toBitVec.setWidth 32 = 64#32 := by decide
    have hrAl : isAligned .W32 (0x0f70#32 + BitVec.ofNat 32 (4 * i)) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    have hdAl : isAligned .W32 (0x0f90#32 + BitVec.ofNat 32 (4 * i)) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    have hzAl : isAligned .W32 (0x0fb0#32 + BitVec.ofNat 32 (4 * i)) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    have hdAddr : 0x0f70#32 + BitVec.ofNat 32 (4 * i) + 32#32 =
        0x0f90#32 + BitVec.ofNat 32 (4 * i) := by wnf_omega
    have hzAddr : 0x0f70#32 + BitVec.ofNat 32 (4 * i) + 64#32 =
        0x0fb0#32 + BitVec.ofNat 32 (4 * i) := by wnf_omega
    -- 1. Pop `rWs[i]` (FIFO 1) & store at `0x0f70 + 4*i`
    obtain ⟨c1, sh1, ks1, hEx1, hrel1, hloc1, hro1, hpc1, hdm1, hrf1, hf1_1, hfo_1⟩ :=
      phaseB_pop_ex (off := 0x0e88) (sz := 2) (rd := .x13) (rs1 := .x0) (fid := 1)
        (v := rWs[i]'(by omega)) (rest := rWs.drop (i + 1)) hrel hloc hro hpc (by decide)
        pop3_cert_p1 (by decide) (by decide) (by decide)
        (by
          rw [hf1]
          exact List.drop_eq_getElem_cons (by omega))
    let rNext := rCur.set i (rWs[i]'(by omega))
    have hev2 : Eventually byteStepCTPure
        (fun st => st.ms.pc = Int64.ofNat 0x0e8c ∧
          (st.ms.data.regs = ks1.data.regs ∧
           (st.ms.data.dmem =⋆ wordsAt 0x0f70#32 rNext ⋆ wordsAt 0x0f90#32 dCur ⋆
             wordsAt 0x0fb0#32 zCur ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
          st.leak = [.fetch 0x0e8a#32 2, .store (0x0f70#32 + BitVec.ofNat 32 (4 * i)) .W32])
        ⟨{ data := ks1.data, pc := Int64.ofNat 0x0e8a }, []⟩ := by
      refine pure_step_sw (sz := 2) (rs2 := .x13) (rs1 := .x10) (imm := 0)
        (base := 0x0f70#32) (ws := rCur)
        (R := wordsAt 0x0f90#32 dCur ⋆ wordsAt 0x0fb0#32 zCur ⋆
          wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := i)
        (by decide) pop3_cert_s1 pop3_cert_s1_p
        (by
          rw [hrf1]
          rf_norm [h10, h0i, BitVec.add_zero])
        (by omega) (by omega) hrAl (by
          rw [hdm1]
          fperm hmem)
        fun dm2 hdm2 => ⟨⟨wordsAt 0x0f70#32 _ ⋆ wordsAt 0x0f90#32 dCur ⋆
          wordsAt 0x0fb0#32 zCur ⋆ R, fperm% hdm2⟩, ?_⟩
      have h13 : ks1.data.regs.get .x13 = rWs[i]'(by omega) := by
        rw [hrf1]
        rf_norm [BitVec.zero_add]
      rw [h13] at hdm2
      exact .done _ ⟨rfl, ⟨rfl, fperm% hdm2⟩, rfl⟩
    rw [ms_eta hpc1] at hev2
    obtain ⟨c2, sh2, ks2, hEx2, hrel2, hloc2, hro2, hpc2, ⟨hrf2, hdm2⟩, hfif2, _, _⟩ :=
      phaseB_pure_lift hrel1 hloc1 hro1 hev2
    dsimp only at hrf2 hdm2
    -- 2. Pop `dWs[i]` (FIFO 2) & store at `0x0f90 + 4*i`
    obtain ⟨c3, sh3, ks3, hEx3, hrel3, hloc3, hro3, hpc3, hdm3, hrf3, hf2_3, hfo_3⟩ :=
      phaseB_pop_ex (off := 0x0e8c) (sz := 2) (rd := .x13) (rs1 := .x0) (fid := 2)
        (v := dWs[i]'(by omega)) (rest := dWs.drop (i + 1)) hrel2 hloc2 hro2 hpc2 (by decide)
        pop3_cert_p2 (by decide) (by decide) (by decide)
        (by
          rw [hfif2, hfo_1 2 (by decide), hf2]
          exact List.drop_eq_getElem_cons (by omega))
    let dNext := dCur.set i (dWs[i]'(by omega))
    have hev4 : Eventually byteStepCTPure
        (fun st => st.ms.pc = Int64.ofNat 0x0e90 ∧
          (st.ms.data.regs = ks3.data.regs ∧
           (st.ms.data.dmem =⋆ wordsAt 0x0f70#32 rNext ⋆ wordsAt 0x0f90#32 dNext ⋆
             wordsAt 0x0fb0#32 zCur ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
          st.leak = [.fetch 0x0e8e#32 2, .store (0x0f90#32 + BitVec.ofNat 32 (4 * i)) .W32])
        ⟨{ data := ks3.data, pc := Int64.ofNat 0x0e8e }, []⟩ := by
      refine pure_step_sw (sz := 2) (rs2 := .x13) (rs1 := .x10) (imm := 32)
        (base := 0x0f90#32) (ws := dCur)
        (R := wordsAt 0x0f70#32 rNext ⋆ wordsAt 0x0fb0#32 zCur ⋆
          wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := i)
        (by decide) pop3_cert_s2 pop3_cert_s2_p
        (by
          rw [hrf3, hrf2, hrf1]
          rf_norm [h10, h32i]
          exact hdAddr)
        (by omega) (by omega) hdAl (by
          rw [hdm3]
          fperm hdm2)
        fun dm4 hdm4 => ⟨⟨wordsAt 0x0f70#32 rNext ⋆ wordsAt 0x0f90#32 _ ⋆
          wordsAt 0x0fb0#32 zCur ⋆ R, fperm% hdm4⟩, ?_⟩
      have h13 : ks3.data.regs.get .x13 = dWs[i]'(by omega) := by
        rw [hrf3]
        rf_norm [BitVec.zero_add]
      rw [h13] at hdm4
      exact .done _ ⟨rfl, ⟨rfl, fperm% hdm4⟩, rfl⟩
    rw [ms_eta hpc3] at hev4
    obtain ⟨c4, sh4, ks4, hEx4, hrel4, hloc4, hro4, hpc4, ⟨hrf4, hdm4⟩, hfif4, _, _⟩ :=
      phaseB_pure_lift hrel3 hloc3 hro3 hev4
    dsimp only at hrf4 hdm4
    -- 3. Pop `zWs[i]` (FIFO 3), store at `0x0fb0 + 4*i`, inc & branch
    obtain ⟨c5, sh5, ks5, hEx5, hrel5, hloc5, hro5, hpc5, hdm5, hrf5, hf3_5, hfo_5⟩ :=
      phaseB_pop_ex (off := 0x0e90) (sz := 2) (rd := .x13) (rs1 := .x0) (fid := 3)
        (v := zWs[i]'(by omega)) (rest := zWs.drop (i + 1)) hrel4 hloc4 hro4 hpc4 (by decide)
        pop3_cert_p3 (by decide) (by decide) (by decide)
        (by rw [hfif4, hfo_3 3 (by decide), hfif2, hfo_1 3 (by decide), hf3]
            exact List.drop_eq_getElem_cons (by omega))
    let zNext := zCur.set i (zWs[i]'(by omega))
    have h13_5 : ks5.data.regs.get .x13 = zWs[i]'(by omega) := by
      rw [hrf5]
      rf_norm [BitVec.zero_add]
    have hspInc : (evalAluBlock 0x0e94 pop3Inc ks5.data.regs).get .x2 = 0x0f70#32 := by
      dsimp only [pop3Inc]
      rw [hrf5, hrf4, hrf3, hrf2, hrf1]
      rf_norm [hsp]
    have h10Inc : (evalAluBlock 0x0e94 pop3Inc ks5.data.regs).get .x10 =
        0x0f70#32 + BitVec.ofNat 32 (4 * (i + 1)) := by
      dsimp only [pop3Inc]
      rw [hrf5, hrf4, hrf3, hrf2, hrf1]
      rf_norm
      rw [h10]
      exact bv32_addr_step4_drv 0x0f70#32 i
    have h11Dec : (evalAluBlock 0x0e94 pop3Inc ks5.data.regs).get .x11 = BitVec.ofNat 32 m := by
      dsimp only [pop3Inc]
      rw [hrf5, hrf4, hrf3, hrf2, hrf1]
      rf_norm
      rw [h11]
      exact bv32_add_neg1_eq (by omega) (by omega)
    have hTakeStep : ∀ (cur tgt : List (BitVec 32)) (_ : cur.length = 8) (htL : tgt.length = 8),
        cur.take i = tgt.take i → (cur.set i (tgt[i]'(by omega))).take (i + 1) =
          tgt.take (i + 1) := by
      intro cur tgt hcL htL hpre
      apply List.ext_getElem (by simp [hcL, htL])
      intro j hj _
      have hjLt : j < i + 1 := by
        simp [hcL] at hj
        omega
      by_cases hji : j = i
      · subst hji
        simp only [List.getElem_take]
        exact List.getElem_set_self (by
          simp [hcL]
          omega)
      · simp only [List.getElem_take, List.getElem_set_ne (by omega : i ≠ j)]
        have h := congrArg (fun l => l[j]?) hpre
        rw [List.getElem?_eq_getElem (by
          simp [hcL]
          omega),
          List.getElem?_eq_getElem (by
            simp [htL]
            omega)] at h
        simpa [List.getElem_take] using Option.some.inj h
    have hrP' := hTakeStep rCur rWs hrC hrL hrP
    have hdP' := hTakeStep dCur dWs hdC hdL hdP
    have hzP' := hTakeStep zCur zWs hzC hzL hzP
    have hEx15 := phaseB_seq (phaseB_seq (phaseB_seq hEx1 hEx2) (phaseB_seq hEx3 hEx4)) hEx5
    cases m with
    | zero =>
      let L6 : LeakTrace 32 :=
        [.fetch 0x0e92#32 2, .store (0x0fb0#32 + BitVec.ofNat 32 (4 * i)) .W32] ++
        aluBlockLeak 0x0e94 pop3Inc ++ [.fetch 0x0e98#32 2, .branch false]
      have hev6 : Eventually byteStepCTPure
          (fun st => st.ms.pc = Int64.ofNat 0x0e9a ∧
            (st.ms.data.regs.get .x2 = 0x0f70#32 ∧
             (st.ms.data.dmem =⋆ wordsAt 0x0f70#32 rNext ⋆ wordsAt 0x0f90#32 dNext ⋆
               wordsAt 0x0fb0#32 zNext ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
            st.leak = L6)
          ⟨{ data := ks5.data, pc := Int64.ofNat 0x0e92 }, []⟩ := by
        refine pure_step_sw (sz := 2) (rs2 := .x13) (rs1 := .x10) (imm := 64)
          (base := 0x0fb0#32) (ws := zCur)
          (R := wordsAt 0x0f70#32 rNext ⋆ wordsAt 0x0f90#32 dNext ⋆
            wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := i)
          (by decide) pop3_cert_s3 pop3_cert_s3_p
          (by
            rw [hrf5, hrf4, hrf3, hrf2, hrf1]
            rf_norm [h10, h64i]
            exact hzAddr)
          (by omega) (by omega) hzAl (by
            rw [hdm5]
            fperm hdm4)
          fun dm6 hdm6 => ⟨⟨wordsAt 0x0f70#32 rNext ⋆ wordsAt 0x0f90#32 dNext ⋆
            wordsAt 0x0fb0#32 _ ⋆ R, fperm% hdm6⟩, ?_⟩
        rw [h13_5] at hdm6
        have hro6 : RodataInv dm6 := ⟨wordsAt 0x0f70#32 rNext ⋆ wordsAt 0x0f90#32 dNext ⋆
          wordsAt 0x0fb0#32 zNext ⋆ R, fperm% hdm6⟩
        refine aluBlockPure_sound (block := pop3Inc) hro6 pop3_cert_inc ?_
        rw [show blockBytes pop3Inc = 4 by decide]
        refine pure_step_branch (sz := 2) (op := .BNE .x11 .x0 (.int64 (-16)))
          (taken := false) (tgt := 0x0e88) (by decide) hro6 pop3_cert_bne pop3_cert_bne_p
          ⟨.x11, .x0, Or.inr (Or.inl ⟨rfl, by
            rw [h11Dec, show (evalAluBlock 0x0e94 pop3Inc ks5.data.regs).get .x0 = 0#32 from by
              rf_norm [pop3Inc]]
            decide⟩)⟩
          (fun h => absurd h (by decide))
          (.done _ ⟨rfl, ⟨hspInc, fperm% hdm6⟩,
            by
              dsimp only [L6]
              simp only [List.cons_append, List.nil_append]⟩)
      rw [ms_eta hpc5] at hev6
      obtain ⟨c6, sh6, ks6, hEx6, hrel6, hloc6, hro6, hpc6, ⟨hsp6, hdm6⟩, hfif6, _, _⟩ :=
        phaseB_pure_lift hrel5 hloc5 hro5 hev6
      dsimp only at hsp6 hdm6
      have hExAll := phaseB_seq hEx15 hEx6
      rw [show fetchPcsOfLeak [.fetch 0x0e8a#32 2, .store (0x0f70#32 + BitVec.ofNat 32
        (4 * i)) .W32] =
          [0x0e8a#32] from rfl,
        show fetchPcsOfLeak [.fetch 0x0e8e#32 2, .store (0x0f90#32 + BitVec.ofNat 32
          (4 * i)) .W32] =
          [0x0e8e#32] from rfl,
        show fetchPcsOfLeak L6 = [0x0e92#32, 0x0e94#32, 0x0e96#32, 0x0e98#32] from rfl] at hExAll
      change ∀ clks, clks.length = (List.replicate 1
          [0x0e88#32, 0x0e8a#32, 0x0e8c#32, 0x0e8e#32, 0x0e90#32, 0x0e92#32, 0x0e94#32,
           0x0e96#32, 0x0e98#32]).flatten.length →
        PhaseBExec core sh clks c6 sh6 _ (List.replicate 1
          [0x0e88#32, 0x0e8a#32, 0x0e8c#32, 0x0e8e#32, 0x0e90#32, 0x0e92#32, 0x0e94#32,
           0x0e96#32, 0x0e98#32]).flatten at hExAll
      have hi7 : i + 1 = 8 := by omega
      rw [hi7, List.take_of_length_le (by simp [hrC]), List.take_of_length_le (by omega)] at hrP'
      rw [hi7, List.take_of_length_le (by simp [hdC]), List.take_of_length_le (by omega)] at hdP'
      rw [hi7, List.take_of_length_le (by simp [hzC]), List.take_of_length_le (by omega)] at hzP'
      dsimp only [rNext, dNext, zNext] at hdm6
      rw [hrP', hdP', hzP'] at hdm6
      exact ⟨c6, sh6, ks6, _, hExAll, hrel6, hloc6, hro6, hpc6, hsp6, hdm6,
        by rw [hfif6, hfo_5 0 (by decide), hfif4, hfo_3 0 (by decide), hfif2, hfo_1 0 (by decide),
          hf0],
        by rw [hfif6, hfo_5 1 (by decide), hfif4, hfo_3 1 (by decide), hfif2, hf1_1, hi7,
          List.drop_of_length_le (by omega)],
        by rw [hfif6, hfo_5 2 (by decide), hfif4, hf2_3, hi7, List.drop_of_length_le (by omega)],
        by rw [hfif6, hf3_5, hi7, List.drop_of_length_le (by omega)]⟩
    | succ m' =>
      have hne0 : (BitVec.ofNat 32 (m' + 1) != 0#32) = true := by
        have hm8 : m' + 1 ≤ 8 := by omega
        match m', hm8 with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide
      let L6 : LeakTrace 32 :=
        [.fetch 0x0e92#32 2, .store (0x0fb0#32 + BitVec.ofNat 32 (4 * i)) .W32] ++
        aluBlockLeak 0x0e94 pop3Inc ++ [.fetch 0x0e98#32 2, .branch true]
      have hev6 : Eventually byteStepCTPure
          (fun st => st.ms.pc = Int64.ofNat 0x0e88 ∧
            (st.ms.data.regs.get .x2 = 0x0f70#32 ∧
             st.ms.data.regs.get .x10 = 0x0f70#32 + BitVec.ofNat 32 (4 * (i + 1)) ∧
             st.ms.data.regs.get .x11 = BitVec.ofNat 32 (m' + 1) ∧
             (st.ms.data.dmem =⋆ wordsAt 0x0f70#32 rNext ⋆ wordsAt 0x0f90#32 dNext ⋆
               wordsAt 0x0fb0#32 zNext ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
            st.leak = L6)
          ⟨{ data := ks5.data, pc := Int64.ofNat 0x0e92 }, []⟩ := by
        refine pure_step_sw (sz := 2) (rs2 := .x13) (rs1 := .x10) (imm := 64)
          (base := 0x0fb0#32) (ws := zCur)
          (R := wordsAt 0x0f70#32 rNext ⋆ wordsAt 0x0f90#32 dNext ⋆
            wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := i)
          (by decide) pop3_cert_s3 pop3_cert_s3_p
          (by
            rw [hrf5, hrf4, hrf3, hrf2, hrf1]
            rf_norm [h10, h64i]
            exact hzAddr)
          (by omega) (by omega) hzAl (by
            rw [hdm5]
            fperm hdm4)
          fun dm6 hdm6 => ⟨⟨wordsAt 0x0f70#32 rNext ⋆ wordsAt 0x0f90#32 dNext ⋆
            wordsAt 0x0fb0#32 _ ⋆ R, fperm% hdm6⟩, ?_⟩
        rw [h13_5] at hdm6
        have hro6 : RodataInv dm6 := ⟨wordsAt 0x0f70#32 rNext ⋆ wordsAt 0x0f90#32 dNext ⋆
          wordsAt 0x0fb0#32 zNext ⋆ R, fperm% hdm6⟩
        refine aluBlockPure_sound (block := pop3Inc) hro6 pop3_cert_inc ?_
        rw [show blockBytes pop3Inc = 4 by decide]
        refine pure_step_branch (sz := 2) (op := .BNE .x11 .x0 (.int64 (-16)))
          (taken := true) (tgt := 0x0e88) (by decide) hro6 pop3_cert_bne pop3_cert_bne_p
          ⟨.x11, .x0, Or.inr (Or.inl ⟨rfl, by
            rw [h11Dec, show (evalAluBlock 0x0e94 pop3Inc ks5.data.regs).get .x0 = 0#32 from by
              rf_norm [pop3Inc]]
            exact hne0.symm⟩)⟩
          (fun _ => ⟨by decide, by decide, by decide⟩)
          (.done _ ⟨rfl, ⟨hspInc, h10Inc, h11Dec, fperm% hdm6⟩,
            by
              dsimp only [L6]
              simp only [List.cons_append, List.nil_append]⟩)
      rw [ms_eta hpc5] at hev6
      obtain ⟨c6, sh6, ks6, hEx6, hrel6, hloc6, hro6, hpc6, ⟨hsp6, h10_6, h11_6, hdm6⟩, hfif6, _,
        _⟩ :=
        phaseB_pure_lift hrel5 hloc5 hro5 hev6
      dsimp only at hsp6 h10_6 h11_6 hdm6
      obtain ⟨cF, shF, ksF, opsF, hExF, hrelF, hlocF, hroF, hpcF, hspF, hdmF,
        hf0F, hf1F, hf2F, hf3F⟩ :=
        ih (i + 1) c6 sh6 ks6 rNext dNext zNext (by omega) (by omega)
          (by simp [rNext, hrC]) (by simp [dNext, hdC]) (by simp [zNext, hzC]) hrP' hdP' hzP'
          hrel6 hloc6 hro6 hpc6 hsp6 h10_6 h11_6
          (by rw [hfif6, hfo_5 0 (by decide), hfif4, hfo_3 0 (by decide), hfif2, hfo_1 0 (by
            decide), hf0])
          (by rw [hfif6, hfo_5 1 (by decide), hfif4, hfo_3 1 (by decide), hfif2, hf1_1])
          (by rw [hfif6, hfo_5 2 (by decide), hfif4, hf2_3])
          (by rw [hfif6, hf3_5]) hdm6
      have hExAll := phaseB_seq (phaseB_seq hEx15 hEx6) hExF
      rw [show fetchPcsOfLeak [.fetch 0x0e8a#32 2, .store (0x0f70#32 + BitVec.ofNat 32
        (4 * i)) .W32] =
          [0x0e8a#32] from rfl,
        show fetchPcsOfLeak [.fetch 0x0e8e#32 2, .store (0x0f90#32 + BitVec.ofNat 32
          (4 * i)) .W32] =
          [0x0e8e#32] from rfl,
        show fetchPcsOfLeak L6 = [0x0e92#32, 0x0e94#32, 0x0e96#32, 0x0e98#32] from rfl] at hExAll
      rw [show ((([0x0e88#32] ++ [0x0e8a#32]) ++ ([0x0e8c#32] ++ [0x0e8e#32])) ++ [0x0e90#32]) ++
          [0x0e92#32, 0x0e94#32, 0x0e96#32, 0x0e98#32] ++
          (List.replicate (m' + 1) [0x0e88#32, 0x0e8a#32, 0x0e8c#32, 0x0e8e#32, 0x0e90#32,
            0x0e92#32, 0x0e94#32, 0x0e96#32, 0x0e98#32]).flatten =
          (List.replicate (m' + 1 + 1) [0x0e88#32, 0x0e8a#32, 0x0e8c#32, 0x0e8e#32, 0x0e90#32,
            0x0e92#32, 0x0e94#32, 0x0e96#32, 0x0e98#32]).flatten from by
        rw [List.replicate_succ, List.flatten_cons]
        rfl] at hExAll
      exact ⟨cF, shF, ksF, _, hExAll, hrelF, hlocF, hroF, hpcF, hspF, hdmF, hf0F, hf1F, hf2F, hf3F⟩

/-! ## 5. Epilogue Push Loop (`0x0ebc..0x0ec6`: Push `s` to FIFO 2) -/

private theorem epi_cert_lw : phaseBFetchDecodeFast 0x0ebc =
    some (2, ⟨.LW .x14 ⟨.x10, .int64 0⟩⟩) := by decide
private theorem epi_cert_lw_p : checkPureAndPrecondAtPc (BitVec.ofNat 32 0x0ebc) = true := by decide
private theorem epi_cert_push : checkPhaseBIoAdd 0x0ebe 2 (fifoReg 2) .x0 .x14 = true := by decide
private noncomputable def epiPushInc : List (Nat × Instr) := [
  (2, ⟨.ADDI .x10 .x10 (.int64 4)⟩),
  (2, ⟨.ADDI .x11 .x11 (.int64 (-1))⟩)
]
private theorem epi_cert_inc : checkPhaseBAluBlock 0x0ec0 epiPushInc = true := by decide
private theorem epi_cert_bne : phaseBFetchDecodeFast 0x0ec4 =
    some (2, ⟨.BNE .x11 .x0 (.int64 (-8))⟩) := by decide
private theorem epi_cert_bne_p : checkPureAndPrecondAtPc (BitVec.ofNat 32 0x0ec4) = true := by
  decide

private theorem epi_push_loop {sWs : List (BitVec 32)} {R : Mem 32 → Prop} (hsL : sWs.length = 8) :
    ∀ (rem i : Nat) (core : BioCoreState) (sh : BioSharedState) (ks : MachineState 32),
      1 ≤ rem → i + rem = 8 →
      BioKrakenRelScratch 0 phaseBTextImg 0#32 core sh ks →
      BioLocalSramDom ks.data.dmem → RodataInv ks.data.dmem →
      ks.pc = Int64.ofNat 0x0ebc →
      ks.data.regs.get .x2 = 0x0f70#32 →
      ks.data.regs.get .x10 = 0x0f90#32 + BitVec.ofNat 32 (4 * i) →
      ks.data.regs.get .x11 = BitVec.ofNat 32 rem →
      (sh.fifos.get 2).entries = sWs.take i →
      (ks.data.dmem =⋆ wordsAt 0x0f90#32 sWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) →
      ∃ (core' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32) (ops : List BioIoOp),
        (∀ clks, clks.length = ((List.replicate rem
            [0x0ebc#32, 0x0ebe#32, 0x0ec0#32, 0x0ec2#32, 0x0ec4#32]).flatten).length →
          PhaseBExec core sh clks core' sh' ops
            (List.replicate rem [0x0ebc#32, 0x0ebe#32, 0x0ec0#32, 0x0ec2#32, 0x0ec4#32]).flatten) ∧
        BioKrakenRelScratch 0 phaseBTextImg 0#32 core' sh' ks' ∧
        BioLocalSramDom ks'.data.dmem ∧ RodataInv ks'.data.dmem ∧
        ks'.pc = Int64.ofNat 0x0ec6 ∧
        ks'.data.dmem = ks.data.dmem ∧
        ks'.data.regs.get .x2 = 0x0f70#32 ∧
        ks'.data.regs.get .x13 = ks.data.regs.get .x13 ∧
        (sh'.fifos.get 2).entries = sWs ∧
        (∀ f : FifoId, f ≠ 2 → sh'.fifos.get f = sh.fifos.get f) := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ _ _ h
    omega
  | succ m ih =>
    intro i core sh ks _ hi hrel hloc hro hpc hsp h10 h11 hf2 hmem
    have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have hsAl : isAligned .W32 (0x0f90#32 + BitVec.ofNat 32 (4 * i)) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    have hev1 : Eventually byteStepCTPure
        (fun st => st.ms.pc = Int64.ofNat 0x0ebe ∧
          (st.ms.data.dmem = ks.data.dmem ∧
           st.ms.data.regs = ks.data.regs.set .x14 (sWs[i]'(by omega))) ∧
          st.leak = [.fetch 0x0ebc#32 2, .load (0x0f90#32 + BitVec.ofNat 32 (4 * i)) .W32])
        ⟨{ data := ks.data, pc := Int64.ofNat 0x0ebc }, []⟩ := by
      refine pure_step_lw (sz := 2) (rd := .x14) (rs1 := .x10) (imm := 0)
        (base := 0x0f90#32) (ws := sWs) (R := wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := i)
        (by decide) hro epi_cert_lw epi_cert_lw_p (by rw [h10, h0i, BitVec.add_zero])
        (by omega) (by omega) hsAl (fperm% hmem) (.done _ ⟨rfl, ⟨rfl, rfl⟩, rfl⟩)
    rw [ms_eta hpc] at hev1
    obtain ⟨c1, sh1, ks1, hEx1, hrel1, hloc1, hro1, hpc1, ⟨hdm1, hrf1⟩, hfif1, _, _⟩ :=
      phaseB_pure_lift hrel hloc hro hev1
    dsimp only at hdm1 hrf1
    obtain ⟨c2, sh2, ks2, hEx2, hrel2, hloc2, hro2, hpc2, hdm2, hrf2, hf2_2, hfo_2⟩ :=
      phaseB_push_ex (off := 0x0ebe) (sz := 2) (fid := 2) (rs := .x14) hrel1 hloc1 hro1 hpc1
        (by decide) epi_cert_push (by decide)
        (fifo_writable_of_lt (by
          rw [hfif1, hf2, List.length_take_of_le (by omega)]
          omega))
    have hf2Next : (sh2.fifos.get 2).entries = sWs.take (i + 1) := by
      rw [hf2_2, hfif1, hf2, hrf1]
      have h14 : (ks.data.regs.set .x14 (sWs[i]'(by omega))).get .x14 = sWs[i]'(by omega) := by
        rf_norm
      rw [h14, List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
    have hspInc : (evalAluBlock 0x0ec0 epiPushInc ks2.data.regs).get .x2 = 0x0f70#32 := by
      dsimp only [epiPushInc]
      rw [hrf2, hrf1]
      rf_norm [hsp]
    have h13Inc : (evalAluBlock 0x0ec0 epiPushInc ks2.data.regs).get .x13 =
      ks.data.regs.get .x13 := by
      dsimp only [epiPushInc]
      rw [hrf2, hrf1]
      rf_norm
    have h10Inc : (evalAluBlock 0x0ec0 epiPushInc ks2.data.regs).get .x10 =
        0x0f90#32 + BitVec.ofNat 32 (4 * (i + 1)) := by
      dsimp only [epiPushInc]
      rw [hrf2, hrf1]
      rf_norm [h10]
      exact bv32_addr_step4_drv 0x0f90#32 i
    have h11Dec : (evalAluBlock 0x0ec0 epiPushInc ks2.data.regs).get .x11 = BitVec.ofNat 32 m := by
      dsimp only [epiPushInc]
      rw [hrf2, hrf1]
      rf_norm [h11]
      exact bv32_add_neg1_eq (by omega) (by omega)
    cases m with
    | zero =>
      have hev3 : Eventually byteStepCTPure
          (fun st => st.ms.pc = Int64.ofNat 0x0ec6 ∧
            (st.ms.data.dmem = ks2.data.dmem ∧
             st.ms.data.regs.get .x2 = 0x0f70#32 ∧
             st.ms.data.regs.get .x13 = ks.data.regs.get .x13) ∧
            st.leak = [.fetch 0x0ec0#32 2, .fetch 0x0ec2#32 2, .fetch 0x0ec4#32 2, .branch false])
          ⟨{ data := ks2.data, pc := Int64.ofNat 0x0ec0 }, []⟩ := by
        refine aluBlockPure_sound (block := epiPushInc) hro2 epi_cert_inc ?_
        rw [show blockBytes epiPushInc = 4 by decide]
        refine pure_step_branch (sz := 2) (op := .BNE .x11 .x0 (.int64 (-8)))
          (taken := false) (tgt := 0x0ebc) (by decide) hro2 epi_cert_bne epi_cert_bne_p
          ⟨.x11, .x0, Or.inr (Or.inl ⟨rfl, by
            rw [h11Dec, show (evalAluBlock 0x0ec0 epiPushInc ks2.data.regs).get .x0 = 0#32 from by
              rf_norm [epiPushInc]]
            decide⟩)⟩
          (fun h => absurd h (by decide)) (.done _ ⟨rfl, ⟨rfl, hspInc, h13Inc⟩, rfl⟩)
      rw [ms_eta hpc2] at hev3
      obtain ⟨c3, sh3, ks3, hEx3, hrel3, hloc3, hro3, hpc3, ⟨hdm3, hsp3, h13_3⟩, hfif3, _, _⟩ :=
        phaseB_pure_lift hrel2 hloc2 hro2 hev3
      dsimp only at hdm3 hsp3 h13_3
      have hExAll := phaseB_seq (phaseB_seq hEx1 hEx2) hEx3
      rw [show fetchPcsOfLeak [.fetch 0x0ebc#32 2, .load (0x0f90#32 + BitVec.ofNat 32
        (4 * i)) .W32] =
          [0x0ebc#32] from rfl,
        show fetchPcsOfLeak [.fetch 0x0ec0#32 2, .fetch 0x0ec2#32 2, .fetch 0x0ec4#32 2,
          .branch false] = [0x0ec0#32, 0x0ec2#32, 0x0ec4#32] from rfl] at hExAll
      change ∀ clks, clks.length = (List.replicate 1
          [0x0ebc#32, 0x0ebe#32, 0x0ec0#32, 0x0ec2#32, 0x0ec4#32]).flatten.length →
        PhaseBExec core sh clks c3 sh3 _ (List.replicate 1
          [0x0ebc#32, 0x0ebe#32, 0x0ec0#32, 0x0ec2#32, 0x0ec4#32]).flatten at hExAll
      exact ⟨c3, sh3, ks3, _, hExAll, hrel3, hloc3, hro3, hpc3, hdm3.trans (hdm2.trans hdm1),
        hsp3, h13_3, by rw [hfif3, hf2Next, show i + 1 = 8 by omega, List.take_of_length_le (by
          omega)],
        fun f hf => by rw [hfif3, hfo_2 f hf, hfif1]⟩
    | succ m' =>
      have hne0 : (BitVec.ofNat 32 (m' + 1) != 0#32) = true := by
        have hm8 : m' + 1 ≤ 8 := by omega
        match m', hm8 with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide
      have hev3 : Eventually byteStepCTPure
          (fun st => st.ms.pc = Int64.ofNat 0x0ebc ∧
            (st.ms.data.dmem = ks2.data.dmem ∧
             st.ms.data.regs.get .x2 = 0x0f70#32 ∧
             st.ms.data.regs.get .x10 = 0x0f90#32 + BitVec.ofNat 32 (4 * (i + 1)) ∧
             st.ms.data.regs.get .x11 = BitVec.ofNat 32 (m' + 1) ∧
             st.ms.data.regs.get .x13 = ks.data.regs.get .x13) ∧
            st.leak = [.fetch 0x0ec0#32 2, .fetch 0x0ec2#32 2, .fetch 0x0ec4#32 2, .branch true])
          ⟨{ data := ks2.data, pc := Int64.ofNat 0x0ec0 }, []⟩ := by
        refine aluBlockPure_sound (block := epiPushInc) hro2 epi_cert_inc ?_
        rw [show blockBytes epiPushInc = 4 by decide]
        refine pure_step_branch (sz := 2) (op := .BNE .x11 .x0 (.int64 (-8)))
          (taken := true) (tgt := 0x0ebc) (by decide) hro2 epi_cert_bne epi_cert_bne_p
          ⟨.x11, .x0, Or.inr (Or.inl ⟨rfl, by
            rw [h11Dec, show (evalAluBlock 0x0ec0 epiPushInc ks2.data.regs).get .x0 = 0#32 from by
              rf_norm [epiPushInc]]
            exact hne0.symm⟩)⟩
          (fun _ => ⟨by decide, by decide, by decide⟩)
          (.done _ ⟨rfl, ⟨rfl, hspInc, h10Inc, h11Dec, h13Inc⟩, rfl⟩)
      rw [ms_eta hpc2] at hev3
      obtain ⟨c3, sh3, ks3, hEx3, hrel3, hloc3, hro3, hpc3,
        ⟨hdm3, hsp3, h10_3, h11_3, h13_3⟩, hfif3, _, _⟩ :=
        phaseB_pure_lift hrel2 hloc2 hro2 hev3
      dsimp only at hdm3 hsp3 h10_3 h11_3 h13_3
      obtain ⟨cF, shF, ksF, opsF, hExF, hrelF, hlocF, hroF, hpcF, hdmF, hspF, h13F, hf2F, hfoF⟩ :=
        ih (i + 1) c3 sh3 ks3 (by omega) (by omega) hrel3 hloc3 hro3 hpc3 hsp3 h10_3 h11_3
          (by
            rw [hfif3]
            exact hf2Next) (by
              rw [hdm3, hdm2, hdm1]
              exact hmem)
      have hExAll := phaseB_seq (phaseB_seq (phaseB_seq hEx1 hEx2) hEx3) hExF
      rw [show fetchPcsOfLeak [.fetch 0x0ebc#32 2, .load (0x0f90#32 + BitVec.ofNat 32
        (4 * i)) .W32] =
          [0x0ebc#32] from rfl,
        show fetchPcsOfLeak [.fetch 0x0ec0#32 2, .fetch 0x0ec2#32 2, .fetch 0x0ec4#32 2,
          .branch true] = [0x0ec0#32, 0x0ec2#32, 0x0ec4#32] from rfl] at hExAll
      rw [show [0x0ebc#32] ++ [0x0ebe#32] ++ [0x0ec0#32, 0x0ec2#32, 0x0ec4#32] ++
          (List.replicate (m' + 1) [0x0ebc#32, 0x0ebe#32, 0x0ec0#32, 0x0ec2#32,
            0x0ec4#32]).flatten =
          (List.replicate (m' + 1 + 1)
            [0x0ebc#32, 0x0ebe#32, 0x0ec0#32, 0x0ec2#32, 0x0ec4#32]).flatten from by
        rw [List.replicate_succ, List.flatten_cons]
        rfl] at hExAll
      exact ⟨cF, shF, ksF, _, hExAll, hrelF, hlocF, hroF, hpcF,
        hdmF.trans (hdm3.trans (hdm2.trans hdm1)),
        hspF, h13F.trans h13_3, hf2F, fun f hf => by rw [hfoF f hf, hfif3, hfo_2 f hf, hfif1]⟩

/-! ## 6. Top-Level Zero-Kraken Full-Binary Execution Theorem (`phaseB_full_exec`) -/

private noncomputable def proSetupBlk : List (Nat × Instr) := [
  (2, ⟨.ADDI .x2 .x2 (.int64 (-240))⟩),
  (4, ⟨.LUI .x11 (.int64 1)⟩),
  (4, ⟨.ADDI .x11 .x11 (.int64 (-292))⟩),
  (2, ⟨.ADD .x10 .x0 .x2⟩),
  (2, ⟨.ADDI .x12 .x0 (.int64 8)⟩)
]

private noncomputable def pop3SetupBlk : List (Nat × Instr) := [
  (2, ⟨.ADDI .x2 .x2 (.int64 96)⟩),
  (2, ⟨.ADD .x10 .x0 .x2⟩),
  (2, ⟨.ADDI .x11 .x0 (.int64 8)⟩)
]

private noncomputable def mac1SetupBlk : List (Nat × Instr) := [
  (2, ⟨.ADDI .x10 .x2 (.int64 32)⟩),
  (2, ⟨.ADD .x11 .x0 .x2⟩),
  (2, ⟨.ADDI .x12 .x2 (.int64 32)⟩),
  (2, ⟨.ADDI .x13 .x2 (.int64 64)⟩)
]

private noncomputable def mac2SetupBlk : List (Nat × Instr) := [
  (2, ⟨.ADDI .x10 .x2 (.int64 32)⟩),
  (2, ⟨.ADDI .x11 .x2 (.int64 96)⟩),
  (2, ⟨.ADDI .x12 .x2 (.int64 32)⟩),
  (2, ⟨.ADDI .x13 .x0 (.int64 0)⟩)
]

private noncomputable def epiDeltaBlk : List (Nat × Instr) := [
  (2, ⟨.SUB .x13 .x13 .x14⟩),
  (2, ⟨.SLLI .x13 .x13 2⟩),
  (2, ⟨.SRLI .x13 .x13 2⟩),
  (2, ⟨.ADDI .x10 .x2 (.int64 32)⟩),
  (2, ⟨.ADDI .x11 .x0 (.int64 8)⟩)
]

private theorem drv_cert_start : checkPhaseBAluBlock 0x0000 [(4, ⟨.LUI .x2 (.int64 1)⟩)] =
  true := by decide
private theorem drv_cert_jmain : phaseBFetchDecodeFast 0x0004 =
    some (4, ⟨.JAL .x0 (.int64 3400)⟩) := by decide
private theorem drv_cert_jmain_p : checkPureAndPrecondAtPc (BitVec.ofNat 32 0x0004) = true := by
  decide
private theorem drv_cert_pro : checkPhaseBAluBlock 0x0d4c proSetupBlk = true := by decide
private theorem drv_cert_z1 : phaseBFetchDecodeFast 0x0d6a =
    some (2, ⟨.SW .x0 ⟨.x2, .int64 32⟩⟩) := by decide
private theorem drv_cert_z1_p : checkPureAndPrecondAtPc (BitVec.ofNat 32 0x0d6a) = true := by decide
private theorem drv_cert_z2 : phaseBFetchDecodeFast 0x0d6c =
    some (2, ⟨.SW .x0 ⟨.x2, .int64 104⟩⟩) := by decide
private theorem drv_cert_z2_p : checkPureAndPrecondAtPc (BitVec.ofNat 32 0x0d6c) = true := by decide
private theorem drv_cert_clk1 : checkPhaseBIoAdd 0x0d6e 2 .x13 .x0 .x31 = true := by decide
private theorem drv_cert_pop3s : checkPhaseBAluBlock 0x0e82 pop3SetupBlk = true := by decide
private theorem drv_cert_m1s : checkPhaseBAluBlock 0x0e9a mac1SetupBlk = true := by decide
private theorem drv_cert_m1j : phaseBFetchDecodeFast 0x0ea2 =
    some (2, ⟨.JAL .x1 (.int64 (-550))⟩) := by decide
private theorem drv_cert_m1j_p : checkPureAndPrecondAtPc (BitVec.ofNat 32 0x0ea2) = true := by
  decide
private theorem drv_cert_m2s : checkPhaseBAluBlock 0x0ea4 mac2SetupBlk = true := by decide
private theorem drv_cert_m2j : phaseBFetchDecodeFast 0x0eac =
    some (2, ⟨.JAL .x1 (.int64 (-560))⟩) := by decide
private theorem drv_cert_m2j_p : checkPureAndPrecondAtPc (BitVec.ofNat 32 0x0eac) = true := by
  decide
private theorem drv_cert_clk2 : checkPhaseBIoAdd 0x0eae 2 .x13 .x0 .x31 = true := by decide
private theorem drv_cert_lwcyc : phaseBFetchDecodeFast 0x0eb0 =
    some (2, ⟨.LW .x14 ⟨.x2, .int64 136⟩⟩) := by decide
private theorem drv_cert_lwcyc_p : checkPureAndPrecondAtPc (BitVec.ofNat 32 0x0eb0) = true := by
  decide
private theorem drv_cert_delta : checkPhaseBAluBlock 0x0eb2 epiDeltaBlk = true := by decide
private theorem drv_cert_pcyc : checkPhaseBIoAdd 0x0ec6 2 (fifoReg 3) .x0 .x13 = true := by decide
private theorem drv_cert_spfin : checkPhaseBAluBlock 0x0ec8
    [(2, ⟨.ADDI .x2 .x2 (.int64 144)⟩)] = true := by decide

private theorem phaseB_prologue_exec
    {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {kWs rWs dWs zWs : List (BitVec 32)}
    (hkL : kWs.length = 8)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none) (hpc : core₀.pc = 0#32)
    (him : PhaseBImemLoaded sh₀.imems)
    (hf0 : (sh₀.fifos.get 0).entries = kWs)
    (hf1 : (sh₀.fifos.get 1).entries = rWs)
    (hf2 : (sh₀.fifos.get 2).entries = dWs)
    (hf3 : (sh₀.fifos.get 3).entries = zWs)
    (clksPre : List (BitVec 30)) (hlenPre : clksPre.length = phaseBPreStartClkPcs.length)
    (clkStart : BitVec 30) :
    ∃ (c4 : BioCoreState) (sh3 : BioSharedState) (ks4 : MachineState 32) (opsPre : List BioIoOp)
      (pad0 stk4 f1Ws d0Ws d1Ws eWs metaWs pad1 : List (BitVec 32)),
      PhaseBExec core₀ sh₀ (clksPre ++ [clkStart]) c4 sh3 opsPre
        (phaseBPreStartClkPcs ++ [0x0d6e#32]) ∧
      BioKrakenRelScratch 0 phaseBTextImg 0#32 c4 sh3 ks4 ∧
      BioLocalSramDom ks4.data.dmem ∧ RodataInv ks4.data.dmem ∧
      ks4.pc = Int64.ofNat 0x0d70 ∧
      ks4.data.regs.get .x2 = 0x0f10#32 ∧
      ks4.data.regs.get .x13 = (0#2 : BitVec 2) ++ clkStart ∧
      pad0.length = 1 ∧ stk4.length = 4 ∧ f1Ws.length = 9 ∧
      d0Ws.length = 8 ∧ d1Ws.length = 8 ∧ eWs.length = 8 ∧
      metaWs.length = 8 ∧ pad1.length = 1 ∧
      (ks4.data.dmem =⋆ phaseAFrame stk4 (phaseBNWords ++ [0#32]) f1Ws (kWs ++ [0#32])
        d0Ws d1Ws eWs metaWs pad1 ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆
        wordsAt 0x0efc#32 pad0) ∧
      (sh3.fifos.get 0).entries = [] ∧
      (sh3.fifos.get 1).entries = rWs ∧
      (sh3.fifos.get 2).entries = dWs ∧
      (sh3.fifos.get 3).entries = zWs := by
  obtain ⟨hrel₀, hloc₀, hro₀, pad0, stk4, f0Ws, f1Ws, gWs, d0Ws, d1Ws, eWs, metaWs, pad1,
    hpad0L, hstkL, hf0L, hf1L, hgL, hd0L, hd1L, heL, hmetaL, hpad1L, hmem₀⟩ :=
    phaseB_init_scratch hnt hnp hpc him
  let allWs := readBioWords 0 sh₀ 0x0ecc#32 77
  let dmem₀ := (words32ToBytes allWs).At 0x0ecc#32
  let ks₀ : MachineState 32 :=
    ⟨{ regs := core₀.toScratchRegFile, dmem := dmem₀, csrs := {} }, Int64.ofNat 0⟩
  let Lstart : LeakTrace 32 :=
    [.fetch 0x0000#32 4, .fetch 0x0004#32 4, .jump] ++ aluBlockLeak 0x0d4c proSetupBlk
  have hevStart : Eventually byteStepCTPure
      (fun st => st.ms.pc = Int64.ofNat 0x0d5a ∧
        (st.ms.data.dmem = ks₀.data.dmem ∧
         st.ms.data.regs.get .x2 = 0x0f10#32 ∧
         st.ms.data.regs.get .x10 = 0x0f10#32 ∧
         st.ms.data.regs.get .x11 = 0x0edc#32 ∧
         st.ms.data.regs.get .x12 = 8#32) ∧
        st.leak = Lstart)
      ⟨{ data := ks₀.data, pc := Int64.ofNat 0 }, []⟩ := by
    refine aluBlockPure_bind_drv (block := [(4, ⟨.LUI .x2 (.int64 1)⟩)]) hro₀ drv_cert_start
      (P := fun rf => rf.get .x2 = 0x1000#32) (by
        rf_norm
        decide) fun rfA hrfA => ?_
    rw [show blockBytes [(4, ⟨.LUI .x2 (.int64 1)⟩)] = 4 by decide]
    refine pure_step_jal (sz := 4) (tgt := 0x0d4c) (rd := .x0) (imm := 3400)
      (by decide) (by exact hro₀) drv_cert_jmain drv_cert_jmain_p (by decide) (by decide) (by
        decide) ?_
    refine aluBlockPure_bind_drv (block := proSetupBlk) hro₀ drv_cert_pro
      (P := fun rf => rf.get .x2 = 0x0f10#32 ∧ rf.get .x10 = 0x0f10#32 ∧
        rf.get .x11 = 0x0edc#32 ∧ rf.get .x12 = 8#32)
      ⟨(by
        rf_norm [proSetupBlk, hrfA]
        decide),
       by
         rf_norm [proSetupBlk, hrfA]
         decide,
       by
         rf_norm [proSetupBlk]
         decide,
       by
         rf_norm [proSetupBlk]
         decide⟩
      fun rfB ⟨hb2, hb10, hb11, hb12⟩ => ?_
    rw [show blockBytes proSetupBlk = 14 by decide]
    exact .done _ ⟨rfl, ⟨rfl, hb2, hb10, hb11, hb12⟩,
      by
        dsimp only [Lstart, aluBlockLeak]
        simp only [List.cons_append, List.nil_append]⟩
  obtain ⟨c1, sh1, ks1, hEx1, hrel1, hloc1, hro1, hpc1, ⟨hdm1, h1_2, h1_10, h1_11, h1_12⟩,
    hfif1, _, _⟩ := phaseB_pure_lift hrel₀ hloc₀ hro₀ hevStart
  dsimp only at hdm1 h1_2 h1_10 h1_11 h1_12
  let Rpro : Mem 32 → Prop :=
    wordsAt 0x0f00#32 stk4 ⋆ wordsAt 0x0f34#32 f1Ws ⋆ wordsAt 0x0f7c#32 d0Ws ⋆
    wordsAt 0x0f9c#32 d1Ws ⋆ wordsAt 0x0fbc#32 eWs ⋆ wordsAt 0x0fdc#32 metaWs ⋆
    wordsAt 0x0ffc#32 pad1 ⋆ wordsAt 0x0efc#32 pad0
  obtain ⟨c2, sh2, ks2, ops2, f0Mid, gMid, hEx2, hrel2, hloc2, hro2, hpc2, h2_2,
    hfMidL, hgMidL, hfMidT, hgMidT, hdm2, hf0_2, hfo_2⟩ :=
    pro_load_loop (kWs := kWs) (R := Rpro) hkL 8 0 c1 sh1 ks1 f0Ws gWs (by decide) rfl hf0L hgL
      rfl rfl hrel1 hloc1 hro1 hpc1 h1_2 (by
        rw [h1_10]
        decide) (by
          rw [h1_11]
          decide) h1_12
      (by
        rw [hfif1, hf0]
        rfl)
      (by
        rw [hdm1]
        dsimp only [phaseAFrame, Rpro] at hmem₀ ⊢
        fperm hmem₀)
  let f0Init := phaseBNWords ++ [0#32]
  let gInit := kWs ++ [0#32]
  have hf0SetEq : f0Mid.set 8 0#32 = f0Init := by
    apply List.ext_getElem (by simp [f0Init, hfMidL, phaseBNWords])
    intro j hj _
    by_cases h8 : j = 8
    · subst h8
      simp [f0Init, phaseBNWords]
    · have hj8 : j < 8 := by
        simp [hfMidL] at hj
        omega
      simp only [List.getElem_set_ne (by omega : 8 ≠ j), f0Init,
        List.getElem_append_left (show j < phaseBNWords.length by
          simp [phaseBNWords]
          omega)]
      have h := congrArg (fun l => l[j]?) hfMidT
      rw [List.getElem?_eq_getElem (by
        simp [hfMidL]
        omega),
        List.getElem?_eq_getElem (by
          simp [phaseBNWords]
          omega)] at h
      simpa [List.getElem_take] using Option.some.inj h
  have hgSetEq : gMid.set 8 0#32 = gInit := by
    apply List.ext_getElem (by simp [gInit, hgMidL, hkL])
    intro j hj _
    by_cases h8 : j = 8
    · subst h8
      simp [gInit, hkL]
    · have hj8 : j < 8 := by
        simp [hgMidL] at hj
        omega
      simp only [List.getElem_set_ne (by omega : 8 ≠ j), gInit,
        List.getElem_append_left (show j < kWs.length by omega)]
      have h := congrArg (fun l => l[j]?) hgMidT
      rw [List.getElem?_eq_getElem (by
        simp [hgMidL]
        omega),
        List.getElem?_eq_getElem (by
          simp [hkL]
          omega)] at h
      simpa [List.getElem_take] using Option.some.inj h
  have hevZero : Eventually byteStepCTPure
      (fun st => st.ms.pc = Int64.ofNat 0x0d6e ∧
        (st.ms.data.regs.get .x2 = 0x0f10#32 ∧
         (st.ms.data.dmem =⋆ phaseAFrame stk4 f0Init f1Ws gInit d0Ws d1Ws eWs metaWs pad1 ⋆
           wordsAt 0x0ecc#32 phaseBRodataWords ⋆ wordsAt 0x0efc#32 pad0)) ∧
        st.leak = [.fetch 0x0d6a#32 2, .store (0x0f10#32 + BitVec.ofNat 32 (4 * 8)) .W32,
                   .fetch 0x0d6c#32 2, .store (0x0f58#32 + BitVec.ofNat 32 (4 * 8)) .W32])
      ⟨{ data := ks2.data, pc := Int64.ofNat 0x0d6a }, []⟩ := by
    refine pure_step_sw (sz := 2) (rs2 := .x0) (rs1 := .x2) (imm := 32)
      (base := 0x0f10#32) (ws := f0Mid)
      (R := wordsAt 0x0f58#32 gMid ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ Rpro) (i := 8)
      (by decide) drv_cert_z1 drv_cert_z1_p (by
        rw [h2_2]
        decide)
      (by omega) (by omega) (by decide) (fperm% hdm2) fun dm2a hdm2a =>
      ⟨⟨wordsAt 0x0f10#32 _ ⋆ wordsAt 0x0f58#32 gMid ⋆ Rpro, fperm% hdm2a⟩, ?_⟩
    have hx0 : ks2.data.regs.get .x0 = 0#32 := by rf_norm
    rw [hx0, hf0SetEq] at hdm2a
    refine pure_step_sw (sz := 2) (rs2 := .x0) (rs1 := .x2) (imm := 104)
      (base := 0x0f58#32) (ws := gMid)
      (R := wordsAt 0x0f10#32 f0Init ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ Rpro) (i := 8)
      (by decide) drv_cert_z2 drv_cert_z2_p (by
        rw [h2_2]
        decide)
      (by omega) (by omega) (by decide) (fperm% hdm2a) fun dm2b hdm2b =>
      ⟨⟨wordsAt 0x0f10#32 f0Init ⋆ wordsAt 0x0f58#32 _ ⋆ Rpro, fperm% hdm2b⟩, ?_⟩
    rw [hx0, hgSetEq] at hdm2b
    exact .done _ ⟨rfl, ⟨h2_2, (by
      dsimp only [phaseAFrame, Rpro] at hdm2b ⊢
      fperm hdm2b)⟩, rfl⟩
  rw [ms_eta hpc2] at hevZero
  obtain ⟨c3, sh3, ks3, hEx3, hrel3, hloc3, hro3, hpc3, ⟨h3_2, hdm3⟩, hfif3, _, _⟩ :=
    phaseB_pure_lift hrel2 hloc2 hro2 hevZero
  dsimp only at h3_2 hdm3
  have hExPreAll := phaseB_seq (phaseB_seq hEx1 hEx2) hEx3
  rw [show fetchPcsOfLeak Lstart = [0x0000#32, 0x0004#32, 0x0d4c#32, 0x0d4e#32, 0x0d52#32,
      0x0d56#32, 0x0d58#32] from rfl,
    show fetchPcsOfLeak [.fetch 0x0d6a#32 2, .store (0x0f10#32 + BitVec.ofNat 32 (4 * 8)) .W32,
      .fetch 0x0d6c#32 2, .store (0x0f58#32 + BitVec.ofNat 32 (4 * 8)) .W32] =
      [0x0d6a#32, 0x0d6c#32] from rfl] at hExPreAll
  have hPrePcsEq : ([0x0000#32, 0x0004#32, 0x0d4c#32, 0x0d4e#32, 0x0d52#32, 0x0d56#32, 0x0d58#32] ++
      (List.replicate 8 [0x0d5a#32, 0x0d5c#32, 0x0d5e#32, 0x0d60#32, 0x0d62#32, 0x0d64#32,
        0x0d66#32, 0x0d68#32]).flatten) ++ [0x0d6a#32, 0x0d6c#32] = phaseBPreStartClkPcs := rfl
  rw [hPrePcsEq] at hExPreAll
  have hExPre : PhaseBExec core₀ sh₀ clksPre c3 sh3 _ phaseBPreStartClkPcs :=
    hExPreAll clksPre hlenPre
  let startCyc : BitVec 32 := 0#2 ++ clkStart
  obtain ⟨hExClk1, hrel4, hro4⟩ :=
    phaseB_step_cmv_clkRead (off := 0x0d6e) (sz := 2) (rd := .x13) clkStart
      hrel3 hro3 (corePc_of_rel_ofNat (by decide) hrel3 hpc3) drv_cert_clk1 (by decide) (by decide)
  let c4 : BioCoreState :=
    { c3 with pc := BitVec.ofNat 32 (0x0d6e + 2), regs := c3.regs.set .x13 startCyc }
  let ks4 : MachineState 32 :=
    ⟨{ ks3.data with regs := ks3.data.regs.set .x13 startCyc }, Int64.ofNat 0x0d70⟩
  exact ⟨c4, sh3, ks4, _, pad0, stk4, f1Ws, d0Ws, d1Ws, eWs, metaWs, pad1,
    hExPre.trans hExClk1, rel_pc_cast (by decide) hrel4, hloc3, hro4, rfl,
    by rf_norm [ks4, h3_2], by
      rf_norm [ks4]
      rfl,
    hpad0L, hstkL, hf1L, hd0L, hd1L, heL, hmetaL, hpad1L, hdm3,
    by rw [hfif3, hf0_2],
    by rw [hfif3, hfo_2 1 (by decide), hfif1, hf1],
    by rw [hfif3, hfo_2 2 (by decide), hfif1, hf2],
    by rw [hfif3, hfo_2 3 (by decide), hfif1, hf3]⟩

private theorem phaseB_epilogue_exec
    {c12 : BioCoreState} {sh12 : BioSharedState} {ks12 : MachineState 32}
    {sWs : List (BitVec 32)} {clkStart clkEnd clkHalt : BitVec 30} {clksPost : List (BitVec 30)}
    {R : Mem 32 → Prop}
    (hsL : sWs.length = 8) (hlenPost : clksPost.length = phaseBPostEndClkPcs.length)
    (hrel12 : BioKrakenRelScratch 0 phaseBTextImg 0#32 c12 sh12 ks12)
    (hloc12 : BioLocalSramDom ks12.data.dmem) (hro12 : RodataInv ks12.data.dmem)
    (hpc12 : ks12.pc = Int64.ofNat 0x0eae)
    (h12_2 : ks12.data.regs.get .x2 = 0x0f70#32)
    (hf0_12 : (sh12.fifos.get 0).entries = []) (hf1_12 : (sh12.fifos.get 1).entries = [])
    (hf2_12 : (sh12.fifos.get 2).entries = []) (hf3_12 : (sh12.fifos.get 3).entries = [])
    (hdm12 : ks12.data.dmem =⋆ wordsAt 0x0f90#32 sWs ⋆ wordsAt 0x0ff8#32 [0#2 ++ clkStart] ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) :
    ∃ (c17 : BioCoreState) (sh17 : BioSharedState) (opsPost : List BioIoOp),
      PhaseBExec c12 sh12 ([clkEnd] ++ clksPost ++ [clkHalt])
        { c17 with trapped := true } sh17 opsPost
        ([0x0eae#32] ++ phaseBPostEndClkPcs ++ [0x0eca#32]) ∧
      c17.pc = 0x0eca#32 ∧
      (sh17.fifos.get 0).entries = [] ∧ (sh17.fifos.get 1).entries = [] ∧
      (sh17.fifos.get 2).entries = sWs ∧
      (sh17.fifos.get 3).entries = [(0#2 : BitVec 2) ++ (clkEnd - clkStart)] := by
  let startCyc : BitVec 32 := 0#2 ++ clkStart
  let endCyc : BitVec 32 := 0#2 ++ clkEnd
  let cycDelta : BitVec 32 := (0#2 : BitVec 2) ++ (clkEnd - clkStart)
  obtain ⟨hExClk2, hrel13, hro13⟩ :=
    phaseB_step_cmv_clkRead (off := 0x0eae) (sz := 2) (rd := .x13) clkEnd
      hrel12 hro12 (corePc_of_rel_ofNat (by decide) hrel12 hpc12) drv_cert_clk2 (by decide) (by
        decide)
  let c13 : BioCoreState :=
    { c12 with pc := BitVec.ofNat 32 (0x0eae + 2), regs := c12.regs.set .x13 endCyc }
  let ks13 : MachineState 32 :=
    ⟨{ ks12.data with regs := ks12.data.regs.set .x13 endCyc }, Int64.ofNat 0x0eb0⟩
  have hrel13' : BioKrakenRelScratch 0 phaseBTextImg 0#32 c13 sh12 ks13 :=
    rel_pc_cast (by decide) hrel13
  let LepiS : LeakTrace 32 :=
    [.fetch 0x0eb0#32 2, .load (0x0ff8#32 + BitVec.ofNat 32 (4 * 0)) .W32] ++
    aluBlockLeak 0x0eb2 epiDeltaBlk
  have hevEpiS : Eventually byteStepCTPure
      (fun st => st.ms.pc = Int64.ofNat 0x0ebc ∧
        (st.ms.data.dmem = ks13.data.dmem ∧
         st.ms.data.regs.get .x2 = 0x0f70#32 ∧
         st.ms.data.regs.get .x10 = 0x0f90#32 ∧
         st.ms.data.regs.get .x11 = 8#32 ∧
         st.ms.data.regs.get .x13 = cycDelta) ∧
        st.leak = LepiS)
      ⟨ks13, []⟩ := by
    refine pure_step_lw (sz := 2) (rd := .x14) (rs1 := .x2) (imm := 136)
      (base := 0x0ff8#32) (ws := [startCyc])
      (R := wordsAt 0x0f90#32 sWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := 0)
      (by decide) hro13 drv_cert_lwcyc drv_cert_lwcyc_p
      (by
        rf_norm [ks13, h12_2]
        decide) (by simp) (by simp) (by decide)
      (by
        dsimp only [ks13, startCyc]
        fperm hdm12) ?_
    refine aluBlockPure_bind_drv (block := epiDeltaBlk) hro13 drv_cert_delta
      (P := fun rf => rf.get .x2 = 0x0f70#32 ∧ rf.get .x10 = 0x0f90#32 ∧
        rf.get .x11 = 8#32 ∧ rf.get .x13 = cycDelta)
      ⟨by rf_norm [epiDeltaBlk, ks13, h12_2],
       by
         rf_norm [epiDeltaBlk, ks13, h12_2]
         decide,
       by
         rf_norm [epiDeltaBlk, ks13]
         decide,
       by rf_norm [epiDeltaBlk, ks13, cycDelta, endCyc, startCyc]
          exact bv32_clk_delta clkEnd clkStart⟩
      fun rfE ⟨he2, he10, he11, he13⟩ => ?_
    rw [show blockBytes epiDeltaBlk = 10 by decide]
    exact .done _ ⟨rfl, ⟨rfl, he2, he10, he11, he13⟩,
      by
        dsimp only [LepiS]
        simp only [List.cons_append, List.nil_append]⟩
  obtain ⟨c14, sh14, ks14, hEx14, hrel14, hloc14, hro14, hpc14,
    ⟨hdm14, h14_2, h14_10, h14_11, h14_13⟩, hfif14, _, _⟩ :=
    phaseB_pure_lift hrel13' hloc12 hro13 hevEpiS
  dsimp only at hdm14 h14_2 h14_10 h14_11 h14_13
  obtain ⟨c15, sh15, ks15, ops15, hEx15, hrel15, hloc15, hro15, hpc15, _, h15_2, h15_13,
    hf2_15, hfo_15⟩ :=
    epi_push_loop (sWs := sWs) (R := wordsAt 0x0ff8#32 [startCyc] ⋆ R) hsL 8 0 c14 sh14 ks14
      (by decide) rfl hrel14 hloc14 hro14 hpc14 h14_2 (by
        rw [h14_10]
        decide) h14_11
      (by
        rw [hfif14, hf2_12]
        rfl) (by
          rw [hdm14]
          dsimp only [ks13, startCyc]
          fperm hdm12)
  have hf3_15 : (sh15.fifos.get 3).entries = [] := by
    rw [hfo_15 3 (by decide), hfif14, hf3_12]
  obtain ⟨c16, sh16, ks16, hEx16, hrel16, hloc16, hro16, hpc16, _, hrf16, hf3_16, hfo_16⟩ :=
    phaseB_push_ex (off := 0x0ec6) (sz := 2) (fid := 3) (rs := .x13) hrel15 hloc15 hro15 hpc15
      (by decide) drv_cert_pcyc (by decide) (fifo_writable_of_lt (by
        rw [hf3_15]
        decide))
  have hevSpFin : Eventually byteStepCTPure
      (fun st => st.ms.pc = Int64.ofNat 0x0eca ∧ True ∧ st.leak = [.fetch 0x0ec8#32 2])
      ⟨{ data := ks16.data, pc := Int64.ofNat 0x0ec8 }, []⟩ := by
    refine aluBlockPure_sound (block := [(2, ⟨.ADDI .x2 .x2 (.int64 144)⟩)]) hro16 drv_cert_spfin ?_
    rw [show blockBytes [(2, ⟨.ADDI .x2 .x2 (.int64 144)⟩)] = 2 by decide]
    exact .done _ ⟨rfl, trivial, rfl⟩
  rw [ms_eta hpc16] at hevSpFin
  obtain ⟨c17, sh17, ks17, hEx17, hrel17, _, hro17, hpc17, _, hfif17, _, _⟩ :=
    phaseB_pure_lift hrel16 hloc16 hro16 hevSpFin
  have hExPostAll := phaseB_seq (phaseB_seq hEx14 hEx15) (phaseB_seq hEx16 hEx17)
  rw [show fetchPcsOfLeak LepiS = [0x0eb0#32, 0x0eb2#32, 0x0eb4#32, 0x0eb6#32, 0x0eb8#32,
      0x0eba#32] from rfl,
    show fetchPcsOfLeak [.fetch 0x0ec8#32 2] = [0x0ec8#32] from rfl] at hExPostAll
  simp only [List.append_assoc] at hExPostAll
  have hPostPcsEq : [0x0eb0#32, 0x0eb2#32, 0x0eb4#32, 0x0eb6#32, 0x0eb8#32, 0x0eba#32] ++
      ((List.replicate 8 [0x0ebc#32, 0x0ebe#32, 0x0ec0#32, 0x0ec2#32, 0x0ec4#32]).flatten ++
      ([0x0ec6#32] ++ [0x0ec8#32])) = phaseBPostEndClkPcs := by
    dsimp only [phaseBPostEndClkPcs]
    simp only [List.cons_append, List.nil_append]
  rw [hPostPcsEq] at hExPostAll
  have hExPost : PhaseBExec c13 sh12 clksPost c17 sh17 _ phaseBPostEndClkPcs :=
    hExPostAll clksPost hlenPost
  have hpc17_32 : c17.pc = 0x0eca#32 := corePc_of_rel_ofNat (by decide) hrel17 hpc17
  have hExHalt := phaseB_step_halt_trap clkHalt (phaseBImemLoaded_of_rel_ro' hrel17 hro17)
    hrel17.notTrapped hrel17.noPending hpc17_32
  exact ⟨c17, sh17, _, (hExClk2.trans hExPost).trans hExHalt, hpc17_32,
    by rw [hfif17, hfo_16 0 (by decide), hfo_15 0 (by decide), hfif14, hf0_12],
    by rw [hfif17, hfo_16 1 (by decide), hfo_15 1 (by decide), hfif14, hf1_12],
    by rw [hfif17, hfo_16 2 (by decide), hf2_15],
    by rw [hfif17, hf3_16, hf3_15, List.nil_append, h15_13, h14_13]⟩

/-- **Top-Level Full-Binary Execution Theorem (`phaseB_full_exec`, ZERO Kraken types):**
For ANY initial Core-0 state `(core₀, sh₀)` at `pc = 0x0000` with `PhaseBImemLoaded sh₀.imems`
and valid 8-word inputs `(kWs, rWs, dWs, zWs)` in FIFOs 0..3 (`1 ≤ k < n256`, `d < n256`), and
ANY clock stream `clks` of length `phaseBTotalPcs.length`:
- executes along the exact secret-independent PC trace `phaseBTotalPcs`,
- discharges `StepPrecondStream` and preserves `PhaseBImemLoaded` at EVERY intermediate step,
- consumes `(kWs, rWs, dWs, zWs)` from FIFOs 0..3,
- writes canonical `sWs` (`evalWords32 sWs = ecdsaP256PhaseBSpec k r d z < n256`,
  `(k * s) % n256 = (z + r * d) % n256`) into FIFO 2,
- writes the exact 30-bit hardware cycle delta `0#2 ++ (clks[endIdx] - clks[startIdx])` into FIFO 3,
- halts cleanly in `trapped = true` at `pc = 0x0eca#32`. -/
theorem phaseB_full_exec
    {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {kWs rWs dWs zWs : List (BitVec 32)}
    (hkL : kWs.length = 8) (hrL : rWs.length = 8) (hdL : dWs.length = 8) (hzL : zWs.length = 8)
    (hk1 : 1 ≤ evalWords32 kWs) (hklt : evalWords32 kWs < n256)
    (hdlt : evalWords32 dWs < n256)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none) (hpc : core₀.pc = 0#32)
    (him : PhaseBImemLoaded sh₀.imems)
    (hf0 : (sh₀.fifos.get 0).entries = kWs)
    (hf1 : (sh₀.fifos.get 1).entries = rWs)
    (hf2 : (sh₀.fifos.get 2).entries = dWs)
    (hf3 : (sh₀.fifos.get 3).entries = zWs)
    (clks : List (BitVec 30)) (hlen : clks.length = phaseBTotalPcs.length) :
    ∃ (core' : BioCoreState) (sh' : BioSharedState) (ops : List BioIoOp) (sWs : List (BitVec 32)),
      PhaseBExec core₀ sh₀ clks core' sh' ops phaseBTotalPcs ∧
      core'.trapped = true ∧ core'.pc = 0x0eca#32 ∧
      sWs.length = 8 ∧
      evalWords32 sWs = ecdsaP256PhaseBSpec (evalWords32 kWs) (evalWords32 rWs)
        (evalWords32 dWs) (evalWords32 zWs) ∧
      evalWords32 sWs < n256 ∧
      (evalWords32 kWs * evalWords32 sWs) % n256 =
        (evalWords32 zWs + evalWords32 rWs * evalWords32 dWs) % n256 ∧
      (sh'.fifos.get 0).entries = [] ∧
      (sh'.fifos.get 1).entries = [] ∧
      (sh'.fifos.get 2).entries = sWs ∧
      (sh'.fifos.get 3).entries =
        [(0#2 : BitVec 2) ++ (clks.getD phaseBEndClkIdx 0#30 - clks.getD phaseBStartClkIdx 0#30)]
          := by
  let nPre := phaseBPreStartClkPcs.length
  let nMid := phaseBMidBodyPcs.length
  let nPost := phaseBPostEndClkPcs.length
  have htotLen : phaseBTotalPcs.length = nPre + 1 + nMid + 1 + nPost + 1 := by
    dsimp only [phaseBTotalPcs, nPre, nMid, nPost]
    simp only [List.length_append, List.length_singleton]
  let clksPre := clks.take nPre
  let clkStart := clks.getD nPre 0#30
  let clksMid := (clks.drop (nPre + 1)).take nMid
  let clkEnd := clks.getD (nPre + 1 + nMid) 0#30
  let clksPost := (clks.drop (nPre + 1 + nMid + 1)).take nPost
  let clkHalt := clks.getD (nPre + 1 + nMid + 1 + nPost) 0#30
  have hclksEq : clks = clksPre ++ [clkStart] ++ clksMid ++ [clkEnd] ++ clksPost ++ [clkHalt] :=
    list_split_6 clks nPre nMid nPost 0#30 (hlen.trans htotLen)
  have ⟨hclksPreL, hclksMidL, hclksPostL⟩ := list_split_6_lens clks nPre nMid nPost
    (hlen.trans htotLen)
  let startCyc : BitVec 32 := 0#2 ++ clkStart
  obtain ⟨c4, sh3, ks4, opsPre, pad0, stk4, f1Ws, d0Ws, d1Ws, eWs, metaWs, pad1,
    hExPreClk, hrel4', hloc3, hro4, hpc4, h4_2, h4_13, _, hstkL, hf1L, hd0L, hd1L, heL, hmetaL,
    hpad1L, hdm3, hf0_3, hf1_3, hf2_3, hf3_3⟩ :=
    phaseB_prologue_exec hkL hnt hnp hpc him hf0 hf1 hf2 hf3 clksPre hclksPreL clkStart
  have hevA := phaseA_driver_spec (d := ks4.data) (tr := []) (startCyc := startCyc)
    (kWs := kWs) (stk4 := stk4) (f1Ws := f1Ws) (d0Ws := d0Ws) (d1Ws := d1Ws) (eWs := eWs)
    (metaWs := metaWs) (pad1 := pad1) (R := wordsAt 0x0efc#32 pad0)
    hkL hk1 hklt hstkL hf1L hd0L hd1L heL hmetaL hpad1L h4_2 h4_13 hdm3
  have hevA' : Eventually byteStepCTPure
      (fun st => st.ms.pc = Int64.ofNat 0x0bdc ∧
        (st.ms.data.regs.get .x1 = 0x0e82#32 ∧ st.ms.data.regs.get .x2 = 0x0f10#32 ∧
         st.ms.data.regs.get .x10 = 0x0f7c#32 ∧ st.ms.data.regs.get .x11 = 0x0fd0#32 ∧
         ∃ stk4' f0Ws' f1Ws' gWs' d0Fin d1Ws' eWs' meta',
           stk4'.length = 4 ∧ f0Ws'.length = 9 ∧ f1Ws'.length = 9 ∧ gWs'.length = 9 ∧
           d0Fin.length = 8 ∧ d1Ws'.length = 8 ∧ eWs'.length = 8 ∧
           ∃ (_ : meta'.length = 8),
           meta'[7]'(by omega) = startCyc ∧ evalWords32 d0Fin < n256 ∧
           (evalWords32 d0Fin * evalWords32 kWs) % n256 = 2 ^ 600 % n256 ∧
           (st.ms.data.dmem =⋆ phaseAFrame stk4' f0Ws' f1Ws' gWs' d0Fin d1Ws' eWs' meta' pad1 ⋆
             wordsAt 0x0ecc#32 phaseBRodataWords ⋆ wordsAt 0x0efc#32 pad0)) ∧
        st.leak = phaseADriverLeak)
      ⟨{ data := ks4.data, pc := Int64.ofNat 0x0d70 }, []⟩ :=
    eventually_mono hevA fun st ⟨hpc, h1, h2, h10, h11, hEx, hlk⟩ =>
      ⟨hpc, ⟨h1, h2, h10, h11, hEx⟩, hlk⟩
  rw [ms_eta hpc4] at hevA'
  obtain ⟨c5, sh5, ks5, hEx5, hrel5, hloc5, hro5, hpc5,
    ⟨h5_1, h5_2, h5_10, h5_11, stk4', f0Ws', f1Ws', gWs', d0Fin, d1Ws', eWs', meta',
      hstk', hf0', hf1', hg', hd0', hd1', he', hm', hm7, hd0Lt, hd0Mod, hdm5⟩, hfif5, _, _⟩ :=
    phaseB_pure_lift hrel4' hloc3 hro4 hevA'
  dsimp only at h5_1 h5_2 h5_10 h5_11 hm7 hd0Lt hd0Mod hdm5
  -- 6. Re-slice `eWs' ++ meta'` for `mul_inv2_88_n` (`0x0fd0` = 8w `kInvBuf`, `0x0ff8` =
  -- `startCyc`)
  let kInvBuf := eWs'.drop 5 ++ meta'.take 5
  let meta56 := (meta'.drop 5).take 2
  have hkInvL : kInvBuf.length = 8 := by simp [kInvBuf, he', hm']
  have hm56L : meta56.length = 2 := list_slice_len meta' 5 2 (by omega)
  have hdm5Slice : ks5.data.dmem =⋆ wordsAt 0x0f7c#32 d0Fin ⋆ wordsAt 0x0fd0#32 kInvBuf ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆
      (wordsAt 0x0f00#32 stk4' ⋆ wordsAt 0x0f10#32 f0Ws' ⋆ wordsAt 0x0f34#32 f1Ws' ⋆
       wordsAt 0x0f58#32 gWs' ⋆ wordsAt 0x0f9c#32 d1Ws' ⋆ wordsAt 0x0fbc#32 (eWs'.take 5) ⋆
       wordsAt 0x0ff0#32 meta56 ⋆ wordsAt 0x0ff8#32 [startCyc] ⋆
       wordsAt 0x0ffc#32 pad1 ⋆ wordsAt 0x0efc#32 pad0) := by
    have heSplit : wordsAt 0x0fbc#32 eWs' =
        wordsAt 0x0fbc#32 (eWs'.take 5) ⋆ wordsAt 0x0fd0#32 (eWs'.drop 5) := by
      simpa only [show 0x0fbc#32 + BitVec.ofNat 32 (4 * 5) = 0x0fd0#32 by decide] using
        wordsAt_split_take_drop (a := 0x0fbc#32) (ws := eWs') (n := 5) (by omega) (by omega)
    have hmSplit1 : wordsAt 0x0fdc#32 meta' =
        wordsAt 0x0fdc#32 (meta'.take 5) ⋆ wordsAt 0x0ff0#32 (meta'.drop 5) := by
      simpa only [show 0x0fdc#32 + BitVec.ofNat 32 (4 * 5) = 0x0ff0#32 by decide] using
        wordsAt_split_take_drop (a := 0x0fdc#32) (ws := meta') (n := 5) (by omega) (by omega)
    have hmDrop7 : (meta'.drop 5).drop 2 = [startCyc] := by
      apply List.ext_getElem (by simp [hm'])
      intro j hj _
      have hj0 : j = 0 := by
        simp [hm'] at hj
        omega
      subst hj0
      simp [hm7]
    have hmSplit2 : wordsAt 0x0ff0#32 (meta'.drop 5) =
        wordsAt 0x0ff0#32 meta56 ⋆ wordsAt 0x0ff8#32 [startCyc] := by
      have h := wordsAt_split_take_drop (a := 0x0ff0#32) (ws := meta'.drop 5) (n := 2)
        (by simp [hm']) (by simp [hm'])
      rw [hmDrop7, show 0x0ff0#32 + BitVec.ofNat 32 (4 * 2) = 0x0ff8#32 by decide] at h
      exact h
    have hkJoin : wordsAt 0x0fd0#32 kInvBuf =
        wordsAt 0x0fd0#32 (eWs'.drop 5) ⋆ wordsAt 0x0fdc#32 (meta'.take 5) := by
      have h := wordsAt_append 0x0fd0#32 (eWs'.drop 5) (meta'.take 5) (by simp [he', hm'])
      rw [List.length_drop, he', show 8 - 5 = 3 from rfl,
        show 0x0fd0#32 + BitVec.ofNat 32 (4 * 3) = 0x0fdc#32 by decide] at h
      exact h
    dsimp only [phaseAFrame] at hdm5
    rw [heSplit, hmSplit1, hmSplit2] at hdm5
    rw [hkJoin]
    fperm hdm5
  -- 7. `mul_inv2_88_n` (`0x0bdc..0x0c7a` -> `0x0e82`)
  obtain ⟨c6, sh6, ks6, ops6, kInvR2, hEx6, hrel6, hloc6, hro6, hpc6, _, h6_2,
    hkInvR2L, hkInvR2Eq, hkInvR2Lt, hdm6, hf0_6, hfo_6⟩ :=
    mul_inv2_88_n_spec (inPtr := 0x0f7c#32) (outPtr := 0x0fd0#32) (retPc := 0x0e82#32)
      (inWs := d0Fin) (outWs := kInvBuf) hd0' hkInvL (by decide) (by decide) (by decide) hd0Lt
      hrel5 hloc5 hro5 hpc5 h5_1 h5_10 h5_11 (by rw [hfif5, hf0_3]) hdm5Slice
  have hpc6Nat : ks6.pc = Int64.ofNat 0x0e82 :=
    hpc6.trans (int64_ofBitVec_zeroExtend_ofNat (by decide))
  -- 8. Re-slice `0x0f00..0x0fd0` (52 words) into `low24 ++ macStk4 ++ rBuf ++ dBuf ++ zBuf`
  let low52 := stk4' ++ f0Ws' ++ f1Ws' ++ gWs' ++ d0Fin ++ d1Ws' ++ eWs'.take 5
  have hlow52L : low52.length = 52 := by simp [low52, hstk', hf0', hf1', hg', hd0', hd1', he']
  let low24 := low52.take 24
  let macStk4 := (low52.drop 24).take 4
  let rBuf := (low52.drop 28).take 8
  let dBuf := (low52.drop 36).take 8
  let zBuf := low52.drop 44
  have hlow24L : low24.length = 24 := by simp [low24, hlow52L]
  have hmacStkL : macStk4.length = 4 := list_slice_len low52 24 4 (by omega)
  have hrBufL : rBuf.length = 8 := list_slice_len low52 28 8 (by omega)
  have hdBufL : dBuf.length = 8 := list_slice_len low52 36 8 (by omega)
  have hzBufL : zBuf.length = 8 := by simp [zBuf, hlow52L]
  let RphaseB : Mem 32 → Prop :=
    wordsAt 0x0f00#32 low24 ⋆ wordsAt 0x0f60#32 macStk4 ⋆ wordsAt 0x0fd0#32 kInvR2 ⋆
    wordsAt 0x0ff0#32 meta56 ⋆ wordsAt 0x0ff8#32 [startCyc] ⋆
    wordsAt 0x0ffc#32 pad1 ⋆ wordsAt 0x0efc#32 pad0
  have hdm6Reslice : ks6.data.dmem =⋆ wordsAt 0x0f70#32 rBuf ⋆ wordsAt 0x0f90#32 dBuf ⋆
      wordsAt 0x0fb0#32 zBuf ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ RphaseB := by
    have hjoin52 : wordsAt 0x0f00#32 low52 =
        wordsAt 0x0f00#32 stk4' ⋆ wordsAt 0x0f10#32 f0Ws' ⋆ wordsAt 0x0f34#32 f1Ws' ⋆
        wordsAt 0x0f58#32 gWs' ⋆ wordsAt 0x0f7c#32 d0Fin ⋆ wordsAt 0x0f9c#32 d1Ws' ⋆
        wordsAt 0x0fbc#32 (eWs'.take 5) := by
      dsimp only [low52]
      simp only [List.append_assoc]
      rw [wordsAt_append _ stk4' _ (by simp [hstk', hf0', hf1', hg', hd0', hd1', he']), hstk',
        show 0x0f00#32 + BitVec.ofNat 32 (4 * 4) = 0x0f10#32 by decide]
      rw [wordsAt_append _ f0Ws' _ (by simp [hf0', hf1', hg', hd0', hd1', he']), hf0',
        show 0x0f10#32 + BitVec.ofNat 32 (4 * 9) = 0x0f34#32 by decide]
      rw [wordsAt_append _ f1Ws' _ (by simp [hf1', hg', hd0', hd1', he']), hf1',
        show 0x0f34#32 + BitVec.ofNat 32 (4 * 9) = 0x0f58#32 by decide]
      rw [wordsAt_append _ gWs' _ (by simp [hg', hd0', hd1', he']), hg',
        show 0x0f58#32 + BitVec.ofNat 32 (4 * 9) = 0x0f7c#32 by decide]
      rw [wordsAt_append _ d0Fin _ (by simp [hd0', hd1', he']), hd0',
        show 0x0f7c#32 + BitVec.ofNat 32 (4 * 8) = 0x0f9c#32 by decide]
      rw [wordsAt_append _ d1Ws' _ (by simp [hd1', he']), hd1',
        show 0x0f9c#32 + BitVec.ofNat 32 (4 * 8) = 0x0fbc#32 by decide]
      ac_rfl
    have hsplit52 : wordsAt 0x0f00#32 low52 =
        wordsAt 0x0f00#32 low24 ⋆ wordsAt 0x0f60#32 macStk4 ⋆ wordsAt 0x0f70#32 rBuf ⋆
        wordsAt 0x0f90#32 dBuf ⋆ wordsAt 0x0fb0#32 zBuf := by
      have hcat : low52 = low24 ++ macStk4 ++ rBuf ++ dBuf ++ zBuf := by
        have hsp : ∀ (xs : List (BitVec 32)) (a b : Nat),
            xs.drop a = (xs.drop a).take b ++ xs.drop (a + b) := fun xs a b => by
          rw [← List.drop_drop, List.take_append_drop]
        have h1 := (List.take_append_drop 24 low52).symm
        rw [hsp low52 24 4, hsp low52 28 8, hsp low52 36 8] at h1
        simpa only [low24, macStk4, rBuf, dBuf, zBuf, List.append_assoc] using h1
      conv =>
        lhs
        rw [hcat]
      simp only [List.append_assoc]
      rw [wordsAt_append _ low24 _ (by simp [hlow24L, hmacStkL, hrBufL, hdBufL, hzBufL]), hlow24L,
        show 0x0f00#32 + BitVec.ofNat 32 (4 * 24) = 0x0f60#32 by decide]
      rw [wordsAt_append _ macStk4 _ (by simp [hmacStkL, hrBufL, hdBufL, hzBufL]), hmacStkL,
        show 0x0f60#32 + BitVec.ofNat 32 (4 * 4) = 0x0f70#32 by decide]
      rw [wordsAt_append _ rBuf _ (by simp [hrBufL, hdBufL, hzBufL]), hrBufL,
        show 0x0f70#32 + BitVec.ofNat 32 (4 * 8) = 0x0f90#32 by decide]
      rw [wordsAt_append _ dBuf _ (by simp [hdBufL, hzBufL]), hdBufL,
        show 0x0f90#32 + BitVec.ofNat 32 (4 * 8) = 0x0fb0#32 by decide]
      ac_rfl
    have h6eq : ks6.data.dmem =⋆ wordsAt 0x0f00#32 low52 ⋆ wordsAt 0x0fd0#32 kInvR2 ⋆
        wordsAt 0x0ff0#32 meta56 ⋆ wordsAt 0x0ff8#32 [startCyc] ⋆
        wordsAt 0x0ffc#32 pad1 ⋆ wordsAt 0x0efc#32 pad0 ⋆ wordsAt 0x0ecc#32 phaseBRodataWords := by
      rw [hjoin52]
      fperm hdm6
    rw [hsplit52] at h6eq
    dsimp only [RphaseB]
    fperm h6eq
  -- 9. Phase B FIFO pop setup (`0x0e82..0x0e88`) & 8-iter pop loop (`0x0e88..0x0e9a`)
  have hevPopS : Eventually byteStepCTPure
      (fun st => st.ms.pc = Int64.ofNat 0x0e88 ∧
        (st.ms.data.dmem = ks6.data.dmem ∧
         st.ms.data.regs.get .x2 = 0x0f70#32 ∧
         st.ms.data.regs.get .x10 = 0x0f70#32 ∧
         st.ms.data.regs.get .x11 = 8#32) ∧
        st.leak = aluBlockLeak 0x0e82 pop3SetupBlk)
      ⟨{ data := ks6.data, pc := Int64.ofNat 0x0e82 }, []⟩ := by
    refine aluBlockPure_sound (block := pop3SetupBlk) hro6 drv_cert_pop3s ?_
    rw [show blockBytes pop3SetupBlk = 6 by decide]
    refine .done _ ⟨rfl, ⟨rfl, ?_, ?_, ?_⟩, rfl⟩
    · rf_norm [pop3SetupBlk, h6_2, h5_2]
      decide
    · rf_norm [pop3SetupBlk, h6_2, h5_2]
      decide
    · rf_norm [pop3SetupBlk]
      decide
  rw [ms_eta hpc6Nat] at hevPopS
  obtain ⟨c7, sh7, ks7, hEx7, hrel7, hloc7, hro7, hpc7, ⟨hdm7, h7_2, h7_10, h7_11⟩, hfif7, _, _⟩ :=
    phaseB_pure_lift hrel6 hloc6 hro6 hevPopS
  dsimp only at hdm7 h7_2 h7_10 h7_11
  obtain ⟨c8, sh8, ks8, ops8, hEx8, hrel8, hloc8, hro8, hpc8, h8_2, hdm8,
    hf0_8, hf1_8, hf2_8, hf3_8⟩ :=
    phaseB_pop3_loop (R := RphaseB) hrL hdL hzL 8 0 c7 sh7 ks7 rBuf dBuf zBuf (by decide) rfl
      hrBufL hdBufL hzBufL rfl rfl rfl hrel7 hloc7 hro7 hpc7 h7_2
      (by
        rw [h7_10]
        decide) h7_11
      (by rw [hfif7, hf0_6])
      (by
        rw [hfif7, hfo_6 1 (by decide), hfif5, hf1_3]
        rfl)
      (by
        rw [hfif7, hfo_6 2 (by decide), hfif5, hf2_3]
        rfl)
      (by
        rw [hfif7, hfo_6 3 (by decide), hfif5, hf3_3]
        rfl)
      (by
        rw [hdm7]
        exact hdm6Reslice)
  -- 10. First `fe_mac_mod_n` (`0x0e9a..0x0ea4`): `uWs := feMacModN r d z`
  have hevM1 : Eventually byteStepCTPure
      (fun st => st.ms.pc = Int64.ofNat 0x0c7c ∧
        (st.ms.data.dmem = ks8.data.dmem ∧
         st.ms.data.regs.get .x1 = 0x0ea4#32 ∧ st.ms.data.regs.get .x2 = 0x0f70#32 ∧
         st.ms.data.regs.get .x10 = 0x0f90#32 ∧ st.ms.data.regs.get .x11 = 0x0f70#32 ∧
         st.ms.data.regs.get .x12 = 0x0f90#32 ∧ st.ms.data.regs.get .x13 = 0x0fb0#32) ∧
        st.leak = aluBlockLeak 0x0e9a mac1SetupBlk ++ [.fetch 0x0ea2#32 2, .jump])
      ⟨{ data := ks8.data, pc := Int64.ofNat 0x0e9a }, []⟩ := by
    refine aluBlockPure_bind_drv (block := mac1SetupBlk) hro8 drv_cert_m1s
      (P := fun rf => rf.get .x2 = 0x0f70#32 ∧ rf.get .x10 = 0x0f90#32 ∧
        rf.get .x11 = 0x0f70#32 ∧ rf.get .x12 = 0x0f90#32 ∧ rf.get .x13 = 0x0fb0#32)
      ⟨by rf_norm [mac1SetupBlk, h8_2],
       by
         rf_norm [mac1SetupBlk, h8_2]
         decide,
       by
         rf_norm [mac1SetupBlk, h8_2]
         decide,
       by
         rf_norm [mac1SetupBlk, h8_2]
         decide,
       by
         rf_norm [mac1SetupBlk, h8_2]
         decide⟩
      fun rf9 ⟨hr2, hr10, hr11, hr12, hr13⟩ => ?_
    rw [show blockBytes mac1SetupBlk = 8 by decide]
    refine pure_step_jal (sz := 2) (tgt := 0x0c7c) (rd := .x1) (imm := -550)
      (by decide) (by exact hro8) drv_cert_m1j drv_cert_m1j_p (by decide) (by decide) (by decide)
      (.done _ ⟨rfl, ⟨rfl, by rf_norm, by rf_norm [hr2], by rf_norm [hr10],
        by rf_norm [hr11], by rf_norm [hr12], by rf_norm [hr13]⟩, rfl⟩)
  rw [ms_eta hpc8] at hevM1
  obtain ⟨c9, sh9, ks9, hEx9, hrel9, hloc9, hro9, hpc9,
    ⟨hdm9, h9_1, h9_2, h9_10, h9_11, h9_12, h9_13⟩, hfif9, _, _⟩ :=
    phaseB_pure_lift hrel8 hloc8 hro8 hevM1
  dsimp only at hdm9 h9_1 h9_2 h9_10 h9_11 h9_12 h9_13
  obtain ⟨c10, sh10, ks10, ops10, uWs, macStk4', hEx10, hrel10, hloc10, hro10, hpc10, _, h10_2,
    huL, hmacStk', huEq, huLt, hdm10, hf0_10, hf1_10, hfo_10⟩ :=
    fe_mac_mod_n_spec (hasC := true) (sp0 := 0x0f70#32) (aPtr := 0x0f70#32)
      (bPtr := 0x0f90#32) (cPtr := 0x0fb0#32) (retPc := 0x0ea4#32)
      (stk4 := macStk4) (aWs := rWs) (bWs := dWs) (cWs := zWs)
      (R := wordsAt 0x0f00#32 low24 ⋆ wordsAt 0x0fd0#32 kInvR2 ⋆
        wordsAt 0x0ff0#32 meta56 ⋆ wordsAt 0x0ff8#32 [startCyc] ⋆
        wordsAt 0x0ffc#32 pad1 ⋆ wordsAt 0x0efc#32 pad0)
      hmacStkL hrL hdL hzL (by decide) (by decide) (by decide) (by decide)
      (fun _ => ⟨by decide, by decide, by decide⟩) hdlt hrel9 hloc9 hro9 hpc9
      h9_1 h9_2 h9_10 h9_11 h9_12 h9_13 (by rw [hfif9, hf0_8]) (by rw [hfif9, hf1_8])
      (by rw [hdm9, show (0x0f70#32 : BitVec 32) - 16#32 = 0x0f60#32 by decide]
          simp only [↓reduceIte]
          dsimp only [RphaseB] at hdm8
          fperm hdm8)
  have hpc10Nat : ks10.pc = Int64.ofNat 0x0ea4 :=
    hpc10.trans (int64_ofBitVec_zeroExtend_ofNat (by decide))
  -- 11. Second `fe_mac_mod_n` (`0x0ea4..0x0eae`): `sWs := feMacModN kInvR2 uWs 0`
  have hevM2 : Eventually byteStepCTPure
      (fun st => st.ms.pc = Int64.ofNat 0x0c7c ∧
        (st.ms.data.dmem = ks10.data.dmem ∧
         st.ms.data.regs.get .x1 = 0x0eae#32 ∧ st.ms.data.regs.get .x2 = 0x0f70#32 ∧
         st.ms.data.regs.get .x10 = 0x0f90#32 ∧ st.ms.data.regs.get .x11 = 0x0fd0#32 ∧
         st.ms.data.regs.get .x12 = 0x0f90#32 ∧ st.ms.data.regs.get .x13 = 0#32) ∧
        st.leak = aluBlockLeak 0x0ea4 mac2SetupBlk ++ [.fetch 0x0eac#32 2, .jump])
      ⟨{ data := ks10.data, pc := Int64.ofNat 0x0ea4 }, []⟩ := by
    refine aluBlockPure_bind_drv (block := mac2SetupBlk) hro10 drv_cert_m2s
      (P := fun rf => rf.get .x2 = 0x0f70#32 ∧ rf.get .x10 = 0x0f90#32 ∧
        rf.get .x11 = 0x0fd0#32 ∧ rf.get .x12 = 0x0f90#32 ∧ rf.get .x13 = 0#32)
      ⟨by rf_norm [mac2SetupBlk, h10_2],
       by
         rf_norm [mac2SetupBlk, h10_2]
         decide,
       by
         rf_norm [mac2SetupBlk, h10_2]
         decide,
       by
         rf_norm [mac2SetupBlk, h10_2]
         decide,
       by
         rf_norm [mac2SetupBlk]
         decide⟩
      fun rf11 ⟨hr2, hr10, hr11, hr12, hr13⟩ => ?_
    rw [show blockBytes mac2SetupBlk = 8 by decide]
    refine pure_step_jal (sz := 2) (tgt := 0x0c7c) (rd := .x1) (imm := -560)
      (by decide) (by exact hro10) drv_cert_m2j drv_cert_m2j_p (by decide) (by decide) (by decide)
      (.done _ ⟨rfl, ⟨rfl, by rf_norm, by rf_norm [hr2], by rf_norm [hr10],
        by rf_norm [hr11], by rf_norm [hr12], by rf_norm [hr13]⟩, rfl⟩)
  rw [ms_eta hpc10Nat] at hevM2
  obtain ⟨c11, sh11, ks11, hEx11, hrel11, hloc11, hro11, hpc11,
    ⟨hdm11, h11_1, h11_2, h11_10, h11_11, h11_12, h11_13⟩, hfif11, _, _⟩ :=
    phaseB_pure_lift hrel10 hloc10 hro10 hevM2
  dsimp only at hdm11 h11_1 h11_2 h11_10 h11_11 h11_12 h11_13
  obtain ⟨c12, sh12, ks12, ops12, sWs, macStk4'', hEx12, hrel12, hloc12, hro12, hpc12, _, h12_2,
    hsL, hmacStk'', hsEq, hsLt, hdm12, hf0_12, hf1_12, hfo_12⟩ :=
    fe_mac_mod_n_spec (hasC := false) (sp0 := 0x0f70#32) (aPtr := 0x0fd0#32)
      (bPtr := 0x0f90#32) (cPtr := 0#32) (retPc := 0x0eae#32)
      (stk4 := macStk4') (aWs := kInvR2) (bWs := uWs) (cWs := zWs)
      (R := wordsAt 0x0f00#32 low24 ⋆ wordsAt 0x0f70#32 rWs ⋆ wordsAt 0x0fb0#32 zWs ⋆
        wordsAt 0x0ff0#32 meta56 ⋆ wordsAt 0x0ff8#32 [startCyc] ⋆
        wordsAt 0x0ffc#32 pad1 ⋆ wordsAt 0x0efc#32 pad0)
      hmacStk' hkInvR2L huL hzL (by decide) (by decide) (by decide) (by decide)
      (fun h => absurd h (by decide)) huLt hrel11 hloc11 hro11 hpc11
      h11_1 h11_2 h11_10 h11_11 h11_12 h11_13 (by rw [hfif11, hf0_10]) (by rw [hfif11, hf1_10])
      (by rw [hdm11]
          simp only [↓reduceIte, Bool.false_eq_true, Std.ExtHashMap.sep_emp] at hdm10 ⊢
          fperm hdm10)
  have hpc12Nat : ks12.pc = Int64.ofNat 0x0eae :=
    hpc12.trans (int64_ofBitVec_zeroExtend_ofNat (by decide))
  have hExMidA := phaseB_seq (phaseB_seq hEx5 hEx6) (phaseB_seq hEx7 hEx8)
  have hExMidB := phaseB_seq (phaseB_seq hEx9 hEx10) (phaseB_seq hEx11 hEx12)
  have hExMidAll := phaseB_seq hExMidA hExMidB
  rw [show fetchPcsOfLeak (aluBlockLeak 0x0e82 pop3SetupBlk) = [0x0e82#32, 0x0e84#32, 0x0e86#32]
      from rfl,
    show fetchPcsOfLeak (aluBlockLeak 0x0e9a mac1SetupBlk ++ [.fetch 0x0ea2#32 2, .jump]) =
      [0x0e9a#32, 0x0e9c#32, 0x0e9e#32, 0x0ea0#32, 0x0ea2#32] from rfl,
    show fetchPcsOfLeak (aluBlockLeak 0x0ea4 mac2SetupBlk ++ [.fetch 0x0eac#32 2, .jump]) =
      [0x0ea4#32, 0x0ea6#32, 0x0ea8#32, 0x0eaa#32, 0x0eac#32] from rfl] at hExMidAll
  simp only [List.append_assoc] at hExMidAll
  have hMidPcsEq : fetchPcsOfLeak phaseADriverLeak ++ (mulInv288Pcs ++
      ([0x0e82#32, 0x0e84#32, 0x0e86#32] ++
      ((List.replicate 8 [0x0e88#32, 0x0e8a#32, 0x0e8c#32, 0x0e8e#32, 0x0e90#32, 0x0e92#32,
        0x0e94#32, 0x0e96#32, 0x0e98#32]).flatten ++
      ([0x0e9a#32, 0x0e9c#32, 0x0e9e#32, 0x0ea0#32, 0x0ea2#32] ++
      (feMacModNPcs true ++ ([0x0ea4#32, 0x0ea6#32, 0x0ea8#32, 0x0eaa#32, 0x0eac#32] ++
      feMacModNPcs false)))))) = phaseBMidBodyPcs := by
    dsimp only [phaseBMidBodyPcs]
    simp only [List.append_assoc]
  rw [hMidPcsEq] at hExMidAll
  have hExMid : PhaseBExec c4 sh3 clksMid c12 sh12 _ phaseBMidBodyPcs :=
    hExMidAll clksMid hclksMidL
  -- 12–14. Epilogue (`0x0eae..0x0eca`) & halt trap
  have hdm12' : ks12.data.dmem =⋆ wordsAt 0x0f90#32 sWs ⋆ wordsAt 0x0ff8#32 [0#2 ++ clkStart] ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆
      (wordsAt 0x0f60#32 macStk4'' ⋆ wordsAt 0x0fd0#32 kInvR2 ⋆ wordsAt 0x0f00#32 low24 ⋆
       wordsAt 0x0f70#32 rWs ⋆ wordsAt 0x0fb0#32 zWs ⋆ wordsAt 0x0ff0#32 meta56 ⋆
       wordsAt 0x0ffc#32 pad1 ⋆ wordsAt 0x0efc#32 pad0) := by
    simp only [Bool.false_eq_true, ↓reduceIte, Std.ExtHashMap.sep_emp,
      show (0x0f70#32 : BitVec 32) - 16#32 = 0x0f60#32 by decide] at hdm12
    dsimp only [startCyc] at hdm12
    fperm hdm12
  obtain ⟨c17, sh17, opsPost, hExEpi, hpc17_32, hf0_17, hf1_17, hf2_17, hf3_17⟩ :=
    phaseB_epilogue_exec hsL hclksPostL hrel12 hloc12 hro12 hpc12Nat h12_2 hf0_12 hf1_12
      (by rw [hfo_12 2 (by decide) (by decide), hfif11, hfo_10 2 (by decide) (by decide), hfif9,
        hf2_8])
      (by rw [hfo_12 3 (by decide) (by decide), hfif11, hfo_10 3 (by decide) (by decide), hfif9,
        hf3_8])
      hdm12'
  have hExFull' := (hExPreClk.trans hExMid).trans hExEpi
  have hClksReassoc : (clksPre ++ [clkStart]) ++ clksMid ++ ([clkEnd] ++ clksPost ++ [clkHalt]) =
      clks := by
    rw [hclksEq]
    simp only [List.append_assoc]
  have hPcsReassoc : (phaseBPreStartClkPcs ++ [0x0d6e#32]) ++ phaseBMidBodyPcs ++
      ([0x0eae#32] ++ phaseBPostEndClkPcs ++ [0x0eca#32]) = phaseBTotalPcs := by
    dsimp only [phaseBTotalPcs]
    simp only [List.append_assoc]
  rw [hClksReassoc, hPcsReassoc] at hExFull'
  -- 15. End-to-end mathematical correctness via `Math.phase_b_end_to_end_math`
  have hrLt256 : evalWords32 rWs < 2 ^ 256 := by
    have h := evalWords32_lt_pow rWs
    rwa [hrL] at h
  have hzLt256 : evalWords32 zWs < 2 ^ 256 := by
    have h := evalWords32_lt_pow zWs
    rwa [hzL] at h
  have hMath := phase_b_end_to_end_math hk1 hklt hrLt256 hdlt hzLt256 hd0Lt hd0Mod
  dsimp only at hMath
  have hsVal : evalWords32 sWs =
      feMacModN (montRed24N (montRed32N (montRed32N (evalWords32 d0Fin))))
        (feMacModN (evalWords32 rWs) (evalWords32 dWs) (evalWords32 zWs)) 0 := by
    rw [hsEq, hkInvR2Eq, huEq]
    rfl
  exact ⟨{ c17 with trapped := true }, sh17, _, sWs, hExFull', rfl, hpc17_32, hsL,
    hsVal.trans hMath.2.2, hsLt, by
      rw [hsVal]
      exact hMath.2.1, hf0_17, hf1_17, hf2_17, hf3_17⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB
