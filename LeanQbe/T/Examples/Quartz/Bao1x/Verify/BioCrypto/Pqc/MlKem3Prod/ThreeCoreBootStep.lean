/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.ThreeCoreCompose
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesExec
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Per-Step 3-Core Boot Confinement, `CoreFair` Liveness & From-Reset `qPicoRv32` Lift
(`MlKem3Prod.ThreeCoreLivenessRtl`)

Proves unified single-step confinement, universal-schedule constant-time noninterference, pure
3-core `ActiveCoresFair` liveness, and unconditional from-reset `1,202`-FF `qPicoRv32` hardware
refinement across ALL 3 BaoWeb ML-KEM-768 production binaries (`k4_mlkem3_768_prod_c{0,1,2}`):

1. **`mlkem3BootCore_step`**: single-step transition for any `lane ∈ {0, 1, 2}` from any
   `MlKem3BootCoreInv lane c sh` state (`0x00 .. 0x20`), discharging `Core012ConfinedAt`,
   `NoQuantumAccess`, `StepPrecondStream` (for `pc ≠ 0x20`), strict `mlkem3BootPcRank` decrease,
   exact empty-FIFO fixed point at `pc = 0x20`, and complete shared-state framing.
2. **`mlkem3_boot_coreFair_terminates`**: pure 3-core `ActiveCoresFair evs 7#4 → LeadsTo`
   reaching `MlKem3ClusterAtLoop` (`pc = 0x20`) with zero deadlock.
3. **`mlkem3_boot_universal_pc_ct`**: universal-schedule 4-core `corePcTrace` CT across arbitrary
   interleavings of Cores `0..2`.
4. **`mlkem3_qPicoRv32_boot_all3`**: unconditional from-reset `qPicoRv32` (`runPicoCoreStream` +
   `CoreBoundaryRel`) lift for ALL 3 cores under arbitrary `BusLive readys` wait states.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken
open Kraken.RISCV
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Decode
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. Boot Instruction Table, Static Confinement & `NoQuantaRdAt` Checks -/

private noncomputable def mlkem3BootAddiImm : MlKemLane → Int64
  | ⟨0, _⟩ => -1540
  | ⟨1, _⟩ => -1720
  | ⟨2, _⟩ => -1664

private noncomputable def mlkem3FifoReg : MlKemLane → Reg
  | ⟨0, _⟩ => .x16
  | ⟨1, _⟩ => .x17
  | ⟨2, _⟩ => .x18

private noncomputable def mlkem3BootSlice (lane : MlKemLane) : List (BitVec 32) :=
  (imemWordsOfImage (mlKem3Img lane)).take 10

private noncomputable def sliceReadHalf (ws : List (BitVec 32)) (off : Nat) : BitVec 16 :=
  let w := ws.getD (off / 4) 0#32
  if off % 4 = 0 then w.extractLsb' 0 16 else w.extractLsb' 16 16

private noncomputable def sliceReadWord32 (ws : List (BitVec 32)) (off : Nat) : BitVec 32 :=
  sliceReadHalf ws (off + 2) ++ sliceReadHalf ws off

private noncomputable def sliceLatchedWord (ws : List (BitVec 32)) (off : Nat) : BitVec 32 :=
  let lo16 := sliceReadHalf ws off
  if decide (off % 4 = 2) && (lo16.extractLsb' 0 2 != 3#2) then
    0#16 ++ lo16
  else
    sliceReadWord32 ws off

private noncomputable def checkSliceNoQuanta (ws : List (BitVec 32)) (off : Nat) : Bool :=
  let m := sliceLatchedWord ws off
  let dec := picoDecodeDirect (decodeStage1Eval m) (picoExpandRvc m)
  decide (dec.decoded_rs1 ≠ 20#5) && decide (dec.decoded_rs2 ≠ 20#5)

private noncomputable def checkBootInstrAt (ws : List (BitVec 32)) (off sz : Nat)
    (op : Operation) (checkNoIo : Bool := true) : Bool :=
  match bioDecode (sliceReadHalf ws off) (sliceReadWord32 ws off) with
  | none => false
  | some d =>
    bioWellFormedInstr d && bioRefinableInstr d && decide (d.instr.op = op) &&
    decide (d.size = sz) && checkSliceNoQuanta ws off && checkSliceNoQuanta ws (off + sz) &&
    !(bioQuantaRd d) && !((bioFifoRdMask d).getLsbD 3) &&
    (!checkNoIo || (bioFifoRdMask d == 0#4 && !(bioEventRd d))) &&
    (d.raddr1 != .x19) && (d.raddr2 != .x19) && (d.raddr1 != .x21) && (d.raddr2 != .x21) &&
    (match d.rd with
     | none => true
     | some rd => rd != .x19 && rd != .x21 && rd != .x22 && rd != .x23 && rd != .x24 && rd != .x25)

private noncomputable def checkBootLaneTable (lane : MlKemLane) : Bool :=
  let ws := mlkem3BootSlice lane
  checkBootInstrAt ws 0x00 4 (.LUI .x2 (.int64 1)) &&
  checkBootInstrAt ws 0x04 4 (.ADDI .x2 .x2 (.int64 (-1088))) &&
  checkBootInstrAt ws 0x08 4 (.AUIPC .x8 (.int64 1)) &&
  checkBootInstrAt ws 0x0c 4 (.ADDI .x8 .x8 (.int64 (mlkem3BootAddiImm lane))) &&
  checkBootInstrAt ws 0x10 4 (.LW .x3 ⟨.x8, .int64 0⟩) &&
  checkBootInstrAt ws 0x14 4 (.LW .x4 ⟨.x8, .int64 4⟩) &&
  checkBootInstrAt ws 0x18 2 (.LUI .x9 (.int64 16)) &&
  checkBootInstrAt ws 0x1a 2 (.ADDI .x9 .x9 (.int64 (-1))) &&
  checkBootInstrAt ws 0x1c 2 (.SW .x0 ⟨.x2, .int64 0⟩) &&
  checkBootInstrAt ws 0x1e 2 (.SW .x0 ⟨.x2, .int64 4⟩) &&
  checkBootInstrAt ws 0x20 4 (.ADDI .x10 (mlkem3FifoReg lane) (.int64 0)) false

private theorem boot_lane_table_ok (lane : MlKemLane) : checkBootLaneTable lane = true := by
  rcases mlKemLane_three_cases lane with rfl | rfl | rfl <;> decide

private theorem mlkem3_rodata_q_qinv (lane : MlKemLane) {sh : BioSharedState}
    (him : ImemMatchesImage (sh.imems.get (mlKemLaneCoreId lane)) (mlKem3Img lane)) :
    bioReadWord32 (mlKemLaneCoreId lane) sh (mlKem3RodataBase lane) = c0Q ∧
    bioReadWord32 (mlKemLaneCoreId lane) sh (mlKem3RodataBase lane + 4#32) = mlkemQInv32Bv := by
  have hAt : ∀ (img : BioCryptoImage) (cid : CoreId) (tWords rIdx : Nat),
      ImemMatchesImage (sh.imems.get cid) img →
      (packHalfwordsToWords32 img.textHalfwords).length = tWords →
      rIdx < img.rodataWords.length → tWords + rIdx < 1024 →
      bioReadWord32 cid sh (BitVec.ofNat 32 (4 * (tWords + rIdx))) =
        img.rodataWords.getD rIdx 0#32 := by
    intro img cid tWords rIdx hIm hTL hR h1024
    have hlt : tWords + rIdx < (imemWordsOfImage img).length := by
      simp [imemWordsOfImage, hTL]
      omega
    rw [bioReadWord32_local_idx cid sh (tWords + rIdx) h1024, hIm (tWords + rIdx) hlt]
    simp only [imemWordsOfImage, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hR,
      Option.getD_some]
    rw [List.getElem_append_right (by omega)]
    simp only [hTL, Nat.add_sub_cancel_left]
  have hQ0 : k4_mlkem3_768_prod_c0.rodataWords.getD 0 0#32 = c0Q ∧
      k4_mlkem3_768_prod_c0.rodataWords.getD 1 0#32 = mlkemQInv32Bv := ⟨by decide, by decide⟩
  have hQ1 : k4_mlkem3_768_prod_c1.rodataWords.getD 0 0#32 = c0Q ∧
      k4_mlkem3_768_prod_c1.rodataWords.getD 1 0#32 = mlkemQInv32Bv := ⟨by decide, by decide⟩
  have hQ2 : k4_mlkem3_768_prod_c2.rodataWords.getD 0 0#32 = c0Q ∧
      k4_mlkem3_768_prod_c2.rodataWords.getD 1 0#32 = mlkemQInv32Bv := ⟨by decide, by decide⟩
  have hR0 : k4_mlkem3_768_prod_c0.rodataWords.length = 84 := c0RodataWords_length
  rcases mlKemLane_three_cases lane with rfl | rfl | rfl
  · have hT : (packHalfwordsToWords32 k4_mlkem3_768_prod_c0.textHalfwords).length = 641 := by
      rw [packHalfwordsToWords32_length, c0TextHalfwords_length]
    exact ⟨(hAt k4_mlkem3_768_prod_c0 0 641 0 him hT (by omega) (by omega)).trans hQ0.1,
      (hAt k4_mlkem3_768_prod_c0 0 641 1 him hT (by omega) (by omega)).trans hQ0.2⟩
  · have hT : (packHalfwordsToWords32 k4_mlkem3_768_prod_c1.textHalfwords).length = 596 := by
      rw [packHalfwordsToWords32_length, c1_textHalfwords_len]
    exact ⟨(hAt k4_mlkem3_768_prod_c1 1 596 0 him hT (by
        rw [c1_rodata_len]
        omega) (by omega)).trans hQ1.1,
      (hAt k4_mlkem3_768_prod_c1 1 596 1 him hT (by
          rw [c1_rodata_len]
          omega) (by omega)).trans hQ1.2⟩
  · have hT : (packHalfwordsToWords32 k4_mlkem3_768_prod_c2.textHalfwords).length = 610 := by
      rw [packHalfwordsToWords32_length, c2_textHalfwords_len]
    exact ⟨(hAt k4_mlkem3_768_prod_c2 2 610 0 him hT (by
        rw [c2_rodata_len]
        omega) (by omega)).trans hQ2.1,
      (hAt k4_mlkem3_768_prod_c2 2 610 1 him hT (by
          rw [c2_rodata_len]
          omega) (by omega)).trans hQ2.2⟩

private theorem bioFetch_eq_slice {lane : MlKemLane} {sh : BioSharedState}
    (him : ImemMatchesImage (sh.imems.get (mlKemLaneCoreId lane)) (mlKem3Img lane))
    {off : Nat} (heven : off % 2 = 0) (hoff : off ≤ 0x24) :
    bioFetchHalf (mlKemLaneCoreId lane) sh (BitVec.ofNat 32 off) =
      sliceReadHalf (mlkem3BootSlice lane) off ∧
    bioFetchWord32 (mlKemLaneCoreId lane) sh (BitVec.ofNat 32 off) =
      sliceReadWord32 (mlkem3BootSlice lane) off ∧
    picoLatchedWord (mlKemLaneCoreId lane) sh (BitVec.ofNat 32 off) =
      sliceLatchedWord (mlkem3BootSlice lane) off := by
  have hlen10 : 10 ≤ (imemWordsOfImage (mlKem3Img lane)).length := by
    rcases mlKemLane_three_cases lane with rfl | rfl | rfl
    · change 10 ≤ (imemWordsOfImage k4_mlkem3_768_prod_c0).length
      rw [c0ImemWords_length]
      omega
    · change 10 ≤ (imemWordsOfImage k4_mlkem3_768_prod_c1).length
      rw [c1_imemWords_len]
      omega
    · change 10 ≤ (imemWordsOfImage k4_mlkem3_768_prod_c2).length
      rw [c2_imemWords_len]
      omega
  have hBit1Of : ∀ n : Nat, n % 2 = 0 → n ≤ 38 →
      (BitVec.ofNat 32 n).getLsbD 1 = decide (n % 4 = 2) := by
    intro n hn2 hn38
    have h1 : ∀ m : Fin 20,
        (BitVec.ofNat 32 (2 * m.val)).getLsbD 1 = decide ((2 * m.val) % 4 = 2) := by
      decide
    simpa [show 2 * (n / 2) = n by omega] using h1 ⟨n / 2, by omega⟩
  have hHalf : ∀ k : Nat, k % 2 = 0 → k ≤ 0x26 →
      bioFetchHalf (mlKemLaneCoreId lane) sh (BitVec.ofNat 32 k) =
        sliceReadHalf (mlkem3BootSlice lane) k := by
    intro k hk2 hk38
    have hidx : k / 4 < 10 := by omega
    have hw : bioReadWord32 (mlKemLaneCoreId lane) sh (BitVec.ofNat 32 k) =
        (mlkem3BootSlice lane).getD (k / 4) 0#32 := by
      have hAlign : BitVec.ofNat 32 k &&& ~~~3#32 = BitVec.ofNat 32 (4 * (k / 4)) &&& ~~~3#32 := by
        wnf_omega
      have hW1 : bioReadWord32 (mlKemLaneCoreId lane) sh (BitVec.ofNat 32 k) =
          bioReadWord32 (mlKemLaneCoreId lane) sh (BitVec.ofNat 32 (4 * (k / 4))) := by
        unfold bioReadWord32 routeAddr
        rw [hAlign]
      have hlt' : k / 4 < (imemWordsOfImage (mlKem3Img lane)).length := by omega
      rw [hW1, bioReadWord32_local_idx _ _ _ (by omega), him (k / 4) hlt']
      simp only [mlkem3BootSlice, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hidx,
        List.getElem?_eq_getElem hlt', Option.getD_some]
    unfold bioFetchHalf bioReadHalf sliceReadHalf
    rw [hw, hBit1Of k hk2 hk38]
    by_cases h0 : k % 4 = 0
    · rw [ite_eq_left h0, h0]
      rfl
    · have h2 : k % 4 = 2 := by omega
      rw [ite_eq_right h0, h2]
      rfl
  have h0 := hHalf off heven (by omega)
  have h2 := hHalf (off + 2) (by omega) (by omega)
  have hW32 : bioFetchWord32 (mlKemLaneCoreId lane) sh (BitVec.ofNat 32 off) =
      sliceReadWord32 (mlkem3BootSlice lane) off := by
    have hAdd2 : BitVec.ofNat 32 off + 2#32 = BitVec.ofNat 32 (off + 2) :=
      (BitVec.ofNat_add off 2).symm
    change bioFetchHalf (mlKemLaneCoreId lane) sh (BitVec.ofNat 32 off + 2#32) ++
        bioFetchHalf (mlKemLaneCoreId lane) sh (BitVec.ofNat 32 off) =
      sliceReadHalf (mlkem3BootSlice lane) (off + 2) ++ sliceReadHalf (mlkem3BootSlice lane) off
    rw [hAdd2, h0, h2]
  refine ⟨h0, hW32, ?_⟩
  unfold picoLatchedWord sliceLatchedWord
  rw [h0, hW32, hBit1Of off heven (by omega)]
  cases decide (off % 4 = 2) <;>
    cases (sliceReadHalf (mlkem3BootSlice lane) off).extractLsb' 0 2 == 3#2 <;> rfl

private theorem noQuantaRdWord_of_check {ws : List (BitVec 32)} {off : Nat}
    (h : checkSliceNoQuanta ws off = true) :
    NoQuantaRdWord (sliceLatchedWord ws off) := by
  unfold checkSliceNoQuanta at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  unfold NoQuantaRdWord
  rw [picoDecodeAll_eq_direct]
  exact h

/-- `NoQuantaRdAt` at `pc = 0#32` for all 3 `MlKem3Prod` binaries. -/
theorem mlkem3_noQuantaRdAt_zero (lane : MlKemLane) {sh : BioSharedState}
    (him : ImemMatchesImage (sh.imems.get (mlKemLaneCoreId lane)) (mlKem3Img lane)) :
    NoQuantaRdAt (mlKemLaneCoreId lane) sh 0#32 := by
  have hT := boot_lane_table_ok lane
  unfold checkBootLaneTable at hT
  simp only [Bool.and_eq_true] at hT
  have h0 := hT.1.1.1.1.1.1.1.1.1.1
  unfold checkBootInstrAt at h0
  cases hd : bioDecode (sliceReadHalf (mlkem3BootSlice lane) 0)
      (sliceReadWord32 (mlkem3BootSlice lane) 0) with
  | none =>
    rw [hd] at h0
    simp at h0
  | some d =>
    rw [hd] at h0
    simp only [Bool.and_eq_true] at h0
    unfold NoQuantaRdAt
    rw [show (0#32 : BitVec 32) = BitVec.ofNat 32 0 from rfl,
        (bioFetch_eq_slice him (off := 0) (by decide) (by decide)).2.2]
    exact noQuantaRdWord_of_check h0.1.1.1.1.1.1.1.1.1.2

/-! ## 2. Unified Single-Step Boot Lemma (Confinement + Rank + `StepPrecondStream` + Idle) -/

private theorem buildKrakenEvalRegs_get_lt16 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (d : DecodedBioInstr) {r : Reg} (hr : r.toNat < 16) :
    (buildKrakenEvalRegs cid c sh env d).get r = c.regs.get r := by
  unfold buildKrakenEvalRegs
  dsimp only
  have hne : ∀ s : Reg, s.toNat ≥ 16 → s ≠ r := fun s hs heq => by
    subst heq
    omega
  by_cases h1 : d.raddr1.toNat ≥ 16 <;> by_cases h2 : d.raddr2.toNat ≥ 16 <;>
    simp only [h1, h2, ↓reduceIte]
  · rw [RegFile.get_set_of_ne _ (hne _ h2), RegFile.get_set_of_ne _ (hne _ h1)]
    exact BioRegs.toRegFile_get_lt16 _ hr
  · rw [RegFile.get_set_of_ne _ (hne _ h1)]
    exact BioRegs.toRegFile_get_lt16 _ hr
  · rw [RegFile.get_set_of_ne _ (hne _ h2)]
    exact BioRegs.toRegFile_get_lt16 _ hr
  · exact BioRegs.toRegFile_get_lt16 _ hr

private theorem boot_step_unpack {lane : MlKemLane} {c : BioCoreState} {sh : BioSharedState}
    {off sz : Nat} {op : Operation} {checkNoIo : Bool}
    (him : ImemMatchesImage (sh.imems.get (mlKemLaneCoreId lane)) (mlKem3Img lane))
    (_hnt : c.trapped = false) (_hnp : c.pendingWb = none) (hpc : c.pc = BitVec.ofNat 32 off)
    (heven : off % 2 = 0) (hoff : off ≤ 0x20) (hsz : sz = 2 ∨ sz = 4)
    (hchk : checkBootInstrAt (mlkem3BootSlice lane) off sz op checkNoIo = true) :
    ∃ d : DecodedBioInstr,
      bioDecode (bioFetchHalf (mlKemLaneCoreId lane) sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 (mlKemLaneCoreId lane) sh (c.pc &&& ~~~1#32)) = some d ∧
      bioWellFormedInstr d = true ∧ bioRefinableInstr d = true ∧
      d.instr.op = op ∧ d.size = sz ∧
      NoQuantaRdAt (mlKemLaneCoreId lane) sh (BitVec.ofNat 32 (off + sz)) ∧
      bioQuantaRd d = false ∧ (bioFifoRdMask d).getLsbD 3 = false ∧
      (checkNoIo = true → bioFifoRdMask d = 0#4 ∧ bioEventRd d = false) ∧
      d.raddr1 ≠ .x19 ∧ d.raddr2 ≠ .x19 ∧ d.raddr1 ≠ .x21 ∧ d.raddr2 ≠ .x21 ∧
      (∀ rd, d.rd = some rd →
        rd ≠ .x19 ∧ rd ≠ .x21 ∧ rd ≠ .x22 ∧ rd ≠ .x23 ∧ rd ≠ .x24 ∧ rd ≠ .x25) := by
  have hpcAl : c.pc &&& ~~~1#32 = BitVec.ofNat 32 off := by
    rw [hpc]
    wnf_omega
  have ⟨hF1, hF2, _⟩ := bioFetch_eq_slice him heven (by omega)
  have hLNext := (bioFetch_eq_slice him (off := off + sz) (by omega) (by omega)).2.2
  unfold checkBootInstrAt at hchk
  cases hd : bioDecode (sliceReadHalf (mlkem3BootSlice lane) off)
      (sliceReadWord32 (mlkem3BootSlice lane) off) with
  | none =>
    rw [hd] at hchk
    simp at hchk
  | some d =>
    rw [hd] at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hwf, href⟩, hop⟩, hszEq⟩, _⟩, hnqN⟩, hnq⟩, hfm⟩, hnoIo⟩, hr19⟩, hr29⟩,
      hr121⟩, hr221⟩, hrd⟩ := hchk
    have hop' : d.instr.op = op := of_decide_eq_true hop
    have hszEq' : d.size = sz := of_decide_eq_true hszEq
    have hnq' : bioQuantaRd d = false := by cases h : bioQuantaRd d <;> simp_all
    have hfm' : (bioFifoRdMask d).getLsbD 3 = false := by
      cases h : (bioFifoRdMask d).getLsbD 3 <;> simp_all
    have hDec : bioDecode (bioFetchHalf (mlKemLaneCoreId lane) sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 (mlKemLaneCoreId lane) sh (c.pc &&& ~~~1#32)) = some d := by
      rw [hpcAl, hF1, hF2, hd]
    have hNoQAt : NoQuantaRdAt (mlKemLaneCoreId lane) sh (BitVec.ofNat 32 (off + sz)) := by
      unfold NoQuantaRdAt
      rw [hLNext]
      exact noQuantaRdWord_of_check hnqN
    have hNoIo' : checkNoIo = true → bioFifoRdMask d = 0#4 ∧ bioEventRd d = false := fun h => by
      subst h
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hnoIo
      exact ⟨hnoIo.1, by cases hb : bioEventRd d <;> simp_all⟩
    have hRegNe : ∀ {a b : Reg}, (a != b) = true → a ≠ b := fun {a _} h he => by
      subst he
      cases a <;> cases h
    refine ⟨d, hDec, hwf, href, hop', hszEq', hNoQAt, hnq', hfm', hNoIo',
      hRegNe hr19, hRegNe hr29, hRegNe hr121, hRegNe hr221, ?_⟩
    intro rd hrdEq
    rw [hrdEq] at hrd
    simp only [Bool.and_eq_true] at hrd
    exact ⟨hRegNe hrd.1.1.1.1.1, hRegNe hrd.1.1.1.1.2, hRegNe hrd.1.1.1.2,
      hRegNe hrd.1.1.2, hRegNe hrd.1.2, hRegNe hrd.2⟩

private theorem bioStepMemAddr_none_of_alu {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {env : BioCoreEnv} {d : DecodedBioInstr}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hDec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hNotMem : match d.instr.op with
      | .LB _ _ | .LH _ _ | .LW _ _ | .LBU _ _ | .LHU _ _ | .SB _ _ | .SH _ _ | .SW _ _ => False
      | _ => True) :
    bioStepMemAddr? cid c sh env = none := by
  unfold bioStepMemAddr?
  simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hDec]
  cases checkReadBlock c sh env d with
  | some _ => rfl
  | none => cases h : d.instr.op <;> simp_all

private theorem boot_nonstore_preconds {lane : MlKemLane} {c : BioCoreState} {sh : BioSharedState}
    {off sz : Nat} {op : Operation}
    (him : ImemMatchesImage (sh.imems.get (mlKemLaneCoreId lane)) (mlKem3Img lane))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = BitVec.ofNat 32 off)
    (heven : off % 2 = 0) (hoff : off ≤ 0x1a) (hsz : sz = 2 ∨ sz = 4)
    (hchk : checkBootInstrAt (mlkem3BootSlice lane) off sz op = true)
    (hMemOk : ∀ k a,
      bioStepMemAddr? (mlKemLaneCoreId lane) c sh { quantum := false, clkCount := k } =
      some a → isLocalRamAddr a = true)
    (hnst : ∀ k rs1 rs2 imm, op ≠ PicoStoreKind.toOp k rs1 rs2 imm)
    (hnbr : ∀ k rs1 rs2 imm, op ≠ PicoBranchKind.toOp k rs1 rs2 imm) :
    Core012ConfinedAt (mlKemLaneCoreId lane) c sh ∧
    (∀ e : BioCoreEnv, StepPrecondStream (mlKemLaneCoreId lane) c sh e) ∧
    (∀ (clk : BitVec 30) (c' : BioCoreState) (sh' : BioSharedState),
      opUsesOnlyRv32eScratchRegs op = true →
      evalBioOp (mlKemLaneCoreId lane) op sz c sh = some (c', sh') →
      NoQuantumAccess (mlKemLaneCoreId lane) c sh ∧
      (stepCore (mlKemLaneCoreId lane) c sh { quantum := false, clkCount := clk }).1 = c' ∧
      (stepCore (mlKemLaneCoreId lane) c sh { quantum := false, clkCount := clk }).2.1 = sh') ∧
    (∀ e : BioCoreEnv, stepCore (mlKemLaneCoreId lane) c sh e =
      stepCoreCleanOp (mlKemLaneCoreId lane) c sh e op sz) := by
  obtain ⟨d, hDec, hwf, href, hop, hszEq, hNoQAt, _, hfm, _, hr19, hr29, hr121, hr221, hrd⟩ :=
    boot_step_unpack him hnt hnp hpc heven (by omega) hsz hchk
  have hpcAl : c.pc &&& ~~~1#32 = BitVec.ofNat 32 off := by
    rw [hpc]
    wnf_omega
  have hpcNext : (c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size = BitVec.ofNat 32 (off + sz) := by
    rw [hpcAl, hszEq, BitVec.ofNat_add]
  refine ⟨?_, fun e => ⟨?_, ?_⟩, fun clk c' sh' hreg hev => ?_, fun e => by
    rw [stepCore_eq_clean_of_wellFormed _ c sh e hnt hnp hDec hwf, hop, hszEq]⟩
  · unfold Core012ConfinedAt
    simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hDec]
    have hLoc : isLocalRamAddr (c.pc &&& ~~~1#32) = true := by
      rw [hpcAl]
      unfold isLocalRamAddr
      wnf_omega
    have hLoc2 : isLocalRamAddr ((c.pc &&& ~~~1#32) + 2#32) = true := by
      rw [hpcAl]
      unfold isLocalRamAddr
      wnf_omega
    refine ⟨hLoc, hLoc2,
      hfm, hr19, hr29, hr121, hr221, hrd, hMemOk⟩
  · unfold StepPrecond
    simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hDec]
    exact ⟨href, hpcNext.symm ▸ hNoQAt,
      fun k r1 r2 imm h => absurd (hop.symm.trans h) (hnst k r1 r2 imm)⟩
  · simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hDec]
    exact fun k r1 r2 imm h => absurd (hop.symm.trans h) (hnbr k r1 r2 imm)
  · have hIo := coreIoExec_evalBioOp clk hnt hnp (hpcAl.trans hpc.symm) hDec hwf
      (hop.symm ▸ hreg) (hop.symm ▸ hszEq.symm ▸ hev)
    have hRun := hIo.run_eq
    simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps] at hRun
    exact ⟨(hIo.prefix_safe 0 (by simp)).2.1, Prod.mk.inj hRun⟩

private theorem boot_sw_step {lane : MlKemLane} {c : BioCoreState} {sh : BioSharedState}
    {off : Nat} {imm : Int64} (addr : BitVec 32)
    (him : ImemMatchesImage (sh.imems.get (mlKemLaneCoreId lane)) (mlKem3Img lane))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = BitVec.ofNat 32 off)
    (hx2 : c.regs.X2 = spInit) (heven : off % 2 = 0) (hoff : off = 0x1c ∨ off = 0x1e)
    (hchk : checkBootInstrAt (mlkem3BootSlice lane) off 2 (.SW .x0 ⟨.x2, imm⟩) = true)
    (hAddr : spInit + imm.toBitVec.setWidth 32 = addr)
    (hAddrLo : 4 * (imemWordsOfImage (mlKem3Img lane)).length ≤ addr.toNat)
    (hAddrHi : addr.toNat < 0x1000) (hAddrDiv : 0x28 / 4 < addr.toNat / 4) :
    let cid := mlKemLaneCoreId lane
    let sh' := bioWriteWord32 cid sh addr 0#32
    Core012ConfinedAt cid c sh ∧ NoQuantumAccess cid c sh ∧
    (∀ e : BioCoreEnv, StepPrecondStream cid c sh e) ∧
    (∀ clk : BitVec 30,
      (stepCore cid c sh { quantum := false, clkCount := clk }).1 =
        { c with pc := BitVec.ofNat 32 (off + 2) } ∧
      (stepCore cid c sh { quantum := false, clkCount := clk }).2.1 = sh') ∧
    ImemMatchesImage (sh'.imems.get cid) (mlKem3Img lane) := by
  obtain ⟨d, hDec, hwf, href, hop, hszEq, hNoQAt, hnq, hfm, hNoIo, hr19, hr29, hr121, hr221, hrd⟩ :=
    boot_step_unpack him hnt hnp hpc heven (by omega) (.inl rfl) hchk
  have hpcAl : c.pc &&& ~~~1#32 = BitVec.ofNat 32 off := by
    rw [hpc]
    wnf_omega
  have hpcNext : (c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size = BitVec.ofNat 32 (off + 2) := by
    rw [hpcAl, hszEq, BitVec.ofNat_add]
  obtain ⟨hfm0, hev0⟩ := hNoIo rfl
  have hevSw : evalBioOp (mlKemLaneCoreId lane) (.SW .x0 ⟨.x2, imm⟩) 2 c sh =
      some ({ c with pc := BitVec.ofNat 32 (off + 2) },
        bioWriteWord32 (mlKemLaneCoreId lane) sh addr 0#32) := by
    unfold evalBioOp
    dsimp only
    rw [bioGetReg_x2, bioGetReg_x0, hx2, hAddr, hpc, ite_eq_left hAddrHi,
        show (BitVec.ofNat 32 off + BitVec.ofNat 32 2) &&& ~~~1#32 =
          BitVec.ofNat 32 (off + 2) by rcases hoff with rfl | rfl <;> decide]
  have hIoSw : ∀ clk, CoreIoExec (mlKemLaneCoreId lane) c sh [clk]
      { c with pc := BitVec.ofNat 32 (off + 2) }
      (bioWriteWord32 (mlKemLaneCoreId lane) sh addr 0#32) [] [c.pc] := fun clk =>
    coreIoExec_evalBioOp clk hnt hnp (hpcAl.trans hpc.symm) hDec hwf
      (hop.symm ▸ rfl) (hop.symm ▸ hszEq.symm ▸ hevSw)
  have hMemEq : ∀ e, bioStepMemAddr? (mlKemLaneCoreId lane) c sh e = some addr := fun e => by
    unfold bioStepMemAddr?
    have hrb : checkReadBlock c sh e d = none := by
      unfold checkReadBlock
      simp only [hnq, hfm0, hev0]
      rfl
    simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hDec, hrb]
    rw [hop]
    dsimp only [MemExpr.eval, ConstExpr.interp!]
    rw [buildKrakenEvalRegs_get_lt16 _ c sh e d (by decide : Reg.x2.toNat < 16),
        show c.regs.get .x2 = spInit from hx2, hAddr]
  refine ⟨?_, ((hIoSw 0#30).prefix_safe 0 (by simp)).2.1, fun e => ⟨?_, ?_⟩, fun clk => ?_,
    imemMatchesImage_bioWriteMasked him hAddrLo hAddrHi⟩
  · unfold Core012ConfinedAt
    simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hDec]
    have hLoc : isLocalRamAddr (c.pc &&& ~~~1#32) = true := by
      rw [hpcAl]
      unfold isLocalRamAddr
      wnf_omega
    have hLoc2 : isLocalRamAddr ((c.pc &&& ~~~1#32) + 2#32) = true := by
      rw [hpcAl]
      unfold isLocalRamAddr
      wnf_omega
    refine ⟨hLoc, hLoc2, hfm, hr19, hr29, hr121, hr221, hrd,
      fun k a ha => by
        rw [hMemEq] at ha
        cases ha
        unfold isLocalRamAddr
        wnf_omega⟩
  · unfold StepPrecond
    simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hDec]
    refine ⟨href, hpcNext.symm ▸ hNoQAt, fun k r1 r2 i64 h => ?_⟩
    rw [hop] at h
    cases k <;> cases h
    have hPop : popMaskedFifos sh (bioFifoRdMask d) = sh := by
      rw [hfm0]
      cases sh
      rfl
    rw [hPop, buildKrakenEvalRegs_get_lt16 _ c sh e d (by decide : Reg.x2.toNat < 16),
        show c.regs.get .x2 = spInit from hx2, hAddr, hpcNext]
    have hNe : ∀ (v : BitVec 32) (delta : Nat), delta ≤ 4 →
        bioReadWord32 (mlKemLaneCoreId lane) (bioWriteWord32 (mlKemLaneCoreId lane) sh addr v)
          (BitVec.ofNat 32 (off + 2) + BitVec.ofNat 32 delta) =
        bioReadWord32 (mlKemLaneCoreId lane) sh
          (BitVec.ofNat 32 (off + 2) + BitVec.ofNat 32 delta) := by
      intro v delta hd
      have hLt : (BitVec.ofNat 32 (off + 2) + BitVec.ofNat 32 delta).toNat = off + 2 + delta := by
        wnf_omega
      exact bioReadWord32_bioWriteWord32_ne _ sh addr _ v hAddrHi (by omega) (by omega)
    exact ⟨by simpa using hNe _ 0 (by omega), hNe _ 2 (by omega), hNe _ 4 (by omega)⟩
  · simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hDec]
    exact fun k _ _ _ h => by
      rw [hop] at h
      cases k <;> cases h
  · have hRun := (hIoSw clk).run_eq
    simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps] at hRun
    exact Prod.mk.inj hRun

/-- **Unified Single-Step Boot Lemma (`mlkem3BootCore_step`):**
From ANY `MlKem3BootCoreInv lane c sh` state (`lane ∈ {0, 1, 2}`), proves:
1. `Core012ConfinedAt` & `NoQuantumAccess`,
2. For `c.pc ≠ 0x20#32`: `StepPrecondStream` for ANY `env`, clock-independent transition preserving
   `MlKem3BootCoreInv`, strictly dropping `mlkem3BootPcRank`, advancing `pc ↦ mlkem3BootNextPc pc`,
   and framing ALL shared state,
3. For `c.pc = 0x20#32` with empty `FIFO_cid`: exact `.blocked (.fifoEmpty cid)` fixed point! -/
theorem mlkem3BootCore_step (lane : MlKemLane) {c : BioCoreState} {sh : BioSharedState}
    (clk : BitVec 30) (hInv : MlKem3BootCoreInv lane c sh)
    (hEmpty : c.pc = 0x20#32 → (sh.fifos.get (mlKemLaneCoreId lane)).entries = []) :
    let cid := mlKemLaneCoreId lane
    let env : BioCoreEnv := { quantum := false, clkCount := clk }
    let r := stepCore cid c sh env
    Core012ConfinedAt cid c sh ∧
    NoQuantumAccess cid c sh ∧
    (c.pc ≠ 0x20#32 → ∀ e : BioCoreEnv, StepPrecondStream cid c sh e) ∧
    MlKem3BootCoreInv lane r.1 r.2.1 ∧
    (c.pc ≠ 0x20#32 → mlkem3BootPcRank r.1.pc < mlkem3BootPcRank c.pc) ∧
    (c.pc = 0x20#32 → r.1 = c ∧ r.2.1 = sh ∧ r.2.2 = .blocked (.fifoEmpty cid)) ∧
    r.1.pc = mlkem3BootNextPc c.pc ∧
    r.2.1.fifos = sh.fifos ∧ r.2.1.eventBits = sh.eventBits ∧
    r.2.1.fifoEvents = sh.fifoEvents ∧ r.2.1.gpio = sh.gpio ∧
    r.2.1.extMem = sh.extMem ∧ r.2.1.filter = sh.filter ∧ r.2.1.irqCfg = sh.irqCfg ∧
    (∀ o : CoreId, o ≠ cid → r.2.1.imems.get o = sh.imems.get o) := by
  have hTab := boot_lane_table_ok lane
  unfold checkBootLaneTable at hTab
  simp only [Bool.and_eq_true] at hTab
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hC0, hC1⟩, hC2⟩, hC3⟩, hC4⟩, hC5⟩, hC6⟩, hC7⟩, hC8⟩, hC9⟩, hC10⟩ := hTab
  rcases hInv with ⟨him, hnt, hnp, hCases⟩
  have hImgLo : 4 * (imemWordsOfImage (mlKem3Img lane)).length ≤ spInit.toNat := by
    have hSp : spInit.toNat = 0xbc0 := by decide
    rcases mlKemLane_three_cases lane with rfl | rfl | rfl
    · have hL : (imemWordsOfImage (mlKem3Img 0)).length = 725 := c0ImemWords_length
      rw [hL, hSp]
      omega
    · have hL : (imemWordsOfImage (mlKem3Img 1)).length = 680 := c1_imemWords_len
      rw [hL, hSp]
      omega
    · have hL : (imemWordsOfImage (mlKem3Img 2)).length = 694 := c2_imemWords_len
      rw [hL, hSp]
      omega
  have hAluMem : ∀ {off sz : Nat} {op : Operation},
      c.pc = BitVec.ofNat 32 off → off % 2 = 0 → off ≤ 0x1a → (sz = 2 ∨ sz = 4) →
      checkBootInstrAt (mlkem3BootSlice lane) off sz op = true →
      (match op with
        | .LB _ _ | .LH _ _ | .LW _ _ | .LBU _ _ | .LHU _ _ | .SB _ _ | .SH _ _ | .SW _ _ => False
        | _ => True) →
      ∀ k a, bioStepMemAddr? (mlKemLaneCoreId lane) c sh { quantum := false, clkCount := k } =
        some a → isLocalRamAddr a = true := by
    intro off sz op hpc heven hoff hsz hchk hnm k a ha
    obtain ⟨d, hDec, _, _, hop, _, _, _, _, _, _, _, _, _, _⟩ :=
      boot_step_unpack him hnt hnp hpc heven (by omega) hsz hchk
    rw [bioStepMemAddr_none_of_alu hnt hnp hDec (hop.symm ▸ hnm)] at ha
    cases ha
  have hLwMem : ∀ {off : Nat} {rd : Reg} {imm : Int64},
      c.pc = BitVec.ofNat 32 off → off % 2 = 0 → off ≤ 0x14 → c.regs.X8 = mlKem3RodataBase lane →
      checkBootInstrAt (mlkem3BootSlice lane) off 4 (.LW rd ⟨.x8, imm⟩) = true →
      isLocalRamAddr (mlKem3RodataBase lane + imm.toBitVec.setWidth 32) = true →
      ∀ k a, bioStepMemAddr? (mlKemLaneCoreId lane) c sh { quantum := false, clkCount := k } =
        some a → isLocalRamAddr a = true := by
    intro off rd imm hpc heven hoff hx8 hchk hloc k a ha
    obtain ⟨d, hDec, _, _, hop, _, _, hnq, _, hNoIo, _, _, _, _, _⟩ :=
      boot_step_unpack him hnt hnp hpc heven (by omega) (.inr rfl) hchk
    obtain ⟨hfm0, hev0⟩ := hNoIo rfl
    have hrb : checkReadBlock c sh { quantum := false, clkCount := k } d = none := by
      unfold checkReadBlock
      simp only [hnq, hfm0, hev0]
      rfl
    unfold bioStepMemAddr? at ha
    simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hDec, hrb] at ha
    rw [hop] at ha
    dsimp only [MemExpr.eval, ConstExpr.interp!] at ha
    rw [buildKrakenEvalRegs_get_lt16 _ c sh _ d (by decide : Reg.x8.toNat < 16),
        show c.regs.get .x8 = mlKem3RodataBase lane from hx8] at ha
    cases ha
    exact hloc
  rcases hCases with h0 | ⟨h4, hx2⟩ | ⟨h8, hx2⟩ | ⟨hc, hx2, hx8⟩ | ⟨h10, hx2, hx8⟩ |
    ⟨h14, hx2, hx8, hx3⟩ | ⟨h18, hx2, hx8, hx3, hx4⟩ | ⟨h1a, hx2, hx8, hx3, hx4, hx9⟩ |
    ⟨h1c, hx2, hx8, hx3, hx4, hx9⟩ | ⟨h1e, hx2, hx8, hx3, hx4, hx9, hsp0⟩ |
    ⟨h20, hx2, hx8, hx3, hx4, hx9, hsp0, hsp4⟩
  · obtain ⟨hConf, hPre, hEvOp, _⟩ := boot_nonstore_preconds him hnt hnp h0 (by decide)
      (by decide) (.inr rfl) hC0 (hAluMem h0 (by decide) (by decide) (.inr rfl) hC0 trivial)
      (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)
    obtain ⟨hNoQ, hr1, hr2⟩ :=
      hEvOp clk { c with pc := 0x04#32, regs := c.regs.set .x2 0x1000#32 } sh
      rfl (by
          unfold evalBioOp
          dsimp only
          rw [h0, bioSetReg_x2]
          rfl)
    dsimp only
    rw [hr1, hr2]
    dsimp only
    exact ⟨hConf, hNoQ, fun _ => hPre,
      ⟨him, hnt, hnp, .inr (.inl ⟨rfl, rfl⟩)⟩,
      fun _ => h0.symm ▸ by decide, fun h => absurd (h0.symm.trans h) (by decide),
      h0.symm ▸ by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  · obtain ⟨hConf, hPre, hEvOp, _⟩ := boot_nonstore_preconds him hnt hnp h4 (by decide)
      (by decide) (.inr rfl) hC1 (hAluMem h4 (by decide) (by decide) (.inr rfl) hC1 trivial)
      (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)
    obtain ⟨hNoQ, hr1, hr2⟩ := hEvOp clk { c with pc := 0x08#32, regs := c.regs.set .x2 spInit } sh
      rfl (by
          unfold evalBioOp
          dsimp only
          rw [h4, bioGetReg_x2, hx2, bioSetReg_x2]
          rfl)
    dsimp only
    rw [hr1, hr2]
    dsimp only
    exact ⟨hConf, hNoQ, fun _ => hPre,
      ⟨him, hnt, hnp, .inr (.inr (.inl ⟨rfl, rfl⟩))⟩,
      fun _ => h4.symm ▸ by decide, fun h => absurd (h4.symm.trans h) (by decide),
      h4.symm ▸ by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  · obtain ⟨hConf, hPre, _, hSt⟩ := boot_nonstore_preconds him hnt hnp h8 (by decide)
      (by decide) (.inr rfl) hC2 (hAluMem h8 (by decide) (by decide) (.inr rfl) hC2 trivial)
      (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)
    have hEv : ∀ k : BitVec 30,
        stepCoreCleanOp (mlKemLaneCoreId lane) c sh { quantum := false, clkCount := k }
          (.AUIPC .x8 (.int64 1)) 4 =
        ({ c with pc := 0x0c#32, regs := c.regs.set .x8 0x1008#32 }, sh, .stepped) := fun k => by
      unfold stepCoreCleanOp
      have hrb : checkArchReadBlock c sh (.AUIPC .x8 (.int64 1)) = none := by
        unfold checkArchReadBlock
        rw [show archFifoRdMask (.AUIPC .x8 (.int64 1)) = 0#4 from rfl]
        rfl
      have hpop : popMaskedFifos sh (archFifoRdMask (.AUIPC .x8 (.int64 1))) = sh := by
        rw [show archFifoRdMask (.AUIPC .x8 (.int64 1)) = 0#4 from rfl]
        cases sh
        rfl
      rw [hrb, hpop]
      dsimp only [opArchRd]
      unfold execBioDatapathOp Operation.interp MachineData.setReg
      dsimp only [Config.bits, Xlen.bits, Config.rv32imc, ConstExpr.interp!,
        isFenceOp, evalBioEffects]
      rw [h8]
      dsimp only [checkWriteBlock, applyDeviceWrite]
      rfl
    have hNoQ : NoQuantumAccess (mlKemLaneCoreId lane) c sh := by
      unfold NoQuantumAccess isWaitingQuantum
      rw [hSt, hEv 0#30]
    dsimp only
    rw [hSt, hEv clk]
    dsimp only
    exact ⟨hConf, hNoQ, fun _ => hPre,
      ⟨him, hnt, hnp, .inr (.inr (.inr (.inl ⟨rfl, hx2, rfl⟩)))⟩,
      fun _ => h8.symm ▸ by decide, fun h => absurd (h8.symm.trans h) (by decide),
      h8.symm ▸ by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  · obtain ⟨hConf, hPre, hEvOp, _⟩ := boot_nonstore_preconds him hnt hnp hc (by decide)
      (by decide) (.inr rfl) hC3 (hAluMem hc (by decide) (by decide) (.inr rfl) hC3 trivial)
      (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)
    have hRo : (0x1008#32 : BitVec 32) + (mlkem3BootAddiImm lane).toBitVec.setWidth 32 =
        mlKem3RodataBase lane := by
      rcases mlKemLane_three_cases lane with rfl | rfl | rfl <;> decide
    obtain ⟨hNoQ, hr1, hr2⟩ :=
      hEvOp clk { c with pc := 0x10#32, regs := c.regs.set .x8 (mlKem3RodataBase lane) }
      sh rfl (by
          unfold evalBioOp
          dsimp only
          rw [hc, bioGetReg_x8, hx8, hRo, bioSetReg_x8]
          rfl)
    dsimp only
    rw [hr1, hr2]
    dsimp only
    exact ⟨hConf, hNoQ, fun _ => hPre,
      ⟨him, hnt, hnp, .inr (.inr (.inr (.inr (.inl ⟨rfl, hx2, rfl⟩))))⟩,
      fun _ => hc.symm ▸ by decide, fun h => absurd (hc.symm.trans h) (by decide),
      hc.symm ▸ by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  · obtain ⟨hConf, hPre, hEvOp, _⟩ := boot_nonstore_preconds him hnt hnp h10 (by decide)
      (by decide) (.inr rfl) hC4
      (hLwMem h10 (by decide) (by decide) hx8 hC4
        (by rcases mlKemLane_three_cases lane with rfl | rfl | rfl <;> decide))
      (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)
    have hQ := (mlkem3_rodata_q_qinv lane him).1
    obtain ⟨hNoQ, hr1, hr2⟩ := hEvOp clk { c with pc := 0x14#32, regs := c.regs.set .x3 c0Q } sh
      rfl (by
        unfold evalBioOp
        dsimp only
        rw [h10, bioGetReg_x8, hx8, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
          BitVec.add_zero, hQ, bioSetReg_x3]
        rfl)
    dsimp only
    rw [hr1, hr2]
    dsimp only
    exact ⟨hConf, hNoQ, fun _ => hPre,
      ⟨him, hnt, hnp, .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, hx2, hx8, rfl⟩)))))⟩,
      fun _ => h10.symm ▸ by decide, fun h => absurd (h10.symm.trans h) (by decide),
      h10.symm ▸ by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  · obtain ⟨hConf, hPre, hEvOp, _⟩ := boot_nonstore_preconds him hnt hnp h14 (by decide)
      (by decide) (.inr rfl) hC5
      (hLwMem h14 (by decide) (by decide) hx8 hC5
        (by rcases mlKemLane_three_cases lane with rfl | rfl | rfl <;> decide))
      (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)
    have hQI := (mlkem3_rodata_q_qinv lane him).2
    obtain ⟨hNoQ, hr1, hr2⟩ :=
      hEvOp clk { c with pc := 0x18#32, regs := c.regs.set .x4 mlkemQInv32Bv } sh
      rfl (by
        unfold evalBioOp
        dsimp only
        rw [h14, bioGetReg_x8, hx8, show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
          hQI, bioSetReg_x4]
        rfl)
    dsimp only
    rw [hr1, hr2]
    dsimp only
    exact ⟨hConf, hNoQ, fun _ => hPre,
      ⟨him, hnt, hnp, .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, hx2, hx8, hx3, rfl⟩))))))⟩,
      fun _ => h14.symm ▸ by decide, fun h => absurd (h14.symm.trans h) (by decide),
      h14.symm ▸ by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  · obtain ⟨hConf, hPre, hEvOp, _⟩ := boot_nonstore_preconds him hnt hnp h18 (by decide)
      (by decide) (.inl rfl) hC6 (hAluMem h18 (by decide) (by decide) (.inl rfl) hC6 trivial)
      (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)
    obtain ⟨hNoQ, hr1, hr2⟩ :=
      hEvOp clk { c with pc := 0x1a#32, regs := c.regs.set .x9 0x10000#32 } sh
      rfl (by
          unfold evalBioOp
          dsimp only
          rw [h18, bioSetReg_x9]
          rfl)
    dsimp only
    rw [hr1, hr2]
    dsimp only
    exact ⟨hConf, hNoQ, fun _ => hPre,
      ⟨him, hnt, hnp,
        .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, hx2, hx8, hx3, hx4, rfl⟩)))))))⟩,
      fun _ => h18.symm ▸ by decide, fun h => absurd (h18.symm.trans h) (by decide),
      h18.symm ▸ by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  · obtain ⟨hConf, hPre, hEvOp, _⟩ := boot_nonstore_preconds him hnt hnp h1a (by decide)
      (by decide) (.inl rfl) hC7 (hAluMem h1a (by decide) (by decide) (.inl rfl) hC7 trivial)
      (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)
    obtain ⟨hNoQ, hr1, hr2⟩ :=
      hEvOp clk { c with pc := 0x1c#32, regs := c.regs.set .x9 mlkemMask16Bv } sh
      rfl (by
          unfold evalBioOp
          dsimp only
          rw [h1a, bioGetReg_x9, hx9, bioSetReg_x9]
          rfl)
    dsimp only
    rw [hr1, hr2]
    dsimp only
    exact ⟨hConf, hNoQ, fun _ => hPre,
      ⟨him, hnt, hnp,
        .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
          (.inl ⟨rfl, hx2, hx8, hx3, hx4, rfl⟩))))))))⟩,
      fun _ => h1a.symm ▸ by decide, fun h => absurd (h1a.symm.trans h) (by decide),
      h1a.symm ▸ by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  · obtain ⟨hConf, hNoQ, hPre, hSt, him'⟩ := boot_sw_step spInit him hnt hnp h1c hx2 (by decide)
      (.inl rfl) hC8 (by decide) hImgLo (by decide) (by decide)
    obtain ⟨hr1, hr2⟩ := hSt clk
    dsimp only
    rw [hr1, hr2]
    dsimp only
    exact ⟨hConf, hNoQ, fun _ => hPre,
      ⟨him', hnt, hnp, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨rfl, hx2, hx8, hx3, hx4, hx9,
         bioReadWord32_bioWriteWord32_eq _ sh spInit 0#32 (by decide)⟩)))))))))⟩,
      fun _ => h1c.symm ▸ by decide, fun h => absurd (h1c.symm.trans h) (by decide),
      h1c.symm ▸ by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun o ho => by
        unfold bioWriteWord32 bioWriteMasked routeAddr
        dsimp only
        exact Vec4.get_set_of_ne _ ho.symm _⟩
  · obtain ⟨hConf, hNoQ, hPre, hSt, him'⟩ :=
      boot_sw_step (spInit + 4#32) him hnt hnp h1e hx2 (by decide) (.inr rfl) hC9 (by decide)
      (by
        have h4 : (spInit + 4#32).toNat = spInit.toNat + 4 := by decide
        rw [h4]
        omega)
      (by decide) (by decide)
    obtain ⟨hr1, hr2⟩ := hSt clk
    dsimp only
    rw [hr1, hr2]
    dsimp only
    exact ⟨hConf, hNoQ, fun _ => hPre,
      ⟨him', hnt, hnp, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        ⟨rfl, hx2, hx8, hx3, hx4, hx9,
         (bioReadWord32_bioWriteWord32_ne _ sh (spInit + 4#32) spInit 0#32
           (by decide) (by decide) (by decide)).trans hsp0,
         bioReadWord32_bioWriteWord32_eq _ sh (spInit + 4#32) 0#32 (by decide)⟩)))))))))⟩,
      fun _ => h1e.symm ▸ by decide, fun h => absurd (h1e.symm.trans h) (by decide),
      h1e.symm ▸ by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun o ho => by
        unfold bioWriteWord32 bioWriteMasked routeAddr
        dsimp only
        exact Vec4.get_set_of_ne _ ho.symm _⟩
  · obtain ⟨d, hDec, hwf, _, hop, _, _, _, hfm, _, hr19, hr29, hr121, hr221, hrd⟩ :=
      boot_step_unpack him hnt hnp h20 (by decide) (by decide) (.inr rfl) hC10
    have hpcAl : c.pc &&& ~~~1#32 = 0x20#32 := by
      rw [h20]
      decide
    have hConf : Core012ConfinedAt (mlKemLaneCoreId lane) c sh := by
      unfold Core012ConfinedAt
      simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hDec]
      exact ⟨hpcAl.symm ▸ by decide, hpcAl.symm ▸ by decide, hfm, hr19, hr29, hr121, hr221, hrd,
        fun k a ha => by
          rw [bioStepMemAddr_none_of_alu hnt hnp hDec (by
            rw [hop]
            trivial)] at ha
          cases ha⟩
    have hBlk : ∀ k : BitVec 30,
        stepCore (mlKemLaneCoreId lane) c sh { quantum := false, clkCount := k } =
        (c, sh, .blocked (.fifoEmpty (mlKemLaneCoreId lane))) := fun k => by
      rw [stepCore_eq_clean_of_wellFormed _ c sh _ hnt hnp hDec hwf, hop]
      have hReadF : (sh.fifos.get (mlKemLaneCoreId lane)).readable = false := by
        unfold BioFifo.readable
        rw [hEmpty h20]
        rfl
      rcases mlKemLane_three_cases lane with rfl | rfl | rfl
      · exact stepCoreCleanOp_mv_popFifo_empty 0 c sh _ 0 .x10 d.size hReadF
      · exact stepCoreCleanOp_mv_popFifo_empty 1 c sh _ 1 .x10 d.size hReadF
      · exact stepCoreCleanOp_mv_popFifo_empty 2 c sh _ 2 .x10 d.size hReadF
    have hNoQ : NoQuantumAccess (mlKemLaneCoreId lane) c sh := by
      unfold NoQuantumAccess isWaitingQuantum
      rw [hBlk 0#30]
    dsimp only
    rw [hBlk clk]
    exact ⟨hConf, hNoQ, fun hne => absurd h20 hne,
      ⟨him, hnt, hnp, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        ⟨h20, hx2, hx8, hx3, hx4, hx9, hsp0, hsp4⟩)))))))))⟩,
      fun hne => absurd h20 hne, fun _ => ⟨rfl, rfl, rfl⟩,
      h20.symm ▸ by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
