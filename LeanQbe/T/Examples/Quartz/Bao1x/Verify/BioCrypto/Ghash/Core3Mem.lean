/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.ByteCtStep
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.KahnMultiCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash.StaticCertsGhash
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash.GhashMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.SharedEnv
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 3 Image, IFRAM0 Window-0 `SharedEnv` & `SeparationMem` Model (`BioCrypto.Ghash.Core3Mem`)

Memory, DMA filter, and static image infrastructure for BaoWeb Core 3 `ghash_shoup22_dma_c3`:

1. **Image & Static `NoQuantaRd` / Purity Certificates**: `ghashImemWords` (177 words = 708 B),
   `ghashImg`, `GhashCore3ImemLoaded`, `ghash_all_words_noQuanta`, `ghash_validPcs_meta_ok`,
   `ghash_noQuantaRdAt`, and `ghash_noQuantaRdWord_hiZero`.
2. **IFRAM0 Window-0 Hardware DMA Filter & `Kraken.SharedEnv`**: `Ifram0Window0Config`
   (`BLEP-002` `disableFilterMem = false`, Window 0 `⊆ [0x5000_0000, 0x5001_F000)`, Windows 1..3
   closed, `periGutter = 0x5000_004C`) + `ifram0SharedEnv`.
3. **Disjoint `Kraken.SeparationMem` Model (`GhashMemState`, `mkGhashMem`)**:
   - Core 3 private SRAM `[0x02D0, 0x1000)` (`844` words = stack locals + `T0..T3`),
   - IFRAM0 `cmd_seq` (`0x5000_0004`), gated `ack_seq` (`0x5000_0008`, `none` until `0x07c`),
     mailbox body (`0x5000_000C..0x5000_0048`), and read-only DMA buffer `[dmaBase, ...)`,
   - keeping `magic` (`0x5000_0000`) and `peri_gutter_sink` (`0x5000_004C`) strictly off-`dmem`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. `ghash_shoup22_dma_c3` Image, IMEM Predicate & `NoQuantaRd` / Purity Certs -/

/-- Exact 177-word (`708` B) IMEM image of `ghash_shoup22_dma_c3`. -/
def ghashImemWords : List (BitVec 32) :=
  imemWordsOfImage ghash_shoup22_dma_c3

/-- Full 708-byte `ByteArray` image mapped at `baseAddr = 0#32`. -/
def ghashImg : ByteArray :=
  ByteArray.mk (words32ToBytes ghashImemWords).toArray

/-- Core 3 IMEM holds every 32-bit word of `ghash_shoup22_dma_c3` at words `0..176`. -/
def GhashCore3ImemLoaded (imems : Vec4 Imem) : Prop :=
  ImemMatchesImage (imems.get 3) ghash_shoup22_dma_c3

theorem ghashImemWords_length : ghashImemWords.length = 177 := by decide +kernel

theorem ghashImg_size : ghashImg.size = 708 := by
  simp only [ghashImg, ByteArray.size, List.size_toArray, words32ToBytes_length,
    ghashImemWords_length]

/-- True iff `pc` is one of the 4 `c.mv rd, x31` clock-read PCs (`0x26, 0x58, 0x82, 0xac`). -/
def isGhashClkPc (pc : BitVec 32) : Bool :=
  pc == 0x26#32 || pc == 0x58#32 || pc == 0x82#32 || pc == 0xac#32

/-- Static `NoQuantaRdWord` check via `decodeStage1Eval`. -/
noncomputable def ghashNoQuantaWord (m : BitVec 32) : Bool :=
  let dec := decodeStage1Eval m
  (dec.decoded_rs1 != 20#5) && (dec.decoded_rs2 != 20#5)

/-- Check `NoQuantaRdWord` at word `i` for aligned `w0`, unaligned `w1[15:0] ++ w0[31:16]`,
and `0#16 ++ w0[31:16]`. -/
noncomputable def checkGhashImemNoQuantaAt (i : Nat) : Bool :=
  let w0 := ghashImemWords.getD i 0#32
  let w1 := ghashImemWords.getD (i + 1) 0#32
  ghashNoQuantaWord w0 &&
  ghashNoQuantaWord (w1.extractLsb' 0 16 ++ w0.extractLsb' 16 16) &&
  ghashNoQuantaWord (0#16 ++ w0.extractLsb' 16 16)

theorem ghash_all_words_noQuanta :
    (List.range 177).all checkGhashImemNoQuantaAt = true := by decide +kernel

/-- Per-PC static check across all 297 instructions of `ghash_shoup22_dma_c3`. -/
noncomputable def checkGhashPcMeta (off : Nat) : Bool :=
  let pc := BitVec.ofNat 32 off
  let lo16 := readU16LE ghashImg off
  let full32 := readU32LE ghashImg off
  match bioDecode lo16 full32 with
  | none => false
  | some d =>
    bioWellFormedInstr d &&
    (isGhashClkPc pc || isPureRv32eBioInstr d) &&
    (d.raddr1 != .x21 && d.raddr2 != .x21 &&
      match d.rd with
      | some rd => rd != .x21 && rd != .x22 && rd != .x23 && rd != .x24 && rd != .x25
      | none => true) &&
    decide (off + d.size ≤ 706) &&
    (match d.instr.op with
     | .BEQ _ _ (.int64 imm) | .BNE _ _ (.int64 imm) | .BLT _ _ (.int64 imm)
     | .BGE _ _ (.int64 imm) | .BLTU _ _ (.int64 imm) | .BGEU _ _ (.int64 imm) =>
       let tgt := (pc + imm.toBitVec.setWidth 32) &&& ~~~1#32
       decide (tgt.toNat < 706 ∧ tgt.toNat % 2 = 0)
     | _ => true)

/-- Exact list of all 297 valid instruction PCs in `ghash_shoup22_dma_c3`. -/
def ghashValidPcsAux : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, pc =>
    if pc < 706 then
      let sz := if ((readU16LE ghashImg pc).extractLsb' 0 2 == 3#2) then 4 else 2
      pc :: ghashValidPcsAux fuel (pc + sz)
    else []

def ghashValidPcs : List Nat := ghashValidPcsAux 300 0

theorem ghash_validPcs_meta_ok :
    ghashValidPcs.all checkGhashPcMeta = true := by decide +kernel

private theorem localWord3_eq_imem (sh : BioSharedState) (idx : Nat) (hidx : idx < 1024) :
    bioReadWord32 3 sh (BitVec.ofNat 32 (4 * idx)) =
      (sh.imems.get 3).readWord (BitVec.ofNat 10 idx) := by
  have htop : ((BitVec.ofNat 32 (4 * idx) &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
  unfold bioReadWord32 routeAddr; dsimp only; rw [htop]
  apply congrArg (sh.imems.get 3).readWord
  have h1 : ((BitVec.ofNat 32 (4 * idx)) &&& ~~~3#32).toNat = 4 * idx := by wnf_omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h1]; omega

private theorem bioReadByte3_local (sh : BioSharedState) (idx lane : Nat)
    (hidx : idx < 1024) (hlane : lane < 4) :
    bioReadByte 3 sh (BitVec.ofNat 32 (4 * idx + lane)) =
      ((sh.imems.get 3).readWord (BitVec.ofNat 10 idx)).extractLsb' (8 * lane) 8 := by
  have hw : bioReadWord32 3 sh (BitVec.ofNat 32 (4 * idx + lane)) =
      (sh.imems.get 3).readWord (BitVec.ofNat 10 idx) := by
    rw [← localWord3_eq_imem sh idx hidx]; unfold bioReadWord32 routeAddr
    rw [show BitVec.ofNat 32 (4 * idx + lane) &&& ~~~3#32 =
      BitVec.ofNat 32 (4 * idx) &&& ~~~3#32 by wnf_omega]
  have hl : ((BitVec.ofNat 32 (4 * idx + lane)).extractLsb' 0 2).toNat = lane := by wnf_omega
  unfold bioReadByte; rw [hw, hl]
  have h4 : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;> rfl

theorem words32ToBytes_getElem (ws : List (BitVec 32)) (off : Nat)
    (hoff : off < 4 * ws.length) :
    ((words32ToBytes ws)[off]'(by rw [words32ToBytes_length]; exact hoff)).toBitVec =
      (ws[off / 4]'(by omega)).extractLsb' (8 * (off % 4)) 8 := by
  induction ws generalizing off with
  | nil => simp at hoff
  | cons w rest ih =>
    simp only [words32ToBytes, u32ToLEBytes, List.cons_append, List.nil_append]
    match off with
    | 0 | 1 | 2 | 3 => rfl
    | off' + 4 =>
      have ho' : off' < 4 * rest.length := by simp at hoff; omega
      simpa [Nat.add_div_right _ (by decide : 0 < 4), Nat.add_mod_right] using ih off' ho'

theorem ghashImemRead {sh : BioSharedState} (him : GhashCore3ImemLoaded sh.imems)
    {idx : Nat} (hi : idx < 177) :
    (sh.imems.get 3).readWord (BitVec.ofNat 10 idx) =
      ghashImemWords[idx]'(by rw [ghashImemWords_length]; exact hi) :=
  him idx (by change idx < ghashImemWords.length; rw [ghashImemWords_length]; exact hi)

theorem ghashCodeMatchesImage {sh : BioSharedState} (him : GhashCore3ImemLoaded sh.imems) :
    bioCodeMatchesImage 3 sh ghashImg 0#32 := by
  refine ⟨by rw [ghashImg_size]; decide, ?_, ?_⟩
  · intro off hoff
    rw [ghashImg_size] at hoff; left
    simp only [BitVec.zero_add, BitVec.toNat_ofNat]; omega
  · intro off hoff
    have hoff' : off < 708 := ghashImg_size ▸ hoff
    have haddr : 0#32 + BitVec.ofNat 32 off = BitVec.ofNat 32 (4 * (off / 4) + off % 4) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.zero_add, BitVec.toNat_ofNat]; omega
    rw [haddr, bioReadByte3_local sh (off / 4) (off % 4) (by omega) (by omega),
      ghashImemRead him (by omega)]
    unfold byteAt; rw [dite_eq_left hoff]
    change _ = ((words32ToBytes ghashImemWords)[off]'(by
      rw [words32ToBytes_length, ghashImemWords_length]; omega)).toBitVec
    rw [words32ToBytes_getElem ghashImemWords off (by rw [ghashImemWords_length]; omega)]

private theorem bioReadWord32_ghash {sh : BioSharedState} (him : GhashCore3ImemLoaded sh.imems)
    {pc : BitVec 32} (hlt : pc.toNat < 708) :
    bioReadWord32 3 sh pc = ghashImemWords.getD (pc.toNat / 4) 0#32 := by
  let i := pc.toNat / 4
  have hi : i < 177 := by omega
  have hEq : bioReadWord32 3 sh pc = bioReadWord32 3 sh (BitVec.ofNat 32 (4 * i)) := by
    unfold bioReadWord32 routeAddr
    rw [show pc &&& ~~~3#32 = BitVec.ofNat 32 (4 * i) &&& ~~~3#32 by dsimp only [i]; wnf_omega]
  rw [hEq, localWord3_eq_imem sh i (by omega), ghashImemRead him hi]
  simp [i, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show pc.toNat / 4 < ghashImemWords.length by
      rw [ghashImemWords_length]; omega)]

theorem ghash_noQuantaRdWord_hiZero {sh : BioSharedState} (him : GhashCore3ImemLoaded sh.imems)
    {pc : BitVec 32} (hlt : pc.toNat < 708) :
    NoQuantaRdWord (0#16 ++ (bioReadWord32 3 sh pc).extractLsb' 16 16) := by
  have hi : pc.toNat / 4 < 177 := by omega
  have hchk := List.all_eq_true.mp ghash_all_words_noQuanta (pc.toNat / 4) (List.mem_range.mpr hi)
  simp only [checkGhashImemNoQuantaAt, ghashNoQuantaWord, Bool.and_eq_true, bne_iff_ne] at hchk
  unfold NoQuantaRdWord; rw [bioReadWord32_ghash him hlt, picoDecodeAll_eq_direct]
  exact hchk.2

/-- `NoQuantaRdAt 3 sh pc` holds for EVERY even PC `≤ 706` whenever `GhashCore3ImemLoaded`. -/
theorem ghash_noQuantaRdAt {sh : BioSharedState} (him : GhashCore3ImemLoaded sh.imems)
    {pc : BitVec 32} (hle : pc.toNat ≤ 706) (heven : pc.toNat % 2 = 0) :
    NoQuantaRdAt 3 sh pc := by
  let i := pc.toNat / 4
  have hi : i < 177 := by omega
  have hchk := List.all_eq_true.mp ghash_all_words_noQuanta i (List.mem_range.mpr hi)
  simp only [checkGhashImemNoQuantaAt, ghashNoQuantaWord, Bool.and_eq_true, bne_iff_ne] at hchk
  have hw0 : bioReadWord32 3 sh pc = ghashImemWords.getD i 0#32 :=
    bioReadWord32_ghash him (by omega)
  have hpcAl : pc &&& ~~~1#32 = pc := by wnf_omega
  unfold NoQuantaRdAt picoLatchedWord; dsimp only
  try rw [hpcAl]
  by_cases h1 : pc.getLsbD 1 = true
  · have hlo : bioFetchHalf 3 sh pc = (ghashImemWords.getD i 0#32).extractLsb' 16 16 := by
      unfold bioFetchHalf bioReadHalf; rw [hw0, h1]; rfl
    have hpc2 : pc.toNat % 4 = 2 := by
      have := h1; simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq,
        decide_eq_true_eq] at this; omega
    by_cases hne : ((bioFetchHalf 3 sh pc).extractLsb' 0 2 != 3#2) = true
    · rw [h1, hne]; simp only [Bool.and_self, ↓reduceIte, hlo]
      change (picoDecodeAll (0#16 ++ (ghashImemWords.getD i 0#32).extractLsb' 16 16)).decoded_rs1 ≠
          20#5 ∧
        (picoDecodeAll (0#16 ++ (ghashImemWords.getD i 0#32).extractLsb' 16 16)).decoded_rs2 ≠ 20#5
      rw [picoDecodeAll_eq_direct]; exact hchk.2
    · rw [h1, Bool.eq_false_iff.mpr hne]; simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have hlt706 : pc.toNat < 706 := by
        by_cases h : pc.toNat < 706
        · exact h
        · exfalso
          have hp : pc = 706#32 := BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)
          have hlo' : bioFetchHalf 3 sh 706#32 =
              (ghashImemWords.getD 176 0#32).extractLsb' 16 16 := by
            simpa [i, hp] using hlo
          rw [hp, hlo'] at hne; exact hne (by decide +kernel)
      have hw1 : bioReadWord32 3 sh (pc + 2#32) = ghashImemWords.getD (i + 1) 0#32 := by
        have hlt2 : (pc + 2#32).toNat < 708 := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [bioReadWord32_ghash him hlt2]
        have hd : (pc + 2#32).toNat / 4 = i + 1 := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hd]
      have h2f : (pc + 2#32).getLsbD 1 = false := by
        simp only [BitVec.getLsbD, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]; omega
      have hfw : bioFetchWord32 3 sh pc =
          (ghashImemWords.getD (i + 1) 0#32).extractLsb' 0 16 ++
            (ghashImemWords.getD i 0#32).extractLsb' 16 16 := by
        unfold bioFetchWord32 bioReadHalf; rw [hw0, hw1, h1, h2f]; rfl
      rw [hfw, picoDecodeAll_eq_direct]; exact hchk.1.2
  · have h0f : pc.getLsbD 1 = false := Bool.eq_false_iff.mpr h1
    have hpc0 : pc.toNat % 4 = 0 := by
      have := h0f; simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq,
        decide_eq_false_iff_not] at this; omega
    rw [h0f]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have h2t : (pc + 2#32).getLsbD 1 = true := by
      simp only [BitVec.getLsbD, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; omega
    have hw2 : bioReadWord32 3 sh (pc + 2#32) = ghashImemWords.getD i 0#32 := by
      rw [← hw0]; unfold bioReadWord32 routeAddr
      rw [show (pc + 2#32) &&& ~~~3#32 = pc &&& ~~~3#32 by clear hw0 hchk him; wnf_omega]
    have hfw : bioFetchWord32 3 sh pc = ghashImemWords.getD i 0#32 := by
      unfold bioFetchWord32 bioReadHalf; rw [hw0, hw2, h0f, h2t]
      simp only [Bool.false_eq_true, ↓reduceIte]
      generalize ghashImemWords.getD i 0#32 = w; wnf_bv
    rw [hfw, picoDecodeAll_eq_direct]; exact hchk.1.1

/-! ## 2. IFRAM0 Window-0 Hardware DMA Filter (`Ifram0Window0Config`) & `Kraken.SharedEnv` -/

def ifram0Base : BitVec 32 := 0x50000000#32
def ifram0BufMin : BitVec 32 := 0x50000080#32
def ifram0SafeEnd : BitVec 32 := 0x5001F000#32
def ifram0PeriGutter : BitVec 32 := 0x5000004C#32

/-- Hardware least-privilege IFRAM0 Window-0 DMA filter configuration matching
`bao1x-bio-loader/src/filter.rs` (`BLEP-002` + `SAFE_IFRAM0` / 20 KiB subrange). -/
def Ifram0Window0Config (cfg : FilterConfig) : Prop :=
  cfg.disableFilterMem = false ∧
  cfg.r0.base = 0x50000#20 ∧
  5 ≤ cfg.r0.length.toNat ∧ cfg.r0.length.toNat ≤ 31 ∧
  cfg.r1.length = 0#20 ∧ cfg.r2.length = 0#20 ∧ cfg.r3.length = 0#20 ∧
  cfg.periGutter = ifram0PeriGutter

/-- Exclusive upper byte bound of IFRAM0 Window 0 (`≤ 0x5001_F000`). -/
def ifram0Window0End (cfg : FilterConfig) : Nat :=
  0x50000000 + 4096 * cfg.r0.length.toNat

theorem ifram0Window0_filterAllows_iff {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    (a : BitVec 32) :
    filterAllows cfg a = true ↔
      0x50000000 ≤ a.toNat ∧ a.toNat < ifram0Window0End cfg := by
  rcases hcfg with ⟨hdis, hbase, hlo, hhi, hr1, hr2, hr3, _⟩
  have hclosed : ∀ r : FilterRange, r.length = 0#20 →
      ∀ p : BitVec 20, filterRangeMatches r p = false := fun r hl p => by
    unfold filterRangeMatches; dsimp only; rw [hl]
    have hlt : (0x0FFFFF#21).ult (r.base.zeroExtend 21 + (0#20).zeroExtend 21) = false := by
      have := r.base.isLt; unfold BitVec.ult; simp; omega
    have htr : (r.base.zeroExtend 21 + (0#20).zeroExtend 21).truncate 20 = r.base := by wnf_omega
    rw [hlt, ite_eq_right (by decide), htr]
    unfold BitVec.ult; simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq,
      decide_eq_false_iff_not]; omega
  unfold filterAllows; dsimp only
  rw [hdis, hclosed cfg.r1 hr1, hclosed cfg.r2 hr2, hclosed cfg.r3 hr3]
  simp only [Bool.false_or, Bool.or_false]
  unfold filterRangeMatches; dsimp only; rw [hbase]
  have hsum : ((0x50000#20).zeroExtend 21 + cfg.r0.length.zeroExtend 21).toNat =
      0x50000 + cfg.r0.length.toNat := by
    simp only [BitVec.toNat_add, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hnoSat : (0x0FFFFF#21).ult ((0x50000#20).zeroExtend 21 + cfg.r0.length.zeroExtend 21) =
      false := by
    unfold BitVec.ult; rw [hsum]; simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  rw [hnoSat, ite_eq_right (by decide)]
  have htr : (((0x50000#20).zeroExtend 21 + cfg.r0.length.zeroExtend 21).truncate 20).toNat =
      0x50000 + cfg.r0.length.toNat := by
    simp only [BitVec.truncate, BitVec.toNat_setWidth, hsum]; omega
  have hpg : (a.extractLsb' 12 20).toNat = a.toNat / 4096 := by
    have := a.isLt
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by omega)
  unfold BitVec.ult ifram0Window0End
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    hpg, htr, BitVec.toNat_ofNat]; omega

theorem ifram0Window0_routeAddr {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {a : BitVec 32} (hlo : 0x50000000 ≤ a.toNat) (hhi : a.toNat < ifram0Window0End cfg) :
    routeAddr cfg a = .bdmaPeri (a &&& ~~~3#32) false ∧ isFlatBioAddr cfg a := by
  have htop4 : ((a &&& ~~~3#32).extractLsb' 28 4 == 0#4) = false := by
    have := hcfg.2.2.2.1; unfold ifram0Window0End at hhi; wnf_omega
  have htop3 : ((a &&& ~~~3#32).extractLsb' 29 3 == 0b010#3) = true := by
    have := hcfg.2.2.2.1; unfold ifram0Window0End at hhi; wnf_omega
  have hal : filterAllows cfg (a &&& ~~~3#32) = true := by
    rw [ifram0Window0_filterAllows_iff hcfg]
    have hle : (a &&& ~~~3#32).toNat ≤ a.toNat := by wnf_omega
    have hge : 0x50000000 ≤ (a &&& ~~~3#32).toNat := by wnf_omega
    omega
  have hr : routeAddr cfg a = .bdmaPeri (a &&& ~~~3#32) false := by
    unfold routeAddr; dsimp only; rw [htop4, htop3, hal]; rfl
  exact ⟨hr, Or.inr (Or.inl hr)⟩

/-- Hardware containment: every address outside IFRAM0 Window 0 (including RRAM, Main SRAM,
USB IFRAM1, Page 31 `boot1` UART, and all MMIO) is strictly blocked by `filterAllows cfg`. -/
theorem ifram0Window0_blocks_outside {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {a : BitVec 32} (hout : a.toNat < 0x50000000 ∨ ifram0Window0End cfg ≤ a.toNat) :
    filterAllows cfg a = false := by
  cases hf : filterAllows cfg a
  · rfl
  · have ⟨h1, h2⟩ := (ifram0Window0_filterAllows_iff hcfg a).mp hf; omega

/-- Formal `Kraken.SharedEnv` for IFRAM0 Window-0 DMA transactions: permits ONLY 4B-aligned
32-bit accesses inside `[0x5000_0000, ifram0Window0End cfg)` excluding `peri_gutter_sink`
(`0x5000_004C`) with `routeAddr cfg addr = .bdmaPeri addr false`. -/
noncomputable def ifram0SharedEnv (cfg : FilterConfig) :
    Kraken.SharedEnv (Kraken.MemReq 32) Kraken.MemReq.Reply :=
  Kraken.SharedEnv.ofTotal ExtMem
    (fun req _ =>
      match req with
      | .load addr bits =>
        bits = 32 ∧ addr.toNat % 4 = 0 ∧
        0x50000000 ≤ addr.toNat ∧ addr.toNat < ifram0Window0End cfg ∧
        addr ≠ ifram0PeriGutter ∧ routeAddr cfg addr = .bdmaPeri addr false
      | @Kraken.MemReq.store _ addr bits _ =>
        bits = 32 ∧ addr.toNat % 4 = 0 ∧
        0x50000000 ≤ addr.toNat ∧ addr.toNat < ifram0Window0End cfg ∧
        addr ≠ ifram0PeriGutter ∧ routeAddr cfg addr = .bdmaPeri addr false)
    (fun req ext reply ext' =>
      match req, reply with
      | .load addr 32, v => v = ext.readWord (addr.extractLsb' 2 30) ∧ ext' = ext
      | .load _ _, _ => False
      | @Kraken.MemReq.store _ addr 32 v, () =>
        ext' = ext.writeWord (addr.extractLsb' 2 30) v
      | @Kraken.MemReq.store _ _ _ _, _ => False)
    (fun req ext hok => by
      cases req with
      | load addr bits =>
        rcases hok with ⟨rfl, _⟩; exact ⟨ext.readWord (addr.extractLsb' 2 30), ext, rfl, rfl⟩
      | @store addr bits v =>
        rcases hok with ⟨rfl, _⟩; exact ⟨(), ext.writeWord (addr.extractLsb' 2 30) v, rfl⟩)

/-! ## 3. Word-Backed Memory Model & `Kraken.SeparationMem` Rules -/

/-- Functional update on a finite word array `Fin n → BitVec 32`. -/
noncomputable def wordArrSet {n : Nat} (arr : Fin n → BitVec 32) (i : Fin n) (v : BitVec 32) :
    Fin n → BitVec 32 :=
  fun j => if j = i then v else arr j

@[simp] theorem wordArrSet_same {n : Nat} (arr : Fin n → BitVec 32) (i : Fin n) (v : BitVec 32) :
    wordArrSet arr i v i = v := by simp [wordArrSet]

@[simp] theorem wordArrSet_ne {n : Nat} (arr : Fin n → BitVec 32) {i j : Fin n}
    (hne : j ≠ i) (v : BitVec 32) :
    wordArrSet arr i v j = arr j := by simp [wordArrSet, hne]

/-- Complete memory state tracked inside `Kraken.Mem 32` for Core 3 GHASH:
- `sram`: 844 words at `0x02D0..0x1000` (`0..11` stack locals, `12..75` `T0[16]`,
  `76..331` `T3[64]`, `332..587` `T2[64]`, `588..843` `T1[64]`),
- `mbCmd`: `cmd_seq` at `0x5000_0004`,
- `mbAck?`: `none` during job body (`ack_seq` off-`dmem`), `some v` ONLY for `0x07c`,
- `mbBody`: 16 words at `0x5000_000C..0x5000_0048` (`opcode..jobs_completed`),
- `dmaBase`, `dmaWords`: read-only IFRAM0 DMA input blocks (`[dmaBase, dmaBase + 4*len)`). -/
structure GhashMemState where
  sram     : Fin 844 → BitVec 32
  mbCmd    : BitVec 32
  mbAck?   : Option (BitVec 32)
  mbBody   : Fin 16 → BitVec 32
  dmaBase  : BitVec 32
  dmaWords : List (BitVec 32)

/-- Valid non-overlapping DMA buffer inside IFRAM0 Window 0 (`[0x5000_0080, ifram0Window0End)`). -/
def GhashDmaValid (cfg : FilterConfig) (dmaBase : BitVec 32) (dmaWords : List (BitVec 32)) : Prop :=
  dmaBase.toNat % 4 = 0 ∧
  0x50000080 ≤ dmaBase.toNat ∧
  dmaBase.toNat + 4 * dmaWords.length ≤ ifram0Window0End cfg

/-- Disjoint `Kraken.Mem 32` encoding of `GhashMemState`. -/
noncomputable def mkGhashMem (m : GhashMemState) : Mem 32 :=
  let sramM := (words32ToBytes (List.ofFn m.sram)).At 0x02D0#32
  let cmdM  := (u32ToLEBytes m.mbCmd).At 0x50000004#32
  let ackM  := match m.mbAck? with | none => ∅ | some v => (u32ToLEBytes v).At 0x50000008#32
  let bodyM := (words32ToBytes (List.ofFn m.mbBody)).At 0x5000000C#32
  let dmaM  := (words32ToBytes m.dmaWords).At m.dmaBase
  (((sramM.union cmdM).union ackM).union bodyM).union dmaM

private theorem mem_At_range_disjoint {bs₁ bs₂ : List UInt8} {a₁ a₂ : BitVec 32}
    (h1 : a₁.toNat + bs₁.length ≤ 2 ^ 32) (h2 : a₂.toNat + bs₂.length ≤ 2 ^ 32)
    (hsep : a₁.toNat + bs₁.length ≤ a₂.toNat ∨ a₂.toNat + bs₂.length ≤ a₁.toNat) :
    (bs₁.At a₁).inter (bs₂.At a₂) = ∅ := by
  rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]
  intro k hk
  rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff, _root_.mem_At_iff, _root_.mem_At_iff]
    at hk
  rcases hk with ⟨⟨i, hi, rfl⟩, ⟨j, hj, heq⟩⟩
  have hn := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hn; omega

private theorem mem_union_inter_eq_empty {a b c : Mem 32}
    (h1 : a.inter c = ∅) (h2 : b.inter c = ∅) : (a.union b).inter c = ∅ := by
  rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem] at h1 h2 ⊢
  intro k hk
  rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff, Std.ExtHashMap.union_eq,
    Std.ExtHashMap.mem_union_iff] at hk
  rcases hk with ⟨ha | hb, hc⟩
  · exact h1 k (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨ha, hc⟩)
  · exact h2 k (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hb, hc⟩)

private theorem mem_empty_inter (m : Mem 32) : (∅ : Mem 32).inter m = ∅ := by
  rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
  rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk; exact absurd hk.1 (by simp)

private theorem mem_inter_empty (m : Mem 32) : m.inter ∅ = ∅ := by
  rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
  rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk; exact absurd hk.2 (by simp)

/-- Pairwise disjointness of the 5 regions composing `mkGhashMem m`. -/
theorem mkGhashMem_parts_disj {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    (m : GhashMemState) (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords) :
    let sramM := (words32ToBytes (List.ofFn m.sram)).At 0x02D0#32
    let cmdM  := (u32ToLEBytes m.mbCmd).At 0x50000004#32
    let ackM  := match m.mbAck? with | none => ∅ | some v => (u32ToLEBytes v).At 0x50000008#32
    let bodyM := (words32ToBytes (List.ofFn m.mbBody)).At 0x5000000C#32
    let dmaM  := (words32ToBytes m.dmaWords).At m.dmaBase
    sramM.inter cmdM = ∅ ∧ sramM.inter ackM = ∅ ∧ cmdM.inter ackM = ∅ ∧
    sramM.inter bodyM = ∅ ∧ cmdM.inter bodyM = ∅ ∧ ackM.inter bodyM = ∅ ∧
    sramM.inter dmaM = ∅ ∧ cmdM.inter dmaM = ∅ ∧ ackM.inter dmaM = ∅ ∧ bodyM.inter dmaM = ∅ := by
  have hend : ifram0Window0End cfg ≤ 0x5001F000 := by
    unfold ifram0Window0End; have := hcfg.2.2.2.1; omega
  have hu4 : ∀ w : BitVec 32, (u32ToLEBytes w).length = 4 := fun _ => rfl
  have hsL : (words32ToBytes (List.ofFn m.sram)).length = 3376 := by
    rw [words32ToBytes_length, List.length_ofFn]
  have hbL : (words32ToBytes (List.ofFn m.mbBody)).length = 64 := by
    rw [words32ToBytes_length, List.length_ofFn]
  have hdL : (words32ToBytes m.dmaWords).length = 4 * m.dmaWords.length := words32ToBytes_length _
  have hdb : 0x50000080 ≤ m.dmaBase.toNat := hdma.2.1
  have hde : m.dmaBase.toNat + 4 * m.dmaWords.length ≤ 0x5001F000 := by have := hdma.2.2; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mem_At_range_disjoint (by rw [hsL]; decide) (by rw [hu4]; decide)
      (Or.inl (by rw [hsL]; decide))
  · cases m.mbAck? with
    | none => exact mem_inter_empty _
    | some v =>
      exact mem_At_range_disjoint (by rw [hsL]; decide) (by rw [hu4]; decide)
        (Or.inl (by rw [hsL]; decide))
  · cases m.mbAck? with
    | none => exact mem_inter_empty _
    | some v =>
      exact mem_At_range_disjoint (by rw [hu4]; decide) (by rw [hu4]; decide)
        (Or.inl (by rw [hu4]; decide))
  · exact mem_At_range_disjoint (by rw [hsL]; decide) (by rw [hbL]; decide)
      (Or.inl (by rw [hsL]; decide))
  · exact mem_At_range_disjoint (by rw [hu4]; decide) (by rw [hbL]; decide)
      (Or.inl (by rw [hu4]; decide))
  · cases m.mbAck? with
    | none => exact mem_empty_inter _
    | some v =>
      exact mem_At_range_disjoint (by rw [hu4]; decide) (by rw [hbL]; decide)
        (Or.inl (by rw [hu4]; decide))
  · exact mem_At_range_disjoint (by rw [hsL]; decide) (by rw [hdL]; omega)
      (Or.inl (by rw [hsL]; simp only [BitVec.toNat_ofNat]; omega))
  · exact mem_At_range_disjoint (by rw [hu4]; decide) (by rw [hdL]; omega)
      (Or.inl (by rw [hu4]; simp only [BitVec.toNat_ofNat]; omega))
  · cases m.mbAck? with
    | none => exact mem_empty_inter _
    | some v =>
      exact mem_At_range_disjoint (by rw [hu4]; decide) (by rw [hdL]; omega)
        (Or.inl (by rw [hu4]; simp only [BitVec.toNat_ofNat]; omega))
  · exact mem_At_range_disjoint (by rw [hbL]; decide) (by rw [hdL]; omega)
      (Or.inl (by rw [hbL]; simp only [BitVec.toNat_ofNat]; omega))

/-- **`Kraken.SeparationMem` Private-SRAM Table Decomposition (`ghash_sram_tables_sep`):**
Splits Core 3's 3,376 B private SRAM (`0x02D0..0x1000`, 844 words) via `Mem.At_append_sep` into
five strictly disjoint separating regions:
`locals (0x02D0, 48B) ⋆ T0[16] (0x0300, 256B) ⋆ T3[64] (0x0400, 1024B) ⋆`
`T2[64] (0x0800, 1024B) ⋆ T1[64] (0x0C00, 1024B)`. -/
theorem ghash_sram_tables_sep (loc t0 t3 t2 t1 : List (BitVec 32))
    (hloc : loc.length = 12) (ht0 : t0.length = 64)
    (ht3 : t3.length = 256) (ht2 : t2.length = 256) (ht1 : t1.length = 256) :
    Eq ((words32ToBytes (loc ++ t0 ++ t3 ++ t2 ++ t1)).At 0x02D0#32) =
      Eq ((words32ToBytes loc).At 0x02D0#32) ⋆
      Eq ((words32ToBytes t0).At 0x0300#32) ⋆
      Eq ((words32ToBytes t3).At 0x0400#32) ⋆
      Eq ((words32ToBytes t2).At 0x0800#32) ⋆
      Eq ((words32ToBytes t1).At 0x0C00#32) := by
  have happ : ∀ a b : List (BitVec 32),
      words32ToBytes (a ++ b) = words32ToBytes a ++ words32ToBytes b := fun a b => by
    induction a with
    | nil => rfl
    | cons x xs ih => simp [words32ToBytes, ih, List.append_assoc]
  have hl0 : (words32ToBytes loc).length = 48 := by rw [words32ToBytes_length, hloc]
  have hl1 : (words32ToBytes t0).length = 256 := by rw [words32ToBytes_length, ht0]
  have hl2 : (words32ToBytes t3).length = 1024 := by rw [words32ToBytes_length, ht3]
  have hl3 : (words32ToBytes t2).length = 1024 := by rw [words32ToBytes_length, ht2]
  have hl4 : (words32ToBytes t1).length = 1024 := by rw [words32ToBytes_length, ht1]
  simp only [happ]
  rw [Mem.At_append_sep _ _ 0x02D0#32 (by simp [hl0, hl1, hl2, hl3, hl4]),
    Mem.At_append_sep _ _ 0x02D0#32 (by simp [hl0, hl1, hl2, hl3]),
    Mem.At_append_sep _ _ 0x02D0#32 (by simp [hl0, hl1, hl2]),
    Mem.At_append_sep _ _ 0x02D0#32 (by simp [hl0, hl1])]
  simp only [List.length_append, hl0, hl1, hl2, hl3]
  rfl

/-- Domain, code-disjointness, `magic`/`peri_gutter_sink`/`ack_seq` off-`dmem` invariants. -/
theorem mkGhashMem_invariants {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    (m : GhashMemState) (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords) :
    BioNoAliasDom cfg (mkGhashMem m) ∧
    (∀ a : BitVec 32, a ∈ mkGhashMem m → ¬ (0 ≤ a.toNat ∧ a.toNat < 708)) ∧
    (∀ k < 4, 0x5000004C#32 + BitVec.ofNat 32 k ∉ mkGhashMem m) ∧
    (∀ k < 4, 0x50000000#32 + BitVec.ofNat 32 k ∉ mkGhashMem m) ∧
    (m.mbAck? = none → ∀ k < 4, 0x50000008#32 + BitVec.ofNat 32 k ∉ mkGhashMem m) := by
  have hend : ifram0Window0End cfg ≤ 0x5001F000 := by
    unfold ifram0Window0End; have := hcfg.2.2.2.1; omega
  have h5 : 0x50005000 ≤ ifram0Window0End cfg := by
    unfold ifram0Window0End; have := hcfg.2.2.1; omega
  have hmemCases : ∀ a : BitVec 32, a ∈ mkGhashMem m →
      (0x02D0 ≤ a.toNat ∧ a.toNat < 0x1000) ∨
      (0x50000004 ≤ a.toNat ∧ a.toNat < 0x50000008) ∨
      (m.mbAck?.isSome = true ∧ 0x50000008 ≤ a.toNat ∧ a.toNat < 0x5000000C) ∨
      (0x5000000C ≤ a.toNat ∧ a.toNat < 0x5000004C) ∨
      (0x50000080 ≤ a.toNat ∧ a.toNat < ifram0Window0End cfg) := by
    intro a ha; unfold mkGhashMem at ha
    simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at ha
    rcases ha with (((hs | hc) | hack) | hb) | hd
    · rw [_root_.mem_At_iff, words32ToBytes_length, List.length_ofFn] at hs
      rcases hs with ⟨i, hi, rfl⟩; left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · rw [_root_.mem_At_iff] at hc; rcases hc with ⟨i, hi, rfl⟩
      have hi4 : i < 4 := hi; right; left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · cases hk : m.mbAck? with
      | none => rw [hk] at hack; exact absurd hack (by simp)
      | some v =>
        rw [hk, _root_.mem_At_iff] at hack; rcases hack with ⟨i, hi, rfl⟩
        have hi4 : i < 4 := hi; right; right; left
        refine ⟨by simp, ?_, ?_⟩ <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    · rw [_root_.mem_At_iff, words32ToBytes_length, List.length_ofFn] at hb
      rcases hb with ⟨i, hi, rfl⟩; right; right; right; left
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · rw [_root_.mem_At_iff, words32ToBytes_length] at hd
      rcases hd with ⟨i, hi, rfl⟩; right; right; right; right
      have := hdma.2.1; have := hdma.2.2; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rcases hmemCases a ha with h1 | h2 | ⟨_, h3⟩ | h4 | h5'
    · exact Or.inl h1.2
    · exact (ifram0Window0_routeAddr hcfg (by omega) (by omega)).2
    · exact (ifram0Window0_routeAddr hcfg (by omega) (by omega)).2
    · exact (ifram0Window0_routeAddr hcfg (by omega) (by omega)).2
    · exact (ifram0Window0_routeAddr hcfg (by omega) (by omega)).2
  · intro a ha ⟨_, hlt⟩
    rcases hmemCases a ha with h1 | h2 | ⟨_, h3⟩ | h4 | h5' <;> omega
  · intro k hk hm
    have ha : (0x5000004C#32 + BitVec.ofNat 32 k).toNat = 0x5000004C + k := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rcases hmemCases _ hm with h1 | h2 | ⟨_, h3⟩ | h4 | h5' <;> omega
  · intro k hk hm
    have ha : (0x50000000#32 + BitVec.ofNat 32 k).toNat = 0x50000000 + k := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rcases hmemCases _ hm with h1 | h2 | ⟨_, h3⟩ | h4 | h5' <;> omega
  · intro hnone k hk hm
    have ha : (0x50000008#32 + BitVec.ofNat 32 k).toNat = 0x50000008 + k := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rcases hmemCases _ hm with h1 | h2 | ⟨hsome, _⟩ | h4 | h5'
    · omega
    · omega
    · simp [hnone] at hsome
    · omega
    · omega

/-! ## 4. Generic Disjoint-Union `Mem.loadInt` / `Mem.storeInt` Rules for `mkGhashMem` -/

private theorem u32ToLEBytes_eq_toBytes (v : BitVec 32) :
    u32ToLEBytes v = Int.toBytes 4 v.toInt := by
  have hlen : (Int.toBytes 4 v.toInt).length = 4 := Int.toBytes_length 4 v.toInt
  apply List.ext_getElem (by simp [u32ToLEBytes, hlen])
  intro k hk _
  have hk4 : k < 4 := by simpa [u32ToLEBytes] using hk
  apply UInt8.toBitVec_inj.mp
  rw [LeanQbe.T.FC.Wnf.toBytes_getElem_toBitVec (n := 4) (w := 32) rfl v hk4]
  have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;> rfl

theorem ofInt_ofBytes_u32ToLEBytes (v : BitVec 32) :
    BitVec.ofInt 32 (Int.ofBytes (u32ToLEBytes v)) = v := by
  simp only [u32ToLEBytes, Int.ofBytes, List.foldr, UInt8.toNat]; wnf_omega

private theorem mem_union_getElem?_of_disj {a b : Mem 32} (hd : a.inter b = ∅) (k : BitVec 32) :
    (a.union b)[k]? = (b.union a)[k]? := by
  rw [Std.ExtHashMap.union_comm_of_disjoint _ _ hd]

private theorem loadInt_union_words {ws : List (BitVec 32)} {base : BitVec 32} {other : Mem 32}
    (hdisj : ((words32ToBytes ws).At base).inter other = ∅)
    {i : Nat} (hi : i < ws.length) (hfit : base.toNat + 4 * ws.length ≤ 2 ^ 32) :
    Mem.loadInt (((words32ToBytes ws).At base).union other)
      (base + BitVec.ofNat 32 (4 * i)) 4 = some (Int.ofBytes (u32ToLEBytes ws[i])) := by
  rw [Std.ExtHashMap.union_comm_of_disjoint _ _ hdisj]
  have hget : ∀ k < 4,
      (other.union ((words32ToBytes ws).At base)).get?
        (base + BitVec.ofNat 32 (4 * i) + BitVec.ofNat 32 k) =
      some (UInt8.ofBitVec (ws[i].extractLsb' (8 * k) 8)) := fun k hk => by
    have hadd : base + BitVec.ofNat 32 (4 * i) + BitVec.ofNat 32 k =
        base + BitVec.ofNat 32 (4 * i + k) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hadd, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
      Std.ExtHashMap.getElem?_union]
    have hg := get?_At_idx (words32ToBytes ws) base (4 * i + k) (by omega)
      (by rw [words32ToBytes_length]; omega)
    rw [Std.ExtHashMap.get?_eq_getElem?] at hg
    rw [hg, List.getElem?_eq_getElem (by rw [words32ToBytes_length]; omega), Option.some_or]
    congr 1; apply UInt8.toBitVec_inj.mp
    rw [words32ToBytes_getElem ws (4 * i + k) (by omega)]
    have hdiv : (4 * i + k) / 4 = i := by omega
    have hmod : (4 * i + k) % 4 = k := by omega
    simp only [hdiv, hmod]
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def,
    show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.map_cons, List.map_nil, hget 0 (by omega), hget 1 (by omega),
    hget 2 (by omega), hget 3 (by omega), List.mapM_cons, List.mapM_nil, id_eq,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, u32ToLEBytes]

private theorem storeInt_union_wordArr {n : Nat} (arr : Fin n → BitVec 32) (base : BitVec 32)
    (i : Fin n) (v : BitVec 32) (hfit : base.toNat + 4 * n ≤ 2 ^ 32)
    (other : Mem 32) (hdisj : ((words32ToBytes (List.ofFn arr)).At base).inter other = ∅) :
    Mem.storeInt (((words32ToBytes (List.ofFn arr)).At base).union other)
      (base + BitVec.ofNat 32 (4 * i.val)) 4 v.toInt =
      ((words32ToBytes (List.ofFn (wordArrSet arr i v))).At base).union other := by
  rw [LeanQbe.T.mem_storeInt_def, LeanQbe.T.mem_storeBytes_def, ← u32ToLEBytes_eq_toBytes v]
  apply Std.ExtHashMap.ext_getElem?; intro a
  simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
  have hlenV : (u32ToLEBytes v).length = 4 := rfl
  have hlenA : (words32ToBytes (List.ofFn arr)).length = 4 * n := by
    rw [words32ToBytes_length, List.length_ofFn]
  have hlenU : (words32ToBytes (List.ofFn (wordArrSet arr i v))).length = 4 * n := by
    rw [words32ToBytes_length, List.length_ofFn]
  have hbaseLt : base.toNat < 2 ^ 32 := base.isLt
  have h4n : 4 * n ≤ 2 ^ 32 := by omega
  rw [get?_At (u32ToLEBytes v) (base + BitVec.ofNat 32 (4 * i.val)) a (by rw [hlenV]; decide),
    get?_At (words32ToBytes (List.ofFn arr)) base a (by rw [hlenA]; exact h4n),
    get?_At (words32ToBytes (List.ofFn (wordArrSet arr i v))) base a (by rw [hlenU]; exact h4n)]
  by_cases hhit : (a - (base + BitVec.ofNat 32 (4 * i.val))).toNat < 4
  · let lane := (a - (base + BitVec.ofNat 32 (4 * i.val))).toNat
    have hi := i.isLt; have hlane : lane < 4 := hhit
    have ha : a = base + BitVec.ofNat 32 (4 * i.val) + BitVec.ofNat 32 lane := by
      dsimp only [lane]; wnf_omega
    have hoff : (a - base).toNat = 4 * i.val + lane := by
      conv => lhs; rw [ha]
      wnf_omega
    have hnotOth : other[a]? = none := by
      cases h : other[a]? with
      | none => rfl
      | some b =>
        exfalso
        have hm1 : a ∈ (words32ToBytes (List.ofFn arr)).At base := by
          rw [_root_.mem_At_iff, hlenA]
          exact ⟨4 * i.val + lane, by omega, by rw [ha, BitVec.add_assoc, ← BitVec.ofNat_add]⟩
        have hm2 : a ∈ other := Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [h]; rfl)
        rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem] at hdisj
        exact hdisj a (by
          rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hm1, hm2⟩)
    rw [List.getElem?_eq_getElem (by rw [hlenV]; exact hhit), Option.some_or,
      hnotOth, Option.none_or, List.getElem?_eq_getElem (by rw [hlenU]; omega)]
    congr 1; apply UInt8.toBitVec_inj.mp
    rw [words32ToBytes_getElem _ _ (by rw [List.length_ofFn]; omega)]
    have hdiv : (4 * i.val + lane) / 4 = i.val := by omega
    have hmod : (4 * i.val + lane) % 4 = lane := by omega
    simp only [hoff, hdiv, hmod, List.getElem_ofFn, wordArrSet_same]
    have h4 : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 := by omega
    rcases h4 with h | h | h | h <;> simp [lane, u32ToLEBytes, h]
  · rw [List.getElem?_eq_none (by rw [hlenV]; omega), Option.none_or]
    by_cases hst : (a - base).toNat < 4 * n
    · rw [List.getElem?_eq_getElem (by rw [hlenA]; exact hst),
        List.getElem?_eq_getElem (by rw [hlenU]; exact hst)]
      have hne : (a - base).toNat / 4 ≠ i.val := by
        intro heq; have hi := i.isLt
        have hlt : (a - (base + BitVec.ofNat 32 (4 * i.val))).toNat < 4 := by
          have ha : a = base + BitVec.ofNat 32 (a - base).toNat := by wnf_omega
          conv => lhs; rw [ha]
          wnf_omega
        exact hhit hlt
      have hbEq :
          (words32ToBytes (List.ofFn arr))[(a - base).toNat]'(by rw [hlenA]; exact hst) =
          (words32ToBytes (List.ofFn (wordArrSet arr i v)))[(a - base).toNat]'(by
            rw [hlenU]; exact hst) := by
        apply UInt8.toBitVec_inj.mp
        rw [words32ToBytes_getElem _ _ (by rw [List.length_ofFn]; exact hst),
            words32ToBytes_getElem _ _ (by rw [List.length_ofFn]; exact hst)]
        simp only [List.getElem_ofFn]
        rw [wordArrSet_ne arr (by intro h; exact hne (congrArg Fin.val h))]
      rw [hbEq]
    · rw [List.getElem?_eq_none (by rw [hlenA]; omega),
        List.getElem?_eq_none (by rw [hlenU]; omega)]

private theorem union_assoc_mem (a b c : Mem 32) : (a.union b).union c = a.union (b.union c) := by
  apply Std.ExtHashMap.ext_getElem?; intro k
  simp [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, Option.or_assoc]

private theorem inter_symm_empty {a b : Mem 32} (h : a.inter b = ∅) : b.inter a = ∅ := by
  rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem] at h ⊢; intro k hk
  rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
  exact h k (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hk.2, hk.1⟩)

private theorem inter_union_right_empty {a b c : Mem 32} (h1 : a.inter b = ∅) (h2 : a.inter c = ∅) :
    a.inter (b.union c) = ∅ :=
  inter_symm_empty (mem_union_inter_eq_empty (inter_symm_empty h1) (inter_symm_empty h2))

theorem loadInt_mkGhashMem_sram {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    (m : GhashMemState) (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords) (i : Fin 844) :
    Mem.loadInt (mkGhashMem m) (0x02D0#32 + BitVec.ofNat 32 (4 * i.val)) 4 =
      some (Int.ofBytes (u32ToLEBytes (m.sram i))) := by
  obtain ⟨dSC, dSA, _, dSB, _, _, dSD, _, _, _⟩ := mkGhashMem_parts_disj hcfg m hdma
  unfold mkGhashMem; dsimp only
  rw [union_assoc_mem, union_assoc_mem, union_assoc_mem]
  have hd := inter_union_right_empty dSC
    (inter_union_right_empty dSA (inter_union_right_empty dSB dSD))
  have h := loadInt_union_words hd (i := i.val) (by rw [List.length_ofFn]; exact i.isLt)
    (by rw [List.length_ofFn]; decide)
  rwa [List.getElem_ofFn] at h

theorem storeInt_mkGhashMem_sram {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    (m : GhashMemState) (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    (i : Fin 844) (v : BitVec 32) :
    Mem.storeInt (mkGhashMem m) (0x02D0#32 + BitVec.ofNat 32 (4 * i.val)) 4 v.toInt =
      mkGhashMem { m with sram := wordArrSet m.sram i v } := by
  obtain ⟨dSC, dSA, _, dSB, _, _, dSD, _, _, _⟩ := mkGhashMem_parts_disj hcfg m hdma
  unfold mkGhashMem; dsimp only
  rw [union_assoc_mem, union_assoc_mem, union_assoc_mem, union_assoc_mem, union_assoc_mem,
    union_assoc_mem]
  have hd := inter_union_right_empty dSC
    (inter_union_right_empty dSA (inter_union_right_empty dSB dSD))
  exact storeInt_union_wordArr m.sram 0x02D0#32 i v (by decide) _ hd

theorem loadInt_mkGhashMem_mbCmd {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    (m : GhashMemState) (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords) :
    Mem.loadInt (mkGhashMem m) 0x50000004#32 4 =
      some (Int.ofBytes (u32ToLEBytes m.mbCmd)) := by
  obtain ⟨dSC, _, dCA, _, dCB, _, _, dCD, _, _⟩ := mkGhashMem_parts_disj hcfg m hdma
  unfold mkGhashMem; dsimp only
  rw [Std.ExtHashMap.union_comm_of_disjoint _ _ dSC, union_assoc_mem, union_assoc_mem,
    union_assoc_mem]
  have hd := inter_union_right_empty (inter_symm_empty dSC)
    (inter_union_right_empty dCA (inter_union_right_empty dCB dCD))
  have h1 : (u32ToLEBytes m.mbCmd).At 0x50000004#32 =
      (words32ToBytes [m.mbCmd]).At 0x50000004#32 := by
    simp [words32ToBytes]
  rw [h1] at hd ⊢
  have h := loadInt_union_words hd (i := 0) (by simp) (by simp)
  simpa only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] using h

theorem loadInt_mkGhashMem_mbBody {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    (m : GhashMemState) (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords) (i : Fin 16) :
    Mem.loadInt (mkGhashMem m) (0x5000000C#32 + BitVec.ofNat 32 (4 * i.val)) 4 =
      some (Int.ofBytes (u32ToLEBytes (m.mbBody i))) := by
  obtain ⟨_, _, _, dSB, dCB, dAB, _, _, _, dBD⟩ := mkGhashMem_parts_disj hcfg m hdma
  unfold mkGhashMem; dsimp only
  have dPre := mem_union_inter_eq_empty (mem_union_inter_eq_empty dSB dCB) dAB
  rw [Std.ExtHashMap.union_comm_of_disjoint _ _ dPre, union_assoc_mem]
  have hd := inter_union_right_empty (inter_symm_empty dPre) dBD
  have h := loadInt_union_words hd (i := i.val) (by rw [List.length_ofFn]; exact i.isLt)
    (by rw [List.length_ofFn]; decide)
  rwa [List.getElem_ofFn] at h

theorem storeInt_mkGhashMem_mbBody {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    (m : GhashMemState) (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    (i : Fin 16) (v : BitVec 32) :
    Mem.storeInt (mkGhashMem m) (0x5000000C#32 + BitVec.ofNat 32 (4 * i.val)) 4 v.toInt =
      mkGhashMem { m with mbBody := wordArrSet m.mbBody i v } := by
  obtain ⟨_, _, _, dSB, dCB, dAB, _, _, _, dBD⟩ := mkGhashMem_parts_disj hcfg m hdma
  obtain ⟨_, _, _, dSB', dCB', dAB', _, _, _, _⟩ :=
    mkGhashMem_parts_disj hcfg { m with mbBody := wordArrSet m.mbBody i v } hdma
  have dPre := mem_union_inter_eq_empty (mem_union_inter_eq_empty dSB dCB) dAB
  have dPre' := mem_union_inter_eq_empty (mem_union_inter_eq_empty dSB' dCB') dAB'
  unfold mkGhashMem; dsimp only
  conv => lhs; rw [Std.ExtHashMap.union_comm_of_disjoint _ _ dPre, union_assoc_mem]
  conv => rhs; rw [Std.ExtHashMap.union_comm_of_disjoint _ _ dPre', union_assoc_mem]
  exact storeInt_union_wordArr m.mbBody 0x5000000C#32 i v (by decide) _
    (inter_union_right_empty (inter_symm_empty dPre) dBD)

theorem loadInt_mkGhashMem_dma {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    (m : GhashMemState) (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    {i : Nat} (hi : i < m.dmaWords.length) :
    Mem.loadInt (mkGhashMem m) (m.dmaBase + BitVec.ofNat 32 (4 * i)) 4 =
      some (Int.ofBytes (u32ToLEBytes m.dmaWords[i])) := by
  obtain ⟨_, _, _, _, _, _, dSD, dCD, dAD, dBD⟩ := mkGhashMem_parts_disj hcfg m hdma
  unfold mkGhashMem; dsimp only
  have dPre := mem_union_inter_eq_empty
    (mem_union_inter_eq_empty (mem_union_inter_eq_empty dSD dCD) dAD) dBD
  rw [Std.ExtHashMap.union_comm_of_disjoint _ _ dPre]
  have hend : ifram0Window0End cfg ≤ 0x5001F000 := by
    unfold ifram0Window0End; have := hcfg.2.2.2.1; omega
  exact loadInt_union_words (inter_symm_empty dPre) hi (by have := hdma.2.2; omega)

theorem loadInt_mkGhashMem_mbAck {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    (m : GhashMemState) (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    (old : BitVec 32) (hack : m.mbAck? = some old) :
    Mem.loadInt (mkGhashMem m) 0x50000008#32 4 = some (Int.ofBytes (u32ToLEBytes old)) := by
  obtain ⟨_, dSA, dCA, _, _, dAB, _, _, dAD, _⟩ := mkGhashMem_parts_disj hcfg m hdma
  unfold mkGhashMem; dsimp only
  have dPre := mem_union_inter_eq_empty dSA dCA
  rw [Std.ExtHashMap.union_comm_of_disjoint _ _ dPre, union_assoc_mem, union_assoc_mem]
  have hd := inter_union_right_empty (inter_symm_empty dPre) (inter_union_right_empty dAB dAD)
  have h1 : (match m.mbAck? with | none => ∅ | some v => (u32ToLEBytes v).At 0x50000008#32) =
      (words32ToBytes [old]).At 0x50000008#32 := by simp [hack, words32ToBytes]
  rw [h1] at hd ⊢
  have h := loadInt_union_words hd (i := 0) (by simp) (by simp)
  simpa only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] using h

theorem storeInt_mkGhashMem_mbAck {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    (m : GhashMemState) (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    (old v : BitVec 32) (hack : m.mbAck? = some old) :
    Mem.storeInt (mkGhashMem m) 0x50000008#32 4 v.toInt =
      mkGhashMem { m with mbAck? := some v } := by
  obtain ⟨_, dSA, dCA, _, _, dAB, _, _, dAD, _⟩ := mkGhashMem_parts_disj hcfg m hdma
  obtain ⟨_, dSA', dCA', _, _, _, _, _, _, _⟩ :=
    mkGhashMem_parts_disj hcfg { m with mbAck? := some v } hdma
  have dPre := mem_union_inter_eq_empty dSA dCA
  have dPre' := mem_union_inter_eq_empty dSA' dCA'
  unfold mkGhashMem; dsimp only
  conv => lhs; rw [Std.ExtHashMap.union_comm_of_disjoint _ _ dPre, union_assoc_mem, union_assoc_mem]
  conv =>
    rhs
    rw [Std.ExtHashMap.union_comm_of_disjoint _ _ dPre', union_assoc_mem, union_assoc_mem]
  let arr1 : Fin 1 → BitVec 32 := fun _ => old
  have h1 : (match m.mbAck? with | none => ∅ | some x => (u32ToLEBytes x).At 0x50000008#32) =
      (words32ToBytes (List.ofFn arr1)).At 0x50000008#32 := by simp [hack, arr1, words32ToBytes]
  have h2 : (u32ToLEBytes v).At 0x50000008#32 =
      (words32ToBytes (List.ofFn (wordArrSet arr1 ⟨0, by decide⟩ v))).At 0x50000008#32 := by
    simp [arr1, words32ToBytes, wordArrSet]
  have hd := inter_union_right_empty (inter_symm_empty dPre) (inter_union_right_empty dAB dAD)
  dsimp only at hd ⊢
  rw [h1] at hd ⊢; rw [h2]
  have h := storeInt_union_wordArr arr1 0x50000008#32 ⟨0, by decide⟩ v (by decide) _ hd
  simpa only [Nat.mul_zero, BitVec.add_zero] using h

/-! ## 5. `bioMemAgrees` & Readback Helpers for `mkGhashMem` -/

theorem bioMemAgrees_extWord {sh : BioSharedState} {dmem : Mem 32}
    (hcfg : Ifram0Window0Config sh.filter) (hag : bioMemAgrees 3 sh dmem)
    {a v : BitVec 32} (hal : a.toNat % 4 = 0)
    (hlo : 0x50000000 ≤ a.toNat) (hhi : a.toNat + 4 ≤ ifram0Window0End sh.filter)
    (hld : Mem.loadInt dmem a 4 = some (Int.ofBytes (u32ToLEBytes v))) :
    sh.extMem.readWord (a.extractLsb' 2 30) = v := by
  have hget : ∀ k < 4, bioReadByte 3 sh (a + BitVec.ofNat 32 k) = v.extractLsb' (8 * k) 8 := by
    intro k hk
    rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def,
      show List.range 4 = [0, 1, 2, 3] from rfl, Option.map_eq_some_iff] at hld
    rcases hld with ⟨bs, hbs, hof⟩
    simp only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, id_eq,
      Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hbs
    rcases hbs with ⟨b0, hb0, _, ⟨b1, hb1, _, ⟨b2, hb2, _, ⟨b3, hb3, _, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    have hvEq : BitVec.ofInt 32 (Int.ofBytes [b0, b1, b2, b3]) = v := by
      rw [hof, ofInt_ofBytes_u32ToLEBytes]
    have hpack : b3.toBitVec ++ (b2.toBitVec ++ (b1.toBitVec ++ b0.toBitVec)) = v := by
      rw [← hvEq]; simp only [Int.ofBytes, List.foldr, UInt8.toNat]; wnf_omega
    have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases h4 with rfl | rfl | rfl | rfl
    · rw [hag _ _ hb0, ← hpack]; wnf_bv
    · rw [hag _ _ hb1, ← hpack]; wnf_bv
    · rw [hag _ _ hb2, ← hpack]; wnf_bv
    · rw [hag _ _ hb3, ← hpack]; wnf_bv
  have hW : bioReadWord32 3 sh a = sh.extMem.readWord (a.extractLsb' 2 30) := by
    unfold bioReadWord32; rw [(ifram0Window0_routeAddr hcfg hlo (by omega)).1]
    rw [show a &&& ~~~3#32 = a by wnf_omega]
  have hSame : ∀ k < 4, bioReadWord32 3 sh (a + BitVec.ofNat 32 k) = bioReadWord32 3 sh a := by
    intro k hk; unfold bioReadWord32 routeAddr
    rw [show (a + BitVec.ofNat 32 k) &&& ~~~3#32 = a &&& ~~~3#32 by wnf_omega]
  have hL : ∀ k < 4, ((a + BitVec.ofNat 32 k).extractLsb' 0 2).toNat = k := fun k hk => by wnf_omega
  have hb : ∀ k < 4, (bioReadWord32 3 sh a).extractLsb' (8 * k) 8 = v.extractLsb' (8 * k) 8 := by
    intro k hk; have hg := hget k hk; unfold bioReadByte at hg
    rw [hSame k hk, hL k hk] at hg
    have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases h4 with rfl | rfl | rfl | rfl <;> exact hg
  rw [← hW]
  have hre : ∀ w : BitVec 32,
      w.extractLsb' 24 8 ++ (w.extractLsb' 16 8 ++ (w.extractLsb' 8 8 ++ w.extractLsb' 0 8)) = w :=
    fun w => by wnf_bv
  rw [← hre (bioReadWord32 3 sh a), ← hre v, hb 3 (by omega), hb 2 (by omega),
    hb 1 (by omega), hb 0 (by omega)]

theorem bioMemAgrees_sramWord {sh : BioSharedState} {dmem : Mem 32}
    (hag : bioMemAgrees 3 sh dmem) {i : Fin 844} {v : BitVec 32}
    (hld : Mem.loadInt dmem (0x02D0#32 + BitVec.ofNat 32 (4 * i.val)) 4 =
      some (Int.ofBytes (u32ToLEBytes v))) :
    (sh.imems.get 3).readWord (BitVec.ofNat 10 (180 + i.val)) = v := by
  let a := 0x02D0#32 + BitVec.ofNat 32 (4 * i.val)
  have hi := i.isLt
  have hW : bioReadWord32 3 sh a = (sh.imems.get 3).readWord (BitVec.ofNat 10 (180 + i.val)) := by
    have ha : a = BitVec.ofNat 32 (4 * (180 + i.val)) := by
      dsimp only [a]
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [ha, localWord3_eq_imem sh (180 + i.val) (by omega)]
  have hSame : ∀ k < 4, bioReadWord32 3 sh (a + BitVec.ofNat 32 k) = bioReadWord32 3 sh a := by
    intro k hk; unfold bioReadWord32 routeAddr
    rw [show (a + BitVec.ofNat 32 k) &&& ~~~3#32 = a &&& ~~~3#32 by dsimp only [a]; wnf_omega]
  have hL : ∀ k < 4, ((a + BitVec.ofNat 32 k).extractLsb' 0 2).toNat = k :=
    fun k hk => by dsimp only [a]; wnf_omega
  have hget : ∀ k < 4, bioReadByte 3 sh (a + BitVec.ofNat 32 k) = v.extractLsb' (8 * k) 8 := by
    intro k hk
    rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def,
      show List.range 4 = [0, 1, 2, 3] from rfl, Option.map_eq_some_iff] at hld
    rcases hld with ⟨bs, hbs, hof⟩
    simp only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, id_eq,
      Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hbs
    rcases hbs with ⟨b0, hb0, _, ⟨b1, hb1, _, ⟨b2, hb2, _, ⟨b3, hb3, _, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    have hvEq : BitVec.ofInt 32 (Int.ofBytes [b0, b1, b2, b3]) = v := by
      rw [hof, ofInt_ofBytes_u32ToLEBytes]
    have hpack : b3.toBitVec ++ (b2.toBitVec ++ (b1.toBitVec ++ b0.toBitVec)) = v := by
      rw [← hvEq]; simp only [Int.ofBytes, List.foldr, UInt8.toNat]; wnf_omega
    have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases h4 with rfl | rfl | rfl | rfl
    · rw [hag _ _ hb0, ← hpack]; wnf_bv
    · rw [hag _ _ hb1, ← hpack]; wnf_bv
    · rw [hag _ _ hb2, ← hpack]; wnf_bv
    · rw [hag _ _ hb3, ← hpack]; wnf_bv
  have hb : ∀ k < 4, (bioReadWord32 3 sh a).extractLsb' (8 * k) 8 = v.extractLsb' (8 * k) 8 := by
    intro k hk; have hg := hget k hk; unfold bioReadByte at hg
    rw [hSame k hk, hL k hk] at hg
    have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases h4 with rfl | rfl | rfl | rfl <;> exact hg
  rw [← hW]
  have hre : ∀ w : BitVec 32,
      w.extractLsb' 24 8 ++ (w.extractLsb' 16 8 ++ (w.extractLsb' 8 8 ++ w.extractLsb' 0 8)) = w :=
    fun w => by wnf_bv
  rw [← hre (bioReadWord32 3 sh a), ← hre v, hb 3 (by omega), hb 2 (by omega),
    hb 1 (by omega), hb 0 (by omega)]

/-- Construct `bioMemAgrees 3 sh (mkGhashMem m)` from word-level agreement on SRAM, `cmd_seq`,
optional `ack_seq`, mailbox body, and DMA buffer! -/
theorem bioMemAgrees_mkGhashMem {sh : BioSharedState} (hcfg : Ifram0Window0Config sh.filter)
    (m : GhashMemState) (hdma : GhashDmaValid sh.filter m.dmaBase m.dmaWords)
    (hsram : ∀ i : Fin 844, (sh.imems.get 3).readWord (BitVec.ofNat 10 (180 + i.val)) = m.sram i)
    (hcmd : sh.extMem.readWord ((0x50000004#32).extractLsb' 2 30) = m.mbCmd)
    (hack : ∀ v, m.mbAck? = some v → sh.extMem.readWord ((0x50000008#32).extractLsb' 2 30) = v)
    (hbody : ∀ i : Fin 16,
      sh.extMem.readWord ((0x5000000C#32 + BitVec.ofNat 32 (4 * i.val)).extractLsb' 2 30) =
        m.mbBody i)
    (hdmaAg : ∀ (i : Nat) (hi : i < m.dmaWords.length),
      sh.extMem.readWord ((m.dmaBase + BitVec.ofNat 32 (4 * i)).extractLsb' 2 30) = m.dmaWords[i]) :
    bioMemAgrees 3 sh (mkGhashMem m) := by
  have hAtExt : ∀ (ws : List (BitVec 32)) (base : BitVec 32),
      base.toNat % 4 = 0 → 0x50000000 ≤ base.toNat →
      base.toNat + 4 * ws.length ≤ ifram0Window0End sh.filter →
      (∀ (i : Nat) (hi : i < ws.length),
        sh.extMem.readWord ((base + BitVec.ofNat 32 (4 * i)).extractLsb' 2 30) = ws[i]) →
      bioMemAgrees 3 sh ((words32ToBytes ws).At base) := fun ws base hal hlo hhi hwords => by
    have hend : ifram0Window0End sh.filter ≤ 0x5001F000 := by
      unfold ifram0Window0End; have := hcfg.2.2.2.1; omega
    intro a b hg
    rw [Std.ExtHashMap.get?_eq_getElem?] at hg
    have hm : a ∈ (words32ToBytes ws).At base :=
      Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hg]; rfl)
    rw [_root_.mem_At_iff, words32ToBytes_length] at hm
    rcases hm with ⟨off, hoff, rfl⟩
    have hg' := get?_At_idx (words32ToBytes ws) base off (by omega)
      (by rw [words32ToBytes_length]; omega)
    rw [Std.ExtHashMap.get?_eq_getElem?, hg,
      List.getElem?_eq_getElem (by rw [words32ToBytes_length]; omega)] at hg'
    have hb : b = (words32ToBytes ws)[off]'(by rw [words32ToBytes_length]; omega) :=
      Option.some.inj hg'
    rw [hb, words32ToBytes_getElem ws off hoff]
    let waddr := base + BitVec.ofNat 32 (4 * (off / 4))
    have hwa : (base + BitVec.ofNat 32 off) &&& ~~~3#32 = waddr := by dsimp only [waddr]; wnf_omega
    have hlane : ((base + BitVec.ofNat 32 off).extractLsb' 0 2).toNat = off % 4 := by wnf_omega
    have hrt := (ifram0Window0_routeAddr hcfg (a := base + BitVec.ofNat 32 off)
      (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)).1
    unfold bioReadByte bioReadWord32; rw [hrt, hwa, hlane]; dsimp only
    rw [hwords (off / 4) (by omega)]
    have h4 : off % 4 = 0 ∨ off % 4 = 1 ∨ off % 4 = 2 ∨ off % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;> simp [h, BitVec.extractLsb']
  have h5 : 0x50005000 ≤ ifram0Window0End sh.filter := by
    unfold ifram0Window0End; have := hcfg.2.2.1; omega
  have hagSram : bioMemAgrees 3 sh ((words32ToBytes (List.ofFn m.sram)).At 0x02D0#32) := by
    have hrb : readBioWords 3 sh 0x02D0#32 844 = List.ofFn m.sram := by
      rw [readBioWords_localRam_eq_readImemWords 3 sh 0x02D0#32 844 (by decide) (by decide)]
      apply List.ext_getElem (by rw [readImemWords_length, List.length_ofFn])
      intro i hi _; rw [readImemWords_length] at hi
      rw [readImemWords_getElem _ _ hi, List.getElem_ofFn]; exact hsram ⟨i, hi⟩
    rw [← hrb]; exact bioMemAgrees_of_readBioWords 3 sh 0x02D0#32 844 (by decide) (by decide)
  have hagCmd : bioMemAgrees 3 sh ((u32ToLEBytes m.mbCmd).At 0x50000004#32) := by
    have h := hAtExt [m.mbCmd] 0x50000004#32 (by decide) (by decide)
      (by simp only [List.length_cons, List.length_nil, BitVec.toNat_ofNat]; omega) (fun i hi => by
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simpa using hcmd)
    simpa [words32ToBytes] using h
  have hagAck : bioMemAgrees 3 sh
      (match m.mbAck? with | none => ∅ | some v => (u32ToLEBytes v).At 0x50000008#32) := by
    cases hk : m.mbAck? with
    | none => intro a b hg; simp at hg
    | some v =>
      have h := hAtExt [v] 0x50000008#32 (by decide) (by decide)
        (by simp only [List.length_cons, List.length_nil, BitVec.toNat_ofNat]; omega)
        (fun i hi => by
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; simpa using hack v hk)
      simpa [words32ToBytes] using h
  have hagBody : bioMemAgrees 3 sh ((words32ToBytes (List.ofFn m.mbBody)).At 0x5000000C#32) :=
    hAtExt (List.ofFn m.mbBody) 0x5000000C#32 (by decide) (by decide)
      (by simp only [List.length_ofFn, BitVec.toNat_ofNat]; omega) (fun i hi => by
        rw [List.length_ofFn] at hi; rw [List.getElem_ofFn]; exact hbody ⟨i, hi⟩)
  have hagDma : bioMemAgrees 3 sh ((words32ToBytes m.dmaWords).At m.dmaBase) :=
    hAtExt m.dmaWords m.dmaBase hdma.1 (by have := hdma.2.1; omega) hdma.2.2 hdmaAg
  have hagUnion : ∀ {m1 m2 : Mem 32}, bioMemAgrees 3 sh m1 → bioMemAgrees 3 sh m2 →
      bioMemAgrees 3 sh (m1.union m2) := by
    intro m1 m2 h1 h2 a b hg
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
      Std.ExtHashMap.getElem?_union] at hg
    cases hm2 : m2[a]? with
    | some b2 => rw [hm2, Option.some_or] at hg; cases hg
                 exact h2 a b (by rwa [Std.ExtHashMap.get?_eq_getElem?])
    | none => rw [hm2, Option.none_or] at hg
              exact h1 a b (by rwa [Std.ExtHashMap.get?_eq_getElem?])
  exact hagUnion (hagUnion (hagUnion (hagUnion hagSram hagCmd) hagAck) hagBody) hagDma

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash
