/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.ByteCtStep
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.ImageDataP256
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.StaticCertsMulti
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Shared Core 1 / Core 2 `p256_3core` Images, Purity & Word-Array Cells (`SharedC12Base`)

Linked `p256_3core_c1` / `p256_3core_c2` images, O(N) `SubImageAt` builders, O(N) halfword-stream
`BioImagePureRv32eScratch` checker, and local `SeparationMem` 32-bit word-array lemmas.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. Linked `p256_3core_c1` / `p256_3core_c2` Images & O(N) `SubImageAt` Builders -/

/-- Full 942-word linked IMEM image of `p256_3core_c1` (`3,768` B). -/
noncomputable def c1ImemWords : List (BitVec 32) :=
  imemWordsOfImage p256_3core_c1

/-- Full 922-word linked IMEM image of `p256_3core_c2` (`3,688` B). -/
noncomputable def c2ImemWords : List (BitVec 32) :=
  imemWordsOfImage p256_3core_c2

/-- Convert a 32-bit word list to a little-endian `ByteArray`. -/
noncomputable def wordsToByteArray (ws : List (BitVec 32)) : ByteArray :=
  ByteArray.mk (words32ToBytes ws).toArray

/-- Full byte image of `p256_3core_c1` (`3,768` B at base `0#32`). -/
noncomputable def c1Bytes : ByteArray := wordsToByteArray c1ImemWords

/-- Full byte image of `p256_3core_c2` (`3,688` B at base `0#32`). -/
noncomputable def c2Bytes : ByteArray := wordsToByteArray c2ImemWords

/-- Core 1 IMEM matches `p256_3core_c1` at words `0..941`. -/
abbrev C1ImemLoaded (imems : Vec4 Imem) : Prop :=
  ImemMatchesImage (imems.get 1) p256_3core_c1

/-- Core 2 IMEM matches `p256_3core_c2` at words `0..921`. -/
abbrev C2ImemLoaded (imems : Vec4 Imem) : Prop :=
  ImemMatchesImage (imems.get 2) p256_3core_c2

theorem c1ImemWords_length : c1ImemWords.length = 942 := by decide +kernel
theorem c2ImemWords_length : c2ImemWords.length = 922 := by decide +kernel

theorem wordsToByteArray_size (ws : List (BitVec 32)) :
    (wordsToByteArray ws).size = 4 * ws.length := by
  simp only [wordsToByteArray, ByteArray.size, List.size_toArray, words32ToBytes_length]

theorem words32ToBytes_getElem_toBitVec (ws : List (BitVec 32)) (off : Nat)
    (hoff : off < 4 * ws.length) :
    ((words32ToBytes ws)[off]'((words32ToBytes_length ws).symm ▸ hoff)).toBitVec =
      (ws[off / 4]'(by omega)).extractLsb' (8 * (off % 4)) 8 := by
  induction ws generalizing off with
  | nil => simp at hoff
  | cons w rest ih =>
    simp only [words32ToBytes, u32ToLEBytes, List.cons_append, List.nil_append]
    match off with
    | 0 | 1 | 2 | 3 => rfl
    | off' + 4 =>
      have ho' : off' < 4 * rest.length := by
        simp at hoff
        omega
      simpa [Nat.add_div_right _ (by decide : 0 < 4), Nat.add_mod_right] using ih off' ho'

theorem byteAt_wordsToByteArray (ws : List (BitVec 32)) (off : Nat) (hoff : off < 4 * ws.length) :
    byteAt (wordsToByteArray ws) off =
      UInt8.ofBitVec ((ws[off / 4]'(by omega)).extractLsb' (8 * (off % 4)) 8) := by
  have hlt : off < (wordsToByteArray ws).size := (wordsToByteArray_size ws).symm ▸ hoff
  unfold byteAt
  rw [dite_eq_left hlt]
  apply UInt8.toBitVec_inj.mp
  rw [UInt8.toBitVec_ofBitVec]
  exact words32ToBytes_getElem_toBitVec ws off hoff

/-- O(N) word-slice `SubImageAt` constructor (avoids byte-level O(N²) kernel reduction). -/
theorem subImageAt_of_words_slice {ws sub : List (BitVec 32)} {startWord : Nat}
    (hfit : 4 * ws.length < 2 ^ 32)
    (hlen : startWord + sub.length ≤ ws.length)
    (hslice : (ws.drop startWord).take sub.length = sub) :
    SubImageAt (wordsToByteArray ws) (wordsToByteArray sub) 0#32
      (BitVec.ofNat 32 (4 * startWord)) := by
  have hbase : (BitVec.ofNat 32 (4 * startWord)).toNat = 4 * startWord := by
    simp only [BitVec.toNat_ofNat]
    omega
  refine ⟨?_, ?_, ?_, fun i hi => ?_⟩
  · rw [wordsToByteArray_size]
    simp only [BitVec.toNat_ofNat]
    omega
  · rw [hbase]
    simp only [BitVec.toNat_ofNat]
    omega
  · rw [wordsToByteArray_size, wordsToByteArray_size, hbase]
    simp only [BitVec.toNat_ofNat]
    omega
  rw [wordsToByteArray_size] at hi
  rw [hbase, show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.sub_zero,
    byteAt_wordsToByteArray ws (4 * startWord + i) (by omega),
    byteAt_wordsToByteArray sub i hi]
  have hdiv : (4 * startWord + i) / 4 = startWord + i / 4 := by omega
  have hmod : (4 * startWord + i) % 4 = i % 4 := by omega
  have hwEq : ws[startWord + i / 4]'(by omega) = sub[i / 4]'(by omega) := by
    have hget := congrArg (fun l => l[i / 4]?) hslice
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hget
    exact Option.some.inj hget
  simp only [hdiv, hmod, hwEq]

/-- Word slices for shared subroutines (4-byte aligned in both C1 and C2). -/
noncomputable def sharedFieldWordsC1 : List (BitVec 32) := (c1ImemWords.drop 2).take 105
noncomputable def sharedFieldWordsC2 : List (BitVec 32) := (c2ImemWords.drop 2).take 105
noncomputable def sharedCnegLutWords : List (BitVec 32) := (c1ImemWords.drop 390).take 30
noncomputable def sharedCombExtractWords : List (BitVec 32) := (c1ImemWords.drop 500).take 14
noncomputable def sharedBcRodataWords : List (BitVec 32) := (c1ImemWords.drop 665).take 17

/-- Shared lazy-field sub-image (`0x0008..0x01ac`, 420 B): C1 (`false`) vs C2 (`true`),
differing ONLY in the single final `ret` word at `0x01a8` (`0x00008067` vs `0x00018082`). -/
noncomputable def sharedFieldImg (isC2 : Bool) : ByteArray :=
  wordsToByteArray (if isC2 then sharedFieldWordsC2 else sharedFieldWordsC1)

/-- `sharedFieldImg` as a 1-patch `CodeTemplate Bool`. -/
noncomputable def sharedFieldTmpl : CodeTemplate Bool :=
  { base := wordsToByteArray sharedFieldWordsC1
    patches := fun isC2 => if isC2 then [patchWord32 0x01a0 0x00018082#32] else [] }

/-- Shared `fe_cneg_p` + `lut8_cneg` relocatable sub-image (120 B: `C1:0x0618`, `C2:0x03d4`). -/
noncomputable def sharedCnegLutImg : ByteArray := wordsToByteArray sharedCnegLutWords

/-- Shared `comb3c_extract` relocatable sub-image (56 B: `C1:0x07d0`, `C2:0x0700`). -/
noncomputable def sharedCombExtractImg : ByteArray := wordsToByteArray sharedCombExtractWords

/-- Shared `.rodata` bytecode tables `bc_dbl` + `bc_mmadd` (68 B: `C1:0x0a64`, `C2:0x09a4`). -/
noncomputable def sharedBcRodata : ByteArray := wordsToByteArray sharedBcRodataWords

private theorem c1_fit_u32 : 4 * c1ImemWords.length < 2 ^ 32 := by
  rw [c1ImemWords_length]
  decide

private theorem c2_fit_u32 : 4 * c2ImemWords.length < 2 ^ 32 := by
  rw [c2ImemWords_length]
  decide

theorem sharedField_c1 : SubImageAt c1Bytes (sharedFieldImg false) 0#32 0x0008#32 :=
  subImageAt_of_words_slice (ws := c1ImemWords) (sub := sharedFieldWordsC1) (startWord := 2)
    c1_fit_u32 (by decide +kernel) (by decide +kernel)

theorem sharedField_c2 : SubImageAt c2Bytes (sharedFieldImg true) 0#32 0x0008#32 :=
  subImageAt_of_words_slice (ws := c2ImemWords) (sub := sharedFieldWordsC2) (startWord := 2)
    c2_fit_u32 (by decide +kernel) (by decide +kernel)

theorem sharedField_prefix_eq :
    sharedFieldWordsC1.take 104 = sharedFieldWordsC2.take 104 ∧
    sharedFieldWordsC1[104]'(by decide +kernel) = 0x00008067#32 ∧
    sharedFieldWordsC2[104]'(by decide +kernel) = 0x00018082#32 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem sharedCnegLut_c1 : SubImageAt c1Bytes sharedCnegLutImg 0#32 0x0618#32 :=
  subImageAt_of_words_slice (ws := c1ImemWords) (sub := sharedCnegLutWords) (startWord := 390)
    c1_fit_u32 (by decide +kernel) (by decide +kernel)

theorem sharedCnegLut_c2 : SubImageAt c2Bytes sharedCnegLutImg 0#32 0x03d4#32 :=
  subImageAt_of_words_slice (ws := c2ImemWords) (sub := sharedCnegLutWords) (startWord := 245)
    c2_fit_u32 (by decide +kernel) (by decide +kernel)

theorem sharedCombExtract_c1 : SubImageAt c1Bytes sharedCombExtractImg 0#32 0x07d0#32 :=
  subImageAt_of_words_slice (ws := c1ImemWords) (sub := sharedCombExtractWords) (startWord := 500)
    c1_fit_u32 (by decide +kernel) (by decide +kernel)

theorem sharedCombExtract_c2 : SubImageAt c2Bytes sharedCombExtractImg 0#32 0x0700#32 :=
  subImageAt_of_words_slice (ws := c2ImemWords) (sub := sharedCombExtractWords) (startWord := 448)
    c2_fit_u32 (by decide +kernel) (by decide +kernel)

theorem sharedBcRodata_c1 : SubImageAt c1Bytes sharedBcRodata 0#32 0x0a64#32 :=
  subImageAt_of_words_slice (ws := c1ImemWords) (sub := sharedBcRodataWords) (startWord := 665)
    c1_fit_u32 (by decide +kernel) (by decide +kernel)

theorem sharedBcRodata_c2 : SubImageAt c2Bytes sharedBcRodata 0#32 0x09a4#32 :=
  subImageAt_of_words_slice (ws := c2ImemWords) (sub := sharedBcRodataWords) (startWord := 617)
    c2_fit_u32 (by decide +kernel) (by decide +kernel)

/-- `bioCodeMatchesImage` for any full `BioCryptoImage` loaded into `sh.imems.get cid`. -/
theorem bioCodeMatchesImage_of_imemMatches {cid : CoreId} {sh : BioSharedState}
    {img : BioCryptoImage} (hfit : (imemWordsOfImage img).length ≤ 1024)
    (hload : ImemMatchesImage (sh.imems.get cid) img) :
    bioCodeMatchesImage cid sh (wordsToByteArray (imemWordsOfImage img)) 0#32 := by
  refine ⟨?_, fun off hoff => Or.inl ?_, fun off hoff => ?_⟩
  · rw [wordsToByteArray_size]
    simp only [BitVec.toNat_ofNat]
    omega
  · rw [wordsToByteArray_size] at hoff
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [wordsToByteArray_size] at hoff
  have hwIdx : off / 4 < (imemWordsOfImage img).length := by omega
  have hWord : bioReadWord32 cid sh (0#32 + BitVec.ofNat 32 off) =
      (imemWordsOfImage img)[off / 4]'hwIdx := by
    unfold bioReadWord32
    rw [show routeAddr sh.filter (0#32 + BitVec.ofNat 32 off) =
        .localRam (BitVec.ofNat 10 (off / 4)) by
      have hoffLt : off < 4096 := by omega
      unfold routeAddr
      have htop : ((0#32 + BitVec.ofNat 32 off) &&& ~~~3#32).extractLsb' 28 4 = 0#4 := by
        wnf_omega
      dsimp only
      simp only [htop, beq_self_eq_true, ↓reduceIte]
      congr 1
      have hm : ((0#32 + BitVec.ofNat 32 off) &&& ~~~3#32).toNat = 4 * (off / 4) := by wnf_omega
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hm]
      omega]
    exact hload (off / 4) hwIdx
  rw [byteAt_wordsToByteArray (imemWordsOfImage img) off hoff, UInt8.toBitVec_ofBitVec]
  unfold bioReadByte
  rw [hWord]
  have hLaneEq : ((0#32 + BitVec.ofNat 32 off).extractLsb' 0 2).toNat = off % 4 := by wnf_omega
  rw [hLaneEq]
  rcases (by omega : off % 4 = 0 ∨ off % 4 = 1 ∨ off % 4 = 2 ∨ off % 4 = 3) with h | h | h | h <;>
    simp [h]

theorem c1_bioCodeMatchesImage {sh : BioSharedState} (h : C1ImemLoaded sh.imems) :
    bioCodeMatchesImage 1 sh c1Bytes 0#32 :=
  bioCodeMatchesImage_of_imemMatches (by
    rw [← c1ImemWords, c1ImemWords_length]
    decide) h

theorem c2_bioCodeMatchesImage {sh : BioSharedState} (h : C2ImemLoaded sh.imems) :
    bioCodeMatchesImage 2 sh c2Bytes 0#32 :=
  bioCodeMatchesImage_of_imemMatches (by
    rw [← c2ImemWords, c2ImemWords_length]
    decide) h

/-! ## 2. O(N) Halfword-Stream `BioImagePureRv32eScratch` Checker (Handles Misaligned 32-Bit Ops) -/

/-- Expand 32-bit words into a flat little-endian halfword stream. -/
noncomputable def wordsToHalfwords : List (BitVec 32) → List (BitVec 16)
  | [] => []
  | w :: rest => w.extractLsb' 0 16 :: w.extractLsb' 16 16 :: wordsToHalfwords rest

/-- Linear O(N) purity checker over EVERY 2-byte offset (handles misaligned 32-bit RV32IMC). -/
noncomputable def checkHalfwordsPure : List (BitVec 16) → Bool
  | [] => true
  | [lo] =>
    if lo.extractLsb' 0 2 == 3#2 then true
    else (decode16 .RV32 lo).isNone ||
      match bioDecode lo (0#16 ++ lo) with
      | some d => isPureRv32eScratchBioInstr d
      | none => false
  | lo :: hi :: rest =>
    let curOk :=
      if lo.extractLsb' 0 2 == 3#2 then
        let w := hi ++ lo
        (decode32 .RV32 w).isNone ||
          match bioDecode lo w with
          | some d => isPureRv32eScratchBioInstr d
          | none => false
      else
        (decode16 .RV32 lo).isNone ||
          match bioDecode lo (0#16 ++ lo) with
          | some d => isPureRv32eScratchBioInstr d
          | none => false
    curOk && checkHalfwordsPure (hi :: rest)

theorem wordsToHalfwords_length (ws : List (BitVec 32)) :
    (wordsToHalfwords ws).length = 2 * ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih =>
    simp [wordsToHalfwords, ih]
    omega

theorem wordsToHalfwords_getElem (ws : List (BitVec 32)) (i : Nat)
    (hi : i < 2 * ws.length) :
    (wordsToHalfwords ws)[i]'((wordsToHalfwords_length ws).symm ▸ hi) =
      (ws[i / 2]'(by omega)).extractLsb' (16 * (i % 2)) 16 := by
  induction ws generalizing i with
  | nil => simp at hi
  | cons w rest ih =>
    match i with
    | 0 => rfl
    | 1 => rfl
    | j + 2 =>
      have hj : j < 2 * rest.length := by
        simp at hi
        omega
      simpa [wordsToHalfwords, Nat.add_div_right _ (by decide : 0 < 2), Nat.add_mod_right] using
        ih j hj

theorem readU16LE_wordsToByteArray (ws : List (BitVec 32)) (hidx : Nat)
    (hh : hidx < 2 * ws.length) :
    readU16LE (wordsToByteArray ws) (2 * hidx) =
      (wordsToHalfwords ws)[hidx]'((wordsToHalfwords_length ws).symm ▸ hh) := by
  unfold readU16LE
  rw [byteAt_wordsToByteArray ws (2 * hidx + 1) (by omega),
    byteAt_wordsToByteArray ws (2 * hidx) (by omega),
    UInt8.toBitVec_ofBitVec, UInt8.toBitVec_ofBitVec, wordsToHalfwords_getElem ws hidx hh]
  have hd1 : (2 * hidx + 1) / 4 = hidx / 2 := by omega
  have hd0 : (2 * hidx) / 4 = hidx / 2 := by omega
  simp only [hd1, hd0]
  rcases (by omega : hidx % 2 = 0 ∨ hidx % 2 = 1) with h0 | h1
  · have hm0 : (2 * hidx) % 4 = 0 := by omega
    have hm1 : (2 * hidx + 1) % 4 = 1 := by omega
    rw [hm0, hm1, h0]
    wnf_omega
  · have hm0 : (2 * hidx) % 4 = 2 := by omega
    have hm1 : (2 * hidx + 1) % 4 = 3 := by omega
    rw [hm0, hm1, h1]
    wnf_omega

theorem readU32LE_wordsToByteArray (ws : List (BitVec 32)) (hidx : Nat)
    (hh : hidx + 1 < 2 * ws.length) :
    readU32LE (wordsToByteArray ws) (2 * hidx) =
      (wordsToHalfwords ws)[hidx + 1]'((wordsToHalfwords_length ws).symm ▸ hh) ++
      (wordsToHalfwords ws)[hidx]'
        ((wordsToHalfwords_length ws).symm ▸ Nat.lt_of_succ_lt hh) := by
  have hlo := readU16LE_wordsToByteArray ws hidx (by omega)
  have hhi := readU16LE_wordsToByteArray ws (hidx + 1) hh
  rw [← hlo, ← hhi]
  unfold readU32LE readU16LE
  rw [show 2 * (hidx + 1) + 1 = 2 * hidx + 3 by omega,
    show 2 * (hidx + 1) = 2 * hidx + 2 by omega]
  wnf_omega

private theorem checkHalfwordsPure_at : ∀ (hws : List (BitVec 16)) (i : Nat) (hi : i < hws.length),
    checkHalfwordsPure hws = true →
    let lo := hws[i]'hi
    if lo.extractLsb' 0 2 == 3#2 then
      ∀ (hi1 : i + 1 < hws.length),
        let w := hws[i + 1]'hi1 ++ lo
        (decode32 .RV32 w).isSome = true →
        match bioDecode lo w with
        | some d => isPureRv32eScratchBioInstr d = true
        | none => False
    else
      (decode16 .RV32 lo).isSome = true →
      match bioDecode lo (0#16 ++ lo) with
      | some d => isPureRv32eScratchBioInstr d = true
      | none => False
  | [], _, hi, _ => nomatch hi
  | [lo], i, hi, hchk => by
    have hi0 : i = 0 := by
      simp at hi
      omega
    subst hi0
    dsimp only [List.getElem_cons_zero]
    unfold checkHalfwordsPure at hchk
    split at hchk <;> rename_i h32
    · rw [ite_eq_left h32]
      intro hi1
      simp at hi1
    · rw [ite_eq_right h32]
      intro hsome
      simp only [Bool.or_eq_true, Option.isNone_iff_eq_none] at hchk
      cases hd : decode16 .RV32 lo with
      | none =>
        rw [hd] at hsome
        cases hsome
      | some _ =>
        rcases hchk with hnone | hbio
        · rw [hd] at hnone
          cases hnone
        · cases hbd : bioDecode lo (0#16 ++ lo) <;>
            rw [hbd] at hbio <;> first | exact hbio | cases hbio
  | lo :: hi :: rest, i, hlt, hchk => by
    unfold checkHalfwordsPure at hchk
    simp only [Bool.and_eq_true] at hchk
    cases i with
    | zero =>
      dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
      rcases hchk with ⟨hcur, _⟩
      split at hcur <;> rename_i h32
      · rw [ite_eq_left h32]
        intro _ hsome
        simp only [Bool.or_eq_true, Option.isNone_iff_eq_none] at hcur
        cases hd : decode32 .RV32 (hi ++ lo) with
        | none =>
          rw [hd] at hsome
          cases hsome
        | some _ =>
          rcases hcur with hnone | hbio
          · rw [hd] at hnone
            cases hnone
          · cases hbd : bioDecode lo (hi ++ lo) with
            | none =>
              rw [hbd] at hbio
              cases hbio
            | some d =>
              rw [hbd] at hbio
              exact hbio
      · rw [ite_eq_right h32]
        intro hsome
        simp only [Bool.or_eq_true, Option.isNone_iff_eq_none] at hcur
        cases hd : decode16 .RV32 lo with
        | none =>
          rw [hd] at hsome
          cases hsome
        | some _ =>
          rcases hcur with hnone | hbio
          · rw [hd] at hnone
            cases hnone
          · cases hbd : bioDecode lo (0#16 ++ lo) with
            | none =>
              rw [hbd] at hbio
              cases hbio
            | some d =>
              rw [hbd] at hbio
              exact hbio
    | succ j =>
      have ih := checkHalfwordsPure_at (hi :: rest) j (by simpa using hlt) hchk.2
      dsimp only [List.getElem_cons_succ] at ih ⊢
      by_cases h32 : (((hi :: rest)[j]'(by simpa using hlt)).extractLsb' 0 2 == 3#2) = true
      · simp only [h32, ↓reduceIte] at ih ⊢
        exact fun hi1 => ih (Nat.lt_of_succ_lt_succ hi1)
      · simp only [h32] at ih ⊢
        exact ih

/-- Soundness of O(N) `checkHalfwordsPure` → `BioImagePureRv32eScratch`. -/
theorem bioImagePureRv32eScratch_of_words {ws : List (BitVec 32)} {baseAddr : BitVec 32}
    (hal : baseAddr.toNat % 2 = 0)
    (hchk : checkHalfwordsPure (wordsToHalfwords ws) = true) :
    BioImagePureRv32eScratch (wordsToByteArray ws) baseAddr := by
  intro pc heven hin
  dsimp only
  intro h2
  have hpcEven : pc.toNat % 2 = 0 := by
    simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at heven
    omega
  have hpcNat : (Int64.ofBitVec (pc.zeroExtend 64)).toUInt64.toNat = pc.toNat := by wnf_omega
  have hlo : baseAddr.toNat ≤ pc.toNat := by
    have := hin.2.1
    rwa [hpcNat] at this
  have hhi : pc.toNat < baseAddr.toNat + (wordsToByteArray ws).size := by
    have := hin.2.2
    rwa [hpcNat] at this
  rw [wordsToByteArray_size] at h2 hhi
  let hidx := (pc.toNat - baseAddr.toNat) / 2
  have hoff : pc.toNat - baseAddr.toNat = 2 * hidx := by omega
  have hlt : hidx < 2 * ws.length := by omega
  have h16 := readU16LE_wordsToByteArray ws hidx hlt
  have hAt := checkHalfwordsPure_at (wordsToHalfwords ws) hidx
    ((wordsToHalfwords_length ws).symm ▸ hlt) hchk
  dsimp only at hAt ⊢
  rw [hoff, h16]
  split at hAt <;> rename_i h32
  · rw [ite_eq_left h32]
    intro h4 hsome
    rw [wordsToByteArray_size] at h4
    have hlt1 : hidx + 1 < 2 * ws.length := by omega
    rw [readU32LE_wordsToByteArray ws hidx hlt1] at hsome ⊢
    exact hAt ((wordsToHalfwords_length ws).symm ▸ hlt1) hsome
  · rw [ite_eq_right h32]
    exact hAt

/-- Instruction-boundary purity checker (advances `+4` past 32-bit insns, `+2` past 16-bit
insns), avoiding false positives on unexecuted upper halfwords of 32-bit instructions. -/
noncomputable def checkStreamPure : List (BitVec 16) → Bool
  | [] => true
  | [lo] =>
    if lo.extractLsb' 0 2 == 3#2 then false
    else match bioDecode lo (0#16 ++ lo) with
      | some d => isPureRv32eScratchBioInstr d
      | none => false
  | lo :: hi :: rest =>
    if lo.extractLsb' 0 2 == 3#2 then
      (match bioDecode lo (hi ++ lo) with
        | some d => isPureRv32eScratchBioInstr d
        | none => false) && checkStreamPure rest
    else
      (match bioDecode lo (0#16 ++ lo) with
        | some d => isPureRv32eScratchBioInstr d
        | none => false) && checkStreamPure (hi :: rest)

/-- Purity checks for all shared sub-images (evaluated in O(N)). -/
theorem sharedFieldWordsC1_pure :
    checkHalfwordsPure (wordsToHalfwords sharedFieldWordsC1) = true := by decide +kernel
theorem sharedFieldWordsC2_pure :
    checkHalfwordsPure (wordsToHalfwords sharedFieldWordsC2) = true := by decide +kernel
theorem sharedCombExtractWords_pure :
    checkHalfwordsPure (wordsToHalfwords sharedCombExtractWords) = true := by decide +kernel
theorem sharedCnegLutWords_stream_pure :
    checkStreamPure (wordsToHalfwords sharedCnegLutWords) = true := by decide +kernel

theorem sharedFieldImg_pure (isC2 : Bool) :
    BioImagePureRv32eScratch (sharedFieldImg isC2) 0x0008#32 := by
  cases isC2
  · exact bioImagePureRv32eScratch_of_words (by decide) sharedFieldWordsC1_pure
  · exact bioImagePureRv32eScratch_of_words (by decide) sharedFieldWordsC2_pure

theorem sharedCombExtractImg_pure {baseAddr : BitVec 32} (hal : baseAddr.toNat % 2 = 0) :
    BioImagePureRv32eScratch sharedCombExtractImg baseAddr :=
  bioImagePureRv32eScratch_of_words hal sharedCombExtractWords_pure

/-! ## 3. Local Alignment & `SeparationMem` Word-Array Helpers -/

theorem isAligned_W32_of_mod4 {a : BitVec 32} (h : a.toNat % 4 = 0) :
    isAligned .W32 a = true := by
  unfold isAligned
  dsimp only
  wnf_omega

theorem isAligned_W32_add_mul4 {a : BitVec 32} (ha : a.toNat % 4 = 0) (k : Nat) :
    isAligned .W32 (a + BitVec.ofNat 32 (4 * k)) = true :=
  isAligned_W32_of_mod4 (by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega)

theorem isAligned_W16_of_mod2 {a : BitVec 32} (h : a.toNat % 2 = 0) :
    isAligned .W16 a = true := by
  unfold isAligned
  dsimp only
  wnf_omega

theorem isAligned_W16_add_mul2 {a : BitVec 32} (ha : a.toNat % 2 = 0) (k : Nat) :
    isAligned .W16 (a + BitVec.ofNat 32 (2 * k)) = true :=
  isAligned_W16_of_mod2 (by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega)

/-- Exact `SeparationMem` decomposition of a 32-bit word array at index `i`:
exposes word `ws[i]` as a standalone `UInt32.At` cell separated from prefix/suffix slices. -/
theorem words32ToBytes_append (xs ys : List (BitVec 32)) :
    words32ToBytes (xs ++ ys) = words32ToBytes xs ++ words32ToBytes ys := by
  induction xs with
  | nil => rfl
  | cons w rest ih => simp only [List.cons_append, words32ToBytes, ih, List.append_assoc]

theorem u32_At_eq_words32ToBytes_singleton (w : BitVec 32) (a : BitVec 32) :
    Eq ((UInt32.ofBitVec w).At a) = Eq ((words32ToBytes [w]).At a) := by
  have htake : ∀ (x : Int) (n : Nat),
      (x.take 8).toNat.toUInt8 = UInt8.ofBitVec (BitVec.ofNat 8 (x % 256).toNat) := fun x _ => by
    apply UInt8.toBitVec_inj.mp
    simp only [Int.take, Nat.toUInt8, UInt8.ofNat, UInt8.toBitVec_ofBitVec]
    rfl
  have hbyte : ∀ (x : Int) (k : Nat),
      x % 256 = (((w.toNat / 2 ^ k) % 256 : Nat) : Int) →
      (x.take 8).toNat.toUInt8 = UInt8.ofBitVec (w.extractLsb' k 8) := fun x k hx => by
    rw [htake x k, hx, Int.toNat_natCast]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  have hw := w.isLt
  have hmod : w.toInt = (w.toNat : Int) ∨ w.toInt = (w.toNat : Int) - 2 ^ 32 := by
    rw [BitVec.toInt_eq_toNat_bmod, Int.bmod_def]
    split <;> omega
  have hbytes : (UInt32.ofBitVec w).toBytes = words32ToBytes [w] := by
    simp only [UInt32.toBytes, words32ToBytes, u32ToLEBytes, List.append_nil, Int.toBytes]
    rw [hbyte _ 0 (by rcases hmod with h | h <;> omega),
      hbyte _ 8 (by rcases hmod with h | h <;> omega),
      hbyte _ 16 (by rcases hmod with h | h <;> omega),
      hbyte _ 24 (by rcases hmod with h | h <;> omega)]
  simp only [UInt32.At, hbytes]

theorem words32_At_append (xs ys : List (BitVec 32)) (a : BitVec 32)
    (hfit : 4 * (xs.length + ys.length) ≤ 2 ^ 32) :
    Eq ((words32ToBytes (xs ++ ys)).At a) =
      Eq ((words32ToBytes xs).At a) ⋆
      Eq ((words32ToBytes ys).At (a + BitVec.ofNat 32 (4 * xs.length))) := by
  rw [words32ToBytes_append, Mem.At_append_sep _ _ a (by
      simp [words32ToBytes_length]
      omega),
    words32ToBytes_length]

theorem words32_At_split {ws : List (BitVec 32)} {a : BitVec 32} {i : Nat}
    (hi : i < ws.length) (hfit : 4 * ws.length ≤ 2 ^ 32) :
    Eq ((words32ToBytes ws).At a) =
      Eq ((UInt32.ofBitVec (ws[i]'hi)).At (a + BitVec.ofNat 32 (4 * i))) ⋆
      (Eq ((words32ToBytes (ws.take i)).At a) ⋆
       Eq ((words32ToBytes (ws.drop (i + 1))).At (a + BitVec.ofNat 32 (4 * (i + 1))))) := by
  have hdecomp : ws.take i ++ [ws[i]'hi] ++ ws.drop (i + 1) = ws := by
    have h1 := List.take_append_drop i ws
    have h2 : ws.drop i = ws[i]'hi :: ws.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [h2] at h1
    rw [List.append_assoc, List.singleton_append]
    exact h1
  have hlenTake : (ws.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hlenDrop : (ws.drop (i + 1)).length = ws.length - (i + 1) := List.length_drop
  have hA := words32_At_append (ws.take i ++ [ws[i]'hi]) (ws.drop (i + 1)) a (by
    simp [hlenDrop]
    omega)
  have hB := words32_At_append (ws.take i) [ws[i]'hi] a (by
    simp [hlenTake]
    omega)
  rw [hdecomp, hB, ← u32_At_eq_words32ToBytes_singleton] at hA
  simp only [List.length_append, List.length_singleton, hlenTake] at hA
  rw [hA]
  funext m
  apply propext
  constructor <;> (intro hm; ecancel)

theorem words32_At_set {ws : List (BitVec 32)} {a : BitVec 32} {i : Nat} {v : BitVec 32}
    (hi : i < ws.length) (hfit : 4 * ws.length ≤ 2 ^ 32) :
    Eq ((UInt32.ofBitVec v).At (a + BitVec.ofNat 32 (4 * i))) ⋆
      (Eq ((words32ToBytes (ws.take i)).At a) ⋆
       Eq ((words32ToBytes (ws.drop (i + 1))).At (a + BitVec.ofNat 32 (4 * (i + 1))))) =
    Eq ((words32ToBytes (ws.set i v)).At a) := by
  have hlen : (ws.set i v).length = ws.length := List.length_set
  have h := words32_At_split (ws := ws.set i v) (a := a) (i := i) (by omega) (by omega)
  have htake : (ws.set i v).take i = ws.take i := by
    apply List.ext_getElem (by simp [Nat.min_eq_left (Nat.le_of_lt hi), hlen])
    intro k hk _
    have hne : i ≠ k := by
      simp only [List.length_take, hlen] at hk
      omega
    simp only [List.getElem_take, List.getElem_set_ne hne]
  have hdrop : (ws.set i v).drop (i + 1) = ws.drop (i + 1) := by
    apply List.ext_getElem (by simp [hlen])
    intro k hk _
    have hne : i ≠ i + 1 + k := by omega
    simp only [List.getElem_drop, List.getElem_set_ne hne]
  rw [List.getElem_set_self, htake, hdrop] at h
  exact h.symm


end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio
