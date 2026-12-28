/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.ByteCtStep
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.KahnMultiCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.ImageDataP256
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.StaticCertsMulti
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256Math
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 2 & 3 Base Image, Alignment, Separation & Stepping Kit (`Ecdsa4Bio.Core23Base`)

Self-contained `BioKrakenKit v2` + `BioIsa.Clean` infrastructure for `p256_4core_c2` and
`p256_4core_c3`, isolated in namespace `Ecdsa4Bio.C23` to integrate conflict-free with Cores 0/1:
1. Core-2/3 image accessors (`c23Img`, `c23ImemWords`, `c23Bytes`, `c23_bioCodeMatchesImage`).
2. Linear `O(N)` word-slice `SubImageAt` + halfword-stream `checkHalfInsnStream` decoder.
3. `--strict-std3`-clean alignment lemmas & `WordsAt` / `Words8In` separation-memory predicates.
4. Bomb-free `execStraightLineCT` 1-step rules (`sl_*`, `byteStepCT_jal_step`, `byteStepCT_jr_done`,
   `byteStepCT_bne_step`, `byteStepCT_beq_step`, `byteStepCT_blt_step`, `byteStepCT_bge_step`).
5. Clean `BioIsa.Clean` 1-step `CoreIoExec` rules for FIFO/event instructions (`c.mv`, `ADD`,
   `LW`, `SW`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. Core-Indexed Image Data & `bioCodeMatchesImage` -/

/-- Firmware image for core `cid` in `p256_ecdsa_4bio_zero_overlay`. -/
noncomputable def c23Img : CoreId → BioCryptoImage
  | ⟨0, _⟩ => p256_4core_c0
  | ⟨1, _⟩ => p256_4core_c1
  | ⟨2, _⟩ => p256_4core_c2
  | ⟨3, _⟩ => p256_4core_c3

/-- Exact 32-bit IMEM word list for core `cid`. -/
noncomputable def c23ImemWords (cid : CoreId) : List (BitVec 32) :=
  imemWordsOfImage (c23Img cid)

/-- Build a `ByteArray` from a list of 32-bit LE words. -/
noncomputable def wordsToByteArray (ws : List (BitVec 32)) : ByteArray :=
  ByteArray.mk (words32ToBytes ws).toArray

/-- Exact full byte image (`[0, imageBytes)`) for core `cid`. -/
noncomputable def c23Bytes (cid : CoreId) : ByteArray :=
  wordsToByteArray (c23ImemWords cid)

/-- Exact PC formed by adding byte offset `off` to `base`. -/
noncomputable def pcAt (base : BitVec 32) (off : Nat) : Int64 :=
  Int64.ofBitVec ((base + BitVec.ofNat 32 off).zeroExtend 64)

theorem wordsToByteArray_size (ws : List (BitVec 32)) :
    (wordsToByteArray ws).size = 4 * ws.length := by
  simp [wordsToByteArray, ByteArray.size, words32ToBytes_length]

theorem c23ImemWords_length (cid : CoreId) :
    (c23ImemWords cid).length =
      match cid.val with
      | 0 => 947
      | 1 => 943
      | 2 => 940
      | _ => 940 := by
  have hlen : ∀ (img : BioCryptoImage) (tb rb : Nat),
      checkP256CryptoImage img = true →
      img.textBytes = tb → img.rodataBytes = rb →
      (imemWordsOfImage img).length = (tb / 2 + 1) / 2 + ((rb + 3) / 4) := by
    intro img tb rb hc ht hr
    have hs := checkP256CryptoImage_sound img hc
    simp only [imemWordsOfImage, List.length_append, packHalfwordsToWords32_length]
    have h1 : img.textHalfwords.length = tb / 2 := by omega
    have h2 : img.rodataWords.length = (rb + 3) / 4 := by omega
    omega
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact hlen p256_4core_c0 2630 1156 p256_4core_c0_cert rfl rfl
  | 1, _ => exact hlen p256_4core_c1 2566 1204 p256_4core_c1_cert rfl rfl
  | 2, _ => exact hlen p256_4core_c2 2558 1200 p256_4core_c2_cert rfl rfl
  | 3, _ => exact hlen p256_4core_c3 2634 1124 p256_4core_c3_cert rfl rfl

theorem c23Bytes_size (cid : CoreId) :
    (c23Bytes cid).size = 4 * (c23ImemWords cid).length :=
  wordsToByteArray_size (c23ImemWords cid)

theorem c23Bytes_size_le_sram (cid : CoreId) : (c23Bytes cid).size ≤ 0x1000 := by
  rw [c23Bytes_size, c23ImemWords_length]
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    simp only
    omega

theorem c23Words_fit (cid : CoreId) : 4 * (c23ImemWords cid).length < 2 ^ 32 := by
  have := c23Bytes_size_le_sram cid
  rw [c23Bytes_size] at this
  omega

theorem c23_readWord_eq {cid : CoreId} {sh : BioSharedState}
    (him : ImemMatchesImage (sh.imems.get cid) (c23Img cid))
    {idx : Nat} (hidx : idx < (c23ImemWords cid).length) :
    bioReadWord32 cid sh (BitVec.ofNat 32 (4 * idx)) = (c23ImemWords cid)[idx] := by
  have h1024 : idx < 1024 := by
    have := c23Bytes_size_le_sram cid
    rw [c23Bytes_size] at this
    omega
  have htop : ((BitVec.ofNat 32 (4 * idx) &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
  unfold bioReadWord32 routeAddr
  dsimp only
  rw [htop]
  have h1 : ((BitVec.ofNat 32 (4 * idx)) &&& ~~~3#32).toNat = 4 * idx := by wnf_omega
  have haddr : (BitVec.ofNat 32 (4 * idx) &&& ~~~3#32).extractLsb' 2 10 = BitVec.ofNat 10 idx := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h1]
    omega
  rw [haddr]
  exact him idx hidx

private theorem words32ToBytes_getElem (ws : List (BitVec 32)) (off : Nat)
    (ho : off < 4 * ws.length) :
    (words32ToBytes ws)[off]'(by rw [words32ToBytes_length]; exact ho) =
      UInt8.ofBitVec ((ws[off / 4]'(by omega)).extractLsb' (8 * (off % 4)) 8) := by
  induction ws generalizing off with
  | nil => simp at ho
  | cons w rest ih =>
    simp only [words32ToBytes, u32ToLEBytes, List.cons_append, List.nil_append]
    match off with
    | 0 | 1 | 2 | 3 => rfl
    | off' + 4 =>
      have ho' : off' < 4 * rest.length := by
        simp at ho
        omega
      simpa [Nat.add_div_right _ (by decide : 0 < 4), Nat.add_mod_right] using ih off' ho'

theorem byteAt_wordsToByteArray (ws : List (BitVec 32)) (off : Nat) (ho : off < 4 * ws.length) :
    byteAt (wordsToByteArray ws) off =
      UInt8.ofBitVec ((ws[off / 4]'(by omega)).extractLsb' (8 * (off % 4)) 8) := by
  have hsz : off < (wordsToByteArray ws).size := by
    rw [wordsToByteArray_size]
    exact ho
  unfold byteAt
  rw [dite_eq_left hsz]
  exact words32ToBytes_getElem ws off ho

private theorem bv32_and_not3_ofNat (n : Nat) :
    BitVec.ofNat 32 n &&& ~~~3#32 = BitVec.ofNat 32 (4 * (n / 4)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hi, decide_true,
    Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h2 : i < 2
  · have hcases : i = 0 ∨ i = 1 := by omega
    rcases hcases with rfl | rfl
    · have hne : 4 * (n / 4) % 2 ≠ 1 := by omega
      simp [hne]
    · have hne : 4 * (n / 4) / 2 % 2 ≠ 1 := by omega
      simp [hne]
  · have h3 : 3 / 2 ^ i = 0 := Nat.div_eq_of_lt (by
      have h4 : 2 ^ 2 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      omega)
    rw [h3]
    simp only [Nat.zero_mod, Nat.zero_ne_one, decide_false, Bool.not_false, Bool.and_true]
    have hpow : 2 ^ i = 4 * 2 ^ (i - 2) := by
      rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add, show 2 + (i - 2) = i by omega]
    rw [hpow, Nat.mul_div_mul_left _ _ (by decide : 0 < 4), Nat.div_div_eq_div_mul]

theorem c23_bioCodeMatchesImage {cid : CoreId} {sh : BioSharedState}
    (him : ImemMatchesImage (sh.imems.get cid) (c23Img cid)) :
    bioCodeMatchesImage cid sh (c23Bytes cid) 0#32 := by
  have hsram := c23Bytes_size_le_sram cid
  refine ⟨by simp; omega, fun off hoff => Or.inl (by simp; omega), fun off hoff => ?_⟩
  have hoff' : off < 4 * (c23ImemWords cid).length := c23Bytes_size cid ▸ hoff
  have hidx : off / 4 < (c23ImemWords cid).length := by omega
  have hword : bioReadWord32 cid sh (0#32 + BitVec.ofNat 32 off) =
      (c23ImemWords cid)[off / 4] := by
    rw [BitVec.zero_add, ← c23_readWord_eq him hidx]
    unfold bioReadWord32 routeAddr
    rw [bv32_and_not3_ofNat off, bv32_and_not3_ofNat (4 * (off / 4))]
    rw [show 4 * (off / 4) / 4 = off / 4 by omega]
  have hlane : ((0#32 + BitVec.ofNat 32 off).extractLsb' 0 2).toNat = off % 4 := by
    rw [BitVec.zero_add]
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
    omega
  rw [show c23Bytes cid = wordsToByteArray (c23ImemWords cid) from rfl,
      byteAt_wordsToByteArray _ off hoff', UInt8.toBitVec_ofBitVec]
  unfold bioReadByte
  rw [hword, hlane]
  have hm4 : off % 4 = 0 ∨ off % 4 = 1 ∨ off % 4 = 2 ∨ off % 4 = 3 := by omega
  rcases hm4 with h | h | h | h <;> rw [h] <;> rfl

/-! ## 2. Word-Slice `SubImageAt`, Halfword-Stream Fetch & Alignment -/

theorem subImageAt_of_wordSlice {ws sub : List (BitVec 32)} {w0 : Nat}
    (hfit : 4 * ws.length < 2 ^ 32)
    (hbound : w0 + sub.length ≤ ws.length)
    (hslice : (ws.drop w0).take sub.length = sub) :
    SubImageAt (wordsToByteArray ws) (wordsToByteArray sub) 0#32 (BitVec.ofNat 32 (4 * w0)) := by
  have h4w0 : 4 * w0 < 2 ^ 32 := by omega
  have hw0Nat : (BitVec.ofNat 32 (4 * w0)).toNat = 4 * w0 := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h4w0]
  have h0Nat : (0#32 : BitVec 32).toNat = 0 := rfl
  refine ⟨by rw [wordsToByteArray_size, h0Nat]; omega,
    by rw [h0Nat]; omega,
    by rw [wordsToByteArray_size, wordsToByteArray_size, hw0Nat, h0Nat]; omega,
    fun i hi => ?_⟩
  rw [wordsToByteArray_size] at hi
  rw [hw0Nat, h0Nat, Nat.sub_zero,
      byteAt_wordsToByteArray ws (4 * w0 + i) (by omega),
      byteAt_wordsToByteArray sub i hi]
  have hdiv : (4 * w0 + i) / 4 = w0 + i / 4 := by omega
  have hmod : (4 * w0 + i) % 4 = i % 4 := by omega
  have hget : ws[w0 + i / 4]'(by omega) = sub[i / 4]'(by omega) := by
    have h1 := congrArg (fun l => l[i / 4]?) hslice
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
    exact Option.some.inj h1
  simp only [hdiv, hmod, hget]

theorem pcAt_toUInt64_toNat {base : BitVec 32} {off : Nat}
    (hfit : base.toNat + off < 2 ^ 32) :
    (pcAt base off).toUInt64.toNat = base.toNat + off := by
  unfold pcAt
  have hadd : (base + BitVec.ofNat 32 off).toNat = base.toNat + off := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : off < 2 ^ 32), Nat.mod_eq_of_lt hfit]
  rw [← hadd]
  generalize base + BitVec.ofNat 32 off = a
  wnf_omega

theorem pcAt_setWidth32 (base : BitVec 32) (off : Nat) :
    (pcAt base off).toBitVec.setWidth 32 = base + BitVec.ofNat 32 off := by
  unfold pcAt
  generalize base + BitVec.ofNat 32 off = a
  wnf_omega

theorem pcAt_add (base : BitVec 32) (off sz : Nat) :
    Int64.ofBitVec ((base + BitVec.ofNat 32 off + BitVec.ofNat 32 sz).zeroExtend 64) =
      pcAt base (off + sz) := by
  unfold pcAt
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem pcAt_step (base : BitVec 32) (off sz : Nat) :
    Int64.ofBitVec ((((pcAt base off).toBitVec.setWidth 32) +
      BitVec.ofNat 32 sz).zeroExtend 64) = pcAt base (off + sz) := by
  rw [pcAt_setWidth32, pcAt_add]

/-- Expand a 32-bit word list into its exact little-endian 16-bit halfword stream. -/
noncomputable def wordsToHalfwords (ws : List (BitVec 32)) : List (BitVec 16) :=
  ws.flatMap word32ToHalfwords

theorem wordsToHalfwords_length (ws : List (BitVec 32)) :
    (wordsToHalfwords ws).length = 2 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [wordsToHalfwords, List.flatMap_cons, word32ToHalfwords, List.length_append,
      List.length_cons, List.length_nil] at ih ⊢
    omega

private theorem wordsToHalfwords_getElem (ws : List (BitVec 32)) (h : Nat)
    (hh : h < 2 * ws.length) :
    (wordsToHalfwords ws)[h]'(by rw [wordsToHalfwords_length]; exact hh) =
      if h % 2 = 0 then (ws[h / 2]'(by omega)).extractLsb' 0 16
      else (ws[h / 2]'(by omega)).extractLsb' 16 16 := by
  induction ws generalizing h with
  | nil => simp at hh
  | cons w rest ih =>
    simp only [wordsToHalfwords, List.flatMap_cons, word32ToHalfwords, List.cons_append,
      List.nil_append]
    match h with
    | 0 => rfl
    | 1 => rfl
    | h' + 2 =>
      have hh' : h' < 2 * rest.length := by
        simp at hh
        omega
      have hdiv : (h' + 2) / 2 = h' / 2 + 1 := by omega
      have hmod : (h' + 2) % 2 = h' % 2 := by omega
      simp only [List.getElem_cons_succ, hdiv, hmod]
      exact ih h' hh'

theorem readU16LE_wordsToByteArray (ws : List (BitVec 32)) (h : Nat) (hh : h < 2 * ws.length) :
    readU16LE (wordsToByteArray ws) (2 * h) =
      (wordsToHalfwords ws)[h]'(by rw [wordsToHalfwords_length]; exact hh) := by
  unfold readU16LE
  rw [byteAt_wordsToByteArray ws (2 * h + 1) (by omega),
      byteAt_wordsToByteArray ws (2 * h) (by omega),
      wordsToHalfwords_getElem ws h hh]
  have hd0 : (2 * h) / 4 = h / 2 := by omega
  have hd1 : (2 * h + 1) / 4 = h / 2 := by omega
  simp only [hd0, hd1]
  generalize ws[h / 2]'(by omega) = w
  by_cases he : h % 2 = 0
  · have hm0 : (2 * h) % 4 = 0 := by omega
    have hm1 : (2 * h + 1) % 4 = 1 := by omega
    simp only [he, ↓reduceIte, hm0, hm1]
    wnf_bv
  · have hm0 : (2 * h) % 4 = 2 := by omega
    have hm1 : (2 * h + 1) % 4 = 3 := by omega
    simp only [he, ↓reduceIte, hm0, hm1]
    wnf_bv

theorem readU32LE_wordsToByteArray (ws : List (BitVec 32)) (h : Nat)
    (hh : h + 1 < 2 * ws.length) :
    readU32LE (wordsToByteArray ws) (2 * h) =
      (wordsToHalfwords ws)[h + 1]'(by rw [wordsToHalfwords_length]; exact hh) ++
      (wordsToHalfwords ws)[h]'(by rw [wordsToHalfwords_length]; omega) := by
  have h1 := readU16LE_wordsToByteArray ws h (by omega)
  have h2 := readU16LE_wordsToByteArray ws (h + 1) hh
  rw [← h1, ← h2]
  unfold readU32LE readU16LE
  rw [show 2 * (h + 1) + 1 = 2 * h + 3 by omega, show 2 * (h + 1) = 2 * h + 2 by omega]
  generalize (byteAt (wordsToByteArray ws) (2 * h + 3)).toBitVec = b3
  generalize (byteAt (wordsToByteArray ws) (2 * h + 2)).toBitVec = b2
  generalize (byteAt (wordsToByteArray ws) (2 * h + 1)).toBitVec = b1
  generalize (byteAt (wordsToByteArray ws) (2 * h)).toBitVec = b0
  wnf_bv

/-- Linear `O(N)` checker verifying that halfword stream `hs` decodes to `block` and every
instruction passes `isPureRv32eScratchBioInstr`. -/
noncomputable def checkHalfInsnStream : List (BitVec 16) → List (Nat × Instr) → Bool
  | _, [] => true
  | [], _ :: _ => false
  | lo :: rest, (2, ins) :: tl =>
    !(lo.extractLsb' 0 2 == 3#2) &&
    decide (decode16 .RV32 lo = some ins) &&
    (match bioDecode lo (0#16 ++ lo) with
      | some d => isPureRv32eScratchBioInstr d
      | none => false) &&
    checkHalfInsnStream rest tl
  | lo :: hi :: rest, (4, ins) :: tl =>
    (lo.extractLsb' 0 2 == 3#2) &&
    decide (decode32 .RV32 (hi ++ lo) = some ins) &&
    (match bioDecode lo (hi ++ lo) with
      | some d => isPureRv32eScratchBioInstr d
      | none => false) &&
    checkHalfInsnStream rest tl
  | _, _ => false

theorem checkHalfInsnStream_append_left {hs : List (BitVec 16)}
    {b1 b2 : List (Nat × Instr)} (h : checkHalfInsnStream hs (b1 ++ b2) = true) :
    checkHalfInsnStream hs b1 = true := by
  induction b1 generalizing hs with
  | nil => cases hs <;> rfl
  | cons hd rest ih =>
    rcases hd with ⟨sz, ins⟩
    cases hs with
    | nil => cases h
    | cons lo tl =>
      match sz, h with
      | 2, h =>
        simp only [List.cons_append, checkHalfInsnStream, Bool.and_eq_true] at h ⊢
        exact ⟨h.1, ih h.2⟩
      | 4, h =>
        cases tl with
        | nil => cases h
        | cons hi tl2 =>
          simp only [List.cons_append, checkHalfInsnStream, Bool.and_eq_true] at h ⊢
          exact ⟨h.1, ih h.2⟩
      | 0, h | 1, h | 3, h | _ + 5, h => cases h

theorem checkStraightLineBlock_of_halfStream {ws : List (BitVec 32)} {base : BitVec 32}
    {h0 : Nat} {block : List (Nat × Instr)}
    (hfit : base.toNat + 4 * ws.length ≤ 2 ^ 32) (hal : base.toNat % 2 = 0)
    (hchk : checkHalfInsnStream ((wordsToHalfwords ws).drop h0) block = true) :
    checkStraightLineBlock Config.rv32imc (wordsToByteArray ws) base (pcAt base (2 * h0)) block =
      true := by
  induction block generalizing h0 with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨sz, ins⟩
    cases hdrop : (wordsToHalfwords ws).drop h0 with
    | nil =>
      rw [hdrop] at hchk
      cases hchk
    | cons lo tl =>
      have hlenDrop : ((wordsToHalfwords ws).drop h0).length = 2 * ws.length - h0 := by
        rw [List.length_drop, wordsToHalfwords_length]
      have hh0 : h0 < 2 * ws.length := by
        have := congrArg List.length hdrop
        rw [hlenDrop] at this
        simp at this
        omega
      have hloEq : lo = (wordsToHalfwords ws)[h0]'(by rw [wordsToHalfwords_length]; exact hh0) := by
        have h1 := congrArg (fun l => l[0]?) hdrop
        rw [List.getElem?_drop, Nat.add_zero,
          List.getElem?_eq_getElem (by rw [wordsToHalfwords_length]; exact hh0)] at h1
        exact (Option.some.inj h1).symm
      have hpcB : (pcAt base (2 * h0)).toUInt64.toNat = base.toNat + 2 * h0 :=
        pcAt_toUInt64_toNat (by omega)
      have hinB : pcInImage base (wordsToByteArray ws).size (pcAt base (2 * h0)) := by
        rw [wordsToByteArray_size, pcInImage, hpcB]
        exact ⟨hfit, by omega, by omega⟩
      have halB : (pcAt base (2 * h0)).toUInt64.toNat % Config.rv32imc.ialign = 0 := by
        rw [hpcB, show Config.rv32imc.ialign = 2 from rfl]
        omega
      have hsub : (pcAt base (2 * h0)).toUInt64.toNat - base.toNat = 2 * h0 := by
        rw [hpcB]
        omega
      have h2B : (pcAt base (2 * h0)).toUInt64.toNat - base.toNat + 2 ≤
          (wordsToByteArray ws).size := by
        rw [hsub, wordsToByteArray_size]
        omega
      have hu16 : readU16LE (wordsToByteArray ws) ((pcAt base (2 *
        h0)).toUInt64.toNat - base.toNat) =
          lo := by
        rw [hsub, readU16LE_wordsToByteArray ws h0 hh0, hloEq]
      have hnextPc : ∀ k : Nat,
          Int64.ofBitVec ((((pcAt base (2 * h0)).toBitVec.setWidth 32) +
            BitVec.ofNat 32 (2 * k)).zeroExtend 64) = pcAt base (2 * (h0 + k)) := fun k => by
        rw [pcAt_step, Nat.mul_add]
      rw [hdrop] at hchk
      match sz, hchk with
      | 2, hchk =>
        simp only [checkHalfInsnStream, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_true_eq] at hchk
        have htl : tl = (wordsToHalfwords ws).drop (h0 + 1) := by
          have h1 := @List.drop_drop _ 1 h0 (wordsToHalfwords ws)
          rw [hdrop] at h1
          exact h1
        have hfd : fetchDecode Config.rv32imc (wordsToByteArray ws) base (pcAt base (2 * h0)) =
            some (2, ins) := by
          unfold fetchDecode
          simp only [hinB, halB, h2B, hu16, hchk.1.1.1, Bool.false_eq_true, ↓reduceIte,
            Config.rv32imc, hchk.1.1.2]
        simp only [checkStraightLineBlock, Bool.and_eq_true, decide_eq_true_eq, Config.bits,
          Xlen.bits]
        exact ⟨hfd, (hnextPc 1) ▸ ih (htl ▸ hchk.2)⟩
      | 4, hchk =>
        cases tl with
        | nil => cases hchk
        | cons hi tl2 =>
          simp only [checkHalfInsnStream, Bool.and_eq_true, decide_eq_true_eq] at hchk
          have hh1 : h0 + 1 < 2 * ws.length := by
            have := congrArg List.length hdrop
            rw [hlenDrop] at this
            simp at this
            omega
          have hhiEq :
              hi = (wordsToHalfwords ws)[h0 + 1]'(by rw [wordsToHalfwords_length]; exact hh1) := by
            have h1 := congrArg (fun l => l[1]?) hdrop
            rw [List.getElem?_drop,
              List.getElem?_eq_getElem (by rw [wordsToHalfwords_length]; exact hh1)] at h1
            exact (Option.some.inj h1).symm
          have htl2 : tl2 = (wordsToHalfwords ws).drop (h0 + 2) := by
            have h1 := @List.drop_drop _ 2 h0 (wordsToHalfwords ws)
            rw [hdrop] at h1
            exact h1
          have h4B : (pcAt base (2 * h0)).toUInt64.toNat - base.toNat + 4 ≤
              (wordsToByteArray ws).size := by
            rw [hsub, wordsToByteArray_size]
            omega
          have hu32 : readU32LE (wordsToByteArray ws)
              ((pcAt base (2 * h0)).toUInt64.toNat - base.toNat) = hi ++ lo := by
            rw [hsub, readU32LE_wordsToByteArray ws h0 hh1, hhiEq, hloEq]
          have hfd : fetchDecode Config.rv32imc (wordsToByteArray ws) base (pcAt base (2 * h0)) =
              some (4, ins) := by
            unfold fetchDecode
            simp only [hinB, halB, h2B, hu16, hchk.1.1.1, h4B, hu32, ↓reduceIte,
              Config.rv32imc, Config.hasExt32, hchk.1.1.2]
            rfl
          simp only [checkStraightLineBlock, Bool.and_eq_true, decide_eq_true_eq, Config.bits,
            Xlen.bits]
          exact ⟨hfd, (hnextPc 2) ▸ ih (htl2 ▸ hchk.2)⟩
      | 0, hchk | 1, hchk | 3, hchk | _ + 5, hchk => cases hchk

theorem fetchDecode_of_halfStream_single {ws : List (BitVec 32)} {base : BitVec 32}
    {h0 sz : Nat} {ins : Instr}
    (hfit : base.toNat + 4 * ws.length ≤ 2 ^ 32) (hal : base.toNat % 2 = 0)
    (hchk : checkHalfInsnStream ((wordsToHalfwords ws).drop h0) [(sz, ins)] = true) :
    fetchDecode Config.rv32imc (wordsToByteArray ws) base (pcAt base (2 * h0)) = some (sz, ins) :=
      by
  have hsb := checkStraightLineBlock_of_halfStream hfit hal hchk
  simp only [checkStraightLineBlock, Bool.and_true, decide_eq_true_eq] at hsb
  exact hsb

/-! ## 3. `--strict-std3` Alignment & `Kraken.SeparationMem` Word Arrays -/

theorem isAligned_w32_add {a : BitVec 32} (ha : isAligned .W32 a = true) (k : Nat)
    (hk : k % 4 = 0) : isAligned .W32 (a + BitVec.ofNat 32 k) = true := by
  rw [isAligned_iff_mod] at ha ⊢
  simp only [MemWidth.bytes, BitVec.toNat_add, BitVec.toNat_ofNat] at ha ⊢
  omega

theorem isAligned_w16_add {a : BitVec 32} (ha : isAligned .W16 a = true) (k : Nat)
    (hk : k % 2 = 0) : isAligned .W16 (a + BitVec.ofNat 32 k) = true := by
  rw [isAligned_iff_mod] at ha ⊢
  simp only [MemWidth.bytes, BitVec.toNat_add, BitVec.toNat_ofNat] at ha ⊢
  omega

theorem isAligned_w16_of_w32 {a : BitVec 32} (ha : isAligned .W32 a = true) :
    isAligned .W16 a = true := by
  rw [isAligned_iff_mod] at ha ⊢
  simp only [MemWidth.bytes] at ha ⊢
  omega

/-- Pure `Kraken.SeparationMem` predicate for a contiguous 32-bit word array at `addr`. -/
noncomputable def WordsAt (addr : BitVec 32) : List (BitVec 32) → (Mem 32 → Prop)
  | [] => Eq (([] : List UInt8).At addr)
  | w :: rest => Eq ((UInt32.ofBitVec w).At addr) ⋆ WordsAt (addr + 4#32) rest

/-- Alias-safe read-only separation view of an 8-word limb buffer `ws` at `addr`. -/
noncomputable def Words8In (dm : Mem 32) (addr : BitVec 32) (ws : List (BitVec 32)) : Prop :=
  ws.length = 8 ∧
  ∀ i, i < 8 → ∃ R : Mem 32 → Prop,
    dm =⋆ Eq ((UInt32.ofBitVec (ws.getD i 0#32)).At (addr + BitVec.ofNat 32 (4 * i))) ⋆ R

theorem u32ToLEBytes_eq_toBytes (w : BitVec 32) :
    u32ToLEBytes w = (UInt32.ofBitVec w).toBytes := by
  unfold UInt32.toBytes
  rw [UInt32.toBitVec_ofBitVec]
  have hlen : (u32ToLEBytes w).length = 4 := rfl
  have hrec := Int.toBytes_ofBytes_all (u32ToLEBytes w)
  rw [hlen] at hrec
  have hof : Int.ofBytes (u32ToLEBytes w) = (w.toNat : Int) := by
    simp only [u32ToLEBytes, Int.ofBytes, List.foldr_cons, List.foldr_nil,
      UInt8.toNat_ofBitVec, BitVec.extractLsb', BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    have hlt := w.isLt
    omega
  have htake : w.toInt.take 32 = (w.toNat : Int) := by
    have hlt := w.isLt
    unfold Int.take
    rw [BitVec.toInt_eq_toNat_bmod]
    have hb : (w.toNat : Int).bmod (2 ^ 32) % (2 : Int) ^ 32 = (w.toNat : Int) % (2 : Int) ^ 32 :=
      by
      rw [Int.bmod_def]
      split <;> simp
    rw [hb, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)]
  have hmod : Int.toBytes 4 w.toInt = Int.toBytes 4 (w.toNat : Int) := by
    rw [← Int.toBytes_emod, show 8 * 4 = 32 from rfl, htake]
  rw [hmod, ← hof]
  exact hrec.symm

theorem wordsAt_eq_words32ToBytes (addr : BitVec 32) (ws : List (BitVec 32))
    (hfit : 4 * ws.length ≤ 2 ^ 32) :
    WordsAt addr ws = Eq ((words32ToBytes ws).At addr) := by
  induction ws generalizing addr with
  | nil => rfl
  | cons w rest ih =>
    simp only [WordsAt, words32ToBytes, List.length_cons] at hfit ⊢
    rw [ih (addr + 4#32) (by omega), u32ToLEBytes_eq_toBytes w]
    have hlen : (UInt32.ofBitVec w).toBytes.length = 4 := UInt32.toBytes_length _
    have happ := Mem.At_append_sep (UInt32.ofBitVec w).toBytes (words32ToBytes rest) addr
      (by rw [hlen, words32ToBytes_length]; omega)
    rw [hlen] at happ
    exact happ.symm

theorem wordsAt_append (addr : BitVec 32) (xs ys : List (BitVec 32))
    (hfit : 4 * (xs.length + ys.length) ≤ 2 ^ 32) :
    WordsAt addr (xs ++ ys) =
      WordsAt addr xs ⋆ WordsAt (addr + BitVec.ofNat 32 (4 * xs.length)) ys := by
  rw [wordsAt_eq_words32ToBytes addr (xs ++ ys) (by simp; omega),
      wordsAt_eq_words32ToBytes addr xs (by omega),
      wordsAt_eq_words32ToBytes _ ys (by omega), words32ToBytes_append]
  have happ := Mem.At_append_sep (words32ToBytes xs) (words32ToBytes ys) addr
    (by simp [words32ToBytes_length]; omega)
  simpa [words32ToBytes_length] using happ

theorem wordsAt8_unfold (a w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32) :
    WordsAt a [w0, w1, w2, w3, w4, w5, w6, w7] =
      Eq ((UInt32.ofBitVec w0).At a) ⋆
      (Eq ((UInt32.ofBitVec w1).At (a + 4#32)) ⋆
      (Eq ((UInt32.ofBitVec w2).At (a + 8#32)) ⋆
      (Eq ((UInt32.ofBitVec w3).At (a + 12#32)) ⋆
      (Eq ((UInt32.ofBitVec w4).At (a + 16#32)) ⋆
      (Eq ((UInt32.ofBitVec w5).At (a + 20#32)) ⋆
      (Eq ((UInt32.ofBitVec w6).At (a + 24#32)) ⋆
      (Eq ((UInt32.ofBitVec w7).At (a + 28#32)) ⋆ Eq (([] : List UInt8).At (a + 32#32))))))))) := by
  simp only [WordsAt, BitVec.add_assoc]
  rfl

theorem words8In_of_wordsAt {dm : Mem 32} {addr : BitVec 32} {ws : List (BitVec 32)}
    {R : Mem 32 → Prop} (hlen : ws.length = 8) (hmem : dm =⋆ WordsAt addr ws ⋆ R) :
    Words8In dm addr ws := by
  match ws, hlen with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _ =>
    rw [wordsAt8_unfold] at hmem
    refine ⟨rfl, fun i hi => ?_⟩
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨?_, by
        change dm =⋆ Eq ((UInt32.ofBitVec w0).At (addr + 0#32)) ⋆ _
        rw [BitVec.add_zero]
        ecancel⟩
    · refine ⟨?_, by change dm =⋆ Eq ((UInt32.ofBitVec w1).At (addr + 4#32)) ⋆ _; ecancel⟩
    · refine ⟨?_, by change dm =⋆ Eq ((UInt32.ofBitVec w2).At (addr + 8#32)) ⋆ _; ecancel⟩
    · refine ⟨?_, by change dm =⋆ Eq ((UInt32.ofBitVec w3).At (addr + 12#32)) ⋆ _; ecancel⟩
    · refine ⟨?_, by change dm =⋆ Eq ((UInt32.ofBitVec w4).At (addr + 16#32)) ⋆ _; ecancel⟩
    · refine ⟨?_, by change dm =⋆ Eq ((UInt32.ofBitVec w5).At (addr + 20#32)) ⋆ _; ecancel⟩
    · refine ⟨?_, by change dm =⋆ Eq ((UInt32.ofBitVec w6).At (addr + 24#32)) ⋆ _; ecancel⟩
    · refine ⟨?_, by change dm =⋆ Eq ((UInt32.ofBitVec w7).At (addr + 28#32)) ⋆ _; ecancel⟩



theorem int64_toUInt64_toNat_zeroExtend' (x : BitVec 32) :
    (Int64.ofBitVec (x.zeroExtend 64)).toUInt64.toNat = x.toNat := by
  have hlt := x.isLt
  change (x.zeroExtend 64).toNat = x.toNat
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
  omega

theorem int64_setWidth32_zeroExtend' (x : BitVec 32) :
    (Int64.ofBitVec (x.zeroExtend 64)).toBitVec.setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq
  have hlt := x.isLt
  simp only [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, BitVec.toNat_setWidth]
  omega

theorem and_not_one_eq_self_of_even' {x : BitVec 32} (h : x.getLsbD 0 = false) :
    x &&& ~~~1#32 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases i with
  | zero =>
    rw [BitVec.getLsbD_eq_getElem hi] at h
    simp [h]
  | succ k =>
    have h1 : (1#32 : BitVec 32).getLsbD (k + 1) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by
        have : 2 ≤ 2 ^ (k + 1) := by
          simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ (Nat.zero_le k))
        omega)]
      rfl
    rw [h1]
    simp

/-! ## 1. Single-PC Pureness Predicate (`BioFetchPureAt`) -/

/-- The instruction fetched at `pc` from `img` mapped at `baseAddr` decodes to a pure
RV32IMC + `{x26, x27}` scratch BIO instruction (`isPureRv32eScratchBioInstr`). -/
def BioFetchPureAt (img : ByteArray) (baseAddr pc : BitVec 32) : Prop :=
  pc.getLsbD 0 = false ∧
  pcInImage baseAddr img.size (Int64.ofBitVec (pc.zeroExtend 64)) ∧
  let off := pc.toNat - baseAddr.toNat
  off + 2 ≤ img.size ∧
  let lo16 := readU16LE img off
  if lo16.extractLsb' 0 2 == 3#2 then
    off + 4 ≤ img.size ∧
    match bioDecode lo16 (readU32LE img off) with
    | some d => isPureRv32eScratchBioInstr d = true
    | none => False
  else
    match bioDecode lo16 (0#16 ++ lo16) with
    | some d => isPureRv32eScratchBioInstr d = true
    | none => False

theorem BioFetchPureAt.of_subimage {img subr : ByteArray} {baseAddr subrBase pc : BitVec 32}
    (hsub : SubImageAt img subr baseAddr subrBase)
    (h : BioFetchPureAt subr subrBase pc) : BioFetchPureAt img baseAddr pc := by
  rcases h with ⟨hev, hin, h2, hdec⟩
  have hpcNat := int64_toUInt64_toNat_zeroExtend' pc
  have hleBase := hsub.2.1
  have hhiSub := hsub.2.2.1
  have hleSub : subrBase.toNat ≤ pc.toNat := by
    have := hin.2.1
    omega
  have hoffEq : pc.toNat - baseAddr.toNat =
      subrBase.toNat - baseAddr.toNat + (pc.toNat - subrBase.toNat) := by omega
  have hu16 : readU16LE img (pc.toNat - baseAddr.toNat) =
      readU16LE subr (pc.toNat - subrBase.toNat) := hoffEq ▸ hsub.readU16LE_eq h2
  refine ⟨hev, hsub.pcInImage_mono hin, by omega, ?_⟩
  dsimp only at hdec ⊢
  rw [hu16]
  by_cases h32 : ((readU16LE subr (pc.toNat - subrBase.toNat)).extractLsb' 0 2 == 3#2) = true
  · rw [ite_eq_left h32] at hdec ⊢
    have h4 : pc.toNat - subrBase.toNat + 4 ≤ subr.size := hdec.1
    have hu32 : readU32LE img (pc.toNat - baseAddr.toNat) =
        readU32LE subr (pc.toNat - subrBase.toNat) := hoffEq ▸ hsub.readU32LE_eq h4
    refine ⟨by omega, ?_⟩
    rw [hu32]
    exact hdec.2
  · rw [ite_eq_right h32] at hdec ⊢
    exact hdec

private theorem bioFetchPureAt_of_halfStream_head {ws : List (BitVec 32)} {base : BitVec 32}
    {h0 sz : Nat} {ins : Instr} {rest : List (Nat × Instr)}
    (hfit : base.toNat + 4 * ws.length ≤ 2 ^ 32) (hal : base.toNat % 2 = 0)
    (hchk : checkHalfInsnStream ((wordsToHalfwords ws).drop h0) ((sz, ins) :: rest) = true) :
    BioFetchPureAt (wordsToByteArray ws) base (base + BitVec.ofNat 32 (2 * h0)) := by
  cases hdrop : (wordsToHalfwords ws).drop h0 with
  | nil =>
    rw [hdrop] at hchk
    cases hchk
  | cons lo tl =>
    have hlenDrop : ((wordsToHalfwords ws).drop h0).length = 2 * ws.length - h0 := by
      rw [List.length_drop, wordsToHalfwords_length]
    have hh0 : h0 < 2 * ws.length := by
      have := congrArg List.length hdrop
      rw [hlenDrop] at this
      simp at this
      omega
    have hloEq : lo = (wordsToHalfwords ws)[h0]'(by rw [wordsToHalfwords_length]; exact hh0) := by
      have h1 := congrArg (fun l => l[0]?) hdrop
      rw [List.getElem?_drop, Nat.add_zero,
        List.getElem?_eq_getElem (by rw [wordsToHalfwords_length]; exact hh0)] at h1
      exact (Option.some.inj h1).symm
    have hpcAdd : (base + BitVec.ofNat 32 (2 * h0)).toNat = base.toNat + 2 * h0 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : 2 * h0 < 2 ^ 32), Nat.mod_eq_of_lt (by omega)]
    have hev : (base + BitVec.ofNat 32 (2 * h0)).getLsbD 0 = false := by
      simp only [BitVec.getLsbD, Nat.testBit_zero, hpcAdd, decide_eq_false_iff_not]
      omega
    have hpcU : (Int64.ofBitVec ((base + BitVec.ofNat 32 (2 * h0)).zeroExtend 64)).toUInt64.toNat =
        base.toNat + 2 * h0 := pcAt_toUInt64_toNat (by omega)
    have hin : pcInImage base (wordsToByteArray ws).size
        (Int64.ofBitVec ((base + BitVec.ofNat 32 (2 * h0)).zeroExtend 64)) := by
      rw [wordsToByteArray_size, pcInImage, hpcU]
      exact ⟨hfit, by omega, by omega⟩
    have hsub : (base + BitVec.ofNat 32 (2 * h0)).toNat - base.toNat = 2 * h0 := by omega
    have hu16 : readU16LE (wordsToByteArray ws) (2 * h0) = lo := by
      rw [readU16LE_wordsToByteArray ws h0 hh0, hloEq]
    rw [hdrop] at hchk
    refine ⟨hev, hin, by rw [hsub, wordsToByteArray_size]; omega, ?_⟩
    dsimp only
    rw [hsub, hu16]
    match sz, hchk with
    | 2, hchk =>
      simp only [checkHalfInsnStream, Bool.and_eq_true, Bool.not_eq_true'] at hchk
      rw [hchk.1.1.1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hbd : bioDecode lo (0#16 ++ lo) with
      | none =>
        rw [hbd] at hchk
        cases hchk.1.2
      | some d =>
        rw [hbd] at hchk
        exact hchk.1.2
    | 4, hchk =>
      cases tl with
      | nil => cases hchk
      | cons hi tl2 =>
        simp only [checkHalfInsnStream, Bool.and_eq_true] at hchk
        have hh1 : h0 + 1 < 2 * ws.length := by
          have := congrArg List.length hdrop
          rw [hlenDrop] at this
          simp at this
          omega
        have hhiEq :
            hi = (wordsToHalfwords ws)[h0 + 1]'(by rw [wordsToHalfwords_length]; exact hh1) := by
          have h1 := congrArg (fun l => l[1]?) hdrop
          rw [List.getElem?_drop,
            List.getElem?_eq_getElem (by rw [wordsToHalfwords_length]; exact hh1)] at h1
          exact (Option.some.inj h1).symm
        have hu32 : readU32LE (wordsToByteArray ws) (2 * h0) = hi ++ lo := by
          rw [readU32LE_wordsToByteArray ws h0 hh1, hhiEq, hloEq]
        rw [hchk.1.1.1, hu32]
        simp only [↓reduceIte]
        refine ⟨by rw [wordsToByteArray_size]; omega, ?_⟩
        cases hbd : bioDecode lo (hi ++ lo) with
        | none =>
          rw [hbd] at hchk
          cases hchk.1.2
        | some d =>
          rw [hbd] at hchk
          exact hchk.1.2
    | 0, hchk | 1, hchk | 3, hchk | _ + 5, hchk => cases hchk

/-- Fetched PCs of a straight-line block starting at `base + off`. -/
noncomputable def blockPcs (base : BitVec 32) : Nat → List (Nat × Instr) → List (BitVec 32)
  | _, [] => []
  | off, (sz, _) :: rest => (base + BitVec.ofNat 32 off) :: blockPcs base (off + sz) rest

theorem bioFetchPureAt_of_halfStream {ws : List (BitVec 32)} {base : BitVec 32}
    {h0 : Nat} {block : List (Nat × Instr)}
    (hfit : base.toNat + 4 * ws.length ≤ 2 ^ 32) (hal : base.toNat % 2 = 0)
    (hchk : checkHalfInsnStream ((wordsToHalfwords ws).drop h0) block = true) :
    ∀ pc ∈ blockPcs base (2 * h0) block, BioFetchPureAt (wordsToByteArray ws) base pc := by
  induction block generalizing h0 with
  | nil =>
    intro pc hm
    cases hm
  | cons hd rest ih =>
    rcases hd with ⟨sz, ins⟩
    intro pc hm
    simp only [blockPcs, List.mem_cons] at hm
    rcases hm with rfl | hrest
    · exact bioFetchPureAt_of_halfStream_head hfit hal hchk
    · cases hdrop : (wordsToHalfwords ws).drop h0 with
      | nil =>
        rw [hdrop] at hchk
        cases hchk
      | cons lo tl =>
        rw [hdrop] at hchk
        match sz, hchk with
        | 2, hchk =>
          simp only [checkHalfInsnStream, Bool.and_eq_true] at hchk
          have htl : tl = (wordsToHalfwords ws).drop (h0 + 1) := by
            have h1 := @List.drop_drop _ 1 h0 (wordsToHalfwords ws)
            rw [hdrop] at h1
            exact h1
          have hrest' : pc ∈ blockPcs base (2 * (h0 + 1)) rest := by
            simpa [Nat.mul_add] using hrest
          exact ih (htl ▸ hchk.2) pc hrest'
        | 4, hchk =>
          cases tl with
          | nil => cases hchk
          | cons hi tl2 =>
            simp only [checkHalfInsnStream, Bool.and_eq_true] at hchk
            have htl2 : tl2 = (wordsToHalfwords ws).drop (h0 + 2) := by
              have h1 := @List.drop_drop _ 2 h0 (wordsToHalfwords ws)
              rw [hdrop] at h1
              exact h1
            have hrest' : pc ∈ blockPcs base (2 * (h0 + 2)) rest := by
              simpa [Nat.mul_add] using hrest
            exact ih (htl2 ▸ hchk.2) pc hrest'
        | 0, hchk | 1, hchk | 3, hchk | _ + 5, hchk => cases hchk

/-! ## 2. Reachable-PC `Eventually (byteStepCT ...)` → `CoreIoExec` Lifter -/

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
