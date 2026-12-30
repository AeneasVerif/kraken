/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.ByteCtStep
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.KahnMultiCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.ImageDataMlKem
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.StaticCertsMlKemOther
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math.MlKemParamMath
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Shared Foundation for BaoWeb 3-Bio ML-KEM-768 Production Cores 1 & 2 (`MlKem3Prod.Core1Common`)

Thin shared bridge built directly on `BioKrakenKit v2` (`KrakenKit.ByteCtStep`,
`KrakenKit.SeqCore`, `KrakenKit.KahnMultiCore`), `Pqc.StaticCertsMlKemOther`, and `Pqc.Math.*`:

1. Linked `.text` / `.rodata` image bytes & static `BLEP-001` / KyberSlash / `0 x19` certs for
   `k4_mlkem3_768_prod_c1` (`Core 1`, `FIFO = x17`) and `k4_mlkem3_768_prod_c2` (`Core 2`, `x18`).
2. `ImemMatchesImage` ↔ `bioCodeMatchesImage`, `.rodata` `bioMemAgrees`, and `bioDecode` bridges.
3. Relocatable sub-image `byteStepCT` stepping (`fetchDecode_rel`, `straightLineBlock_rel`) and
   exact-PC pure-scratch `CoreIoExec` lifting (`coreIoExec_of_eventually_subimage_pcs`).
4. 1-step `CoreIoExec` rules for compressed `c.mv` (`ADD rd, x0, rs`) and `{x26, x27}` scratch
   FIFO / event ops used by `k4_mlkem3_768_prod_c{1,2}`.
5. Architectural loop invariant `MlKemCoreInv` (zero Kraken types) + SWAR polynomial/Plantard glue.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. Linked Images, Memory Map Constants & Static `0 x19` Certificates -/

/-- Exact `.text` byte array of a `BioCryptoImage` (little-endian bytes of `.text` words). -/
def imgTextBytes (img : BioCryptoImage) : ByteArray :=
  ByteArray.mk (words32ToBytes (packHalfwordsToWords32 img.textHalfwords)).toArray

/-- Linked `.text` bytes of `k4_mlkem3_768_prod_c1` (`2384` B, `[0x000, 0x950)`). -/
def c1TextBytes : ByteArray := imgTextBytes k4_mlkem3_768_prod_c1

/-- Linked `.text` bytes of `k4_mlkem3_768_prod_c2` (`2440` B, `[0x000, 0x988)`). -/
def c2TextBytes : ByteArray := imgTextBytes k4_mlkem3_768_prod_c2

/-- Shared 76-word `.rodata` prefix (48 B constants + 256 B `ZETAS_UP[0..127]`). -/
def mlkemConstsWords : List (BitVec 32) := k4_mlkem3_768_prod_c1.rodataWords.take 76

/-- Fixed BaoWeb ML-KEM-768 local-SRAM memory map (`sp = 0xbc0`, `POLY_A = 0xc00`,
`VEC_BUF = 0xe00`). -/
def c1RodataBase : BitVec 32 := 0x950#32
def c2RodataBase : BitVec 32 := 0x988#32
def c1JtblBase : BitVec 32 := 0xa80#32
def c2JtblBase : BitVec 32 := 0xab8#32
def spInit : BitVec 32 := 0xbc0#32
def polyABase : BitVec 32 := 0xc00#32
def vecBufBase : BitVec 32 := 0xe00#32
def mlkemQInv32Bv : BitVec 32 := 0x6ba8f301#32
def mlkemMask16Bv : BitVec 32 := 0x0000ffff#32

/-- Static `BLEP-001 == 0`, KyberSlash (`0 DIV/REM`), 4 KiB SRAM fit, and strictly `0 x19`
certificate for `k4_mlkem3_768_prod_c1`. -/
theorem c1_static_ok :
    PqcImageStaticOk k4_mlkem3_768_prod_c1 ∧
    checkNoX19RawHalfwords k4_mlkem3_768_prod_c1.execHalfwords = true :=
  ⟨checkPqcCryptoImage_sound _ k4_mlkem3_768_prod_c1_cert,
   checkPqcNoX19Image_sound _ k4_mlkem3_768_prod_c1_no_x19_cert⟩

/-- Static `BLEP-001 == 0`, KyberSlash (`0 DIV/REM`), 4 KiB SRAM fit, and strictly `0 x19`
certificate for `k4_mlkem3_768_prod_c2`. -/
theorem c2_static_ok :
    PqcImageStaticOk k4_mlkem3_768_prod_c2 ∧
    checkNoX19RawHalfwords k4_mlkem3_768_prod_c2.execHalfwords = true :=
  ⟨checkPqcCryptoImage_sound _ k4_mlkem3_768_prod_c2_cert,
   checkPqcNoX19Image_sound _ k4_mlkem3_768_prod_c2_no_x19_cert⟩

theorem imgTextBytes_size (img : BioCryptoImage) :
    (imgTextBytes img).size = 4 * ((img.textHalfwords.length + 1) / 2) := by
  simp [imgTextBytes, ByteArray.size, words32ToBytes_length, packHalfwordsToWords32_length]

theorem c1_textHalfwords_len : k4_mlkem3_768_prod_c1.textHalfwords.length = 1192 := by
  have h := c1_static_ok.1.2.2.2.2.1
  change k4_mlkem3_768_prod_c1.textHalfwords.length * 2 = 2384 at h
  omega

theorem c2_textHalfwords_len : k4_mlkem3_768_prod_c2.textHalfwords.length = 1220 := by
  have h := c2_static_ok.1.2.2.2.2.1
  change k4_mlkem3_768_prod_c2.textHalfwords.length * 2 = 2440 at h
  omega

theorem c1TextBytes_size : c1TextBytes.size = 2384 := by
  rw [c1TextBytes, imgTextBytes_size, c1_textHalfwords_len]

theorem c2TextBytes_size : c2TextBytes.size = 2440 := by
  rw [c2TextBytes, imgTextBytes_size, c2_textHalfwords_len]

theorem c1_rodata_consts_eq :
    k4_mlkem3_768_prod_c1.rodataWords.take 76 = mlkemConstsWords := rfl

theorem c2_rodata_consts_eq :
    k4_mlkem3_768_prod_c2.rodataWords.take 76 = mlkemConstsWords := by decide

theorem c1_rodata_len : k4_mlkem3_768_prod_c1.rodataWords.length = 84 := by
  have h := c1_static_ok.1.2.2.2.2.2.1
  change k4_mlkem3_768_prod_c1.rodataWords.length * 4 = 336 at h
  omega

theorem c2_rodata_len : k4_mlkem3_768_prod_c2.rodataWords.length = 84 := by
  have h := c2_static_ok.1.2.2.2.2.2.1
  change k4_mlkem3_768_prod_c2.rodataWords.length * 4 = 336 at h
  omega

theorem c1_imemWords_len : (imemWordsOfImage k4_mlkem3_768_prod_c1).length = 680 := by
  simp [imemWordsOfImage, packHalfwordsToWords32_length, c1_textHalfwords_len, c1_rodata_len]

theorem c2_imemWords_len : (imemWordsOfImage k4_mlkem3_768_prod_c2).length = 694 := by
  simp [imemWordsOfImage, packHalfwordsToWords32_length, c2_textHalfwords_len, c2_rodata_len]

/-! ## 2. `ImemMatchesImage` ↔ `bioCodeMatchesImage`, `.rodata` & `bioDecode` Bridges -/

theorem bioReadWord32_local_idx (cid : CoreId) (sh : BioSharedState) (idx : Nat)
    (hidx : idx < 1024) :
    bioReadWord32 cid sh (BitVec.ofNat 32 (4 * idx)) =
      (sh.imems.get cid).readWord (BitVec.ofNat 10 idx) := by
  have htop : ((BitVec.ofNat 32 (4 * idx) &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
  unfold bioReadWord32 routeAddr
  dsimp only
  rw [htop]
  apply congrArg (sh.imems.get cid).readWord
  have h1 : ((BitVec.ofNat 32 (4 * idx)) &&& ~~~3#32).toNat = 4 * idx := by wnf_omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h1]
  omega

theorem bioReadByte_local_idx (cid : CoreId) (sh : BioSharedState)
    (idx lane : Nat) (hidx : idx < 1024) (hlane : lane < 4) :
    bioReadByte cid sh (BitVec.ofNat 32 (4 * idx + lane)) =
      ((sh.imems.get cid).readWord (BitVec.ofNat 10 idx)).extractLsb' (8 * lane) 8 := by
  have hw : bioReadWord32 cid sh (BitVec.ofNat 32 (4 * idx + lane)) =
      (sh.imems.get cid).readWord (BitVec.ofNat 10 idx) := by
    rw [← bioReadWord32_local_idx cid sh idx hidx]
    unfold bioReadWord32 routeAddr
    rw [show BitVec.ofNat 32 (4 * idx + lane) &&& ~~~3#32 =
      BitVec.ofNat 32 (4 * idx) &&& ~~~3#32 by wnf_omega]
  have hl : ((BitVec.ofNat 32 (4 * idx + lane)).extractLsb' 0 2).toNat = lane := by wnf_omega
  unfold bioReadByte
  rw [hw, hl]
  have h4 : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;> rfl

theorem byteAt_words32Array (ws : List (BitVec 32)) (off : Nat) (ho : off < 4 * ws.length) :
    (byteAt (ByteArray.mk (words32ToBytes ws).toArray) off).toBitVec =
      (ws[off / 4]'(by omega)).extractLsb' (8 * (off % 4)) 8 := by
  have hBytesAt : ∀ (xs : List (BitVec 32)) (k : Nat) (hk : k < 4 * xs.length),
      (words32ToBytes xs)[k]'(by rw [words32ToBytes_length]; exact hk) =
        UInt8.ofBitVec ((xs[k / 4]'(by omega)).extractLsb' (8 * (k % 4)) 8) := by
    intro xs
    induction xs with
    | nil => intro _ hk; simp at hk
    | cons w rest ih =>
      intro k hk
      simp only [words32ToBytes, u32ToLEBytes, List.cons_append, List.nil_append]
      match k with
      | 0 | 1 | 2 | 3 => rfl
      | k' + 4 =>
        have hk' : k' < 4 * rest.length := by simp at hk; omega
        simpa [Nat.add_div_right _ (by decide : 0 < 4), Nat.add_mod_right] using ih k' hk'
  have hsz : off < (ByteArray.mk (words32ToBytes ws).toArray).size := by
    simp [ByteArray.size, words32ToBytes_length, ho]
  unfold byteAt
  rw [dite_eq_left hsz]
  change ((words32ToBytes ws).toArray[off]'(by
    rw [List.size_toArray, words32ToBytes_length]; exact ho)).toBitVec = _
  rw [List.getElem_toArray, hBytesAt ws off ho, UInt8.toBitVec_ofBitVec]

/-- Any `ImemMatchesImage` directly yields `bioCodeMatchesImage` for its `.text` bytes at `0#32`. -/
theorem imemMatchesImage_codeMatches {cid : CoreId} {sh : BioSharedState} {img : BioCryptoImage}
    (him : ImemMatchesImage (sh.imems.get cid) img)
    (hfit : (packHalfwordsToWords32 img.textHalfwords).length ≤ 1024) :
    bioCodeMatchesImage cid sh (imgTextBytes img) 0#32 := by
  have hsz : (imgTextBytes img).size = 4 * (packHalfwordsToWords32 img.textHalfwords).length := by
    simp [imgTextBytes, ByteArray.size, words32ToBytes_length]
  refine ⟨by rw [hsz]; simp only [BitVec.toNat_ofNat]; omega, fun off hoff => Or.inl (by
      rw [hsz] at hoff
      simp only [BitVec.zero_add, BitVec.toNat_ofNat]
      omega), fun off hoff => ?_⟩
  rw [hsz] at hoff
  have hidx : off / 4 < (packHalfwordsToWords32 img.textHalfwords).length := by omega
  have hlen : off / 4 < (imemWordsOfImage img).length := by
    unfold imemWordsOfImage; rw [List.length_append]; omega
  have hword : (sh.imems.get cid).readWord (BitVec.ofNat 10 (off / 4)) =
      (packHalfwordsToWords32 img.textHalfwords)[off / 4] := by
    rw [him (off / 4) hlen]
    unfold imemWordsOfImage
    exact List.getElem_append_left hidx
  have hoffEq : 0#32 + BitVec.ofNat 32 off = BitVec.ofNat 32 (4 * (off / 4) + off % 4) := by
    rw [BitVec.zero_add, show 4 * (off / 4) + off % 4 = off by omega]
  rw [hoffEq, bioReadByte_local_idx cid sh (off / 4) (off % 4) (by omega) (by omega), hword]
  exact (byteAt_words32Array _ off hoff).symm

/-- `ImemMatchesImage` directly yields `readBioWords` = `img.rodataWords` at `img.rodataBase`
and `bioMemAgrees` on the `.rodata` region `((words32ToBytes img.rodataWords).At roBase)`. -/
theorem imemMatchesImage_rodata_agrees {cid : CoreId} {sh : BioSharedState} {img : BioCryptoImage}
    (him : ImemMatchesImage (sh.imems.get cid) img)
    (hbase : img.rodataBase = 4 * (packHalfwordsToWords32 img.textHalfwords).length)
    (hfit : img.rodataBase + 4 * img.rodataWords.length ≤ 0x1000) :
    let roBase := BitVec.ofNat 32 img.rodataBase
    readBioWords cid sh roBase img.rodataWords.length = img.rodataWords ∧
    bioMemAgrees cid sh ((words32ToBytes img.rodataWords).At roBase) := by
  have hbaseLt : img.rodataBase < 2 ^ 32 := by omega
  have hal : (BitVec.ofNat 32 img.rodataBase).toNat % 4 = 0 := by
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbaseLt]; omega
  have hfit' : (BitVec.ofNat 32 img.rodataBase).toNat + 4 * img.rodataWords.length ≤ 0x1000 := by
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbaseLt]; exact hfit
  have hread : readBioWords cid sh (BitVec.ofNat 32 img.rodataBase) img.rodataWords.length =
      img.rodataWords := by
    rw [readBioWords_localRam_eq_readImemWords cid sh _ _ hal hfit']
    apply List.ext_getElem (by rw [readImemWords_length])
    intro i hi _
    rw [readImemWords_length] at hi
    rw [readImemWords_getElem _ _ hi]
    have hdiv : (BitVec.ofNat 32 img.rodataBase).toNat / 4 + i =
        (packHalfwordsToWords32 img.textHalfwords).length + i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbaseLt, hbase]; omega
    rw [hdiv, him ((packHalfwordsToWords32 img.textHalfwords).length + i)
      (by unfold imemWordsOfImage; rw [List.length_append]; omega)]
    unfold imemWordsOfImage
    rw [List.getElem_append_right (Nat.le_add_right ..)]
    simp
  refine ⟨hread, ?_⟩
  have hag := bioMemAgrees_of_readBioWords cid sh (BitVec.ofNat 32 img.rodataBase)
    img.rodataWords.length hal hfit'
  rwa [hread] at hag

/-- Preserving `ImemMatchesImage` across any `bioOffDmemPreserved` span whose `dmem` is disjoint
from `[0, 4 * (imemWordsOfImage img).length)`. -/
theorem imemMatchesImage_of_offDmemPreserved {cid : CoreId} {dmem : Mem 32}
    {sh₀ sh₁ : BioSharedState} {img : BioCryptoImage}
    (him₀ : ImemMatchesImage (sh₀.imems.get cid) img)
    (hfit : (imemWordsOfImage img).length ≤ 1024)
    (hdisj : ∀ a : BitVec 32, a ∈ dmem → 4 * (imemWordsOfImage img).length ≤ a.toNat)
    (hoff : bioOffDmemPreserved cid dmem sh₀ sh₁) :
    ImemMatchesImage (sh₁.imems.get cid) img := by
  intro i hi
  have hnw : ∀ k : Nat, k < 4 → (0#20 ++ BitVec.ofNat 10 i ++ 0#2) + BitVec.ofNat 32 k ∉ dmem :=
    fun k hk hm => by
      have hge := hdisj _ hm
      have hnat : ((0#20 ++ BitVec.ofNat 10 i ++ 0#2) + BitVec.ofNat 32 k).toNat = 4 * i + k := by
        wnf_omega
      omega
  rw [hoff.2.1 (BitVec.ofNat 10 i) hnw]
  exact him₀ i hi

/-! ## 3. Fast O(chunks) Halfword Lookup, `SubImageAt` Checker & `bioDecode` Bridge -/

/-- Flatten a `BioTextRegion` into `≤ 64`-halfword chunks for fast O(chunks) kernel evaluation. -/
def regionHwChunks : BioTextRegion → List (List (BitVec 16))
  | .exec cs => cs
  | .haltTrap n => [List.replicate n 0x0000#16]
  | .inlinePool ws => [(ws.map word32ToHalfwords).flatten]

/-- Chunked halfword list of `img` (all chunks `≤ 64` halfwords; avoids deep list recursion). -/
def imgHwChunks (img : BioCryptoImage) : List (List (BitVec 16)) :=
  (img.textRegions.map regionHwChunks).flatten

/-- Fast O(chunks) halfword lookup at halfword index `idx`. -/
def chunksGetHw : List (List (BitVec 16)) → Nat → BitVec 16
  | [], _ => 0#16
  | c :: cs, idx =>
    if h : idx < c.length then c[idx] else chunksGetHw cs (idx - c.length)

private theorem regionHwChunks_flatten (r : BioTextRegion) :
    (regionHwChunks r).flatten = r.toHalfwords := by
  cases r with
  | exec _ => rfl
  | haltTrap _ => simp [regionHwChunks, BioTextRegion.toHalfwords]
  | inlinePool _ => simp [regionHwChunks, BioTextRegion.toHalfwords]

theorem imgHwChunks_flatten (img : BioCryptoImage) :
    (imgHwChunks img).flatten = img.textHalfwords := by
  unfold imgHwChunks BioCryptoImage.textHalfwords regionsToHalfwords
  induction img.textRegions with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.flatten_cons, List.flatten_append, regionHwChunks_flatten, ih]

theorem chunksGetHw_eq_getElem (cs : List (List (BitVec 16))) (idx : Nat)
    (hi : idx < cs.flatten.length) :
    chunksGetHw cs idx = cs.flatten[idx] := by
  induction cs generalizing idx with
  | nil => simp at hi
  | cons c rest ih =>
    simp only [chunksGetHw, List.flatten_cons]
    by_cases h : idx < c.length
    · rw [dite_eq_left h, List.getElem_append_left h]
    · rw [dite_eq_right h, List.getElem_append_right (Nat.le_of_not_lt h)]
      exact ih (idx - c.length) (by simp only [List.flatten_cons, List.length_append] at hi; omega)

theorem packHalfwordsToWords32_getElem :
    ∀ (hs : List (BitVec 16)) (i : Nat) (h2 : 2 * i + 1 < hs.length),
      (packHalfwordsToWords32 hs)[i]'(by rw [packHalfwordsToWords32_length]; omega) =
        hs[2 * i + 1] ++ hs[2 * i]
  | [], _, h2 => absurd h2 (by simp)
  | [_], _, h2 => absurd h2 (by simp)
  | _ :: _ :: _, 0, _ => rfl
  | _ :: _ :: tail, k + 1, h2 => by
    simp only [packHalfwordsToWords32, List.getElem_cons_succ]
    have hk : 2 * k + 1 < tail.length := by simp at h2; omega
    simpa [Nat.mul_succ, Nat.add_assoc] using packHalfwordsToWords32_getElem tail k hk

/-- Byte at offset `off` in `imgTextBytes img` equals the low/high byte of `chunksGetHw`. -/
theorem byteAt_imgTextBytes_eq (img : BioCryptoImage) (off : Nat)
    (heven : img.textHalfwords.length % 2 = 0) (ho : off < 2 * img.textHalfwords.length) :
    byteAt (imgTextBytes img) off =
      UInt8.ofBitVec ((chunksGetHw (imgHwChunks img) (off / 2)).extractLsb' (8 * (off % 2)) 8) := by
  have hlenW :
      (packHalfwordsToWords32 img.textHalfwords).length = img.textHalfwords.length / 2 := by
    rw [packHalfwordsToWords32_length]; omega
  have ho4 : off < 4 * (packHalfwordsToWords32 img.textHalfwords).length := by omega
  apply UInt8.eq_of_toBitVec_eq
  rw [UInt8.toBitVec_ofBitVec, imgTextBytes, byteAt_words32Array _ off ho4]
  have hw := packHalfwordsToWords32_getElem img.textHalfwords (off / 4) (by omega)
  rw [hw]
  have hch : chunksGetHw (imgHwChunks img) (off / 2) =
      img.textHalfwords[off / 2]'(by omega) := by
    rw [chunksGetHw_eq_getElem _ _ (by rw [imgHwChunks_flatten]; omega)]
    simp only [imgHwChunks_flatten]
  rw [hch]
  have hmod : off % 4 = 0 ∨ off % 4 = 1 ∨ off % 4 = 2 ∨ off % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · have hi : img.textHalfwords[off / 2]'(by omega) =
        img.textHalfwords[2 * (off / 4)]'(by omega) := by congr 1; omega
    rw [hi, show off % 2 = 0 by omega, h]
    wnf_omega
  · have hi : img.textHalfwords[off / 2]'(by omega) =
        img.textHalfwords[2 * (off / 4)]'(by omega) := by congr 1; omega
    rw [hi, show off % 2 = 1 by omega, h]
    wnf_omega
  · have hi : img.textHalfwords[off / 2]'(by omega) =
        img.textHalfwords[2 * (off / 4) + 1]'(by omega) := by congr 1; omega
    rw [hi, show off % 2 = 0 by omega, h]
    wnf_omega
  · have hi : img.textHalfwords[off / 2]'(by omega) =
        img.textHalfwords[2 * (off / 4) + 1]'(by omega) := by congr 1; omega
    rw [hi, show off % 2 = 1 by omega, h]
    wnf_omega

/-- Fast O(chunks) slice extractor for a halfword-aligned sub-image `[lo, lo + len)` of `img`. -/
def extractHwBytes (cs : List (List (BitVec 16))) (hwStart nHws : Nat) : ByteArray :=
  ByteArray.mk <| ((List.range nHws).map fun k =>
    let hw := chunksGetHw cs (hwStart + k)
    [UInt8.ofBitVec (hw.extractLsb' 0 8), UInt8.ofBitVec (hw.extractLsb' 8 8)]).flatten.toArray

private theorem flatten_pairs_u8_len (xs : List (List UInt8))
    (h2 : ∀ x ∈ xs, x.length = 2) : xs.flatten.length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp [h2 a (.head _), ih (fun x hx => h2 x (.tail _ hx))]
    omega

private theorem flatten_pairs_u8_get (f : Nat → UInt8 × UInt8) (n i : Nat) (hi : i < 2 * n) :
    (((List.range n).map fun k => [(f k).1, (f k).2]).flatten)[i]'(by
      rw [flatten_pairs_u8_len _ (fun x hx => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl), List.length_map, List.length_range]
      exact hi) =
    if i % 2 = 0 then (f (i / 2)).1 else (f (i / 2)).2 := by
  induction n generalizing i with
  | zero => omega
  | succ m ih =>
    have hmap : ((List.range (m + 1)).map fun k => [(f k).1, (f k).2]).flatten =
        ((List.range m).map fun k => [(f k).1, (f k).2]).flatten ++ [(f m).1, (f m).2] := by
      rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton]
    have hlen : (((List.range m).map fun k => [(f k).1, (f k).2]).flatten).length = 2 * m := by
      rw [flatten_pairs_u8_len _ (fun x hx => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl), List.length_map, List.length_range]
    simp only [hmap]
    by_cases hlt : i < 2 * m
    · rw [List.getElem_append_left (by omega)]
      exact ih i hlt
    · rw [List.getElem_append_right (by omega)]
      rcases (by omega : i = 2 * m ∨ i = 2 * m + 1) with rfl | rfl
      · simp [hlen]
      · simp [hlen, show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega]

theorem extractHwBytes_size (cs : List (List (BitVec 16))) (hwStart nHws : Nat) :
    (extractHwBytes cs hwStart nHws).size = 2 * nHws := by
  unfold extractHwBytes
  simp only [ByteArray.size, List.size_toArray]
  rw [flatten_pairs_u8_len _ (fun x hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl),
    List.length_map, List.length_range]

theorem byteAt_extractHwBytes (cs : List (List (BitVec 16))) (hwStart nHws i : Nat)
    (hi : i < 2 * nHws) :
    byteAt (extractHwBytes cs hwStart nHws) i =
      UInt8.ofBitVec ((chunksGetHw cs (hwStart + i / 2)).extractLsb' (8 * (i % 2)) 8) := by
  have hsz : i < (extractHwBytes cs hwStart nHws).size := by rw [extractHwBytes_size]; exact hi
  have hlenF : (((List.range nHws).map fun k =>
      let hw := chunksGetHw cs (hwStart + k)
      [UInt8.ofBitVec (hw.extractLsb' 0 8), UInt8.ofBitVec (hw.extractLsb' 8 8)]).flatten).length =
      2 * nHws := by
    rw [flatten_pairs_u8_len _ (fun x hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl),
      List.length_map, List.length_range]
  unfold byteAt
  rw [dite_eq_left hsz]
  change (((List.range nHws).map fun k =>
    let hw := chunksGetHw cs (hwStart + k)
    [UInt8.ofBitVec (hw.extractLsb' 0 8),
      UInt8.ofBitVec (hw.extractLsb' 8 8)]).flatten.toArray)[i]'(
      by rw [List.size_toArray, hlenF]; exact hi) = _
  rw [List.getElem_toArray]
  have hg := flatten_pairs_u8_get (fun k =>
    let hw := chunksGetHw cs (hwStart + k)
    (UInt8.ofBitVec (hw.extractLsb' 0 8), UInt8.ofBitVec (hw.extractLsb' 8 8))) nHws i hi
  dsimp only at hg
  rw [hg]
  rcases (by omega : i % 2 = 0 ∨ i % 2 = 1) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- O(chunks) decidable check that `nHws` consecutive halfwords of `img` starting at `hwStart`
equal `subr` (for instant `SubImageAt` proofs without flattening 1,200 halfwords!). -/
def checkChunksMatchSubr (cs : List (List (BitVec 16))) (hwStart : Nat) (subr : ByteArray) :
    Nat → Bool
  | 0 => true
  | k + 1 =>
    let hw := chunksGetHw cs (hwStart + k)
    (UInt8.ofBitVec (hw.extractLsb' 0 8) == byteAt subr (2 * k)) &&
    (UInt8.ofBitVec (hw.extractLsb' 8 8) == byteAt subr (2 * k + 1)) &&
    checkChunksMatchSubr cs hwStart subr k

private theorem checkChunksMatchSubr_sound {cs : List (List (BitVec 16))} {hwStart : Nat}
    {subr : ByteArray} :
    ∀ {n i : Nat}, i < 2 * n → checkChunksMatchSubr cs hwStart subr n = true →
      UInt8.ofBitVec ((chunksGetHw cs (hwStart + i / 2)).extractLsb' (8 * (i % 2)) 8) =
        byteAt subr i
  | 0, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi, hchk => by
    unfold checkChunksMatchSubr at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    by_cases hlt : i < 2 * n
    · exact checkChunksMatchSubr_sound hlt hchk.2
    · rcases (by omega : i = 2 * n ∨ i = 2 * n + 1) with rfl | rfl
      · simpa using hchk.1.1
      · simpa [show (2 * n + 1) / 2 = n by omega, show (2 * n + 1) % 2 = 1 by omega] using
          hchk.1.2

/-- Instant O(chunks) `SubImageAt` certificate for ANY halfword-aligned sub-image of `img`. -/
theorem subImageAt_of_chunks {img : BioCryptoImage} {subr : ByteArray} {subrBase : BitVec 32}
    (heven : img.textHalfwords.length % 2 = 0)
    (hfit : 2 * img.textHalfwords.length ≤ 2 ^ 32)
    (hbaEven : subrBase.toNat % 2 = 0)
    (hszEven : subr.size % 2 = 0)
    (hhi : subrBase.toNat + subr.size ≤ 2 * img.textHalfwords.length)
    (hchk : checkChunksMatchSubr (imgHwChunks img) (subrBase.toNat / 2) subr (subr.size / 2) =
      true) :
    SubImageAt (imgTextBytes img) subr 0#32 subrBase := by
  have hImgSz : (imgTextBytes img).size = 2 * img.textHalfwords.length := by
    rw [imgTextBytes_size]; omega
  refine ⟨by rw [hImgSz]; simp; omega, Nat.zero_le _, by rw [hImgSz]; simp; omega, fun i hi => ?_⟩
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.sub_zero]
  rw [byteAt_imgTextBytes_eq img (subrBase.toNat + i) heven (by omega)]
  have hdiv : (subrBase.toNat + i) / 2 = subrBase.toNat / 2 + i / 2 := by omega
  have hmod : (subrBase.toNat + i) % 2 = i % 2 := by omega
  rw [hdiv, hmod]
  exact checkChunksMatchSubr_sound (by omega) hchk

/-- Direct O(chunks) `bioFetchHalf` + `bioFetchWord32` + `bioDecode` evaluation from
`ImemMatchesImage`, avoiding flattening the full image. -/
theorem imemMatchesImage_fetch_at {cid : CoreId} {sh : BioSharedState} {img : BioCryptoImage}
    (him : ImemMatchesImage (sh.imems.get cid) img)
    (heven : img.textHalfwords.length % 2 = 0)
    (hfit : (packHalfwordsToWords32 img.textHalfwords).length ≤ 1024)
    (pc : Nat) (hpcEven : pc % 2 = 0) (hlt : pc + 4 ≤ 2 * img.textHalfwords.length) :
    let lo := chunksGetHw (imgHwChunks img) (pc / 2)
    let hi := chunksGetHw (imgHwChunks img) (pc / 2 + 1)
    bioFetchHalf cid sh (BitVec.ofNat 32 pc) = lo ∧
    bioFetchWord32 cid sh (BitVec.ofNat 32 pc) = hi ++ lo := by
  have hcode := imemMatchesImage_codeMatches him hfit
  have hImgSz : (imgTextBytes img).size = 2 * img.textHalfwords.length := by
    rw [imgTextBytes_size]; omega
  have hByte : ∀ k < 4, bioReadByte cid sh (BitVec.ofNat 32 (pc + k)) =
      (byteAt (imgTextBytes img) (pc + k)).toBitVec := fun k hk => by
    have ha : BitVec.ofNat 32 (pc + k) = 0#32 + BitVec.ofNat 32 (pc + k) := by simp
    rw [ha]
    exact hcode.2.2 (pc + k) (by rw [hImgSz]; omega)
  have hHalf : ∀ p : Nat, p % 2 = 0 → p + 2 ≤ 2 * img.textHalfwords.length →
      bioReadHalf cid sh (BitVec.ofNat 32 p) = chunksGetHw (imgHwChunks img) (p / 2) := by
    intro p hp2 hplt
    have hlt2 : p < 2 ^ 32 := by
      have : img.textHalfwords.length ≤ 2048 := by
        rw [packHalfwordsToWords32_length] at hfit; omega
      omega
    have hev : (BitVec.ofNat 32 p).getLsbD 0 = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2, Nat.testBit_zero,
        decide_eq_false_iff_not]; omega
    have hw : bioReadWord32 cid sh (BitVec.ofNat 32 p + 1#32) =
        bioReadWord32 cid sh (BitVec.ofNat 32 p) := by
      unfold bioReadWord32 routeAddr
      rw [show (BitVec.ofNat 32 p + 1#32) &&& ~~~3#32 = BitVec.ofNat 32 p &&& ~~~3#32 by
        have hp4 : (BitVec.ofNat 32 p).toNat % 2 = 0 := by
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2, hp2]
        wnf_omega]
    have hEqBytes : bioReadHalf cid sh (BitVec.ofNat 32 p) =
        bioReadByte cid sh (BitVec.ofNat 32 (p + 1)) ++
          bioReadByte cid sh (BitVec.ofNat 32 p) := by
      have h1 : BitVec.ofNat 32 p + 1#32 = BitVec.ofNat 32 (p + 1) := by
        apply BitVec.eq_of_toNat_eq; simp
      have hRead : ∀ a : BitVec 32, a.getLsbD 0 = false →
          bioReadHalf cid sh a = bioReadByte cid sh (a + 1#32) ++ bioReadByte cid sh a := by
        intro a ha
        have hwa : bioReadWord32 cid sh (a + 1#32) = bioReadWord32 cid sh a := by
          unfold bioReadWord32 routeAddr
          rw [show (a + 1#32) &&& ~~~3#32 = a &&& ~~~3#32 by wnf_bv]
        have hmod0 : a.toNat % 2 = 0 := by
          simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at ha; omega
        have hbit1 : a.getLsbD 1 = decide ((a.toNat / 2) % 2 = 1) := by
          simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
        have hl0 : (a.extractLsb' 0 2).toNat = if a.getLsbD 1 then 2 else 0 := by
          rw [hbit1, show (a.extractLsb' 0 2).toNat = a.toNat % 4 by simp [BitVec.extractLsb']]
          by_cases h1b : (a.toNat / 2) % 2 = 1 <;> simp [h1b] <;> omega
        have hl1 : ((a + 1#32).extractLsb' 0 2).toNat = if a.getLsbD 1 then 3 else 1 := by
          rw [hbit1]
          have haLt := a.isLt
          have hex : ((a + 1#32).extractLsb' 0 2).toNat = (a.toNat + 1) % 4 := by
            simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add,
              Nat.shiftRight_zero]
            omega
          rw [hex]
          by_cases h1b : (a.toNat / 2) % 2 = 1 <;> simp [h1b] <;> omega
        unfold bioReadHalf bioReadByte
        rw [hwa, hl0, hl1]
        cases a.getLsbD 1 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; wnf_omega)
      rw [← h1]
      exact hRead (BitVec.ofNat 32 p) hev
    rw [hEqBytes]
    have ha0 : BitVec.ofNat 32 p = 0#32 + BitVec.ofNat 32 p := by simp
    have ha1 : BitVec.ofNat 32 (p + 1) = 0#32 + BitVec.ofNat 32 (p + 1) := by simp
    rw [ha0, ha1, hcode.2.2 p (by rw [hImgSz]; omega), hcode.2.2 (p + 1) (by rw [hImgSz]; omega),
      byteAt_imgTextBytes_eq img p heven (by omega),
      byteAt_imgTextBytes_eq img (p + 1) heven (by omega),
      show (p + 1) / 2 = p / 2 by omega, show (p + 1) % 2 = 1 by omega, show p % 2 = 0 by omega]
    generalize chunksGetHw (imgHwChunks img) (p / 2) = v
    wnf_omega
  have h2 : BitVec.ofNat 32 pc + 2#32 = BitVec.ofNat 32 (pc + 2) := by
    apply BitVec.eq_of_toNat_eq; simp
  refine ⟨hHalf pc hpcEven (by omega), ?_⟩
  unfold bioFetchWord32
  rw [h2, hHalf pc hpcEven (by omega), hHalf (pc + 2) (by omega) (by omega),
    show (pc + 2) / 2 = pc / 2 + 1 by omega]

/-! ## 4. Relocatable `byteStepCT` Stepping (`pcAt`, `fetchDecode_rel`, `straightLineBlock_rel`) -/

/-- Relocated 64-bit Kraken PC corresponding to byte offset `off` from `base`. -/
def pcAt (base : BitVec 32) (off : Nat) : Int64 :=
  Int64.ofBitVec ((base + BitVec.ofNat 32 off).zeroExtend 64)

theorem pcAt_toNat {base : BitVec 32} {off : Nat} (hfit : base.toNat + off < 2 ^ 32) :
    (pcAt base off).toUInt64.toNat = base.toNat + off := by
  have h1 : (pcAt base off).toUInt64.toNat = (base + BitVec.ofNat 32 off).toNat := by
    unfold pcAt; wnf_omega
  rw [h1, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem pcAt_setWidth32 (base : BitVec 32) (off : Nat) :
    (pcAt base off).toBitVec.setWidth 32 = base + BitVec.ofNat 32 off := by
  unfold pcAt; wnf_omega

theorem pcAt_add (base : BitVec 32) (off sz : Nat) :
    Int64.ofBitVec ((((pcAt base off).toBitVec.setWidth 32) +
      BitVec.ofNat 32 sz).zeroExtend 64) = pcAt base (off + sz) := by
  rw [pcAt_setWidth32, pcAt, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem pcAt_zero (base : BitVec 32) :
    pcAt base 0 = Int64.ofBitVec (base.zeroExtend 64) := by
  simp [pcAt]

/-- Relocatable fetch/decode transfer: a concrete `fetchDecode` check on `(subr, 0#32)` at `off`
transfers verbatim to ANY even relocation address `base` with `base.toNat + subr.size ≤ 2^32`. -/
theorem fetchDecode_rel {subr : ByteArray} {base : BitVec 32} {off sz : Nat} {ins : Instr}
    (hal : base.toNat % 2 = 0) (hfit : base.toNat + subr.size ≤ 2 ^ 32) (hoff : off < subr.size)
    (hdec : fetchDecode Config.rv32imc subr 0#32 (Int64.ofNat off) = some (sz, ins)) :
    fetchDecode Config.rv32imc subr base (pcAt base off) = some (sz, ins) := by
  have hlt64 : off < 2 ^ 64 := by omega
  have h0Nat : (Int64.ofNat off).toUInt64.toNat = off := by
    simp [Int64.ofNat, UInt64.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  have hin0 : pcInImage 0#32 subr.size (Int64.ofNat off) :=
    ⟨by simp; omega, by rw [h0Nat]; simp, by rw [h0Nat]; simp [hoff]⟩
  have hpcNat : (pcAt base off).toUInt64.toNat = base.toNat + off := pcAt_toNat (by omega)
  have hinB : pcInImage base subr.size (pcAt base off) :=
    ⟨hfit, by rw [hpcNat]; omega, by rw [hpcNat]; omega⟩
  unfold fetchDecode at hdec ⊢
  rw [ite_eq_left hin0, h0Nat] at hdec
  rw [ite_eq_left hinB, hpcNat]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.sub_zero] at hdec
  simp only [Nat.add_sub_cancel_left]
  have halEq : Config.rv32imc.ialign = 2 := rfl
  have hev : ((base.toNat + off) % 2 = 0) ↔ (off % 2 = 0) := by omega
  simp only [halEq, hev] at hdec ⊢
  exact hdec

private theorem fetchDecode_sz_bound {subr : ByteArray} {off sz : Nat} {ins : Instr}
    (hsz32 : subr.size ≤ 2 ^ 32) (hoff : off < subr.size)
    (hdec : fetchDecode Config.rv32imc subr 0#32 (Int64.ofNat off) = some (sz, ins)) :
    off + sz ≤ subr.size ∧ (sz = 2 ∨ sz = 4) := by
  have h0Nat : (Int64.ofNat off).toUInt64.toNat = off := by
    simp [Int64.ofNat, UInt64.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
  unfold fetchDecode at hdec
  simp only [h0Nat, BitVec.toNat_ofNat, Nat.zero_mod, Nat.sub_zero] at hdec
  split at hdec
  · split at hdec
    · split at hdec
      · rename_i h2
        split at hdec
        · split at hdec
          · rename_i h4
            dsimp only [Config.rv32imc, Config.hasExt32] at hdec
            cases h : decode32 .RV32 (readU32LE subr off) with
            | none => rw [h] at hdec; cases hdec
            | some _ => rw [h] at hdec; cases hdec; exact ⟨h4, Or.inr rfl⟩
          · cases hdec
        · cases h : decode16 .RV32 (readU16LE subr off) with
          | none => simp [h] at hdec
          | some _ => simp [h] at hdec; cases hdec.1; exact ⟨h2, Or.inl rfl⟩
      · cases hdec
    · cases hdec
  · cases hdec

/-- Relocatable straight-line symbolic block stepping: verify all fetches ONCE on `(subr, 0#32)`
via `by decide`, then step the entire block at ANY even relocation base `base`. -/
theorem straightLineBlock_rel {prof : CtProfile} {subr : ByteArray} {base : BitVec 32}
    {off : Nat} {d : MachineData 32} {tr : LeakTrace 32} {block : List (Nat × Instr)}
    {Q : MachineStateCT 32 → Prop}
    (hal : base.toNat % 2 = 0) (hfit : base.toNat + subr.size < 2 ^ 32)
    (hoff : block ≠ [] → off < subr.size)
    (hchk : checkStraightLineBlock Config.rv32imc subr 0#32 (Int64.ofNat off) block = true)
    (hexec : execStraightLineCT Config.rv32imc prof ⟨⟨d, pcAt base off⟩, tr⟩ block Q) :
    Eventually (byteStepCT Config.rv32imc prof subr base) Q ⟨⟨d, pcAt base off⟩, tr⟩ := by
  induction block generalizing off d tr with
  | nil => exact .done _ hexec
  | cons hd rest ih =>
    rcases hd with ⟨sz, ins⟩
    have hoff' : off < subr.size := hoff (by simp)
    simp only [checkStraightLineBlock, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hfd := fetchDecode_rel hal (by omega) hoff' hchk.1
    have ⟨hszLe, _⟩ := fetchDecode_sz_bound (by omega) hoff' hchk.1
    refine byteStepCT_fetch_step hfd ?_
    refine effects_all_mono (fun st₁ ⟨hpc, hrest⟩ => ?_) _ hexec
    rcases st₁ with ⟨⟨d₁, pc₁⟩, tr₁⟩
    dsimp only at hpc hrest
    rw [pcAt_add] at hpc
    subst hpc
    have hnxt : Int64.ofBitVec (((Int64.ofNat off).toBitVec.setWidth 32 +
        BitVec.ofNat 32 sz).zeroExtend 64) = Int64.ofNat (off + sz) := by
      have h1 : (Int64.ofNat off).toBitVec.setWidth 32 = BitVec.ofNat 32 off := by
        apply BitVec.eq_of_toNat_eq
        simp
      rw [h1, ← BitVec.ofNat_add]
      apply Int64.toBitVec_inj.mp
      apply BitVec.eq_of_toNat_eq
      simp only [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat]
      have h2 : (Int64.ofNat (off + sz)).toBitVec.toNat = (off + sz) % 2 ^ 64 :=
        UInt64.toNat_ofNat
      rw [h2]
      have hlt32 : off + sz < 2 ^ 32 := by omega
      have hlt64 : off + sz < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hlt32, Nat.mod_eq_of_lt hlt64]
    rw [hnxt] at hchk
    refine ih (fun hne => ?_) hchk.2 hrest
    cases rest with
    | nil => exact absurd rfl hne
    | cons hd2 _ =>
      rcases hd2 with ⟨sz2, ins2⟩
      simp only [checkStraightLineBlock, Bool.and_eq_true, decide_eq_true_eq] at hchk
      have h0Nat : (Int64.ofNat (off + sz)).toUInt64.toNat = off + sz := by
        simp [Int64.ofNat, UInt64.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off + sz < 2 ^ 64)]
      have h2 := hchk.2.1
      unfold fetchDecode at h2
      split at h2
      · rename_i hin2
        have hlt2 := hin2.2.2
        rw [h0Nat] at hlt2
        simpa using hlt2
      · cases h2

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
