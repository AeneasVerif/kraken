/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.ImageDataP256
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.StaticCertsMulti
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256Math
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.ByteCtStep
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import Kraken.RISCV.Regs
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Flagship 3-Core P-256 ECDSA Core 0 Base Infrastructure (`P256.Ecdsa3Bio.Core0Base`)

Core 0 (`p256_3core_c0`, `2624 B` `.text` + `1160 B` `.rodata`, `300 B` peak stack, `0` BLEP-001
errata) shared verification base directly over `BioKrakenKit v2` (`KrakenKit.ByteCtStep`,
`KrakenKit.SeqCore`, `Kraken.RISCV.CTByteSem` `CtProfile.bao1x`, `Kraken.SeparationMem`):
1. O(N) halfword-stream fetch/decode (`c0TextHws`, `c0TextBytes`, `C0ImemLoaded`,
   `checkPureBlockHws`, `checkStraightLineBlock_of_hws`).
2. Unified `CTByteSem` (`CtProfile.bao1x`) → `CoreIoExec` pure-PC lifter
   (`coreIoExec_of_c0_pure_ev`, `coreIoExec_of_pureBlock`).
3. Compact 1-step `CoreIoExec` rules for all Core 0 BIO FIFO/event/clock instructions
   (`ADD` push/pop/evSet/evClr/setEvMask/evWait/clkRead, `SW` FIFO pop, `LW` FIFO push).
-/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.LimbGrind
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. `p256_3core_c0` Image Layout, O(N) Halfword Fetch & `SeparationMem` Word Cells -/

/-- Exact `.text` 16-bit halfword stream of `p256_3core_c0` (`1312` halfwords, `[0, 0xa40)`). -/
def c0TextHws : List (BitVec 16) := p256_3core_c0.textHalfwords

/-- Exact `.text` 32-bit word stream of `p256_3core_c0` (`656` words, `[0, 0xa40)`). -/
def c0TextWords : List (BitVec 32) := bioHalfwordsToWords c0TextHws

/-- Exact `.rodata` 32-bit word stream (`290` words, `[0xa40, 0xec8)`). -/
def c0RodataWords : List (BitVec 32) := p256_3core_c0.rodataWords

/-- Complete linked 32-bit word stream (`656 + 290 = 946` words, `[0, 0xec8)`). -/
def c0ImageWords : List (BitVec 32) := c0TextWords ++ c0RodataWords

/-- Linear `O(N)` conversion of 16-bit halfwords to little-endian `List UInt8`
(zero `Array.push`). -/
def hwsToByteList : List (BitVec 16) → List UInt8
  | [] => []
  | h :: rest =>
    UInt8.ofBitVec (h.extractLsb' 0 8) :: UInt8.ofBitVec (h.extractLsb' 8 8) :: hwsToByteList rest

/-- Linear `O(N)` conversion of 16-bit halfwords to `ByteArray`
(abstract for zero `whnf` unfolding). -/
def hwsToByteArray (hws : List (BitVec 16)) : ByteArray :=
  ByteArray.mk (hwsToByteList hws).toArray

/-- Exact `.text` byte image of `p256_3core_c0` (`0x0000..0x0a40`, `2624` bytes). -/
def c0TextBytes : ByteArray := hwsToByteArray c0TextHws

/-- Core 0 local IMEM has the complete linked `p256_3core_c0` image (`[0x0000, 0x0ec8)`) loaded. -/
def C0ImemLoaded (im : Imem) : Prop :=
  ∀ i (hi : i < c0ImageWords.length),
    im.readWord (BitVec.ofNat 10 i) = c0ImageWords[i]

theorem c0TextHws_length : c0TextHws.length = 1312 := by decide +kernel
theorem c0TextWords_length : c0TextWords.length = 656 := by decide +kernel
theorem c0RodataWords_length : c0RodataWords.length = 290 := by decide +kernel

theorem c0ImageWords_length : c0ImageWords.length = 946 := by
  simp only [c0ImageWords, List.length_append, c0TextWords_length, c0RodataWords_length]

theorem hwsToByteList_length (hws : List (BitVec 16)) :
    (hwsToByteList hws).length = 2 * hws.length := by
  induction hws with
  | nil => rfl
  | cons _ _ ih => simp only [hwsToByteList, List.length_cons, ih]; omega

theorem hwsToByteArray_size (hws : List (BitVec 16)) :
    (hwsToByteArray hws).size = 2 * hws.length := by
  simp only [hwsToByteArray, ByteArray.size, List.size_toArray, hwsToByteList_length]

theorem c0TextBytes_size : c0TextBytes.size = 0xa40 := by
  rw [c0TextBytes, hwsToByteArray_size, c0TextHws_length]

theorem hwsToByteList_getElem (hws : List (BitVec 16)) (off : Nat)
    (hoff : off < 2 * hws.length) :
    ((hwsToByteList hws)[off]'(by rw [hwsToByteList_length]; exact hoff)).toBitVec =
      (hws[off / 2]'(by omega)).extractLsb' (8 * (off % 2)) 8 := by
  induction hws generalizing off with
  | nil => simp at hoff
  | cons h rest ih =>
    simp only [hwsToByteList]
    match off with
    | 0 | 1 => rfl
    | off' + 2 =>
      have ho' : off' < 2 * rest.length := by simp at hoff; omega
      simpa [Nat.add_div_right _ (by decide : 0 < 2), Nat.add_mod_right] using ih off' ho'

theorem byteAt_hwsToByteArray (hws : List (BitVec 16)) (off : Nat)
    (hoff : off < 2 * hws.length) :
    (byteAt (hwsToByteArray hws) off).toBitVec =
      (hws[off / 2]'(by omega)).extractLsb' (8 * (off % 2)) 8 := by
  have hlt : off < (hwsToByteArray hws).size := (hwsToByteArray_size hws).symm ▸ hoff
  unfold byteAt
  rw [dite_eq_left hlt]
  exact hwsToByteList_getElem hws off hoff

theorem readU16LE_hwsToByteArray (hws : List (BitVec 16)) {i : Nat} (hi : i < hws.length) :
    readU16LE (hwsToByteArray hws) (2 * i) = hws[i] := by
  have h0 : (byteAt (hwsToByteArray hws) (2 * i)).toBitVec = (hws[i]).extractLsb' 0 8 := by
    simpa using byteAt_hwsToByteArray hws (2 * i) (by omega)
  have h1 : (byteAt (hwsToByteArray hws) (2 * i + 1)).toBitVec = (hws[i]).extractLsb' 8 8 := by
    have := byteAt_hwsToByteArray hws (2 * i + 1) (by omega)
    have hd : (2 * i + 1) / 2 = i := by omega
    have hm : (2 * i + 1) % 2 = 1 := by omega
    simpa [hd, hm] using this
  unfold readU16LE
  rw [h0, h1]
  generalize hws[i] = h
  wnf_bv

theorem readU32LE_hwsToByteArray (hws : List (BitVec 16)) {i : Nat} (hi : i + 1 < hws.length) :
    readU32LE (hwsToByteArray hws) (2 * i) = hws[i + 1] ++ hws[i] := by
  have hAt : ∀ k, (hk : k < 4) → (byteAt (hwsToByteArray hws) (2 * i + k)).toBitVec =
      (hws[i + k / 2]'(by omega)).extractLsb' (8 * (k % 2)) 8 := fun k hk => by
    have := byteAt_hwsToByteArray hws (2 * i + k) (by omega)
    have hdiv : (2 * i + k) / 2 = i + k / 2 := by omega
    have hmod : (2 * i + k) % 2 = k % 2 := by omega
    simpa [hdiv, hmod] using this
  unfold readU32LE
  rw [hAt 3 (by decide), hAt 2 (by decide), hAt 1 (by decide),
    show 2 * i = 2 * i + 0 from rfl, hAt 0 (by decide)]
  generalize hws[i] = lo
  generalize hws[i + 1] = hi'
  wnf_bv

theorem readU16LE_c0TextBytes {i : Nat} (hi : i < c0TextHws.length) :
    readU16LE c0TextBytes (2 * i) = c0TextHws[i] :=
  readU16LE_hwsToByteArray c0TextHws hi

theorem readU32LE_c0TextBytes {i : Nat} (hi : i + 1 < c0TextHws.length) :
    readU32LE c0TextBytes (2 * i) = c0TextHws[i + 1] ++ c0TextHws[i] :=
  readU32LE_hwsToByteArray c0TextHws hi

theorem c0_readWord_eq {sh : BioSharedState} (hload : C0ImemLoaded (sh.imems.get 0))
    {idx : Nat} (hidx : idx < c0ImageWords.length) :
    bioReadWord32 0 sh (BitVec.ofNat 32 (4 * idx)) = c0ImageWords[idx] := by
  have hlen : c0ImageWords.length = 946 := c0ImageWords_length
  have htop : ((BitVec.ofNat 32 (4 * idx) &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
  unfold bioReadWord32 routeAddr
  dsimp only
  rw [htop]
  have hidx10 : (BitVec.ofNat 32 (4 * idx) &&& ~~~3#32).extractLsb' 2 10 = BitVec.ofNat 10 idx := by
    wnf_omega
  rw [hidx10]
  exact hload idx hidx

private theorem bioHalfwordsToWords_length : ∀ (hws : List (BitVec 16)),
    (bioHalfwordsToWords hws).length = (hws.length + 1) / 2
  | [] => rfl
  | [_] => by simp [bioHalfwordsToWords]
  | _ :: _ :: rest => by
    simp only [bioHalfwordsToWords, List.length_cons, bioHalfwordsToWords_length rest]
    omega

private theorem bioHalfwordsToWords_getElem : ∀ (hws : List (BitVec 16)) (w : Nat)
    (hw : 2 * w + 1 < hws.length),
    (bioHalfwordsToWords hws)[w]'(by rw [bioHalfwordsToWords_length]; omega) =
      hws[2 * w + 1] ++ hws[2 * w]
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | lo :: hi :: rest, 0, _ => rfl
  | _ :: _ :: rest, w + 1, h => by
    simpa [bioHalfwordsToWords, Nat.mul_succ] using
      bioHalfwordsToWords_getElem rest w (by simp at h; omega)

/-- `C0ImemLoaded` implies `bioCodeMatchesImage 0 sh c0TextBytes 0#32`. -/
theorem c0ImemLoaded_codeMatches {sh : BioSharedState} (hload : C0ImemLoaded (sh.imems.get 0)) :
    bioCodeMatchesImage 0 sh c0TextBytes 0#32 := by
  have hsz : c0TextBytes.size = 0xa40 := c0TextBytes_size
  have hlen : c0ImageWords.length = 946 := c0ImageWords_length
  have hhl : c0TextHws.length = 1312 := c0TextHws_length
  have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
  refine ⟨by omega, fun off hoff => Or.inl (by
    simp only [BitVec.zero_add, BitVec.toNat_ofNat]; omega), fun off hoff => ?_⟩
  have hoff' : off < 0xa40 := hsz ▸ hoff
  have hEqWord : bioReadWord32 0 sh (0#32 + BitVec.ofNat 32 off) =
      c0ImageWords[off / 4]'(by omega) := by
    rw [← c0_readWord_eq hload (by omega)]
    unfold bioReadWord32 routeAddr
    rw [show (0#32 + BitVec.ofNat 32 off) &&& ~~~3#32 =
      BitVec.ofNat 32 (4 * (off / 4)) &&& ~~~3#32 by wnf_omega]
  have hLane : ((0#32 + BitVec.ofNat 32 off).extractLsb' 0 2).toNat = off % 4 := by wnf_omega
  have hImgAt : c0ImageWords[off / 4]'(by omega) = c0TextWords[off / 4]'(by
      rw [c0TextWords_length]; omega) := by
    unfold c0ImageWords
    exact List.getElem_append_left (by rw [c0TextWords_length]; omega)
  have hPair := bioHalfwordsToWords_getElem c0TextHws (off / 4) (by omega)
  have hAt : (byteAt c0TextBytes off).toBitVec =
      (c0TextHws[off / 2]'(by omega)).extractLsb' (8 * (off % 2)) 8 :=
    byteAt_hwsToByteArray c0TextHws off (by omega)
  unfold bioReadByte
  rw [hEqWord, hLane, hImgAt, show c0TextWords[off / 4]'(by rw [c0TextWords_length]; omega) =
      c0TextHws[2 * (off / 4) + 1]'(by omega) ++ c0TextHws[2 * (off / 4)]'(by omega) from hPair,
    hAt]
  have h4 : off % 4 = 0 ∨ off % 4 = 1 ∨ off % 4 = 2 ∨ off % 4 = 3 := by omega
  rcases h4 with h | h | h | h <;>
    (have hd : off / 2 = 2 * (off / 4) + (off % 4) / 2 := by omega
     have hm : off % 2 = (off % 4) % 2 := by omega
     simp only [h, hm, hd]
     generalize c0TextHws[2 * (off / 4)]'(by omega) = lo
     generalize c0TextHws[2 * (off / 4) + 1]'(by omega) = hi
     wnf_bv)

/-- Alignment helpers without `ToExpr` (safe under `--strict-std3`). -/
theorem isAligned_w32_of_mod4 {a : BitVec 32} (h : a.toNat % 4 = 0) :
    isAligned .W32 a = true := by
  unfold isAligned; simp only [beq_iff_eq]; wnf_omega

theorem isAligned_w16_of_mod2 {a : BitVec 32} (h : a.toNat % 2 = 0) :
    isAligned .W16 a = true := by
  unfold isAligned; simp only [Bool.not_eq_true']; wnf_omega

theorem isAligned_w32_add_const {a : BitVec 32} {k : Nat} (ha : a.toNat % 4 = 0)
    (hk : k % 4 = 0) : isAligned .W32 (a + BitVec.ofNat 32 k) = true := by
  apply isAligned_w32_of_mod4
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem u32ToLEBytes_eq_toBytes (w : BitVec 32) :
    u32ToLEBytes w = (UInt32.ofBitVec w).toBytes := by
  have hrec := Int.toBytes_ofBytes_all (u32ToLEBytes w)
  have hlen : (u32ToLEBytes w).length = 4 := rfl
  rw [hlen] at hrec
  have hof : Int.ofBytes (u32ToLEBytes w) = (w.toNat : Int) := by
    have h0 : (w.extractLsb' 0 8).toNat = w.toNat % 256 := by
      simp [BitVec.extractLsb']
    have h1 : (w.extractLsb' 8 8).toNat = (w.toNat / 256) % 256 := by
      simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    have h2 : (w.extractLsb' 16 8).toNat = (w.toNat / 65536) % 256 := by
      simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    have h3 : (w.extractLsb' 24 8).toNat = (w.toNat / 16777216) % 256 := by
      simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    have hlt := w.isLt
    simp only [u32ToLEBytes, Int.ofBytes, List.foldr_cons, List.foldr_nil, UInt8.toNat,
      h0, h1, h2, h3]
    omega
  have htake : ((UInt32.ofBitVec w).toBitVec.toInt.take 32) = (w.toNat : Int) := by
    unfold Int.take
    rw [UInt32.toBitVec_ofBitVec, BitVec.toInt_eq_toNat_bmod]
    have hb : (w.toNat : Int).bmod (2 ^ 32) % (2 : Int) ^ 32 =
        (w.toNat : Int) % (2 : Int) ^ 32 := by
      rw [Int.bmod_def]; split <;> simp
    rw [hb, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast w.isLt)]
  unfold UInt32.toBytes
  rw [← Int.toBytes_emod, show 8 * 4 = 32 from rfl, htake, ← hof]
  exact hrec.symm

/-- Separation-memory split of a contiguous 32-bit word list into head cell + tail cells. -/
theorem words32At_cons (w : BitVec 32) (ws : List (BitVec 32)) (a : BitVec 32)
    (hfit : 4 + 4 * ws.length ≤ 2 ^ 32) :
    Eq ((words32ToBytes (w :: ws)).At a) =
      Eq ((UInt32.ofBitVec w).At a) ⋆ Eq ((words32ToBytes ws).At (a + 4#32)) := by
  have hcons : words32ToBytes (w :: ws) = (UInt32.ofBitVec w).toBytes ++ words32ToBytes ws := by
    rw [words32ToBytes, u32ToLEBytes_eq_toBytes]
  unfold UInt32.At
  rw [hcons, Mem.At_append_sep _ _ a
      (by rw [UInt32.toBytes_length, words32ToBytes_length]; exact hfit),
    UInt32.toBytes_length]

/-- Separation-memory split of concatenated 32-bit word lists. -/
theorem words32At_append (xs ys : List (BitVec 32)) (a : BitVec 32)
    (hfit : 4 * xs.length + 4 * ys.length ≤ 2 ^ 32) :
    Eq ((words32ToBytes (xs ++ ys)).At a) =
      Eq ((words32ToBytes xs).At a) ⋆
        Eq ((words32ToBytes ys).At (a + BitVec.ofNat 32 (4 * xs.length))) := by
  have happ : words32ToBytes (xs ++ ys) = words32ToBytes xs ++ words32ToBytes ys := by
    clear hfit
    induction xs with
    | nil => rfl
    | cons x rest ih => simp only [List.cons_append, words32ToBytes, ih, List.append_assoc]
  rw [happ, Mem.At_append_sep _ _ a
      (by rw [words32ToBytes_length, words32ToBytes_length]; exact hfit),
    words32ToBytes_length]

/-! ## 2. O(N) Halfword Block Checker & Pure/BIO Stepping Bridges -/

/-- Fast O(N) checker for a straight-line sequence of pure RV32IMC + `{x26, x27}` instructions
directly on `c0TextHws.drop (pc / 2)` (zero `ByteArray` kernel reduction!). -/
def checkPureBlockHws : List (BitVec 16) → List (Nat × Instr) → Bool
  | _, [] => true
  | lo :: rest, (2, ins) :: bs =>
    !(lo.extractLsb' 0 2 == 3#2) &&
    decide (decode16 .RV32 lo = some ins) &&
    (match bioDecode lo (0#16 ++ lo) with
     | some d => isPureRv32eScratchBioInstr d | none => false) &&
    checkPureBlockHws rest bs
  | lo :: hi :: rest, (4, ins) :: bs =>
    (lo.extractLsb' 0 2 == 3#2) &&
    decide (decode32 .RV32 (hi ++ lo) = some ins) &&
    (match bioDecode lo (hi ++ lo) with
     | some d => isPureRv32eScratchBioInstr d | none => false) &&
    checkPureBlockHws rest bs
  | _, _ => false

theorem fetchDecode_c0_16 {i : Nat} {ins : Instr} (hi : i < c0TextHws.length)
    (h16 : (c0TextHws[i].extractLsb' 0 2 == 3#2) = false)
    (hdec : decode16 .RV32 c0TextHws[i] = some ins) :
    fetchDecode Config.rv32imc c0TextBytes 0#32 (Int64.ofNat (2 * i)) = some (2, ins) := by
  have hhl : c0TextHws.length = 1312 := c0TextHws_length
  have hsz : c0TextBytes.size = 0xa40 := c0TextBytes_size
  have hnat : (Int64.ofNat (2 * i)).toUInt64.toNat = 2 * i := by
    change (BitVec.ofNat 64 (2 * i)).toNat = 2 * i
    simp only [BitVec.toNat_ofNat]; omega
  have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
  have hin : pcInImage 0#32 c0TextBytes.size (Int64.ofNat (2 * i)) :=
    ⟨by omega, by omega, by omega⟩
  unfold fetchDecode
  simp only [hin, ↓reduceIte, Config.rv32imc, Config.ialign,
    hnat, h0, Nat.sub_zero, show 2 * i % 2 = 0 by omega, show 2 * i + 2 ≤ c0TextBytes.size by omega,
    readU16LE_c0TextBytes hi, h16, Bool.false_eq_true, hdec]

theorem fetchDecode_c0_32 {i : Nat} {ins : Instr} (hi : i + 1 < c0TextHws.length)
    (h32 : (c0TextHws[i].extractLsb' 0 2 == 3#2) = true)
    (hdec : decode32 .RV32 (c0TextHws[i + 1] ++ c0TextHws[i]) = some ins) :
    fetchDecode Config.rv32imc c0TextBytes 0#32 (Int64.ofNat (2 * i)) = some (4, ins) := by
  have hhl : c0TextHws.length = 1312 := c0TextHws_length
  have hsz : c0TextBytes.size = 0xa40 := c0TextBytes_size
  have hnat : (Int64.ofNat (2 * i)).toUInt64.toNat = 2 * i := by
    change (BitVec.ofNat 64 (2 * i)).toNat = 2 * i
    simp only [BitVec.toNat_ofNat]; omega
  have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
  have hin : pcInImage 0#32 c0TextBytes.size (Int64.ofNat (2 * i)) :=
    ⟨by omega, by omega, by omega⟩
  unfold fetchDecode
  simp only [hin, ↓reduceIte, Config.rv32imc, Config.ialign, Config.hasExt32,
    hnat, h0, Nat.sub_zero, show 2 * i % 2 = 0 by omega, show 2 * i + 2 ≤ c0TextBytes.size by omega,
    show 2 * i + 4 ≤ c0TextBytes.size by omega,
    readU16LE_c0TextBytes (by omega : i < c0TextHws.length), h32,
    readU32LE_c0TextBytes hi, hdec]
  rfl

/-- `checkPureBlockHws` sound: proves `checkStraightLineBlock` on `c0TextBytes` in `O(1)`
kernel reduction time (no `ByteArray` evaluation!). -/
theorem checkStraightLineBlock_of_hws {i : Nat} {block : List (Nat × Instr)}
    (hi : i ≤ c0TextHws.length)
    (hchk : checkPureBlockHws (c0TextHws.drop i) block = true) :
    checkStraightLineBlock Config.rv32imc c0TextBytes 0#32 (Int64.ofNat (2 * i)) block = true := by
  induction block generalizing i with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨sz, ins⟩
    have hhl : c0TextHws.length = 1312 := c0TextHws_length
    cases hdrop : c0TextHws.drop i with
    | nil =>
      rw [hdrop] at hchk
      simp [checkPureBlockHws] at hchk
    | cons lo tl =>
      have hilt : i < c0TextHws.length := by
        have hlen := congrArg List.length hdrop
        simp only [List.length_drop, List.length_cons] at hlen
        omega
      have hloEq : lo = c0TextHws[i] := by
        have := List.drop_eq_getElem_cons hilt
        rw [this] at hdrop; exact (List.cons.inj hdrop).1.symm
      have htlEq : tl = c0TextHws.drop (i + 1) := by
        have := List.drop_eq_getElem_cons hilt
        rw [this] at hdrop; exact (List.cons.inj hdrop).2.symm
      rw [hdrop] at hchk
      match sz with
      | 2 =>
        simp only [checkPureBlockHws, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_true_eq] at hchk
        have hfd := fetchDecode_c0_16 hilt (hloEq ▸ hchk.1.1.1) (hloEq ▸ hchk.1.1.2)
        have hnext : Int64.ofBitVec
            ((((Int64.ofNat (2 * i)).toBitVec.setWidth 32) + BitVec.ofNat 32 2).zeroExtend 64) =
            Int64.ofNat (2 * (i + 1)) := by
          change Int64.ofBitVec _ = Int64.ofBitVec (BitVec.ofNat 64 (2 * (i + 1)))
          apply congrArg Int64.ofBitVec
          apply BitVec.eq_of_toNat_eq
          simp only [Int64.ofNat, Int64.toBitVec, BitVec.zeroExtend, BitVec.toNat_setWidth,
            BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        unfold checkStraightLineBlock
        simp only [Config.rv32imc, Config.bits, Xlen.bits, hfd, decide_true, Bool.true_and, hnext]
        exact ih (by omega) (htlEq ▸ hchk.2)
      | 4 =>
        cases htl : tl with
        | nil => rw [htl] at hchk; simp [checkPureBlockHws] at hchk
        | cons hiw tl2 =>
          have hi1lt : i + 1 < c0TextHws.length := by
            have hlen := congrArg List.length (htlEq.symm.trans htl)
            simp only [List.length_drop, List.length_cons] at hlen
            omega
          have hhiEq : hiw = c0TextHws[i + 1] := by
            have := List.drop_eq_getElem_cons hi1lt
            rw [← htlEq, htl] at this; exact (List.cons.inj this).1
          have htl2Eq : tl2 = c0TextHws.drop (i + 2) := by
            have := List.drop_eq_getElem_cons hi1lt
            rw [← htlEq, htl] at this; exact (List.cons.inj this).2
          rw [htl] at hchk
          simp only [checkPureBlockHws, Bool.and_eq_true, decide_eq_true_eq] at hchk
          have hfd := fetchDecode_c0_32 hi1lt (hloEq ▸ hchk.1.1.1) (hhiEq ▸ hloEq ▸ hchk.1.1.2)
          have hnext : Int64.ofBitVec
              ((((Int64.ofNat (2 * i)).toBitVec.setWidth 32) + BitVec.ofNat 32 4).zeroExtend 64) =
              Int64.ofNat (2 * (i + 2)) := by
            change Int64.ofBitVec _ = Int64.ofBitVec (BitVec.ofNat 64 (2 * (i + 2)))
            apply congrArg Int64.ofBitVec
            apply BitVec.eq_of_toNat_eq
            simp only [Int64.ofNat, Int64.toBitVec, BitVec.zeroExtend, BitVec.toNat_setWidth,
              BitVec.toNat_add, BitVec.toNat_ofNat]
            omega
          unfold checkStraightLineBlock
          simp only [Config.rv32imc, Config.bits, Xlen.bits, hfd, decide_true, Bool.true_and, hnext]
          exact ih (by omega) (htl2Eq ▸ hchk.2)
      | 0 | 1 | 3 | _ + 5 => simp [checkPureBlockHws] at hchk

/-- Direct `c0TextHws` single-instruction `bioDecode` at halfword index `i`. -/
def c0BioDecodeAt (i : Nat) : Option DecodedBioInstr :=
  match c0TextHws.drop i with
  | lo :: hi :: _ =>
    if lo.extractLsb' 0 2 == 3#2 then bioDecode lo (hi ++ lo) else bioDecode lo (0#16 ++ lo)
  | [lo] =>
    if lo.extractLsb' 0 2 == 3#2 then none else bioDecode lo (0#16 ++ lo)
  | [] => none

/-- True iff `d` has no GPIO register (`x21..x25`) on `raddr1`, `raddr2`, or `rd`. -/
def bioInstrNoGpio (d : DecodedBioInstr) : Bool :=
  decide (d.raddr1 ≠ .x21) && decide (d.raddr2 ≠ .x21) &&
  match d.rd with
  | none => true
  | some rd =>
    decide (rd ≠ .x21) && decide (rd ≠ .x22) && decide (rd ≠ .x23) &&
    decide (rd ≠ .x24) && decide (rd ≠ .x25)

/-- Check that a 1-instruction pure slice has either a safe high halfword (for 1-instruction
`BioImagePureRv32eScratch`) or is one of `{ADD, SLTU, ANDI, SW}` (handling the 8 `BAD4` PCs). -/
def isPureC0StepSafe (lo hi : BitVec 16) (is32 : Bool) : Bool :=
  if is32 then
    match bioDecode lo (hi ++ lo) with
    | some d =>
      isPureRv32eScratchBioInstr d && bioInstrNoGpio d &&
      ((if hi.extractLsb' 0 2 == 3#2 then true
        else if (decode16 .RV32 hi).isSome then
          match bioDecode hi (0#16 ++ hi) with
          | some d2 => isPureRv32eScratchBioInstr d2
          | none => false
        else true) ||
       match d.instr.op with
       | .ADD _ _ _ | .SLTU _ _ _ | .ANDI _ _ _ | .SW _ _ => true
       | _ => false)
    | none => false
  else
    match bioDecode lo (0#16 ++ lo) with
    | some d => isPureRv32eScratchBioInstr d && bioInstrNoGpio d
    | none => false

/-- Linear boundary walker checking that `target` is a pure instruction PC in `c0TextHws`. -/
def isPureC0Boundary : Nat → List (BitVec 16) → Nat → Bool
  | _, [], _ => false
  | cur, lo :: rest, target =>
    if cur == target then
      if lo.extractLsb' 0 2 == 3#2 then
        match rest with
        | hi :: _ => isPureC0StepSafe lo hi true
        | [] => false
      else
        isPureC0StepSafe lo 0#16 false
    else if target < cur then false
    else if lo.extractLsb' 0 2 == 3#2 then
      match rest with
      | _ :: rest2 => isPureC0Boundary (cur + 4) rest2 target
      | [] => false
    else
      isPureC0Boundary (cur + 2) rest target

/-- Pure instruction PC predicate in `p256_3core_c0`: even, `< 0xa40`, `isPureRv32eScratchBioInstr`,
`bioInstrNoGpio`, and either 1-instruction `BioImagePureRv32eScratch` or `{ADD, SLTU, ANDI, SW}`. -/
def C0PurePc (pc : BitVec 32) : Prop :=
  pc.toNat % 2 = 0 ∧ pc.toNat < 0xa40 ∧
  match c0TextHws.drop (pc.toNat / 2) with
  | lo :: hi :: _ => isPureC0StepSafe lo hi (lo.extractLsb' 0 2 == 3#2) = true
  | [lo] => (lo.extractLsb' 0 2 == 3#2) = false ∧ isPureC0StepSafe lo 0#16 false = true
  | [] => False

private theorem isPureC0Boundary_soundAux :
    ∀ (n : Nat) (i : Nat) (hws : List (BitVec 16)) (target : Nat),
      hws.length = n → hws = c0TextHws.drop i →
      isPureC0Boundary (2 * i) hws target = true →
      target % 2 = 0 ∧ target < 0xa40 ∧
      match c0TextHws.drop (target / 2) with
      | lo :: hi :: _ => isPureC0StepSafe lo hi (lo.extractLsb' 0 2 == 3#2) = true
      | [lo] => (lo.extractLsb' 0 2 == 3#2) = false ∧ isPureC0StepSafe lo 0#16 false = true
      | [] => False := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i hws target hlen hdrop h
    cases hws with
    | nil => simp [isPureC0Boundary] at h
    | cons lo rest =>
      have hhl : c0TextHws.length = 1312 := c0TextHws_length
      have hilt : i < c0TextHws.length := by
        have hl := congrArg List.length hdrop
        simp only [List.length_drop, List.length_cons] at hl
        omega
      unfold isPureC0Boundary at h
      by_cases heq : (2 * i == target) = true
      · simp only [heq, ↓reduceIte] at h
        have ht : target = 2 * i := (beq_iff_eq.mp heq).symm
        subst ht
        refine ⟨by omega, by omega, ?_⟩
        rw [show 2 * i / 2 = i by omega, ← hdrop]
        cases rest with
        | nil =>
          by_cases h32 : (lo.extractLsb' 0 2 == 3#2) = true
          · simp [h32] at h
          · simp only [h32, Bool.false_eq_true, ↓reduceIte] at h
            exact ⟨Bool.eq_false_iff.mpr h32, h⟩
        | cons hi tl =>
          by_cases h32 : (lo.extractLsb' 0 2 == 3#2) = true
          · simp only [h32, ↓reduceIte] at h ⊢; exact h
          · simp only [h32, Bool.false_eq_true, ↓reduceIte] at h ⊢
            simpa [isPureC0StepSafe, Bool.eq_false_iff.mpr h32] using h
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hlt : target < 2 * i
        · simp [hlt] at h
        · simp only [hlt, ↓reduceIte] at h
          have hrest : rest = c0TextHws.drop (i + 1) := by
            have := List.drop_eq_getElem_cons hilt
            rw [this] at hdrop; exact (List.cons.inj hdrop).2
          by_cases h32 : (lo.extractLsb' 0 2 == 3#2) = true
          · simp only [h32, ↓reduceIte] at h
            cases rest with
            | nil => cases h
            | cons _ rest2 =>
              have hi1lt : i + 1 < c0TextHws.length := by
                have hl := congrArg List.length hrest
                simp only [List.length_drop, List.length_cons] at hl
                omega
              have hrest2 : rest2 = c0TextHws.drop (i + 2) := by
                have := List.drop_eq_getElem_cons hi1lt
                rw [this] at hrest; exact (List.cons.inj hrest).2
              exact ih rest2.length (by simp at hlen; omega) (i + 2) rest2 target rfl hrest2
                (by simpa [Nat.mul_add] using h)
          · simp only [h32, Bool.false_eq_true, ↓reduceIte] at h
            exact ih rest.length (by simp at hlen; omega) (i + 1) rest target rfl hrest
              (by simpa [Nat.mul_add] using h)

theorem c0PurePc_of_check {pc : BitVec 32} (h : isPureC0Boundary 0 c0TextHws pc.toNat = true) :
    C0PurePc pc :=
  isPureC0Boundary_soundAux c0TextHws.length 0 c0TextHws pc.toNat rfl rfl h

theorem noGpioAccess_of_bioInstr {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hng : bioInstrNoGpio d = true) : NoGpioAccess cid c sh := by
  unfold NoGpioAccess
  simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdec]
  unfold bioInstrNoGpio at hng
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hng
  refine ⟨Or.inl ⟨hng.1.1, hng.1.2⟩, ?_⟩
  cases hrd : d.rd with
  | none => trivial
  | some rd =>
    rw [hrd] at hng
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hng
    exact ⟨hng.2.1.1.1.1, hng.2.1.1.1.2, hng.2.1.1.2, hng.2.1.2, hng.2.2⟩

private theorem fifoReg_props (fid : FifoId) :
    fifoReg fid ≠ .x0 ∧ (fifoReg fid == .x0) = false ∧ (fifoReg fid).toNat ≥ 16 := by
  rcases fid with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => exact ⟨(by intro h; cases h), rfl, by simp [fifoReg]; decide⟩

private def fifoMask (fid : FifoId) : BitVec 4 :=
  match fid.val with | 0 => 1#4 | 1 => 2#4 | 2 => 4#4 | _ => 8#4

private theorem fifoMaskOfReg_lt16 (r : Reg) (hr : r.toNat < 16) : fifoMaskOfReg r = 0#4 := by
  cases r <;> first | rfl | exact absurd hr (by decide)

private theorem fifoMaskOfReg_fifoReg (fid : FifoId) :
    fifoMaskOfReg (fifoReg fid) = fifoMask fid := by
  rcases fid with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem firstEmptyFifo_fifoMask (sh : BioSharedState) (fid : FifoId)
    (hr : (sh.fifos.get fid).readable = true) :
    firstEmptyFifo sh (fifoMask fid) = none := by
  rcases fid with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    rw [show fifoMask ⟨0, _⟩ = 1#4 from rfl]
    unfold firstEmptyFifo; simp [show (sh.fifos.get 0).readable = true from hr]
  | 1, _ =>
    rw [show fifoMask ⟨1, _⟩ = 2#4 from rfl]
    unfold firstEmptyFifo; simp [show (sh.fifos.get 1).readable = true from hr]
  | 2, _ =>
    rw [show fifoMask ⟨2, _⟩ = 4#4 from rfl]
    unfold firstEmptyFifo; simp [show (sh.fifos.get 2).readable = true from hr]
  | 3, _ =>
    rw [show fifoMask ⟨3, _⟩ = 8#4 from rfl]
    unfold firstEmptyFifo; simp [show (sh.fifos.get 3).readable = true from hr]

private theorem popMaskedFifos_fifoMask (sh : BioSharedState) (fid : FifoId) :
    popMaskedFifos sh (fifoMask fid) =
      { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 } := by
  rcases fid with ⟨n, hn⟩
  cases sh with | mk fifos _ _ _ _ _ _ _ =>
    cases fifos
    match n, hn with
    | 0, _ => rw [show fifoMask ⟨0, _⟩ = 1#4 from rfl]; simp [popMaskedFifos, Vec4.get, Vec4.set]
    | 1, _ => rw [show fifoMask ⟨1, _⟩ = 2#4 from rfl]; simp [popMaskedFifos, Vec4.get, Vec4.set]
    | 2, _ => rw [show fifoMask ⟨2, _⟩ = 4#4 from rfl]; simp [popMaskedFifos, Vec4.get, Vec4.set]
    | 3, _ => rw [show fifoMask ⟨3, _⟩ = 8#4 from rfl]; simp [popMaskedFifos, Vec4.get, Vec4.set]

private theorem execBioDatapathOp_add (cid : CoreId) (sh : BioSharedState) (rf : RegFile 32)
    (pc : BitVec 32) (rd rs1 rs2 : Reg) (sz : Nat) (hrd0 : rd ≠ .x0) :
    execBioDatapathOp cid sh rf pc (.ADD rd rs1 rs2) sz (some rd) =
      some ((pc + BitVec.ofNat 32 sz) &&& ~~~1#32, some (rf.get rs1 + rf.get rs2), sh) := by
  have hNext : (Int64.ofBitVec (((pc + BitVec.ofNat 32 sz) &&&
      ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 &&& ~~~1#32 =
      (pc + BitVec.ofNat 32 sz) &&& ~~~1#32 := by wnf_omega
  unfold execBioDatapathOp
  dsimp only [Operation.interp, evalBioEffects, MachineData.setReg, Config.bits, Xlen.bits,
    Config.rv32imc, Option.map, isFenceOp]
  rw [hNext, RegFile.get_set_same _ hrd0]
  rfl

private theorem opArchRd_add {rd rs1 rs2 : Reg} (hrd0 : rd ≠ .x0) :
    opArchRd (.ADD rd rs1 rs2) = some rd := by
  unfold opArchRd bioDestReg; dsimp only
  cases rd <;> first | exact absurd rfl hrd0 | rfl

/-- Generic 1-step `CoreIoExec` for `ADD rd rs1 rs2` with zero FIFO/event reads (`rs1 = .x0`,
`rs2 ∈ {x0..x15, x26, x27}`, device write to `rd`). Covers `c.mv x16..x19, rs`, `c.mv x28, rs`,
`c.mv x29, rs`, and `c.mv x27, rs` uniformly! -/
private theorem stepCoreCleanOp_add_x0_scratch (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (e : BioCoreEnv) (rd rs : Reg) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrs : isRv32eScratchReg rs = true)
    (hcw : checkWriteBlock sh e rd = none) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let (c1, sh1) := applyDeviceWrite c sh rd (c.toScratchRegFile.get rs)
    stepCoreCleanOp cid c sh e (.ADD rd .x0 rs) sz = ({ c1 with pc := nextPc }, sh1, .stepped) := by
  have hMask : archFifoRdMask (.ADD rd .x0 rs) = 0#4 := by
    cases rs <;> first | rfl | exact absurd hrs (by decide)
  have hEv : archEventRd (.ADD rd .x0 rs) = false := by
    cases rs <;> first | rfl | exact absurd hrs (by decide)
  have hrb : checkArchReadBlock c sh (.ADD rd .x0 rs) = none := by
    unfold checkArchReadBlock; rw [hMask, hEv]; rfl
  have hpop : popMaskedFifos sh 0#4 = sh := by unfold popMaskedFifos; cases sh; rfl
  have hRs : (archEvalRegs cid c sh e (.ADD rd .x0 rs)).get rs = c.toScratchRegFile.get rs := by
    unfold archEvalRegs; dsimp only [opSrcRegs]
    simp only [show ¬ Reg.x0.toNat ≥ 16 by decide, ↓reduceIte]
    cases rs <;> first
      | exact absurd hrs (by decide)
      | (rw [c.toScratchRegFile_get_x26, ite_eq_left (by decide),
            RegFile.get_set_same _ (by decide)]; rfl)
      | (rw [c.toScratchRegFile_get_x27, ite_eq_left (by decide),
            RegFile.get_set_same _ (by decide)]; rfl)
      | (rw [c.toScratchRegFile_get_lt16 (by decide), ite_eq_right (by decide),
          BioRegs.toRegFile_get_lt16 _ (by decide)])
  unfold stepCoreCleanOp; dsimp only
  rw [hrb, hMask, hpop, opArchRd_add hrd0, execBioDatapathOp_add _ _ _ _ _ _ _ _ hrd0]
  dsimp only
  rw [show (archEvalRegs cid c sh e (.ADD rd .x0 rs)).get .x0 = 0#32 from rfl, hRs,
    BitVec.zero_add, hcw]

/-- One-step `CoreIoExec` for compressed/32-bit `ADD (fifoReg fid) .x0 rs` (FIFO push, supporting
both `x0..x15` and `{x26, x27}` scratch sources as used inside `fe_mul`). -/
theorem coreIoExec_add_fifoPush {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {fid : FifoId} {rs : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : bioInstrNoGpio d = true)
    (hop : d.instr.op = .ADD (fifoReg fid) .x0 rs)
    (hrs : isRv32eScratchReg rs = true) (hw : (sh.fifos.get fid).writable = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let v := c.toScratchRegFile.get rs
    CoreIoExec cid c sh [clk] { c with pc := nextPc }
      { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }
      [.fifoPush fid v] [c.pc] := by
  have hstep : ∀ e : BioCoreEnv,
      stepCore cid c sh e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 },
         { sh with fifos :=
            sh.fifos.set fid ((sh.fifos.get fid).push (c.toScratchRegFile.get rs)) },
         .stepped) := fun e => by
    rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, hop]
    have hcw : checkWriteBlock sh e (fifoReg fid) = none := by
      rcases fid with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ => unfold checkWriteBlock fifoReg; dsimp only; rw [hw]; rfl
    rw [stepCoreCleanOp_add_x0_scratch cid c sh e (fifoReg fid) rs d.size
      (fifoReg_props fid).1 hrs hcw]
    rcases fid with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  exact CoreIoExec.single (by rw [hstep]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
    (bioCoreGpioIrrel_of_noGpioAccess (noGpioAccess_of_bioInstr hnt hnp hdec hng))
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- One-step `CoreIoExec` for compressed `c.mv x28, rs` (`ADD .x28 .x0 rs`, event set). -/
theorem coreIoExec_add_evSet {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rs : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : bioInstrNoGpio d = true)
    (hop : d.instr.op = .ADD .x28 .x0 rs) (hrs : rs.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let m24 := (c.regs.get rs).extractLsb' 0 24
    CoreIoExec cid c sh [clk] { c with pc := nextPc }
      { sh with eventBits := sh.eventBits ||| m24 } [.evSet m24] [c.pc] := by
  have hstep : ∀ e : BioCoreEnv,
      stepCore cid c sh e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 },
         { sh with eventBits := sh.eventBits ||| (c.regs.get rs).extractLsb' 0 24 },
         .stepped) := fun e => by
    rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, hop,
      stepCoreCleanOp_add_x0_scratch cid c sh e .x28 rs d.size (by intro h; cases h)
        (isRv32eScratchReg_of_lt16 hrs) rfl, c.toScratchRegFile_get_lt16 hrs]
  exact CoreIoExec.single (by rw [hstep]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
    (bioCoreGpioIrrel_of_noGpioAccess (noGpioAccess_of_bioInstr hnt hnp hdec hng))
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- One-step `CoreIoExec` for compressed `c.mv x29, rs` (`ADD .x29 .x0 rs`, event clear). -/
theorem coreIoExec_add_evClr {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rs : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : bioInstrNoGpio d = true)
    (hop : d.instr.op = .ADD .x29 .x0 rs) (hrs : rs.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let m24 := (c.regs.get rs).extractLsb' 0 24
    CoreIoExec cid c sh [clk] { c with pc := nextPc }
      { sh with eventBits := sh.eventBits &&& ~~~m24 } [.evClr m24] [c.pc] := by
  have hstep : ∀ e : BioCoreEnv,
      stepCore cid c sh e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 },
         { sh with eventBits := sh.eventBits &&& ~~~((c.regs.get rs).extractLsb' 0 24) },
         .stepped) := fun e => by
    rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, hop,
      stepCoreCleanOp_add_x0_scratch cid c sh e .x29 rs d.size (by intro h; cases h)
        (isRv32eScratchReg_of_lt16 hrs) rfl, c.toScratchRegFile_get_lt16 hrs]
  exact CoreIoExec.single (by rw [hstep]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
    (bioCoreGpioIrrel_of_noGpioAccess (noGpioAccess_of_bioInstr hnt hnp hdec hng))
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- One-step `CoreIoExec` for compressed `c.mv x27, rs` (`ADD .x27 .x0 rs`, reload eventMask). -/
theorem coreIoExec_add_setEvMask {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rs : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : bioInstrNoGpio d = true)
    (hop : d.instr.op = .ADD .x27 .x0 rs) (hrs : rs.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk] { c with pc := nextPc, eventMask := c.regs.get rs } sh [] [c.pc] := by
  have hstep : ∀ e : BioCoreEnv,
      stepCore cid c sh e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                  eventMask := c.regs.get rs }, sh, .stepped) := fun e => by
    rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, hop,
      stepCoreCleanOp_add_x0_scratch cid c sh e .x27 rs d.size (by intro h; cases h)
        (isRv32eScratchReg_of_lt16 hrs) rfl, c.toScratchRegFile_get_lt16 hrs]
  exact CoreIoExec.single (by rw [hstep]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
    (bioCoreGpioIrrel_of_noGpioAccess (noGpioAccess_of_bioInstr hnt hnp hdec hng))
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- One-step `CoreIoExec` for compressed `c.mv rd, x30` (`ADD rd .x0 .x30`, event wait ready). -/
theorem coreIoExec_add_evWait {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : bioInstrNoGpio d = true)
    (hop : d.instr.op = .ADD rd .x0 .x30) (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hready : c.eventMask = 0#32 ∨ (c.eventMask &&& sh.aggregatedEvents) ≠ 0#32) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk]
      { c with pc := nextPc, regs := c.regs.set rd sh.aggregatedEvents } sh
      [.evWait c.eventMask sh.aggregatedEvents] [c.pc] := by
  have hstep : ∀ e : BioCoreEnv,
      stepCore cid c sh e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                  regs := c.regs.set rd sh.aggregatedEvents }, sh, .stepped) := fun e => by
    rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, hop]
    have hrb : checkArchReadBlock c sh (.ADD rd .x0 .x30) = none := by
      unfold checkArchReadBlock
      rw [show archFifoRdMask (.ADD rd .x0 .x30) = 0#4 from rfl,
        show firstEmptyFifo sh 0#4 = none from rfl,
        show archEventRd (.ADD rd .x0 .x30) = true from rfl]
      dsimp only; rw [Bool.true_and]
      rcases hready with h0 | hne
      · simp [h0]
      · simp [bne_iff_ne, hne]
    have hcw : checkWriteBlock sh e rd = none := by
      cases rd <;> first | rfl | exact absurd hrd16 (by decide)
    have hdw : ∀ w, applyDeviceWrite c sh rd w =
        ({ c with regs := c.regs.set rd w }, sh) := fun w => by
      cases rd <;> first | rfl | exact absurd hrd16 (by decide)
    unfold stepCoreCleanOp; dsimp only
    rw [hrb, show archFifoRdMask (.ADD rd .x0 .x30) = 0#4 from rfl,
      show popMaskedFifos sh 0#4 = sh by unfold popMaskedFifos; cases sh; rfl,
      opArchRd_add hrd0, execBioDatapathOp_add _ _ _ _ _ _ _ _ hrd0]
    dsimp only
    rw [show (archEvalRegs cid c sh e (.ADD rd .x0 .x30)).get .x0 = 0#32 from rfl,
      show (archEvalRegs cid c sh e (.ADD rd .x0 .x30)).get .x30 = sh.aggregatedEvents by
        unfold archEvalRegs; dsimp only [opSrcRegs]
        simp only [show ¬ Reg.x0.toNat ≥ 16 by decide,
          show Reg.x30.toNat ≥ 16 by decide, ↓reduceIte]
        rw [RegFile.get_set_same _ (by decide)]; rfl,
      BitVec.zero_add, hcw, hdw]
  exact CoreIoExec.single (by rw [hstep]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
    (bioCoreGpioIrrel_of_noGpioAccess (noGpioAccess_of_bioInstr hnt hnp hdec hng))
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- One-step `CoreIoExec` for compressed `c.mv rd, x31` (`ADD rd .x0 .x31`, clock+coreId read). -/
theorem coreIoExec_add_clkRead {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : bioInstrNoGpio d = true)
    (hop : d.instr.op = .ADD rd .x0 .x31) (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let clkId := (BitVec.ofNat 2 cid.val) ++ clk
    CoreIoExec cid c sh [clk] { c with pc := nextPc, regs := c.regs.set rd clkId } sh
      [.clkRead clkId] [c.pc] := by
  have hstep : stepCore cid c sh { quantum := false, clkCount := clk } =
      ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                regs := c.regs.set rd ((BitVec.ofNat 2 cid.val) ++ clk) }, sh, .stepped) := by
    rw [stepCore_eq_clean_of_wellFormed cid c sh { quantum := false, clkCount := clk }
      hnt hnp hdec hwf, hop]
    have hcw : checkWriteBlock sh { quantum := false, clkCount := clk } rd = none := by
      cases rd <;> first | rfl | exact absurd hrd16 (by decide)
    have hdw : ∀ w, applyDeviceWrite c sh rd w =
        ({ c with regs := c.regs.set rd w }, sh) := fun w => by
      cases rd <;> first | rfl | exact absurd hrd16 (by decide)
    have hrb : checkArchReadBlock c sh (.ADD rd .x0 .x31) = none := by
      unfold checkArchReadBlock
      rw [show archFifoRdMask (.ADD rd .x0 .x31) = 0#4 from rfl,
        show firstEmptyFifo sh 0#4 = none from rfl,
        show archEventRd (.ADD rd .x0 .x31) = false from rfl]
      rfl
    unfold stepCoreCleanOp; dsimp only
    rw [hrb, show archFifoRdMask (.ADD rd .x0 .x31) = 0#4 from rfl,
      show popMaskedFifos sh 0#4 = sh by unfold popMaskedFifos; cases sh; rfl,
      opArchRd_add hrd0, execBioDatapathOp_add _ _ _ _ _ _ _ _ hrd0]
    dsimp only
    rw [show (archEvalRegs cid c sh { quantum := false, clkCount := clk }
        (.ADD rd .x0 .x31)).get .x0 =
        0#32 from rfl,
      show (archEvalRegs cid c sh { quantum := false, clkCount := clk }
        (.ADD rd .x0 .x31)).get .x31 =
        (BitVec.ofNat 2 cid.val) ++ clk by
        unfold archEvalRegs; dsimp only [opSrcRegs]
        simp only [show ¬ Reg.x0.toNat ≥ 16 by decide,
          show Reg.x31.toNat ≥ 16 by decide, ↓reduceIte]
        rw [RegFile.get_set_same _ (by decide)]; rfl,
      BitVec.zero_add, hcw, hdw]
  exact CoreIoExec.single (by rw [hstep]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
    (bioCoreGpioIrrel_of_noGpioAccess (noGpioAccess_of_bioInstr hnt hnp hdec hng))
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- One-step `CoreIoExec` for `ADD rd rs1 (fifoReg fid)` (FIFO pop or pop+add, supporting
`rd ∈ {x1..x15, x26, x27}` and `rs1 ∈ x0..x15`). -/
theorem coreIoExec_add_fifoPop {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {fid : FifoId} {rd rs1 : Reg} {v : BitVec 32} {rest : List (BitVec 32)}
    (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : bioInstrNoGpio d = true)
    (hop : d.instr.op = .ADD rd rs1 (fifoReg fid))
    (hrd0 : rd ≠ .x0) (hrd : isRv32eScratchReg rd = true) (hrs1 : rs1.toNat < 16)
    (hent : (sh.fifos.get fid).entries = v :: rest) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let w := c.regs.get rs1 + v
    let c' :=
      if rd == .x26 then { c with pc := nextPc, gpioMask := w }
      else if rd == .x27 then { c with pc := nextPc, eventMask := w }
      else { c with pc := nextPc, regs := c.regs.set rd w }
    CoreIoExec cid c sh [clk] c'
      { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
      [.fifoPop fid v] [c.pc] := by
  have hpeek : (sh.fifos.get fid).peek = v := by
    cases hf : sh.fifos.get fid with | mk es lr => simp only [hf] at hent; simp [BioFifo.peek, hent]
  have hrd_r : (sh.fifos.get fid).readable = true := by simp [BioFifo.readable, hent]
  have hstep : ∀ e : BioCoreEnv,
      stepCore cid c sh e =
        (let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
         let w := c.regs.get rs1 + v
         (if rd == .x26 then { c with pc := nextPc, gpioMask := w }
          else if rd == .x27 then { c with pc := nextPc, eventMask := w }
          else { c with pc := nextPc, regs := c.regs.set rd w },
          { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }, .stepped)) := fun e => by
    rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, hop]
    have hfid := fifoReg_props fid
    have hMask : archFifoRdMask (.ADD rd rs1 (fifoReg fid)) = fifoMask fid := by
      unfold archFifoRdMask opSrcRegs; dsimp only
      rw [fifoMaskOfReg_lt16 _ hrs1, fifoMaskOfReg_fifoReg, BitVec.zero_or]
    have hEv : archEventRd (.ADD rd rs1 (fifoReg fid)) = false := by
      rcases fid with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        cases rs1 <;> first | exact absurd hrs1 (by decide) | rfl
    have hFirst := firstEmptyFifo_fifoMask sh fid hrd_r
    have hPopSh := popMaskedFifos_fifoMask sh fid
    have hEval : (archEvalRegs cid c sh e (.ADD rd rs1 (fifoReg fid))).get rs1 = c.regs.get rs1 ∧
        (archEvalRegs cid c sh e (.ADD rd rs1 (fifoReg fid))).get (fifoReg fid) = v := by
      have hne : rs1 ≠ fifoReg fid := fun h => by have := hfid.2.2; rw [← h] at this; omega
      have hRdF : readBioReg cid c sh e (fifoReg fid) = v := by
        rcases fid with ⟨n, hn⟩
        match n, hn with
        | 0, _ | 1, _ | 2, _ | 3, _ => simpa [fifoReg, readBioReg] using hpeek
      unfold archEvalRegs
      simp only [opSrcRegs, show ¬ rs1.toNat ≥ 16 by omega, ↓reduceIte, hfid.2.2]
      exact ⟨by rw [RegFile.get_set_of_ne _ hne.symm, BioRegs.toRegFile_get_lt16 _ hrs1],
        by rw [RegFile.get_set_same _ hfid.1, hRdF]⟩
    have hcw : ∀ sh', checkWriteBlock sh' e rd = none := fun sh' => by
      cases rd <;> first | rfl | exact absurd hrd (by decide)
    have hdw : ∀ sh' w, applyDeviceWrite c sh' rd w =
        (if rd == .x26 then { c with gpioMask := w }
         else if rd == .x27 then { c with eventMask := w }
         else { c with regs := c.regs.set rd w }, sh') := fun sh' w => by
      cases rd <;> first | rfl | exact absurd hrd (by decide)
    unfold stepCoreCleanOp; dsimp only
    rw [show checkArchReadBlock c sh (.ADD rd rs1 (fifoReg fid)) = none by
      unfold checkArchReadBlock; rw [hMask, hEv, hFirst]; rfl, hMask, hPopSh,
      opArchRd_add hrd0, execBioDatapathOp_add _ _ _ _ _ _ _ _ hrd0]
    dsimp only
    rw [hEval.1, hEval.2, hcw, hdw]
    cases rd <;> first | rfl | exact absurd hrd (by decide)
  exact CoreIoExec.single (by rw [hstep]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
    (bioCoreGpioIrrel_of_noGpioAccess (noGpioAccess_of_bioInstr hnt hnp hdec hng))
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- One-step `CoreIoExec` for `SW (fifoReg fid) { base, offset }` popping `v` directly into
aligned local SRAM (`< 0x1000`). -/
theorem coreIoExec_sw_fifoPop {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {fid : FifoId} {base : Reg} {off : Int64}
    {v : BitVec 32} {rest : List (BitVec 32)} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : bioInstrNoGpio d = true)
    (hop : d.instr.op = .SW (fifoReg fid) { base, offset := .int64 off })
    (hbase : base.toNat < 16) (hent : (sh.fifos.get fid).entries = v :: rest)
    (haddr : let a := c.regs.get base + off.toBitVec.setWidth 32
      a.toNat % 4 = 0 ∧ a.toNat < 0x1000) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let a := c.regs.get base + off.toBitVec.setWidth 32
    let shPop := { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
    let sh' := { shPop with
      imems := sh.imems.set cid ((sh.imems.get cid).writeMasked (a.extractLsb' 2 10) v 0xf#4) }
    CoreIoExec cid c sh [clk] { c with pc := nextPc } sh' [.fifoPop fid v] [c.pc] := by
  have hpeek : (sh.fifos.get fid).peek = v := by
    cases hf : sh.fifos.get fid with | mk es lr => simp only [hf] at hent; simp [BioFifo.peek, hent]
  have hrd_r : (sh.fifos.get fid).readable = true := by simp [BioFifo.readable, hent]
  have hfid := fifoReg_props fid
  let a := c.regs.get base + off.toBitVec.setWidth 32
  have hAl : isAligned .W32 a = true := isAligned_w32_of_mod4 haddr.1
  have hRoute : routeAddr sh.filter a = .localRam ((a &&& ~~~3#32).extractLsb' 2 10) := by
    have htop : ((a &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by have := haddr.2; wnf_omega
    unfold routeAddr; dsimp only; rw [htop]; rfl
  have hIdxEq : (a &&& ~~~3#32).extractLsb' 2 10 = a.extractLsb' 2 10 := by
    have := haddr.1; wnf_omega
  have hstep : ∀ e : BioCoreEnv,
      stepCore cid c sh e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 },
         { sh with
           fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2
           imems := sh.imems.set cid
             ((sh.imems.get cid).writeMasked (a.extractLsb' 2 10) v 0xf#4) },
         .stepped) := fun e => by
    rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, hop]
    have hMask : archFifoRdMask (.SW (fifoReg fid) { base, offset := .int64 off }) =
        fifoMask fid := by
      unfold archFifoRdMask opSrcRegs; dsimp only
      rw [fifoMaskOfReg_lt16 _ hbase, fifoMaskOfReg_fifoReg, BitVec.zero_or]
    have hEv : archEventRd (.SW (fifoReg fid) { base, offset := .int64 off }) = false := by
      rcases fid with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        cases base <;> first | exact absurd hbase (by decide) | rfl
    have hFirst := firstEmptyFifo_fifoMask sh fid hrd_r
    have hPopSh := popMaskedFifos_fifoMask sh fid
    have hEval : (archEvalRegs cid c sh e
        (.SW (fifoReg fid) { base, offset := .int64 off })).get base =
          c.regs.get base ∧
        (archEvalRegs cid c sh e
        (.SW (fifoReg fid) { base, offset := .int64 off })).get (fifoReg fid) = v := by
      have hne : base ≠ fifoReg fid := fun h => by have := hfid.2.2; rw [← h] at this; omega
      have hRdF : readBioReg cid c sh e (fifoReg fid) = v := by
        rcases fid with ⟨n, hn⟩
        match n, hn with
        | 0, _ | 1, _ | 2, _ | 3, _ => simpa [fifoReg, readBioReg] using hpeek
      unfold archEvalRegs
      simp only [opSrcRegs, show ¬ base.toNat ≥ 16 by omega, ↓reduceIte, hfid.2.2]
      exact ⟨by rw [RegFile.get_set_of_ne _ hne.symm, BioRegs.toRegFile_get_lt16 _ hbase],
        by rw [RegFile.get_set_same _ hfid.1, hRdF]⟩
    have hNext : (Int64.ofBitVec (((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size &&&
        ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 &&& ~~~1#32 =
        (c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size &&& ~~~1#32 := by wnf_omega
    have hLoadEmpty : Mem.loadInt (∅ : Mem 32) a 4 = none := by
      rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
      simp [List.range_succ_eq_map, Std.ExtHashMap.get?_eq_getElem?]
    have hReq : ∀ (k : Unit → Effects 32) (sh0 : BioSharedState),
        evalBioEffects cid sh0
          (Kraken.require_access Kraken.Effects.require_write_access a 4#32 k) =
          evalBioEffects cid sh0 (k ()) := fun k sh0 => by
      unfold Kraken.require_access; dsimp only; split <;> rfl
    unfold stepCoreCleanOp
    rw [show checkArchReadBlock c sh (.SW (fifoReg fid) { base, offset := .int64 off }) = none by
      unfold checkArchReadBlock; rw [hMask, hEv, hFirst]; rfl, hMask, hPopSh]
    dsimp only [opArchRd, bioDestReg, execBioDatapathOp, Operation.interp, MemExpr.eval,
      ConstExpr.interp!, MachineData.store, Config.bits, Xlen.bits, Config.rv32imc,
      MemWidth.bytes, MemWidth.bits]
    dsimp only [a] at hAl hRoute hIdxEq hLoadEmpty hReq
    simp only [hEval.1, hEval.2, hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hReq, hLoadEmpty]
    dsimp only [evalBioEffects, bioWriteWord32, bioWriteMasked]
    rw [hRoute, hIdxEq, hNext]
    rfl
  exact CoreIoExec.single (by rw [hstep]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
    (bioCoreGpioIrrel_of_noGpioAccess (noGpioAccess_of_bioInstr hnt hnp hdec hng))
    (sharedCommStateEq_refl _) rfl (fun o ho => Vec4.get_set_of_ne _ ho.symm _)

/-- One-step `CoreIoExec` for `LW (fifoReg fid) { base, offset }` loading an aligned local SRAM
word directly into FIFO `fid`. -/
theorem coreIoExec_lw_fifoPush {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {fid : FifoId} {base : Reg} {off : Int64} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : bioInstrNoGpio d = true)
    (hop : d.instr.op = .LW (fifoReg fid) { base, offset := .int64 off })
    (hbase : base.toNat < 16) (hw : (sh.fifos.get fid).writable = true)
    (haddr : let a := c.regs.get base + off.toBitVec.setWidth 32
      a.toNat % 4 = 0 ∧ a.toNat < 0x1000) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let a := c.regs.get base + off.toBitVec.setWidth 32
    let v := (sh.imems.get cid).readWord (a.extractLsb' 2 10)
    CoreIoExec cid c sh [clk] { c with pc := nextPc }
      { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }
      [.fifoPush fid v] [c.pc] := by
  have hfid := fifoReg_props fid
  let a := c.regs.get base + off.toBitVec.setWidth 32
  have hAl : isAligned .W32 a = true := isAligned_w32_of_mod4 haddr.1
  have hRead : bioReadWord32 cid sh a = (sh.imems.get cid).readWord (a.extractLsb' 2 10) := by
    have htop : ((a &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by have := haddr.2; wnf_omega
    have hIdx : (a &&& ~~~3#32).extractLsb' 2 10 = a.extractLsb' 2 10 := by
      have := haddr.1; wnf_omega
    unfold bioReadWord32 routeAddr; dsimp only; rw [htop, hIdx]; rfl
  have hstep : ∀ e : BioCoreEnv,
      stepCore cid c sh e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 },
         { sh with
           fifos := sh.fifos.set fid
             ((sh.fifos.get fid).push ((sh.imems.get cid).readWord (a.extractLsb' 2 10))) },
         .stepped) := fun e => by
    rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, hop]
    have hMask0 : archFifoRdMask (.LW (fifoReg fid) { base, offset := .int64 off }) = 0#4 := by
      unfold archFifoRdMask opSrcRegs; dsimp only; rw [fifoMaskOfReg_lt16 _ hbase]; rfl
    have hEv0 : archEventRd (.LW (fifoReg fid) { base, offset := .int64 off }) = false := by
      cases base <;> first | exact absurd hbase (by decide) | rfl
    have hBaseVal : (archEvalRegs cid c sh e
        (.LW (fifoReg fid) { base, offset := .int64 off })).get base =
        c.regs.get base := by
      unfold archEvalRegs
      simp only [opSrcRegs, show ¬ base.toNat ≥ 16 by omega, ↓reduceIte,
        BioRegs.toRegFile_get_lt16 _ hbase]
    have hNext : (Int64.ofBitVec (((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size &&&
        ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 &&& ~~~1#32 =
        (c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size &&& ~~~1#32 := by wnf_omega
    have hLoadEmpty : Mem.loadInt (∅ : Mem 32) a 4 = none := by
      rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
      simp [List.range_succ_eq_map, Std.ExtHashMap.get?_eq_getElem?]
    have hReq : ∀ (k : Unit → Effects 32) (sh0 : BioSharedState),
        evalBioEffects cid sh0 (Kraken.require_access Kraken.Effects.require_read_access a 4#32 k) =
          evalBioEffects cid sh0 (k ()) := fun k sh0 => by
      unfold Kraken.require_access; dsimp only; split <;> rfl
    have hdw : ∀ w, checkWriteBlock sh e (fifoReg fid) = none ∧
        applyDeviceWrite c sh (fifoReg fid) w =
          (c, { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push w) }) := fun w => by
      rcases fid with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        exact ⟨by unfold checkWriteBlock fifoReg; dsimp only; rw [hw]; rfl, rfl⟩
    unfold stepCoreCleanOp
    rw [show checkArchReadBlock c sh (.LW (fifoReg fid) { base, offset := .int64 off }) = none by
      unfold checkArchReadBlock; rw [hMask0, hEv0]; rfl,
      show popMaskedFifos sh
          (archFifoRdMask (.LW (fifoReg fid) { base, offset := .int64 off })) = sh by
        rw [hMask0]; unfold popMaskedFifos; cases sh; rfl]
    dsimp only [opArchRd, bioDestReg, execBioDatapathOp, Operation.interp, MemExpr.eval,
      ConstExpr.interp!, MachineData.load, MachineData.setReg, Config.bits, Xlen.bits,
      Config.rv32imc, MemWidth.bytes, MemWidth.bits, Option.map, isFenceOp]
    dsimp only [a] at hAl hRead hLoadEmpty hReq
    simp only [hBaseVal, hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hReq, hLoadEmpty, hfid.2.1]
    dsimp only [evalBioEffects]
    rw [hRead, RegFile.get_set_same _ hfid.1, (hdw 0#32).1, (hdw _).2, hNext]
    simp only [BitVec.signExtend_eq, BitVec.setWidth_eq]
    rfl
  exact CoreIoExec.single (by rw [hstep]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
    (bioCoreGpioIrrel_of_noGpioAccess (noGpioAccess_of_bioInstr hnt hnp hdec hng))
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- Helper: `C0PurePc` at `core.pc` + `BioKrakenRelScratch` yields `bioDecode = some d` with
`isPureRv32eScratchBioInstr d = true`, `bioInstrNoGpio d = true`, and safe `extMem` preservation. -/
theorem bioDecode_pure_of_c0PurePc {core : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} (hrel : BioKrakenRelScratch 0 c0TextBytes 0#32 core sh ks)
    (hp : C0PurePc core.pc) :
    ∃ d, bioDecode (bioFetchHalf 0 sh core.pc) (bioFetchWord32 0 sh core.pc) = some d ∧
      isPureRv32eScratchBioInstr d = true ∧ bioInstrNoGpio d = true := by
  rcases hp with ⟨heven, hlt, hsafe⟩
  have hhl : c0TextHws.length = 1312 := c0TextHws_length
  have hsz : c0TextBytes.size = 0xa40 := c0TextBytes_size
  have hi : core.pc.toNat / 2 < c0TextHws.length := by omega
  have hRB : ∀ k, core.pc.toNat + k < 0xa40 →
      bioReadByte 0 sh (core.pc + BitVec.ofNat 32 k) =
        (byteAt c0TextBytes (core.pc.toNat + k)).toBitVec := fun k hk => by
    have ha : core.pc + BitVec.ofNat 32 k = 0#32 + BitVec.ofNat 32 (core.pc.toNat + k) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [ha]; exact hrel.codeEq.2.2 (core.pc.toNat + k) (by omega)
  have hHalf : ∀ a : BitVec 32, a.getLsbD 0 = false →
      bioReadHalf 0 sh a = bioReadByte 0 sh (a + 1#32) ++ bioReadByte 0 sh a := fun a ha => by
    have hw : bioReadWord32 0 sh (a + 1#32) = bioReadWord32 0 sh a := by
      unfold bioReadWord32 routeAddr; rw [show (a + 1#32) &&& ~~~3#32 = a &&& ~~~3#32 by wnf_omega]
    have h0 : a.toNat % 2 = 0 := by
      simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at ha; omega
    have h1 : a.getLsbD 1 = decide ((a.toNat / 2) % 2 = 1) := by
      simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    have hl0 : (a.extractLsb' 0 2).toNat = if a.getLsbD 1 then 2 else 0 := by
      rw [h1]; simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
      by_cases hb : (a.toNat / 2) % 2 = 1 <;> simp [hb] <;> omega
    have hl1 : ((a + 1#32).extractLsb' 0 2).toNat = if a.getLsbD 1 then 3 else 1 := by
      rw [h1]; have := a.isLt
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add, Nat.shiftRight_zero]
      by_cases hb : (a.toNat / 2) % 2 = 1 <;> simp [hb] <;> omega
    unfold bioReadHalf bioReadByte; rw [hw, hl0, hl1]
    cases a.getLsbD 1 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; wnf_omega)
  have hRB0 : bioReadByte 0 sh core.pc = (byteAt c0TextBytes core.pc.toNat).toBitVec := by
    simpa using hRB 0 (by omega)
  have hFH : bioFetchHalf 0 sh core.pc = c0TextHws[core.pc.toNat / 2] := by
    unfold bioFetchHalf
    rw [hHalf core.pc hrel.pcEven, show core.pc + 1#32 = core.pc + BitVec.ofNat 32 1 from rfl,
      hRB 1 (by omega), hRB0]
    have hEq := readU16LE_c0TextBytes hi
    unfold readU16LE at hEq
    simpa [show 2 * (core.pc.toNat / 2) = core.pc.toNat by omega] using hEq
  rw [List.drop_eq_getElem_cons hi] at hsafe
  by_cases hhi : core.pc.toNat / 2 + 1 < c0TextHws.length
  · rw [List.drop_eq_getElem_cons hhi] at hsafe
    by_cases h32 : (c0TextHws[core.pc.toNat / 2].extractLsb' 0 2 == 3#2) = true
    · unfold isPureC0StepSafe at hsafe
      simp only [h32, ↓reduceIte] at hsafe
      have hFW : bioFetchWord32 0 sh core.pc =
          c0TextHws[core.pc.toNat / 2 + 1] ++ c0TextHws[core.pc.toNat / 2] := by
        have he2 : (core.pc + 2#32).getLsbD 0 = false := by have := hrel.pcEven; wnf_bv
        unfold bioFetchWord32
        rw [hHalf core.pc hrel.pcEven, hHalf (core.pc + 2#32) he2,
          show core.pc + 2#32 + 1#32 = core.pc + BitVec.ofNat 32 3 by wnf_omega,
          show core.pc + 2#32 = core.pc + BitVec.ofNat 32 2 from rfl,
          show core.pc + 1#32 = core.pc + BitVec.ofNat 32 1 from rfl,
          hRB 3 (by omega), hRB 2 (by omega), hRB 1 (by omega), hRB0]
        have hEq := readU32LE_c0TextBytes hhi
        unfold readU32LE at hEq
        have hcat : ∀ a b c d : BitVec 8, (a ++ b) ++ (c ++ d) = a ++ (b ++ (c ++ d)) :=
          fun _ _ _ _ => by wnf_bv
        rw [hcat]
        simpa [show 2 * (core.pc.toNat / 2) = core.pc.toNat by omega] using hEq
      cases hd : bioDecode c0TextHws[core.pc.toNat / 2]
          (c0TextHws[core.pc.toNat / 2 + 1] ++ c0TextHws[core.pc.toNat / 2]) with
      | none => rw [hd] at hsafe; cases hsafe
      | some d =>
        rw [hd] at hsafe; simp only [Bool.and_eq_true] at hsafe
        exact ⟨d, by rw [hFH, hFW, hd], hsafe.1.1, hsafe.1.2⟩
    · unfold isPureC0StepSafe at hsafe
      simp only [h32, Bool.false_eq_true, ↓reduceIte] at hsafe
      have hbd : bioDecode (bioFetchHalf 0 sh core.pc) (bioFetchWord32 0 sh core.pc) =
          bioDecode c0TextHws[core.pc.toNat / 2] (0#16 ++ c0TextHws[core.pc.toNat / 2]) := by
        rw [hFH]; unfold bioDecode; simp [Bool.eq_false_iff.mpr h32]
      cases hd : bioDecode c0TextHws[core.pc.toNat / 2] (0#16 ++ c0TextHws[core.pc.toNat / 2]) with
      | none => rw [hd] at hsafe; cases hsafe
      | some d =>
        rw [hd] at hsafe; simp only [Bool.and_eq_true] at hsafe
        exact ⟨d, by rw [hbd, hd], hsafe.1, hsafe.2⟩
  · rw [List.drop_eq_nil_of_le (by omega)] at hsafe
    rcases hsafe with ⟨h32, hsafe⟩
    unfold isPureC0StepSafe at hsafe
    simp only [Bool.false_eq_true, ↓reduceIte] at hsafe
    have hbd : bioDecode (bioFetchHalf 0 sh core.pc) (bioFetchWord32 0 sh core.pc) =
        bioDecode c0TextHws[core.pc.toNat / 2] (0#16 ++ c0TextHws[core.pc.toNat / 2]) := by
      rw [hFH]; unfold bioDecode; simp [h32]
    cases hd : bioDecode c0TextHws[core.pc.toNat / 2] (0#16 ++ c0TextHws[core.pc.toNat / 2]) with
    | none => rw [hd] at hsafe; cases hsafe
    | some d =>
      rw [hd] at hsafe; simp only [Bool.and_eq_true] at hsafe
      exact ⟨d, by rw [hbd, hd], hsafe.1, hsafe.2⟩

private def effLocalStores : Effects 32 → Prop
  | .done _ => True
  | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok =>
    effLocalStores (ok ())
  | .nonmem_load _ _ _ ret => ∀ v m, effLocalStores (ret v m)
  | @Kraken.Effects.nonmem_store _ _ _ a _ _ ret =>
    a.toNat < 0x1000 ∧ ∀ m, effLocalStores (ret m)
  | _ => True

private theorem evalBioEffects_extMem_of_local (cid : CoreId) (s : BioSharedState)
    (eff : Effects 32) (hloc : effLocalStores eff) {st' : MachineState 32} {sh' : BioSharedState}
    (he : evalBioEffects cid s eff = some (st', sh')) : sh'.extMem = s.extMem := by
  have hWr : ∀ s0 a w strb, a.toNat < 0x1000 →
      (bioWriteMasked cid s0 a w strb).extMem = s0.extMem :=
    fun s0 a _ _ ha => by
      have htop : ((a &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
      unfold bioWriteMasked routeAddr; dsimp only; rw [htop]; rfl
  induction eff generalizing s with
  | done _ => cases he; rfl
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () s hloc he
  | nonmem_load _ _ _ _ ih => exact ih _ _ s (hloc _ _) he
  | nonmem_store _ a _ _ ih =>
    simp only [evalBioEffects, bioWriteByte, bioWriteHalf, bioWriteWord32] at he
    split at he <;> try split at he
    all_goals exact (ih _ _ (hloc.2 _) he).trans (hWr _ _ _ _ hloc.1)
  | _ => cases he

private theorem mem_loadInt_some_mem' {dmem : Mem 32} {addr : BitVec 32} {n : Nat} {v : Int}
    (hn : 0 < n) (h : Mem.loadInt dmem addr n = some v) : addr ∈ dmem := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def, Option.map_eq_some_iff] at h
  rcases h with ⟨_, hbs, _⟩
  cases n with
  | zero => omega
  | succ m =>
    rw [List.range_succ_eq_map, List.map_cons, List.mapM_cons, id_eq, Option.bind_eq_bind] at hbs
    cases h0 : dmem.get? (addr + BitVec.ofNat 32 0) with
    | none => rw [h0] at hbs; cases hbs
    | some _ =>
      rw [BitVec.add_zero, Std.ExtHashMap.get?_eq_getElem?] at h0
      exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [h0]; rfl)

/-- Helper: `extMem` is unchanged on any pure `C0PurePc` step over local SRAM `dmem`. -/
private theorem stepCore_extMem_eq_of_c0Pure {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {ks₀ : MachineState 32} {Q : MachineState 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 0 c0TextBytes 0#32 core₀ sh₀ ks₀)
    (hloc₀ : BioLocalSramDom ks₀.data.dmem)
    (hp0 : C0PurePc core₀.pc)
    (hstep1 : byteStep1 Config.rv32imc c0TextBytes 0#32 ks₀ Q) :
    (stepCore 0 core₀ sh₀ {}).2.1.extMem = sh₀.extMem := by
  obtain ⟨d, hdec, hbio, _⟩ := bioDecode_pure_of_c0PurePc hrel₀ hp0
  have hwf := isPureRv32eScratchBioInstr_implies_wellFormed hbio
  have hsup : isBioSupportedOp d.instr.op = true := (bioDecode_spec hdec).1
  have hpcAl : core₀.pc &&& ~~~1#32 = core₀.pc := by have := hrel₀.pcEven; wnf_omega
  have hsz : c0TextBytes.size = 0xa40 := c0TextBytes_size
  have hpcNat : ks₀.pc.toUInt64.toNat = core₀.pc.toNat := by rw [hrel₀.pcEq]; wnf_omega
  have hin : pcInImage 0#32 c0TextBytes.size ks₀.pc := by
    have := hp0.2.1; have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
    exact ⟨by omega, by omega, by omega⟩
  obtain ⟨ks', hr, _⟩ := byteStepRel_exists hstep1
  obtain ⟨sz, ins, hfd, _, hexec⟩ := fetchDecode_some_of_byteStepRel_inImage hin hr
  -- Match `(d.size, d.instr) = (sz, ins)` from `hfd` and `hdec`
  have ⟨hszM, hinsM⟩ : d.size = sz ∧ d.instr = ins := by
    have hhl : c0TextHws.length = 1312 := c0TextHws_length
    have hi : core₀.pc.toNat / 2 < c0TextHws.length := by have := hp0.2.1; omega
    have hev : core₀.pc.toNat % 2 = 0 := hp0.1
    have hFH : bioFetchHalf 0 sh₀ core₀.pc = readU16LE c0TextBytes core₀.pc.toNat := by
      have hEq := readU16LE_c0TextBytes hi
      have h2i : 2 * (core₀.pc.toNat / 2) = core₀.pc.toNat := by omega
      rw [h2i] at hEq
      -- Extract from `hrel₀.codeEq`
      have hRB : ∀ k, core₀.pc.toNat + k < 0xa40 →
          bioReadByte 0 sh₀ (core₀.pc + BitVec.ofNat 32 k) =
            (byteAt c0TextBytes (core₀.pc.toNat + k)).toBitVec := fun k hk => by
        have ha : core₀.pc + BitVec.ofNat 32 k = 0#32 + BitVec.ofNat 32 (core₀.pc.toNat + k) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [ha]; exact hrel₀.codeEq.2.2 (core₀.pc.toNat + k) (by omega)
      have hHalf : bioReadHalf 0 sh₀ core₀.pc =
          bioReadByte 0 sh₀ (core₀.pc + 1#32) ++ bioReadByte 0 sh₀ core₀.pc := by
        have hw : bioReadWord32 0 sh₀ (core₀.pc + 1#32) = bioReadWord32 0 sh₀ core₀.pc := by
          unfold bioReadWord32 routeAddr
          rw [show (core₀.pc + 1#32) &&& ~~~3#32 = core₀.pc &&& ~~~3#32 by wnf_omega]
        have h1 : core₀.pc.getLsbD 1 = decide ((core₀.pc.toNat / 2) % 2 = 1) := by
          simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
        have hl0 : (core₀.pc.extractLsb' 0 2).toNat = if core₀.pc.getLsbD 1 then 2 else 0 := by
          rw [h1]; simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
          by_cases hb : (core₀.pc.toNat / 2) % 2 = 1 <;> simp [hb] <;> omega
        have hl1 : ((core₀.pc + 1#32).extractLsb' 0 2).toNat =
            if core₀.pc.getLsbD 1 then 3 else 1 := by
          rw [h1]; have := core₀.pc.isLt
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add, Nat.shiftRight_zero]
          by_cases hb : (core₀.pc.toNat / 2) % 2 = 1 <;> simp [hb] <;> omega
        unfold bioReadHalf bioReadByte; rw [hw, hl0, hl1]
        cases core₀.pc.getLsbD 1 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; wnf_omega)
      have hRB0 : bioReadByte 0 sh₀ core₀.pc = (byteAt c0TextBytes core₀.pc.toNat).toBitVec := by
        simpa using hRB 0 (by omega)
      unfold bioFetchHalf readU16LE
      rw [hHalf, show core₀.pc + 1#32 = core₀.pc + BitVec.ofNat 32 1 from rfl,
        hRB 1 (by omega), hRB0]
    unfold fetchDecode at hfd
    have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
    simp only [hin, ↓reduceIte, hpcNat, h0, Nat.sub_zero, Config.rv32imc, Config.ialign,
      show core₀.pc.toNat % 2 = 0 by omega,
      show core₀.pc.toNat + 2 ≤ c0TextBytes.size by omega] at hfd
    by_cases h32 : ((readU16LE c0TextBytes core₀.pc.toNat).extractLsb' 0 2 == 3#2) = true
    · simp only [h32, ↓reduceIte] at hfd
      split at hfd
      · rename_i h4
        have hFW : bioFetchWord32 0 sh₀ core₀.pc = readU32LE c0TextBytes core₀.pc.toNat := by
          have hRB : ∀ k, core₀.pc.toNat + k < 0xa40 →
              bioReadByte 0 sh₀ (core₀.pc + BitVec.ofNat 32 k) =
                (byteAt c0TextBytes (core₀.pc.toNat + k)).toBitVec := fun k hk => by
            have ha : core₀.pc + BitVec.ofNat 32 k =
                0#32 + BitVec.ofNat 32 (core₀.pc.toNat + k) := by
              apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            rw [ha]; exact hrel₀.codeEq.2.2 (core₀.pc.toNat + k) (by omega)
          have hRB0 : bioReadByte 0 sh₀ core₀.pc =
              (byteAt c0TextBytes core₀.pc.toNat).toBitVec := by
            simpa using hRB 0 (by omega)
          have hHalf : ∀ a : BitVec 32, a.getLsbD 0 = false →
              bioReadHalf 0 sh₀ a =
                bioReadByte 0 sh₀ (a + 1#32) ++ bioReadByte 0 sh₀ a := fun a ha => by
            have hw : bioReadWord32 0 sh₀ (a + 1#32) = bioReadWord32 0 sh₀ a := by
              unfold bioReadWord32 routeAddr
              rw [show (a + 1#32) &&& ~~~3#32 = a &&& ~~~3#32 by wnf_omega]
            have h0a : a.toNat % 2 = 0 := by
              simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at ha; omega
            have h1 : a.getLsbD 1 = decide ((a.toNat / 2) % 2 = 1) := by
              simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
            have hl0 : (a.extractLsb' 0 2).toNat = if a.getLsbD 1 then 2 else 0 := by
              rw [h1]; simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
              by_cases hb : (a.toNat / 2) % 2 = 1 <;> simp [hb] <;> omega
            have hl1 : ((a + 1#32).extractLsb' 0 2).toNat = if a.getLsbD 1 then 3 else 1 := by
              rw [h1]; have := a.isLt
              simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add,
                Nat.shiftRight_zero]
              by_cases hb : (a.toNat / 2) % 2 = 1 <;> simp [hb] <;> omega
            unfold bioReadHalf bioReadByte; rw [hw, hl0, hl1]
            cases a.getLsbD 1 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; wnf_omega)
          have he2 : (core₀.pc + 2#32).getLsbD 0 = false := by have := hrel₀.pcEven; wnf_bv
          unfold bioFetchWord32 readU32LE
          rw [hHalf core₀.pc hrel₀.pcEven, hHalf (core₀.pc + 2#32) he2,
            show core₀.pc + 2#32 + 1#32 = core₀.pc + BitVec.ofNat 32 3 by wnf_omega,
            show core₀.pc + 2#32 = core₀.pc + BitVec.ofNat 32 2 from rfl,
            show core₀.pc + 1#32 = core₀.pc + BitVec.ofNat 32 1 from rfl,
            hRB 3 (by omega), hRB 2 (by omega), hRB 1 (by omega), hRB0]
          wnf_bv
        unfold bioDecode at hdec; simp only [hFH, hFW, h32, ↓reduceIte] at hdec
        cases hd32 : decode32 .RV32 (readU32LE c0TextBytes core₀.pc.toNat) with
        | none => rw [hd32] at hfd; cases hfd
        | some ins0 =>
          rw [hd32] at hfd hdec; dsimp only [Config.hasExt32] at hfd; cases hfd
          dsimp only at hdec
          cases hs0 : isBioSupportedOp ins.op <;> rw [hs0] at hdec
          · cases hdec
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdec
            subst hdec; exact ⟨rfl, rfl⟩
      · cases hfd
    · simp only [h32, Bool.false_eq_true, ↓reduceIte] at hfd
      unfold bioDecode at hdec; rw [hFH, Bool.eq_false_iff.mpr h32] at hdec
      cases hd16 : decode16 .RV32 (readU16LE c0TextBytes core₀.pc.toNat) with
      | none => rw [hd16] at hfd; cases hfd
      | some ins0 =>
        rw [hd16] at hfd hdec; dsimp only at hfd hdec; cases hfd
        cases hs0 : isBioSupportedOp ins.op <;> rw [hs0] at hdec
        · cases hdec
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdec
          subst hdec; exact ⟨rfl, rfl⟩
  rw [stepCore_eq_clean_of_wellFormed 0 core₀ sh₀ {} hrel₀.notTrapped hrel₀.noPending
    (by rwa [hpcAl]) hwf]
  have hDevExt : ∀ c' sh' rd w, (applyDeviceWrite c' sh' rd w).2.extMem = sh'.extMem :=
    fun _ _ rd _ => by cases rd <;> rfl
  unfold stepCoreCleanOp
  cases checkArchReadBlock core₀ sh₀ d.instr.op with
  | some _ => rfl
  | none =>
    dsimp only
    have hM : ∀ nextPc wbVal? shM,
        execBioDatapathOp 0 (popMaskedFifos sh₀ (archFifoRdMask d.instr.op))
          (archEvalRegs 0 core₀ sh₀ {} d.instr.op) (core₀.pc &&& ~~~1#32)
          d.instr.op d.size (opArchRd d.instr.op) = some (nextPc, wbVal?, shM) →
        shM.extMem = sh₀.extMem := by
      intro nextPc wbVal? shM hdp
      letI : Kraken.Labels := ⟨fun _ => none⟩
      have hPopExt : (popMaskedFifos sh₀ (archFifoRdMask d.instr.op)).extMem = sh₀.extMem := rfl
      have hStoreLoc : ∀ rs2 dst,
          (d.instr.op = .SB rs2 dst ∨ d.instr.op = .SH rs2 dst ∨ d.instr.op = .SW rs2 dst) →
          (dst.eval (archEvalRegs 0 core₀ sh₀ {} d.instr.op)
            ⟨Int64.ofBitVec ((core₀.pc &&& ~~~1#32).zeroExtend 64),
             Int64.ofBitVec ((((core₀.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&&
               ~~~1#32).zeroExtend 64)⟩).toNat < 0x1000 := by
        intro rs2 dst hst
        have hopSc : opUsesOnlyRv32eScratchRegs d.instr.op = true :=
          ((Bool.and_eq_true _ _).mp hbio).2
        have hbaseSc : isRv32eScratchReg dst.base = true := by
          rcases hst with h | h | h <;>
            (rw [h] at hopSc; unfold opUsesOnlyRv32eScratchRegs at hopSc;
             simp only [opSrcRegs, Bool.and_eq_true] at hopSc; exact hopSc.1.2)
        have hReadSc : ∀ r : Reg, isRv32eScratchReg r = true →
            readBioReg 0 core₀ sh₀ {} r = ks₀.data.regs.get r := fun r hr => by
          by_cases h16 : r.toNat < 16
          · have hrg : readBioReg 0 core₀ sh₀ {} r = core₀.regs.get r := by
              cases r <;> first | rfl | exact absurd h16 (by decide)
            rw [hrg]; exact (hrel₀.regsEq r h16).symm
          · cases r with
            | x26 => exact hrel₀.x26Eq.symm
            | x27 => exact hrel₀.x27Eq.symm
            | _ => first | exact absurd (by decide) h16 | exact absurd hr (by decide)
        have hbaseEq : (archEvalRegs 0 core₀ sh₀ {} d.instr.op).get dst.base =
            ks₀.data.regs.get dst.base := by
          have hsrc : opSrcRegs d.instr.op = (some dst.base, some rs2) := by
            rcases hst with h | h | h <;> simp [h, opSrcRegs]
          unfold archEvalRegs; rw [hsrc]; dsimp only
          by_cases h16b : dst.base.toNat ≥ 16
          · have hne0 : dst.base ≠ .x0 := fun h => by rw [h] at h16b; exact absurd h16b (by decide)
            by_cases heq : rs2 = dst.base
            · subst heq; rw [ite_eq_left h16b, RegFile.get_set_same _ hne0, hReadSc _ hbaseSc]
            · by_cases h16_2 : rs2.toNat ≥ 16
              · rw [ite_eq_left h16_2, RegFile.get_set_of_ne _ heq, ite_eq_left h16b,
                  RegFile.get_set_same _ hne0, hReadSc _ hbaseSc]
              · rw [ite_eq_right h16_2, ite_eq_left h16b, RegFile.get_set_same _ hne0,
                  hReadSc _ hbaseSc]
          · by_cases heq : rs2 = dst.base
            · subst heq; rw [ite_eq_right h16b, ite_eq_right h16b,
                BioRegs.toRegFile_get_lt16 _ (by omega), (hrel₀.regsEq _ (by omega)).symm]
            · by_cases h16_2 : rs2.toNat ≥ 16
              · rw [ite_eq_left h16_2, RegFile.get_set_of_ne _ heq, ite_eq_right h16b,
                  BioRegs.toRegFile_get_lt16 _ (by omega), (hrel₀.regsEq _ (by omega)).symm]
              · rw [ite_eq_right h16_2, ite_eq_right h16b,
                  BioRegs.toRegFile_get_lt16 _ (by omega), (hrel₀.regsEq _ (by omega)).symm]
        have hNextPcEq : (((core₀.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32) =
            (ks₀.pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz := by
          rw [hpcAl, hszM, hrel₀.pcEq]
          have hsz24 : sz = 2 ∨ sz = 4 := by have := (bioDecode_spec hdec).2.2.1; omega
          have := hrel₀.pcEven
          rcases hsz24 with rfl | rfl <;> wnf_omega
        have hme : dst.eval (archEvalRegs 0 core₀ sh₀ {} d.instr.op)
            ⟨Int64.ofBitVec ((core₀.pc &&& ~~~1#32).zeroExtend 64),
             Int64.ofBitVec ((((core₀.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&&
               ~~~1#32).zeroExtend 64)⟩ =
            dst.eval ks₀.data.regs
              ⟨ks₀.pc, Int64.ofBitVec (((ks₀.pc.toBitVec.setWidth 32) +
                BitVec.ofNat 32 sz).zeroExtend 64)⟩ := by
          unfold MemExpr.eval; rw [hbaseEq, hNextPcEq, hpcAl, ← hrel₀.pcEq]
        rw [hme]
        have hexec' : effectsReach ks' (execDecoded Config.rv32imc ks₀ sz d.instr .done) :=
          hinsM ▸ hexec
        unfold execDecoded Instr.interp at hexec'
        have hReqE : ∀ (a n : BitVec 32) (k : Unit → Effects 32),
            effectsReach ks' (Kraken.require_access Kraken.Effects.require_write_access a n k) →
            effectsReach ks' (k ()) := fun a n k hr => by
          unfold Kraken.require_access at hr; dsimp only at hr; split at hr <;> exact hr
        rcases hst with h | h | h <;>
          (rw [h] at hexec'
           unfold effectsReach Operation.interp MachineData.store at hexec'
           dsimp only [MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits] at hexec'
           split at hexec'
           · cases hexec'
           · have hr2 := hReqE _ _ _ hexec'
             cases hld : Mem.loadInt ks₀.data.dmem _ _ with
             | none => rw [hld] at hr2; cases hr2
             | some _ => exact hloc₀ _ (mem_loadInt_some_mem' (by decide) hld))
      have hReqL : ∀ {ctor a n k},
          (∀ sp c, effLocalStores (c ()) → effLocalStores (ctor sp c)) →
          effLocalStores (k ()) →
          effLocalStores (Kraken.require_access ctor a n k) := fun hc hk => by
        unfold Kraken.require_access; dsimp only; split
        · exact hc _ _ hk
        · exact hc _ _ (hc _ _ hk)
      have hWrExt : ∀ s0 a w strb, a.toNat < 0x1000 →
          (bioWriteMasked 0 s0 a w strb).extMem = s0.extMem :=
        fun s0 a _ _ ha => by
          have htop : ((a &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
          unfold bioWriteMasked routeAddr; dsimp only; rw [htop]; rfl
      unfold execBioDatapathOp at hdp; dsimp only at hdp
      cases heff : evalBioEffects 0 (popMaskedFifos sh₀ (archFifoRdMask d.instr.op)) _ with
      | some res =>
        rcases res with ⟨st', sh'⟩; rw [heff] at hdp; cases hdp
        refine (evalBioEffects_extMem_of_local 0 _ _ ?_ heff).trans hPopExt
        cases hop : d.instr.op with
        | SB rs2 dst =>
          have hL := hStoreLoc rs2 dst (Or.inl hop); rw [hop] at hL
          dsimp only [Operation.interp, MachineData.store, Config.bits, Xlen.bits]
          split
          · exact trivial
          · refine hReqL (fun _ _ h => h) ?_
            cases Mem.loadInt (∅ : Mem 32) _ _
            · exact ⟨hL, fun _ => trivial⟩
            · exact trivial
        | SH rs2 dst =>
          have hL := hStoreLoc rs2 dst (Or.inr (Or.inl hop)); rw [hop] at hL
          dsimp only [Operation.interp, MachineData.store, Config.bits, Xlen.bits]
          split
          · exact trivial
          · refine hReqL (fun _ _ h => h) ?_
            cases Mem.loadInt (∅ : Mem 32) _ _
            · exact ⟨hL, fun _ => trivial⟩
            · exact trivial
        | SW rs2 dst =>
          have hL := hStoreLoc rs2 dst (Or.inr (Or.inr hop)); rw [hop] at hL
          dsimp only [Operation.interp, MachineData.store, Config.bits, Xlen.bits]
          split
          · exact trivial
          · refine hReqL (fun _ _ h => h) ?_
            cases Mem.loadInt (∅ : Mem 32) _ _
            · exact ⟨hL, fun _ => trivial⟩
            · exact trivial
        | LB _ _ | LBU _ _ | LH _ _ | LHU _ _ | LW _ _ =>
          dsimp only [Operation.interp, MachineData.load, MachineData.setReg, Config.bits,
            Xlen.bits]
          split
          · exact trivial
          · refine hReqL (fun _ _ h => h) ?_
            cases Mem.loadInt (∅ : Mem 32) _ _
            · exact fun _ _ => trivial
            · exact trivial
        | LUI _ _ | AUIPC _ _ | JAL _ _ | JALR _ _ _
        | BEQ _ _ _ | BNE _ _ _ | BLT _ _ _ | BGE _ _ _ | BLTU _ _ _ | BGEU _ _ _
        | ADDI _ _ _ | SLTI _ _ _ | SLTIU _ _ _ | XORI _ _ _ | ORI _ _ _ | ANDI _ _ _
        | SLLI _ _ _ | SRLI _ _ _ | SRAI _ _ _
        | ADD _ _ _ | SUB _ _ _ | SLL _ _ _ | SLT _ _ _ | SLTU _ _ _
        | XOR _ _ _ | SRL _ _ _ | SRA _ _ _ | OR _ _ _ | AND _ _ _
        | MUL _ _ _ | MULH _ _ _ | MULHSU _ _ _ | MULHU _ _ _ | FENCE _ _ =>
          dsimp only [Operation.interp, MachineData.setReg, Config.bits, Xlen.bits]
          repeat split
          all_goals exact trivial
        | _ => rw [hop] at hsup; cases hsup
      | none =>
        rw [heff] at hdp
        cases hop : d.instr.op with
        | SH rs2 dst =>
          have hL := hStoreLoc rs2 dst (Or.inr (Or.inl hop)); rw [hop] at hL hdp
          simp only [execMisalignedFallback, Option.some.injEq, Prod.mk.injEq] at hdp
          rcases hdp with ⟨_, _, rfl⟩; exact (hWrExt _ _ _ _ hL).trans hPopExt
        | SW rs2 dst =>
          have hL := hStoreLoc rs2 dst (Or.inr (Or.inr hop)); rw [hop] at hL hdp
          simp only [execMisalignedFallback, Option.some.injEq, Prod.mk.injEq] at hdp
          rcases hdp with ⟨_, _, rfl⟩; exact (hWrExt _ _ _ _ hL).trans hPopExt
        | _ =>
          rw [hop] at hdp; simp only [execMisalignedFallback] at hdp; cases hdp <;> exact hPopExt
    cases hdp : execBioDatapathOp 0 (popMaskedFifos sh₀ (archFifoRdMask d.instr.op))
        (archEvalRegs 0 core₀ sh₀ {} d.instr.op) (core₀.pc &&& ~~~1#32)
        d.instr.op d.size (opArchRd d.instr.op) with
    | none => rfl
    | some res =>
      rcases res with ⟨nextPc, wbVal?, shM⟩
      have hMeq := hM nextPc wbVal? shM hdp
      cases opArchRd d.instr.op <;> cases wbVal? <;> try exact hMeq
      dsimp only; cases checkWriteBlock shM {} _ with
      | none => dsimp only; rw [hDevExt, hMeq]
      | some _ => dsimp only; split <;> first | exact hMeq | rfl

/-- Lift a single `byteStepCT` step at a `C0PurePc` PC directly to `CoreIoExec` +
`BioKrakenRelScratch` on `c0TextBytes`. -/
theorem coreIoExec_of_c0_pure_step {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {ks₀ : MachineState 32} {k₀ : LeakTrace 32} {midP : MachineStateCT 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 0 c0TextBytes 0#32 core₀ sh₀ ks₀)
    (hloc₀ : BioLocalSramDom ks₀.data.dmem)
    (hp0 : C0PurePc core₀.pc)
    (hstep : byteStepCT Config.rv32imc CtProfile.bao1x c0TextBytes 0#32 ⟨ks₀, k₀⟩ midP) :
    let Δ := byteStepDelta Config.rv32imc CtProfile.bao1x c0TextBytes 0#32 ks₀
    ∃ core₁ sh₁ ks₁,
      (∀ clk : BitVec 30, CoreIoExec 0 core₀ sh₀ [clk] core₁ sh₁ [] [core₀.pc]) ∧
      fetchPcsOfLeak Δ = [core₀.pc] ∧
      BioKrakenRelScratch 0 c0TextBytes 0#32 core₁ sh₁ ks₁ ∧
      BioLocalSramDom ks₁.data.dmem ∧
      midP ⟨ks₁, k₀ ++ Δ⟩ ∧
      (∀ a : BitVec 32, a ∈ ks₁.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 0 ks₀.data.dmem sh₀ sh₁ := by
  have hsz : c0TextBytes.size = 0xa40 := c0TextBytes_size
  have hpcNat : ks₀.pc.toUInt64.toNat = core₀.pc.toNat := by rw [hrel₀.pcEq]; wnf_omega
  have hin : pcInImage 0#32 c0TextBytes.size ks₀.pc := by
    have := hp0.2.1; have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
    exact ⟨by omega, by omega, by omega⟩
  have hstep1 : byteStep1 Config.rv32imc c0TextBytes 0#32 ks₀
      (fun ms' => midP ⟨ms', k₀ ++
        byteStepDelta Config.rv32imc CtProfile.bao1x c0TextBytes 0#32 ks₀⟩) :=
    (byteStepCT_iff_byteStep1_delta ..).mp hstep
  obtain ⟨d, hdec, hbio, hng⟩ := bioDecode_pure_of_c0PurePc hrel₀ hp0
  have hsim := stepCore_simulates_byteStep1_scratch (env := {}) hrel₀ hin hstep1
    (by rw [hdec]; exact hbio)
  have hext := stepCore_extMem_eq_of_c0Pure hrel₀ hloc₀ hp0 hstep1
  obtain ⟨_, hr1, _⟩ := byteStepRel_exists hstep1
  have hΔpc : fetchPcsOfLeak (byteStepDelta Config.rv32imc CtProfile.bao1x c0TextBytes 0#32 ks₀) =
      [core₀.pc] := by
    rw [fetchPcsOfLeak_byteStepDelta_inImage hin hr1, hrel₀.pcEq]; congr 1; wnf_omega
  have hpcAl : core₀.pc &&& ~~~1#32 = core₀.pc := by have := hrel₀.pcEven; wnf_omega
  rcases hst : stepCore 0 core₀ sh₀ {} with ⟨c1, sh1, st1⟩
  dsimp only at hsim hext; rw [hst] at hsim hext
  rcases hsim with ⟨rfl, hfif, hgp, hevb, hfev, hflt, hirq, him, hoff, ks1, hdom1, hrel1, hmid1⟩
  have hirr : ∀ env, stepCore 0 core₀ sh₀ env = (c1, sh1, .stepped) := fun env => by
    rw [← hst]
    exact stepCore_env_irrelevant_of_pureRv32eScratch 0 core₀ sh₀ env {}
      hrel₀.notTrapped hrel₀.noPending (by rwa [hpcAl]) hbio
  have hnoq : NoQuantumAccess 0 core₀ sh₀ :=
    noQuantumAccess_of_stepCore_nonQuantum 0 core₀ sh₀ 0#30
      (by rw [hirr]; intro h; cases h) (by rw [hirr]; intro h; cases h)
  have hnog : BioCoreGpioIrrel 0 core₀ sh₀ :=
    bioCoreGpioIrrel_of_noGpioAccess (noGpioAccess_of_bioInstr hrel₀.notTrapped hrel₀.noPending
      (by rwa [hpcAl]) hng)
  exact ⟨c1, sh1, ks1, fun clk =>
    CoreIoExec.single (by rw [hirr]; exact ⟨rfl, rfl⟩) hrel₀.notTrapped hnoq hnog
      ⟨hfif, hevb, hfev, hext, hflt, hirq⟩ hgp him,
    hΔpc, hrel1, fun a ha => hloc₀ a ((hdom1 a).mp ha), hmid1, hdom1, hoff⟩

/-- **Multi-Step Pure `CTByteSem` (`CtProfile.bao1x`) → `CoreIoExec` Lifter:**
Lifts ANY `Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0TextBytes 0#32)` whose
fetched PC trace `fetchPcsOfLeak L` consists of `C0PurePc` instructions directly into
`CoreIoExec 0` (preserving `BioKrakenRelScratch 0 c0TextBytes 0#32` and `bioOffDmemPreserved`). -/
theorem coreIoExec_of_c0_pure_ev {ra : Int64}
    {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {ks₀ : MachineState 32} {k₀ L : LeakTrace 32} {P : MachineState 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 0 c0TextBytes 0#32 core₀ sh₀ ks₀)
    (hloc₀ : BioLocalSramDom ks₀.data.dmem)
    (hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0TextBytes 0#32)
      (fun st => st.ms.pc = ra ∧ P st.ms ∧ st.leak = k₀ ++ L) ⟨ks₀, k₀⟩)
    (hpure : ∀ pc ∈ fetchPcsOfLeak L, C0PurePc pc) :
    ∃ core' sh' ks',
      (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak L).length →
        CoreIoExec 0 core₀ sh₀ clks core' sh' [] (fetchPcsOfLeak L)) ∧
      BioKrakenRelScratch 0 c0TextBytes 0#32 core' sh' ks' ∧
      ks'.pc = ra ∧ P ks' ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 0 ks₀.data.dmem sh₀ sh' := by
  have hAux : ∀ {st₀ : MachineStateCT 32} {Q : MachineStateCT 32 → Prop},
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0TextBytes 0#32) Q st₀ →
      ∀ (core₀ : BioCoreState) (sh₀ : BioSharedState) (ks₀ : MachineState 32) (k₀ : LeakTrace 32),
        st₀ = ⟨ks₀, k₀⟩ →
        BioKrakenRelScratch 0 c0TextBytes 0#32 core₀ sh₀ ks₀ →
        BioLocalSramDom ks₀.data.dmem →
        (∀ st L', Q st → st.leak = k₀ ++ L' → ∀ pc ∈ fetchPcsOfLeak L', C0PurePc pc) →
        ∃ (L' : LeakTrace 32) (core' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
          (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak L').length →
            CoreIoExec 0 core₀ sh₀ clks core' sh' [] (fetchPcsOfLeak L')) ∧
          BioKrakenRelScratch 0 c0TextBytes 0#32 core' sh' ks' ∧
          Q ⟨ks', k₀ ++ L'⟩ ∧
          (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
          bioOffDmemPreserved 0 ks₀.data.dmem sh₀ sh' := by
    intro st₀ Q hev'
    induction hev' with
    | done st hq =>
      intro core₀ sh₀ ks₀ k₀ hEq hrel hloc _
      cases hEq
      exact ⟨[], core₀, sh₀, ks₀,
        (fun clks hlen => by
          cases clks with | nil => exact CoreIoExec.refl 0 core₀ sh₀ | cons _ _ => cases hlen),
        hrel, by simpa using hq, fun _ => Iff.rfl,
        ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
    | step st midP hstep hnext ih =>
      intro core₀ sh₀ ks₀ k₀ hEq hrel hloc hQpure
      cases hEq
      by_cases hin : pcInImage 0#32 c0TextBytes.size ks₀.pc
      · have hstep1 : byteStep1 Config.rv32imc c0TextBytes 0#32 ks₀
            (fun ms' => midP ⟨ms', k₀ ++
              byteStepDelta Config.rv32imc CtProfile.bao1x c0TextBytes 0#32 ks₀⟩) :=
          (byteStepCT_iff_byteStep1_delta ..).mp hstep
        obtain ⟨ks1', hr1, hmid1'⟩ := byteStepRel_exists hstep1
        have hΔpc :
            fetchPcsOfLeak (byteStepDelta Config.rv32imc CtProfile.bao1x c0TextBytes 0#32 ks₀) =
            [core₀.pc] := by
          rw [fetchPcsOfLeak_byteStepDelta_inImage hin hr1, hrel.pcEq]; congr 1; wnf_omega
        have hExEnd : ∀ {st1 : MachineStateCT 32} {R : MachineStateCT 32 → Prop},
            Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0TextBytes 0#32) R st1 →
            ∃ stf Lf, R stf ∧ stf.leak = st1.leak ++ Lf := by
          intro st1 R he
          induction he with
          | done s hr => exact ⟨s, [], hr, by simp⟩
          | step s mp hs _ ih2 =>
            obtain ⟨s', _, hmp'⟩ := byteStepRel_exists ((byteStepCT_iff_byteStep1_delta ..).mp hs)
            obtain ⟨stf, Lf, hrf, hlk⟩ := ih2 _ hmp'
            exact ⟨stf, byteStepDelta Config.rv32imc CtProfile.bao1x c0TextBytes 0#32 s.ms ++ Lf,
              hrf, by simpa [List.append_assoc] using hlk⟩
        obtain ⟨stf, Lf, hQf, hLkf⟩ := hExEnd (hnext _ hmid1')
        let Δ := byteStepDelta Config.rv32imc CtProfile.bao1x c0TextBytes 0#32 ks₀
        have hpAll := hQpure stf (Δ ++ Lf) hQf (by simpa [Δ, List.append_assoc] using hLkf)
        have hp0 : C0PurePc core₀.pc :=
          hpAll core₀.pc (by rw [fetchPcsOfLeak_append, hΔpc]; exact List.mem_cons_self ..)
        obtain ⟨c1, sh1, ks1, hIo1, hΔ1, hrel1, hloc1, hmid1, hdom1, hoff1⟩ :=
          coreIoExec_of_c0_pure_step hrel hloc hp0 hstep
        have hflt1 : sh1.filter = sh₀.filter := (hIo1 0#30).comm_eq.2.2.2.2.1
        obtain ⟨L', core', sh', ks', hExec', hrel', hQ', hdom', hoff'⟩ :=
          ih ⟨ks1, k₀ ++ Δ⟩ hmid1 c1 sh1 ks1 (k₀ ++ Δ) rfl hrel1 hloc1
            (fun st L1 hq hlk pc hpc =>
              hQpure st (Δ ++ L1) hq (by simpa [List.append_assoc] using hlk) pc
                (by rw [fetchPcsOfLeak_append]; exact List.mem_append_right _ hpc))
        refine ⟨Δ ++ L', core', sh', ks', fun clks hcl => ?_, hrel',
          by simpa [List.append_assoc] using hQ', fun a => (hdom' a).trans (hdom1 a),
          ⟨fun a hna hf =>
            (hoff'.1 a (fun h => hna ((hdom1 a).mp h)) (hflt1 ▸ hf)).trans (hoff1.1 a hna hf),
           fun w hw =>
            (hoff'.2.1 w fun k hk hm => hw k hk ((hdom1 _).mp hm)).trans (hoff1.2.1 w hw),
           fun w hw =>
            (hoff'.2.2 w fun k hk hm => hw k hk ((hdom1 _).mp hm)).trans (hoff1.2.2 w hw)⟩⟩
        rw [fetchPcsOfLeak_append, hΔ1] at hcl ⊢
        cases clks with
        | nil => simp at hcl
        | cons clk rest =>
          simpa using (hIo1 clk).trans (hExec' rest (by simp at hcl; exact hcl))
      · have hΔnil : byteStepDelta Config.rv32imc CtProfile.bao1x c0TextBytes 0#32 ks₀ = [] := by
          unfold byteStepDelta fetchDecode; simp [hin]
        have hmid : midP ⟨ks₀, k₀⟩ := by
          have hs1 := (byteStepCT_iff_byteStep1_delta ..).mp hstep
          unfold byteStep1 stepB at hs1
          simp only [hin, ↓reduceIte, Kraken.Effects.All, hΔnil, List.append_nil] at hs1
          exact hs1
        exact ih ⟨ks₀, k₀⟩ hmid core₀ sh₀ ks₀ k₀ rfl hrel hloc hQpure
  obtain ⟨L', core', sh', ks', hExec, hrel', ⟨hpc', hP', hLk⟩, hdom', hoff'⟩ :=
    hAux hev core₀ sh₀ ks₀ k₀ rfl hrel₀ hloc₀
      (fun st L1 ⟨_, _, hlk⟩ hlk1 => by
        have hEq : L1 = L := List.append_cancel_left (hlk1.symm.trans hlk)
        exact hEq ▸ hpure)
  have hLeq : L' = L := List.append_cancel_left hLk
  subst hLeq
  exact ⟨core', sh', ks', hExec, hrel', hpc', hP', hdom', hoff'⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio
