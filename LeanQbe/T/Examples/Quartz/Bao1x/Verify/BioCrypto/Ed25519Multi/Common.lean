/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.BioMachine
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.System
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Asm
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.KrakenBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.ImageDataEd25519
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.StaticCerts
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.Curve25519Math
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.Safely
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.LiveRank
public import LeanQbe.T.Examples.Crypto.Ed25519.Spec
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.ProgCommon
import Kraken.RISCV.Regs

/-!
# Shared Real-ISA, Image-Loading, Scratch-Lift & Ed25519 Comb Foundations (`Ed25519Multi.Common`)

Shared infrastructure for Stage 5b assembly-level per-core and multi-core `BioSystem`
verification of `ed25519_3bio` (3 binaries) and `ed25519_4bio` (4 Phase-A binaries):
1. Canonical `BioCryptoImage` → `BioIsa.Imem` loading (`bioCryptoImageWords`,
   `bioCryptoImageToImem`, `bioCryptoImemLoaded`) with `O(1)` halfword/word fetch and
   4-byte-aligned `.rodata` read theorems.
2. Pure-`BioIsa` single-step and multi-step helpers for `_start`, RV32C `c.mv` FIFO/event
   instructions, `c.j +0` parking loops, `0x0000` halt traps, and Quartz `qPicoRv32` stream
   refinement (`qPicoRv32_lift_bioCoreSteps`).
3. Pure Ed25519 2×6-comb (`w=6, t=2, d=22`) scalar reconstruction, projective-negation
   invariance, coordinate-split `pt_dbl` equivalence, 8-word ↔ 32-byte FIFO encoding, and
   590-step SafeGCD inversion bridge to `Ed25519.edScalarmultBaseSpec`.

Zero `Kraken.RISCV.*` or `BioKrakenRel*` types appear in any public theorem signature.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519Multi

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Crypto.Ed25519

@[expose] public section

/-! ## 1. Canonical `BioCryptoImage` → `BioIsa.Imem` Loader & Fetch Theorems -/

/-- Full `.text` + zero-padding halfword stream of a linked `BioCryptoImage`. -/
def bioCryptoTextPaddedHalfwords (img : BioCryptoImage) : List (BitVec 16) :=
  img.textHalfwords ++ List.replicate (img.padBytes / 2) 0x0000#16

/-- Pack an even-length list of little-endian 16-bit halfwords into 32-bit words. -/
def packHalfwordsLE : List (BitVec 16) → List (BitVec 32)
  | [] => []
  | [lo] => [0x0000#16 ++ lo]
  | lo :: hi :: rest => (hi ++ lo) :: packHalfwordsLE rest

/-- Complete 32-bit word image (`0..imageBytes/4 - 1`) loaded into a core's 4 KiB local SRAM. -/
def bioCryptoImageWords (img : BioCryptoImage) : List (BitVec 32) :=
  packHalfwordsLE (bioCryptoTextPaddedHalfwords img) ++ img.rodataWords

/-- Load a linked `BioCryptoImage` into a fresh `BioIsa.Imem` starting at word `0`. -/
def bioCryptoImageToImem (img : BioCryptoImage) : Imem :=
  ({} : Imem).loadWords 0#10 (bioCryptoImageWords img)

/-- Predicate asserting that `im : Imem` holds every 32-bit word of `img` at `0..len-1`. -/
def bioCryptoImemLoaded (img : BioCryptoImage) (im : Imem) : Prop :=
  let ws := bioCryptoImageWords img
  ∀ (i : Nat) (h : i < ws.length), im.readWord (BitVec.ofNat 10 i) = ws[i]

/-- Read 8 consecutive 32-bit little-endian words starting at word index `baseWord` in `im`. -/
def readImem8 (im : Imem) (baseWord : Nat) : List (BitVec 32) :=
  (List.range 8).map fun k => im.readWord (BitVec.ofNat 10 (baseWord + k))

/-- Read 8 consecutive 32-bit little-endian words starting at byte address `baseAddr`. -/
def bioRead8 (cid : CoreId) (sh : BioSharedState) (baseAddr : BitVec 32) : List (BitVec 32) :=
  (List.range 8).map fun k => bioReadWord32 cid sh (baseAddr + BitVec.ofNat 32 (4 * k))

/-- Extract the halfword slice `[base, base + lenBytes)` from `img.textHalfwords`. -/
def bioSliceHalfwords (img : BioCryptoImage) (base lenBytes : Nat) : List (BitVec 16) :=
  (img.textHalfwords.drop (base / 2)).take (lenBytes / 2)

end

private theorem packHalfwordsLE_length :
    ∀ hws : List (BitVec 16), (packHalfwordsLE hws).length = (hws.length + 1) / 2
  | [] => rfl
  | [_] => by simp [packHalfwordsLE]
  | _ :: _ :: rest => by
    simp only [packHalfwordsLE, List.length_cons, packHalfwordsLE_length rest]
    omega

private theorem packHalfwordsLE_getElem :
    ∀ (hws : List (BitVec 16)) (i : Nat) (h : 2 * i + 1 < hws.length),
      (packHalfwordsLE hws)[i]'(by
          rw [packHalfwordsLE_length]
          omega) =
        hws[2 * i + 1] ++ hws[2 * i]
  | [], _, h | [_], _, h => by simp at h
  | _ :: _ :: _, 0, _ => rfl
  | lo :: hi :: rest, i + 1, h => by
    have h' : 2 * i + 1 < rest.length := by
      simp only [List.length_cons] at h
      omega
    have ih := packHalfwordsLE_getElem rest i h'
    change (packHalfwordsLE rest)[i]'(by
        rw [packHalfwordsLE_length]
        omega) =
      (lo :: hi :: rest)[2 * (i + 1) + 1] ++ (lo :: hi :: rest)[2 * (i + 1)]
    rw [ih]
    congr 1 <;> rfl

private theorem wordMem_loadWords_go_other (ws : List (BitVec 32)) :
    ∀ (idx : Nat) (acc : Imem) (_ : idx + ws.length ≤ 1024) (j : Nat) (_ : j < idx),
      (WordMem.loadWords.go 0#10 idx acc ws).readWord (BitVec.ofNat 10 j) =
        acc.readWord (BitVec.ofNat 10 j) := by
  induction ws with
  | nil =>
    intro _ _ _ _ _
    rfl
  | cons w rest ih =>
    intro idx acc hfit j hj
    simp only [WordMem.loadWords.go, BitVec.zero_add, List.length_cons] at hfit ⊢
    rw [ih (idx + 1) _ (by omega) j (by omega)]
    exact WordMem.readWord_writeWord_ne acc (fun heq => by
      have := congrArg BitVec.toNat heq
      simp at this
      omega) w

private theorem wordMem_loadWords_go_get (ws : List (BitVec 32)) :
    ∀ (idx : Nat) (acc : Imem) (_ : idx + ws.length ≤ 1024) (i : Nat) (hi : i < ws.length),
      (WordMem.loadWords.go 0#10 idx acc ws).readWord (BitVec.ofNat 10 (idx + i)) = ws[i] := by
  induction ws with
  | nil =>
    intro _ _ _ _ hi
    cases hi
  | cons w rest ih =>
    intro idx acc hfit i hi
    simp only [WordMem.loadWords.go, BitVec.zero_add, List.length_cons] at hfit hi ⊢
    cases i with
    | zero =>
      simp only [Nat.add_zero]
      rw [wordMem_loadWords_go_other rest (idx + 1) _ (by omega) idx (by omega)]
      exact WordMem.readWord_writeWord_same acc _ w
    | succ k =>
      rw [show idx + (k + 1) = (idx + 1) + k by omega]
      exact ih (idx + 1) _ (by omega) k (by omega)

private theorem bv32_bit1_ofNat_lt4k (pc : Nat) (hlt : pc < 0x1000) :
    (BitVec.ofNat 32 pc).getLsbD 1 = (pc / 2 % 2 == 1) := by
  simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
    Nat.pow_one, Nat.one_and_eq_mod_two, show pc % 2 ^ 32 = pc by omega]
  rcases (by omega : pc / 2 % 2 = 0 ∨ pc / 2 % 2 = 1) with h | h <;> simp [h]

private theorem bv32_extract_lo16 (hi lo : BitVec 16) : (hi ++ lo).extractLsb' 0 16 = lo := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi', decide_true,
    Bool.true_and, Nat.zero_add, ↓reduceIte]

private theorem bv32_extract_hi16 (hi lo : BitVec 16) : (hi ++ lo).extractLsb' 16 16 = hi := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi', decide_true,
    Bool.true_and, show ¬ (16 + i < 16) by omega, ↓reduceIte, show 16 + i - 16 = i by omega]

private theorem bv32_add_even {pc0 : BitVec 32} (heven : pc0 &&& ~~~1#32 = pc0) (k : Nat) :
    (pc0 + BitVec.ofNat 32 (2 * k)) &&& ~~~1#32 = pc0 + BitVec.ofNat 32 (2 * k) := by
  have h0b : pc0.getLsbD 0 = false := by
    have h := congrArg (fun x : BitVec 32 => x.getLsbD 0) heven
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not] at h
    simpa using h.symm
  have hpc0 : pc0.toNat % 2 = 0 := by
    simp only [BitVec.getLsbD, Nat.testBit_zero] at h0b
    rcases (by omega : pc0.toNat % 2 = 0 ∨ pc0.toNat % 2 = 1) with h | h
    · exact h
    · simp [h] at h0b
  have hsum : (pc0 + BitVec.ofNat 32 (2 * k)).toNat % 2 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
  cases i with
  | zero =>
    simp only [BitVec.getLsbD, Nat.testBit_zero, hsum]
    decide
  | succ m =>
    have hpow : 2 ≤ 2 ^ (m + 1) := by
      have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ m + 1)
      omega
    have h1 : (1#32 : BitVec 32).getLsbD (m + 1) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
      rw [Nat.div_eq_of_lt (by omega : 1 % 2 ^ 32 < 2 ^ (m + 1))]
      rfl
    simp only [hi, decide_true, h1, Bool.not_false, Bool.and_true]

private theorem bv32_add_assoc_const (pc0 : BitVec 32) (a b : Nat) :
    pc0 + BitVec.ofNat 32 a + BitVec.ofNat 32 b = pc0 + BitVec.ofNat 32 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp
  omega

private theorem bioDecode_16_irrel (lo : BitVec 16) (w : BitVec 32)
    (h16 : (lo.extractLsb' 0 2 == 3#2) = false) :
    bioDecode lo w = bioDecode lo (0#16 ++ lo) := by
  unfold bioDecode
  simp [h16]

public section

/-- Any `Imem.loadWords 0#10 (bioCryptoImageWords img)` satisfies `bioCryptoImemLoaded img`
provided the image fits within the 4 KiB local SRAM (`≤ 1024` words). -/
theorem bioCryptoImemLoaded_loadWords (img : BioCryptoImage)
    (hfit : (bioCryptoImageWords img).length ≤ 1024) (im : Imem) :
    bioCryptoImemLoaded img (im.loadWords 0#10 (bioCryptoImageWords img)) := fun i hi => by
  unfold WordMem.loadWords
  simpa only [Nat.zero_add] using wordMem_loadWords_go_get _ 0 im (by omega) i hi

/-- `bioCryptoImageToImem img` satisfies `bioCryptoImemLoaded img`. -/
theorem bioCryptoImemLoaded_toImem (img : BioCryptoImage)
    (hfit : (bioCryptoImageWords img).length ≤ 1024) :
    bioCryptoImemLoaded img (bioCryptoImageToImem img) :=
  bioCryptoImemLoaded_loadWords img hfit {}

/-- Exact local-RAM 16-bit halfword fetch from a loaded `BioCryptoImage` at ANY even byte
address `pc` (`pc + 2 ≤ img.textBytes`, handling both `pc % 4 == 0` and `pc % 4 == 2`). -/
theorem fetch_bioCryptoImage_half (cid : CoreId) (img : BioCryptoImage) (sh : BioSharedState)
    (hload : bioCryptoImemLoaded img (sh.imems.get cid))
    (htxt : img.textHalfwords.length * 2 = img.textBytes)
    (hfit : img.textBytes + img.padBytes ≤ 4096)
    (hpad : (img.textBytes + img.padBytes) % 4 = 0)
    (pc : Nat) (heven : pc % 2 = 0) (hpc : pc + 2 ≤ img.textBytes) :
    bioFetchHalf cid sh (BitVec.ofNat 32 pc) =
      img.textHalfwords[pc / 2]'(by omega) := by
  have hpLen : (bioCryptoTextPaddedHalfwords img).length = (img.textBytes + img.padBytes) / 2 := by
    simp [bioCryptoTextPaddedHalfwords]
    omega
  have hwIdx : (BitVec.ofNat 32 pc).extractLsb' 2 10 = BitVec.ofNat 10 (pc / 4) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    omega
  have hreadW : bioReadWord32 cid sh (BitVec.ofNat 32 pc) =
      (bioCryptoTextPaddedHalfwords img)[2 * (pc / 4) + 1]'(by omega) ++
        (bioCryptoTextPaddedHalfwords img)[2 * (pc / 4)]'(by omega) := by
    unfold bioReadWord32
    rw [routeAddr_localRam_of_lt_0x1000 _ _ (by
        simp
        omega), hwIdx]
    dsimp only
    rw [hload (pc / 4) (by
        simp [bioCryptoImageWords, packHalfwordsLE_length]
        omega)]
    simp only [bioCryptoImageWords]
    rw [List.getElem_append_left (by
        rw [packHalfwordsLE_length]
        omega)]
    exact packHalfwordsLE_getElem _ (pc / 4) (by omega)
  have hpadGet : ∀ k (hk : k < img.textHalfwords.length), k = pc / 2 →
      (bioCryptoTextPaddedHalfwords img)[k]'(by omega) = img.textHalfwords[pc / 2]'(by omega) := by
    intro k hk heq
    rw [show (bioCryptoTextPaddedHalfwords img)[k]'(by omega) = img.textHalfwords[k]'hk from
      List.getElem_append_left hk]
    subst heq
    rfl
  unfold bioFetchHalf bioReadHalf
  rw [hreadW, bv32_bit1_ofNat_lt4k pc (by omega)]
  by_cases hmod4 : pc % 4 = 0
  · simp only [show (pc / 2 % 2 == 1) = false by
        rw [show pc / 2 % 2 = 0 by omega]
        rfl,
      Bool.false_eq_true, ↓reduceIte, bv32_extract_lo16]
    exact hpadGet _ (by omega) (by omega)
  · simp only [show (pc / 2 % 2 == 1) = true by
        rw [show pc / 2 % 2 = 1 by omega]
        rfl,
      ↓reduceIte, bv32_extract_hi16]
    exact hpadGet _ (by omega) (by omega)

/-- Exact local-RAM 32-bit instruction fetch from a loaded `BioCryptoImage` at ANY even byte
address `pc` (`pc + 4 ≤ img.textBytes`, seamlessly handling `pc % 4 == 2` straddles!). -/
theorem fetch_bioCryptoImage_word32 (cid : CoreId) (img : BioCryptoImage) (sh : BioSharedState)
    (hload : bioCryptoImemLoaded img (sh.imems.get cid))
    (htxt : img.textHalfwords.length * 2 = img.textBytes)
    (hfit : img.textBytes + img.padBytes ≤ 4096)
    (hpad : (img.textBytes + img.padBytes) % 4 = 0)
    (pc : Nat) (heven : pc % 2 = 0) (hpc : pc + 4 ≤ img.textBytes) :
    bioFetchWord32 cid sh (BitVec.ofNat 32 pc) =
      img.textHalfwords[pc / 2 + 1]'(by omega) ++ img.textHalfwords[pc / 2]'(by omega) := by
  have hlo := fetch_bioCryptoImage_half cid img sh hload htxt hfit hpad pc heven (by omega)
  have hhi := fetch_bioCryptoImage_half cid img sh hload htxt hfit hpad (pc + 2) (by omega) hpc
  have hadd : BitVec.ofNat 32 pc + 2#32 = BitVec.ofNat 32 (pc + 2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  unfold bioFetchWord32
  change bioFetchHalf cid sh (BitVec.ofNat 32 pc + 2#32) ++
      bioFetchHalf cid sh (BitVec.ofNat 32 pc) =
    img.textHalfwords[pc / 2 + 1]'(by omega) ++ img.textHalfwords[pc / 2]'(by omega)
  rw [hadd, hlo, hhi]
  simp only [show (pc + 2) / 2 = pc / 2 + 1 by omega]

/-- Exact 4-byte-aligned `.rodata` word read from a loaded `BioCryptoImage` in local SRAM. -/
theorem read_bioCryptoImage_rodata (cid : CoreId) (img : BioCryptoImage) (sh : BioSharedState)
    (hload : bioCryptoImemLoaded img (sh.imems.get cid))
    (htxt : img.textHalfwords.length * 2 = img.textBytes)
    (hroBase : img.rodataBase = img.textBytes + img.padBytes)
    (hro4 : img.rodataBase % 4 = 0)
    (hfit : img.rodataBase + img.rodataWords.length * 4 ≤ 4096)
    (k : Nat) (hk : k < img.rodataWords.length) :
    bioReadWord32 cid sh (BitVec.ofNat 32 (img.rodataBase + 4 * k)) = img.rodataWords[k] := by
  have hplen :
      (packHalfwordsLE (bioCryptoTextPaddedHalfwords img)).length = img.rodataBase / 4 := by
    simp [packHalfwordsLE_length, bioCryptoTextPaddedHalfwords]
    omega
  have hidx : (BitVec.ofNat 32 (img.rodataBase + 4 * k)).extractLsb' 2 10 =
      BitVec.ofNat 10 (img.rodataBase / 4 + k) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    omega
  unfold bioReadWord32
  rw [routeAddr_localRam_of_lt_0x1000 _ _ (by
      simp
      omega), hidx]
  dsimp only
  rw [hload (img.rodataBase / 4 + k) (by
      simp [bioCryptoImageWords, hplen]
      omega)]
  simp only [bioCryptoImageWords]
  rw [List.getElem_append_right (by omega)]
  congr 1
  omega

/-- Bridge a loaded `BioCryptoImage` in `Imem` to `bioCodeMatchesImage` for any even-aligned
instruction slice `bioSliceHalfwords img base lenBytes` (`base + lenBytes ≤ img.textBytes`). -/
theorem bioCodeMatchesSlice_of_imemLoaded (cid : CoreId) (img : BioCryptoImage)
    (sh : BioSharedState) (base lenBytes : Nat)
    (hload : bioCryptoImemLoaded img (sh.imems.get cid))
    (htxt : img.textHalfwords.length * 2 = img.textBytes)
    (hfit : img.textBytes + img.padBytes ≤ 4096)
    (hpad : (img.textBytes + img.padBytes) % 4 = 0)
    (hbe : base % 2 = 0) (hle : lenBytes % 2 = 0)
    (hbound : base + lenBytes ≤ img.textBytes) :
    bioCodeMatchesImage cid sh (bioHalfwordsToBytes (bioSliceHalfwords img base lenBytes))
      (BitVec.ofNat 32 base) := by
  let pushHw := fun (acc : ByteArray) (h : BitVec 16) =>
    (acc.push (UInt8.ofBitVec (h.extractLsb' 0 8))).push (UInt8.ofBitVec (h.extractLsb' 8 8))
  have hbaLen : ∀ (xs : List (BitVec 16)) (ba : ByteArray),
      (xs.foldl pushHw ba).size = ba.size + 2 * xs.length := by
    intro xs
    induction xs with
    | nil =>
      intro ba
      simp
    | cons _ _ ih =>
      intro ba
      simp [pushHw, ih, ByteArray.size_push]
      omega
  have hbyteAtPush : ∀ (ba : ByteArray) (b : UInt8) (i : Nat),
      Kraken.RISCV.byteAt (ba.push b) i =
        if i < ba.size then Kraken.RISCV.byteAt ba i
        else if i = ba.size then b else 0 := by
    intro ⟨data⟩ b i
    unfold Kraken.RISCV.byteAt
    simp only [ByteArray.push, ByteArray.size, Array.size_push]
    by_cases hlt : i < data.size
    · simp only [hlt, show i < data.size + 1 by omega, ↓reduceDIte, ↓reduceIte]
      exact Array.getElem_push_lt hlt
    · by_cases heq : i = data.size
      · subst heq
        simp only [Nat.lt_irrefl, Nat.lt_succ_self, ↓reduceDIte, ↓reduceIte]
        exact Array.getElem_push_eq
      · simp only [hlt, heq, show ¬ (i < data.size + 1) by omega, ↓reduceDIte, ↓reduceIte]
  have hbaGet : ∀ (xs : List (BitVec 16)) (ba : ByteArray) (i : Nat),
      i < ba.size + 2 * xs.length →
      Kraken.RISCV.byteAt (xs.foldl pushHw ba) i =
        if i < ba.size then Kraken.RISCV.byteAt ba i
        else
          let h := xs.getD ((i - ba.size) / 2) 0#16
          if (i - ba.size) % 2 = 0 then UInt8.ofBitVec (h.extractLsb' 0 8)
          else UInt8.ofBitVec (h.extractLsb' 8 8) := by
    intro xs
    induction xs with
    | nil =>
      intro ba i hi
      simp only [List.length_nil] at hi
      simp [show i < ba.size by omega]
    | cons x rest ih =>
      intro ba i hi
      let ba0 := ba.push (UInt8.ofBitVec (x.extractLsb' 0 8))
      let ba1 := ba0.push (UInt8.ofBitVec (x.extractLsb' 8 8))
      have hs0 : ba0.size = ba.size + 1 := ByteArray.size_push
      have hs1 : ba1.size = ba.size + 2 := by simp [ba1, ByteArray.size_push, hs0]
      simp only [List.length_cons] at hi
      rw [List.foldl_cons, ih ba1 i (by omega)]
      by_cases h0 : i < ba.size
      · simp only [h0, show i < ba1.size by omega, ↓reduceIte, ba1, hbyteAtPush, hs0,
          show i < ba.size + 1 by omega, ba0]
      · by_cases h1 : i < ba1.size
        · rcases (by omega : i = ba.size ∨ i = ba.size + 1) with rfl | rfl
          · simp only [h0, h1, ↓reduceIte, ba1, hbyteAtPush, hs0, Nat.lt_succ_self,
              Nat.sub_self, Nat.zero_div, Nat.zero_mod, List.getD_cons_zero, ba0]
          · simp only [h0, h1, ↓reduceIte, ba1, hbyteAtPush, hs0, Nat.lt_irrefl,
              show ba.size + 1 - ba.size = 1 by omega, show (1 : Nat) / 2 = 0 from rfl,
              show (1 : Nat) % 2 = 1 from rfl, show ¬ ((1 : Nat) = 0) by decide,
              List.getD_cons_zero]
        · simp only [h0, h1, ↓reduceIte, show (i - ba.size) / 2 = (i - ba1.size) / 2 + 1 by omega,
            show (i - ba.size) % 2 = (i - ba1.size) % 2 by omega, List.getD_cons_succ]
  have hslLen : (bioSliceHalfwords img base lenBytes).length = lenBytes / 2 := by
    simp [bioSliceHalfwords]
    omega
  have hsize : (bioHalfwordsToBytes (bioSliceHalfwords img base lenBytes)).size = lenBytes := by
    unfold bioHalfwordsToBytes
    rw [hbaLen, ByteArray.size_empty, hslLen]
    omega
  refine ⟨by
      simp [hsize]
      omega,
    fun off hoff => Or.inl (by
      simp [hsize] at hoff ⊢
      omega), ?_⟩
  intro off hoff
  rw [hsize] at hoff
  have hgetByte := hbaGet (bioSliceHalfwords img base lenBytes) ByteArray.empty off
    (by
      simp [ByteArray.size_empty, hslLen]
      omega)
  simp only [ByteArray.size_empty, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hgetByte
  change bioReadByte cid sh (BitVec.ofNat 32 base + BitVec.ofNat 32 off) =
    (Kraken.RISCV.byteAt (bioHalfwordsToBytes (bioSliceHalfwords img base lenBytes)) off).toBitVec
  unfold bioHalfwordsToBytes
  rw [hgetByte]
  have hslGet : (bioSliceHalfwords img base lenBytes).getD (off / 2) 0#16 =
      img.textHalfwords[base / 2 + off / 2]'(by omega) := by
    rw [List.getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    simp [bioSliceHalfwords]
  rw [hslGet]
  have hfh := fetch_bioCryptoImage_half cid img sh hload htxt hfit hpad
    (base + 2 * (off / 2)) (by omega) (by omega)
  have hfh' : bioFetchHalf cid sh (BitVec.ofNat 32 (base + 2 * (off / 2))) =
      img.textHalfwords[base / 2 + off / 2]'(by omega) := by
    rw [hfh]
    congr 1
    omega
  have haddrEq : BitVec.ofNat 32 base + BitVec.ofNat 32 off = BitVec.ofNat 32 (base + off) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hwEq : bioReadWord32 cid sh (BitVec.ofNat 32 (base + off)) =
      bioReadWord32 cid sh (BitVec.ofNat 32 (base + 2 * (off / 2))) := by
    unfold bioReadWord32
    rw [routeAddr_localRam_of_lt_0x1000 _ _ (by
        simp
        omega),
      routeAddr_localRam_of_lt_0x1000 _ _ (by
        simp
        omega)]
    dsimp only
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    omega
  unfold bioReadByte
  rw [haddrEq, hwEq, ← hfh']
  unfold bioFetchHalf bioReadHalf
  rw [bv32_bit1_ofNat_lt4k (base + 2 * (off / 2)) (by omega),
      show ((BitVec.ofNat 32 (base + off)).extractLsb' 0 2).toNat = (base + off) % 4 by
        simp [BitVec.extractLsb']]
  have hdiv2 :
      ((base + 2 * (off / 2)) / 2 % 2 == 1) = !decide ((base + 2 * (off / 2)) % 4 = 0) := by
    rcases (by omega : (base + 2 * (off / 2)) % 4 = 0 ∨ (base + 2 * (off / 2)) % 4 = 2) with h | h
    · simp [h, show (base + 2 * (off / 2)) / 2 % 2 = 0 by omega]
    · simp [h, show (base + 2 * (off / 2)) / 2 % 2 = 1 by omega]
  rw [hdiv2]
  by_cases hmod2 : off % 2 = 0 <;> by_cases hmod4 : (base + 2 * (off / 2)) % 4 = 0
  · simp only [hmod2, hmod4, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      show (base + off) % 4 = 0 by omega]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  · simp only [hmod2, hmod4, decide_false, Bool.not_false, ↓reduceIte,
      show (base + off) % 4 = 2 by omega]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi, show i < 16 by omega]
  · simp only [hmod2, hmod4, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      show (base + off) % 4 = 1 by omega]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  · simp only [hmod2, hmod4, decide_false, Bool.not_false, ↓reduceIte,
      show (base + off) % 4 = 3 by omega]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi, show 8 + i < 16 by omega, show 16 + (8 + i) = 24 + i by omega]

/-! ## 2. Real-ISA Stepping Lemmas (Pure `BioIsa` Public Signatures) -/

/-- Composition of two `BioCoreSteps` derivations. -/
theorem bioCoreSteps_trans {cid : CoreId} {m n : Nat}
    {c0 c1 c2 : BioCoreState} {sh0 sh1 sh2 : BioSharedState}
    (h1 : BioCoreSteps cid m c0 sh0 c1 sh1) (h2 : BioCoreSteps cid n c1 sh1 c2 sh2) :
    BioCoreSteps cid (m + n) c0 sh0 c2 sh2 := by
  induction h1 with
  | zero _ _ => simpa using h2
  | step env hs _ ih =>
    rw [Nat.succ_add]
    exact .step env hs (ih h2)

/-- `bioCoreSteps` (from `CoreRefines`) is definitionally identical to `bioCoreRunEnvs`. -/
theorem bioCoreSteps_eq_runEnvs (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (envs : List BioCoreEnv) :
    bioCoreSteps cid c sh envs = bioCoreRunEnvs cid c sh envs := by
  induction envs generalizing c sh with
  | nil => rfl
  | cons _ _ ih => simp only [bioCoreSteps, bioCoreRunEnvs, ih]

end

private theorem stepCore_of_c16 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (hw : BitVec 16) (d : DecodedBioInstr)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (heven : c.pc &&& ~~~1#32 = c.pc) (hfetch : bioFetchHalf cid sh c.pc = hw)
    (h16 : (hw.extractLsb' 0 2 == 3#2) = false)
    (hdec : bioDecode hw (0#16 ++ hw) = some d) (hwf : bioWellFormedInstr d = true) :
    stepCore cid c sh env = stepCoreCleanOp cid c sh env d.instr.op d.size :=
  stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp
    (by
      rw [heven, hfetch, bioDecode_16_irrel hw _ h16]
      exact hdec) hwf

public section

/-- Any non-trapped, no-`pendingWb` core parked at a `0xa001#16` (`c.j +0`) self-loop steps
in place forever with zero register or shared-state mutation under ANY `BioCoreEnv`. -/
theorem stepCore_park_cJ_zero (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (heven : c.pc &&& ~~~1#32 = c.pc)
    (hfetch : bioFetchHalf cid sh c.pc = 0xa001#16) :
    stepCore cid c sh env = (c, sh, .stepped) := by
  rw [stepCore_of_c16 cid c sh env 0xa001#16
    ⟨⟨.JAL .x0 (.int64 0)⟩, 2, .x0, .x0, false, false, none⟩
    hnt hnp heven hfetch rfl rfl (by decide)]
  have hjal := stepCoreCleanOp_jal_x0 cid c sh env 0 2
  dsimp only at hjal
  rw [heven, show ((0 : Int64).toBitVec.setWidth 32 : BitVec 32) = 0#32 from rfl,
      BitVec.add_zero, heven] at hjal
  exact hjal

/-- Any non-trapped, no-`pendingWb` core at an intentional `0x0000#16` (`c.unimp`) halt trap
transitions cleanly to `trapped = true` with zero shared-state change under ANY `BioCoreEnv`. -/
theorem stepCore_haltTrap_zero (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (heven : c.pc &&& ~~~1#32 = c.pc)
    (hfetch : bioFetchHalf cid sh c.pc = 0x0000#16) :
    stepCore cid c sh env = ({ c with trapped := true }, sh, .trapped) := by
  unfold stepCore
  simp only [hnt, hnp, heven, hfetch, Bool.false_eq_true, ↓reduceIte,
    show bioDecode 0x0000#16 (bioFetchWord32 cid sh c.pc) = none by
      rw [bioDecode_16_irrel 0x0000#16 _ rfl]
      rfl]

end

/-! ### Private `c.mv` (`ADD rd, x0, rs2`), `lui`, `c.jr ra` Stepping Helpers -/

section
open Kraken.RISCV

private theorem execBioDatapathOp_cMv (cid : CoreId) (sh : BioSharedState)
    (rf : RegFile 32) (pc32 : BitVec 32) (rd rs : Reg) (sz : Nat)
    (hrd0 : rd ≠ .x0) :
    execBioDatapathOp cid sh rf pc32 (.ADD rd .x0 rs) sz (some rd) =
      some (((pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32), some (rf.get rs), sh) := by
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, Option.map]
  rw [show rf.get .x0 = 0#32 from rfl, BitVec.zero_add, RegFile.get_set_same _ hrd0]
  congr 1
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]

private theorem stepCoreCleanOp_cMv_src16 (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (rd rs : Reg)
    (hrd0 : rd ≠ .x0) (hrs : rs.toNat < 16) (hcw : checkWriteBlock sh env rd = none)
    (heven : c.pc &&& ~~~1#32 = c.pc) :
    let (c', sh') := applyDeviceWrite c sh rd (c.regs.get rs)
    stepCoreCleanOp cid c sh env (.ADD rd .x0 rs) 2 =
      ({ c' with pc := (c.pc + 2#32) &&& ~~~1#32 }, sh', .stepped) := by
  have hmask : archFifoRdMask (.ADD rd .x0 rs) = 0#4 := by
    cases rs <;> first | rfl | exact absurd hrs (by decide)
  have hev : archEventRd (.ADD rd .x0 rs) = false := by
    cases rs <;> first | rfl | exact absurd hrs (by decide)
  have hrb : checkArchReadBlock c sh (.ADD rd .x0 rs) = none := by
    unfold checkArchReadBlock
    rw [hmask, show firstEmptyFifo sh 0#4 = none from rfl]
    dsimp only
    rw [hev]
    rfl
  have hget : (archEvalRegs cid c sh env (.ADD rd .x0 rs)).get rs = c.regs.get rs := by
    unfold archEvalRegs
    dsimp only [opSrcRegs]
    rw [ite_eq_right (by omega : ¬ rs.toNat ≥ 16)]
    exact BioRegs.toRegFile_get_lt16 _ hrs
  have hop : opArchRd (.ADD rd .x0 rs) = some rd := by
    cases rd <;> first | exact absurd rfl hrd0 | rfl
  unfold stepCoreCleanOp
  dsimp only
  rw [hrb, hmask, show popMaskedFifos sh 0#4 = sh from rfl, hop,
      execBioDatapathOp_cMv _ _ _ _ _ _ _ hrd0]
  dsimp only
  rw [hget, hcw, heven]

private theorem stepCoreCleanOp_cMv_eventWait_block (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (rd : Reg)
    (hm : c.eventMask ≠ 0#32) (he : (c.eventMask &&& sh.aggregatedEvents) = 0#32) :
    stepCoreCleanOp cid c sh env (.ADD rd .x0 .x30) 2 = (c, sh, .blocked .event) := by
  have hrb : checkArchReadBlock c sh (.ADD rd .x0 .x30) = some .event := by
    unfold checkArchReadBlock
    rw [show archFifoRdMask (.ADD rd .x0 .x30) = 0#4 from rfl,
        show firstEmptyFifo sh 0#4 = none from rfl]
    dsimp only
    rw [show archEventRd (.ADD rd .x0 .x30) = true from rfl,
        bne_iff_ne.mpr hm, beq_iff_eq.mpr he]
    rfl
  unfold stepCoreCleanOp
  dsimp only
  rw [hrb]

private theorem stepCoreCleanOp_cMv_eventWait_ok (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (rd : Reg)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (heven : c.pc &&& ~~~1#32 = c.pc)
    (hready : c.eventMask = 0#32 ∨ (c.eventMask &&& sh.aggregatedEvents) ≠ 0#32) :
    stepCoreCleanOp cid c sh env (.ADD rd .x0 .x30) 2 =
      ({ c with pc := (c.pc + 2#32) &&& ~~~1#32, regs := c.regs.set rd sh.aggregatedEvents },
       sh, .stepped) := by
  have hrb : checkArchReadBlock c sh (.ADD rd .x0 .x30) = none := by
    unfold checkArchReadBlock
    rw [show archFifoRdMask (.ADD rd .x0 .x30) = 0#4 from rfl,
        show firstEmptyFifo sh 0#4 = none from rfl]
    dsimp only
    rw [show archEventRd (.ADD rd .x0 .x30) = true from rfl]
    rcases hready with h0 | hnz
    · rw [h0]
      rfl
    · rw [beq_false_of_ne hnz, Bool.and_false]
      rfl
  have hget : (archEvalRegs cid c sh env (.ADD rd .x0 .x30)).get .x30 = sh.aggregatedEvents := by
    unfold archEvalRegs
    dsimp only [opSrcRegs]
    rw [ite_eq_left (by decide : Reg.toNat .x30 ≥ 16)]
    rfl
  have hcw : checkWriteBlock sh env rd = none := by
    cases rd <;> first | rfl | exact absurd hrd16 (by decide)
  have hwr : applyDeviceWrite c sh rd sh.aggregatedEvents =
      ({ c with regs := c.regs.set rd sh.aggregatedEvents }, sh) := by
    cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd hrd16 (by decide)
  have hop : opArchRd (.ADD rd .x0 .x30) = some rd := by
    cases rd <;> first | exact absurd rfl hrd0 | rfl
  unfold stepCoreCleanOp
  dsimp only
  rw [hrb, show archFifoRdMask (.ADD rd .x0 .x30) = 0#4 from rfl,
      show popMaskedFifos sh 0#4 = sh from rfl, hop,
      execBioDatapathOp_cMv _ _ _ _ _ _ _ hrd0]
  dsimp only
  rw [hget, hcw, heven]
  dsimp only
  rw [hwr]

private theorem stepCoreCleanOp_cMv_pushFifo_ok (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (fid : FifoId) (rs : Reg)
    (hrs : rs.toNat < 16) (hw : (sh.fifos.get fid).writable = true)
    (heven : c.pc &&& ~~~1#32 = c.pc) :
    let rd : Reg := match fid.val with | 0 => .x16 | 1 => .x17 | 2 => .x18 | _ => .x19
    let f' := (sh.fifos.get fid).push (c.regs.get rs)
    stepCoreCleanOp cid c sh env (.ADD rd .x0 rs) 2 =
      ({ c with pc := (c.pc + 2#32) &&& ~~~1#32 },
       { sh with fifos := sh.fifos.set fid f' }, .stepped) := by
  rcases fid with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    exact stepCoreCleanOp_cMv_src16 cid c sh env .x16 rs (by decide) hrs
      (by
        unfold checkWriteBlock
        dsimp only
        rw [hw]
        rfl) heven
  | 1, _ =>
    exact stepCoreCleanOp_cMv_src16 cid c sh env .x17 rs (by decide) hrs
      (by
        unfold checkWriteBlock
        dsimp only
        rw [hw]
        rfl) heven
  | 2, _ =>
    exact stepCoreCleanOp_cMv_src16 cid c sh env .x18 rs (by decide) hrs
      (by
        unfold checkWriteBlock
        dsimp only
        rw [hw]
        rfl) heven
  | 3, _ =>
    exact stepCoreCleanOp_cMv_src16 cid c sh env .x19 rs (by decide) hrs
      (by
        unfold checkWriteBlock
        dsimp only
        rw [hw]
        rfl) heven

private theorem stepCoreCleanOp_cMv_popFifo_ok (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (fid : FifoId) (rd : Reg)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hr : (sh.fifos.get fid).readable = true)
    (heven : c.pc &&& ~~~1#32 = c.pc) :
    let rs : Reg := match fid.val with | 0 => .x16 | 1 => .x17 | 2 => .x18 | _ => .x19
    let (v, f') := (sh.fifos.get fid).pop
    stepCoreCleanOp cid c sh env (.ADD rd .x0 rs) 2 =
      ({ c with pc := (c.pc + 2#32) &&& ~~~1#32, regs := c.regs.set rd v },
       { sh with fifos := sh.fifos.set fid f' }, .stepped) := by
  have hcw : ∀ sh', checkWriteBlock sh' env rd = none := fun _ => by
    cases rd <;> first | rfl | exact absurd hrd16 (by decide)
  have hwr : ∀ v sh', applyDeviceWrite c sh' rd v = ({ c with regs := c.regs.set rd v }, sh') :=
    fun _ _ => by cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd hrd16 (by decide)
  have hpopPeek : ∀ f : BioFifo, f.pop.1 = f.peek := fun ⟨es, _⟩ => by cases es <;> rfl
  have hop : ∀ rs, opArchRd (.ADD rd .x0 rs) = some rd := fun _ => by
    cases rd <;> first | exact absurd rfl hrd0 | rfl
  have hstep : ∀ (fid : FifoId) (rs : Reg) (m : BitVec 4) (hrs0 : rs ≠ .x0) (hrs16 : rs.toNat ≥ 16)
      (hm : archFifoRdMask (.ADD rd .x0 rs) = m) (hfe : firstEmptyFifo sh m = none)
      (hev : archEventRd (.ADD rd .x0 rs) = false)
      (hpop : popMaskedFifos sh m = { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 })
      (hread : readBioReg cid c sh env rs = (sh.fifos.get fid).peek),
      stepCoreCleanOp cid c sh env (.ADD rd .x0 rs) 2 =
        ({ c with pc := (c.pc + 2#32) &&& ~~~1#32, regs := c.regs.set rd (sh.fifos.get fid).pop.1 },
         { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }, .stepped) := by
    intro fid rs m hrs0 hrs16 hm hfe hev hpop hread
    have hrb : checkArchReadBlock c sh (.ADD rd .x0 rs) = none := by
      unfold checkArchReadBlock
      rw [hm, hfe]
      dsimp only
      rw [hev]
      rfl
    unfold stepCoreCleanOp
    dsimp only
    rw [hrb, hm, hpop, hop rs, execBioDatapathOp_cMv _ _ _ _ _ _ _ hrd0]
    dsimp only
    have hget : (archEvalRegs cid c sh env (.ADD rd .x0 rs)).get rs = (sh.fifos.get fid).pop.1 := by
      unfold archEvalRegs
      dsimp only [opSrcRegs]
      rw [ite_eq_left hrs16, RegFile.get_set_same _ hrs0, hread, hpopPeek]
    rw [hget, hcw, heven]
    dsimp only
    rw [hwr]
  rcases fid with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    exact hstep ⟨0, by decide⟩ .x16 0b0001#4 (by decide) (by decide) rfl
      (by
        unfold firstEmptyFifo
        rw [hr]
        rfl) rfl rfl rfl
  | 1, _ =>
    exact hstep ⟨1, by decide⟩ .x17 0b0010#4 (by decide) (by decide) rfl
      (by
        unfold firstEmptyFifo
        rw [hr]
        rfl) rfl rfl rfl
  | 2, _ =>
    exact hstep ⟨2, by decide⟩ .x18 0b0100#4 (by decide) (by decide) rfl
      (by
        unfold firstEmptyFifo
        rw [hr]
        rfl) rfl rfl rfl
  | 3, _ =>
    exact hstep ⟨3, by decide⟩ .x19 0b1000#4 (by decide) (by decide) rfl
      (by
        unfold firstEmptyFifo
        rw [hr]
        rfl) rfl rfl rfl

private theorem stepCoreCleanOp_cMv_popFifo_empty (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (fid : FifoId) (rd : Reg)
    (he : (sh.fifos.get fid).readable = false) :
    let rs : Reg := match fid.val with | 0 => .x16 | 1 => .x17 | 2 => .x18 | _ => .x19
    stepCoreCleanOp cid c sh env (.ADD rd .x0 rs) 2 = (c, sh, .blocked (.fifoEmpty fid)) := by
  have hblk : ∀ (fid : FifoId) (rs : Reg) (m : BitVec 4),
      archFifoRdMask (.ADD rd .x0 rs) = m → firstEmptyFifo sh m = some fid →
      stepCoreCleanOp cid c sh env (.ADD rd .x0 rs) 2 = (c, sh, .blocked (.fifoEmpty fid)) := by
    intro fid rs m hm hfe
    unfold stepCoreCleanOp
    dsimp only
    rw [show checkArchReadBlock c sh (.ADD rd .x0 rs) = some (.fifoEmpty fid) by
      unfold checkArchReadBlock
      rw [hm, hfe]]
  rcases fid with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    exact hblk ⟨0, by decide⟩ .x16 0b0001#4 rfl (by
      unfold firstEmptyFifo
      rw [he]
      rfl)
  | 1, _ =>
    exact hblk ⟨1, by decide⟩ .x17 0b0010#4 rfl (by
      unfold firstEmptyFifo
      rw [he]
      rfl)
  | 2, _ =>
    exact hblk ⟨2, by decide⟩ .x18 0b0100#4 rfl (by
      unfold firstEmptyFifo
      rw [he]
      rfl)
  | 3, _ =>
    exact hblk ⟨3, by decide⟩ .x19 0b1000#4 rfl (by
      unfold firstEmptyFifo
      rw [he]
      rfl)

private theorem stepCoreCleanOp_lui_sp1 (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (hpc : c.pc = 0#32) :
    stepCoreCleanOp cid c sh env (.LUI .x2 (.int64 1)) 4 =
      ({ c with pc := 4#32, regs := { c.regs with X2 := 0x1000#32 } }, sh, .stepped) := by
  unfold stepCoreCleanOp
  rw [show checkArchReadBlock c sh (.LUI .x2 (.int64 1)) = none from rfl,
      show archFifoRdMask (.LUI .x2 (.int64 1)) = 0#4 from rfl,
      show popMaskedFifos sh 0#4 = sh from rfl,
      show opArchRd (.LUI .x2 (.int64 1)) = some .x2 from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects]
  rw [hpc]
  rfl

private theorem stepCoreCleanOp_ret (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) :
    stepCoreCleanOp cid c sh env (.JALR .x0 .x1 (.int64 0)) 2 =
      ({ c with pc := c.regs.X1 &&& ~~~1#32 }, sh, .stepped) := by
  unfold stepCoreCleanOp
  rw [show checkArchReadBlock c sh (.JALR .x0 .x1 (.int64 0)) = none from rfl,
      show archFifoRdMask (.JALR .x0 .x1 (.int64 0)) = 0#4 from rfl,
      show popMaskedFifos sh 0#4 = sh from rfl,
      show opArchRd (.JALR .x0 .x1 (.int64 0)) = none from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects]
  rw [show (archEvalRegs cid c sh env (.JALR .x0 .x1 (.int64 0))).get .x1 = c.regs.X1 from rfl,
      show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
  have hpc' : (Int64.ofBitVec ((c.regs.X1 &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32
      &&& ~~~1#32 = c.regs.X1 &&& ~~~1#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]
  let p1 := (Int64.ofBitVec ((c.regs.X1 &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32
  change ({ c with
      pc := (Int64.ofBitVec ((p1 &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 &&& ~~~1#32 },
    sh, StepStatus.stepped) = _
  dsimp only [p1]
  rw [hpc', hpc']

private theorem stepCore_waitEv_steps (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e0 e1 e2 : BioCoreEnv) (pc0 : BitVec 32)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = pc0) (heven : pc0 &&& ~~~1#32 = pc0)
    (h0 : bioFetchHalf cid sh pc0 = 0x8daa#16)
    (h2 : bioFetchHalf cid sh (pc0 + 2#32) = 0x85fa#16)
    (h4 : bioFetchHalf cid sh (pc0 + 4#32) = 0x8eaa#16) :
    let mask := c.regs.X10
    let c1 : BioCoreState := { c with pc := pc0 + 2#32, eventMask := mask }
    let c2 : BioCoreState :=
      { c1 with pc := pc0 + 4#32, regs := { c.regs with X11 := sh.aggregatedEvents } }
    let cEnd : BioCoreState := { c2 with pc := pc0 + 6#32 }
    let shEnd : BioSharedState :=
      { sh with eventBits := sh.eventBits &&& ~~~(mask.extractLsb' 0 24) }
    stepCore cid c sh e0 = (c1, sh, .stepped) ∧
    (mask ≠ 0#32 → (mask &&& sh.aggregatedEvents) = 0#32 →
      stepCore cid c1 sh e1 = (c1, sh, .blocked .event)) ∧
    ((mask &&& sh.aggregatedEvents) ≠ 0#32 →
      stepCore cid c1 sh e1 = (c2, sh, .stepped) ∧
      stepCore cid c2 sh e2 = (cEnd, shEnd, .stepped)) := by
  have he2 : (pc0 + 2#32) &&& ~~~1#32 = pc0 + 2#32 := bv32_add_even heven 1
  have he4 : (pc0 + 4#32) &&& ~~~1#32 = pc0 + 4#32 := bv32_add_even heven 2
  have he6 : (pc0 + 6#32) &&& ~~~1#32 = pc0 + 6#32 := bv32_add_even heven 3
  have ha22 : pc0 + 2#32 + 2#32 = pc0 + 4#32 := bv32_add_assoc_const pc0 2 2
  have ha42 : pc0 + 4#32 + 2#32 = pc0 + 6#32 := bv32_add_assoc_const pc0 4 2
  let c1 : BioCoreState := { c with pc := pc0 + 2#32, eventMask := c.regs.X10 }
  let c2 : BioCoreState :=
    { c1 with pc := pc0 + 4#32, regs := { c.regs with X11 := sh.aggregatedEvents } }
  refine ⟨?_, fun hne hz => ?_, fun hready => ⟨?_, ?_⟩⟩
  · rw [stepCore_of_c16 cid c sh e0 0x8daa#16
      ⟨⟨.ADD .x27 .x0 .x10⟩, 2, .x0, .x10, true, true, some .x27⟩
      hnt hnp (hpc ▸ heven) (hpc ▸ h0) rfl rfl (by decide)]
    have h := stepCoreCleanOp_cMv_src16 cid c sh e0 .x27 .x10
      (by decide) (by decide) rfl (hpc ▸ heven)
    dsimp only [applyDeviceWrite, BioRegs.get] at h
    rw [hpc, he2] at h
    exact h
  · rw [stepCore_of_c16 cid c1 sh e1 0x85fa#16
      ⟨⟨.ADD .x11 .x0 .x30⟩, 2, .x0, .x30, true, true, some .x11⟩
      hnt hnp he2 h2 rfl rfl (by decide)]
    exact stepCoreCleanOp_cMv_eventWait_block cid c1 sh e1 .x11 hne hz
  · rw [stepCore_of_c16 cid c1 sh e1 0x85fa#16
      ⟨⟨.ADD .x11 .x0 .x30⟩, 2, .x0, .x30, true, true, some .x11⟩
      hnt hnp he2 h2 rfl rfl (by decide)]
    have h := stepCoreCleanOp_cMv_eventWait_ok cid c1 sh e1 .x11
      (by decide) (by decide) he2 (.inr hready)
    simpa only [c2, c1, ha22, he4, BioRegs.set] using h
  · rw [stepCore_of_c16 cid c2 sh e2 0x8eaa#16
      ⟨⟨.ADD .x29 .x0 .x10⟩, 2, .x0, .x10, true, true, some .x29⟩
      hnt hnp he4 h4 rfl rfl (by decide)]
    have h := stepCoreCleanOp_cMv_src16 cid c2 sh e2 .x29 .x10 (by decide) (by decide) rfl he4
    simpa only [c2, c1, applyDeviceWrite, BioRegs.get, ha42, he6] using h

private theorem stepCore_cMv_setEv (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (rs : Reg) (hw : BitVec 16)
    (hrs : rs.toNat < 16) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (heven : c.pc &&& ~~~1#32 = c.pc) (hfetch : bioFetchHalf cid sh c.pc = hw)
    (h16 : (hw.extractLsb' 0 2 == 3#2) = false)
    (hdec :
      bioDecode hw (0#16 ++ hw) = some ⟨⟨.ADD .x28 .x0 rs⟩, 2, .x0, rs, true, true, some .x28⟩)
    (hwf : bioWellFormedInstr ⟨⟨.ADD .x28 .x0 rs⟩, 2, .x0, rs, true, true, some .x28⟩ = true) :
    stepCore cid c sh env =
      ({ c with pc := (c.pc + 2#32) &&& ~~~1#32 },
       { sh with eventBits := sh.eventBits ||| (c.regs.get rs).extractLsb' 0 24 }, .stepped) := by
  rw [stepCore_of_c16 cid c sh env hw _ hnt hnp heven hfetch h16 hdec hwf]
  exact stepCoreCleanOp_cMv_src16 cid c sh env .x28 rs (by decide) hrs rfl heven

private theorem stepCore_cMv_pushFifo_case (cid : CoreId) (fid : FifoId) (rd : Reg) (hw : BitVec 16)
    (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (heven : c.pc &&& ~~~1#32 = c.pc)
    (hwOk : (sh.fifos.get fid).writable = true) (hfetch : bioFetchHalf cid sh c.pc = hw)
    (hrd : (match fid.val with | 0 => Reg.x16 | 1 => .x17 | 2 => .x18 | _ => .x19) = rd)
    (h16 : (hw.extractLsb' 0 2 == 3#2) = false)
    (hdec :
      bioDecode hw (0#16 ++ hw) = some ⟨⟨.ADD rd .x0 .x14⟩, 2, .x0, .x14, true, true, some rd⟩)
    (hwf : bioWellFormedInstr ⟨⟨.ADD rd .x0 .x14⟩, 2, .x0, .x14, true, true, some rd⟩ = true) :
    stepCore cid c sh env =
      ({ c with pc := (c.pc + 2#32) &&& ~~~1#32 },
       { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push c.regs.X14) }, .stepped) := by
  rw [stepCore_of_c16 cid c sh env hw _ hnt hnp heven hfetch h16 hdec hwf, ← hrd]
  exact stepCoreCleanOp_cMv_pushFifo_ok cid c sh env fid .x14 (by decide) hwOk heven

private theorem stepCore_cMv_popFifo_case (cid : CoreId) (fid : FifoId) (rs : Reg) (hw : BitVec 16)
    (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (heven : c.pc &&& ~~~1#32 = c.pc)
    (hrOk : (sh.fifos.get fid).readable = true) (hfetch : bioFetchHalf cid sh c.pc = hw)
    (hrs : (match fid.val with | 0 => Reg.x16 | 1 => .x17 | 2 => .x18 | _ => .x19) = rs)
    (h16 : (hw.extractLsb' 0 2 == 3#2) = false)
    (hdec :
      bioDecode hw (0#16 ++ hw) = some ⟨⟨.ADD .x14 .x0 rs⟩, 2, .x0, rs, true, true, some .x14⟩)
    (hwf : bioWellFormedInstr ⟨⟨.ADD .x14 .x0 rs⟩, 2, .x0, rs, true, true, some .x14⟩ = true) :
    let (v, f') := (sh.fifos.get fid).pop
    stepCore cid c sh env =
      ({ c with pc := (c.pc + 2#32) &&& ~~~1#32, regs := { c.regs with X14 := v } },
       { sh with fifos := sh.fifos.set fid f' }, .stepped) := by
  rw [stepCore_of_c16 cid c sh env hw _ hnt hnp heven hfetch h16 hdec hwf, ← hrs]
  simpa only [BioRegs.set] using
    stepCoreCleanOp_cMv_popFifo_ok cid c sh env fid .x14 (by decide) (by decide) hrOk heven

private theorem stepCore_cMv_popFifoEmpty_case (cid : CoreId) (fid : FifoId) (rs : Reg)
    (hw : BitVec 16) (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (heven : c.pc &&& ~~~1#32 = c.pc)
    (heOk : (sh.fifos.get fid).readable = false) (hfetch : bioFetchHalf cid sh c.pc = hw)
    (hrs : (match fid.val with | 0 => Reg.x16 | 1 => .x17 | 2 => .x18 | _ => .x19) = rs)
    (h16 : (hw.extractLsb' 0 2 == 3#2) = false)
    (hdec :
      bioDecode hw (0#16 ++ hw) = some ⟨⟨.ADD .x14 .x0 rs⟩, 2, .x0, rs, true, true, some .x14⟩)
    (hwf : bioWellFormedInstr ⟨⟨.ADD .x14 .x0 rs⟩, 2, .x0, rs, true, true, some .x14⟩ = true) :
    stepCore cid c sh env = (c, sh, .blocked (.fifoEmpty fid)) := by
  rw [stepCore_of_c16 cid c sh env hw _ hnt hnp heven hfetch h16 hdec hwf, ← hrs]
  exact stepCoreCleanOp_cMv_popFifo_empty cid c sh env fid .x14 heOk

end

public section

/-- Pure-`BioIsa` step 1 of `_start`: executes `lui sp, 1` (`0x00001137`) at `pc = 0#32`,
setting `sp (X2) := 0x1000#32` and `pc := 4#32`. -/
theorem stepCore_start_lui_sp1 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0#32)
    (h0 : bioFetchHalf cid sh 0#32 = 0x1137#16)
    (h0w : bioFetchWord32 cid sh 0#32 = 0x00001137#32) :
    stepCore cid c sh env =
      ({ c with pc := 4#32, regs := { c.regs with X2 := 0x1000#32 } }, sh, .stepped) := by
  have hd : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) =
      some ⟨⟨.LUI .x2 (.int64 1)⟩, 4, .x0, .x0, true, false, some .x2⟩ := by
    rw [hpc, show (0#32 &&& ~~~1#32 : BitVec 32) = 0#32 from rfl, h0, h0w]
    rfl
  rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hd (by decide)]
  exact stepCoreCleanOp_lui_sp1 cid c sh env hpc

/-- Kernel-decidable check that 16-bit compressed halfword `lo` decodes to `JAL x0, ofs`. -/
@[expose] def bioIsJump16 (lo : BitVec 16) (ofs : Int) : Bool :=
  (lo.extractLsb' 0 2 != 3#2) &&
  decide (bioDecode lo (0#16 ++ lo) =
    some ⟨⟨.JAL .x0 (.int64 (Int64.ofInt ofs))⟩, 2, .x0, .x0, false, false, none⟩)

/-- Kernel-decidable check that 32-bit word `w` decodes to well-formed `JAL x0, ofs`. -/
@[expose] def bioIsJump32 (w : BitVec 32) (ofs : Int) : Bool :=
  let r1 := Kraken.RISCV.Reg.ofBitVec5 (w.extractLsb' 15 5)
  let r2 := Kraken.RISCV.Reg.ofBitVec5 (w.extractLsb' 20 5)
  let d : DecodedBioInstr := ⟨⟨.JAL .x0 (.int64 (Int64.ofInt ofs))⟩, 4, r1, r2, false, false, none⟩
  bioWellFormedInstr d && decide (bioDecode (w.extractLsb' 0 16) w = some d)

/-- Pure-`BioIsa` execution of a 16-bit `c.j ofs` jump at `c.pc` to `tgt`. -/
theorem stepCore_cJ_to (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (lo : BitVec 16) (ofs : Int) (tgt : BitVec 32)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (heven : c.pc &&& ~~~1#32 = c.pc) (hlo : bioFetchHalf cid sh c.pc = lo)
    (hj : bioIsJump16 lo ofs = true)
    (htgt : (c.pc + (Int64.ofInt ofs).toBitVec.setWidth 32) &&& ~~~1#32 = tgt) :
    stepCore cid c sh env = ({ c with pc := tgt }, sh, .stepped) := by
  simp only [bioIsJump16, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hj
  rw [stepCore_of_c16 cid c sh env lo _ hnt hnp heven hlo (beq_false_of_ne hj.1) hj.2 rfl]
  have hjal := stepCoreCleanOp_jal_x0 cid c sh env (Int64.ofInt ofs) 2
  dsimp only at hjal
  rw [heven, htgt] at hjal
  exact hjal

/-- Pure-`BioIsa` execution of a 32-bit `jal x0, ofs` jump at `c.pc` to `tgt`. -/
theorem stepCore_jal32_to (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (w : BitVec 32) (ofs : Int) (tgt : BitVec 32)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (heven : c.pc &&& ~~~1#32 = c.pc)
    (hlo : bioFetchHalf cid sh c.pc = w.extractLsb' 0 16)
    (hw : bioFetchWord32 cid sh c.pc = w)
    (hj : bioIsJump32 w ofs = true)
    (htgt : (c.pc + (Int64.ofInt ofs).toBitVec.setWidth 32) &&& ~~~1#32 = tgt) :
    stepCore cid c sh env = ({ c with pc := tgt }, sh, .stepped) := by
  simp only [bioIsJump32, Bool.and_eq_true, decide_eq_true_eq] at hj
  rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp
    (by
      rw [heven, hlo, hw]
      exact hj.2) hj.1]
  have hjal := stepCoreCleanOp_jal_x0 cid c sh env (Int64.ofInt ofs) 4
  dsimp only at hjal
  rw [heven, htgt] at hjal
  exact hjal

/-- Pure-`BioIsa` execution of an inline 3-instruction event wait+clear sequence
`mv x27, a0 (0x8daa); mv a1, x30 (0x85fa); mv x29, a0 (0x8eaa)` at even address `pc0`. -/
theorem stepCore_waitEv_inline (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e0 e1 e2 : BioCoreEnv) (pc0 : BitVec 32)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = pc0) (heven : pc0 &&& ~~~1#32 = pc0)
    (h0 : bioFetchHalf cid sh pc0 = 0x8daa#16)
    (h2 : bioFetchHalf cid sh (pc0 + 2#32) = 0x85fa#16)
    (h4 : bioFetchHalf cid sh (pc0 + 4#32) = 0x8eaa#16) :
    let mask := c.regs.X10
    let c1 : BioCoreState := { c with pc := pc0 + 2#32, eventMask := mask }
    stepCore cid c sh e0 = (c1, sh, .stepped) ∧
    (mask ≠ 0#32 → (mask &&& sh.aggregatedEvents) = 0#32 →
      stepCore cid c1 sh e1 = (c1, sh, .blocked .event)) ∧
    ((mask &&& sh.aggregatedEvents) ≠ 0#32 →
      let cEnd : BioCoreState :=
        { c with
          pc := pc0 + 6#32
          regs := { c.regs with X11 := sh.aggregatedEvents }
          eventMask := mask }
      let shEnd : BioSharedState :=
        { sh with eventBits := sh.eventBits &&& ~~~(mask.extractLsb' 0 24) }
      BioCoreSteps cid 3 c sh cEnd shEnd) := by
  obtain ⟨hs0, hblk, hok⟩ := stepCore_waitEv_steps cid c sh e0 e1 e2 pc0 hnt hnp hpc heven h0 h2 h4
  refine ⟨hs0, hblk, fun hr => ?_⟩
  obtain ⟨hs1, hs2⟩ := hok hr
  exact .step e0 hs0 (.step e1 hs1 (.step e2 hs2 (.zero _ _)))

/-- Pure-`BioIsa` execution of the 4-instruction `wait_ev` subroutine
`mv x27, a0 (0x8daa); mv a1, x30 (0x85fa); mv x29, a0 (0x8eaa); ret (0x8082)`
located at even address `pc0`. -/
theorem stepCore_waitEv_subroutine (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e0 e1 e2 e3 : BioCoreEnv) (pc0 : BitVec 32)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = pc0) (heven : pc0 &&& ~~~1#32 = pc0)
    (h0 : bioFetchHalf cid sh pc0 = 0x8daa#16)
    (h2 : bioFetchHalf cid sh (pc0 + 2#32) = 0x85fa#16)
    (h4 : bioFetchHalf cid sh (pc0 + 4#32) = 0x8eaa#16)
    (h6 : bioFetchHalf cid sh (pc0 + 6#32) = 0x8082#16) :
    let mask := c.regs.X10
    let c1 : BioCoreState := { c with pc := pc0 + 2#32, eventMask := mask }
    stepCore cid c sh e0 = (c1, sh, .stepped) ∧
    (mask ≠ 0#32 → (mask &&& sh.aggregatedEvents) = 0#32 →
      stepCore cid c1 sh e1 = (c1, sh, .blocked .event)) ∧
    ((mask &&& sh.aggregatedEvents) ≠ 0#32 →
      let cEnd : BioCoreState :=
        { c with
          pc := c.regs.X1 &&& ~~~1#32
          regs := { c.regs with X11 := sh.aggregatedEvents }
          eventMask := mask }
      let shEnd : BioSharedState :=
        { sh with eventBits := sh.eventBits &&& ~~~(mask.extractLsb' 0 24) }
      BioCoreSteps cid 4 c sh cEnd shEnd) := by
  obtain ⟨hs0, hblk, h3⟩ := stepCore_waitEv_inline cid c sh e0 e1 e2 pc0 hnt hnp hpc heven h0 h2 h4
  refine ⟨hs0, hblk, fun hr => ?_⟩
  let c3 : BioCoreState :=
    { c with
      pc := pc0 + 6#32
      regs := { c.regs with X11 := sh.aggregatedEvents }
      eventMask := c.regs.X10 }
  let shEnd : BioSharedState :=
    { sh with eventBits := sh.eventBits &&& ~~~(c.regs.X10.extractLsb' 0 24) }
  have hs3 :
      stepCore cid c3 shEnd e3 = ({ c3 with pc := c.regs.X1 &&& ~~~1#32 }, shEnd, .stepped) := by
    rw [stepCore_of_c16 cid c3 shEnd e3 0x8082#16
      ⟨⟨.JALR .x0 .x1 (.int64 0)⟩, 2, .x1, .x0, true, false, none⟩ hnt hnp
      (bv32_add_even heven 3) h6 rfl rfl (by decide)]
    exact stepCoreCleanOp_ret cid c3 shEnd e3
  exact bioCoreSteps_trans (h3 hr) (.step e3 hs3 (.zero _ _))

/-- Pure-`BioIsa` execution of `c.mv x28, a0` (`0x8e2a`) setting event bits. -/
theorem stepCore_setEv_a0 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (heven : c.pc &&& ~~~1#32 = c.pc) (hfetch : bioFetchHalf cid sh c.pc = 0x8e2a#16) :
    stepCore cid c sh env =
      ({ c with pc := (c.pc + 2#32) &&& ~~~1#32 },
       { sh with eventBits := sh.eventBits ||| c.regs.X10.extractLsb' 0 24 }, .stepped) :=
  stepCore_cMv_setEv cid c sh env .x10 0x8e2a#16
    (by decide) hnt hnp heven hfetch rfl rfl (by decide)

/-- Pure-`BioIsa` execution of `c.mv x28, a3` (`0x8e36`) setting event bits. -/
theorem stepCore_setEv_a3 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (heven : c.pc &&& ~~~1#32 = c.pc) (hfetch : bioFetchHalf cid sh c.pc = 0x8e36#16) :
    stepCore cid c sh env =
      ({ c with pc := (c.pc + 2#32) &&& ~~~1#32 },
       { sh with eventBits := sh.eventBits ||| c.regs.X13.extractLsb' 0 24 }, .stepped) :=
  stepCore_cMv_setEv cid c sh env .x13 0x8e36#16
    (by decide) hnt hnp heven hfetch rfl rfl (by decide)

/-- Pure-`BioIsa` execution of `c.mv x28, t0` (`0x8e16`) setting `MUL_A_FIFO_EV` bits. -/
theorem stepCore_setEv_t0 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (heven : c.pc &&& ~~~1#32 = c.pc) (hfetch : bioFetchHalf cid sh c.pc = 0x8e16#16) :
    stepCore cid c sh env =
      ({ c with pc := (c.pc + 2#32) &&& ~~~1#32 },
       { sh with eventBits := sh.eventBits ||| c.regs.X5.extractLsb' 0 24 }, .stepped) :=
  stepCore_cMv_setEv cid c sh env .x5 0x8e16#16
    (by decide) hnt hnp heven hfetch rfl rfl (by decide)

/-- Pure-`BioIsa` execution of `c.mv x(16+fid), a4` (push `X14` to FIFO `fid`). -/
theorem stepCore_pushFifo_a4 (cid : CoreId) (fid : FifoId) (c : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (hnt : c.trapped = false)
    (hnp : c.pendingWb = none) (heven : c.pc &&& ~~~1#32 = c.pc)
    (hw : (sh.fifos.get fid).writable = true)
    (hfetch : bioFetchHalf cid sh c.pc =
      match fid.val with | 0 => 0x883a#16 | 1 => 0x88ba#16 | 2 => 0x893a#16 | _ => 0x89ba#16) :
    let f' := (sh.fifos.get fid).push c.regs.X14
    stepCore cid c sh env =
      ({ c with pc := (c.pc + 2#32) &&& ~~~1#32 },
       { sh with fifos := sh.fifos.set fid f' }, .stepped) := by
  rcases fid with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    exact stepCore_cMv_pushFifo_case cid ⟨0, by decide⟩ .x16 0x883a#16 c sh env
      hnt hnp heven hw hfetch rfl rfl rfl (by decide)
  | 1, _ =>
    exact stepCore_cMv_pushFifo_case cid ⟨1, by decide⟩ .x17 0x88ba#16 c sh env
      hnt hnp heven hw hfetch rfl rfl rfl (by decide)
  | 2, _ =>
    exact stepCore_cMv_pushFifo_case cid ⟨2, by decide⟩ .x18 0x893a#16 c sh env
      hnt hnp heven hw hfetch rfl rfl rfl (by decide)
  | 3, _ =>
    exact stepCore_cMv_pushFifo_case cid ⟨3, by decide⟩ .x19 0x89ba#16 c sh env
      hnt hnp heven hw hfetch rfl rfl rfl (by decide)

/-- Pure-`BioIsa` execution of `c.mv a4, x(16+fid)` (pop FIFO `fid` into `X14`). -/
theorem stepCore_popFifo_a4 (cid : CoreId) (fid : FifoId) (c : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (hnt : c.trapped = false)
    (hnp : c.pendingWb = none) (heven : c.pc &&& ~~~1#32 = c.pc)
    (hr : (sh.fifos.get fid).readable = true)
    (hfetch : bioFetchHalf cid sh c.pc =
      match fid.val with | 0 => 0x8742#16 | 1 => 0x8746#16 | 2 => 0x874a#16 | _ => 0x874e#16) :
    let (v, f') := (sh.fifos.get fid).pop
    stepCore cid c sh env =
      ({ c with pc := (c.pc + 2#32) &&& ~~~1#32, regs := { c.regs with X14 := v } },
       { sh with fifos := sh.fifos.set fid f' }, .stepped) := by
  rcases fid with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    exact stepCore_cMv_popFifo_case cid ⟨0, by decide⟩ .x16 0x8742#16 c sh env
      hnt hnp heven hr hfetch rfl rfl rfl (by decide)
  | 1, _ =>
    exact stepCore_cMv_popFifo_case cid ⟨1, by decide⟩ .x17 0x8746#16 c sh env
      hnt hnp heven hr hfetch rfl rfl rfl (by decide)
  | 2, _ =>
    exact stepCore_cMv_popFifo_case cid ⟨2, by decide⟩ .x18 0x874a#16 c sh env
      hnt hnp heven hr hfetch rfl rfl rfl (by decide)
  | 3, _ =>
    exact stepCore_cMv_popFifo_case cid ⟨3, by decide⟩ .x19 0x874e#16 c sh env
      hnt hnp heven hr hfetch rfl rfl rfl (by decide)

/-- Pure-`BioIsa` blocking lemma for `c.mv a4, x(16+fid)` when FIFO `fid` is empty. -/
theorem stepCore_popFifo_a4_empty (cid : CoreId) (fid : FifoId) (c : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (hnt : c.trapped = false)
    (hnp : c.pendingWb = none) (heven : c.pc &&& ~~~1#32 = c.pc)
    (he : (sh.fifos.get fid).readable = false)
    (hfetch : bioFetchHalf cid sh c.pc =
      match fid.val with | 0 => 0x8742#16 | 1 => 0x8746#16 | 2 => 0x874a#16 | _ => 0x874e#16) :
    stepCore cid c sh env = (c, sh, .blocked (.fifoEmpty fid)) := by
  rcases fid with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    exact stepCore_cMv_popFifoEmpty_case cid ⟨0, by decide⟩ .x16 0x8742#16 c sh env
      hnt hnp heven he hfetch rfl rfl rfl (by decide)
  | 1, _ =>
    exact stepCore_cMv_popFifoEmpty_case cid ⟨1, by decide⟩ .x17 0x8746#16 c sh env
      hnt hnp heven he hfetch rfl rfl rfl (by decide)
  | 2, _ =>
    exact stepCore_cMv_popFifoEmpty_case cid ⟨2, by decide⟩ .x18 0x874a#16 c sh env
      hnt hnp heven he hfetch rfl rfl rfl (by decide)
  | 3, _ =>
    exact stepCore_cMv_popFifoEmpty_case cid ⟨3, by decide⟩ .x19 0x874e#16 c sh env
      hnt hnp heven he hfetch rfl rfl rfl (by decide)

/-- Pure-`BioIsa` Quartz `qPicoRv32` stream lift wrapper: lifts any `n`-step `BioCore`
invariant trace directly onto fabricated `qPicoRv32` (`runPicoCoreStream`) under arbitrary
`BusLive` memory wait states and arbitrary per-cycle `envs`. -/
theorem qPicoRv32_lift_bioCoreSteps (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 n : Nat)
    (hlive : BusLive readys) (hrel : CoreBoundaryRel cid q core shared)
    (Inv : BioCoreState → BioSharedState → Prop) (hInv0 : Inv core shared)
    (hInvPre : ∀ c sh t, Inv c sh → StepPrecondStream cid c sh (envs t))
    (hInvNext : ∀ c sh tRd tWb, Inv c sh →
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c', sh', _) := stepCore cid c sh stepEnv
      Inv c' sh') :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ n ∧ stepEnvs.length = n ∧ StreamSampleAligned envs t0 K stepEnvs ∧
      let (core', shared') := bioCoreSteps cid core shared stepEnvs
      runPicoCoreStream cid q shared envs readys t0 K = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' :=
  qPicoRv32_refines_bioCoreSteps_stream cid q core shared envs readys t0 n hlive hrel Inv
    hInv0 hInvPre hInvNext

/-! ## 3. Pure Ed25519 8-Word FIFO Encoding, 2×6-Comb Math & SafeGCD Bridge -/

/-- Pack a 32-byte little-endian value into 8 `BitVec 32` FIFO words. -/
def words8OfBytes32 (bs : List UInt8) : List (BitVec 32) :=
  (List.range 8).map fun k =>
    let b0 := bs.getD (4 * k) 0
    let b1 := bs.getD (4 * k + 1) 0
    let b2 := bs.getD (4 * k + 2) 0
    let b3 := bs.getD (4 * k + 3) 0
    bytesToWordLE b0 b1 b2 b3

/-- Unpack 8 `BitVec 32` FIFO words into 32 little-endian bytes (`words32ToBytes`). -/
def bytes32OfWords8 (ws : List (BitVec 32)) : List UInt8 :=
  words32ToBytes ws

/-- Canonical 8-word `FIFO2` output specification for Ed25519 base-point scalar multiplication:
`words8OfBytes32 (Ed25519.edScalarmultBaseSpec r)`. -/
def edScalarmultBaseWords (r : List UInt8) : List (BitVec 32) :=
  words8OfBytes32 (edScalarmultBaseSpec r)

theorem words8OfBytes32_length (bs : List UInt8) : (words8OfBytes32 bs).length = 8 := by
  simp [words8OfBytes32]

theorem edScalarmultBaseWords_length (r : List UInt8) : (edScalarmultBaseWords r).length = 8 :=
  words8OfBytes32_length _

private theorem wordToBytesLE_bytesToWordLE (b0 b1 b2 b3 : UInt8) :
    wordToBytesLE (bytesToWordLE b0 b1 b2 b3) = [b0, b1, b2, b3] := by
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  simp only [wordToBytesLE, bytesToWordLE, LeanQbe.T.Native.littleEndian, List.map_cons,
    List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
      simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
      try omega))

/-- Exact roundtrip: unpacking `words8OfBytes32 bs` recovers `bs` for any 32-byte list. -/
theorem bytes32OfWords8_words8OfBytes32 (bs : List UInt8) (hlen : bs.length = 32) :
    bytes32OfWords8 (words8OfBytes32 bs) = bs := by
  have hblk : ∀ (n : Nat) (l : List UInt8), l.length = 4 * n →
      ((List.range n).map fun k =>
        wordToBytesLE (bytesToWordLE (l.getD (4 * k) 0) (l.getD (4 * k + 1) 0)
          (l.getD (4 * k + 2) 0) (l.getD (4 * k + 3) 0))).flatten = l := by
    intro n
    induction n with
    | zero =>
      intro l hl
      cases l <;> simp_all
    | succ m ih =>
      intro l hl
      match l, hl with
      | b0 :: b1 :: b2 :: b3 :: rest, hl =>
        rw [List.range_succ_eq_map, List.map_cons, List.flatten_cons]
        have h0 : (b0 :: b1 :: b2 :: b3 :: rest).getD 0 0 = b0 := rfl
        have h1 : (b0 :: b1 :: b2 :: b3 :: rest).getD 1 0 = b1 := rfl
        have h2 : (b0 :: b1 :: b2 :: b3 :: rest).getD 2 0 = b2 := rfl
        have h3 : (b0 :: b1 :: b2 :: b3 :: rest).getD 3 0 = b3 := rfl
        rw [Nat.mul_zero, h0, h1, h2, h3, wordToBytesLE_bytesToWordLE]
        simp only [List.cons_append, List.nil_append, List.map_map, Function.comp_def]
        have htail := ih rest (by
          simp only [List.length_cons] at hl
          omega)
        have hg : ∀ k i,
            (b0 :: b1 :: b2 :: b3 :: rest).getD (4 * (k + 1) + i) 0 =
              rest.getD (4 * k + i) 0 := fun k i => by
          rw [show 4 * (k + 1) + i = (4 * k + i) + 4 by omega]
          rfl
        have hg0 : ∀ k,
            (b0 :: b1 :: b2 :: b3 :: rest).getD (4 * (k + 1)) 0 = rest.getD (4 * k) 0 := fun k => by
          simpa only [Nat.add_zero] using hg k 0
        rw [show ((List.range m).map fun x =>
            wordToBytesLE (bytesToWordLE
              ((b0 :: b1 :: b2 :: b3 :: rest).getD (4 * (x + 1)) 0)
              ((b0 :: b1 :: b2 :: b3 :: rest).getD (4 * (x + 1) + 1) 0)
              ((b0 :: b1 :: b2 :: b3 :: rest).getD (4 * (x + 1) + 2) 0)
              ((b0 :: b1 :: b2 :: b3 :: rest).getD (4 * (x + 1) + 3) 0))).flatten = rest by
          simpa only [hg0, hg] using htail]
  have hflat : ∀ ws : List (BitVec 32), words32ToBytes ws = (ws.map wordToBytesLE).flatten := by
    intro ws
    induction ws with
    | nil => rfl
    | cons _ _ ih => simp [words32ToBytes, ih]
  unfold bytes32OfWords8 words8OfBytes32
  rw [hflat, List.map_map]
  exact hblk 8 bs hlen

/-- Exact roundtrip: `bytes32OfWords8 (edScalarmultBaseWords r) = edScalarmultBaseSpec r`. -/
theorem bytes32OfWords8_edScalarmultBaseWords (r : List UInt8) :
    bytes32OfWords8 (edScalarmultBaseWords r) = edScalarmultBaseSpec r :=
  bytes32OfWords8_words8OfBytes32 _ (natToLEBytes_length 32 _)

/-- Constant-time odd scalar adjustment: `k = r` if `r` is odd, else `k = r + L`. -/
def combOddScalar (r : Nat) : Nat :=
  if r % 2 = 1 then r else r + edL

/-- 264-bit shifted scalar `b = (k >> 1) | 2^263` used by `c1_get_cmd` (3-core) and
`c2_get_cmd` (4-core). -/
def combShiftedScalar (k : Nat) : Nat :=
  k / 2 + 2 ^ 263

/-- Extract 6 comb tooth bits (`t = 5..0`, spacing 22) for column `j ∈ 0..21`, half `isHi`. -/
def combRawTooth (k j : Nat) (isHi : Bool) : Nat :=
  let b := combShiftedScalar k
  let base := j + (if isHi then 132 else 0)
  (List.range 6).foldl (fun acc t =>
    let pos := base + 22 * (5 - t)
    2 * acc + (b / 2 ^ pos) % 2) 0

/-- Exact signed 2×6-comb command word `(neg_bit << 31) | (is_hi << 10) | (idx << 5)`
computed by `c1_get_cmd` and `c2_get_cmd`. -/
def combCmdWord (k j : Nat) (isHi : Bool) : BitVec 32 :=
  let raw := combRawTooth k j isHi
  let b5 := raw / 32
  let negMask : BitVec 32 := BitVec.ofNat 32 b5 - 1#32
  let idx := (BitVec.ofNat 32 raw ^^^ negMask) &&& 31#32
  (negMask <<< 31) ||| (BitVec.ofNat 32 (if isHi then 1 else 0) <<< 10) ||| (idx <<< 5)

/-- Signed table scalar `s(isHi, idx)` for the 64-entry precomputed 2×6-comb table. -/
def combTableScalar (isHi : Bool) (idx : Nat) : Int :=
  let base : Int :=
    (2 ^ 110 : Int) +
    ((List.range 5).foldl (fun acc t =>
      acc + (if (idx / 2 ^ t) % 2 = 1 then (2 ^ (22 * t) : Int) else -(2 ^ (22 * t) : Int))) 0)
  if isHi then base * (2 ^ 132 : Int) else base

/-- Single signed comb contribution for column `j`, half `isHi` from `b = combShiftedScalar k`. -/
def combSignedTerm (k j : Nat) (isHi : Bool) : Int :=
  let raw := combRawTooth k j isHi
  let neg := raw / 32 = 0
  let idx := if neg then (31 - raw % 32) else raw % 32
  let s := combTableScalar isHi idx
  if neg then -s else s

/-- Horner reconstruction of the signed 2×6-comb scalar across columns `j = 21` down to `0`. -/
def combReconstructScalar (k : Nat) : Int :=
  (List.range 22).foldl (fun acc step =>
    let j := 21 - step
    2 * acc + combSignedTerm k j true + combSignedTerm k j false) 0

theorem combOddScalar_odd (r : Nat) : combOddScalar r % 2 = 1 := by
  unfold combOddScalar
  have hL : edL % 2 = 1 := by decide
  split <;> omega

/-- Projective negation of an extended Edwards point `(-X : -Y : -Z : -T)` (used by 4-core
`pt_dbl` to avoid a separate negation step). -/
def edPointProjNeg (P : ExtPoint) : ExtPoint :=
  ⟨feNeg P.X, feNeg P.Y, feNeg P.Z, feNeg P.T⟩

end

private theorem int_neg_mod_eq (x : Int) : (-(x % p25519)) % p25519 = (-x) % p25519 := by
  rw [show -(x % p25519) = (-1 : Int) * (x % p25519) by omega,
      show -x = (-1 : Int) * x by omega, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

private theorem feNeg_intMod (a : Nat) :
    ((feNeg a : Nat) : Int) % p25519 = (-(a : Int)) % p25519 := by
  have ha := Nat.mod_lt a p25519_pos
  simp only [feNeg, feSub, Nat.zero_add, Int.natCast_emod, Int.emod_emod,
    Int.natCast_sub (Nat.le_of_lt ha)]
  rw [Int.sub_emod, Int.emod_self, Int.zero_sub, Int.emod_emod, int_neg_mod_eq]

private theorem feSub_intMod (a b : Nat) :
    ((feSub a b : Nat) : Int) % p25519 = ((a : Int) - b) % p25519 := by
  have hb := Nat.mod_lt b p25519_pos
  simp only [feSub, Int.natCast_emod, Int.emod_emod,
    Int.natCast_sub (Nat.le_trans (Nat.le_of_lt hb) (Nat.le_add_left _ _)), Int.natCast_add]
  rw [show (a : Int) + p25519 - (b : Int) % p25519 =
        ((a : Int) - (b : Int) % p25519) + p25519 by omega,
      Int.add_emod_right, Int.sub_emod, Int.emod_emod, ← Int.sub_emod]

private theorem nat_eq_of_intMod_eq {a b : Nat} (ha : a < p25519) (hb : b < p25519)
    (h : (a : Int) % p25519 = (b : Int) % p25519) : a = b := by
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast ha),
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hb)] at h
  exact Int.ofNat.inj h

private theorem feMul_neg_neg (a b : Nat) : feMul (feNeg a) (feNeg b) = feMul a b := by
  apply nat_eq_of_intMod_eq (feMul_lt _ _) (feMul_lt _ _)
  simp only [feMul, Int.natCast_emod, Int.emod_emod, Int.natCast_mul]
  rw [Int.mul_emod, feNeg_intMod, feNeg_intMod, ← Int.mul_emod, Int.neg_mul_neg]

private theorem feMul_neg_right (a b : Nat) : feMul a (feNeg b) = feNeg (feMul a b) := by
  apply nat_eq_of_intMod_eq (feMul_lt _ _) (feNeg_lt _)
  simp only [feNeg_intMod, feMul, Int.natCast_emod, Int.emod_emod, Int.natCast_mul]
  rw [Int.mul_emod, feNeg_intMod, ← Int.mul_emod, Int.mul_neg, int_neg_mod_eq]

private theorem feMul_neg_left (a b : Nat) : feMul (feNeg a) b = feNeg (feMul a b) := by
  rw [show feMul (feNeg a) b = feMul b (feNeg a) by simp [feMul, Nat.mul_comm],
      feMul_neg_right, show feMul b a = feMul a b by simp [feMul, Nat.mul_comm]]

private theorem feSub_swap (a b : Nat) : feSub b a = feNeg (feSub a b) := by
  apply nat_eq_of_intMod_eq (feSub_lt _ _) (feNeg_lt _)
  rw [feSub_intMod, feNeg_intMod, ← int_neg_mod_eq, feSub_intMod, int_neg_mod_eq]
  congr 1
  omega

private theorem feNeg_feNeg (a : Nat) : feNeg (feNeg a) = a % p25519 := by
  apply nat_eq_of_intMod_eq (feNeg_lt _) (Nat.mod_lt _ p25519_pos)
  rw [feNeg_intMod, ← int_neg_mod_eq, feNeg_intMod, int_neg_mod_eq, Int.neg_neg,
      Int.natCast_emod, Int.emod_emod]

public section

/-- Projective negation preserves `ExtPoint.Equiv` (`(-X)*Z ≡ X*(-Z)` and `(-Y)*Z ≡ Y*(-Z)`). -/
theorem edPointProjNeg_equiv (P : ExtPoint) : (edPointProjNeg P).Equiv P :=
  ⟨(feMul_neg_left P.X P.Z).trans (feMul_neg_right P.X P.Z).symm,
   (feMul_neg_left P.Y P.Z).trans (feMul_neg_right P.Y P.Z).symm⟩

/-- Projective negation preserves `edPointEncode`: `(-X : -Y : -Z : -T)` encodes to the exact
same 32-byte RFC 8032 point compression as `(X : Y : Z : T)`. -/
theorem edPointProjNeg_encode (P : ExtPoint) :
    edPointEncode (edPointProjNeg P) = edPointEncode P := by
  have hpowNeg : ∀ z : Nat,
      (feNeg z) ^ (p25519 - 2) % p25519 = feNeg (z ^ (p25519 - 2) % p25519) := fun z => by
    have hneg : ∀ k : Nat, ((feNeg z : Nat) : Int) ^ k % p25519 =
        ((-1 : Int) ^ k * (z : Int) ^ k) % p25519 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.mul_emod, ih, feNeg_intMod,
            ← Int.mul_emod]
        congr 1
        grind
    have h1 := hneg (p25519 - 2)
    rw [show (-1 : Int) ^ (p25519 - 2) = -1 by
      rw [show p25519 - 2 = 2 * ((p25519 - 2) / 2) + 1 by decide, Int.pow_add, Int.pow_mul,
          show (-1 : Int) ^ 2 = 1 from rfl, Int.one_pow, Int.one_mul, Int.pow_one]] at h1
    apply nat_eq_of_intMod_eq (Nat.mod_lt _ p25519_pos) (feNeg_lt _)
    rw [feNeg_intMod, Int.natCast_emod, Int.emod_emod, Int.natCast_pow, h1,
        Int.natCast_emod, Int.natCast_pow, int_neg_mod_eq]
    congr 1
    omega
  unfold edPointEncode
  dsimp only [edPointProjNeg]
  rw [feInv_eq_pow, feInv_eq_pow, hpowNeg, feMul_neg_neg, feMul_neg_neg]

/-- Coordinate-split extended doubling matching 4-core `pt_dbl` projective negation:
`(-X' : -Y' : -Z' : -T')` encodes identically to `edPointDouble P`. -/
theorem edPointDouble_coordSplit_encode (P : ExtPoint) :
    let a := feSqr P.X
    let b := feSqr P.Y
    let c := feAdd (feSqr P.Z) (feSqr P.Z)
    let s := feSqr (feAdd P.X P.Y)
    let h' := feAdd a b
    let e_neg := feSub s h'
    let g_neg := feSub b a
    let f' := feSub c g_neg
    edPointEncode ⟨feMul e_neg f', feMul g_neg h', feMul f' g_neg, feMul e_neg h'⟩ =
      edPointEncode (edPointDouble P) := by
  have heq :
      (⟨feMul (feSub (feSqr (feAdd P.X P.Y)) (feAdd (feSqr P.X) (feSqr P.Y)))
          (feSub (feAdd (feSqr P.Z) (feSqr P.Z)) (feSub (feSqr P.Y) (feSqr P.X))),
        feMul (feSub (feSqr P.Y) (feSqr P.X)) (feAdd (feSqr P.X) (feSqr P.Y)),
        feMul (feSub (feAdd (feSqr P.Z) (feSqr P.Z)) (feSub (feSqr P.Y) (feSqr P.X)))
          (feSub (feSqr P.Y) (feSqr P.X)),
        feMul (feSub (feSqr (feAdd P.X P.Y)) (feAdd (feSqr P.X) (feSqr P.Y)))
          (feAdd (feSqr P.X) (feSqr P.Y))⟩ : ExtPoint) =
      edPointProjNeg (edPointDouble P) := by
    unfold edPointProjNeg edPointDouble
    dsimp only
    congr 1
    · rw [feSub_swap (feSub _ _) (feAdd _ _), feMul_neg_right]
    · rw [feMul_neg_right, feNeg_feNeg, Nat.mod_eq_of_lt (feMul_lt _ _)]
    · rw [feSub_swap (feSub _ _) (feAdd _ _), feMul_neg_left]
    · rw [feMul_neg_right, feNeg_feNeg, Nat.mod_eq_of_lt (feMul_lt _ _)]
  dsimp only
  rw [heq]
  exact edPointProjNeg_encode _

/-- SafeGCD 590-step field inversion agreement with `Ed25519.feInv`. -/
theorem safegcd_590_eq_feInv {z : Nat} {s d f g : Int} {m : DivstepMat}
    (hs : s = 1 ∨ s = -1)
    (hiter : divstep2Iter safeGcdSteps590 1 p25519 z = (d, f, g, m))
    (hf : f = s)
    (hfeInv : (z * feInv z) % p25519 = 1) :
    ((s * m.v * inv2_590) % p25519).toNat = feInv z := by
  have hinv : (s * m.v * inv2_590 * (z : Int)) % (p25519 : Int) = 1 :=
    divstep2_590_modinv hs hiter hf
  have hlt : feInv z < p25519 := by
    rw [feInv_eq_pow]
    exact Nat.mod_lt _ p25519_pos
  have hmod : (s * m.v * inv2_590) % p25519 = (feInv z : Int) := by
    have h1 : (s * m.v * inv2_590 * (z : Int) * (feInv z : Int)) % p25519 = (feInv z : Int) := by
      rw [Int.mul_emod, hinv, Int.one_mul, Int.emod_emod,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)]
    have h2 : (s * m.v * inv2_590 * ((z : Int) * (feInv z : Int))) % p25519 =
        (s * m.v * inv2_590) % p25519 := by
      rw [Int.mul_emod, show ((z : Int) * (feInv z : Int)) % p25519 = 1 by exact_mod_cast hfeInv,
          Int.mul_one, Int.emod_emod]
    rw [Int.mul_assoc] at h1
    exact h2.symm.trans h1
  rw [hmod]
  rfl

/-! ## 4. Additional Pure-`BioIsa` Helpers, Comb Reconstruction & `BioSystem` Composition -/

/-- Exact 8-word little-endian representation of the Ed25519 group order `L = edL`
embedded in `.rodata` of `ed25519_3core_c1` (`0x0f10`) and `ed25519_4core_c2` (`0x0ea8`). -/
@[expose] def ed25519ConstLWords : List (BitVec 32) :=
  [ 0x5cf5d3ed#32, 0x5812631a#32, 0xa2f79cd6#32, 0x14def9de#32
  , 0x00000000#32, 0x00000000#32, 0x00000000#32, 0x10000000#32 ]

theorem ed25519ConstLWords_eq_edL :
    leBytesToNat (bytes32OfWords8 ed25519ConstLWords) = edL := by decide

theorem safeGcdE0Words_eq_inv2_590 :
    leBytesToNat (bytes32OfWords8 safeGcdE0Words) = inv2_590 := by decide

/-- Pure-`BioIsa` 2-step `_start` entry (`lui sp, 1; c.j main`) for any 16-bit jump image. -/
theorem stepCore_start_to_main_16 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e0 e1 : BioCoreEnv) (lo4 : BitVec 16) (ofs : Int) (mainPc : BitVec 32)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32)
    (h0 : bioFetchHalf cid sh 0#32 = 0x1137#16)
    (h0w : bioFetchWord32 cid sh 0#32 = 0x00001137#32)
    (h4 : bioFetchHalf cid sh 4#32 = lo4)
    (hj : bioIsJump16 lo4 ofs = true)
    (htgt : (4#32 + (Int64.ofInt ofs).toBitVec.setWidth 32) &&& ~~~1#32 = mainPc) :
    BioCoreSteps cid 2 c sh
      { c with pc := mainPc, regs := { c.regs with X2 := 0x1000#32 } } sh :=
  .step e0 (stepCore_start_lui_sp1 cid c sh e0 hnt hnp hpc h0 h0w)
    (.step e1 (stepCore_cJ_to cid _ sh e1 lo4 ofs mainPc hnt hnp
      (show (4#32 &&& ~~~1#32 : BitVec 32) = 4#32 from rfl) h4 hj htgt) (.zero _ _))

/-- Pure-`BioIsa` 2-step `_start` entry (`lui sp, 1; jal x0, main`) for any 32-bit jump image. -/
theorem stepCore_start_to_main_32 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e0 e1 : BioCoreEnv) (w4 : BitVec 32) (ofs : Int) (mainPc : BitVec 32)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0#32)
    (h0 : bioFetchHalf cid sh 0#32 = 0x1137#16)
    (h0w : bioFetchWord32 cid sh 0#32 = 0x00001137#32)
    (h4 : bioFetchHalf cid sh 4#32 = w4.extractLsb' 0 16)
    (h4w : bioFetchWord32 cid sh 4#32 = w4)
    (hj : bioIsJump32 w4 ofs = true)
    (htgt : (4#32 + (Int64.ofInt ofs).toBitVec.setWidth 32) &&& ~~~1#32 = mainPc) :
    BioCoreSteps cid 2 c sh
      { c with pc := mainPc, regs := { c.regs with X2 := 0x1000#32 } } sh :=
  .step e0 (stepCore_start_lui_sp1 cid c sh e0 hnt hnp hpc h0 h0w)
    (.step e1 (stepCore_jal32_to cid _ sh e1 w4 ofs mainPc hnt hnp
      (show (4#32 &&& ~~~1#32 : BitVec 32) = 4#32 from rfl) h4 h4w hj htgt) (.zero _ _))

/-- Pure-`BioIsa` execution of `c.mv a3, x17` (`0x86c6#16`, pop FIFO1 into `X13`). -/
theorem stepCore_popFifo1_a3 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (heven : c.pc &&& ~~~1#32 = c.pc) (hr : (sh.fifos.get ⟨1, by decide⟩).readable = true)
    (hfetch : bioFetchHalf cid sh c.pc = 0x86c6#16) :
    let (v, f') := (sh.fifos.get ⟨1, by decide⟩).pop
    stepCore cid c sh env =
      ({ c with pc := (c.pc + 2#32) &&& ~~~1#32, regs := { c.regs with X13 := v } },
       { sh with fifos := sh.fifos.set ⟨1, by decide⟩ f' }, .stepped) := by
  rw [stepCore_of_c16 cid c sh env 0x86c6#16
    ⟨⟨.ADD .x13 .x0 .x17⟩, 2, .x0, .x17, true, true, some .x13⟩
    hnt hnp heven hfetch rfl rfl (by decide)]
  simpa only [BioRegs.set] using
    stepCoreCleanOp_cMv_popFifo_ok cid c sh env ⟨1, by decide⟩ .x13 (by decide) (by decide) hr heven

/-- Pure-`BioIsa` execution of `c.mv x19, a5` (`0x89be#16`, push `X15` to FIFO3, used for
4-core C3 `f_sign -> x19`). -/
theorem stepCore_pushFifo3_a5 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (heven : c.pc &&& ~~~1#32 = c.pc) (hw : (sh.fifos.get ⟨3, by decide⟩).writable = true)
    (hfetch : bioFetchHalf cid sh c.pc = 0x89be#16) :
    let f' := (sh.fifos.get ⟨3, by decide⟩).push c.regs.X15
    stepCore cid c sh env =
      ({ c with pc := (c.pc + 2#32) &&& ~~~1#32 },
       { sh with fifos := sh.fifos.set ⟨3, by decide⟩ f' }, .stepped) := by
  rw [stepCore_of_c16 cid c sh env 0x89be#16
    ⟨⟨.ADD .x19 .x0 .x15⟩, 2, .x0, .x15, true, true, some .x19⟩
    hnt hnp heven hfetch rfl rfl (by decide)]
  exact stepCoreCleanOp_cMv_pushFifo_ok cid c sh env ⟨3, by decide⟩ .x15 (by decide) hw heven

/-- Pure-`BioIsa` execution of `c.mv x16, a5` (`0x883e#16`, push `X15` to FIFO0, used for
3-core C1 `f_sign -> x16`). -/
theorem stepCore_pushFifo0_a5 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (heven : c.pc &&& ~~~1#32 = c.pc) (hw : (sh.fifos.get ⟨0, by decide⟩).writable = true)
    (hfetch : bioFetchHalf cid sh c.pc = 0x883e#16) :
    let f' := (sh.fifos.get ⟨0, by decide⟩).push c.regs.X15
    stepCore cid c sh env =
      ({ c with pc := (c.pc + 2#32) &&& ~~~1#32 },
       { sh with fifos := sh.fifos.set ⟨0, by decide⟩ f' }, .stepped) := by
  rw [stepCore_of_c16 cid c sh env 0x883e#16
    ⟨⟨.ADD .x16 .x0 .x15⟩, 2, .x0, .x15, true, true, some .x16⟩
    hnt hnp heven hfetch rfl rfl (by decide)]
  exact stepCoreCleanOp_cMv_pushFifo_ok cid c sh env ⟨0, by decide⟩ .x15 (by decide) hw heven

/-- Pure-`BioIsa` PC trace recorded by executing `envs` on core `cid`. -/
@[expose] def corePcTrace (cid : CoreId) :
    BioCoreState → BioSharedState → List BioCoreEnv → List (BitVec 32)
  | _, _, [] => []
  | c, sh, e :: rest =>
    let (c', sh', _) := stepCore cid c sh e
    c.pc :: corePcTrace cid c' sh' rest

/-- Exact `BioSystem` step lifting from a single `stepCore` derivation on an enabled core. -/
theorem stepSystem_coreStep_of_stepCore (sys : BioSystem) (cid : CoreId) (clk : BitVec 30)
    (c' : BioCoreState) (sh' : BioSharedState) (st : StepStatus)
    (hen : sys.coreEnabled.get cid = true)
    (hs : stepCore cid (sys.cores.get cid) sys.shared { quantum := false, clkCount := clk } =
      (c', sh', st)) :
    stepSystem sys (.coreStep cid clk) =
      ({ sys with cores := sys.cores.set cid c', shared := sh' }, some st) := by
  unfold stepSystem
  simp only [hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs]

/-- Transitivity of multi-core `BioSystemSteps`. -/
theorem bioSystemSteps_trans {evs1 evs2 : List BioEvent} {s0 s1 s2 : BioSystem}
    (h1 : BioSystemSteps evs1 s0 s1) (h2 : BioSystemSteps evs2 s1 s2) :
    BioSystemSteps (evs1 ++ evs2) s0 s2 := by
  induction h1 with
  | nil _ => simpa using h2
  | cons hs _ ih => exact .cons hs (ih h2)

/-- Single-event `BioSystemSteps`. -/
theorem bioSystemSteps_single {ev : BioEvent} {s0 s1 : BioSystem}
    (h : (stepSystem s0 ev).1 = s1) : BioSystemSteps [ev] s0 s1 :=
  .cons h (.nil _)

private theorem combRawTooth_eq_sum (k j : Nat) (isHi : Bool) :
    let b := combShiftedScalar k
    let base := j + (if isHi then 132 else 0)
    combRawTooth k j isHi =
      (b / 2 ^ (base + 110)) % 2 * 32 + (b / 2 ^ (base + 88)) % 2 * 16 +
      (b / 2 ^ (base + 66)) % 2 * 8 + (b / 2 ^ (base + 44)) % 2 * 4 +
      (b / 2 ^ (base + 22)) % 2 * 2 + (b / 2 ^ base) % 2 := by
  unfold combRawTooth
  rw [show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl,
      List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons,
      List.foldl_cons, List.foldl_cons, List.foldl_nil]
  dsimp only
  rw [show 22 * (5 - 0) = 110 from rfl, show 22 * (5 - 1) = 88 from rfl,
      show 22 * (5 - 2) = 66 from rfl, show 22 * (5 - 3) = 44 from rfl,
      show 22 * (5 - 4) = 22 from rfl, show 22 * (5 - 5) = 0 from rfl, Nat.add_zero]
  exact (fun a5 a4 a3 a2 a1 a0 : Nat => (by omega :
    2 * (2 * (2 * (2 * (2 * (2 * 0 + a5) + a4) + a3) + a2) + a1) + a0 =
    a5 * 32 + a4 * 16 + a3 * 8 + a2 * 4 + a1 * 2 + a0)) _ _ _ _ _ _

private def combSBit (b i : Nat) : Int :=
  2 * (((b / 2 ^ i) % 2 : Nat) : Int) - 1

private theorem combSignedTerm_bits6 (isHi : Bool) (c0 c1 c2 c3 c4 c5 : Nat)
    (hc0 : c0 < 2) (hc1 : c1 < 2) (hc2 : c2 < 2)
    (hc3 : c3 < 2) (hc4 : c4 < 2) (hc5 : c5 < 2) :
    let raw := c5 * 32 + c4 * 16 + c3 * 8 + c2 * 4 + c1 * 2 + c0
    let neg := raw / 32 = 0
    let idx := if neg then 31 - raw % 32 else raw % 32
    let s := combTableScalar isHi idx
    let sum6 : Int :=
      ((((((2 * (c0 : Int) - 1) * 2 ^ (22 * 0) + (2 * (c1 : Int) - 1) * 2 ^ (22 * 1)) +
        (2 * (c2 : Int) - 1) * 2 ^ (22 * 2)) + (2 * (c3 : Int) - 1) * 2 ^ (22 * 3)) +
        (2 * (c4 : Int) - 1) * 2 ^ (22 * 4)) + (2 * (c5 : Int) - 1) * 2 ^ (22 * 5))
    (if neg then -s else s) = if isHi then sum6 * 2 ^ 132 else sum6 := by
  have hsign : ∀ (c : Nat) (p : Int), c < 2 →
      (if c = 1 then p else -p) = (2 * (c : Int) - 1) * p := fun c p hc => by
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> simp <;> omega
  have hsignN : ∀ (c : Nat) (p : Int), c < 2 →
      -(if 1 - c = 1 then p else -p) = (2 * (c : Int) - 1) * p := fun c p hc => by
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> simp <;> omega
  have hlinN : ∀ (a0 a1 a2 a3 a4 a5 : Int),
      -(a5 + ((((a0 + a1) + a2) + a3) + a4)) =
      (((((-a0) + (-a1)) + (-a2)) + (-a3)) + (-a4)) + (-a5) := by
    intros
    omega
  have hlinP : ∀ (a0 a1 a2 a3 a4 a5 : Int),
      a5 + ((((a0 + a1) + a2) + a3) + a4) = ((((a0 + a1) + a2) + a3) + a4) + a5 := by
    intros
    omega
  let m := c4 * 16 + c3 * 8 + c2 * 4 + c1 * 2 + c0
  have hm : m < 32 := by omega
  dsimp only
  unfold combTableScalar
  rw [show List.range 5 = [0, 1, 2, 3, 4] from rfl,
      List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons,
      List.foldl_nil]
  dsimp only
  rw [Int.zero_add, Nat.pow_zero, Nat.pow_one, show (2 : Nat) ^ 2 = 4 from rfl,
      show (2 : Nat) ^ 3 = 8 from rfl, show (2 : Nat) ^ 4 = 16 from rfl,
      show c5 * 32 + c4 * 16 + c3 * 8 + c2 * 4 + c1 * 2 + c0 = c5 * 32 + m by omega]
  rcases (by omega : c5 = 0 ∨ c5 = 1) with rfl | rfl
  · rw [show (0 * 32 + m) / 32 = 0 by omega, show (0 * 32 + m) % 32 = m by omega,
        ite_eq_left rfl, ite_eq_left rfl,
        show (31 - m) / 1 % 2 = 1 - c0 by omega, show (31 - m) / 2 % 2 = 1 - c1 by omega,
        show (31 - m) / 4 % 2 = 1 - c2 by omega, show (31 - m) / 8 % 2 = 1 - c3 by omega,
        show (31 - m) / 16 % 2 = 1 - c4 by omega]
    have hcore : -((2 : Int) ^ 110 +
        (((((if 1 - c0 = 1 then (2 : Int) ^ (22 * 0) else -(2 : Int) ^ (22 * 0)) +
          (if 1 - c1 = 1 then 2 ^ (22 * 1) else -(2 ^ (22 * 1)))) +
          (if 1 - c2 = 1 then 2 ^ (22 * 2) else -(2 ^ (22 * 2)))) +
          (if 1 - c3 = 1 then 2 ^ (22 * 3) else -(2 ^ (22 * 3)))) +
          (if 1 - c4 = 1 then 2 ^ (22 * 4) else -(2 ^ (22 * 4))))) =
        ((((2 * (c0 : Int) - 1) * 2 ^ (22 * 0) + (2 * (c1 : Int) - 1) * 2 ^ (22 * 1)) +
          (2 * (c2 : Int) - 1) * 2 ^ (22 * 2)) + (2 * (c3 : Int) - 1) * 2 ^ (22 * 3)) +
          (2 * (c4 : Int) - 1) * 2 ^ (22 * 4) + (2 * ((0 : Nat) : Int) - 1) * 2 ^ (22 * 5) := by
      rw [Int.natCast_zero, Int.mul_zero, Int.zero_sub, Int.neg_mul, Int.one_mul,
          hlinN, hsignN c0 _ hc0, hsignN c1 _ hc1, hsignN c2 _ hc2,
          hsignN c3 _ hc3, hsignN c4 _ hc4]
    cases isHi
    · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
      exact hcore
    · rw [ite_eq_left rfl, ite_eq_left rfl, ← Int.neg_mul, hcore]
  · rw [show (1 * 32 + m) / 32 = 1 by omega, show (1 * 32 + m) % 32 = m by omega,
        ite_eq_right (by decide : ¬ (1 = 0)), ite_eq_right (by decide : ¬ (1 = 0)),
        show m / 1 % 2 = c0 by omega, show m / 2 % 2 = c1 by omega,
        show m / 4 % 2 = c2 by omega, show m / 8 % 2 = c3 by omega,
        show m / 16 % 2 = c4 by omega]
    have hcore : (2 : Int) ^ 110 +
        (((((if c0 = 1 then (2 : Int) ^ (22 * 0) else -(2 : Int) ^ (22 * 0)) +
          (if c1 = 1 then 2 ^ (22 * 1) else -(2 ^ (22 * 1)))) +
          (if c2 = 1 then 2 ^ (22 * 2) else -(2 ^ (22 * 2)))) +
          (if c3 = 1 then 2 ^ (22 * 3) else -(2 ^ (22 * 3)))) +
          (if c4 = 1 then 2 ^ (22 * 4) else -(2 ^ (22 * 4)))) =
        ((((2 * (c0 : Int) - 1) * 2 ^ (22 * 0) + (2 * (c1 : Int) - 1) * 2 ^ (22 * 1)) +
          (2 * (c2 : Int) - 1) * 2 ^ (22 * 2)) + (2 * (c3 : Int) - 1) * 2 ^ (22 * 3)) +
          (2 * (c4 : Int) - 1) * 2 ^ (22 * 4) + (2 * ((1 : Nat) : Int) - 1) * 2 ^ (22 * 5) := by
      rw [Int.natCast_one, show (2 : Int) * 1 - 1 = 1 from rfl, Int.one_mul,
          hlinP, hsign c0 _ hc0, hsign c1 _ hc1, hsign c2 _ hc2,
          hsign c3 _ hc3, hsign c4 _ hc4]
    cases isHi
    · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
      exact hcore
    · rw [ite_eq_left rfl, ite_eq_left rfl, hcore]

private theorem combSignedTerm_eq_fold (k j : Nat) (isHi : Bool) :
    let b := combShiftedScalar k
    let base := j + (if isHi then 132 else 0)
    let sum6 : Int :=
      (List.range 6).foldl (fun acc t => acc + combSBit b (base + 22 * t) * (2 : Int) ^ (22 * t)) 0
    combSignedTerm k j isHi = if isHi then sum6 * 2 ^ 132 else sum6 := by
  dsimp only
  unfold combSignedTerm combSBit
  rw [combRawTooth_eq_sum k j isHi, show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl,
      List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons,
      List.foldl_cons, List.foldl_cons, List.foldl_nil]
  dsimp only
  rw [Int.zero_add, Nat.mul_zero, Nat.add_zero, show 22 * 1 = 22 from rfl,
      show 22 * 2 = 44 from rfl, show 22 * 3 = 66 from rfl,
      show 22 * 4 = 88 from rfl, show 22 * 5 = 110 from rfl]
  exact combSignedTerm_bits6 isHi _ _ _ _ _ _
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

private theorem foldl_add_congr {α : Type} (f g : α → Int) (l : List α) (a : Int)
    (h : ∀ x ∈ l, f x = g x) :
    l.foldl (fun acc x => acc + f x) a = l.foldl (fun acc x => acc + g x) a := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, h x (by simp)]
    exact ih _ fun y hy => h y (by simp [hy])

private theorem foldl_add_shift {α : Type} (f : α → Int) (l : List α) (a : Int) :
    l.foldl (fun x i => x + f i) a = a + l.foldl (fun x i => x + f i) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (a + f x), ih (f x), Int.add_assoc]

private theorem foldl_add_mul_right {α : Type} (f : α → Int) (c : Int) (l : List α) (a : Int) :
    l.foldl (fun x i => x + f i) a * c = l.foldl (fun x i => x + f i * c) (a * c) := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (a + f x), Int.add_mul]

private theorem foldl_sbit_eq (n b : Nat) (hb : b < 2 ^ n) :
    (List.range n).foldl (fun acc i => acc + combSBit b i * (2 : Int) ^ i) 0 =
      2 * (b : Int) - ((2 : Int) ^ n - 1) := by
  induction n generalizing b with
  | zero =>
    simp only [Nat.pow_zero] at hb
    rw [show b = 0 by omega]
    rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [foldl_add_congr (fun i => combSBit b i * (2 : Int) ^ i)
        (fun i => combSBit (b % 2 ^ m) i * (2 : Int) ^ i) _ 0 (fun i hi => by
      have him := List.mem_range.mp hi
      congr 1
      unfold combSBit
      have hpow : 2 ^ m = 2 ^ (m - i) * 2 ^ i := by
        rw [← Nat.pow_add]
        congr 1
        omega
      have heven : 2 ∣ 2 ^ (m - i) := by
        rw [show m - i = (m - i - 1) + 1 by omega, Nat.pow_succ]
        exact Nat.dvd_mul_left 2 _
      rw [hpow, Nat.mod_mul_left_div_self, Nat.mod_mod_of_dvd _ heven]),
      ih (b % 2 ^ m) (Nat.mod_lt _ (Nat.pow_pos (by decide)))]
    have htop : b / 2 ^ m < 2 := Nat.div_lt_of_lt_mul (by
      rw [Nat.pow_succ] at hb
      exact hb)
    have hdm : ((b % 2 ^ m : Nat) : Int) + ((b / 2 ^ m % 2 : Nat) : Int) * (2 : Int) ^ m = b := by
      exact_mod_cast (by
        rw [Nat.mod_eq_of_lt htop, Nat.mul_comm, Nat.mod_add_div] :
        b % 2 ^ m + b / 2 ^ m % 2 * 2 ^ m = b)
    unfold combSBit
    rw [Int.pow_succ, Int.sub_mul, Int.one_mul, Int.mul_assoc]
    have : (2 : Int) ^ m * 2 = 2 * (2 : Int) ^ m := Int.mul_comm _ _
    omega

private theorem foldl_horner_eq (t : Nat → Int) (m : Nat) :
    (List.range m).foldl (fun acc step => 2 * acc + t step) 0 =
    (List.range m).foldl (fun acc step => acc + t step * (2 : Int) ^ (m - 1 - step)) 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    have hsc := foldl_add_mul_right (fun s => t s * (2 : Int) ^ (m - 1 - s)) 2 (List.range m) 0
    rw [Int.zero_mul, foldl_add_congr (fun s => t s * (2 : Int) ^ (m - 1 - s) * 2)
        (fun s => t s * (2 : Int) ^ (m + 1 - 1 - s)) _ 0 (fun s hs => by
      have hsm := List.mem_range.mp hs
      rw [Int.mul_assoc, show m + 1 - 1 - s = (m - 1 - s) + 1 by omega, Int.pow_succ])] at hsc
    rw [show m + 1 - 1 - m = 0 by omega, Int.pow_zero, Int.mul_one, Int.mul_comm 2, hsc]

private theorem foldl_rev_range (f : Nat → Int) (n : Nat) :
    (List.range n).foldl (fun x s => x + f (n - 1 - s)) 0 =
    (List.range n).foldl (fun x j => x + f j) 0 := by
  induction n with
  | zero => rfl
  | succ n ihn =>
    conv =>
      lhs
      rw [List.range_succ_eq_map]
    conv =>
      rhs
      rw [List.range_succ]
    rw [List.foldl_cons, List.foldl_map, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [Int.zero_add, Nat.add_sub_cancel, Nat.sub_zero]
    rw [foldl_add_shift,
        foldl_add_congr (fun s => f (n - (s + 1))) (fun s => f (n - 1 - s)) _ 0
          (fun s _ => congrArg f (by omega)), ihn, Int.add_comm]

private theorem foldl_swap_range (m n : Nat) (h : Nat → Nat → Int) :
    (List.range m).foldl (fun x i => x + (List.range n).foldl (fun y j => y + h i j) 0) 0 =
    (List.range n).foldl (fun y j => y + (List.range m).foldl (fun x i => x + h i j) 0) 0 := by
  induction m with
  | zero =>
    simp only [List.range_zero, List.foldl_nil]
    induction n with
    | zero => rfl
    | succ k ihk =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ihk]
      rfl
  | succ m ihm =>
    rw [@List.range_succ m, List.foldl_append, List.foldl_cons, List.foldl_nil, ihm]
    have hzip : ∀ (l : List Nat) (f1 f2 : Nat → Int) (a1 a2 : Int),
        l.foldl (fun x s => x + f1 s) a1 + l.foldl (fun x s => x + f2 s) a2 =
        l.foldl (fun x s => x + (f1 s + f2 s)) (a1 + a2) := fun l f1 f2 => by
      induction l with
      | nil =>
        intro _ _
        rfl
      | cons _ _ ihz =>
        intro a1 a2
        simp only [List.foldl_cons]
        rw [ihz]
        congr 1
        omega
    rw [hzip, Int.add_zero]
    congr 1
    funext y j
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem foldl_chunk_range (g : Nat → Int) (m : Nat) :
    (List.range (m * 22)).foldl (fun x i => x + g i) 0 =
    (List.range m).foldl
      (fun x t => x + (List.range 22).foldl (fun y j => y + g (j + 22 * t)) 0) 0 := by
  induction m with
  | zero => rfl
  | succ m ihm =>
    rw [show (m + 1) * 22 = m * 22 + 22 by omega, List.range_add, List.foldl_append,
        @List.range_succ m, List.foldl_append, List.foldl_cons, List.foldl_nil,
        foldl_add_shift, ihm, List.foldl_map]
    congr 2
    funext y j
    congr 1
    rw [show m * 22 + j = j + 22 * m by omega]

set_option exponentiation.threshold 512 in
/-- Exact mathematical soundness of the 2×6 signed comb scalar reconstruction used by
`ed25519_3core` (`c1_get_cmd`) and `ed25519_4core` (`c2_get_cmd`): for every odd 256-bit
scalar `k < 2^256`, the Horner sum over columns `j = 21..0` reconstructs `k` exactly. -/
theorem combReconstructScalar_eq (k : Nat) (hodd : k % 2 = 1) (hk : k < 2 ^ 256) :
    combReconstructScalar k = k := by
  have hk2 : 2 * ((k / 2 : Nat) : Int) + 1 = (k : Int) := by
    exact_mod_cast (by
      have := Nat.div_add_mod k 2
      rw [hodd] at this
      exact this : 2 * (k / 2) + 1 = k)
  let b := combShiftedScalar k
  let g : Nat → Int := fun i => combSBit b i * (2 : Int) ^ i
  have hterm : ∀ j : Nat,
      (combSignedTerm k j true + combSignedTerm k j false) * (2 : Int) ^ j =
      (List.range 12).foldl (fun acc t => acc + g (j + 22 * t)) 0 := fun j => by
    rw [combSignedTerm_eq_fold k j true, combSignedTerm_eq_fold k j false,
        ite_eq_left rfl, ite_eq_right Bool.false_ne_true, Int.add_mul,
        foldl_add_mul_right, foldl_add_mul_right, foldl_add_mul_right, Int.zero_mul, Int.zero_mul]
    rw [foldl_add_congr
          (fun t => combSBit b (j + (if true = true then 132 else 0) + 22 * t) *
            (2 : Int) ^ (22 * t) * 2 ^ 132 * 2 ^ j)
          (fun t => g (j + 22 * (6 + t))) _ 0 (fun t _ => by
            dsimp only [g]
            rw [ite_eq_left rfl, Int.mul_assoc, Int.mul_assoc, ← Int.pow_add, ← Int.pow_add,
                show j + 132 + 22 * t = j + 22 * (6 + t) by
                  clear hk hk2 hodd
                  omega,
                show 22 * t + (132 + j) = j + 22 * (6 + t) by
                  clear hk hk2 hodd
                  omega]),
        foldl_add_congr
          (fun t => combSBit b (j + (if false = true then 132 else 0) + 22 * t) *
            (2 : Int) ^ (22 * t) * 2 ^ j)
          (fun t => g (j + 22 * t)) _ 0 (fun t _ => by
            dsimp only [g]
            rw [ite_eq_right Bool.false_ne_true, Nat.add_zero, Int.mul_assoc,
              ← Int.pow_add, Nat.add_comm (22 * t) j]),
        show (12 : Nat) = 6 + 6 by rfl, List.range_add, List.foldl_append,
        List.foldl_map, Int.add_comm]
    exact (foldl_add_shift (fun y => g (j + 22 * (6 + y))) (List.range 6) _).symm
  unfold combReconstructScalar
  rw [show (List.range 22).foldl (fun acc step =>
        2 * acc + combSignedTerm k (21 - step) true + combSignedTerm k (21 - step) false) 0 =
      (List.range 22).foldl (fun acc step =>
        2 * acc + (combSignedTerm k (21 - step) true + combSignedTerm k (21 - step) false)) 0 by
      congr 1
      funext acc step
      exact Int.add_assoc _ _ _,
    foldl_horner_eq _ 22,
    foldl_add_congr
      (fun step => (combSignedTerm k (21 - step) true + combSignedTerm k (21 - step) false) *
        (2 : Int) ^ (22 - 1 - step))
      (fun step => (List.range 12).foldl (fun y t => y + g ((21 - step) + 22 * t)) 0) _ 0
      (fun step _ => hterm (21 - step)),
    foldl_rev_range (fun j => (List.range 12).foldl (fun y t => y + g (j + 22 * t)) 0) 22,
    foldl_swap_range 22 12 (fun j t => g (j + 22 * t)), ← foldl_chunk_range g 12]
  have hbLt : b < 2 ^ (263 + 1) := by
    have hle : 2 ^ 256 ≤ 2 ^ 263 := Nat.pow_le_pow_right (by decide) (by decide)
    have hhalf : k / 2 < 2 ^ 263 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self k 2) (Nat.lt_of_lt_of_le hk hle)
    rw [Nat.pow_succ, Nat.mul_two]
    exact Nat.add_lt_add_right hhalf _
  change (List.range (263 + 1)).foldl (fun acc i => acc + combSBit b i * (2 : Int) ^ i) 0 = k
  rw [foldl_sbit_eq (263 + 1) b hbLt]
  dsimp only [b]
  unfold combShiftedScalar
  rw [Int.pow_succ, Int.mul_comm _ 2, Int.natCast_add, Int.mul_add, Int.natCast_pow]
  exact (fun a p : Int => fun h : 2 * a + 1 = (k : Int) =>
    (by
      clear hk hk2 hodd b g hterm hbLt
      omega : 2 * a + 2 * p - (2 * p - 1) = (k : Int))) _ _ hk2

/-! ## 5. O(1)-Depth Chunked Image Indexing & `qPicoRv32` Park Lift -/

/-- Chunked list lookup (`O(chunks + chunkLen)` recursion depth, never flattening). -/
@[expose] def getChunked {α : Type} : List (List α) → Nat → Option α
  | [], _ => none
  | c :: rest, i => if i < c.length then c[i]? else getChunked rest (i - c.length)

/-- Chunked `.text` halfword lookup directly on `List BioTextRegion` (recursion depth ≤ 64). -/
@[expose] def getRegionHalf : List BioTextRegion → Nat → Option (BitVec 16)
  | [], _ => none
  | .exec cs :: rest, i =>
    let n := (cs.map List.length).sum
    if i < n then getChunked cs i else getRegionHalf rest (i - n)
  | .haltTrap n :: rest, i =>
    if i < n then some 0x0000#16 else getRegionHalf rest (i - n)
  | .inlinePool ws :: rest, i =>
    let n := ws.length * 2
    if i < n then
      let w := ws.getD (i / 2) 0#32
      some (if i % 2 = 0 then w.extractLsb' 0 16 else w.extractLsb' 16 16)
    else getRegionHalf rest (i - n)

private theorem getChunked_eq_flatten_getElem? {α : Type} (cs : List (List α)) (i : Nat) :
    getChunked cs i = cs.flatten[i]? := by
  induction cs generalizing i with
  | nil => rfl
  | cons c rest ih =>
    simp only [getChunked, List.flatten_cons]
    split
    · exact (List.getElem?_append_left ‹_›).symm
    · rw [List.getElem?_append_right (Nat.le_of_not_lt ‹_›)]
      exact ih _

private theorem word32ToHalfwords_flatten_getElem? (ws : List (BitVec 32)) (i : Nat)
    (hi : i < ws.length * 2) :
    (ws.map word32ToHalfwords).flatten[i]? =
      let w := ws.getD (i / 2) 0#32
      some (if i % 2 = 0 then w.extractLsb' 0 16 else w.extractLsb' 16 16) := by
  induction ws generalizing i with
  | nil => simp at hi
  | cons w rest ih =>
    simp only [List.map_cons, List.flatten_cons, word32ToHalfwords, List.cons_append,
      List.nil_append]
    match i with
    | 0 | 1 => rfl
    | k + 2 =>
      simp only [List.getElem?_cons_succ, List.length_cons] at hi ⊢
      rw [ih k (by omega)]
      simp [show (k + 2) / 2 = k / 2 + 1 by omega, show (k + 2) % 2 = k % 2 by omega]

private theorem getRegionHalf_eq_regionsToHalfwords_getElem? (rs : List BioTextRegion) (i : Nat) :
    getRegionHalf rs i = (regionsToHalfwords rs)[i]? := by
  induction rs generalizing i with
  | nil => rfl
  | cons r rest ih =>
    simp only [regionsToHalfwords, List.map_cons, List.flatten_cons]
    cases r with
    | exec cs =>
      simp only [getRegionHalf, BioTextRegion.toHalfwords]
      have hlen : cs.flatten.length = (cs.map List.length).sum := List.length_flatten
      split
      · rw [List.getElem?_append_left (by omega), getChunked_eq_flatten_getElem?]
      · rw [List.getElem?_append_right (by omega), hlen]
        exact ih _
    | haltTrap n =>
      simp only [getRegionHalf, BioTextRegion.toHalfwords]
      split
      · rw [List.getElem?_append_left (by simp [‹_›])]
        simp [‹_›]
      · rw [List.getElem?_append_right (by
            simp
            omega), List.length_replicate]
        exact ih _
    | inlinePool ws =>
      simp only [getRegionHalf, BioTextRegion.toHalfwords]
      have hlen : (ws.map word32ToHalfwords).flatten.length = ws.length * 2 := by
        induction ws with
        | nil => rfl
        | cons _ _ ihw =>
          simp [word32ToHalfwords] at ihw ⊢
          omega
      split
      · rw [List.getElem?_append_left (by omega), word32ToHalfwords_flatten_getElem? ws i ‹_›]
      · rw [List.getElem?_append_right (by omega), hlen]
        exact ih _

/-- Every certified `BioCryptoImage` fits within the 1024-word (4 KiB) BIO local SRAM. -/
theorem bioCryptoImageWords_length_le_1024 (img : BioCryptoImage)
    (hcert : checkBioCryptoImage img = true)
    (hpad : img.textBytes + img.padBytes + img.rodataBytes = img.imageBytes) :
    (bioCryptoImageWords img).length ≤ 1024 := by
  have hs := checkBioCryptoImage_sound img hcert
  simp only [bioCryptoImageWords, List.length_append, packHalfwordsLE_length,
    bioCryptoTextPaddedHalfwords, List.length_replicate]
  omega

/-- Fast O(1)-depth halfword fetch directly via `getRegionHalf img.textRegions (pc / 2)`. -/
theorem fetch_bioCryptoImage_half_of_region (cid : CoreId) (img : BioCryptoImage)
    (sh : BioSharedState) (hload : bioCryptoImemLoaded img (sh.imems.get cid))
    (hcert : checkBioCryptoImage img = true)
    (hfit : img.textBytes + img.padBytes ≤ 4096)
    (hpad : (img.textBytes + img.padBytes) % 4 = 0)
    (pc : Nat) (hw : BitVec 16) (heven : pc % 2 = 0) (hpc : pc + 2 ≤ img.textBytes)
    (hget : getRegionHalf img.textRegions (pc / 2) = some hw) :
    bioFetchHalf cid sh (BitVec.ofNat 32 pc) = hw := by
  have htxt := (checkBioCryptoImage_sound img hcert).2.2.1
  rw [fetch_bioCryptoImage_half cid img sh hload htxt hfit hpad pc heven hpc]
  have hopt : img.textHalfwords[pc / 2]? = some hw := by
    unfold BioCryptoImage.textHalfwords
    rw [← getRegionHalf_eq_regionsToHalfwords_getElem?, hget]
  rw [List.getElem?_eq_getElem (by omega)] at hopt
  exact Option.some.inj hopt

/-- Fast O(1)-depth 32-bit word fetch directly via two `getRegionHalf` lookups. -/
theorem fetch_bioCryptoImage_word32_of_region (cid : CoreId) (img : BioCryptoImage)
    (sh : BioSharedState) (hload : bioCryptoImemLoaded img (sh.imems.get cid))
    (hcert : checkBioCryptoImage img = true)
    (hfit : img.textBytes + img.padBytes ≤ 4096)
    (hpad : (img.textBytes + img.padBytes) % 4 = 0)
    (pc : Nat) (lo hi : BitVec 16) (heven : pc % 2 = 0) (hpc : pc + 4 ≤ img.textBytes)
    (hlo : getRegionHalf img.textRegions (pc / 2) = some lo)
    (hhi : getRegionHalf img.textRegions (pc / 2 + 1) = some hi) :
    bioFetchWord32 cid sh (BitVec.ofNat 32 pc) = hi ++ lo := by
  have hlo' :=
    fetch_bioCryptoImage_half_of_region cid img sh hload hcert hfit hpad pc lo heven (by omega) hlo
  have hhi' :=
    fetch_bioCryptoImage_half_of_region cid img sh hload hcert hfit hpad (pc + 2) hi (by omega) hpc
      (by rwa [show (pc + 2) / 2 = pc / 2 + 1 by omega])
  unfold bioFetchWord32
  change bioFetchHalf cid sh (BitVec.ofNat 32 pc + 2#32) ++
    bioFetchHalf cid sh (BitVec.ofNat 32 pc) = hi ++ lo
  rw [show BitVec.ofNat 32 pc + 2#32 = BitVec.ofNat 32 (pc + 2) by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega,
    hlo', hhi']

/-- Fast O(1)-depth `.rodata` word read directly via `getChunked img.rodataChunks k`. -/
theorem read_bioCryptoImage_rodata_of_chunk (cid : CoreId) (img : BioCryptoImage)
    (sh : BioSharedState) (hload : bioCryptoImemLoaded img (sh.imems.get cid))
    (hcert : checkBioCryptoImage img = true)
    (hroBase : img.rodataBase = img.textBytes + img.padBytes)
    (hfit : img.rodataBase + img.rodataBytes ≤ 4096)
    (k : Nat) (w : BitVec 32) (hk : k * 4 < img.rodataBytes)
    (hget : getChunked img.rodataChunks k = some w) :
    bioReadWord32 cid sh (BitVec.ofNat 32 (img.rodataBase + 4 * k)) = w := by
  have hs := checkBioCryptoImage_sound img hcert
  rw [read_bioCryptoImage_rodata cid img sh hload hs.2.2.1 hroBase hs.2.2.2.2.2.1
    (by omega) k (by omega)]
  have hopt : img.rodataWords[k]? = some w := by
    unfold BioCryptoImage.rodataWords
    rw [← getChunked_eq_flatten_getElem?, hget]
  rw [List.getElem?_eq_getElem (by omega)] at hopt
  exact Option.some.inj hopt

/-- Reusable Quartz `qPicoRv32` hardware stream lift for any `c.j +0` (`0xa001#16`) park loop. -/
theorem qPicoRv32_park_cJ_zero_lift (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (sh : BioSharedState) (envs : Nat → BioCoreEnv) (readys : Nat → Bool)
    (t0 n : Nat) (hlive : BusLive readys) (hrel : CoreBoundaryRel cid q core sh)
    (hnt : core.trapped = false) (hnp : core.pendingWb = none)
    (heven : core.pc &&& ~~~1#32 = core.pc)
    (hfetch : bioFetchHalf cid sh core.pc = 0xa001#16)
    (hnoq : NoQuantaRdAt cid sh (core.pc + 2#32)) :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ n ∧ stepEnvs.length = n ∧ StreamSampleAligned envs t0 K stepEnvs ∧
      runPicoCoreStream cid q sh envs readys t0 K = (q', sh) ∧
      CoreBoundaryRel cid q' core sh := by
  have hstep : ∀ e, stepCore cid core sh e = (core, sh, .stepped) := fun e =>
    stepCore_park_cJ_zero cid core sh e hnt hnp heven hfetch
  have hdec : bioDecode (bioFetchHalf cid sh core.pc) (bioFetchWord32 cid sh core.pc) =
      some ⟨⟨.JAL .x0 (.int64 0)⟩, 2, .x0, .x0, false, false, none⟩ := by
    rw [hfetch, bioDecode_16_irrel 0xa001#16 _ rfl]
    rfl
  have hpre : ∀ t, StepPrecondStream cid core sh (envs t) := fun _ => by
    unfold StepPrecondStream StepPrecond
    simp only [hnt, hnp, Bool.false_eq_true, ↓reduceIte, heven, hdec]
    exact ⟨⟨by decide, hnoq, fun k _ _ _ h => by cases k <;> cases h⟩,
      fun k _ _ _ h => by cases k <;> cases h⟩
  obtain ⟨K, stepEnvs, q', hK, hlen, hal, hrun, hrel'⟩ :=
    qPicoRv32_lift_bioCoreSteps cid q core sh envs readys t0 n hlive hrel
      (fun c s => c = core ∧ s = sh) ⟨rfl, rfl⟩
      (fun _ _ t ⟨hc, hs⟩ => hc ▸ hs ▸ hpre t)
      (fun _ _ _ _ ⟨hc, hs⟩ => by
        subst hc
        subst hs
        dsimp only
        rw [hstep]
        exact ⟨rfl, rfl⟩)
  have hconst : ∀ es, bioCoreSteps cid core sh es = (core, sh) := fun es => by
    induction es with
    | nil => rfl
    | cons e _ ih => simp only [bioCoreSteps, hstep e, ih]
  rw [hconst stepEnvs] at hrun hrel'
  exact ⟨K, stepEnvs, q', hK, hlen, hal, hrun, hrel'⟩

private theorem vec4_get_set_same {α : Type} (v : Vec4 α) (i : Fin 4) (x : α) :
    (v.set i x).get i = x := by
  rcases i with ⟨n, hn⟩
  cases v
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem vec4_set_set_same {α : Type} (v : Vec4 α) (i : Fin 4) (x y : α) :
    (v.set i x).set i y = v.set i y := by
  rcases i with ⟨n, hn⟩
  cases v
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-- Any `BioSharedState` whose `eventBits` has bit `k < 24` set satisfies
`((1#32 <<< k) &&& sh.aggregatedEvents) ≠ 0#32` regardless of `fifoEvents`. -/
theorem bit_and_aggregatedEvents_ne_zero (sh : BioSharedState) (k : Nat) (hk : k < 24)
    (hbit : sh.eventBits.getLsbD k = true) :
    ((1#32 <<< k) &&& sh.aggregatedEvents) ≠ 0#32 := by
  intro heq
  have h := congrArg (fun v : BitVec 32 => v.getLsbD k) heq
  simp only [BioSharedState.aggregatedEvents, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    show k < 32 by omega, decide_true, Bool.true_and, Nat.lt_irrefl, decide_false, Bool.not_false,
    Nat.sub_self, BitVec.getLsbD_append, hk, ↓reduceIte, hbit, BitVec.getLsbD_zero] at h
  exact Bool.false_ne_true h.symm

/-- Lift an inline 3-instruction `wait_ev` sequence (`mv x27,a0; mv a1,x30; mv x29,a0`) directly
to 3 `BioSystemSteps` on an enabled core when its mask bit is ready in `aggregatedEvents`. -/
theorem stepSystem_waitEv_inline (cid : CoreId) (sys : BioSystem) (clk : BitVec 30)
    (pc0 : BitVec 32) (hen : sys.coreEnabled.get cid = true)
    (hnt : (sys.cores.get cid).trapped = false) (hnp : (sys.cores.get cid).pendingWb = none)
    (hpc : (sys.cores.get cid).pc = pc0) (heven : pc0 &&& ~~~1#32 = pc0)
    (h0 : bioFetchHalf cid sys.shared pc0 = 0x8daa#16)
    (h2 : bioFetchHalf cid sys.shared (pc0 + 2#32) = 0x85fa#16)
    (h4 : bioFetchHalf cid sys.shared (pc0 + 4#32) = 0x8eaa#16)
    (hready : ((sys.cores.get cid).regs.X10 &&& sys.shared.aggregatedEvents) ≠ 0#32) :
    let c := sys.cores.get cid
    let cEnd : BioCoreState :=
      { c with
        pc := pc0 + 6#32
        regs := { c.regs with X11 := sys.shared.aggregatedEvents }
        eventMask := c.regs.X10 }
    let shEnd : BioSharedState :=
      { sys.shared with eventBits := sys.shared.eventBits &&& ~~~(c.regs.X10.extractLsb' 0 24) }
    BioSystemSteps [.coreStep cid clk, .coreStep cid clk, .coreStep cid clk] sys
      { sys with cores := sys.cores.set cid cEnd, shared := shEnd } := by
  let env : BioCoreEnv := { quantum := false, clkCount := clk }
  let c := sys.cores.get cid
  let c1 : BioCoreState := { c with pc := pc0 + 2#32, eventMask := c.regs.X10 }
  let c2 : BioCoreState :=
    { c1 with pc := pc0 + 4#32, regs := { c.regs with X11 := sys.shared.aggregatedEvents } }
  let cEnd : BioCoreState := { c2 with pc := pc0 + 6#32 }
  let shEnd : BioSharedState :=
    { sys.shared with eventBits := sys.shared.eventBits &&& ~~~(c.regs.X10.extractLsb' 0 24) }
  obtain ⟨hs0, _, hok⟩ :=
    stepCore_waitEv_steps cid c sys.shared env env env pc0 hnt hnp hpc heven h0 h2 h4
  obtain ⟨hs1, hs2⟩ := hok hready
  have hst0 := stepSystem_coreStep_of_stepCore sys cid clk c1 sys.shared .stepped hen hs0
  let sys1 : BioSystem := { sys with cores := sys.cores.set cid c1 }
  have hst1 := stepSystem_coreStep_of_stepCore sys1 cid clk c2 sys.shared .stepped hen
    (by
      simp only [sys1, vec4_get_set_same]
      exact hs1)
  let sys2 : BioSystem := { sys with cores := sys.cores.set cid c2 }
  have hst2 := stepSystem_coreStep_of_stepCore sys2 cid clk cEnd shEnd .stepped hen
    (by
      simp only [sys2, vec4_get_set_same]
      exact hs2)
  have h1eq : (stepSystem sys1 (.coreStep cid clk)).1 = sys2 := by
    rw [hst1]
    simp only [sys2, sys1, vec4_set_set_same]
  have h2eq : (stepSystem sys2 (.coreStep cid clk)).1 =
      { sys with cores := sys.cores.set cid cEnd, shared := shEnd } := by
    rw [hst2]
    simp only [sys2, vec4_set_set_same]
  exact .cons (congrArg Prod.fst hst0) (.cons h1eq (.cons h2eq (.nil _)))

/-- Lift a 4-instruction `wait_ev` subroutine (`mv x27,a0; mv a1,x30; mv x29,a0; ret`) directly
to 4 `BioSystemSteps` on an enabled core when its mask bit is ready in `aggregatedEvents`. -/
theorem stepSystem_waitEv_subroutine (cid : CoreId) (sys : BioSystem) (clk : BitVec 30)
    (pc0 : BitVec 32) (hen : sys.coreEnabled.get cid = true)
    (hnt : (sys.cores.get cid).trapped = false) (hnp : (sys.cores.get cid).pendingWb = none)
    (hpc : (sys.cores.get cid).pc = pc0) (heven : pc0 &&& ~~~1#32 = pc0)
    (h0 : bioFetchHalf cid sys.shared pc0 = 0x8daa#16)
    (h2 : bioFetchHalf cid sys.shared (pc0 + 2#32) = 0x85fa#16)
    (h4 : bioFetchHalf cid sys.shared (pc0 + 4#32) = 0x8eaa#16)
    (h6 : bioFetchHalf cid sys.shared (pc0 + 6#32) = 0x8082#16)
    (hready : ((sys.cores.get cid).regs.X10 &&& sys.shared.aggregatedEvents) ≠ 0#32) :
    let c := sys.cores.get cid
    let cEnd : BioCoreState :=
      { c with
        pc := c.regs.X1 &&& ~~~1#32
        regs := { c.regs with X11 := sys.shared.aggregatedEvents }
        eventMask := c.regs.X10 }
    let shEnd : BioSharedState :=
      { sys.shared with eventBits := sys.shared.eventBits &&& ~~~(c.regs.X10.extractLsb' 0 24) }
    BioSystemSteps [.coreStep cid clk, .coreStep cid clk, .coreStep cid clk, .coreStep cid clk] sys
      { sys with cores := sys.cores.set cid cEnd, shared := shEnd } := by
  have h3 := stepSystem_waitEv_inline cid sys clk pc0 hen hnt hnp hpc heven h0 h2 h4 hready
  let c := sys.cores.get cid
  let c3 : BioCoreState :=
    { c with
      pc := pc0 + 6#32
      regs := { c.regs with X11 := sys.shared.aggregatedEvents }
      eventMask := c.regs.X10 }
  let cEnd : BioCoreState :=
    { c with
      pc := c.regs.X1 &&& ~~~1#32
      regs := { c.regs with X11 := sys.shared.aggregatedEvents }
      eventMask := c.regs.X10 }
  let shEnd : BioSharedState :=
    { sys.shared with eventBits := sys.shared.eventBits &&& ~~~(c.regs.X10.extractLsb' 0 24) }
  let sys3 : BioSystem := { sys with cores := sys.cores.set cid c3, shared := shEnd }
  let env : BioCoreEnv := { quantum := false, clkCount := clk }
  have hs3 : stepCore cid c3 shEnd env = (cEnd, shEnd, .stepped) := by
    rw [stepCore_of_c16 cid c3 shEnd env 0x8082#16
      ⟨⟨.JALR .x0 .x1 (.int64 0)⟩, 2, .x1, .x0, true, false, none⟩ hnt hnp
      (bv32_add_even heven 3) h6 rfl rfl (by decide)]
    exact stepCoreCleanOp_ret cid c3 shEnd env
  have hst3 := stepSystem_coreStep_of_stepCore sys3 cid clk cEnd shEnd .stepped hen
    (by
      simp only [sys3, vec4_get_set_same]
      exact hs3)
  exact bioSystemSteps_trans h3 (bioSystemSteps_single (by
    rw [hst3]
    simp only [sys3, vec4_set_set_same]
    rfl))

private theorem bioIsJump16_of_eq (lo : BitVec 16) (ofs : Int)
    (h16 : lo.extractLsb' 0 2 ≠ 3#2)
    (hdec : bioDecode lo (0#16 ++ lo) =
      some ⟨⟨.JAL .x0 (.int64 (Int64.ofInt ofs))⟩, 2, .x0, .x0, false, false, none⟩) :
    bioIsJump16 lo ofs = true := by
  simp only [bioIsJump16, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  exact ⟨h16, hdec⟩

/-- Verified `_start` jump decode certificates for all 7 multi-core Ed25519 binaries. -/
theorem bioIsJump16_3c0 : bioIsJump16 0xad01#16 1552 = true := bioIsJump16_of_eq _ _ (by decide) rfl
theorem bioIsJump16_3c1 : bioIsJump16 0xa345#16 1440 = true := bioIsJump16_of_eq _ _ (by decide) rfl
theorem bioIsJump16_3c2 : bioIsJump16 0xab69#16 1434 = true := bioIsJump16_of_eq _ _ (by decide) rfl
theorem bioIsJump16_4c0 : bioIsJump16 0xa56d#16 1706 = true := bioIsJump16_of_eq _ _ (by decide) rfl
theorem bioIsJump16_4c1 : bioIsJump16 0xa54d#16 1698 = true := bioIsJump16_of_eq _ _ (by decide) rfl
theorem bioIsJump32_4c2 : bioIsJump32 0x4a10006f#32 3232 = true := by
  simp only [bioIsJump32, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by decide, ?_⟩
  rw [show (0x4a10006f#32 : BitVec 32).extractLsb' 0 16 = 0x006f#16 by decide,
      show Int64.ofInt 3232 = (3232 : Int64) by decide]
  rfl
theorem bioIsJump16_4c3 : bioIsJump16 0xa59d#16 1638 = true := bioIsJump16_of_eq _ _ (by decide) rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519Multi
