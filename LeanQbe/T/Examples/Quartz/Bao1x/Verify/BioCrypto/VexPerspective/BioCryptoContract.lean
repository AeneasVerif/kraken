/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.StaticCerts
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.System
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine
public import LeanQbe.T.Examples.Crypto.X25519.Spec
public import LeanQbe.T.Examples.Crypto.Ed25519.Spec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.MultiBioEd25519

/-!
# Zero-Kraken-TCB BIO Crypto Service Contracts & `qPicoRv32` Core Lift (`BioCryptoContract`)

Defines the top-level, **zero-Kraken-TCB** architectural contracts for all 6 finalized Baochip-1x
BIO Curve25519 targets (`x25519_1bio`, `x25519_3bio`, `x25519_4bio`, `ed25519_1bio`,
`ed25519_3bio`, `ed25519_4bio` including Phase B `ed25519_4core_scalar_s`):

1. **All 6 Targets & Checked-In Firmware Bundle (`BioCryptoTarget`):**
   Maps each target to its exact checked-in `BioCryptoImage` set (`ImageDataX25519` /
   `ImageDataEd25519`), active core mask (`1`, `7`, `15`), `SFR_CTRL` enable+restart word
   (`0x11`, `0x77`, `0xFF`), and Phase B `ed25519_4core_scalar_s` on core 0 (mask `1`), proving
   all 17 checked-in binaries are covered, errata-free, and fit inside 1,024-word 4 KiB IMEMs.
2. **Zero-Kraken-TCB `BioSystemCryptoContract`:**
   Stated purely over `BioIsa.BioSystem` (`applyHostAction`, `BioSystemSteps`, `hostPeekFifo`,
   `hostReadFlevel`) and pure RFC 7748 / RFC 8032 math specs (`X25519.x25519Spec`,
   `Ed25519.edScalarmultBaseSpec`, `Ed25519.edScalarMulAddBytes`, `ed25519SignRef`), bundling:
   - **Safety** under arbitrary `BioSystemSteps` interleaving (IMEM preservation, zero pre-done
     traps, exact 8-word output in `FIFO2` + cycle count in `FIFO3`),
   - **Constructive Progress / Reachability** via explicit `BioSystemSteps` schedules, and
   - **Timing-Only Constant-Time** (uniform per-core PC trace & step count across all secret
     inputs on private BIO SRAM).
3. **Quartz `1,202`-FF `qPicoRv32` Per-Core Lift (`bioCoreSteps_to_qPicoRv32_crypto`):**
   Chains any per-core `bioCoreSteps` theorem directly onto fabricated `1,202`-FF `qPicoRv32`
   via `CoreRefines.qPicoRv32_refines_bioCoreSteps_stream` with **zero Kraken types** in the
   theorem signature.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Crypto

@[expose] public section

/-! ## 1. Little-Endian Byte/Word & IMEM Image Encodings -/

/-- Expand one 32-bit little-endian word into 4 bytes. -/
def u32ToLEBytes (w : BitVec 32) : List UInt8 :=
  [ UInt8.ofBitVec (w.extractLsb' 0 8)
  , UInt8.ofBitVec (w.extractLsb' 8 8)
  , UInt8.ofBitVec (w.extractLsb' 16 8)
  , UInt8.ofBitVec (w.extractLsb' 24 8) ]

/-- Pack 4 little-endian bytes into one 32-bit word. -/
def leBytesToU32 (b0 b1 b2 b3 : UInt8) : BitVec 32 :=
  b3.toBitVec ++ (b2.toBitVec ++ (b1.toBitVec ++ b0.toBitVec))

/-- Decode a list of little-endian bytes (multiple of 4) into 32-bit words. -/
def bytesToWords32 : List UInt8 → List (BitVec 32)
  | b0 :: b1 :: b2 :: b3 :: rest => leBytesToU32 b0 b1 b2 b3 :: bytesToWords32 rest
  | _ => []

/-- Encode a list of 32-bit words into little-endian bytes. -/
def words32ToBytes : List (BitVec 32) → List UInt8
  | [] => []
  | w :: ws => u32ToLEBytes w ++ words32ToBytes ws

/-- Pack a little-endian `.text` halfword stream into 32-bit IMEM words (zero-padding any odd
trailing halfword, matching both `.rodata` 4-byte alignment padding and 4-byte image tail pad). -/
def packHalfwordsToWords32 : List (BitVec 16) → List (BitVec 32)
  | [] => []
  | [lo] => [0#16 ++ lo]
  | lo :: hi :: rest => (hi ++ lo) :: packHalfwordsToWords32 rest

/-- Exact 32-bit IMEM word image of one Baochip-1x BIO crypto binary (`.text` + 4B pad +
`.rodata`). -/
def imemWordsOfImage (img : BioCryptoImage) : List (BitVec 32) :=
  packHalfwordsToWords32 img.textHalfwords ++ img.rodataWords

theorem packHalfwordsToWords32_length (hs : List (BitVec 16)) :
    (packHalfwordsToWords32 hs).length = (hs.length + 1) / 2 := by
  match hs with
  | [] => rfl
  | [_] => simp [packHalfwordsToWords32]
  | _ :: _ :: rest =>
    simp only [packHalfwordsToWords32, List.length_cons, packHalfwordsToWords32_length rest]
    omega

theorem leBytesToU32_u32ToLEBytes (w : BitVec 32) :
    leBytesToU32 (UInt8.ofBitVec (w.extractLsb' 0 8)) (UInt8.ofBitVec (w.extractLsb' 8 8))
      (UInt8.ofBitVec (w.extractLsb' 16 8)) (UInt8.ofBitVec (w.extractLsb' 24 8)) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [leBytesToU32, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  grind

theorem u32ToLEBytes_leBytesToU32 (b0 b1 b2 b3 : UInt8) :
    u32ToLEBytes (leBytesToU32 b0 b1 b2 b3) = [b0, b1, b2, b3] := by
  have hExt : ∀ (k : Nat) (b : UInt8),
      (k = 0 ∧ b = b0 ∨ k = 8 ∧ b = b1 ∨ k = 16 ∧ b = b2 ∨ k = 24 ∧ b = b3) →
      (leBytesToU32 b0 b1 b2 b3).extractLsb' k 8 = b.toBitVec := by
    intro k b hk
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [leBytesToU32, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi,
        decide_true, Bool.true_and] <;>
      grind
  simp [u32ToLEBytes, hExt 0 b0 (.inl ⟨rfl, rfl⟩), hExt 8 b1 (.inr (.inl ⟨rfl, rfl⟩)),
    hExt 16 b2 (.inr (.inr (.inl ⟨rfl, rfl⟩))), hExt 24 b3 (.inr (.inr (.inr ⟨rfl, rfl⟩)))]

theorem words32ToBytes_length (ws : List (BitVec 32)) :
    (words32ToBytes ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih =>
    simp [words32ToBytes, u32ToLEBytes, ih]
    omega

theorem words32ToBytes_append (a b : List (BitVec 32)) :
    words32ToBytes (a ++ b) = words32ToBytes a ++ words32ToBytes b := by
  induction a with
  | nil => rfl
  | cons _ _ ih => simp [words32ToBytes, ih, List.append_assoc]

theorem bytesToWords32_length (bs : List UInt8) :
    (bytesToWords32 bs).length = bs.length / 4 := by
  match bs with
  | [] => rfl
  | [_] | [_, _] | [_, _, _] => simp [bytesToWords32]
  | _ :: _ :: _ :: _ :: rest =>
    simp only [bytesToWords32, List.length_cons, bytesToWords32_length rest]
    omega

theorem bytesToWords32_words32ToBytes (ws : List (BitVec 32)) :
    bytesToWords32 (words32ToBytes ws) = ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp [words32ToBytes, u32ToLEBytes, bytesToWords32, leBytesToU32_u32ToLEBytes, ih]

theorem words32ToBytes_bytesToWords32 (bs : List UInt8) (h : bs.length % 4 = 0) :
    words32ToBytes (bytesToWords32 bs) = bs := by
  match bs with
  | [] => rfl
  | [_] | [_, _] | [_, _, _] => simp at h
  | b0 :: b1 :: b2 :: b3 :: rest =>
    have hrest : rest.length % 4 = 0 := by
      simp at h
      omega
    simp [bytesToWords32, words32ToBytes, u32ToLEBytes_leBytesToU32,
      words32ToBytes_bytesToWords32 rest hrest]

theorem natToLEBytes_length (len n : Nat) : (Ed25519.natToLEBytes len n).length = len := by
  induction len generalizing n with
  | zero => rfl
  | succ k ih => simp [Ed25519.natToLEBytes, ih]

private theorem decodeBytesAux_length (x len : Nat) :
    (LeanQbe.T.Native.decodeBytesAux x len).length = len := by
  induction len generalizing x with
  | zero => rfl
  | succ k ih => simp [LeanQbe.T.Native.decodeBytesAux, ih]

theorem x25519Spec_length (scalar u : List UInt8) :
    (X25519.x25519Spec scalar u).length = 32 :=
  decodeBytesAux_length _ 32

theorem edScalarmultBaseSpec_length (s : List UInt8) :
    (Ed25519.edScalarmultBaseSpec s).length = 32 :=
  natToLEBytes_length 32 _

theorem edScalarMulAddBytes_length (a b c : List UInt8) :
    (Ed25519.edScalarMulAddBytes a b c).length = 32 :=
  natToLEBytes_length 32 _

theorem edScalarReduceBytes_length (bs : List UInt8) :
    (Ed25519.edScalarReduceBytes bs).length = 32 :=
  natToLEBytes_length 32 _

theorem ed25519SignRef_length (seed msg : List UInt8) :
    (ed25519SignRef seed msg).length = 64 := by
  simp [ed25519SignRef, ed25519VexBioSign, edScalarmultBaseSpec_length, edScalarMulAddBytes_length]

/-- Pure RFC 7748 X25519 output encoded as 8 little-endian 32-bit words. -/
def x25519SpecWords (kWords uWords : List (BitVec 32)) : List (BitVec 32) :=
  bytesToWords32 (X25519.x25519Spec (words32ToBytes kWords) (words32ToBytes uWords))

/-- Pure RFC 8032 Ed25519 `[r]B` encoded as 8 little-endian 32-bit words. -/
def edScalarmultBaseSpecWords (rWords : List (BitVec 32)) : List (BitVec 32) :=
  bytesToWords32 (Ed25519.edScalarmultBaseSpec (words32ToBytes rWords))

/-- Pure RFC 8032 Ed25519 `S = (r + h·a) mod L` encoded as 8 little-endian 32-bit words. -/
def edScalarMulAddSpecWords (rWords hWords aWords : List (BitVec 32)) : List (BitVec 32) :=
  bytesToWords32
    (Ed25519.edScalarMulAddBytes (words32ToBytes hWords) (words32ToBytes aWords)
      (words32ToBytes rWords))

theorem x25519SpecWords_length (k u : List (BitVec 32)) :
    (x25519SpecWords k u).length = 8 := by
  simp [x25519SpecWords, bytesToWords32_length, x25519Spec_length]

theorem edScalarmultBaseSpecWords_length (r : List (BitVec 32)) :
    (edScalarmultBaseSpecWords r).length = 8 := by
  simp [edScalarmultBaseSpecWords, bytesToWords32_length, edScalarmultBaseSpec_length]

theorem edScalarMulAddSpecWords_length (r h a : List (BitVec 32)) :
    (edScalarMulAddSpecWords r h a).length = 8 := by
  simp [edScalarMulAddSpecWords, bytesToWords32_length, edScalarMulAddBytes_length]

theorem words32ToBytes_x25519SpecWords (k u : List (BitVec 32)) :
    words32ToBytes (x25519SpecWords k u) =
      X25519.x25519Spec (words32ToBytes k) (words32ToBytes u) :=
  words32ToBytes_bytesToWords32 _ (by rw [x25519Spec_length])

theorem words32ToBytes_edScalarmultBaseSpecWords (r : List (BitVec 32)) :
    words32ToBytes (edScalarmultBaseSpecWords r) =
      Ed25519.edScalarmultBaseSpec (words32ToBytes r) :=
  words32ToBytes_bytesToWords32 _ (by rw [edScalarmultBaseSpec_length])

theorem words32ToBytes_edScalarMulAddSpecWords (r h a : List (BitVec 32)) :
    words32ToBytes (edScalarMulAddSpecWords r h a) =
      Ed25519.edScalarMulAddBytes (words32ToBytes h) (words32ToBytes a) (words32ToBytes r) :=
  words32ToBytes_bytesToWords32 _ (by rw [edScalarMulAddBytes_length])

/-! ## 2. All 6 Finalized BIO Crypto Targets (`BioCryptoTarget`) -/

/-- All 6 finalized Baochip-1x BIO Curve25519 targets:
`{1, 3, 4}`-BIO X25519 and `{1, 3, 4}`-BIO Ed25519 (with `ed25519_4bio` adding Phase B
`ed25519_4core_scalar_s` on core 0). -/
inductive BioCryptoTarget where
  | x25519_1bio
  | x25519_3bio
  | x25519_4bio
  | ed25519_1bio
  | ed25519_3bio
  | ed25519_4bio
  deriving DecidableEq, Repr

/-- Canonical enumeration of all 6 BIO crypto targets. -/
def allBioCryptoTargets : List BioCryptoTarget :=
  [.x25519_1bio, .x25519_3bio, .x25519_4bio, .ed25519_1bio, .ed25519_3bio, .ed25519_4bio]

theorem allBioCryptoTargets_length : allBioCryptoTargets.length = 6 := rfl

/-- Whether a target computes RFC 7748 X25519 (`true`) or RFC 8032 Ed25519 (`false`). -/
def BioCryptoTarget.isX25519 : BioCryptoTarget → Bool
  | .x25519_1bio | .x25519_3bio | .x25519_4bio => true
  | .ed25519_1bio | .ed25519_3bio | .ed25519_4bio => false

/-- Active BIO core IDs used by target `t` (Phase A for Ed25519). -/
def BioCryptoTarget.activeCores : BioCryptoTarget → List CoreId
  | .x25519_1bio | .ed25519_1bio => [⟨0, by decide⟩]
  | .x25519_3bio | .ed25519_3bio => [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
  | .x25519_4bio | .ed25519_4bio =>
    [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]

/-- Active 4-bit core mask (`1`, `7`, `15`) for target `t`. -/
def BioCryptoTarget.coreMask : BioCryptoTarget → BitVec 4
  | .x25519_1bio | .ed25519_1bio => 1#4
  | .x25519_3bio | .ed25519_3bio => 7#4
  | .x25519_4bio | .ed25519_4bio => 15#4

/-- Atomic `SFR_CTRL` enable+restart word (`en = mask, rst = mask`: `0x11`, `0x77`, `0xFF`). -/
def ctrlWordOfMask (mask : BitVec 4) : BitVec 32 :=
  (mask.zeroExtend 32 <<< 4) ||| mask.zeroExtend 32

/-- Target `t`'s `SFR_CTRL` enable+restart word (`0x11`, `0x77`, `0xFF`). -/
def BioCryptoTarget.ctrlEnableWord (t : BioCryptoTarget) : BitVec 32 :=
  ctrlWordOfMask t.coreMask

theorem ctrlEnableWord_values :
    BioCryptoTarget.x25519_1bio.ctrlEnableWord = 0x11#32 ∧
    BioCryptoTarget.x25519_3bio.ctrlEnableWord = 0x77#32 ∧
    BioCryptoTarget.x25519_4bio.ctrlEnableWord = 0xFF#32 ∧
    BioCryptoTarget.ed25519_1bio.ctrlEnableWord = 0x11#32 ∧
    BioCryptoTarget.ed25519_3bio.ctrlEnableWord = 0x77#32 ∧
    BioCryptoTarget.ed25519_4bio.ctrlEnableWord = 0xFF#32 := by
  decide

/-- Exact checked-in `BioCryptoImage` loaded into core `cid` for target `t` (`none` if core
`cid` is inactive in target `t`). -/
def BioCryptoTarget.coreImage (t : BioCryptoTarget) (cid : CoreId) : Option BioCryptoImage :=
  match t, cid.val with
  | .x25519_1bio, 0 => some x25519_tput_1core_sg
  | .x25519_3bio, 0 => some x25519_3core_c0
  | .x25519_3bio, 1 => some x25519_3core_c1
  | .x25519_3bio, 2 => some x25519_3core_c2
  | .x25519_4bio, 0 => some x25519_4core_c0
  | .x25519_4bio, 1 => some x25519_4core_c1
  | .x25519_4bio, 2 => some x25519_4core_c2
  | .x25519_4bio, 3 => some x25519_4core_c3
  | .ed25519_1bio, 0 => some ed25519_1core
  | .ed25519_3bio, 0 => some ed25519_3core_c0
  | .ed25519_3bio, 1 => some ed25519_3core_c1
  | .ed25519_3bio, 2 => some ed25519_3core_c2
  | .ed25519_4bio, 0 => some ed25519_4core_c0
  | .ed25519_4bio, 1 => some ed25519_4core_c1
  | .ed25519_4bio, 2 => some ed25519_4core_c2
  | .ed25519_4bio, 3 => some ed25519_4core_c3
  | _, _ => none

/-- Optional Phase B BIO image (`ed25519_4core_scalar_s` on core 0, mask `1`, `SFR_CTRL = 0x11`)
for `ed25519_4bio`. -/
def BioCryptoTarget.phaseBImage : BioCryptoTarget → Option BioCryptoImage
  | .ed25519_4bio => some ed25519_4core_scalar_s
  | _ => none

/-- Phase B core mask (`1#4`, core 0 only). -/
def phaseBCoreMask : BitVec 4 := 1#4

/-- Phase B `SFR_CTRL` enable+restart word (`0x11#32`). -/
def phaseBCtrlEnableWord : BitVec 32 := ctrlWordOfMask phaseBCoreMask

/-- Active `(coreId, image)` pairs for target `t` (Phase A). -/
def BioCryptoTarget.coreImagePairs (t : BioCryptoTarget) : List (CoreId × BioCryptoImage) :=
  t.activeCores.filterMap fun c => (t.coreImage c).map fun img => (c, img)

/-- All checked-in `BioCryptoImage` binaries belonging to target `t` (Phase A + Phase B). -/
def BioCryptoTarget.allImages (t : BioCryptoTarget) : List BioCryptoImage :=
  (t.coreImagePairs.map Prod.snd) ++ t.phaseBImage.toList

theorem coreImage_isSome_iff_mask (t : BioCryptoTarget) (c : CoreId) :
    (t.coreImage c).isSome = t.coreMask.getLsbD c.val := by
  rcases c with ⟨n, hn⟩
  cases t <;> match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => simp [BioCryptoTarget.coreImage, BioCryptoTarget.coreMask]

/-- Every image in `allBioCryptoImages` has `(imemWordsOfImage img).length ≤ 1024`
(fits in 4 KiB BIO SRAM). -/
theorem imemWords_length_le_1024 (img : BioCryptoImage) (h : img ∈ allBioCryptoImages) :
    (imemWordsOfImage img).length ≤ 1024 := by
  have hCert := all_17_bao1x_crypto_binaries_errata_free_and_sram_fit.2 img h
  obtain ⟨_, _, hTxt, hRo, hSram, _, _⟩ := hCert
  have hTxtW :
      (packHalfwordsToWords32 img.textHalfwords).length = (img.textHalfwords.length + 1) / 2 :=
    packHalfwordsToWords32_length img.textHalfwords
  have hExact : img.textBytes + img.padBytes + img.rodataBytes ≤ img.imageBytes := by
    simp only [allBioCryptoImages, allX25519Images, allEd25519Images, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
  simp only [imemWordsOfImage, List.length_append, hTxtW]
  omega

/-- Every image of every one of the 6 targets is in `allBioCryptoImages`, passes
`checkBioCryptoImage`, and fits inside `1,024` 32-bit IMEM words. -/
theorem target_allImages_valid (t : BioCryptoTarget) (img : BioCryptoImage)
    (h : img ∈ t.allImages) :
    img ∈ allBioCryptoImages ∧ checkBioCryptoImage img = true ∧
    (imemWordsOfImage img).length ≤ 1024 := by
  have hMem : img ∈ allBioCryptoImages := by
    cases t <;> simp only [BioCryptoTarget.allImages, BioCryptoTarget.coreImagePairs,
      BioCryptoTarget.activeCores, BioCryptoTarget.coreImage, BioCryptoTarget.phaseBImage,
      List.filterMap, Option.map, List.map, Option.toList, List.append_nil, List.nil_append,
      List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at h
    · subst h
      simp [allBioCryptoImages, allX25519Images]
    · rcases h with rfl | rfl | rfl <;> simp [allBioCryptoImages, allX25519Images]
    · rcases h with rfl | rfl | rfl | rfl <;> simp [allBioCryptoImages, allX25519Images]
    · subst h
      simp [allBioCryptoImages, allEd25519Images]
    · rcases h with rfl | rfl | rfl <;> simp [allBioCryptoImages, allEd25519Images]
    · rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [allBioCryptoImages, allEd25519Images]
  have hCert : checkBioCryptoImage img = true := by
    simp only [allBioCryptoImages, allX25519Images, allEd25519Images, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact x25519_tput_1core_sg_cert
    · exact x25519_3core_c0_cert
    · exact x25519_3core_c1_cert
    · exact x25519_3core_c2_cert
    · exact x25519_4core_c0_cert
    · exact x25519_4core_c1_cert
    · exact x25519_4core_c2_cert
    · exact x25519_4core_c3_cert
    · exact ed25519_1core_cert
    · exact ed25519_3core_c0_cert
    · exact ed25519_3core_c1_cert
    · exact ed25519_3core_c2_cert
    · exact ed25519_4core_c0_cert
    · exact ed25519_4core_c1_cert
    · exact ed25519_4core_c2_cert
    · exact ed25519_4core_c3_cert
    · exact ed25519_4core_scalar_s_cert
  exact ⟨hMem, hCert, imemWords_length_le_1024 img hMem⟩

/-- All 17 checked-in Baochip-1x BIO Curve25519 firmware images are covered by the 6 targets. -/
theorem all_6_targets_cover_all_17_images :
    (allBioCryptoTargets.map BioCryptoTarget.allImages).flatten = allBioCryptoImages := by
  rfl

/-! ## 3. Pure `BioSystem` Host Operations, Loaded Predicates, and PC Traces -/

/-- Host-side sequential IMEM word write into core `cid`'s 4 KiB private RAM. -/
def hostWriteImem (sys : BioSystem) (cid : CoreId) (word : BitVec 10) (data : BitVec 32) :
    BioSystem :=
  applyHostAction sys (.writeImem cid word data)

/-- Host-side `SFR_CTRL` enable/restart update. -/
def hostSetEnable (sys : BioSystem) (en rst : BitVec 4) : BioSystem :=
  applyHostAction sys (.setCoreCtrl en rst)

/-- Host-side single-word push into FIFO `fid`. -/
def hostPushFifo (sys : BioSystem) (fid : FifoId) (data : BitVec 32) : BioSystem :=
  applyHostAction sys (.pushFifo fid data)

/-- Host-side single-word pop from FIFO `fid`, returning `(word, sys')`. -/
def hostPopFifo (sys : BioSystem) (fid : FifoId) : BitVec 32 × BioSystem :=
  (hostPeekFifo sys fid, applyHostAction sys (.popFifo fid))

/-- Host-side multi-word FIFO push (`ws` pushed oldest-first). -/
def hostPushFifoWords (sys : BioSystem) (fid : FifoId) : List (BitVec 32) → BioSystem
  | [] => sys
  | w :: ws => hostPushFifoWords (hostPushFifo sys fid w) fid ws

/-- Host-side multi-word FIFO pop (`n` words popped oldest-first). -/
def hostPopFifoWords (sys : BioSystem) (fid : FifoId) : Nat → List (BitVec 32) × BioSystem
  | 0 => ([], sys)
  | n + 1 =>
    let (w, sys1) := hostPopFifo sys fid
    let (ws, sys2) := hostPopFifoWords sys1 fid n
    (w :: ws, sys2)

theorem hostPushFifoWords_entries (sys : BioSystem) (fid : FifoId) (ws : List (BitVec 32))
    (hCap : (sys.shared.fifos.get fid).entries.length + ws.length ≤ bioFifoDepth) :
    ((hostPushFifoWords sys fid ws).shared.fifos.get fid).entries =
      (sys.shared.fifos.get fid).entries ++ ws ∧
    (∀ f' : FifoId, f' ≠ fid →
      (hostPushFifoWords sys fid ws).shared.fifos.get f' = sys.shared.fifos.get f') ∧
    (hostPushFifoWords sys fid ws).cores = sys.cores ∧
    (hostPushFifoWords sys fid ws).coreEnabled = sys.coreEnabled ∧
    (hostPushFifoWords sys fid ws).shared.imems = sys.shared.imems := by
  induction ws generalizing sys with
  | nil => simp [hostPushFifoWords]
  | cons w rest ih =>
    have hWr : (sys.shared.fifos.get fid).writable = true := by
      simp only [BioFifo.writable, decide_eq_true_eq]
      simp only [List.length_cons] at hCap
      omega
    let sys1 := hostPushFifo sys fid w
    have hF1 : (sys1.shared.fifos.get fid).entries = (sys.shared.fifos.get fid).entries ++ [w] := by
      simp [sys1, hostPushFifo, applyHostAction, Vec4.get_set_same, BioFifo.push, hWr]
    have hNe1 : ∀ f', f' ≠ fid → sys1.shared.fifos.get f' = sys.shared.fifos.get f' := by
      intro f' h
      simp only [sys1, hostPushFifo, applyHostAction]
      rcases f' with ⟨a, ha⟩
      rcases fid with ⟨b, hb⟩
      have hab : a ≠ b := fun he => h (Fin.ext he)
      match a, ha, b, hb with
      | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ => exact absurd rfl hab
      | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
      | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _
      | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _
      | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ => rfl
    have hCap1 : (sys1.shared.fifos.get fid).entries.length + rest.length ≤ bioFifoDepth := by
      rw [hF1, List.length_append]
      simp only [List.length_cons, List.length_nil] at hCap ⊢
      omega
    obtain ⟨hE, hO, hC, hEn, hIm⟩ := ih sys1 hCap1
    refine ⟨?_, fun f' hf => (hO f' hf).trans (hNe1 f' hf), hC, hEn, hIm⟩
    simp only [hostPushFifoWords]
    rw [hE, hF1, List.append_assoc]
    rfl

theorem hostPopFifoWords_exact (sys : BioSystem) (fid : FifoId) (xs : List (BitVec 32))
    (hEnt : (sys.shared.fifos.get fid).entries = xs) :
    (hostPopFifoWords sys fid xs.length).1 = xs ∧
    ((hostPopFifoWords sys fid xs.length).2.shared.fifos.get fid).entries = [] := by
  induction xs generalizing sys with
  | nil =>
    simp [hostPopFifoWords, hEnt]
  | cons x rest ih =>
    have hPeek : hostPeekFifo sys fid = x := by
      simp [hostPeekFifo, BioFifo.peek, hEnt]
    let sys1 := applyHostAction sys (.popFifo fid)
    have hEnt1 : (sys1.shared.fifos.get fid).entries = rest := by
      simp [sys1, applyHostAction, Vec4.get_set_same, BioFifo.pop, hEnt]
    obtain ⟨hOut, hRem⟩ := ih sys1 hEnt1
    simp only [List.length_cons, hostPopFifoWords, hostPopFifo, hPeek]
    exact ⟨congrArg (x :: ·) hOut, hRem⟩

/-- Core IMEM `im` holds every 32-bit word of `imemWordsOfImage img` starting at word `0`. -/
def ImemMatchesImage (im : Imem) (img : BioCryptoImage) : Prop :=
  ∀ (i : Nat) (hi : i < (imemWordsOfImage img).length),
    im.readWord (BitVec.ofNat 10 i) = (imemWordsOfImage img)[i]

/-- All active cores of target `t` have their exact checked-in `BioCryptoImage` loaded in IMEM. -/
def TargetImemsLoaded (t : BioCryptoTarget) (imems : Vec4 Imem) : Prop :=
  ∀ (cid : CoreId) (img : BioCryptoImage),
    t.coreImage cid = some img → ImemMatchesImage (imems.get cid) img

/-- Core 0 IMEM holds the exact checked-in Phase B `ed25519_4core_scalar_s` image. -/
def PhaseBImemLoaded (imems : Vec4 Imem) : Prop :=
  ImemMatchesImage (imems.get ⟨0, by decide⟩) ed25519_4core_scalar_s

/-- Clean post-enable/post-reset BIO subsystem state ready to accept host FIFO inputs for a
crypto operation with active core mask `mask` and IMEM predicate `imemPred`. -/
def CryptoBioReadyState (mask : BitVec 4) (imemPred : Vec4 Imem → Prop) (bio : BioSystem) : Prop :=
  (∀ c : CoreId, bio.coreEnabled.get c = mask.getLsbD c.val) ∧
  (∀ c : CoreId, mask.getLsbD c.val = true →
    (bio.cores.get c).pc = 0#32 ∧ (bio.cores.get c).trapped = false ∧
    (bio.cores.get c).pendingWb = none ∧ (bio.cores.get c).gpioMask = bioGpioMaskReset ∧
    (bio.cores.get c).eventMask = 0#32) ∧
  (∀ c : CoreId, mask.getLsbD c.val = false → (bio.cores.get c).trapped = false) ∧
  (∀ f : FifoId, (bio.shared.fifos.get f).entries = []) ∧
  bio.shared.eventBits = 0#24 ∧
  bio.shared.fifoEvents = {} ∧
  imemPred bio.shared.imems

/-- Pure BIO-level non-host environment event (independent of `AmbaBusState` and Kraken):
core steps, quantum ticks, and external pin changes (excluding `host` and `dmaReqSet`). -/
def IsCryptoEnvBioEvent : BioEvent → Prop
  | .coreStep _ _ => True
  | .quantumTick _ _ => True
  | .pinChange _ => True
  | .dmaReqSet _ => False
  | .host _ => False

/-- Per-core PC trace recorded along a `BioEvent` schedule from `sys0` (for timing-only CT). -/
def corePcTrace (cid : CoreId) : BioSystem → List BioEvent → List (BitVec 32)
  | sys, [] => [(sys.cores.get cid).pc]
  | sys, ev :: rest => (sys.cores.get cid).pc :: corePcTrace cid (stepSystem sys ev).1 rest

/-- Reflexive-transitive execution lemma connecting `BioSystemSteps` to `runTrace`. -/
theorem bioSystemSteps_eq_runTrace {evs : List BioEvent} {s0 s1 : BioSystem}
    (h : BioSystemSteps evs s0 s1) : s1 = runTrace s0 evs := by
  induction h with
  | nil _ => rfl
  | cons hStep _ ih =>
    simp only [runTrace, List.foldl_cons, hStep]
    exact ih

theorem bioSystemSteps_of_runTrace (s0 : BioSystem) (evs : List BioEvent) :
    BioSystemSteps evs s0 (runTrace s0 evs) := by
  induction evs generalizing s0 with
  | nil => exact .nil s0
  | cons ev rest ih => exact .cons rfl (ih (stepSystem s0 ev).1)

theorem bioSystemSteps_append {e1 e2 : List BioEvent} {s0 s1 s2 : BioSystem}
    (h1 : BioSystemSteps e1 s0 s1) (h2 : BioSystemSteps e2 s1 s2) :
    BioSystemSteps (e1 ++ e2) s0 s2 := by
  induction h1 with
  | nil _ => exact h2
  | cons hs _ ih => exact .cons hs (ih h2)

/-! ## 4. Zero-Kraken-TCB `BioSystemCryptoContract` for All 6 Targets -/

/-- **Zero-Kraken-TCB Parametric BIO Crypto Operation Contract (`BioCryptoOpContract`):**
Captures the exact safety, constructive progress/reachability, and timing-only constant-time
obligations of one BIO crypto invocation purely over `BioIsa.BioSystem` and `BioSystemSteps`. -/
structure BioCryptoOpContract (Inp : Type) (mask : BitVec 4) (imemPred : Vec4 Imem → Prop)
    (validInp : Inp → Prop) (feedInputs : Inp → BioSystem → BioSystem)
    (expectedOut : Inp → List (BitVec 32)) where
  /-- Inductive system invariant preserved by all interleaved `IsCryptoEnvBioEvent` steps. -/
  Inv : Inp → BioSystem → Prop
  /-- Completion predicate (FIFO2 holds all 8 output words & FIFO3 holds 1 cycle-count word). -/
  Done : BioSystem → Prop
  /-- Every clean ready state fed with valid input establishes `Inv`. -/
  init_ok : ∀ inp bio0, validInp inp → CryptoBioReadyState mask imemPred bio0 →
    Inv inp (feedInputs inp bio0)
  /-- Arbitrary non-host BIO interleaving preserves `Inv`. -/
  step_preserves : ∀ inp bio ev, Inv inp bio → IsCryptoEnvBioEvent ev →
    Inv inp (stepSystem bio ev).1
  /-- IMEMs remain intact across all reachable states. -/
  imem_preserved : ∀ inp bio, Inv inp bio → imemPred bio.shared.imems
  /-- Zero traps before completion (all 4 cores remain untrap-faulted until `Done`). -/
  no_pre_done_traps : ∀ inp bio, Inv inp bio → ¬ Done bio →
    ∀ c : CoreId, (bio.cores.get c).trapped = false
  /-- Completion is monotone across arbitrary non-host BIO steps. -/
  done_mono : ∀ inp bio ev, Inv inp bio → Done bio → IsCryptoEnvBioEvent ev →
    Done (stepSystem bio ev).1
  /-- Completion guarantees exact 8-word output in `FIFO2` and 1 cycle-count word in `FIFO3`. -/
  done_exact_output : ∀ inp bio, Inv inp bio → Done bio →
    (bio.shared.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
    (expectedOut inp).length = 8 ∧
    (bio.shared.fifos.get ⟨3, by decide⟩).entries.length = 1
  /-- Constructive reachability: explicit `BioSystemSteps` schedule reaching `Done` with exact
      `FIFO2` output words and `FIFO3` cycle count. -/
  reaches_done : ∀ inp bio0, validInp inp → CryptoBioReadyState mask imemPred bio0 →
    ∃ (evs : List BioEvent) (bioDone : BioSystem),
      (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) ∧
      BioSystemSteps evs (feedInputs inp bio0) bioDone ∧
      Done bioDone ∧
      (bioDone.shared.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
      (bioDone.shared.fifos.get ⟨3, by decide⟩).entries.length = 1
  /-- Timing-only constant-time: for any two secret inputs `inp₁, inp₂` from the same clean ready
      state on private BIO SRAM, there exist reaching schedules with identical step count and
      identical per-core PC traces across all 4 cores. -/
  timing_ct : ∀ inp₁ inp₂ bio0, validInp inp₁ → validInp inp₂ →
    CryptoBioReadyState mask imemPred bio0 →
    ∃ (evs₁ evs₂ : List BioEvent) (bioDone₁ bioDone₂ : BioSystem),
      (∀ ev ∈ evs₁, IsCryptoEnvBioEvent ev) ∧
      (∀ ev ∈ evs₂, IsCryptoEnvBioEvent ev) ∧
      BioSystemSteps evs₁ (feedInputs inp₁ bio0) bioDone₁ ∧
      BioSystemSteps evs₂ (feedInputs inp₂ bio0) bioDone₂ ∧
      Done bioDone₁ ∧ Done bioDone₂ ∧
      evs₁.length = evs₂.length ∧
      (∀ cid : CoreId,
        corePcTrace cid (feedInputs inp₁ bio0) evs₁ =
          corePcTrace cid (feedInputs inp₂ bio0) evs₂)

/-- Arbitrary-interleaving safety corollary of `BioCryptoOpContract`: along ANY `BioSystemSteps`
trace of `IsCryptoEnvBioEvent`s, IMEMs are preserved, zero pre-done traps occur, and once `Done`
is reached, popping 8 words from `FIFO2` returns `expectedOut inp` bit-for-bit. -/
theorem BioCryptoOpContract.trace_safe {Inp mask imemPred validInp feedInputs expectedOut}
    (c : BioCryptoOpContract Inp mask imemPred validInp feedInputs expectedOut)
    {inp : Inp} {bio0 bio' : BioSystem} {evs : List BioEvent}
    (hInp : validInp inp) (hReady : CryptoBioReadyState mask imemPred bio0)
    (hEvs : ∀ ev ∈ evs, IsCryptoEnvBioEvent ev)
    (hSteps : BioSystemSteps evs (feedInputs inp bio0) bio') :
    c.Inv inp bio' ∧
    imemPred bio'.shared.imems ∧
    (¬ c.Done bio' → ∀ cid : CoreId, (bio'.cores.get cid).trapped = false) ∧
    (c.Done bio' →
      (hostPopFifoWords bio' ⟨2, by decide⟩ 8).1 = expectedOut inp ∧
      (bio'.shared.fifos.get ⟨3, by decide⟩).entries.length = 1) := by
  have hInv : c.Inv inp bio' := by
    have hGo : ∀ {es s0 s1}, BioSystemSteps es s0 s1 →
        (∀ ev ∈ es, IsCryptoEnvBioEvent ev) → c.Inv inp s0 → c.Inv inp s1 := by
      intro es s0 s1 hs
      induction hs with
      | nil _ => exact fun _ h0 => h0
      | cons hstep _ ih =>
        intro hes h0
        exact ih (fun e he => hes e (List.mem_cons_of_mem _ he))
          (hstep ▸ c.step_preserves inp _ _ h0 (hes _ (List.mem_cons_self ..)))
    exact hGo hSteps hEvs (c.init_ok inp bio0 hInp hReady)
  refine ⟨hInv, c.imem_preserved inp bio' hInv, c.no_pre_done_traps inp bio' hInv, fun hDone => ?_⟩
  obtain ⟨hF2, hLen, hF3⟩ := c.done_exact_output inp bio' hInv hDone
  have hPop := hostPopFifoWords_exact bio' ⟨2, by decide⟩ (expectedOut inp) hF2
  rw [hLen] at hPop
  exact ⟨hPop.1, hF3⟩

/-- Host FIFO input feeder for X25519 targets: 8-word scalar `k` → FIFO0, 8-word `u` → FIFO1. -/
def feedX25519Inputs (inp : List (BitVec 32) × List (BitVec 32)) (bio : BioSystem) : BioSystem :=
  hostPushFifoWords (hostPushFifoWords bio ⟨0, by decide⟩ inp.1) ⟨1, by decide⟩ inp.2

/-- Host FIFO input feeder for Ed25519 Phase A (`[r]B`): 8-word scalar `r` → FIFO0. -/
def feedEdBaseInputs (rWords : List (BitVec 32)) (bio : BioSystem) : BioSystem :=
  hostPushFifoWords bio ⟨0, by decide⟩ rWords

/-- Host FIFO input feeder for Ed25519 Phase B (`ed25519_4core_scalar_s`):
8-word `r` → FIFO0, 8-word `h` → FIFO1, 8-word `a` → FIFO2. -/
def feedEdScalarSInputs
    (inp : List (BitVec 32) × List (BitVec 32) × List (BitVec 32)) (bio : BioSystem) : BioSystem :=
  hostPushFifoWords
    (hostPushFifoWords (hostPushFifoWords bio ⟨0, by decide⟩ inp.1) ⟨1, by decide⟩ inp.2.1)
    ⟨2, by decide⟩ inp.2.2

/-- Zero-Kraken-TCB X25519 `BioSystem` contract for target `t ∈ {x25519_1bio, 3bio, 4bio}`. -/
abbrev BioSystemX25519Contract (t : BioCryptoTarget) :=
  BioCryptoOpContract (List (BitVec 32) × List (BitVec 32)) t.coreMask (TargetImemsLoaded t)
    (fun inp => inp.1.length = 8 ∧ inp.2.length = 8)
    feedX25519Inputs (fun inp => x25519SpecWords inp.1 inp.2)

/-- Valid input predicate for Ed25519 Phase A (`[r]B`) BIO contracts (`ValidCombScalar`
domain: all odd 256-bit scalars and all scalars with `r + edL < 2^256`, covering every
RFC 8032 nonce `r < edL` and every clamped scalar `a < 2^255`). -/
def ValidEdBaseWords (r : List (BitVec 32)) : Prop :=
  let rv := Ed25519.leBytesToNat (words32ToBytes r)
  r.length = 8 ∧ ((rv % 2 = 1 ∧ rv < 2 ^ 256) ∨ rv + Ed25519.edL < 2 ^ 256)

/-- Valid input predicate for Ed25519 Phase B (`ed25519_4core_scalar_s`, `S = (r + h·a) mod L`)
BIO contracts: 8-word inputs satisfying the Barrett-508 bound `r + h·a < 2^508` (covering every
RFC 8032 signing triple with `r < edL`, `h < edL`, `a < 2^255`). -/
def ValidEdScalarSWords
    (inp : List (BitVec 32) × List (BitVec 32) × List (BitVec 32)) : Prop :=
  inp.1.length = 8 ∧ inp.2.1.length = 8 ∧ inp.2.2.length = 8 ∧
  Ed25519.leBytesToNat (words32ToBytes inp.1) +
    Ed25519.leBytesToNat (words32ToBytes inp.2.1) *
    Ed25519.leBytesToNat (words32ToBytes inp.2.2) < 2 ^ 508

theorem leBytesToNat_edScalarReduceBytes_lt (bs : List UInt8) :
    Ed25519.leBytesToNat (Ed25519.edScalarReduceBytes bs) < Ed25519.edL := by
  have hLPos : 0 < Ed25519.edL := by decide +kernel
  have hLt256 : Ed25519.edL < 2 ^ (8 * 32) := by decide +kernel
  have hMod := Nat.mod_lt (Ed25519.leBytesToNat bs) hLPos
  rw [Ed25519.edScalarReduceBytes, Ed25519.leBytesToNat_natToLEBytes,
    Nat.mod_eq_of_lt (Nat.lt_trans hMod hLt256)]
  exact hMod

theorem leBytesToNat_clampScalar_lt (s : Nat) :
    Ed25519.leBytesToNat (Ed25519.natToLEBytes 32 (Ed25519.clampScalarNat s)) < 2 ^ 255 := by
  have hClamp : Ed25519.clampScalarNat s < 2 ^ 255 := by
    unfold Ed25519.clampScalarNat
    exact Nat.or_lt_two_pow (Nat.mod_lt _ (by decide +kernel)) (by decide +kernel)
  have h255 : 2 ^ 255 < 2 ^ (8 * 32) := by decide +kernel
  rw [Ed25519.leBytesToNat_natToLEBytes, Nat.mod_eq_of_lt (Nat.lt_trans hClamp h255)]
  exact hClamp

theorem validEdBaseWords_edScalarReduceBytes (bs : List UInt8) :
    ValidEdBaseWords (bytesToWords32 (Ed25519.edScalarReduceBytes bs)) := by
  have hLen : (bytesToWords32 (Ed25519.edScalarReduceBytes bs)).length = 8 := by
    rw [bytesToWords32_length, edScalarReduceBytes_length]
  have hBytes : words32ToBytes (bytesToWords32 (Ed25519.edScalarReduceBytes bs)) =
      Ed25519.edScalarReduceBytes bs :=
    words32ToBytes_bytesToWords32 _ (by rw [edScalarReduceBytes_length])
  have hLt := leBytesToNat_edScalarReduceBytes_lt bs
  have h2L : Ed25519.edL + Ed25519.edL < 2 ^ 256 := by decide +kernel
  refine ⟨hLen, Or.inr ?_⟩
  rw [hBytes]
  exact Nat.lt_trans (Nat.add_lt_add_right hLt _) h2L

theorem validEdScalarSWords_of_sign_inputs (rBs hBs : List UInt8) (s : Nat) :
    ValidEdScalarSWords
      (bytesToWords32 (Ed25519.edScalarReduceBytes rBs),
       bytesToWords32 (Ed25519.edScalarReduceBytes hBs),
       bytesToWords32 (Ed25519.natToLEBytes 32 (Ed25519.clampScalarNat s))) := by
  have hRLen : (bytesToWords32 (Ed25519.edScalarReduceBytes rBs)).length = 8 := by
    rw [bytesToWords32_length, edScalarReduceBytes_length]
  have hHLen : (bytesToWords32 (Ed25519.edScalarReduceBytes hBs)).length = 8 := by
    rw [bytesToWords32_length, edScalarReduceBytes_length]
  have hALen :
      (bytesToWords32 (Ed25519.natToLEBytes 32 (Ed25519.clampScalarNat s))).length = 8 := by
    rw [bytesToWords32_length, natToLEBytes_length]
  have hRB : words32ToBytes (bytesToWords32 (Ed25519.edScalarReduceBytes rBs)) =
      Ed25519.edScalarReduceBytes rBs :=
    words32ToBytes_bytesToWords32 _ (by rw [edScalarReduceBytes_length])
  have hHB : words32ToBytes (bytesToWords32 (Ed25519.edScalarReduceBytes hBs)) =
      Ed25519.edScalarReduceBytes hBs :=
    words32ToBytes_bytesToWords32 _ (by rw [edScalarReduceBytes_length])
  have hAB : words32ToBytes (bytesToWords32 (Ed25519.natToLEBytes 32 (Ed25519.clampScalarNat s))) =
      Ed25519.natToLEBytes 32 (Ed25519.clampScalarNat s) :=
    words32ToBytes_bytesToWords32 _ (by rw [natToLEBytes_length])
  have hR := leBytesToNat_edScalarReduceBytes_lt rBs
  have hH := leBytesToNat_edScalarReduceBytes_lt hBs
  have hA := leBytesToNat_clampScalar_lt s
  have hProd : Ed25519.leBytesToNat (Ed25519.edScalarReduceBytes hBs) *
      Ed25519.leBytesToNat (Ed25519.natToLEBytes 32 (Ed25519.clampScalarNat s)) ≤
      Ed25519.edL * 2 ^ 255 :=
    Nat.mul_le_mul (Nat.le_of_lt hH) (Nat.le_of_lt hA)
  have hCap : Ed25519.edL + Ed25519.edL * 2 ^ 255 < 2 ^ 508 := by decide +kernel
  refine ⟨hRLen, hHLen, hALen, ?_⟩
  rw [hRB, hHB, hAB]
  exact Nat.lt_trans (Nat.add_lt_add_of_lt_of_le hR hProd) hCap

/-- Zero-Kraken-TCB Ed25519 Phase A (`[r]B`) `BioSystem` contract for target
`t ∈ {ed25519_1bio, 3bio, 4bio}`. -/
abbrev BioSystemEdBaseContract (t : BioCryptoTarget) :=
  BioCryptoOpContract (List (BitVec 32)) t.coreMask (TargetImemsLoaded t)
    ValidEdBaseWords feedEdBaseInputs edScalarmultBaseSpecWords

/-- Zero-Kraken-TCB Ed25519 Phase B (`ed25519_4core_scalar_s` on core 0, mask `1`) contract. -/
abbrev BioSystemEdScalarSContract :=
  BioCryptoOpContract (List (BitVec 32) × List (BitVec 32) × List (BitVec 32))
    phaseBCoreMask PhaseBImemLoaded
    ValidEdScalarSWords
    feedEdScalarSInputs (fun inp => edScalarMulAddSpecWords inp.1 inp.2.1 inp.2.2)

/-- Unified zero-Kraken-TCB `BioSystemCryptoContract` indexed by all 6 `BioCryptoTarget`s:
- `{x25519_1bio, x25519_3bio, x25519_4bio}`: X25519 contract (`X25519.x25519Spec`),
- `{ed25519_1bio, ed25519_3bio}`: Ed25519 Phase A `[r]B` contract (`Ed25519.edScalarmultBaseSpec`),
- `ed25519_4bio`: Phase A `[r]B` contract (`TargetImemsLoaded .ed25519_4bio`) + Phase B
  `S = (r + h·a) mod L` contract (`ed25519_4core_scalar_s` on mask `1`). -/
def BioSystemCryptoContract : BioCryptoTarget → Type
  | .x25519_1bio => BioSystemX25519Contract .x25519_1bio
  | .x25519_3bio => BioSystemX25519Contract .x25519_3bio
  | .x25519_4bio => BioSystemX25519Contract .x25519_4bio
  | .ed25519_1bio => BioSystemEdBaseContract .ed25519_1bio
  | .ed25519_3bio => BioSystemEdBaseContract .ed25519_3bio
  | .ed25519_4bio => BioSystemEdBaseContract .ed25519_4bio × BioSystemEdScalarSContract

/-! ## 5. Quartz `1,202`-FF `qPicoRv32` Per-Core Lift (Zero Kraken in Statement!) -/

/-- **Quartz `1,202`-FF `qPicoRv32` Per-Core Crypto Lift (`bioCoreSteps_to_qPicoRv32_crypto`):**
Chains ANY per-core `BioIsa` `bioCoreSteps` theorem (e.g. a per-core crypto kernel proof for
one BIO core `cid`) directly onto the fabricated `1,202`-FF Quartz `qPicoRv32` sequential model
under arbitrary `BusLive readys` wait states and arbitrary per-cycle `envs : Nat → BioCoreEnv`
— with **zero Kraken types** anywhere in the theorem statement. -/
theorem bioCoreSteps_to_qPicoRv32_crypto (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 n : Nat)
    (hlive : BusLive readys)
    (hrel : CoreBoundaryRel cid q core shared)
    (Inv : BioCoreState → BioSharedState → Prop)
    (Post : BioCoreState → BioSharedState → Prop)
    (hInv0 : Inv core shared)
    (hInvPre : ∀ c sh t, Inv c sh → StepPrecondStream cid c sh (envs t))
    (hInvNext : ∀ c sh tRd tWb, Inv c sh →
      let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c', sh', _) := stepCore cid c sh e
      Inv c' sh')
    (hSpec : ∀ stepEnvs : List BioCoreEnv,
      stepEnvs.length = n →
      let (core', shared') := bioCoreSteps cid core shared stepEnvs
      Post core' shared') :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ n ∧
      stepEnvs.length = n ∧
      StreamSampleAligned envs t0 K stepEnvs ∧
      let (core', shared') := bioCoreSteps cid core shared stepEnvs
      runPicoCoreStream cid q shared envs readys t0 K = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' ∧
      Post core' shared' := by
  obtain ⟨K, stepEnvs, q', hK, hLen, hAlign, hRun, hRel'⟩ :=
    qPicoRv32_refines_bioCoreSteps_stream cid q core shared envs readys t0 n
      hlive hrel Inv hInv0 hInvPre hInvNext
  exact ⟨K, stepEnvs, q', hK, hLen, hAlign, hRun, hRel', hSpec stepEnvs hLen⟩

/-- **From-Reset `1,202`-FF `qPicoRv32` Per-Core Crypto Lift:**
Starts directly from active-low reset (`rstInp.resetn = 0#1`) on fabricated `qPicoRv32.stepFn`,
establishes `CoreBoundaryRel` on `BioCoreState.reset core0`, and lifts any `n`-step `bioCoreSteps`
postcondition onto `runPicoCoreStream` (`1 + K` cycles). -/
theorem bioCoreSteps_from_reset_to_qPicoRv32_crypto (cid : CoreId) (q0 : PicoRv32State)
    (core0 : BioCoreState) (shared : BioSharedState) (rstInp : PicoRv32In)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 n : Nat)
    (hlive : BusLive readys)
    (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0 : FetchNoQuantaRd q0.core.dec)
    (hrst : rstInp.resetn = 0#1)
    (hnqrPc0 : NoQuantaRdAt cid shared 0#32)
    (Inv : BioCoreState → BioSharedState → Prop)
    (Post : BioCoreState → BioSharedState → Prop)
    (hInv0 : Inv (BioCoreState.reset core0) shared)
    (hInvPre : ∀ c sh t, Inv c sh → StepPrecondStream cid c sh (envs t))
    (hInvNext : ∀ c sh tRd tWb, Inv c sh →
      let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c', sh', _) := stepCore cid c sh e
      Inv c' sh')
    (hSpec : ∀ stepEnvs : List BioCoreEnv,
      stepEnvs.length = n →
      let (core', shared') := bioCoreSteps cid (BioCoreState.reset core0) shared stepEnvs
      Post core' shared') :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ n ∧
      stepEnvs.length = n ∧
      StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
      let (core', shared') := bioCoreSteps cid (BioCoreState.reset core0) shared stepEnvs
      runPicoCoreStream cid qRst shared envs readys t0 (1 + K) = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' ∧
      Post core' shared' := by
  intro qRst
  obtain ⟨qPost, hStep1, hRel1⟩ :=
    qPicoRv32_reset_establishes_rel_any_mr cid q0 core0 shared (envs t0) (readys t0) rstInp
      hregs0 hnqr0 hrst hnqrPc0
  obtain ⟨K, stepEnvs, q', hK, hLen, hAlign, hRun, hRel', hPost⟩ :=
    bioCoreSteps_to_qPicoRv32_crypto cid qPost (BioCoreState.reset core0) shared envs readys
      (t0 + 1) n hlive hRel1 Inv Post hInv0 hInvPre hInvNext hSpec
  have hRunAll : runPicoCoreStream cid qRst shared envs readys t0 (1 + K) =
      runPicoCoreStream cid qPost shared envs readys (t0 + 1) K := by
    rw [runPicoCoreStream_add]
    change runPicoCoreStream cid (stepPicoCore cid qRst shared (envs t0) (readys t0)).1
      (stepPicoCore cid qRst shared (envs t0) (readys t0)).2 envs readys (t0 + 1) K = _
    rw [hStep1]
  exact ⟨K, stepEnvs, q', hK, hLen, hAlign, hRunAll.trans hRun, hRel', hPost⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
