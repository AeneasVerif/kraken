/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.SeqCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.StaticCertsEcdh
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr.MemUtilKernels
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio.EcdhMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio.FeMulCompactKernel
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio.FeMulC0DblKernel
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio.SafeGcdDePKernel
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Shared 3-Core P-256 ECDH Images, `.rodata`, Kernel Catalog & `CoreIoExec` Kit (`SharedIo`)

Connects the three linked Baochip-1x BIO 3-core NIST P-256 ECDH binaries (`p256_ecdh_3core_c0`,
`p256_ecdh_3core_c1`, `p256_ecdh_3core_c2`) to:
1. Strict `BLEP-001` errata freedom, alignment, and 4 KiB SRAM fit across all 3 binaries.
2. Bit-for-bit `.rodata` certificates matching `EcdhMath` / `P256FieldMath` (`const_r_mod_p`,
   `const_r2_mod_p`, `const_e0_mont`, `const_e0_fin`).
3. Complete 39-entry `SubImageAt` catalog of every verified machine-code kernel across `c0..c2`.
4. Direct `ImemMatchesImage → bioDecode` fetch lemmas and clean 1-step/N-step `CoreIoExec` rules
   for `LUI`, `ADDI`, `JAL`, `c.mv x28` (`evSet`), `c.mv x27` (`setEvMask`), `c.mv rd, x30`
   (`evWait` + pre-set blocking stutter), `j .` parked self-loop, and `0x0000` `c.unimp` halt.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

/-! ## 1. Linked 3-Core Images, `BLEP-001` & Exact `.rodata` Certificates -/

/-- Full linked IMEM word images of `p256_ecdh_3core_c{0,1,2}` (`871`, `872`, `837` words). -/
noncomputable def ecdhC0ImemWords : List (BitVec 32) := imemWordsOfImage p256_ecdh_3core_c0
noncomputable def ecdhC1ImemWords : List (BitVec 32) := imemWordsOfImage p256_ecdh_3core_c1
noncomputable def ecdhC2ImemWords : List (BitVec 32) := imemWordsOfImage p256_ecdh_3core_c2

/-- All three linked 3-core P-256 ECDH binaries loaded into BIO IMEMs `0, 1, 2`. -/
def Ecdh3ImemsLoaded (imems : Vec4 Imem) : Prop :=
  ImemMatchesImage (imems.get 0) p256_ecdh_3core_c0 ∧
  ImemMatchesImage (imems.get 1) p256_ecdh_3core_c1 ∧
  ImemMatchesImage (imems.get 2) p256_ecdh_3core_c2

theorem ecdhC0ImemWords_length : ecdhC0ImemWords.length = 871 := by decide +kernel
theorem ecdhC1ImemWords_length : ecdhC1ImemWords.length = 872 := by decide +kernel
theorem ecdhC2ImemWords_length : ecdhC2ImemWords.length = 837 := by decide +kernel

theorem ecdhC0_imem_fit : (imemWordsOfImage p256_ecdh_3core_c0).length ≤ 1024 := by
  change ecdhC0ImemWords.length ≤ 1024
  rw [ecdhC0ImemWords_length]
  decide

theorem ecdhC1_imem_fit : (imemWordsOfImage p256_ecdh_3core_c1).length ≤ 1024 := by
  change ecdhC1ImemWords.length ≤ 1024
  rw [ecdhC1ImemWords_length]
  decide

theorem ecdhC2_imem_fit : (imemWordsOfImage p256_ecdh_3core_c2).length ≤ 1024 := by
  change ecdhC2ImemWords.length ≤ 1024
  rw [ecdhC2ImemWords_length]
  decide

/-- Exact `BLEP-001` errata freedom, alignment & 4 KiB SRAM fit across all 3 ECDH binaries. -/
theorem ecdh3_all3_blep001_cert :
    (checkBioHalfwords p256_ecdh_3core_c0.execHalfwords = true ∧
     checkBlep001RawHalfwords p256_ecdh_3core_c0.execHalfwords = true ∧
     p256_ecdh_3core_c0.textRegions.all checkP256TextRegion = true ∧
     p256_ecdh_3core_c0.imageBytes + p256_ecdh_3core_c0.peakStackBytes ≤ 4096 ∧
     p256_ecdh_3core_c0.rodataBase % 4 = 0 ∧ p256_ecdh_3core_c0.imageBytes % 4 = 0) ∧
    (checkBioHalfwords p256_ecdh_3core_c1.execHalfwords = true ∧
     checkBlep001RawHalfwords p256_ecdh_3core_c1.execHalfwords = true ∧
     p256_ecdh_3core_c1.textRegions.all checkP256TextRegion = true ∧
     p256_ecdh_3core_c1.imageBytes + p256_ecdh_3core_c1.peakStackBytes ≤ 4096 ∧
     p256_ecdh_3core_c1.rodataBase % 4 = 0 ∧ p256_ecdh_3core_c1.imageBytes % 4 = 0) ∧
    (checkBioHalfwords p256_ecdh_3core_c2.execHalfwords = true ∧
     checkBlep001RawHalfwords p256_ecdh_3core_c2.execHalfwords = true ∧
     p256_ecdh_3core_c2.textRegions.all checkP256TextRegion = true ∧
     p256_ecdh_3core_c2.imageBytes + p256_ecdh_3core_c2.peakStackBytes ≤ 4096 ∧
     p256_ecdh_3core_c2.rodataBase % 4 = 0 ∧ p256_ecdh_3core_c2.imageBytes % 4 = 0) := by
  have h0 := checkP256CryptoImage_sound p256_ecdh_3core_c0 p256_ecdh_3core_c0_cert
  have h1 := checkP256CryptoImage_sound p256_ecdh_3core_c1 p256_ecdh_3core_c1_cert
  have h2 := checkP256CryptoImage_sound p256_ecdh_3core_c2 p256_ecdh_3core_c2_cert
  exact ⟨⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2⟩,
    ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2⟩,
    ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2⟩⟩

/-- Exact `.rodata` word slices from the three linked ECDH binaries. -/
noncomputable def ecdhC0ConstRWords : List (BitVec 32) := (ecdhC0ImemWords.drop 855).take 8
noncomputable def ecdhC0ConstR2Words : List (BitVec 32) := (ecdhC0ImemWords.drop 863).take 8
noncomputable def ecdhC1ConstR2Words : List (BitVec 32) := (ecdhC1ImemWords.drop 864).take 8
noncomputable def ecdhC2ConstRWords : List (BitVec 32) := (ecdhC2ImemWords.drop 813).take 8
noncomputable def ecdhC2ConstE0MontWords : List (BitVec 32) := (ecdhC2ImemWords.drop 821).take 8
noncomputable def ecdhC2ConstE0FinWords : List (BitVec 32) := (ecdhC2ImemWords.drop 829).take 8

/-- Every `.rodata` constant across `p256_ecdh_3core_c{0,1,2}` matches `EcdhMath` bit-for-bit. -/
theorem ecdh3_all_rodata_exact :
    ecdhC0ConstRWords = constRModPWords ∧
    ecdhC0ConstR2Words = constR2ModPWords ∧
    ecdhC1ConstR2Words = constR2ModPWords ∧
    ecdhC2ConstRWords = constRModPWords ∧
    ecdhC2ConstE0MontWords = constE0MontWords ∧
    ecdhC2ConstE0FinWords = constE0FinWords ∧
    leWordsVal ecdhC0ConstRWords = p256RMod ∧
    leWordsVal ecdhC0ConstR2Words = p256R2 ∧
    leWordsVal ecdhC1ConstR2Words = p256R2 ∧
    leWordsVal ecdhC2ConstRWords = p256RMod ∧
    leWordsVal ecdhC2ConstE0MontWords < p256 ∧
    (2 ^ 600 * leWordsVal ecdhC2ConstE0MontWords) % p256 = p256R2 ∧
    leWordsVal ecdhC2ConstE0FinWords < p256 ∧
    (2 ^ 600 * leWordsVal ecdhC2ConstE0FinWords) % p256 = 2 ^ 384 % p256 := by
  have hw :
      ecdhC0ConstRWords = constRModPWords ∧
      ecdhC0ConstR2Words = constR2ModPWords ∧
      ecdhC1ConstR2Words = constR2ModPWords ∧
      ecdhC2ConstRWords = constRModPWords ∧
      ecdhC2ConstE0MontWords = constE0MontWords ∧
      ecdhC2ConstE0FinWords = constE0FinWords := by
    decide +kernel
  refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [hw.1]
    exact constRModP_spec
  · rw [hw.2.1]
    exact constR2ModP_spec
  · rw [hw.2.2.1]
    exact constR2ModP_spec
  · rw [hw.2.2.2.1]
    exact constRModP_spec
  · rw [hw.2.2.2.2.1]
    exact constE0Mont_spec.1
  · rw [hw.2.2.2.2.1]
    exact constE0Mont_spec.2
  · rw [hw.2.2.2.2.2]
    exact constE0Fin_spec.1
  · rw [hw.2.2.2.2.2]
    exact constE0Fin_spec.2

/-! ## 2. Complete 39-Entry Verified Machine-Code Kernel `SubImageAt` Catalog -/

/-- Every verified field, memory-utility, and SafeGCD machine-code subroutine sits at its exact
linked address across `p256_ecdh_3core_c0`, `p256_ecdh_3core_c1`, and `p256_ecdh_3core_c2`. -/
theorem ecdh3_all_kernels_subimage_cert :
    -- Core 0 (12 kernels)
    (SubImageAt (bioImageBytes p256_ecdh_3core_c0) lazyFoldAddSubr 0#32 0x008#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c0) lazyFoldSubSubr 0#32 0x064#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c0) feAddBodySubr 0#32 0x0c0#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c0) feSubBodySubr 0#32 0x184#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c0) feFreezeBodySubr 0#32 0x244#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c0) montRed8BodySubr 0#32 0x29c#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c0) feSqrCompactSubr 0#32 0x474#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c0) copyWSubr 0#32 0x73c#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c0) cmovWSubr 0#32 0x74c#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c0) zeroWSubr 0#32 0x764#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c0) sgUpdateFgC0Subr 0#32 0x770#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c0) feMulC0Subr 0#32 0x818#32) ∧
    -- Core 1 (14 kernels)
    (SubImageAt (bioImageBytes p256_ecdh_3core_c1) lazyFoldAddSubr 0#32 0x008#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c1) lazyFoldSubSubr 0#32 0x064#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c1) feSubBodySubr 0#32 0x0c0#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c1) feFreezeBodySubr 0#32 0x180#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c1) feDblC1Subr 0#32 0x1d8#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c1) feCnegPSubr 0#32 0x28c#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c1) feMulCompactSubr 0#32 0x2e0#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c1) montRed8BodySubr 0#32 0x54c#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c1) feSqrCompactSubr 0#32 0x724#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c1) copyWSubr 0#32 0x9ec#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c1) cmovWSubr 0#32 0x9fc#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c1) zeroWSubr 0#32 0xa14#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c1) divstepsC1Subr 0#32 0xa28#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c1) dsMul2x2Subr 0#32 0xaa8#32) ∧
    -- Core 2 (13 kernels)
    (SubImageAt (bioImageBytes p256_ecdh_3core_c2) lazyFoldAddSubr 0#32 0x008#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c2) lazyFoldSubSubr 0#32 0x064#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c2) feSubBodySubr 0#32 0x0c0#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c2) feFreezeBodySubr 0#32 0x180#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c2) feCnegPSubr 0#32 0x1d8#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c2) feMulCompactSubr 0#32 0x22c#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c2) montRed8BodySubr 0#32 0x498#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c2) feSqrCompactSubr 0#32 0x670#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c2) copyWSubr 0#32 0x938#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c2) cmovWSubr 0#32 0x948#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c2) zeroWSubr 0#32 0x960#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c2) isZeroMaskSubr 0#32 0x96c#32 ∧
     SubImageAt (bioImageBytes p256_ecdh_3core_c2) sgUpdateDePC2Subr 0#32 0x98c#32) :=
  ⟨⟨lazyFoldAdd_subimage_ecdh_3core_c0, lazyFoldSub_subimage_ecdh_3core_c0,
    feAddBody_subimage_ecdh_3core_c0, feSubBody_subimage_ecdh_3core_c0,
    feFreezeBody_subimage_ecdh_3core_c0, montRed8Body_subimage_ecdh_3core_c0,
    feSqrCompact_subimage_ecdh_3core_c0, copyW_subimage_ecdh_3core_c0,
    cmovW_subimage_ecdh_3core_c0, zeroW_subimage_ecdh_3core_c0,
    sgUpdateFgC0_subimage_c0, feMulC0_subimage_c0⟩,
   ⟨lazyFoldAdd_subimage_ecdh_3core_c1, lazyFoldSub_subimage_ecdh_3core_c1,
    feSubBody_subimage_ecdh_3core_c1, feFreezeBody_subimage_ecdh_3core_c1,
    feDblC1_subimage_c1, feCnegP_subimage_ecdh_3core_c1,
    feMulCompact_subimage_c1, montRed8Body_subimage_ecdh_3core_c1,
    feSqrCompact_subimage_ecdh_3core_c1, copyW_subimage_ecdh_3core_c1,
    cmovW_subimage_ecdh_3core_c1, zeroW_subimage_ecdh_3core_c1,
    divstepsC1_subimage_c1, dsMul2x2_subimage_ecdh_3core_c1⟩,
   ⟨lazyFoldAdd_subimage_ecdh_3core_c2, lazyFoldSub_subimage_ecdh_3core_c2,
    feSubBody_subimage_ecdh_3core_c2, feFreezeBody_subimage_ecdh_3core_c2,
    feCnegP_subimage_ecdh_3core_c2, feMulCompact_subimage_c2,
    montRed8Body_subimage_ecdh_3core_c2, feSqrCompact_subimage_ecdh_3core_c2,
    copyW_subimage_ecdh_3core_c2, cmovW_subimage_ecdh_3core_c2,
    zeroW_subimage_ecdh_3core_c2, isZeroMask_subimage_ecdh_3core_c2,
    sgUpdateDePC2_subimage_c2⟩⟩

/-! ## 3. Direct `ImemMatchesImage → bioDecode` Fetch Lemmas -/

/-- Expand 32-bit little-endian IMEM words to 16-bit halfwords (`lo16`, `hi16`). -/
noncomputable def wordsToHalfwords : List (BitVec 32) → List (BitVec 16)
  | [] => []
  | w :: rest => w.extractLsb' 0 16 :: w.extractLsb' 16 16 :: wordsToHalfwords rest

theorem wordsToHalfwords_length (ws : List (BitVec 32)) :
    (wordsToHalfwords ws).length = 2 * ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih =>
    simp only [wordsToHalfwords, List.length_cons, ih]
    omega

theorem wordsToHalfwords_getElem (ws : List (BitVec 32)) (k : Nat) (hk : k < 2 * ws.length) :
    (wordsToHalfwords ws)[k]'((wordsToHalfwords_length ws).symm ▸ hk) =
      if k % 2 = 0 then (ws[k / 2]'(by omega)).extractLsb' 0 16
      else (ws[k / 2]'(by omega)).extractLsb' 16 16 := by
  induction ws generalizing k with
  | nil => simp at hk
  | cons w rest ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | k' + 2 =>
      have hk' : k' < 2 * rest.length := by
        simp only [List.length_cons] at hk
        omega
      simpa [wordsToHalfwords, Nat.add_mod_right, Nat.add_div_right _ (by decide : 0 < 2)] using
        ih k' hk'

theorem bioReadWord32_of_imemMatches {cid : CoreId} {sh : BioSharedState} {img : BioCryptoImage}
    (hfit : (imemWordsOfImage img).length ≤ 1024)
    (hload : ImemMatchesImage (sh.imems.get cid) img)
    {off : Nat} (hoff : off / 4 < (imemWordsOfImage img).length) :
    bioReadWord32 cid sh (BitVec.ofNat 32 off) = (imemWordsOfImage img)[off / 4]'hoff := by
  have hoffLt : off < 4096 := by omega
  unfold bioReadWord32
  rw [show routeAddr sh.filter (BitVec.ofNat 32 off) = .localRam (BitVec.ofNat 10 (off / 4)) by
    unfold routeAddr
    have htop : (BitVec.ofNat 32 off &&& ~~~3#32).extractLsb' 28 4 = 0#4 := by wnf_omega
    dsimp only
    simp only [htop, beq_self_eq_true, ↓reduceIte]
    congr 1
    have hm : (BitVec.ofNat 32 off &&& ~~~3#32).toNat = 4 * (off / 4) := by wnf_omega
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hm]
    omega]
  exact hload (off / 4) hoff

theorem bioFetchHalf_of_imemMatches {cid : CoreId} {sh : BioSharedState} {img : BioCryptoImage}
    (hfit : (imemWordsOfImage img).length ≤ 1024)
    (hload : ImemMatchesImage (sh.imems.get cid) img)
    {k : Nat} (hk : k < 2 * (imemWordsOfImage img).length) :
    bioFetchHalf cid sh (BitVec.ofNat 32 (2 * k)) =
      (wordsToHalfwords (imemWordsOfImage img))[k]'((wordsToHalfwords_length _).symm ▸ hk) := by
  have h1 : 2 * k < 4096 := by omega
  unfold bioFetchHalf bioReadHalf
  rw [bioReadWord32_of_imemMatches hfit hload
      (by omega : 2 * k / 4 < (imemWordsOfImage img).length),
    wordsToHalfwords_getElem (imemWordsOfImage img) k hk]
  have hd : 2 * k / 4 = k / 2 := by omega
  simp only [hd]
  rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hm | hm
  · have hb : (BitVec.ofNat 32 (2 * k)).getLsbD 1 = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_succ,
        Nat.shiftRight_zero, Nat.one_and_eq_mod_two, bne_eq_false_iff_eq]
      omega
    rw [hb, hm]
    rfl
  · have hb : (BitVec.ofNat 32 (2 * k)).getLsbD 1 = true := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_succ,
        Nat.shiftRight_zero, Nat.one_and_eq_mod_two, bne_iff_ne]
      omega
    rw [hb, hm]
    rfl

theorem bioFetchWord32_of_imemMatches {cid : CoreId} {sh : BioSharedState} {img : BioCryptoImage}
    (hfit : (imemWordsOfImage img).length ≤ 1024)
    (hload : ImemMatchesImage (sh.imems.get cid) img)
    {k : Nat} (hk : k + 1 < 2 * (imemWordsOfImage img).length) :
    bioFetchWord32 cid sh (BitVec.ofNat 32 (2 * k)) =
      (wordsToHalfwords (imemWordsOfImage img))[k + 1]'((wordsToHalfwords_length _).symm ▸ hk) ++
      (wordsToHalfwords (imemWordsOfImage img))[k]'
        ((wordsToHalfwords_length _).symm ▸ Nat.lt_of_succ_lt hk) := by
  have h1 : 2 * k + 2 < 4096 := by omega
  have hlo := bioFetchHalf_of_imemMatches hfit hload (k := k) (by omega)
  have hhi := bioFetchHalf_of_imemMatches hfit hload (k := k + 1) hk
  have hadd : BitVec.ofNat 32 (2 * k) + 2#32 = BitVec.ofNat 32 (2 * (k + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  unfold bioFetchWord32
  dsimp only
  change (bioFetchHalf cid sh (BitVec.ofNat 32 (2 * k) + 2#32) ++
    bioFetchHalf cid sh (BitVec.ofNat 32 (2 * k))) = (_ ++ _)
  rw [hadd, hhi, hlo]

private theorem bv32_even_mask_of_mul2 (k : Nat) :
    BitVec.ofNat 32 (2 * k) &&& ~~~1#32 = BitVec.ofNat 32 (2 * k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat]
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ j => simp [hi, Nat.testBit_succ]

/-- Check decoded instruction at halfword index `k` of `hws`. -/
noncomputable def checkEcdhDecodeHw (hws : List (BitVec 16)) (k sz : Nat)
    (op : Operation) : Bool :=
  if hk : k + 1 < hws.length then
    let lo := hws[k]'(by omega)
    let hi := hws[k + 1]'hk
    match bioDecode lo (hi ++ lo) with
    | some d => decide (d.size = sz ∧ d.instr.op = op ∧ bioWellFormedInstr d = true)
    | none => false
  else false

/-- Check illegal/halt halfword (`bioDecode = none`) at index `k` of `hws`. -/
noncomputable def checkEcdhDecodeNoneHw (hws : List (BitVec 16)) (k : Nat) : Bool :=
  if hk : k + 1 < hws.length then
    let lo := hws[k]'(by omega)
    let hi := hws[k + 1]'hk
    (bioDecode lo (hi ++ lo)).isNone
  else false

theorem bioDecode_at_of_checkEcdhHw {cid : CoreId} {sh : BioSharedState} {img : BioCryptoImage}
    (hfit : (imemWordsOfImage img).length ≤ 1024)
    (hload : ImemMatchesImage (sh.imems.get cid) img)
    {k sz : Nat} {op : Operation}
    (hchk : checkEcdhDecodeHw (wordsToHalfwords (imemWordsOfImage img)) k sz op = true) :
    ∃ d : DecodedBioInstr,
      bioDecode (bioFetchHalf cid sh (BitVec.ofNat 32 (2 * k) &&& ~~~1#32))
        (bioFetchWord32 cid sh (BitVec.ofNat 32 (2 * k) &&& ~~~1#32)) = some d ∧
      d.size = sz ∧ d.instr.op = op ∧ bioWellFormedInstr d = true := by
  unfold checkEcdhDecodeHw at hchk
  split at hchk
  · rename_i hk
    have hk2 : k + 1 < 2 * (imemWordsOfImage img).length := by
      rwa [wordsToHalfwords_length] at hk
    dsimp only at hchk
    cases hbd : bioDecode ((wordsToHalfwords (imemWordsOfImage img))[k]'(by omega))
      ((wordsToHalfwords (imemWordsOfImage img))[k + 1]'hk ++
        (wordsToHalfwords (imemWordsOfImage img))[k]'(by omega)) with
    | none =>
      rw [hbd] at hchk
      cases hchk
    | some d =>
      rw [hbd] at hchk
      simp only [decide_eq_true_eq] at hchk
      refine ⟨d, ?_, hchk⟩
      rw [bv32_even_mask_of_mul2, bioFetchHalf_of_imemMatches hfit hload (by omega),
        bioFetchWord32_of_imemMatches hfit hload hk2, hbd]
  · cases hchk

theorem bioDecode_none_of_checkEcdhNoneHw {cid : CoreId} {sh : BioSharedState}
    {img : BioCryptoImage}
    (hfit : (imemWordsOfImage img).length ≤ 1024)
    (hload : ImemMatchesImage (sh.imems.get cid) img)
    {k : Nat}
    (hchk : checkEcdhDecodeNoneHw (wordsToHalfwords (imemWordsOfImage img)) k = true) :
    bioDecode (bioFetchHalf cid sh (BitVec.ofNat 32 (2 * k) &&& ~~~1#32))
      (bioFetchWord32 cid sh (BitVec.ofNat 32 (2 * k) &&& ~~~1#32)) = none := by
  unfold checkEcdhDecodeNoneHw at hchk
  split at hchk
  · rename_i hk
    have hk2 : k + 1 < 2 * (imemWordsOfImage img).length := by
      rwa [wordsToHalfwords_length] at hk
    dsimp only at hchk
    rw [bv32_even_mask_of_mul2, bioFetchHalf_of_imemMatches hfit hload (by omega),
      bioFetchWord32_of_imemMatches hfit hload hk2]
    cases hbd : bioDecode ((wordsToHalfwords (imemWordsOfImage img))[k]'(by omega))
      ((wordsToHalfwords (imemWordsOfImage img))[k + 1]'hk ++
        (wordsToHalfwords (imemWordsOfImage img))[k]'(by omega)) with
    | none => rfl
    | some _ =>
      rw [hbd] at hchk
      cases hchk
  · cases hchk

/-! ## 4. Clean 1-Step & N-Step `CoreIoExec` Rules (Pure Control Flow + `c.mv` Events + Park) -/

private theorem bv32_mask_idem (a : BitVec 32) : (a &&& ~~~1#32) &&& ~~~1#32 = a &&& ~~~1#32 := by
  rw [BitVec.and_assoc, BitVec.and_self]

private theorem bv32_zeroExtend64_setWidth (v : BitVec 32) :
    (v.zeroExtend 64).setWidth 32 = v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
  have hv := v.isLt
  have h64 : 2 ^ 64 = 18446744073709551616 := rfl
  have h32 : 2 ^ 32 = 4294967296 := rfl
  omega

private theorem bv32_even_mask {pc : BitVec 32} (h : pc &&& ~~~1#32 = pc) :
    (Int64.ofBitVec (pc.zeroExtend 64)).toBitVec.setWidth 32 &&& ~~~1#32 = pc := by
  rw [show (Int64.ofBitVec (pc.zeroExtend 64)).toBitVec.setWidth 32 = pc from
    bv32_zeroExtend64_setWidth pc, h]

private theorem checkWriteBlock_lt16 (s : BioSharedState) (env : BioCoreEnv) {rd : Reg}
    (h : rd.toNat < 16) : checkWriteBlock s env rd = none := by
  cases rd <;> first | rfl | exact absurd h (by decide)

private theorem applyDeviceWrite_lt16 (c : BioCoreState) (s : BioSharedState) {rd : Reg}
    (hrd0 : rd ≠ .x0) (h : rd.toNat < 16) (v : BitVec 32) :
    applyDeviceWrite c s rd v = ({ c with regs := c.regs.set rd v }, s) := by
  cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd h (by decide)

private theorem coreIoExec_of_clean_step {cid : CoreId} {c₀ c₁ : BioCoreState}
    {sh₀ sh₁ : BioSharedState} {d : DecodedBioInstr} {clk : BitVec 30} {ops : List BioIoOp}
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh₀ (c₀.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh₀ (c₀.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hClean : ∀ env, stepCoreCleanOp cid c₀ sh₀ env d.instr.op d.size = (c₁, sh₁, .stepped))
    (hGpio : BioCoreGpioIrrel cid c₀ sh₀)
    (hComm : SharedCommStateEq sh₁ (applyBioIoOps sh₀ ops))
    (hGpioEq : sh₁.gpio = sh₀.gpio)
    (hIm : sh₁.imems = sh₀.imems) :
    CoreIoExec cid c₀ sh₀ [clk] c₁ sh₁ ops [c₀.pc] := by
  have hStep : ∀ env, stepCore cid c₀ sh₀ env = (c₁, sh₁, .stepped) := fun env => by
    rw [stepCore_eq_clean_of_wellFormed cid c₀ sh₀ env hnt hnp hdec hwf, hClean env]
  exact CoreIoExec.single (by rw [hStep]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c₀ sh₀ clk
      (by rw [hStep]; intro h; cases h) (by rw [hStep]; intro h; cases h))
    hGpio hComm hGpioEq (fun _ _ => by rw [hIm])

theorem ecdhCoreIo_lui {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} {imm : Int64} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .LUI rd (.int64 imm)) (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let v := (imm.toBitVec.setWidth 32) <<< 12
    CoreIoExec cid c sh [clk] { c with pc := nextPc, regs := c.regs.set rd v } sh [] [c.pc] := by
  have hClean : ∀ (s : BioSharedState) (env : BioCoreEnv),
      stepCoreCleanOp cid c s env (.LUI rd (.int64 imm)) d.size =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                  regs := c.regs.set rd ((imm.toBitVec.setWidth 32) <<< 12) }, s, .stepped) := by
    intro s env
    have hrd : opArchRd (.LUI rd (.int64 imm)) = some rd := by
      unfold opArchRd bioDestReg
      dsimp only
      cases rd with | x0 => exact absurd rfl hrd0 | _ => rfl
    have hdp : execBioDatapathOp cid s (archEvalRegs cid c s env (.LUI rd (.int64 imm)))
        (c.pc &&& ~~~1#32) (.LUI rd (.int64 imm)) d.size (some rd) =
        some (((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
          some ((imm.toBitVec.setWidth 32) <<< 12), s) := by
      unfold execBioDatapathOp
      dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects,
        Option.map, isFenceOp, Config.rv32imc, Config.bits, Xlen.bits, Bool.false_eq_true,
        ↓reduceIte]
      rw [RegFile.get_set_same _ hrd0, bv32_even_mask (bv32_mask_idem _)]
      simp only [Bool.false_eq_true, ↓reduceIte, BitVec.signExtend_eq]
    have hrb : checkArchReadBlock c s (.LUI rd (.int64 imm)) = none := by
      unfold checkArchReadBlock
      rw [show archFifoRdMask (.LUI rd (.int64 imm)) = 0#4 from rfl,
        show firstEmptyFifo s 0#4 = none from rfl,
        show archEventRd (.LUI rd (.int64 imm)) = false from rfl]
      rfl
    unfold stepCoreCleanOp
    dsimp only
    rw [hrb, show archFifoRdMask (.LUI rd (.int64 imm)) = 0#4 from rfl,
      show popMaskedFifos s 0#4 = s from rfl, hrd, hdp]
    dsimp only
    rw [checkWriteBlock_lt16 s env hrd16]
    dsimp only
    rw [applyDeviceWrite_lt16 c s hrd0 hrd16]
  exact coreIoExec_of_clean_step hnt hnp hdec hwf (fun env => hop ▸ hClean sh env)
    (fun env g => by
      dsimp only
      rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec hwf,
        stepCore_eq_clean_of_wellFormed cid c { sh with gpio := g } env hnt hnp hdec hwf,
        hop, hClean sh env, hClean { sh with gpio := g } env])
    (sharedCommStateEq_refl _) rfl rfl

theorem ecdhCoreIo_addi {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd rs1 : Reg} {imm : Int64} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADDI rd rs1 (.int64 imm))
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hrs16 : rs1.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let v := c.regs.get rs1 + imm.toBitVec.setWidth 32
    CoreIoExec cid c sh [clk] { c with pc := nextPc, regs := c.regs.set rd v } sh [] [c.pc] := by
  have hClean : ∀ (s : BioSharedState) (env : BioCoreEnv),
      stepCoreCleanOp cid c s env (.ADDI rd rs1 (.int64 imm)) d.size =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                  regs := c.regs.set rd (c.regs.get rs1 + imm.toBitVec.setWidth 32) },
         s, .stepped) := by
    intro s env
    have ham : archFifoRdMask (.ADDI rd rs1 (.int64 imm)) = 0#4 := by
      unfold archFifoRdMask
      dsimp only [opSrcRegs]
      cases rs1 <;> first | rfl | exact absurd hrs16 (by decide)
    have hrb : checkArchReadBlock c s (.ADDI rd rs1 (.int64 imm)) = none := by
      unfold checkArchReadBlock
      rw [ham]
      have hev : archEventRd (.ADDI rd rs1 (.int64 imm)) = false := by
        unfold archEventRd
        dsimp only [opSrcRegs]
        cases rs1 <;> first | rfl | exact absurd hrs16 (by decide)
      rw [hev]
      rfl
    have hrd : opArchRd (.ADDI rd rs1 (.int64 imm)) = some rd := by
      unfold opArchRd bioDestReg
      dsimp only
      cases rd with | x0 => exact absurd rfl hrd0 | _ => rfl
    have hval : (archEvalRegs cid c s env (.ADDI rd rs1 (.int64 imm))).get rs1 =
        c.regs.get rs1 := by
      unfold archEvalRegs
      dsimp only [opSrcRegs]
      rw [ite_eq_right (Nat.not_le.mpr hrs16)]
      exact BioRegs.toRegFile_get_lt16 _ hrs16
    have hdp : execBioDatapathOp cid s (archEvalRegs cid c s env (.ADDI rd rs1 (.int64 imm)))
        (c.pc &&& ~~~1#32) (.ADDI rd rs1 (.int64 imm)) d.size (some rd) =
        some (((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
          some (c.regs.get rs1 + imm.toBitVec.setWidth 32), s) := by
      unfold execBioDatapathOp
      dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects,
        Option.map, isFenceOp, Config.rv32imc, Config.bits, Xlen.bits, Bool.false_eq_true,
        ↓reduceIte]
      rw [hval, RegFile.get_set_same _ hrd0, bv32_even_mask (bv32_mask_idem _)]
      simp only [Bool.false_eq_true, ↓reduceIte]
    unfold stepCoreCleanOp
    dsimp only
    rw [hrb, ham, show popMaskedFifos s 0#4 = s from rfl, hrd, hdp]
    dsimp only
    rw [checkWriteBlock_lt16 s env hrd16]
    dsimp only
    rw [applyDeviceWrite_lt16 c s hrd0 hrd16]
  exact coreIoExec_of_clean_step hnt hnp hdec hwf (fun env => hop ▸ hClean sh env)
    (fun env g => by
      dsimp only
      rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec hwf,
        stepCore_eq_clean_of_wellFormed cid c { sh with gpio := g } env hnt hnp hdec hwf,
        hop, hClean sh env, hClean { sh with gpio := g } env])
    (sharedCommStateEq_refl _) rfl rfl

theorem ecdhCoreIo_jal {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} {imm : Int64} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .JAL rd (.int64 imm)) (hrd16 : rd.toNat < 16) :
    let link := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let tgt :=
      ((Int64.ofBitVec ((c.pc &&& ~~~1#32).zeroExtend 64) + imm).toBitVec.setWidth 32) &&& ~~~1#32
    CoreIoExec cid c sh [clk]
      { c with pc := tgt, regs := if rd = .x0 then c.regs else c.regs.set rd link }
      sh [] [c.pc] := by
  have hClean : ∀ (s : BioSharedState) (env : BioCoreEnv),
      let link := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
      let tgt :=
        ((Int64.ofBitVec ((c.pc &&& ~~~1#32).zeroExtend 64) + imm).toBitVec.setWidth 32) &&& ~~~1#32
      stepCoreCleanOp cid c s env (.JAL rd (.int64 imm)) d.size =
        ({ c with pc := tgt, regs := if rd = .x0 then c.regs else c.regs.set rd link },
         s, .stepped) := by
    intro s env
    let pc0 := c.pc &&& ~~~1#32
    let link := (pc0 + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let tgt := ((Int64.ofBitVec (pc0.zeroExtend 64) + imm).toBitVec.setWidth 32) &&& ~~~1#32
    have hdp0 : ∀ (ord : Option Reg),
        (match ord with | none => rd = .x0 | some r => r = rd ∧ rd ≠ .x0) →
        execBioDatapathOp cid s (archEvalRegs cid c s env (.JAL rd (.int64 imm)))
          pc0 (.JAL rd (.int64 imm)) d.size ord = some (tgt, ord.map fun _ => link, s) := by
      intro ord hord
      unfold execBioDatapathOp
      dsimp only [Operation.interp, ConstExpr.evalBranchTarget, ConstExpr.interp!,
        MachineData.setReg, evalBioEffects, Option.map, isFenceOp, Config.rv32imc, Config.bits,
        Config.ialign, Xlen.bits, Bool.false_eq_true, ↓reduceIte]
      simp only [Int64.toBitVec_ofBitVec, bv32_zeroExtend64_setWidth, bv32_mask_idem]
      cases ord with
      | none => rfl
      | some r =>
        rcases hord with ⟨rfl, hne⟩
        simp only [Bool.false_eq_true, ↓reduceIte, RegFile.get_set_same _ hne]
        rfl
    have hrb : checkArchReadBlock c s (.JAL rd (.int64 imm)) = none := by
      unfold checkArchReadBlock
      rw [show archFifoRdMask (.JAL rd (.int64 imm)) = 0#4 from rfl,
        show firstEmptyFifo s 0#4 = none from rfl,
        show archEventRd (.JAL rd (.int64 imm)) = false from rfl]
      rfl
    unfold stepCoreCleanOp
    dsimp only
    rw [hrb, show archFifoRdMask (.JAL rd (.int64 imm)) = 0#4 from rfl,
      show popMaskedFifos s 0#4 = s from rfl]
    by_cases hrd0 : rd = .x0
    · subst hrd0
      rw [show opArchRd (.JAL .x0 (.int64 imm)) = none from rfl, hdp0 none rfl]
      rfl
    · have hrd : opArchRd (.JAL rd (.int64 imm)) = some rd := by
        unfold opArchRd bioDestReg
        dsimp only
        cases rd with | x0 => exact absurd rfl hrd0 | _ => rfl
      rw [hrd, hdp0 (some rd) ⟨rfl, hrd0⟩]
      dsimp only [Option.map]
      rw [checkWriteBlock_lt16 s env hrd16]
      dsimp only
      rw [applyDeviceWrite_lt16 c s hrd0 hrd16, ite_eq_right hrd0]
  exact coreIoExec_of_clean_step hnt hnp hdec hwf (fun env => hop ▸ hClean sh env)
    (fun env g => by
      dsimp only
      rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec hwf,
        stepCore_eq_clean_of_wellFormed cid c { sh with gpio := g } env hnt hnp hdec hwf,
        hop, hClean sh env, hClean { sh with gpio := g } env])
    (sharedCommStateEq_refl _) rfl rfl

private theorem stepCoreCleanOp_cmv_dev (cid : CoreId) (c : BioCoreState) (s : BioSharedState)
    (env : BioCoreEnv) (rd rs : Reg) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hnb : checkWriteBlock s env rd = none) (hrs16 : rs.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let (c', s') := applyDeviceWrite c s rd (c.regs.get rs)
    stepCoreCleanOp cid c s env (.ADD rd .x0 rs) sz = ({ c' with pc := nextPc }, s', .stepped) := by
  have ham : archFifoRdMask (.ADD rd .x0 rs) = 0#4 := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    cases rs <;> first | rfl | exact absurd hrs16 (by decide)
  have hrb : checkArchReadBlock c s (.ADD rd .x0 rs) = none := by
    unfold checkArchReadBlock
    rw [ham]
    have hev : archEventRd (.ADD rd .x0 rs) = false := by
      unfold archEventRd
      dsimp only [opSrcRegs]
      cases rs <;> first | rfl | exact absurd hrs16 (by decide)
    rw [hev]
    rfl
  have hrd : opArchRd (.ADD rd .x0 rs) = some rd := by
    unfold opArchRd bioDestReg
    dsimp only
    cases rd with | x0 => exact absurd rfl hrd0 | _ => rfl
  have hval : (archEvalRegs cid c s env (.ADD rd .x0 rs)).get rs = c.regs.get rs := by
    unfold archEvalRegs
    dsimp only [opSrcRegs]
    rw [ite_eq_right (by decide : ¬ Reg.toNat .x0 ≥ 16), ite_eq_right (Nat.not_le.mpr hrs16)]
    exact BioRegs.toRegFile_get_lt16 _ hrs16
  have hdp : execBioDatapathOp cid s (archEvalRegs cid c s env (.ADD rd .x0 rs))
      (c.pc &&& ~~~1#32) (.ADD rd .x0 rs) sz (some rd) =
      some (((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32, some (c.regs.get rs), s) := by
    unfold execBioDatapathOp
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, Option.map, isFenceOp,
      Config.rv32imc, Config.bits, Xlen.bits]
    rw [show (archEvalRegs cid c s env (.ADD rd .x0 rs)).get .x0 = 0#32 from rfl, hval,
      BitVec.zero_add, RegFile.get_set_same _ hrd0, bv32_even_mask (bv32_mask_idem _)]
    simp only [Bool.false_eq_true, ↓reduceIte]
  unfold stepCoreCleanOp
  dsimp only
  rw [hrb, ham, show popMaskedFifos s 0#4 = s from rfl, hrd, hdp]
  dsimp only
  rw [hnb]

/-- 1-step `CoreIoExec`: compressed `c.mv x28, rs` (`evSet`, `rs < 16`). -/
theorem ecdhCoreIo_cmv_evSet {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rs : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD .x28 .x0 rs) (hrs : rs.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let m24 := (c.regs.get rs).extractLsb' 0 24
    CoreIoExec cid c sh [clk] { c with pc := nextPc }
      { sh with eventBits := sh.eventBits ||| m24 } [.evSet m24] [c.pc] :=
  coreIoExec_of_clean_step hnt hnp hdec hwf
    (fun env => hop ▸ stepCoreCleanOp_cmv_dev cid c sh env .x28 rs d.size (by decide) rfl hrs)
    (fun env g => by
      dsimp only
      rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec hwf,
        stepCore_eq_clean_of_wellFormed cid c { sh with gpio := g } env hnt hnp hdec hwf, hop,
        stepCoreCleanOp_cmv_dev cid c sh env .x28 rs d.size (by decide) rfl hrs,
        stepCoreCleanOp_cmv_dev cid c { sh with gpio := g } env .x28 rs d.size
          (by decide) rfl hrs])
    (sharedCommStateEq_refl _) rfl rfl

/-- 1-step `CoreIoExec`: compressed `c.mv x27, rs` (`setEvMask`, `rs < 16`). -/
theorem ecdhCoreIo_cmv_setEvMask {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rs : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD .x27 .x0 rs) (hrs : rs.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk] { c with pc := nextPc, eventMask := c.regs.get rs }
      sh [] [c.pc] :=
  coreIoExec_of_clean_step hnt hnp hdec hwf
    (fun env => hop ▸ stepCoreCleanOp_cmv_dev cid c sh env .x27 rs d.size (by decide) rfl hrs)
    (fun env g => by
      dsimp only
      rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec hwf,
        stepCore_eq_clean_of_wellFormed cid c { sh with gpio := g } env hnt hnp hdec hwf, hop,
        stepCoreCleanOp_cmv_dev cid c sh env .x27 rs d.size (by decide) rfl hrs,
        stepCoreCleanOp_cmv_dev cid c { sh with gpio := g } env .x27 rs d.size
          (by decide) rfl hrs])
    (sharedCommStateEq_refl _) rfl rfl

/-- 1-step `CoreIoExec`: compressed `c.mv rd, x30` (`evWait`, `rd ∈ x1..x15`) when ready. -/
theorem ecdhCoreIo_cmv_evWait {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD rd .x0 .x30) (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hready : c.eventMask = 0#32 ∨ (c.eventMask &&& sh.aggregatedEvents) ≠ 0#32) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk]
      { c with pc := nextPc, regs := c.regs.set rd sh.aggregatedEvents } sh
      [.evWait c.eventMask sh.aggregatedEvents] [c.pc] := by
  have hClean : ∀ (s : BioSharedState) (env : BioCoreEnv),
      s.aggregatedEvents = sh.aggregatedEvents →
      stepCoreCleanOp cid c s env (.ADD rd .x0 .x30) d.size =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                  regs := c.regs.set rd s.aggregatedEvents }, s, .stepped) := by
    intro s env hagg
    have hrb : checkArchReadBlock c s (.ADD rd .x0 .x30) = none := by
      unfold checkArchReadBlock
      rw [show archFifoRdMask (.ADD rd .x0 .x30) = 0#4 from rfl,
        show firstEmptyFifo s 0#4 = none from rfl,
        show archEventRd (.ADD rd .x0 .x30) = true from rfl, hagg]
      dsimp only
      rcases hready with h0 | hnz
      · rw [h0]
        rfl
      · rw [beq_false_of_ne hnz, Bool.and_false]
        rfl
    have hrd : opArchRd (.ADD rd .x0 .x30) = some rd := by
      unfold opArchRd bioDestReg
      dsimp only
      cases rd with | x0 => exact absurd rfl hrd0 | _ => rfl
    have hval : (archEvalRegs cid c s env (.ADD rd .x0 .x30)).get .x30 = s.aggregatedEvents := by
      unfold archEvalRegs
      dsimp only [opSrcRegs]
      rw [ite_eq_right (by decide : ¬ Reg.toNat .x0 ≥ 16),
        ite_eq_left (by decide : Reg.toNat .x30 ≥ 16), RegFile.get_set_same _ (by decide)]
      rfl
    have hdp : execBioDatapathOp cid s (archEvalRegs cid c s env (.ADD rd .x0 .x30))
        (c.pc &&& ~~~1#32) (.ADD rd .x0 .x30) d.size (some rd) =
        some (((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
          some s.aggregatedEvents, s) := by
      unfold execBioDatapathOp
      dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, Option.map, isFenceOp,
        Config.rv32imc, Config.bits, Xlen.bits]
      rw [show (archEvalRegs cid c s env (.ADD rd .x0 .x30)).get .x0 = 0#32 from rfl, hval,
        BitVec.zero_add, RegFile.get_set_same _ hrd0, bv32_even_mask (bv32_mask_idem _)]
      simp only [Bool.false_eq_true, ↓reduceIte]
    unfold stepCoreCleanOp
    dsimp only
    rw [hrb, show archFifoRdMask (.ADD rd .x0 .x30) = 0#4 from rfl,
      show popMaskedFifos s 0#4 = s from rfl, hrd, hdp]
    dsimp only
    rw [checkWriteBlock_lt16 s env hrd16]
    dsimp only
    rw [applyDeviceWrite_lt16 c s hrd0 hrd16]
  exact coreIoExec_of_clean_step hnt hnp hdec hwf (fun env => hop ▸ hClean sh env rfl)
    (fun env g => by
      dsimp only
      rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec hwf,
        stepCore_eq_clean_of_wellFormed cid c { sh with gpio := g } env hnt hnp hdec hwf,
        hop, hClean sh env rfl, hClean { sh with gpio := g } env rfl]
      rfl)
    (sharedCommStateEq_refl _) rfl rfl

/-- Blocking stutter rule for compressed `c.mv rd, x30` when `(eventMask &&& agg) = 0`. -/
theorem stepCore_cmv_evWait_blocked {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} (env : BioCoreEnv)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD rd .x0 .x30)
    (hm : c.eventMask ≠ 0#32) (he : (c.eventMask &&& sh.aggregatedEvents) = 0#32) :
    stepCore cid c sh env = (c, sh, .blocked .event) := by
  rw [stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec hwf, hop]
  unfold stepCoreCleanOp
  dsimp only
  have hrb : checkArchReadBlock c sh (.ADD rd .x0 .x30) = some .event := by
    unfold checkArchReadBlock
    rw [show archFifoRdMask (.ADD rd .x0 .x30) = 0#4 from rfl,
      show firstEmptyFifo sh 0#4 = none from rfl,
      show archEventRd (.ADD rd .x0 .x30) = true from rfl]
    dsimp only
    rw [bne_iff_ne.mpr hm, beq_iff_eq.mpr he]
    rfl
  rw [hrb]

/-- N-step parked-core self-loop (`j .` = `JAL x0 0`) preserving every state field and emitting
zero IO ops with constant PC trace `List.replicate clks.length c.pc`. -/
theorem ecdhCoreIo_parked_j_self_n {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} (clks : List (BitVec 30))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (heven : c.pc &&& ~~~1#32 = c.pc)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .JAL .x0 (.int64 0)) :
    CoreIoExec cid c sh clks c sh [] (List.replicate clks.length c.pc) := by
  have htgt :
      (((Int64.ofBitVec ((c.pc &&& ~~~1#32).zeroExtend 64) + (0 : Int64)).toBitVec.setWidth 32) &&&
        ~~~1#32) = c.pc := by
    rw [show Int64.ofBitVec ((c.pc &&& ~~~1#32).zeroExtend 64) + (0 : Int64) =
        Int64.ofBitVec ((c.pc &&& ~~~1#32).zeroExtend 64) by simp,
      heven, bv32_even_mask heven]
  induction clks with
  | nil => exact CoreIoExec.refl cid c sh
  | cons clk rest ih =>
    have h1 := ecdhCoreIo_jal (cid := cid) (c := c) (sh := sh) clk hnt hnp hdec hwf hop (by decide)
    dsimp only at h1
    rw [htgt, ite_eq_left rfl] at h1
    have hcEq : ({ c with pc := c.pc, regs := c.regs } : BioCoreState) = c := by
      cases c
      rfl
    rw [hcEq] at h1
    simpa [List.replicate_succ] using h1.trans ih

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio
