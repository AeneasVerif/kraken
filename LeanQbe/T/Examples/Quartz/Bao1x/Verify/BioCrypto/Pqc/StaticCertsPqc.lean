/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.ImageDataPqc
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.StaticCertsMlKem4Bio
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.StaticCertsMlKemOther
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.StaticCertsMlKemHybrid
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.StaticCertsMlDsaDetA
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.StaticCertsMlDsaDetB
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.StaticCertsMlDsaOnline
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.StaticCertsMlDsaOther

/-!
# Baochip-1x BIO PQC Static `BLEP-001`, KyberSlash & SRAM Certificates
(`BioCrypto.Pqc.StaticCertsPqc`)

Kernel-checked static certificates (`by decide` / `by rfl`, zero `native_decide`, zero `sorry`,
strictly `<= [propext, Classical.choice, Quot.sound]`, zero Kraken TCB types in headline
signatures) for all 184 unique finalized Baochip-1x BIO PQC firmware binaries (81 ML-KEM
FIPS 203 including the 3 hardened live-deployed BaoWeb `MLKEM-17-H01` production binaries +
103 unique ML-DSA FIPS 204, 175 pairwise-distinct SHA-256 digests, and 197 total suite slots
across 10 suites):
- Every executable instruction satisfies `BioIsa.checkBioHalfwords` (`bioWellFormedInstr`),
  strict `BLEP-001` (`checkBlep001RawHalfwords`: zero `BUG1`/`EXT-rs1`, `BUG2`, `PHANTOM-X30`,
  `C-BUG2`, `BUG3`, `FENCE`/`FENCE.I`, direct `x20`), and KyberSlash immunity
  (`checkNoDivRemRawHalfwords`: zero `DIV`/`DIVU`/`REM`/`REMU`).
- Every non-executable halfword in `.text` is solely an intentional `0x0000#16` BIO halt trap
  or `.org` zero-gap (zero inline pools).
- All 3 hardened live-deployed BaoWeb ML-KEM-768 production binaries (`MLKEM-17-H01`) additionally
  satisfy `checkNoX19RawHalfwords` (strictly zero `x19` / FIFO3 machine-code references).
- All 25 pure-executable trap-free PQC binaries satisfy all three instruction validators
  directly on their raw linked `img.textHalfwords`.
- Every binary satisfies `imageBytes + peakStackBytes ≤ 4096`, `rodataBase % 4 = 0`,
  `imageBytes % 4 = 0`, exact `.text`/`.rodata` lengths, and 64-char SHA-256 metadata.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-- All 25 pure-executable trap-free PQC binaries whose raw `.text` satisfies `BLEP-001`
and KyberSlash immunity directly. -/
def pureExecPqcImages : List BioCryptoImage := [
  w7_fnt257_fused, w7_rm44_ovl_c0, w7_rm44_ovl_c1, w7_rm44_ovl_c2, w7_rm44_ovl_c3, w7_rm65_ovl_c0,
  w7_rm65_ovl_c1, w7_rm65_ovl_c2, w7_rm65_ovl_c3, w7_rm87_ovl_c0, w7_rm87_ovl_c1, w7_rm87_ovl_c2,
  w7_rm87_ovl_c3, w6_ovl_probe, w7_fnt257_nttc_c0, w7_fnt257_nttc_c1, w7_fnt257_nttc_c2,
  w7_fnt257_nttc_c3, w7_ntt769_fused, w7_ntt769_nttc_c0, w7_ntt769_nttc_c1, w7_ntt769_nttc_c2,
  w7_ntt769_nttc_c3, w5_fnt257_fused, w5_ntt769_fused
]

/-- The 15 distinct-SHA hybrid switch micro-stubs (excluding the 9 byte-identical alias builds
of `c1`/`c2`/`c3` where `-DUSE_EXT_DMA`/`-DMEASURE_X31` only modify core 0). -/
def uniqueShaMlKemHybridImages : List BioCryptoImage := [
  micro_stub_c0, micro_stub_c1, micro_stub_c2, micro_stub_c3,
  micro_stub_extdma_c0, micro_stub_extdma_x31_c0,
  micro_stub_spmd_c0, micro_stub_spmd_c1, micro_stub_spmd_c2, micro_stub_spmd_c3,
  micro_stub_spmd_extdma_c0, micro_stub_spmd_extdma_c1, micro_stub_spmd_extdma_c2,
  micro_stub_spmd_extdma_c3, micro_stub_spmd_extdma_x31_c0
]

/-- All 175 pairwise-distinct SHA-256 Baochip-1x BIO PQC binary images (72 ML-KEM + 103 ML-DSA). -/
def uniqueShaPqcImages : List BioCryptoImage :=
  allMlKemK44BioXpImages ++ allMlKemK43Bio1BioXpImages ++
  allMlKemK3BioOnlyTurboImages ++ uniqueShaMlKemHybridImages ++
  allMlKemBaoWebProd768Images ++ allMlDsaImages

/-! ## Internal Suite List-Length, Check & 16-Bucket SHA-256 Distinctness Proofs -/

private theorem allMlDsaW74BioDetImages_eq_append :
    allMlDsaW74BioDetImages = allMlDsaW74BioDetAImages ++ allMlDsaW74BioDetBImages := by
  simp only [allMlDsaW74BioDetImages, allMlDsaW74BioDetAImages, allMlDsaW74BioDetBImages,
    List.cons_append, List.nil_append]

private theorem allMlKemImages_all_check :
    allMlKemImages.all checkPqcCryptoImage = true := by
  simp only [allMlKemImages, List.all_append, Bool.and_true,
    allMlKemK44BioXpImages_all_check, allMlKemK43Bio1BioXpImages_all_check,
    allMlKemK3BioOnlyTurboImages_all_check, allMlKemHybridSwitchProtoImages_all_check,
    allMlKemBaoWebProd768Images_all_check]

private theorem allMlDsaW74BioDetImages_all_check :
    allMlDsaW74BioDetImages.all checkPqcCryptoImage = true := by
  rw [allMlDsaW74BioDetImages_eq_append]
  exact list_all_append_true allMlDsaW74BioDetAImages_all_check allMlDsaW74BioDetBImages_all_check

private theorem allMlDsaOtherImages_all_check :
    allMlDsaOtherImages.all checkPqcCryptoImage = true := by
  simp only [allMlDsaOtherImages, List.all_append, Bool.and_true,
    allMlDsaW7OnlineUniqueImages_all_check, allMlDsaW53BioConvergedImages_all_check,
    allMlDsaW6ShrinkBatch1BioImages_all_check, allMlDsaW7BioOnlyImages_all_check]

private theorem allMlDsaImages_all_check :
    allMlDsaImages.all checkPqcCryptoImage = true :=
  list_all_append_true allMlDsaW74BioDetImages_all_check allMlDsaOtherImages_all_check

private theorem allPqcImages_all_check :
    allPqcImages.all checkPqcCryptoImage = true :=
  list_all_append_true allMlKemImages_all_check allMlDsaImages_all_check

private theorem allMlDsaW7OnlineUncachedImages_all_check :
    allMlDsaW7OnlineUncachedImages.all checkPqcCryptoImage = true := by
  simp only [allMlDsaW7OnlineUncachedImages, List.all_cons, List.all_nil, Bool.and_true,
    w7_check3_c0_cert, w7_check3_c1_cert, w7_check3_c2_cert, w7_check3_c3_cert,
    w7_dz_4487_c0_cert, w7_dz_4487_c1_cert, w7_dz_4487_c2_cert, w7_dz_4487_c3_cert,
    w7_dz_65_c0_cert, w7_dz_65_c1_cert, w7_dz_65_c2_cert, w7_dz_65_c3_cert, w7_fnt257_fused_cert,
    w7_fnt257_nttc_c0_cert, w7_fnt257_nttc_c1_cert, w7_fnt257_nttc_c2_cert,
    w7_fnt257_nttc_c3_cert, w7_ntt769_fused_cert, w7_ntt769_nttc_c0_cert, w7_ntt769_nttc_c1_cert,
    w7_ntt769_nttc_c2_cert, w7_ntt769_nttc_c3_cert, w6_uncached4_c0_cert, w6_uncached4_c1_cert,
    w6_uncached4_c2_cert, w6_uncached4_c3_cert, w6_uncached_1bio_cert]

private theorem allPqcSuiteSlots_all_check :
    allPqcSuiteSlots.all checkPqcCryptoImage = true := by
  simp only [allPqcSuiteSlots, List.all_append, Bool.and_true,
    allMlKemImages_all_check, allMlDsaW74BioDetImages_all_check,
    allMlDsaW7OnlineUncachedImages_all_check, allMlDsaW53BioConvergedImages_all_check,
    allMlDsaW6ShrinkBatch1BioImages_all_check, allMlDsaW7BioOnlyImages_all_check]

private theorem pureExecPqcImages_all_check :
    pureExecPqcImages.all
      (fun img =>
        checkBioHalfwords img.textHalfwords &&
        checkBlep001RawHalfwords img.textHalfwords &&
        checkNoDivRemRawHalfwords img.textHalfwords) = true := by
  simp only [pureExecPqcImages, List.all_cons, List.all_nil, Bool.and_true,
    w7_fnt257_fused_blep001_free, w7_rm44_ovl_c0_blep001_free, w7_rm44_ovl_c1_blep001_free,
    w7_rm44_ovl_c2_blep001_free, w7_rm44_ovl_c3_blep001_free, w7_rm65_ovl_c0_blep001_free,
    w7_rm65_ovl_c1_blep001_free, w7_rm65_ovl_c2_blep001_free, w7_rm65_ovl_c3_blep001_free,
    w7_rm87_ovl_c0_blep001_free, w7_rm87_ovl_c1_blep001_free, w7_rm87_ovl_c2_blep001_free,
    w7_rm87_ovl_c3_blep001_free, w6_ovl_probe_blep001_free, w7_fnt257_nttc_c0_blep001_free,
    w7_fnt257_nttc_c1_blep001_free, w7_fnt257_nttc_c2_blep001_free,
    w7_fnt257_nttc_c3_blep001_free, w7_ntt769_fused_blep001_free, w7_ntt769_nttc_c0_blep001_free,
    w7_ntt769_nttc_c1_blep001_free, w7_ntt769_nttc_c2_blep001_free,
    w7_ntt769_nttc_c3_blep001_free, w5_fnt257_fused_blep001_free, w5_ntt769_fused_blep001_free]

private theorem uniqueShaMlKemHybridImages_all_check :
    uniqueShaMlKemHybridImages.all checkPqcCryptoImage = true := by
  simp only [uniqueShaMlKemHybridImages, List.all_cons, List.all_nil, Bool.and_true,
    micro_stub_c0_cert, micro_stub_c1_cert, micro_stub_c2_cert, micro_stub_c3_cert,
    micro_stub_extdma_c0_cert, micro_stub_extdma_x31_c0_cert,
    micro_stub_spmd_c0_cert, micro_stub_spmd_c1_cert, micro_stub_spmd_c2_cert,
    micro_stub_spmd_c3_cert, micro_stub_spmd_extdma_c0_cert, micro_stub_spmd_extdma_c1_cert,
    micro_stub_spmd_extdma_c2_cert, micro_stub_spmd_extdma_c3_cert,
    micro_stub_spmd_extdma_x31_c0_cert]

private theorem uniqueShaPqcImages_all_check :
    uniqueShaPqcImages.all checkPqcCryptoImage = true := by
  simp only [uniqueShaPqcImages, List.all_append, Bool.and_true,
    allMlKemK44BioXpImages_all_check, allMlKemK43Bio1BioXpImages_all_check,
    allMlKemK3BioOnlyTurboImages_all_check, uniqueShaMlKemHybridImages_all_check,
    allMlKemBaoWebProd768Images_all_check, allMlDsaImages_all_check]

private theorem allMlKemImages_length : allMlKemImages.length = 81 := by
  simp only [allMlKemImages, List.length_append]
  decide

private theorem allMlDsaImages_length : allMlDsaImages.length = 103 := by
  simp only [allMlDsaImages, allMlDsaOtherImages, allMlDsaW74BioDetImages_eq_append,
    List.length_append]
  decide

private theorem allPqcImages_length : allPqcImages.length = 184 := by
  simp only [allPqcImages, List.length_append, allMlKemImages_length, allMlDsaImages_length]

private theorem allPqcSuiteSlots_length : allPqcSuiteSlots.length = 197 := by
  simp only [allPqcSuiteSlots, allMlDsaW74BioDetImages_eq_append, List.length_append,
    allMlKemImages_length]
  decide

private theorem uniqueShaPqcImages_length : uniqueShaPqcImages.length = 175 := by
  simp only [uniqueShaPqcImages, allMlDsaImages, allMlDsaOtherImages,
    allMlDsaW74BioDetImages_eq_append, List.length_append]
  decide

private def listNodupStr : List String → Bool
  | [] => true
  | x :: xs => !(xs.any (· == x)) && listNodupStr xs

private def hexHeadChars : List Char :=
  ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f']

private def uniqueShaPqcGroups : List (List BioCryptoImage) := [
  allMlKemK44BioXpImages, allMlKemK43Bio1BioXpImages, allMlKemK3BioOnlyTurboImages,
  uniqueShaMlKemHybridImages, allMlKemBaoWebProd768Images,
  allMlDsaW74BioDetAImages, allMlDsaW74BioDetBImages,
  allMlDsaW7OnlineUniqueImages, allMlDsaW53BioConvergedImages,
  allMlDsaW6ShrinkBatch1BioImages, allMlDsaW7BioOnlyImages
]

private def bucketOfGroups (gs : List (List BioCryptoImage)) (c : Char) : List String :=
  (gs.map fun g => (g.map (·.binSha256)).filter fun s => s.toList.head? == some c).flatten

private theorem listNodupStr_sound : ∀ xs, listNodupStr xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [listNodupStr, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h
    exact List.nodup_cons.mpr ⟨fun hmem => h.1 x hmem (beq_self_eq_true x),
      listNodupStr_sound xs h.2⟩

private theorem nodup_of_filter_head :
    ∀ (xs : List String),
      (∀ s ∈ xs, ∃ c, s.toList.head? = some c ∧
        (xs.filter fun t => t.toList.head? == some c).Nodup) →
      xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    have ⟨c, hc, hnd⟩ := h x (List.mem_cons_self ..)
    simp only [List.filter_cons, hc, beq_self_eq_true, ↓reduceIte, List.nodup_cons] at hnd
    refine List.nodup_cons.mpr ⟨fun hmem => hnd.1 ?_, nodup_of_filter_head xs fun s hs => ?_⟩
    · exact List.mem_filter.mpr ⟨hmem, by simp [hc]⟩
    · have ⟨cs, hcs, hnds⟩ := h s (List.mem_cons_of_mem x hs)
      refine ⟨cs, hcs, ?_⟩
      simp only [List.filter_cons] at hnds
      split at hnds
      · exact (List.nodup_cons.mp hnds).2
      · exact hnds

private theorem uniqueShaPqcGroups_flatten :
    uniqueShaPqcGroups.flatten = uniqueShaPqcImages := by
  simp only [uniqueShaPqcGroups, uniqueShaPqcImages, allMlDsaImages, allMlDsaOtherImages,
    allMlDsaW74BioDetImages_eq_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc]

private theorem uniqueShaPqcGroups_hexHead :
    uniqueShaPqcGroups.all (fun g => g.all fun img =>
      match img.binSha256.toList.head? with
      | some c => hexHeadChars.contains c
      | none => false) = true := by
  decide

private theorem uniqueShaPqcGroups_buckets_nodup :
    hexHeadChars.all (fun c => listNodupStr (bucketOfGroups uniqueShaPqcGroups c)) = true := by
  decide

private theorem uniqueShaPqcImages_sha_nodup :
    (uniqueShaPqcImages.map (·.binSha256)).Nodup := by
  rw [← uniqueShaPqcGroups_flatten]
  apply nodup_of_filter_head
  intro s hs
  rw [List.mem_map] at hs
  obtain ⟨img, himg, rfl⟩ := hs
  rw [List.mem_flatten] at himg
  obtain ⟨g, hg, hmem⟩ := himg
  have hhd := List.all_eq_true.mp (List.all_eq_true.mp uniqueShaPqcGroups_hexHead g hg) img hmem
  cases h : img.binSha256.toList.head? with
  | none => simp [h] at hhd
  | some c =>
    simp only [h, List.contains_eq_mem, decide_eq_true_eq] at hhd
    refine ⟨c, rfl, ?_⟩
    have hbn := listNodupStr_sound _ (List.all_eq_true.mp uniqueShaPqcGroups_buckets_nodup c hhd)
    simpa [bucketOfGroups, List.map_flatten, List.filter_flatten, List.map_map,
      Function.comp_def] using hbn

private theorem allMlKemHybrid_shas_covered :
    allMlKemHybridSwitchProtoImages.all (fun img =>
      uniqueShaMlKemHybridImages.any fun u => u.binSha256 == img.binSha256) = true := by
  decide

/-! ## Headline Static Certificates (Zero Kraken TCB Types) -/

/-- **Headline Certificate (25 Pure-Executable PQC Binaries):**
All 25 trap-free PQC binaries pass `BioIsa.checkBioHalfwords`, strict `BLEP-001` (`0 FENCE`),
and KyberSlash (`0 DIV/REM`) directly on their raw linked `.text` halfword stream. -/
theorem all_25_pqc_pure_exec_binaries_blep001_free :
    pureExecPqcImages.length = 25 ∧
    ∀ img ∈ pureExecPqcImages,
      checkBioHalfwords img.textHalfwords = true ∧
      checkBlep001RawHalfwords img.textHalfwords = true ∧
      checkNoDivRemRawHalfwords img.textHalfwords = true := by
  refine ⟨rfl, fun img hmem => ?_⟩
  have h := List.all_eq_true.mp pureExecPqcImages_all_check img hmem
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- **Headline Certificate (3 Hardened Live-Deployed BaoWeb ML-KEM-768 Production Binaries):**
All 3 `MLKEM-17-H01` production binaries (`k4_mlkem3_768_prod_c{0,1,2}`) satisfy full
`PqcImageStaticOk` (`BLEP-001 == 0`, `0 DIV/REM`, `0 FENCE`, `≤ 4096 B` SRAM) AND strictly
zero `x19` (FIFO3 / Core 3) machine-code references (`checkNoX19RawHalfwords`). -/
theorem all_3_baoweb_prod_mlkem768_blep001_free_and_no_x19 :
    allMlKemBaoWebProd768Images.length = 3 ∧
    ∀ img ∈ allMlKemBaoWebProd768Images,
      PqcImageStaticOk img ∧ checkNoX19RawHalfwords img.execHalfwords = true :=
  ⟨rfl, fun img hmem =>
    ⟨checkPqcCryptoImage_sound img
        (List.all_eq_true.mp allMlKemBaoWebProd768Images_all_check img hmem),
     checkPqcNoX19Image_sound img
        (List.all_eq_true.mp allMlKemBaoWebProd768Images_all_no_x19 img hmem)⟩⟩

/-- **Headline Certificate (All 81 ML-KEM FIPS 203 Firmware Binaries):**
Every ML-KEM binary across all 5 suites (`k4_4bio_xp`, `k4_3bio_1bio_xp`,
`k3_bio_only_turbo`, `hybrid_switch_proto`, `k4_3bio_768_baoweb_prod`) satisfies
`PqcImageStaticOk`. -/
theorem all_81_mlkem_binaries_blep001_free_and_sram_fit :
    allMlKemImages.length = 81 ∧
    ∀ img ∈ allMlKemImages, PqcImageStaticOk img :=
  ⟨allMlKemImages_length, fun img hmem =>
    checkPqcCryptoImage_sound img (List.all_eq_true.mp allMlKemImages_all_check img hmem)⟩

/-- **Headline Certificate (All 103 Unique ML-DSA FIPS 204 Firmware Binaries):**
Every unique ML-DSA binary across all 5 suites (`w7_4bio_det`, `w7_online_uncached`,
`w5_3bio_converged`, `w6_shrink_batch_1bio`, `w7_bio_only`) satisfies `PqcImageStaticOk`. -/
theorem all_103_mldsa_binaries_blep001_free_and_sram_fit :
    allMlDsaImages.length = 103 ∧
    ∀ img ∈ allMlDsaImages, PqcImageStaticOk img :=
  ⟨allMlDsaImages_length, fun img hmem =>
    checkPqcCryptoImage_sound img (List.all_eq_true.mp allMlDsaImages_all_check img hmem)⟩

/-- **Headline Certificate (All 175 Pairwise-Distinct SHA-256 Baochip-1x BIO PQC Binaries):**
`uniqueShaPqcImages` contains 175 binaries with pairwise-distinct SHA-256 digests (`Nodup`),
covering 100% of SHA-256 digests across all 184 unique named binaries and 197 suite slots,
and every binary satisfies `PqcImageStaticOk`. -/
theorem all_175_unique_sha_pqc_binaries_blep001_free_and_sram_fit :
    uniqueShaPqcImages.length = 175 ∧
    (uniqueShaPqcImages.map (·.binSha256)).Nodup ∧
    (∀ img ∈ allPqcImages, ∃ u ∈ uniqueShaPqcImages, u.binSha256 = img.binSha256) ∧
    ∀ img ∈ uniqueShaPqcImages, PqcImageStaticOk img := by
  refine ⟨uniqueShaPqcImages_length, uniqueShaPqcImages_sha_nodup, fun img hmem => ?_,
    fun img hmem =>
      checkPqcCryptoImage_sound img (List.all_eq_true.mp uniqueShaPqcImages_all_check img hmem)⟩
  simp only [allPqcImages, allMlKemImages, uniqueShaPqcImages, List.mem_append] at hmem ⊢
  rcases hmem with ((((h | h) | h) | h) | h) | h
  · exact ⟨img, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))), rfl⟩
  · exact ⟨img, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))), rfl⟩
  · exact ⟨img, Or.inl (Or.inl (Or.inl (Or.inr h))), rfl⟩
  · have hcov := List.any_eq_true.mp (List.all_eq_true.mp allMlKemHybrid_shas_covered img h)
    obtain ⟨u, hu, heq⟩ := hcov
    exact ⟨u, Or.inl (Or.inl (Or.inr hu)), beq_iff_eq.mp heq⟩
  · exact ⟨img, Or.inl (Or.inr h), rfl⟩
  · exact ⟨img, Or.inr h, rfl⟩

/-- **Headline Certificate (All 184 Unique / 175 Unique SHA-256 Baochip-1x BIO PQC Binaries):**
Every binary in `allPqcImages` (81 ML-KEM including the 3 hardened BaoWeb `MLKEM-17-H01` prod
binaries + 103 unique ML-DSA, covering all 175 distinct SHA-256 digests and all 197 suite slots
across 10 suites) satisfies:
1. `BioIsa.checkBioHalfwords img.execHalfwords = true` (Tier-2 BIO ISA errata-free),
2. `checkBlep001RawHalfwords img.execHalfwords = true` (strict `BLEP-001 == 0`, `0 FENCE`),
3. `checkNoDivRemRawHalfwords img.execHalfwords = true` (`0 DIV/DIVU/REM/REMU`, KyberSlash),
4. `img.textRegions.all checkPqcTextRegion = true` (zero inline pools),
5. exact `.text` and `.rodata` lengths, `imageBytes + peakStackBytes ≤ 4096`,
6. `rodataBase % 4 = 0`, `imageBytes % 4 = 0`, and 64-char SHA-256 digest metadata. -/
theorem all_184_pqc_binaries_blep001_free_and_sram_fit :
    allPqcImages.length = 184 ∧
    uniqueShaPqcImages.length = 175 ∧
    (uniqueShaPqcImages.map (·.binSha256)).Nodup ∧
    allPqcSuiteSlots.length = 197 ∧
    ∀ img ∈ allPqcImages, PqcImageStaticOk img :=
  ⟨allPqcImages_length, uniqueShaPqcImages_length, uniqueShaPqcImages_sha_nodup,
    allPqcSuiteSlots_length, fun img hmem =>
      checkPqcCryptoImage_sound img (List.all_eq_true.mp allPqcImages_all_check img hmem)⟩

/-- **Headline Certificate (All 197 Baochip-1x BIO PQC Suite Slots):**
Every suite slot across all 10 PQC suites (81 ML-KEM + 116 ML-DSA) satisfies
`PqcImageStaticOk`. -/
theorem all_197_pqc_suite_slots_blep001_free_and_sram_fit :
    allPqcSuiteSlots.length = 197 ∧
    ∀ img ∈ allPqcSuiteSlots, PqcImageStaticOk img :=
  ⟨allPqcSuiteSlots_length, fun img hmem =>
    checkPqcCryptoImage_sound img (List.all_eq_true.mp allPqcSuiteSlots_all_check img hmem)⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
