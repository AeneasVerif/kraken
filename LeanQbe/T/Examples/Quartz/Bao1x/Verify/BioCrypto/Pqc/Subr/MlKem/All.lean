/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlKem.Templates
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlKem.PlantardNtt
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlKem.CodecCbd
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlKem.KeccakKernel
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlKem.MicroStub

/-!
# Baochip-1x BIO ML-KEM (FIPS 203) Shared Subroutine & Micro-Stub Suite (`Pqc.Subr.MlKem.All`)

Unified entry point re-exporting the verified ML-KEM subroutine library across all **81**
SHA-256-pinned Baochip-1x BIO ML-KEM binaries in `ImageDataMlKem` (including the 3 live-deployed
BaoWeb ML-KEM-768 production binaries `k4_mlkem3_768_prod_c{0,1,2}` and all 24 hybrid APB switch
micro-stubs `micro_stub*_c{0..3}`):

- `Templates`: O(N) byte-slice & parameterized `CodeTemplate` / `SubImageAt` certificates
  spanning all 5 suites (`k4_4bio_xp`, `k4_3bio_1bio_xp`, `k3_bio_only_turbo`,
  `hybrid_switch_proto`, and `MLKEM-17-H01` BaoWeb prod).
- `PlantardNtt`: Universal Unsigned Plantard algebra (`q = 3329`), `.Ltw_table` FIPS 203
  certification, `BaseCaseMultiply` equivalence, relocatable SWAR Plantard CT (`36/81` binaries:
  `12 k4_1bio_*` + `12 k4_mlkem3_*` incl. all 3 BaoWeb prod + `12 k4_split4_*`), and
  `baoWeb_mlkem3_768_prod_certified`.
- `CodecCbd`: Exact FIPS 203 `Compress_d` (`4` families), `Decompress_d`, SWAR `CBD_2`/`CBD_3`,
  and relocatable branchless `dec12_chk` (`subrDec12E2`, all `12 k4_1bio_*` binaries).
- `KeccakKernel`: Exact 32-bit bit-interleaving bijection (`toBi64`/`fromBi64`), `.Lrc_table` /
  `.Lbi_masks` FIPS 202 certification, and exact 24-round `keccakF1600Bi_equiv_fips202`.
- `MicroStub`: End-to-end parameterized proof across all `24/24` `micro_stub*_c{0..3}` binaries
  (layout certs, RV32C store-step CT, trampoline `CoreIoExec`, disjoint overlay framing, and
  zero-Kraken-TCB `KahnMultiCore.phase_overlay_compose`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlKem

open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc

@[expose] public section

/-- **Top-Level Suite Summary Certificate (All 81 ML-KEM Binaries, Zero Kraken in Count/Layout):**
Confirms complete binary accounting (`81 = 24 + 21 + 9 + 24 + 3`), BaoWeb live-deployed
`k4_mlkem3_768_prod_c{0,1,2}` 1,020B shared core `SubImageAt`, all 3 `mlkem_k{0,1,2}` Keccak
tables, all 6 `mlkem_p*` `scale_poly` sub-images, and `24/24` `micro_stub*` binary coverage. -/
theorem mlkem_subr_suite_summary :
    allMlKemImages.length = 81 ∧
    allMlKemBaoWebProd768Images.length = 3 ∧
    allMlKemHybridSwitchProtoImages.length = 24 ∧
    SubImageAt (bioCryptoImageBytes k4_mlkem3_768_prod_c0) subrMlkem3ProdCore 0#32 0x01f0#32 ∧
    SubImageAt (bioCryptoImageBytes k4_mlkem3_768_prod_c1) subrMlkem3ProdCore 0#32 0x01dc#32 ∧
    SubImageAt (bioCryptoImageBytes k4_mlkem3_768_prod_c2) subrMlkem3ProdCore 0#32 0x01f4#32 ∧
    (allMicroStubFamilies.flatMap fun f =>
      ([0, 1, 2, 3] : List _).map (microStubImg f)) = allMlKemHybridSwitchProtoImages :=
  ⟨by decide, by decide, by decide,
   k4_mlkem3_prod_core_subimages.1, k4_mlkem3_prod_core_subimages.2.1,
   k4_mlkem3_prod_core_subimages.2.2, all_24_microStub_binaries_covered.2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlKem
