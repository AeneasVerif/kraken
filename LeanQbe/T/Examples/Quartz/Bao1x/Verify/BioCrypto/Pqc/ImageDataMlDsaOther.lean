/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.ImageDataMlDsaDet
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BioImageElab

/-!
# Baochip-1x BIO ML-DSA Additional Suite Images (`BioCrypto.Pqc.ImageDataMlDsaOther`)

Canonical linked binary data for the remaining 41 unique Baochip-1x BIO ML-DSA (FIPS 204)
firmware images across `mldsa_w7_online_uncached` (14 unique + 13 shared with
`mldsa_w7_4bio_det`), `mldsa_w5_3bio_converged` (15), `mldsa_w6_shrink_batch_1bio` (8),
and `mldsa_w7_bio_only` (4).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc

open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

/-! ## 1. Online/Uncached ML-DSA (`mldsa_w7_online_uncached`, 14 unique + 13 shared) -/

bio_pqc_image! w7_fnt257_nttc_c0 "mldsa/w7_xp_mldsa/w7_fnt257_nttc_c0.S" 800
  "3b5e796fb76811030ebfeb92047e569c9b4aad17a1c895f59d75f6ab818403e4"

bio_pqc_image! w7_fnt257_nttc_c1 "mldsa/w7_xp_mldsa/w7_fnt257_nttc_c1.S" 800
  "b4be17211ad5c1038fbcea7522556b2bc8aa12c411b34ca385a7a0ed52df2646"

bio_pqc_image! w7_fnt257_nttc_c2 "mldsa/w7_xp_mldsa/w7_fnt257_nttc_c2.S" 800
  "c2531bd8903a1285d02d44c80789c2342aa894bfe03fb08a95edaeba70939355"

bio_pqc_image! w7_fnt257_nttc_c3 "mldsa/w7_xp_mldsa/w7_fnt257_nttc_c3.S" 800
  "61814d31b0f97accbf62298061f68353182ad5beb34889c0133f6c5a864d7dd3"

bio_pqc_image! w7_ntt769_fused "mldsa/w7_xp_mldsa/w7_ntt769_fused.S" 2128
  "0a916aa26714080e0d9609fb9d940a8009ae95b6e5c0cb2dcc279e57595ab1f4"

bio_pqc_image! w7_ntt769_nttc_c0 "mldsa/w7_xp_mldsa/w7_ntt769_nttc_c0.S" 800
  "c792b1f6f2df528a214c01904a058ea992d14744c3992a604a98a2f668b62721"

bio_pqc_image! w7_ntt769_nttc_c1 "mldsa/w7_xp_mldsa/w7_ntt769_nttc_c1.S" 800
  "072dd411a9ebb04fd0622b63d08ae657704502c7552a4c38be8f469a402109f1"

bio_pqc_image! w7_ntt769_nttc_c2 "mldsa/w7_xp_mldsa/w7_ntt769_nttc_c2.S" 800
  "e9793d282b387e4019f16399571f30762b03212197e5b6da0001284d8ae0aa21"

bio_pqc_image! w7_ntt769_nttc_c3 "mldsa/w7_xp_mldsa/w7_ntt769_nttc_c3.S" 800
  "9f67b2dc2c8661cb7f7aa08de2af3affcad212da7e213779044b515440979b7c"

bio_pqc_image! w6_uncached4_c0 "mldsa/w6_shrink_online_uncached/w6_uncached4_c0.S" 2072
  "40c3e27df61f22fe6bca2cb3b7c72ba1db18d29609365ea7f8a01b8b3a88a30a"

bio_pqc_image! w6_uncached4_c1 "mldsa/w6_shrink_online_uncached/w6_uncached4_c1.S" 2072
  "001bdd1cf2cd139c7887c5ea277fd222df465cc1b422397fbaecc61d856d671c"

bio_pqc_image! w6_uncached4_c2 "mldsa/w6_shrink_online_uncached/w6_uncached4_c2.S" 2072
  "113bac7293253da01e120f8201183683d476589b52e21a4eb1a22072c654362c"

bio_pqc_image! w6_uncached4_c3 "mldsa/w6_shrink_online_uncached/w6_uncached4_c3.S" 2072
  "09da7e5257afa47934463220b2d5bd7a3c4a90b909e574f7a0d1caffabc22fbc"

bio_pqc_image! w6_uncached_1bio "mldsa/w6_shrink_online_uncached/w6_uncached_1bio.S" 1088
  "0c69db9ba0de34a43b9bcaa5f4aea7249a3ae7d6db4b09185e3cb7a8a062ca54"

/-! ## 2. 3-Bio Converged ML-DSA (`mldsa_w5_3bio_converged`, 15 binaries) -/

bio_pqc_image! lane3_v5_c0 "mldsa/w5_3bio_converged/lane3_v5_c0.S" 1080
  "4d02638fd6ea32fc75845fbd984bbc1058a030b9db8e305653085d44b1dbe90c"

bio_pqc_image! lane3_v5_c1 "mldsa/w5_3bio_converged/lane3_v5_c1.S" 1080
  "51203896ffb0bbc21d0c30db4e54f65da56e9f7e9f1df38c4678a61e79f9f722"

bio_pqc_image! lane3_v5_c2 "mldsa/w5_3bio_converged/lane3_v5_c2.S" 1080
  "1307d7570fdd6480c53fad69153a52ee6d374aef6b80dce5c4cce351a8ef9016"

bio_pqc_image! w5_dz3_4487_c0 "mldsa/w5_3bio_converged/w5_dz3_4487_c0.S" 2336
  "54574c14f83e9ff513ce956e4121c3e0f0529a3737bb54fe20796dc9e87028e9"

bio_pqc_image! w5_dz3_4487_c1 "mldsa/w5_3bio_converged/w5_dz3_4487_c1.S" 2336
  "0e6a4b2bebdb74cc5e1568463683c344edaf37ce4f2600d19ee3ac5a5896c8c3"

bio_pqc_image! w5_dz3_4487_c2 "mldsa/w5_3bio_converged/w5_dz3_4487_c2.S" 2336
  "20edfcc50dd410c54f4f6f644c1f6c0265d291ffcbb35a47f20f5291363712df"

bio_pqc_image! w5_dz3_65_c0 "mldsa/w5_3bio_converged/w5_dz3_65_c0.S" 3296
  "b82aae2c90f7b21ca0fcd07c7d0202ef1d8ddf25deeff0cc7497666da1ce232a"

bio_pqc_image! w5_dz3_65_c1 "mldsa/w5_3bio_converged/w5_dz3_65_c1.S" 3296
  "e8a8c38ba7a31a162097bf274bacc9953a4b59c312ecdc6bd9be3918c321221c"

bio_pqc_image! w5_dz3_65_c2 "mldsa/w5_3bio_converged/w5_dz3_65_c2.S" 3296
  "9561a625d7482db6e217e4c08e2a6aca0dd92b40266feb46debfed23f9ae4f39"

bio_pqc_image! w5_fnt257_fused "mldsa/w5_3bio_converged/w5_fnt257_fused.S" 2128
  "e5009ca9b03ced52054c2c591fae66170d436e829cbaec74fddc697010b92643"

bio_pqc_image! w5_ntt769_fused "mldsa/w5_3bio_converged/w5_ntt769_fused.S" 2128
  "c09eb99939b37ed0a137aa11b92660847a779817ab0c15c571f4c22157c19c4e"

bio_pqc_image! w5_ovl3_c0 "mldsa/w5_3bio_converged/w5_ovl3_c0.S" 0
  "13a947d4dc154afb82b8bbfa6c6cf1ff6d40e917ad5e9417a30e3a3f915651d5"

bio_pqc_image! w5_ovl3_c1 "mldsa/w5_3bio_converged/w5_ovl3_c1.S" 0
  "757da574d64e04c8d6debf741848f8d9f07b93281044a28af19bf360155c932d"

bio_pqc_image! w5_ovl3_c2 "mldsa/w5_3bio_converged/w5_ovl3_c2.S" 0
  "2113b7519101ccc99596a27f0af43fa7a8ca314ed0be97b8ea4e20be6b6dad29"

bio_pqc_image! w5_ovl3_probe "mldsa/w5_3bio_converged/w5_ovl3_probe.S" 0
  "0038fed945d62a47675bb5375e28431cc77626ba5202d2cc0eec44283d38ea34"

/-! ## 3. 1-Bio Batch ML-DSA (`mldsa_w6_shrink_batch_1bio`, 8 binaries) -/

bio_pqc_image! resident_1bio_v6_c0 "mldsa/w6_shrink_batch_1bio/resident_1bio_v6_c0.S" 1080
  "eb747db5592a00dc637638cba054b871ccefc3eb08bf53a319870c32ffa542de"

bio_pqc_image! resident_1bio_v6_c1 "mldsa/w6_shrink_batch_1bio/resident_1bio_v6_c1.S" 1080
  "b465b27e42db15e6f1a18a7c8560c84fefdb54461eb9c239504f345396a92de2"

bio_pqc_image! resident_1bio_v6_c2 "mldsa/w6_shrink_batch_1bio/resident_1bio_v6_c2.S" 1080
  "2530363f9db8bb94ad50de50edf0eeb65437b6203afa2e78d0f1c6b86bbbca8c"

bio_pqc_image! resident_1bio_v6_c3 "mldsa/w6_shrink_batch_1bio/resident_1bio_v6_c3.S" 1080
  "2caab45f8e6258f20d46147d57410f91c9b5fc9779a592bcfec61eeabc342008"

bio_pqc_image! w6_dz_1bio_c0 "mldsa/w6_shrink_batch_1bio/w6_dz_1bio_c0.S" 3232
  "ad9812eb2ddae65ff96616dd84e23aee912466303c5bb35498a5cdcc3bd488a4"

bio_pqc_image! w6_dz_1bio_c1 "mldsa/w6_shrink_batch_1bio/w6_dz_1bio_c1.S" 3232
  "be9bed9a343eebadddb2ee892b51d68f4d448b60a637ba0a4091720919b59486"

bio_pqc_image! w6_dz_1bio_c2 "mldsa/w6_shrink_batch_1bio/w6_dz_1bio_c2.S" 3232
  "cfc8601f9281693d759de2a4e7e07e6b2d3319f7ffffb025d60e0e2448d6c986"

bio_pqc_image! w6_dz_1bio_c3 "mldsa/w6_shrink_batch_1bio/w6_dz_1bio_c3.S" 3232
  "463e2a630bc2339097e9e56494e5a8def97ee2f90c2511009c96d80192ccd4d1"

/-! ## 4. BIO-Only ML-DSA (`mldsa_w7_bio_only`, 4 binaries) -/

bio_pqc_image! w7_k0 "mldsa/w7_xp_mldsa/w7_k0.S" 1232
  "aaf565f7f921c0798eca02f3bba8e1c835c2c6ae5a0400b561ff1f84c4625df2"

bio_pqc_image! w7_k1 "mldsa/w7_xp_mldsa/w7_k1.S" 1232
  "f7610119951a9bbd42c882c31db5619cf228bf3c735210aa74c91304c6176019"

bio_pqc_image! w6_p0 "mldsa/w6_shrink_bio_only/w6_p0.S" 1072
  "3d86882a5e0d55636669acb1ab110ef5c5a3e2ab1b7dbddfff78badedcf809e2"

bio_pqc_image! w6_p1 "mldsa/w6_shrink_bio_only/w6_p1.S" 1072
  "8ddeef38fd301eaedf493b6f1adb0656b151ab93e524a59e325b3f2ce90da6f4"

/-! ## 5. Grouped ML-DSA Suite Collections -/

/-- All 14 unique binaries introduced by `mldsa_w7_online_uncached`. -/
def allMlDsaW7OnlineUniqueImages : List BioCryptoImage := [
  w7_fnt257_nttc_c0, w7_fnt257_nttc_c1, w7_fnt257_nttc_c2, w7_fnt257_nttc_c3, w7_ntt769_fused,
  w7_ntt769_nttc_c0, w7_ntt769_nttc_c1, w7_ntt769_nttc_c2, w7_ntt769_nttc_c3, w6_uncached4_c0,
  w6_uncached4_c1, w6_uncached4_c2, w6_uncached4_c3, w6_uncached_1bio
]

/-- All 27 suite slots in `mldsa_w7_online_uncached`
(including 13 shared with `mldsa_w7_4bio_det`). -/
def allMlDsaW7OnlineUncachedImages : List BioCryptoImage := [
  w7_check3_c0, w7_check3_c1, w7_check3_c2, w7_check3_c3, w7_dz_4487_c0, w7_dz_4487_c1,
  w7_dz_4487_c2, w7_dz_4487_c3, w7_dz_65_c0, w7_dz_65_c1, w7_dz_65_c2, w7_dz_65_c3,
  w7_fnt257_fused, w7_fnt257_nttc_c0, w7_fnt257_nttc_c1, w7_fnt257_nttc_c2, w7_fnt257_nttc_c3,
  w7_ntt769_fused, w7_ntt769_nttc_c0, w7_ntt769_nttc_c1, w7_ntt769_nttc_c2, w7_ntt769_nttc_c3,
  w6_uncached4_c0, w6_uncached4_c1, w6_uncached4_c2, w6_uncached4_c3, w6_uncached_1bio
]

/-- All 15 unique binaries introduced by `mldsa_w5_3bio_converged`. -/
def allMlDsaW53BioConvergedImages : List BioCryptoImage := [
  lane3_v5_c0, lane3_v5_c1, lane3_v5_c2, w5_dz3_4487_c0, w5_dz3_4487_c1, w5_dz3_4487_c2,
  w5_dz3_65_c0, w5_dz3_65_c1, w5_dz3_65_c2, w5_fnt257_fused, w5_ntt769_fused, w5_ovl3_c0,
  w5_ovl3_c1, w5_ovl3_c2, w5_ovl3_probe
]

/-- All 8 unique binaries introduced by `mldsa_w6_shrink_batch_1bio`. -/
def allMlDsaW6ShrinkBatch1BioImages : List BioCryptoImage := [
  resident_1bio_v6_c0, resident_1bio_v6_c1, resident_1bio_v6_c2, resident_1bio_v6_c3,
  w6_dz_1bio_c0, w6_dz_1bio_c1, w6_dz_1bio_c2, w6_dz_1bio_c3
]

/-- All 4 unique binaries introduced by `mldsa_w7_bio_only`. -/
def allMlDsaW7BioOnlyImages : List BioCryptoImage := [
  w7_k0, w7_k1, w6_p0, w6_p1
]

/-- All 41 unique ML-DSA binaries outside `mldsa_w7_4bio_det`. -/
def allMlDsaOtherImages : List BioCryptoImage :=
  allMlDsaW7OnlineUniqueImages ++ allMlDsaW53BioConvergedImages ++
  allMlDsaW6ShrinkBatch1BioImages ++ allMlDsaW7BioOnlyImages

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
