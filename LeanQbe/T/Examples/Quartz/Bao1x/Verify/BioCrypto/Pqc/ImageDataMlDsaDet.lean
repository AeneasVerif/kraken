/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BioImageTypes
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BioImageElab

/-!
# Baochip-1x BIO ML-DSA 4-Bio Deterministic Images (`BioCrypto.Pqc.ImageDataMlDsaDet`)

Canonical linked binary data for all 62 Baochip-1x BIO ML-DSA (FIPS 204) binaries in
`mldsa_w7_4bio_det` (ML-DSA-44 / ML-DSA-65 / ML-DSA-87).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc

open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

/-! ## 1. 4-Bio Deterministic ML-DSA (`mldsa_w7_4bio_det`, 62 binaries) -/

bio_pqc_image! w7_check3_c0 "mldsa/w7_xp_mldsa/w7_check3_c0.S" 800
  "fe16ad8c61f7582ffea1ff5bade5cae37645246c99a629bf1dcc1a9ddf939da7"

bio_pqc_image! w7_check3_c1 "mldsa/w7_xp_mldsa/w7_check3_c1.S" 800
  "cf9aeed93030ff02a800ca5880f4ccb0abdb92e5d7c19440239d8cdde81df414"

bio_pqc_image! w7_check3_c2 "mldsa/w7_xp_mldsa/w7_check3_c2.S" 800
  "3861546322b61536c85680bba136b103259aae1121ebc110f11cb98953fea056"

bio_pqc_image! w7_check3_c3 "mldsa/w7_xp_mldsa/w7_check3_c3.S" 800
  "99fe4b91dddde38cf13dd7124243bedd6e667e2688206fa4ad6b4b3e4f991788"

bio_pqc_image! w7_dz_4487_c0 "mldsa/w7_xp_mldsa/w7_dz_4487_c0.S" 2368
  "ded8980102df5df4b151f3139d2df557612f1b82bcca041bcc0d74dc10731195"

bio_pqc_image! w7_dz_4487_c1 "mldsa/w7_xp_mldsa/w7_dz_4487_c1.S" 2368
  "798a65f82dd4c11a4a59750ca3ef94b938aad0051c89ec8d45a15c298e0ab55a"

bio_pqc_image! w7_dz_4487_c2 "mldsa/w7_xp_mldsa/w7_dz_4487_c2.S" 2368
  "0920cf60bd048f9cb99b59465a53bd5cf4925be04f67019ef0ab0c108090eef7"

bio_pqc_image! w7_dz_4487_c3 "mldsa/w7_xp_mldsa/w7_dz_4487_c3.S" 2368
  "857605dbc2226dfc02ce81820bb6fff9f61553a2d1112dac51180226cde748cd"

bio_pqc_image! w7_dz_65_c0 "mldsa/w7_xp_mldsa/w7_dz_65_c0.S" 3264
  "ea47c668e894711c7b5962744723e0f11c195200affd4dd2d363e256123e8f26"

bio_pqc_image! w7_dz_65_c1 "mldsa/w7_xp_mldsa/w7_dz_65_c1.S" 3264
  "16badfe02c20c60eb12431e554e9624094257044069a337c31996100e58e1239"

bio_pqc_image! w7_dz_65_c2 "mldsa/w7_xp_mldsa/w7_dz_65_c2.S" 3264
  "f8bf430cb27f087332c4b01fe9e5671c725176fa3e5becf74fb6c3da19e295ff"

bio_pqc_image! w7_dz_65_c3 "mldsa/w7_xp_mldsa/w7_dz_65_c3.S" 3264
  "de95f208bd2edf2fe38c57b85a2c6b6688522e5a08443931783e0de8bde32900"

bio_pqc_image! w7_fnt257_fused "mldsa/w7_xp_mldsa/w7_fnt257_fused.S" 2128
  "bd77e5c14b4fc87e8c05802de4a1b407bd256b7d94a74f92b4a64d718dbeb634"

bio_pqc_image! w7_rm44_i32_c0 "mldsa/w7_xp_mldsa/w7_rm44_i32_c0.S" 1344
  "4df56f4dcd59777a26b982e6fc200ac2264d06f17270cb09fd132387dc2031fe"

bio_pqc_image! w7_rm44_i32_c1 "mldsa/w7_xp_mldsa/w7_rm44_i32_c1.S" 1344
  "af9e2021a3002e77c12110bba8c3a6968fb8b5c4ab895b26a13d63a642c5c464"

bio_pqc_image! w7_rm44_i32_c2 "mldsa/w7_xp_mldsa/w7_rm44_i32_c2.S" 1344
  "10fab3ee18c468a3c0c79a0e404627130afb5cb5e64e2d942c6f6d19a9d7f813"

bio_pqc_image! w7_rm44_i32_c3 "mldsa/w7_xp_mldsa/w7_rm44_i32_c3.S" 1344
  "b8141a63b52d659a8a473df13880170d4ab17088e01b5e12e5b3e3442834c11b"

bio_pqc_image! w7_rm44_ovl_c0 "mldsa/w7_xp_mldsa/w7_rm44_ovl_c0.S" 1672
  "8faee5a9a20729032879b4fa48c1a3add40e96bf46f1a9b303411dbd294d36e5"

bio_pqc_image! w7_rm44_ovl_c1 "mldsa/w7_xp_mldsa/w7_rm44_ovl_c1.S" 1672
  "58cb6d4cd63750d721f2daf32094c8cc66dd8cf927ad45905c17774a7b15fc98"

bio_pqc_image! w7_rm44_ovl_c2 "mldsa/w7_xp_mldsa/w7_rm44_ovl_c2.S" 1672
  "cad522fadd45ee1ab1ebe2a40a70b61a8e61b35e52d4edf8aec0de08ed7cf6ac"

bio_pqc_image! w7_rm44_ovl_c3 "mldsa/w7_xp_mldsa/w7_rm44_ovl_c3.S" 1672
  "6f4a7042b3c8f1c53a3e5738c4f42f85051e5122e2a86221afdc08c32e2b2bd9"

bio_pqc_image! w7_rm65_i32_c0 "mldsa/w7_xp_mldsa/w7_rm65_i32_c0.S" 1584
  "1c37e9253414cb60c2eb52c84e2087d4eb1b3d71e6d019e2e11b3c09cdc7ddf5"

bio_pqc_image! w7_rm65_i32_c1 "mldsa/w7_xp_mldsa/w7_rm65_i32_c1.S" 1584
  "67edfaf1a6ca60a6c22f6cb344219adf4ed17613ebd464fc7be5255d85b06c38"

bio_pqc_image! w7_rm65_i32_c2 "mldsa/w7_xp_mldsa/w7_rm65_i32_c2.S" 1584
  "2c39ad37bcf19d28d0c7c0c0fc7a252ff7bea061f2d7374266915b8c0de5bd71"

bio_pqc_image! w7_rm65_i32_c3 "mldsa/w7_xp_mldsa/w7_rm65_i32_c3.S" 1584
  "ba84525e7fbde8f4e6649f7ffbcf18ee90d45dab062a954b1a73843d5a775d05"

bio_pqc_image! w7_rm65_ovl_c0 "mldsa/w7_xp_mldsa/w7_rm65_ovl_c0.S" 1912
  "5b5ee003b2c8915994e0d4c71bc942814ab7cad1d06bbced85f4545fc1873f64"

bio_pqc_image! w7_rm65_ovl_c1 "mldsa/w7_xp_mldsa/w7_rm65_ovl_c1.S" 1912
  "6dfded7e384182286042f6dcc340d1cff3e7baa95093dcf1d65af4febc657ed6"

bio_pqc_image! w7_rm65_ovl_c2 "mldsa/w7_xp_mldsa/w7_rm65_ovl_c2.S" 1912
  "e7a554b3654f7b920e0f8b498bb16be6b3cd0e78678cc4931ae63e06f28d7485"

bio_pqc_image! w7_rm65_ovl_c3 "mldsa/w7_xp_mldsa/w7_rm65_ovl_c3.S" 1912
  "f8aca5bdb6e91dc751a09b94a498262b26e5bdad4074f99c15afce587e2162d6"

bio_pqc_image! w7_rm87_i32_c0 "mldsa/w7_xp_mldsa/w7_rm87_i32_c0.S" 2096
  "1688b8cc6de7f1a37e56001a259374dbe0df2dde79161e0ded5855d06af3c8d8"

bio_pqc_image! w7_rm87_i32_c1 "mldsa/w7_xp_mldsa/w7_rm87_i32_c1.S" 2096
  "484733f833859342fe1cbf4c3237822af2972bb775c0defa018fbabf4a67768d"

bio_pqc_image! w7_rm87_i32_c2 "mldsa/w7_xp_mldsa/w7_rm87_i32_c2.S" 2096
  "f4accee9d2955a48f30d5ebc61253261c508fbb3390014023170cbbbd4314a2e"

bio_pqc_image! w7_rm87_i32_c3 "mldsa/w7_xp_mldsa/w7_rm87_i32_c3.S" 2096
  "d31cc3973248c83db35b654b178ae6638331b14dc770fd20a2be83d24af5aca0"

bio_pqc_image! w7_rm87_ovl_c0 "mldsa/w7_xp_mldsa/w7_rm87_ovl_c0.S" 2424
  "ccb555e940d2e97f9413470edb52c7a0b443b62bfb0a183f20165fbb5b03e521"

bio_pqc_image! w7_rm87_ovl_c1 "mldsa/w7_xp_mldsa/w7_rm87_ovl_c1.S" 2424
  "a2d4cea594488ba09b12081b76a7cf3521bfff892ede96cea83b0b77a0f73813"

bio_pqc_image! w7_rm87_ovl_c2 "mldsa/w7_xp_mldsa/w7_rm87_ovl_c2.S" 2424
  "29b81d7d14dafbac2cf8f973cf493fb844f9ddb13a1e14c0e1dee6a2cd70a879"

bio_pqc_image! w7_rm87_ovl_c3 "mldsa/w7_xp_mldsa/w7_rm87_ovl_c3.S" 2424
  "6948781614c7dd406556fd73ede71b86ddd405dd391e8cd576aa9d75d37de82b"

bio_pqc_image! w7_u44_sign_c0 "mldsa/w7_xp_mldsa/w7_u44_sign_c0.S" 1344
  "56036304653500e6053cff0ecd94e7e61a4b7a976cdfe282f077410f05ae07bd"

bio_pqc_image! w7_u44_sign_c1 "mldsa/w7_xp_mldsa/w7_u44_sign_c1.S" 1344
  "519fe1105d521849a56cc54cf7a1f1664209d231f07e1e61afbe90c6781bc72c"

bio_pqc_image! w7_u44_sign_c2 "mldsa/w7_xp_mldsa/w7_u44_sign_c2.S" 1344
  "49207022269427d75b868399104e4abbccd5dcc346e79d037cbdaa23bc57ed38"

bio_pqc_image! w7_u44_sign_c3 "mldsa/w7_xp_mldsa/w7_u44_sign_c3.S" 1344
  "5b466ef2629f0fa58d584c27dfd015a4657f43eb024350b46fb1ca0eeab0c5cc"

bio_pqc_image! w7_u65_sign_c0 "mldsa/w7_xp_mldsa/w7_u65_sign_c0.S" 1584
  "6a01e0560e4b011bbe47cd00b9c30afeff1dcde9b021a9a175548af258fd1a2c"

bio_pqc_image! w7_u65_sign_c1 "mldsa/w7_xp_mldsa/w7_u65_sign_c1.S" 1584
  "b60dffcd8eae0e9b65ef484aa8c43316e83e5c1d27799fce29723110f890fc34"

bio_pqc_image! w7_u65_sign_c2 "mldsa/w7_xp_mldsa/w7_u65_sign_c2.S" 1584
  "9b88f4e68fe9cc67bf4133666f975a4eee4c62a5d3b500ba2e547ebca0ab1ca4"

bio_pqc_image! w7_u65_sign_c3 "mldsa/w7_xp_mldsa/w7_u65_sign_c3.S" 1584
  "baa2d8fd13d6179292895f9b27dc2221c52aa1fabbf36eee190883554b918801"

bio_pqc_image! w7_ver44_c0 "mldsa/w7_xp_mldsa/w7_ver44_c0.S" 1608
  "71917d4c26d2e5d03fb278bd26c7e50bc2d73c4a967e1ec28ed3ec0b3f7d83a8"

bio_pqc_image! w7_ver44_c1 "mldsa/w7_xp_mldsa/w7_ver44_c1.S" 1608
  "dd74354d01be2633498c0a94281b824edb1c43d718480b9fa41310249838b8a0"

bio_pqc_image! w7_ver44_c2 "mldsa/w7_xp_mldsa/w7_ver44_c2.S" 1608
  "7e077184b956c938b073ca1fcd075997bd7aa8f40c8d7e270aaaa2e634ffbd79"

bio_pqc_image! w7_ver44_c3 "mldsa/w7_xp_mldsa/w7_ver44_c3.S" 1608
  "8feab586a08a172e1ba3c10135467ecfd1f268f59438bb5c70b3e18d6994b32a"

bio_pqc_image! w7_ver65_c0 "mldsa/w7_xp_mldsa/w7_ver65_c0.S" 1856
  "d4af89adf3c1ad32f125a2621a835bac3fbb256fc9874332d0566e3364e94e06"

bio_pqc_image! w7_ver65_c1 "mldsa/w7_xp_mldsa/w7_ver65_c1.S" 1856
  "2d45feb3ad4149e6cdd80996ac8693a8a2da53788f5d5c29283312a87428142c"

bio_pqc_image! w7_ver65_c2 "mldsa/w7_xp_mldsa/w7_ver65_c2.S" 1856
  "fcba1d50e080c023387afbd8d9bd6fd2065d0c1e3234784a571e5f824cba43e0"

bio_pqc_image! w7_ver65_c3 "mldsa/w7_xp_mldsa/w7_ver65_c3.S" 1856
  "c4fffeb2b7c176620c539fc5352454488985305e6e4a3e8a287a89f518640389"

bio_pqc_image! w7_ver87_c0 "mldsa/w7_xp_mldsa/w7_ver87_c0.S" 2360
  "1ed7b941672236134cfc30db4e73693bb32e06c0633f153233009a83d8b60223"

bio_pqc_image! w7_ver87_c1 "mldsa/w7_xp_mldsa/w7_ver87_c1.S" 2360
  "76c94b2485b7357acd6dc5ea70c9781c746d4d7087b637b84c97e8a0e50cab71"

bio_pqc_image! w7_ver87_c2 "mldsa/w7_xp_mldsa/w7_ver87_c2.S" 2360
  "840c99a07fea31973fd4f930abb58a74a94659ec415615ea0d6c2536a89ab0ee"

bio_pqc_image! w7_ver87_c3 "mldsa/w7_xp_mldsa/w7_ver87_c3.S" 2360
  "fdc17f92b989ec2084ff1b2c60b70ae16fc9449fa3e0ae37db2d259ea376f432"

bio_pqc_image! (rodataSplit := 3832) w6_overlay_c0 "mldsa/w6_shrink_4bio_det/w6_overlay_c0.S" 0
  "de5e3dce997e0dfde2c2eb50fd4e5812ca1e91123018ccde7b49e1762f521f91"

bio_pqc_image! (rodataSplit := 3832) w6_overlay_c1 "mldsa/w6_shrink_4bio_det/w6_overlay_c1.S" 0
  "f4950397fa2fbd5fdeb2ab3915cb65ed78bafe3d76916d289f6b85e381bce38c"

bio_pqc_image! (rodataSplit := 3832) w6_overlay_c2 "mldsa/w6_shrink_4bio_det/w6_overlay_c2.S" 0
  "625842a2c08b4597dd46a6033e1a1fbf58a61cd4e5a18546b9c02fda36023a21"

bio_pqc_image! (rodataSplit := 3832) w6_overlay_c3 "mldsa/w6_shrink_4bio_det/w6_overlay_c3.S" 0
  "46e22d136daabfa33df807f04838fac62e60183d8c18f09812c4f102aff5e6d3"

bio_pqc_image! w6_ovl_probe "mldsa/w6_shrink_4bio_det/w6_ovl_probe.S" 0
  "c32984f75954617f2fa43f2a9c408892022a18cf01a2cf2ecca5a3b12d7d9d20"

/-! ## 2. Suite Collection -/

/-- All 62 binaries in `mldsa_w7_4bio_det`. -/
def allMlDsaW74BioDetImages : List BioCryptoImage := [
  w7_check3_c0, w7_check3_c1, w7_check3_c2, w7_check3_c3, w7_dz_4487_c0, w7_dz_4487_c1,
  w7_dz_4487_c2, w7_dz_4487_c3, w7_dz_65_c0, w7_dz_65_c1, w7_dz_65_c2, w7_dz_65_c3,
  w7_fnt257_fused, w7_rm44_i32_c0, w7_rm44_i32_c1, w7_rm44_i32_c2, w7_rm44_i32_c3, w7_rm44_ovl_c0,
  w7_rm44_ovl_c1, w7_rm44_ovl_c2, w7_rm44_ovl_c3, w7_rm65_i32_c0, w7_rm65_i32_c1, w7_rm65_i32_c2,
  w7_rm65_i32_c3, w7_rm65_ovl_c0, w7_rm65_ovl_c1, w7_rm65_ovl_c2, w7_rm65_ovl_c3, w7_rm87_i32_c0,
  w7_rm87_i32_c1, w7_rm87_i32_c2, w7_rm87_i32_c3, w7_rm87_ovl_c0, w7_rm87_ovl_c1, w7_rm87_ovl_c2,
  w7_rm87_ovl_c3, w7_u44_sign_c0, w7_u44_sign_c1, w7_u44_sign_c2, w7_u44_sign_c3, w7_u65_sign_c0,
  w7_u65_sign_c1, w7_u65_sign_c2, w7_u65_sign_c3, w7_ver44_c0, w7_ver44_c1, w7_ver44_c2,
  w7_ver44_c3, w7_ver65_c0, w7_ver65_c1, w7_ver65_c2, w7_ver65_c3, w7_ver87_c0, w7_ver87_c1,
  w7_ver87_c2, w7_ver87_c3, w6_overlay_c0, w6_overlay_c1, w6_overlay_c2, w6_overlay_c3,
  w6_ovl_probe
]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
