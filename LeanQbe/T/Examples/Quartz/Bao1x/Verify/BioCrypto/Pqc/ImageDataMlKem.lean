/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BioImageTypes
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BioImageElab

/-!
# Baochip-1x BIO ML-KEM (FIPS 203) Firmware Images (`BioCrypto.Pqc.ImageDataMlKem`)

Canonical linked binary data for all 81 Baochip-1x BIO ML-KEM firmware images across 5 suites
(including the 3 hardened live-deployed BaoWeb ML-KEM-768 production binaries `MLKEM-17-H01`).
Assembled in-process via pure-Lean `Kraken.RISCV.GasAssembler` (`bio_pqc_image!`) and SHA-256
locked against `bao1x_pqc_manifest.json`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc

open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

/-! ## 1. 4-Bio ML-KEM-512/768/1024 (`k4_4bio_xp`, 24 binaries) -/

bio_pqc_image! k4_row4_1024_c0 "mlkem/k4_4bio_xp/k4_row4_1024_c0.S" 1072
  "24fc008b1572814d8c521927b302949a3ca800e3de23126d50d1e1244f546b2f"

bio_pqc_image! k4_row4_1024_c1 "mlkem/k4_4bio_xp/k4_row4_1024_c1.S" 1072
  "f4ee3485a88763559051ca8211a9a488e54a8dcfb9ee44c19865334aa15cec92"

bio_pqc_image! k4_row4_1024_c2 "mlkem/k4_4bio_xp/k4_row4_1024_c2.S" 1072
  "fcd9c524dd6613123ec101fb6d3cbf4a4152f6824f79ea6ac605d9572134131e"

bio_pqc_image! k4_row4_1024_c3 "mlkem/k4_4bio_xp/k4_row4_1024_c3.S" 1072
  "e699c823f63ab1ef867433c9d791631914b5b09a49ac8a57596c5378d4388202"

bio_pqc_image! k4_row4_512_c0 "mlkem/k4_4bio_xp/k4_row4_512_c0.S" 1072
  "73aceee2d98a70bd3af45fc94cca8e59ece90fe9957d1146ded3b218902c8fa9"

bio_pqc_image! k4_row4_512_c1 "mlkem/k4_4bio_xp/k4_row4_512_c1.S" 1072
  "e6193dcd0839794524ab7bc8de8b5ea9043df0cfb5d9825acdcaa34dd1d67ae3"

bio_pqc_image! k4_row4_512_c2 "mlkem/k4_4bio_xp/k4_row4_512_c2.S" 1072
  "d4d891403ffe095a5f04c30e784cd8576fdeaa250a4b0318302779908094c660"

bio_pqc_image! k4_row4_512_c3 "mlkem/k4_4bio_xp/k4_row4_512_c3.S" 1072
  "55a7a07352480dd87bb82c905947447b8a5b8031640cf40e3968ef2bc6106b0c"

bio_pqc_image! k4_row4_768_c0 "mlkem/k4_4bio_xp/k4_row4_768_c0.S" 1072
  "b7a41071ebb9a7de5858db4901e406dc05fc1c406e4c62d4b05e42d492713832"

bio_pqc_image! k4_row4_768_c1 "mlkem/k4_4bio_xp/k4_row4_768_c1.S" 1072
  "ae8879ca4d0130a463c24094f46a2cf027fdf1161c7f67030665915d24cdf14c"

bio_pqc_image! k4_row4_768_c2 "mlkem/k4_4bio_xp/k4_row4_768_c2.S" 1072
  "df0c66e4af4810cefa3677efb8e7f582e51d44b72ea49d198b3dfb8d4cc18e4f"

bio_pqc_image! k4_row4_768_c3 "mlkem/k4_4bio_xp/k4_row4_768_c3.S" 1072
  "b01cef48a38738e5613b733f3f5e43957105d7d123f7de5e4422361b2c556c16"

bio_pqc_image! k4_split4_1024_c0 "mlkem/k4_4bio_xp/k4_split4_1024_c0.S" 1072
  "d5c10b921e7b4f5a277c01a0327e2ef1dc0be999deccac290f855481db0332bf"

bio_pqc_image! k4_split4_1024_c1 "mlkem/k4_4bio_xp/k4_split4_1024_c1.S" 1072
  "969e3822e502ec72e16cbd26f0bb0a30a731c99177287a40f88e631827bdbd48"

bio_pqc_image! k4_split4_1024_c2 "mlkem/k4_4bio_xp/k4_split4_1024_c2.S" 1072
  "12343fe35fbe8d186129b46d729868123987faf80d63080c78104df23ddaaac6"

bio_pqc_image! k4_split4_1024_c3 "mlkem/k4_4bio_xp/k4_split4_1024_c3.S" 1072
  "dd1da109154b7aa55b5549103e4e19ec68c7b52320443df8aa9ee21a5ca620f7"

bio_pqc_image! k4_split4_512_c0 "mlkem/k4_4bio_xp/k4_split4_512_c0.S" 688
  "28adbac24105ded5e3a242e5e0e1a5711e178f06adcf3c5bd24eaaee752b6083"

bio_pqc_image! k4_split4_512_c1 "mlkem/k4_4bio_xp/k4_split4_512_c1.S" 688
  "23d163d99aeb8927ace8e11409490f674453e2cb01d005cb8b72c0672181e55c"

bio_pqc_image! k4_split4_512_c2 "mlkem/k4_4bio_xp/k4_split4_512_c2.S" 688
  "50c481913d85599942c56853aafcd663c4ea458deae19f8d9a1abf6375e494ca"

bio_pqc_image! k4_split4_512_c3 "mlkem/k4_4bio_xp/k4_split4_512_c3.S" 688
  "764f154a4af6f347d6587aa63f55d9de2db4d916802070ccd93c020733d42705"

bio_pqc_image! k4_split4_768_c0 "mlkem/k4_4bio_xp/k4_split4_768_c0.S" 880
  "7cc883e2927221cde2b032141d5479b5076a5317fb629d2eb5457fe3dffad17b"

bio_pqc_image! k4_split4_768_c1 "mlkem/k4_4bio_xp/k4_split4_768_c1.S" 880
  "95a3f207412c44b551487416c2d1d66e0410388222589ce58fb34e39f5a8770a"

bio_pqc_image! k4_split4_768_c2 "mlkem/k4_4bio_xp/k4_split4_768_c2.S" 880
  "646cb29af02762028ac2c76d4f393ef58a0796906e993bf9153a2c4d359980e8"

bio_pqc_image! k4_split4_768_c3 "mlkem/k4_4bio_xp/k4_split4_768_c3.S" 880
  "bd5d2c41fe8071f5af47602bdf13facf8c441eb782e8ffaff67d22958f4d2f4f"

/-! ## 2. 3-Bio & 1-Bio ML-KEM-512/768/1024 (`k4_3bio_1bio_xp`, 21 binaries) -/

bio_pqc_image! k4_1bio_1024_c0 "mlkem/k4_3bio_1bio_xp/k4_1bio_1024_c0.S" 1072
  "fa9a6109765634a9e629eee67a36b2f23e2762b2b7cd2fc89d827a9e1ea886dc"

bio_pqc_image! k4_1bio_1024_c1 "mlkem/k4_3bio_1bio_xp/k4_1bio_1024_c1.S" 1072
  "28470da0dd385c0be3dff4cad511d0732a1eacedcc0eaf61042bb1dc85363f1d"

bio_pqc_image! k4_1bio_1024_c2 "mlkem/k4_3bio_1bio_xp/k4_1bio_1024_c2.S" 1072
  "d7fd8549a2dac2f8dc895b14b5e16c77b244361f89978c91b7cc43a785e720fa"

bio_pqc_image! k4_1bio_1024_c3 "mlkem/k4_3bio_1bio_xp/k4_1bio_1024_c3.S" 1072
  "d1e886fa6ddb772e48abffed33eec8b72980547362977c4552700d48fb917184"

bio_pqc_image! k4_1bio_512_c0 "mlkem/k4_3bio_1bio_xp/k4_1bio_512_c0.S" 1072
  "0a84b8a2b80eebdefc1c1d4bb4f3288b3abb161764c4ef40dead8219cec58517"

bio_pqc_image! k4_1bio_512_c1 "mlkem/k4_3bio_1bio_xp/k4_1bio_512_c1.S" 1072
  "733620377f2e3d5cd3bd21547735e2d3699fd373907b9deae9fa8d9b3ce473c0"

bio_pqc_image! k4_1bio_512_c2 "mlkem/k4_3bio_1bio_xp/k4_1bio_512_c2.S" 1072
  "c598aef08ec86715bd0f843152a9809d37af55babe3ee98f6efdf3c887e67ba2"

bio_pqc_image! k4_1bio_512_c3 "mlkem/k4_3bio_1bio_xp/k4_1bio_512_c3.S" 1072
  "253b8ba72a4defe078ffdd9062729c013fff7c1ebf2940b1e7ef55f05290f9d6"

bio_pqc_image! k4_1bio_768_c0 "mlkem/k4_3bio_1bio_xp/k4_1bio_768_c0.S" 1072
  "c006f311e085e7de232dfb929f38d357730e58ba2bb11c76801b6b773629b82b"

bio_pqc_image! k4_1bio_768_c1 "mlkem/k4_3bio_1bio_xp/k4_1bio_768_c1.S" 1072
  "cad99c2ba856374daab6fb172edaa509aa4d58ad5ea42d0028cd0cb84c0078c3"

bio_pqc_image! k4_1bio_768_c2 "mlkem/k4_3bio_1bio_xp/k4_1bio_768_c2.S" 1072
  "57621a7367e052931b1af0034bb198276021f444a019804519cd840bdfed3651"

bio_pqc_image! k4_1bio_768_c3 "mlkem/k4_3bio_1bio_xp/k4_1bio_768_c3.S" 1072
  "179f849e7d616b4e65c3023bea1bb757daf9d07870a96ad8048fedf0844bd25e"

bio_pqc_image! k4_mlkem3_1024_c0 "mlkem/k4_3bio_1bio_xp/k4_mlkem3_1024_c0.S" 1088
  "a23d5f28fdce6c35d63778dd80c3d5fd6da9df4732b9e91154c76d9654e66926"

bio_pqc_image! k4_mlkem3_1024_c1 "mlkem/k4_3bio_1bio_xp/k4_mlkem3_1024_c1.S" 1088
  "bf681c9a45eaa0582e6cfbc13fa34ab0324065d0173cfb2842341156e690b3fd"

bio_pqc_image! k4_mlkem3_1024_c2 "mlkem/k4_3bio_1bio_xp/k4_mlkem3_1024_c2.S" 1088
  "b1bede388ca67b29af3eff724d57f321afd480b3ef2de066a1fc5df84fbc2662"

bio_pqc_image! k4_mlkem3_512_c0 "mlkem/k4_3bio_1bio_xp/k4_mlkem3_512_c0.S" 1088
  "af1e4bfa9880c7e7ecff9a036dabf9f46bb7cb1d9c93e2bf1dad903bcf73a089"

bio_pqc_image! k4_mlkem3_512_c1 "mlkem/k4_3bio_1bio_xp/k4_mlkem3_512_c1.S" 1088
  "96456bfc634c1f9395b5c810fe2f3a600aa59007f79741fd0cf184145709d4b3"

bio_pqc_image! k4_mlkem3_512_c2 "mlkem/k4_3bio_1bio_xp/k4_mlkem3_512_c2.S" 1088
  "5b2bb22966b0dc5767f9b3925ca5988427a8dbaff621266d7088bb62704635f7"

bio_pqc_image! k4_mlkem3_768_c0 "mlkem/k4_3bio_1bio_xp/k4_mlkem3_768_c0.S" 1088
  "987574147583b34e5609fff15b9e228af5807a02e5229766a6945a8541bbf586"

bio_pqc_image! k4_mlkem3_768_c1 "mlkem/k4_3bio_1bio_xp/k4_mlkem3_768_c1.S" 1088
  "1ddfe4f4992c092e6ed861ee8d1714efeed0cf0bc6cfe1d7a301ec03db8b3f74"

bio_pqc_image! k4_mlkem3_768_c2 "mlkem/k4_3bio_1bio_xp/k4_mlkem3_768_c2.S" 1088
  "8ecf3d16c559455bca9d714c5caeec935b5883b8679a7b5157fe83b045929e47"

/-! ## 3. BIO-Only Turbo ML-KEM (`k3_bio_only_turbo`, 9 binaries) -/

bio_pqc_image! mlkem_k0 "mlkem/k3_bio_only_turbo/mlkem_k0.S" 976
  "282e3c61579ded2630b8db752039e29486d86f4511d043913ec944bb7e002fa5"

bio_pqc_image! mlkem_k1 "mlkem/k3_bio_only_turbo/mlkem_k1.S" 976
  "9860c943437b7c8eef0477de1c6ba88413a961047d5c74963e21156b7c42716a"

bio_pqc_image! mlkem_k2 "mlkem/k3_bio_only_turbo/mlkem_k2.S" 976
  "27ad3ae7d9f8fd8253317faea07f907e54362c9194f4d5e60c131c86672ec977"

bio_pqc_image! mlkem_p1024_2 "mlkem/k3_bio_only_turbo/mlkem_p1024_2.S" 1568
  "05b9194bea1a1e14721bb2d73c821d54c968d0c8848f73be9c9ec384281b5cf1"

bio_pqc_image! mlkem_p1024_3 "mlkem/k3_bio_only_turbo/mlkem_p1024_3.S" 1568
  "c7d2b4c4c17207d1783f66a30b8124434d9af281efe0aeb01617395b6ceffde7"

bio_pqc_image! mlkem_p512_2 "mlkem/k3_bio_only_turbo/mlkem_p512_2.S" 1568
  "d7ac7c0ff281ee771f034ce61d08a77c8fc7021fffe0d193678e17a0e249445e"

bio_pqc_image! mlkem_p512_3 "mlkem/k3_bio_only_turbo/mlkem_p512_3.S" 1568
  "3f395b18530a2caa74a93da503ba2792a35484bd88e4272cb420c146af4485d1"

bio_pqc_image! mlkem_p768_2 "mlkem/k3_bio_only_turbo/mlkem_p768_2.S" 1568
  "5543eab1f9b4d1ac72be25f014cee3db8650c59efaf1aa9eba46cff6f91fa579"

bio_pqc_image! mlkem_p768_3 "mlkem/k3_bio_only_turbo/mlkem_p768_3.S" 1568
  "7a085f3106c68168ac9f924c622f1aae16e3da6437e7adad54b9f38eabd55e0c"

/-! ## 4. Hybrid X25519/ML-KEM APB Micro-Stubs (`hybrid_switch_proto`, 24 binaries) -/

bio_pqc_image! micro_stub_c0 "mlkem/hybrid_switch_proto/micro_stub_c0.S" 0
  "2ab771042e6c24f8eb090dda59b0a59a8c48f36f49928cb76371eb0bc50ae066"

bio_pqc_image! micro_stub_c1 "mlkem/hybrid_switch_proto/micro_stub_c1.S" 0
  "61dead2745875357622305d84fbdadd669a4c2cd7475fb5c18d5d2c1a35afbdb"

bio_pqc_image! micro_stub_c2 "mlkem/hybrid_switch_proto/micro_stub_c2.S" 0
  "eea1c5218749a67df5a916e5af9f2f0e7caf4aa3c866cd36a7628b2310a886b2"

bio_pqc_image! micro_stub_c3 "mlkem/hybrid_switch_proto/micro_stub_c3.S" 0
  "579f6f7613df2f8da606a8b0ac77459f5bd4c8ea60ee3c49251a4f98bb11cd35"

bio_pqc_image! (defs := ["USE_EXT_DMA"]) micro_stub_extdma_c0
  "mlkem/hybrid_switch_proto/micro_stub_c0.S" 0
  "6a300e38400902a656d8aac4e73c8ece94d1441286a3a3a5c8eca8566aaba67a"

bio_pqc_image! (defs := ["USE_EXT_DMA"]) micro_stub_extdma_c1
  "mlkem/hybrid_switch_proto/micro_stub_c1.S" 0
  "61dead2745875357622305d84fbdadd669a4c2cd7475fb5c18d5d2c1a35afbdb"

bio_pqc_image! (defs := ["USE_EXT_DMA"]) micro_stub_extdma_c2
  "mlkem/hybrid_switch_proto/micro_stub_c2.S" 0
  "eea1c5218749a67df5a916e5af9f2f0e7caf4aa3c866cd36a7628b2310a886b2"

bio_pqc_image! (defs := ["USE_EXT_DMA"]) micro_stub_extdma_c3
  "mlkem/hybrid_switch_proto/micro_stub_c3.S" 0
  "579f6f7613df2f8da606a8b0ac77459f5bd4c8ea60ee3c49251a4f98bb11cd35"

bio_pqc_image! (defs := ["USE_EXT_DMA", "MEASURE_X31"]) micro_stub_extdma_x31_c0
  "mlkem/hybrid_switch_proto/micro_stub_c0.S" 0
  "6ebc7196ab9d81330c13893b27c7de8da726e214de94f9118729647200382bc4"

bio_pqc_image! (defs := ["USE_EXT_DMA", "MEASURE_X31"]) micro_stub_extdma_x31_c1
  "mlkem/hybrid_switch_proto/micro_stub_c1.S" 0
  "61dead2745875357622305d84fbdadd669a4c2cd7475fb5c18d5d2c1a35afbdb"

bio_pqc_image! (defs := ["USE_EXT_DMA", "MEASURE_X31"]) micro_stub_extdma_x31_c2
  "mlkem/hybrid_switch_proto/micro_stub_c2.S" 0
  "eea1c5218749a67df5a916e5af9f2f0e7caf4aa3c866cd36a7628b2310a886b2"

bio_pqc_image! (defs := ["USE_EXT_DMA", "MEASURE_X31"]) micro_stub_extdma_x31_c3
  "mlkem/hybrid_switch_proto/micro_stub_c3.S" 0
  "579f6f7613df2f8da606a8b0ac77459f5bd4c8ea60ee3c49251a4f98bb11cd35"

bio_pqc_image! micro_stub_spmd_c0 "mlkem/hybrid_switch_proto/micro_stub_spmd_c0.S" 0
  "a7e1e52a088d072322105cd676d45c675205752c5b689956e6d97b5b323c99de"

bio_pqc_image! micro_stub_spmd_c1 "mlkem/hybrid_switch_proto/micro_stub_spmd_c1.S" 0
  "f9a11eae6a5eb3fc7887350b7734418ef97e8cc9374b874efeeafdc7e9af3cc7"

bio_pqc_image! micro_stub_spmd_c2 "mlkem/hybrid_switch_proto/micro_stub_spmd_c2.S" 0
  "c1a4839143a9a9e7afc84bfb3bd05cb69dace9a0ba10c12e78fae5c3bdb69bb7"

bio_pqc_image! micro_stub_spmd_c3 "mlkem/hybrid_switch_proto/micro_stub_spmd_c3.S" 0
  "5e3aa1a74061846375b9d713ff824777e1eab94bc080fddc05eebe370a6308c0"

bio_pqc_image! (defs := ["USE_EXT_DMA"]) micro_stub_spmd_extdma_c0
  "mlkem/hybrid_switch_proto/micro_stub_spmd_c0.S" 0
  "7c9b9bcf0b9b5304d817fb63c9d83f9542edcff69c8606c1b3e33a5788dc3fbb"

bio_pqc_image! (defs := ["USE_EXT_DMA"]) micro_stub_spmd_extdma_c1
  "mlkem/hybrid_switch_proto/micro_stub_spmd_c1.S" 0
  "63e1a852d9871a80b9b3d8d3b0f7aa75c5988b586b5ba0d62604143fb2b64880"

bio_pqc_image! (defs := ["USE_EXT_DMA"]) micro_stub_spmd_extdma_c2
  "mlkem/hybrid_switch_proto/micro_stub_spmd_c2.S" 0
  "04b69da5ea7e76538783b0fe5b9ef6c3d119872686d11ab743af93fe08481baf"

bio_pqc_image! (defs := ["USE_EXT_DMA"]) micro_stub_spmd_extdma_c3
  "mlkem/hybrid_switch_proto/micro_stub_spmd_c3.S" 0
  "313e26d1e221ddaa7fbe65762cf3d89ce1b793572882b8d91c71bdcf0e40c768"

bio_pqc_image! (defs := ["USE_EXT_DMA", "MEASURE_X31"]) micro_stub_spmd_extdma_x31_c0
  "mlkem/hybrid_switch_proto/micro_stub_spmd_c0.S" 0
  "ca8f88dad373dd3b084f76b016e1db041ee0f5d2403f5e618d8068cc078ece6d"

bio_pqc_image! (defs := ["USE_EXT_DMA", "MEASURE_X31"]) micro_stub_spmd_extdma_x31_c1
  "mlkem/hybrid_switch_proto/micro_stub_spmd_c1.S" 0
  "63e1a852d9871a80b9b3d8d3b0f7aa75c5988b586b5ba0d62604143fb2b64880"

bio_pqc_image! (defs := ["USE_EXT_DMA", "MEASURE_X31"]) micro_stub_spmd_extdma_x31_c2
  "mlkem/hybrid_switch_proto/micro_stub_spmd_c2.S" 0
  "04b69da5ea7e76538783b0fe5b9ef6c3d119872686d11ab743af93fe08481baf"

bio_pqc_image! (defs := ["USE_EXT_DMA", "MEASURE_X31"]) micro_stub_spmd_extdma_x31_c3
  "mlkem/hybrid_switch_proto/micro_stub_spmd_c3.S" 0
  "313e26d1e221ddaa7fbe65762cf3d89ce1b793572882b8d91c71bdcf0e40c768"

/-! ## 5. Hardened BaoWeb 3-Bio ML-KEM-768 Production (`MLKEM-17-H01`, 3 binaries) -/

bio_pqc_image! k4_mlkem3_768_prod_c0 "mlkem/k4_3bio_1bio_xp/k4_mlkem3_768_prod_c0.S" 1088
  "c12c7af30254dd8e3fb18a08b05983b73ba525b462f4f3bcd37acba5510752e6"

bio_pqc_image! k4_mlkem3_768_prod_c1 "mlkem/k4_3bio_1bio_xp/k4_mlkem3_768_prod_c1.S" 1088
  "0c720fef9974d3ea28c32c6d7e327fea8ca6e3bb1a01d6b2ce255a4586cd399f"

bio_pqc_image! k4_mlkem3_768_prod_c2 "mlkem/k4_3bio_1bio_xp/k4_mlkem3_768_prod_c2.S" 1088
  "d1daa9ea9c678290d890a1e06dbbafaf82bb6e1410632df80361b2cdf0d884e8"

/-! ## 6. Grouped ML-KEM Target Collections -/

/-- All 24 binaries in `mlkem_k4_4bio_xp`. -/
def allMlKemK44BioXpImages : List BioCryptoImage := [
  k4_row4_1024_c0, k4_row4_1024_c1, k4_row4_1024_c2, k4_row4_1024_c3, k4_row4_512_c0,
  k4_row4_512_c1, k4_row4_512_c2, k4_row4_512_c3, k4_row4_768_c0, k4_row4_768_c1, k4_row4_768_c2,
  k4_row4_768_c3, k4_split4_1024_c0, k4_split4_1024_c1, k4_split4_1024_c2, k4_split4_1024_c3,
  k4_split4_512_c0, k4_split4_512_c1, k4_split4_512_c2, k4_split4_512_c3, k4_split4_768_c0,
  k4_split4_768_c1, k4_split4_768_c2, k4_split4_768_c3
]

/-- All 21 binaries in `mlkem_k4_3bio_1bio_xp`. -/
def allMlKemK43Bio1BioXpImages : List BioCryptoImage := [
  k4_1bio_1024_c0, k4_1bio_1024_c1, k4_1bio_1024_c2, k4_1bio_1024_c3, k4_1bio_512_c0,
  k4_1bio_512_c1, k4_1bio_512_c2, k4_1bio_512_c3, k4_1bio_768_c0, k4_1bio_768_c1, k4_1bio_768_c2,
  k4_1bio_768_c3, k4_mlkem3_1024_c0, k4_mlkem3_1024_c1, k4_mlkem3_1024_c2, k4_mlkem3_512_c0,
  k4_mlkem3_512_c1, k4_mlkem3_512_c2, k4_mlkem3_768_c0, k4_mlkem3_768_c1, k4_mlkem3_768_c2
]

/-- All 9 binaries in `mlkem_k3_bio_only_turbo`. -/
def allMlKemK3BioOnlyTurboImages : List BioCryptoImage := [
  mlkem_k0, mlkem_k1, mlkem_k2, mlkem_p1024_2, mlkem_p1024_3, mlkem_p512_2, mlkem_p512_3,
  mlkem_p768_2, mlkem_p768_3
]

/-- All 24 binaries in `mlkem_hybrid_switch_proto`. -/
def allMlKemHybridSwitchProtoImages : List BioCryptoImage := [
  micro_stub_c0, micro_stub_c1, micro_stub_c2, micro_stub_c3, micro_stub_extdma_c0,
  micro_stub_extdma_c1, micro_stub_extdma_c2, micro_stub_extdma_c3, micro_stub_extdma_x31_c0,
  micro_stub_extdma_x31_c1, micro_stub_extdma_x31_c2, micro_stub_extdma_x31_c3,
  micro_stub_spmd_c0, micro_stub_spmd_c1, micro_stub_spmd_c2, micro_stub_spmd_c3,
  micro_stub_spmd_extdma_c0, micro_stub_spmd_extdma_c1, micro_stub_spmd_extdma_c2,
  micro_stub_spmd_extdma_c3, micro_stub_spmd_extdma_x31_c0, micro_stub_spmd_extdma_x31_c1,
  micro_stub_spmd_extdma_x31_c2, micro_stub_spmd_extdma_x31_c3
]

/-- All 3 hardened live-deployed BaoWeb ML-KEM-768 production binaries (`MLKEM-17-H01`). -/
def allMlKemBaoWebProd768Images : List BioCryptoImage := [
  k4_mlkem3_768_prod_c0, k4_mlkem3_768_prod_c1, k4_mlkem3_768_prod_c2
]

/-- All 81 finalized Baochip-1x BIO ML-KEM (FIPS 203) binary images (78 core + 3 BaoWeb prod). -/
def allMlKemImages : List BioCryptoImage :=
  allMlKemK44BioXpImages ++ allMlKemK43Bio1BioXpImages ++
  allMlKemK3BioOnlyTurboImages ++ allMlKemHybridSwitchProtoImages ++
  allMlKemBaoWebProd768Images

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
