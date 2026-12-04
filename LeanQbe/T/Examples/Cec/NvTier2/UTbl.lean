/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.NvTier2.Sigs
public import LeanQbe.T.Examples.Kissat.NvCdcl.UTblLeaf1
public import LeanQbe.T.Examples.Kissat.NvCdcl.UTblLeaf2
public import LeanQbe.T.Examples.Kissat.NvCdcl.UTblLeaf3
public import LeanQbe.T.Examples.Kissat.NvCdcl.UTblLeaf4
public import LeanQbe.T.Examples.Kissat.NvCdcl.UTblLeaf5
public import LeanQbe.T.Examples.Kissat.NvCdcl.UTblLeaf6
public import LeanQbe.T.Examples.Cec.NvTier2.UTblLeafKB
public import LeanQbe.T.Examples.Cec.NvTier2.UTblLeafC1
public import LeanQbe.T.Examples.Cec.NvTier2.UTblLeafC2

/-!
# Certified 110-Fn 8-Way `UTbl` for `cecRawMod` (`Cec.NvTier2.UTbl`)

Reuses 63 already-certified Kissat leaves from `Kissat.NvCdcl.UTblLeaf1..6` via O(1)
`utblOkAt_lift_kissat` and adds 8 Kissat + 7 Bitblast + 32 CEC leaves (`0` `Proof*`, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.NvTier2

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples

public section

/-- Depth-4 8-way `UTbl` covering all 110 functions executed by `xor6` Tier-2 Kissat. -/
@[expose] def cecTier2UTbl : UTbl :=
  (.node (.node (.node (.node (.leaf Kissat.NvCdcl.uf_0) (.leaf Kissat.NvCdcl.uf_1) .empty
  .empty (.leaf Kissat.NvCdcl.uf_4) .empty .empty (.leaf Kissat.NvCdcl.uf_7)) (.node .empty
  .empty .empty .empty .empty (.leaf Kissat.NvCdcl.uf_13) .empty (.leaf Kissat.NvCdcl.uf_15))
  (.node (.leaf Kissat.NvCdcl.uf_16) (.leaf Kissat.NvCdcl.uf_17) (.leaf Kissat.NvCdcl.uf_18)
  (.leaf Kissat.NvCdcl.uf_19) (.leaf Kissat.NvCdcl.uf_20) (.leaf Kissat.NvCdcl.uf_21) .empty
  .empty) .empty (.node .empty .empty .empty .empty .empty .empty .empty (.leaf
  Kissat.NvCdcl.uf_39)) (.node (.leaf Kissat.NvCdcl.uf_40) .empty (.leaf uf_42) (.leaf
  Kissat.NvCdcl.uf_43) (.leaf Kissat.NvCdcl.uf_44) (.leaf Kissat.NvCdcl.uf_45) (.leaf
  Kissat.NvCdcl.uf_46) (.leaf Kissat.NvCdcl.uf_47)) .empty (.node .empty .empty .empty .empty
  .empty .empty (.leaf Kissat.NvCdcl.uf_62) (.leaf Kissat.NvCdcl.uf_63))) (.node (.node (.leaf
  Kissat.NvCdcl.uf_64) (.leaf Kissat.NvCdcl.uf_65) (.leaf Kissat.NvCdcl.uf_66) (.leaf
  Kissat.NvCdcl.uf_67) (.leaf Kissat.NvCdcl.uf_68) .empty .empty .empty) (.node (.leaf
  Kissat.NvCdcl.uf_72) (.leaf Kissat.NvCdcl.uf_73) (.leaf Kissat.NvCdcl.uf_74) .empty .empty
  .empty .empty .empty) .empty .empty (.node .empty .empty (.leaf Kissat.NvCdcl.uf_98) (.leaf
  Kissat.NvCdcl.uf_99) (.leaf Kissat.NvCdcl.uf_100) (.leaf Kissat.NvCdcl.uf_101) (.leaf
  Kissat.NvCdcl.uf_102) (.leaf Kissat.NvCdcl.uf_103)) (.node (.leaf Kissat.NvCdcl.uf_104) (.leaf
  Kissat.NvCdcl.uf_105) (.leaf Kissat.NvCdcl.uf_106) (.leaf Kissat.NvCdcl.uf_107) (.leaf
  Kissat.NvCdcl.uf_108) (.leaf Kissat.NvCdcl.uf_109) (.leaf Kissat.NvCdcl.uf_110) .empty) (.node
  .empty .empty .empty (.leaf Kissat.NvCdcl.uf_115) .empty (.leaf Kissat.NvCdcl.uf_117) .empty
  (.leaf Kissat.NvCdcl.uf_119)) (.node .empty .empty (.leaf Kissat.NvCdcl.uf_122) (.leaf
  Kissat.NvCdcl.uf_123) (.leaf Kissat.NvCdcl.uf_124) (.leaf Kissat.NvCdcl.uf_125) (.leaf
  Kissat.NvCdcl.uf_126) .empty)) (.node .empty .empty .empty .empty (.node .empty .empty (.leaf
  Kissat.NvCdcl.uf_162) .empty .empty .empty .empty .empty) (.node .empty .empty .empty .empty
  .empty .empty (.leaf Kissat.NvCdcl.uf_174) .empty) (.node .empty (.leaf Kissat.NvCdcl.uf_177)
  .empty .empty (.leaf Kissat.NvCdcl.uf_180) (.leaf Kissat.NvCdcl.uf_181) .empty .empty) .empty)
  (.node (.node .empty .empty .empty (.leaf Kissat.NvCdcl.uf_195) (.leaf Kissat.NvCdcl.uf_196)
  (.leaf Kissat.NvCdcl.uf_197) (.leaf Kissat.NvCdcl.uf_198) .empty) .empty .empty .empty .empty
  .empty .empty .empty) (.node .empty .empty .empty (.node .empty .empty .empty .empty .empty
  (.leaf Kissat.NvCdcl.uf_285) (.leaf uf_286) (.leaf uf_287)) (.node (.leaf uf_288) (.leaf
  uf_289) (.leaf uf_290) .empty .empty (.leaf uf_293) .empty .empty) (.node (.leaf uf_296)
  .empty .empty .empty .empty .empty .empty .empty) .empty .empty) .empty (.node .empty .empty
  .empty .empty (.node (.leaf Kissat.NvCdcl.uf_416) .empty .empty (.leaf Kissat.NvCdcl.uf_419)
  (.leaf Kissat.NvCdcl.uf_420) .empty .empty .empty) (.node .empty (.leaf uf_425) .empty .empty
  .empty .empty .empty .empty) (.node .empty .empty .empty .empty .empty (.leaf uf_437) (.leaf
  uf_438) (.leaf uf_439)) (.node (.leaf uf_440) (.leaf uf_441) (.leaf uf_442) .empty .empty
  .empty .empty .empty)) (.node .empty .empty .empty .empty (.node .empty .empty .empty .empty
  (.leaf uf_484) (.leaf uf_485) (.leaf uf_486) (.leaf uf_487)) (.node (.leaf uf_488) (.leaf
  uf_489) (.leaf uf_490) (.leaf uf_491) (.leaf uf_492) (.leaf uf_493) (.leaf uf_494) (.leaf
  uf_495)) (.node (.leaf uf_496) (.leaf uf_497) (.leaf uf_498) (.leaf uf_499) (.leaf uf_500)
  (.leaf uf_501) (.leaf uf_502) (.leaf uf_503)) (.node (.leaf uf_504) (.leaf uf_505) (.leaf
  uf_506) .empty .empty .empty .empty (.leaf uf_511)))) (.node (.node (.node (.leaf uf_512)
  (.leaf uf_513) (.leaf uf_514) (.leaf uf_515) .empty .empty (.leaf uf_518) .empty) (.node
  (.leaf uf_520) (.leaf uf_521) (.leaf uf_522) .empty .empty .empty .empty .empty) .empty .empty
  .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty .empty) .empty .empty
  .empty .empty .empty .empty)

/-- Structural `UTblOkAt` proof assembling all 110 certified leaves. -/
theorem cecTier2UTbl_okAt : UTblOkAt cecRawMod cecSigs 4 0 cecTier2UTbl :=
  (.node (.node (.node (.node (utblOkAt_lift_kissat Kissat.NvCdcl.ok_0) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_1) (.empty 0 2) (.empty 0 3) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_4)
  (.empty 0 5) (.empty 0 6) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_7)) (.node (.empty 0 8)
  (.empty 0 9) (.empty 0 10) (.empty 0 11) (.empty 0 12) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_13) (.empty 0 14) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_15)) (.node
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_16) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_17)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_18) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_19)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_20) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_21) (.empty
  0 22) (.empty 0 23)) (.empty 1 24) (.node (.empty 0 32) (.empty 0 33) (.empty 0 34) (.empty 0
  35) (.empty 0 36) (.empty 0 37) (.empty 0 38) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_39))
  (.node (utblOkAt_lift_kissat Kissat.NvCdcl.ok_40) (.empty 0 41) ok_42 (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_43) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_44) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_45) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_46) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_47)) (.empty 1 48) (.node (.empty 0 56) (.empty 0 57) (.empty 0 58) (.empty 0
  59) (.empty 0 60) (.empty 0 61) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_62)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_63))) (.node (.node (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_64) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_65) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_66) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_67) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_68) (.empty 0 69) (.empty 0 70) (.empty 0 71)) (.node (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_72) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_73) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_74) (.empty 0 75) (.empty 0 76) (.empty 0 77) (.empty 0 78) (.empty 0 79))
  (.empty 1 80) (.empty 1 88) (.node (.empty 0 96) (.empty 0 97) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_98) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_99) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_100) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_101) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_102) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_103)) (.node
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_104) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_105)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_106) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_107)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_108) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_109)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_110) (.empty 0 111)) (.node (.empty 0 112) (.empty 0
  113) (.empty 0 114) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_115) (.empty 0 116)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_117) (.empty 0 118) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_119)) (.node (.empty 0 120) (.empty 0 121) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_122) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_123) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_124) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_125) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_126) (.empty 0 127))) (.node (.empty 1 128) (.empty 1 136) (.empty 1 144)
  (.empty 1 152) (.node (.empty 0 160) (.empty 0 161) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_162) (.empty 0 163) (.empty 0 164) (.empty 0 165) (.empty 0 166) (.empty 0
  167)) (.node (.empty 0 168) (.empty 0 169) (.empty 0 170) (.empty 0 171) (.empty 0 172)
  (.empty 0 173) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_174) (.empty 0 175)) (.node (.empty 0
  176) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_177) (.empty 0 178) (.empty 0 179)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_180) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_181)
  (.empty 0 182) (.empty 0 183)) (.empty 1 184)) (.node (.node (.empty 0 192) (.empty 0 193)
  (.empty 0 194) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_195) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_196) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_197) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_198) (.empty 0 199)) (.empty 1 200) (.empty 1 208) (.empty 1 216) (.empty 1
  224) (.empty 1 232) (.empty 1 240) (.empty 1 248)) (.node (.empty 1 256) (.empty 1 264)
  (.empty 1 272) (.node (.empty 0 280) (.empty 0 281) (.empty 0 282) (.empty 0 283) (.empty 0
  284) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_285) ok_286 ok_287) (.node ok_288 ok_289 ok_290
  (.empty 0 291) (.empty 0 292) ok_293 (.empty 0 294) (.empty 0 295)) (.node ok_296 (.empty 0
  297) (.empty 0 298) (.empty 0 299) (.empty 0 300) (.empty 0 301) (.empty 0 302) (.empty 0
  303)) (.empty 1 304) (.empty 1 312)) (.empty 2 320) (.node (.empty 1 384) (.empty 1 392)
  (.empty 1 400) (.empty 1 408) (.node (utblOkAt_lift_kissat Kissat.NvCdcl.ok_416) (.empty 0
  417) (.empty 0 418) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_419) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_420) (.empty 0 421) (.empty 0 422) (.empty 0 423)) (.node (.empty 0 424)
  ok_425 (.empty 0 426) (.empty 0 427) (.empty 0 428) (.empty 0 429) (.empty 0 430) (.empty 0
  431)) (.node (.empty 0 432) (.empty 0 433) (.empty 0 434) (.empty 0 435) (.empty 0 436) ok_437
  ok_438 ok_439) (.node ok_440 ok_441 ok_442 (.empty 0 443) (.empty 0 444) (.empty 0 445)
  (.empty 0 446) (.empty 0 447))) (.node (.empty 1 448) (.empty 1 456) (.empty 1 464) (.empty 1
  472) (.node (.empty 0 480) (.empty 0 481) (.empty 0 482) (.empty 0 483) ok_484 ok_485 ok_486
  ok_487) (.node ok_488 ok_489 ok_490 ok_491 ok_492 ok_493 ok_494 ok_495) (.node ok_496 ok_497
  ok_498 ok_499 ok_500 ok_501 ok_502 ok_503) (.node ok_504 ok_505 ok_506 (.empty 0 507) (.empty
  0 508) (.empty 0 509) (.empty 0 510) ok_511))) (.node (.node (.node ok_512 ok_513 ok_514
  ok_515 (.empty 0 516) (.empty 0 517) ok_518 (.empty 0 519)) (.node ok_520 ok_521 ok_522
  (.empty 0 523) (.empty 0 524) (.empty 0 525) (.empty 0 526) (.empty 0 527)) (.empty 1 528)
  (.empty 1 536) (.empty 1 544) (.empty 1 552) (.empty 1 560) (.empty 1 568)) (.empty 2 576)
  (.empty 2 640) (.empty 2 704) (.empty 2 768) (.empty 2 832) (.empty 2 896) (.empty 2 960))
  (.empty 3 1024) (.empty 3 1536) (.empty 3 2048) (.empty 3 2560) (.empty 3 3072) (.empty 3
  3584))

/-- Zero-hypothesis `UTblCompiles` certificate for `cecTier2UTbl`. -/
theorem cecTier2UTbl_compiles : UTblCompiles cecRawMod 4 cecSigs cecTier2UTbl :=
  utblCompiles_of_okAt cecTier2UTbl_okAt

end

end LeanQbe.T.Examples.Cec.NvTier2
