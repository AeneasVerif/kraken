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
# Certified 114-Fn 8-Way `UTbl` for `cecRawMod` (`Cec.NvTier2.UTbl`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.NvTier2

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples

public section

/-- Depth-4 8-way `UTbl` covering all 114 functions executed by `xor6`. -/
@[expose] def cecTier2UTbl : UTbl :=
(.node (.node (.node (.node (.leaf Kissat.NvCdcl.uf_0) (.leaf Kissat.NvCdcl.uf_1) .empty .empty
  (.leaf Kissat.NvCdcl.uf_4) .empty .empty (.leaf Kissat.NvCdcl.uf_7)) (.node .empty .empty .empty
  .empty .empty .empty (.leaf Kissat.NvCdcl.uf_14) .empty) (.node (.leaf Kissat.NvCdcl.uf_16) (.leaf
  Kissat.NvCdcl.uf_17) (.leaf Kissat.NvCdcl.uf_18) (.leaf Kissat.NvCdcl.uf_19) (.leaf
  Kissat.NvCdcl.uf_20) (.leaf Kissat.NvCdcl.uf_21) (.leaf Kissat.NvCdcl.uf_22) .empty) .empty (.node
  .empty .empty .empty .empty (.leaf Kissat.NvCdcl.uf_36) (.leaf Kissat.NvCdcl.uf_37) .empty (.leaf
  Kissat.NvCdcl.uf_39)) (.node .empty .empty (.leaf Kissat.NvCdcl.uf_42) (.leaf Kissat.NvCdcl.uf_43)
  .empty (.leaf uf_45) (.leaf Kissat.NvCdcl.uf_46) (.leaf Kissat.NvCdcl.uf_47)) (.node (.leaf
  Kissat.NvCdcl.uf_48) (.leaf Kissat.NvCdcl.uf_49) (.leaf Kissat.NvCdcl.uf_50) .empty .empty .empty
  .empty .empty) .empty) (.node (.node .empty (.leaf Kissat.NvCdcl.uf_65) (.leaf
  Kissat.NvCdcl.uf_66) (.leaf Kissat.NvCdcl.uf_67) (.leaf Kissat.NvCdcl.uf_68) (.leaf
  Kissat.NvCdcl.uf_69) (.leaf Kissat.NvCdcl.uf_70) (.leaf Kissat.NvCdcl.uf_71)) (.node (.leaf
  Kissat.NvCdcl.uf_72) .empty .empty .empty .empty (.leaf Kissat.NvCdcl.uf_77) (.leaf
  Kissat.NvCdcl.uf_78) (.leaf Kissat.NvCdcl.uf_79)) .empty .empty (.node .empty .empty .empty .empty
  .empty .empty .empty (.leaf Kissat.NvCdcl.uf_103)) (.node (.leaf Kissat.NvCdcl.uf_104) (.leaf
  Kissat.NvCdcl.uf_105) (.leaf Kissat.NvCdcl.uf_106) (.leaf Kissat.NvCdcl.uf_107) (.leaf
  Kissat.NvCdcl.uf_108) (.leaf Kissat.NvCdcl.uf_109) (.leaf Kissat.NvCdcl.uf_110) (.leaf
  Kissat.NvCdcl.uf_111)) (.node (.leaf Kissat.NvCdcl.uf_112) (.leaf Kissat.NvCdcl.uf_113) (.leaf
  Kissat.NvCdcl.uf_114) (.leaf Kissat.NvCdcl.uf_115) .empty .empty .empty (.leaf
  Kissat.NvCdcl.uf_119)) (.node .empty (.leaf Kissat.NvCdcl.uf_121) .empty (.leaf
  Kissat.NvCdcl.uf_123) .empty .empty (.leaf Kissat.NvCdcl.uf_126) (.leaf Kissat.NvCdcl.uf_127)))
  (.node (.node (.leaf Kissat.NvCdcl.uf_128) (.leaf Kissat.NvCdcl.uf_129) (.leaf
  Kissat.NvCdcl.uf_130) .empty .empty .empty .empty .empty) .empty .empty .empty .empty (.node
  .empty .empty .empty .empty (.leaf Kissat.NvCdcl.uf_172) .empty .empty .empty) .empty (.node
  (.leaf Kissat.NvCdcl.uf_184) .empty .empty (.leaf Kissat.NvCdcl.uf_187) .empty .empty (.leaf
  Kissat.NvCdcl.uf_190) (.leaf Kissat.NvCdcl.uf_191))) (.node .empty (.node .empty .empty .empty
  .empty .empty (.leaf Kissat.NvCdcl.uf_205) (.leaf Kissat.NvCdcl.uf_206) (.leaf
  Kissat.NvCdcl.uf_207)) (.node (.leaf Kissat.NvCdcl.uf_208) .empty .empty .empty .empty .empty
  .empty .empty) .empty .empty .empty .empty .empty) (.node .empty .empty .empty .empty .empty
  .empty (.node (.leaf Kissat.NvCdcl.uf_304) (.leaf uf_305) (.leaf uf_306) (.leaf uf_307) (.leaf
  uf_308) (.leaf uf_309) .empty .empty) (.node (.leaf uf_312) .empty .empty .empty .empty .empty
  (.leaf uf_318) .empty)) .empty .empty (.node (.node .empty (.leaf Kissat.NvCdcl.uf_449) .empty
  .empty (.leaf Kissat.NvCdcl.uf_452) (.leaf Kissat.NvCdcl.uf_453) .empty .empty) (.node .empty
  .empty (.leaf uf_458) .empty .empty .empty .empty .empty) (.node .empty .empty .empty .empty
  .empty .empty (.leaf uf_470) (.leaf uf_471)) (.node (.leaf uf_472) (.leaf uf_473) (.leaf uf_474)
  (.leaf uf_475) .empty .empty .empty .empty) .empty .empty .empty .empty)) (.node (.node (.node
  .empty .empty .empty .empty .empty (.leaf uf_517) (.leaf uf_518) (.leaf uf_519)) (.node (.leaf
  uf_520) (.leaf uf_521) (.leaf uf_522) (.leaf uf_523) (.leaf uf_524) (.leaf uf_525) (.leaf uf_526)
  (.leaf uf_527)) (.node (.leaf uf_528) (.leaf uf_529) (.leaf uf_530) (.leaf uf_531) (.leaf uf_532)
  (.leaf uf_533) (.leaf uf_534) (.leaf uf_535)) (.node (.leaf uf_536) (.leaf uf_537) (.leaf uf_538)
  (.leaf uf_539) .empty .empty .empty .empty) (.node (.leaf uf_544) (.leaf uf_545) (.leaf uf_546)
  (.leaf uf_547) (.leaf uf_548) .empty .empty (.leaf uf_551)) (.node .empty (.leaf uf_553) (.leaf
  uf_554) (.leaf uf_555) .empty .empty .empty .empty) .empty .empty) .empty .empty .empty .empty
  .empty .empty .empty) .empty .empty .empty .empty .empty .empty)

/-- Structural `UTblOkAt` proof assembling all certified leaves. -/
theorem cecTier2UTbl_okAt : UTblOkAt cecRawMod cecSigs 4 0 cecTier2UTbl :=
(.node (.node (.node (.node (utblOkAt_lift_kissat Kissat.NvCdcl.ok_0) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_1) (.empty 0 2) (.empty 0 3) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_4) (.empty 0
  5) (.empty 0 6) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_7)) (.node (.empty 0 8) (.empty 0 9)
  (.empty 0 10) (.empty 0 11) (.empty 0 12) (.empty 0 13) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_14)
  (.empty 0 15)) (.node (utblOkAt_lift_kissat Kissat.NvCdcl.ok_16) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_17) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_18) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_19) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_20) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_21) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_22) (.empty 0 23)) (.empty 1 24)
  (.node (.empty 0 32) (.empty 0 33) (.empty 0 34) (.empty 0 35) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_36) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_37) (.empty 0 38)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_39)) (.node (.empty 0 40) (.empty 0 41)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_42) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_43) (.empty 0
  44) ok_45 (utblOkAt_lift_kissat Kissat.NvCdcl.ok_46) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_47))
  (.node (utblOkAt_lift_kissat Kissat.NvCdcl.ok_48) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_49)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_50) (.empty 0 51) (.empty 0 52) (.empty 0 53) (.empty 0 54)
  (.empty 0 55)) (.empty 1 56)) (.node (.node (.empty 0 64) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_65) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_66) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_67) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_68) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_69) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_70) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_71)) (.node (utblOkAt_lift_kissat Kissat.NvCdcl.ok_72) (.empty 0 73) (.empty 0
  74) (.empty 0 75) (.empty 0 76) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_77) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_78) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_79)) (.empty 1 80) (.empty 1 88)
  (.node (.empty 0 96) (.empty 0 97) (.empty 0 98) (.empty 0 99) (.empty 0 100) (.empty 0 101)
  (.empty 0 102) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_103)) (.node (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_104) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_105) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_106) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_107) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_108) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_109) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_110) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_111)) (.node (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_112) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_113) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_114) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_115) (.empty 0 116) (.empty 0 117)
  (.empty 0 118) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_119)) (.node (.empty 0 120)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_121) (.empty 0 122) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_123) (.empty 0 124) (.empty 0 125) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_126)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_127))) (.node (.node (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_128) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_129) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_130) (.empty 0 131) (.empty 0 132) (.empty 0 133) (.empty 0 134) (.empty 0 135))
  (.empty 1 136) (.empty 1 144) (.empty 1 152) (.empty 1 160) (.node (.empty 0 168) (.empty 0 169)
  (.empty 0 170) (.empty 0 171) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_172) (.empty 0 173) (.empty 0
  174) (.empty 0 175)) (.empty 1 176) (.node (utblOkAt_lift_kissat Kissat.NvCdcl.ok_184) (.empty 0
  185) (.empty 0 186) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_187) (.empty 0 188) (.empty 0 189)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_190) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_191))) (.node
  (.empty 1 192) (.node (.empty 0 200) (.empty 0 201) (.empty 0 202) (.empty 0 203) (.empty 0 204)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_205) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_206)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_207)) (.node (utblOkAt_lift_kissat Kissat.NvCdcl.ok_208)
  (.empty 0 209) (.empty 0 210) (.empty 0 211) (.empty 0 212) (.empty 0 213) (.empty 0 214) (.empty
  0 215)) (.empty 1 216) (.empty 1 224) (.empty 1 232) (.empty 1 240) (.empty 1 248)) (.node (.empty
  1 256) (.empty 1 264) (.empty 1 272) (.empty 1 280) (.empty 1 288) (.empty 1 296) (.node
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_304) ok_305 ok_306 ok_307 ok_308 ok_309 (.empty 0 310)
  (.empty 0 311)) (.node ok_312 (.empty 0 313) (.empty 0 314) (.empty 0 315) (.empty 0 316) (.empty
  0 317) ok_318 (.empty 0 319))) (.empty 2 320) (.empty 2 384) (.node (.node (.empty 0 448)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_449) (.empty 0 450) (.empty 0 451) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_452) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_453) (.empty 0 454) (.empty 0 455))
  (.node (.empty 0 456) (.empty 0 457) ok_458 (.empty 0 459) (.empty 0 460) (.empty 0 461) (.empty 0
  462) (.empty 0 463)) (.node (.empty 0 464) (.empty 0 465) (.empty 0 466) (.empty 0 467) (.empty 0
  468) (.empty 0 469) ok_470 ok_471) (.node ok_472 ok_473 ok_474 ok_475 (.empty 0 476) (.empty 0
  477) (.empty 0 478) (.empty 0 479)) (.empty 1 480) (.empty 1 488) (.empty 1 496) (.empty 1 504)))
  (.node (.node (.node (.empty 0 512) (.empty 0 513) (.empty 0 514) (.empty 0 515) (.empty 0 516)
  ok_517 ok_518 ok_519) (.node ok_520 ok_521 ok_522 ok_523 ok_524 ok_525 ok_526 ok_527) (.node
  ok_528 ok_529 ok_530 ok_531 ok_532 ok_533 ok_534 ok_535) (.node ok_536 ok_537 ok_538 ok_539
  (.empty 0 540) (.empty 0 541) (.empty 0 542) (.empty 0 543)) (.node ok_544 ok_545 ok_546 ok_547
  ok_548 (.empty 0 549) (.empty 0 550) ok_551) (.node (.empty 0 552) ok_553 ok_554 ok_555 (.empty 0
  556) (.empty 0 557) (.empty 0 558) (.empty 0 559)) (.empty 1 560) (.empty 1 568)) (.empty 2 576)
  (.empty 2 640) (.empty 2 704) (.empty 2 768) (.empty 2 832) (.empty 2 896) (.empty 2 960)) (.empty
  3 1024) (.empty 3 1536) (.empty 3 2048) (.empty 3 2560) (.empty 3 3072) (.empty 3 3584))

/-- Zero-hypothesis `UTblCompiles` certificate for `cecTier2UTbl`. -/
theorem cecTier2UTbl_compiles : UTblCompiles cecRawMod 4 cecSigs cecTier2UTbl :=
  utblCompiles_of_okAt cecTier2UTbl_okAt

end

end LeanQbe.T.Examples.Cec.NvTier2
