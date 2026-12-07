/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.NvTier2.Sigs
public import LeanQbe.T.Examples.Cec.NvTier2.UTblLeafKB
public import LeanQbe.T.Examples.Cec.NvTier2.UTblLeafC1
public import LeanQbe.T.Examples.Cec.NvTier2.UTblLeafC2

/-!
# Certified 113-Fn 8-Way `UTbl` for `cecRawMod` (`Cec.NvTier2.UTbl`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.NvTier2

open LeanQbe.T
open LeanQbe.T.NvKit

public section

/-- Depth-4 8-way `UTbl` covering all 113 functions executed by `xor6`. -/
@[expose] def cecTier2UTbl : UTbl :=
  (.node (.node (.node (.node (.leaf uf_0) (.leaf uf_1) .empty .empty (.leaf uf_4) .empty .empty
  (.leaf uf_7)) (.node .empty .empty .empty .empty .empty .empty (.leaf uf_14) .empty) (.node
  (.leaf uf_16) (.leaf uf_17) (.leaf uf_18) (.leaf uf_19) (.leaf uf_20) (.leaf uf_21) (.leaf
  uf_22) .empty) .empty (.node .empty .empty .empty .empty (.leaf uf_36) (.leaf uf_37) .empty
  (.leaf uf_39)) (.node .empty .empty (.leaf uf_42) (.leaf uf_43) .empty (.leaf uf_45) (.leaf
  uf_46) (.leaf uf_47)) (.node (.leaf uf_48) (.leaf uf_49) (.leaf uf_50) .empty .empty .empty
  .empty .empty) .empty) (.node (.node .empty (.leaf uf_65) (.leaf uf_66) (.leaf uf_67) (.leaf
  uf_68) (.leaf uf_69) (.leaf uf_70) .empty) (.node (.leaf uf_72) .empty .empty .empty .empty
  (.leaf uf_77) (.leaf uf_78) (.leaf uf_79)) .empty .empty (.node .empty .empty .empty .empty
  .empty .empty .empty (.leaf uf_103)) (.node (.leaf uf_104) (.leaf uf_105) (.leaf uf_106) (.leaf
  uf_107) (.leaf uf_108) (.leaf uf_109) (.leaf uf_110) (.leaf uf_111)) (.node (.leaf uf_112)
  (.leaf uf_113) (.leaf uf_114) (.leaf uf_115) .empty .empty .empty (.leaf uf_119)) (.node .empty
  (.leaf uf_121) .empty (.leaf uf_123) .empty .empty (.leaf uf_126) (.leaf uf_127))) (.node (.node
  (.leaf uf_128) (.leaf uf_129) (.leaf uf_130) .empty .empty .empty .empty .empty) .empty .empty
  .empty .empty (.node .empty .empty (.leaf uf_170) .empty .empty .empty .empty .empty) (.node
  .empty .empty .empty .empty .empty .empty (.leaf uf_182) .empty) (.node .empty (.leaf uf_185)
  .empty .empty (.leaf uf_188) (.leaf uf_189) .empty .empty)) (.node .empty (.node .empty .empty
  .empty (.leaf uf_203) (.leaf uf_204) (.leaf uf_205) (.leaf uf_206) .empty) .empty .empty .empty
  .empty .empty .empty) (.node .empty .empty .empty .empty .empty (.node .empty (.leaf uf_297)
  (.leaf uf_298) (.leaf uf_299) (.leaf uf_300) (.leaf uf_301) (.leaf uf_302) .empty) (.node .empty
  (.leaf uf_305) .empty .empty .empty .empty .empty (.leaf uf_311)) .empty) .empty (.node .empty
  .empty .empty (.node .empty .empty .empty .empty .empty (.leaf uf_413) .empty .empty) (.node
  (.leaf uf_416) (.leaf uf_417) .empty .empty .empty .empty (.leaf uf_422) .empty) .empty (.node
  .empty .empty (.leaf uf_434) (.leaf uf_435) (.leaf uf_436) (.leaf uf_437) (.leaf uf_438) (.leaf
  uf_439)) .empty) (.node .empty .empty .empty .empty (.node .empty (.leaf uf_481) (.leaf uf_482)
  (.leaf uf_483) (.leaf uf_484) (.leaf uf_485) (.leaf uf_486) (.leaf uf_487)) (.node (.leaf
  uf_488) (.leaf uf_489) (.leaf uf_490) (.leaf uf_491) (.leaf uf_492) (.leaf uf_493) (.leaf
  uf_494) (.leaf uf_495)) (.node (.leaf uf_496) (.leaf uf_497) (.leaf uf_498) (.leaf uf_499)
  (.leaf uf_500) (.leaf uf_501) (.leaf uf_502) (.leaf uf_503)) (.node .empty .empty .empty .empty
  (.leaf uf_508) (.leaf uf_509) (.leaf uf_510) (.leaf uf_511)))) (.node (.node (.node (.leaf
  uf_512) .empty .empty (.leaf uf_515) .empty (.leaf uf_517) (.leaf uf_518) (.leaf uf_519)) .empty
  .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty .empty)
  .empty .empty .empty .empty .empty .empty)

/-- Structural `UTblOkAt` proof assembling all certified leaves. -/
theorem cecTier2UTbl_okAt : UTblOkAt cecRawMod cecSigs 4 0 cecTier2UTbl :=
  (.node (.node (.node (.node ok_0 ok_1 (.empty 0 2) (.empty 0 3) ok_4 (.empty 0 5) (.empty 0 6)
  ok_7) (.node (.empty 0 8) (.empty 0 9) (.empty 0 10) (.empty 0 11) (.empty 0 12) (.empty 0 13)
  ok_14 (.empty 0 15)) (.node ok_16 ok_17 ok_18 ok_19 ok_20 ok_21 ok_22 (.empty 0 23)) (.empty 1
  24) (.node (.empty 0 32) (.empty 0 33) (.empty 0 34) (.empty 0 35) ok_36 ok_37 (.empty 0 38)
  ok_39) (.node (.empty 0 40) (.empty 0 41) ok_42 ok_43 (.empty 0 44) ok_45 ok_46 ok_47) (.node
  ok_48 ok_49 ok_50 (.empty 0 51) (.empty 0 52) (.empty 0 53) (.empty 0 54) (.empty 0 55)) (.empty
  1 56)) (.node (.node (.empty 0 64) ok_65 ok_66 ok_67 ok_68 ok_69 ok_70 (.empty 0 71)) (.node
  ok_72 (.empty 0 73) (.empty 0 74) (.empty 0 75) (.empty 0 76) ok_77 ok_78 ok_79) (.empty 1 80)
  (.empty 1 88) (.node (.empty 0 96) (.empty 0 97) (.empty 0 98) (.empty 0 99) (.empty 0 100)
  (.empty 0 101) (.empty 0 102) ok_103) (.node ok_104 ok_105 ok_106 ok_107 ok_108 ok_109 ok_110
  ok_111) (.node ok_112 ok_113 ok_114 ok_115 (.empty 0 116) (.empty 0 117) (.empty 0 118) ok_119)
  (.node (.empty 0 120) ok_121 (.empty 0 122) ok_123 (.empty 0 124) (.empty 0 125) ok_126 ok_127))
  (.node (.node ok_128 ok_129 ok_130 (.empty 0 131) (.empty 0 132) (.empty 0 133) (.empty 0 134)
  (.empty 0 135)) (.empty 1 136) (.empty 1 144) (.empty 1 152) (.empty 1 160) (.node (.empty 0
  168) (.empty 0 169) ok_170 (.empty 0 171) (.empty 0 172) (.empty 0 173) (.empty 0 174) (.empty 0
  175)) (.node (.empty 0 176) (.empty 0 177) (.empty 0 178) (.empty 0 179) (.empty 0 180) (.empty
  0 181) ok_182 (.empty 0 183)) (.node (.empty 0 184) ok_185 (.empty 0 186) (.empty 0 187) ok_188
  ok_189 (.empty 0 190) (.empty 0 191))) (.node (.empty 1 192) (.node (.empty 0 200) (.empty 0
  201) (.empty 0 202) ok_203 ok_204 ok_205 ok_206 (.empty 0 207)) (.empty 1 208) (.empty 1 216)
  (.empty 1 224) (.empty 1 232) (.empty 1 240) (.empty 1 248)) (.node (.empty 1 256) (.empty 1
  264) (.empty 1 272) (.empty 1 280) (.empty 1 288) (.node (.empty 0 296) ok_297 ok_298 ok_299
  ok_300 ok_301 ok_302 (.empty 0 303)) (.node (.empty 0 304) ok_305 (.empty 0 306) (.empty 0 307)
  (.empty 0 308) (.empty 0 309) (.empty 0 310) ok_311) (.empty 1 312)) (.empty 2 320) (.node
  (.empty 1 384) (.empty 1 392) (.empty 1 400) (.node (.empty 0 408) (.empty 0 409) (.empty 0 410)
  (.empty 0 411) (.empty 0 412) ok_413 (.empty 0 414) (.empty 0 415)) (.node ok_416 ok_417 (.empty
  0 418) (.empty 0 419) (.empty 0 420) (.empty 0 421) ok_422 (.empty 0 423)) (.empty 1 424) (.node
  (.empty 0 432) (.empty 0 433) ok_434 ok_435 ok_436 ok_437 ok_438 ok_439) (.empty 1 440)) (.node
  (.empty 1 448) (.empty 1 456) (.empty 1 464) (.empty 1 472) (.node (.empty 0 480) ok_481 ok_482
  ok_483 ok_484 ok_485 ok_486 ok_487) (.node ok_488 ok_489 ok_490 ok_491 ok_492 ok_493 ok_494
  ok_495) (.node ok_496 ok_497 ok_498 ok_499 ok_500 ok_501 ok_502 ok_503) (.node (.empty 0 504)
  (.empty 0 505) (.empty 0 506) (.empty 0 507) ok_508 ok_509 ok_510 ok_511))) (.node (.node (.node
  ok_512 (.empty 0 513) (.empty 0 514) ok_515 (.empty 0 516) ok_517 ok_518 ok_519) (.empty 1 520)
  (.empty 1 528) (.empty 1 536) (.empty 1 544) (.empty 1 552) (.empty 1 560) (.empty 1 568))
  (.empty 2 576) (.empty 2 640) (.empty 2 704) (.empty 2 768) (.empty 2 832) (.empty 2 896)
  (.empty 2 960)) (.empty 3 1024) (.empty 3 1536) (.empty 3 2048) (.empty 3 2560) (.empty 3 3072)
  (.empty 3 3584))

/-- Zero-hypothesis `UTblCompiles` certificate for `cecTier2UTbl`. -/
theorem cecTier2UTbl_compiles : UTblCompiles cecRawMod 4 cecSigs cecTier2UTbl :=
  utblCompiles_of_okAt cecTier2UTbl_okAt

end

end LeanQbe.T.Examples.Cec.NvTier2
