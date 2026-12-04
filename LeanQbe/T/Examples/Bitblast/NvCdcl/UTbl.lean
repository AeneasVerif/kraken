/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.NvCdcl.Sigs
public import LeanQbe.T.Examples.Kissat.NvCdcl.UTblLeaf1
public import LeanQbe.T.Examples.Kissat.NvCdcl.UTblLeaf2
public import LeanQbe.T.Examples.Kissat.NvCdcl.UTblLeaf3
public import LeanQbe.T.Examples.Kissat.NvCdcl.UTblLeaf4
public import LeanQbe.T.Examples.Kissat.NvCdcl.UTblLeaf5
public import LeanQbe.T.Examples.Kissat.NvCdcl.UTblLeaf6
public import LeanQbe.T.Examples.Bitblast.NvCdcl.UTblLeafK1
public import LeanQbe.T.Examples.Bitblast.NvCdcl.UTblLeafK2
public import LeanQbe.T.Examples.Bitblast.NvCdcl.UTblLeafB1
public import LeanQbe.T.Examples.Bitblast.NvCdcl.UTblLeafB2

/-!
# Certified 181-Fn 8-Way `UTbl` for `kbRawMod` (`Bitblast.NvCdcl.UTbl`)

Reuses 119 certified Kissat leaves from `Kissat.NvCdcl.UTblLeaf1..6` via
`utblOkAt_lift_kissat` and adds 26 Kissat + 36 Bitblast leaves.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples

public section

/-- Depth-3 8-way `UTbl` covering all 181 functions executed by `bv2XorTwice`. -/
@[expose] def bvCdclUTbl : UTbl :=
  (.node (.node (.node (.leaf Kissat.NvCdcl.uf_0) (.leaf Kissat.NvCdcl.uf_1) (.leaf
  Kissat.NvCdcl.uf_2) (.leaf Kissat.NvCdcl.uf_3) (.leaf Kissat.NvCdcl.uf_4) (.leaf
  Kissat.NvCdcl.uf_5) (.leaf uf_6) (.leaf Kissat.NvCdcl.uf_7)) (.node (.leaf Kissat.NvCdcl.uf_8)
  (.leaf Kissat.NvCdcl.uf_9) (.leaf Kissat.NvCdcl.uf_10) (.leaf Kissat.NvCdcl.uf_11) .empty (.leaf
  Kissat.NvCdcl.uf_13) (.leaf Kissat.NvCdcl.uf_14) (.leaf Kissat.NvCdcl.uf_15)) (.node (.leaf
  Kissat.NvCdcl.uf_16) (.leaf Kissat.NvCdcl.uf_17) (.leaf Kissat.NvCdcl.uf_18) (.leaf
  Kissat.NvCdcl.uf_19) (.leaf Kissat.NvCdcl.uf_20) (.leaf Kissat.NvCdcl.uf_21) .empty .empty)
  (.node .empty .empty (.leaf Kissat.NvCdcl.uf_26) (.leaf Kissat.NvCdcl.uf_27) (.leaf
  Kissat.NvCdcl.uf_28) .empty .empty .empty) (.node .empty .empty .empty (.leaf
  Kissat.NvCdcl.uf_35) (.leaf Kissat.NvCdcl.uf_36) (.leaf Kissat.NvCdcl.uf_37) .empty (.leaf
  Kissat.NvCdcl.uf_39)) (.node (.leaf Kissat.NvCdcl.uf_40) (.leaf Kissat.NvCdcl.uf_41) .empty
  (.leaf Kissat.NvCdcl.uf_43) (.leaf Kissat.NvCdcl.uf_44) (.leaf Kissat.NvCdcl.uf_45) (.leaf
  Kissat.NvCdcl.uf_46) (.leaf Kissat.NvCdcl.uf_47)) (.node .empty .empty .empty .empty .empty
  (.leaf uf_53) .empty .empty) (.node .empty .empty .empty .empty .empty .empty (.leaf
  Kissat.NvCdcl.uf_62) (.leaf Kissat.NvCdcl.uf_63))) (.node (.node (.leaf Kissat.NvCdcl.uf_64)
  (.leaf Kissat.NvCdcl.uf_65) (.leaf Kissat.NvCdcl.uf_66) (.leaf Kissat.NvCdcl.uf_67) (.leaf
  Kissat.NvCdcl.uf_68) .empty .empty .empty) (.node (.leaf Kissat.NvCdcl.uf_72) (.leaf
  Kissat.NvCdcl.uf_73) (.leaf Kissat.NvCdcl.uf_74) .empty .empty .empty .empty .empty) (.node
  .empty .empty (.leaf Kissat.NvCdcl.uf_82) (.leaf Kissat.NvCdcl.uf_83) (.leaf uf_84) (.leaf
  Kissat.NvCdcl.uf_85) (.leaf Kissat.NvCdcl.uf_86) (.leaf Kissat.NvCdcl.uf_87)) (.node (.leaf
  Kissat.NvCdcl.uf_88) (.leaf uf_89) .empty .empty .empty .empty .empty (.leaf
  Kissat.NvCdcl.uf_95)) (.node .empty (.leaf Kissat.NvCdcl.uf_97) (.leaf Kissat.NvCdcl.uf_98)
  (.leaf Kissat.NvCdcl.uf_99) (.leaf Kissat.NvCdcl.uf_100) (.leaf Kissat.NvCdcl.uf_101) (.leaf
  Kissat.NvCdcl.uf_102) (.leaf Kissat.NvCdcl.uf_103)) (.node (.leaf Kissat.NvCdcl.uf_104) (.leaf
  Kissat.NvCdcl.uf_105) (.leaf Kissat.NvCdcl.uf_106) (.leaf Kissat.NvCdcl.uf_107) (.leaf
  Kissat.NvCdcl.uf_108) (.leaf Kissat.NvCdcl.uf_109) (.leaf Kissat.NvCdcl.uf_110) .empty) (.node
  .empty (.leaf Kissat.NvCdcl.uf_113) .empty (.leaf Kissat.NvCdcl.uf_115) .empty (.leaf
  Kissat.NvCdcl.uf_117) .empty (.leaf Kissat.NvCdcl.uf_119)) (.node (.leaf Kissat.NvCdcl.uf_120)
  .empty (.leaf Kissat.NvCdcl.uf_122) (.leaf Kissat.NvCdcl.uf_123) (.leaf Kissat.NvCdcl.uf_124)
  (.leaf Kissat.NvCdcl.uf_125) (.leaf Kissat.NvCdcl.uf_126) (.leaf Kissat.NvCdcl.uf_127))) (.node
  (.node (.leaf Kissat.NvCdcl.uf_128) (.leaf Kissat.NvCdcl.uf_129) .empty (.leaf
  Kissat.NvCdcl.uf_131) (.leaf Kissat.NvCdcl.uf_132) (.leaf Kissat.NvCdcl.uf_133) .empty .empty)
  (.node .empty .empty (.leaf Kissat.NvCdcl.uf_138) .empty (.leaf Kissat.NvCdcl.uf_140) .empty
  (.leaf Kissat.NvCdcl.uf_142) (.leaf uf_143)) (.node (.leaf uf_144) (.leaf uf_145) (.leaf uf_146)
  .empty .empty .empty .empty .empty) (.node .empty .empty (.leaf uf_154) .empty .empty .empty
  .empty .empty) (.node .empty (.leaf Kissat.NvCdcl.uf_161) (.leaf Kissat.NvCdcl.uf_162) .empty
  .empty .empty (.leaf Kissat.NvCdcl.uf_166) (.leaf uf_167)) (.node (.leaf uf_168) .empty .empty
  (.leaf uf_171) (.leaf uf_172) (.leaf Kissat.NvCdcl.uf_173) (.leaf Kissat.NvCdcl.uf_174) (.leaf
  uf_175)) (.node (.leaf uf_176) (.leaf Kissat.NvCdcl.uf_177) .empty (.leaf uf_179) (.leaf
  Kissat.NvCdcl.uf_180) (.leaf Kissat.NvCdcl.uf_181) (.leaf Kissat.NvCdcl.uf_182) (.leaf
  Kissat.NvCdcl.uf_183)) (.node (.leaf Kissat.NvCdcl.uf_184) (.leaf Kissat.NvCdcl.uf_185) (.leaf
  Kissat.NvCdcl.uf_186) (.leaf Kissat.NvCdcl.uf_187) .empty .empty .empty .empty)) (.node (.node
  .empty .empty .empty (.leaf Kissat.NvCdcl.uf_195) (.leaf Kissat.NvCdcl.uf_196) (.leaf
  Kissat.NvCdcl.uf_197) (.leaf Kissat.NvCdcl.uf_198) .empty) .empty .empty .empty (.node .empty
  .empty .empty (.leaf uf_227) (.leaf uf_228) (.leaf uf_229) (.leaf uf_230) .empty) (.node (.leaf
  uf_232) (.leaf uf_233) .empty .empty .empty (.leaf uf_237) (.leaf uf_238) (.leaf uf_239)) (.node
  .empty .empty (.leaf uf_242) .empty (.leaf Kissat.NvCdcl.uf_244) (.leaf Kissat.NvCdcl.uf_245)
  (.leaf Kissat.NvCdcl.uf_246) .empty) .empty) (.node .empty .empty .empty (.node .empty .empty
  .empty .empty (.leaf Kissat.NvCdcl.uf_284) (.leaf Kissat.NvCdcl.uf_285) .empty .empty) .empty
  .empty .empty (.node .empty .empty .empty .empty .empty .empty (.leaf Kissat.NvCdcl.uf_318)
  .empty)) (.node (.node (.leaf Kissat.NvCdcl.uf_320) (.leaf Kissat.NvCdcl.uf_321) .empty .empty
  .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty (.node .empty .empty
  .empty .empty .empty .empty .empty (.leaf Kissat.NvCdcl.uf_383))) (.node .empty (.node .empty
  .empty .empty .empty (.leaf Kissat.NvCdcl.uf_396) (.leaf Kissat.NvCdcl.uf_397) .empty .empty)
  (.node .empty (.leaf Kissat.NvCdcl.uf_401) (.leaf Kissat.NvCdcl.uf_402) .empty .empty .empty
  .empty .empty) .empty (.node (.leaf Kissat.NvCdcl.uf_416) .empty (.leaf Kissat.NvCdcl.uf_418)
  (.leaf Kissat.NvCdcl.uf_419) (.leaf Kissat.NvCdcl.uf_420) (.leaf uf_421) (.leaf uf_422) (.leaf
  uf_423)) (.node (.leaf uf_424) (.leaf uf_425) (.leaf uf_426) (.leaf uf_427) (.leaf uf_428)
  (.leaf uf_429) (.leaf uf_430) (.leaf uf_431)) (.node (.leaf uf_432) (.leaf uf_433) (.leaf
  uf_434) (.leaf uf_435) (.leaf uf_436) (.leaf uf_437) (.leaf uf_438) (.leaf uf_439)) (.node
  (.leaf uf_440) (.leaf uf_441) (.leaf uf_442) (.leaf uf_443) (.leaf uf_444) .empty .empty
  .empty)) (.node (.node (.leaf uf_448) .empty .empty (.leaf uf_451) .empty .empty (.leaf uf_454)
  .empty) (.node .empty (.leaf uf_457) .empty .empty .empty .empty .empty (.leaf uf_463)) (.node
  (.leaf uf_464) .empty .empty .empty .empty .empty .empty .empty) (.node .empty .empty .empty
  .empty .empty .empty (.leaf uf_478) (.leaf uf_479)) (.node .empty (.leaf uf_481) (.leaf uf_482)
  (.leaf uf_483) (.leaf uf_484) .empty .empty .empty) .empty .empty .empty))

/-- Structural `UTblOkAt` proof assembling all certified leaves. -/
theorem bvCdclUTbl_okAt : UTblOkAt kbRawMod kbSigs 3 0 bvCdclUTbl :=
  (.node (.node (.node (utblOkAt_lift_kissat Kissat.NvCdcl.ok_0) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_1) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_2) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_3) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_4) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_5) ok_6 (utblOkAt_lift_kissat Kissat.NvCdcl.ok_7)) (.node (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_8) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_9) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_10) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_11) (.empty 0 12)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_13) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_14)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_15)) (.node (utblOkAt_lift_kissat Kissat.NvCdcl.ok_16)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_17) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_18)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_19) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_20)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_21) (.empty 0 22) (.empty 0 23)) (.node (.empty 0 24)
  (.empty 0 25) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_26) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_27) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_28) (.empty 0 29) (.empty 0 30)
  (.empty 0 31)) (.node (.empty 0 32) (.empty 0 33) (.empty 0 34) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_35) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_36) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_37) (.empty 0 38) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_39)) (.node
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_40) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_41) (.empty 0
  42) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_43) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_44)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_45) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_46)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_47)) (.node (.empty 0 48) (.empty 0 49) (.empty 0 50)
  (.empty 0 51) (.empty 0 52) ok_53 (.empty 0 54) (.empty 0 55)) (.node (.empty 0 56) (.empty 0
  57) (.empty 0 58) (.empty 0 59) (.empty 0 60) (.empty 0 61) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_62) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_63))) (.node (.node
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_64) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_65)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_66) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_67)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_68) (.empty 0 69) (.empty 0 70) (.empty 0 71)) (.node
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_72) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_73)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_74) (.empty 0 75) (.empty 0 76) (.empty 0 77) (.empty 0
  78) (.empty 0 79)) (.node (.empty 0 80) (.empty 0 81) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_82)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_83) ok_84 (utblOkAt_lift_kissat Kissat.NvCdcl.ok_85)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_86) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_87)) (.node
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_88) ok_89 (.empty 0 90) (.empty 0 91) (.empty 0 92)
  (.empty 0 93) (.empty 0 94) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_95)) (.node (.empty 0 96)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_97) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_98)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_99) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_100)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_101) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_102)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_103)) (.node (utblOkAt_lift_kissat Kissat.NvCdcl.ok_104)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_105) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_106)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_107) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_108)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_109) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_110) (.empty
  0 111)) (.node (.empty 0 112) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_113) (.empty 0 114)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_115) (.empty 0 116) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_117) (.empty 0 118) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_119)) (.node
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_120) (.empty 0 121) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_122) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_123) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_124) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_125) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_126) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_127))) (.node (.node
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_128) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_129) (.empty
  0 130) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_131) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_132)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_133) (.empty 0 134) (.empty 0 135)) (.node (.empty 0 136)
  (.empty 0 137) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_138) (.empty 0 139) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_140) (.empty 0 141) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_142) ok_143) (.node
  ok_144 ok_145 ok_146 (.empty 0 147) (.empty 0 148) (.empty 0 149) (.empty 0 150) (.empty 0 151))
  (.node (.empty 0 152) (.empty 0 153) ok_154 (.empty 0 155) (.empty 0 156) (.empty 0 157) (.empty
  0 158) (.empty 0 159)) (.node (.empty 0 160) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_161)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_162) (.empty 0 163) (.empty 0 164) (.empty 0 165)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_166) ok_167) (.node ok_168 (.empty 0 169) (.empty 0 170)
  ok_171 ok_172 (utblOkAt_lift_kissat Kissat.NvCdcl.ok_173) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_174) ok_175) (.node ok_176 (utblOkAt_lift_kissat Kissat.NvCdcl.ok_177) (.empty
  0 178) ok_179 (utblOkAt_lift_kissat Kissat.NvCdcl.ok_180) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_181) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_182) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_183)) (.node (utblOkAt_lift_kissat Kissat.NvCdcl.ok_184) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_185) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_186) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_187) (.empty 0 188) (.empty 0 189) (.empty 0 190) (.empty 0 191))) (.node
  (.node (.empty 0 192) (.empty 0 193) (.empty 0 194) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_195)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_196) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_197)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_198) (.empty 0 199)) (.empty 1 200) (.empty 1 208)
  (.empty 1 216) (.node (.empty 0 224) (.empty 0 225) (.empty 0 226) ok_227 ok_228 ok_229 ok_230
  (.empty 0 231)) (.node ok_232 ok_233 (.empty 0 234) (.empty 0 235) (.empty 0 236) ok_237 ok_238
  ok_239) (.node (.empty 0 240) (.empty 0 241) ok_242 (.empty 0 243) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_244) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_245) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_246) (.empty 0 247)) (.empty 1 248)) (.node (.empty 1 256) (.empty 1 264)
  (.empty 1 272) (.node (.empty 0 280) (.empty 0 281) (.empty 0 282) (.empty 0 283)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_284) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_285) (.empty
  0 286) (.empty 0 287)) (.empty 1 288) (.empty 1 296) (.empty 1 304) (.node (.empty 0 312)
  (.empty 0 313) (.empty 0 314) (.empty 0 315) (.empty 0 316) (.empty 0 317) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_318) (.empty 0 319))) (.node (.node (utblOkAt_lift_kissat Kissat.NvCdcl.ok_320)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_321) (.empty 0 322) (.empty 0 323) (.empty 0 324) (.empty
  0 325) (.empty 0 326) (.empty 0 327)) (.empty 1 328) (.empty 1 336) (.empty 1 344) (.empty 1
  352) (.empty 1 360) (.empty 1 368) (.node (.empty 0 376) (.empty 0 377) (.empty 0 378) (.empty 0
  379) (.empty 0 380) (.empty 0 381) (.empty 0 382) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_383)))
  (.node (.empty 1 384) (.node (.empty 0 392) (.empty 0 393) (.empty 0 394) (.empty 0 395)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_396) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_397) (.empty
  0 398) (.empty 0 399)) (.node (.empty 0 400) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_401)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_402) (.empty 0 403) (.empty 0 404) (.empty 0 405) (.empty
  0 406) (.empty 0 407)) (.empty 1 408) (.node (utblOkAt_lift_kissat Kissat.NvCdcl.ok_416) (.empty
  0 417) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_418) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_419)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_420) ok_421 ok_422 ok_423) (.node ok_424 ok_425 ok_426
  ok_427 ok_428 ok_429 ok_430 ok_431) (.node ok_432 ok_433 ok_434 ok_435 ok_436 ok_437 ok_438
  ok_439) (.node ok_440 ok_441 ok_442 ok_443 ok_444 (.empty 0 445) (.empty 0 446) (.empty 0 447)))
  (.node (.node ok_448 (.empty 0 449) (.empty 0 450) ok_451 (.empty 0 452) (.empty 0 453) ok_454
  (.empty 0 455)) (.node (.empty 0 456) ok_457 (.empty 0 458) (.empty 0 459) (.empty 0 460)
  (.empty 0 461) (.empty 0 462) ok_463) (.node ok_464 (.empty 0 465) (.empty 0 466) (.empty 0 467)
  (.empty 0 468) (.empty 0 469) (.empty 0 470) (.empty 0 471)) (.node (.empty 0 472) (.empty 0
  473) (.empty 0 474) (.empty 0 475) (.empty 0 476) (.empty 0 477) ok_478 ok_479) (.node (.empty 0
  480) ok_481 ok_482 ok_483 ok_484 (.empty 0 485) (.empty 0 486) (.empty 0 487)) (.empty 1 488)
  (.empty 1 496) (.empty 1 504)))

/-- Zero-hypothesis `UTblCompiles` certificate for `bvCdclUTbl`. -/
theorem bvCdclUTbl_compiles : UTblCompiles kbRawMod 3 kbSigs bvCdclUTbl :=
  utblCompiles_of_okAt bvCdclUTbl_okAt

end

end LeanQbe.T.Examples.Bitblast.NvCdcl
