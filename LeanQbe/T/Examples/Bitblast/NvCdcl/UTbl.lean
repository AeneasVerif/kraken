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
# Certified 184-Fn 8-Way `UTbl` for `kbRawMod` (`Bitblast.NvCdcl.UTbl`)

Reuses 124 certified Kissat leaves from `Kissat.NvCdcl.UTblLeaf1..6` via
`utblOkAt_lift_kissat` and adds 24 Kissat + 36 Bitblast leaves.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples

public section

/-- Depth-3 8-way `UTbl` covering all 184 functions executed by `bv2XorTwice`. -/
@[expose] noncomputable def bvCdclUTbl : UTbl :=
  (.node (.node (.node (.leaf Kissat.NvCdcl.uf_0) (.leaf Kissat.NvCdcl.uf_1) (.leaf
  Kissat.NvCdcl.uf_2) (.leaf Kissat.NvCdcl.uf_3) (.leaf Kissat.NvCdcl.uf_4) (.leaf
  Kissat.NvCdcl.uf_5) (.leaf uf_6) (.leaf Kissat.NvCdcl.uf_7)) (.node (.leaf Kissat.NvCdcl.uf_8)
  (.leaf Kissat.NvCdcl.uf_9) (.leaf Kissat.NvCdcl.uf_10) .empty (.leaf Kissat.NvCdcl.uf_12) .empty
  (.leaf Kissat.NvCdcl.uf_14) (.leaf Kissat.NvCdcl.uf_15)) (.node (.leaf Kissat.NvCdcl.uf_16)
  (.leaf Kissat.NvCdcl.uf_17) (.leaf Kissat.NvCdcl.uf_18) (.leaf Kissat.NvCdcl.uf_19) (.leaf
  Kissat.NvCdcl.uf_20) (.leaf Kissat.NvCdcl.uf_21) (.leaf Kissat.NvCdcl.uf_22) .empty) (.node
  .empty .empty .empty (.leaf Kissat.NvCdcl.uf_27) (.leaf Kissat.NvCdcl.uf_28) (.leaf
  Kissat.NvCdcl.uf_29) .empty .empty) (.node .empty .empty .empty .empty (.leaf
  Kissat.NvCdcl.uf_36) (.leaf Kissat.NvCdcl.uf_37) .empty (.leaf Kissat.NvCdcl.uf_39)) (.node
  (.leaf Kissat.NvCdcl.uf_40) .empty (.leaf Kissat.NvCdcl.uf_42) (.leaf Kissat.NvCdcl.uf_43) (.leaf
  Kissat.NvCdcl.uf_44) .empty (.leaf Kissat.NvCdcl.uf_46) (.leaf Kissat.NvCdcl.uf_47)) (.node
  (.leaf Kissat.NvCdcl.uf_48) (.leaf Kissat.NvCdcl.uf_49) (.leaf Kissat.NvCdcl.uf_50) .empty .empty
  .empty .empty .empty) (.node .empty .empty .empty .empty (.leaf Kissat.NvCdcl.uf_60) .empty
  .empty .empty)) (.node (.node .empty (.leaf Kissat.NvCdcl.uf_65) (.leaf Kissat.NvCdcl.uf_66)
  (.leaf Kissat.NvCdcl.uf_67) (.leaf Kissat.NvCdcl.uf_68) (.leaf Kissat.NvCdcl.uf_69) (.leaf
  Kissat.NvCdcl.uf_70) (.leaf Kissat.NvCdcl.uf_71)) (.node (.leaf Kissat.NvCdcl.uf_72) .empty
  .empty .empty .empty (.leaf Kissat.NvCdcl.uf_77) (.leaf Kissat.NvCdcl.uf_78) (.leaf
  Kissat.NvCdcl.uf_79)) (.node .empty .empty .empty .empty .empty .empty .empty (.leaf
  Kissat.NvCdcl.uf_87)) (.node (.leaf Kissat.NvCdcl.uf_88) (.leaf uf_89) (.leaf
  Kissat.NvCdcl.uf_90) (.leaf Kissat.NvCdcl.uf_91) (.leaf Kissat.NvCdcl.uf_92) (.leaf
  Kissat.NvCdcl.uf_93) (.leaf uf_94) .empty) (.node .empty .empty .empty .empty (.leaf
  Kissat.NvCdcl.uf_100) .empty (.leaf Kissat.NvCdcl.uf_102) (.leaf Kissat.NvCdcl.uf_103)) (.node
  (.leaf Kissat.NvCdcl.uf_104) (.leaf Kissat.NvCdcl.uf_105) (.leaf Kissat.NvCdcl.uf_106) (.leaf
  Kissat.NvCdcl.uf_107) (.leaf Kissat.NvCdcl.uf_108) (.leaf Kissat.NvCdcl.uf_109) (.leaf
  Kissat.NvCdcl.uf_110) (.leaf Kissat.NvCdcl.uf_111)) (.node (.leaf Kissat.NvCdcl.uf_112) (.leaf
  Kissat.NvCdcl.uf_113) (.leaf Kissat.NvCdcl.uf_114) (.leaf Kissat.NvCdcl.uf_115) .empty (.leaf
  Kissat.NvCdcl.uf_117) .empty (.leaf Kissat.NvCdcl.uf_119)) (.node .empty (.leaf
  Kissat.NvCdcl.uf_121) .empty (.leaf Kissat.NvCdcl.uf_123) (.leaf Kissat.NvCdcl.uf_124) .empty
  (.leaf Kissat.NvCdcl.uf_126) (.leaf Kissat.NvCdcl.uf_127))) (.node (.node (.leaf
  Kissat.NvCdcl.uf_128) (.leaf Kissat.NvCdcl.uf_129) (.leaf Kissat.NvCdcl.uf_130) .empty (.leaf
  uf_132) (.leaf uf_133) .empty (.leaf Kissat.NvCdcl.uf_135)) (.node (.leaf Kissat.NvCdcl.uf_136)
  (.leaf Kissat.NvCdcl.uf_137) .empty (.leaf Kissat.NvCdcl.uf_139) (.leaf Kissat.NvCdcl.uf_140)
  (.leaf uf_141) .empty .empty) (.node .empty .empty (.leaf uf_146) .empty .empty (.leaf uf_149)
  .empty .empty) (.node .empty (.leaf uf_153) (.leaf uf_154) (.leaf uf_155) .empty .empty .empty
  .empty) (.node .empty .empty (.leaf uf_162) .empty .empty .empty .empty .empty) (.node .empty
  (.leaf Kissat.NvCdcl.uf_169) (.leaf Kissat.NvCdcl.uf_170) .empty .empty .empty (.leaf
  Kissat.NvCdcl.uf_174) (.leaf uf_175)) (.node (.leaf uf_176) .empty .empty (.leaf uf_179) (.leaf
  uf_180) (.leaf Kissat.NvCdcl.uf_181) (.leaf Kissat.NvCdcl.uf_182) (.leaf uf_183)) (.node (.leaf
  uf_184) (.leaf Kissat.NvCdcl.uf_185) .empty (.leaf uf_187) (.leaf Kissat.NvCdcl.uf_188) (.leaf
  Kissat.NvCdcl.uf_189) (.leaf Kissat.NvCdcl.uf_190) (.leaf Kissat.NvCdcl.uf_191))) (.node (.node
  (.leaf Kissat.NvCdcl.uf_192) (.leaf Kissat.NvCdcl.uf_193) (.leaf Kissat.NvCdcl.uf_194) (.leaf
  Kissat.NvCdcl.uf_195) .empty .empty .empty .empty) (.node .empty .empty .empty (.leaf
  Kissat.NvCdcl.uf_203) (.leaf Kissat.NvCdcl.uf_204) (.leaf Kissat.NvCdcl.uf_205) (.leaf
  Kissat.NvCdcl.uf_206) .empty) .empty .empty (.node .empty .empty .empty .empty .empty (.leaf
  uf_229) (.leaf uf_230) (.leaf uf_231)) (.node (.leaf uf_232) .empty (.leaf uf_234) (.leaf
  Kissat.NvCdcl.uf_235) .empty .empty .empty .empty) (.node .empty (.leaf Kissat.NvCdcl.uf_241)
  (.leaf Kissat.NvCdcl.uf_242) (.leaf Kissat.NvCdcl.uf_243) (.leaf Kissat.NvCdcl.uf_244) (.leaf
  Kissat.NvCdcl.uf_245) (.leaf Kissat.NvCdcl.uf_246) .empty) (.node (.leaf Kissat.NvCdcl.uf_248)
  (.leaf Kissat.NvCdcl.uf_249) (.leaf Kissat.NvCdcl.uf_250) (.leaf Kissat.NvCdcl.uf_251) (.leaf
  Kissat.NvCdcl.uf_252) .empty .empty .empty)) (.node .empty .empty .empty .empty .empty (.node
  (.leaf Kissat.NvCdcl.uf_296) (.leaf Kissat.NvCdcl.uf_297) .empty .empty .empty .empty .empty
  .empty) .empty .empty) (.node .empty (.node .empty .empty .empty (.leaf Kissat.NvCdcl.uf_331)
  .empty .empty .empty .empty) .empty .empty .empty .empty .empty (.node .empty .empty .empty
  .empty (.leaf Kissat.NvCdcl.uf_380) .empty .empty .empty)) (.node .empty (.node .empty (.leaf
  Kissat.NvCdcl.uf_393) .empty .empty .empty (.leaf Kissat.NvCdcl.uf_397) (.leaf
  Kissat.NvCdcl.uf_398) .empty) .empty (.node .empty .empty .empty .empty .empty (.leaf
  Kissat.NvCdcl.uf_413) .empty (.leaf Kissat.NvCdcl.uf_415)) (.node (.leaf Kissat.NvCdcl.uf_416)
  (.leaf Kissat.NvCdcl.uf_417) (.leaf uf_418) (.leaf uf_419) (.leaf uf_420) (.leaf uf_421) (.leaf
  uf_422) (.leaf uf_423)) (.node (.leaf uf_424) (.leaf uf_425) (.leaf uf_426) (.leaf uf_427) (.leaf
  uf_428) (.leaf uf_429) (.leaf uf_430) (.leaf uf_431)) (.node (.leaf uf_432) (.leaf uf_433) (.leaf
  uf_434) (.leaf uf_435) (.leaf uf_436) (.leaf uf_437) (.leaf uf_438) (.leaf uf_439)) (.node (.leaf
  uf_440) (.leaf uf_441) .empty .empty .empty (.leaf uf_445) .empty .empty)) (.node (.node (.leaf
  uf_448) .empty .empty (.leaf uf_451) .empty .empty (.leaf uf_454) .empty) (.node .empty .empty
  .empty .empty (.leaf uf_460) (.leaf uf_461) .empty .empty) .empty (.node .empty .empty .empty
  (.leaf uf_475) (.leaf uf_476) .empty (.leaf uf_478) (.leaf uf_479)) (.node (.leaf uf_480) (.leaf
  uf_481) .empty .empty .empty .empty .empty .empty) .empty .empty .empty))

/-- Structural `UTblOkAt` proof assembling all certified leaves. -/
theorem bvCdclUTbl_okAt : UTblOkAt kbRawMod kbSigs 3 0 bvCdclUTbl :=
  (.node (.node (.node (utblOkAt_lift_kissat Kissat.NvCdcl.ok_0) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_1) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_2) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_3) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_4) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_5) ok_6 (utblOkAt_lift_kissat Kissat.NvCdcl.ok_7)) (.node (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_8) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_9) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_10) (.empty 0 11) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_12) (.empty 0 13)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_14) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_15)) (.node
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_16) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_17)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_18) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_19)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_20) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_21)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_22) (.empty 0 23)) (.node (.empty 0 24) (.empty 0 25)
  (.empty 0 26) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_27) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_28) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_29) (.empty 0 30) (.empty 0 31))
  (.node (.empty 0 32) (.empty 0 33) (.empty 0 34) (.empty 0 35) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_36) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_37) (.empty 0 38)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_39)) (.node (utblOkAt_lift_kissat Kissat.NvCdcl.ok_40)
  (.empty 0 41) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_42) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_43) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_44) (.empty 0 45)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_46) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_47)) (.node
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_48) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_49)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_50) (.empty 0 51) (.empty 0 52) (.empty 0 53) (.empty 0
  54) (.empty 0 55)) (.node (.empty 0 56) (.empty 0 57) (.empty 0 58) (.empty 0 59)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_60) (.empty 0 61) (.empty 0 62) (.empty 0 63))) (.node
  (.node (.empty 0 64) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_65) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_66) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_67) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_68) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_69) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_70) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_71)) (.node (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_72) (.empty 0 73) (.empty 0 74) (.empty 0 75) (.empty 0 76)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_77) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_78)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_79)) (.node (.empty 0 80) (.empty 0 81) (.empty 0 82)
  (.empty 0 83) (.empty 0 84) (.empty 0 85) (.empty 0 86) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_87)) (.node (utblOkAt_lift_kissat Kissat.NvCdcl.ok_88) ok_89
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_90) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_91)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_92) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_93) ok_94
  (.empty 0 95)) (.node (.empty 0 96) (.empty 0 97) (.empty 0 98) (.empty 0 99)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_100) (.empty 0 101) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_102) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_103)) (.node (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_104) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_105) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_106) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_107) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_108) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_109) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_110) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_111)) (.node (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_112) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_113) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_114) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_115) (.empty 0 116)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_117) (.empty 0 118) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_119)) (.node (.empty 0 120) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_121) (.empty
  0 122) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_123) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_124)
  (.empty 0 125) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_126) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_127))) (.node (.node (utblOkAt_lift_kissat Kissat.NvCdcl.ok_128)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_129) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_130) (.empty 0
  131) ok_132 ok_133 (.empty 0 134) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_135)) (.node
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_136) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_137) (.empty 0
  138) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_139) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_140)
  ok_141 (.empty 0 142) (.empty 0 143)) (.node (.empty 0 144) (.empty 0 145) ok_146 (.empty 0 147)
  (.empty 0 148) ok_149 (.empty 0 150) (.empty 0 151)) (.node (.empty 0 152) ok_153 ok_154 ok_155
  (.empty 0 156) (.empty 0 157) (.empty 0 158) (.empty 0 159)) (.node (.empty 0 160) (.empty 0 161)
  ok_162 (.empty 0 163) (.empty 0 164) (.empty 0 165) (.empty 0 166) (.empty 0 167)) (.node (.empty
  0 168) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_169) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_170)
  (.empty 0 171) (.empty 0 172) (.empty 0 173) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_174) ok_175)
  (.node ok_176 (.empty 0 177) (.empty 0 178) ok_179 ok_180 (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_181) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_182) ok_183) (.node ok_184
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_185) (.empty 0 186) ok_187 (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_188) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_189) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_190) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_191))) (.node (.node
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_192) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_193)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_194) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_195) (.empty 0
  196) (.empty 0 197) (.empty 0 198) (.empty 0 199)) (.node (.empty 0 200) (.empty 0 201) (.empty 0
  202) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_203) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_204)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_205) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_206) (.empty 0
  207)) (.empty 1 208) (.empty 1 216) (.node (.empty 0 224) (.empty 0 225) (.empty 0 226) (.empty 0
  227) (.empty 0 228) ok_229 ok_230 ok_231) (.node ok_232 (.empty 0 233) ok_234
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_235) (.empty 0 236) (.empty 0 237) (.empty 0 238) (.empty
  0 239)) (.node (.empty 0 240) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_241) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_242) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_243) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_244) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_245) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_246) (.empty 0 247)) (.node (utblOkAt_lift_kissat Kissat.NvCdcl.ok_248)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_249) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_250)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_251) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_252) (.empty 0
  253) (.empty 0 254) (.empty 0 255))) (.node (.empty 1 256) (.empty 1 264) (.empty 1 272) (.empty
  1 280) (.empty 1 288) (.node (utblOkAt_lift_kissat Kissat.NvCdcl.ok_296) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_297) (.empty 0 298) (.empty 0 299) (.empty 0 300) (.empty 0 301) (.empty 0 302)
  (.empty 0 303)) (.empty 1 304) (.empty 1 312)) (.node (.empty 1 320) (.node (.empty 0 328)
  (.empty 0 329) (.empty 0 330) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_331) (.empty 0 332) (.empty
  0 333) (.empty 0 334) (.empty 0 335)) (.empty 1 336) (.empty 1 344) (.empty 1 352) (.empty 1 360)
  (.empty 1 368) (.node (.empty 0 376) (.empty 0 377) (.empty 0 378) (.empty 0 379)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_380) (.empty 0 381) (.empty 0 382) (.empty 0 383))) (.node
  (.empty 1 384) (.node (.empty 0 392) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_393) (.empty 0 394)
  (.empty 0 395) (.empty 0 396) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_397) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_398) (.empty 0 399)) (.empty 1 400) (.node (.empty 0 408) (.empty 0 409) (.empty
  0 410) (.empty 0 411) (.empty 0 412) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_413) (.empty 0 414)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_415)) (.node (utblOkAt_lift_kissat Kissat.NvCdcl.ok_416)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_417) ok_418 ok_419 ok_420 ok_421 ok_422 ok_423) (.node
  ok_424 ok_425 ok_426 ok_427 ok_428 ok_429 ok_430 ok_431) (.node ok_432 ok_433 ok_434 ok_435
  ok_436 ok_437 ok_438 ok_439) (.node ok_440 ok_441 (.empty 0 442) (.empty 0 443) (.empty 0 444)
  ok_445 (.empty 0 446) (.empty 0 447))) (.node (.node ok_448 (.empty 0 449) (.empty 0 450) ok_451
  (.empty 0 452) (.empty 0 453) ok_454 (.empty 0 455)) (.node (.empty 0 456) (.empty 0 457) (.empty
  0 458) (.empty 0 459) ok_460 ok_461 (.empty 0 462) (.empty 0 463)) (.empty 1 464) (.node (.empty
  0 472) (.empty 0 473) (.empty 0 474) ok_475 ok_476 (.empty 0 477) ok_478 ok_479) (.node ok_480
  ok_481 (.empty 0 482) (.empty 0 483) (.empty 0 484) (.empty 0 485) (.empty 0 486) (.empty 0 487))
  (.empty 1 488) (.empty 1 496) (.empty 1 504)))

/-- Zero-hypothesis `UTblCompiles` certificate for `bvCdclUTbl`. -/
theorem bvCdclUTbl_compiles : UTblCompiles kbRawMod 3 kbSigs bvCdclUTbl :=
  utblCompiles_of_okAt bvCdclUTbl_okAt

end

end LeanQbe.T.Examples.Bitblast.NvCdcl
