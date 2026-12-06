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

/-- Depth-4 8-way `UTbl` covering all 184 functions executed by `bv2XorTwice`. -/
@[expose] def bvCdclUTbl : UTbl :=
(.node (.node (.node (.node (.leaf Kissat.NvCdcl.uf_0) (.leaf Kissat.NvCdcl.uf_1) (.leaf
  Kissat.NvCdcl.uf_2) (.leaf Kissat.NvCdcl.uf_3) (.leaf Kissat.NvCdcl.uf_4) (.leaf
  Kissat.NvCdcl.uf_5) (.leaf uf_6) (.leaf Kissat.NvCdcl.uf_7)) (.node (.leaf Kissat.NvCdcl.uf_8)
  (.leaf Kissat.NvCdcl.uf_9) (.leaf Kissat.NvCdcl.uf_10) .empty (.leaf Kissat.NvCdcl.uf_12) .empty
  (.leaf Kissat.NvCdcl.uf_14) (.leaf Kissat.NvCdcl.uf_15)) (.node (.leaf Kissat.NvCdcl.uf_16) (.leaf
  Kissat.NvCdcl.uf_17) (.leaf Kissat.NvCdcl.uf_18) (.leaf Kissat.NvCdcl.uf_19) (.leaf
  Kissat.NvCdcl.uf_20) (.leaf Kissat.NvCdcl.uf_21) (.leaf Kissat.NvCdcl.uf_22) .empty) (.node .empty
  .empty .empty (.leaf Kissat.NvCdcl.uf_27) (.leaf Kissat.NvCdcl.uf_28) (.leaf Kissat.NvCdcl.uf_29)
  .empty .empty) (.node .empty .empty .empty .empty (.leaf Kissat.NvCdcl.uf_36) (.leaf
  Kissat.NvCdcl.uf_37) .empty (.leaf Kissat.NvCdcl.uf_39)) (.node (.leaf Kissat.NvCdcl.uf_40) .empty
  (.leaf Kissat.NvCdcl.uf_42) (.leaf Kissat.NvCdcl.uf_43) (.leaf Kissat.NvCdcl.uf_44) .empty (.leaf
  Kissat.NvCdcl.uf_46) (.leaf Kissat.NvCdcl.uf_47)) (.node (.leaf Kissat.NvCdcl.uf_48) (.leaf
  Kissat.NvCdcl.uf_49) (.leaf Kissat.NvCdcl.uf_50) .empty .empty .empty .empty .empty) .empty)
  (.node (.node .empty (.leaf Kissat.NvCdcl.uf_65) (.leaf Kissat.NvCdcl.uf_66) (.leaf
  Kissat.NvCdcl.uf_67) (.leaf Kissat.NvCdcl.uf_68) (.leaf Kissat.NvCdcl.uf_69) (.leaf
  Kissat.NvCdcl.uf_70) (.leaf Kissat.NvCdcl.uf_71)) (.node (.leaf Kissat.NvCdcl.uf_72) .empty .empty
  .empty .empty (.leaf Kissat.NvCdcl.uf_77) (.leaf Kissat.NvCdcl.uf_78) (.leaf Kissat.NvCdcl.uf_79))
  (.node .empty .empty .empty .empty .empty .empty .empty (.leaf Kissat.NvCdcl.uf_87)) (.node (.leaf
  Kissat.NvCdcl.uf_88) (.leaf uf_89) (.leaf Kissat.NvCdcl.uf_90) (.leaf Kissat.NvCdcl.uf_91) (.leaf
  Kissat.NvCdcl.uf_92) (.leaf Kissat.NvCdcl.uf_93) (.leaf uf_94) .empty) (.node .empty .empty .empty
  .empty (.leaf Kissat.NvCdcl.uf_100) .empty (.leaf Kissat.NvCdcl.uf_102) (.leaf
  Kissat.NvCdcl.uf_103)) (.node (.leaf Kissat.NvCdcl.uf_104) (.leaf Kissat.NvCdcl.uf_105) (.leaf
  Kissat.NvCdcl.uf_106) (.leaf Kissat.NvCdcl.uf_107) (.leaf Kissat.NvCdcl.uf_108) (.leaf
  Kissat.NvCdcl.uf_109) (.leaf Kissat.NvCdcl.uf_110) (.leaf Kissat.NvCdcl.uf_111)) (.node (.leaf
  Kissat.NvCdcl.uf_112) (.leaf Kissat.NvCdcl.uf_113) (.leaf Kissat.NvCdcl.uf_114) (.leaf
  Kissat.NvCdcl.uf_115) .empty (.leaf Kissat.NvCdcl.uf_117) .empty (.leaf Kissat.NvCdcl.uf_119))
  (.node .empty (.leaf Kissat.NvCdcl.uf_121) .empty (.leaf Kissat.NvCdcl.uf_123) (.leaf
  Kissat.NvCdcl.uf_124) .empty (.leaf Kissat.NvCdcl.uf_126) (.leaf Kissat.NvCdcl.uf_127))) (.node
  (.node (.leaf Kissat.NvCdcl.uf_128) (.leaf Kissat.NvCdcl.uf_129) (.leaf Kissat.NvCdcl.uf_130)
  (.leaf Kissat.NvCdcl.uf_131) (.leaf uf_132) (.leaf uf_133) .empty (.leaf Kissat.NvCdcl.uf_135))
  (.node (.leaf Kissat.NvCdcl.uf_136) (.leaf Kissat.NvCdcl.uf_137) .empty (.leaf
  Kissat.NvCdcl.uf_139) (.leaf Kissat.NvCdcl.uf_140) (.leaf uf_141) .empty .empty) (.node .empty
  .empty (.leaf uf_146) .empty .empty (.leaf uf_149) .empty .empty) (.node .empty (.leaf uf_153)
  .empty (.leaf uf_155) (.leaf uf_156) .empty .empty .empty) (.node .empty .empty .empty .empty
  (.leaf uf_164) .empty .empty .empty) (.node .empty .empty .empty (.leaf Kissat.NvCdcl.uf_171)
  (.leaf Kissat.NvCdcl.uf_172) .empty .empty .empty) (.node (.leaf Kissat.NvCdcl.uf_176) (.leaf
  uf_177) (.leaf uf_178) .empty .empty (.leaf uf_181) (.leaf uf_182) (.leaf Kissat.NvCdcl.uf_183))
  (.node (.leaf Kissat.NvCdcl.uf_184) (.leaf uf_185) (.leaf uf_186) (.leaf Kissat.NvCdcl.uf_187)
  .empty (.leaf uf_189) (.leaf Kissat.NvCdcl.uf_190) (.leaf Kissat.NvCdcl.uf_191))) (.node (.node
  (.leaf Kissat.NvCdcl.uf_192) (.leaf Kissat.NvCdcl.uf_193) (.leaf Kissat.NvCdcl.uf_194) (.leaf
  Kissat.NvCdcl.uf_195) (.leaf Kissat.NvCdcl.uf_196) (.leaf Kissat.NvCdcl.uf_197) .empty .empty)
  (.node .empty .empty .empty .empty .empty (.leaf Kissat.NvCdcl.uf_205) (.leaf
  Kissat.NvCdcl.uf_206) (.leaf Kissat.NvCdcl.uf_207)) (.node (.leaf Kissat.NvCdcl.uf_208) .empty
  .empty .empty .empty .empty .empty .empty) .empty .empty (.node .empty .empty .empty (.leaf
  uf_235) (.leaf uf_236) (.leaf uf_237) (.leaf uf_238) .empty) (.node (.leaf uf_240) (.leaf
  Kissat.NvCdcl.uf_241) .empty .empty .empty .empty .empty (.leaf Kissat.NvCdcl.uf_247)) (.node
  (.leaf Kissat.NvCdcl.uf_248) (.leaf Kissat.NvCdcl.uf_249) (.leaf Kissat.NvCdcl.uf_250) (.leaf
  Kissat.NvCdcl.uf_251) (.leaf Kissat.NvCdcl.uf_252) .empty (.leaf Kissat.NvCdcl.uf_254) (.leaf
  Kissat.NvCdcl.uf_255))) (.node (.node (.leaf Kissat.NvCdcl.uf_256) (.leaf Kissat.NvCdcl.uf_257)
  (.leaf Kissat.NvCdcl.uf_258) .empty .empty .empty .empty .empty) .empty .empty .empty .empty
  (.node .empty .empty .empty .empty .empty .empty .empty (.leaf Kissat.NvCdcl.uf_303)) (.node
  (.leaf Kissat.NvCdcl.uf_304) .empty .empty .empty .empty .empty .empty .empty) .empty) (.node
  .empty .empty (.node .empty .empty .empty .empty (.leaf Kissat.NvCdcl.uf_340) .empty .empty
  .empty) .empty .empty .empty .empty .empty) (.node .empty .empty .empty (.node .empty .empty
  .empty .empty .empty .empty .empty (.leaf Kissat.NvCdcl.uf_415)) .empty (.node .empty .empty
  .empty .empty (.leaf Kissat.NvCdcl.uf_428) .empty .empty .empty) (.node .empty (.leaf
  Kissat.NvCdcl.uf_433) (.leaf Kissat.NvCdcl.uf_434) .empty .empty .empty .empty .empty) .empty)
  (.node (.node .empty (.leaf Kissat.NvCdcl.uf_449) .empty (.leaf Kissat.NvCdcl.uf_451) (.leaf
  Kissat.NvCdcl.uf_452) (.leaf Kissat.NvCdcl.uf_453) (.leaf uf_454) (.leaf uf_455)) (.node (.leaf
  uf_456) (.leaf uf_457) (.leaf uf_458) (.leaf uf_459) (.leaf uf_460) (.leaf uf_461) (.leaf uf_462)
  (.leaf uf_463)) (.node (.leaf uf_464) (.leaf uf_465) (.leaf uf_466) (.leaf uf_467) (.leaf uf_468)
  (.leaf uf_469) (.leaf uf_470) (.leaf uf_471)) (.node (.leaf uf_472) (.leaf uf_473) (.leaf uf_474)
  (.leaf uf_475) (.leaf uf_476) (.leaf uf_477) .empty .empty) (.node .empty (.leaf uf_481) .empty
  .empty (.leaf uf_484) .empty .empty (.leaf uf_487)) (.node .empty .empty (.leaf uf_490) .empty
  .empty .empty .empty .empty) (.node (.leaf uf_496) (.leaf uf_497) .empty .empty .empty .empty
  .empty .empty) (.node .empty .empty .empty .empty .empty .empty .empty (.leaf uf_511)))) (.node
  (.node (.node (.leaf uf_512) .empty (.leaf uf_514) (.leaf uf_515) (.leaf uf_516) (.leaf uf_517)
  .empty .empty) .empty .empty .empty .empty .empty .empty .empty) .empty .empty .empty .empty
  .empty .empty .empty) .empty .empty .empty .empty .empty .empty)

/-- Structural `UTblOkAt` proof assembling all certified leaves. -/
theorem bvCdclUTbl_okAt : UTblOkAt kbRawMod kbSigs 4 0 bvCdclUTbl :=
(.node (.node (.node (.node (utblOkAt_lift_kissat Kissat.NvCdcl.ok_0) (utblOkAt_lift_kissat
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
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_50) (.empty 0 51) (.empty 0 52) (.empty 0 53) (.empty 0 54)
  (.empty 0 55)) (.empty 1 56)) (.node (.node (.empty 0 64) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_65) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_66) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_67) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_68) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_69) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_70) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_71)) (.node (utblOkAt_lift_kissat Kissat.NvCdcl.ok_72) (.empty 0 73) (.empty 0
  74) (.empty 0 75) (.empty 0 76) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_77) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_78) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_79)) (.node (.empty 0 80) (.empty 0
  81) (.empty 0 82) (.empty 0 83) (.empty 0 84) (.empty 0 85) (.empty 0 86) (utblOkAt_lift_kissat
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
  Kissat.NvCdcl.ok_119)) (.node (.empty 0 120) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_121) (.empty 0
  122) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_123) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_124)
  (.empty 0 125) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_126) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_127))) (.node (.node (utblOkAt_lift_kissat Kissat.NvCdcl.ok_128)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_129) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_130)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_131) ok_132 ok_133 (.empty 0 134) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_135)) (.node (utblOkAt_lift_kissat Kissat.NvCdcl.ok_136) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_137) (.empty 0 138) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_139)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_140) ok_141 (.empty 0 142) (.empty 0 143)) (.node (.empty 0
  144) (.empty 0 145) ok_146 (.empty 0 147) (.empty 0 148) ok_149 (.empty 0 150) (.empty 0 151))
  (.node (.empty 0 152) ok_153 (.empty 0 154) ok_155 ok_156 (.empty 0 157) (.empty 0 158) (.empty 0
  159)) (.node (.empty 0 160) (.empty 0 161) (.empty 0 162) (.empty 0 163) ok_164 (.empty 0 165)
  (.empty 0 166) (.empty 0 167)) (.node (.empty 0 168) (.empty 0 169) (.empty 0 170)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_171) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_172) (.empty 0
  173) (.empty 0 174) (.empty 0 175)) (.node (utblOkAt_lift_kissat Kissat.NvCdcl.ok_176) ok_177
  ok_178 (.empty 0 179) (.empty 0 180) ok_181 ok_182 (utblOkAt_lift_kissat Kissat.NvCdcl.ok_183))
  (.node (utblOkAt_lift_kissat Kissat.NvCdcl.ok_184) ok_185 ok_186 (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_187) (.empty 0 188) ok_189 (utblOkAt_lift_kissat Kissat.NvCdcl.ok_190)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_191))) (.node (.node (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_192) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_193) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_194) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_195) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_196) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_197) (.empty 0 198) (.empty 0 199))
  (.node (.empty 0 200) (.empty 0 201) (.empty 0 202) (.empty 0 203) (.empty 0 204)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_205) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_206)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_207)) (.node (utblOkAt_lift_kissat Kissat.NvCdcl.ok_208)
  (.empty 0 209) (.empty 0 210) (.empty 0 211) (.empty 0 212) (.empty 0 213) (.empty 0 214) (.empty
  0 215)) (.empty 1 216) (.empty 1 224) (.node (.empty 0 232) (.empty 0 233) (.empty 0 234) ok_235
  ok_236 ok_237 ok_238 (.empty 0 239)) (.node ok_240 (utblOkAt_lift_kissat Kissat.NvCdcl.ok_241)
  (.empty 0 242) (.empty 0 243) (.empty 0 244) (.empty 0 245) (.empty 0 246) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_247)) (.node (utblOkAt_lift_kissat Kissat.NvCdcl.ok_248) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_249) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_250) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_251) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_252) (.empty 0 253)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_254) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_255))) (.node
  (.node (utblOkAt_lift_kissat Kissat.NvCdcl.ok_256) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_257)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_258) (.empty 0 259) (.empty 0 260) (.empty 0 261) (.empty 0
  262) (.empty 0 263)) (.empty 1 264) (.empty 1 272) (.empty 1 280) (.empty 1 288) (.node (.empty 0
  296) (.empty 0 297) (.empty 0 298) (.empty 0 299) (.empty 0 300) (.empty 0 301) (.empty 0 302)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_303)) (.node (utblOkAt_lift_kissat Kissat.NvCdcl.ok_304)
  (.empty 0 305) (.empty 0 306) (.empty 0 307) (.empty 0 308) (.empty 0 309) (.empty 0 310) (.empty
  0 311)) (.empty 1 312)) (.node (.empty 1 320) (.empty 1 328) (.node (.empty 0 336) (.empty 0 337)
  (.empty 0 338) (.empty 0 339) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_340) (.empty 0 341) (.empty 0
  342) (.empty 0 343)) (.empty 1 344) (.empty 1 352) (.empty 1 360) (.empty 1 368) (.empty 1 376))
  (.node (.empty 1 384) (.empty 1 392) (.empty 1 400) (.node (.empty 0 408) (.empty 0 409) (.empty 0
  410) (.empty 0 411) (.empty 0 412) (.empty 0 413) (.empty 0 414) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_415)) (.empty 1 416) (.node (.empty 0 424) (.empty 0 425) (.empty 0 426) (.empty
  0 427) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_428) (.empty 0 429) (.empty 0 430) (.empty 0 431))
  (.node (.empty 0 432) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_433) (utblOkAt_lift_kissat
  Kissat.NvCdcl.ok_434) (.empty 0 435) (.empty 0 436) (.empty 0 437) (.empty 0 438) (.empty 0 439))
  (.empty 1 440)) (.node (.node (.empty 0 448) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_449) (.empty 0
  450) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_451) (utblOkAt_lift_kissat Kissat.NvCdcl.ok_452)
  (utblOkAt_lift_kissat Kissat.NvCdcl.ok_453) ok_454 ok_455) (.node ok_456 ok_457 ok_458 ok_459
  ok_460 ok_461 ok_462 ok_463) (.node ok_464 ok_465 ok_466 ok_467 ok_468 ok_469 ok_470 ok_471)
  (.node ok_472 ok_473 ok_474 ok_475 ok_476 ok_477 (.empty 0 478) (.empty 0 479)) (.node (.empty 0
  480) ok_481 (.empty 0 482) (.empty 0 483) ok_484 (.empty 0 485) (.empty 0 486) ok_487) (.node
  (.empty 0 488) (.empty 0 489) ok_490 (.empty 0 491) (.empty 0 492) (.empty 0 493) (.empty 0 494)
  (.empty 0 495)) (.node ok_496 ok_497 (.empty 0 498) (.empty 0 499) (.empty 0 500) (.empty 0 501)
  (.empty 0 502) (.empty 0 503)) (.node (.empty 0 504) (.empty 0 505) (.empty 0 506) (.empty 0 507)
  (.empty 0 508) (.empty 0 509) (.empty 0 510) ok_511))) (.node (.node (.node ok_512 (.empty 0 513)
  ok_514 ok_515 ok_516 ok_517 (.empty 0 518) (.empty 0 519)) (.empty 1 520) (.empty 1 528) (.empty 1
  536) (.empty 1 544) (.empty 1 552) (.empty 1 560) (.empty 1 568)) (.empty 2 576) (.empty 2 640)
  (.empty 2 704) (.empty 2 768) (.empty 2 832) (.empty 2 896) (.empty 2 960)) (.empty 3 1024)
  (.empty 3 1536) (.empty 3 2048) (.empty 3 2560) (.empty 3 3072) (.empty 3 3584))

/-- Zero-hypothesis `UTblCompiles` certificate for `bvCdclUTbl`. -/
theorem bvCdclUTbl_compiles : UTblCompiles kbRawMod 4 kbSigs bvCdclUTbl :=
  utblCompiles_of_okAt bvCdclUTbl_okAt

end

end LeanQbe.T.Examples.Bitblast.NvCdcl
