/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.NvCdcl.Sigs
public import LeanQbe.T.Examples.Kissat.NvCdcl.UTblLeaf1
public import LeanQbe.T.Examples.Kissat.NvCdcl.UTblLeaf2
public import LeanQbe.T.Examples.Kissat.NvCdcl.UTblLeaf3
public import LeanQbe.T.Examples.Kissat.NvCdcl.UTblLeaf4
public import LeanQbe.T.Examples.Kissat.NvCdcl.UTblLeaf5
public import LeanQbe.T.Examples.Kissat.NvCdcl.UTblLeaf6

/-!
# Certified 133-Fn 8-Way `UTbl` for `Src.Full.kissatModule` (`NvCdcl.UTbl`)

Assembles `cdclUTbl` from the 6 leaf certification partitions and proves
`cdclUTbl_compiles : UTblCompiles kissatModule 3 kissatSigs cdclUTbl` (`<= std3`, `0` hyps).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full

public section

/-- Depth-3 8-way `UTbl` covering all 133 Kissat functions executed by the `3v8c` CDCL run. -/
@[expose] def cdclUTbl : UTbl :=
  (.node (.node (.node (.leaf uf_0) (.leaf uf_1) (.leaf uf_2) (.leaf uf_3) (.leaf uf_4) (.leaf
  uf_5) .empty (.leaf uf_7)) (.node (.leaf uf_8) (.leaf uf_9) (.leaf uf_10) .empty (.leaf uf_12)
  .empty (.leaf uf_14) (.leaf uf_15)) (.node (.leaf uf_16) (.leaf uf_17) (.leaf uf_18) (.leaf
  uf_19) (.leaf uf_20) (.leaf uf_21) (.leaf uf_22) .empty) (.node .empty .empty .empty (.leaf
  uf_27) (.leaf uf_28) (.leaf uf_29) .empty .empty) (.node .empty .empty .empty .empty (.leaf
  uf_36) (.leaf uf_37) (.leaf uf_38) (.leaf uf_39)) (.node (.leaf uf_40) .empty (.leaf uf_42)
  (.leaf uf_43) (.leaf uf_44) .empty (.leaf uf_46) (.leaf uf_47)) (.node (.leaf uf_48) (.leaf
  uf_49) (.leaf uf_50) .empty (.leaf uf_52) .empty .empty .empty) .empty) (.node (.node .empty
  (.leaf uf_65) (.leaf uf_66) (.leaf uf_67) (.leaf uf_68) (.leaf uf_69) (.leaf uf_70) (.leaf
  uf_71)) (.node (.leaf uf_72) .empty .empty .empty .empty (.leaf uf_77) (.leaf uf_78) (.leaf
  uf_79)) (.node (.leaf uf_80) (.leaf uf_81) (.leaf uf_82) (.leaf uf_83) .empty .empty .empty
  (.leaf uf_87)) (.node (.leaf uf_88) .empty (.leaf uf_90) (.leaf uf_91) (.leaf uf_92) (.leaf
  uf_93) .empty .empty) (.node .empty .empty .empty .empty (.leaf uf_100) .empty (.leaf uf_102)
  (.leaf uf_103)) (.node (.leaf uf_104) (.leaf uf_105) (.leaf uf_106) (.leaf uf_107) (.leaf uf_108)
  (.leaf uf_109) (.leaf uf_110) (.leaf uf_111)) (.node (.leaf uf_112) (.leaf uf_113) (.leaf uf_114)
  (.leaf uf_115) .empty (.leaf uf_117) .empty (.leaf uf_119)) (.node .empty (.leaf uf_121) .empty
  (.leaf uf_123) (.leaf uf_124) .empty (.leaf uf_126) (.leaf uf_127))) (.node (.node (.leaf uf_128)
  (.leaf uf_129) (.leaf uf_130) (.leaf uf_131) .empty .empty .empty (.leaf uf_135)) (.node (.leaf
  uf_136) (.leaf uf_137) .empty (.leaf uf_139) (.leaf uf_140) .empty .empty .empty) .empty .empty
  .empty (.node .empty .empty .empty (.leaf uf_171) (.leaf uf_172) .empty (.leaf uf_174) (.leaf
  uf_175)) (.node (.leaf uf_176) .empty .empty .empty .empty .empty .empty (.leaf uf_183)) (.node
  (.leaf uf_184) .empty .empty (.leaf uf_187) (.leaf uf_188) .empty (.leaf uf_190) (.leaf uf_191)))
  (.node (.node (.leaf uf_192) (.leaf uf_193) (.leaf uf_194) (.leaf uf_195) (.leaf uf_196) (.leaf
  uf_197) .empty .empty) (.node .empty .empty .empty .empty .empty (.leaf uf_205) (.leaf uf_206)
  (.leaf uf_207)) (.node (.leaf uf_208) .empty .empty .empty .empty .empty .empty .empty) .empty
  .empty .empty (.node .empty (.leaf uf_241) .empty .empty .empty .empty .empty (.leaf uf_247))
  (.node (.leaf uf_248) (.leaf uf_249) (.leaf uf_250) (.leaf uf_251) (.leaf uf_252) .empty (.leaf
  uf_254) (.leaf uf_255))) (.node (.node (.leaf uf_256) (.leaf uf_257) (.leaf uf_258) .empty .empty
  .empty .empty .empty) .empty .empty .empty .empty (.node .empty .empty .empty .empty .empty
  .empty .empty (.leaf uf_303)) (.node (.leaf uf_304) .empty .empty .empty .empty .empty .empty
  .empty) .empty) (.node .empty .empty (.node .empty .empty .empty .empty (.leaf uf_340) .empty
  .empty .empty) .empty .empty .empty .empty .empty) (.node .empty .empty .empty (.node .empty
  .empty .empty .empty .empty .empty .empty (.leaf uf_415)) .empty (.node .empty .empty .empty
  .empty (.leaf uf_428) .empty .empty .empty) (.node .empty (.leaf uf_433) (.leaf uf_434) .empty
  .empty .empty .empty .empty) .empty) (.node (.node .empty (.leaf uf_449) .empty (.leaf uf_451)
  (.leaf uf_452) (.leaf uf_453) .empty .empty) .empty .empty .empty .empty .empty .empty .empty))

/-- Structural `UTblOkAt` proof assembling all 133 certified leaves. -/
theorem cdclUTbl_okAt : UTblOkAt kissatModule kissatSigs 3 0 cdclUTbl :=
  (.node (.node (.node ok_0 ok_1 ok_2 ok_3 ok_4 ok_5 (.empty 0 6) ok_7) (.node ok_8 ok_9 ok_10
  (.empty 0 11) ok_12 (.empty 0 13) ok_14 ok_15) (.node ok_16 ok_17 ok_18 ok_19 ok_20 ok_21 ok_22
  (.empty 0 23)) (.node (.empty 0 24) (.empty 0 25) (.empty 0 26) ok_27 ok_28 ok_29 (.empty 0 30)
  (.empty 0 31)) (.node (.empty 0 32) (.empty 0 33) (.empty 0 34) (.empty 0 35) ok_36 ok_37 ok_38
  ok_39) (.node ok_40 (.empty 0 41) ok_42 ok_43 ok_44 (.empty 0 45) ok_46 ok_47) (.node ok_48 ok_49
  ok_50 (.empty 0 51) ok_52 (.empty 0 53) (.empty 0 54) (.empty 0 55)) (.empty 1 56)) (.node (.node
  (.empty 0 64) ok_65 ok_66 ok_67 ok_68 ok_69 ok_70 ok_71) (.node ok_72 (.empty 0 73) (.empty 0 74)
  (.empty 0 75) (.empty 0 76) ok_77 ok_78 ok_79) (.node ok_80 ok_81 ok_82 ok_83 (.empty 0 84)
  (.empty 0 85) (.empty 0 86) ok_87) (.node ok_88 (.empty 0 89) ok_90 ok_91 ok_92 ok_93 (.empty 0
  94) (.empty 0 95)) (.node (.empty 0 96) (.empty 0 97) (.empty 0 98) (.empty 0 99) ok_100 (.empty
  0 101) ok_102 ok_103) (.node ok_104 ok_105 ok_106 ok_107 ok_108 ok_109 ok_110 ok_111) (.node
  ok_112 ok_113 ok_114 ok_115 (.empty 0 116) ok_117 (.empty 0 118) ok_119) (.node (.empty 0 120)
  ok_121 (.empty 0 122) ok_123 ok_124 (.empty 0 125) ok_126 ok_127)) (.node (.node ok_128 ok_129
  ok_130 ok_131 (.empty 0 132) (.empty 0 133) (.empty 0 134) ok_135) (.node ok_136 ok_137 (.empty 0
  138) ok_139 ok_140 (.empty 0 141) (.empty 0 142) (.empty 0 143)) (.empty 1 144) (.empty 1 152)
  (.empty 1 160) (.node (.empty 0 168) (.empty 0 169) (.empty 0 170) ok_171 ok_172 (.empty 0 173)
  ok_174 ok_175) (.node ok_176 (.empty 0 177) (.empty 0 178) (.empty 0 179) (.empty 0 180) (.empty
  0 181) (.empty 0 182) ok_183) (.node ok_184 (.empty 0 185) (.empty 0 186) ok_187 ok_188 (.empty 0
  189) ok_190 ok_191)) (.node (.node ok_192 ok_193 ok_194 ok_195 ok_196 ok_197 (.empty 0 198)
  (.empty 0 199)) (.node (.empty 0 200) (.empty 0 201) (.empty 0 202) (.empty 0 203) (.empty 0 204)
  ok_205 ok_206 ok_207) (.node ok_208 (.empty 0 209) (.empty 0 210) (.empty 0 211) (.empty 0 212)
  (.empty 0 213) (.empty 0 214) (.empty 0 215)) (.empty 1 216) (.empty 1 224) (.empty 1 232) (.node
  (.empty 0 240) ok_241 (.empty 0 242) (.empty 0 243) (.empty 0 244) (.empty 0 245) (.empty 0 246)
  ok_247) (.node ok_248 ok_249 ok_250 ok_251 ok_252 (.empty 0 253) ok_254 ok_255)) (.node (.node
  ok_256 ok_257 ok_258 (.empty 0 259) (.empty 0 260) (.empty 0 261) (.empty 0 262) (.empty 0 263))
  (.empty 1 264) (.empty 1 272) (.empty 1 280) (.empty 1 288) (.node (.empty 0 296) (.empty 0 297)
  (.empty 0 298) (.empty 0 299) (.empty 0 300) (.empty 0 301) (.empty 0 302) ok_303) (.node ok_304
  (.empty 0 305) (.empty 0 306) (.empty 0 307) (.empty 0 308) (.empty 0 309) (.empty 0 310) (.empty
  0 311)) (.empty 1 312)) (.node (.empty 1 320) (.empty 1 328) (.node (.empty 0 336) (.empty 0 337)
  (.empty 0 338) (.empty 0 339) ok_340 (.empty 0 341) (.empty 0 342) (.empty 0 343)) (.empty 1 344)
  (.empty 1 352) (.empty 1 360) (.empty 1 368) (.empty 1 376)) (.node (.empty 1 384) (.empty 1 392)
  (.empty 1 400) (.node (.empty 0 408) (.empty 0 409) (.empty 0 410) (.empty 0 411) (.empty 0 412)
  (.empty 0 413) (.empty 0 414) ok_415) (.empty 1 416) (.node (.empty 0 424) (.empty 0 425) (.empty
  0 426) (.empty 0 427) ok_428 (.empty 0 429) (.empty 0 430) (.empty 0 431)) (.node (.empty 0 432)
  ok_433 ok_434 (.empty 0 435) (.empty 0 436) (.empty 0 437) (.empty 0 438) (.empty 0 439)) (.empty
  1 440)) (.node (.node (.empty 0 448) ok_449 (.empty 0 450) ok_451 ok_452 ok_453 (.empty 0 454)
  (.empty 0 455)) (.empty 1 456) (.empty 1 464) (.empty 1 472) (.empty 1 480) (.empty 1 488)
  (.empty 1 496) (.empty 1 504)))

/-- Zero-hypothesis `UTblCompiles` certificate for `cdclUTbl`. -/
theorem cdclUTbl_compiles : UTblCompiles kissatModule 3 kissatSigs cdclUTbl :=
  utblCompiles_of_okAt cdclUTbl_okAt

end

end LeanQbe.T.Examples.Kissat.NvCdcl
