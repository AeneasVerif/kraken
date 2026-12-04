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
# Certified 127-Fn 8-Way `UTbl` for `Src.Full.kissatModule` (`NvCdcl.UTbl`)

Assembles `cdclUTbl` from the 6 leaf certification partitions and proves
`cdclUTbl_compiles : UTblCompiles kissatModule 3 kissatSigs cdclUTbl` (`<= std3`, `0` hyps).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full

public section

/-- Depth-3 8-way `UTbl` covering all 127 Kissat functions executed by the `3v8c` CDCL run. -/
@[expose] def cdclUTbl : UTbl :=
  (.node (.node (.node (.leaf uf_0) (.leaf uf_1) (.leaf uf_2) (.leaf uf_3) (.leaf uf_4) (.leaf
  uf_5) .empty (.leaf uf_7)) (.node (.leaf uf_8) (.leaf uf_9) (.leaf uf_10) (.leaf uf_11) .empty
  (.leaf uf_13) (.leaf uf_14) (.leaf uf_15)) (.node (.leaf uf_16) (.leaf uf_17) (.leaf uf_18)
  (.leaf uf_19) (.leaf uf_20) (.leaf uf_21) .empty .empty) (.node .empty .empty (.leaf uf_26)
  (.leaf uf_27) (.leaf uf_28) .empty .empty .empty) (.node .empty .empty .empty (.leaf uf_35)
  (.leaf uf_36) (.leaf uf_37) .empty (.leaf uf_39)) (.node (.leaf uf_40) (.leaf uf_41) .empty
  (.leaf uf_43) (.leaf uf_44) (.leaf uf_45) (.leaf uf_46) (.leaf uf_47)) (.node .empty (.leaf
  uf_49) .empty .empty .empty .empty .empty .empty) (.node .empty .empty .empty .empty .empty
  .empty (.leaf uf_62) (.leaf uf_63))) (.node (.node (.leaf uf_64) (.leaf uf_65) (.leaf uf_66)
  (.leaf uf_67) (.leaf uf_68) .empty .empty .empty) (.node (.leaf uf_72) (.leaf uf_73) (.leaf
  uf_74) (.leaf uf_75) (.leaf uf_76) (.leaf uf_77) (.leaf uf_78) .empty) (.node .empty .empty
  (.leaf uf_82) (.leaf uf_83) .empty (.leaf uf_85) (.leaf uf_86) (.leaf uf_87)) (.node (.leaf
  uf_88) .empty .empty .empty .empty .empty .empty (.leaf uf_95)) (.node .empty (.leaf uf_97)
  (.leaf uf_98) (.leaf uf_99) (.leaf uf_100) (.leaf uf_101) (.leaf uf_102) (.leaf uf_103)) (.node
  (.leaf uf_104) (.leaf uf_105) (.leaf uf_106) (.leaf uf_107) (.leaf uf_108) (.leaf uf_109) (.leaf
  uf_110) .empty) (.node .empty (.leaf uf_113) .empty (.leaf uf_115) .empty (.leaf uf_117) .empty
  (.leaf uf_119)) (.node (.leaf uf_120) .empty (.leaf uf_122) (.leaf uf_123) (.leaf uf_124) (.leaf
  uf_125) (.leaf uf_126) (.leaf uf_127))) (.node (.node (.leaf uf_128) (.leaf uf_129) .empty
  (.leaf uf_131) (.leaf uf_132) (.leaf uf_133) .empty .empty) (.node .empty .empty (.leaf uf_138)
  .empty (.leaf uf_140) .empty (.leaf uf_142) .empty) .empty .empty (.node .empty (.leaf uf_161)
  (.leaf uf_162) .empty (.leaf uf_164) (.leaf uf_165) (.leaf uf_166) .empty) (.node .empty .empty
  .empty .empty .empty (.leaf uf_173) (.leaf uf_174) .empty) (.node .empty (.leaf uf_177) (.leaf
  uf_178) .empty (.leaf uf_180) (.leaf uf_181) (.leaf uf_182) (.leaf uf_183)) (.node (.leaf
  uf_184) (.leaf uf_185) (.leaf uf_186) (.leaf uf_187) .empty .empty .empty .empty)) (.node (.node
  .empty .empty .empty (.leaf uf_195) (.leaf uf_196) (.leaf uf_197) (.leaf uf_198) .empty) .empty
  .empty .empty .empty .empty (.node .empty .empty .empty .empty (.leaf uf_244) (.leaf uf_245)
  (.leaf uf_246) .empty) .empty) (.node .empty .empty .empty (.node .empty .empty .empty .empty
  (.leaf uf_284) (.leaf uf_285) .empty .empty) .empty .empty .empty (.node .empty .empty .empty
  .empty .empty .empty (.leaf uf_318) .empty)) (.node (.node (.leaf uf_320) (.leaf uf_321) .empty
  .empty .empty .empty .empty .empty) .empty .empty .empty .empty .empty .empty (.node .empty
  .empty .empty .empty .empty .empty .empty (.leaf uf_383))) (.node .empty (.node .empty .empty
  .empty .empty (.leaf uf_396) (.leaf uf_397) .empty .empty) (.node .empty (.leaf uf_401) (.leaf
  uf_402) .empty .empty .empty .empty .empty) .empty (.node (.leaf uf_416) .empty (.leaf uf_418)
  (.leaf uf_419) (.leaf uf_420) .empty .empty .empty) .empty .empty .empty) .empty)

/-- Structural `UTblOkAt` proof assembling all 127 certified leaves. -/
theorem cdclUTbl_okAt : UTblOkAt kissatModule kissatSigs 3 0 cdclUTbl :=
  (.node (.node (.node ok_0 ok_1 ok_2 ok_3 ok_4 ok_5 (.empty 0 6) ok_7) (.node ok_8 ok_9 ok_10
  ok_11 (.empty 0 12) ok_13 ok_14 ok_15) (.node ok_16 ok_17 ok_18 ok_19 ok_20 ok_21 (.empty 0 22)
  (.empty 0 23)) (.node (.empty 0 24) (.empty 0 25) ok_26 ok_27 ok_28 (.empty 0 29) (.empty 0 30)
  (.empty 0 31)) (.node (.empty 0 32) (.empty 0 33) (.empty 0 34) ok_35 ok_36 ok_37 (.empty 0 38)
  ok_39) (.node ok_40 ok_41 (.empty 0 42) ok_43 ok_44 ok_45 ok_46 ok_47) (.node (.empty 0 48)
  ok_49 (.empty 0 50) (.empty 0 51) (.empty 0 52) (.empty 0 53) (.empty 0 54) (.empty 0 55))
  (.node (.empty 0 56) (.empty 0 57) (.empty 0 58) (.empty 0 59) (.empty 0 60) (.empty 0 61) ok_62
  ok_63)) (.node (.node ok_64 ok_65 ok_66 ok_67 ok_68 (.empty 0 69) (.empty 0 70) (.empty 0 71))
  (.node ok_72 ok_73 ok_74 ok_75 ok_76 ok_77 ok_78 (.empty 0 79)) (.node (.empty 0 80) (.empty 0
  81) ok_82 ok_83 (.empty 0 84) ok_85 ok_86 ok_87) (.node ok_88 (.empty 0 89) (.empty 0 90)
  (.empty 0 91) (.empty 0 92) (.empty 0 93) (.empty 0 94) ok_95) (.node (.empty 0 96) ok_97 ok_98
  ok_99 ok_100 ok_101 ok_102 ok_103) (.node ok_104 ok_105 ok_106 ok_107 ok_108 ok_109 ok_110
  (.empty 0 111)) (.node (.empty 0 112) ok_113 (.empty 0 114) ok_115 (.empty 0 116) ok_117 (.empty
  0 118) ok_119) (.node ok_120 (.empty 0 121) ok_122 ok_123 ok_124 ok_125 ok_126 ok_127)) (.node
  (.node ok_128 ok_129 (.empty 0 130) ok_131 ok_132 ok_133 (.empty 0 134) (.empty 0 135)) (.node
  (.empty 0 136) (.empty 0 137) ok_138 (.empty 0 139) ok_140 (.empty 0 141) ok_142 (.empty 0 143))
  (.empty 1 144) (.empty 1 152) (.node (.empty 0 160) ok_161 ok_162 (.empty 0 163) ok_164 ok_165
  ok_166 (.empty 0 167)) (.node (.empty 0 168) (.empty 0 169) (.empty 0 170) (.empty 0 171)
  (.empty 0 172) ok_173 ok_174 (.empty 0 175)) (.node (.empty 0 176) ok_177 ok_178 (.empty 0 179)
  ok_180 ok_181 ok_182 ok_183) (.node ok_184 ok_185 ok_186 ok_187 (.empty 0 188) (.empty 0 189)
  (.empty 0 190) (.empty 0 191))) (.node (.node (.empty 0 192) (.empty 0 193) (.empty 0 194)
  ok_195 ok_196 ok_197 ok_198 (.empty 0 199)) (.empty 1 200) (.empty 1 208) (.empty 1 216) (.empty
  1 224) (.empty 1 232) (.node (.empty 0 240) (.empty 0 241) (.empty 0 242) (.empty 0 243) ok_244
  ok_245 ok_246 (.empty 0 247)) (.empty 1 248)) (.node (.empty 1 256) (.empty 1 264) (.empty 1
  272) (.node (.empty 0 280) (.empty 0 281) (.empty 0 282) (.empty 0 283) ok_284 ok_285 (.empty 0
  286) (.empty 0 287)) (.empty 1 288) (.empty 1 296) (.empty 1 304) (.node (.empty 0 312) (.empty
  0 313) (.empty 0 314) (.empty 0 315) (.empty 0 316) (.empty 0 317) ok_318 (.empty 0 319)))
  (.node (.node ok_320 ok_321 (.empty 0 322) (.empty 0 323) (.empty 0 324) (.empty 0 325) (.empty
  0 326) (.empty 0 327)) (.empty 1 328) (.empty 1 336) (.empty 1 344) (.empty 1 352) (.empty 1
  360) (.empty 1 368) (.node (.empty 0 376) (.empty 0 377) (.empty 0 378) (.empty 0 379) (.empty 0
  380) (.empty 0 381) (.empty 0 382) ok_383)) (.node (.empty 1 384) (.node (.empty 0 392) (.empty
  0 393) (.empty 0 394) (.empty 0 395) ok_396 ok_397 (.empty 0 398) (.empty 0 399)) (.node (.empty
  0 400) ok_401 ok_402 (.empty 0 403) (.empty 0 404) (.empty 0 405) (.empty 0 406) (.empty 0 407))
  (.empty 1 408) (.node ok_416 (.empty 0 417) ok_418 ok_419 ok_420 (.empty 0 421) (.empty 0 422)
  (.empty 0 423)) (.empty 1 424) (.empty 1 432) (.empty 1 440)) (.empty 2 448))

/-- Zero-hypothesis `UTblCompiles` certificate for `cdclUTbl`. -/
theorem cdclUTbl_compiles : UTblCompiles kissatModule 3 kissatSigs cdclUTbl :=
  utblCompiles_of_okAt cdclUTbl_okAt

end

end LeanQbe.T.Examples.Kissat.NvCdcl
