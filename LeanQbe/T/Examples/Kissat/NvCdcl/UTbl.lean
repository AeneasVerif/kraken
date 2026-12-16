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
@[expose] noncomputable def cdclUTbl : UTbl :=
  (.node (.node (.node (.leaf uf_0) (.leaf uf_1) (.leaf uf_2) (.leaf uf_3) (.leaf uf_4) (.leaf
  uf_5) .empty (.leaf uf_7)) (.node (.leaf uf_8) (.leaf uf_9) (.leaf uf_10) .empty (.leaf uf_12)
  .empty (.leaf uf_14) (.leaf uf_15)) (.node (.leaf uf_16) (.leaf uf_17) (.leaf uf_18) (.leaf
  uf_19) (.leaf uf_20) (.leaf uf_21) (.leaf uf_22) .empty) (.node .empty .empty .empty (.leaf
  uf_27) (.leaf uf_28) (.leaf uf_29) .empty .empty) (.node .empty .empty .empty .empty (.leaf
  uf_36) (.leaf uf_37) (.leaf uf_38) (.leaf uf_39)) (.node (.leaf uf_40) .empty (.leaf uf_42)
  (.leaf uf_43) (.leaf uf_44) .empty (.leaf uf_46) (.leaf uf_47)) (.node (.leaf uf_48) (.leaf
  uf_49) (.leaf uf_50) .empty (.leaf uf_52) .empty .empty .empty) (.node .empty .empty .empty
  .empty (.leaf uf_60) .empty .empty .empty)) (.node (.node .empty (.leaf uf_65) (.leaf uf_66)
  (.leaf uf_67) (.leaf uf_68) (.leaf uf_69) (.leaf uf_70) (.leaf uf_71)) (.node (.leaf uf_72)
  .empty .empty .empty .empty (.leaf uf_77) (.leaf uf_78) (.leaf uf_79)) (.node (.leaf uf_80)
  (.leaf uf_81) (.leaf uf_82) (.leaf uf_83) .empty .empty .empty (.leaf uf_87)) (.node (.leaf
  uf_88) .empty (.leaf uf_90) (.leaf uf_91) (.leaf uf_92) (.leaf uf_93) .empty .empty) (.node
  .empty .empty .empty .empty (.leaf uf_100) .empty (.leaf uf_102) (.leaf uf_103)) (.node (.leaf
  uf_104) (.leaf uf_105) (.leaf uf_106) (.leaf uf_107) (.leaf uf_108) (.leaf uf_109) (.leaf uf_110)
  (.leaf uf_111)) (.node (.leaf uf_112) (.leaf uf_113) (.leaf uf_114) (.leaf uf_115) .empty (.leaf
  uf_117) .empty (.leaf uf_119)) (.node .empty (.leaf uf_121) .empty (.leaf uf_123) (.leaf uf_124)
  .empty (.leaf uf_126) (.leaf uf_127))) (.node (.node (.leaf uf_128) (.leaf uf_129) (.leaf uf_130)
  .empty .empty .empty .empty (.leaf uf_135)) (.node (.leaf uf_136) (.leaf uf_137) .empty (.leaf
  uf_139) (.leaf uf_140) .empty .empty .empty) .empty .empty .empty (.node .empty (.leaf uf_169)
  (.leaf uf_170) .empty (.leaf uf_172) (.leaf uf_173) (.leaf uf_174) .empty) (.node .empty .empty
  .empty .empty .empty (.leaf uf_181) (.leaf uf_182) .empty) (.node .empty (.leaf uf_185) (.leaf
  uf_186) .empty (.leaf uf_188) (.leaf uf_189) (.leaf uf_190) (.leaf uf_191))) (.node (.node (.leaf
  uf_192) (.leaf uf_193) (.leaf uf_194) (.leaf uf_195) .empty .empty .empty .empty) (.node .empty
  .empty .empty (.leaf uf_203) (.leaf uf_204) (.leaf uf_205) (.leaf uf_206) .empty) .empty .empty
  .empty (.node .empty .empty .empty (.leaf uf_235) .empty .empty .empty .empty) (.node .empty
  (.leaf uf_241) (.leaf uf_242) (.leaf uf_243) (.leaf uf_244) (.leaf uf_245) (.leaf uf_246) .empty)
  (.node (.leaf uf_248) (.leaf uf_249) (.leaf uf_250) (.leaf uf_251) (.leaf uf_252) .empty .empty
  .empty)) (.node .empty .empty .empty .empty .empty (.node (.leaf uf_296) (.leaf uf_297) .empty
  .empty .empty .empty .empty .empty) .empty .empty) (.node .empty (.node .empty .empty .empty
  (.leaf uf_331) .empty .empty .empty .empty) .empty .empty .empty .empty .empty (.node .empty
  .empty .empty .empty (.leaf uf_380) .empty .empty .empty)) (.node .empty (.node .empty (.leaf
  uf_393) .empty .empty .empty (.leaf uf_397) (.leaf uf_398) .empty) .empty (.node .empty .empty
  .empty .empty .empty (.leaf uf_413) .empty (.leaf uf_415)) (.node (.leaf uf_416) (.leaf uf_417)
  .empty .empty .empty .empty .empty .empty) .empty .empty .empty) .empty)

/-- Structural `UTblOkAt` proof assembling all 133 certified leaves. -/
theorem cdclUTbl_okAt : UTblOkAt kissatModule kissatSigs 3 0 cdclUTbl :=
  (.node (.node (.node ok_0 ok_1 ok_2 ok_3 ok_4 ok_5 (.empty 0 6) ok_7) (.node ok_8 ok_9 ok_10
  (.empty 0 11) ok_12 (.empty 0 13) ok_14 ok_15) (.node ok_16 ok_17 ok_18 ok_19 ok_20 ok_21 ok_22
  (.empty 0 23)) (.node (.empty 0 24) (.empty 0 25) (.empty 0 26) ok_27 ok_28 ok_29 (.empty 0 30)
  (.empty 0 31)) (.node (.empty 0 32) (.empty 0 33) (.empty 0 34) (.empty 0 35) ok_36 ok_37 ok_38
  ok_39) (.node ok_40 (.empty 0 41) ok_42 ok_43 ok_44 (.empty 0 45) ok_46 ok_47) (.node ok_48 ok_49
  ok_50 (.empty 0 51) ok_52 (.empty 0 53) (.empty 0 54) (.empty 0 55)) (.node (.empty 0 56) (.empty
  0 57) (.empty 0 58) (.empty 0 59) ok_60 (.empty 0 61) (.empty 0 62) (.empty 0 63))) (.node (.node
  (.empty 0 64) ok_65 ok_66 ok_67 ok_68 ok_69 ok_70 ok_71) (.node ok_72 (.empty 0 73) (.empty 0 74)
  (.empty 0 75) (.empty 0 76) ok_77 ok_78 ok_79) (.node ok_80 ok_81 ok_82 ok_83 (.empty 0 84)
  (.empty 0 85) (.empty 0 86) ok_87) (.node ok_88 (.empty 0 89) ok_90 ok_91 ok_92 ok_93 (.empty 0
  94) (.empty 0 95)) (.node (.empty 0 96) (.empty 0 97) (.empty 0 98) (.empty 0 99) ok_100 (.empty
  0 101) ok_102 ok_103) (.node ok_104 ok_105 ok_106 ok_107 ok_108 ok_109 ok_110 ok_111) (.node
  ok_112 ok_113 ok_114 ok_115 (.empty 0 116) ok_117 (.empty 0 118) ok_119) (.node (.empty 0 120)
  ok_121 (.empty 0 122) ok_123 ok_124 (.empty 0 125) ok_126 ok_127)) (.node (.node ok_128 ok_129
  ok_130 (.empty 0 131) (.empty 0 132) (.empty 0 133) (.empty 0 134) ok_135) (.node ok_136 ok_137
  (.empty 0 138) ok_139 ok_140 (.empty 0 141) (.empty 0 142) (.empty 0 143)) (.empty 1 144) (.empty
  1 152) (.empty 1 160) (.node (.empty 0 168) ok_169 ok_170 (.empty 0 171) ok_172 ok_173 ok_174
  (.empty 0 175)) (.node (.empty 0 176) (.empty 0 177) (.empty 0 178) (.empty 0 179) (.empty 0 180)
  ok_181 ok_182 (.empty 0 183)) (.node (.empty 0 184) ok_185 ok_186 (.empty 0 187) ok_188 ok_189
  ok_190 ok_191)) (.node (.node ok_192 ok_193 ok_194 ok_195 (.empty 0 196) (.empty 0 197) (.empty 0
  198) (.empty 0 199)) (.node (.empty 0 200) (.empty 0 201) (.empty 0 202) ok_203 ok_204 ok_205
  ok_206 (.empty 0 207)) (.empty 1 208) (.empty 1 216) (.empty 1 224) (.node (.empty 0 232) (.empty
  0 233) (.empty 0 234) ok_235 (.empty 0 236) (.empty 0 237) (.empty 0 238) (.empty 0 239)) (.node
  (.empty 0 240) ok_241 ok_242 ok_243 ok_244 ok_245 ok_246 (.empty 0 247)) (.node ok_248 ok_249
  ok_250 ok_251 ok_252 (.empty 0 253) (.empty 0 254) (.empty 0 255))) (.node (.empty 1 256) (.empty
  1 264) (.empty 1 272) (.empty 1 280) (.empty 1 288) (.node ok_296 ok_297 (.empty 0 298) (.empty 0
  299) (.empty 0 300) (.empty 0 301) (.empty 0 302) (.empty 0 303)) (.empty 1 304) (.empty 1 312))
  (.node (.empty 1 320) (.node (.empty 0 328) (.empty 0 329) (.empty 0 330) ok_331 (.empty 0 332)
  (.empty 0 333) (.empty 0 334) (.empty 0 335)) (.empty 1 336) (.empty 1 344) (.empty 1 352)
  (.empty 1 360) (.empty 1 368) (.node (.empty 0 376) (.empty 0 377) (.empty 0 378) (.empty 0 379)
  ok_380 (.empty 0 381) (.empty 0 382) (.empty 0 383))) (.node (.empty 1 384) (.node (.empty 0 392)
  ok_393 (.empty 0 394) (.empty 0 395) (.empty 0 396) ok_397 ok_398 (.empty 0 399)) (.empty 1 400)
  (.node (.empty 0 408) (.empty 0 409) (.empty 0 410) (.empty 0 411) (.empty 0 412) ok_413 (.empty
  0 414) ok_415) (.node ok_416 ok_417 (.empty 0 418) (.empty 0 419) (.empty 0 420) (.empty 0 421)
  (.empty 0 422) (.empty 0 423)) (.empty 1 424) (.empty 1 432) (.empty 1 440)) (.empty 2 448))

/-- Zero-hypothesis `UTblCompiles` certificate for `cdclUTbl`. -/
theorem cdclUTbl_compiles : UTblCompiles kissatModule 3 kissatSigs cdclUTbl :=
  utblCompiles_of_okAt cdclUTbl_okAt

end

end LeanQbe.T.Examples.Kissat.NvCdcl
