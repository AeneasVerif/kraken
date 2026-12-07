/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.NvTier2.Sigs
import LeanQbe.T.FlatLemmas

/-!
# CEC Tier-2 Leaf Certification Partition 3 (`Cec.NvTier2.UTblLeafC2`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.NvTier2

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples

public section

/-- `UFlat` for `kitten_solve` (id 311, `Kissat.Src.Kitten[14]`). -/
@[expose] def uf_311 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 928) (.load 8 (.var 0) (.call 297 [(.var 0)] (.let1 (.trunc
  .w32) (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2
  (.add .w64) (.var 6) (.imm 920) (.load 8 (.var 0) (.let2 (.shl .w32) (.var 3) (.imm 1) (.let2
  (.add .w32) (.imm 1280) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 4) (.var 0) (.let1 .id (.imm 21) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 2) (.var 0) (.load 4 (.var 0) (.let1 .id (.imm 23) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0) (.load 4 (.var 0) (.let1 .id (.imm 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 10) (.var 0) (.load 4 (.var 0) (.let1 .id (.imm
  32) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0) (.let2 (.add
  .w32) (.imm 32) (.var 11) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 18) (.var 0) (.let2 (.mul .w32) (.imm 2) (.var 15) (.let2 (.add .w32) (.imm 32)
  (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 23)
  (.var 0) (.let2 (.mul .w32) (.imm 4) (.var 20) (.let2 (.add .w32) (.imm 32) (.var 0) (.let1 .id
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.let2 (.mul
  .w32) (.imm 5) (.var 25) (.let2 (.add .w32) (.imm 32) (.var 0) (.let1 .id (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 33) (.var 0) (.let2 (.mul .w32) (.imm 6) (.var
  30) (.let2 (.add .w32) (.imm 32) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 38) (.var 0) (.let2 (.mul .w32) (.imm 9) (.var 35) (.let2 (.add
  .w32) (.imm 32) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 43) (.var 0) (.let2 (.mul .w32) (.imm 10) (.var 40) (.let2 (.add .w32) (.imm 32)
  (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 48)
  (.var 0) (.let2 (.mul .w32) (.imm 12) (.var 45) (.let2 (.add .w32) (.imm 32) (.var 0) (.let2
  (.lshr .w32) (.var 47) (.imm 1) (.let2 (.add .w32) (.var 1) (.var 0) (.let2 (.shl .w32) (.var
  45) (.imm 2) (.let2 (.add .w32) (.var 1) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 57) (.var 0) (.let1 .id (.var 50) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.let1 .id (.var 53) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.let2 (.shl .w32) (.var 60) (.imm 1) (.let1
  .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0) (.let1
  .id (.var 60) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.let2
  (.mul .w32) (.imm 3) (.var 67) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 3) (.var 0) (.let1 .id (.imm 9) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 77) (.var 0) (.load 4 (.var 0) (.group [(.let1 .id (.imm 4) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 82) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.cmp
  .ult .w32) (.var 0) (.var 3) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 56) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0)
  (.imm 1) (.let2 (.add .w32) (.var 6) (.imm 1) (.group [(.jump 1 [(.var 1), (.var 0), (.var 2)])]
  (.let1 .id (.var 2) (.let2 (.add .w64) (.var 46) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8)
  (.imm 0) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz
  (.var 0) (.let1 .id (.var 9) (.let2 (.add .w64) (.var 53) (.var 0) (.let1 (.trunc .w8) (.imm 0)
  (.store 1 (.var 0) (.var 1) (.let2 .xor (.var 12) (.imm 1) (.let1 .id (.var 0) (.let2 (.add
  .w64) (.var 57) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.let1 .id
  (.var 15) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 95) (.var 0) (.store 4
  (.imm 0) (.var 0) (.let1 .id (.var 18) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 94) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let1 .id (.imm 5) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 116) (.var 0) (.let1 .id (.imm 5) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 119) (.var 0) (.load 4 (.var 0) (.let2 (.add .w32)
  (.var 0) (.imm 1) (.store 4 (.var 0) (.var 5) (.group [(.jump 1 [(.var 1), (.var 0)])] (.let1
  .id (.var 29) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 95) (.var 0) (.load
  4 (.var 0) (.let2 (.cmp .ugt .w32) (.var 0) (.var 40) (.jnz (.var 0) (.let1 .id (.var 34) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 100) (.var 0) (.load 4 (.var 0) (.jump 0
  [(.var 38), (.var 0)]))))) (.jump 0 [(.var 42), (.var 41)]))))))))))))))))))))))))))))))))))
  (.jump 0 [(.var 16), (.var 15)])))))))))))))))) (.let1 .id (.imm 29) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 90) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.cmp .ult
  .w32) (.var 0) (.var 3) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 30) (.var 0) (.load 4 (.var 0) (.let2 (.add .w32) (.var 5) (.imm 1)
  (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 45) (.var 0)
  (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 32) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.group [(.jump 1
  [(.var 1), (.var 0), (.var 11)])] (.let1 .id (.var 1) (.let2 (.add .w64) (.var 62) (.var 0)
  (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2
  (.cmp .sgt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.var 8) (.let2 (.add .w64) (.var
  69) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.let2 .xor (.var 11)
  (.imm 1) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 73) (.var 0) (.let1 (.trunc .w8) (.imm 0)
  (.store 1 (.var 0) (.var 1) (.let1 .id (.var 14) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 111) (.var 0) (.store 4 (.imm 0) (.var 0) (.let1 .id (.var 17) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 110) (.var 0) (.store 4 (.imm 4294967295) (.var
  0) (.let1 .id (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 132) (.var
  0) (.let1 .id (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 135) (.var
  0) (.load 4 (.var 0) (.let2 (.add .w32) (.var 0) (.imm 1) (.store 4 (.var 0) (.var 5) (.group
  [(.jump 1 [(.var 1), (.var 0)])] (.let1 .id (.var 28) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 111) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32) (.var 0) (.var
  48) (.jnz (.var 0) (.let1 .id (.var 33) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 116) (.var 0) (.load 4 (.var 0) (.jump 0 [(.var 37), (.var 0)]))))) (.jump 0 [(.var 50),
  (.var 49)])))))))))))))))))))))))))))))))))) (.jump 0 [(.var 24), (.var
  23)])))))))))))))))))))))))) (.let1 .id (.imm 9) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 98) (.var 0) (.store 4 (.var 6) (.var 0) (.let1 .id (.imm 4) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 101) (.var 0) (.store 4 (.imm 0) (.var 0)
  (.let1 .id (.imm 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 104) (.var 0)
  (.store 4 (.imm 0) (.var 0) (.let1 .id (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 107) (.var 0) (.store 4 (.imm 0) (.var 0) (.let1 .id (.imm 18) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 110) (.var 0) (.store 4 (.imm 0) (.var 0)
  (.let1 .id (.imm 6) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 113) (.var 0)
  (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 .id (.imm 18)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 118) (.var 0) (.store 4 (.imm 20)
  (.var 0) (.ret [(.imm 20)]))))) (.let1 .id (.imm 26) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 118) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let1 .id (.imm 11) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 121) (.var 0) (.load 4 (.var 0) (.let1
  .id (.var 0) (.let2 (.sub .w64) (.imm 4294967295) (.var 0) (.group [(.let1 .id (.imm 12) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 128) (.var 0) (.store 4 (.var 3) (.var 0)
  (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 38) (.jnz (.var 0) (.let1 .id (.var 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 65) (.var 0) (.load 4 (.var 0) (.let2
  (.add .w32) (.var 5) (.imm 1) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 80) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 67) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2
  (.add .w64) (.var 96) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 1) (.let1 .id (.var
  1) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 [(.var
  15)]) (.let1 (.trunc .w8) (.imm 2) (.let1 .id (.var 5) (.let1 .id (.var 1) (.let2 (.cmp .eq
  .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.imm 26) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 157) (.var 0) (.call 308 [(.var 158), (.var 23)] (.store 4 (.var 0)
  (.var 1) (.let1 .id (.imm 6) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 161)
  (.var 0) (.store 4 (.imm 1) (.var 0) (.let1 .id (.imm 18) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 164) (.var 0) (.store 4 (.imm 20) (.var 0) (.ret [(.imm
  20)])))))))))))))) (.call 301 [(.var 155), (.var 11), (.var 20)] (.jump 0 [(.var
  19)])))))))))))))))))))))))))))) (.call 305 [(.var 131)] (.let2 (.cmp .ne .w32) (.var 0) (.imm
  4294967295) (.jnz (.var 0) (.let1 .id (.imm 26) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 135) (.var 0) (.call 308 [(.var 136), (.var 4)] (.store 4 (.var 0) (.var 1)
  (.let1 .id (.imm 6) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 139) (.var 0)
  (.store 4 (.imm 1) (.var 0) (.let1 .id (.imm 18) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 142) (.var 0) (.store 4 (.imm 20) (.var 0) (.ret [(.imm 20)]))))))))))))))
  (.let1 .id (.imm 15) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 135) (.var 0)
  (.load 4 (.var 0) (.let1 .id (.imm 19) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 139) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 154) (.imm 168) (.load 8 (.var 0)
  (.group [(.let2 (.add .w64) (.var 158) (.imm 168) (.store 8 (.var 1) (.var 0) (.let1 .id (.imm
  18) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 148) (.var 0) (.store 4 (.imm
  0) (.var 0) (.ret [(.imm 0)])))))))] (.group [(.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let2 (.sub .w64) (.var 1) (.imm 1) (.let2 (.cmp .ne .w32) (.var 3) (.imm 4294967295)
  (.jnz (.var 0) (.let1 .id (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  150) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2
  (.add .w64) (.var 166) (.imm 168) (.store 8 (.var 7) (.var 0) (.let1 .id (.imm 26) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 156) (.var 0) (.call 308 [(.var 157), (.var
  13)] (.store 4 (.var 0) (.var 1) (.let1 .id (.imm 6) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 160) (.var 0) (.store 4 (.imm 1) (.var 0) (.let1 .id (.imm 18) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 163) (.var 0) (.store 4 (.imm 20) (.var 0)
  (.ret [(.imm 20)])))))))))))))))) (.call 307 [(.var 153), (.var 9)] (.jnz (.var 0) (.call 305
  [(.var 154)] (.jump 0 [(.var 0), (.var 8)])) (.let2 (.add .w64) (.var 167) (.imm 168) (.store 8
  (.var 8) (.var 0) (.let1 .id (.imm 18) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 157) (.var 0) (.store 4 (.imm 0) (.var 0) (.ret [(.imm 0)]))))))))))))))) (.group [(.let1
  .id (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 151) (.var 0) (.load
  4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 167)
  (.imm 168) (.store 8 (.var 8) (.var 0) (.let1 .id (.imm 18) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 157) (.var 0) (.store 4 (.imm 10) (.var 0) (.ret [(.imm 10)])))))))
  (.let1 .id (.imm 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 156) (.var 0)
  (.load 4 (.var 0) (.let2 (.cmp .uge .w32) (.var 0) (.var 32) (.jnz (.var 0) (.jump 2 [(.var 15),
  (.var 12)]) (.let2 (.cmp .ne .w32) (.var 10) (.imm 4294967295) (.jnz (.var 0) (.let1 .id (.imm
  2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 162) (.var 0) (.let1 .id (.imm
  2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 165) (.var 0) (.load 4 (.var 0)
  (.let2 (.add .w32) (.var 0) (.imm 1) (.store 4 (.var 0) (.var 5) (.call 301 [(.var 168), (.var
  19), (.imm 4294967295)] (.call 305 [(.var 168)] (.jump 1 [(.var 0), (.var 22)]))))))))))))
  (.let1 .id (.imm 9) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 162) (.var 0)
  (.load 4 (.var 0) (.group [(.group [(.group [(.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 186) (.imm 168) (.store 8 (.var 27) (.var 0) (.let1 .id
  (.imm 18) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 176) (.var 0) (.store 4
  (.imm 10) (.var 0) (.ret [(.imm 10)]))))))) (.let1 .id (.imm 9) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 175) (.var 0) (.store 4 (.var 4) (.var 0) (.let1 .id (.var 4)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 139) (.var 0) (.load 4 (.var 0)
  (.let2 .xor (.var 0) (.var 39) (.let2 .and (.var 0) (.imm 1) (.let1 .id (.imm 2) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 184) (.var 0) (.let1 .id (.imm 2) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 187) (.var 0) (.load 4 (.var 0) (.let2 (.add
  .w32) (.var 0) (.imm 1) (.store 4 (.var 0) (.var 5) (.let2 (.shl .w32) (.var 18) (.imm 1) (.let2
  .or (.var 0) (.var 9) (.call 301 [(.var 192), (.var 0), (.imm 4294967295)] (.call 305 [(.var
  192)] (.jump 4 [(.var 0), (.var 46)]))))))))))))))))))))))))))] (.let2 (.cmp .eq .w32) (.var 1)
  (.imm 4294967295) (.jnz (.var 0) (.group [(.jump 1 [(.var 1), (.var 0)])] (.group [(.let2 (.cmp
  .ult .w32) (.var 0) (.var 160) (.jnz (.var 0) (.let2 (.shl .w32) (.var 1) (.imm 1) (.let1 .id
  (.var 0) (.let2 (.add .w64) (.var 126) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0)
  (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0)
  (.jump 1 [(.var 9), (.var 9)]) (.let2 (.add .w32) (.var 9) (.imm 1) (.jump 0 [(.var
  0)]))))))))))) (.jump 1 [(.var 1), (.var 4)])))] (.jump 0 [(.imm 0)]))) (.jump 0 [(.var 3),
  (.var 2)]))))] (.let2 (.cmp .eq .w32) (.var 1) (.imm 4294967295) (.jnz (.var 0) (.let1 .id (.imm
  8) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 170) (.var 0) (.load 4 (.var 0)
  (.group [(.jump 1 [(.var 2), (.var 1), (.var 0)])] (.group [(.let2 (.cmp .ult .w32) (.var 1)
  (.var 162) (.jnz (.var 0) (.let2 (.cmp .ult .w32) (.var 1) (.var 163) (.jnz (.var 0) (.let2
  (.shl .w32) (.var 3) (.imm 1) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 129) (.var 0) (.load
  1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq
  .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 1 [(.var 11), (.var 11), (.var 10)]) (.let1 .id
  (.var 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 162) (.var 0) (.load 4
  (.var 0) (.let2 (.add .w32) (.var 14) (.imm 1) (.jump 0 [(.var 1), (.var 0)])))))))))))))))
  (.jump 1 [(.var 3), (.var 10), (.var 2)]))) (.jump 1 [(.var 2), (.var 9), (.var 1)])))] (.jump 0
  [(.var 0), (.imm 0)]))))))) (.jump 0 [(.var 3), (.var 2), (.var 1)]))))] (.group [(.let2 (.cmp
  .ult .w32) (.var 1) (.var 154) (.jnz (.var 0) (.let2 (.cmp .ult .w32) (.var 1) (.var 155) (.jnz
  (.var 0) (.let2 (.shl .w32) (.var 3) (.imm 1) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 121)
  (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 1) (.let1 .id (.var 1)
  (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 1 [(.var 11), (.var 11), (.var
  10)]) (.let1 .id (.var 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 154)
  (.var 0) (.load 4 (.var 0) (.let2 (.add .w32) (.var 14) (.imm 1) (.jump 0 [(.var 1), (.var
  0)]))))))))))))))) (.jump 1 [(.var 3), (.imm 4294967295), (.var 2)]))) (.jump 1 [(.var 2), (.imm
  4294967295), (.var 1)])))] (.jump 0 [(.var 0), (.imm 0)])))))))))))))))))))))] (.group [(.let1
  .id (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 150) (.var 0) (.load
  4 (.var 0) (.let2 (.cmp .ult .w32) (.var 0) (.var 15) (.jnz (.var 0) (.let1 .id (.imm 2) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 155) (.var 0) (.load 4 (.var 0) (.let1
  .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 115) (.var 0) (.load
  4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 113) (.var 0) (.load 1 (.var 0) (.let1
  (.trunc .w8) (.imm 2) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1)
  (.var 0) (.jnz (.var 0) (.let1 .id (.imm 26) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 170) (.var 0) (.call 309 [(.var 171), (.var 10)] (.store 4 (.var 0) (.var 1) (.let2
  (.add .w64) (.var 185) (.imm 168) (.store 8 (.var 26) (.var 0) (.let1 .id (.imm 18) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 175) (.var 0) (.store 4 (.imm 20) (.var 0)
  (.ret [(.imm 20)])))))))))))) (.let1 (.trunc .w8) (.imm 1) (.let1 .id (.var 5) (.let1 .id (.var
  1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.imm 2) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 174) (.var 0) (.let1 .id (.imm 2) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 177) (.var 0) (.load 4 (.var 0) (.let2 (.add
  .w32) (.var 0) (.imm 1) (.store 4 (.var 0) (.var 5) (.jump 0 [])))))))))) (.jump 1 [(.var
  11)])))))))))))))))))))))) (.jump 1 [(.imm 4294967295)])))))))] (.jump 0 [])))))) (.jump 1
  [(.var 2), (.var 1)])))] (.jump 0 [(.var 11), (.var 0)]))))))))))))))))))] (.jump 0 [(.imm
  0)]))))))] (.let2 (.cmp .uge .w64) (.var 137) (.var 0) (.jnz (.var 0) (.jump 0 [(.imm
  4294967295)]) (.let2 (.add .w64) (.var 2) (.var 138) (.let1 (.trunc .w32) (.var 0) (.jump 0
  [(.var 0)]))))))))))))))))))))))))))))))))))))))))))))] (.jump 0 [(.var 7), (.var 6), (.imm
  0)]))))))))] (.jump 0 [(.var 5), (.var 4), (.imm 0)]))))))] (.let2 (.cmp .ult .w32) (.var 0)
  (.var 67) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 53) (.var 0) (.load 4 (.var 0) (.jump 0 [(.var 0)]))))) (.jump 0 [(.imm
  0)])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  )))

theorem ok_311 : UTblOkAt cecRawMod cecSigs 0 311 (.leaf uf_311) :=
  utbl_leaf_of_kissat_src (localIdx := 14) Kissat.NvCdcl.mem_of_Kitten rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_preprocess` (id 413, `Kissat.Src.Search[0]`). -/
@[expose] def uf_413 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 3) (.imm 168) (.load 8 (.var 0)
  (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64)
  (.var 6) (.imm 600) (.load 8 (.var 0) (.call 206 [(.var 8)] (.let2 (.add .w64) (.var 9) (.imm
  600) (.store 8 (.var 2) (.var 0) (.let2 (.cmp .eq .w64) (.var 1) (.imm 20) (.jnz (.var 0) (.ret
  [(.var 2)]) (.let2 (.cmp .eq .w64) (.var 2) (.imm 10) (.jnz (.var 0) (.ret [(.var 3)]) (.let2
  (.add .w64) (.var 12) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.ret [(.imm 20)]) (.call 123 [(.var 15)] (.let2 (.cmp .eq .w64) (.var 0) (.imm
  1) (.jnz (.var 0) (.ret [(.imm 20)]) (.let2 (.add .w64) (.var 17) (.imm 760) (.load 8 (.var 0)
  (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64)
  (.var 20) (.imm 168) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 23) (.imm 64) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 25) (.imm 80) (.load 8 (.var 0) (.group [(.let2 (.add .w64) (.var 29) (.imm 776) (.load 8
  (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0) (.group [(.let2 (.add .w64)
  (.var 4) (.imm 1) (.jump 1 [(.var 1), (.var 0)]))] (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2
  (.add .w64) (.var 6) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 8) (.var 0) (.let2 (.add
  .w64) (.var 13) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32)
  (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var
  0) (.let2 (.add .w64) (.var 16) (.imm 1) (.jump 0 [(.var 0)])) (.jump 0 [(.var 16)]))))))))))
  (.jump 0 [(.var 8)]))))))) (.group [(.group [(.let2 (.add .w64) (.var 32) (.imm 1024) (.load 8
  (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 20)]) (.let2 (.add
  .w64) (.var 35) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 38) (.imm 792) (.load 8 (.var 0) (.let2
  (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 10)]) (.call 28 [(.var 41), (.imm
  100)] (.let2 (.add .w64) (.var 42) (.imm 976) (.store 8 (.var 1) (.var 0) (.call 28 [(.var 43),
  (.imm 500)] (.let2 (.add .w64) (.var 44) (.imm 992) (.store 8 (.var 1) (.var 0) (.call 398
  [(.var 45), (.imm 1)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.ret [(.imm
  20)]) (.let2 (.add .w64) (.var 47) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0)
  (.imm 0) (.jnz (.var 0) (.ret [(.imm 20)]) (.let2 (.add .w64) (.var 50) (.imm 760) (.load 8
  (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add
  .w64) (.var 53) (.imm 168) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 56) (.imm 1024) (.load 8 (.var 0) (.let2
  (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 20)]) (.let2 (.add .w64) (.var 59)
  (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret
  [(.imm 0)]) (.let2 (.add .w64) (.var 62) (.imm 792) (.load 8 (.var 0) (.let2 (.cmp .eq .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 10)]) (.call 28 [(.var 65), (.imm 100)] (.let2
  (.add .w64) (.var 66) (.imm 976) (.store 8 (.var 1) (.var 0) (.call 28 [(.var 67), (.imm 500)]
  (.let2 (.add .w64) (.var 68) (.imm 992) (.store 8 (.var 1) (.var 0) (.ret [(.imm
  1)]))))))))))))))))))))))))))))))))))))))))))))))))))))] (.group [(.let2 (.add .w64) (.var 32)
  (.imm 792) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 162
  [(.var 35)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.ret [(.imm 20)]) (.let2
  (.cmp .ne .w64) (.var 1) (.imm 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.jump 1 [])))))) (.jump 1
  [])))))] (.let2 (.add .w64) (.var 32) (.imm 144) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var
  0) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.let2 (.cmp .ugt .w64) (.var 7) (.imm 0) (.jnz (.var 0)
  (.jump 0 []) (.jump 1 [])))))))))] (.group [(.group [(.let2 (.add .w64) (.var 32) (.imm 512)
  (.store 8 (.imm 0) (.var 0) (.jump 2 [])))] (.group [(.jnz (.imm 1) (.call 149 [(.var 32)]
  (.let2 (.cmp .eq .w64) (.var 0) (.imm 2) (.jnz (.var 0) (.ret [(.imm 20)]) (.let2 (.cmp .eq
  .w64) (.var 1) (.imm 3) (.jnz (.var 0) (.jump 1 []) (.let2 (.add .w64) (.var 35) (.imm 760)
  (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 1 []) (.call
  123 [(.var 38)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.ret [(.imm 20)])
  (.let2 (.cmp .eq .w64) (.var 1) (.imm 2) (.jnz (.var 0) (.jump 1 []) (.let2 (.cmp .eq .w64)
  (.var 8) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 42) (.imm 152) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 44) (.imm 144) (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 2) (.var
  0) (.jnz (.var 0) (.jump 1 []) (.jump 0 []))))))) (.jump 0 []))))))))))))))))) (.jump 1 []))]
  (.jump 0 [])))] (.let2 (.add .w64) (.var 32) (.imm 512) (.load 8 (.var 0) (.let2 (.cmp .ugt
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.let2 (.add .w64) (.var 35) (.imm 144)
  (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.let2
  (.cmp .ugt .w64) (.var 10) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.jump 1 [])))))))))))))))))]
  (.jump 0 [(.imm 0), (.imm 0)]))))))))))))))))))))))))))))))))))))))

theorem ok_413 : UTblOkAt cecRawMod cecSigs 0 413 (.leaf uf_413) :=
  utbl_leaf_of_kissat_src (localIdx := 0) Kissat.NvCdcl.mem_of_Search rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_solve_bytes_seeded` (id 416, `Kissat.Src.Search[3]`). -/
@[expose] def uf_416 : UFlat :=
  (.let2 (.cmp .eq .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .eq .w64)
  (.var 6) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .eq .w64) (.var 5) (.imm 0)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 (.not .w64) (.imm 0) (.let2 (.sub .w64) (.var 0) (.var
  9) (.let2 (.cmp .ugt .w64) (.var 9) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 (.not .w64)
  (.imm 0) (.let2 (.sub .w64) (.var 0) (.var 10) (.let2 (.cmp .ugt .w64) (.var 10) (.var 0) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.let2 .and (.var 12) (.imm 7) (.let2 (.sub .w64) (.imm 8) (.var 0)
  (.let2 .and (.var 0) (.imm 7) (.let2 (.add .w64) (.var 0) (.imm 3456) (.let2 (.cmp .ult .w64)
  (.var 15) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 17) (.var 2) (.let2
  (.sub .w64) (.var 17) (.var 3) (.let2 (.add .w64) (.var 21) (.var 20) (.call 115 [(.var 22),
  (.var 0), (.var 2), (.var 1), (.var 18)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.call 130 [(.var 1), (.var 2)] (.let2 (.cmp .ne .w64) (.var 0) (.imm 1) (.jnz
  (.var 0) (.ret [(.var 1)]) (.load 8 (.var 3) (.call 413 [(.var 4)] (.let2 (.cmp .eq .w64) (.var
  0) (.imm 20) (.jnz (.var 0) (.ret [(.imm 20)]) (.group [(.let2 (.cmp .eq .w64) (.var 0) (.imm
  10) (.jnz (.var 0) (.call 202 [(.var 8)] (.store 8 (.var 4) (.var 8) (.let2 (.add .w64) (.var 8)
  (.imm 768) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.var 6) (.let2 (.add .w64) (.var 11)
  (.imm 784) (.store 8 (.var 1) (.var 0) (.let1 (.sext .w32 .w64) (.imm 63) (.let2 (.lshr .w64)
  (.var 31) (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 15) (.imm 64) (.load 8 (.var 0) (.call 23 [(.var 40), (.var 18), (.var 17), (.var 0),
  (.var 13)] (.group [(.ret [(.var 0)])] (.let2 (.cmp .eq .w64) (.var 0) (.imm 1) (.jnz (.var 0)
  (.jump 0 [(.imm 10)]) (.jump 0 [(.imm 0)]))))))) (.ret [(.imm 10)])))))))))))) (.ret [(.var
  1)])))] (.let2 (.cmp .eq .w64) (.var 1) (.imm 10) (.jnz (.var 0) (.jump 0 [(.imm 10)]) (.group
  [(.jump 1 [(.var 0)])] (.let2 (.cmp .ne .w64) (.var 2) (.imm 0) (.jnz (.var 0) (.let2 .and (.var
  26) (.imm 4294967295) (.let2 (.add .w64) (.var 9) (.imm 944) (.store 8 (.var 1) (.var 0) (.call
  415 [(.var 10)] (.jump 0 [(.var 0)]))))) (.jump 0 [(.imm
  0)]))))))))))))))))))))))))))))))))))))))))

theorem ok_416 : UTblOkAt cecRawMod cecSigs 0 416 (.leaf uf_416) :=
  utbl_leaf_of_kissat_src (localIdx := 3) Kissat.NvCdcl.mem_of_Search rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_solve_bytes` (id 417, `Kissat.Src.Search[4]`). -/
@[expose] def uf_417 : UFlat :=
  (.call 416 [(.var 4), (.var 3), (.var 2), (.var 1), (.var 0), (.imm 0)] (.ret [(.var 0)]))

theorem ok_417 : UTblOkAt cecRawMod cecSigs 0 417 (.leaf uf_417) :=
  utbl_leaf_of_kissat_src (localIdx := 4) Kissat.NvCdcl.mem_of_Search rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_hash_pair` (id 422, `Bitblast.Src.Aig[0]`). -/
@[expose] def uf_422 : UFlat :=
  (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 2654435761) (.let1 .id (.var 2) (.let2
  (.mul .w64) (.var 0) (.imm 2246822519) (.let2 .xor (.var 2) (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 16) (.let2 (.lshr .w64) (.var 1) (.var 0) (.let2 .xor (.var 2) (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 73244475) (.let1 (.sext .w32 .w64) (.imm 16) (.let2 (.lshr .w64) (.var 1) (.var
  0) (.let2 .xor (.var 2) (.var 0) (.let1 (.trunc .w32) (.var 0) (.ret [(.var 0)]))))))))))))))

theorem ok_422 : UTblOkAt cecRawMod cecSigs 0 422 (.leaf uf_422) :=
  utbl_leaf_of_bb_src (localIdx := 0) mem_bbCore_of_Aig rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_dec_len` (id 434, `Bitblast.Src.Tseitin[1]`). -/
@[expose] def uf_434 : UFlat :=
  (.let2 (.cmp .ult .w32) (.var 0) (.imm 10) (.jnz (.var 0) (.ret [(.imm 1)]) (.group [(.let2
  (.cmp .ugt .w32) (.var 1) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 1) (.imm 1) (.let2D
  .udiv (.var 3) (.imm 10) (.jump 0 [(.var 0), (.var 1)]))) (.ret [(.var 1)])))] (.jump 0 [(.var
  1), (.imm 0)]))))

theorem ok_434 : UTblOkAt cecRawMod cecSigs 0 434 (.leaf uf_434) :=
  utbl_leaf_of_bb_src (localIdx := 1) mem_bbCore_of_Tseitin rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_lit_bytes` (id 435, `Bitblast.Src.Tseitin[2]`). -/
@[expose] def uf_435 : UFlat :=
  (.let2 .and (.var 0) (.imm 1) (.let1 .id (.var 0) (.let2 (.lshr .w32) (.var 2) (.imm 1) (.let2
  (.add .w32) (.var 0) (.imm 1) (.call 434 [(.var 0)] (.let2 (.add .w64) (.var 3) (.var 0) (.let2
  (.add .w64) (.var 0) (.imm 1) (.ret [(.var 0)]))))))))

theorem ok_435 : UTblOkAt cecRawMod cecSigs 0 435 (.leaf uf_435) :=
  utbl_leaf_of_bb_src (localIdx := 2) mem_bbCore_of_Tseitin rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_write_dec` (id 436, `Bitblast.Src.Tseitin[3]`). -/
@[expose] def uf_436 : UFlat :=
  (.call 434 [(.var 0)] (.let2 (.add .w64) (.var 2) (.var 0) (.let2 (.cmp .eq .w32) (.var 2) (.imm
  0) (.jnz (.var 0) (.let1 (.trunc .w8) (.imm 48) (.store 1 (.var 0) (.var 5) (.ret [(.var 2)])))
  (.group [(.let2 (.cmp .ugt .w32) (.var 1) (.imm 0) (.jnz (.var 0) (.let2 (.sub .w64) (.var 1)
  (.imm 1) (.let2D .urem (.var 3) (.imm 10) (.let2 (.add .w32) (.imm 48) (.var 0) (.let1 (.trunc
  .w8) (.var 0) (.store 1 (.var 0) (.var 3) (.let2D .udiv (.var 6) (.imm 10) (.jump 0 [(.var 0),
  (.var 4)]))))))) (.ret [(.var 4)])))] (.jump 0 [(.var 3), (.var 1)]))))))

theorem ok_436 : UTblOkAt cecRawMod cecSigs 0 436 (.leaf uf_436) :=
  utbl_leaf_of_bb_src (localIdx := 3) mem_bbCore_of_Tseitin rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_write_lit` (id 437, `Bitblast.Src.Tseitin[4]`). -/
@[expose] def uf_437 : UFlat :=
  (.group [(.let2 (.lshr .w32) (.var 1) (.imm 1) (.let2 (.add .w32) (.var 0) (.imm 1) (.call 436
  [(.var 2), (.var 0)] (.let1 (.trunc .w8) (.imm 32) (.store 1 (.var 0) (.var 1) (.let2 (.add
  .w64) (.var 1) (.imm 1) (.ret [(.var 0)])))))))] (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne
  .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 (.trunc .w8) (.imm 45) (.store 1 (.var 0) (.var 4)
  (.let2 (.add .w64) (.var 4) (.imm 1) (.jump 0 [(.var 0)])))) (.jump 0 [(.var 3)])))))

theorem ok_437 : UTblOkAt cecRawMod cecSigs 0 437 (.leaf uf_437) :=
  utbl_leaf_of_bb_src (localIdx := 4) mem_bbCore_of_Tseitin rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_write_dimacs_hdr` (id 438, `Bitblast.Src.Tseitin[5]`). -/
@[expose] def uf_438 : UFlat :=
  (.let1 (.trunc .w8) (.imm 112) (.store 1 (.var 0) (.var 3) (.let2 (.add .w64) (.var 3) (.imm 1)
  (.let1 (.trunc .w8) (.imm 32) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 5) (.imm 2)
  (.let1 (.trunc .w8) (.imm 99) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 7) (.imm 3)
  (.let1 (.trunc .w8) (.imm 110) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 9) (.imm 4)
  (.let1 (.trunc .w8) (.imm 102) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 11) (.imm 5)
  (.let1 (.trunc .w8) (.imm 32) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 13) (.imm 6)
  (.call 436 [(.var 0), (.var 13)] (.let1 (.trunc .w8) (.imm 32) (.store 1 (.var 0) (.var 1)
  (.let2 (.add .w64) (.var 1) (.imm 1) (.call 436 [(.var 0), (.var 15)] (.let1 (.trunc .w8) (.imm
  10) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 1) (.imm 1) (.ret [(.var
  0)])))))))))))))))))))))))))))

theorem ok_438 : UTblOkAt cecRawMod cecSigs 0 438 (.leaf uf_438) :=
  utbl_leaf_of_bb_src (localIdx := 5) mem_bbCore_of_Tseitin rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_write_clause_end` (id 439, `Bitblast.Src.Tseitin[6]`). -/
@[expose] def uf_439 : UFlat :=
  (.let1 (.trunc .w8) (.imm 48) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 1) (.imm 1)
  (.let1 (.trunc .w8) (.imm 10) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 3) (.imm 2)
  (.ret [(.var 0)])))))))

theorem ok_439 : UTblOkAt cecRawMod cecSigs 0 439 (.leaf uf_439) :=
  utbl_leaf_of_bb_src (localIdx := 6) mem_bbCore_of_Tseitin rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `cec_rd32` (id 481, `Cec.Src.Header[0]`). -/
@[expose] def uf_481 : UFlat :=
  (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.add .w64) (.var 1) (.var 0) (.load 1 (.var 0) (.let1
  .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.add .w64) (.var 5) (.var 0) (.load 1
  (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.add .w64) (.var 9) (.var
  0) (.load 1 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.add .w64)
  (.var 13) (.var 0) (.load 1 (.var 0) (.let1 .id (.var 0) (.let2 (.shl .w32) (.var 8) (.imm 8)
  (.let2 .or (.var 13) (.var 0) (.let2 (.shl .w32) (.var 6) (.imm 16) (.let2 .or (.var 1) (.var 0)
  (.let2 (.shl .w32) (.var 4) (.imm 24) (.let2 .or (.var 1) (.var 0) (.ret [(.var
  0)])))))))))))))))))))))))

theorem ok_481 : UTblOkAt cecRawMod cecSigs 0 481 (.leaf uf_481) :=
  utbl_leaf_of_cec_src (localIdx := 0) mem_cec_of_Header rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_rd32_at` (id 482, `Cec.Src.Header[1]`). -/
@[expose] def uf_482 : UFlat :=
  (.let2 (.cmp .ugt .w64) (.var 1) (.var 0) (.jnz (.var 0) (.ret [(.imm 0), (.imm 0)]) (.let2
  (.sub .w64) (.var 1) (.var 2) (.let2 (.cmp .ult .w64) (.var 0) (.imm 4) (.jnz (.var 0) (.ret
  [(.imm 0), (.imm 0)]) (.call 481 [(.var 4)] (.ret [(.imm 1), (.var 0)])))))))

theorem ok_482 : UTblOkAt cecRawMod cecSigs 0 482 (.leaf uf_482) :=
  utbl_leaf_of_cec_src (localIdx := 1) mem_cec_of_Header rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_next_u32` (id 483, `Cec.Src.Header[2]`). -/
@[expose] def uf_483 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 24) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 32)
  (.load 8 (.var 0) (.call 482 [(.var 2), (.var 0)] (.jnz (.var 1) (.let2 (.add .w64) (.var 6)
  (.imm 24) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 9)
  (.imm 24) (.store 8 (.var 1) (.var 0) (.ret [(.imm 1), (.var 4)])))))) (.ret [(.imm 0), (.imm
  0)])))))))

theorem ok_483 : UTblOkAt cecRawMod cecSigs 0 483 (.leaf uf_483) :=
  utbl_leaf_of_cec_src (localIdx := 2) mem_cec_of_Header rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_hint_u32` (id 484, `Cec.Src.Header[3]`). -/
@[expose] def uf_484 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 48) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 56)
  (.load 8 (.var 0) (.call 482 [(.var 2), (.var 0)] (.jnz (.var 1) (.let2 (.add .w64) (.var 6)
  (.imm 48) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 9)
  (.imm 48) (.store 8 (.var 1) (.var 0) (.ret [(.imm 1), (.var 4)])))))) (.ret [(.imm 0), (.imm
  0)])))))))

theorem ok_484 : UTblOkAt cecRawMod cecSigs 0 484 (.leaf uf_484) :=
  utbl_leaf_of_cec_src (localIdx := 3) mem_cec_of_Header rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_subst_lit` (id 485, `Cec.Src.Header[4]`). -/
@[expose] def uf_485 : UFlat :=
  (.let2 (.lshr .w32) (.var 0) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 4) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 5) (.imm 1) (.let2 .xor
  (.var 1) (.var 0) (.ret [(.var 0)]))))))))

theorem ok_485 : UTblOkAt cecRawMod cecSigs 0 485 (.leaf uf_485) :=
  utbl_leaf_of_cec_src (localIdx := 4) mem_cec_of_Header rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_read_cone` (id 486, `Cec.Src.Header[5]`). -/
@[expose] def uf_486 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 208) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32) (.var 2) (.var
  0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 4) (.imm 120) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 6) (.imm 184) (.load 4 (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var
  2) (.var 11) (.jnz (.var 0) (.call 484 [(.var 13)] (.jnz (.var 1) (.let2 (.cmp .ule .w32) (.var
  0) (.var 6) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 16) (.imm 208) (.load 4
  (.var 0) (.let2 (.cmp .uge .w32) (.var 3) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id
  (.var 9) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.store 4
  (.var 7) (.var 0) (.let2 (.add .w32) (.var 12) (.imm 1) (.jump 0 [(.var 8), (.var 0), (.var 9),
  (.var 8)])))))))))))) (.ret [(.imm 0)]))) (.ret [(.imm 1)])))] (.jump 0 [(.var 0), (.imm 0),
  (.imm 0), (.imm 0)]))))))))))

theorem ok_486 : UTblOkAt cecRawMod cecSigs 0 486 (.leaf uf_486) :=
  utbl_leaf_of_cec_src (localIdx := 5) mem_cec_of_Header rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_mk_and` (id 487, `Cec.Src.AigStrash[0]`). -/
@[expose] def uf_487 : UFlat :=
  (.let2 (.lshr .w32) (.var 1) (.imm 1) (.let2 (.add .w64) (.var 3) (.imm 208) (.load 4 (.var 0)
  (.let2 (.cmp .uge .w32) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 4294967295)]) (.let2
  (.lshr .w32) (.var 4) (.imm 1) (.let2 (.add .w64) (.var 7) (.imm 208) (.load 4 (.var 0) (.let2
  (.cmp .uge .w32) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 4294967295)]) (.let2 (.cmp .eq
  .w32) (.var 9) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .eq .w32) (.var 9) (.imm
  0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .eq .w32) (.var 11) (.imm 1) (.jnz (.var 0)
  (.ret [(.var 11)]) (.let2 (.cmp .eq .w32) (.var 11) (.imm 1) (.jnz (.var 0) (.ret [(.var 13)])
  (.let2 (.cmp .eq .w32) (.var 13) (.var 12) (.jnz (.var 0) (.ret [(.var 14)]) (.let2 .xor (.var
  13) (.imm 1) (.let2 (.cmp .eq .w32) (.var 15) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.group
  [(.let1 .id (.var 1) (.let1 .id (.var 1) (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.shl .w64)
  (.var 1) (.var 0) (.let2 .or (.var 3) (.var 0) (.let2 (.add .w64) (.var 24) (.imm 88) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 26) (.imm 72) (.load 8 (.var 0) (.let2 (.add .w64) (.var 28)
  (.imm 216) (.load 4 (.var 0) (.let2 (.sub .w32) (.var 0) (.imm 1) (.call 422 [(.var 13), (.var
  12)] (.let2 .and (.var 0) (.var 1) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 5) (.jnz
  (.var 0) (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 12)
  (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 41) (.imm 208) (.load 4 (.var 0) (.let2 (.add .w64) (.var 43) (.imm
  212) (.load 4 (.var 0) (.let2 (.cmp .uge .w32) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm
  4294967295)]) (.let2 (.add .w64) (.var 46) (.imm 208) (.load 4 (.var 0) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 22) (.var 0) (.store 8 (.var 27)
  (.var 0) (.let2 (.add .w32) (.var 3) (.imm 1) (.let2 (.add .w64) (.var 52) (.imm 208) (.store 4
  (.var 1) (.var 0) (.let1 .id (.var 19) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 29) (.var 0) (.store 4 (.var 8) (.var 0) (.let2 (.mul .w32) (.var 8) (.imm 2) (.ret [(.var
  0)]))))))))))))))))))))) (.group [(.let2 (.add .w32) (.var 7) (.imm 1) (.let2 .and (.var 0)
  (.var 11) (.let2 (.add .w32) (.var 8) (.imm 1) (.jump 1 [(.var 1), (.var 0)]))))] (.let2 (.add
  .w64) (.var 41) (.imm 184) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32) (.var 3) (.var 0) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 44) (.imm 208) (.load 4 (.var 0) (.let2 (.cmp .ult .w32) (.var
  6) (.var 0) (.jnz (.var 0) (.let1 .id (.var 7) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add
  .w64) (.var 21) (.var 0) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.var 27) (.jnz (.var
  0) (.let2 (.mul .w32) (.var 12) (.imm 2) (.ret [(.var 0)])) (.jump 0 []))))))) (.jump 0 [])))))
  (.jump 0 [])))))))))))) (.ret [(.imm 4294967295)])))] (.jump 0 [(.var 0), (.imm
  0)]))))))))))))))))] (.let2 (.cmp .ugt .w32) (.var 16) (.var 15) (.jnz (.var 0) (.jump 0 [(.var
  16), (.var 17)]) (.jump 0 [(.var 17), (.var 16)])))))))))))))))))))))))))))

theorem ok_487 : UTblOkAt cecRawMod cecSigs 0 487 (.leaf uf_487) :=
  utbl_leaf_of_cec_src (localIdx := 0) mem_cec_of_AigStrash rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_aig_xor` (id 488, `Cec.Src.AigStrash[1]`). -/
@[expose] def uf_488 : UFlat :=
  (.call 487 [(.var 2), (.var 1), (.var 0)] (.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295)
  (.jnz (.var 0) (.ret [(.imm 4294967295)]) (.let2 .xor (.var 3) (.imm 1) (.let2 .xor (.var 3)
  (.imm 1) (.call 487 [(.var 6), (.var 1), (.var 0)] (.let2 (.cmp .eq .w32) (.var 0) (.imm
  4294967295) (.jnz (.var 0) (.ret [(.imm 4294967295)]) (.let2 .xor (.var 5) (.imm 1) (.let2 .xor
  (.var 2) (.imm 1) (.call 487 [(.var 10), (.var 1), (.var 0)] (.ret [(.var 0)]))))))))))))

theorem ok_488 : UTblOkAt cecRawMod cecSigs 0 488 (.leaf uf_488) :=
  utbl_leaf_of_cec_src (localIdx := 1) mem_cec_of_AigStrash rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_aig_or` (id 489, `Cec.Src.AigStrash[2]`). -/
@[expose] def uf_489 : UFlat :=
  (.let2 .xor (.var 1) (.imm 1) (.let2 .xor (.var 1) (.imm 1) (.call 487 [(.var 4), (.var 1),
  (.var 0)] (.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.ret [(.imm
  4294967295)]) (.let2 .xor (.var 1) (.imm 1) (.ret [(.var 0)])))))))

theorem ok_489 : UTblOkAt cecRawMod cecSigs 0 489 (.leaf uf_489) :=
  utbl_leaf_of_cec_src (localIdx := 2) mem_cec_of_AigStrash rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_strash_step` (id 490, `Cec.Src.AigStrash[3]`). -/
@[expose] def uf_490 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 204) (.load 4 (.var 0) (.let2 (.cmp .ult .w32) (.var 2) (.var
  0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 4) (.imm 192) (.load 4 (.var 0)
  (.let2 (.cmp .ugt .w32) (.var 5) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64)
  (.var 7) (.imm 64) (.load 8 (.var 0) (.let2 (.add .w64) (.var 9) (.imm 80) (.load 8 (.var 0)
  (.group [(.let2 (.add .w64) (.var 11) (.imm 204) (.load 4 (.var 0) (.let2 (.cmp .ult .w32) (.var
  0) (.var 12) (.jnz (.var 0) (.let2 (.add .w64) (.var 14) (.imm 204) (.load 4 (.var 0) (.let1 .id
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 9) (.var 0) (.load 8
  (.var 0) (.let2 .and (.var 0) (.imm 4294967295) (.let1 (.trunc .w32) (.var 0) (.let1 (.sext .w32
  .w64) (.imm 32) (.let2 (.lshr .w64) (.var 3) (.var 0) (.let1 (.trunc .w32) (.var 0) (.call 485
  [(.var 14), (.var 3)] (.call 485 [(.var 15), (.var 1)] (.call 487 [(.var 27), (.var 1), (.var
  0)] (.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1
  .id (.var 13) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0) (.store
  4 (.var 4) (.var 0) (.let2 (.add .w32) (.var 16) (.imm 1) (.let2 (.add .w64) (.var 33) (.imm
  204) (.store 4 (.var 1) (.var 0) (.jump 0 [])))))))))))))))))))))))) (.ret [(.imm 1)])))))]
  (.jump 0 []))))))))))))))

theorem ok_490 : UTblOkAt cecRawMod cecSigs 0 490 (.leaf uf_490) :=
  utbl_leaf_of_cec_src (localIdx := 3) mem_cec_of_AigStrash rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_map_local` (id 491, `Cec.Src.ConeSat[0]`). -/
@[expose] def uf_491 : UFlat :=
  (.let2 (.lshr .w32) (.var 1) (.imm 1) (.let2 (.add .w64) (.var 3) (.imm 104) (.load 8 (.var 0)
  (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0)
  (.load 4 (.var 0) (.group [(.let2 (.shl .w32) (.var 0) (.imm 1) (.let2 .and (.var 11) (.imm 1)
  (.let2 .or (.var 1) (.var 0) (.ret [(.var 0), (.var 4)]))))] (.let2 (.cmp .eq .w32) (.var 0)
  (.imm 4294967295) (.jnz (.var 0) (.let1 .id (.var 7) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 7) (.var 0) (.store 4 (.var 11) (.var 0) (.let2 (.add .w64) (.var 13) (.imm
  112) (.load 8 (.var 0) (.let1 .id (.var 13) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 2) (.var 0) (.store 4 (.var 15) (.var 0) (.let2 (.add .w32) (.var 16) (.imm 1)
  (.jump 0 [(.var 0), (.var 17)])))))))))))) (.jump 0 [(.var 8), (.var 1)])))))))))))

theorem ok_491 : UTblOkAt cecRawMod cecSigs 0 491 (.leaf uf_491) :=
  utbl_leaf_of_cec_src (localIdx := 0) mem_cec_of_ConeSat rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_clear_local` (id 492, `Cec.Src.ConeSat[1]`). -/
@[expose] def uf_492 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 104) (.load 8 (.var 0) (.let2 (.add .w64) (.var 3) (.imm 112)
  (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 5) (.jnz (.var 0) (.let1 .id
  (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 4) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 10)
  (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w32) (.var 8) (.imm 1) (.jump 0
  [(.var 0)])))))))))) (.ret [])))] (.jump 0 [(.imm 0)]))))))

theorem ok_492 : UTblOkAt cecRawMod cecSigs 0 492 (.leaf uf_492) :=
  utbl_leaf_of_cec_src (localIdx := 1) mem_cec_of_ConeSat rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_assign_cone_vars` (id 493, `Cec.Src.ConeSat[2]`). -/
@[expose] def uf_493 : UFlat :=
  (.let2 (.add .w64) (.var 3) (.imm 120) (.load 8 (.var 0) (.let2 (.add .w64) (.var 5) (.imm 72)
  (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 7) (.jnz (.var 0) (.let1 .id
  (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 8) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 10)
  (.var 0) (.load 8 (.var 0) (.let2 .and (.var 0) (.imm 4294967295) (.let1 (.trunc .w32) (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.lshr .w64) (.var 3) (.var 0) (.let1 (.trunc .w32)
  (.var 0) (.group [(.call 492 [(.var 24), (.var 16)] (.ret [(.imm 0), (.imm 0)]))] (.let2 (.cmp
  .ult .w32) (.var 3) (.imm 2) (.jnz (.var 0) (.jump 0 []) (.let2 (.cmp .ult .w32) (.var 1) (.imm
  2) (.jnz (.var 0) (.jump 0 []) (.let2 (.lshr .w32) (.var 5) (.imm 1) (.let2 (.cmp .uge .w32)
  (.var 0) (.var 12) (.jnz (.var 0) (.jump 0 []) (.let2 (.lshr .w32) (.var 4) (.imm 1) (.let2
  (.cmp .uge .w32) (.var 0) (.var 14) (.jnz (.var 0) (.jump 0 []) (.let2 (.shl .w32) (.var 15)
  (.imm 1) (.call 491 [(.var 31), (.var 0), (.var 23)] (.let2 (.add .w32) (.var 23) (.imm 1)
  (.jump 1 [(.var 1), (.var 2), (.var 0)])))))))))))))))))))))))))))) (.group [(.let2 (.cmp .ult
  .w32) (.var 0) (.var 11) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 12) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 8) (.let2 (.add .w64) (.var 14) (.var 0) (.load 8 (.var 0) (.let2 .and (.var 0)
  (.imm 4294967295) (.let1 (.trunc .w32) (.var 0) (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.lshr
  .w64) (.var 3) (.var 0) (.let1 (.trunc .w32) (.var 0) (.call 491 [(.var 28), (.var 3), (.var
  16)] (.call 491 [(.var 30), (.var 2), (.var 0)] (.let2 (.add .w32) (.var 18) (.imm 1) (.jump 0
  [(.var 1), (.var 2), (.var 0)]))))))))))))))))) (.call 491 [(.var 15), (.var 14), (.var 3)]
  (.group [(.ret [(.imm 1), (.var 1)])] (.let2 (.cmp .uge .w32) (.var 15) (.imm 2) (.jnz (.var 0)
  (.call 491 [(.var 18), (.var 16), (.var 1)] (.jump 0 [(.var 0), (.var 1)])) (.jump 0 [(.var 1),
  (.var 2)])))))))] (.jump 0 [(.var 3), (.var 2), (.imm 0)]))))] (.jump 0 [(.imm 0), (.imm 0),
  (.imm 0)]))))))

theorem ok_493 : UTblOkAt cecRawMod cecSigs 0 493 (.leaf uf_493) :=
  utbl_leaf_of_cec_src (localIdx := 2) mem_cec_of_ConeSat rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_init_kitten` (id 494, `Cec.Src.ConeSat[3]`). -/
@[expose] def uf_494 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 8) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 144)
  (.load 8 (.var 0) (.let2 (.sub .w64) (.var 2) (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.imm
  524288) (.jnz (.var 0) (.let2 (.add .w64) (.var 6) (.imm 224) (.store 4 (.imm 0) (.var 0) (.let2
  (.add .w64) (.var 7) (.imm 228) (.store 4 (.imm 0) (.var 0) (.ret [(.imm 0)]))))) (.let2 (.add
  .w64) (.var 6) (.imm 136) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.add .w64)
  (.var 1) (.var 0) (.let1 (.trunc .w8) (.imm 112) (.store 1 (.var 0) (.var 1) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.add .w64) (.var 4) (.var 0) (.let1 (.trunc .w8) (.imm 32) (.store 1
  (.var 0) (.var 1) (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.add .w64) (.var 7) (.var 0) (.let1
  (.trunc .w8) (.imm 99) (.store 1 (.var 0) (.var 1) (.let1 (.sext .w32 .w64) (.imm 3) (.let2
  (.add .w64) (.var 10) (.var 0) (.let1 (.trunc .w8) (.imm 110) (.store 1 (.var 0) (.var 1) (.let1
  (.sext .w32 .w64) (.imm 4) (.let2 (.add .w64) (.var 13) (.var 0) (.let1 (.trunc .w8) (.imm 102)
  (.store 1 (.var 0) (.var 1) (.let1 (.sext .w32 .w64) (.imm 5) (.let2 (.add .w64) (.var 16) (.var
  0) (.let1 (.trunc .w8) (.imm 32) (.store 1 (.var 0) (.var 1) (.let1 (.sext .w32 .w64) (.imm 6)
  (.let2 (.add .w64) (.var 19) (.var 0) (.let1 (.trunc .w8) (.imm 49) (.store 1 (.var 0) (.var 1)
  (.let1 (.sext .w32 .w64) (.imm 7) (.let2 (.add .w64) (.var 22) (.var 0) (.let1 (.trunc .w8)
  (.imm 32) (.store 1 (.var 0) (.var 1) (.let1 (.sext .w32 .w64) (.imm 8) (.let2 (.add .w64) (.var
  25) (.var 0) (.let1 (.trunc .w8) (.imm 48) (.store 1 (.var 0) (.var 1) (.let1 (.sext .w32 .w64)
  (.imm 9) (.let2 (.add .w64) (.var 28) (.var 0) (.let1 (.trunc .w8) (.imm 10) (.store 1 (.var 0)
  (.var 1) (.let2 (.add .w64) (.var 38) (.imm 136) (.load 8 (.var 0) (.let2 (.add .w64) (.var 40)
  (.imm 136) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 10) (.let2 (.add .w64) (.var 43)
  (.imm 144) (.load 8 (.var 0) (.call 115 [(.var 5), (.var 2), (.var 0), (.var 40), (.imm
  1000000)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 47)
  (.imm 224) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 48) (.imm 228) (.store 4 (.imm
  0) (.var 0) (.ret [(.imm 0)]))))) (.let2 (.add .w64) (.var 1) (.imm 928) (.load 8 (.var 0)
  (.call 297 [(.var 0)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 51) (.imm 224) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 52) (.imm 228) (.store
  4 (.imm 0) (.var 0) (.ret [(.imm 0)]))))) (.let2 (.add .w64) (.var 51) (.imm 152) (.store 8
  (.var 6) (.var 0) (.let1 (.trunc .w32) (.var 2) (.let2 (.add .w64) (.var 53) (.imm 228) (.store
  4 (.var 1) (.var 0) (.let2 (.add .w64) (.var 54) (.imm 224) (.store 4 (.imm 1) (.var 0) (.ret
  [(.imm 1)]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem ok_494 : UTblOkAt cecRawMod cecSigs 0 494 (.leaf uf_494) :=
  utbl_leaf_of_cec_src (localIdx := 3) mem_cec_of_ConeSat rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_fill_gate_lits` (id 495, `Cec.Src.ConeSat[4]`). -/
@[expose] def uf_495 : UFlat :=
  (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 5) (.var 0)
  (.load 8 (.var 0) (.let2 .and (.var 0) (.imm 4294967295) (.let1 (.trunc .w32) (.var 0) (.let1
  (.sext .w32 .w64) (.imm 32) (.let2 (.lshr .w64) (.var 3) (.var 0) (.let1 (.trunc .w32) (.var 0)
  (.let1 .id (.var 10) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 13) (.var 0)
  (.load 4 (.var 0) (.let2 (.shl .w32) (.var 0) (.imm 1) (.let2 (.lshr .w32) (.var 8) (.imm 1)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0)
  (.load 4 (.var 0) (.let2 (.shl .w32) (.var 0) (.imm 1) (.let2 .and (.var 14) (.imm 1) (.let2 .or
  (.var 1) (.var 0) (.let2 (.lshr .w32) (.var 13) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0) (.load 4 (.var 0) (.let2 (.shl .w32)
  (.var 0) (.imm 1) (.let2 .and (.var 19) (.imm 1) (.let2 .or (.var 1) (.var 0) (.let1 (.sext .w32
  .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.let2
  .xor (.var 19) (.imm 1) (.store 4 (.var 0) (.var 1) (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 36) (.var 0) (.store 4 (.var 15) (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  39) (.var 0) (.store 4 (.var 10) (.var 0) (.ret []))))))))))))))))))))))))))))))))))))))))))))

theorem ok_495 : UTblOkAt cecRawMod cecSigs 0 495 (.leaf uf_495) :=
  utbl_leaf_of_cec_src (localIdx := 4) mem_cec_of_ConeSat rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_cone_refute_kitten` (id 496, `Cec.Src.ConeSat[5]`). -/
@[expose] def uf_496 : UFlat :=
  (.let2 (.add .w64) (.var 5) (.imm 224) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm
  0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .eq .w32) (.var 4) (.imm 0) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 9) (.imm 228) (.load 4 (.var 0) (.let2 (.cmp .ugt
  .w32) (.var 7) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .ugt .w32) (.var 8) (.imm
  8192) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 13) (.imm 152) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 0) (.imm 168) (.store 8 (.imm 1000000) (.var 0) (.let2 (.add .w64)
  (.var 1) (.imm 432) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 33) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.store 4 (.imm 4294967295) (.var 0)
  (.call 299 [(.var 6), (.var 17)] (.let2 (.add .w64) (.var 21) (.imm 128) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 23) (.imm 120) (.load 8 (.var 0) (.let2 (.add .w64) (.var 25) (.imm 72)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 27) (.imm 104) (.load 8 (.var 0) (.group [(.let2
  (.cmp .ult .w32) (.var 0) (.var 27) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 8) (.var 0) (.load 4 (.var 0) (.call 495 [(.var 8), (.var
  6), (.var 0), (.var 12)] (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 14) (.var 0) (.load 4 (.var 0) (.let1 (.sext .w32 .w64) (.imm 2) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0) (.load 4 (.var 0) (.call 302
  [(.var 28), (.var 20), (.imm 2)] (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.store 4 (.var 4) (.var 0) (.call
  302 [(.var 32), (.var 24), (.imm 2)] (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0) (.load 4
  (.var 0) (.let2 .xor (.var 0) (.imm 1) (.store 4 (.var 0) (.var 5) (.let1 (.sext .w32 .w64)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 35) (.var 0) (.let2 .xor
  (.var 20) (.imm 1) (.store 4 (.var 0) (.var 1) (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 39) (.var 0) (.let2 .xor (.var 20) (.imm 1)
  (.store 4 (.var 0) (.var 1) (.call 302 [(.var 49), (.var 41), (.imm 3)] (.jnz (.var 0) (.let2
  (.add .w32) (.var 35) (.imm 1) (.jump 0 [(.var 0)])) (.ret [(.imm 0)]))))))))))))))))))))))
  (.ret [(.imm 0)]))))))) (.ret [(.imm 0)])))))))))))))))) (.let2 (.lshr .w32) (.var 30) (.imm 1)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 5) (.var 0)
  (.load 4 (.var 0) (.let2 (.shl .w32) (.var 0) (.imm 1) (.let2 .and (.var 36) (.imm 1) (.let2 .or
  (.var 1) (.var 0) (.let2 (.cmp .ule .w32) (.var 37) (.imm 1) (.jnz (.var 0) (.let1 (.sext .w32
  .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0) (.let2
  .and (.var 41) (.imm 1) (.let2 .xor (.var 5) (.var 0) (.store 4 (.var 0) (.var 2) (.call 302
  [(.var 30), (.var 22), (.imm 1)] (.jnz (.var 0) (.call 311 [(.var 31), (.var 41)] (.let2 (.cmp
  .eq .w64) (.var 0) (.imm 20) (.ret [(.var 0)]))) (.ret [(.imm 0)]))))))))) (.let2 (.lshr .w32)
  (.var 38) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 14) (.var 0) (.load 4 (.var 0) (.let2 (.shl .w32) (.var 0) (.imm 1) (.let2 .and (.var 44)
  (.imm 1) (.let2 .or (.var 1) (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0) (.store 4 (.var 12) (.var 0) (.let1 (.sext
  .w32 .w64) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0)
  (.store 4 (.var 6) (.var 0) (.call 302 [(.var 39), (.var 31), (.imm 2)] (.jnz (.var 0) (.let1
  (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 34)
  (.var 0) (.let2 .xor (.var 19) (.imm 1) (.store 4 (.var 0) (.var 1) (.let1 (.sext .w32 .w64)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 38) (.var 0) (.let2 .xor
  (.var 14) (.imm 1) (.store 4 (.var 0) (.var 1) (.call 302 [(.var 48), (.var 40), (.imm 2)] (.jnz
  (.var 0) (.call 311 [(.var 49), (.var 59)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.ret
  [(.var 0)]))) (.ret [(.imm 0)]))))))))))))) (.ret [(.imm 0)])))))))))))))))))))))))))))))))]
  (.jump 0 [(.imm 0)])))))))))))))))))))))))))))))))))

theorem ok_496 : UTblOkAt cecRawMod cecSigs 0 496 (.leaf uf_496) :=
  utbl_leaf_of_cec_src (localIdx := 5) mem_cec_of_ConeSat rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_cone_dimacs_bytes` (id 497, `Cec.Src.ConeSat[6]`). -/
@[expose] def uf_497 : UFlat :=
  (.let2 (.mul .w32) (.imm 3) (.var 1) (.let2 (.add .w32) (.var 0) (.imm 2) (.group [(.call 434
  [(.var 3)] (.let2 (.add .w64) (.imm 8) (.var 0) (.call 434 [(.var 2)] (.let2 (.add .w64) (.var
  1) (.var 0) (.let2 (.add .w64) (.var 11) (.imm 120) (.load 8 (.var 0) (.let2 (.add .w64) (.var
  13) (.imm 72) (.load 8 (.var 0) (.let2 (.add .w64) (.var 15) (.imm 104) (.load 8 (.var 0)
  (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 16) (.jnz (.var 0) (.let1 .id (.var 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.load 4 (.var 0) (.let1 .id
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 11) (.var 0) (.load 8
  (.var 0) (.let2 .and (.var 0) (.imm 4294967295) (.let1 (.trunc .w32) (.var 0) (.let1 (.sext .w32
  .w64) (.imm 32) (.let2 (.lshr .w64) (.var 3) (.var 0) (.let1 (.trunc .w32) (.var 0) (.let1 .id
  (.var 9) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0) (.load 4
  (.var 0) (.let2 (.shl .w32) (.var 0) (.imm 1) (.let2 (.lshr .w32) (.var 8) (.imm 1) (.let1 .id
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0) (.load 4
  (.var 0) (.let2 (.shl .w32) (.var 0) (.imm 1) (.let2 .and (.var 14) (.imm 1) (.let2 .or (.var 1)
  (.var 0) (.let2 (.lshr .w32) (.var 13) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.load 4 (.var 0) (.let2 (.shl .w32) (.var 0)
  (.imm 1) (.let2 .and (.var 19) (.imm 1) (.let2 .or (.var 1) (.var 0) (.let2 .xor (.var 16) (.imm
  1) (.call 435 [(.var 0)] (.let2 (.add .w64) (.var 38) (.var 0) (.call 435 [(.var 11)] (.let2
  (.add .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 2) (.let2 .xor (.var 22) (.imm
  1) (.call 435 [(.var 0)] (.let2 (.add .w64) (.var 2) (.var 0) (.call 435 [(.var 9)] (.let2 (.add
  .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 2) (.call 435 [(.var 28)] (.let2 (.add
  .w64) (.var 1) (.var 0) (.let2 .xor (.var 22) (.imm 1) (.call 435 [(.var 0)] (.let2 (.add .w64)
  (.var 2) (.var 0) (.let2 .xor (.var 17) (.imm 1) (.call 435 [(.var 0)] (.let2 (.add .w64) (.var
  2) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 2) (.let2 (.add .w32) (.var 56) (.imm 1) (.jump 0
  [(.var 1), (.var 0)]))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.let2 (.lshr
  .w32) (.var 19) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 6) (.var 0) (.load 4 (.var 0) (.let2 (.shl .w32) (.var 0) (.imm 1) (.let2 .and (.var
  25) (.imm 1) (.let2 .or (.var 1) (.var 0) (.let2 (.cmp .ule .w32) (.var 26) (.imm 1) (.jnz (.var
  0) (.let2 .and (.var 27) (.imm 1) (.let2 .xor (.var 2) (.var 0) (.call 435 [(.var 0)] (.let2
  (.add .w64) (.var 14) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 2) (.ret [(.var 0)]))))))
  (.let2 (.lshr .w32) (.var 27) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 15) (.var 0) (.load 4 (.var 0) (.let2 (.shl .w32) (.var 0) (.imm 1)
  (.let2 .and (.var 33) (.imm 1) (.let2 .or (.var 1) (.var 0) (.call 435 [(.var 9)] (.let2 (.add
  .w64) (.var 20) (.var 0) (.call 435 [(.var 2)] (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.add
  .w64) (.var 0) (.imm 2) (.let2 .xor (.var 14) (.imm 1) (.call 435 [(.var 0)] (.let2 (.add .w64)
  (.var 2) (.var 0) (.let2 .xor (.var 8) (.imm 1) (.call 435 [(.var 0)] (.let2 (.add .w64) (.var
  2) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 2) (.ret [(.var
  0)])))))))))))))))))))))))))))))))))] (.jump 0 [(.var 6), (.imm 0)]))))))))))))] (.let2 (.cmp
  .ule .w32) (.var 4) (.imm 1) (.jnz (.var 0) (.let2 (.mul .w32) (.imm 3) (.var 4) (.let2 (.add
  .w32) (.var 0) (.imm 1) (.jump 0 [(.var 0)]))) (.jump 0 [(.var 1)]))))))

theorem ok_497 : UTblOkAt cecRawMod cecSigs 0 497 (.leaf uf_497) :=
  utbl_leaf_of_cec_src (localIdx := 6) mem_cec_of_ConeSat rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_write_cone_dimacs` (id 498, `Cec.Src.ConeSat[7]`). -/
@[expose] def uf_498 : UFlat :=
  (.let2 (.mul .w32) (.imm 3) (.var 1) (.let2 (.add .w32) (.var 0) (.imm 2) (.group [(.let2 (.add
  .w64) (.var 7) (.imm 136) (.load 8 (.var 0) (.call 438 [(.var 0), (.var 5), (.var 2)] (.let2
  (.add .w64) (.var 10) (.imm 120) (.load 8 (.var 0) (.let2 (.add .w64) (.var 12) (.imm 72) (.load
  8 (.var 0) (.let2 (.add .w64) (.var 14) (.imm 104) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult
  .w32) (.var 0) (.var 15) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 9) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 8) (.let2 (.add .w64) (.var 11) (.var 0) (.load 8 (.var 0) (.let2 .and (.var 0)
  (.imm 4294967295) (.let1 (.trunc .w32) (.var 0) (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.lshr
  .w64) (.var 3) (.var 0) (.let1 (.trunc .w32) (.var 0) (.let1 .id (.var 9) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0) (.load 4 (.var 0) (.let2 (.shl .w32)
  (.var 0) (.imm 1) (.let2 (.lshr .w32) (.var 8) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0) (.load 4 (.var 0) (.let2 (.shl .w32)
  (.var 0) (.imm 1) (.let2 .and (.var 14) (.imm 1) (.let2 .or (.var 1) (.var 0) (.let2 (.lshr
  .w32) (.var 13) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 32) (.var 0) (.load 4 (.var 0) (.let2 (.shl .w32) (.var 0) (.imm 1) (.let2 .and
  (.var 19) (.imm 1) (.let2 .or (.var 1) (.var 0) (.let2 .xor (.var 16) (.imm 1) (.call 437 [(.var
  37), (.var 0)] (.call 437 [(.var 0), (.var 10)] (.call 439 [(.var 0)] (.let2 .xor (.var 20)
  (.imm 1) (.call 437 [(.var 1), (.var 0)] (.call 437 [(.var 0), (.var 6)] (.call 439 [(.var 0)]
  (.call 437 [(.var 0), (.var 24)] (.let2 .xor (.var 17) (.imm 1) (.call 437 [(.var 1), (.var 0)]
  (.let2 .xor (.var 11) (.imm 1) (.call 437 [(.var 1), (.var 0)] (.call 439 [(.var 0)] (.let2
  (.add .w32) (.var 49) (.imm 1) (.jump 0 [(.var 1), (.var
  0)])))))))))))))))))))))))))))))))))))))))))))))))))) (.let2 (.lshr .w32) (.var 18) (.imm 1)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0)
  (.load 4 (.var 0) (.let2 (.shl .w32) (.var 0) (.imm 1) (.let2 .and (.var 24) (.imm 1) (.let2 .or
  (.var 1) (.var 0) (.let2 (.cmp .ule .w32) (.var 25) (.imm 1) (.jnz (.var 0) (.let2 .and (.var
  26) (.imm 1) (.let2 .xor (.var 2) (.var 0) (.call 437 [(.var 13), (.var 0)] (.call 439 [(.var
  0)] (.let2 (.add .w64) (.var 32) (.imm 136) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 2) (.var
  0) (.ret [(.var 0)])))))))) (.let2 (.lshr .w32) (.var 26) (.imm 1) (.let1 .id (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.load 4 (.var 0) (.let2
  (.shl .w32) (.var 0) (.imm 1) (.let2 .and (.var 32) (.imm 1) (.let2 .or (.var 1) (.var 0) (.call
  437 [(.var 19), (.var 9)] (.call 437 [(.var 0), (.var 1)] (.call 439 [(.var 0)] (.let2 .xor
  (.var 12) (.imm 1) (.call 437 [(.var 1), (.var 0)] (.let2 .xor (.var 5) (.imm 1) (.call 437
  [(.var 1), (.var 0)] (.call 439 [(.var 0)] (.let2 (.add .w64) (.var 44) (.imm 136) (.load 8
  (.var 0) (.let2 (.sub .w64) (.var 2) (.var 0) (.ret [(.var 0)]))))))))))))))))))))))))))))))))]
  (.jump 0 [(.var 6), (.imm 0)])))))))))))] (.let2 (.cmp .ule .w32) (.var 4) (.imm 1) (.jnz (.var
  0) (.let2 (.mul .w32) (.imm 3) (.var 4) (.let2 (.add .w32) (.var 0) (.imm 1) (.jump 0 [(.var
  0)]))) (.jump 0 [(.var 1)]))))))

theorem ok_498 : UTblOkAt cecRawMod cecSigs 0 498 (.leaf uf_498) :=
  utbl_leaf_of_cec_src (localIdx := 7) mem_cec_of_ConeSat rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_cone_refute_kissat` (id 499, `Cec.Src.ConeSat[8]`). -/
@[expose] def uf_499 : UFlat :=
  (.call 497 [(.var 4), (.var 3), (.var 2), (.var 1), (.var 0)] (.let2 (.add .w64) (.var 5) (.imm
  220) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.cmp .ugt .w64) (.var 3) (.var 0) (.jnz (.var
  0) (.ret [(.imm 0)]) (.call 498 [(.var 9), (.var 8), (.var 7), (.var 6), (.var 5)] (.let2 (.cmp
  .ne .w64) (.var 0) (.var 5) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 11) (.imm
  224) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 12) (.imm 228) (.store 4 (.imm 0)
  (.var 0) (.let2 (.add .w64) (.var 13) (.imm 136) (.load 8 (.var 0) (.let2 (.add .w64) (.var 15)
  (.imm 144) (.load 8 (.var 0) (.let2 (.add .w64) (.var 17) (.imm 8) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 19) (.imm 144) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 2) (.var 0) (.let2
  (.add .w64) (.var 22) (.imm 176) (.load 8 (.var 0) (.call 417 [(.var 9), (.var 14), (.var 7),
  (.var 2), (.var 0)] (.call 494 [(.var 25)] (.let2 (.cmp .eq .w64) (.var 1) (.imm 20) (.ret
  [(.var 0)]))))))))))))))))))))))))))))

theorem ok_499 : UTblOkAt cecRawMod cecSigs 0 499 (.leaf uf_499) :=
  utbl_leaf_of_cec_src (localIdx := 8) mem_cec_of_ConeSat rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_cone_refute` (id 500, `Cec.Src.ConeSat[9]`). -/
@[expose] def uf_500 : UFlat :=
  (.let2 (.cmp .eq .w32) (.var 3) (.var 2) (.jnz (.var 0) (.ret [(.imm 1)]) (.let2 .xor (.var 3)
  (.imm 1) (.let2 (.cmp .eq .w32) (.var 5) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.group
  [(.let2 (.cmp .ult .w32) (.var 1) (.imm 2) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.lshr .w32)
  (.var 2) (.imm 1) (.let2 (.add .w64) (.var 11) (.imm 208) (.load 4 (.var 0) (.let2 (.cmp .uge
  .w32) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.group [(.call 493 [(.var 14), (.var
  6), (.var 5), (.var 11)] (.jnz (.var 1) (.call 496 [(.var 16), (.var 8), (.var 7), (.var 13),
  (.var 0), (.var 12)] (.group [(.call 492 [(.var 18), (.var 2)] (.ret [(.var 0)]))] (.jnz (.var
  0) (.jump 0 [(.var 0)]) (.call 499 [(.var 17), (.var 9), (.var 8), (.var 14), (.var 1)] (.jump 0
  [(.var 0)]))))) (.ret [(.imm 0)])))] (.let2 (.cmp .uge .w32) (.var 5) (.imm 2) (.jnz (.var 0)
  (.let2 (.lshr .w32) (.var 6) (.imm 1) (.let2 (.add .w64) (.var 16) (.imm 208) (.load 4 (.var 0)
  (.let2 (.cmp .uge .w32) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.jump 0 []))))))
  (.jump 0 [])))))))))))] (.let2 (.cmp .ult .w32) (.var 6) (.imm 2) (.jnz (.var 0) (.jump 0 [(.var
  6), (.var 7)]) (.jump 0 [(.var 7), (.var 6)])))))))))

theorem ok_500 : UTblOkAt cecRawMod cecSigs 0 500 (.leaf uf_500) :=
  utbl_leaf_of_cec_src (localIdx := 9) mem_cec_of_ConeSat rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_check_equiv_sat` (id 501, `Cec.Src.ConeSat[10]`). -/
@[expose] def uf_501 : UFlat :=
  (.let2 (.add .w64) (.var 4) (.imm 184) (.load 4 (.var 0) (.let2 (.cmp .ule .w32) (.var 5) (.var
  0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 7) (.imm 204) (.load 4 (.var 0)
  (.let2 (.cmp .uge .w32) (.var 8) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 .and (.var 7)
  (.imm 1) (.let2 (.lshr .w32) (.var 8) (.imm 1) (.let1 .id (.var 0) (.group [(.let2 (.add .w64)
  (.var 14) (.imm 80) (.load 8 (.var 0) (.group [(.call 486 [(.var 17), (.var 13)] (.jnz (.var 0)
  (.let1 .id (.var 17) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 4) (.var 0)
  (.load 4 (.var 0) (.call 500 [(.var 22), (.var 0), (.var 5), (.var 18), (.var 8)] (.jnz (.var 0)
  (.let1 .id (.var 22) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0)
  (.store 4 (.var 9) (.var 0) (.ret [(.imm 1)]))))) (.ret [(.imm 0)]))))))) (.ret [(.imm 0)])))]
  (.let2 (.cmp .eq .w32) (.var 5) (.imm 0) (.jnz (.var 0) (.let2 (.lshr .w32) (.var 15) (.imm 1)
  (.let2 (.add .w64) (.var 18) (.imm 208) (.load 4 (.var 0) (.let2 (.cmp .uge .w32) (.var 2) (.var
  0) (.jnz (.var 0) (.ret [(.imm 0)]) (.jump 0 [(.var 19)])))))) (.let2 (.lshr .w32) (.var 15)
  (.imm 1) (.let2 (.add .w64) (.var 18) (.imm 204) (.load 4 (.var 0) (.let2 (.cmp .uge .w32) (.var
  2) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 485 [(.var 5), (.var 19)] (.jump 0 [(.var
  0)]))))))))))))] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm
  16384)]) (.group [(.jump 1 [(.var 0)])] (.let2 (.cmp .ugt .w64) (.var 1) (.imm 1048576) (.jnz
  (.var 0) (.jump 0 [(.imm 1048576)]) (.jump 0 [(.var 2)]))))))))))))))))))

theorem ok_501 : UTblOkAt cecRawMod cecSigs 0 501 (.leaf uf_501) :=
  utbl_leaf_of_cec_src (localIdx := 10) mem_cec_of_ConeSat rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_fold_miter_xor` (id 502, `Cec.Src.ConeSat[11]`). -/
@[expose] def uf_502 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 96) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 80)
  (.load 8 (.var 0) (.group [(.let2 (.add .w64) (.var 6) (.imm 196) (.load 4 (.var 0) (.let2 (.cmp
  .ult .w32) (.var 2) (.var 0) (.jnz (.var 0) (.let1 .id (.var 3) (.let2 (.mul .w64) (.var 0)
  (.imm 8) (.let2 (.add .w64) (.var 9) (.var 0) (.load 8 (.var 0) (.let2 .and (.var 0) (.imm
  4294967295) (.let1 (.trunc .w32) (.var 0) (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.lshr .w64)
  (.var 3) (.var 0) (.let1 (.trunc .w32) (.var 0) (.call 485 [(.var 14), (.var 3)] (.call 485
  [(.var 15), (.var 1)] (.call 488 [(.var 20), (.var 1), (.var 0)] (.let2 (.cmp .eq .w32) (.var 0)
  (.imm 4294967295) (.jnz (.var 0) (.ret [(.imm 4294967295)]) (.call 489 [(.var 22), (.var 17),
  (.var 1)] (.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.ret [(.imm
  4294967295)]) (.let2 (.add .w32) (.var 18) (.imm 1) (.jump 0 [(.var 2), (.var
  0)]))))))))))))))))))) (.ret [(.var 4)])))))] (.jump 0 [(.imm 0), (.imm 0)]))))))

theorem ok_502 : UTblOkAt cecRawMod cecSigs 0 502 (.leaf uf_502) :=
  utbl_leaf_of_cec_src (localIdx := 11) mem_cec_of_ConeSat rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_check_output_sat` (id 503, `Cec.Src.ConeSat[12]`). -/
@[expose] def uf_503 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 204) (.load 4 (.var 0) (.let2 (.add .w64) (.var 3) (.imm 192)
  (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let2 (.add .w64) (.var 6) (.imm 232) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm
  0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 9) (.imm 236) (.load 4 (.var 0)
  (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 502 [(.var 12)]
  (.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 486
  [(.var 14), (.var 13)] (.jnz (.var 0) (.call 500 [(.var 15), (.var 2), (.imm 0), (.var 14),
  (.imm 16384)] (.jnz (.var 0) (.let2 (.add .w64) (.var 16) (.imm 232) (.store 4 (.imm 1) (.var 0)
  (.ret [(.imm 1)]))) (.ret [(.imm 0)]))) (.ret [(.imm 0)]))))))))))))))))))))

theorem ok_503 : UTblOkAt cecRawMod cecSigs 0 503 (.leaf uf_503) :=
  utbl_leaf_of_cec_src (localIdx := 12) mem_cec_of_ConeSat rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_compute_layout` (id 508, `Cec.Src.Driver[0]`). -/
@[expose] def uf_508 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 212) (.load 4 (.var 0) (.let2 (.mul .w32) (.imm 2) (.var 0)
  (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 1) (.jnz (.var 0) (.let2 (.cmp .uge .w32) (.var
  1) (.imm 268435456) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.mul .w32) (.var 2) (.imm 2) (.jump
  0 [(.var 0)])))) (.let2 (.add .w64) (.var 5) (.imm 216) (.store 4 (.var 2) (.var 0) (.load 8
  (.var 6) (.let2 (.add .w64) (.var 0) (.imm 240) (.let2 (.add .w64) (.var 8) (.imm 212) (.load 4
  (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 12)
  (.imm 192) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2
  (.add .w64) (.var 16) (.imm 212) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var
  0) (.imm 8) (.let2 (.add .w64) (.var 20) (.imm 192) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 0) (.imm 7) (.let2 .and (.var 0) (.imm
  18446744073709551608) (.let1 .id (.var 22) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 0) (.imm 7) (.let2 .and (.var 0) (.imm 18446744073709551608) (.let2 (.add .w64)
  (.var 30) (.imm 196) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 8)
  (.let2 (.add .w64) (.var 18) (.var 14) (.let2 (.add .w64) (.var 0) (.var 9) (.let2 (.add .w64)
  (.var 0) (.var 6) (.let2 (.add .w64) (.var 0) (.var 3) (.let2 (.mul .w64) (.imm 3) (.var 26)
  (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 16) (.let2 (.add .w64)
  (.var 41) (.imm 8) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 35) (.var 0) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 44) (.imm 8) (.load 8 (.var 0) (.let2 (.sub .w64)
  (.var 0) (.var 38) (.let2 (.add .w64) (.var 6) (.imm 128) (.let2 (.cmp .ult .w64) (.var 1) (.var
  0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 49) (.imm 64) (.store 8 (.var 42)
  (.var 0) (.let2 (.add .w64) (.var 42) (.var 34) (.let2 (.add .w64) (.var 51) (.imm 72) (.store 8
  (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 32) (.let2 (.add .w64) (.var 53) (.imm 80)
  (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 28) (.let2 (.add .w64) (.var 55)
  (.imm 88) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 26) (.let2 (.add .w64)
  (.var 57) (.imm 96) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 24) (.let2
  (.add .w64) (.var 59) (.imm 104) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var
  48) (.let2 (.add .w64) (.var 61) (.imm 112) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var
  1) (.var 50) (.let2 (.add .w64) (.var 63) (.imm 120) (.store 8 (.var 1) (.var 0) (.let2 (.add
  .w64) (.var 1) (.var 52) (.let2 (.add .w64) (.var 65) (.imm 128) (.store 8 (.var 1) (.var 0)
  (.let2 (.add .w64) (.var 1) (.imm 16) (.let2 (.add .w64) (.var 67) (.imm 8) (.load 8 (.var 0)
  (.let2 (.sub .w64) (.var 0) (.var 2) (.let2 (.add .w64) (.var 70) (.imm 212) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.imm 128) (.var 0) (.let2 (.add .w64) (.var 0) (.imm
  128) (.group [(.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64) (.var 7) (.var 0) (.group
  [(.group [(.let2 .and (.var 0) (.imm 18446744073709551608) (.let2 (.cmp .ult .w64) (.var 0)
  (.imm 64) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .ule .w64) (.var 12) (.var 1) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 83) (.imm 136) (.store 8 (.var 17) (.var 0)
  (.let1 (.trunc .w32) (.var 3) (.let2 (.add .w64) (.var 85) (.imm 220) (.store 4 (.var 1) (.var
  0) (.let2 (.add .w64) (.var 19) (.var 5) (.let2 (.add .w64) (.var 87) (.imm 144) (.store 8 (.var
  1) (.var 0) (.ret [(.imm 1)]))))))))))))))] (.let2 (.cmp .ugt .w64) (.var 3) (.var 0) (.jnz
  (.var 0) (.jump 0 [(.var 1)]) (.jump 0 [(.var 4)]))))] (.let2 (.add .w64) (.imm 524288) (.imm
  65536) (.let2 (.cmp .uge .w64) (.var 9) (.var 0) (.jnz (.var 0) (.let2 (.sub .w64) (.var 10)
  (.imm 524288) (.jump 0 [(.var 0)])) (.jump 0 [(.var 2)])))))))] (.let2 (.cmp .ugt .w64) (.var 0)
  (.imm 268435456) (.jnz (.var 0) (.jump 0 [(.imm 268435456)]) (.jump 0 [(.var
  1)]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))]
  (.jump 0 [(.imm 16)])))))

theorem ok_508 : UTblOkAt cecRawMod cecSigs 0 508 (.leaf uf_508) :=
  utbl_leaf_of_cec_src (localIdx := 0) mem_cec_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_init_tables` (id 509, `Cec.Src.Driver[1]`). -/
@[expose] def uf_509 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 80) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.store 4 (.imm 0) (.var 0)
  (.group [(.let2 (.add .w64) (.var 6) (.imm 184) (.load 4 (.var 0) (.let2 (.cmp .ule .w32) (.var
  2) (.var 0) (.jnz (.var 0) (.let1 .id (.var 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 9) (.var 0) (.let2 (.mul .w32) (.imm 2) (.var 6) (.store 4 (.var 0) (.var 1) (.let2
  (.add .w32) (.var 7) (.imm 1) (.jump 0 [(.var 0)]))))))) (.group [(.let2 (.add .w64) (.var 10)
  (.imm 192) (.load 4 (.var 0) (.let2 (.cmp .ult .w32) (.var 2) (.var 0) (.jnz (.var 0) (.let1 .id
  (.var 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 13) (.var 0) (.store 4
  (.imm 4294967295) (.var 0) (.let2 (.add .w32) (.var 6) (.imm 1) (.jump 0 [(.var 0)])))))) (.let2
  (.add .w64) (.var 13) (.imm 88) (.load 8 (.var 0) (.group [(.let2 (.add .w64) (.var 16) (.imm
  216) (.load 4 (.var 0) (.let2 (.cmp .ult .w32) (.var 2) (.var 0) (.jnz (.var 0) (.let1 .id (.var
  3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0) (.store 4 (.imm
  4294967295) (.var 0) (.let2 (.add .w32) (.var 6) (.imm 1) (.jump 0 [(.var 0)])))))) (.let2 (.add
  .w64) (.var 19) (.imm 104) (.load 8 (.var 0) (.group [(.let2 (.add .w64) (.var 22) (.imm 212)
  (.load 4 (.var 0) (.let2 (.cmp .ult .w32) (.var 2) (.var 0) (.jnz (.var 0) (.let1 .id (.var 3)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0) (.store 4 (.imm
  4294967295) (.var 0) (.let2 (.add .w32) (.var 6) (.imm 1) (.jump 0 [(.var 0)])))))) (.let2 (.add
  .w64) (.var 25) (.imm 184) (.load 4 (.var 0) (.let2 (.add .w32) (.var 0) (.imm 1) (.let2 (.add
  .w64) (.var 28) (.imm 204) (.store 4 (.var 1) (.var 0) (.let2 (.add .w64) (.var 29) (.imm 184)
  (.load 4 (.var 0) (.let2 (.add .w32) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 32) (.imm 208)
  (.store 4 (.var 1) (.var 0) (.let2 (.add .w64) (.var 33) (.imm 232) (.store 4 (.imm 0) (.var 0)
  (.let2 (.add .w64) (.var 34) (.imm 236) (.store 4 (.imm 0) (.var 0) (.ret [])))))))))))))))))))]
  (.jump 0 [(.imm 0)]))))))))] (.jump 0 [(.imm 0)]))))))))] (.jump 0 [(.var 3)]))))))] (.jump 0
  [(.imm 1)]))))))))

theorem ok_509 : UTblOkAt cecRawMod cecSigs 0 509 (.leaf uf_509) :=
  utbl_leaf_of_cec_src (localIdx := 1) mem_cec_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_parse_gates` (id 510, `Cec.Src.Driver[2]`). -/
@[expose] def uf_510 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 64) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 184)
  (.load 4 (.var 0) (.let2 (.add .w32) (.var 0) (.imm 1) (.group [(.let2 (.add .w64) (.var 9)
  (.imm 192) (.load 4 (.var 0) (.let2 (.cmp .ult .w32) (.var 5) (.var 0) (.jnz (.var 0) (.call 483
  [(.var 12)] (.jnz (.var 1) (.call 483 [(.var 14)] (.jnz (.var 1) (.let2 (.lshr .w32) (.var 2)
  (.imm 1) (.let2 (.cmp .uge .w32) (.var 0) (.var 11) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2
  (.lshr .w32) (.var 2) (.imm 1) (.let2 (.cmp .uge .w32) (.var 0) (.var 13) (.jnz (.var 0) (.ret
  [(.imm 0)]) (.let1 .id (.var 14) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var
  20) (.var 0) (.let1 .id (.var 9) (.let1 .id (.var 8) (.let1 (.sext .w32 .w64) (.imm 32) (.let2
  (.shl .w64) (.var 1) (.var 0) (.let2 .or (.var 3) (.var 0) (.store 8 (.var 0) (.var 5) (.let2
  (.add .w32) (.var 22) (.imm 1) (.jump 0 [(.var 0), (.var 14), (.var 15), (.var
  13)]))))))))))))))))) (.ret [(.imm 0)]))) (.ret [(.imm 0)]))) (.ret [(.imm 1)])))))] (.jump 0
  [(.var 0), (.imm 0), (.imm 0), (.imm 0)])))))))

theorem ok_510 : UTblOkAt cecRawMod cecSigs 0 510 (.leaf uf_510) :=
  utbl_leaf_of_cec_src (localIdx := 2) mem_cec_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_parse_outs` (id 511, `Cec.Src.Driver[3]`). -/
@[expose] def uf_511 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 96) (.load 8 (.var 0) (.group [(.let2 (.add .w64) (.var 6)
  (.imm 196) (.load 4 (.var 0) (.let2 (.cmp .ult .w32) (.var 5) (.var 0) (.jnz (.var 0) (.call 483
  [(.var 9)] (.jnz (.var 1) (.call 483 [(.var 11)] (.jnz (.var 1) (.let2 (.lshr .w32) (.var 2)
  (.imm 1) (.let2 (.add .w64) (.var 14) (.imm 192) (.load 4 (.var 0) (.let2 (.cmp .uge .w32) (.var
  2) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.lshr .w32) (.var 4) (.imm 1) (.let2 (.add
  .w64) (.var 18) (.imm 192) (.load 4 (.var 0) (.let2 (.cmp .uge .w32) (.var 2) (.var 0) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 18) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2
  (.add .w64) (.var 21) (.var 0) (.let1 .id (.var 13) (.let1 .id (.var 12) (.let1 (.sext .w32
  .w64) (.imm 32) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 .or (.var 3) (.var 0) (.store 8
  (.var 0) (.var 5) (.let2 (.add .w32) (.var 26) (.imm 1) (.jump 0 [(.var 0), (.var 18), (.var
  19), (.var 17)]))))))))))))))))))))) (.ret [(.imm 0)]))) (.ret [(.imm 0)]))) (.let2 (.add .w64)
  (.var 9) (.imm 24) (.load 8 (.var 0) (.let2 (.add .w64) (.var 11) (.imm 32) (.load 8 (.var 0)
  (.let2 (.cmp .eq .w64) (.var 2) (.var 0) (.ret [(.var 0)]))))))))))] (.jump 0 [(.imm 0), (.imm
  0), (.imm 0), (.imm 0)]))))

theorem ok_511 : UTblOkAt cecRawMod cecSigs 0 511 (.leaf uf_511) :=
  utbl_leaf_of_cec_src (localIdx := 3) mem_cec_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_parse_problem` (id 512, `Cec.Src.Driver[4]`). -/
@[expose] def uf_512 : UFlat :=
  (.call 483 [(.var 0)] (.jnz (.var 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 843269443) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.call 483 [(.var 3)] (.jnz (.var 1) (.let2 (.cmp .ne .w32) (.var 0)
  (.imm 2) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 483 [(.var 6)] (.jnz (.var 1) (.let2 (.sub
  .w32) (.imm 67108864) (.imm 1) (.let2 (.cmp .uge .w32) (.var 1) (.var 0) (.jnz (.var 0) (.ret
  [(.imm 0)]) (.call 483 [(.var 10)] (.jnz (.var 1) (.let2 (.sub .w32) (.imm 67108864) (.imm 1)
  (.let2 (.sub .w32) (.var 0) (.var 5) (.let2 (.cmp .uge .w32) (.var 2) (.var 0) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.call 483 [(.var 15)] (.jnz (.var 1) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .ugt .w32) (.var 1) (.imm 1048576) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 19) (.imm 184) (.store 4 (.var 12) (.var 0) (.let2
  (.add .w64) (.var 20) (.imm 188) (.store 4 (.var 9) (.var 0) (.let2 (.add .w32) (.var 13) (.imm
  1) (.let2 (.add .w32) (.var 0) (.var 10) (.let2 (.add .w64) (.var 23) (.imm 192) (.store 4 (.var
  1) (.var 0) (.let2 (.add .w64) (.var 24) (.imm 196) (.store 4 (.var 8) (.var 0) (.let2 (.add
  .w64) (.var 25) (.imm 192) (.load 4 (.var 0) (.let2 (.mul .w32) (.imm 4) (.var 10) (.let2 (.add
  .w32) (.var 1) (.var 0) (.let2 (.add .w32) (.var 0) (.imm 1) (.let2 .and (.var 0) (.imm
  4294967294) (.let2 (.add .w64) (.var 31) (.imm 212) (.store 4 (.var 1) (.var 0) (.call 508
  [(.var 32)] (.jnz (.var 0) (.call 509 [(.var 33)] (.call 510 [(.var 33)] (.jnz (.var 0) (.call
  511 [(.var 34)] (.ret [(.var 0)])) (.ret [(.imm 0)])))) (.ret [(.imm
  0)]))))))))))))))))))))))))) (.ret [(.imm 0)]))))))) (.ret [(.imm 0)])))))) (.ret [(.imm
  0)]))))) (.ret [(.imm 0)]))))) (.ret [(.imm 0)])))

theorem ok_512 : UTblOkAt cecRawMod cecSigs 0 512 (.leaf uf_512) :=
  utbl_leaf_of_cec_src (localIdx := 4) mem_cec_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_exec_hint_op` (id 515, `Cec.Src.Driver[7]`). -/
@[expose] def uf_515 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 232) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm
  0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 3) (.imm 236) (.load 4 (.var 0)
  (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 484 [(.var 6)]
  (.jnz (.var 1) (.call 484 [(.var 8)] (.jnz (.var 1) (.let2 (.cmp .eq .w32) (.var 2) (.imm 1)
  (.jnz (.var 0) (.let2 (.cmp .ne .w32) (.var 1) (.imm 4) (.jnz (.var 0) (.ret [(.imm 0)]) (.call
  484 [(.var 12)] (.group [(.ret [(.var 0)])] (.jnz (.var 1) (.call 490 [(.var 14), (.var 0)]
  (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)]))) (.jump 0 [(.imm 0)])))))) (.let2
  (.cmp .eq .w32) (.var 3) (.imm 2) (.jnz (.var 0) (.let2 (.cmp .ult .w32) (.var 2) (.imm 16)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w32) (.var 3) (.imm 16) (.let2 .and (.var 0)
  (.imm 3) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 484
  [(.var 16)] (.jnz (.var 1) (.call 484 [(.var 18)] (.jnz (.var 1) (.call 484 [(.var 20)] (.jnz
  (.var 1) (.call 484 [(.var 22)] (.jnz (.var 1) (.let2 (.sub .w32) (.var 14) (.imm 16) (.let2
  (.lshr .w32) (.var 0) (.imm 2) (.let2 (.cmp .ne .w32) (.var 2) (.var 0) (.jnz (.var 0) (.ret
  [(.imm 0)]) (.call 501 [(.var 27), (.var 9), (.var 7), (.var 5), (.var 3)] (.ret [(.var
  0)])))))) (.ret [(.imm 0)]))) (.ret [(.imm 0)]))) (.ret [(.imm 0)]))) (.ret [(.imm 0)])))))))))
  (.let2 (.cmp .eq .w32) (.var 4) (.imm 6) (.jnz (.var 0) (.let2 (.cmp .ult .w32) (.var 3) (.imm
  20) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w32) (.var 4) (.imm 20) (.let2 .and (.var 0)
  (.imm 3) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 484
  [(.var 17)] (.jnz (.var 1) (.call 484 [(.var 19)] (.jnz (.var 1) (.call 484 [(.var 21)] (.jnz
  (.var 1) (.call 484 [(.var 23)] (.jnz (.var 1) (.call 484 [(.var 25)] (.jnz (.var 1) (.let1 .id
  (.var 2) (.let1 .id (.var 1) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.sub .w32) (.var 20)
  (.imm 20) (.let2 (.lshr .w32) (.var 0) (.imm 2) (.let1 .id (.var 0) (.let2 (.cmp .ne .w64) (.var
  3) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 507 [(.var 34), (.var 15), (.var 13), (.var
  11), (.var 9), (.var 7)] (.ret [(.var 0)])))))))))) (.ret [(.imm 0)]))) (.ret [(.imm 0)])))
  (.ret [(.imm 0)]))) (.ret [(.imm 0)]))) (.ret [(.imm 0)]))))))))) (.let2 (.cmp .eq .w32) (.var
  5) (.imm 4) (.jnz (.var 0) (.let2 (.cmp .ult .w32) (.var 4) (.imm 4) (.jnz (.var 0) (.ret [(.imm
  0)]) (.let2 (.sub .w32) (.var 5) (.imm 4) (.let2 .and (.var 0) (.imm 3) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 484 [(.var 18)] (.jnz (.var 1) (.let2
  (.sub .w32) (.var 10) (.imm 4) (.let2 (.lshr .w32) (.var 0) (.imm 2) (.let2 (.cmp .ne .w32)
  (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 503 [(.var 23), (.var 3)] (.ret [(.var
  0)])))))) (.ret [(.imm 0)]))))))))) (.let2 (.cmp .eq .w32) (.var 6) (.imm 5) (.jnz (.var 0)
  (.call 514 [(.var 15), (.var 5)] (.ret [(.var 0)])) (.ret [(.imm 0)]))))))))))) (.ret [(.imm
  0)]))) (.ret [(.imm 0)])))))))))))

theorem ok_515 : UTblOkAt cecRawMod cecSigs 0 515 (.leaf uf_515) :=
  utbl_leaf_of_cec_src (localIdx := 7) mem_cec_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_init_ctx` (id 517, `Cec.Src.Driver[9]`). -/
@[expose] def uf_517 : UFlat :=
  (.let2 (.cmp .eq .w64) (.var 5) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .eq .w64)
  (.var 4) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .ult .w64) (.var 6) (.imm 240)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 .and (.var 8) (.imm 7) (.let2 (.cmp .ne .w64) (.var 0)
  (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 10) (.var 9) (.let2 (.add
  .w64) (.var 9) (.var 8) (.let2 (.cmp .ult .w64) (.var 1) (.var 12) (.jnz (.var 0) (.ret [(.imm
  0)]) (.let2 (.cmp .ult .w64) (.var 1) (.var 11) (.jnz (.var 0) (.ret [(.imm 0)]) (.store 8 (.var
  14) (.var 14) (.let2 (.add .w64) (.var 14) (.imm 8) (.store 8 (.var 4) (.var 0) (.let2 (.add
  .w64) (.var 15) (.imm 16) (.store 8 (.var 14) (.var 0) (.let2 (.add .w64) (.var 16) (.imm 24)
  (.store 8 (.var 15) (.var 0) (.let2 (.add .w64) (.var 17) (.imm 32) (.store 8 (.var 6) (.var 0)
  (.let2 (.add .w64) (.var 18) (.imm 160) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 19)
  (.imm 168) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 20) (.imm 176) (.store 8 (.imm
  100000000) (.var 0) (.let2 (.add .w64) (.var 21) (.imm 224) (.store 4 (.imm 0) (.var 0) (.let2
  (.add .w64) (.var 22) (.imm 228) (.store 4 (.imm 0) (.var 0) (.group [(.call 512 [(.var 23)]
  (.jnz (.var 0) (.call 494 [(.var 24)] (.ret [(.var 25)])) (.ret [(.imm 0)])))] (.let2 (.cmp .eq
  .w64) (.var 18) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 24) (.imm 40) (.store 8 (.imm
  0) (.var 0) (.let2 (.add .w64) (.var 25) (.imm 48) (.store 8 (.imm 0) (.var 0) (.let2 (.add
  .w64) (.var 26) (.imm 56) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 27) (.imm 200)
  (.store 4 (.imm 0) (.var 0) (.jump 0 []))))))))) (.let2 (.cmp .eq .w64) (.var 20) (.imm 0) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 21) (.var 20) (.let2 (.cmp .ult .w64) (.var
  0) (.var 22) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 27) (.imm 40) (.store 8
  (.var 24) (.var 0) (.let2 (.add .w64) (.var 28) (.imm 48) (.store 8 (.var 25) (.var 0) (.let2
  (.add .w64) (.var 29) (.imm 56) (.store 8 (.var 4) (.var 0) (.call 484 [(.var 30)] (.jnz (.var
  1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 843597123) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 484
  [(.var 33)] (.jnz (.var 1) (.let2 (.add .w64) (.var 35) (.imm 200) (.store 4 (.var 1) (.var 0)
  (.jump 0 []))) (.ret [(.imm 0)]))))) (.ret [(.imm
  0)])))))))))))))))))))))))))))))))))))))))))))))))))))

theorem ok_517 : UTblOkAt cecRawMod cecSigs 0 517 (.leaf uf_517) :=
  utbl_leaf_of_cec_src (localIdx := 9) mem_cec_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_run_ctx` (id 518, `Cec.Src.Driver[10]`). -/
@[expose] def uf_518 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 40) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 56)
  (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 2) (.var 0) (.jnz (.var 0) (.call 516 [(.var 5)]
  (.jnz (.var 0) (.ret [(.imm 20)]) (.ret [(.imm 0)]))) (.group [(.let2 (.add .w64) (.var 6) (.imm
  200) (.load 4 (.var 0) (.let2 (.cmp .ult .w32) (.var 2) (.var 0) (.jnz (.var 0) (.call 515
  [(.var 9)] (.jnz (.var 0) (.let2 (.add .w32) (.var 4) (.imm 1) (.jump 0 [(.var 0)])) (.ret
  [(.imm 0)]))) (.let2 (.add .w64) (.var 9) (.imm 48) (.load 8 (.var 0) (.let2 (.add .w64) (.var
  11) (.imm 56) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 2) (.var 0) (.jnz (.var 0) (.ret
  [(.imm 0)]) (.let2 (.add .w64) (.var 14) (.imm 236) (.load 4 (.var 0) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 10)]) (.let2 (.add .w64) (.var 17) (.imm 232)
  (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 20)])
  (.ret [(.imm 0)])))))))))))))))))))] (.jump 0 [(.imm 0)]))))))))

theorem ok_518 : UTblOkAt cecRawMod cecSigs 0 518 (.leaf uf_518) :=
  utbl_leaf_of_cec_src (localIdx := 10) mem_cec_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_check_bytes` (id 519, `Cec.Src.Driver[11]`). -/
@[expose] def uf_519 : UFlat :=
  (.call 517 [(.var 1), (.var 0), (.var 5), (.var 4), (.var 3), (.var 2)] (.let2 (.cmp .eq .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 518 [(.var 1)] (.ret [(.var 0)])))))

theorem ok_519 : UTblOkAt cecRawMod cecSigs 0 519 (.leaf uf_519) :=
  utbl_leaf_of_cec_src (localIdx := 11) mem_cec_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

end

end LeanQbe.T.Examples.Cec.NvTier2
