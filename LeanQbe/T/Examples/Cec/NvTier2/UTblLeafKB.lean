/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.NvTier2.Sigs
import LeanQbe.T.FlatLemmas

/-!
# CEC Tier-2 Kissat+Bitblast Leaf Certification Partition (`Cec.NvTier2.UTblLeafKB`)

Certifies 15 Kissat + Bitblast Core `UFlat` leaves (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.NvTier2

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.NvCdcl

public section
/-- `UFlat` for `kissat_vector_radix_sort` (id 45, `Kissat.Src.Watch[1]`). -/
@[expose] def uf_45 : UFlat :=
(.group [(.let2 (.cmp .ult .w64) (.var 0) (.imm 32) (.jnz (.var 0) (.let2 (.lshr .w64) (.var 2)
  (.var 1) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.let2 (.cmp .ult .w64)
  (.var 0) (.imm 256) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var
  9) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0 [(.var
  0)]))))) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 8) (.jnz (.var 0) (.let2 (.mul .w64)
  (.var 1) (.imm 4) (.let2 (.add .w64) (.var 13) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.lshr
  .w64) (.var 0) (.var 17) (.let2 .and (.var 0) (.imm 255) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 23) (.var 0) (.let2 (.mul .w64) (.var 2) (.imm 4) (.let2 (.add .w64)
  (.var 25) (.var 0) (.load 4 (.var 0) (.let2 (.add .w32) (.var 0) (.imm 1) (.store 4 (.var 0) (.var
  4) (.let2 (.add .w64) (.var 19) (.imm 1) (.jump 0 [(.var 0)]))))))))))))))))))))) (.group [(.let2
  (.cmp .ult .w64) (.var 1) (.imm 256) (.jnz (.var 0) (.let2 (.mul .w64) (.var 2) (.imm 4) (.let2
  (.add .w64) (.var 14) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 6)
  (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0) (.let1 (.trunc .w32) (.var 7) (.store 4 (.var 0)
  (.var 1) (.let2 (.add .w64) (.var 8) (.var 3) (.let2 (.add .w64) (.var 10) (.imm 1) (.jump 0
  [(.var 0), (.var 1)]))))))))))) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 13) (.jnz (.var 0)
  (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 25) (.var 0) (.load 4 (.var 0) (.let1 .id
  (.var 0) (.let2 (.lshr .w64) (.var 0) (.var 22) (.let2 .and (.var 0) (.imm 255) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.let2 (.add .w64)
  (.var 2) (.imm 1) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 2) (.let2 (.mul .w64)
  (.var 4) (.imm 4) (.let2 (.add .w64) (.var 37) (.var 0) (.store 4 (.var 19) (.var 0) (.let2 (.add
  .w64) (.var 23) (.imm 1) (.jump 0 [(.var 0)])))))))))))))))))))))))))) (.group [(.let2 (.cmp .ult
  .w64) (.var 0) (.var 15) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64)
  (.var 20) (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0)
  (.load 4 (.var 0) (.store 4 (.var 0) (.var 3) (.let2 (.add .w64) (.var 6) (.imm 1) (.jump 0 [(.var
  0)])))))))) (.let2 (.add .w64) (.var 14) (.imm 8) (.jump 5 [(.var 0)]))))] (.jump 0 [(.imm
  0)]))))] (.jump 0 [(.imm 0)]))))] (.jump 0 [(.imm 0), (.imm 0)]))))] (.jump 0 [(.imm 0)]))))]
  (.jump 0 [(.imm 0)])) (.ret [])))) (.ret [])))] (.jump 0 [(.imm 0)]))

theorem ok_45 : UTblOkAt cecRawMod cecSigs 0 45 (.leaf uf_45) :=
  utbl_leaf_of_kissat_src (localIdx := 1) mem_of_Watch rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kitten_add_ticks` (id 305, `Kissat.Src.Kitten[1]`). -/
@[expose] def uf_305 : UFlat :=
(.let1 .id (.imm 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0)
  (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.sub .w64) (.imm 4294967295) (.var 0) (.let1 .id
  (.imm 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.group
  [(.store 4 (.var 0) (.var 1) (.ret []))] (.let2 (.cmp .uge .w64) (.var 9) (.var 3) (.jnz (.var 0)
  (.jump 0 [(.imm 4294967295)]) (.let2 (.add .w64) (.var 5) (.var 10) (.let1 (.trunc .w32) (.var 0)
  (.jump 0 [(.var 0)])))))))))))))))

theorem ok_305 : UTblOkAt cecRawMod cecSigs 0 305 (.leaf uf_305) :=
  utbl_leaf_of_kissat_src (localIdx := 1) mem_of_Kitten rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kitten_init` (id 306, `Kissat.Src.Kitten[2]`). -/
@[expose] def uf_306 : UFlat :=
(.let2 (.add .w64) (.var 1) (.imm 928) (.load 8 (.var 0) (.call 304 [(.var 0)] (.let1 (.trunc .w32)
  (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret []) (.let2 (.cmp .ugt .w32)
  (.var 5) (.var 1) (.jnz (.var 0) (.ret []) (.group [(.group [(.group [(.let2 (.shl .w32) (.var 0)
  (.imm 3) (.let2 (.shl .w32) (.var 5) (.imm 2) (.group [(.let2 (.add .w64) (.var 12) (.imm 432)
  (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 33) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 2) (.var 0) (.load 4 (.var 0) (.let2 (.shl .w32) (.var 13) (.imm 1) (.let2 (.add
  .w32) (.imm 1280) (.var 0) (.let2 (.add .w64) (.var 20) (.imm 920) (.load 8 (.var 0) (.let1 .id
  (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.let1 .id
  (.imm 21) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.load 4 (.var
  0) (.group [(.group [(.let2 (.cmp .ult .w32) (.var 0) (.imm 32) (.jnz (.var 0) (.let1 .id (.var 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.store 4 (.imm 0) (.var
  0) (.let2 (.add .w32) (.var 4) (.imm 1) (.jump 0 [(.var 0)])))))) (.let1 .id (.imm 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.store 4 (.var 34) (.var 0) (.let1
  .id (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0) (.store 4
  (.var 37) (.var 0) (.let1 .id (.imm 12) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 15) (.var 0) (.store 4 (.imm 16384) (.var 0) (.let1 .id (.imm 26) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let1 .id
  (.imm 21) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0) (.store 4
  (.var 38) (.var 0) (.let1 .id (.imm 22) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 24) (.var 0) (.let2 (.mul .w32) (.var 45) (.imm 3) (.store 4 (.var 0) (.var 1) (.let1 .id
  (.imm 23) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.store 4
  (.var 42) (.var 0) (.let1 .id (.imm 14) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 31) (.var 0) (.let2 (.add .w64) (.var 57) (.imm 928) (.load 8 (.var 0) (.let2 (.add .w32)
  (.var 39) (.imm 32) (.let2 (.mul .w32) (.imm 15) (.var 51) (.let2 (.add .w32) (.var 1) (.var 0)
  (.let2 (.lshr .w32) (.var 53) (.imm 1) (.let2 (.add .w32) (.var 1) (.var 0) (.let2 (.mul .w32)
  (.imm 6) (.var 52) (.let2 (.add .w32) (.var 1) (.var 0) (.let1 .id (.var 0) (.let2 (.sub .w64)
  (.var 8) (.var 0) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 12) (.group [(.let1 .id
  (.imm 32) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 46) (.var 0) (.let2 (.add
  .w32) (.imm 32) (.var 63) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 50) (.var 0) (.let2 (.mul .w32) (.imm 2) (.var 67) (.let2 (.add .w32) (.imm 32) (.var
  0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 55) (.var 0)
  (.let2 (.mul .w32) (.imm 3) (.var 72) (.let2 (.add .w32) (.imm 32) (.var 0) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 60) (.var 0) (.let2 (.mul .w32)
  (.imm 4) (.var 77) (.let2 (.add .w32) (.imm 32) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 65) (.var 0) (.let2 (.mul .w32) (.imm 6) (.var 82)
  (.let2 (.add .w32) (.imm 32) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 70) (.var 0) (.group [(.let2 (.mul .w32) (.imm 10) (.var 88) (.let2 (.add
  .w32) (.imm 32) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 76) (.var 0) (.let2 (.mul .w32) (.imm 10) (.var 93) (.let2 (.add .w32) (.imm 32) (.var
  0) (.let2 (.lshr .w32) (.var 95) (.imm 1) (.let2 (.add .w32) (.var 1) (.var 0) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 83) (.var 0) (.let2 (.shl .w32)
  (.var 100) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 3) (.var 0) (.let2 (.shl .w32) (.var 101) (.imm 2) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0) (.let1 .id (.var 105) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.let1 .id (.var 108) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.let2 (.shl .w32) (.var 93) (.imm 1)
  (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 1) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.add
  .w64) (.var 25) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.let2 (.add
  .w32) (.var 4) (.imm 1) (.jump 0 [(.var 0)])))))) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var
  3) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 21) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let1 .id (.var 4) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 10) (.var 0) (.store 4 (.imm 4294967295) (.var 0)
  (.let2 (.add .w32) (.var 7) (.imm 1) (.jump 0 [(.var 0)])))))))))) (.let1 (.sext .w32 .w64) (.imm
  5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 116) (.var 0) (.store 4 (.imm 0)
  (.var 0) (.group [(.ret [])] (.let2 (.cmp .eq .w32) (.var 130) (.var 122) (.jnz (.var 0) (.let1
  (.sext .w32 .w64) (.imm 33) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 120)
  (.var 0) (.store 4 (.imm 0) (.var 0) (.jump 0 []))))) (.group [(.jump 1 [])] (.let2 (.cmp .ne
  .w32) (.var 103) (.var 123) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 33) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 121) (.var 0) (.store 4 (.imm 4294967295) (.var 0)
  (.jump 0 []))))) (.group [(.jump 1 [])] (.let2 (.cmp .ult .w32) (.var 115) (.var 132) (.jnz (.var
  0) (.let1 (.sext .w32 .w64) (.imm 33) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 122) (.var 0) (.store 4 (.var 136) (.var 0) (.jump 0 []))))) (.jump 0 []))))))))))))))))]
  (.jump 0 [(.imm 0)]))))] (.jump 0 [(.imm 0)])))))))))))))))))))))))))))))] (.let2 (.cmp .ugt .w32)
  (.var 66) (.imm 0) (.jnz (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 68) (.jnz (.var
  0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 29) (.var 0)
  (.store 4 (.imm 0) (.var 0) (.let2 (.add .w32) (.var 4) (.imm 1) (.jump 0 [(.var 0)])))))) (.group
  [(.let2 (.cmp .ult .w32) (.var 0) (.var 70) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0) (.store 4 (.imm 4294967295) (.var 0)
  (.let2 (.add .w32) (.var 4) (.imm 1) (.jump 0 [(.var 0)])))))) (.group [(.let2 (.cmp .ult .w32)
  (.var 0) (.var 72) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 9) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w32) (.var 4) (.imm 1)
  (.jump 0 [(.var 0)])))))) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 74) (.jnz (.var 0)
  (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 16) (.var 0)
  (.let2 (.add .w32) (.var 4) (.imm 1) (.store 4 (.var 0) (.var 1) (.let2 (.add .w32) (.var 5) (.imm
  1) (.jump 0 [(.var 0)]))))))) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 26) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.group [(.let2
  (.cmp .ult .w32) (.var 0) (.var 79) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.let2 (.sub .w32) (.var 4) (.imm 1) (.store 4
  (.var 0) (.var 1) (.let2 (.add .w32) (.var 5) (.imm 1) (.jump 0 [(.var 0)]))))))) (.group [(.let2
  (.cmp .ult .w32) (.var 0) (.var 81) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.let2 (.add .w32) (.var 4) (.imm 1) (.store 4
  (.var 0) (.var 1) (.let2 (.add .w32) (.var 5) (.imm 1) (.jump 0 [(.var 0)]))))))) (.group [(.jump
  7 [(.var 1)])] (.let2 (.cmp .ugt .w32) (.var 111) (.imm 0) (.jnz (.var 0) (.let2 (.sub .w32) (.var
  112) (.imm 1) (.let2 (.cmp .ult .w32) (.var 0) (.var 84) (.jnz (.var 0) (.let2 (.sub .w32) (.var
  114) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  32) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.jump 0 [])))))) (.jump 0 [])))) (.jump 0
  []))))))] (.jump 0 [(.imm 0)]))))] (.jump 0 [(.imm 1)]))))))))] (.jump 0 [(.imm 0)]))))] (.jump 0
  [(.imm 0)]))))] (.jump 0 [(.imm 0)]))))] (.jump 0 [(.imm 0)])) (.jump 0 [(.var
  66)])))))))))))))))))))))))))))))))] (.let2 (.cmp .eq .w32) (.var 68) (.imm 0) (.jnz (.var 0)
  (.let1 .id (.imm 7) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 47) (.var 0)
  (.store 4 (.imm 4294967295) (.var 0) (.let1 .id (.imm 8) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 50) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let1 .id (.imm 9)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 53) (.var 0) (.store 4 (.imm
  4294967295) (.var 0) (.jump 0 []))))))))))))) (.let1 .id (.imm 7) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 47) (.var 0) (.store 4 (.imm 0) (.var 0) (.let1 .id (.imm 8)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 50) (.var 0) (.let2 (.sub .w32)
  (.var 75) (.imm 1) (.store 4 (.var 0) (.var 1) (.let1 .id (.imm 9) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 54) (.var 0) (.let2 (.sub .w32) (.var 79) (.imm 1) (.store 4
  (.var 0) (.var 1) (.let1 .id (.imm 10) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 58) (.var 0) (.store 4 (.var 83) (.var 0) (.jump 0
  [])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))] (.jump 0 [(.imm 0)]))]
  (.let2 (.cmp .eq .w32) (.var 28) (.var 20) (.jnz (.var 0) (.let2 (.cmp .eq .w32) (.var 1) (.var
  21) (.jnz (.var 0) (.let2 (.cmp .ult .w32) (.var 13) (.var 22) (.jnz (.var 0) (.jump 0 [(.var
  14)]) (.jump 0 [(.var 31)]))) (.jump 0 [(.var 30)]))) (.jump 0 [(.var 29)])))))))))))))))))))))]
  (.let2 (.cmp .ugt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 [(.var 1)]) (.jump 0 [(.var
  2)]))))))] (.let2 (.cmp .ugt .w32) (.var 0) (.var 3) (.jnz (.var 0) (.jump 0 [(.var 4)]) (.jump 0
  [(.var 1)]))))] (.let2 (.cmp .ult .w32) (.var 0) (.var 7) (.jnz (.var 0) (.let2 (.cmp .ult .w32)
  (.var 1) (.var 4) (.jnz (.var 0) (.let2 (.shl .w32) (.var 2) (.imm 1) (.jump 1 [(.var 0)])) (.jump
  0 []))) (.jump 0 []))))] (.jump 0 [(.imm 256)]))))))))))

theorem ok_306 : UTblOkAt cecRawMod cecSigs 0 306 (.leaf uf_306) :=
  utbl_leaf_of_kissat_src (localIdx := 2) mem_of_Kitten rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kitten_watch_clause` (id 307, `Kissat.Src.Kitten[3]`). -/
@[expose] def uf_307 : UFlat :=
(.let1 .id (.imm 21) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 5) (.var 0)
  (.load 4 (.var 0) (.let1 .id (.imm 23) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 9) (.var 0) (.load 4 (.var 0) (.let2 (.mul .w32) (.imm 10) (.var 4) (.let2 (.add .w32) (.imm
  32) (.var 0) (.let2 (.lshr .w32) (.var 6) (.imm 1) (.let2 (.add .w32) (.var 1) (.var 0) (.let1 .id
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0) (.let2 (.shl
  .w32) (.var 11) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 3) (.var 0) (.let2 (.shl .w32) (.var 11) (.imm 2) (.let1 .id (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0) (.let1 .id (.var 15) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.let1 .id (.var 18) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.group [(.let2 (.shl .w32) (.var 32)
  (.imm 1) (.let2 .or (.var 0) (.imm 1) (.let2 (.shl .w32) (.var 1) (.imm 1) (.let2 (.shl .w32)
  (.var 1) (.imm 1) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 17) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w32) (.var 4) (.imm 1)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0)
  (.let2 .or (.var 41) (.var 11) (.store 4 (.var 0) (.var 1) (.group [(.let1 .id (.var 43) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.store 4 (.var 14) (.var 0)
  (.let1 .id (.var 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0)
  (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w32) (.var 14) (.imm 1) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.let2 .or (.var 53)
  (.var 22) (.store 4 (.var 0) (.var 1) (.group [(.let1 .id (.var 53) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 26) (.var 0) (.store 4 (.var 24) (.var 0) (.ret [])))))] (.let1
  .id (.var 53) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 26) (.var 0) (.load 4
  (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let1 .id (.var 58)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 45) (.var 0) (.store 4 (.var 29)
  (.var 0) (.jump 0 []))))) (.let1 .id (.var 58) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 31) (.var 0) (.load 4 (.var 0) (.let2 (.shl .w32) (.var 0) (.imm 1) (.let1 .id (.var
  0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 46) (.var 0) (.store 4 (.var 34)
  (.var 0) (.jump 0 [])))))))))))))))))))))))))))))))] (.let1 .id (.var 43) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var
  0) (.imm 4294967295) (.jnz (.var 0) (.let1 .id (.var 48) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 34) (.var 0) (.store 4 (.var 19) (.var 0) (.jump 0 []))))) (.let1 .id
  (.var 48) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0) (.load 4
  (.var 0) (.let2 (.shl .w32) (.var 0) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 35) (.var 0) (.store 4 (.var 24) (.var 0) (.jump 0
  [])))))))))))))))))))))))))))))))] (.let1 .id (.var 31) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 5) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 16383) (.let2
  (.cmp .eq .w32) (.var 0) (.imm 2) (.jnz (.var 0) (.jump 0 [(.imm 2147483648)]) (.jump 0 [(.imm
  0)]))))))))))))))))))))))))))))))))))))))

theorem ok_307 : UTblOkAt cecRawMod cecSigs 0 307 (.leaf uf_307) :=
  utbl_leaf_of_kissat_src (localIdx := 3) mem_of_Kitten rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kitten_assign` (id 308, `Kissat.Src.Kitten[4]`). -/
@[expose] def uf_308 : UFlat :=
(.let1 .id (.imm 21) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 4) (.var 0)
  (.load 4 (.var 0) (.let1 .id (.imm 23) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 8) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 9) (.imm 1) (.let1 .id (.imm 4)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 13) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.imm 32) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0)
  (.let2 (.add .w32) (.imm 32) (.var 12) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 21) (.var 0) (.let2 (.mul .w32) (.imm 5) (.var 16) (.let2 (.add .w32)
  (.imm 32) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 26) (.var 0) (.let2 (.mul .w32) (.imm 6) (.var 21) (.let2 (.add .w32) (.imm 32) (.var 0)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0)
  (.let2 (.mul .w32) (.imm 10) (.var 26) (.let2 (.add .w32) (.imm 32) (.var 0) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 36) (.var 0) (.let1 .id (.imm 2)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 39) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 40) (.let2 (.add .w64) (.var 5) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1
  (.var 0) (.var 1) (.let2 .xor (.var 43) (.imm 1) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 9)
  (.var 0) (.let1 (.trunc .w8) (.imm 2) (.store 1 (.var 0) (.var 1) (.let1 .id (.var 37) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.store 4 (.var 10) (.var 0)
  (.group [(.let1 .id (.var 41) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32)
  (.var 0) (.store 4 (.var 3) (.var 0) (.let1 .id (.var 40) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 30) (.var 0) (.store 4 (.var 57) (.var 0) (.let1 .id (.imm 4) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 60) (.var 0) (.let2 (.add .w32) (.var 46)
  (.imm 1) (.store 4 (.var 0) (.var 1) (.group [(.let1 .id (.var 51) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 55) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 36) (.var 0) (.group [(.store 4 (.var 0) (.var 1)
  (.ret []))] (.let2 .and (.var 68) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0)
  (.let2 .or (.var 5) (.imm 1) (.jump 0 [(.var 0)])) (.let1 (.not .w32) (.imm 1) (.let2 .and (.var
  6) (.var 0) (.jump 0 [(.var 0)]))))))))))))))] (.let1 .id (.imm 5) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 64) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32) (.var 0)
  (.imm 0) (.jnz (.var 0) (.let1 .id (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 69) (.var 0) (.let1 .id (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 72) (.var 0) (.load 4 (.var 0) (.let2 (.sub .w32) (.var 0) (.imm 1) (.store 4 (.var 0)
  (.var 5) (.jump 0 [])))))))))) (.jump 0 [])))))))))))))))))))))] (.let2 (.cmp .eq .w32) (.var 10)
  (.imm 0) (.jnz (.var 0) (.let2 (.cmp .ne .w32) (.var 50) (.imm 4294967295) (.jnz (.var 0) (.let2
  (.mul .w32) (.imm 12) (.var 47) (.let2 (.add .w32) (.imm 32) (.var 0) (.let2 (.lshr .w32) (.var
  49) (.imm 1) (.let2 (.add .w32) (.var 1) (.var 0) (.let2 (.shl .w32) (.var 47) (.imm 2) (.let2
  (.add .w32) (.var 1) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 61) (.var 0) (.let1 .id (.var 52) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 2) (.var 0) (.let1 .id (.var 55) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 2) (.var 0) (.let2 (.mul .w32) (.imm 3) (.var 62) (.let1 .id (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0) (.let1 .id (.var 70) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.load 4 (.var 0) (.group
  [(.jump 1 [(.var 0)])] (.let2 .and (.var 0) (.imm 16383) (.let2 (.cmp .ugt .w32) (.var 0) (.imm 1)
  (.jnz (.var 0) (.let1 .id (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  80) (.var 0) (.load 4 (.var 0) (.let1 .id (.imm 13) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 84) (.var 0) (.load 4 (.var 0) (.let1 .id (.imm 14) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 88) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 14) (.imm
  16383) (.let1 .id (.var 89) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 31)
  (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [(.var 0)])] (.let2 (.cmp .ult .w32) (.var 13) (.var
  85) (.jnz (.var 0) (.let2 (.add .w32) (.var 10) (.var 5) (.let2 (.add .w32) (.var 0) (.imm 1)
  (.let2 (.cmp .ule .w32) (.var 0) (.var 8) (.jnz (.var 0) (.let2 (.add .w32) (.var 13) (.imm 0)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0)
  (.store 4 (.var 101) (.var 0) (.let2 (.add .w32) (.imm 0) (.imm 1) (.group [(.let2 (.cmp .ult
  .w32) (.var 0) (.var 15) (.jnz (.var 0) (.let2 (.add .w32) (.var 12) (.var 1) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 38) (.var 0) (.load 4 (.var 0)
  (.group [(.let2 (.add .w32) (.var 7) (.imm 1) (.jump 1 [(.var 1), (.var 0)]))] (.let2 (.cmp .ne
  .w32) (.var 0) (.var 111) (.jnz (.var 0) (.let2 (.lshr .w32) (.var 1) (.imm 1) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 94) (.var 0) (.load 4 (.var 0)
  (.group [(.jump 1 [(.var 0)])] (.let2 (.cmp .ne .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0)
  (.let2 (.add .w32) (.var 33) (.var 14) (.let2 (.add .w32) (.var 0) (.imm 1) (.let2 (.cmp .ult
  .w32) (.var 0) (.var 31) (.jnz (.var 0) (.let2 (.add .w32) (.var 36) (.var 17) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 53) (.var 0) (.store 4 (.var 8)
  (.var 0) (.let2 (.add .w32) (.var 21) (.imm 1) (.jump 0 [(.var 0)]))))))) (.jump 0 [(.var
  17)]))))) (.jump 0 [(.var 14)]))))))))) (.jump 0 [(.var 8)]))))))))) (.let2 (.add .w32) (.var 21)
  (.var 2) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 38)
  (.var 0) (.store 4 (.var 110) (.var 0) (.let1 .id (.var 29) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 51) (.var 0) (.let2 (.add .w32) (.var 28) (.var 9) (.store 4 (.var 0)
  (.var 1) (.group [(.let1 .id (.var 34) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 53) (.var 0) (.let2 .or (.imm 1) (.imm 16384) (.let2 (.shl .w32) (.var 4) (.imm 16) (.let2
  .or (.var 1) (.var 0) (.store 4 (.var 0) (.var 3) (.let1 .id (.imm 13) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 124) (.var 0) (.let2 (.add .w32) (.var 39) (.var 20) (.let2
  (.add .w32) (.var 0) (.imm 1) (.store 4 (.var 0) (.var 2) (.let1 .id (.imm 1) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 129) (.var 0) (.let2 (.add .w32) (.var 48) (.imm 1)
  (.store 4 (.var 0) (.var 1) (.call 305 [(.var 131), (.imm 1)] (.let1 .id (.var 121) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 68) (.var 0) (.let2 (.shl .w32) (.var 128) (.imm
  1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0)
  (.let1 .id (.imm 29) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 140) (.var 0)
  (.load 4 (.var 0) (.group [(.jump 3 [(.var 60)])] (.let2 (.cmp .ult .w32) (.var 0) (.var 136)
  (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  7) (.var 0) (.store 4 (.var 64) (.var 0) (.let1 .id (.imm 29) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 148) (.var 0) (.let2 (.add .w32) (.var 7) (.imm 1) (.store 4 (.var 0)
  (.var 1) (.jump 0 [])))))))))) (.jump 0 []))))))))))))))))))))))))))))))))))] (.let2 (.cmp .ugt
  .w32) (.var 10) (.imm 65535) (.jnz (.var 0) (.jump 0 [(.imm 65535)]) (.jump 0 [(.var
  11)]))))))))))))))))] (.jump 0 [(.var 0), (.imm 0)])))))))) (.jump 0 [(.var 97)]))))) (.jump 0
  [(.var 94)]))))))))))))))))))))) (.jump 0 [(.var 76)])))))))))))))))))))))))))))) (.jump 0 [(.var
  51)]))) (.jump 0 [(.var 50)]))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem ok_308 : UTblOkAt cecRawMod cecSigs 0 308 (.leaf uf_308) :=
  utbl_leaf_of_kissat_src (localIdx := 4) mem_of_Kitten rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kitten_add_clause` (id 309, `Kissat.Src.Kitten[5]`). -/
@[expose] def uf_309 : UFlat :=
(.let2 (.add .w64) (.var 2) (.imm 432) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 33) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.load 4 (.var 0) (.let1 (.sext
  .w32 .w64) (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0)
  (.load 4 (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 13) (.jnz (.var 0) (.let1 .id
  (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0) (.load 4 (.var
  0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.let2 (.add .w32) (.var 0) (.imm 1) (.group [(.group
  [(.let2 (.add .w32) (.var 9) (.imm 1) (.jump 2 [(.var 1), (.var 2), (.var 0)]))] (.let2 (.cmp .ne
  .w32) (.var 10) (.imm 4294967295) (.jnz (.var 0) (.let2 (.cmp .ugt .w32) (.var 2) (.var 11) (.jnz
  (.var 0) (.jump 0 [(.var 3)]) (.jump 0 [(.var 12)]))) (.jump 0 [(.var 11)]))))] (.let2 (.cmp .ugt
  .w32) (.var 0) (.var 8) (.jnz (.var 0) (.jump 0 [(.var 1)]) (.jump 0 [(.var 9)])))))))))) (.let1
  (.sext .w32 .w64) (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 14) (.var
  0) (.store 4 (.var 5) (.var 0) (.group [(.let2 (.add .w64) (.var 19) (.imm 928) (.load 8 (.var 0)
  (.call 304 [(.var 0)] (.let1 (.trunc .w32) (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 24) (.imm 920) (.load 8 (.var 0) (.let2 (.shl
  .w32) (.var 3) (.imm 1) (.let2 (.add .w32) (.imm 1280) (.var 0) (.let1 .id (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 4) (.var 0) (.let1 .id (.imm 21) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.load 4 (.var 0) (.let1 .id (.imm
  23) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0) (.load 4 (.var 0)
  (.let2 (.cmp .eq .w32) (.var 37) (.imm 0) (.jnz (.var 0) (.let1 .id (.imm 6) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 11) (.var 0) (.store 4 (.imm 1) (.var 0) (.call 305
  [(.var 12), (.imm 1)] (.ret [(.imm 1)])))))) (.let2 (.cmp .eq .w32) (.var 38) (.imm 1) (.jnz (.var
  0) (.let1 .id (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0)
  (.load 4 (.var 0) (.let1 .id (.imm 13) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 16) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .uge .w32) (.var 4) (.var 10) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.let2 (.add .w32) (.var 1) (.imm 1) (.let1 .id (.imm 14) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 22) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32)
  (.var 4) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.mul .w32) (.imm 12) (.var 21) (.let2
  (.add .w32) (.imm 32) (.var 0) (.let2 (.lshr .w32) (.var 23) (.imm 1) (.let2 (.add .w32) (.var 1)
  (.var 0) (.let2 (.shl .w32) (.var 21) (.imm 2) (.let2 (.add .w32) (.var 1) (.var 0) (.let1 .id
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 33) (.var 0) (.let1 .id
  (.var 26) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.let1 .id
  (.var 29) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.let2 (.shl
  .w32) (.var 36) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 3) (.var 0) (.let1 .id (.var 36) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 9) (.var 0) (.let2 (.mul .w32) (.imm 3) (.var 43) (.let1 .id (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0) (.let1 .id (.var 33) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.let1 (.sext .w32 .w64) (.imm 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 86) (.var 0) (.load 4 (.var 0)
  (.store 4 (.var 0) (.var 4) (.let1 .id (.imm 13) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 60) (.var 0) (.let2 (.add .w32) (.var 43) (.imm 1) (.store 4 (.var 0) (.var 1) (.let1
  .id (.var 48) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0) (.store 4
  (.var 47) (.var 0) (.let1 .id (.var 51) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 30) (.var 0) (.store 4 (.imm 1) (.var 0) (.let1 .id (.imm 1) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 70) (.var 0) (.let2 (.add .w32) (.var 57) (.imm 1) (.store 4
  (.var 0) (.var 1) (.call 305 [(.var 72), (.imm 1)] (.let1 .id (.imm 29) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 74) (.var 0) (.load 4 (.var 0) (.group [(.ret [(.imm 1)])]
  (.let2 (.cmp .ult .w32) (.var 0) (.var 72) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 35) (.var 0) (.store 4 (.var 66) (.var 0) (.let1 .id
  (.imm 29) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 82) (.var 0) (.let2 (.add
  .w32) (.var 7) (.imm 1) (.store 4 (.var 0) (.var 1) (.jump 0 [])))))))))) (.jump 0
  [])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.let1 .id (.imm
  1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.imm 13) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 16) (.var 0)
  (.load 4 (.var 0) (.let2 (.cmp .uge .w32) (.var 4) (.var 10) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let2 (.cmp .ugt .w32) (.var 48) (.imm 16383) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w32)
  (.var 2) (.var 49) (.let1 .id (.imm 14) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 23) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32) (.var 4) (.var 0) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.let2 (.mul .w32) (.imm 12) (.var 22) (.let2 (.add .w32) (.imm 32) (.var 0)
  (.let2 (.lshr .w32) (.var 24) (.imm 1) (.let2 (.add .w32) (.var 1) (.var 0) (.let2 (.shl .w32)
  (.var 22) (.imm 2) (.let2 (.add .w32) (.var 1) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 34) (.var 0) (.let1 .id (.var 27) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.let1 .id (.var 30) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.let2 (.mul .w32) (.imm 3) (.var 37)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0)
  (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 75) (.jnz (.var 0) (.let2 (.add .w32) (.var 29)
  (.var 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 5)
  (.var 0) (.let1 .id (.var 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 83)
  (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 4) (.let2 (.add .w32) (.var 9) (.imm 1) (.jump
  0 [(.var 0)]))))))))))) (.let1 .id (.imm 13) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 49) (.var 0) (.let2 (.add .w32) (.var 32) (.var 79) (.store 4 (.var 0) (.var 1) (.let1
  .id (.var 37) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0) (.store 4
  (.var 36) (.var 0) (.let1 .id (.var 40) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 18) (.var 0) (.store 4 (.var 86) (.var 0) (.let1 .id (.imm 1) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 59) (.var 0) (.let2 (.add .w32) (.var 46) (.imm 1) (.store 4
  (.var 0) (.var 1) (.call 305 [(.var 61), (.imm 1)] (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 93) (.var 0) (.load 4 (.var 0) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 97) (.var 0) (.load 4
  (.var 0) (.call 307 [(.var 69), (.var 55), (.var 4), (.var 0)] (.ret [(.imm
  1)])))))))))))))))))))))))))))))))] (.jump 0 [(.imm
  0)])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))] (.let2 (.cmp .ne .w32) (.var
  6) (.imm 4294967295) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 33) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0) (.store 4 (.var 10) (.var 0) (.jump 0 [])))))
  (.jump 0 []))))))))))] (.jump 0 [(.var 4), (.var 0), (.imm 0)]))))))))))))

theorem ok_309 : UTblOkAt cecRawMod cecSigs 0 309 (.leaf uf_309) :=
  utbl_leaf_of_kissat_src (localIdx := 5) mem_of_Kitten rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kitten_propagate` (id 312, `Kissat.Src.Kitten[8]`). -/
@[expose] def uf_312 : UFlat :=
(.let1 .id (.imm 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.load
  4 (.var 0) (.let1 .id (.imm 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 6)
  (.var 0) (.load 4 (.var 0) (.let2 (.cmp .uge .w32) (.var 4) (.var 0) (.jnz (.var 0) (.ret [(.imm
  4294967295)]) (.let1 .id (.imm 21) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  11) (.var 0) (.load 4 (.var 0) (.let1 .id (.imm 23) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 15) (.var 0) (.load 4 (.var 0) (.let1 .id (.imm 32) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0) (.let1 .id (.var 7) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.let2 (.mul .w32) (.imm 5) (.var 10) (.let1 .id
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0) (.let1 .id
  (.var 14) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.let2 (.shl
  .w32) (.var 17) (.imm 2) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 3) (.var 0) (.let2 (.lshr .w32) (.var 21) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0) (.let2 (.shl .w32) (.var 25) (.imm 1)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0)
  (.let2 (.shl .w32) (.var 25) (.imm 2) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 3) (.var 0) (.let1 .id (.var 29) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 2) (.var 0) (.let1 .id (.var 32) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 2) (.var 0) (.let1 .id (.var 35) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 5) (.var 0) (.let2 (.mul .w32) (.imm 3) (.var 42) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0) (.let1 .id (.imm 2)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 61) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 65) (.var 0)
  (.load 4 (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 3) (.var 2) (.jnz (.var 0) (.let1 .id
  (.var 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 47) (.var 0) (.load 4 (.var
  0) (.let2 (.add .w32) (.var 8) (.imm 1) (.let2 .xor (.var 1) (.imm 1) (.let1 .id (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 42) (.var 0) (.load 4 (.var 0) (.group
  [(.let2 (.cmp .ne .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let2 (.shl .w32) (.var 1)
  (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 50)
  (.var 0) (.load 4 (.var 0) (.let2 (.add .w32) (.var 4) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 55) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64)
  (.var 13) (.imm 1) (.let2 .and (.var 1) (.imm 2147483647) (.let1 .id (.var 0) (.let2 (.add .w64)
  (.var 68) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 1) (.let1 .id (.var 1) (.let1 .id
  (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 [(.var 25), (.var 24),
  (.var 23), (.var 8), (.var 20), (.var 14)]) (.let2 (.lshr .w32) (.var 20) (.imm 1) (.let2 .and
  (.var 10) (.imm 2147483648) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 (.trunc
  .w8) (.imm 2) (.let1 .id (.var 8) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0)
  (.jnz (.var 0) (.group [(.let2 (.cmp .ne .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let2
  (.add .w64) (.var 2) (.imm 1) (.let2 (.shl .w32) (.var 2) (.imm 1) (.let1 .id (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 80) (.var 0) (.load 4 (.var 0) (.jump 0
  [(.var 5), (.var 0)]))))))) (.let1 .id (.imm 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 120) (.var 0) (.store 4 (.var 44) (.var 0) (.let1 .id (.imm 4) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 123) (.var 0) (.store 4 (.var 41) (.var 0) (.let1 .id
  (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 126) (.var 0) (.store 4
  (.var 43) (.var 0) (.let1 .id (.imm 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 129) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 4) (.let2
  (.lshr .w64) (.var 17) (.var 0) (.let2 (.add .w64) (.var 49) (.var 0) (.let2 (.add .w64) (.var 0)
  (.imm 1) (.let2 (.sub .w64) (.imm 4294967295) (.var 4) (.let1 .id (.imm 11) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 139) (.var 0) (.group [(.store 4 (.var 0) (.var 1)
  (.ret [(.var 32)]))] (.let2 (.cmp .uge .w64) (.var 4) (.var 3) (.jnz (.var 0) (.jump 0 [(.imm
  4294967295)]) (.let2 (.add .w64) (.var 9) (.var 5) (.let1 (.trunc .w32) (.var 0) (.jump 0 [(.var
  0)])))))))))))))))))))))))))))))))))] (.jump 0 [(.var 15), (.var 21)])) (.group [(.jump 1 [(.var
  1), (.var 0), (.var 32), (.var 17), (.var 29), (.var 23)])] (.let1 (.trunc .w8) (.imm 0) (.let1
  .id (.var 12) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.group
  [(.jump 1 [(.var 1), (.var 0)])] (.let2 (.cmp .eq .w32) (.var 56) (.imm 0) (.jnz (.var 0) (.let1
  .id (.imm 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 122) (.var 0) (.store 4
  (.var 40) (.var 0) (.let1 .id (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 125) (.var 0) (.store 4 (.var 42) (.var 0) (.call 308 [(.var 126), (.var 25), (.var 17)]
  (.let1 .id (.imm 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 128) (.var 0)
  (.load 4 (.var 0) (.let1 .id (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 132) (.var 0) (.load 4 (.var 0) (.jump 0 [(.var 4), (.var 0)])))))))))))))))))) (.let2
  (.lshr .w32) (.var 19) (.imm 1) (.let1 .id (.var 20) (.let2 (.add .w64) (.var 88) (.var 0) (.let1
  (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.let2 .xor (.var 23) (.imm 1) (.let1 .id (.var
  0) (.let2 (.add .w64) (.var 92) (.var 0) (.let1 (.trunc .w8) (.imm 2) (.store 1 (.var 0) (.var 1)
  (.let1 .id (.var 7) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 110) (.var 0)
  (.store 4 (.var 68) (.var 0) (.let1 .id (.var 10) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 110) (.var 0) (.store 4 (.var 25) (.var 0) (.let1 .id (.var 51) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 109) (.var 0) (.store 4 (.var 36) (.var 0) (.let2
  (.add .w32) (.var 54) (.imm 1) (.group [(.let1 .id (.var 18) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 111) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 22) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 115) (.var 0) (.group [(.store 4 (.var 0) (.var 1)
  (.jump 2 [(.var 9), (.var 8)]))] (.let2 .and (.var 45) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0)
  (.imm 0) (.jnz (.var 0) (.let2 .or (.var 5) (.imm 1) (.jump 0 [(.var 0)])) (.let1 (.not .w32)
  (.imm 1) (.let2 .and (.var 6) (.var 0) (.jump 0 [(.var 0)]))))))))))))))] (.let2 (.cmp .ugt .w32)
  (.var 54) (.imm 0) (.jnz (.var 0) (.let2 (.sub .w32) (.var 55) (.imm 1) (.jump 0 [(.var 0)]))
  (.jump 0 [(.var 55)])))))))))))))))))))))))))))))) (.jump 0 [(.var 36), (.var 35)]))))))))))))
  (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 67) (.var 0)
  (.load 4 (.var 0) (.let1 .id (.var 6) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 68) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 16383) (.let1 .id (.var 5) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 63) (.var 0) (.let1 (.sext .w32 .w64) (.imm
  0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.load 4 (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 6)
  (.var 0) (.load 4 (.var 0) (.let2 .xor (.var 4) (.var 0) (.let2 .xor (.var 0) (.var 54) (.let2
  (.add .w64) (.var 48) (.imm 1) (.let1 .id (.var 1) (.let2 (.add .w64) (.var 101) (.var 0) (.load 1
  (.var 0) (.let1 (.trunc .w8) (.imm 1) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq
  .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.add .w32) (.var 51) (.imm 1) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 102) (.var 0) (.store 4 (.var 12)
  (.var 0) (.jump 0 [(.var 62), (.var 61), (.var 11), (.var 45), (.var 57), (.var 51)])))))) (.group
  [(.let2 (.cmp .ne .w32) (.var 1) (.imm 4294967295) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm
  0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0) (.store 4 (.var 15)
  (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 27) (.var 0) (.store 4 (.var 7) (.var 0) (.let1 .id (.var 8) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0) (.store 4 (.var 76) (.var 0) (.group [(.group
  [(.let1 .id (.var 64) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 114) (.var 0)
  (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w32) (.var 67) (.imm 1) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 118) (.var 0) (.store 4 (.var 28)
  (.var 0) (.group [(.let1 .id (.var 17) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 111) (.var 0) (.store 4 (.var 76) (.var 0) (.jump 4 [(.var 81), (.var 80), (.var 30), (.var
  64), (.var 77), (.var 70)])))))] (.let1 .id (.var 17) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 111) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm
  4294967295) (.jnz (.var 0) (.let1 .id (.var 22) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 130) (.var 0) (.store 4 (.var 81) (.var 0) (.jump 0 []))))) (.let1 .id (.var 22)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 116) (.var 0) (.load 4 (.var 0)
  (.let2 (.shl .w32) (.var 0) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 131) (.var 0) (.store 4 (.var 86) (.var 0) (.jump 0
  []))))))))))))))))))))))))))] (.let2 (.cmp .eq .w32) (.var 60) (.imm 4294967295) (.jnz (.var 0)
  (.let1 .id (.var 77) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 105) (.var 0)
  (.store 4 (.var 71) (.var 0) (.jump 0 []))))) (.jump 0 []))))] (.let2 (.cmp .eq .w32) (.var 67)
  (.imm 4294967295) (.jnz (.var 0) (.let1 .id (.var 77) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 119) (.var 0) (.store 4 (.var 64) (.var 0) (.jump 0 []))))) (.let2 (.shl .w32)
  (.var 68) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 116) (.var 0) (.store 4 (.var 65) (.var 0) (.jump 0 []))))))))))))))))))))) (.let1 (.trunc
  .w8) (.imm 2) (.let1 .id (.var 9) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0)
  (.jnz (.var 0) (.group [(.let2 (.cmp .ne .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let2
  (.add .w64) (.var 2) (.imm 1) (.let2 (.shl .w32) (.var 2) (.imm 1) (.let1 .id (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 114) (.var 0) (.load 4 (.var 0) (.jump 0
  [(.var 5), (.var 0)]))))))) (.let1 .id (.imm 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 154) (.var 0) (.store 4 (.var 78) (.var 0) (.let1 .id (.imm 4) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 157) (.var 0) (.store 4 (.var 75) (.var 0) (.let1 .id
  (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 160) (.var 0) (.store 4
  (.var 77) (.var 0) (.let1 .id (.imm 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 163) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 4) (.let2
  (.lshr .w64) (.var 17) (.var 0) (.let2 (.add .w64) (.var 34) (.var 0) (.let2 (.add .w64) (.var 0)
  (.imm 1) (.let2 (.sub .w64) (.imm 4294967295) (.var 4) (.let1 .id (.imm 11) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 173) (.var 0) (.group [(.store 4 (.var 0) (.var 1)
  (.ret [(.var 66)]))] (.let2 (.cmp .uge .w64) (.var 4) (.var 3) (.jnz (.var 0) (.jump 0 [(.imm
  4294967295)]) (.let2 (.add .w64) (.var 9) (.var 5) (.let1 (.trunc .w32) (.var 0) (.jump 0 [(.var
  0)])))))))))))))))))))))))))))))))))] (.jump 0 [(.var 49), (.var 55)])) (.group [(.jump 2 [(.var
  1), (.var 0), (.var 17), (.var 51), (.var 63), (.var 57)])] (.let1 (.trunc .w8) (.imm 0) (.let1
  .id (.var 13) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.group
  [(.jump 1 [(.var 1), (.var 0)])] (.let2 (.cmp .eq .w32) (.var 90) (.imm 0) (.jnz (.var 0) (.let1
  .id (.imm 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 156) (.var 0) (.store 4
  (.var 74) (.var 0) (.let1 .id (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 159) (.var 0) (.store 4 (.var 76) (.var 0) (.call 308 [(.var 160), (.var 27), (.var 51)]
  (.let1 .id (.imm 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 162) (.var 0)
  (.load 4 (.var 0) (.let1 .id (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 166) (.var 0) (.load 4 (.var 0) (.jump 0 [(.var 4), (.var 0)])))))))))))))))))) (.let2
  (.lshr .w32) (.var 21) (.imm 1) (.let1 .id (.var 22) (.let2 (.add .w64) (.var 122) (.var 0) (.let1
  (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.let2 .xor (.var 25) (.imm 1) (.let1 .id (.var
  0) (.let2 (.add .w64) (.var 126) (.var 0) (.let1 (.trunc .w8) (.imm 2) (.store 1 (.var 0) (.var 1)
  (.let1 .id (.var 7) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 144) (.var 0)
  (.store 4 (.var 102) (.var 0) (.let1 .id (.var 10) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 144) (.var 0) (.store 4 (.var 59) (.var 0) (.let1 .id (.var 85) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 143) (.var 0) (.store 4 (.var 38) (.var 0) (.let2
  (.add .w32) (.var 88) (.imm 1) (.group [(.let1 .id (.var 18) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 145) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 22) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 149) (.var 0) (.group [(.store 4 (.var 0) (.var 1)
  (.jump 2 [(.var 9), (.var 8)]))] (.let2 .and (.var 47) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0)
  (.imm 0) (.jnz (.var 0) (.let2 .or (.var 5) (.imm 1) (.jump 0 [(.var 0)])) (.let1 (.not .w32)
  (.imm 1) (.let2 .and (.var 6) (.var 0) (.jump 0 [(.var 0)]))))))))))))))] (.let2 (.cmp .ugt .w32)
  (.var 88) (.imm 0) (.jnz (.var 0) (.let2 (.sub .w32) (.var 89) (.imm 1) (.jump 0 [(.var 0)]))
  (.jump 0 [(.var 89)])))))))))))))))))))))))))))))) (.jump 0 [(.var 70), (.var 69)]))))))))))))))]
  (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 22) (.jnz (.var 0) (.let1 .id (.var 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 22) (.var 0) (.load 4 (.var 0) (.let1 .id
  (.var 0) (.let2 (.add .w64) (.var 114) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 2)
  (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0)
  (.jump 1 [(.var 12), (.var 12), (.var 7)]) (.let2 (.add .w32) (.var 12) (.imm 1) (.jump 0 [(.var
  0)])))))))))))))) (.jump 1 [(.var 1), (.imm 4294967295), (.imm 0)])))] (.jump 0 [(.imm
  2)])))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.let1 (.sext .w32 .w64) (.imm 4)
  (.let2 (.lshr .w64) (.var 4) (.var 0) (.let2 (.add .w64) (.var 6) (.var 0) (.let2 (.add .w64)
  (.var 0) (.imm 1) (.jump 1 [(.var 16), (.var 10), (.var 9), (.var 0)])))))))] (.jump 0 [(.var 13),
  (.var 12), (.var 11), (.imm 0), (.imm 4294967295), (.var 0)])))))))))))) (.let1 .id (.imm 3)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 74) (.var 0) (.store 4 (.var 7)
  (.var 0) (.let1 .id (.imm 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 77)
  (.var 0) (.store 4 (.var 9) (.var 0) (.let1 .id (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 80) (.var 0) (.store 4 (.var 11) (.var 0) (.let1 .id (.imm 11) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 83) (.var 0) (.load 4 (.var 0) (.let1 .id
  (.var 0) (.let2 (.sub .w64) (.imm 4294967295) (.var 0) (.let1 .id (.imm 11) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 89) (.var 0) (.group [(.store 4 (.var 0) (.var 1) (.ret
  [(.imm 4294967295)]))] (.let2 (.cmp .uge .w64) (.var 19) (.var 3) (.jnz (.var 0) (.jump 0 [(.imm
  4294967295)]) (.let2 (.add .w64) (.var 5) (.var 20) (.let1 (.trunc .w32) (.var 0) (.jump 0 [(.var
  0)])))))))))))))))))))))))))))))] (.jump 0 [(.var 63), (.var 59), (.var 0), (.imm
  0)]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem ok_312 : UTblOkAt cecRawMod cecSigs 0 312 (.leaf uf_312) :=
  utbl_leaf_of_kissat_src (localIdx := 8) mem_of_Kitten rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kitten_solve` (id 318, `Kissat.Src.Kitten[14]`). -/
@[expose] def uf_318 : UFlat :=
(.let2 (.add .w64) (.var 1) (.imm 928) (.load 8 (.var 0) (.call 304 [(.var 0)] (.let1 (.trunc .w32)
  (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add
  .w64) (.var 6) (.imm 920) (.load 8 (.var 0) (.let2 (.shl .w32) (.var 3) (.imm 1) (.let2 (.add
  .w32) (.imm 1280) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 4) (.var 0) (.let1 .id (.imm 21) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 2) (.var 0) (.load 4 (.var 0) (.let1 .id (.imm 23) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 6) (.var 0) (.load 4 (.var 0) (.let1 .id (.imm 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 10) (.var 0) (.load 4 (.var 0) (.let1 .id (.imm 32)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0) (.let2 (.add .w32)
  (.imm 32) (.var 11) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 18) (.var 0) (.let2 (.mul .w32) (.imm 2) (.var 15) (.let2 (.add .w32) (.imm 32) (.var 0)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0)
  (.let2 (.mul .w32) (.imm 4) (.var 20) (.let2 (.add .w32) (.imm 32) (.var 0) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.let2 (.mul .w32)
  (.imm 5) (.var 25) (.let2 (.add .w32) (.imm 32) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 33) (.var 0) (.let2 (.mul .w32) (.imm 6) (.var 30)
  (.let2 (.add .w32) (.imm 32) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 38) (.var 0) (.let2 (.mul .w32) (.imm 9) (.var 35) (.let2 (.add .w32)
  (.imm 32) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 43) (.var 0) (.let2 (.mul .w32) (.imm 10) (.var 40) (.let2 (.add .w32) (.imm 32) (.var 0)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 48) (.var 0)
  (.let2 (.mul .w32) (.imm 12) (.var 45) (.let2 (.add .w32) (.imm 32) (.var 0) (.let2 (.lshr .w32)
  (.var 47) (.imm 1) (.let2 (.add .w32) (.var 1) (.var 0) (.let2 (.shl .w32) (.var 45) (.imm 2)
  (.let2 (.add .w32) (.var 1) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 57) (.var 0) (.let1 .id (.var 50) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 2) (.var 0) (.let1 .id (.var 53) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 2) (.var 0) (.let2 (.shl .w32) (.var 60) (.imm 1) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0) (.let1 .id (.var 60)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.let2 (.mul .w32) (.imm
  3) (.var 67) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 3)
  (.var 0) (.let1 .id (.imm 9) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 77)
  (.var 0) (.load 4 (.var 0) (.group [(.let1 .id (.imm 4) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 82) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0)
  (.var 3) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 56) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.let2 (.add
  .w32) (.var 6) (.imm 1) (.group [(.jump 1 [(.var 1), (.var 0), (.var 2)])] (.let1 .id (.var 2)
  (.let2 (.add .w64) (.var 46) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id
  (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id
  (.var 9) (.let2 (.add .w64) (.var 53) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0)
  (.var 1) (.let2 .xor (.var 12) (.imm 1) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 57) (.var 0)
  (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.let1 .id (.var 15) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 95) (.var 0) (.store 4 (.imm 0) (.var 0) (.let1 .id
  (.var 18) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 94) (.var 0) (.store 4
  (.imm 4294967295) (.var 0) (.let1 .id (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 116) (.var 0) (.let1 .id (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 119) (.var 0) (.load 4 (.var 0) (.let2 (.add .w32) (.var 0) (.imm 1) (.store 4 (.var
  0) (.var 5) (.group [(.jump 1 [(.var 1), (.var 0)])] (.let1 .id (.var 29) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 95) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32) (.var
  0) (.var 40) (.jnz (.var 0) (.let1 .id (.var 34) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 100) (.var 0) (.load 4 (.var 0) (.jump 0 [(.var 38), (.var 0)]))))) (.jump 0 [(.var
  42), (.var 41)])))))))))))))))))))))))))))))))))) (.jump 0 [(.var 16), (.var 15)]))))))))))))))))
  (.let1 .id (.imm 29) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 90) (.var 0)
  (.load 4 (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 3) (.jnz (.var 0) (.let1 .id
  (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0) (.load 4 (.var
  0) (.let2 (.add .w32) (.var 5) (.imm 1) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 45) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32)
  (.var 0) (.imm 1) (.group [(.jump 1 [(.var 1), (.var 0), (.var 11)])] (.let1 .id (.var 1) (.let2
  (.add .w64) (.var 62) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 1)
  (.let1 .id (.var 1) (.let2 (.cmp .sgt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.var 8)
  (.let2 (.add .w64) (.var 69) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1)
  (.let2 .xor (.var 11) (.imm 1) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 73) (.var 0) (.let1
  (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.let1 .id (.var 14) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 111) (.var 0) (.store 4 (.imm 0) (.var 0) (.let1 .id (.var 17)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 110) (.var 0) (.store 4 (.imm
  4294967295) (.var 0) (.let1 .id (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 132) (.var 0) (.let1 .id (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 135) (.var 0) (.load 4 (.var 0) (.let2 (.add .w32) (.var 0) (.imm 1) (.store 4 (.var 0)
  (.var 5) (.group [(.jump 1 [(.var 1), (.var 0)])] (.let1 .id (.var 28) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 111) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32) (.var 0)
  (.var 48) (.jnz (.var 0) (.let1 .id (.var 33) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 116) (.var 0) (.load 4 (.var 0) (.jump 0 [(.var 37), (.var 0)]))))) (.jump 0 [(.var
  50), (.var 49)])))))))))))))))))))))))))))))))))) (.jump 0 [(.var 24), (.var
  23)])))))))))))))))))))))))) (.let1 .id (.imm 9) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 98) (.var 0) (.store 4 (.var 6) (.var 0) (.let1 .id (.imm 4) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 101) (.var 0) (.store 4 (.imm 0) (.var 0) (.let1 .id (.imm 3)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 104) (.var 0) (.store 4 (.imm 0)
  (.var 0) (.let1 .id (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 107)
  (.var 0) (.store 4 (.imm 0) (.var 0) (.let1 .id (.imm 18) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 110) (.var 0) (.store 4 (.imm 0) (.var 0) (.let1 .id (.imm 6) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 113) (.var 0) (.load 4 (.var 0) (.let2
  (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 .id (.imm 18) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 118) (.var 0) (.store 4 (.imm 20) (.var 0) (.ret [(.imm
  20)]))))) (.let1 .id (.imm 26) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 118)
  (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let1 .id (.imm 11) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 121) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.sub
  .w64) (.imm 4294967295) (.var 0) (.group [(.let1 .id (.imm 12) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 128) (.var 0) (.store 4 (.var 3) (.var 0) (.group [(.let2 (.cmp .ult
  .w32) (.var 0) (.var 38) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 65) (.var 0) (.load 4 (.var 0) (.let2 (.add .w32) (.var 5) (.imm 1)
  (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 80) (.var 0)
  (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 67) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 96) (.var 0)
  (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 1) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2
  (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 [(.var 15)]) (.let1 (.trunc .w8) (.imm
  2) (.let1 .id (.var 5) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0)
  (.let1 .id (.imm 26) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 157) (.var 0)
  (.call 315 [(.var 158), (.var 23)] (.store 4 (.var 0) (.var 1) (.let1 .id (.imm 6) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 161) (.var 0) (.store 4 (.imm 1) (.var 0) (.let1
  .id (.imm 18) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 164) (.var 0) (.store
  4 (.imm 20) (.var 0) (.ret [(.imm 20)])))))))))))))) (.call 308 [(.var 155), (.var 11), (.var 20)]
  (.jump 0 [(.var 19)])))))))))))))))))))))))))))) (.call 312 [(.var 131)] (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let1 .id (.imm 26) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 135) (.var 0) (.call 315 [(.var 136), (.var 4)] (.store 4 (.var 0)
  (.var 1) (.let1 .id (.imm 6) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 139)
  (.var 0) (.store 4 (.imm 1) (.var 0) (.let1 .id (.imm 18) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 142) (.var 0) (.store 4 (.imm 20) (.var 0) (.ret [(.imm
  20)])))))))))))))) (.let1 .id (.imm 15) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 135) (.var 0) (.load 4 (.var 0) (.let1 .id (.imm 19) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 139) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 154) (.imm 168)
  (.load 8 (.var 0) (.group [(.let2 (.add .w64) (.var 158) (.imm 168) (.store 8 (.var 1) (.var 0)
  (.let1 .id (.imm 18) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 148) (.var 0)
  (.store 4 (.imm 0) (.var 0) (.ret [(.imm 0)])))))))] (.group [(.let2 (.cmp .ugt .w64) (.var 0)
  (.imm 0) (.jnz (.var 0) (.let2 (.sub .w64) (.var 1) (.imm 1) (.let2 (.cmp .ne .w32) (.var 3) (.imm
  4294967295) (.jnz (.var 0) (.let1 .id (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 150) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var
  0) (.let2 (.add .w64) (.var 166) (.imm 168) (.store 8 (.var 7) (.var 0) (.let1 .id (.imm 26)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 156) (.var 0) (.call 315 [(.var
  157), (.var 13)] (.store 4 (.var 0) (.var 1) (.let1 .id (.imm 6) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 160) (.var 0) (.store 4 (.imm 1) (.var 0) (.let1 .id (.imm 18) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 163) (.var 0) (.store 4 (.imm 20) (.var 0)
  (.ret [(.imm 20)])))))))))))))))) (.call 314 [(.var 153), (.var 9)] (.jnz (.var 0) (.call 312
  [(.var 154)] (.jump 0 [(.var 0), (.var 8)])) (.let2 (.add .w64) (.var 167) (.imm 168) (.store 8
  (.var 8) (.var 0) (.let1 .id (.imm 18) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 157) (.var 0) (.store 4 (.imm 0) (.var 0) (.ret [(.imm 0)]))))))))))))))) (.group [(.let1
  .id (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 151) (.var 0) (.load 4
  (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 167)
  (.imm 168) (.store 8 (.var 8) (.var 0) (.let1 .id (.imm 18) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 157) (.var 0) (.store 4 (.imm 10) (.var 0) (.ret [(.imm 10)])))))))
  (.let1 .id (.imm 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 156) (.var 0)
  (.load 4 (.var 0) (.let2 (.cmp .uge .w32) (.var 0) (.var 32) (.jnz (.var 0) (.jump 2 [(.var 15),
  (.var 12)]) (.let2 (.cmp .ne .w32) (.var 10) (.imm 4294967295) (.jnz (.var 0) (.let1 .id (.imm 2)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 162) (.var 0) (.let1 .id (.imm 2)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 165) (.var 0) (.load 4 (.var 0)
  (.let2 (.add .w32) (.var 0) (.imm 1) (.store 4 (.var 0) (.var 5) (.call 308 [(.var 168), (.var
  19), (.imm 4294967295)] (.call 312 [(.var 168)] (.jump 1 [(.var 0), (.var 22)])))))))))))) (.let1
  .id (.imm 9) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 162) (.var 0) (.load 4
  (.var 0) (.group [(.group [(.group [(.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295) (.jnz (.var
  0) (.let2 (.add .w64) (.var 186) (.imm 168) (.store 8 (.var 27) (.var 0) (.let1 .id (.imm 18)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 176) (.var 0) (.store 4 (.imm 10)
  (.var 0) (.ret [(.imm 10)]))))))) (.let1 .id (.imm 9) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 175) (.var 0) (.store 4 (.var 4) (.var 0) (.let1 .id (.var 4) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 139) (.var 0) (.load 4 (.var 0) (.let2 .xor (.var 0)
  (.var 39) (.let2 .and (.var 0) (.imm 1) (.let1 .id (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 184) (.var 0) (.let1 .id (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 187) (.var 0) (.load 4 (.var 0) (.let2 (.add .w32) (.var 0) (.imm 1)
  (.store 4 (.var 0) (.var 5) (.let2 (.shl .w32) (.var 18) (.imm 1) (.let2 .or (.var 0) (.var 9)
  (.call 308 [(.var 192), (.var 0), (.imm 4294967295)] (.call 312 [(.var 192)] (.jump 4 [(.var 0),
  (.var 46)]))))))))))))))))))))))))))] (.let2 (.cmp .eq .w32) (.var 1) (.imm 4294967295) (.jnz
  (.var 0) (.group [(.jump 1 [(.var 1), (.var 0)])] (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var
  160) (.jnz (.var 0) (.let2 (.shl .w32) (.var 1) (.imm 1) (.let1 .id (.var 0) (.let2 (.add .w64)
  (.var 126) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 1) (.let1 .id
  (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 1 [(.var 9), (.var 9)])
  (.let2 (.add .w32) (.var 9) (.imm 1) (.jump 0 [(.var 0)]))))))))))) (.jump 1 [(.var 1), (.var
  4)])))] (.jump 0 [(.imm 0)]))) (.jump 0 [(.var 3), (.var 2)]))))] (.let2 (.cmp .eq .w32) (.var 1)
  (.imm 4294967295) (.jnz (.var 0) (.let1 .id (.imm 8) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 170) (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [(.var 2), (.var 1), (.var
  0)])] (.group [(.let2 (.cmp .ult .w32) (.var 1) (.var 162) (.jnz (.var 0) (.let2 (.cmp .ult .w32)
  (.var 1) (.var 163) (.jnz (.var 0) (.let2 (.shl .w32) (.var 3) (.imm 1) (.let1 .id (.var 0) (.let2
  (.add .w64) (.var 129) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 1)
  (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 1 [(.var 11),
  (.var 11), (.var 10)]) (.let1 .id (.var 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 162) (.var 0) (.load 4 (.var 0) (.let2 (.add .w32) (.var 14) (.imm 1) (.jump 0 [(.var
  1), (.var 0)]))))))))))))))) (.jump 1 [(.var 3), (.var 10), (.var 2)]))) (.jump 1 [(.var 2), (.var
  9), (.var 1)])))] (.jump 0 [(.var 0), (.imm 0)]))))))) (.jump 0 [(.var 3), (.var 2), (.var
  1)]))))] (.group [(.let2 (.cmp .ult .w32) (.var 1) (.var 154) (.jnz (.var 0) (.let2 (.cmp .ult
  .w32) (.var 1) (.var 155) (.jnz (.var 0) (.let2 (.shl .w32) (.var 3) (.imm 1) (.let1 .id (.var 0)
  (.let2 (.add .w64) (.var 121) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id
  (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 1
  [(.var 11), (.var 11), (.var 10)]) (.let1 .id (.var 11) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 154) (.var 0) (.load 4 (.var 0) (.let2 (.add .w32) (.var 14) (.imm 1)
  (.jump 0 [(.var 1), (.var 0)]))))))))))))))) (.jump 1 [(.var 3), (.imm 4294967295), (.var 2)])))
  (.jump 1 [(.var 2), (.imm 4294967295), (.var 1)])))] (.jump 0 [(.var 0), (.imm
  0)])))))))))))))))))))))] (.group [(.let1 .id (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 150) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ult .w32) (.var 0) (.var 15) (.jnz
  (.var 0) (.let1 .id (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 155)
  (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 115) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 113)
  (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 2) (.let1 .id (.var 1) (.let1 .id (.var 1)
  (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.imm 26) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 170) (.var 0) (.call 316 [(.var 171), (.var 10)]
  (.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 185) (.imm 168) (.store 8 (.var 26) (.var 0)
  (.let1 .id (.imm 18) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 175) (.var 0)
  (.store 4 (.imm 20) (.var 0) (.ret [(.imm 20)])))))))))))) (.let1 (.trunc .w8) (.imm 1) (.let1 .id
  (.var 5) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id
  (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 174) (.var 0) (.let1 .id
  (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 177) (.var 0) (.load 4
  (.var 0) (.let2 (.add .w32) (.var 0) (.imm 1) (.store 4 (.var 0) (.var 5) (.jump 0 []))))))))))
  (.jump 1 [(.var 11)])))))))))))))))))))))) (.jump 1 [(.imm 4294967295)])))))))] (.jump 0 []))))))
  (.jump 1 [(.var 2), (.var 1)])))] (.jump 0 [(.var 11), (.var 0)]))))))))))))))))))] (.jump 0
  [(.imm 0)]))))))] (.let2 (.cmp .uge .w64) (.var 137) (.var 0) (.jnz (.var 0) (.jump 0 [(.imm
  4294967295)]) (.let2 (.add .w64) (.var 2) (.var 138) (.let1 (.trunc .w32) (.var 0) (.jump 0 [(.var
  0)]))))))))))))))))))))))))))))))))))))))))))))] (.jump 0 [(.var 7), (.var 6), (.imm 0)]))))))))]
  (.jump 0 [(.var 5), (.var 4), (.imm 0)]))))))] (.let2 (.cmp .ult .w32) (.var 0) (.var 67) (.jnz
  (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 53)
  (.var 0) (.load 4 (.var 0) (.jump 0 [(.var 0)]))))) (.jump 0 [(.imm
  0)])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  )

theorem ok_318 : UTblOkAt cecRawMod cecSigs 0 318 (.leaf uf_318) :=
  utbl_leaf_of_kissat_src (localIdx := 14) mem_of_Kitten rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_hash_pair` (id 458, `Bitblast.Src.Aig[0]`). -/
@[expose] def uf_458 : UFlat :=
(.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 2654435761) (.let1 .id (.var 2) (.let2 (.mul
  .w64) (.var 0) (.imm 2246822519) (.let2 .xor (.var 2) (.var 0) (.let1 (.sext .w32 .w64) (.imm 16)
  (.let2 (.lshr .w64) (.var 1) (.var 0) (.let2 .xor (.var 2) (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 73244475) (.let1 (.sext .w32 .w64) (.imm 16) (.let2 (.lshr .w64) (.var 1) (.var 0) (.let2
  .xor (.var 2) (.var 0) (.let1 (.trunc .w32) (.var 0) (.ret [(.var 0)]))))))))))))))

theorem ok_458 : UTblOkAt cecRawMod cecSigs 0 458 (.leaf uf_458) :=
  utbl_leaf_of_bb_src (localIdx := 0) mem_bbCore_of_Aig rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_dec_len` (id 470, `Bitblast.Src.Tseitin[1]`). -/
@[expose] def uf_470 : UFlat :=
(.let2 (.cmp .ult .w32) (.var 0) (.imm 10) (.jnz (.var 0) (.ret [(.imm 1)]) (.group [(.let2 (.cmp
  .ugt .w32) (.var 1) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 1) (.imm 1) (.let2D .udiv
  (.var 3) (.imm 10) (.jump 0 [(.var 0), (.var 1)]))) (.ret [(.var 1)])))] (.jump 0 [(.var 1), (.imm
  0)]))))

theorem ok_470 : UTblOkAt cecRawMod cecSigs 0 470 (.leaf uf_470) :=
  utbl_leaf_of_bb_src (localIdx := 1) mem_bbCore_of_Tseitin rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_lit_bytes` (id 471, `Bitblast.Src.Tseitin[2]`). -/
@[expose] def uf_471 : UFlat :=
(.let2 .and (.var 0) (.imm 1) (.let1 .id (.var 0) (.let2 (.lshr .w32) (.var 2) (.imm 1) (.let2 (.add
  .w32) (.var 0) (.imm 1) (.call 470 [(.var 0)] (.let2 (.add .w64) (.var 3) (.var 0) (.let2 (.add
  .w64) (.var 0) (.imm 1) (.ret [(.var 0)]))))))))

theorem ok_471 : UTblOkAt cecRawMod cecSigs 0 471 (.leaf uf_471) :=
  utbl_leaf_of_bb_src (localIdx := 2) mem_bbCore_of_Tseitin rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_write_dec` (id 472, `Bitblast.Src.Tseitin[3]`). -/
@[expose] def uf_472 : UFlat :=
(.call 470 [(.var 0)] (.let2 (.add .w64) (.var 2) (.var 0) (.let2 (.cmp .eq .w32) (.var 2) (.imm 0)
  (.jnz (.var 0) (.let1 (.trunc .w8) (.imm 48) (.store 1 (.var 0) (.var 5) (.ret [(.var 2)])))
  (.group [(.let2 (.cmp .ugt .w32) (.var 1) (.imm 0) (.jnz (.var 0) (.let2 (.sub .w64) (.var 1)
  (.imm 1) (.let2D .urem (.var 3) (.imm 10) (.let2 (.add .w32) (.imm 48) (.var 0) (.let1 (.trunc
  .w8) (.var 0) (.store 1 (.var 0) (.var 3) (.let2D .udiv (.var 6) (.imm 10) (.jump 0 [(.var 0),
  (.var 4)]))))))) (.ret [(.var 4)])))] (.jump 0 [(.var 3), (.var 1)]))))))

theorem ok_472 : UTblOkAt cecRawMod cecSigs 0 472 (.leaf uf_472) :=
  utbl_leaf_of_bb_src (localIdx := 3) mem_bbCore_of_Tseitin rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_write_lit` (id 473, `Bitblast.Src.Tseitin[4]`). -/
@[expose] def uf_473 : UFlat :=
(.group [(.let2 (.lshr .w32) (.var 1) (.imm 1) (.let2 (.add .w32) (.var 0) (.imm 1) (.call 472
  [(.var 2), (.var 0)] (.let1 (.trunc .w8) (.imm 32) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64)
  (.var 1) (.imm 1) (.ret [(.var 0)])))))))] (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let1 (.trunc .w8) (.imm 45) (.store 1 (.var 0) (.var 4) (.let2
  (.add .w64) (.var 4) (.imm 1) (.jump 0 [(.var 0)])))) (.jump 0 [(.var 3)])))))

theorem ok_473 : UTblOkAt cecRawMod cecSigs 0 473 (.leaf uf_473) :=
  utbl_leaf_of_bb_src (localIdx := 4) mem_bbCore_of_Tseitin rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_write_dimacs_hdr` (id 474, `Bitblast.Src.Tseitin[5]`). -/
@[expose] def uf_474 : UFlat :=
(.let1 (.trunc .w8) (.imm 112) (.store 1 (.var 0) (.var 3) (.let2 (.add .w64) (.var 3) (.imm 1)
  (.let1 (.trunc .w8) (.imm 32) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 5) (.imm 2)
  (.let1 (.trunc .w8) (.imm 99) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 7) (.imm 3)
  (.let1 (.trunc .w8) (.imm 110) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 9) (.imm 4)
  (.let1 (.trunc .w8) (.imm 102) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 11) (.imm 5)
  (.let1 (.trunc .w8) (.imm 32) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 13) (.imm 6)
  (.call 472 [(.var 0), (.var 13)] (.let1 (.trunc .w8) (.imm 32) (.store 1 (.var 0) (.var 1) (.let2
  (.add .w64) (.var 1) (.imm 1) (.call 472 [(.var 0), (.var 15)] (.let1 (.trunc .w8) (.imm 10)
  (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 1) (.imm 1) (.ret [(.var
  0)])))))))))))))))))))))))))))

theorem ok_474 : UTblOkAt cecRawMod cecSigs 0 474 (.leaf uf_474) :=
  utbl_leaf_of_bb_src (localIdx := 5) mem_bbCore_of_Tseitin rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_write_clause_end` (id 475, `Bitblast.Src.Tseitin[6]`). -/
@[expose] def uf_475 : UFlat :=
(.let1 (.trunc .w8) (.imm 48) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 1) (.imm 1)
  (.let1 (.trunc .w8) (.imm 10) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 3) (.imm 2)
  (.ret [(.var 0)])))))))

theorem ok_475 : UTblOkAt cecRawMod cecSigs 0 475 (.leaf uf_475) :=
  utbl_leaf_of_bb_src (localIdx := 6) mem_bbCore_of_Tseitin rfl rfl (by t_kernel_rfl)

end

end LeanQbe.T.Examples.Cec.NvTier2
