/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.NvTier2.Sigs
import LeanQbe.T.FlatLemmas

/-!
# CEC Tier-2 Kissat+Bitblast Leaf Certification Partition (`Cec.NvTier2.UTblLeafKB`)

Certifies 8 new Kissat (radix sort + Kitten) + 7 Bitblast Core `UFlat` leaves (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.NvTier2

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.NvCdcl

public section
/-- `UFlat` for `kissat_vector_radix_sort` (id 42, `Kissat.Src.Watch[1]`). -/
@[expose] def uf_42 : UFlat :=
  (.group [(.let2 (.cmp .ult .w64) (.var 0) (.imm 32) (.jnz (.var 0) (.let2 (.lshr .w64) (.var
  2) (.var 1) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.let2 (.cmp .ult
  .w64) (.var 0) (.imm 256) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add
  .w64) (.var 9) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1)
  (.jump 0 [(.var 0)]))))) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 8) (.jnz (.var 0)
  (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 13) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let2 (.lshr .w64) (.var 0) (.var 17) (.let2 .and (.var 0) (.imm 255)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.let2 (.mul .w64)
  (.var 2) (.imm 4) (.let2 (.add .w64) (.var 25) (.var 0) (.load 4 (.var 0) (.let2 (.add .w32)
  (.var 0) (.imm 1) (.store 4 (.var 0) (.var 4) (.let2 (.add .w64) (.var 19) (.imm 1) (.jump 0
  [(.var 0)]))))))))))))))))))))) (.group [(.let2 (.cmp .ult .w64) (.var 1) (.imm 256) (.jnz
  (.var 0) (.let2 (.mul .w64) (.var 2) (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 6) (.imm 4) (.let2 (.add .w64) (.var 18)
  (.var 0) (.let1 (.trunc .w32) (.var 7) (.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 8)
  (.var 3) (.let2 (.add .w64) (.var 10) (.imm 1) (.jump 0 [(.var 0), (.var 1)])))))))))))
  (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 13) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1)
  (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 25) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2
  (.lshr .w64) (.var 0) (.var 22) (.let2 .and (.var 0) (.imm 255) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2
  (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.let2 (.add .w64) (.var
  2) (.imm 1) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 2) (.let2 (.mul .w64) (.var
  4) (.imm 4) (.let2 (.add .w64) (.var 37) (.var 0) (.store 4 (.var 19) (.var 0) (.let2 (.add
  .w64) (.var 23) (.imm 1) (.jump 0 [(.var 0)])))))))))))))))))))))))))) (.group [(.let2 (.cmp
  .ult .w64) (.var 0) (.var 15) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add
  .w64) (.var 20) (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 21)
  (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 3) (.let2 (.add .w64) (.var 6) (.imm 1)
  (.jump 0 [(.var 0)])))))))) (.let2 (.add .w64) (.var 14) (.imm 8) (.jump 5 [(.var 0)]))))]
  (.jump 0 [(.imm 0)]))))] (.jump 0 [(.imm 0)]))))] (.jump 0 [(.imm 0), (.imm 0)]))))] (.jump 0
  [(.imm 0)]))))] (.jump 0 [(.imm 0)])) (.ret [])))) (.ret [])))] (.jump 0 [(.imm 0)]))

theorem ok_42 : UTblOkAt cecRawMod cecSigs 0 42 (.leaf uf_42) :=
  utbl_leaf_of_kissat_src (localIdx := 1) mem_of_Watch rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kitten_add_ticks` (id 286, `Kissat.Src.Kitten[1]`). -/
@[expose] def uf_286 : UFlat :=
  (.let1 .id (.imm 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0)
  (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.sub .w64) (.imm 4294967295) (.var 0) (.let1 .id
  (.imm 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.group
  [(.store 4 (.var 0) (.var 1) (.ret []))] (.let2 (.cmp .uge .w64) (.var 9) (.var 3) (.jnz (.var
  0) (.jump 0 [(.imm 4294967295)]) (.let2 (.add .w64) (.var 5) (.var 10) (.let1 (.trunc .w32)
  (.var 0) (.jump 0 [(.var 0)])))))))))))))))

theorem ok_286 : UTblOkAt cecRawMod cecSigs 0 286 (.leaf uf_286) :=
  utbl_leaf_of_kissat_src (localIdx := 1) mem_of_Kitten rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kitten_init` (id 287, `Kissat.Src.Kitten[2]`). -/
@[expose] def uf_287 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 928) (.load 8 (.var 0) (.call 285 [(.var 0)] (.let1 (.trunc
  .w32) (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret []) (.let2 (.cmp
  .ugt .w32) (.var 5) (.var 1) (.jnz (.var 0) (.ret []) (.group [(.group [(.group [(.let2 (.shl
  .w32) (.var 0) (.imm 3) (.let2 (.shl .w32) (.var 5) (.imm 2) (.group [(.let2 (.add .w64) (.var
  12) (.imm 432) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 33) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.load 4 (.var 0) (.let2 (.shl .w32) (.var
  13) (.imm 1) (.let2 (.add .w32) (.imm 1280) (.var 0) (.let2 (.add .w64) (.var 20) (.imm 920)
  (.load 8 (.var 0) (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 2) (.var 0) (.let1 .id (.imm 21) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 2) (.var 0) (.load 4 (.var 0) (.group [(.group [(.let2 (.cmp .ult .w32) (.var 0) (.imm
  32) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 9) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w32) (.var 4) (.imm 1) (.jump 0
  [(.var 0)])))))) (.let1 .id (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 9) (.var 0) (.store 4 (.var 34) (.var 0) (.let1 .id (.imm 5) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0) (.store 4 (.var 37) (.var 0) (.let1 .id (.imm
  12) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.store 4 (.imm
  16384) (.var 0) (.let1 .id (.imm 21) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 18) (.var 0) (.store 4 (.var 35) (.var 0) (.let1 .id (.imm 22) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0) (.let2 (.mul .w32) (.var 42) (.imm 3)
  (.store 4 (.var 0) (.var 1) (.let1 .id (.imm 23) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 25) (.var 0) (.store 4 (.var 39) (.var 0) (.let1 .id (.imm 14) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.let2 (.add .w64) (.var 54)
  (.imm 928) (.load 8 (.var 0) (.let2 (.add .w32) (.var 36) (.imm 32) (.let2 (.mul .w32) (.imm
  12) (.var 48) (.let2 (.add .w32) (.var 1) (.var 0) (.let2 (.lshr .w32) (.var 50) (.imm 1)
  (.let2 (.add .w32) (.var 1) (.var 0) (.let2 (.mul .w32) (.imm 6) (.var 49) (.let2 (.add .w32)
  (.var 1) (.var 0) (.let1 .id (.var 0) (.let2 (.sub .w64) (.var 8) (.var 0) (.let1 (.trunc
  .w32) (.var 0) (.store 4 (.var 0) (.var 12) (.group [(.let1 .id (.imm 32) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 43) (.var 0) (.let2 (.add .w32) (.imm 32) (.var 60)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 47) (.var 0)
  (.let2 (.mul .w32) (.imm 2) (.var 64) (.let2 (.add .w32) (.imm 32) (.var 0) (.let1 .id (.var
  0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 52) (.var 0) (.let2 (.mul
  .w32) (.imm 3) (.var 69) (.let2 (.add .w32) (.imm 32) (.var 0) (.let1 .id (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 57) (.var 0) (.let2 (.mul .w32) (.imm
  4) (.var 74) (.let2 (.add .w32) (.imm 32) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 62) (.var 0) (.let2 (.mul .w32) (.imm 6) (.var 79)
  (.let2 (.add .w32) (.imm 32) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 67) (.var 0) (.group [(.let2 (.mul .w32) (.imm 10) (.var 85) (.let2
  (.add .w32) (.imm 32) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 73) (.var 0) (.let2 (.mul .w32) (.imm 10) (.var 90) (.let2 (.add .w32) (.imm
  32) (.var 0) (.let2 (.lshr .w32) (.var 92) (.imm 1) (.let2 (.add .w32) (.var 1) (.var 0)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 80) (.var 0)
  (.let2 (.shl .w32) (.var 76) (.imm 1) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 1) (.jnz
  (.var 0) (.let1 .id (.var 1) (.let2 (.add .w64) (.var 11) (.var 0) (.let1 (.trunc .w8) (.imm
  0) (.store 1 (.var 0) (.var 1) (.let2 (.add .w32) (.var 4) (.imm 1) (.jump 0 [(.var 0)]))))))
  (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 3) (.jnz (.var 0) (.let1 .id (.var 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 7) (.var 0) (.store 4 (.imm 4294967295)
  (.var 0) (.let2 (.add .w32) (.var 4) (.imm 1) (.jump 0 [(.var 0)])))))) (.group [(.ret [])]
  (.let2 (.cmp .eq .w32) (.var 110) (.var 102) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 33)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 100) (.var 0) (.store 4 (.imm 0)
  (.var 0) (.jump 0 []))))) (.group [(.jump 1 [])] (.let2 (.cmp .ne .w32) (.var 83) (.var 103)
  (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 33) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 101) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.jump 0 []))))) (.group
  [(.jump 1 [])] (.let2 (.cmp .ult .w32) (.var 95) (.var 112) (.jnz (.var 0) (.let1 (.sext .w32
  .w64) (.imm 33) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 102) (.var 0)
  (.store 4 (.var 116) (.var 0) (.jump 0 []))))) (.jump 0 []))))))))))))] (.jump 0 [(.imm
  0)]))))] (.jump 0 [(.imm 0)])))))))))))))))] (.let2 (.cmp .ugt .w32) (.var 63) (.imm 0) (.jnz
  (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 65) (.jnz (.var 0) (.let1 .id (.var
  1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 29) (.var 0) (.store 4 (.imm
  0) (.var 0) (.let2 (.add .w32) (.var 4) (.imm 1) (.jump 0 [(.var 0)])))))) (.group [(.let2
  (.cmp .ult .w32) (.var 0) (.var 67) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0) (.store 4 (.imm 4294967295) (.var 0)
  (.let2 (.add .w32) (.var 4) (.imm 1) (.jump 0 [(.var 0)])))))) (.group [(.let2 (.cmp .ult
  .w32) (.var 0) (.var 69) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 9) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w32) (.var
  4) (.imm 1) (.jump 0 [(.var 0)])))))) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 71)
  (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 16) (.var 0) (.let2 (.add .w32) (.var 4) (.imm 1) (.store 4 (.var 0) (.var 1) (.let2
  (.add .w32) (.var 5) (.imm 1) (.jump 0 [(.var 0)]))))))) (.let1 (.sext .w32 .w64) (.imm 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 26) (.var 0) (.store 4 (.imm
  4294967295) (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 76) (.jnz (.var 0) (.let1
  .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.let2
  (.sub .w32) (.var 4) (.imm 1) (.store 4 (.var 0) (.var 1) (.let2 (.add .w32) (.var 5) (.imm 1)
  (.jump 0 [(.var 0)]))))))) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 78) (.jnz (.var 0)
  (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0)
  (.let2 (.add .w32) (.var 4) (.imm 1) (.store 4 (.var 0) (.var 1) (.let2 (.add .w32) (.var 5)
  (.imm 1) (.jump 0 [(.var 0)]))))))) (.group [(.jump 7 [(.var 1)])] (.let2 (.cmp .ugt .w32)
  (.var 108) (.imm 0) (.jnz (.var 0) (.let2 (.sub .w32) (.var 109) (.imm 1) (.let2 (.cmp .ult
  .w32) (.var 0) (.var 81) (.jnz (.var 0) (.let2 (.sub .w32) (.var 111) (.imm 1) (.let1 .id
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.store 4
  (.imm 4294967295) (.var 0) (.jump 0 [])))))) (.jump 0 [])))) (.jump 0 []))))))] (.jump 0
  [(.imm 0)]))))] (.jump 0 [(.imm 1)]))))))))] (.jump 0 [(.imm 0)]))))] (.jump 0 [(.imm 0)]))))]
  (.jump 0 [(.imm 0)]))))] (.jump 0 [(.imm 0)])) (.jump 0 [(.var
  63)])))))))))))))))))))))))))))))))] (.let2 (.cmp .eq .w32) (.var 65) (.imm 0) (.jnz (.var 0)
  (.let1 .id (.imm 7) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 44) (.var 0)
  (.store 4 (.imm 4294967295) (.var 0) (.let1 .id (.imm 8) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 47) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let1 .id (.imm 9)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 50) (.var 0) (.store 4 (.imm
  4294967295) (.var 0) (.jump 0 []))))))))))))) (.let1 .id (.imm 7) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 44) (.var 0) (.store 4 (.imm 0) (.var 0) (.let1 .id (.imm 8)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 47) (.var 0) (.let2 (.sub .w32)
  (.var 72) (.imm 1) (.store 4 (.var 0) (.var 1) (.let1 .id (.imm 9) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 51) (.var 0) (.let2 (.sub .w32) (.var 76) (.imm 1) (.store 4
  (.var 0) (.var 1) (.let1 .id (.imm 10) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 55) (.var 0) (.store 4 (.var 80) (.var 0) (.jump 0
  [])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))] (.jump 0 [(.imm 0)]))]
  (.let2 (.cmp .eq .w32) (.var 28) (.var 20) (.jnz (.var 0) (.let2 (.cmp .eq .w32) (.var 1)
  (.var 21) (.jnz (.var 0) (.let2 (.cmp .ult .w32) (.var 13) (.var 22) (.jnz (.var 0) (.jump 0
  [(.var 14)]) (.jump 0 [(.var 31)]))) (.jump 0 [(.var 30)]))) (.jump 0 [(.var
  29)])))))))))))))))))))))] (.let2 (.cmp .ugt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0
  [(.var 1)]) (.jump 0 [(.var 2)]))))))] (.let2 (.cmp .ugt .w32) (.var 0) (.var 3) (.jnz (.var
  0) (.jump 0 [(.var 4)]) (.jump 0 [(.var 1)]))))] (.let2 (.cmp .ult .w32) (.var 0) (.var 7)
  (.jnz (.var 0) (.let2 (.cmp .ult .w32) (.var 1) (.var 4) (.jnz (.var 0) (.let2 (.shl .w32)
  (.var 2) (.imm 1) (.jump 1 [(.var 0)])) (.jump 0 []))) (.jump 0 []))))] (.jump 0 [(.imm
  256)]))))))))))

theorem ok_287 : UTblOkAt cecRawMod cecSigs 0 287 (.leaf uf_287) :=
  utbl_leaf_of_kissat_src (localIdx := 2) mem_of_Kitten rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kitten_watch_clause` (id 288, `Kissat.Src.Kitten[3]`). -/
@[expose] def uf_288 : UFlat :=
  (.let1 .id (.imm 21) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 5) (.var 0)
  (.load 4 (.var 0) (.let1 .id (.imm 23) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 9) (.var 0) (.load 4 (.var 0) (.let2 (.mul .w32) (.imm 10) (.var 4) (.let2 (.add .w32)
  (.imm 32) (.var 0) (.let2 (.lshr .w32) (.var 6) (.imm 1) (.let2 (.add .w32) (.var 1) (.var 0)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0)
  (.let2 (.shl .w32) (.var 11) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 3) (.var 0) (.let2 (.shl .w32) (.var 11) (.imm 2) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0) (.let1 .id (.var 15)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.group [(.let2
  (.shl .w32) (.var 29) (.imm 1) (.let2 .or (.var 0) (.imm 1) (.let2 (.shl .w32) (.var 1) (.imm
  1) (.let2 (.shl .w32) (.var 1) (.imm 1) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 14) (.var 0) (.let1 .id (.var 35) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 4)
  (.let2 (.add .w32) (.var 8) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 22) (.var 0) (.let2 .or (.var 42) (.var 15) (.store 4 (.var 0) (.var
  1) (.let1 .id (.var 44) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 30)
  (.var 0) (.store 4 (.var 18) (.var 0) (.let1 .id (.var 15) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 29) (.var 0) (.let1 .id (.var 49) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 36) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 4)
  (.let2 (.add .w32) (.var 22) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 37) (.var 0) (.let2 .or (.var 58) (.var 30) (.store 4 (.var 0) (.var
  1) (.let1 .id (.var 58) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 45)
  (.var 0) (.store 4 (.var 32) (.var 0) (.ret [])))))))))))))))))))))))))))))))))))))))))]
  (.let1 .id (.var 28) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0)
  (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 2) (.jnz (.var 0) (.jump 0 [(.imm
  2147483648)]) (.jump 0 [(.imm 0)]))))))))))))))))))))))))))))))))))

theorem ok_288 : UTblOkAt cecRawMod cecSigs 0 288 (.leaf uf_288) :=
  utbl_leaf_of_kissat_src (localIdx := 3) mem_of_Kitten rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kitten_assign` (id 289, `Kissat.Src.Kitten[4]`). -/
@[expose] def uf_289 : UFlat :=
  (.let1 .id (.imm 21) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 4) (.var 0)
  (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 5) (.imm 1) (.let1 .id (.imm 4) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.load 4 (.var 0) (.let1 .id (.imm 32)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 13) (.var 0) (.let2 (.add .w32)
  (.imm 32) (.var 8) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 17) (.var 0) (.let2 (.mul .w32) (.imm 5) (.var 12) (.let2 (.add .w32) (.imm 32) (.var 0)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 22) (.var 0)
  (.let2 (.mul .w32) (.imm 6) (.var 17) (.let2 (.add .w32) (.imm 32) (.var 0) (.let1 .id (.var
  0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0) (.let2 (.mul
  .w32) (.imm 10) (.var 22) (.let2 (.add .w32) (.imm 32) (.var 0) (.let1 .id (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.let1 .id (.var 32)
  (.let2 (.add .w64) (.var 1) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1)
  (.let2 .xor (.var 35) (.imm 1) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 5) (.var 0) (.let1
  (.trunc .w8) (.imm 2) (.store 1 (.var 0) (.var 1) (.let1 .id (.var 33) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.let1 .id (.imm 2) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 45) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0)
  (.var 4) (.let1 .id (.var 40) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  31) (.var 0) (.store 4 (.var 48) (.var 0) (.let1 .id (.var 39) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 29) (.var 0) (.store 4 (.var 52) (.var 0) (.let1 .id (.imm
  4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 55) (.var 0) (.let2 (.add
  .w32) (.var 45) (.imm 1) (.store 4 (.var 0) (.var 1) (.group [(.let1 .id (.var 50) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.load 4 (.var 0) (.let1
  .id (.var 54) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 35) (.var 0)
  (.group [(.store 4 (.var 0) (.var 1) (.ret []))] (.let2 .and (.var 63) (.imm 1) (.let2 (.cmp
  .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 .or (.var 5) (.imm 1) (.jump 0 [(.var 0)]))
  (.let1 (.not .w32) (.imm 1) (.let2 .and (.var 6) (.var 0) (.jump 0 [(.var 0)]))))))))))))))]
  (.let1 .id (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 59) (.var 0)
  (.load 4 (.var 0) (.let2 (.cmp .ugt .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 .id (.imm 5)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 64) (.var 0) (.let1 .id (.imm 5)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 67) (.var 0) (.load 4 (.var 0)
  (.let2 (.sub .w32) (.var 0) (.imm 1) (.store 4 (.var 0) (.var 5) (.jump 0 [])))))))))) (.jump
  0 [])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem ok_289 : UTblOkAt cecRawMod cecSigs 0 289 (.leaf uf_289) :=
  utbl_leaf_of_kissat_src (localIdx := 4) mem_of_Kitten rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kitten_add_clause` (id 290, `Kissat.Src.Kitten[5]`). -/
@[expose] def uf_290 : UFlat :=
  (.let2 (.add .w64) (.var 2) (.imm 432) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 33)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.load 4 (.var 0)
  (.group [(.let2 (.add .w64) (.var 9) (.imm 928) (.load 8 (.var 0) (.call 285 [(.var 0)] (.let1
  (.trunc .w32) (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm
  0)]) (.let2 (.add .w64) (.var 14) (.imm 920) (.load 8 (.var 0) (.let2 (.shl .w32) (.var 3)
  (.imm 1) (.let2 (.add .w32) (.imm 1280) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 4) (.var 0) (.let1 .id (.imm 21) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.load 4 (.var 0) (.let1 .id (.imm 23) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0) (.load 4 (.var 0) (.let2
  (.cmp .eq .w32) (.var 27) (.imm 0) (.jnz (.var 0) (.let1 .id (.imm 6) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 11) (.var 0) (.store 4 (.imm 1) (.var 0) (.ret [(.imm
  1)]))))) (.let2 (.cmp .eq .w32) (.var 28) (.imm 1) (.jnz (.var 0) (.let2 (.mul .w32) (.imm 10)
  (.var 6) (.let2 (.add .w32) (.imm 32) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 37) (.var 0) (.load 4 (.var 0) (.let1 .id
  (.var 0) (.let2 (.add .w64) (.var 5) (.var 0) (.load 1 (.var 0) (.group [(.ret [(.imm 1)])]
  (.let1 (.trunc .w8) (.imm 2) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32)
  (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.imm 6) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 28) (.var 0) (.store 4 (.imm 1) (.var 0) (.jump 0 []))))) (.group
  [(.jump 1 [])] (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 5) (.let1 .id (.var 1) (.let2
  (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.call 289 [(.var 30), (.var 11), (.imm
  4294967295)] (.jump 0 [])) (.jump 0 []))))))))))))))))))))))))) (.let1 .id (.imm 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0) (.load 4 (.var 0) (.let1
  .id (.imm 13) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 16) (.var 0)
  (.load 4 (.var 0) (.let2 (.cmp .uge .w32) (.var 4) (.var 10) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let2 (.add .w32) (.var 1) (.var 38) (.let1 .id (.imm 14) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 22) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32) (.var 4)
  (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.mul .w32) (.imm 12) (.var 21) (.let2 (.add
  .w32) (.imm 32) (.var 0) (.let2 (.lshr .w32) (.var 23) (.imm 1) (.let2 (.add .w32) (.var 1)
  (.var 0) (.let2 (.shl .w32) (.var 21) (.imm 2) (.let2 (.add .w32) (.var 1) (.var 0) (.let1 .id
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 33) (.var 0) (.let1 .id
  (.var 26) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.let1 .id
  (.var 29) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.group
  [(.let2 (.cmp .ult .w32) (.var 0) (.var 60) (.jnz (.var 0) (.let2 (.add .w32) (.var 24) (.var
  1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 5) (.var
  0) (.let1 .id (.var 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 68) (.var
  0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 4) (.let2 (.add .w32) (.var 9) (.imm 1) (.jump 0
  [(.var 0)]))))))))))) (.let1 .id (.imm 13) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 44) (.var 0) (.let2 (.add .w32) (.var 27) (.var 64) (.store 4 (.var 0) (.var 1)
  (.let1 .id (.var 32) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 14) (.var
  0) (.store 4 (.var 31) (.var 0) (.let1 .id (.var 35) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 14) (.var 0) (.store 4 (.var 71) (.var 0) (.let1 .id (.imm 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 54) (.var 0) (.let2 (.add .w32) (.var
  41) (.imm 1) (.store 4 (.var 0) (.var 1) (.call 286 [(.var 56), (.imm 1)] (.let1 (.sext .w32
  .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 78) (.var 0)
  (.load 4 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 82) (.var 0) (.load 4 (.var 0) (.call 288 [(.var 64), (.var 50),
  (.var 4), (.var 0)] (.ret [(.imm 1)])))))))))))))))))))))))))))))))] (.jump 0 [(.imm
  0)])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))] (.let2 (.cmp .ne .w32) (.var
  0) (.imm 4294967295) (.jnz (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 9) (.jnz
  (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 13)
  (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.let2 (.add .w32) (.var 0)
  (.imm 1) (.group [(.let2 (.add .w32) (.var 8) (.imm 1) (.jump 1 [(.var 1), (.var 0)]))] (.let2
  (.cmp .ugt .w32) (.var 0) (.var 8) (.jnz (.var 0) (.jump 0 [(.var 1)]) (.jump 0 [(.var
  9)])))))))))) (.let1 (.sext .w32 .w64) (.imm 33) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 10) (.var 0) (.store 4 (.var 5) (.var 0) (.jump 1 [(.var 5)])))))))] (.jump
  0 [(.var 1), (.imm 0)])) (.jump 0 [(.var 1)]))))))))))

theorem ok_290 : UTblOkAt cecRawMod cecSigs 0 290 (.leaf uf_290) :=
  utbl_leaf_of_kissat_src (localIdx := 5) mem_of_Kitten rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kitten_propagate` (id 293, `Kissat.Src.Kitten[8]`). -/
@[expose] def uf_293 : UFlat :=
  (.let1 .id (.imm 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0)
  (.load 4 (.var 0) (.let1 .id (.imm 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 6) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .uge .w32) (.var 4) (.var 0) (.jnz (.var 0)
  (.ret [(.imm 4294967295)]) (.let1 .id (.imm 21) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 11) (.var 0) (.load 4 (.var 0) (.let1 .id (.imm 23) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.load 4 (.var 0) (.let1 .id (.imm 32)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0) (.let1 .id (.var 7)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.let2 (.mul .w32)
  (.imm 5) (.var 10) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 6) (.var 0) (.let1 .id (.var 14) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 2) (.var 0) (.let2 (.shl .w32) (.var 17) (.imm 2) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0) (.let2 (.lshr .w32) (.var 21) (.imm 1)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0)
  (.let2 (.shl .w32) (.var 25) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 3) (.var 0) (.let2 (.shl .w32) (.var 25) (.imm 2) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0) (.let1 .id (.var 29)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.let1 .id (.var 32)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.let1 .id (.imm 2)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 54) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 58) (.var 0)
  (.load 4 (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 3) (.var 2) (.jnz (.var 0) (.let1 .id
  (.var 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 40) (.var 0) (.load 4
  (.var 0) (.let2 (.add .w32) (.var 8) (.imm 1) (.let2 .xor (.var 1) (.imm 1) (.let1 .id (.var
  0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 35) (.var 0) (.load 4 (.var
  0) (.group [(.let2 (.cmp .ne .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let2 (.shl
  .w32) (.var 1) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 43) (.var 0) (.load 4 (.var 0) (.let2 (.add .w32) (.var 4) (.imm 1) (.let1 .id
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 48) (.var 0) (.load 4
  (.var 0) (.let2 (.add .w64) (.var 13) (.imm 1) (.let2 .and (.var 1) (.imm 2147483647) (.let1
  .id (.var 0) (.let2 (.add .w64) (.var 61) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm
  1) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz
  (.var 0) (.jump 0 [(.var 25), (.var 24), (.var 23), (.var 8), (.var 20), (.var 14)]) (.let2
  (.lshr .w32) (.var 20) (.imm 1) (.let2 .and (.var 10) (.imm 2147483648) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let1 (.trunc .w8) (.imm 2) (.let1 .id (.var 8) (.let1 .id
  (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.imm 3) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 110) (.var 0) (.store 4 (.var 41) (.var
  0) (.let1 .id (.imm 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 113)
  (.var 0) (.store 4 (.var 38) (.var 0) (.let1 .id (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 116) (.var 0) (.store 4 (.var 40) (.var 0) (.let1 .id (.imm 11)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 119) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 4) (.let2 (.lshr .w64) (.var 30) (.var 0)
  (.let2 (.add .w64) (.var 46) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.sub .w64)
  (.imm 4294967295) (.var 4) (.let1 .id (.imm 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 129) (.var 0) (.group [(.store 4 (.var 0) (.var 1) (.ret [(.var 29)]))]
  (.let2 (.cmp .uge .w64) (.var 4) (.var 3) (.jnz (.var 0) (.jump 0 [(.imm 4294967295)]) (.let2
  (.add .w64) (.var 9) (.var 5) (.let1 (.trunc .w32) (.var 0) (.jump 0 [(.var
  0)]))))))))))))))))))))))))))))))) (.group [(.jump 1 [(.var 1), (.var 0), (.var 32), (.var
  17), (.var 29), (.var 23)])] (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 12) (.let1 .id
  (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.lshr .w32) (.var 18)
  (.imm 1) (.let1 .id (.var 19) (.let2 (.add .w64) (.var 80) (.var 0) (.let1 (.trunc .w8) (.imm
  1) (.store 1 (.var 0) (.var 1) (.let2 .xor (.var 22) (.imm 1) (.let1 .id (.var 0) (.let2 (.add
  .w64) (.var 84) (.var 0) (.let1 (.trunc .w8) (.imm 2) (.store 1 (.var 0) (.var 1) (.let1 .id
  (.var 7) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 102) (.var 0) (.store 4
  (.var 67) (.var 0) (.let1 .id (.var 10) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 102) (.var 0) (.store 4 (.var 24) (.var 0) (.let1 .id (.var 50) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 101) (.var 0) (.store 4 (.var 35) (.var 0) (.let2
  (.add .w32) (.var 53) (.imm 1) (.group [(.let1 .id (.var 18) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 103) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 22) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 107) (.var 0) (.group [(.store 4 (.var 0)
  (.var 1) (.jump 2 [(.var 9), (.var 8)]))] (.let2 .and (.var 44) (.imm 1) (.let2 (.cmp .ne
  .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 .or (.var 5) (.imm 1) (.jump 0 [(.var 0)]))
  (.let1 (.not .w32) (.imm 1) (.let2 .and (.var 6) (.var 0) (.jump 0 [(.var 0)]))))))))))))))]
  (.let2 (.cmp .ugt .w32) (.var 53) (.imm 0) (.jnz (.var 0) (.let2 (.sub .w32) (.var 54) (.imm
  1) (.jump 0 [(.var 0)])) (.jump 0 [(.var 54)]))))))))))))))))))))))))))) (.jump 0 [(.var 36),
  (.var 35)])))))))))))) (.let2 .and (.var 23) (.imm 1) (.let1 .id (.var 3) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 61) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 7)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 62) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 63) (.var 0)
  (.let2 .xor (.var 11) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 3) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 43) (.imm 1) (.let1
  .id (.var 1) (.let2 (.add .w64) (.var 89) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm
  1) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz
  (.var 0) (.let2 (.add .w32) (.var 46) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 90) (.var 0) (.store 4 (.var 12) (.var 0) (.jump 0 [(.var
  57), (.var 56), (.var 11), (.var 40), (.var 52), (.var 46)])))))) (.group [(.let2 (.cmp .ne
  .w32) (.var 1) (.imm 4294967295) (.jnz (.var 0) (.let1 .id (.var 28) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0) (.store 4 (.var 4) (.var 0) (.let1 .id (.var
  5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 22) (.var 0) (.store 4 (.var
  68) (.var 0) (.group [(.let1 .id (.var 56) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 99) (.var 0) (.let1 .id (.var 10) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 106) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 4) (.let2 (.add
  .w32) (.var 63) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 107) (.var 0) (.store 4 (.var 29) (.var 0) (.let1 .id (.var 18) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 114) (.var 0) (.store 4 (.var 72) (.var 0) (.jump 2
  [(.var 77), (.var 76), (.var 31), (.var 60), (.var 73), (.var 66)]))))))))))))))))))] (.let2
  (.cmp .eq .w32) (.var 59) (.imm 4294967295) (.jnz (.var 0) (.let1 .id (.var 69) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 104) (.var 0) (.store 4 (.var 56) (.var 0)
  (.jump 0 []))))) (.let2 (.shl .w32) (.var 60) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 101) (.var 0) (.store 4 (.var 57) (.var 0) (.jump 0
  []))))))))))))))))) (.let2 (.add .w32) (.var 50) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 94) (.var 0) (.store 4 (.var 16) (.var 0)
  (.let1 (.trunc .w8) (.imm 2) (.let1 .id (.var 13) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32)
  (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.imm 3) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 143) (.var 0) (.store 4 (.var 74) (.var 0) (.let1 .id (.imm 4) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 146) (.var 0) (.store 4 (.var 71) (.var
  0) (.let1 .id (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 149)
  (.var 0) (.store 4 (.var 73) (.var 0) (.let1 .id (.imm 11) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 152) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext
  .w32 .w64) (.imm 4) (.let2 (.lshr .w64) (.var 63) (.var 0) (.let2 (.add .w64) (.var 35) (.var
  0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.sub .w64) (.imm 4294967295) (.var 4) (.let1
  .id (.imm 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 162) (.var 0)
  (.group [(.store 4 (.var 0) (.var 1) (.ret [(.var 62)]))] (.let2 (.cmp .uge .w64) (.var 4)
  (.var 3) (.jnz (.var 0) (.jump 0 [(.imm 4294967295)]) (.let2 (.add .w64) (.var 9) (.var 5)
  (.let1 (.trunc .w32) (.var 0) (.jump 0 [(.var 0)]))))))))))))))))))))))))))))))) (.group
  [(.jump 2 [(.var 1), (.var 0), (.var 21), (.var 50), (.var 62), (.var 56)])] (.let1 (.trunc
  .w8) (.imm 0) (.let1 .id (.var 17) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var
  0) (.jnz (.var 0) (.let2 (.lshr .w32) (.var 24) (.imm 1) (.let1 .id (.var 25) (.let2 (.add
  .w64) (.var 113) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.let2 .xor
  (.var 28) (.imm 1) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 117) (.var 0) (.let1 (.trunc
  .w8) (.imm 2) (.store 1 (.var 0) (.var 1) (.let1 .id (.var 7) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 135) (.var 0) (.store 4 (.var 100) (.var 0) (.let1 .id (.var
  10) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 135) (.var 0) (.store 4
  (.var 57) (.var 0) (.let1 .id (.var 83) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 134) (.var 0) (.store 4 (.var 41) (.var 0) (.let2 (.add .w32) (.var 86) (.imm 1)
  (.group [(.let1 .id (.var 18) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  136) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 22) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 140) (.var 0) (.group [(.store 4 (.var 0) (.var 1) (.jump 2 [(.var
  9), (.var 8)]))] (.let2 .and (.var 50) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let2 .or (.var 5) (.imm 1) (.jump 0 [(.var 0)])) (.let1 (.not .w32) (.imm 1) (.let2
  .and (.var 6) (.var 0) (.jump 0 [(.var 0)]))))))))))))))] (.let2 (.cmp .ugt .w32) (.var 86)
  (.imm 0) (.jnz (.var 0) (.let2 (.sub .w32) (.var 87) (.imm 1) (.jump 0 [(.var 0)])) (.jump 0
  [(.var 87)]))))))))))))))))))))))))))) (.jump 0 [(.var 69), (.var 68)])))))))))))))))))))]
  (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 17) (.jnz (.var 0) (.let1 .id (.var 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0) (.load 4 (.var 0) (.let1
  .id (.var 0) (.let2 (.add .w64) (.var 102) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8)
  (.imm 2) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .ne .w32) (.var 1) (.var 0)
  (.jnz (.var 0) (.jump 1 [(.var 12), (.var 12), (.var 7)]) (.let2 (.add .w32) (.var 12) (.imm
  1) (.jump 0 [(.var 0)])))))))))))))) (.jump 1 [(.var 1), (.imm 4294967295), (.imm 0)])))]
  (.jump 0 [(.imm 2)]))))))))))))))))))))))))))))))))))))))))))))))))))))) (.let1 (.sext .w32
  .w64) (.imm 4) (.let2 (.lshr .w64) (.var 4) (.var 0) (.let2 (.add .w64) (.var 6) (.var 0)
  (.let2 (.add .w64) (.var 0) (.imm 1) (.jump 1 [(.var 16), (.var 10), (.var 9), (.var
  0)])))))))] (.jump 0 [(.var 13), (.var 12), (.var 11), (.imm 0), (.imm 4294967295), (.var
  0)])))))))))))) (.let1 .id (.imm 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 67) (.var 0) (.store 4 (.var 7) (.var 0) (.let1 .id (.imm 4) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 70) (.var 0) (.store 4 (.var 9) (.var 0) (.let1 .id (.imm 5)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 73) (.var 0) (.store 4 (.var 11)
  (.var 0) (.let1 .id (.imm 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  76) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.sub .w64) (.imm 4294967295) (.var
  0) (.let1 .id (.imm 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 82)
  (.var 0) (.group [(.store 4 (.var 0) (.var 1) (.ret [(.imm 4294967295)]))] (.let2 (.cmp .uge
  .w64) (.var 19) (.var 3) (.jnz (.var 0) (.jump 0 [(.imm 4294967295)]) (.let2 (.add .w64) (.var
  5) (.var 20) (.let1 (.trunc .w32) (.var 0) (.jump 0 [(.var 0)])))))))))))))))))))))))))))))]
  (.jump 0 [(.var 56), (.var 52), (.var 0), (.imm
  0)])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem ok_293 : UTblOkAt cecRawMod cecSigs 0 293 (.leaf uf_293) :=
  utbl_leaf_of_kissat_src (localIdx := 8) mem_of_Kitten rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kitten_solve` (id 296, `Kissat.Src.Kitten[11]`). -/
@[expose] def uf_296 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 928) (.load 8 (.var 0) (.call 285 [(.var 0)] (.let1 (.trunc
  .w32) (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let2 (.add .w64) (.var 6) (.imm 920) (.load 8 (.var 0) (.let2 (.shl .w32) (.var 3) (.imm 1)
  (.let2 (.add .w32) (.imm 1280) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 4) (.var 0) (.let1 .id (.imm 21) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 2) (.var 0) (.load 4 (.var 0) (.group [(.let1 .id (.imm 6) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0) (.load 4 (.var 0) (.let2
  (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 .id (.imm 18) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 11) (.var 0) (.store 4 (.imm 20) (.var 0) (.ret [(.imm
  20)]))))) (.let1 .id (.imm 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  11) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.sub .w64) (.imm 4294967295) (.var
  0) (.group [(.let1 .id (.imm 12) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  18) (.var 0) (.store 4 (.var 3) (.var 0) (.let1 .id (.imm 18) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0) (.store 4 (.imm 0) (.var 0) (.call 293 [(.var
  22)] (.let2 (.cmp .ne .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let1 .id (.imm 6)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 26) (.var 0) (.store 4 (.imm 1)
  (.var 0) (.let1 .id (.imm 18) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  29) (.var 0) (.store 4 (.imm 20) (.var 0) (.ret [(.imm 20)]))))))))) (.let2 (.mul .w32) (.imm
  2) (.var 20) (.let2 (.add .w32) (.imm 32) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.let2 (.mul .w32) (.imm 6) (.var 25)
  (.let2 (.add .w32) (.imm 32) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 33) (.var 0) (.let2 (.mul .w32) (.imm 9) (.var 30) (.let2 (.add .w32)
  (.imm 32) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 38) (.var 0) (.let2 (.mul .w32) (.imm 10) (.var 35) (.let2 (.add .w32) (.imm 32) (.var
  0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 43) (.var
  0) (.let1 .id (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 46) (.var
  0) (.load 4 (.var 0) (.let1 .id (.imm 15) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 50) (.var 0) (.load 4 (.var 0) (.let1 .id (.imm 19) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 54) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 69)
  (.imm 168) (.load 8 (.var 0) (.group [(.group [(.let2 (.add .w64) (.var 73) (.imm 168) (.store
  8 (.var 1) (.var 0) (.let1 .id (.imm 18) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 63) (.var 0) (.store 4 (.imm 0) (.var 0) (.ret [(.imm 0)])))))))] (.let1 .id (.imm
  11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 62) (.var 0) (.load 4 (.var
  0) (.let2 (.cmp .ult .w32) (.var 0) (.var 48) (.jnz (.var 0) (.let2 (.cmp .ugt .w64) (.var 5)
  (.imm 0) (.jnz (.var 0) (.let2 (.sub .w64) (.var 6) (.imm 1) (.let2 (.cmp .ne .w32) (.var 8)
  (.imm 4294967295) (.jnz (.var 0) (.let1 .id (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 70) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm
  0) (.jnz (.var 0) (.let2 (.add .w64) (.var 86) (.imm 168) (.store 8 (.var 7) (.var 0) (.let1
  .id (.imm 6) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 76) (.var 0)
  (.store 4 (.imm 1) (.var 0) (.let1 .id (.imm 18) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 79) (.var 0) (.store 4 (.imm 20) (.var 0) (.ret [(.imm 20)])))))))))))
  (.call 295 [(.var 73), (.var 14)] (.jnz (.var 0) (.call 293 [(.var 74)] (.jump 1 [(.var 0),
  (.var 8)])) (.let2 (.add .w64) (.var 87) (.imm 168) (.store 8 (.var 8) (.var 0) (.let1 .id
  (.imm 18) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 77) (.var 0) (.store 4
  (.imm 0) (.var 0) (.ret [(.imm 0)]))))))))))))))) (.group [(.let1 .id (.imm 5) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 71) (.var 0) (.load 4 (.var 0) (.let2 (.cmp
  .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 87) (.imm 168) (.store 8
  (.var 8) (.var 0) (.let1 .id (.imm 18) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 77) (.var 0) (.store 4 (.imm 10) (.var 0) (.ret [(.imm 10)]))))))) (.let1 .id (.imm 9)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 76) (.var 0) (.load 4 (.var 0)
  (.group [(.group [(.group [(.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 100) (.imm 168) (.store 8 (.var 21) (.var 0) (.let1 .id (.imm 18)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 90) (.var 0) (.store 4 (.imm 10)
  (.var 0) (.ret [(.imm 10)]))))))) (.let1 .id (.imm 9) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 89) (.var 0) (.store 4 (.var 4) (.var 0) (.let1 .id (.var 4) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 58) (.var 0) (.load 4 (.var 0) (.let2
  .xor (.var 0) (.var 38) (.let2 .and (.var 0) (.imm 1) (.let1 .id (.imm 2) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 98) (.var 0) (.let1 .id (.imm 2) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 101) (.var 0) (.load 4 (.var 0) (.let2 (.add .w32)
  (.var 0) (.imm 1) (.store 4 (.var 0) (.var 5) (.let2 (.shl .w32) (.var 18) (.imm 1) (.let2 .or
  (.var 0) (.var 9) (.call 289 [(.var 106), (.var 0), (.imm 4294967295)] (.call 293 [(.var 106)]
  (.jump 5 [(.var 0), (.var 40)]))))))))))))))))))))))))))] (.let2 (.cmp .eq .w32) (.var 1)
  (.imm 4294967295) (.jnz (.var 0) (.group [(.jump 1 [(.var 1), (.var 0)])] (.group [(.let2
  (.cmp .ult .w32) (.var 0) (.var 38) (.jnz (.var 0) (.let2 (.shl .w32) (.var 1) (.imm 1) (.let1
  .id (.var 0) (.let2 (.add .w64) (.var 45) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm
  0) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz
  (.var 0) (.jump 1 [(.var 9), (.var 9)]) (.let2 (.add .w32) (.var 9) (.imm 1) (.jump 0 [(.var
  0)]))))))))))) (.jump 1 [(.var 1), (.var 4)])))] (.jump 0 [(.imm 0)]))) (.jump 0 [(.var 3),
  (.var 2)]))))] (.let2 (.cmp .eq .w32) (.var 1) (.imm 4294967295) (.jnz (.var 0) (.let1 .id
  (.imm 8) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 84) (.var 0) (.load 4
  (.var 0) (.group [(.jump 1 [(.var 2), (.var 1), (.var 0)])] (.group [(.let2 (.cmp .ult .w32)
  (.var 1) (.var 40) (.jnz (.var 0) (.let2 (.cmp .ult .w32) (.var 1) (.var 41) (.jnz (.var 0)
  (.let2 (.shl .w32) (.var 3) (.imm 1) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 48) (.var 0)
  (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2
  (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 1 [(.var 11), (.var 11), (.var 10)])
  (.let1 .id (.var 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 71) (.var
  0) (.load 4 (.var 0) (.let2 (.add .w32) (.var 14) (.imm 1) (.jump 0 [(.var 1), (.var
  0)]))))))))))))))) (.jump 1 [(.var 3), (.var 10), (.var 2)]))) (.jump 1 [(.var 2), (.var 9),
  (.var 1)])))] (.jump 0 [(.var 0), (.imm 0)]))))))) (.jump 0 [(.var 3), (.var 2), (.var
  1)]))))] (.group [(.let2 (.cmp .ult .w32) (.var 1) (.var 32) (.jnz (.var 0) (.let2 (.cmp .ult
  .w32) (.var 1) (.var 33) (.jnz (.var 0) (.let2 (.shl .w32) (.var 3) (.imm 1) (.let1 .id (.var
  0) (.let2 (.add .w64) (.var 40) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1
  .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0)
  (.jump 1 [(.var 11), (.var 11), (.var 10)]) (.let1 .id (.var 11) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 63) (.var 0) (.load 4 (.var 0) (.let2 (.add .w32) (.var 14)
  (.imm 1) (.jump 0 [(.var 1), (.var 0)]))))))))))))))) (.jump 1 [(.var 3), (.imm 4294967295),
  (.var 2)]))) (.jump 1 [(.var 2), (.imm 4294967295), (.var 1)])))] (.jump 0 [(.var 0), (.imm
  0)])))))))))))))] (.let2 (.cmp .ugt .w32) (.var 16) (.imm 0) (.jnz (.var 0) (.group [(.jnz
  (.var 0) (.jump 3 [(.var 2), (.var 5)]) (.jump 1 [(.var 2)]))] (.group [(.let2 (.cmp .ult
  .w32) (.var 0) (.var 18) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 34) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add
  .w64) (.var 32) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 2) (.let1 .id (.var 1)
  (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 95) (.imm 168) (.store 8 (.var 16) (.var 0) (.let1 .id (.imm 18) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 85) (.var 0) (.store 4 (.imm 20) (.var 0) (.ret
  [(.imm 20)]))))))) (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 5) (.let1 .id (.var 1) (.let2
  (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.imm 2) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 88) (.var 0) (.let1 .id (.imm 2) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 91) (.var 0) (.load 4 (.var 0) (.let2 (.add .w32) (.var
  0) (.imm 1) (.store 4 (.var 0) (.var 5) (.call 289 [(.var 94), (.var 19), (.imm 4294967295)]
  (.call 293 [(.var 94)] (.jump 1 [(.var 0), (.var 25), (.imm 1)])))))))))))) (.let2 (.add .w32)
  (.var 16) (.imm 1) (.jump 0 [(.var 0)]))))))))))))))))))) (.jump 1 [(.var 12), (.var 1), (.imm
  0)])))] (.jump 0 [(.imm 0)]))) (.jump 0 [(.var 10)]))))))) (.jump 0 []))) (.jump 0 []))))))))]
  (.jump 0 [(.var 35), (.var 0)])))))))))))))))))))))))))))))))))))))))))))))))] (.let2 (.cmp
  .uge .w64) (.var 27) (.var 0) (.jnz (.var 0) (.jump 0 [(.imm 4294967295)]) (.let2 (.add .w64)
  (.var 2) (.var 28) (.let1 (.trunc .w32) (.var 0) (.jump 0 [(.var 0)]))))))))))))))))))] (.let1
  .id (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0) (.load
  4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.call 292 [(.var 9), (.imm
  0)] (.jump 0 [])) (.jump 0 [])))))))))))))))))))))))))

theorem ok_296 : UTblOkAt cecRawMod cecSigs 0 296 (.leaf uf_296) :=
  utbl_leaf_of_kissat_src (localIdx := 11) mem_of_Kitten rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_hash_pair` (id 425, `Bitblast.Src.Aig[0]`). -/
@[expose] def uf_425 : UFlat :=
  (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 2654435761) (.let1 .id (.var 2) (.let2
  (.mul .w64) (.var 0) (.imm 2246822519) (.let2 .xor (.var 2) (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 16) (.let2 (.lshr .w64) (.var 1) (.var 0) (.let2 .xor (.var 2) (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 73244475) (.let1 (.sext .w32 .w64) (.imm 16) (.let2 (.lshr .w64) (.var 1)
  (.var 0) (.let2 .xor (.var 2) (.var 0) (.let1 (.trunc .w32) (.var 0) (.ret [(.var
  0)]))))))))))))))

theorem ok_425 : UTblOkAt cecRawMod cecSigs 0 425 (.leaf uf_425) :=
  utbl_leaf_of_bb_src (localIdx := 0) mem_bbCore_of_Aig rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_dec_len` (id 437, `Bitblast.Src.Tseitin[1]`). -/
@[expose] def uf_437 : UFlat :=
  (.let2 (.cmp .ult .w32) (.var 0) (.imm 10) (.jnz (.var 0) (.ret [(.imm 1)]) (.group [(.let2
  (.cmp .ugt .w32) (.var 1) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 1) (.imm 1) (.let2D
  .udiv (.var 3) (.imm 10) (.jump 0 [(.var 0), (.var 1)]))) (.ret [(.var 1)])))] (.jump 0 [(.var
  1), (.imm 0)]))))

theorem ok_437 : UTblOkAt cecRawMod cecSigs 0 437 (.leaf uf_437) :=
  utbl_leaf_of_bb_src (localIdx := 1) mem_bbCore_of_Tseitin rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_lit_bytes` (id 438, `Bitblast.Src.Tseitin[2]`). -/
@[expose] def uf_438 : UFlat :=
  (.let2 .and (.var 0) (.imm 1) (.let1 .id (.var 0) (.let2 (.lshr .w32) (.var 2) (.imm 1) (.let2
  (.add .w32) (.var 0) (.imm 1) (.call 437 [(.var 0)] (.let2 (.add .w64) (.var 3) (.var 0)
  (.let2 (.add .w64) (.var 0) (.imm 1) (.ret [(.var 0)]))))))))

theorem ok_438 : UTblOkAt cecRawMod cecSigs 0 438 (.leaf uf_438) :=
  utbl_leaf_of_bb_src (localIdx := 2) mem_bbCore_of_Tseitin rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_write_dec` (id 439, `Bitblast.Src.Tseitin[3]`). -/
@[expose] def uf_439 : UFlat :=
  (.call 437 [(.var 0)] (.let2 (.add .w64) (.var 2) (.var 0) (.let2 (.cmp .eq .w32) (.var 2)
  (.imm 0) (.jnz (.var 0) (.let1 (.trunc .w8) (.imm 48) (.store 1 (.var 0) (.var 5) (.ret [(.var
  2)]))) (.group [(.let2 (.cmp .ugt .w32) (.var 1) (.imm 0) (.jnz (.var 0) (.let2 (.sub .w64)
  (.var 1) (.imm 1) (.let2D .urem (.var 3) (.imm 10) (.let2 (.add .w32) (.imm 48) (.var 0)
  (.let1 (.trunc .w8) (.var 0) (.store 1 (.var 0) (.var 3) (.let2D .udiv (.var 6) (.imm 10)
  (.jump 0 [(.var 0), (.var 4)]))))))) (.ret [(.var 4)])))] (.jump 0 [(.var 3), (.var 1)]))))))

theorem ok_439 : UTblOkAt cecRawMod cecSigs 0 439 (.leaf uf_439) :=
  utbl_leaf_of_bb_src (localIdx := 3) mem_bbCore_of_Tseitin rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_write_lit` (id 440, `Bitblast.Src.Tseitin[4]`). -/
@[expose] def uf_440 : UFlat :=
  (.group [(.let2 (.lshr .w32) (.var 1) (.imm 1) (.let2 (.add .w32) (.var 0) (.imm 1) (.call 439
  [(.var 2), (.var 0)] (.let1 (.trunc .w8) (.imm 32) (.store 1 (.var 0) (.var 1) (.let2 (.add
  .w64) (.var 1) (.imm 1) (.ret [(.var 0)])))))))] (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp
  .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 (.trunc .w8) (.imm 45) (.store 1 (.var 0)
  (.var 4) (.let2 (.add .w64) (.var 4) (.imm 1) (.jump 0 [(.var 0)])))) (.jump 0 [(.var 3)])))))

theorem ok_440 : UTblOkAt cecRawMod cecSigs 0 440 (.leaf uf_440) :=
  utbl_leaf_of_bb_src (localIdx := 4) mem_bbCore_of_Tseitin rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_write_dimacs_hdr` (id 441, `Bitblast.Src.Tseitin[5]`). -/
@[expose] def uf_441 : UFlat :=
  (.let1 (.trunc .w8) (.imm 112) (.store 1 (.var 0) (.var 3) (.let2 (.add .w64) (.var 3) (.imm
  1) (.let1 (.trunc .w8) (.imm 32) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 5) (.imm
  2) (.let1 (.trunc .w8) (.imm 99) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 7) (.imm
  3) (.let1 (.trunc .w8) (.imm 110) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 9)
  (.imm 4) (.let1 (.trunc .w8) (.imm 102) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var
  11) (.imm 5) (.let1 (.trunc .w8) (.imm 32) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64)
  (.var 13) (.imm 6) (.call 439 [(.var 0), (.var 13)] (.let1 (.trunc .w8) (.imm 32) (.store 1
  (.var 0) (.var 1) (.let2 (.add .w64) (.var 1) (.imm 1) (.call 439 [(.var 0), (.var 15)] (.let1
  (.trunc .w8) (.imm 10) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 1) (.imm 1) (.ret
  [(.var 0)])))))))))))))))))))))))))))

theorem ok_441 : UTblOkAt cecRawMod cecSigs 0 441 (.leaf uf_441) :=
  utbl_leaf_of_bb_src (localIdx := 5) mem_bbCore_of_Tseitin rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_write_clause_end` (id 442, `Bitblast.Src.Tseitin[6]`). -/
@[expose] def uf_442 : UFlat :=
  (.let1 (.trunc .w8) (.imm 48) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 1) (.imm 1)
  (.let1 (.trunc .w8) (.imm 10) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 3) (.imm 2)
  (.ret [(.var 0)])))))))

theorem ok_442 : UTblOkAt cecRawMod cecSigs 0 442 (.leaf uf_442) :=
  utbl_leaf_of_bb_src (localIdx := 6) mem_bbCore_of_Tseitin rfl rfl (by t_kernel_rfl)

end

end LeanQbe.T.Examples.Cec.NvTier2
