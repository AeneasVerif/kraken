/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.NvCdcl.Sigs
import LeanQbe.T.FlatLemmas

/-!
# Bitblast+Kissat `UTbl` Leaf Certification Partition `B2`

Certifies 18 pre-compiled `UFlat` leaves via `t_kernel_rfl` (`<= std3`,
`0` `Kissat.Proof.*` / `Bitblast.Proofs.*` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Bitblast.Src.Full

public section
/-- `UFlat` for `bv_write_dec` (id 472, `Src.Tseitin[3]`). -/
@[expose] def uf_472 : UFlat :=
(.call 470 [(.var 0)] (.let2 (.add .w64) (.var 2) (.var 0) (.let2 (.cmp .eq .w32) (.var 2) (.imm 0)
  (.jnz (.var 0) (.let1 (.trunc .w8) (.imm 48) (.store 1 (.var 0) (.var 5) (.ret [(.var 2)])))
  (.group [(.let2 (.cmp .ugt .w32) (.var 1) (.imm 0) (.jnz (.var 0) (.let2 (.sub .w64) (.var 1)
  (.imm 1) (.let2D .urem (.var 3) (.imm 10) (.let2 (.add .w32) (.imm 48) (.var 0) (.let1 (.trunc
  .w8) (.var 0) (.store 1 (.var 0) (.var 3) (.let2D .udiv (.var 6) (.imm 10) (.jump 0 [(.var 0),
  (.var 4)]))))))) (.ret [(.var 4)])))] (.jump 0 [(.var 3), (.var 1)]))))))

theorem ok_472 : UTblOkAt kbRawMod kbSigs 0 472 (.leaf uf_472) :=
  utbl_leaf_of_bb_src (localIdx := 3)
    mem_of_Tseitin rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `bv_write_lit` (id 473, `Src.Tseitin[4]`). -/
@[expose] def uf_473 : UFlat :=
(.group [(.let2 (.lshr .w32) (.var 1) (.imm 1) (.let2 (.add .w32) (.var 0) (.imm 1) (.call 472
  [(.var 2), (.var 0)] (.let1 (.trunc .w8) (.imm 32) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64)
  (.var 1) (.imm 1) (.ret [(.var 0)])))))))] (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let1 (.trunc .w8) (.imm 45) (.store 1 (.var 0) (.var 4) (.let2
  (.add .w64) (.var 4) (.imm 1) (.jump 0 [(.var 0)])))) (.jump 0 [(.var 3)])))))

theorem ok_473 : UTblOkAt kbRawMod kbSigs 0 473 (.leaf uf_473) :=
  utbl_leaf_of_bb_src (localIdx := 4)
    mem_of_Tseitin rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `bv_write_dimacs_hdr` (id 474, `Src.Tseitin[5]`). -/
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

theorem ok_474 : UTblOkAt kbRawMod kbSigs 0 474 (.leaf uf_474) :=
  utbl_leaf_of_bb_src (localIdx := 5)
    mem_of_Tseitin rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `bv_write_clause_end` (id 475, `Src.Tseitin[6]`). -/
@[expose] def uf_475 : UFlat :=
(.let1 (.trunc .w8) (.imm 48) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 1) (.imm 1)
  (.let1 (.trunc .w8) (.imm 10) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 3) (.imm 2)
  (.ret [(.var 0)])))))))

theorem ok_475 : UTblOkAt kbRawMod kbSigs 0 475 (.leaf uf_475) :=
  utbl_leaf_of_bb_src (localIdx := 6)
    mem_of_Tseitin rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `bv_dimacs_write` (id 476, `Src.Tseitin[7]`). -/
@[expose] def uf_476 : UFlat :=
(.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.load 8 (.var 2) (.let2 (.add .w64) (.var
  0) (.imm 128) (.group [(.let2 (.add .w64) (.var 4) (.imm 120) (.store 4 (.imm 1) (.var 0) (.let2
  (.add .w64) (.var 5) (.imm 72) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 6) (.imm 124)
  (.store 4 (.imm 0) (.var 0) (.ret [(.imm 0)])))))))] (.let2 (.add .w64) (.var 4) (.imm 8) (.load 8
  (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 2) (.jnz (.var 0) (.jump 0 []) (.let2 (.add .w64)
  (.var 7) (.imm 8) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.var 5) (.let2 (.cmp .ugt .w64)
  (.imm 12) (.var 0) (.jnz (.var 0) (.jump 0 []) (.let2 (.add .w64) (.var 11) (.imm 8) (.load 8
  (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 12) (.call 474 [(.var 0), (.imm 0), (.imm 1)] (.call
  475 [(.var 0)] (.let2 (.add .w64) (.var 16) (.imm 72) (.store 8 (.var 3) (.var 0) (.let2 (.add
  .w64) (.var 17) (.imm 124) (.store 4 (.imm 12) (.var 0) (.ret [(.imm 1)]))))))))))))))))))))))
  (.let2 (.add .w64) (.var 2) (.imm 100) (.load 4 (.var 0) (.let2 (.add .w64) (.var 4) (.imm 96)
  (.load 4 (.var 0) (.group [(.let2 (.add .w64) (.var 6) (.imm 120) (.store 4 (.imm 1) (.var 0)
  (.let2 (.add .w64) (.var 7) (.imm 72) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 8)
  (.imm 124) (.store 4 (.imm 0) (.var 0) (.ret [(.imm 0)])))))))] (.let2 (.cmp .ule .w32) (.var 2)
  (.var 0) (.jnz (.var 0) (.jump 0 []) (.let2 (.add .w64) (.var 7) (.imm 64) (.load 8 (.var 0)
  (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.let2 (.add .w64) (.var 10)
  (.imm 64) (.load 8 (.var 0) (.let2 (.add .w64) (.var 12) (.imm 24) (.load 8 (.var 0) (.let2 (.lshr
  .w32) (.var 13) (.imm 1) (.let2 (.add .w32) (.var 0) (.imm 1) (.let1 .id (.var 0) (.let2 (.cmp
  .uge .w64) (.var 0) (.imm 268435456) (.jnz (.var 0) (.let2 (.add .w64) (.var 18) (.imm 120)
  (.store 4 (.imm 1) (.var 0) (.let2 (.add .w64) (.var 19) (.imm 72) (.store 8 (.imm 0) (.var 0)
  (.let2 (.add .w64) (.var 20) (.imm 124) (.store 4 (.imm 0) (.var 0) (.ret [(.imm 0)]))))))) (.call
  471 [(.var 17)] (.let2 (.add .w64) (.var 0) (.imm 2) (.let2 (.add .w32) (.var 14) (.imm 1) (.group
  [(.let2 (.cmp .ult .w32) (.var 0) (.var 21) (.jnz (.var 0) (.group [(.let2 (.add .w32) (.var 4)
  (.imm 1) (.jump 1 [(.var 3), (.var 2), (.var 1), (.var 0)]))] (.let1 .id (.var 1) (.let2 (.add
  .w64) (.var 15) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 1) (.let1
  .id (.var 1) (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.var 8) (.let2
  (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 21) (.var 0) (.load 8 (.var 0) (.let2 .and
  (.var 0) (.imm 4294967295) (.let1 (.trunc .w32) (.var 0) (.let1 (.sext .w32 .w64) (.imm 32) (.let2
  (.lshr .w64) (.var 3) (.var 0) (.let1 (.trunc .w32) (.var 0) (.group [(.let2 (.add .w32) (.var 21)
  (.imm 1) (.group [(.group [(.jump 3 [(.var 2), (.var 1), (.var 0)])] (.let2 (.cmp .ne .w32) (.var
  5) (.imm 0) (.jnz (.var 0) (.let2 (.lshr .w32) (.var 5) (.imm 1) (.let2 (.add .w32) (.var 0) (.imm
  1) (.let2 (.lshr .w32) (.var 6) (.imm 1) (.let2 (.add .w32) (.var 0) (.imm 1) (.let2 (.lshr .w32)
  (.var 7) (.imm 1) (.let2 (.add .w32) (.var 0) (.imm 1) (.group [(.group [(.group [(.group [(.let2
  (.add .w64) (.var 58) (.imm 120) (.store 4 (.imm 1) (.var 0) (.let2 (.add .w64) (.var 59) (.imm
  72) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 60) (.imm 124) (.store 4 (.imm 0) (.var
  0) (.ret [(.imm 0)])))))))] (.let1 .id (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.imm 268435456)
  (.jnz (.var 0) (.jump 0 []) (.let1 .id (.var 37) (.let2 (.sub .w64) (.imm 268435456) (.imm 4)
  (.let2 (.cmp .uge .w64) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 []) (.let2 (.add .w32) (.var 40)
  (.imm 4) (.call 470 [(.var 17)] (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.shl .w64) (.var 1)
  (.var 0) (.let2 (.add .w64) (.var 43) (.var 0) (.call 470 [(.var 17)] (.let1 (.sext .w32 .w64)
  (.imm 2) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 3) (.var 0) (.call 470
  [(.var 19)] (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add
  .w64) (.var 3) (.var 0) (.call 470 [(.var 21)] (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl
  .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 3) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 26)
  (.jump 4 [(.var 23), (.var 17), (.var 0)])))))))))))))))))))))))))))] (.let2 (.cmp .ugt .w32)
  (.var 2) (.var 0) (.jnz (.var 0) (.jump 0 [(.var 3)]) (.jump 0 [(.var 1)]))))] (.let2 (.cmp .ugt
  .w32) (.var 3) (.var 0) (.jnz (.var 0) (.jump 0 [(.var 4)]) (.jump 0 [(.var 1)]))))] (.let2 (.cmp
  .ugt .w32) (.var 4) (.var 7) (.jnz (.var 0) (.jump 0 [(.var 5)]) (.jump 0 [(.var 8)]))))))))))
  (.let2 (.lshr .w32) (.var 10) (.imm 1) (.let2 (.add .w32) (.var 0) (.imm 1) (.let2 (.lshr .w32)
  (.var 9) (.imm 1) (.let2 (.add .w32) (.var 0) (.imm 1) (.group [(.group [(.group [(.let2 (.add
  .w64) (.var 55) (.imm 120) (.store 4 (.imm 1) (.var 0) (.let2 (.add .w64) (.var 56) (.imm 72)
  (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 57) (.imm 124) (.store 4 (.imm 0) (.var 0)
  (.ret [(.imm 0)])))))))] (.let1 .id (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.imm 268435456)
  (.jnz (.var 0) (.jump 0 []) (.let1 .id (.var 34) (.let2 (.sub .w64) (.imm 268435456) (.imm 3)
  (.let2 (.cmp .uge .w64) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 []) (.let2 (.add .w32) (.var 37)
  (.imm 3) (.call 470 [(.var 14)] (.let2 (.add .w64) (.var 0) (.imm 2) (.call 471 [(.var 24)] (.let2
  (.add .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 2) (.let2 (.add .w64) (.var 42)
  (.var 0) (.let2 (.add .w64) (.var 5) (.imm 2) (.call 471 [(.var 26)] (.let2 (.add .w64) (.var 1)
  (.var 0) (.let2 (.add .w64) (.var 0) (.imm 2) (.let2 (.add .w64) (.var 4) (.var 0) (.let2 (.add
  .w64) (.var 10) (.imm 1) (.let2 .xor (.var 34) (.imm 1) (.call 471 [(.var 0)] (.let2 (.add .w64)
  (.var 2) (.var 0) (.let2 .xor (.var 34) (.imm 1) (.call 471 [(.var 0)] (.let2 (.add .w64) (.var 2)
  (.var 0) (.let2 (.add .w64) (.var 0) (.imm 2) (.let2 (.add .w64) (.var 8) (.var 0) (.jump 3 [(.var
  26), (.var 20), (.var 0)]))))))))))))))))))))))))))))))] (.let2 (.cmp .ugt .w32) (.var 1) (.var 0)
  (.jnz (.var 0) (.jump 0 [(.var 2)]) (.jump 0 [(.var 1)]))))] (.let2 (.cmp .ugt .w32) (.var 2)
  (.var 5) (.jnz (.var 0) (.jump 0 [(.var 3)]) (.jump 0 [(.var 6)])))))))))))] (.let2 (.cmp .ugt
  .w32) (.var 0) (.var 25) (.jnz (.var 0) (.jump 0 [(.var 1)]) (.jump 0 [(.var 26)])))))] (.let2
  .and (.var 3) (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0)
  (.jnz (.var 0) (.let2 (.lshr .w32) (.var 6) (.imm 1) (.let2 (.lshr .w32) (.var 4) (.imm 1) (.group
  [(.jump 1 [(.var 3), (.var 2), (.var 1), (.var 0)])] (.let2 (.cmp .ugt .w32) (.var 1) (.var 41)
  (.jnz (.var 0) (.let2 (.cmp .ugt .w32) (.var 1) (.var 42) (.jnz (.var 0) (.let1 .id (.var 3)
  (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 37) (.var 0) (.load 8 (.var 0)
  (.let1 .id (.var 6) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 41) (.var 0)
  (.load 8 (.var 0) (.let2 .and (.var 4) (.imm 4294967295) (.let1 (.trunc .w32) (.var 0) (.let1
  (.sext .w32 .w64) (.imm 32) (.let2 (.lshr .w64) (.var 7) (.var 0) (.let1 (.trunc .w32) (.var 0)
  (.let2 .and (.var 5) (.imm 4294967295) (.let1 (.trunc .w32) (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 32) (.let2 (.lshr .w64) (.var 8) (.var 0) (.let1 (.trunc .w32) (.var 0) (.group [(.jump 1
  [(.var 3), (.var 2), (.var 1), (.var 0)])] (.let2 .xor (.var 3) (.imm 1) (.let2 (.cmp .eq .w32)
  (.var 9) (.var 0) (.jnz (.var 0) (.let2 .xor (.var 7) (.imm 1) (.let2 .xor (.var 3) (.imm 1)
  (.jump 0 [(.imm 1), (.var 12), (.var 1), (.var 0)]))) (.group [(.jump 1 [(.var 3), (.var 2), (.var
  1), (.var 0)])] (.let2 .xor (.var 2) (.imm 1) (.let2 (.cmp .eq .w32) (.var 11) (.var 0) (.jnz
  (.var 0) (.let2 .xor (.var 9) (.imm 1) (.let2 .xor (.var 8) (.imm 1) (.jump 0 [(.imm 1), (.var
  14), (.var 1), (.var 0)]))) (.group [(.jump 1 [(.var 3), (.var 2), (.var 1), (.var 0)])] (.let2
  .xor (.var 7) (.imm 1) (.let2 (.cmp .eq .w32) (.var 10) (.var 0) (.jnz (.var 0) (.let2 .xor (.var
  14) (.imm 1) (.let2 .xor (.var 7) (.imm 1) (.jump 0 [(.imm 1), (.var 13), (.var 1), (.var 0)])))
  (.group [(.jump 1 [(.var 3), (.var 2), (.var 1), (.var 0)])] (.let2 .xor (.var 6) (.imm 1) (.let2
  (.cmp .eq .w32) (.var 12) (.var 0) (.jnz (.var 0) (.let2 .xor (.var 16) (.imm 1) (.let2 .xor (.var
  12) (.imm 1) (.jump 0 [(.imm 1), (.var 15), (.var 1), (.var 0)]))) (.jump 0 [(.imm 0), (.imm 0),
  (.imm 0), (.imm 0)]))))))))))))))))))))))))))))))))))) (.jump 0 [(.imm 0), (.imm 0), (.imm 0),
  (.imm 0)]))) (.jump 0 [(.imm 0), (.imm 0), (.imm 0), (.imm 0)])))))) (.jump 0 [(.imm 0), (.imm 0),
  (.imm 0), (.imm 0)]))))))))))))))) (.jump 0 [(.var 11), (.var 10), (.var 9)])))))))))) (.call 470
  [(.var 4)] (.let2 (.add .w64) (.imm 8) (.var 0) (.call 470 [(.var 5)] (.let2 (.add .w64) (.var 1)
  (.var 0) (.let2 (.add .w64) (.var 0) (.var 6) (.let2 (.add .w64) (.var 31) (.imm 64) (.load 8
  (.var 0) (.let1 .id (.var 29) (.let2 (.add .w64) (.var 1) (.var 0) (.group [(.let2 (.add .w64)
  (.var 35) (.imm 120) (.store 4 (.imm 1) (.var 0) (.let2 (.add .w64) (.var 36) (.imm 72) (.store 8
  (.imm 0) (.var 0) (.let2 (.add .w64) (.var 37) (.imm 124) (.store 4 (.imm 0) (.var 0) (.ret [(.imm
  0)])))))))] (.let2 (.cmp .ugt .w64) (.var 4) (.imm 4294967295) (.jnz (.var 0) (.jump 0 []) (.let2
  (.add .w64) (.var 36) (.imm 8) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 3) (.jnz
  (.var 0) (.jump 0 []) (.let2 (.add .w64) (.var 39) (.imm 8) (.load 8 (.var 0) (.let2 (.sub .w64)
  (.var 0) (.var 6) (.let2 (.cmp .ugt .w64) (.var 11) (.var 0) (.jnz (.var 0) (.jump 0 []) (.let2
  (.add .w64) (.var 43) (.imm 8) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.var 14) (.call 474
  [(.var 0), (.var 24), (.var 23)] (.let2 (.add .w32) (.var 41) (.imm 1) (.group [(.let2 (.cmp .ult
  .w32) (.var 1) (.var 46) (.jnz (.var 0) (.group [(.let2 (.add .w32) (.var 3) (.imm 1) (.jump 1
  [(.var 0), (.var 1)]))] (.let1 .id (.var 2) (.let2 (.add .w64) (.var 40) (.var 0) (.load 1 (.var
  0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .ne .w32)
  (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.var 9) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2
  (.add .w64) (.var 46) (.var 0) (.load 8 (.var 0) (.let2 .and (.var 0) (.imm 4294967295) (.let1
  (.trunc .w32) (.var 0) (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.lshr .w64) (.var 3) (.var 0)
  (.let1 (.trunc .w32) (.var 0) (.group [(.let2 (.shl .w32) (.var 22) (.imm 1) (.let2 .or (.var 0)
  (.imm 1) (.group [(.jump 2 [(.var 0)])] (.let2 (.cmp .ne .w32) (.var 5) (.imm 0) (.jnz (.var 0)
  (.let2 .xor (.var 5) (.imm 1) (.let2 .xor (.var 5) (.imm 1) (.let2 .xor (.var 5) (.imm 1) (.call
  473 [(.var 27), (.var 2)] (.call 473 [(.var 0), (.var 2)] (.call 473 [(.var 0), (.var 7)] (.call
  475 [(.var 0)] (.call 473 [(.var 0), (.var 6)] (.call 473 [(.var 0), (.var 12)] (.call 473 [(.var
  0), (.var 10)] (.call 475 [(.var 0)] (.call 473 [(.var 0), (.var 16)] (.call 473 [(.var 0), (.var
  9)] (.call 473 [(.var 0), (.var 15)] (.call 475 [(.var 0)] (.call 473 [(.var 0), (.var 20)] (.call
  473 [(.var 0), (.var 19)] (.call 473 [(.var 0), (.var 18)] (.call 475 [(.var 0)] (.jump 0 [(.var
  0)])))))))))))))))))))) (.call 473 [(.var 24), (.var 1)] (.call 473 [(.var 0), (.var 11)] (.call
  475 [(.var 0)] (.call 473 [(.var 0), (.var 4)] (.call 473 [(.var 0), (.var 11)] (.call 475 [(.var
  0)] (.call 473 [(.var 0), (.var 8)] (.let2 .xor (.var 17) (.imm 1) (.call 473 [(.var 1), (.var 0)]
  (.let2 .xor (.var 16) (.imm 1) (.call 473 [(.var 1), (.var 0)] (.call 475 [(.var 0)] (.jump 0
  [(.var 0)]))))))))))))))))))] (.let2 .and (.var 3) (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2
  (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.lshr .w32) (.var 6) (.imm 1) (.let2
  (.lshr .w32) (.var 4) (.imm 1) (.group [(.jump 1 [(.var 3), (.var 2), (.var 1), (.var 0)])] (.let2
  (.cmp .ugt .w32) (.var 1) (.var 66) (.jnz (.var 0) (.let2 (.cmp .ugt .w32) (.var 1) (.var 67)
  (.jnz (.var 0) (.let1 .id (.var 3) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var
  62) (.var 0) (.load 8 (.var 0) (.let1 .id (.var 6) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2
  (.add .w64) (.var 66) (.var 0) (.load 8 (.var 0) (.let2 .and (.var 4) (.imm 4294967295) (.let1
  (.trunc .w32) (.var 0) (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.lshr .w64) (.var 7) (.var 0)
  (.let1 (.trunc .w32) (.var 0) (.let2 .and (.var 5) (.imm 4294967295) (.let1 (.trunc .w32) (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.lshr .w64) (.var 8) (.var 0) (.let1 (.trunc .w32)
  (.var 0) (.group [(.jump 1 [(.var 3), (.var 2), (.var 1), (.var 0)])] (.let2 .xor (.var 3) (.imm
  1) (.let2 (.cmp .eq .w32) (.var 9) (.var 0) (.jnz (.var 0) (.let2 .xor (.var 7) (.imm 1) (.let2
  .xor (.var 3) (.imm 1) (.jump 0 [(.imm 1), (.var 12), (.var 1), (.var 0)]))) (.group [(.jump 1
  [(.var 3), (.var 2), (.var 1), (.var 0)])] (.let2 .xor (.var 2) (.imm 1) (.let2 (.cmp .eq .w32)
  (.var 11) (.var 0) (.jnz (.var 0) (.let2 .xor (.var 9) (.imm 1) (.let2 .xor (.var 8) (.imm 1)
  (.jump 0 [(.imm 1), (.var 14), (.var 1), (.var 0)]))) (.group [(.jump 1 [(.var 3), (.var 2), (.var
  1), (.var 0)])] (.let2 .xor (.var 7) (.imm 1) (.let2 (.cmp .eq .w32) (.var 10) (.var 0) (.jnz
  (.var 0) (.let2 .xor (.var 14) (.imm 1) (.let2 .xor (.var 7) (.imm 1) (.jump 0 [(.imm 1), (.var
  13), (.var 1), (.var 0)]))) (.group [(.jump 1 [(.var 3), (.var 2), (.var 1), (.var 0)])] (.let2
  .xor (.var 6) (.imm 1) (.let2 (.cmp .eq .w32) (.var 12) (.var 0) (.jnz (.var 0) (.let2 .xor (.var
  16) (.imm 1) (.let2 .xor (.var 12) (.imm 1) (.jump 0 [(.imm 1), (.var 15), (.var 1), (.var 0)])))
  (.jump 0 [(.imm 0), (.imm 0), (.imm 0), (.imm 0)]))))))))))))))))))))))))))))))))))) (.jump 0
  [(.imm 0), (.imm 0), (.imm 0), (.imm 0)]))) (.jump 0 [(.imm 0), (.imm 0), (.imm 0), (.imm
  0)])))))) (.jump 0 [(.imm 0), (.imm 0), (.imm 0), (.imm 0)]))))))))))))))) (.jump 0 [(.var
  8)])))))))))) (.call 473 [(.var 1), (.var 50)] (.call 475 [(.var 0)] (.let2 (.add .w64) (.var 53)
  (.imm 72) (.store 8 (.var 8) (.var 0) (.let1 (.trunc .w32) (.var 23) (.let2 (.add .w64) (.var 55)
  (.imm 124) (.store 4 (.var 1) (.var 0) (.ret [(.imm 1)]))))))))))] (.jump 0 [(.var 0), (.var
  1)]))))))))))))))))))))))))))))))] (.jump 0 [(.var 5), (.imm 1), (.var 1), (.var
  0)])))))))))))))))))))))))))))

theorem ok_476 : UTblOkAt kbRawMod kbSigs 0 476 (.leaf uf_476) :=
  utbl_leaf_of_bb_src (localIdx := 7)
    mem_of_Tseitin rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `bv_slice_ok` (id 477, `Src.OpsCore[0]`). -/
@[expose] def uf_477 : UFlat :=
(.let2 (.add .w64) (.var 2) (.imm 112) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64)
  (.var 5) (.imm 116) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.cmp .ugt .w64) (.var 3) (.var
  0) (.jnz (.var 0) (.ret [(.imm 0)]) (.group [(.group [(.ret [(.var 0)])] (.let1 .id (.var 8)
  (.let2 (.cmp .ule .w64) (.var 0) (.var 5) (.jnz (.var 0) (.let1 .id (.var 9) (.let1 .id (.var 11)
  (.let2 (.sub .w64) (.var 8) (.var 0) (.let2 (.cmp .ule .w64) (.var 2) (.var 0) (.jnz (.var 0)
  (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)])))))) (.jump 0 [(.imm 0)])))))] (.let2 (.cmp .ugt .w32)
  (.var 7) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 10) (.imm 56) (.load 8 (.var 0) (.let2
  (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.jump 0 []))))) (.jump 0
  []))))))))))))

theorem ok_477 : UTblOkAt kbRawMod kbSigs 0 477 (.leaf uf_477) :=
  utbl_leaf_of_bb_src (localIdx := 0)
    mem_of_OpsCore rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `bv_blast_bin_bitwise` (id 481, `Src.OpsCore[4]`). -/
@[expose] def uf_481 : UFlat :=
(.group [(.group [(.let2 (.add .w64) (.var 4) (.imm 120) (.store 4 (.imm 1) (.var 0) (.ret [(.imm
  4294967295)])))] (.let2 (.add .w64) (.var 4) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.call 477 [(.var 7), (.var 6), (.var 4)] (.jnz
  (.var 0) (.call 477 [(.var 8), (.var 6), (.var 5)] (.jnz (.var 0) (.call 468 [(.var 9), (.var 6)]
  (.let2 (.add .w64) (.var 10) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0)
  (.jnz (.var 0) (.ret [(.imm 4294967295)]) (.let2 (.add .w64) (.var 13) (.imm 56) (.load 8 (.var 0)
  (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 13) (.jnz (.var 0) (.let2 (.add .w32) (.var 16)
  (.var 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 5)
  (.var 0) (.load 4 (.var 0) (.let2 (.add .w32) (.var 20) (.var 6) (.let1 .id (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 10) (.var 0) (.load 4 (.var 0) (.group [(.let2
  (.add .w64) (.var 28) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.ret [(.imm 4294967295)]) (.let2 (.add .w32) (.var 21) (.var 15) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0) (.store 4 (.var 7)
  (.var 0) (.let2 (.add .w32) (.var 19) (.imm 1) (.jump 1 [(.var 0)])))))))))))] (.let2 (.cmp .eq
  .w32) (.var 23) (.imm 3) (.jnz (.var 0) (.call 460 [(.var 28), (.var 6), (.var 1)] (.jump 0 [(.var
  0)])) (.group [(.jump 1 [(.var 0)])] (.let2 (.cmp .eq .w32) (.var 24) (.imm 4) (.jnz (.var 0)
  (.call 462 [(.var 29), (.var 7), (.var 2)] (.jump 0 [(.var 0)])) (.call 463 [(.var 29), (.var 7),
  (.var 2)] (.jump 0 [(.var 0)])))))))))))))))))) (.ret [(.var 7)])))] (.jump 0 [(.imm 0)])))))))))
  (.jump 0 []))) (.jump 0 []))))))))] (.let2 (.cmp .ne .w32) (.var 0) (.imm 3) (.jnz (.var 0) (.let2
  (.cmp .ne .w32) (.var 1) (.imm 4) (.jnz (.var 0) (.let2 (.cmp .ne .w32) (.var 2) (.imm 5) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 7) (.imm 120) (.store 4 (.imm 1) (.var 0) (.ret [(.imm
  4294967295)]))) (.jump 0 []))) (.jump 0 []))) (.jump 0 []))))

theorem ok_481 : UTblOkAt kbRawMod kbSigs 0 481 (.leaf uf_481) :=
  utbl_leaf_of_bb_src (localIdx := 4)
    mem_of_OpsCore rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `bv_blast_xor` (id 484, `Src.OpsCore[7]`). -/
@[expose] def uf_484 : UFlat :=
  (.call 481 [(.var 3), (.var 2), (.var 1), (.var 0), (.imm 5)] (.ret [(.var 0)]))

theorem ok_484 : UTblOkAt kbRawMod kbSigs 0 484 (.leaf uf_484) :=
  utbl_leaf_of_bb_src (localIdx := 7)
    mem_of_OpsCore rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `bv_blast_eq` (id 487, `Src.OpsCore[10]`). -/
@[expose] def uf_487 : UFlat :=
(.group [(.let2 (.add .w64) (.var 3) (.imm 120) (.store 4 (.imm 1) (.var 0) (.ret [(.imm 0)])))]
  (.let2 (.add .w64) (.var 3) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0)
  (.jnz (.var 0) (.jump 0 []) (.call 477 [(.var 6), (.var 5), (.var 3)] (.jnz (.var 0) (.call 477
  [(.var 7), (.var 5), (.var 4)] (.jnz (.var 0) (.let2 (.add .w64) (.var 8) (.imm 56) (.load 8 (.var
  0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 9) (.jnz (.var 0) (.let2 (.add .w32) (.var 12)
  (.var 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 6)
  (.var 0) (.load 4 (.var 0) (.let2 (.add .w32) (.var 16) (.var 6) (.let1 .id (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 11) (.var 0) (.load 4 (.var 0) (.call 464 [(.var
  23), (.var 5), (.var 0)] (.let2 (.add .w64) (.var 24) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp
  .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 460 [(.var 27), (.var 16),
  (.var 3)] (.let2 (.add .w64) (.var 28) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var
  0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w32) (.var 19) (.imm 1) (.jump 0 [(.var
  4), (.var 0)])))))))))))))))))))))) (.ret [(.var 2)])))] (.jump 0 [(.imm 1), (.imm 0)])))) (.jump
  0 []))) (.jump 0 []))))))))

theorem ok_487 : UTblOkAt kbRawMod kbSigs 0 487 (.leaf uf_487) :=
  utbl_leaf_of_bb_src (localIdx := 10)
    mem_of_OpsCore rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `bv_copy_lits` (id 490, `Src.OpsShiftMul[0]`). -/
@[expose] def uf_490 : UFlat :=
(.let2 (.add .w64) (.var 3) (.imm 56) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0)
  (.var 3) (.jnz (.var 0) (.let2 (.add .w32) (.var 6) (.var 1) (.let1 .id (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 5) (.var 0) (.let2 (.add .w32) (.var 9) (.var 5)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0)
  (.load 4 (.var 0) (.store 4 (.var 0) (.var 5) (.let2 (.add .w32) (.var 10) (.imm 1) (.jump 0
  [(.var 0)])))))))))))) (.ret [])))] (.jump 0 [(.imm 0)]))))

theorem ok_490 : UTblOkAt kbRawMod kbSigs 0 490 (.leaf uf_490) :=
  utbl_leaf_of_bb_src (localIdx := 0)
    mem_of_OpsShiftMul rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `bv_blast_shift_var` (id 496, `Src.OpsShiftMul[6]`). -/
@[expose] def uf_496 : UFlat :=
(.group [(.group [(.let2 (.add .w64) (.var 5) (.imm 120) (.store 4 (.imm 1) (.var 0) (.ret [(.imm
  4294967295)])))] (.let2 (.add .w64) (.var 5) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.call 477 [(.var 8), (.var 7), (.var 6)] (.jnz
  (.var 0) (.call 477 [(.var 9), (.var 6), (.var 5)] (.jnz (.var 0) (.call 468 [(.var 10), (.var 8)]
  (.let2 (.add .w64) (.var 11) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0)
  (.jnz (.var 0) (.ret [(.imm 4294967295)]) (.let2 (.cmp .eq .w32) (.var 12) (.imm 0) (.jnz (.var 0)
  (.ret [(.var 4)]) (.call 490 [(.var 15), (.var 4), (.var 14), (.var 13)] (.let2 (.cmp .eq .w32)
  (.var 11) (.imm 0) (.jnz (.var 0) (.ret [(.var 5)]) (.let2 (.add .w64) (.var 16) (.imm 56) (.load
  8 (.var 0) (.group [(.group [(.ret [(.var 9)])] (.let2 (.cmp .ult .w32) (.var 0) (.var 15) (.jnz
  (.var 0) (.group [(.group [(.group [(.jump 3 [(.var 1)])] (.let2 (.cmp .ne .w32) (.var 0) (.imm 0)
  (.jnz (.var 0) (.group [(.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 23) (.jnz (.var 0) (.let2
  (.add .w32) (.var 15) (.var 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 11) (.var 0) (.let2 (.add .w32) (.var 19) (.var 5) (.let1 .id (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.load 4 (.var 0) (.call 465
  [(.var 35), (.var 13), (.var 11), (.var 0)] (.store 4 (.var 0) (.var 6) (.let2 (.add .w64) (.var
  36) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret
  [(.imm 4294967295)]) (.let2 (.add .w32) (.var 14) (.imm 1) (.jump 0 [(.var 0)])))))))))))))))))
  (.jump 2 [])))] (.jump 0 [(.imm 0)]))] (.let2 (.cmp .eq .w32) (.var 18) (.imm 21) (.jnz (.var 0)
  (.let2 (.sub .w32) (.var 22) (.imm 1) (.let2 (.add .w32) (.var 14) (.var 0) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 10) (.var 0) (.load 4 (.var 0)
  (.jump 0 [(.var 0)]))))))) (.jump 0 [(.imm 0)])))) (.jump 0 []))))] (.let2 (.cmp .ult .w32) (.var
  1) (.var 18) (.jnz (.var 0) (.let2 (.cmp .ne .w32) (.var 1) (.imm 1) (.jnz (.var 0) (.let2 (.add
  .w32) (.var 21) (.var 3) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 9) (.var 0) (.load 4 (.var 0) (.call 462 [(.var 29), (.var 7), (.var 0)] (.let2 (.add
  .w64) (.var 30) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var
  0) (.ret [(.imm 4294967295)]) (.let2 (.add .w32) (.var 12) (.imm 1) (.jump 1 [(.var 0), (.var
  4)])))))))))))) (.jump 0 []))) (.jump 0 []))))] (.jump 0 [(.var 1), (.imm 0)])) (.jump 0 [(.var
  1)]))))] (.let2 (.cmp .ugt .w32) (.var 16) (.imm 1) (.jnz (.var 0) (.call 466 [(.var 19)] (.call
  468 [(.var 20), (.var 18)] (.let2 (.add .w64) (.var 21) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp
  .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.call 467 [(.var 24), (.var 4)] (.ret [(.imm
  4294967295)])) (.group [(.group [(.call 467 [(.var 25), (.var 5)] (.jump 2 [(.var 0)]))] (.let2
  (.cmp .ult .w32) (.var 0) (.var 21) (.jnz (.var 0) (.let2 (.cmp .ult .w32) (.var 1) (.imm 32)
  (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let1 .id (.var 27)
  (.let2 (.cmp .ult .w64) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.var 6) (.let2 (.shl .w64)
  (.imm 1) (.var 0) (.let1 (.trunc .w32) (.var 0) (.let2 (.add .w32) (.var 31) (.var 9) (.let1 .id
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0) (.load 4 (.var
  0) (.group [(.let2 (.add .w32) (.var 14) (.imm 1) (.jump 2 [(.var 0)]))] (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 39) (.jnz (.var
  0) (.group [(.let2 (.add .w32) (.var 22) (.var 2) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.let2 (.add .w32) (.var 36) (.var 6) (.let1 .id
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.load 4 (.var
  0) (.call 465 [(.var 52), (.var 13), (.var 9), (.var 0)] (.store 4 (.var 0) (.var 6) (.let2 (.add
  .w64) (.var 53) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var
  0) (.call 467 [(.var 56), (.var 36)] (.ret [(.imm 4294967295)])) (.let2 (.add .w32) (.var 15)
  (.imm 1) (.jump 1 [(.var 0)])))))))))))))))))] (.let2 (.cmp .eq .w32) (.var 37) (.imm 19) (.jnz
  (.var 0) (.group [(.jump 1 [(.var 0)])] (.let2 (.cmp .uge .w32) (.var 2) (.var 9) (.jnz (.var 0)
  (.let2 (.sub .w32) (.var 3) (.var 10) (.let2 (.add .w32) (.var 34) (.var 0) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0) (.load 4 (.var 0)
  (.jump 0 [(.var 0)]))))))) (.jump 0 [(.imm 0)])))) (.group [(.jump 1 [(.var 0)])] (.let2 (.cmp .eq
  .w32) (.var 38) (.imm 20) (.jnz (.var 0) (.group [(.jump 1 [(.var 0)])] (.let2 (.sub .w32) (.var
  42) (.var 10) (.let2 (.cmp .ult .w32) (.var 4) (.var 0) (.jnz (.var 0) (.let2 (.add .w32) (.var 5)
  (.var 12) (.let2 (.add .w32) (.var 36) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.load 4 (.var 0) (.jump 0 [(.var 0)]))))))) (.jump
  0 [(.imm 0)]))))) (.group [(.jump 1 [(.var 0)])] (.let2 (.sub .w32) (.var 42) (.var 10) (.let2
  (.cmp .ult .w32) (.var 4) (.var 0) (.jnz (.var 0) (.let2 (.add .w32) (.var 5) (.var 12) (.let2
  (.add .w32) (.var 36) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 32) (.var 0) (.load 4 (.var 0) (.jump 0 [(.var 0)]))))))) (.let2 (.sub .w32)
  (.var 44) (.imm 1) (.let2 (.add .w32) (.var 36) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.load 4 (.var 0) (.jump 0 [(.var
  0)]))))))))))))))))) (.call 490 [(.var 42), (.var 31), (.var 21), (.var 40)] (.jump 1 []))))]
  (.jump 0 [(.imm 0)])) (.jump 0 [])))))))))))) (.jump 0 [])))))) (.jump 0 []))) (.jump 0 []))))]
  (.jump 0 [(.imm 0)])))))))) (.jump 0 [(.imm 0)])))))))))))))))) (.jump 0 []))) (.jump 0
  []))))))))] (.let2 (.cmp .ne .w32) (.var 0) (.imm 19) (.jnz (.var 0) (.let2 (.cmp .ne .w32) (.var
  1) (.imm 20) (.jnz (.var 0) (.let2 (.cmp .ne .w32) (.var 2) (.imm 21) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 8) (.imm 120) (.store 4 (.imm 1) (.var 0) (.ret [(.imm 4294967295)]))) (.jump 0 [])))
  (.jump 0 []))) (.jump 0 []))))

theorem ok_496 : UTblOkAt kbRawMod kbSigs 0 496 (.leaf uf_496) :=
  utbl_leaf_of_bb_src (localIdx := 6)
    mem_of_OpsShiftMul rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `bv_blast_shl` (id 497, `Src.OpsShiftMul[7]`). -/
@[expose] def uf_497 : UFlat :=
  (.call 496 [(.var 4), (.var 3), (.var 2), (.var 1), (.var 0), (.imm 19)] (.ret [(.var 0)]))

theorem ok_497 : UTblOkAt kbRawMod kbSigs 0 497 (.leaf uf_497) :=
  utbl_leaf_of_bb_src (localIdx := 7)
    mem_of_OpsShiftMul rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `bv_eval_ops_core` (id 511, `Src.Driver[0]`). -/
@[expose] def uf_511 : UFlat :=
(.let2 (.add .w64) (.var 1) (.imm 80) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.imm 8) (.var 0) (.let2 (.add
  .w64) (.var 7) (.imm 88) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 3) (.var
  0) (.let1 .id (.var 10) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 2) (.var 0)
  (.let2 (.add .w64) (.var 14) (.imm 16) (.load 8 (.var 0) (.call 454 [(.var 0), (.var 2)] (.let2
  (.add .w64) (.var 17) (.imm 16) (.load 8 (.var 0) (.let2 (.add .w64) (.var 5) (.imm 1) (.call 454
  [(.var 1), (.var 0)] (.let2 (.add .w64) (.var 21) (.imm 16) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 9) (.imm 2) (.call 454 [(.var 1), (.var 0)] (.let2 (.add .w64) (.var 25) (.imm 16) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 13) (.imm 3) (.call 454 [(.var 1), (.var 0)] (.let2 (.add .w64)
  (.var 29) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .eq .w32) (.var 14) (.imm 0) (.jnz (.var 0)
  (.call 468 [(.var 32), (.var 11)] (.let2 (.add .w64) (.var 33) (.imm 120) (.load 4 (.var 0) (.let2
  (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 36)
  (.imm 56) (.load 8 (.var 0) (.let2 (.add .w64) (.var 38) (.imm 40) (.load 8 (.var 0) (.let1 .id
  (.var 15) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.load 4 (.var
  0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 24) (.jnz (.var 0) (.let2 (.add .w32) (.var 13)
  (.var 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 11)
  (.var 0) (.let2 (.add .w32) (.var 6) (.var 5) (.let2 (.shl .w32) (.var 0) (.imm 1) (.store 4 (.var
  0) (.var 2) (.let2 (.add .w32) (.var 7) (.imm 1) (.jump 0 [(.var 0)]))))))))) (.let1 .id (.var 45)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0) (.store 4 (.var 16)
  (.var 0) (.ret [(.imm 1)])))))))] (.jump 0 [(.imm 0)]))))))))))))))) (.let2 (.cmp .eq .w32) (.var
  15) (.imm 1) (.jnz (.var 0) (.call 468 [(.var 33), (.var 12)] (.let2 (.add .w64) (.var 34) (.imm
  120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let2 (.add .w64) (.var 37) (.imm 56) (.load 8 (.var 0) (.let2 (.add .w64) (.var 39) (.imm 80)
  (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var
  1) (.var 0) (.let2 (.add .w64) (.imm 8) (.var 0) (.let1 .id (.var 20) (.let2 (.add .w64) (.var 1)
  (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 28) (.jnz (.var 0) (.group [(.let2 (.add
  .w32) (.var 17) (.var 2) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 15) (.var 0) (.let2 .and (.var 6) (.imm 31) (.let2 (.lshr .w32) (.var 5) (.var 0)
  (.let2 .and (.var 0) (.imm 1) (.store 4 (.var 0) (.var 3) (.let2 (.add .w32) (.var 9) (.imm 1)
  (.jump 1 [(.var 8), (.var 0)]))))))))))] (.let2 .and (.var 1) (.imm 31) (.let2 (.cmp .eq .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 52) (.imm 16) (.load 8 (.var 0) (.let2
  (.lshr .w32) (.var 5) (.imm 5) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 9) (.var 0) (.call 454
  [(.var 3), (.var 0)] (.jump 0 [(.var 0)]))))))) (.jump 0 [(.var 4)]))))) (.let1 .id (.var 49)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0) (.store 4 (.var 19)
  (.var 0) (.ret [(.imm 1)])))))))] (.jump 0 [(.imm 0), (.imm 0)]))))))))))))))))) (.let2 (.cmp .eq
  .w32) (.var 16) (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 34) (.imm 16) (.load 8 (.var 0)
  (.let1 .id (.var 7) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 27) (.var 0)
  (.let2 (.add .w64) (.var 0) (.imm 1) (.call 454 [(.var 4), (.var 0)] (.let1 .id (.var 12) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0) (.load 4 (.var 0) (.call 478
  [(.var 45), (.var 0), (.var 4), (.var 20), (.var 24)] (.let2 (.add .w64) (.var 46) (.imm 120)
  (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1
  .id (.var 48) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0) (.store 4
  (.var 6) (.var 0) (.ret [(.imm 1)]))))))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 17) (.imm 3)
  (.jnz (.var 0) (.let1 .id (.var 10) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  6) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 10) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 10) (.var 0) (.load 4 (.var 0) (.call 482 [(.var 43), (.var 4), (.var 0), (.var
  22)] (.let2 (.add .w64) (.var 44) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0)
  (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 46) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 18) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm
  1)])))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 18) (.imm 4) (.jnz (.var 0) (.let1 .id (.var
  11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 7) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 11) (.var 0)
  (.load 4 (.var 0) (.call 483 [(.var 44), (.var 4), (.var 0), (.var 23)] (.let2 (.add .w64) (.var
  45) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret
  [(.imm 0)]) (.let1 .id (.var 47) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 19)
  (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm 1)])))))))))))))))))) (.let2 (.cmp .eq .w32)
  (.var 19) (.imm 5) (.jnz (.var 0) (.let1 .id (.var 12) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 8) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 12) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0) (.load 4 (.var 0) (.call 484 [(.var 45), (.var 4),
  (.var 0), (.var 24)] (.let2 (.add .w64) (.var 46) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne
  .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 48) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm
  1)])))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 20) (.imm 6) (.jnz (.var 0) (.let1 .id (.var
  13) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 13) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 13) (.var 0)
  (.load 4 (.var 0) (.call 486 [(.var 46), (.var 4), (.var 0), (.var 25)] (.let2 (.add .w64) (.var
  47) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret
  [(.imm 0)]) (.let1 .id (.var 49) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 21)
  (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm 1)])))))))))))))))))) (.let2 (.cmp .eq .w32)
  (.var 21) (.imm 10) (.jnz (.var 0) (.let1 .id (.var 14) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 10) (.var 0) (.load 4 (.var 0) (.call 480 [(.var 43), (.var 0), (.var
  22)] (.let2 (.add .w64) (.var 44) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0)
  (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 46) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 18) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm
  1)])))))))))))))) (.let2 (.cmp .eq .w32) (.var 22) (.imm 17) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 40) (.imm 16) (.load 8 (.var 0) (.let1 .id (.var 17) (.let2 (.mul .w64) (.var 0) (.imm 5)
  (.let2 (.add .w64) (.var 33) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.call 454 [(.var 4),
  (.var 0)] (.let2 (.add .w64) (.var 47) (.imm 16) (.load 8 (.var 0) (.let1 .id (.var 20) (.let2
  (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 40) (.var 0) (.let2 (.add .w64) (.var 0)
  (.imm 1) (.call 454 [(.var 4), (.var 0)] (.let1 .id (.var 29) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 25) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 29) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 29) (.var 0) (.load 4 (.var 0) (.call 479 [(.var 62),
  (.var 4), (.var 15), (.var 0), (.var 8)] (.let2 (.add .w64) (.var 63) (.imm 120) (.load 4 (.var 0)
  (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 65)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 37) (.var 0) (.store 4 (.var 6)
  (.var 0) (.ret [(.imm 1)])))))))))))))))))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 23) (.imm
  22) (.jnz (.var 0) (.let2 (.add .w64) (.var 41) (.imm 16) (.load 8 (.var 0) (.let1 .id (.var 18)
  (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 34) (.var 0) (.let2 (.add .w64)
  (.var 0) (.imm 1) (.call 454 [(.var 4), (.var 0)] (.let1 .id (.var 23) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 23) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.load 4 (.var 0) (.call 487 [(.var
  56), (.var 4), (.var 0), (.var 8)] (.let2 (.add .w64) (.var 57) (.imm 120) (.load 4 (.var 0)
  (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 59)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.store 4 (.var 6)
  (.var 0) (.ret [(.imm 1)]))))))))))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 24) (.imm 23)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 42) (.imm 16) (.load 8 (.var 0) (.let1 .id (.var 19)
  (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 35) (.var 0) (.let2 (.add .w64)
  (.var 0) (.imm 1) (.call 454 [(.var 4), (.var 0)] (.let1 .id (.var 24) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 24) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0) (.load 4 (.var 0) (.call 488 [(.var
  57), (.var 4), (.var 0), (.var 8)] (.let2 (.add .w64) (.var 58) (.imm 120) (.load 4 (.var 0)
  (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 60)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.store 4 (.var 6)
  (.var 0) (.ret [(.imm 1)]))))))))))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 25) (.imm 24)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 43) (.imm 16) (.load 8 (.var 0) (.let1 .id (.var 20)
  (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 36) (.var 0) (.let2 (.add .w64)
  (.var 0) (.imm 1) (.call 454 [(.var 4), (.var 0)] (.let1 .id (.var 25) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0) (.load 4 (.var 0) (.call 489 [(.var 54), (.var 0),
  (.var 4), (.var 25)] (.let2 (.add .w64) (.var 55) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne
  .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 57) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 29) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm
  1)]))))))))))))))))))))) (.ret [(.imm 0)])))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem ok_511 : UTblOkAt kbRawMod kbSigs 0 511 (.leaf uf_511) :=
  utbl_leaf_of_bb_src (localIdx := 0)
    mem_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `bv_eval_ops_shift_mul` (id 512, `Src.Driver[1]`). -/
@[expose] def uf_512 : UFlat :=
(.let2 (.add .w64) (.var 1) (.imm 80) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.imm 8) (.var 0) (.let2 (.add
  .w64) (.var 7) (.imm 88) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 3) (.var
  0) (.let1 .id (.var 10) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 2) (.var 0)
  (.let2 (.add .w64) (.var 14) (.imm 16) (.load 8 (.var 0) (.call 454 [(.var 0), (.var 2)] (.let2
  (.add .w64) (.var 17) (.imm 16) (.load 8 (.var 0) (.let2 (.add .w64) (.var 5) (.imm 1) (.call 454
  [(.var 1), (.var 0)] (.let2 (.add .w64) (.var 21) (.imm 16) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 9) (.imm 2) (.call 454 [(.var 1), (.var 0)] (.let2 (.add .w64) (.var 25) (.imm 16) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 13) (.imm 3) (.call 454 [(.var 1), (.var 0)] (.let2 (.add .w64)
  (.var 29) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .eq .w32) (.var 14) (.imm 11) (.jnz (.var 0)
  (.let1 .id (.var 7) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0)
  (.load 4 (.var 0) (.call 492 [(.var 36), (.var 0), (.var 15), (.var 7)] (.let2 (.add .w64) (.var
  37) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret
  [(.imm 0)]) (.let1 .id (.var 39) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 11)
  (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm 1)])))))))))))))) (.let2 (.cmp .eq .w32) (.var
  15) (.imm 12) (.jnz (.var 0) (.let1 .id (.var 8) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 4) (.var 0) (.load 4 (.var 0) (.call 493 [(.var 37), (.var 0), (.var 16), (.var 8)]
  (.let2 (.add .w64) (.var 38) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 40) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 12) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm 1)])))))))))))))) (.let2
  (.cmp .eq .w32) (.var 16) (.imm 13) (.jnz (.var 0) (.let1 .id (.var 9) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 5) (.var 0) (.load 4 (.var 0) (.call 494 [(.var 38), (.var 0),
  (.var 17), (.var 9)] (.let2 (.add .w64) (.var 39) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne
  .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 41) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 13) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm
  1)])))))))))))))) (.let2 (.cmp .eq .w32) (.var 17) (.imm 14) (.jnz (.var 0) (.let1 .id (.var 10)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0) (.load 4 (.var 0) (.call
  495 [(.var 39), (.var 0), (.var 18)] (.let2 (.add .w64) (.var 40) (.imm 120) (.load 4 (.var 0)
  (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 42)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0) (.store 4 (.var 6)
  (.var 0) (.ret [(.imm 1)])))))))))))))) (.let2 (.cmp .eq .w32) (.var 18) (.imm 15) (.jnz (.var 0)
  (.let1 .id (.var 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 7) (.var 0)
  (.load 4 (.var 0) (.call 501 [(.var 40), (.var 0), (.var 19)] (.let2 (.add .w64) (.var 41) (.imm
  120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let1 .id (.var 43) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0)
  (.store 4 (.var 6) (.var 0) (.ret [(.imm 1)])))))))))))))) (.let2 (.cmp .eq .w32) (.var 19) (.imm
  18) (.jnz (.var 0) (.let2 (.add .w64) (.var 37) (.imm 16) (.load 8 (.var 0) (.let1 .id (.var 14)
  (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 30) (.var 0) (.let2 (.add .w64)
  (.var 0) (.imm 1) (.call 454 [(.var 4), (.var 0)] (.let1 .id (.var 19) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.load 4 (.var 0) (.call 491 [(.var 48), (.var 0),
  (.var 4), (.var 19)] (.let2 (.add .w64) (.var 49) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne
  .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 51) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm
  1)]))))))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 20) (.imm 19) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 38) (.imm 16) (.load 8 (.var 0) (.let1 .id (.var 11) (.let2 (.mul .w64) (.var 0) (.imm
  5) (.let2 (.add .w64) (.var 31) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.call 454 [(.var
  4), (.var 0)] (.let1 .id (.var 20) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  16) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 20) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 20) (.var 0) (.load 4 (.var 0) (.call 497 [(.var 53), (.var 4), (.var 32), (.var
  0), (.var 8)] (.let2 (.add .w64) (.var 54) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 56) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm
  1)]))))))))))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 21) (.imm 20) (.jnz (.var 0) (.let2
  (.add .w64) (.var 39) (.imm 16) (.load 8 (.var 0) (.let1 .id (.var 12) (.let2 (.mul .w64) (.var 0)
  (.imm 5) (.let2 (.add .w64) (.var 32) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.call 454
  [(.var 4), (.var 0)] (.let1 .id (.var 21) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 17) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 21) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 21) (.var 0) (.load 4 (.var 0) (.call 498 [(.var 54), (.var 4), (.var
  33), (.var 0), (.var 8)] (.let2 (.add .w64) (.var 55) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp
  .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 57) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 29) (.var 0) (.store 4 (.var 6) (.var 0) (.ret
  [(.imm 1)]))))))))))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 22) (.imm 21) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 40) (.imm 16) (.load 8 (.var 0) (.let1 .id (.var 13) (.let2 (.mul .w64)
  (.var 0) (.imm 5) (.let2 (.add .w64) (.var 33) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1)
  (.call 454 [(.var 4), (.var 0)] (.let1 .id (.var 22) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 18) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 22) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 22) (.var 0) (.load 4 (.var 0) (.call 499 [(.var 55), (.var 4),
  (.var 34), (.var 0), (.var 8)] (.let2 (.add .w64) (.var 56) (.imm 120) (.load 4 (.var 0) (.let2
  (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 58) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0) (.store 4 (.var 6) (.var 0)
  (.ret [(.imm 1)]))))))))))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 23) (.imm 7) (.jnz (.var 0)
  (.let1 .id (.var 16) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0)
  (.load 4 (.var 0) (.let1 .id (.var 16) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 16) (.var 0) (.load 4 (.var 0) (.call 500 [(.var 49), (.var 4), (.var 0), (.var 28)] (.let2
  (.add .w64) (.var 50) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 52) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 24) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm 1)])))))))))))))))))) (.ret
  [(.imm 0)])))))))))))))))))))))))))))))))))))))))))))))))))))

theorem ok_512 : UTblOkAt kbRawMod kbSigs 0 512 (.leaf uf_512) :=
  utbl_leaf_of_bb_src (localIdx := 1)
    mem_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `bv_eval_node` (id 514, `Src.Driver[3]`). -/
@[expose] def uf_514 : UFlat :=
(.let2 (.add .w64) (.var 1) (.imm 80) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.imm 8) (.var 0) (.let2 (.add
  .w64) (.var 7) (.imm 88) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 3) (.var
  0) (.let1 .id (.var 10) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 2) (.var 0)
  (.let2 (.add .w64) (.var 14) (.imm 16) (.load 8 (.var 0) (.call 454 [(.var 0), (.var 2)] (.let2
  (.add .w64) (.var 17) (.imm 16) (.load 8 (.var 0) (.let2 (.add .w64) (.var 5) (.imm 2) (.call 454
  [(.var 1), (.var 0)] (.let2 (.add .w64) (.var 21) (.imm 16) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 9) (.imm 3) (.call 454 [(.var 1), (.var 0)] (.let2 (.add .w64) (.var 25) (.imm 16) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 13) (.imm 4) (.call 454 [(.var 1), (.var 0)] (.let2 (.add .w64)
  (.var 29) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .eq .w32) (.var 14) (.imm 25) (.jnz (.var 0)
  (.let1 .id (.var 31) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0)
  (.let2 .and (.var 14) (.imm 1) (.store 4 (.var 0) (.var 1) (.ret [(.imm 1)])))))) (.let2 (.cmp .eq
  .w32) (.var 15) (.imm 26) (.jnz (.var 0) (.let1 .id (.var 32) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 4) (.var 0) (.let1 .id (.var 15) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 7) (.var 0) (.load 4 (.var 0) (.call 461 [(.var 0)] (.store 4 (.var 0)
  (.var 5) (.ret [(.imm 1)])))))))))) (.let2 (.cmp .eq .w32) (.var 16) (.imm 27) (.jnz (.var 0)
  (.let1 .id (.var 13) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 5) (.var 0)
  (.load 4 (.var 0) (.let1 .id (.var 13) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 9) (.var 0) (.load 4 (.var 0) (.call 460 [(.var 42), (.var 4), (.var 0)] (.let2 (.add .w64)
  (.var 43) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.let1 .id (.var 45) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 17) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm 1)])))))))))))))))))) (.let2 (.cmp .eq
  .w32) (.var 17) (.imm 28) (.jnz (.var 0) (.let1 .id (.var 14) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 6) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 14) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 10) (.var 0) (.load 4 (.var 0) (.call 463 [(.var 43),
  (.var 4), (.var 0)] (.let2 (.add .w64) (.var 44) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne
  .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 46) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm
  1)])))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 18) (.imm 29) (.jnz (.var 0) (.let1 .id (.var
  15) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 7) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 15) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 11) (.var 0)
  (.load 4 (.var 0) (.call 464 [(.var 44), (.var 4), (.var 0)] (.let2 (.add .w64) (.var 45) (.imm
  120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let1 .id (.var 47) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0)
  (.store 4 (.var 6) (.var 0) (.ret [(.imm 1)])))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 19)
  (.imm 30) (.jnz (.var 0) (.let1 .id (.var 16) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 8) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 16) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 12) (.var 0) (.load 4 (.var 0) (.call 462 [(.var 45), (.var 4), (.var
  0)] (.let2 (.add .w64) (.var 46) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0)
  (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 48) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 20) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm
  1)])))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 20) (.imm 31) (.jnz (.var 0) (.let1 .id (.var
  17) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 17) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 13) (.var 0)
  (.load 4 (.var 0) (.let1 .id (.var 17) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 17) (.var 0) (.load 4 (.var 0) (.call 465 [(.var 50), (.var 8), (.var 4), (.var 0)] (.let2
  (.add .w64) (.var 51) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 53) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 25) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm 1)]))))))))))))))))))))))
  (.group [(.call 511 [(.var 38), (.var 37)] (.ret [(.var 0)]))] (.let2 (.cmp .ule .w32) (.var 21)
  (.imm 6) (.jnz (.var 0) (.jump 0 []) (.let2 (.cmp .eq .w32) (.var 22) (.imm 10) (.jnz (.var 0)
  (.jump 0 []) (.let2 (.cmp .eq .w32) (.var 23) (.imm 17) (.jnz (.var 0) (.jump 0 []) (.let2 (.cmp
  .eq .w32) (.var 24) (.imm 22) (.jnz (.var 0) (.jump 0 []) (.let2 (.cmp .eq .w32) (.var 25) (.imm
  23) (.jnz (.var 0) (.jump 0 []) (.let2 (.cmp .eq .w32) (.var 26) (.imm 24) (.jnz (.var 0) (.jump 0
  []) (.group [(.call 513 [(.var 44), (.var 43)] (.ret [(.var 0)]))] (.let2 (.cmp .eq .w32) (.var
  27) (.imm 8) (.jnz (.var 0) (.jump 0 []) (.let2 (.cmp .eq .w32) (.var 28) (.imm 9) (.jnz (.var 0)
  (.jump 0 []) (.let2 (.cmp .eq .w32) (.var 29) (.imm 16) (.jnz (.var 0) (.jump 0 []) (.call 512
  [(.var 47), (.var 46)] (.ret [(.var
  0)]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem ok_514 : UTblOkAt kbRawMod kbSigs 0 514 (.leaf uf_514) :=
  utbl_leaf_of_bb_src (localIdx := 3)
    mem_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `bv_eval_program` (id 515, `Src.Driver[4]`). -/
@[expose] def uf_515 : UFlat :=
(.let2 (.add .w64) (.var 0) (.imm 84) (.load 4 (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0)
  (.var 1) (.jnz (.var 0) (.call 514 [(.var 4), (.var 1)] (.jnz (.var 0) (.let2 (.add .w32) (.var 2)
  (.imm 1) (.jump 0 [(.var 0)])) (.ret [(.imm 0)]))) (.ret [(.imm 1)])))] (.jump 0 [(.imm 0)]))))

theorem ok_515 : UTblOkAt kbRawMod kbSigs 0 515 (.leaf uf_515) :=
  utbl_leaf_of_bb_src (localIdx := 4)
    mem_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `bv_init_workspace` (id 516, `Src.Driver[5]`). -/
@[expose] def uf_516 : UFlat :=
(.let2 (.cmp .ult .w64) (.var 1) (.imm 128) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 454 [(.var 1),
  (.imm 2)] (.call 454 [(.var 2), (.imm 3)] (.call 454 [(.var 3), (.imm 4)] (.call 454 [(.var 4),
  (.imm 5)] (.call 455 [(.var 5), (.var 3)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.let2 (.sub .w64) (.var 1) (.imm 1) (.let1 (.trunc .w32) (.var 0) (.let1 .id
  (.var 7) (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64)
  (.var 0) (.imm 7) (.let1 (.not .w64) (.imm 7) (.let2 .and (.var 1) (.var 0) (.let1 .id (.var 12)
  (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0)
  (.imm 7) (.let1 (.not .w64) (.imm 7) (.let2 .and (.var 1) (.var 0) (.let2 (.add .w64) (.imm 128)
  (.var 6) (.let2 (.add .w64) (.var 0) (.var 1) (.let2 (.cmp .ule .w64) (.var 24) (.var 0) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w64) (.var 25) (.var 1) (.let2 (.cmp .ult .w64) (.var 0)
  (.imm 64) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w64) (.var 27) (.var 3) (.let1 (.sext
  .w32 .w64) (.imm 5) (.let2 (.lshr .w64) (.var 1) (.var 0) (.group [(.let1 .id (.var 21) (.let2
  (.cmp .uge .w64) (.var 0) (.var 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 (.sext .w32 .w64) (.imm
  3) (.let2 (.shl .w64) (.var 3) (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64)
  (.var 8) (.var 0) (.group [(.group [(.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.shl .w64) (.var 1)
  (.var 0) (.let2 (.add .w64) (.var 5) (.var 0) (.let2 (.cmp .ult .w64) (.var 13) (.var 0) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 43) (.var 18) (.let2 (.add .w64) (.var 0)
  (.var 8) (.let2 (.add .w64) (.var 0) (.var 4) (.let2 (.add .w64) (.var 46) (.var 45) (.let2 (.sub
  .w64) (.var 0) (.var 1) (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.lshr .w64) (.var 1) (.var 0)
  (.group [(.store 8 (.var 51) (.var 52) (.let2 (.add .w64) (.var 51) (.var 50) (.let2 (.add .w64)
  (.var 53) (.imm 8) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 54) (.imm 16) (.store 8
  (.var 52) (.var 0) (.let2 (.add .w64) (.var 54) (.imm 128) (.let2 (.add .w64) (.var 56) (.imm 40)
  (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 56) (.imm 128) (.let2 (.add .w64) (.var 0)
  (.var 40) (.let2 (.add .w64) (.var 59) (.imm 48) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64)
  (.var 60) (.imm 56) (.store 8 (.var 14) (.var 0) (.let2 (.add .w64) (.var 61) (.imm 64) (.store 8
  (.imm 0) (.var 0) (.let2 (.add .w64) (.var 62) (.imm 72) (.store 8 (.imm 0) (.var 0) (.let2 (.add
  .w64) (.var 63) (.imm 80) (.store 4 (.var 59) (.var 0) (.let2 (.add .w64) (.var 64) (.imm 84)
  (.store 4 (.var 59) (.var 0) (.let2 (.add .w64) (.var 65) (.imm 88) (.store 4 (.var 59) (.var 0)
  (.let2 (.add .w64) (.var 66) (.imm 92) (.store 4 (.var 59) (.var 0) (.let2 (.add .w64) (.var 67)
  (.imm 112) (.store 4 (.imm 0) (.var 0) (.let1 (.trunc .w32) (.var 16) (.let2 (.add .w64) (.var 69)
  (.imm 116) (.store 4 (.var 1) (.var 0) (.let2 (.add .w64) (.var 70) (.imm 124) (.store 4 (.imm 0)
  (.var 0) (.let2 (.add .w64) (.var 71) (.imm 40) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w32)
  (.var 0) (.var 70) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 5) (.var 0) (.store 4 (.var 5) (.var 0) (.let1 .id (.var 4) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.imm 8) (.var 0) (.let2
  (.add .w64) (.var 0) (.imm 1) (.call 454 [(.var 81), (.var 0)] (.let2 (.add .w32) (.var 11) (.var
  0) (.let2 (.add .w32) (.var 11) (.imm 1) (.jump 0 [(.var 1), (.var 0)]))))))))))))) (.let1 (.trunc
  .w32) (.var 43) (.let2 (.sub .w64) (.var 37) (.imm 1) (.let1 (.trunc .w32) (.var 0) (.call 459
  [(.var 79), (.var 34), (.var 2), (.var 33), (.var 0), (.var 67)] (.ret [(.imm 1)])))))))] (.jump 0
  [(.imm 1), (.imm 0)]))))))))))))))))))))))))))))))))))))))] (.let2 (.cmp .uge .w64) (.var 0) (.imm
  4294967295) (.jnz (.var 0) (.jump 0 [(.imm 4294967294)]) (.jump 0 [(.var 1)]))))))))))))))))]
  (.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.cmp .ule .w64)
  (.var 0) (.var 3) (.jnz (.var 0) (.let2 (.cmp .ult .w64) (.var 3) (.imm 1073741824) (.jnz (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 5) (.var 0) (.jump 1 [(.var 0)])))
  (.jump 0 []))) (.jump 0 []))))))] (.jump 0 [(.imm 1)])))))))))] (.let2 (.cmp .uge .w64) (.var 0)
  (.imm 268435456) (.jnz (.var 0) (.let2 (.sub .w64) (.imm 268435456) (.imm 1) (.jump 0 [(.var 0)]))
  (.jump 0 [(.var 1)])))))))))))))))))))))))))))))))))))))

theorem ok_516 : UTblOkAt kbRawMod kbSigs 0 516 (.leaf uf_516) :=
  utbl_leaf_of_bb_src (localIdx := 5)
    mem_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `bv_solve_bytes` (id 517, `Src.Driver[6]`). -/
@[expose] def uf_517 : UFlat :=
(.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .eq .w64)
  (.var 5) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .eq .w64) (.var 4) (.imm 0) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w64) (.imm 18446744073709551615) (.var 5) (.let2 (.cmp
  .ugt .w64) (.var 5) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 .and (.var 7) (.imm 7) (.let2
  (.sub .w64) (.imm 8) (.var 0) (.let2 .and (.var 0) (.imm 7) (.let2 (.add .w64) (.var 0) (.imm 128)
  (.let2 (.cmp .ult .w64) (.var 10) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64)
  (.var 12) (.var 2) (.let2 (.sub .w64) (.var 12) (.var 3) (.call 457 [(.var 16), (.var 15)] (.jnz
  (.var 0) (.call 516 [(.var 2), (.var 2), (.var 1), (.var 17)] (.jnz (.var 0) (.call 515 [(.var 3)]
  (.jnz (.var 0) (.let2 (.add .w64) (.var 4) (.imm 48) (.load 8 (.var 0) (.let2 (.add .w64) (.var 6)
  (.imm 92) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 4) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0)
  (.ret [(.imm 20)]) (.let2 (.cmp .eq .w32) (.var 1) (.imm 1) (.jnz (.var 0) (.store 8 (.imm
  4780100766894805825) (.var 14) (.ret [(.imm 10)])) (.let2 (.add .w64) (.var 14) (.imm 24) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 16) (.imm 100) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1
  (.sext .w32 .w64) (.imm 3) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 5) (.var
  0) (.let2 (.add .w64) (.var 22) (.imm 64) (.store 8 (.var 1) (.var 0) (.group [(.store 8 (.imm 0)
  (.var 23) (.ret [(.imm 0)]))] (.let2 (.add .w64) (.var 23) (.imm 64) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 25) (.imm 8) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz
  (.var 0) (.jump 0 []) (.let2 (.add .w64) (.var 28) (.imm 100) (.load 4 (.var 0) (.let1 .id (.var
  0) (.let2 (.add .w64) (.var 31) (.imm 8) (.load 8 (.var 0) (.let2 (.add .w64) (.var 33) (.imm 64)
  (.load 8 (.var 0) (.let2 (.sub .w64) (.var 2) (.var 0) (.let2 (.cmp .ugt .w64) (.var 5) (.var 0)
  (.jnz (.var 0) (.jump 0 []) (.call 469 [(.var 37), (.var 25)] (.call 476 [(.var 37), (.var 25)]
  (.jnz (.var 0) (.let2 (.add .w64) (.var 38) (.imm 72) (.load 8 (.var 0) (.let2 (.add .w64) (.var
  40) (.imm 124) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.sub .w64) (.var 3) (.var 43) (.store
  8 (.imm 0) (.var 44) (.call 453 [(.var 4), (.var 1), (.var 44), (.var 0), (.var 55)] (.ret [(.var
  0)]))))))))) (.store 8 (.imm 0) (.var 38) (.ret [(.imm
  0)])))))))))))))))))))))))))))))))))))))))))))) (.store 8 (.imm 0) (.var 4) (.ret [(.imm 0)]))))
  (.store 8 (.imm 0) (.var 3) (.ret [(.imm 0)])))) (.store 8 (.imm 0) (.var 2) (.ret [(.imm
  0)])))))))))))))))))))))

theorem ok_517 : UTblOkAt kbRawMod kbSigs 0 517 (.leaf uf_517) :=
  utbl_leaf_of_bb_src (localIdx := 6)
    mem_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

end

end LeanQbe.T.Examples.Bitblast.NvCdcl
