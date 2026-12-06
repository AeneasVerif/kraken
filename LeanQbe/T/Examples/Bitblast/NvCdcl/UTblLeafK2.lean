/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.NvCdcl.Sigs
import LeanQbe.T.FlatLemmas

/-!
# Bitblast+Kissat `UTbl` Leaf Certification Partition `K2`

Certifies 12 pre-compiled `UFlat` leaves via `t_kernel_rfl` (`<= std3`,
`0` `Kissat.Proof.*` / `Bitblast.Proofs.*` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Bitblast.Src.Full

public section
/-- `UFlat` for `kissat_minimize_mark` (id 177, `Src.Minimize[0]`). -/
@[expose] def uf_177 : UFlat :=
(.let2 (.add .w64) (.var 2) (.imm 776) (.load 8 (.var 0) (.let1 .id (.var 3) (.let2 (.cmp .uge .w64)
  (.var 0) (.var 1) (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 6) (.imm 72) (.load 8 (.var 0)
  (.let1 .id (.var 7) (.let2 (.add .w64) (.var 1) (.var 0) (.load 1 (.var 0) (.let1 .id (.var 0)
  (.let1 .id (.var 10) (.let2 .and (.var 1) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var
  0) (.let2 (.cmp .ne .w32) (.var 2) (.var 0) (.jnz (.var 0) (.ret []) (.group [(.let1 .id (.var 16)
  (.let2 (.add .w64) (.var 10) (.var 0) (.let1 .id (.var 18) (.let2 (.add .w64) (.var 12) (.var 0)
  (.load 1 (.var 0) (.let1 .id (.var 0) (.let1 .id (.var 21) (.let2 .or (.var 1) (.var 0) (.let1
  (.trunc .w8) (.var 0) (.store 1 (.var 0) (.var 7) (.ret [])))))))))))] (.let1 .id (.var 16) (.let2
  (.add .w64) (.var 10) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 1)
  (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.group [(.jump 1 [])]
  (.let2 (.add .w64) (.var 24) (.imm 272) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var
  22) (.jnz (.var 0) (.let2 (.add .w64) (.var 27) (.imm 240) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 29) (.imm 272) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 3) (.var 0) (.store 4 (.var 32) (.var 0) (.let2 (.add .w64) (.var 33) (.imm 272) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 36) (.imm 272) (.store 8
  (.var 1) (.var 0) (.jump 0 []))))))))))))) (.let2 (.add .w64) (.var 27) (.imm 280) (.store 8 (.imm
  1) (.var 0) (.jump 0 [])))))))) (.jump 0 [])))))))))))))))))))))))))))

theorem ok_177 : UTblOkAt kbRawMod kbSigs 0 177 (.leaf uf_177) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 0)
      Kissat.NvCdcl.mem_of_Minimize rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_sort_deduced_clause` (id 178, `Src.Minimize[1]`). -/
@[expose] def uf_178 : UFlat :=
(.let2 (.add .w64) (.var 0) (.imm 192) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 768)
  (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 2) (.imm 2) (.jnz (.var 0) (.ret []) (.let2 (.cmp
  .ugt .w64) (.var 3) (.var 1) (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 6) (.imm 136)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 80) (.load 8 (.var 0) (.let2 (.cmp .ule .w64)
  (.var 8) (.imm 32) (.jnz (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 10) (.jnz (.var
  0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64) (.var 1) (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 10) (.var 0) (.load 4 (.var 0) (.group
  [(.group [(.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 16) (.var 0) (.store 4
  (.var 9) (.var 0) (.let2 (.add .w64) (.var 13) (.imm 1) (.jump 2 [(.var 0)])))))] (.let2 (.cmp
  .ugt .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.let2 (.sub .w64) (.var 1) (.imm 1) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0) (.load 4 (.var 0) (.let1 .id (.var
  0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64) (.var 1) (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 22) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32)
  (.var 0) (.var 12) (.jnz (.var 0) (.let2 (.mul .w64) (.var 12) (.imm 4) (.let2 (.add .w64) (.var
  28) (.var 0) (.let2 (.sub .w64) (.var 14) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 31) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 4) (.let2 (.sub .w64)
  (.var 18) (.imm 1) (.jump 1 [(.var 0)]))))))))) (.jump 0 []))))))))))))) (.jump 0 []))))] (.jump 0
  [(.var 10)]))))))))))) (.ret [])))] (.jump 0 [(.imm 2)])) (.let2 (.add .w64) (.var 11) (.imm 408)
  (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 7) (.var 0) (.load 4 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0) (.store 4 (.var 3) (.var 0) (.let1
  .id (.var 3) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64) (.var 1) (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0) (.load 4 (.var 0) (.group [(.let2
  (.cmp .ult .w64) (.var 0) (.var 27) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2
  (.add .w64) (.var 23) (.var 0) (.load 4 (.var 0) (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.add
  .w64) (.var 21) (.var 0) (.store 4 (.var 2) (.var 0) (.let1 .id (.var 2) (.let1 (.sext .w32 .w64)
  (.imm 1) (.let2 (.lshr .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 29) (.var 0) (.load 4 (.var 0) (.group [(.group [(.let2 (.add .w64) (.var 14) (.imm 1)
  (.jump 2 [(.var 2), (.var 1), (.var 0)]))] (.let2 (.cmp .ugt .w32) (.var 1) (.var 14) (.jnz (.var
  0) (.jump 0 [(.var 2)]) (.jump 0 [(.var 15)]))))] (.let2 (.cmp .ult .w32) (.var 0) (.var 14) (.jnz
  (.var 0) (.jump 0 [(.var 1)]) (.jump 0 [(.var 15)])))))))))))))))) (.let1 .id (.var 2) (.let1 .id
  (.var 4) (.let2 (.sub .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.sub
  .w64) (.var 32) (.imm 1) (.let2 (.cmp .eq .w64) (.var 1) (.imm 1) (.jnz (.var 0) (.ret []) (.group
  [(.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 2) (.jnz (.var 0) (.group [(.let2 (.cmp .ult
  .w64) (.var 0) (.var 37) (.jnz (.var 0) (.group [(.group [(.group [(.group [(.group [(.let2 (.cmp
  .ult .w64) (.var 1) (.var 6) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add
  .w64) (.var 36) (.var 0) (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 43) (.var
  0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 3) (.let2 (.add .w64) (.var 7) (.imm 1) (.let2 (.add
  .w64) (.var 7) (.imm 1) (.jump 0 [(.var 1), (.var 0)]))))))))) (.group [(.let2 (.cmp .ult .w64)
  (.var 1) (.var 8) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 39)
  (.var 0) (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 46) (.var 0) (.load 4 (.var
  0) (.store 4 (.var 0) (.var 3) (.let2 (.add .w64) (.var 7) (.imm 1) (.let2 (.add .w64) (.var 7)
  (.imm 1) (.jump 0 [(.var 1), (.var 0)]))))))))) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var
  10) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 46) (.var 0)
  (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 43) (.var 0) (.load 4 (.var 0)
  (.store 4 (.var 0) (.var 3) (.let2 (.add .w64) (.var 6) (.imm 1) (.jump 0 [(.var 0)]))))))))
  (.jump 7 [(.var 11)])))] (.jump 0 [(.var 12)]))))] (.jump 0 [(.var 4), (.var 1)]))))] (.jump 0
  [(.var 2), (.var 0)]))] (.let2 (.cmp .ult .w64) (.var 2) (.var 4) (.jnz (.var 0) (.let2 (.cmp .ult
  .w64) (.var 2) (.var 4) (.jnz (.var 0) (.group [(.let2 (.add .w64) (.var 4) (.imm 1) (.jump 2
  [(.var 2), (.var 1), (.var 0)]))] (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var
  40) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr
  .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 44) (.var 0)
  (.load 4 (.var 0) (.let2 (.mul .w64) (.var 12) (.imm 4) (.let2 (.add .w64) (.var 49) (.var 0)
  (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64) (.var
  1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 53) (.var 0) (.load 4
  (.var 0) (.let2 (.cmp .ule .w32) (.var 9) (.var 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 21)
  (.imm 4) (.let2 (.add .w64) (.var 54) (.var 0) (.let2 (.mul .w64) (.var 25) (.imm 4) (.let2 (.add
  .w64) (.var 61) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 3) (.let2 (.add .w64) (.var
  28) (.imm 1) (.jump 0 [(.var 0), (.var 28)])))))))) (.let2 (.mul .w64) (.var 21) (.imm 4) (.let2
  (.add .w64) (.var 54) (.var 0) (.let2 (.mul .w64) (.var 24) (.imm 4) (.let2 (.add .w64) (.var 61)
  (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 3) (.let2 (.add .w64) (.var 27) (.imm 1)
  (.jump 0 [(.var 29), (.var 0)]))))))))))))))))))))))))))))) (.jump 0 []))) (.jump 0 []))))] (.jump
  0 [(.var 3), (.var 1), (.var 3)]))] (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 5)
  (.var 0) (.let2 (.add .w64) (.var 4) (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 42) (.jnz
  (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 9) (.var 0) (.let2 (.add .w64)
  (.var 8) (.var 0) (.jump 0 [(.var 0)])))) (.jump 0 [(.var 43)])))))))] (.let2 (.add .w64) (.var 1)
  (.var 3) (.let2 (.cmp .ult .w64) (.var 0) (.var 39) (.jnz (.var 0) (.let2 (.add .w64) (.var 3)
  (.var 5) (.jump 0 [(.var 0)])) (.jump 0 [(.var 40)]))))) (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.shl .w64) (.var 4) (.var 0) (.jump 1 [(.var 0)])))))] (.jump 0 [(.imm 1)])) (.ret [])))] (.jump
  0 [(.imm 1)]))] (.let2 (.cmp .ule .w64) (.var 2) (.var 32) (.jnz (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 2) (.let2 (.shl .w64) (.var 3) (.var 0) (.let2 (.cmp .ule .w64) (.var 5) (.var 0) (.jnz
  (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 7) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 38) (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0)
  (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 4) (.imm 1) (.jump 0 [(.var 0)])))))) (.group
  [(.let2 (.cmp .ult .w64) (.var 0) (.var 41) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4)
  (.let2 (.add .w64) (.var 32) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.lshr .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 41) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 .id (.var 27) (.let2
  (.sub .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 52) (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 45) (.var 0) (.let2 (.add .w64) (.var 55) (.var 3) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 48) (.var 0) (.load 4 (.var 0) (.let2 (.add .w32)
  (.var 0) (.imm 1) (.store 4 (.var 0) (.var 5) (.let2 (.add .w64) (.var 21) (.imm 1) (.jump 0
  [(.var 0)]))))))))))))))))))))))) (.group [(.let2 (.cmp .ult .w64) (.var 1) (.var 12) (.jnz (.var
  0) (.let2 (.add .w64) (.var 43) (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 36) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 47) (.var 6) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 40) (.var 0) (.let1 (.trunc .w32) (.var 8) (.store 4
  (.var 0) (.var 1) (.let1 .id (.var 4) (.let2 (.add .w64) (.var 10) (.var 0) (.let2 (.add .w64)
  (.var 12) (.imm 1) (.jump 0 [(.var 0), (.var 1)]))))))))))))) (.group [(.let2 (.cmp .ult .w64)
  (.var 0) (.var 46) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var
  37) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr
  .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 46) (.var 0)
  (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 .id (.var 32) (.let2 (.sub .w64) (.var 1) (.var 0)
  (.let2 (.add .w64) (.var 57) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 50) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 62) (.var 5)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 55) (.var 0) (.let2 (.add .w64)
  (.var 3) (.imm 1) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 2) (.let2 (.mul .w64)
  (.var 5) (.imm 4) (.let2 (.add .w64) (.var 64) (.var 0) (.store 4 (.var 21) (.var 0) (.let2 (.add
  .w64) (.var 25) (.imm 1) (.jump 0 [(.var 0)])))))))))))))))))))))))))))) (.ret [])))] (.jump 0
  [(.imm 1)]))))] (.jump 0 [(.imm 0), (.imm 1)]))))] (.jump 0 [(.imm 1)]))))] (.jump 0 [(.imm 0)]))
  (.jump 0 []))))) (.jump 0 [])))))))))))))] (.jump 0 [(.var 0), (.var 0), (.imm
  2)]))))))))))))))))))))))))))))))))

theorem ok_178 : UTblOkAt kbRawMod kbSigs 0 178 (.leaf uf_178) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 1)
      Kissat.NvCdcl.mem_of_Minimize rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_shrink_block` (id 181, `Src.Minimize[4]`). -/
@[expose] def uf_181 : UFlat :=
(.let2 (.add .w64) (.var 4) (.imm 136) (.load 8 (.var 0) (.let2 (.add .w64) (.var 6) (.imm 72)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 80) (.load 8 (.var 0) (.let2 (.add .w64) (.var
  10) (.imm 88) (.load 8 (.var 0) (.let2 (.add .w64) (.var 12) (.imm 96) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 14) (.imm 416) (.load 8 (.var 0) (.let2 (.add .w64) (.var 16) (.imm 112) (.load
  8 (.var 0) (.let2 (.add .w64) (.var 18) (.imm 776) (.load 8 (.var 0) (.let2 (.add .w64) (.var 20)
  (.imm 48) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 20) (.var 21) (.group [(.let2 (.cmp .ult
  .w64) (.var 0) (.var 23) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64)
  (.var 21) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.let1 .id (.var 0)
  (.let2 (.add .w64) (.var 23) (.var 0) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 25) (.var 0)
  (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 8) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 .or
  (.var 1) (.var 0) (.let1 (.trunc .w8) (.var 0) (.store 1 (.var 0) (.var 8) (.let2 (.mul .w64)
  (.var 16) (.imm 4) (.let2 (.add .w64) (.var 25) (.var 0) (.store 4 (.var 12) (.var 0) (.let2 (.add
  .w64) (.var 18) (.imm 1) (.let2 (.add .w64) (.var 18) (.imm 1) (.jump 0 [(.var 1), (.var
  0)]))))))))))))))))))))) (.group [(.group [(.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 4)
  (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 29) (.var 0) (.let1 .id (.var 2) (.let2
  (.add .w64) (.var 31) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 247) (.let1 .id (.var
  1) (.let1 .id (.var 1) (.let2 .and (.var 1) (.var 0) (.let1 (.trunc .w8) (.var 0) (.store 1 (.var
  0) (.var 8) (.let2 (.add .w64) (.var 14) (.imm 1) (.jump 0 [(.var 0)])))))))))))))))) (.ret [(.imm
  0)])))] (.jump 0 [(.imm 0)]))] (.jnz (.var 2) (.jump 0 []) (.let2 (.cmp .eq .w32) (.var 1) (.imm
  4294967295) (.jnz (.var 0) (.jump 0 []) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 31) (.jnz
  (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 29) (.var 0) (.store 4
  (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0)]))))) (.let2
  (.mul .w64) (.var 33) (.imm 4) (.let2 (.add .w64) (.var 29) (.var 0) (.let2 .xor (.var 6) (.imm 1)
  (.store 4 (.var 0) (.var 1) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 10) (.jnz (.var 0)
  (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let2 (.add .w64) (.var 35) (.var 0) (.let1 .id (.var 2) (.let2 (.add .w64)
  (.var 37) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 247) (.let1 .id (.var 1) (.let1 .id
  (.var 1) (.let2 .and (.var 1) (.var 0) (.let1 (.trunc .w8) (.var 0) (.store 1 (.var 0) (.var 8)
  (.let1 (.trunc .w8) (.imm 2) (.call 177 [(.var 53), (.var 11), (.var 0)] (.let2 (.add .w64) (.var
  15) (.imm 1) (.jump 0 [(.var 0)])))))))))))))))))) (.ret [(.imm 1)])))] (.jump 0 [(.imm
  0)]))))))))] (.jump 0 [(.var 31)]))))))] (.group [(.jnz (.var 2) (.jump 1 [(.var 4), (.var 3),
  (.var 2), (.var 1), (.var 0)]) (.group [(.group [(.group [(.jump 4 [(.var 8), (.var 7), (.var 0),
  (.var 2), (.var 1)])] (.let2 (.cmp .ne .w64) (.var 7) (.imm 1) (.jnz (.var 0) (.jump 0 [(.imm 1)])
  (.jump 0 [(.var 3)]))))] (.jnz (.var 2) (.jump 0 []) (.let2 (.cmp .eq .w64) (.var 7) (.imm 1)
  (.jnz (.var 0) (.jump 0 []) (.let2 (.cmp .eq .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.jump 0 [])
  (.let2 (.sub .w64) (.var 2) (.imm 1) (.let2 (.lshr .w32) (.var 4) (.imm 1) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.load 4 (.var 0)
  (.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.jump 3 [(.var 16), (.var 15),
  (.imm 1), (.var 10), (.var 6)]) (.let2 .and (.var 1) (.imm 2147483648) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.group [(.group [(.group [(.group [(.jump 6 [(.var 0), (.var 3), (.var 2),
  (.var 19), (.var 15)])] (.jnz (.var 1) (.jump 0 [(.var 3)]) (.let2 (.sub .w64) (.var 3) (.imm 1)
  (.jump 0 [(.var 0)]))))] (.let2 (.cmp .ult .w32) (.var 0) (.var 4) (.jnz (.var 0) (.jnz (.var 2)
  (.jump 0 []) (.group [(.let2 (.lshr .w32) (.var 0) (.imm 1) (.group [(.let2 (.add .w32) (.var 6)
  (.imm 1) (.jump 3 [(.var 3), (.var 2), (.var 1), (.var 0)]))] (.let2 (.cmp .ne .w32) (.var 1)
  (.var 21) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.cmp .ult .w64) (.var 0) (.var 36) (.jnz
  (.var 0) (.let1 .id (.var 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 49)
  (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 .id
  (.var 8) (.let2 (.add .w64) (.var 55) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 8)
  (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 .and (.var 1) (.var 0) (.let1 (.trunc .w8) (.imm 0)
  (.let1 .id (.var 0) (.let2 (.cmp .eq .w32) (.var 2) (.var 0) (.jnz (.var 0) (.group [(.jump 1
  [(.var 2), (.var 1), (.var 0)])] (.let1 .id (.var 18) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 64) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ult .w32) (.var 0) (.var 73) (.jnz
  (.var 0) (.group [(.jump 1 [(.var 30), (.var 29), (.var 0)])] (.call 180 [(.var 77), (.var 24),
  (.var 23)] (.jnz (.var 0) (.jump 0 [(.var 28)]) (.jump 0 [(.imm 1)])))) (.group [(.jump 1 [(.var
  2), (.var 1), (.var 0)])] (.let1 .id (.var 23) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 69) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.var 78) (.jnz (.var
  0) (.let2 (.cmp .ult .w64) (.var 33) (.var 62) (.jnz (.var 0) (.let1 .id (.var 29) (.let2 (.add
  .w64) (.var 76) (.var 0) (.let1 .id (.var 31) (.let2 (.add .w64) (.var 78) (.var 0) (.load 1 (.var
  0) (.let1 (.trunc .w8) (.imm 8) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 .or (.var 1) (.var
  0) (.let1 (.trunc .w8) (.var 0) (.store 1 (.var 0) (.var 8) (.let2 (.mul .w64) (.var 44) (.imm 4)
  (.let2 (.add .w64) (.var 78) (.var 0) (.store 4 (.var 41) (.var 0) (.let2 (.add .w64) (.var 46)
  (.imm 1) (.let2 (.add .w64) (.var 48) (.imm 1) (.jump 0 [(.var 0), (.var 1), (.var
  47)]))))))))))))))))) (.jump 0 [(.var 35), (.var 34), (.imm 1)]))) (.jump 0 [(.var 34), (.var 33),
  (.imm 1)]))))))))))))))) (.jump 0 [(.var 24), (.var 23), (.var 22)])))))))))))) (.jump 0 [(.var
  14), (.var 13), (.var 12)]))))))) (.jump 0 [(.var 9), (.var 8), (.var 7)])))) (.jump 0 [(.var 7),
  (.var 6), (.var 5)])))))] (.jnz (.var 7) (.let2 .and (.var 10) (.imm 2147483647) (.jump 0 [(.var
  0)])) (.let1 .id (.var 10) (.let2 (.add .w64) (.var 0) (.imm 3) (.let1 .id (.var 3) (.let2 (.add
  .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 39) (.var 0)
  (.load 4 (.var 0) (.jump 0 [(.var 0)]))))))))))) (.jump 0 []))))] (.jump 0 [(.var 20), (.var 19),
  (.var 1), (.imm 0)]))] (.jnz (.var 0) (.jump 0 [(.var 13), (.imm 1)]) (.let1 .id (.var 3) (.let2
  (.add .w64) (.var 0) (.imm 3) (.let2 (.cmp .ugt .w64) (.var 0) (.var 25) (.jnz (.var 0) (.jump 4
  [(.var 21), (.var 20), (.imm 1), (.var 15), (.var 11)]) (.let1 .id (.var 6) (.let2 (.add .w64)
  (.var 0) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 33) (.var 0)
  (.load 4 (.var 0) (.let2 (.cmp .ult .w32) (.var 0) (.imm 3) (.jnz (.var 0) (.jump 4 [(.var 27),
  (.var 26), (.imm 1), (.var 21), (.var 17)]) (.let1 .id (.var 12) (.let2 (.add .w64) (.var 0) (.imm
  3) (.let1 .id (.var 3) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.var
  36) (.jnz (.var 0) (.jump 4 [(.var 32), (.var 31), (.imm 1), (.var 26), (.var 22)]) (.group
  [(.jump 1 [(.var 27), (.var 6)])] (.let2 (.add .w64) (.var 59) (.imm 520) (.load 8 (.var 0) (.let2
  (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 62) (.imm 600) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 65) (.imm 600) (.store 8
  (.var 1) (.var 0) (.jump 0 [])))))) (.jump 0 [])))))))))))))))))))))))))))))))))))))))))] (.group
  [(.jnz (.imm 1) (.let2 (.add .w64) (.var 32) (.imm 144) (.load 8 (.var 0) (.let2 (.cmp .uge .w64)
  (.var 2) (.var 0) (.jnz (.var 0) (.jump 1 [(.imm 1), (.var 5), (.var 3)]) (.let2 (.mul .w64) (.var
  3) (.imm 4) (.let2 (.add .w64) (.var 22) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0)
  (.imm 1) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 32) (.var 0) (.load 1 (.var 0) (.let1
  (.trunc .w8) (.imm 8) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 .and (.var 1) (.var 0) (.let1
  (.trunc .w8) (.imm 0) (.let1 .id (.var 0) (.let2 (.cmp .ne .w32) (.var 2) (.var 0) (.jnz (.var 0)
  (.jump 1 [(.var 20), (.var 11), (.var 17)]) (.let2 (.cmp .eq .w64) (.var 17) (.imm 0) (.jnz (.var
  0) (.jump 1 [(.imm 1), (.var 20), (.var 18)]) (.let2 (.sub .w64) (.var 18) (.imm 1) (.jump 0
  [(.var 0)]))))))))))))))))))))))) (.jump 1 [(.var 3), (.var 2), (.var 0)]))] (.jump 0 [(.var
  0)]))))] (.jump 0 [(.var 3), (.var 2), (.imm 0), (.imm 4294967295), (.var 22)])))))] (.jump 0
  [(.imm 0), (.var 22)])))))))))))))))))))))

theorem ok_181 : UTblOkAt kbRawMod kbSigs 0 181 (.leaf uf_181) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 4)
      Kissat.NvCdcl.mem_of_Minimize rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_shrink_and_minimize_impl` (id 182, `Src.Minimize[5]`). -/
@[expose] def uf_182 : UFlat :=
(.let2 (.add .w64) (.var 0) (.imm 776) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 192)
  (.load 8 (.var 0) (.group [(.group [(.let2 (.add .w64) (.var 4) (.imm 344) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 0) (.var 2) (.let2 (.add .w64) (.var 7) (.imm 344) (.store 8 (.var 1)
  (.var 0) (.ret [(.imm 0)]))))))] (.let2 (.cmp .ule .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.jump 0
  []) (.let2 (.cmp .ugt .w64) (.var 1) (.var 3) (.jnz (.var 0) (.jump 0 []) (.call 178 [(.var 6)]
  (.let2 (.add .w64) (.var 6) (.imm 136) (.load 8 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 80)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 10) (.imm 360) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 12) (.imm 856) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 13) (.jnz
  (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 11) (.var 0) (.load 4 (.var
  0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 14) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.add .w64) (.var 11)
  (.imm 1) (.jump 1 [(.var 2), (.var 1), (.var 0)]))] (.let2 (.cmp .ne .w32) (.var 0) (.var 10)
  (.jnz (.var 0) (.group [(.let2 (.add .w64) (.var 12) (.imm 1) (.jump 1 [(.var 0), (.var 2)]))]
  (.let1 .id (.var 1) (.let2 (.add .w64) (.var 28) (.imm 768) (.load 8 (.var 0) (.let2 (.cmp .ult
  .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let1 .id (.var 5) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 19) (.var 0) (.store 4 (.imm 1) (.var 0) (.jump 0 []))))) (.jump 0
  []))))))) (.group [(.jump 1 [(.var 12), (.var 11)])] (.let1 .id (.var 1) (.let2 (.add .w64) (.var
  28) (.imm 768) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let1
  .id (.var 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0) (.let1 .id
  (.var 8) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 22) (.var 0) (.load 4 (.var
  0) (.let2 (.add .w32) (.var 0) (.imm 1) (.store 4 (.var 0) (.var 5) (.jump 0 [])))))))))) (.jump 0
  [])))))))))))))))))) (.let2 (.add .w64) (.var 18) (.imm 272) (.store 8 (.imm 0) (.var 0) (.let2
  (.add .w64) (.var 19) (.imm 280) (.store 8 (.imm 0) (.var 0) (.group [(.let2 (.cmp .ult .w64)
  (.var 0) (.var 17) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var
  15) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.let1 (.trunc .w8) (.imm 2)
  (.call 177 [(.var 27), (.var 1), (.var 0)] (.let2 (.add .w64) (.var 6) (.imm 1) (.jump 0 [(.var
  0)])))))))) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 19) (.jnz (.var 0) (.let2 (.mul .w64)
  (.var 1) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32)
  (.var 0) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 20) (.var 0) (.load 4 (.var 0) (.let2 (.mul .w64) (.var 9) (.imm 4) (.let2 (.add .w64) (.var
  25) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.let1 .id (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 26) (.var 0) (.load 4 (.var 0) (.let1 .id
  (.var 0) (.let2 (.add .w64) (.var 18) (.imm 1) (.group [(.group [(.group [(.jump 3 [(.var 0)])]
  (.let2 (.sub .w64) (.var 0) (.var 21) (.let2 (.cmp .uge .w64) (.var 0) (.imm 2) (.jnz (.var 0)
  (.group [(.jump 1 [])] (.call 181 [(.var 46), (.var 23), (.var 2), (.var 14), (.var 3)] (.jnz
  (.var 0) (.let2 (.add .w64) (.var 47) (.imm 848) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 26)
  (.imm 4) (.let2 (.add .w64) (.var 42) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0)
  (.imm 1) (.group [(.jump 1 [])] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 52)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 55) (.imm 1144) (.load 8 (.var 0) (.let2 (.cmp .ult .w64)
  (.var 0) (.var 55) (.jnz (.var 0) (.let2 (.add .w64) (.var 58) (.imm 1144) (.load 8 (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0) (.store 4 (.var 9)
  (.var 0) (.let2 (.add .w64) (.var 62) (.imm 1144) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0)
  (.imm 1) (.let2 (.add .w64) (.var 65) (.imm 1144) (.store 8 (.var 1) (.var 0) (.jump 0
  []))))))))))) (.jump 0 []))))) (.jump 0 []))))))))))) (.group [(.let2 (.cmp .ult .w64) (.var 0)
  (.var 4) (.jnz (.var 0) (.group [(.let2 (.add .w64) (.var 1) (.imm 1) (.jump 1 [(.var 0)]))]
  (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 42) (.var 0) (.load 4 (.var 0)
  (.call 179 [(.var 52), (.var 0), (.imm 0), (.imm 1)] (.jnz (.var 0) (.let2 (.mul .w64) (.var 5)
  (.imm 4) (.let2 (.add .w64) (.var 46) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.jump 0
  [])))) (.jump 0 []))))))) (.jump 1 [])))] (.jump 0 [(.var 24)]))))) (.jump 0 [])))))] (.let2 (.cmp
  .ult .w64) (.var 0) (.var 40) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add
  .w64) (.var 38) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.let1 .id (.var
  0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 41) (.var 0) (.load 4 (.var 0)
  (.let2 (.cmp .eq .w32) (.var 0) (.var 21) (.jnz (.var 0) (.let2 (.mul .w64) (.var 10) (.imm 4)
  (.let2 (.add .w64) (.var 47) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 48) (.var 0)
  (.load 4 (.var 0) (.let1 .id (.var 0) (.group [(.let2 (.add .w64) (.var 20) (.imm 1) (.jump 2
  [(.var 1), (.var 0)]))] (.let2 (.cmp .ugt .w64) (.var 0) (.var 20) (.jnz (.var 0) (.jump 0 [(.var
  1)]) (.jump 0 [(.var 21)]))))))))))))) (.jump 0 []))))))))))) (.jump 0 []))))] (.jump 0 [(.var 1),
  (.var 0)])))))))))))))))))))) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 22) (.jnz (.var 0)
  (.group [(.let2 (.add .w64) (.var 2) (.imm 1) (.jump 1 [(.var 1), (.var 0)]))] (.let2 (.mul .w64)
  (.var 1) (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let2 (.mul .w64) (.var 6) (.imm 4) (.let2 (.add .w64)
  (.var 24) (.var 0) (.let2 (.mul .w64) (.var 7) (.imm 4) (.let2 (.add .w64) (.var 26) (.var 0)
  (.load 4 (.var 0) (.store 4 (.var 0) (.var 3) (.let2 (.add .w64) (.var 11) (.imm 1) (.jump 0
  [(.var 0)])))))))) (.jump 0 [(.var 6)]))))))) (.let2 (.add .w64) (.var 27) (.imm 72) (.load 8
  (.var 0) (.group [(.let2 (.add .w64) (.var 29) (.imm 272) (.store 8 (.imm 0) (.var 0) (.let2 (.add
  .w64) (.var 30) (.imm 280) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 31) (.imm 192)
  (.store 8 (.var 7) (.var 0) (.group [(.let2 (.add .w64) (.var 32) (.imm 352) (.load 8 (.var 0)
  (.let2 (.sub .w64) (.var 30) (.var 9) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.add .w64)
  (.var 36) (.imm 352) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 37) (.imm 344) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 0) (.var 14) (.let2 (.add .w64) (.var 40) (.imm 344) (.store 8
  (.var 1) (.var 0) (.ret [(.var 26)]))))))))))))] (.let2 (.cmp .ugt .w64) (.var 7) (.imm 2) (.jnz
  (.var 0) (.let2 (.sub .w64) (.var 8) (.imm 1) (.group [(.let2 (.cmp .ult .w64) (.var 1) (.var 0)
  (.jnz (.var 0) (.let2 (.mul .w64) (.var 2) (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0) (.load 4
  (.var 0) (.let2 (.mul .w64) (.var 5) (.imm 4) (.let2 (.add .w64) (.var 33) (.var 0) (.let2 (.mul
  .w64) (.var 6) (.imm 4) (.let2 (.add .w64) (.var 35) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0)
  (.var 3) (.let2 (.mul .w64) (.var 9) (.imm 4) (.let2 (.add .w64) (.var 38) (.var 0) (.store 4
  (.var 7) (.var 0) (.let2 (.add .w64) (.var 12) (.imm 1) (.let2 (.sub .w64) (.var 12) (.imm 1)
  (.jump 0 [(.var 1), (.var 0)]))))))))))))))) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 13)
  (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64) (.var 1) (.var
  0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 36) (.var 0) (.load 4 (.var 0)
  (.let2 (.add .w64) (.var 10) (.imm 1) (.group [(.group [(.let2 (.sub .w64) (.var 0) (.imm 1)
  (.group [(.let2 (.cmp .ult .w64) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 2)
  (.imm 4) (.let2 (.add .w64) (.var 47) (.var 0) (.load 4 (.var 0) (.let2 (.mul .w64) (.var 5) (.imm
  4) (.let2 (.add .w64) (.var 50) (.var 0) (.let2 (.mul .w64) (.var 6) (.imm 4) (.let2 (.add .w64)
  (.var 52) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 3) (.let2 (.mul .w64) (.var 9) (.imm
  4) (.let2 (.add .w64) (.var 55) (.var 0) (.store 4 (.var 7) (.var 0) (.let2 (.add .w64) (.var 12)
  (.imm 1) (.let2 (.sub .w64) (.var 12) (.imm 1) (.jump 0 [(.var 1), (.var 0)]))))))))))))))) (.jump
  3 [(.var 4)])))] (.jump 0 [(.var 13), (.var 0)])))] (.let2 (.cmp .ult .w64) (.var 0) (.var 25)
  (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 44) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64) (.var 1) (.var
  0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 48) (.var 0) (.load 4 (.var 0)
  (.let2 (.cmp .eq .w32) (.var 0) (.var 12) (.jnz (.var 0) (.let2 (.add .w64) (.var 11) (.imm 1)
  (.jump 1 [(.var 0)])) (.jump 0 [])))))))))))) (.jump 0 []))))] (.jump 0 [(.var 0)]))))))))))))
  (.jump 2 [])))] (.jump 0 [(.imm 1)]))))] (.jump 0 [(.imm 1), (.var 0)]))) (.jump 0 []))))))))))]
  (.let2 (.add .w64) (.var 29) (.imm 280) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 31) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 5) (.var 1) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.let2 (.add
  .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0)]))))) (.jump 1 [])))] (.jump 0 [(.imm 0)])) (.let2
  (.add .w64) (.var 32) (.imm 240) (.load 8 (.var 0) (.group [(.let2 (.add .w64) (.var 35) (.imm
  272) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.mul .w64)
  (.var 3) (.imm 4) (.let2 (.add .w64) (.var 5) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.add
  .w64) (.var 6) (.imm 1) (.jump 1 [(.var 0)]))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var
  0) (.var 40) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 15) (.var 0) (.let1
  (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.jump 0 []))))) (.jump 0 [])))))))) (.jump 1
  [])))))] (.jump 0 [(.imm 0)])))))))))))))] (.jump 0 [(.imm 1), (.imm 1)]))))] (.jump 0 [(.imm
  1)]))))] (.jump 0 [(.imm 0)]))))))))] (.jump 0 [(.imm 0), (.imm 4294967295), (.imm
  1)]))))))))))))))))] (.let2 (.add .w64) (.var 4) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .eq
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 7) (.imm 336) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 10) (.imm 336) (.store 8 (.var 1)
  (.var 0) (.jump 0 [])))))) (.jump 0 []))))))))))

theorem ok_182 : UTblOkAt kbRawMod kbSigs 0 182 (.leaf uf_182) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 5)
      Kissat.NvCdcl.mem_of_Minimize rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_eagerly_subsume_last_learned` (id 185, `Src.Learn[2]`). -/
@[expose] def uf_185 : UFlat :=
(.let2 (.add .w64) (.var 1) (.imm 808) (.load 8 (.var 0) (.let2 (.add .w64) (.var 3) (.imm 136)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 5) (.imm 112) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 7) (.imm 936) (.load 8 (.var 0) (.let2 (.add .w64) (.var 9) (.imm 64) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 11) (.imm 80) (.load 8 (.var 0) (.let2 (.add .w64) (.var 13) (.imm 88)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 15) (.imm 192) (.load 8 (.var 0) (.group [(.let2 (.cmp
  .ult .w64) (.var 0) (.var 1) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add
  .w64) (.var 15) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 20) (.var
  0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 7) (.imm 1)
  (.jump 0 [(.var 0)]))))))))) (.group [(.let2 (.cmp .ult .w64) (.var 1) (.imm 4) (.jnz (.var 0)
  (.let2 (.mul .w64) (.var 2) (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0) (.load 4 (.var 0)
  (.group [(.let2 (.add .w64) (.var 6) (.imm 1) (.jump 1 [(.var 0), (.var 1)]))] (.let2 (.cmp .ne
  .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.add .w64) (.var 0)
  (.imm 3) (.let2 (.add .w64) (.var 28) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 2)
  (.var 0) (.jnz (.var 0) (.let1 .id (.var 6) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 26) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 10) (.let2 (.add .w64) (.var 0) (.imm
  2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.load 4 (.var 0)
  (.group [(.jump 1 [(.var 0)])] (.let2 .and (.var 5) (.imm 524288) (.let2 (.cmp .eq .w32) (.var 0)
  (.imm 0) (.jnz (.var 0) (.let2 .and (.var 7) (.imm 4194304) (.let2 (.cmp .ne .w32) (.var 0) (.imm
  0) (.jnz (.var 0) (.let1 .id (.var 4) (.let2 (.cmp .ugt .w64) (.var 0) (.var 28) (.jnz (.var 0)
  (.let1 .id (.var 21) (.let2 (.add .w64) (.var 0) (.imm 3) (.let1 .id (.var 8) (.let2 (.add .w64)
  (.var 1) (.var 0) (.let2 (.add .w64) (.var 50) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .ule .w64)
  (.var 2) (.var 0) (.jnz (.var 0) (.let1 .id (.var 13) (.group [(.group [(.jump 2 [(.var 0)])]
  (.let2 (.cmp .eq .w64) (.var 2) (.imm 0) (.jnz (.var 0) (.group [(.group [(.jump 2 [(.var 0)])]
  (.jnz (.var 1) (.jump 0 [(.var 39)]) (.let1 .id (.var 35) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 55) (.var 0) (.let2 .or (.var 28) (.imm 524288) (.store 4 (.var 0) (.var
  1) (.let2 (.add .w64) (.var 64) (.imm 472) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 3)
  (.let1 .id (.var 27) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 69) (.imm 472)
  (.store 8 (.var 1) (.var 0) (.group [(.let2 (.mul .w64) (.var 50) (.imm 4) (.let2 (.add .w64)
  (.var 62) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 72) (.imm 968)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 75) (.imm 968)
  (.store 8 (.var 1) (.var 0) (.jump 1 [(.imm 1)])))))))))] (.let2 (.add .w64) (.var 70) (.imm 496)
  (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 73) (.imm 496) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 (.add .w64)
  (.var 76) (.imm 496) (.store 8 (.var 1) (.var 0) (.jump 0 [])))))) (.jump 0
  []))))))))))))))))))))] (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 19) (.jnz (.var 0) (.let1
  .id (.var 35) (.let2 (.add .w64) (.var 0) (.imm 3) (.let1 .id (.var 3) (.let2 (.add .w64) (.var 1)
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 58) (.var 0) (.load 4 (.var
  0) (.group [(.let2 (.add .w32) (.var 8) (.imm 1) (.jump 1 [(.var 0)]))] (.let1 .id (.var 0) (.let2
  (.add .w64) (.var 68) (.imm 776) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl
  .w64) (.var 1) (.var 0) (.let2 (.cmp .ult .w64) (.var 4) (.var 0) (.jnz (.var 0) (.let1 .id (.var
  6) (.let2 (.add .w64) (.var 63) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1
  (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sgt .w32) (.var 1) (.var
  0) (.jnz (.var 0) (.let2 (.lshr .w32) (.var 13) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 70) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.lshr .w32) (.var 19) (.imm 1) (.let1 .id (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 74) (.var 0) (.load 4 (.var 0) (.let2 (.cmp
  .eq .w32) (.var 0) (.var 66) (.jnz (.var 0) (.jump 2 [(.imm 1), (.var 33)]) (.jump 0 []))))))))
  (.jump 0 [])))))))) (.jump 0 []))))))))) (.jump 0 [])))))))))))))))) (.jump 1 [(.imm 0), (.var
  1)])))] (.jump 0 [(.imm 0)]))) (.jump 0 [(.var 37)]))))] (.group [(.let2 (.cmp .ult .w32) (.var 0)
  (.var 17) (.jnz (.var 0) (.group [(.let2 (.add .w32) (.var 3) (.imm 1) (.jump 1 [(.var 2), (.var
  1), (.var 0)]))] (.let1 .id (.var 33) (.let2 (.add .w64) (.var 0) (.imm 3) (.let1 .id (.var 3)
  (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  56) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 63) (.var 0) (.load 1
  (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .ne
  .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.sub .w64) (.var 17) (.imm 1) (.let2 (.cmp .eq
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 2 [(.var 1), (.var 18), (.var 17)]) (.jump 0 [(.var
  1), (.var 18)])))) (.let2 (.sub .w64) (.var 16) (.imm 1) (.let2 (.cmp .ult .w64) (.var 0) (.var
  18) (.jnz (.var 0) (.jump 2 [(.var 19), (.var 1), (.var 17)]) (.jump 0 [(.var 19), (.var
  1)])))))))))))))))))))) (.jump 1 [(.var 3), (.var 2), (.var 1)])))] (.jump 0 [(.var 37), (.var 0),
  (.imm 0)])))) (.jump 0 [(.var 32)]))))))))) (.jump 0 [(.var 25)])))) (.jump 0 [(.var 23)]))))
  (.jump 0 [(.var 21)])))))))))))))) (.jump 0 [(.var 10)]))))))) (.jump 0 [(.var 5)]))))))) (.group
  [(.let2 (.cmp .ult .w64) (.var 0) (.var 6) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4)
  (.let2 (.add .w64) (.var 20) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64)
  (.var 25) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64)
  (.var 7) (.imm 1) (.jump 0 [(.var 0)]))))))))) (.group [(.group [(.ret [])] (.let2 (.cmp .ult
  .w64) (.var 23) (.imm 2147483648) (.jnz (.var 0) (.group [(.let2 (.cmp .ugt .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0)
  (.let2 (.sub .w64) (.var 3) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  22) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 4) (.let2 (.sub .w64) (.var 7) (.imm 1)
  (.jump 0 [(.var 0)]))))))))) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 20) (.var 0) (.let1 (.trunc .w32) (.var 29) (.store 4 (.var 0) (.var
  1) (.jump 1 []))))))))] (.jump 0 [(.imm 3)])) (.jump 0 []))))] (.jnz (.var 3) (.group [(.let2
  (.cmp .ult .w64) (.var 0) (.imm 4) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2
  (.add .w64) (.var 19) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.add .w64) (.var 5) (.imm 1)
  (.jump 1 [(.var 1), (.var 0)]))] (.let2 (.cmp .ne .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0)
  (.let2 (.mul .w64) (.var 6) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.store 4 (.var 3)
  (.var 0) (.let2 (.add .w64) (.var 8) (.imm 1) (.jump 0 [(.var 0)]))))) (.jump 0 [(.var 6)])))))))
  (.group [(.let2 (.cmp .ult .w64) (.var 0) (.imm 4) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1)
  (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add
  .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0)]))))) (.jump 2 [])))] (.jump 0 [(.var 2)]))))] (.jump 0
  [(.imm 0), (.imm 0)])) (.jump 0 [])))))] (.jump 0 [(.imm 0)]))))] (.jump 0 [(.imm 0), (.imm
  0)]))))] (.jump 0 [(.imm 0)]))))))))))))))))))

theorem ok_185 : UTblOkAt kbRawMod kbSigs 0 185 (.leaf uf_185) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 2)
      Kissat.NvCdcl.mem_of_Learn rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_learn_clause` (id 186, `Src.Learn[3]`). -/
@[expose] def uf_186 : UFlat :=
(.let2 (.add .w64) (.var 1) (.imm 136) (.load 8 (.var 0) (.let2 (.add .w64) (.var 3) (.imm 80)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 5) (.imm 64) (.load 8 (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0) (.load 4 (.var
  0) (.let2 (.add .w64) (.var 11) (.imm 192) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm
  1) (.jnz (.var 0) (.call 183 [(.var 14), (.imm 0)] (.call 71 [(.var 15), (.var 0)] (.let1 .id
  (.var 4) (.let2 (.add .w64) (.var 9) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0)
  (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .ne .w32) (.var 1)
  (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 66 [(.var 22), (.var 11), (.imm 4294967295),
  (.imm 0)] (.group [(.call 185 [(.var 22), (.imm 4294967295)] (.ret [(.imm 1)]))] (.let2 (.add
  .w64) (.var 22) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var
  0) (.let2 (.add .w64) (.var 25) (.imm 1032) (.store 8 (.imm 1) (.var 0) (.jump 0 []))) (.jump 0
  []))))))))))))))))) (.let2 (.add .w64) (.var 14) (.imm 192) (.load 8 (.var 0) (.group [(.let2
  (.cmp .ult .w64) (.var 0) (.var 1) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2
  (.add .w64) (.var 16) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 1) (.let2 (.lshr .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 20) (.var 0) (.load 4 (.var 0) (.group [(.group [(.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 26) (.var 0) (.store 4 (.var 9) (.var 0) (.let2 (.add .w64) (.var 13)
  (.imm 1) (.jump 2 [(.var 0)])))))] (.let2 (.cmp .ugt .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.let2
  (.sub .w64) (.var 1) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 28)
  (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr
  .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0)
  (.load 4 (.var 0) (.let2 (.cmp .ult .w32) (.var 0) (.var 12) (.jnz (.var 0) (.let2 (.mul .w64)
  (.var 12) (.imm 4) (.let2 (.add .w64) (.var 38) (.var 0) (.let2 (.sub .w64) (.var 14) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 41) (.var 0) (.load 4 (.var 0)
  (.store 4 (.var 0) (.var 4) (.let2 (.sub .w64) (.var 18) (.imm 1) (.jump 1 [(.var 0)])))))))))
  (.jump 0 []))))))))))))) (.jump 0 []))))] (.jump 0 [(.var 10)]))))))))))) (.let1 (.sext .w32 .w64)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0) (.load 4 (.var
  0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64) (.var 1) (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.group [(.call 183 [(.var 30), (.var 0)] (.call 71 [(.var 31), (.var 0)]
  (.group [(.let2 (.add .w64) (.var 31) (.imm 192) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0)
  (.let1 (.trunc .w32) (.var 33) (.call 72 [(.var 35), (.var 1), (.var 0), (.imm 1)] (.group
  [(.group [(.let2 (.cmp .eq .w64) (.var 1) (.imm 4294967295) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 39) (.imm 760) (.store 8 (.imm 1) (.var 0) (.ret [(.imm 0)]))) (.let1 .id (.var 28) (.let2
  (.add .w64) (.var 33) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8
  .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.group [(.let1 (.trunc .w32) (.var 9) (.group [(.let1 (.trunc .w32)
  (.var 18) (.call 66 [(.var 49), (.var 38), (.var 1), (.var 0)] (.call 185 [(.var 49), (.var 12)]
  (.ret [(.imm 1)]))))] (.let2 (.cmp .eq .w64) (.var 10) (.imm 4294967294) (.jnz (.var 0) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 47) (.var
  0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 2147483647) (.let2 .or (.var 0) (.imm 2147483648)
  (.group [(.jump 1 [(.var 0)])] (.let2 (.cmp .ugt .w64) (.var 24) (.imm 0) (.jnz (.var 0) (.let2
  (.add .w64) (.var 55) (.imm 88) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 56) (.var 0) (.load 4 (.var 0) (.let2 (.lshr
  .w32) (.var 0) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 7) (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [(.var 0)])] (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let2 .and (.var 1) (.imm 2147483648) (.let2 (.cmp .ne
  .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.var 3)]) (.jump 0 [(.var 15)])))) (.jump 0
  [(.var 13)]))))))))))))))) (.jump 0 [(.var 1)])))))))))) (.jump 0 [(.var 1)])))))] (.let2 (.cmp
  .ne .w64) (.var 9) (.imm 4294967294) (.jnz (.var 0) (.let2 (.add .w64) (.var 47) (.imm 48) (.load
  8 (.var 0) (.let2 (.cmp .ult .w64) (.var 12) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 50)
  (.imm 112) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 15) (.imm 4) (.let2 (.add .w64) (.var 1)
  (.var 0) (.let2 (.mul .w64) (.var 17) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0) (.load 4 (.var
  0) (.let2 (.shl .w32) (.imm 31) (.imm 27) (.let2 .or (.var 1) (.var 0) (.store 4 (.var 0) (.var 5)
  (.jump 0 []))))))))))) (.jump 0 []))))) (.jump 0 []))))))))))))))] (.let2 (.cmp .eq .w64) (.var 1)
  (.imm 4294967295) (.jnz (.var 0) (.let2 (.cmp .ult .w64) (.var 1) (.imm 3) (.jnz (.var 0) (.group
  [(.let2 (.add .w64) (.var 40) (.imm 192) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0) (.let1
  (.trunc .w32) (.var 42) (.call 72 [(.var 44), (.var 1), (.var 0), (.imm 1)] (.let2 (.add .w64)
  (.var 7) (.imm 1) (.jump 2 [(.var 1), (.var 0)])))))))] (.let2 (.cmp .eq .w64) (.var 2) (.imm 0)
  (.jnz (.var 0) (.group [(.jump 1 [])] (.let2 (.add .w64) (.var 41) (.imm 464) (.load 8 (.var 0)
  (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 49 [(.var 44)] (.jump 0 []))
  (.jump 0 [])))))) (.group [(.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.ret [(.imm
  20)]) (.let2 (.cmp .ne .w64) (.var 1) (.imm 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64)
  (.var 44) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.var 15) (.jnz (.var 0)
  (.ret [(.imm 1)]) (.let1 .id (.var 36) (.let2 (.add .w64) (.var 41) (.var 0) (.load 1 (.var 0)
  (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1)
  (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0) (.ret [(.imm 1)]) (.jump 1
  [])))))))))))))))))] (.let2 (.cmp .eq .w64) (.var 3) (.imm 1) (.jnz (.var 0) (.call 168 [(.var
  42), (.imm 1)] (.jump 0 [(.var 0)])) (.call 169 [(.var 42)] (.jump 0 [(.var 0)])))))))) (.jump 0
  []))) (.jump 0 []))))] (.jump 0 [(.var 0), (.imm 0)])))))))] (.group [(.group [(.group [(.jump 3
  [])] (.let2 (.add .w64) (.var 31) (.imm 48) (.load 8 (.var 0) (.let2 (.add .w64) (.var 33) (.imm
  192) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 8)
  (.let2 (.add .w64) (.var 37) (.imm 32) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 2) (.var 0)
  (.jnz (.var 0) (.call 168 [(.var 40), (.imm 1)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz
  (.var 0) (.ret [(.imm 20)]) (.let2 (.cmp .ne .w64) (.var 1) (.imm 1) (.jnz (.var 0) (.ret [(.imm
  0)]) (.let2 (.add .w64) (.var 43) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0)
  (.var 14) (.jnz (.var 0) (.ret [(.imm 1)]) (.let1 .id (.var 35) (.let2 (.add .w64) (.var 40) (.var
  0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext
  .w8 .w32) (.var 1) (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0) (.ret [(.imm 1)])
  (.jump 0 [])))))))))))))))))) (.jump 0 []))))))))))))] (.let2 (.add .w64) (.var 31) (.imm 464)
  (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 49 [(.var 34)]
  (.jump 0 [])) (.jump 0 []))))))] (.let2 (.add .w64) (.var 31) (.imm 48) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 33) (.imm 192) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.var 0) (.let2
  (.add .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 37) (.imm 32) (.load 8 (.var 0) (.let2
  (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.jump 0 []) (.let2 (.add .w64) (.var 40) (.imm
  40) (.load 8 (.var 0) (.let2 (.add .w64) (.var 42) (.imm 56) (.load 8 (.var 0) (.let2 (.sub .w64)
  (.var 2) (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.imm 32) (.jnz (.var 0) (.jump 0 []) (.jump 1
  []))))))))))))))))))))))] (.let2 (.add .w64) (.var 29) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp
  .uge .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 32) (.imm 160) (.load 8 (.var
  0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.jump 0 [(.var 0)])))) (.jump 0 [(.var
  3)])))))))))))))))))))] (.jump 0 [(.imm 2)]))))))))))))))))))

theorem ok_186 : UTblOkAt kbRawMod kbSigs 0 186 (.leaf uf_186) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 3)
      Kissat.NvCdcl.mem_of_Learn rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_analyze_reason_side_literals` (id 189, `Src.Analyze[2]`). -/
@[expose] def uf_189 : UFlat :=
(.let2 (.add .w64) (.var 0) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 3) (.imm 776) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 5) (.imm 1144) (.load 8 (.var 0) (.group [(.let2 (.add .w64) (.var 8) (.imm 72) (.load
  8 (.var 0) (.let2 (.add .w64) (.var 10) (.imm 848) (.load 8 (.var 0) (.let2 (.add .w64) (.var 12)
  (.imm 136) (.load 8 (.var 0) (.let2 (.add .w64) (.var 14) (.imm 80) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 16) (.imm 88) (.load 8 (.var 0) (.let2 (.add .w64) (.var 18) (.imm 112) (.load 8 (.var
  0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 14) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1)
  (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.add .w64) (.var
  5) (.imm 1) (.jump 1 [(.var 1), (.var 0)]))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0)
  (.var 22) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 19) (.var 0) (.load 1 (.var
  0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32)
  (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.var 9) (.let2 (.add .w64) (.var 26) (.var 0) (.let1
  (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.let2 (.mul .w64) (.var 17) (.imm 4) (.let2
  (.add .w64) (.var 27) (.var 0) (.store 4 (.var 14) (.var 0) (.let2 (.add .w64) (.var 19) (.imm 1)
  (.jump 0 [(.var 0)]))))))))) (.jump 0 [(.var 14)]))))))))) (.jump 0 [(.var 7)])))))))) (.let2
  (.add .w64) (.var 23) (.imm 192) (.load 8 (.var 0) (.group [(.let2 (.add .w64) (.var 26) (.imm
  272) (.store 8 (.var 1) (.var 0) (.let2 (.cmp .eq .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.ret [])
  (.group [(.group [(.let2 (.add .w64) (.var 29) (.imm 272) (.load 8 (.var 0) (.let2 (.cmp .ult
  .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64)
  (.var 21) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.add .w64) (.var 6) (.imm 1) (.jump 1 [(.var
  0)]))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 31) (.jnz (.var 0) (.let1 .id
  (.var 2) (.let2 (.add .w64) (.var 28) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0)
  (.var 1) (.jump 0 []))))) (.jump 0 [])))))))) (.ret [])))))] (.jump 0 [(.imm 0)]))] (.call 87
  [(.var 28), (.imm 0)] (.jnz (.var 0) (.jump 0 []) (.call 94 [(.var 29)] (.jnz (.var 0) (.let2
  (.mul .w64) (.var 4) (.imm 10) (.let2 (.add .w64) (.var 31) (.imm 192) (.load 8 (.var 0) (.group
  [(.group [(.group [(.group [(.jump 4 [])] (.let2 (.add .w64) (.var 35) (.imm 272) (.load 8 (.var
  0) (.let2 (.cmp .ugt .w64) (.var 0) (.var 6) (.jnz (.var 0) (.group [(.let2 (.add .w64) (.var 38)
  (.imm 272) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.var 14) (.jnz (.var 0) (.let2
  (.add .w64) (.var 41) (.imm 272) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2
  (.add .w64) (.var 44) (.imm 272) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 45) (.imm
  272) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 36) (.var 0)
  (.load 4 (.var 0) (.group [(.jump 1 [])] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0)
  (.var 46) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 43) (.var 0) (.let1 (.trunc
  .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.jump 0 []))))) (.jump 0 []))))))))))))))) (.call 88
  [(.var 41), (.imm 0)] (.jump 1 []))))))] (.jump 0 [])) (.call 89 [(.var 38), (.imm 0)] (.jump 0
  [])))))))] (.let2 (.cmp .ult .w64) (.var 0) (.var 1) (.jnz (.var 0) (.let2 (.add .w64) (.var 36)
  (.imm 272) (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 0) (.var 7) (.jnz (.var 0) (.let2 (.mul
  .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 26) (.var 0) (.load 4 (.var 0) (.let2 (.lshr
  .w32) (.var 0) (.imm 1) (.group [(.group [(.let2 (.add .w64) (.var 9) (.imm 1) (.jump 3 [(.var
  0)]))] (.group [(.group [(.jump 2 [])] (.let2 (.cmp .ne .w32) (.var 0) (.imm 4294967295) (.jnz
  (.var 0) (.let1 .id (.var 1) (.let2 (.add .w64) (.var 0) (.imm 3) (.let2 (.add .w64) (.var 47)
  (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let1 .id
  (.var 6) (.let2 (.add .w64) (.var 0) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 33) (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [])] (.let2 (.cmp .uge .w32) (.var 0)
  (.imm 3) (.jnz (.var 0) (.let1 .id (.var 12) (.let2 (.add .w64) (.var 0) (.imm 3) (.let1 .id (.var
  3) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 60) (.imm 48) (.load 8 (.var 0)
  (.let2 (.cmp .ule .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 63) (.imm 600)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 66) (.imm 600)
  (.store 8 (.var 1) (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 13) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 69) (.imm 272) (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 0) (.var
  40) (.jnz (.var 0) (.let1 .id (.var 28) (.let2 (.add .w64) (.var 0) (.imm 3) (.let1 .id (.var 6)
  (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  57) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.group [(.let2 (.add .w32)
  (.var 12) (.imm 1) (.jump 1 [(.var 0)]))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0)
  (.var 76) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 68) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32) (.var 0) (.imm 0) (.jnz (.var
  0) (.let1 .id (.var 7) (.let2 (.add .w64) (.var 78) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8)
  (.imm 0) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 94) (.imm 272) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var
  0) (.var 91) (.jnz (.var 0) (.let1 .id (.var 17) (.let2 (.add .w64) (.var 88) (.var 0) (.let1
  (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 100) (.imm 272) (.load
  8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 91) (.var 0) (.store 4
  (.var 24) (.var 0) (.let2 (.add .w64) (.var 104) (.imm 272) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 0) (.imm 1) (.let2 (.add .w64) (.var 107) (.imm 272) (.store 8 (.var 1) (.var 0) (.jump 0
  []))))))))))))))) (.jump 0 []))))) (.jump 0 []))))))))) (.jump 0 []))))))) (.jump 0
  []))))))))))))) (.jump 1 []))))) (.jump 1 [])))] (.jump 0 [(.imm 0)]))))))) (.jump 0 [])))))))))
  (.jump 0 []))))))))) (.jump 0 []))))))) (.jump 0 []))))] (.let2 (.cmp .ne .w32) (.var 0) (.imm
  4294967295) (.jnz (.var 0) (.let2 .and (.var 1) (.imm 2147483648) (.let2 (.cmp .ne .w32) (.var 0)
  (.imm 0) (.jnz (.var 0) (.let2 .and (.var 3) (.imm 2147483647) (.let2 (.lshr .w32) (.var 0) (.imm
  1) (.group [(.jump 2 [])] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 45) (.jnz
  (.var 0) (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 37)
  (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 .id
  (.var 7) (.let2 (.add .w64) (.var 47) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0)
  (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 63) (.imm 272) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var
  60) (.jnz (.var 0) (.let1 .id (.var 17) (.let2 (.add .w64) (.var 57) (.var 0) (.let1 (.trunc .w8)
  (.imm 1) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 69) (.imm 272) (.load 8 (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 60) (.var 0) (.store 4 (.var 24)
  (.var 0) (.let2 (.add .w64) (.var 73) (.imm 272) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0)
  (.imm 1) (.let2 (.add .w64) (.var 76) (.imm 272) (.store 8 (.var 1) (.var 0) (.jump 0
  []))))))))))))))) (.jump 0 []))))) (.jump 0 []))))))))) (.jump 0 []))))))) (.jump 0 [])))))))
  (.jump 0 [])))) (.jump 0 [])))))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 39)
  (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  29) (.var 0) (.load 4 (.var 0) (.jump 0 [(.var 0)]))))) (.jump 0 [(.imm 4294967295)])))))))))
  (.jump 0 []))))) (.jump 0 []))))] (.jump 0 [(.imm 0)]))] (.let2 (.cmp .ugt .w64) (.var 0) (.var
  28) (.jnz (.var 0) (.jump 0 [(.var 29)]) (.jump 0 [(.var 1)]))))))) (.jump 0 []))))))))))] (.let2
  (.cmp .ule .w64) (.var 0) (.var 20) (.jnz (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var
  3) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 16) (.var 0)
  (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.group [(.let2 (.add .w64) (.var 6) (.imm
  1) (.jump 1 [(.var 1), (.var 0)]))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 29)
  (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  21) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 .id
  (.var 7) (.let2 (.add .w64) (.var 31) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0)
  (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0)
  (.let2 (.cmp .ult .w64) (.var 20) (.var 42) (.jnz (.var 0) (.let1 .id (.var 15) (.let2 (.add .w64)
  (.var 39) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.let2 (.mul .w64)
  (.var 24) (.imm 4) (.let2 (.add .w64) (.var 40) (.var 0) (.store 4 (.var 20) (.var 0) (.let2 (.add
  .w64) (.var 26) (.imm 1) (.jump 0 [(.var 0)]))))))))) (.jump 0 [(.var 21)]))) (.jump 0 [(.var
  20)]))))))))) (.jump 0 [(.var 13)]))))))) (.jump 0 [(.var 8)]))))))))) (.jump 1 [(.var 2)])))]
  (.jump 0 [(.var 5), (.imm 0)])) (.jump 0 [(.var 5)]))))))))] (.jump 0 [(.imm 0), (.imm
  0)]))))))))))))))] (.let2 (.cmp .ugt .w64) (.var 0) (.var 2) (.jnz (.var 0) (.jump 0 [(.var 3)])
  (.jump 0 [(.var 1)]))))))))))))

theorem ok_189 : UTblOkAt kbRawMod kbSigs 0 189 (.leaf uf_189) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 2)
      Kissat.NvCdcl.mem_of_Analyze rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_schedule_backbone_candidates` (id 235, `Src.Backbone[0]`). -/
@[expose] def uf_235 : UFlat :=
(.let2 (.add .w64) (.var 0) (.imm 776) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 800)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 4) (.imm 64) (.load 8 (.var 0) (.let2 (.add .w64) (.var
  6) (.imm 848) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 9) (.jnz (.var 0)
  (.group [(.let2 (.add .w64) (.var 3) (.imm 1) (.jump 1 [(.var 2), (.var 1), (.var 0)]))] (.let2
  (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.load 4 (.var 0) (.let2 .and
  (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 1) (.let2 (.shl .w64) (.var 7) (.var 0) (.let2 (.add .w64) (.var 13) (.var 0) (.load 1 (.var
  0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1)
  (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.group [(.group [(.jump 2 [(.var 1),
  (.var 0)])] (.let2 (.mul .w64) (.var 16) (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0) (.load 4
  (.var 0) (.let2 .and (.var 0) (.imm 256) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0)
  (.let2 (.mul .w64) (.var 6) (.imm 4) (.let2 (.add .w64) (.var 25) (.var 0) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 24) (.var 0) (.let2 .or (.var 0) (.imm 1) (.let1 (.trunc
  .w32) (.var 0) (.store 4 (.var 0) (.var 4) (.let2 (.add .w64) (.var 12) (.imm 1) (.jump 0 [(.var
  0), (.var 12)]))))))))) (.let2 (.add .w64) (.var 5) (.imm 1) (.jump 0 [(.var 7), (.var
  0)])))))))))] (.let2 (.mul .w64) (.var 14) (.imm 4) (.let2 (.add .w64) (.var 22) (.var 0) (.load 4
  (.var 0) (.let2 .and (.var 0) (.imm 128) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0)
  (.let2 (.mul .w64) (.var 21) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 22) (.var 0) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var
  0) (.var 3) (.let2 (.add .w64) (.var 26) (.imm 1) (.jump 0 [(.var 0), (.var 26)])))))))) (.let2
  (.add .w64) (.var 20) (.imm 1) (.jump 0 [(.var 22), (.var 0)]))))))))) (.jump 0 [(.var 16), (.var
  15)])))))))))) (.jump 0 [(.var 8), (.var 7)])))))))) (.group [(.ret [(.var 1)])] (.let2 (.cmp .ugt
  .w64) (.var 2) (.imm 0) (.jnz (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 13) (.jnz
  (.var 0) (.group [(.let2 (.add .w64) (.var 2) (.imm 1) (.jump 1 [(.var 1), (.var 0)]))] (.let2
  (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 13) (.var 0) (.load 4 (.var 0) (.let2 .and
  (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 1) (.let2 (.shl .w64) (.var 7) (.var 0) (.let2 (.add .w64) (.var 17) (.var 0) (.load 1 (.var
  0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1)
  (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.group [(.group [(.jump 2 [(.var 0)])]
  (.let2 (.mul .w64) (.var 15) (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0) (.load 4 (.var 0)
  (.let2 .and (.var 0) (.imm 256) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2
  (.mul .w64) (.var 5) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.let1 (.sext .w32 .w64) (.imm
  1) (.let2 (.shl .w64) (.var 23) (.var 0) (.let2 .or (.var 0) (.imm 1) (.let1 (.trunc .w32) (.var
  0) (.store 4 (.var 0) (.var 4) (.let2 (.add .w64) (.var 11) (.imm 1) (.jump 0 [(.var 0)])))))))))
  (.jump 0 [(.var 5)]))))))))] (.let2 (.mul .w64) (.var 14) (.imm 4) (.let2 (.add .w64) (.var 26)
  (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 128) (.let2 (.cmp .eq .w32) (.var 0) (.imm
  0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 20) (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 22) (.var 0) (.let1 (.trunc .w32) (.var
  0) (.store 4 (.var 0) (.var 3) (.let2 (.add .w64) (.var 25) (.imm 1) (.jump 0 [(.var 0)]))))))))
  (.jump 0 [(.var 20)])))))))) (.jump 0 [(.var 15)])))))))))) (.jump 0 [(.var 7)])))))))) (.jump 1
  [(.var 2), (.var 1)])))] (.jump 0 [(.var 4), (.imm 0)])) (.jump 0 [(.var 4), (.var 2)]))))))]
  (.jump 0 [(.imm 0), (.imm 0), (.imm 0)]))))))))))

theorem ok_235 : UTblOkAt kbRawMod kbSigs 0 235 (.leaf uf_235) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 0)
      Kissat.NvCdcl.mem_of_Backbone rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_keep_backbone_candidates` (id 236, `Src.Backbone[1]`). -/
@[expose] def uf_236 : UFlat :=
(.let2 (.add .w64) (.var 1) (.imm 800) (.load 8 (.var 0) (.let2 (.add .w64) (.var 3) (.imm 848)
  (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 7) (.jnz (.var 0) (.let2 (.mul
  .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 5) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32)
  (.var 0) (.imm 1) (.group [(.let2 (.add .w64) (.var 7) (.imm 1) (.jump 1 [(.var 2), (.var 1),
  (.var 0)]))] (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 12)
  (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 12) (.imm 1) (.group [(.group [(.jump 2 [(.var 0), (.var
  2)])] (.let1 .id (.var 8) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20) (.var
  0) (.load 4 (.var 0) (.let2 .and (.var 0) (.var 4) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 21) (.imm 1) (.jump 0 [(.var 0)])) (.jump 0 [(.var
  21)])))))))))] (.let2 .and (.var 8) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var
  0) (.jump 0 [(.imm 256)]) (.jump 0 [(.imm 128)])))))) (.jump 0 [(.var 13), (.var 12)])))))))))))))
  (.let2 (.cmp .eq .w64) (.var 2) (.imm 0) (.jnz (.var 0) (.ret []) (.let2 (.cmp .eq .w64) (.var 4)
  (.var 3) (.jnz (.var 0) (.ret []) (.let2 (.cmp .ugt .w64) (.var 5) (.imm 0) (.jnz (.var 0) (.ret
  []) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 12) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1)
  (.imm 4) (.let2 (.add .w64) (.var 10) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0)
  (.imm 1) (.group [(.let2 (.add .w64) (.var 5) (.imm 1) (.jump 1 [(.var 0)]))] (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0) (.load 4 (.var 0)
  (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.group
  [(.jump 1 [])] (.let2 .and (.var 7) (.imm 1) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var
  0) (.let1 .id (.var 8) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 25) (.var 0)
  (.let1 .id (.var 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0)
  (.load 4 (.var 0) (.let2 .or (.var 0) (.imm 128) (.store 4 (.var 0) (.var 5) (.jump 0 []))))))))))
  (.let1 .id (.var 8) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 25) (.var 0)
  (.let1 .id (.var 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0)
  (.load 4 (.var 0) (.let2 .or (.var 0) (.imm 256) (.store 4 (.var 0) (.var 5) (.jump 0
  [])))))))))))))) (.jump 0 []))))))))))))) (.ret [])))] (.jump 0 [(.imm 0)]))))))))))] (.jump 0
  [(.imm 0), (.imm 0), (.imm 0)]))))))

theorem ok_236 : UTblOkAt kbRawMod kbSigs 0 236 (.leaf uf_236) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 1)
      Kissat.NvCdcl.mem_of_Backbone rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_backbone_backtrack` (id 237, `Src.Backbone[2]`). -/
@[expose] def uf_237 : UFlat :=
(.let2 (.add .w64) (.var 2) (.imm 96) (.load 8 (.var 0) (.let2 (.add .w64) (.var 4) (.imm 64) (.load
  8 (.var 0) (.group [(.let2 (.add .w64) (.var 6) (.imm 144) (.load 8 (.var 0) (.let2 (.cmp .ugt
  .w64) (.var 0) (.var 7) (.jnz (.var 0) (.let2 (.add .w64) (.var 9) (.imm 144) (.load 8 (.var 0)
  (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 12) (.imm 144) (.store 8 (.var 1)
  (.var 0) (.let2 (.add .w64) (.var 13) (.imm 144) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add
  .w64) (.var 13) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.let2 .xor
  (.var 3) (.imm 1) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 17) (.var 0) (.let1 (.trunc .w8)
  (.imm 0) (.store 1 (.var 0) (.var 1) (.jump 0 [])))))))))))))))))))) (.let2 (.add .w64) (.var 9)
  (.imm 160) (.store 8 (.var 8) (.var 0) (.ret [])))))))] (.jump 0 []))))))

theorem ok_237 : UTblOkAt kbRawMod kbSigs 0 237 (.leaf uf_237) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 2)
      Kissat.NvCdcl.mem_of_Backbone rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_backbone_propagate` (id 238, `Src.Backbone[3]`). -/
@[expose] def uf_238 : UFlat :=
(.let2 (.add .w64) (.var 2) (.imm 776) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 6) (.imm 64) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 8) (.imm 80) (.load 8 (.var 0) (.let2 (.add .w64) (.var 10) (.imm 88) (.load 8 (.var
  0) (.let2 (.add .w64) (.var 12) (.imm 96) (.load 8 (.var 0) (.let2 (.add .w64) (.var 14) (.imm
  104) (.load 8 (.var 0) (.let2 (.add .w64) (.var 16) (.imm 120) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 18) (.imm 1136) (.load 8 (.var 0) (.let2 (.add .w64) (.var 20) (.imm 160) (.load 8
  (.var 0) (.let1 (.trunc .w32) (.var 0) (.group [(.let2 (.add .w64) (.var 25) (.imm 144) (.load 8
  (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 3)
  (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 6) (.imm
  1) (.let2 .xor (.var 1) (.imm 1) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.shl .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 21)
  (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 .id (.var 7) (.let1 (.sext .w32 .w64) (.imm
  1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 29) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0)
  (.let2 (.add .w64) (.var 8) (.var 0) (.group [(.let2 (.sub .w64) (.var 0) (.var 10) (.let2 (.add
  .w64) (.var 0) (.imm 31) (.let1 (.sext .w32 .w64) (.imm 5) (.let2 (.lshr .w64) (.var 1) (.var 0)
  (.let2 (.add .w64) (.imm 1) (.var 0) (.call 79 [(.var 55), (.var 0)] (.group [(.jump 2 [(.var 0),
  (.var 24)])] (.let2 (.cmp .ugt .w64) (.var 31) (.var 0) (.jnz (.var 0) (.let2 (.sub .w64) (.var
  32) (.var 1) (.jump 0 [(.var 0)])) (.jump 0 [(.imm 0)]))))))))))] (.group [(.let2 (.cmp .ult .w64)
  (.var 0) (.var 1) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 34)
  (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 4) (.imm 1) (.let2 .and (.var 1) (.imm
  2147483648) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.jnz (.var 55) (.jump 1
  [(.var 2)]) (.let2 (.add .w64) (.var 2) (.imm 1) (.jump 0 [(.var 0)]))) (.let2 .and (.var 3) (.imm
  2147483647) (.group [(.jump 1 [(.var 3)])] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0)
  (.var 53) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 53) (.var 0) (.load 1 (.var
  0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1)
  (.let2 (.cmp .slt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.var 34) (.let2 (.add .w64)
  (.var 68) (.imm 536) (.store 8 (.var 1) (.var 0) (.let1 .id (.var 11) (.let2 (.add .w64) (.var 70)
  (.imm 544) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 71) (.imm 1136) (.store 8 (.var
  48) (.var 0) (.ret [(.imm 0)]))))))))) (.group [(.jump 1 [])] (.let1 (.trunc .w8) (.imm 0) (.let1
  (.sext .w8 .w32) (.var 5) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var
  0) (.jnz (.var 0) (.let2 (.add .w64) (.var 71) (.imm 144) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 73) (.imm 768) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0)
  (.let1 .id (.var 18) (.let2 (.add .w64) (.var 69) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1
  (.var 0) (.var 1) (.let2 .xor (.var 21) (.imm 1) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 73)
  (.var 0) (.let1 (.neg .w32) (.imm 1) (.let1 (.trunc .w8) (.var 0) (.store 1 (.var 0) (.var 2)
  (.let2 (.lshr .w32) (.var 26) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 77) (.var 0) (.store 4 (.var 65) (.var 0) (.let2 (.lshr .w32) (.var 30)
  (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 79)
  (.var 0) (.let2 .and (.var 59) (.imm 2147483647) (.let2 .or (.var 0) (.imm 2147483648) (.store 4
  (.var 0) (.var 2) (.let2 (.add .w64) (.var 94) (.imm 144) (.load 8 (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 83) (.var 0) (.store 4 (.var 40) (.var 0) (.let2 (.add
  .w64) (.var 98) (.imm 144) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add
  .w64) (.var 101) (.imm 144) (.store 8 (.var 1) (.var 0) (.jump 0
  []))))))))))))))))))))))))))))))))) (.jump 0 []))))))) (.jump 0 []))))))))))))))) (.jump 0
  []))))))))))))) (.jump 1 [(.var 1)])))] (.jump 0 [(.var 9)])))))))))))))))))))))))) (.let2 (.add
  .w64) (.var 28) (.imm 1136) (.store 8 (.var 5) (.var 0) (.ret [(.imm 1)])))))))] (.jump 0 [(.var
  3), (.var 22)])))))))))))))))))))))))

theorem ok_238 : UTblOkAt kbRawMod kbSigs 0 238 (.leaf uf_238) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 3)
      Kissat.NvCdcl.mem_of_Backbone rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_backbone_round` (id 240, `Src.Backbone[5]`). -/
@[expose] def uf_240 : UFlat :=
(.let2 (.add .w64) (.var 2) (.imm 144) (.load 8 (.var 0) (.let2 (.add .w64) (.var 4) (.imm 776)
  (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2
  (.add .w64) (.var 8) (.imm 64) (.load 8 (.var 0) (.let2 (.add .w64) (.var 10) (.imm 80) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 12) (.imm 88) (.load 8 (.var 0) (.let2 (.add .w64) (.var 14)
  (.imm 96) (.load 8 (.var 0) (.let2 (.add .w64) (.var 16) (.imm 800) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 18) (.imm 848) (.load 8 (.var 0) (.let2 (.add .w64) (.var 20) (.imm 856) (.load 8
  (.var 0) (.group [(.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 27) (.jnz (.var 0) (.let2 (.mul
  .w64) (.var 2) (.imm 4) (.let2 (.add .w64) (.var 10) (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 4)
  (.let2 (.add .w64) (.var 12) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 3) (.let2 (.add
  .w64) (.var 7) (.imm 1) (.let2 (.add .w64) (.var 7) (.imm 1) (.jump 0 [(.var 1), (.var
  0)]))))))))) (.group [(.call 237 [(.var 30), (.var 26), (.imm 0)] (.group [(.let2 .or (.var 8)
  (.var 0) (.let2 (.add .w64) (.var 32) (.imm 1144) (.store 8 (.var 1) (.var 0) (.ret [(.var
  3)]))))] (.jnz (.var 4) (.jump 0 [(.imm 9223372036854775808)]) (.jump 0 [(.imm 0)]))))] (.jnz
  (.var 3) (.jump 0 [(.var 2)]) (.group [(.let2 (.cmp .ult .w64) (.var 1) (.var 4) (.jnz (.var 0)
  (.let2 (.mul .w64) (.var 2) (.imm 4) (.let2 (.add .w64) (.var 13) (.var 0) (.load 4 (.var 0)
  (.let2 (.add .w64) (.var 5) (.imm 1) (.group [(.jump 1 [(.var 1), (.var 0)])] (.let1 .id (.var 1)
  (.let2 (.add .w64) (.var 27) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext
  .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sgt .w32) (.var 1) (.var 0)
  (.jnz (.var 0) (.let2 (.lshr .w32) (.var 8) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.let1 .id (.var 3) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.load 4 (.var 0) (.group [(.let1 (.not .w32) (.var
  0) (.let2 .and (.var 2) (.var 0) (.store 4 (.var 0) (.var 7) (.jump 1 [(.var 23)]))))] (.let2 .and
  (.var 16) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 256)])
  (.jump 0 [(.imm 128)]))))))))))))) (.let2 (.mul .w64) (.var 12) (.imm 4) (.let2 (.add .w64) (.var
  24) (.var 0) (.store 4 (.var 10) (.var 0) (.let2 (.add .w64) (.var 14) (.imm 1) (.jump 0 [(.var
  0)])))))))))))))))))) (.jump 1 [(.var 1)])))] (.jump 0 [(.imm 0), (.imm 0)]))))))] (.jump 0 [(.var
  2), (.var 1)]))] (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 24) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 26) (.imm 144) (.load 8 (.var 0) (.let2 (.add .w64) (.var 28) (.imm 768) (.load 8
  (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 6)
  (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 9) (.imm
  1) (.let1 .id (.var 1) (.let2 (.add .w64) (.var 26) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8)
  (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sgt .w32)
  (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.lshr .w32) (.var 8) (.imm 1) (.let1 .id (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0) (.let1 .id (.var 3) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0) (.load 4 (.var 0) (.group
  [(.let1 (.not .w32) (.var 0) (.let2 .and (.var 2) (.var 0) (.store 4 (.var 0) (.var 7) (.jump 1
  [(.var 30), (.var 29), (.var 18)]))))] (.let2 .and (.var 16) (.imm 1) (.let2 (.cmp .ne .w32) (.var
  0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 256)]) (.jump 0 [(.imm 128)]))))))))))))) (.let1
  (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 5) (.let1 (.sext .w8 .w32) (.var 1) (.let2
  (.cmp .slt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.group [(.jump 1 [(.var 24), (.var 0), (.var
  12)])] (.let2 (.lshr .w32) (.var 12) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 37) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32) (.var 0)
  (.imm 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 28) (.imm 4) (.let2 (.add .w64) (.var 33) (.var
  0) (.store 4 (.var 20) (.var 0) (.let2 (.add .w64) (.var 30) (.imm 1) (.jump 0 [(.var 0)])))))
  (.jump 0 [(.var 28)]))))))))) (.let2 (.add .w64) (.var 46) (.imm 1136) (.load 8 (.var 0) (.let2
  (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 25) (.imm 4) (.let2
  (.add .w64) (.var 30) (.var 0) (.store 4 (.var 17) (.var 0) (.let2 (.add .w64) (.var 27) (.imm 1)
  (.jump 1 [(.var 29), (.var 0), (.var 17), (.imm 0)]))))) (.let2 (.add .w64) (.var 49) (.imm 144)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 51) (.imm 160) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 0) (.imm 1) (.let2 (.add .w64) (.var 54) (.imm 768) (.load 8 (.var 0) (.let2 (.cmp .ugt
  .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 33) (.imm 4) (.let2 (.add .w64)
  (.var 38) (.var 0) (.store 4 (.var 25) (.var 0) (.let2 (.add .w64) (.var 35) (.imm 1) (.jump 1
  [(.var 37), (.var 0), (.var 25), (.imm 0)]))))) (.let2 (.add .w64) (.var 57) (.imm 160) (.store 8
  (.var 4) (.var 0) (.let1 .id (.var 24) (.let2 (.add .w64) (.var 49) (.var 0) (.let1 (.trunc .w8)
  (.imm 1) (.store 1 (.var 0) (.var 1) (.let2 .xor (.var 27) (.imm 1) (.let1 .id (.var 0) (.let2
  (.add .w64) (.var 53) (.var 0) (.let1 (.neg .w32) (.imm 1) (.let1 (.trunc .w8) (.var 0) (.store 1
  (.var 0) (.var 2) (.let2 (.lshr .w32) (.var 32) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 57) (.var 0) (.let1 (.trunc .w32) (.var 16) (.store 4
  (.var 0) (.var 1) (.let2 (.lshr .w32) (.var 37) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 60) (.var 0) (.store 4 (.imm 4294967295) (.var 0)
  (.let2 (.mul .w64) (.var 24) (.imm 4) (.let2 (.add .w64) (.var 60) (.var 0) (.store 4 (.var 43)
  (.var 0) (.let2 (.add .w64) (.var 26) (.imm 1) (.let2 (.add .w64) (.var 78) (.imm 144) (.store 8
  (.var 1) (.var 0) (.call 238 [(.var 79), (.var 28), (.var 77)] (.jnz (.var 0) (.let2 (.mul .w64)
  (.var 56) (.imm 4) (.let2 (.add .w64) (.var 61) (.var 0) (.store 4 (.var 48) (.var 0) (.let2 (.add
  .w64) (.var 58) (.imm 1) (.jump 0 [(.var 60), (.var 0), (.var 48)]))))) (.let2 (.add .w64) (.var
  80) (.imm 536) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0) (.let2 (.add .w64) (.var 83) (.imm
  544) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0) (.let2 (.add .w64) (.var 86) (.imm 1144)
  (.store 8 (.var 83) (.var 0) (.call 239 [(.var 87), (.var 4), (.var 1), (.var 36)] (.call 237
  [(.var 88), (.var 37), (.var 35)] (.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0)
  (.let2 (.mul .w64) (.var 65) (.imm 4) (.let2 (.add .w64) (.var 70) (.var 0) (.store 4 (.var 57)
  (.var 0) (.let2 (.add .w64) (.var 67) (.imm 1) (.jump 0 [(.var 69), (.var 0), (.var 57)])))))
  (.let2 .xor (.var 1) (.imm 1) (.group [(.let1 .id (.var 1) (.let2 (.add .w64) (.var 82) (.var 0)
  (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8
  .w32) (.var 1) (.let2 (.cmp .slt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 2 [(.var 7), (.var
  74), (.var 63), (.imm 1)]) (.group [(.jump 2 [(.var 8), (.var 75), (.var 64)])] (.let1 (.trunc
  .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 5) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq
  .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 102) (.imm 144) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 104) (.imm 768) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var
  0) (.jnz (.var 0) (.let2 (.add .w64) (.var 107) (.imm 144) (.load 8 (.var 0) (.let1 .id (.var 19)
  (.let2 (.add .w64) (.var 100) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1)
  (.let1 .id (.var 24) (.let2 (.add .w64) (.var 103) (.var 0) (.let1 (.neg .w32) (.imm 1) (.let1
  (.trunc .w8) (.var 0) (.store 1 (.var 0) (.var 2) (.let2 (.lshr .w32) (.var 26) (.imm 1) (.let1
  .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 107) (.var 0) (.let1
  (.trunc .w32) (.var 67) (.store 4 (.var 0) (.var 1) (.let2 (.lshr .w32) (.var 31) (.imm 1) (.let1
  .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 110) (.var 0) (.store 4
  (.imm 4294967295) (.var 0) (.let2 (.mul .w64) (.var 16) (.imm 4) (.let2 (.add .w64) (.var 110)
  (.var 0) (.store 4 (.var 37) (.var 0) (.let2 (.add .w64) (.var 18) (.imm 1) (.let2 (.add .w64)
  (.var 128) (.imm 144) (.store 8 (.var 1) (.var 0) (.call 238 [(.var 129), (.var 20), (.var 127)]
  (.jnz (.var 0) (.jump 0 [(.imm 0)]) (.jump 3 [(.var 39), (.var 106), (.var 95), (.imm
  1)]))))))))))))))))))))))))))))))) (.jump 0 [(.imm 0)]))))))) (.jump 0 [(.imm 0)])))))))))))))))]
  (.let2 (.cmp .ult .w64) (.var 67) (.var 82) (.jnz (.var 0) (.let2 (.mul .w64) (.var 68) (.imm 4)
  (.let2 (.add .w64) (.var 70) (.var 0) (.store 4 (.var 3) (.var 0) (.let2 (.add .w64) (.var 70)
  (.imm 1) (.jump 0 [(.var 0)]))))) (.jump 0 [(.var
  68)])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.jump 1 [(.var
  8), (.var 7), (.var 6), (.imm 0)]))))))) (.jump 1 [(.var 3), (.var 2), (.var 1), (.imm 0)])))]
  (.jump 0 [(.imm 0), (.imm 0), (.imm 0)])))))))))))))))))))))))

theorem ok_240 : UTblOkAt kbRawMod kbSigs 0 240 (.leaf uf_240) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 5)
      Kissat.NvCdcl.mem_of_Backbone rfl rfl (by t_kernel_rfl))

end

end LeanQbe.T.Examples.Bitblast.NvCdcl
