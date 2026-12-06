/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.NvCdcl.Sigs
import LeanQbe.T.FlatLemmas

/-!
# Bitblast+Kissat `UTbl` Leaf Certification Partition `B1`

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
/-- `UFlat` for `bv_read_u32` (id 454, `Src.Validate[0]`). -/
@[expose] def uf_454 : UFlat :=
(.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 3)
  (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.add .w64) (.var 1) (.var 0) (.load 1 (.var 0)
  (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.add .w64) (.var 5) (.var 0) (.load
  1 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.add .w64) (.var 9) (.var
  0) (.load 1 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.add .w64)
  (.var 13) (.var 0) (.load 1 (.var 0) (.let1 .id (.var 0) (.let2 (.shl .w32) (.var 8) (.imm 8)
  (.let2 .or (.var 13) (.var 0) (.let2 (.shl .w32) (.var 6) (.imm 16) (.let2 .or (.var 1) (.var 0)
  (.let2 (.shl .w32) (.var 4) (.imm 24) (.let2 .or (.var 1) (.var 0) (.ret [(.var
  0)]))))))))))))))))))))))))))

theorem ok_454 : UTblOkAt kbRawMod kbSigs 0 454 (.leaf uf_454) :=
  utbl_leaf_of_bb_src (localIdx := 0)
    mem_of_Validate rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_count_atoms` (id 455, `Src.Validate[1]`). -/
@[expose] def uf_455 : UFlat :=
(.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 2) (.jnz (.var 0) (.let1 .id (.var 1) (.let1 (.sext
  .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.imm 8) (.var 0)
  (.let2 (.add .w64) (.var 0) (.imm 1) (.call 454 [(.var 9), (.var 0)] (.let1 .id (.var 0) (.let2
  (.cmp .uge .w64) (.var 0) (.imm 268435456) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w64)
  (.imm 268435456) (.imm 1) (.let1 .id (.var 3) (.let2 (.sub .w64) (.var 1) (.var 0) (.let2 (.cmp
  .ugt .w64) (.var 13) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 6) (.let2 (.add
  .w64) (.var 15) (.var 0) (.let2 (.add .w32) (.var 15) (.imm 1) (.jump 0 [(.var 1), (.var
  0)])))))))))))))))))) (.ret [(.var 2)])))] (.jump 0 [(.imm 1), (.imm 0)]))

theorem ok_455 : UTblOkAt kbRawMod kbSigs 0 455 (.leaf uf_455) :=
  utbl_leaf_of_bb_src (localIdx := 1)
    mem_of_Validate rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_validate_node` (id 456, `Src.Validate[2]`). -/
@[expose] def uf_456 : UFlat :=
(.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 5) (.var 0) (.call
  454 [(.var 7), (.var 0)] (.let2 (.add .w64) (.var 1) (.imm 1) (.call 454 [(.var 9), (.var 0)]
  (.let2 (.add .w64) (.var 3) (.imm 2) (.call 454 [(.var 11), (.var 0)] (.let2 (.add .w64) (.var 5)
  (.imm 3) (.call 454 [(.var 13), (.var 0)] (.let2 (.add .w64) (.var 7) (.imm 4) (.call 454 [(.var
  15), (.var 0)] (.let2 (.cmp .uge .w32) (.var 8) (.imm 32) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2
  (.cmp .eq .w32) (.var 9) (.imm 0) (.jnz (.var 0) (.let2 (.cmp .uge .w32) (.var 6) (.var 16) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 7) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl
  .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.imm 8) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1)
  (.call 454 [(.var 24), (.var 0)] (.let2 (.cmp .eq .w32) (.var 0) (.var 15) (.ret [(.var
  0)])))))))))) (.let2 (.cmp .eq .w32) (.var 10) (.imm 1) (.jnz (.var 0) (.let1 .id (.var 9) (.let2
  (.add .w64) (.var 0) (.imm 31) (.let1 (.sext .w32 .w64) (.imm 5) (.let2 (.lshr .w64) (.var 1)
  (.var 0) (.group [(.ret [(.imm 1)])] (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.let1 .id (.var 12) (.let1 .id (.var 22) (.let2 (.cmp .ugt .w64) (.var 1) (.var 0) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.let1 .id (.var 24) (.let1 .id (.var 16) (.let2 (.sub .w64) (.var 1) (.var 0)
  (.let2 (.cmp .ugt .w64) (.var 7) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.jump 0 []))))))))))
  (.jump 0 [])))))))) (.let2 (.cmp .eq .w32) (.var 11) (.imm 2) (.jnz (.var 0) (.let2 (.cmp .uge
  .w32) (.var 6) (.var 16) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 7) (.let2 (.mul .w64)
  (.var 0) (.imm 5) (.let2 (.add .w64) (.var 22) (.var 0) (.call 454 [(.var 24), (.var 0)] (.let2
  (.cmp .ult .w32) (.var 0) (.imm 22) (.ret [(.var 0)])))))))) (.let2 (.cmp .ule .w32) (.var 12)
  (.imm 9) (.jnz (.var 0) (.let2 (.cmp .uge .w32) (.var 9) (.var 17) (.jnz (.var 0) (.ret [(.imm
  0)]) (.let2 (.cmp .uge .w32) (.var 8) (.var 18) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var
  11) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 24) (.var 0) (.let1 .id (.var
  12) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 27) (.var 0) (.call 454 [(.var
  29), (.var 3)] (.let2 (.add .w64) (.var 4) (.imm 1) (.call 454 [(.var 31), (.var 0)] (.call 454
  [(.var 32), (.var 3)] (.let2 (.add .w64) (.var 4) (.imm 1) (.call 454 [(.var 34), (.var 0)]
  (.group [(.ret [(.var 0)])] (.let2 (.cmp .ult .w32) (.var 5) (.imm 22) (.jnz (.var 0) (.let2 (.cmp
  .ult .w32) (.var 3) (.imm 22) (.jnz (.var 0) (.let2 (.cmp .eq .w32) (.var 5) (.var 27) (.jnz (.var
  0) (.let2 (.cmp .eq .w32) (.var 3) (.var 28) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm
  0)]))) (.jump 0 [(.imm 0)]))) (.jump 0 [(.imm 0)]))) (.jump 0 [(.imm 0)]))))))))))))))))))))
  (.let2 (.cmp .ule .w32) (.var 13) (.imm 16) (.jnz (.var 0) (.let2 (.cmp .uge .w32) (.var 10) (.var
  18) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 11) (.let2 (.mul .w64) (.var 0) (.imm 5)
  (.let2 (.add .w64) (.var 24) (.var 0) (.call 454 [(.var 26), (.var 0)] (.let2 (.add .w64) (.var 1)
  (.imm 1) (.call 454 [(.var 28), (.var 0)] (.group [(.ret [(.var 0)])] (.let2 (.cmp .ult .w32)
  (.var 2) (.imm 22) (.jnz (.var 0) (.let2 (.cmp .eq .w32) (.var 1) (.var 20) (.jnz (.var 0) (.jump
  0 [(.imm 1)]) (.jump 0 [(.imm 0)]))) (.jump 0 [(.imm 0)])))))))))))) (.let2 (.cmp .eq .w32) (.var
  14) (.imm 17) (.jnz (.var 0) (.let2 (.cmp .uge .w32) (.var 11) (.var 19) (.jnz (.var 0) (.ret
  [(.imm 0)]) (.let2 (.cmp .uge .w32) (.var 10) (.var 20) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1
  .id (.var 13) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 26) (.var 0) (.let1
  .id (.var 14) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 29) (.var 0) (.call
  454 [(.var 31), (.var 3)] (.let2 (.add .w64) (.var 4) (.imm 1) (.call 454 [(.var 33), (.var 0)]
  (.call 454 [(.var 34), (.var 3)] (.let2 (.add .w64) (.var 4) (.imm 1) (.call 454 [(.var 36), (.var
  0)] (.group [(.ret [(.var 0)])] (.let2 (.cmp .ult .w32) (.var 5) (.imm 22) (.jnz (.var 0) (.let2
  (.cmp .ult .w32) (.var 3) (.imm 22) (.jnz (.var 0) (.let1 .id (.var 5) (.let1 .id (.var 3) (.let2
  (.add .w64) (.var 1) (.var 0) (.let1 .id (.var 32) (.let2 (.cmp .eq .w64) (.var 1) (.var 0) (.jnz
  (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)]))))))) (.jump 0 [(.imm 0)]))) (.jump 0 [(.imm
  0)])))))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 15) (.imm 18) (.jnz (.var 0) (.let2 (.cmp
  .uge .w32) (.var 12) (.var 20) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 13) (.let2 (.mul
  .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 26) (.var 0) (.call 454 [(.var 28), (.var 0)]
  (.let2 (.add .w64) (.var 1) (.imm 1) (.call 454 [(.var 30), (.var 0)] (.group [(.ret [(.var 0)])]
  (.let2 (.cmp .ult .w32) (.var 2) (.imm 22) (.jnz (.var 0) (.let1 .id (.var 1) (.let1 .id (.var 19)
  (.let2 (.mul .w64) (.var 1) (.var 0) (.let1 .id (.var 25) (.let2 (.cmp .eq .w64) (.var 1) (.var 0)
  (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)]))))))) (.jump 0 [(.imm 0)]))))))))))))
  (.let2 (.cmp .ule .w32) (.var 16) (.imm 21) (.jnz (.var 0) (.let2 (.cmp .uge .w32) (.var 13) (.var
  21) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .uge .w32) (.var 12) (.var 22) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.let1 .id (.var 15) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64)
  (.var 28) (.var 0) (.let1 .id (.var 16) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64)
  (.var 31) (.var 0) (.call 454 [(.var 33), (.var 3)] (.let2 (.add .w64) (.var 4) (.imm 1) (.call
  454 [(.var 35), (.var 0)] (.call 454 [(.var 36), (.var 3)] (.group [(.ret [(.var 0)])] (.let2
  (.cmp .ult .w32) (.var 3) (.imm 22) (.jnz (.var 0) (.let2 (.cmp .ult .w32) (.var 1) (.imm 22)
  (.jnz (.var 0) (.let2 (.cmp .eq .w32) (.var 3) (.var 29) (.jnz (.var 0) (.jump 0 [(.imm 1)])
  (.jump 0 [(.imm 0)]))) (.jump 0 [(.imm 0)]))) (.jump 0 [(.imm 0)])))))))))))))))))) (.let2 (.cmp
  .ne .w32) (.var 15) (.imm 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .ule .w32) (.var 18)
  (.imm 23) (.jnz (.var 0) (.let2 (.cmp .uge .w32) (.var 15) (.var 23) (.jnz (.var 0) (.ret [(.imm
  0)]) (.let2 (.cmp .uge .w32) (.var 14) (.var 24) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var
  17) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 30) (.var 0) (.let1 .id (.var
  18) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 33) (.var 0) (.call 454 [(.var
  35), (.var 3)] (.let2 (.add .w64) (.var 4) (.imm 1) (.call 454 [(.var 37), (.var 0)] (.call 454
  [(.var 38), (.var 3)] (.let2 (.add .w64) (.var 4) (.imm 1) (.call 454 [(.var 40), (.var 0)]
  (.group [(.ret [(.var 0)])] (.let2 (.cmp .ult .w32) (.var 5) (.imm 22) (.jnz (.var 0) (.let2 (.cmp
  .ult .w32) (.var 3) (.imm 22) (.jnz (.var 0) (.let2 (.cmp .eq .w32) (.var 5) (.var 2) (.jnz (.var
  0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)]))) (.jump 0 [(.imm 0)]))) (.jump 0 [(.imm
  0)])))))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 19) (.imm 24) (.jnz (.var 0) (.let2 (.cmp
  .uge .w32) (.var 16) (.var 24) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 17) (.let2 (.mul
  .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 30) (.var 0) (.call 454 [(.var 32), (.var 0)]
  (.let2 (.cmp .ult .w32) (.var 0) (.imm 22) (.ret [(.var 0)])))))))) (.let2 (.cmp .eq .w32) (.var
  20) (.imm 25) (.jnz (.var 0) (.let2 (.cmp .ult .w32) (.var 17) (.imm 2) (.ret [(.var 0)])) (.let2
  (.cmp .eq .w32) (.var 21) (.imm 26) (.jnz (.var 0) (.let2 (.cmp .uge .w32) (.var 18) (.var 26)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 19) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2
  (.add .w64) (.var 32) (.var 0) (.call 454 [(.var 34), (.var 0)] (.let2 (.cmp .uge .w32) (.var 0)
  (.imm 22) (.ret [(.var 0)])))))))) (.let2 (.cmp .ule .w32) (.var 22) (.imm 30) (.jnz (.var 0)
  (.let2 (.cmp .uge .w32) (.var 19) (.var 27) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .uge
  .w32) (.var 18) (.var 28) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 21) (.let2 (.mul .w64)
  (.var 0) (.imm 5) (.let2 (.add .w64) (.var 34) (.var 0) (.call 454 [(.var 36), (.var 0)] (.let1
  .id (.var 23) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 38) (.var 0) (.call
  454 [(.var 40), (.var 0)] (.group [(.ret [(.var 0)])] (.let2 (.cmp .uge .w32) (.var 4) (.imm 22)
  (.jnz (.var 0) (.let2 (.cmp .uge .w32) (.var 1) (.imm 22) (.jnz (.var 0) (.jump 0 [(.imm 1)])
  (.jump 0 [(.imm 0)]))) (.jump 0 [(.imm 0)])))))))))))))))) (.let2 (.cmp .uge .w32) (.var 19) (.var
  27) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .uge .w32) (.var 18) (.var 28) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.let2 (.cmp .uge .w32) (.var 17) (.var 29) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let1 .id (.var 22) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 35) (.var 0)
  (.call 454 [(.var 37), (.var 0)] (.let1 .id (.var 24) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2
  (.add .w64) (.var 39) (.var 0) (.call 454 [(.var 41), (.var 0)] (.let1 .id (.var 26) (.let2 (.mul
  .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 43) (.var 0) (.call 454 [(.var 45), (.var 0)]
  (.group [(.ret [(.var 0)])] (.let2 (.cmp .uge .w32) (.var 8) (.imm 22) (.jnz (.var 0) (.let2 (.cmp
  .uge .w32) (.var 5) (.imm 22) (.jnz (.var 0) (.let2 (.cmp .uge .w32) (.var 2) (.imm 22) (.jnz
  (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)]))) (.jump 0 [(.imm 0)]))) (.jump 0 [(.imm
  0)]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem ok_456 : UTblOkAt kbRawMod kbSigs 0 456 (.leaf uf_456) :=
  utbl_leaf_of_bb_src (localIdx := 2)
    mem_of_Validate rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_validate` (id 457, `Src.Validate[3]`). -/
@[expose] def uf_457 : UFlat :=
(.let2 (.cmp .eq .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .ult .w64)
  (.var 1) (.imm 32) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 .and (.var 2) (.imm 3) (.let2 (.cmp .ne
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w64) (.imm
  18446744073709551615) (.var 5) (.let2 (.cmp .ugt .w64) (.var 5) (.var 0) (.jnz (.var 0) (.ret
  [(.imm 0)]) (.call 454 [(.var 7), (.imm 0)] (.call 454 [(.var 8), (.imm 1)] (.let2 (.cmp .ne .w32)
  (.var 1) (.imm 827348546) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .ne .w32) (.var 1) (.imm
  1) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 454 [(.var 11), (.imm 2)] (.call 454 [(.var 12), (.imm
  3)] (.call 454 [(.var 13), (.imm 4)] (.call 454 [(.var 14), (.imm 5)] (.let2 (.cmp .eq .w32) (.var
  2) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .uge .w32) (.var 1) (.var 3) (.jnz (.var
  0) (.ret [(.imm 0)]) (.let1 .id (.var 5) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64)
  (.var 1) (.var 0) (.let2 (.add .w64) (.imm 8) (.var 0) (.let1 .id (.var 7) (.let2 (.add .w64)
  (.var 1) (.var 0) (.let1 .id (.var 10) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64)
  (.var 2) (.var 0) (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2
  (.cmp .ne .w64) (.var 0) (.var 27) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 455 [(.var 29), (.var
  17)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var
  19) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64)
  (.imm 8) (.var 0) (.let1 .id (.var 21) (.let2 (.add .w64) (.var 1) (.var 0) (.group [(.let2 (.cmp
  .ult .w32) (.var 0) (.var 25) (.jnz (.var 0) (.call 456 [(.var 39), (.var 2), (.var 27), (.var
  25), (.var 1)] (.jnz (.var 0) (.let2 (.add .w32) (.var 2) (.imm 1) (.jump 0 [(.var 0)])) (.ret
  [(.imm 0)]))) (.let1 .id (.var 24) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var
  4) (.var 0) (.call 454 [(.var 42), (.var 0)] (.let2 (.cmp .uge .w32) (.var 0) (.imm 22) (.ret
  [(.var 0)]))))))))] (.jump 0 [(.imm 0)]))))))))))))))))))))))))))))))))))))))))))))))))

theorem ok_457 : UTblOkAt kbRawMod kbSigs 0 457 (.leaf uf_457) :=
  utbl_leaf_of_bb_src (localIdx := 3)
    mem_of_Validate rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_hash_pair` (id 458, `Src.Aig[0]`). -/
@[expose] def uf_458 : UFlat :=
(.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 2654435761) (.let1 .id (.var 2) (.let2 (.mul
  .w64) (.var 0) (.imm 2246822519) (.let2 .xor (.var 2) (.var 0) (.let1 (.sext .w32 .w64) (.imm 16)
  (.let2 (.lshr .w64) (.var 1) (.var 0) (.let2 .xor (.var 2) (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 73244475) (.let1 (.sext .w32 .w64) (.imm 16) (.let2 (.lshr .w64) (.var 1) (.var 0) (.let2
  .xor (.var 2) (.var 0) (.let1 (.trunc .w32) (.var 0) (.ret [(.var 0)]))))))))))))))

theorem ok_458 : UTblOkAt kbRawMod kbSigs 0 458 (.leaf uf_458) :=
  utbl_leaf_of_bb_src (localIdx := 0)
    mem_of_Aig rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_aig_init` (id 459, `Src.Aig[1]`). -/
@[expose] def uf_459 : UFlat :=
(.let2 (.add .w64) (.var 5) (.imm 24) (.store 8 (.var 5) (.var 0) (.let2 (.add .w64) (.var 6) (.imm
  104) (.store 4 (.var 5) (.var 0) (.let2 (.add .w64) (.var 7) (.imm 32) (.store 8 (.var 5) (.var 0)
  (.let2 (.add .w64) (.var 8) (.imm 108) (.store 4 (.var 5) (.var 0) (.let2 (.add .w64) (.var 9)
  (.imm 96) (.store 4 (.var 5) (.var 0) (.let2 (.add .w32) (.var 5) (.imm 1) (.let2 (.add .w64)
  (.var 11) (.imm 100) (.store 4 (.var 1) (.var 0) (.let2 (.add .w64) (.var 12) (.imm 120) (.store 4
  (.imm 0) (.var 0) (.let1 .id (.var 9) (.let2 (.add .w64) (.var 0) (.imm 1) (.group [(.let2 (.cmp
  .ult .w64) (.var 0) (.var 1) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add
  .w64) (.var 15) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0
  [(.var 0)]))))) (.ret [])))] (.jump 0 [(.imm 0)])))))))))))))))))))

theorem ok_459 : UTblOkAt kbRawMod kbSigs 0 459 (.leaf uf_459) :=
  utbl_leaf_of_bb_src (localIdx := 1)
    mem_of_Aig rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_mk_and` (id 460, `Src.Aig[2]`). -/
@[expose] def uf_460 : UFlat :=
(.let2 (.add .w64) (.var 2) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .eq .w32) (.var 4) (.imm 0) (.jnz (.var 0) (.ret
  [(.imm 0)]) (.let2 (.cmp .eq .w32) (.var 4) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp
  .eq .w32) (.var 6) (.imm 1) (.jnz (.var 0) (.ret [(.var 6)]) (.let2 (.cmp .eq .w32) (.var 6) (.imm
  1) (.jnz (.var 0) (.ret [(.var 8)]) (.let2 (.cmp .eq .w32) (.var 8) (.var 7) (.jnz (.var 0) (.ret
  [(.var 9)]) (.let2 .xor (.var 8) (.imm 1) (.let2 (.cmp .eq .w32) (.var 10) (.var 0) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.group [(.let2 (.add .w64) (.var 14) (.imm 96) (.load 4 (.var 0) (.let2 (.add
  .w64) (.var 16) (.imm 100) (.load 4 (.var 0) (.group [(.let2 (.add .w64) (.var 18) (.imm 120)
  (.store 4 (.imm 1) (.var 0) (.ret [(.imm 0)])))] (.let2 (.cmp .ule .w32) (.var 0) (.var 2) (.jnz
  (.var 0) (.jump 0 []) (.let2 (.lshr .w32) (.var 6) (.imm 1) (.let2 (.cmp .uge .w32) (.var 0) (.var
  2) (.jnz (.var 0) (.jump 0 []) (.let2 (.lshr .w32) (.var 7) (.imm 1) (.let2 (.cmp .uge .w32) (.var
  0) (.var 4) (.jnz (.var 0) (.jump 0 []) (.let1 .id (.var 10) (.let1 .id (.var 10) (.let1 (.sext
  .w32 .w64) (.imm 32) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 .or (.var 3) (.var 0) (.let2
  (.add .w64) (.var 28) (.imm 32) (.load 8 (.var 0) (.let2 (.add .w64) (.var 30) (.imm 24) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 32) (.imm 108) (.load 4 (.var 0) (.call 458 [(.var 21), (.var
  20)] (.let2 .and (.var 0) (.var 1) (.group [(.let2 (.add .w32) (.var 23) (.imm 1) (.let2 (.sub
  .w32) (.var 22) (.var 0) (.group [(.let2 (.add .w64) (.var 41) (.imm 120) (.store 4 (.imm 1) (.var
  0) (.ret [(.imm 0)])))] (.let2 (.add .w64) (.var 41) (.imm 104) (.load 4 (.var 0) (.let2 (.cmp
  .uge .w32) (.var 25) (.var 0) (.jnz (.var 0) (.jump 0 []) (.let1 .id (.var 26) (.let2 (.cmp .uge
  .w64) (.var 0) (.imm 268435456) (.jnz (.var 0) (.jump 0 []) (.let2 (.cmp .uge .w32) (.var 5) (.imm
  89478485) (.jnz (.var 0) (.jump 0 []) (.let1 .id (.var 29) (.let2 (.mul .w64) (.var 0) (.imm 8)
  (.let2 (.add .w64) (.var 17) (.var 0) (.store 8 (.var 22) (.var 0) (.let2 (.add .w32) (.var 32)
  (.imm 1) (.let2 (.add .w64) (.var 51) (.imm 100) (.store 4 (.var 1) (.var 0) (.let1 .id (.var 14)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0) (.store 4 (.var 37)
  (.var 0) (.let2 (.shl .w32) (.var 37) (.imm 1) (.ret [(.var 0)])))))))))))))))))))))))))] (.group
  [(.let2 (.cmp .ult .w32) (.var 0) (.imm 64) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 11) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.jump 1 [(.var 7), (.var 7), (.var 6)]) (.group [(.let2 (.add
  .w32) (.var 6) (.imm 1) (.let2 (.add .w32) (.var 8) (.var 0) (.let2 .and (.var 0) (.var 12) (.jump
  1 [(.var 0), (.var 2)]))))] (.let2 (.cmp .ugt .w32) (.var 1) (.var 28) (.jnz (.var 0) (.let2 (.cmp
  .ult .w32) (.var 2) (.var 27) (.jnz (.var 0) (.let1 .id (.var 3) (.let2 (.mul .w64) (.var 0) (.imm
  8) (.let2 (.add .w64) (.var 16) (.var 0) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.var
  22) (.jnz (.var 0) (.let2 (.shl .w32) (.var 8) (.imm 1) (.ret [(.var 0)])) (.jump 0 [])))))))
  (.jump 0 []))) (.jump 0 [])))))))))) (.jump 1 [(.var 2), (.var 3), (.var 1)])))] (.jump 0 [(.var
  0), (.imm 0)])))))))))))))))))))))))))))))] (.let2 (.cmp .ugt .w32) (.var 11) (.var 10) (.jnz
  (.var 0) (.jump 0 [(.var 11), (.var 12)]) (.jump 0 [(.var 12), (.var 11)])))))))))))))))))))))

theorem ok_460 : UTblOkAt kbRawMod kbSigs 0 460 (.leaf uf_460) :=
  utbl_leaf_of_bb_src (localIdx := 2)
    mem_of_Aig rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_aig_not` (id 461, `Src.Aig[3]`). -/
@[expose] def uf_461 : UFlat :=
  (.let2 .xor (.var 0) (.imm 1) (.ret [(.var 0)]))

theorem ok_461 : UTblOkAt kbRawMod kbSigs 0 461 (.leaf uf_461) :=
  utbl_leaf_of_bb_src (localIdx := 3)
    mem_of_Aig rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_aig_or` (id 462, `Src.Aig[4]`). -/
@[expose] def uf_462 : UFlat :=
(.let2 .xor (.var 1) (.imm 1) (.let2 .xor (.var 1) (.imm 1) (.call 460 [(.var 4), (.var 1), (.var
  0)] (.let2 .xor (.var 0) (.imm 1) (.ret [(.var 0)])))))

theorem ok_462 : UTblOkAt kbRawMod kbSigs 0 462 (.leaf uf_462) :=
  utbl_leaf_of_bb_src (localIdx := 4)
    mem_of_Aig rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_aig_xor` (id 463, `Src.Aig[5]`). -/
@[expose] def uf_463 : UFlat :=
(.call 460 [(.var 2), (.var 1), (.var 0)] (.let2 .xor (.var 0) (.imm 1) (.let2 .xor (.var 3) (.imm
  1) (.let2 .xor (.var 3) (.imm 1) (.call 460 [(.var 6), (.var 1), (.var 0)] (.let2 .xor (.var 0)
  (.imm 1) (.call 460 [(.var 8), (.var 4), (.var 0)] (.ret [(.var 0)]))))))))

theorem ok_463 : UTblOkAt kbRawMod kbSigs 0 463 (.leaf uf_463) :=
  utbl_leaf_of_bb_src (localIdx := 5)
    mem_of_Aig rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_aig_beq` (id 464, `Src.Aig[6]`). -/
@[expose] def uf_464 : UFlat :=
  (.call 463 [(.var 2), (.var 1), (.var 0)] (.let2 .xor (.var 0) (.imm 1) (.ret [(.var 0)])))

theorem ok_464 : UTblOkAt kbRawMod kbSigs 0 464 (.leaf uf_464) :=
  utbl_leaf_of_bb_src (localIdx := 6)
    mem_of_Aig rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_aig_ite` (id 465, `Src.Aig[7]`). -/
@[expose] def uf_465 : UFlat :=
(.let2 (.cmp .eq .w32) (.var 2) (.imm 1) (.jnz (.var 0) (.ret [(.var 2)]) (.let2 (.cmp .eq .w32)
  (.var 3) (.imm 0) (.jnz (.var 0) (.ret [(.var 2)]) (.let2 (.cmp .eq .w32) (.var 3) (.var 2) (.jnz
  (.var 0) (.ret [(.var 4)]) (.call 460 [(.var 6), (.var 5), (.var 4)] (.let2 .xor (.var 0) (.imm 1)
  (.let2 .xor (.var 7) (.imm 1) (.call 460 [(.var 9), (.var 0), (.var 6)] (.let2 .xor (.var 0) (.imm
  1) (.call 460 [(.var 11), (.var 3), (.var 0)] (.let2 .xor (.var 0) (.imm 1) (.ret [(.var
  0)]))))))))))))))

theorem ok_465 : UTblOkAt kbRawMod kbSigs 0 465 (.leaf uf_465) :=
  utbl_leaf_of_bb_src (localIdx := 7)
    mem_of_Aig rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_lits_mark` (id 466, `Src.Aig[8]`). -/
@[expose] def uf_466 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 112) (.load 4 (.var 0) (.ret [(.var 0)])))

theorem ok_466 : UTblOkAt kbRawMod kbSigs 0 466 (.leaf uf_466) :=
  utbl_leaf_of_bb_src (localIdx := 8)
    mem_of_Aig rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_lits_release` (id 467, `Src.Aig[9]`). -/
@[expose] def uf_467 : UFlat :=
(.group [(.ret [])] (.let2 (.add .w64) (.var 1) (.imm 112) (.load 4 (.var 0) (.let2 (.cmp .ule .w32)
  (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 4) (.imm 112) (.store 4 (.var 4) (.var
  0) (.jump 0 []))) (.jump 0 []))))))

theorem ok_467 : UTblOkAt kbRawMod kbSigs 0 467 (.leaf uf_467) :=
  utbl_leaf_of_bb_src (localIdx := 9)
    mem_of_Aig rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_lits_alloc` (id 468, `Src.Aig[10]`). -/
@[expose] def uf_468 : UFlat :=
(.let2 (.add .w64) (.var 1) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0)
  (.jnz (.var 0) (.ret [(.imm 4294967295)]) (.let2 (.add .w64) (.var 4) (.imm 112) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let2 (.add .w64) (.var 7) (.imm 116) (.load 4 (.var 0) (.let1 .id (.var 0)
  (.group [(.let2 (.add .w64) (.var 10) (.imm 120) (.store 4 (.imm 1) (.var 0) (.ret [(.imm
  4294967295)])))] (.let2 (.cmp .ugt .w64) (.var 3) (.var 0) (.jnz (.var 0) (.jump 0 []) (.let1 .id
  (.var 10) (.let2 (.sub .w64) (.var 2) (.var 5) (.let2 (.cmp .ugt .w64) (.var 1) (.var 0) (.jnz
  (.var 0) (.jump 0 []) (.let1 .id (.var 13) (.let2 (.add .w64) (.var 8) (.var 0) (.let1 (.trunc
  .w32) (.var 0) (.let2 (.add .w64) (.var 17) (.imm 112) (.store 4 (.var 1) (.var 0) (.let1 (.trunc
  .w32) (.var 11) (.ret [(.var 0)]))))))))))))))))))))))))

theorem ok_468 : UTblOkAt kbRawMod kbSigs 0 468 (.leaf uf_468) :=
  utbl_leaf_of_bb_src (localIdx := 10)
    mem_of_Aig rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_coi_mark` (id 469, `Src.Tseitin[0]`). -/
@[expose] def uf_469 : UFlat :=
(.let2 (.add .w64) (.var 1) (.imm 100) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0)
  (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 4) (.imm 64) (.load 8 (.var 0) (.let2 (.cmp .eq
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 7) (.imm 64) (.load 8
  (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 7) (.jnz (.var 0) (.let1 .id (.var 1)
  (.let2 (.add .w64) (.var 3) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1)
  (.let2 (.add .w32) (.var 4) (.imm 1) (.jump 0 [(.var 0)])))))) (.let2 (.lshr .w32) (.var 10) (.imm
  1) (.group [(.let2 (.add .w64) (.var 12) (.imm 96) (.load 4 (.var 0) (.let2 (.add .w64) (.var 14)
  (.imm 24) (.load 8 (.var 0) (.group [(.let2 (.add .w32) (.var 3) (.imm 1) (.let2 (.cmp .ugt .w32)
  (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.sub .w32) (.var 2) (.imm 1) (.group [(.jump 1 [(.var
  0)])] (.let1 .id (.var 0) (.let2 (.add .w64) (.var 12) (.var 0) (.load 1 (.var 0) (.let1 (.trunc
  .w8) (.imm 0) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .ne .w32) (.var 1) (.var 0)
  (.jnz (.var 0) (.let1 .id (.var 7) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var
  13) (.var 0) (.load 8 (.var 0) (.let2 .and (.var 0) (.imm 4294967295) (.let1 (.trunc .w32) (.var
  0) (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.lshr .w64) (.var 3) (.var 0) (.let1 (.trunc .w32)
  (.var 0) (.group [(.group [(.jump 2 [])] (.let2 (.cmp .ne .w32) (.var 3) (.imm 0) (.jnz (.var 0)
  (.let2 (.lshr .w32) (.var 3) (.imm 1) (.let2 (.lshr .w32) (.var 3) (.imm 1) (.let2 (.lshr .w32)
  (.var 3) (.imm 1) (.group [(.group [(.group [(.jump 3 [])] (.let2 (.cmp .ult .w32) (.var 0) (.var
  41) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.add .w64) (.var 37) (.var 0) (.let1 (.trunc .w8)
  (.imm 1) (.store 1 (.var 0) (.var 1) (.jump 0 []))))) (.jump 0 []))))] (.let2 (.cmp .ult .w32)
  (.var 1) (.var 41) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 37) (.var 0) (.let1
  (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.jump 0 []))))) (.jump 0 []))))] (.let2 (.cmp
  .ult .w32) (.var 2) (.var 41) (.jnz (.var 0) (.let1 .id (.var 3) (.let2 (.add .w64) (.var 37)
  (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.jump 0 []))))) (.jump 0
  []))))))) (.let2 (.lshr .w32) (.var 8) (.imm 1) (.let2 (.lshr .w32) (.var 6) (.imm 1) (.group
  [(.group [(.jump 2 [])] (.let2 (.cmp .ult .w32) (.var 0) (.var 40) (.jnz (.var 0) (.let1 .id (.var
  1) (.let2 (.add .w64) (.var 36) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1)
  (.jump 0 []))))) (.jump 0 []))))] (.let2 (.cmp .ult .w32) (.var 1) (.var 40) (.jnz (.var 0) (.let1
  .id (.var 2) (.let2 (.add .w64) (.var 36) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0)
  (.var 1) (.jump 0 []))))) (.jump 0 [])))))))))] (.let2 .and (.var 3) (.var 0) (.let2 .and (.var 0)
  (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.lshr .w32) (.var 6)
  (.imm 1) (.let2 (.lshr .w32) (.var 4) (.imm 1) (.group [(.jump 1 [(.var 3), (.var 2), (.var 1),
  (.var 0)])] (.let2 (.cmp .ugt .w32) (.var 1) (.var 27) (.jnz (.var 0) (.let2 (.cmp .ugt .w32)
  (.var 1) (.var 28) (.jnz (.var 0) (.let1 .id (.var 3) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2
  (.add .w64) (.var 29) (.var 0) (.load 8 (.var 0) (.let1 .id (.var 6) (.let2 (.mul .w64) (.var 0)
  (.imm 8) (.let2 (.add .w64) (.var 33) (.var 0) (.load 8 (.var 0) (.let2 .and (.var 4) (.imm
  4294967295) (.let1 (.trunc .w32) (.var 0) (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.lshr .w64)
  (.var 7) (.var 0) (.let1 (.trunc .w32) (.var 0) (.let2 .and (.var 5) (.imm 4294967295) (.let1
  (.trunc .w32) (.var 0) (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.lshr .w64) (.var 8) (.var 0)
  (.let1 (.trunc .w32) (.var 0) (.group [(.jump 1 [(.var 3), (.var 2), (.var 1), (.var 0)])] (.let2
  .xor (.var 3) (.imm 1) (.let2 (.cmp .eq .w32) (.var 9) (.var 0) (.jnz (.var 0) (.let2 .xor (.var
  7) (.imm 1) (.let2 .xor (.var 3) (.imm 1) (.jump 0 [(.imm 1), (.var 12), (.var 1), (.var 0)])))
  (.group [(.jump 1 [(.var 3), (.var 2), (.var 1), (.var 0)])] (.let2 .xor (.var 2) (.imm 1) (.let2
  (.cmp .eq .w32) (.var 11) (.var 0) (.jnz (.var 0) (.let2 .xor (.var 9) (.imm 1) (.let2 .xor (.var
  8) (.imm 1) (.jump 0 [(.imm 1), (.var 14), (.var 1), (.var 0)]))) (.group [(.jump 1 [(.var 3),
  (.var 2), (.var 1), (.var 0)])] (.let2 .xor (.var 7) (.imm 1) (.let2 (.cmp .eq .w32) (.var 10)
  (.var 0) (.jnz (.var 0) (.let2 .xor (.var 14) (.imm 1) (.let2 .xor (.var 7) (.imm 1) (.jump 0
  [(.imm 1), (.var 13), (.var 1), (.var 0)]))) (.group [(.jump 1 [(.var 3), (.var 2), (.var 1),
  (.var 0)])] (.let2 .xor (.var 6) (.imm 1) (.let2 (.cmp .eq .w32) (.var 12) (.var 0) (.jnz (.var 0)
  (.let2 .xor (.var 16) (.imm 1) (.let2 .xor (.var 12) (.imm 1) (.jump 0 [(.imm 1), (.var 15), (.var
  1), (.var 0)]))) (.jump 0 [(.imm 0), (.imm 0), (.imm 0), (.imm
  0)]))))))))))))))))))))))))))))))))))) (.jump 0 [(.imm 0), (.imm 0), (.imm 0), (.imm 0)]))) (.jump
  0 [(.imm 0), (.imm 0), (.imm 0), (.imm 0)])))))) (.jump 0 [(.imm 0), (.imm 0), (.imm 0), (.imm
  0)]))))))))))))))) (.jump 0 []))))))))))) (.ret []))))] (.jump 0 [(.var 13)]))))))] (.let2 (.cmp
  .ult .w32) (.var 0) (.var 9) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.add .w64) (.var 5) (.var
  0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.jump 0 []))))) (.jump 0 [])))))))]
  (.jump 0 [(.imm 0)]))))))))))))

theorem ok_469 : UTblOkAt kbRawMod kbSigs 0 469 (.leaf uf_469) :=
  utbl_leaf_of_bb_src (localIdx := 0)
    mem_of_Tseitin rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_dec_len` (id 470, `Src.Tseitin[1]`). -/
@[expose] def uf_470 : UFlat :=
(.let2 (.cmp .ult .w32) (.var 0) (.imm 10) (.jnz (.var 0) (.ret [(.imm 1)]) (.group [(.let2 (.cmp
  .ugt .w32) (.var 1) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 1) (.imm 1) (.let2D .udiv
  (.var 3) (.imm 10) (.jump 0 [(.var 0), (.var 1)]))) (.ret [(.var 1)])))] (.jump 0 [(.var 1), (.imm
  0)]))))

theorem ok_470 : UTblOkAt kbRawMod kbSigs 0 470 (.leaf uf_470) :=
  utbl_leaf_of_bb_src (localIdx := 1)
    mem_of_Tseitin rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_lit_bytes` (id 471, `Src.Tseitin[2]`). -/
@[expose] def uf_471 : UFlat :=
(.let2 .and (.var 0) (.imm 1) (.let1 .id (.var 0) (.let2 (.lshr .w32) (.var 2) (.imm 1) (.let2 (.add
  .w32) (.var 0) (.imm 1) (.call 470 [(.var 0)] (.let2 (.add .w64) (.var 3) (.var 0) (.let2 (.add
  .w64) (.var 0) (.imm 1) (.ret [(.var 0)]))))))))

theorem ok_471 : UTblOkAt kbRawMod kbSigs 0 471 (.leaf uf_471) :=
  utbl_leaf_of_bb_src (localIdx := 2)
    mem_of_Tseitin rfl rfl (by t_kernel_rfl)

end

end LeanQbe.T.Examples.Bitblast.NvCdcl
