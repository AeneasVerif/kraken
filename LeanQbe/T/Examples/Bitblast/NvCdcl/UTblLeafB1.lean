/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.NvCdcl.Sigs
import LeanQbe.T.FlatLemmas

/-!
# Bitblast+Kissat `UTbl` Leaf Certification Partition `B1`

Certifies 32 pre-compiled `UFlat` leaves via `t_kernel_rfl` (`<= std3`,
`0` `Kissat.Proof.*` / `Bitblast.Proofs.*` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Bitblast.Src.Full

public section
/-- `UFlat` for `bv_read_u32` (id 421, `Src.Validate[0]`). -/
@[expose] def uf_421 : UFlat :=
  (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var
  3) (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.add .w64) (.var 1) (.var 0) (.load 1
  (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.add .w64) (.var 5) (.var
  0) (.load 1 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.add .w64)
  (.var 9) (.var 0) (.load 1 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 3) (.let2
  (.add .w64) (.var 13) (.var 0) (.load 1 (.var 0) (.let1 .id (.var 0) (.let2 (.shl .w32) (.var 8)
  (.imm 8) (.let2 .or (.var 13) (.var 0) (.let2 (.shl .w32) (.var 6) (.imm 16) (.let2 .or (.var 1)
  (.var 0) (.let2 (.shl .w32) (.var 4) (.imm 24) (.let2 .or (.var 1) (.var 0) (.ret [(.var
  0)]))))))))))))))))))))))))))

theorem ok_421 : UTblOkAt kbRawMod kbSigs 0 421 (.leaf uf_421) :=
  utbl_leaf_of_bb_src (localIdx := 0) mem_of_Validate rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_count_atoms` (id 422, `Src.Validate[1]`). -/
@[expose] def uf_422 : UFlat :=
  (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 2) (.jnz (.var 0) (.let1 .id (.var 1) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.imm 8)
  (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.call 421 [(.var 9), (.var 0)] (.let1 .id (.var
  0) (.let2 (.cmp .uge .w64) (.var 0) (.imm 268435456) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2
  (.sub .w64) (.imm 268435456) (.imm 1) (.let1 .id (.var 3) (.let2 (.sub .w64) (.var 1) (.var 0)
  (.let2 (.cmp .ugt .w64) (.var 13) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 6)
  (.let2 (.add .w64) (.var 15) (.var 0) (.let2 (.add .w32) (.var 15) (.imm 1) (.jump 0 [(.var 1),
  (.var 0)])))))))))))))))))) (.ret [(.var 2)])))] (.jump 0 [(.imm 1), (.imm 0)]))

theorem ok_422 : UTblOkAt kbRawMod kbSigs 0 422 (.leaf uf_422) :=
  utbl_leaf_of_bb_src (localIdx := 1) mem_of_Validate rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_validate_node` (id 423, `Src.Validate[2]`). -/
@[expose] def uf_423 : UFlat :=
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 5) (.var 0)
  (.call 421 [(.var 7), (.var 0)] (.let2 (.add .w64) (.var 1) (.imm 1) (.call 421 [(.var 9), (.var
  0)] (.let2 (.add .w64) (.var 3) (.imm 2) (.call 421 [(.var 11), (.var 0)] (.let2 (.add .w64)
  (.var 5) (.imm 3) (.call 421 [(.var 13), (.var 0)] (.let2 (.add .w64) (.var 7) (.imm 4) (.call
  421 [(.var 15), (.var 0)] (.let2 (.cmp .uge .w32) (.var 8) (.imm 32) (.jnz (.var 0) (.ret [(.imm
  0)]) (.let2 (.cmp .eq .w32) (.var 9) (.imm 0) (.jnz (.var 0) (.let2 (.cmp .uge .w32) (.var 6)
  (.var 16) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 7) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.imm 8) (.var 0) (.let2 (.add .w64)
  (.var 0) (.imm 1) (.call 421 [(.var 24), (.var 0)] (.let2 (.cmp .eq .w32) (.var 0) (.var 15)
  (.ret [(.var 0)])))))))))) (.let2 (.cmp .eq .w32) (.var 10) (.imm 1) (.jnz (.var 0) (.let1 .id
  (.var 9) (.let2 (.add .w64) (.var 0) (.imm 31) (.let1 (.sext .w32 .w64) (.imm 5) (.let2 (.lshr
  .w64) (.var 1) (.var 0) (.group [(.ret [(.imm 1)])] (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.let1 .id (.var 12) (.let1 .id (.var 22) (.let2 (.cmp .ugt .w64) (.var 1) (.var
  0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 24) (.let1 .id (.var 16) (.let2 (.sub .w64)
  (.var 1) (.var 0) (.let2 (.cmp .ugt .w64) (.var 7) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)])
  (.jump 0 [])))))))))) (.jump 0 [])))))))) (.let2 (.cmp .eq .w32) (.var 11) (.imm 2) (.jnz (.var
  0) (.let2 (.cmp .uge .w32) (.var 6) (.var 16) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var
  7) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 22) (.var 0) (.call 421 [(.var
  24), (.var 0)] (.let2 (.cmp .ult .w32) (.var 0) (.imm 22) (.ret [(.var 0)])))))))) (.let2 (.cmp
  .ule .w32) (.var 12) (.imm 9) (.jnz (.var 0) (.let2 (.cmp .uge .w32) (.var 9) (.var 17) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .uge .w32) (.var 8) (.var 18) (.jnz (.var 0) (.ret
  [(.imm 0)]) (.let1 .id (.var 11) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var
  24) (.var 0) (.let1 .id (.var 12) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var
  27) (.var 0) (.call 421 [(.var 29), (.var 3)] (.let2 (.add .w64) (.var 4) (.imm 1) (.call 421
  [(.var 31), (.var 0)] (.call 421 [(.var 32), (.var 3)] (.let2 (.add .w64) (.var 4) (.imm 1)
  (.call 421 [(.var 34), (.var 0)] (.group [(.ret [(.var 0)])] (.let2 (.cmp .ult .w32) (.var 5)
  (.imm 22) (.jnz (.var 0) (.let2 (.cmp .ult .w32) (.var 3) (.imm 22) (.jnz (.var 0) (.let2 (.cmp
  .eq .w32) (.var 5) (.var 27) (.jnz (.var 0) (.let2 (.cmp .eq .w32) (.var 3) (.var 28) (.jnz
  (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)]))) (.jump 0 [(.imm 0)]))) (.jump 0 [(.imm
  0)]))) (.jump 0 [(.imm 0)])))))))))))))))))))) (.let2 (.cmp .ule .w32) (.var 13) (.imm 16) (.jnz
  (.var 0) (.let2 (.cmp .uge .w32) (.var 10) (.var 18) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id
  (.var 11) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 24) (.var 0) (.call 421
  [(.var 26), (.var 0)] (.let2 (.add .w64) (.var 1) (.imm 1) (.call 421 [(.var 28), (.var 0)]
  (.group [(.ret [(.var 0)])] (.let2 (.cmp .ult .w32) (.var 2) (.imm 22) (.jnz (.var 0) (.let2
  (.cmp .eq .w32) (.var 1) (.var 20) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)])))
  (.jump 0 [(.imm 0)])))))))))))) (.let2 (.cmp .eq .w32) (.var 14) (.imm 17) (.jnz (.var 0) (.let2
  (.cmp .uge .w32) (.var 11) (.var 19) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .uge .w32)
  (.var 10) (.var 20) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 13) (.let2 (.mul .w64)
  (.var 0) (.imm 5) (.let2 (.add .w64) (.var 26) (.var 0) (.let1 .id (.var 14) (.let2 (.mul .w64)
  (.var 0) (.imm 5) (.let2 (.add .w64) (.var 29) (.var 0) (.call 421 [(.var 31), (.var 3)] (.let2
  (.add .w64) (.var 4) (.imm 1) (.call 421 [(.var 33), (.var 0)] (.call 421 [(.var 34), (.var 3)]
  (.let2 (.add .w64) (.var 4) (.imm 1) (.call 421 [(.var 36), (.var 0)] (.group [(.ret [(.var
  0)])] (.let2 (.cmp .ult .w32) (.var 5) (.imm 22) (.jnz (.var 0) (.let2 (.cmp .ult .w32) (.var 3)
  (.imm 22) (.jnz (.var 0) (.let1 .id (.var 5) (.let1 .id (.var 3) (.let2 (.add .w64) (.var 1)
  (.var 0) (.let1 .id (.var 32) (.let2 (.cmp .eq .w64) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0
  [(.imm 1)]) (.jump 0 [(.imm 0)]))))))) (.jump 0 [(.imm 0)]))) (.jump 0 [(.imm
  0)])))))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 15) (.imm 18) (.jnz (.var 0) (.let2 (.cmp
  .uge .w32) (.var 12) (.var 20) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 13) (.let2
  (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 26) (.var 0) (.call 421 [(.var 28), (.var
  0)] (.let2 (.add .w64) (.var 1) (.imm 1) (.call 421 [(.var 30), (.var 0)] (.group [(.ret [(.var
  0)])] (.let2 (.cmp .ult .w32) (.var 2) (.imm 22) (.jnz (.var 0) (.let1 .id (.var 1) (.let1 .id
  (.var 19) (.let2 (.mul .w64) (.var 1) (.var 0) (.let1 .id (.var 25) (.let2 (.cmp .eq .w64) (.var
  1) (.var 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)]))))))) (.jump 0 [(.imm
  0)])))))))))))) (.let2 (.cmp .ule .w32) (.var 16) (.imm 21) (.jnz (.var 0) (.let2 (.cmp .uge
  .w32) (.var 13) (.var 21) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .uge .w32) (.var 12)
  (.var 22) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 15) (.let2 (.mul .w64) (.var 0)
  (.imm 5) (.let2 (.add .w64) (.var 28) (.var 0) (.let1 .id (.var 16) (.let2 (.mul .w64) (.var 0)
  (.imm 5) (.let2 (.add .w64) (.var 31) (.var 0) (.call 421 [(.var 33), (.var 3)] (.let2 (.add
  .w64) (.var 4) (.imm 1) (.call 421 [(.var 35), (.var 0)] (.call 421 [(.var 36), (.var 3)]
  (.group [(.ret [(.var 0)])] (.let2 (.cmp .ult .w32) (.var 3) (.imm 22) (.jnz (.var 0) (.let2
  (.cmp .ult .w32) (.var 1) (.imm 22) (.jnz (.var 0) (.let2 (.cmp .eq .w32) (.var 3) (.var 29)
  (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)]))) (.jump 0 [(.imm 0)]))) (.jump 0
  [(.imm 0)])))))))))))))))))) (.let2 (.cmp .ne .w32) (.var 15) (.imm 1) (.jnz (.var 0) (.ret
  [(.imm 0)]) (.let2 (.cmp .ule .w32) (.var 18) (.imm 23) (.jnz (.var 0) (.let2 (.cmp .uge .w32)
  (.var 15) (.var 23) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .uge .w32) (.var 14) (.var 24)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 17) (.let2 (.mul .w64) (.var 0) (.imm 5)
  (.let2 (.add .w64) (.var 30) (.var 0) (.let1 .id (.var 18) (.let2 (.mul .w64) (.var 0) (.imm 5)
  (.let2 (.add .w64) (.var 33) (.var 0) (.call 421 [(.var 35), (.var 3)] (.let2 (.add .w64) (.var
  4) (.imm 1) (.call 421 [(.var 37), (.var 0)] (.call 421 [(.var 38), (.var 3)] (.let2 (.add .w64)
  (.var 4) (.imm 1) (.call 421 [(.var 40), (.var 0)] (.group [(.ret [(.var 0)])] (.let2 (.cmp .ult
  .w32) (.var 5) (.imm 22) (.jnz (.var 0) (.let2 (.cmp .ult .w32) (.var 3) (.imm 22) (.jnz (.var
  0) (.let2 (.cmp .eq .w32) (.var 5) (.var 2) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm
  0)]))) (.jump 0 [(.imm 0)]))) (.jump 0 [(.imm 0)])))))))))))))))))))) (.let2 (.cmp .eq .w32)
  (.var 19) (.imm 24) (.jnz (.var 0) (.let2 (.cmp .uge .w32) (.var 16) (.var 24) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.let1 .id (.var 17) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64)
  (.var 30) (.var 0) (.call 421 [(.var 32), (.var 0)] (.let2 (.cmp .ult .w32) (.var 0) (.imm 22)
  (.ret [(.var 0)])))))))) (.let2 (.cmp .eq .w32) (.var 20) (.imm 25) (.jnz (.var 0) (.let2 (.cmp
  .ult .w32) (.var 17) (.imm 2) (.ret [(.var 0)])) (.let2 (.cmp .eq .w32) (.var 21) (.imm 26)
  (.jnz (.var 0) (.let2 (.cmp .uge .w32) (.var 18) (.var 26) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let1 .id (.var 19) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 32) (.var 0)
  (.call 421 [(.var 34), (.var 0)] (.let2 (.cmp .uge .w32) (.var 0) (.imm 22) (.ret [(.var
  0)])))))))) (.let2 (.cmp .ule .w32) (.var 22) (.imm 30) (.jnz (.var 0) (.let2 (.cmp .uge .w32)
  (.var 19) (.var 27) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .uge .w32) (.var 18) (.var 28)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 21) (.let2 (.mul .w64) (.var 0) (.imm 5)
  (.let2 (.add .w64) (.var 34) (.var 0) (.call 421 [(.var 36), (.var 0)] (.let1 .id (.var 23)
  (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 38) (.var 0) (.call 421 [(.var
  40), (.var 0)] (.group [(.ret [(.var 0)])] (.let2 (.cmp .uge .w32) (.var 4) (.imm 22) (.jnz
  (.var 0) (.let2 (.cmp .uge .w32) (.var 1) (.imm 22) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0
  [(.imm 0)]))) (.jump 0 [(.imm 0)])))))))))))))))) (.let2 (.cmp .uge .w32) (.var 19) (.var 27)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .uge .w32) (.var 18) (.var 28) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.let2 (.cmp .uge .w32) (.var 17) (.var 29) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let1 .id (.var 22) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 35) (.var 0)
  (.call 421 [(.var 37), (.var 0)] (.let1 .id (.var 24) (.let2 (.mul .w64) (.var 0) (.imm 5)
  (.let2 (.add .w64) (.var 39) (.var 0) (.call 421 [(.var 41), (.var 0)] (.let1 .id (.var 26)
  (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 43) (.var 0) (.call 421 [(.var
  45), (.var 0)] (.group [(.ret [(.var 0)])] (.let2 (.cmp .uge .w32) (.var 8) (.imm 22) (.jnz
  (.var 0) (.let2 (.cmp .uge .w32) (.var 5) (.imm 22) (.jnz (.var 0) (.let2 (.cmp .uge .w32) (.var
  2) (.imm 22) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)]))) (.jump 0 [(.imm 0)])))
  (.jump 0 [(.imm 0)]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem ok_423 : UTblOkAt kbRawMod kbSigs 0 423 (.leaf uf_423) :=
  utbl_leaf_of_bb_src (localIdx := 2) mem_of_Validate rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_validate` (id 424, `Src.Validate[3]`). -/
@[expose] def uf_424 : UFlat :=
  (.let2 (.cmp .eq .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .ult
  .w64) (.var 1) (.imm 32) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 .and (.var 2) (.imm 3) (.let2
  (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w64) (.imm
  18446744073709551615) (.var 5) (.let2 (.cmp .ugt .w64) (.var 5) (.var 0) (.jnz (.var 0) (.ret
  [(.imm 0)]) (.call 421 [(.var 7), (.imm 0)] (.call 421 [(.var 8), (.imm 1)] (.let2 (.cmp .ne
  .w32) (.var 1) (.imm 827348546) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .ne .w32) (.var 1)
  (.imm 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 421 [(.var 11), (.imm 2)] (.call 421 [(.var
  12), (.imm 3)] (.call 421 [(.var 13), (.imm 4)] (.call 421 [(.var 14), (.imm 5)] (.let2 (.cmp
  .eq .w32) (.var 2) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .uge .w32) (.var 1)
  (.var 3) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 5) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.imm 8) (.var 0) (.let1 .id (.var 7)
  (.let2 (.add .w64) (.var 1) (.var 0) (.let1 .id (.var 10) (.let2 (.mul .w64) (.var 0) (.imm 5)
  (.let2 (.add .w64) (.var 2) (.var 0) (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.shl .w64) (.var
  1) (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.var 27) (.jnz (.var 0) (.ret [(.imm 0)]) (.call
  422 [(.var 29), (.var 17)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm
  0)]) (.let1 .id (.var 19) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0)
  (.let2 (.add .w64) (.imm 8) (.var 0) (.let1 .id (.var 21) (.let2 (.add .w64) (.var 1) (.var 0)
  (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 25) (.jnz (.var 0) (.call 423 [(.var 39), (.var
  2), (.var 27), (.var 25), (.var 1)] (.jnz (.var 0) (.let2 (.add .w32) (.var 2) (.imm 1) (.jump 0
  [(.var 0)])) (.ret [(.imm 0)]))) (.let1 .id (.var 24) (.let2 (.mul .w64) (.var 0) (.imm 5)
  (.let2 (.add .w64) (.var 4) (.var 0) (.call 421 [(.var 42), (.var 0)] (.let2 (.cmp .uge .w32)
  (.var 0) (.imm 22) (.ret [(.var 0)]))))))))] (.jump 0 [(.imm
  0)]))))))))))))))))))))))))))))))))))))))))))))))))

theorem ok_424 : UTblOkAt kbRawMod kbSigs 0 424 (.leaf uf_424) :=
  utbl_leaf_of_bb_src (localIdx := 3) mem_of_Validate rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_hash_pair` (id 425, `Src.Aig[0]`). -/
@[expose] def uf_425 : UFlat :=
  (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 2654435761) (.let1 .id (.var 2) (.let2
  (.mul .w64) (.var 0) (.imm 2246822519) (.let2 .xor (.var 2) (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 16) (.let2 (.lshr .w64) (.var 1) (.var 0) (.let2 .xor (.var 2) (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 73244475) (.let1 (.sext .w32 .w64) (.imm 16) (.let2 (.lshr .w64) (.var 1) (.var
  0) (.let2 .xor (.var 2) (.var 0) (.let1 (.trunc .w32) (.var 0) (.ret [(.var 0)]))))))))))))))

theorem ok_425 : UTblOkAt kbRawMod kbSigs 0 425 (.leaf uf_425) :=
  utbl_leaf_of_bb_src (localIdx := 0) mem_of_Aig rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_aig_init` (id 426, `Src.Aig[1]`). -/
@[expose] def uf_426 : UFlat :=
  (.let2 (.add .w64) (.var 5) (.imm 24) (.store 8 (.var 5) (.var 0) (.let2 (.add .w64) (.var 6)
  (.imm 104) (.store 4 (.var 5) (.var 0) (.let2 (.add .w64) (.var 7) (.imm 32) (.store 8 (.var 5)
  (.var 0) (.let2 (.add .w64) (.var 8) (.imm 108) (.store 4 (.var 5) (.var 0) (.let2 (.add .w64)
  (.var 9) (.imm 96) (.store 4 (.var 5) (.var 0) (.let2 (.add .w32) (.var 5) (.imm 1) (.let2 (.add
  .w64) (.var 11) (.imm 100) (.store 4 (.var 1) (.var 0) (.let2 (.add .w64) (.var 12) (.imm 120)
  (.store 4 (.imm 0) (.var 0) (.let1 .id (.var 9) (.let2 (.add .w64) (.var 0) (.imm 1) (.group
  [(.let2 (.cmp .ult .w64) (.var 0) (.var 1) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4)
  (.let2 (.add .w64) (.var 15) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 3)
  (.imm 1) (.jump 0 [(.var 0)]))))) (.ret [])))] (.jump 0 [(.imm 0)])))))))))))))))))))

theorem ok_426 : UTblOkAt kbRawMod kbSigs 0 426 (.leaf uf_426) :=
  utbl_leaf_of_bb_src (localIdx := 1) mem_of_Aig rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_mk_and` (id 427, `Src.Aig[2]`). -/
@[expose] def uf_427 : UFlat :=
  (.let2 (.add .w64) (.var 2) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm
  0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .eq .w32) (.var 4) (.imm 0) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.let2 (.cmp .eq .w32) (.var 4) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let2 (.cmp .eq .w32) (.var 6) (.imm 1) (.jnz (.var 0) (.ret [(.var 6)]) (.let2 (.cmp .eq .w32)
  (.var 6) (.imm 1) (.jnz (.var 0) (.ret [(.var 8)]) (.let2 (.cmp .eq .w32) (.var 8) (.var 7)
  (.jnz (.var 0) (.ret [(.var 9)]) (.let2 .xor (.var 8) (.imm 1) (.let2 (.cmp .eq .w32) (.var 10)
  (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.group [(.let2 (.add .w64) (.var 14) (.imm 96) (.load
  4 (.var 0) (.let2 (.add .w64) (.var 16) (.imm 100) (.load 4 (.var 0) (.group [(.let2 (.add .w64)
  (.var 18) (.imm 120) (.store 4 (.imm 1) (.var 0) (.ret [(.imm 0)])))] (.let2 (.cmp .ule .w32)
  (.var 0) (.var 2) (.jnz (.var 0) (.jump 0 []) (.let2 (.lshr .w32) (.var 6) (.imm 1) (.let2 (.cmp
  .uge .w32) (.var 0) (.var 2) (.jnz (.var 0) (.jump 0 []) (.let2 (.lshr .w32) (.var 7) (.imm 1)
  (.let2 (.cmp .uge .w32) (.var 0) (.var 4) (.jnz (.var 0) (.jump 0 []) (.let1 .id (.var 10)
  (.let1 .id (.var 10) (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.shl .w64) (.var 1) (.var 0)
  (.let2 .or (.var 3) (.var 0) (.let2 (.add .w64) (.var 28) (.imm 32) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 30) (.imm 24) (.load 8 (.var 0) (.let2 (.add .w64) (.var 32) (.imm 108) (.load
  4 (.var 0) (.call 425 [(.var 21), (.var 20)] (.let2 .and (.var 0) (.var 1) (.group [(.let2 (.add
  .w32) (.var 23) (.imm 1) (.let2 (.sub .w32) (.var 22) (.var 0) (.group [(.let2 (.add .w64) (.var
  41) (.imm 120) (.store 4 (.imm 1) (.var 0) (.ret [(.imm 0)])))] (.let2 (.add .w64) (.var 41)
  (.imm 104) (.load 4 (.var 0) (.let2 (.cmp .uge .w32) (.var 25) (.var 0) (.jnz (.var 0) (.jump 0
  []) (.let1 .id (.var 26) (.let2 (.cmp .uge .w64) (.var 0) (.imm 268435456) (.jnz (.var 0) (.jump
  0 []) (.let2 (.cmp .uge .w32) (.var 5) (.imm 89478485) (.jnz (.var 0) (.jump 0 []) (.let1 .id
  (.var 29) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 17) (.var 0) (.store 8
  (.var 22) (.var 0) (.let2 (.add .w32) (.var 32) (.imm 1) (.let2 (.add .w64) (.var 51) (.imm 100)
  (.store 4 (.var 1) (.var 0) (.let1 .id (.var 14) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 24) (.var 0) (.store 4 (.var 37) (.var 0) (.let2 (.shl .w32) (.var 37) (.imm
  1) (.ret [(.var 0)])))))))))))))))))))))))))] (.group [(.let2 (.cmp .ult .w32) (.var 0) (.imm
  64) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 11) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0)
  (.jump 1 [(.var 7), (.var 7), (.var 6)]) (.group [(.let2 (.add .w32) (.var 6) (.imm 1) (.let2
  (.add .w32) (.var 8) (.var 0) (.let2 .and (.var 0) (.var 12) (.jump 1 [(.var 0), (.var 2)]))))]
  (.let2 (.cmp .ugt .w32) (.var 1) (.var 28) (.jnz (.var 0) (.let2 (.cmp .ult .w32) (.var 2) (.var
  27) (.jnz (.var 0) (.let1 .id (.var 3) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64)
  (.var 16) (.var 0) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.var 22) (.jnz (.var 0)
  (.let2 (.shl .w32) (.var 8) (.imm 1) (.ret [(.var 0)])) (.jump 0 []))))))) (.jump 0 []))) (.jump
  0 [])))))))))) (.jump 1 [(.var 2), (.var 3), (.var 1)])))] (.jump 0 [(.var 0), (.imm
  0)])))))))))))))))))))))))))))))] (.let2 (.cmp .ugt .w32) (.var 11) (.var 10) (.jnz (.var 0)
  (.jump 0 [(.var 11), (.var 12)]) (.jump 0 [(.var 12), (.var 11)])))))))))))))))))))))

theorem ok_427 : UTblOkAt kbRawMod kbSigs 0 427 (.leaf uf_427) :=
  utbl_leaf_of_bb_src (localIdx := 2) mem_of_Aig rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_aig_not` (id 428, `Src.Aig[3]`). -/
@[expose] def uf_428 : UFlat :=
  (.let2 .xor (.var 0) (.imm 1) (.ret [(.var 0)]))

theorem ok_428 : UTblOkAt kbRawMod kbSigs 0 428 (.leaf uf_428) :=
  utbl_leaf_of_bb_src (localIdx := 3) mem_of_Aig rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_aig_or` (id 429, `Src.Aig[4]`). -/
@[expose] def uf_429 : UFlat :=
  (.let2 .xor (.var 1) (.imm 1) (.let2 .xor (.var 1) (.imm 1) (.call 427 [(.var 4), (.var 1),
  (.var 0)] (.let2 .xor (.var 0) (.imm 1) (.ret [(.var 0)])))))

theorem ok_429 : UTblOkAt kbRawMod kbSigs 0 429 (.leaf uf_429) :=
  utbl_leaf_of_bb_src (localIdx := 4) mem_of_Aig rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_aig_xor` (id 430, `Src.Aig[5]`). -/
@[expose] def uf_430 : UFlat :=
  (.call 427 [(.var 2), (.var 1), (.var 0)] (.let2 .xor (.var 0) (.imm 1) (.let2 .xor (.var 3)
  (.imm 1) (.let2 .xor (.var 3) (.imm 1) (.call 427 [(.var 6), (.var 1), (.var 0)] (.let2 .xor
  (.var 0) (.imm 1) (.call 427 [(.var 8), (.var 4), (.var 0)] (.ret [(.var 0)]))))))))

theorem ok_430 : UTblOkAt kbRawMod kbSigs 0 430 (.leaf uf_430) :=
  utbl_leaf_of_bb_src (localIdx := 5) mem_of_Aig rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_aig_beq` (id 431, `Src.Aig[6]`). -/
@[expose] def uf_431 : UFlat :=
  (.call 430 [(.var 2), (.var 1), (.var 0)] (.let2 .xor (.var 0) (.imm 1) (.ret [(.var 0)])))

theorem ok_431 : UTblOkAt kbRawMod kbSigs 0 431 (.leaf uf_431) :=
  utbl_leaf_of_bb_src (localIdx := 6) mem_of_Aig rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_aig_ite` (id 432, `Src.Aig[7]`). -/
@[expose] def uf_432 : UFlat :=
  (.let2 (.cmp .eq .w32) (.var 2) (.imm 1) (.jnz (.var 0) (.ret [(.var 2)]) (.let2 (.cmp .eq .w32)
  (.var 3) (.imm 0) (.jnz (.var 0) (.ret [(.var 2)]) (.let2 (.cmp .eq .w32) (.var 3) (.var 2)
  (.jnz (.var 0) (.ret [(.var 4)]) (.call 427 [(.var 6), (.var 5), (.var 4)] (.let2 .xor (.var 0)
  (.imm 1) (.let2 .xor (.var 7) (.imm 1) (.call 427 [(.var 9), (.var 0), (.var 6)] (.let2 .xor
  (.var 0) (.imm 1) (.call 427 [(.var 11), (.var 3), (.var 0)] (.let2 .xor (.var 0) (.imm 1) (.ret
  [(.var 0)]))))))))))))))

theorem ok_432 : UTblOkAt kbRawMod kbSigs 0 432 (.leaf uf_432) :=
  utbl_leaf_of_bb_src (localIdx := 7) mem_of_Aig rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_lits_mark` (id 433, `Src.Aig[8]`). -/
@[expose] def uf_433 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 112) (.load 4 (.var 0) (.ret [(.var 0)])))

theorem ok_433 : UTblOkAt kbRawMod kbSigs 0 433 (.leaf uf_433) :=
  utbl_leaf_of_bb_src (localIdx := 8) mem_of_Aig rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_lits_release` (id 434, `Src.Aig[9]`). -/
@[expose] def uf_434 : UFlat :=
  (.group [(.ret [])] (.let2 (.add .w64) (.var 1) (.imm 112) (.load 4 (.var 0) (.let2 (.cmp .ule
  .w32) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 4) (.imm 112) (.store 4 (.var 4)
  (.var 0) (.jump 0 []))) (.jump 0 []))))))

theorem ok_434 : UTblOkAt kbRawMod kbSigs 0 434 (.leaf uf_434) :=
  utbl_leaf_of_bb_src (localIdx := 9) mem_of_Aig rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_lits_alloc` (id 435, `Src.Aig[10]`). -/
@[expose] def uf_435 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm
  0) (.jnz (.var 0) (.ret [(.imm 4294967295)]) (.let2 (.add .w64) (.var 4) (.imm 112) (.load 4
  (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 7) (.imm 116) (.load 4 (.var 0) (.let1 .id
  (.var 0) (.group [(.let2 (.add .w64) (.var 10) (.imm 120) (.store 4 (.imm 1) (.var 0) (.ret
  [(.imm 4294967295)])))] (.let2 (.cmp .ugt .w64) (.var 3) (.var 0) (.jnz (.var 0) (.jump 0 [])
  (.let1 .id (.var 10) (.let2 (.sub .w64) (.var 2) (.var 5) (.let2 (.cmp .ugt .w64) (.var 1) (.var
  0) (.jnz (.var 0) (.jump 0 []) (.let1 .id (.var 13) (.let2 (.add .w64) (.var 8) (.var 0) (.let1
  (.trunc .w32) (.var 0) (.let2 (.add .w64) (.var 17) (.imm 112) (.store 4 (.var 1) (.var 0)
  (.let1 (.trunc .w32) (.var 11) (.ret [(.var 0)]))))))))))))))))))))))))

theorem ok_435 : UTblOkAt kbRawMod kbSigs 0 435 (.leaf uf_435) :=
  utbl_leaf_of_bb_src (localIdx := 10) mem_of_Aig rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_coi_mark` (id 436, `Src.Tseitin[0]`). -/
@[expose] def uf_436 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 100) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm
  0) (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 4) (.imm 64) (.load 8 (.var 0) (.let2 (.cmp
  .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 7) (.imm 64)
  (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 7) (.jnz (.var 0) (.let1 .id
  (.var 1) (.let2 (.add .w64) (.var 3) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0)
  (.var 1) (.let2 (.add .w32) (.var 4) (.imm 1) (.jump 0 [(.var 0)])))))) (.let2 (.lshr .w32)
  (.var 10) (.imm 1) (.group [(.let2 (.add .w64) (.var 12) (.imm 96) (.load 4 (.var 0) (.let2
  (.add .w64) (.var 14) (.imm 24) (.load 8 (.var 0) (.group [(.let2 (.add .w32) (.var 3) (.imm 1)
  (.let2 (.cmp .ugt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.sub .w32) (.var 2) (.imm 1)
  (.group [(.jump 1 [(.var 0)])] (.let1 .id (.var 0) (.let2 (.add .w64) (.var 12) (.var 0) (.load
  1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .ne
  .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.var 7) (.let2 (.mul .w64) (.var 0) (.imm 8)
  (.let2 (.add .w64) (.var 13) (.var 0) (.load 8 (.var 0) (.let2 .and (.var 0) (.imm 4294967295)
  (.let1 (.trunc .w32) (.var 0) (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.lshr .w64) (.var 3)
  (.var 0) (.let1 (.trunc .w32) (.var 0) (.group [(.group [(.jump 2 [])] (.let2 (.cmp .ne .w32)
  (.var 3) (.imm 0) (.jnz (.var 0) (.let2 (.lshr .w32) (.var 3) (.imm 1) (.let2 (.lshr .w32) (.var
  3) (.imm 1) (.let2 (.lshr .w32) (.var 3) (.imm 1) (.group [(.group [(.group [(.jump 3 [])]
  (.let2 (.cmp .ult .w32) (.var 0) (.var 41) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.add .w64)
  (.var 37) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.jump 0 [])))))
  (.jump 0 []))))] (.let2 (.cmp .ult .w32) (.var 1) (.var 41) (.jnz (.var 0) (.let1 .id (.var 2)
  (.let2 (.add .w64) (.var 37) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1)
  (.jump 0 []))))) (.jump 0 []))))] (.let2 (.cmp .ult .w32) (.var 2) (.var 41) (.jnz (.var 0)
  (.let1 .id (.var 3) (.let2 (.add .w64) (.var 37) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1
  (.var 0) (.var 1) (.jump 0 []))))) (.jump 0 []))))))) (.let2 (.lshr .w32) (.var 8) (.imm 1)
  (.let2 (.lshr .w32) (.var 6) (.imm 1) (.group [(.group [(.jump 2 [])] (.let2 (.cmp .ult .w32)
  (.var 0) (.var 40) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.add .w64) (.var 36) (.var 0)
  (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.jump 0 []))))) (.jump 0 []))))]
  (.let2 (.cmp .ult .w32) (.var 1) (.var 40) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.add .w64)
  (.var 36) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.jump 0 [])))))
  (.jump 0 [])))))))))] (.let2 .and (.var 3) (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp
  .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.lshr .w32) (.var 6) (.imm 1) (.let2 (.lshr
  .w32) (.var 4) (.imm 1) (.group [(.jump 1 [(.var 3), (.var 2), (.var 1), (.var 0)])] (.let2
  (.cmp .ugt .w32) (.var 1) (.var 27) (.jnz (.var 0) (.let2 (.cmp .ugt .w32) (.var 1) (.var 28)
  (.jnz (.var 0) (.let1 .id (.var 3) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var
  29) (.var 0) (.load 8 (.var 0) (.let1 .id (.var 6) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2
  (.add .w64) (.var 33) (.var 0) (.load 8 (.var 0) (.let2 .and (.var 4) (.imm 4294967295) (.let1
  (.trunc .w32) (.var 0) (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.lshr .w64) (.var 7) (.var 0)
  (.let1 (.trunc .w32) (.var 0) (.let2 .and (.var 5) (.imm 4294967295) (.let1 (.trunc .w32) (.var
  0) (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.lshr .w64) (.var 8) (.var 0) (.let1 (.trunc .w32)
  (.var 0) (.group [(.jump 1 [(.var 3), (.var 2), (.var 1), (.var 0)])] (.let2 .xor (.var 3) (.imm
  1) (.let2 (.cmp .eq .w32) (.var 9) (.var 0) (.jnz (.var 0) (.let2 .xor (.var 7) (.imm 1) (.let2
  .xor (.var 3) (.imm 1) (.jump 0 [(.imm 1), (.var 12), (.var 1), (.var 0)]))) (.group [(.jump 1
  [(.var 3), (.var 2), (.var 1), (.var 0)])] (.let2 .xor (.var 2) (.imm 1) (.let2 (.cmp .eq .w32)
  (.var 11) (.var 0) (.jnz (.var 0) (.let2 .xor (.var 9) (.imm 1) (.let2 .xor (.var 8) (.imm 1)
  (.jump 0 [(.imm 1), (.var 14), (.var 1), (.var 0)]))) (.group [(.jump 1 [(.var 3), (.var 2),
  (.var 1), (.var 0)])] (.let2 .xor (.var 7) (.imm 1) (.let2 (.cmp .eq .w32) (.var 10) (.var 0)
  (.jnz (.var 0) (.let2 .xor (.var 14) (.imm 1) (.let2 .xor (.var 7) (.imm 1) (.jump 0 [(.imm 1),
  (.var 13), (.var 1), (.var 0)]))) (.group [(.jump 1 [(.var 3), (.var 2), (.var 1), (.var 0)])]
  (.let2 .xor (.var 6) (.imm 1) (.let2 (.cmp .eq .w32) (.var 12) (.var 0) (.jnz (.var 0) (.let2
  .xor (.var 16) (.imm 1) (.let2 .xor (.var 12) (.imm 1) (.jump 0 [(.imm 1), (.var 15), (.var 1),
  (.var 0)]))) (.jump 0 [(.imm 0), (.imm 0), (.imm 0), (.imm
  0)]))))))))))))))))))))))))))))))))))) (.jump 0 [(.imm 0), (.imm 0), (.imm 0), (.imm 0)])))
  (.jump 0 [(.imm 0), (.imm 0), (.imm 0), (.imm 0)])))))) (.jump 0 [(.imm 0), (.imm 0), (.imm 0),
  (.imm 0)]))))))))))))))) (.jump 0 []))))))))))) (.ret []))))] (.jump 0 [(.var 13)]))))))] (.let2
  (.cmp .ult .w32) (.var 0) (.var 9) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.add .w64) (.var
  5) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.jump 0 []))))) (.jump 0
  [])))))))] (.jump 0 [(.imm 0)]))))))))))))

theorem ok_436 : UTblOkAt kbRawMod kbSigs 0 436 (.leaf uf_436) :=
  utbl_leaf_of_bb_src (localIdx := 0) mem_of_Tseitin rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_dec_len` (id 437, `Src.Tseitin[1]`). -/
@[expose] def uf_437 : UFlat :=
  (.let2 (.cmp .ult .w32) (.var 0) (.imm 10) (.jnz (.var 0) (.ret [(.imm 1)]) (.group [(.let2
  (.cmp .ugt .w32) (.var 1) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 1) (.imm 1) (.let2D
  .udiv (.var 3) (.imm 10) (.jump 0 [(.var 0), (.var 1)]))) (.ret [(.var 1)])))] (.jump 0 [(.var
  1), (.imm 0)]))))

theorem ok_437 : UTblOkAt kbRawMod kbSigs 0 437 (.leaf uf_437) :=
  utbl_leaf_of_bb_src (localIdx := 1) mem_of_Tseitin rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_lit_bytes` (id 438, `Src.Tseitin[2]`). -/
@[expose] def uf_438 : UFlat :=
  (.let2 .and (.var 0) (.imm 1) (.let1 .id (.var 0) (.let2 (.lshr .w32) (.var 2) (.imm 1) (.let2
  (.add .w32) (.var 0) (.imm 1) (.call 437 [(.var 0)] (.let2 (.add .w64) (.var 3) (.var 0) (.let2
  (.add .w64) (.var 0) (.imm 1) (.ret [(.var 0)]))))))))

theorem ok_438 : UTblOkAt kbRawMod kbSigs 0 438 (.leaf uf_438) :=
  utbl_leaf_of_bb_src (localIdx := 2) mem_of_Tseitin rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_write_dec` (id 439, `Src.Tseitin[3]`). -/
@[expose] def uf_439 : UFlat :=
  (.call 437 [(.var 0)] (.let2 (.add .w64) (.var 2) (.var 0) (.let2 (.cmp .eq .w32) (.var 2) (.imm
  0) (.jnz (.var 0) (.let1 (.trunc .w8) (.imm 48) (.store 1 (.var 0) (.var 5) (.ret [(.var 2)])))
  (.group [(.let2 (.cmp .ugt .w32) (.var 1) (.imm 0) (.jnz (.var 0) (.let2 (.sub .w64) (.var 1)
  (.imm 1) (.let2D .urem (.var 3) (.imm 10) (.let2 (.add .w32) (.imm 48) (.var 0) (.let1 (.trunc
  .w8) (.var 0) (.store 1 (.var 0) (.var 3) (.let2D .udiv (.var 6) (.imm 10) (.jump 0 [(.var 0),
  (.var 4)]))))))) (.ret [(.var 4)])))] (.jump 0 [(.var 3), (.var 1)]))))))

theorem ok_439 : UTblOkAt kbRawMod kbSigs 0 439 (.leaf uf_439) :=
  utbl_leaf_of_bb_src (localIdx := 3) mem_of_Tseitin rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_write_lit` (id 440, `Src.Tseitin[4]`). -/
@[expose] def uf_440 : UFlat :=
  (.group [(.let2 (.lshr .w32) (.var 1) (.imm 1) (.let2 (.add .w32) (.var 0) (.imm 1) (.call 439
  [(.var 2), (.var 0)] (.let1 (.trunc .w8) (.imm 32) (.store 1 (.var 0) (.var 1) (.let2 (.add
  .w64) (.var 1) (.imm 1) (.ret [(.var 0)])))))))] (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne
  .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 (.trunc .w8) (.imm 45) (.store 1 (.var 0) (.var 4)
  (.let2 (.add .w64) (.var 4) (.imm 1) (.jump 0 [(.var 0)])))) (.jump 0 [(.var 3)])))))

theorem ok_440 : UTblOkAt kbRawMod kbSigs 0 440 (.leaf uf_440) :=
  utbl_leaf_of_bb_src (localIdx := 4) mem_of_Tseitin rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_write_dimacs_hdr` (id 441, `Src.Tseitin[5]`). -/
@[expose] def uf_441 : UFlat :=
  (.let1 (.trunc .w8) (.imm 112) (.store 1 (.var 0) (.var 3) (.let2 (.add .w64) (.var 3) (.imm 1)
  (.let1 (.trunc .w8) (.imm 32) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 5) (.imm 2)
  (.let1 (.trunc .w8) (.imm 99) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 7) (.imm 3)
  (.let1 (.trunc .w8) (.imm 110) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 9) (.imm 4)
  (.let1 (.trunc .w8) (.imm 102) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 11) (.imm 5)
  (.let1 (.trunc .w8) (.imm 32) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 13) (.imm 6)
  (.call 439 [(.var 0), (.var 13)] (.let1 (.trunc .w8) (.imm 32) (.store 1 (.var 0) (.var 1)
  (.let2 (.add .w64) (.var 1) (.imm 1) (.call 439 [(.var 0), (.var 15)] (.let1 (.trunc .w8) (.imm
  10) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 1) (.imm 1) (.ret [(.var
  0)])))))))))))))))))))))))))))

theorem ok_441 : UTblOkAt kbRawMod kbSigs 0 441 (.leaf uf_441) :=
  utbl_leaf_of_bb_src (localIdx := 5) mem_of_Tseitin rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_write_clause_end` (id 442, `Src.Tseitin[6]`). -/
@[expose] def uf_442 : UFlat :=
  (.let1 (.trunc .w8) (.imm 48) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 1) (.imm 1)
  (.let1 (.trunc .w8) (.imm 10) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 3) (.imm 2)
  (.ret [(.var 0)])))))))

theorem ok_442 : UTblOkAt kbRawMod kbSigs 0 442 (.leaf uf_442) :=
  utbl_leaf_of_bb_src (localIdx := 6) mem_of_Tseitin rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_dimacs_write` (id 443, `Src.Tseitin[7]`). -/
@[expose] def uf_443 : UFlat :=
  (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.load 8 (.var 2) (.let2 (.add .w64)
  (.var 0) (.imm 128) (.group [(.let2 (.add .w64) (.var 4) (.imm 120) (.store 4 (.imm 1) (.var 0)
  (.let2 (.add .w64) (.var 5) (.imm 72) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 6)
  (.imm 124) (.store 4 (.imm 0) (.var 0) (.ret [(.imm 0)])))))))] (.let2 (.add .w64) (.var 4)
  (.imm 8) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 2) (.jnz (.var 0) (.jump 0 [])
  (.let2 (.add .w64) (.var 7) (.imm 8) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.var 5)
  (.let2 (.cmp .ugt .w64) (.imm 12) (.var 0) (.jnz (.var 0) (.jump 0 []) (.let2 (.add .w64) (.var
  11) (.imm 8) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 12) (.call 441 [(.var 0), (.imm
  0), (.imm 1)] (.call 442 [(.var 0)] (.let2 (.add .w64) (.var 16) (.imm 72) (.store 8 (.var 3)
  (.var 0) (.let2 (.add .w64) (.var 17) (.imm 124) (.store 4 (.imm 12) (.var 0) (.ret [(.imm
  1)])))))))))))))))))))))) (.let2 (.add .w64) (.var 2) (.imm 100) (.load 4 (.var 0) (.let2 (.add
  .w64) (.var 4) (.imm 96) (.load 4 (.var 0) (.group [(.let2 (.add .w64) (.var 6) (.imm 120)
  (.store 4 (.imm 1) (.var 0) (.let2 (.add .w64) (.var 7) (.imm 72) (.store 8 (.imm 0) (.var 0)
  (.let2 (.add .w64) (.var 8) (.imm 124) (.store 4 (.imm 0) (.var 0) (.ret [(.imm 0)])))))))]
  (.let2 (.cmp .ule .w32) (.var 2) (.var 0) (.jnz (.var 0) (.jump 0 []) (.let2 (.add .w64) (.var
  7) (.imm 64) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0
  []) (.let2 (.add .w64) (.var 10) (.imm 64) (.load 8 (.var 0) (.let2 (.add .w64) (.var 12) (.imm
  24) (.load 8 (.var 0) (.let2 (.lshr .w32) (.var 13) (.imm 1) (.let2 (.add .w32) (.var 0) (.imm
  1) (.let1 .id (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.imm 268435456) (.jnz (.var 0) (.let2
  (.add .w64) (.var 18) (.imm 120) (.store 4 (.imm 1) (.var 0) (.let2 (.add .w64) (.var 19) (.imm
  72) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 20) (.imm 124) (.store 4 (.imm 0) (.var
  0) (.ret [(.imm 0)]))))))) (.call 438 [(.var 17)] (.let2 (.add .w64) (.var 0) (.imm 2) (.let2
  (.add .w32) (.var 14) (.imm 1) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 21) (.jnz (.var
  0) (.group [(.let2 (.add .w32) (.var 4) (.imm 1) (.jump 1 [(.var 3), (.var 2), (.var 1), (.var
  0)]))] (.let1 .id (.var 1) (.let2 (.add .w64) (.var 15) (.var 0) (.load 1 (.var 0) (.let1
  (.trunc .w8) (.imm 0) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .ne .w32) (.var 1)
  (.var 0) (.jnz (.var 0) (.let1 .id (.var 8) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add
  .w64) (.var 21) (.var 0) (.load 8 (.var 0) (.let2 .and (.var 0) (.imm 4294967295) (.let1 (.trunc
  .w32) (.var 0) (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.lshr .w64) (.var 3) (.var 0) (.let1
  (.trunc .w32) (.var 0) (.group [(.let2 (.add .w32) (.var 21) (.imm 1) (.group [(.group [(.jump 3
  [(.var 2), (.var 1), (.var 0)])] (.let2 (.cmp .ne .w32) (.var 5) (.imm 0) (.jnz (.var 0) (.let2
  (.lshr .w32) (.var 5) (.imm 1) (.let2 (.add .w32) (.var 0) (.imm 1) (.let2 (.lshr .w32) (.var 6)
  (.imm 1) (.let2 (.add .w32) (.var 0) (.imm 1) (.let2 (.lshr .w32) (.var 7) (.imm 1) (.let2 (.add
  .w32) (.var 0) (.imm 1) (.group [(.group [(.group [(.group [(.let2 (.add .w64) (.var 58) (.imm
  120) (.store 4 (.imm 1) (.var 0) (.let2 (.add .w64) (.var 59) (.imm 72) (.store 8 (.imm 0) (.var
  0) (.let2 (.add .w64) (.var 60) (.imm 124) (.store 4 (.imm 0) (.var 0) (.ret [(.imm 0)])))))))]
  (.let1 .id (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.imm 268435456) (.jnz (.var 0) (.jump 0
  []) (.let1 .id (.var 37) (.let2 (.sub .w64) (.imm 268435456) (.imm 4) (.let2 (.cmp .uge .w64)
  (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 []) (.let2 (.add .w32) (.var 40) (.imm 4) (.call 437
  [(.var 17)] (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add
  .w64) (.var 43) (.var 0) (.call 437 [(.var 17)] (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.shl
  .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 3) (.var 0) (.call 437 [(.var 19)] (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 3)
  (.var 0) (.call 437 [(.var 21)] (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1)
  (.var 0) (.let2 (.add .w64) (.var 3) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 26) (.jump 4
  [(.var 23), (.var 17), (.var 0)])))))))))))))))))))))))))))] (.let2 (.cmp .ugt .w32) (.var 2)
  (.var 0) (.jnz (.var 0) (.jump 0 [(.var 3)]) (.jump 0 [(.var 1)]))))] (.let2 (.cmp .ugt .w32)
  (.var 3) (.var 0) (.jnz (.var 0) (.jump 0 [(.var 4)]) (.jump 0 [(.var 1)]))))] (.let2 (.cmp .ugt
  .w32) (.var 4) (.var 7) (.jnz (.var 0) (.jump 0 [(.var 5)]) (.jump 0 [(.var 8)])))))))))) (.let2
  (.lshr .w32) (.var 10) (.imm 1) (.let2 (.add .w32) (.var 0) (.imm 1) (.let2 (.lshr .w32) (.var
  9) (.imm 1) (.let2 (.add .w32) (.var 0) (.imm 1) (.group [(.group [(.group [(.let2 (.add .w64)
  (.var 55) (.imm 120) (.store 4 (.imm 1) (.var 0) (.let2 (.add .w64) (.var 56) (.imm 72) (.store
  8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 57) (.imm 124) (.store 4 (.imm 0) (.var 0) (.ret
  [(.imm 0)])))))))] (.let1 .id (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.imm 268435456) (.jnz
  (.var 0) (.jump 0 []) (.let1 .id (.var 34) (.let2 (.sub .w64) (.imm 268435456) (.imm 3) (.let2
  (.cmp .uge .w64) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 []) (.let2 (.add .w32) (.var 37)
  (.imm 3) (.call 437 [(.var 14)] (.let2 (.add .w64) (.var 0) (.imm 2) (.call 438 [(.var 24)]
  (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 2) (.let2 (.add .w64)
  (.var 42) (.var 0) (.let2 (.add .w64) (.var 5) (.imm 2) (.call 438 [(.var 26)] (.let2 (.add
  .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 2) (.let2 (.add .w64) (.var 4) (.var
  0) (.let2 (.add .w64) (.var 10) (.imm 1) (.let2 .xor (.var 34) (.imm 1) (.call 438 [(.var 0)]
  (.let2 (.add .w64) (.var 2) (.var 0) (.let2 .xor (.var 34) (.imm 1) (.call 438 [(.var 0)] (.let2
  (.add .w64) (.var 2) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 2) (.let2 (.add .w64) (.var 8)
  (.var 0) (.jump 3 [(.var 26), (.var 20), (.var 0)]))))))))))))))))))))))))))))))] (.let2 (.cmp
  .ugt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 [(.var 2)]) (.jump 0 [(.var 1)]))))] (.let2
  (.cmp .ugt .w32) (.var 2) (.var 5) (.jnz (.var 0) (.jump 0 [(.var 3)]) (.jump 0 [(.var
  6)])))))))))))] (.let2 (.cmp .ugt .w32) (.var 0) (.var 25) (.jnz (.var 0) (.jump 0 [(.var 1)])
  (.jump 0 [(.var 26)])))))] (.let2 .and (.var 3) (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2
  (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.lshr .w32) (.var 6) (.imm 1) (.let2
  (.lshr .w32) (.var 4) (.imm 1) (.group [(.jump 1 [(.var 3), (.var 2), (.var 1), (.var 0)])]
  (.let2 (.cmp .ugt .w32) (.var 1) (.var 41) (.jnz (.var 0) (.let2 (.cmp .ugt .w32) (.var 1) (.var
  42) (.jnz (.var 0) (.let1 .id (.var 3) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64)
  (.var 37) (.var 0) (.load 8 (.var 0) (.let1 .id (.var 6) (.let2 (.mul .w64) (.var 0) (.imm 8)
  (.let2 (.add .w64) (.var 41) (.var 0) (.load 8 (.var 0) (.let2 .and (.var 4) (.imm 4294967295)
  (.let1 (.trunc .w32) (.var 0) (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.lshr .w64) (.var 7)
  (.var 0) (.let1 (.trunc .w32) (.var 0) (.let2 .and (.var 5) (.imm 4294967295) (.let1 (.trunc
  .w32) (.var 0) (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.lshr .w64) (.var 8) (.var 0) (.let1
  (.trunc .w32) (.var 0) (.group [(.jump 1 [(.var 3), (.var 2), (.var 1), (.var 0)])] (.let2 .xor
  (.var 3) (.imm 1) (.let2 (.cmp .eq .w32) (.var 9) (.var 0) (.jnz (.var 0) (.let2 .xor (.var 7)
  (.imm 1) (.let2 .xor (.var 3) (.imm 1) (.jump 0 [(.imm 1), (.var 12), (.var 1), (.var 0)])))
  (.group [(.jump 1 [(.var 3), (.var 2), (.var 1), (.var 0)])] (.let2 .xor (.var 2) (.imm 1)
  (.let2 (.cmp .eq .w32) (.var 11) (.var 0) (.jnz (.var 0) (.let2 .xor (.var 9) (.imm 1) (.let2
  .xor (.var 8) (.imm 1) (.jump 0 [(.imm 1), (.var 14), (.var 1), (.var 0)]))) (.group [(.jump 1
  [(.var 3), (.var 2), (.var 1), (.var 0)])] (.let2 .xor (.var 7) (.imm 1) (.let2 (.cmp .eq .w32)
  (.var 10) (.var 0) (.jnz (.var 0) (.let2 .xor (.var 14) (.imm 1) (.let2 .xor (.var 7) (.imm 1)
  (.jump 0 [(.imm 1), (.var 13), (.var 1), (.var 0)]))) (.group [(.jump 1 [(.var 3), (.var 2),
  (.var 1), (.var 0)])] (.let2 .xor (.var 6) (.imm 1) (.let2 (.cmp .eq .w32) (.var 12) (.var 0)
  (.jnz (.var 0) (.let2 .xor (.var 16) (.imm 1) (.let2 .xor (.var 12) (.imm 1) (.jump 0 [(.imm 1),
  (.var 15), (.var 1), (.var 0)]))) (.jump 0 [(.imm 0), (.imm 0), (.imm 0), (.imm
  0)]))))))))))))))))))))))))))))))))))) (.jump 0 [(.imm 0), (.imm 0), (.imm 0), (.imm 0)])))
  (.jump 0 [(.imm 0), (.imm 0), (.imm 0), (.imm 0)])))))) (.jump 0 [(.imm 0), (.imm 0), (.imm 0),
  (.imm 0)]))))))))))))))) (.jump 0 [(.var 11), (.var 10), (.var 9)])))))))))) (.call 437 [(.var
  4)] (.let2 (.add .w64) (.imm 8) (.var 0) (.call 437 [(.var 5)] (.let2 (.add .w64) (.var 1) (.var
  0) (.let2 (.add .w64) (.var 0) (.var 6) (.let2 (.add .w64) (.var 31) (.imm 64) (.load 8 (.var 0)
  (.let1 .id (.var 29) (.let2 (.add .w64) (.var 1) (.var 0) (.group [(.let2 (.add .w64) (.var 35)
  (.imm 120) (.store 4 (.imm 1) (.var 0) (.let2 (.add .w64) (.var 36) (.imm 72) (.store 8 (.imm 0)
  (.var 0) (.let2 (.add .w64) (.var 37) (.imm 124) (.store 4 (.imm 0) (.var 0) (.ret [(.imm
  0)])))))))] (.let2 (.cmp .ugt .w64) (.var 4) (.imm 4294967295) (.jnz (.var 0) (.jump 0 [])
  (.let2 (.add .w64) (.var 36) (.imm 8) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var
  3) (.jnz (.var 0) (.jump 0 []) (.let2 (.add .w64) (.var 39) (.imm 8) (.load 8 (.var 0) (.let2
  (.sub .w64) (.var 0) (.var 6) (.let2 (.cmp .ugt .w64) (.var 11) (.var 0) (.jnz (.var 0) (.jump 0
  []) (.let2 (.add .w64) (.var 43) (.imm 8) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.var
  14) (.call 441 [(.var 0), (.var 24), (.var 23)] (.let2 (.add .w32) (.var 41) (.imm 1) (.group
  [(.let2 (.cmp .ult .w32) (.var 1) (.var 46) (.jnz (.var 0) (.group [(.let2 (.add .w32) (.var 3)
  (.imm 1) (.jump 1 [(.var 0), (.var 1)]))] (.let1 .id (.var 2) (.let2 (.add .w64) (.var 40) (.var
  0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2
  (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.var 9) (.let2 (.mul .w64) (.var 0)
  (.imm 8) (.let2 (.add .w64) (.var 46) (.var 0) (.load 8 (.var 0) (.let2 .and (.var 0) (.imm
  4294967295) (.let1 (.trunc .w32) (.var 0) (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.lshr .w64)
  (.var 3) (.var 0) (.let1 (.trunc .w32) (.var 0) (.group [(.let2 (.shl .w32) (.var 22) (.imm 1)
  (.let2 .or (.var 0) (.imm 1) (.group [(.jump 2 [(.var 0)])] (.let2 (.cmp .ne .w32) (.var 5)
  (.imm 0) (.jnz (.var 0) (.let2 .xor (.var 5) (.imm 1) (.let2 .xor (.var 5) (.imm 1) (.let2 .xor
  (.var 5) (.imm 1) (.call 440 [(.var 27), (.var 2)] (.call 440 [(.var 0), (.var 2)] (.call 440
  [(.var 0), (.var 7)] (.call 442 [(.var 0)] (.call 440 [(.var 0), (.var 6)] (.call 440 [(.var 0),
  (.var 12)] (.call 440 [(.var 0), (.var 10)] (.call 442 [(.var 0)] (.call 440 [(.var 0), (.var
  16)] (.call 440 [(.var 0), (.var 9)] (.call 440 [(.var 0), (.var 15)] (.call 442 [(.var 0)]
  (.call 440 [(.var 0), (.var 20)] (.call 440 [(.var 0), (.var 19)] (.call 440 [(.var 0), (.var
  18)] (.call 442 [(.var 0)] (.jump 0 [(.var 0)])))))))))))))))))))) (.call 440 [(.var 24), (.var
  1)] (.call 440 [(.var 0), (.var 11)] (.call 442 [(.var 0)] (.call 440 [(.var 0), (.var 4)]
  (.call 440 [(.var 0), (.var 11)] (.call 442 [(.var 0)] (.call 440 [(.var 0), (.var 8)] (.let2
  .xor (.var 17) (.imm 1) (.call 440 [(.var 1), (.var 0)] (.let2 .xor (.var 16) (.imm 1) (.call
  440 [(.var 1), (.var 0)] (.call 442 [(.var 0)] (.jump 0 [(.var 0)]))))))))))))))))))] (.let2
  .and (.var 3) (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0)
  (.jnz (.var 0) (.let2 (.lshr .w32) (.var 6) (.imm 1) (.let2 (.lshr .w32) (.var 4) (.imm 1)
  (.group [(.jump 1 [(.var 3), (.var 2), (.var 1), (.var 0)])] (.let2 (.cmp .ugt .w32) (.var 1)
  (.var 66) (.jnz (.var 0) (.let2 (.cmp .ugt .w32) (.var 1) (.var 67) (.jnz (.var 0) (.let1 .id
  (.var 3) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 62) (.var 0) (.load 8
  (.var 0) (.let1 .id (.var 6) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 66)
  (.var 0) (.load 8 (.var 0) (.let2 .and (.var 4) (.imm 4294967295) (.let1 (.trunc .w32) (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.lshr .w64) (.var 7) (.var 0) (.let1 (.trunc .w32)
  (.var 0) (.let2 .and (.var 5) (.imm 4294967295) (.let1 (.trunc .w32) (.var 0) (.let1 (.sext .w32
  .w64) (.imm 32) (.let2 (.lshr .w64) (.var 8) (.var 0) (.let1 (.trunc .w32) (.var 0) (.group
  [(.jump 1 [(.var 3), (.var 2), (.var 1), (.var 0)])] (.let2 .xor (.var 3) (.imm 1) (.let2 (.cmp
  .eq .w32) (.var 9) (.var 0) (.jnz (.var 0) (.let2 .xor (.var 7) (.imm 1) (.let2 .xor (.var 3)
  (.imm 1) (.jump 0 [(.imm 1), (.var 12), (.var 1), (.var 0)]))) (.group [(.jump 1 [(.var 3),
  (.var 2), (.var 1), (.var 0)])] (.let2 .xor (.var 2) (.imm 1) (.let2 (.cmp .eq .w32) (.var 11)
  (.var 0) (.jnz (.var 0) (.let2 .xor (.var 9) (.imm 1) (.let2 .xor (.var 8) (.imm 1) (.jump 0
  [(.imm 1), (.var 14), (.var 1), (.var 0)]))) (.group [(.jump 1 [(.var 3), (.var 2), (.var 1),
  (.var 0)])] (.let2 .xor (.var 7) (.imm 1) (.let2 (.cmp .eq .w32) (.var 10) (.var 0) (.jnz (.var
  0) (.let2 .xor (.var 14) (.imm 1) (.let2 .xor (.var 7) (.imm 1) (.jump 0 [(.imm 1), (.var 13),
  (.var 1), (.var 0)]))) (.group [(.jump 1 [(.var 3), (.var 2), (.var 1), (.var 0)])] (.let2 .xor
  (.var 6) (.imm 1) (.let2 (.cmp .eq .w32) (.var 12) (.var 0) (.jnz (.var 0) (.let2 .xor (.var 16)
  (.imm 1) (.let2 .xor (.var 12) (.imm 1) (.jump 0 [(.imm 1), (.var 15), (.var 1), (.var 0)])))
  (.jump 0 [(.imm 0), (.imm 0), (.imm 0), (.imm 0)]))))))))))))))))))))))))))))))))))) (.jump 0
  [(.imm 0), (.imm 0), (.imm 0), (.imm 0)]))) (.jump 0 [(.imm 0), (.imm 0), (.imm 0), (.imm
  0)])))))) (.jump 0 [(.imm 0), (.imm 0), (.imm 0), (.imm 0)]))))))))))))))) (.jump 0 [(.var
  8)])))))))))) (.call 440 [(.var 1), (.var 50)] (.call 442 [(.var 0)] (.let2 (.add .w64) (.var
  53) (.imm 72) (.store 8 (.var 8) (.var 0) (.let1 (.trunc .w32) (.var 23) (.let2 (.add .w64)
  (.var 55) (.imm 124) (.store 4 (.var 1) (.var 0) (.ret [(.imm 1)]))))))))))] (.jump 0 [(.var 0),
  (.var 1)]))))))))))))))))))))))))))))))] (.jump 0 [(.var 5), (.imm 1), (.var 1), (.var
  0)])))))))))))))))))))))))))))

theorem ok_443 : UTblOkAt kbRawMod kbSigs 0 443 (.leaf uf_443) :=
  utbl_leaf_of_bb_src (localIdx := 7) mem_of_Tseitin rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_slice_ok` (id 444, `Src.OpsCore[0]`). -/
@[expose] def uf_444 : UFlat :=
  (.let2 (.add .w64) (.var 2) (.imm 112) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64)
  (.var 5) (.imm 116) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.cmp .ugt .w64) (.var 3) (.var
  0) (.jnz (.var 0) (.ret [(.imm 0)]) (.group [(.group [(.ret [(.var 0)])] (.let1 .id (.var 8)
  (.let2 (.cmp .ule .w64) (.var 0) (.var 5) (.jnz (.var 0) (.let1 .id (.var 9) (.let1 .id (.var
  11) (.let2 (.sub .w64) (.var 8) (.var 0) (.let2 (.cmp .ule .w64) (.var 2) (.var 0) (.jnz (.var
  0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)])))))) (.jump 0 [(.imm 0)])))))] (.let2 (.cmp .ugt
  .w32) (.var 7) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 10) (.imm 56) (.load 8 (.var 0)
  (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.jump 0 [])))))
  (.jump 0 []))))))))))))

theorem ok_444 : UTblOkAt kbRawMod kbSigs 0 444 (.leaf uf_444) :=
  utbl_leaf_of_bb_src (localIdx := 0) mem_of_OpsCore rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_blast_bin_bitwise` (id 448, `Src.OpsCore[4]`). -/
@[expose] def uf_448 : UFlat :=
  (.group [(.group [(.let2 (.add .w64) (.var 4) (.imm 120) (.store 4 (.imm 1) (.var 0) (.ret
  [(.imm 4294967295)])))] (.let2 (.add .w64) (.var 4) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp
  .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.call 444 [(.var 7), (.var 6), (.var
  4)] (.jnz (.var 0) (.call 444 [(.var 8), (.var 6), (.var 5)] (.jnz (.var 0) (.call 435 [(.var
  9), (.var 6)] (.let2 (.add .w64) (.var 10) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 4294967295)]) (.let2 (.add .w64) (.var 13) (.imm
  56) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 13) (.jnz (.var 0) (.let2
  (.add .w32) (.var 16) (.var 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 5) (.var 0) (.load 4 (.var 0) (.let2 (.add .w32) (.var 20) (.var 6) (.let1 .id
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 10) (.var 0) (.load 4
  (.var 0) (.group [(.let2 (.add .w64) (.var 28) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne
  .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 4294967295)]) (.let2 (.add .w32) (.var 21)
  (.var 15) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 19)
  (.var 0) (.store 4 (.var 7) (.var 0) (.let2 (.add .w32) (.var 19) (.imm 1) (.jump 1 [(.var
  0)])))))))))))] (.let2 (.cmp .eq .w32) (.var 23) (.imm 3) (.jnz (.var 0) (.call 427 [(.var 28),
  (.var 6), (.var 1)] (.jump 0 [(.var 0)])) (.group [(.jump 1 [(.var 0)])] (.let2 (.cmp .eq .w32)
  (.var 24) (.imm 4) (.jnz (.var 0) (.call 429 [(.var 29), (.var 7), (.var 2)] (.jump 0 [(.var
  0)])) (.call 430 [(.var 29), (.var 7), (.var 2)] (.jump 0 [(.var 0)])))))))))))))))))) (.ret
  [(.var 7)])))] (.jump 0 [(.imm 0)]))))))))) (.jump 0 []))) (.jump 0 []))))))))] (.let2 (.cmp .ne
  .w32) (.var 0) (.imm 3) (.jnz (.var 0) (.let2 (.cmp .ne .w32) (.var 1) (.imm 4) (.jnz (.var 0)
  (.let2 (.cmp .ne .w32) (.var 2) (.imm 5) (.jnz (.var 0) (.let2 (.add .w64) (.var 7) (.imm 120)
  (.store 4 (.imm 1) (.var 0) (.ret [(.imm 4294967295)]))) (.jump 0 []))) (.jump 0 []))) (.jump 0
  []))))

theorem ok_448 : UTblOkAt kbRawMod kbSigs 0 448 (.leaf uf_448) :=
  utbl_leaf_of_bb_src (localIdx := 4) mem_of_OpsCore rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_blast_xor` (id 451, `Src.OpsCore[7]`). -/
@[expose] def uf_451 : UFlat :=
  (.call 448 [(.var 3), (.var 2), (.var 1), (.var 0), (.imm 5)] (.ret [(.var 0)]))

theorem ok_451 : UTblOkAt kbRawMod kbSigs 0 451 (.leaf uf_451) :=
  utbl_leaf_of_bb_src (localIdx := 7) mem_of_OpsCore rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_blast_eq` (id 454, `Src.OpsCore[10]`). -/
@[expose] def uf_454 : UFlat :=
  (.group [(.let2 (.add .w64) (.var 3) (.imm 120) (.store 4 (.imm 1) (.var 0) (.ret [(.imm 0)])))]
  (.let2 (.add .w64) (.var 3) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm
  0) (.jnz (.var 0) (.jump 0 []) (.call 444 [(.var 6), (.var 5), (.var 3)] (.jnz (.var 0) (.call
  444 [(.var 7), (.var 5), (.var 4)] (.jnz (.var 0) (.let2 (.add .w64) (.var 8) (.imm 56) (.load 8
  (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 9) (.jnz (.var 0) (.let2 (.add .w32)
  (.var 12) (.var 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 6) (.var 0) (.load 4 (.var 0) (.let2 (.add .w32) (.var 16) (.var 6) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 11) (.var 0) (.load 4 (.var 0)
  (.call 431 [(.var 23), (.var 5), (.var 0)] (.let2 (.add .w64) (.var 24) (.imm 120) (.load 4
  (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 427
  [(.var 27), (.var 16), (.var 3)] (.let2 (.add .w64) (.var 28) (.imm 120) (.load 4 (.var 0)
  (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w32)
  (.var 19) (.imm 1) (.jump 0 [(.var 4), (.var 0)])))))))))))))))))))))) (.ret [(.var 2)])))]
  (.jump 0 [(.imm 1), (.imm 0)])))) (.jump 0 []))) (.jump 0 []))))))))

theorem ok_454 : UTblOkAt kbRawMod kbSigs 0 454 (.leaf uf_454) :=
  utbl_leaf_of_bb_src (localIdx := 10) mem_of_OpsCore rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_copy_lits` (id 457, `Src.OpsShiftMul[0]`). -/
@[expose] def uf_457 : UFlat :=
  (.let2 (.add .w64) (.var 3) (.imm 56) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var
  0) (.var 3) (.jnz (.var 0) (.let2 (.add .w32) (.var 6) (.var 1) (.let1 .id (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 5) (.var 0) (.let2 (.add .w32) (.var 9) (.var
  5) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0)
  (.load 4 (.var 0) (.store 4 (.var 0) (.var 5) (.let2 (.add .w32) (.var 10) (.imm 1) (.jump 0
  [(.var 0)])))))))))))) (.ret [])))] (.jump 0 [(.imm 0)]))))

theorem ok_457 : UTblOkAt kbRawMod kbSigs 0 457 (.leaf uf_457) :=
  utbl_leaf_of_bb_src (localIdx := 0) mem_of_OpsShiftMul rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_blast_shift_var` (id 463, `Src.OpsShiftMul[6]`). -/
@[expose] def uf_463 : UFlat :=
  (.group [(.group [(.let2 (.add .w64) (.var 5) (.imm 120) (.store 4 (.imm 1) (.var 0) (.ret
  [(.imm 4294967295)])))] (.let2 (.add .w64) (.var 5) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp
  .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.call 444 [(.var 8), (.var 7), (.var
  6)] (.jnz (.var 0) (.call 444 [(.var 9), (.var 6), (.var 5)] (.jnz (.var 0) (.call 435 [(.var
  10), (.var 8)] (.let2 (.add .w64) (.var 11) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 4294967295)]) (.let2 (.cmp .eq .w32) (.var 12)
  (.imm 0) (.jnz (.var 0) (.ret [(.var 4)]) (.call 457 [(.var 15), (.var 4), (.var 14), (.var 13)]
  (.let2 (.cmp .eq .w32) (.var 11) (.imm 0) (.jnz (.var 0) (.ret [(.var 5)]) (.let2 (.add .w64)
  (.var 16) (.imm 56) (.load 8 (.var 0) (.group [(.group [(.ret [(.var 9)])] (.let2 (.cmp .ult
  .w32) (.var 0) (.var 15) (.jnz (.var 0) (.group [(.group [(.group [(.jump 3 [(.var 1)])] (.let2
  (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.group [(.let2 (.cmp .ult .w32) (.var
  0) (.var 23) (.jnz (.var 0) (.let2 (.add .w32) (.var 15) (.var 1) (.let1 .id (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 11) (.var 0) (.let2 (.add .w32) (.var 19)
  (.var 5) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 15)
  (.var 0) (.load 4 (.var 0) (.call 432 [(.var 35), (.var 13), (.var 11), (.var 0)] (.store 4
  (.var 0) (.var 6) (.let2 (.add .w64) (.var 36) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne
  .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 4294967295)]) (.let2 (.add .w32) (.var 14)
  (.imm 1) (.jump 0 [(.var 0)]))))))))))))))))) (.jump 2 [])))] (.jump 0 [(.imm 0)]))] (.let2
  (.cmp .eq .w32) (.var 18) (.imm 21) (.jnz (.var 0) (.let2 (.sub .w32) (.var 22) (.imm 1) (.let2
  (.add .w32) (.var 14) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 10) (.var 0) (.load 4 (.var 0) (.jump 0 [(.var 0)]))))))) (.jump 0 [(.imm
  0)])))) (.jump 0 []))))] (.let2 (.cmp .ult .w32) (.var 1) (.var 18) (.jnz (.var 0) (.let2 (.cmp
  .ne .w32) (.var 1) (.imm 1) (.jnz (.var 0) (.let2 (.add .w32) (.var 21) (.var 3) (.let1 .id
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.load 4
  (.var 0) (.call 429 [(.var 29), (.var 7), (.var 0)] (.let2 (.add .w64) (.var 30) (.imm 120)
  (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm
  4294967295)]) (.let2 (.add .w32) (.var 12) (.imm 1) (.jump 1 [(.var 0), (.var 4)]))))))))))))
  (.jump 0 []))) (.jump 0 []))))] (.jump 0 [(.var 1), (.imm 0)])) (.jump 0 [(.var 1)]))))] (.let2
  (.cmp .ugt .w32) (.var 16) (.imm 1) (.jnz (.var 0) (.call 433 [(.var 19)] (.call 435 [(.var 20),
  (.var 18)] (.let2 (.add .w64) (.var 21) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.call 434 [(.var 24), (.var 4)] (.ret [(.imm 4294967295)]))
  (.group [(.group [(.call 434 [(.var 25), (.var 5)] (.jump 2 [(.var 0)]))] (.let2 (.cmp .ult
  .w32) (.var 0) (.var 21) (.jnz (.var 0) (.let2 (.cmp .ult .w32) (.var 1) (.imm 32) (.jnz (.var
  0) (.let1 .id (.var 2) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let1 .id (.var 27) (.let2 (.cmp
  .ult .w64) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.var 6) (.let2 (.shl .w64) (.imm 1)
  (.var 0) (.let1 (.trunc .w32) (.var 0) (.let2 (.add .w32) (.var 31) (.var 9) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0) (.load 4 (.var 0)
  (.group [(.let2 (.add .w32) (.var 14) (.imm 1) (.jump 2 [(.var 0)]))] (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 39) (.jnz (.var
  0) (.group [(.let2 (.add .w32) (.var 22) (.var 2) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.let2 (.add .w32) (.var 36) (.var 6) (.let1
  .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.load 4
  (.var 0) (.call 432 [(.var 52), (.var 13), (.var 9), (.var 0)] (.store 4 (.var 0) (.var 6)
  (.let2 (.add .w64) (.var 53) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm
  0) (.jnz (.var 0) (.call 434 [(.var 56), (.var 36)] (.ret [(.imm 4294967295)])) (.let2 (.add
  .w32) (.var 15) (.imm 1) (.jump 1 [(.var 0)])))))))))))))))))] (.let2 (.cmp .eq .w32) (.var 37)
  (.imm 19) (.jnz (.var 0) (.group [(.jump 1 [(.var 0)])] (.let2 (.cmp .uge .w32) (.var 2) (.var
  9) (.jnz (.var 0) (.let2 (.sub .w32) (.var 3) (.var 10) (.let2 (.add .w32) (.var 34) (.var 0)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0)
  (.load 4 (.var 0) (.jump 0 [(.var 0)]))))))) (.jump 0 [(.imm 0)])))) (.group [(.jump 1 [(.var
  0)])] (.let2 (.cmp .eq .w32) (.var 38) (.imm 20) (.jnz (.var 0) (.group [(.jump 1 [(.var 0)])]
  (.let2 (.sub .w32) (.var 42) (.var 10) (.let2 (.cmp .ult .w32) (.var 4) (.var 0) (.jnz (.var 0)
  (.let2 (.add .w32) (.var 5) (.var 12) (.let2 (.add .w32) (.var 36) (.var 0) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.load 4 (.var 0)
  (.jump 0 [(.var 0)]))))))) (.jump 0 [(.imm 0)]))))) (.group [(.jump 1 [(.var 0)])] (.let2 (.sub
  .w32) (.var 42) (.var 10) (.let2 (.cmp .ult .w32) (.var 4) (.var 0) (.jnz (.var 0) (.let2 (.add
  .w32) (.var 5) (.var 12) (.let2 (.add .w32) (.var 36) (.var 0) (.let1 .id (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.load 4 (.var 0) (.jump 0 [(.var
  0)]))))))) (.let2 (.sub .w32) (.var 44) (.imm 1) (.let2 (.add .w32) (.var 36) (.var 0) (.let1
  .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.load 4
  (.var 0) (.jump 0 [(.var 0)]))))))))))))))))) (.call 457 [(.var 42), (.var 31), (.var 21), (.var
  40)] (.jump 1 []))))] (.jump 0 [(.imm 0)])) (.jump 0 [])))))))))))) (.jump 0 [])))))) (.jump 0
  []))) (.jump 0 []))))] (.jump 0 [(.imm 0)])))))))) (.jump 0 [(.imm 0)])))))))))))))))) (.jump 0
  []))) (.jump 0 []))))))))] (.let2 (.cmp .ne .w32) (.var 0) (.imm 19) (.jnz (.var 0) (.let2 (.cmp
  .ne .w32) (.var 1) (.imm 20) (.jnz (.var 0) (.let2 (.cmp .ne .w32) (.var 2) (.imm 21) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 8) (.imm 120) (.store 4 (.imm 1) (.var 0) (.ret [(.imm
  4294967295)]))) (.jump 0 []))) (.jump 0 []))) (.jump 0 []))))

theorem ok_463 : UTblOkAt kbRawMod kbSigs 0 463 (.leaf uf_463) :=
  utbl_leaf_of_bb_src (localIdx := 6) mem_of_OpsShiftMul rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_blast_shl` (id 464, `Src.OpsShiftMul[7]`). -/
@[expose] def uf_464 : UFlat :=
  (.call 463 [(.var 4), (.var 3), (.var 2), (.var 1), (.var 0), (.imm 19)] (.ret [(.var 0)]))

theorem ok_464 : UTblOkAt kbRawMod kbSigs 0 464 (.leaf uf_464) :=
  utbl_leaf_of_bb_src (localIdx := 7) mem_of_OpsShiftMul rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_eval_ops_core` (id 478, `Src.Driver[0]`). -/
@[expose] def uf_478 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 80) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.imm 8) (.var 0) (.let2
  (.add .w64) (.var 7) (.imm 88) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 3)
  (.var 0) (.let1 .id (.var 10) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 2)
  (.var 0) (.let2 (.add .w64) (.var 14) (.imm 16) (.load 8 (.var 0) (.call 421 [(.var 0), (.var
  2)] (.let2 (.add .w64) (.var 17) (.imm 16) (.load 8 (.var 0) (.let2 (.add .w64) (.var 5) (.imm
  1) (.call 421 [(.var 1), (.var 0)] (.let2 (.add .w64) (.var 21) (.imm 16) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 9) (.imm 2) (.call 421 [(.var 1), (.var 0)] (.let2 (.add .w64) (.var
  25) (.imm 16) (.load 8 (.var 0) (.let2 (.add .w64) (.var 13) (.imm 3) (.call 421 [(.var 1),
  (.var 0)] (.let2 (.add .w64) (.var 29) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .eq .w32) (.var
  14) (.imm 0) (.jnz (.var 0) (.call 435 [(.var 32), (.var 11)] (.let2 (.add .w64) (.var 33) (.imm
  120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let2 (.add .w64) (.var 36) (.imm 56) (.load 8 (.var 0) (.let2 (.add .w64) (.var 38) (.imm 40)
  (.load 8 (.var 0) (.let1 .id (.var 15) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 2) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 24) (.jnz
  (.var 0) (.let2 (.add .w32) (.var 13) (.var 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 11) (.var 0) (.let2 (.add .w32) (.var 6) (.var 5) (.let2 (.shl
  .w32) (.var 0) (.imm 1) (.store 4 (.var 0) (.var 2) (.let2 (.add .w32) (.var 7) (.imm 1) (.jump
  0 [(.var 0)]))))))))) (.let1 .id (.var 45) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 17) (.var 0) (.store 4 (.var 16) (.var 0) (.ret [(.imm 1)])))))))] (.jump 0 [(.imm
  0)]))))))))))))))) (.let2 (.cmp .eq .w32) (.var 15) (.imm 1) (.jnz (.var 0) (.call 435 [(.var
  33), (.var 12)] (.let2 (.add .w64) (.var 34) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 37) (.imm 56) (.load
  8 (.var 0) (.let2 (.add .w64) (.var 39) (.imm 80) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.imm 8)
  (.var 0) (.let1 .id (.var 20) (.let2 (.add .w64) (.var 1) (.var 0) (.group [(.let2 (.cmp .ult
  .w32) (.var 0) (.var 28) (.jnz (.var 0) (.group [(.let2 (.add .w32) (.var 17) (.var 2) (.let1
  .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.let2
  .and (.var 6) (.imm 31) (.let2 (.lshr .w32) (.var 5) (.var 0) (.let2 .and (.var 0) (.imm 1)
  (.store 4 (.var 0) (.var 3) (.let2 (.add .w32) (.var 9) (.imm 1) (.jump 1 [(.var 8), (.var
  0)]))))))))))] (.let2 .and (.var 1) (.imm 31) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 52) (.imm 16) (.load 8 (.var 0) (.let2 (.lshr .w32) (.var 5)
  (.imm 5) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 9) (.var 0) (.call 421 [(.var 3), (.var
  0)] (.jump 0 [(.var 0)]))))))) (.jump 0 [(.var 4)]))))) (.let1 .id (.var 49) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0) (.store 4 (.var 19) (.var 0) (.ret
  [(.imm 1)])))))))] (.jump 0 [(.imm 0), (.imm 0)]))))))))))))))))) (.let2 (.cmp .eq .w32) (.var
  16) (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 34) (.imm 16) (.load 8 (.var 0) (.let1 .id
  (.var 7) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 27) (.var 0) (.let2 (.add
  .w64) (.var 0) (.imm 1) (.call 421 [(.var 4), (.var 0)] (.let1 .id (.var 12) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0) (.load 4 (.var 0) (.call 445 [(.var 45),
  (.var 0), (.var 4), (.var 20), (.var 24)] (.let2 (.add .w64) (.var 46) (.imm 120) (.load 4 (.var
  0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var
  48) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0) (.store 4 (.var
  6) (.var 0) (.ret [(.imm 1)]))))))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 17) (.imm 3)
  (.jnz (.var 0) (.let1 .id (.var 10) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 6) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 10) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 10) (.var 0) (.load 4 (.var 0) (.call 449 [(.var 43), (.var 4), (.var
  0), (.var 22)] (.let2 (.add .w64) (.var 44) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 46) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm
  1)])))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 18) (.imm 4) (.jnz (.var 0) (.let1 .id (.var
  11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 7) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 11) (.var 0)
  (.load 4 (.var 0) (.call 450 [(.var 44), (.var 4), (.var 0), (.var 23)] (.let2 (.add .w64) (.var
  45) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret
  [(.imm 0)]) (.let1 .id (.var 47) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  19) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm 1)])))))))))))))))))) (.let2 (.cmp .eq
  .w32) (.var 19) (.imm 5) (.jnz (.var 0) (.let1 .id (.var 12) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 8) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 12) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0) (.load 4 (.var 0) (.call 451
  [(.var 45), (.var 4), (.var 0), (.var 24)] (.let2 (.add .w64) (.var 46) (.imm 120) (.load 4
  (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id
  (.var 48) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0) (.store 4
  (.var 6) (.var 0) (.ret [(.imm 1)])))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 20) (.imm 6)
  (.jnz (.var 0) (.let1 .id (.var 13) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 9) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 13) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 13) (.var 0) (.load 4 (.var 0) (.call 453 [(.var 46), (.var 4), (.var
  0), (.var 25)] (.let2 (.add .w64) (.var 47) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 49) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm
  1)])))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 21) (.imm 10) (.jnz (.var 0) (.let1 .id (.var
  14) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 10) (.var 0) (.load 4 (.var 0)
  (.call 447 [(.var 43), (.var 0), (.var 22)] (.let2 (.add .w64) (.var 44) (.imm 120) (.load 4
  (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id
  (.var 46) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0) (.store 4
  (.var 6) (.var 0) (.ret [(.imm 1)])))))))))))))) (.let2 (.cmp .eq .w32) (.var 22) (.imm 17)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 40) (.imm 16) (.load 8 (.var 0) (.let1 .id (.var 17)
  (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 33) (.var 0) (.let2 (.add .w64)
  (.var 0) (.imm 1) (.call 421 [(.var 4), (.var 0)] (.let2 (.add .w64) (.var 47) (.imm 16) (.load
  8 (.var 0) (.let1 .id (.var 20) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var
  40) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.call 421 [(.var 4), (.var 0)] (.let1 .id
  (.var 29) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 25) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 29) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 29)
  (.var 0) (.load 4 (.var 0) (.call 446 [(.var 62), (.var 4), (.var 15), (.var 0), (.var 8)]
  (.let2 (.add .w64) (.var 63) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm
  0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 65) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 37) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm
  1)])))))))))))))))))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 23) (.imm 22) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 41) (.imm 16) (.load 8 (.var 0) (.let1 .id (.var 18) (.let2 (.mul .w64)
  (.var 0) (.imm 5) (.let2 (.add .w64) (.var 34) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1)
  (.call 421 [(.var 4), (.var 0)] (.let1 .id (.var 23) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 19) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 23) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.load 4 (.var 0) (.call 454 [(.var 56), (.var
  4), (.var 0), (.var 8)] (.let2 (.add .w64) (.var 57) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp
  .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 59) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.store 4 (.var 6) (.var 0) (.ret
  [(.imm 1)]))))))))))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 24) (.imm 23) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 42) (.imm 16) (.load 8 (.var 0) (.let1 .id (.var 19) (.let2 (.mul .w64)
  (.var 0) (.imm 5) (.let2 (.add .w64) (.var 35) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1)
  (.call 421 [(.var 4), (.var 0)] (.let1 .id (.var 24) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 20) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 24) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0) (.load 4 (.var 0) (.call 455 [(.var 57), (.var
  4), (.var 0), (.var 8)] (.let2 (.add .w64) (.var 58) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp
  .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 60) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.store 4 (.var 6) (.var 0) (.ret
  [(.imm 1)]))))))))))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 25) (.imm 24) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 43) (.imm 16) (.load 8 (.var 0) (.let1 .id (.var 20) (.let2 (.mul .w64)
  (.var 0) (.imm 5) (.let2 (.add .w64) (.var 36) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1)
  (.call 421 [(.var 4), (.var 0)] (.let1 .id (.var 25) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 21) (.var 0) (.load 4 (.var 0) (.call 456 [(.var 54), (.var 0), (.var 4),
  (.var 25)] (.let2 (.add .w64) (.var 55) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 57) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 29) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm
  1)]))))))))))))))))))))) (.ret [(.imm 0)])))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem ok_478 : UTblOkAt kbRawMod kbSigs 0 478 (.leaf uf_478) :=
  utbl_leaf_of_bb_src (localIdx := 0) mem_of_Driver rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_eval_ops_shift_mul` (id 479, `Src.Driver[1]`). -/
@[expose] def uf_479 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 80) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.imm 8) (.var 0) (.let2
  (.add .w64) (.var 7) (.imm 88) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 3)
  (.var 0) (.let1 .id (.var 10) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 2)
  (.var 0) (.let2 (.add .w64) (.var 14) (.imm 16) (.load 8 (.var 0) (.call 421 [(.var 0), (.var
  2)] (.let2 (.add .w64) (.var 17) (.imm 16) (.load 8 (.var 0) (.let2 (.add .w64) (.var 5) (.imm
  1) (.call 421 [(.var 1), (.var 0)] (.let2 (.add .w64) (.var 21) (.imm 16) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 9) (.imm 2) (.call 421 [(.var 1), (.var 0)] (.let2 (.add .w64) (.var
  25) (.imm 16) (.load 8 (.var 0) (.let2 (.add .w64) (.var 13) (.imm 3) (.call 421 [(.var 1),
  (.var 0)] (.let2 (.add .w64) (.var 29) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .eq .w32) (.var
  14) (.imm 11) (.jnz (.var 0) (.let1 .id (.var 7) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 3) (.var 0) (.load 4 (.var 0) (.call 459 [(.var 36), (.var 0), (.var 15),
  (.var 7)] (.let2 (.add .w64) (.var 37) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var
  0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 39) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 11) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm
  1)])))))))))))))) (.let2 (.cmp .eq .w32) (.var 15) (.imm 12) (.jnz (.var 0) (.let1 .id (.var 8)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 4) (.var 0) (.load 4 (.var 0)
  (.call 460 [(.var 37), (.var 0), (.var 16), (.var 8)] (.let2 (.add .w64) (.var 38) (.imm 120)
  (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let1 .id (.var 40) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0)
  (.store 4 (.var 6) (.var 0) (.ret [(.imm 1)])))))))))))))) (.let2 (.cmp .eq .w32) (.var 16)
  (.imm 13) (.jnz (.var 0) (.let1 .id (.var 9) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 5) (.var 0) (.load 4 (.var 0) (.call 461 [(.var 38), (.var 0), (.var 17), (.var 9)]
  (.let2 (.add .w64) (.var 39) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm
  0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 41) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 13) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm 1)]))))))))))))))
  (.let2 (.cmp .eq .w32) (.var 17) (.imm 14) (.jnz (.var 0) (.let1 .id (.var 10) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0) (.load 4 (.var 0) (.call 462 [(.var
  39), (.var 0), (.var 18)] (.let2 (.add .w64) (.var 40) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp
  .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 42) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0) (.store 4 (.var 6) (.var 0) (.ret
  [(.imm 1)])))))))))))))) (.let2 (.cmp .eq .w32) (.var 18) (.imm 15) (.jnz (.var 0) (.let1 .id
  (.var 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 7) (.var 0) (.load 4
  (.var 0) (.call 468 [(.var 40), (.var 0), (.var 19)] (.let2 (.add .w64) (.var 41) (.imm 120)
  (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let1 .id (.var 43) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0)
  (.store 4 (.var 6) (.var 0) (.ret [(.imm 1)])))))))))))))) (.let2 (.cmp .eq .w32) (.var 19)
  (.imm 18) (.jnz (.var 0) (.let2 (.add .w64) (.var 37) (.imm 16) (.load 8 (.var 0) (.let1 .id
  (.var 14) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 30) (.var 0) (.let2
  (.add .w64) (.var 0) (.imm 1) (.call 421 [(.var 4), (.var 0)] (.let1 .id (.var 19) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.load 4 (.var 0) (.call 458
  [(.var 48), (.var 0), (.var 4), (.var 19)] (.let2 (.add .w64) (.var 49) (.imm 120) (.load 4
  (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id
  (.var 51) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.store 4
  (.var 6) (.var 0) (.ret [(.imm 1)]))))))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 20) (.imm
  19) (.jnz (.var 0) (.let2 (.add .w64) (.var 38) (.imm 16) (.load 8 (.var 0) (.let1 .id (.var 11)
  (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 31) (.var 0) (.let2 (.add .w64)
  (.var 0) (.imm 1) (.call 421 [(.var 4), (.var 0)] (.let1 .id (.var 20) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 16) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 20) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0) (.load 4 (.var 0) (.call 464
  [(.var 53), (.var 4), (.var 32), (.var 0), (.var 8)] (.let2 (.add .w64) (.var 54) (.imm 120)
  (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let1 .id (.var 56) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0)
  (.store 4 (.var 6) (.var 0) (.ret [(.imm 1)]))))))))))))))))))))))))) (.let2 (.cmp .eq .w32)
  (.var 21) (.imm 20) (.jnz (.var 0) (.let2 (.add .w64) (.var 39) (.imm 16) (.load 8 (.var 0)
  (.let1 .id (.var 12) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 32) (.var 0)
  (.let2 (.add .w64) (.var 0) (.imm 1) (.call 421 [(.var 4), (.var 0)] (.let1 .id (.var 21) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0) (.load 4 (.var 0) (.let1 .id
  (.var 21) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0) (.load 4
  (.var 0) (.call 465 [(.var 54), (.var 4), (.var 33), (.var 0), (.var 8)] (.let2 (.add .w64)
  (.var 55) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.let1 .id (.var 57) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 29) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm 1)]))))))))))))))))))))))))) (.let2
  (.cmp .eq .w32) (.var 22) (.imm 21) (.jnz (.var 0) (.let2 (.add .w64) (.var 40) (.imm 16) (.load
  8 (.var 0) (.let1 .id (.var 13) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var
  33) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.call 421 [(.var 4), (.var 0)] (.let1 .id
  (.var 22) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 22) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 22)
  (.var 0) (.load 4 (.var 0) (.call 466 [(.var 55), (.var 4), (.var 34), (.var 0), (.var 8)]
  (.let2 (.add .w64) (.var 56) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm
  0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 58) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 30) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm
  1)]))))))))))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 23) (.imm 7) (.jnz (.var 0) (.let1 .id
  (.var 16) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 16) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 16)
  (.var 0) (.load 4 (.var 0) (.call 467 [(.var 49), (.var 4), (.var 0), (.var 28)] (.let2 (.add
  .w64) (.var 50) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 52) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 24) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm 1)]))))))))))))))))))
  (.ret [(.imm 0)])))))))))))))))))))))))))))))))))))))))))))))))))))

theorem ok_479 : UTblOkAt kbRawMod kbSigs 0 479 (.leaf uf_479) :=
  utbl_leaf_of_bb_src (localIdx := 1) mem_of_Driver rfl rfl (by t_kernel_rfl)
end

end LeanQbe.T.Examples.Bitblast.NvCdcl
