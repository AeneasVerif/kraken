/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.NvCdcl.Sigs
import LeanQbe.T.FlatLemmas

/-!
# Bitblast+Kissat `UTbl` Leaf Certification Partition `B2`

Certifies 4 pre-compiled `UFlat` leaves via `t_kernel_rfl` (`<= std3`,
`0` `Kissat.Proof.*` / `Bitblast.Proofs.*` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Bitblast.Src.Full

public section
/-- `UFlat` for `bv_eval_node` (id 481, `Src.Driver[3]`). -/
@[expose] def uf_481 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 80) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.imm 8) (.var 0) (.let2
  (.add .w64) (.var 7) (.imm 88) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 3)
  (.var 0) (.let1 .id (.var 10) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 2)
  (.var 0) (.let2 (.add .w64) (.var 14) (.imm 16) (.load 8 (.var 0) (.call 421 [(.var 0), (.var
  2)] (.let2 (.add .w64) (.var 17) (.imm 16) (.load 8 (.var 0) (.let2 (.add .w64) (.var 5) (.imm
  2) (.call 421 [(.var 1), (.var 0)] (.let2 (.add .w64) (.var 21) (.imm 16) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 9) (.imm 3) (.call 421 [(.var 1), (.var 0)] (.let2 (.add .w64) (.var
  25) (.imm 16) (.load 8 (.var 0) (.let2 (.add .w64) (.var 13) (.imm 4) (.call 421 [(.var 1),
  (.var 0)] (.let2 (.add .w64) (.var 29) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .eq .w32) (.var
  14) (.imm 25) (.jnz (.var 0) (.let1 .id (.var 31) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 3) (.var 0) (.let2 .and (.var 14) (.imm 1) (.store 4 (.var 0) (.var 1) (.ret
  [(.imm 1)])))))) (.let2 (.cmp .eq .w32) (.var 15) (.imm 26) (.jnz (.var 0) (.let1 .id (.var 32)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 4) (.var 0) (.let1 .id (.var 15)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 7) (.var 0) (.load 4 (.var 0)
  (.call 428 [(.var 0)] (.store 4 (.var 0) (.var 5) (.ret [(.imm 1)])))))))))) (.let2 (.cmp .eq
  .w32) (.var 16) (.imm 27) (.jnz (.var 0) (.let1 .id (.var 13) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 5) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 13) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.load 4 (.var 0) (.call 427 [(.var
  42), (.var 4), (.var 0)] (.let2 (.add .w64) (.var 43) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp
  .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 45) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0) (.store 4 (.var 6) (.var 0) (.ret
  [(.imm 1)])))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 17) (.imm 28) (.jnz (.var 0) (.let1
  .id (.var 14) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 14) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 10)
  (.var 0) (.load 4 (.var 0) (.call 430 [(.var 43), (.var 4), (.var 0)] (.let2 (.add .w64) (.var
  44) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret
  [(.imm 0)]) (.let1 .id (.var 46) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  18) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm 1)])))))))))))))))))) (.let2 (.cmp .eq
  .w32) (.var 18) (.imm 29) (.jnz (.var 0) (.let1 .id (.var 15) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 7) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 15) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 11) (.var 0) (.load 4 (.var 0) (.call 431
  [(.var 44), (.var 4), (.var 0)] (.let2 (.add .w64) (.var 45) (.imm 120) (.load 4 (.var 0) (.let2
  (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 47) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0) (.store 4 (.var 6) (.var 0)
  (.ret [(.imm 1)])))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 19) (.imm 30) (.jnz (.var 0)
  (.let1 .id (.var 16) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 8) (.var 0)
  (.load 4 (.var 0) (.let1 .id (.var 16) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 12) (.var 0) (.load 4 (.var 0) (.call 429 [(.var 45), (.var 4), (.var 0)] (.let2 (.add
  .w64) (.var 46) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 48) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 20) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm 1)]))))))))))))))))))
  (.let2 (.cmp .eq .w32) (.var 20) (.imm 31) (.jnz (.var 0) (.let1 .id (.var 17) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.load 4 (.var 0) (.let1 .id (.var
  17) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 13) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 17) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0)
  (.load 4 (.var 0) (.call 432 [(.var 50), (.var 8), (.var 4), (.var 0)] (.let2 (.add .w64) (.var
  51) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret
  [(.imm 0)]) (.let1 .id (.var 53) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  25) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm 1)])))))))))))))))))))))) (.group [(.call
  478 [(.var 38), (.var 37)] (.ret [(.var 0)]))] (.let2 (.cmp .ule .w32) (.var 21) (.imm 6) (.jnz
  (.var 0) (.jump 0 []) (.let2 (.cmp .eq .w32) (.var 22) (.imm 10) (.jnz (.var 0) (.jump 0 [])
  (.let2 (.cmp .eq .w32) (.var 23) (.imm 17) (.jnz (.var 0) (.jump 0 []) (.let2 (.cmp .eq .w32)
  (.var 24) (.imm 22) (.jnz (.var 0) (.jump 0 []) (.let2 (.cmp .eq .w32) (.var 25) (.imm 23) (.jnz
  (.var 0) (.jump 0 []) (.let2 (.cmp .eq .w32) (.var 26) (.imm 24) (.jnz (.var 0) (.jump 0 [])
  (.group [(.call 480 [(.var 44), (.var 43)] (.ret [(.var 0)]))] (.let2 (.cmp .eq .w32) (.var 27)
  (.imm 8) (.jnz (.var 0) (.jump 0 []) (.let2 (.cmp .eq .w32) (.var 28) (.imm 9) (.jnz (.var 0)
  (.jump 0 []) (.let2 (.cmp .eq .w32) (.var 29) (.imm 16) (.jnz (.var 0) (.jump 0 []) (.call 479
  [(.var 47), (.var 46)] (.ret [(.var
  0)]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem ok_481 : UTblOkAt kbRawMod kbSigs 0 481 (.leaf uf_481) :=
  utbl_leaf_of_bb_src (localIdx := 3) mem_of_Driver rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_eval_program` (id 482, `Src.Driver[4]`). -/
@[expose] def uf_482 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 84) (.load 4 (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var
  0) (.var 1) (.jnz (.var 0) (.call 481 [(.var 4), (.var 1)] (.jnz (.var 0) (.let2 (.add .w32)
  (.var 2) (.imm 1) (.jump 0 [(.var 0)])) (.ret [(.imm 0)]))) (.ret [(.imm 1)])))] (.jump 0 [(.imm
  0)]))))

theorem ok_482 : UTblOkAt kbRawMod kbSigs 0 482 (.leaf uf_482) :=
  utbl_leaf_of_bb_src (localIdx := 4) mem_of_Driver rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_init_workspace` (id 483, `Src.Driver[5]`). -/
@[expose] def uf_483 : UFlat :=
  (.let2 (.cmp .ult .w64) (.var 1) (.imm 128) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 421 [(.var
  1), (.imm 2)] (.call 421 [(.var 2), (.imm 3)] (.call 421 [(.var 3), (.imm 4)] (.call 421 [(.var
  4), (.imm 5)] (.call 422 [(.var 5), (.var 3)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w64) (.var 1) (.imm 1) (.let1 (.trunc .w32) (.var 0)
  (.let1 .id (.var 7) (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.shl .w64) (.var 1) (.var 0)
  (.let2 (.add .w64) (.var 0) (.imm 7) (.let1 (.not .w64) (.imm 7) (.let2 .and (.var 1) (.var 0)
  (.let1 .id (.var 12) (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.shl .w64) (.var 1) (.var 0)
  (.let2 (.add .w64) (.var 0) (.imm 7) (.let1 (.not .w64) (.imm 7) (.let2 .and (.var 1) (.var 0)
  (.let2 (.add .w64) (.imm 128) (.var 6) (.let2 (.add .w64) (.var 0) (.var 1) (.let2 (.cmp .ule
  .w64) (.var 24) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w64) (.var 25) (.var 1)
  (.let2 (.cmp .ult .w64) (.var 0) (.imm 64) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w64)
  (.var 27) (.var 3) (.let1 (.sext .w32 .w64) (.imm 5) (.let2 (.lshr .w64) (.var 1) (.var 0)
  (.group [(.let1 .id (.var 21) (.let2 (.cmp .uge .w64) (.var 0) (.var 1) (.jnz (.var 0) (.ret
  [(.imm 0)]) (.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.shl .w64) (.var 3) (.var 0) (.let1 (.sext
  .w32 .w64) (.imm 1) (.let2 (.lshr .w64) (.var 8) (.var 0) (.group [(.group [(.let1 (.sext .w32
  .w64) (.imm 2) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 5) (.var 0) (.let2
  (.cmp .ult .w64) (.var 13) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var
  43) (.var 18) (.let2 (.add .w64) (.var 0) (.var 8) (.let2 (.add .w64) (.var 0) (.var 4) (.let2
  (.add .w64) (.var 46) (.var 45) (.let2 (.sub .w64) (.var 0) (.var 1) (.let1 (.sext .w32 .w64)
  (.imm 2) (.let2 (.lshr .w64) (.var 1) (.var 0) (.group [(.store 8 (.var 51) (.var 52) (.let2
  (.add .w64) (.var 51) (.var 50) (.let2 (.add .w64) (.var 53) (.imm 8) (.store 8 (.var 1) (.var
  0) (.let2 (.add .w64) (.var 54) (.imm 16) (.store 8 (.var 52) (.var 0) (.let2 (.add .w64) (.var
  54) (.imm 128) (.let2 (.add .w64) (.var 56) (.imm 40) (.store 8 (.var 1) (.var 0) (.let2 (.add
  .w64) (.var 56) (.imm 128) (.let2 (.add .w64) (.var 0) (.var 40) (.let2 (.add .w64) (.var 59)
  (.imm 48) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 60) (.imm 56) (.store 8 (.var 14)
  (.var 0) (.let2 (.add .w64) (.var 61) (.imm 64) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64)
  (.var 62) (.imm 72) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 63) (.imm 80) (.store 4
  (.var 59) (.var 0) (.let2 (.add .w64) (.var 64) (.imm 84) (.store 4 (.var 59) (.var 0) (.let2
  (.add .w64) (.var 65) (.imm 88) (.store 4 (.var 59) (.var 0) (.let2 (.add .w64) (.var 66) (.imm
  92) (.store 4 (.var 59) (.var 0) (.let2 (.add .w64) (.var 67) (.imm 112) (.store 4 (.imm 0)
  (.var 0) (.let1 (.trunc .w32) (.var 16) (.let2 (.add .w64) (.var 69) (.imm 116) (.store 4 (.var
  1) (.var 0) (.let2 (.add .w64) (.var 70) (.imm 124) (.store 4 (.imm 0) (.var 0) (.let2 (.add
  .w64) (.var 71) (.imm 40) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 70)
  (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  5) (.var 0) (.store 4 (.var 5) (.var 0) (.let1 .id (.var 4) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.imm 8) (.var 0) (.let2 (.add .w64)
  (.var 0) (.imm 1) (.call 421 [(.var 81), (.var 0)] (.let2 (.add .w32) (.var 11) (.var 0) (.let2
  (.add .w32) (.var 11) (.imm 1) (.jump 0 [(.var 1), (.var 0)]))))))))))))) (.let1 (.trunc .w32)
  (.var 43) (.let2 (.sub .w64) (.var 37) (.imm 1) (.let1 (.trunc .w32) (.var 0) (.call 426 [(.var
  79), (.var 34), (.var 2), (.var 33), (.var 0), (.var 67)] (.ret [(.imm 1)])))))))] (.jump 0
  [(.imm 1), (.imm 0)]))))))))))))))))))))))))))))))))))))))] (.let2 (.cmp .uge .w64) (.var 0)
  (.imm 4294967295) (.jnz (.var 0) (.jump 0 [(.imm 4294967294)]) (.jump 0 [(.var
  1)]))))))))))))))))] (.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.shl .w64) (.var 1) (.var 0)
  (.let2 (.cmp .ule .w64) (.var 0) (.var 3) (.jnz (.var 0) (.let2 (.cmp .ult .w64) (.var 3) (.imm
  1073741824) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 5) (.var
  0) (.jump 1 [(.var 0)]))) (.jump 0 []))) (.jump 0 []))))))] (.jump 0 [(.imm 1)])))))))))] (.let2
  (.cmp .uge .w64) (.var 0) (.imm 268435456) (.jnz (.var 0) (.let2 (.sub .w64) (.imm 268435456)
  (.imm 1) (.jump 0 [(.var 0)])) (.jump 0 [(.var 1)])))))))))))))))))))))))))))))))))))))

theorem ok_483 : UTblOkAt kbRawMod kbSigs 0 483 (.leaf uf_483) :=
  utbl_leaf_of_bb_src (localIdx := 5) mem_of_Driver rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `bv_solve_bytes` (id 484, `Src.Driver[6]`). -/
@[expose] def uf_484 : UFlat :=
  (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .eq .w64)
  (.var 5) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .eq .w64) (.var 4) (.imm 0)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w64) (.imm 18446744073709551615) (.var 5) (.let2
  (.cmp .ugt .w64) (.var 5) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 .and (.var 7) (.imm
  7) (.let2 (.sub .w64) (.imm 8) (.var 0) (.let2 .and (.var 0) (.imm 7) (.let2 (.add .w64) (.var
  0) (.imm 128) (.let2 (.cmp .ult .w64) (.var 10) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2
  (.add .w64) (.var 12) (.var 2) (.let2 (.sub .w64) (.var 12) (.var 3) (.call 424 [(.var 16),
  (.var 15)] (.jnz (.var 0) (.call 483 [(.var 2), (.var 2), (.var 1), (.var 17)] (.jnz (.var 0)
  (.call 482 [(.var 3)] (.jnz (.var 0) (.let2 (.add .w64) (.var 4) (.imm 48) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 6) (.imm 92) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 4) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 20)]) (.let2 (.cmp .eq .w32) (.var 1) (.imm 1)
  (.jnz (.var 0) (.store 8 (.imm 4780100766894805825) (.var 14) (.ret [(.imm 10)])) (.let2 (.add
  .w64) (.var 14) (.imm 24) (.load 8 (.var 0) (.let2 (.add .w64) (.var 16) (.imm 100) (.load 4
  (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.shl .w64) (.var 1) (.var
  0) (.let2 (.add .w64) (.var 5) (.var 0) (.let2 (.add .w64) (.var 22) (.imm 64) (.store 8 (.var
  1) (.var 0) (.group [(.store 8 (.imm 0) (.var 23) (.ret [(.imm 0)]))] (.let2 (.add .w64) (.var
  23) (.imm 64) (.load 8 (.var 0) (.let2 (.add .w64) (.var 25) (.imm 8) (.load 8 (.var 0) (.let2
  (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.jump 0 []) (.let2 (.add .w64) (.var 28)
  (.imm 100) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 31) (.imm 8) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 33) (.imm 64) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 2)
  (.var 0) (.let2 (.cmp .ugt .w64) (.var 5) (.var 0) (.jnz (.var 0) (.jump 0 []) (.call 436 [(.var
  37), (.var 25)] (.call 443 [(.var 37), (.var 25)] (.jnz (.var 0) (.let2 (.add .w64) (.var 38)
  (.imm 72) (.load 8 (.var 0) (.let2 (.add .w64) (.var 40) (.imm 124) (.load 4 (.var 0) (.let1 .id
  (.var 0) (.let2 (.sub .w64) (.var 3) (.var 43) (.store 8 (.imm 0) (.var 44) (.call 420 [(.var
  4), (.var 1), (.var 44), (.var 0), (.var 55)] (.ret [(.var 0)]))))))))) (.store 8 (.imm 0) (.var
  38) (.ret [(.imm 0)])))))))))))))))))))))))))))))))))))))))))))) (.store 8 (.imm 0) (.var 4)
  (.ret [(.imm 0)])))) (.store 8 (.imm 0) (.var 3) (.ret [(.imm 0)])))) (.store 8 (.imm 0) (.var
  2) (.ret [(.imm 0)])))))))))))))))))))))

theorem ok_484 : UTblOkAt kbRawMod kbSigs 0 484 (.leaf uf_484) :=
  utbl_leaf_of_bb_src (localIdx := 6) mem_of_Driver rfl rfl (by t_kernel_rfl)
end

end LeanQbe.T.Examples.Bitblast.NvCdcl
