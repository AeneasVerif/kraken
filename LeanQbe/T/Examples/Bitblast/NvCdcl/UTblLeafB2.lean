/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.NvCdcl.Sigs
import LeanQbe.T.FlatLemmas

/-!
# Bitblast+Kissat `UTbl` Leaf Certification Partition `B2`

Certifies 13 pre-compiled `UFlat` leaves via `t_kernel_rfl` (`<= std3`,
`0` `Kissat.Proof.*` / `Bitblast.Proofs.*` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Bitblast.Src.Full

/-- `UFlat` for `bv_slice_ok` (id 441, `Src.OpsCore[0]`). -/
@[expose] public noncomputable def uf_441 : UFlat :=
  (.let2 (.add .w64) (.var 2) (.imm 112) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64)
  (.var 5) (.imm 116) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.cmp .ugt .w64) (.var 3) (.var
  0) (.jnz (.var 0) (.ret [(.imm 0)]) (.group [(.group [(.ret [(.var 0)])] (.let1 .id (.var 8)
  (.let2 (.cmp .ule .w64) (.var 0) (.var 5) (.jnz (.var 0) (.let1 .id (.var 9) (.let1 .id (.var 11)
  (.let2 (.sub .w64) (.var 8) (.var 0) (.let2 (.cmp .ule .w64) (.var 2) (.var 0) (.jnz (.var 0)
  (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)])))))) (.jump 0 [(.imm 0)])))))] (.let2 (.cmp .ugt .w32)
  (.var 7) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 10) (.imm 56) (.load 8 (.var 0) (.let2
  (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.jump 0 []))))) (.jump 0
  []))))))))))))

public theorem ok_441 : UTblOkAt kbRawMod kbSigs 0 441 (.leaf uf_441) :=
  utbl_leaf_of_bb_src (localIdx := 0)
    mem_of_OpsCore rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `bv_blast_bin_bitwise` (id 445, `Src.OpsCore[4]`). -/
@[expose] public noncomputable def uf_445 : UFlat :=
  (.group [(.group [(.let2 (.add .w64) (.var 4) (.imm 120) (.store 4 (.imm 1) (.var 0) (.ret [(.imm
  4294967295)])))] (.let2 (.add .w64) (.var 4) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.call 441 [(.var 7), (.var 6), (.var 4)] (.jnz
  (.var 0) (.call 441 [(.var 8), (.var 6), (.var 5)] (.jnz (.var 0) (.call 432 [(.var 9), (.var 6)]
  (.let2 (.add .w64) (.var 10) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm
  0) (.jnz (.var 0) (.ret [(.imm 4294967295)]) (.let2 (.add .w64) (.var 13) (.imm 56) (.load 8
  (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 13) (.jnz (.var 0) (.let2 (.add .w32)
  (.var 16) (.var 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 5) (.var 0) (.load 4 (.var 0) (.let2 (.add .w32) (.var 20) (.var 6) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 10) (.var 0) (.load 4 (.var 0)
  (.group [(.let2 (.add .w64) (.var 28) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var
  0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 4294967295)]) (.let2 (.add .w32) (.var 21) (.var 15)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0)
  (.store 4 (.var 7) (.var 0) (.let2 (.add .w32) (.var 19) (.imm 1) (.jump 1 [(.var 0)])))))))))))]
  (.let2 (.cmp .eq .w32) (.var 23) (.imm 3) (.jnz (.var 0) (.call 424 [(.var 28), (.var 6), (.var
  1)] (.jump 0 [(.var 0)])) (.group [(.jump 1 [(.var 0)])] (.let2 (.cmp .eq .w32) (.var 24) (.imm
  4) (.jnz (.var 0) (.call 426 [(.var 29), (.var 7), (.var 2)] (.jump 0 [(.var 0)])) (.call 427
  [(.var 29), (.var 7), (.var 2)] (.jump 0 [(.var 0)])))))))))))))))))) (.ret [(.var 7)])))] (.jump
  0 [(.imm 0)]))))))))) (.jump 0 []))) (.jump 0 []))))))))] (.let2 (.cmp .ne .w32) (.var 0) (.imm
  3) (.jnz (.var 0) (.let2 (.cmp .ne .w32) (.var 1) (.imm 4) (.jnz (.var 0) (.let2 (.cmp .ne .w32)
  (.var 2) (.imm 5) (.jnz (.var 0) (.let2 (.add .w64) (.var 7) (.imm 120) (.store 4 (.imm 1) (.var
  0) (.ret [(.imm 4294967295)]))) (.jump 0 []))) (.jump 0 []))) (.jump 0 []))))

public theorem ok_445 : UTblOkAt kbRawMod kbSigs 0 445 (.leaf uf_445) :=
  utbl_leaf_of_bb_src (localIdx := 4)
    mem_of_OpsCore rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `bv_blast_xor` (id 448, `Src.OpsCore[7]`). -/
@[expose] public noncomputable def uf_448 : UFlat :=
  (.call 445 [(.var 3), (.var 2), (.var 1), (.var 0), (.imm 5)] (.ret [(.var 0)]))

public theorem ok_448 : UTblOkAt kbRawMod kbSigs 0 448 (.leaf uf_448) :=
  utbl_leaf_of_bb_src (localIdx := 7)
    mem_of_OpsCore rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `bv_blast_eq` (id 451, `Src.OpsCore[10]`). -/
@[expose] public noncomputable def uf_451 : UFlat :=
  (.group [(.let2 (.add .w64) (.var 3) (.imm 120) (.store 4 (.imm 1) (.var 0) (.ret [(.imm 0)])))]
  (.let2 (.add .w64) (.var 3) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0)
  (.jnz (.var 0) (.jump 0 []) (.call 441 [(.var 6), (.var 5), (.var 3)] (.jnz (.var 0) (.call 441
  [(.var 7), (.var 5), (.var 4)] (.jnz (.var 0) (.let2 (.add .w64) (.var 8) (.imm 56) (.load 8
  (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 9) (.jnz (.var 0) (.let2 (.add .w32)
  (.var 12) (.var 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 6) (.var 0) (.load 4 (.var 0) (.let2 (.add .w32) (.var 16) (.var 6) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 11) (.var 0) (.load 4 (.var 0)
  (.call 428 [(.var 23), (.var 5), (.var 0)] (.let2 (.add .w64) (.var 24) (.imm 120) (.load 4 (.var
  0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 424 [(.var
  27), (.var 16), (.var 3)] (.let2 (.add .w64) (.var 28) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp
  .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w32) (.var 19) (.imm
  1) (.jump 0 [(.var 4), (.var 0)])))))))))))))))))))))) (.ret [(.var 2)])))] (.jump 0 [(.imm 1),
  (.imm 0)])))) (.jump 0 []))) (.jump 0 []))))))))

public theorem ok_451 : UTblOkAt kbRawMod kbSigs 0 451 (.leaf uf_451) :=
  utbl_leaf_of_bb_src (localIdx := 10)
    mem_of_OpsCore rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `bv_copy_lits` (id 454, `Src.OpsShiftMul[0]`). -/
@[expose] public noncomputable def uf_454 : UFlat :=
  (.let2 (.add .w64) (.var 3) (.imm 56) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0)
  (.var 3) (.jnz (.var 0) (.let2 (.add .w32) (.var 6) (.var 1) (.let1 .id (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 5) (.var 0) (.let2 (.add .w32) (.var 9) (.var 5)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0)
  (.load 4 (.var 0) (.store 4 (.var 0) (.var 5) (.let2 (.add .w32) (.var 10) (.imm 1) (.jump 0
  [(.var 0)])))))))))))) (.ret [])))] (.jump 0 [(.imm 0)]))))

public theorem ok_454 : UTblOkAt kbRawMod kbSigs 0 454 (.leaf uf_454) :=
  utbl_leaf_of_bb_src (localIdx := 0)
    mem_of_OpsShiftMul rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `bv_blast_shift_var` (id 460, `Src.OpsShiftMul[6]`). -/
@[expose] public noncomputable def uf_460 : UFlat :=
  (.group [(.group [(.let2 (.add .w64) (.var 5) (.imm 120) (.store 4 (.imm 1) (.var 0) (.ret [(.imm
  4294967295)])))] (.let2 (.add .w64) (.var 5) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.call 441 [(.var 8), (.var 7), (.var 6)] (.jnz
  (.var 0) (.call 441 [(.var 9), (.var 6), (.var 5)] (.jnz (.var 0) (.call 432 [(.var 10), (.var
  8)] (.let2 (.add .w64) (.var 11) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0)
  (.imm 0) (.jnz (.var 0) (.ret [(.imm 4294967295)]) (.let2 (.cmp .eq .w32) (.var 12) (.imm 0)
  (.jnz (.var 0) (.ret [(.var 4)]) (.call 454 [(.var 15), (.var 4), (.var 14), (.var 13)] (.let2
  (.cmp .eq .w32) (.var 11) (.imm 0) (.jnz (.var 0) (.ret [(.var 5)]) (.let2 (.add .w64) (.var 16)
  (.imm 56) (.load 8 (.var 0) (.group [(.group [(.ret [(.var 9)])] (.let2 (.cmp .ult .w32) (.var 0)
  (.var 15) (.jnz (.var 0) (.group [(.group [(.group [(.jump 3 [(.var 1)])] (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 23)
  (.jnz (.var 0) (.let2 (.add .w32) (.var 15) (.var 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 11) (.var 0) (.let2 (.add .w32) (.var 19) (.var 5) (.let1
  .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.load 4
  (.var 0) (.call 429 [(.var 35), (.var 13), (.var 11), (.var 0)] (.store 4 (.var 0) (.var 6)
  (.let2 (.add .w64) (.var 36) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm
  0) (.jnz (.var 0) (.ret [(.imm 4294967295)]) (.let2 (.add .w32) (.var 14) (.imm 1) (.jump 0
  [(.var 0)]))))))))))))))))) (.jump 2 [])))] (.jump 0 [(.imm 0)]))] (.let2 (.cmp .eq .w32) (.var
  18) (.imm 21) (.jnz (.var 0) (.let2 (.sub .w32) (.var 22) (.imm 1) (.let2 (.add .w32) (.var 14)
  (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 10)
  (.var 0) (.load 4 (.var 0) (.jump 0 [(.var 0)]))))))) (.jump 0 [(.imm 0)])))) (.jump 0 []))))]
  (.let2 (.cmp .ult .w32) (.var 1) (.var 18) (.jnz (.var 0) (.let2 (.cmp .ne .w32) (.var 1) (.imm
  1) (.jnz (.var 0) (.let2 (.add .w32) (.var 21) (.var 3) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.load 4 (.var 0) (.call 426 [(.var 29),
  (.var 7), (.var 0)] (.let2 (.add .w64) (.var 30) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne
  .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 4294967295)]) (.let2 (.add .w32) (.var 12)
  (.imm 1) (.jump 1 [(.var 0), (.var 4)])))))))))))) (.jump 0 []))) (.jump 0 []))))] (.jump 0
  [(.var 1), (.imm 0)])) (.jump 0 [(.var 1)]))))] (.let2 (.cmp .ugt .w32) (.var 16) (.imm 1) (.jnz
  (.var 0) (.call 430 [(.var 19)] (.call 432 [(.var 20), (.var 18)] (.let2 (.add .w64) (.var 21)
  (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.call 431
  [(.var 24), (.var 4)] (.ret [(.imm 4294967295)])) (.group [(.group [(.call 431 [(.var 25), (.var
  5)] (.jump 2 [(.var 0)]))] (.let2 (.cmp .ult .w32) (.var 0) (.var 21) (.jnz (.var 0) (.let2 (.cmp
  .ult .w32) (.var 1) (.imm 32) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.shl .w64) (.imm 1)
  (.var 0) (.let1 .id (.var 27) (.let2 (.cmp .ult .w64) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id
  (.var 6) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let1 (.trunc .w32) (.var 0) (.let2 (.add .w32)
  (.var 31) (.var 9) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 19) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.add .w32) (.var 14) (.imm 1) (.jump 2
  [(.var 0)]))] (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.let2 (.cmp .ult
  .w32) (.var 0) (.var 39) (.jnz (.var 0) (.group [(.let2 (.add .w32) (.var 22) (.var 2) (.let1 .id
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.let2 (.add
  .w32) (.var 36) (.var 6) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 32) (.var 0) (.load 4 (.var 0) (.call 429 [(.var 52), (.var 13), (.var 9), (.var 0)]
  (.store 4 (.var 0) (.var 6) (.let2 (.add .w64) (.var 53) (.imm 120) (.load 4 (.var 0) (.let2
  (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.call 431 [(.var 56), (.var 36)] (.ret [(.imm
  4294967295)])) (.let2 (.add .w32) (.var 15) (.imm 1) (.jump 1 [(.var 0)])))))))))))))))))] (.let2
  (.cmp .eq .w32) (.var 37) (.imm 19) (.jnz (.var 0) (.group [(.jump 1 [(.var 0)])] (.let2 (.cmp
  .uge .w32) (.var 2) (.var 9) (.jnz (.var 0) (.let2 (.sub .w32) (.var 3) (.var 10) (.let2 (.add
  .w32) (.var 34) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 30) (.var 0) (.load 4 (.var 0) (.jump 0 [(.var 0)]))))))) (.jump 0 [(.imm 0)]))))
  (.group [(.jump 1 [(.var 0)])] (.let2 (.cmp .eq .w32) (.var 38) (.imm 20) (.jnz (.var 0) (.group
  [(.jump 1 [(.var 0)])] (.let2 (.sub .w32) (.var 42) (.var 10) (.let2 (.cmp .ult .w32) (.var 4)
  (.var 0) (.jnz (.var 0) (.let2 (.add .w32) (.var 5) (.var 12) (.let2 (.add .w32) (.var 36) (.var
  0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0)
  (.load 4 (.var 0) (.jump 0 [(.var 0)]))))))) (.jump 0 [(.imm 0)]))))) (.group [(.jump 1 [(.var
  0)])] (.let2 (.sub .w32) (.var 42) (.var 10) (.let2 (.cmp .ult .w32) (.var 4) (.var 0) (.jnz
  (.var 0) (.let2 (.add .w32) (.var 5) (.var 12) (.let2 (.add .w32) (.var 36) (.var 0) (.let1 .id
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.load 4
  (.var 0) (.jump 0 [(.var 0)]))))))) (.let2 (.sub .w32) (.var 44) (.imm 1) (.let2 (.add .w32)
  (.var 36) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 32) (.var 0) (.load 4 (.var 0) (.jump 0 [(.var 0)]))))))))))))))))) (.call 454 [(.var 42),
  (.var 31), (.var 21), (.var 40)] (.jump 1 []))))] (.jump 0 [(.imm 0)])) (.jump 0 []))))))))))))
  (.jump 0 [])))))) (.jump 0 []))) (.jump 0 []))))] (.jump 0 [(.imm 0)])))))))) (.jump 0 [(.imm
  0)])))))))))))))))) (.jump 0 []))) (.jump 0 []))))))))] (.let2 (.cmp .ne .w32) (.var 0) (.imm 19)
  (.jnz (.var 0) (.let2 (.cmp .ne .w32) (.var 1) (.imm 20) (.jnz (.var 0) (.let2 (.cmp .ne .w32)
  (.var 2) (.imm 21) (.jnz (.var 0) (.let2 (.add .w64) (.var 8) (.imm 120) (.store 4 (.imm 1) (.var
  0) (.ret [(.imm 4294967295)]))) (.jump 0 []))) (.jump 0 []))) (.jump 0 []))))

public theorem ok_460 : UTblOkAt kbRawMod kbSigs 0 460 (.leaf uf_460) :=
  utbl_leaf_of_bb_src (localIdx := 6)
    mem_of_OpsShiftMul rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `bv_blast_shl` (id 461, `Src.OpsShiftMul[7]`). -/
@[expose] public noncomputable def uf_461 : UFlat :=
  (.call 460 [(.var 4), (.var 3), (.var 2), (.var 1), (.var 0), (.imm 19)] (.ret [(.var 0)]))

public theorem ok_461 : UTblOkAt kbRawMod kbSigs 0 461 (.leaf uf_461) :=
  utbl_leaf_of_bb_src (localIdx := 7)
    mem_of_OpsShiftMul rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `bv_eval_ops_core` (id 475, `Src.Driver[0]`). -/
@[expose] public noncomputable def uf_475 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 80) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.imm 8) (.var 0) (.let2
  (.add .w64) (.var 7) (.imm 88) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 3)
  (.var 0) (.let1 .id (.var 10) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 2)
  (.var 0) (.let2 (.add .w64) (.var 14) (.imm 16) (.load 8 (.var 0) (.call 418 [(.var 0), (.var 2)]
  (.let2 (.add .w64) (.var 17) (.imm 16) (.load 8 (.var 0) (.let2 (.add .w64) (.var 5) (.imm 1)
  (.call 418 [(.var 1), (.var 0)] (.let2 (.add .w64) (.var 21) (.imm 16) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 9) (.imm 2) (.call 418 [(.var 1), (.var 0)] (.let2 (.add .w64) (.var 25) (.imm
  16) (.load 8 (.var 0) (.let2 (.add .w64) (.var 13) (.imm 3) (.call 418 [(.var 1), (.var 0)]
  (.let2 (.add .w64) (.var 29) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .eq .w32) (.var 14) (.imm
  0) (.jnz (.var 0) (.call 432 [(.var 32), (.var 11)] (.let2 (.add .w64) (.var 33) (.imm 120)
  (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let2 (.add .w64) (.var 36) (.imm 56) (.load 8 (.var 0) (.let2 (.add .w64) (.var 38) (.imm 40)
  (.load 8 (.var 0) (.let1 .id (.var 15) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 2) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 24) (.jnz
  (.var 0) (.let2 (.add .w32) (.var 13) (.var 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 11) (.var 0) (.let2 (.add .w32) (.var 6) (.var 5) (.let2 (.shl
  .w32) (.var 0) (.imm 1) (.store 4 (.var 0) (.var 2) (.let2 (.add .w32) (.var 7) (.imm 1) (.jump 0
  [(.var 0)]))))))))) (.let1 .id (.var 45) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 17) (.var 0) (.store 4 (.var 16) (.var 0) (.ret [(.imm 1)])))))))] (.jump 0 [(.imm
  0)]))))))))))))))) (.let2 (.cmp .eq .w32) (.var 15) (.imm 1) (.jnz (.var 0) (.call 432 [(.var
  33), (.var 12)] (.let2 (.add .w64) (.var 34) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 37) (.imm 56) (.load
  8 (.var 0) (.let2 (.add .w64) (.var 39) (.imm 80) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.imm 8) (.var
  0) (.let1 .id (.var 20) (.let2 (.add .w64) (.var 1) (.var 0) (.group [(.let2 (.cmp .ult .w32)
  (.var 0) (.var 28) (.jnz (.var 0) (.group [(.let2 (.add .w32) (.var 17) (.var 2) (.let1 .id (.var
  0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.let2 .and (.var
  6) (.imm 31) (.let2 (.lshr .w32) (.var 5) (.var 0) (.let2 .and (.var 0) (.imm 1) (.store 4 (.var
  0) (.var 3) (.let2 (.add .w32) (.var 9) (.imm 1) (.jump 1 [(.var 8), (.var 0)]))))))))))] (.let2
  .and (.var 1) (.imm 31) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 52) (.imm 16) (.load 8 (.var 0) (.let2 (.lshr .w32) (.var 5) (.imm 5) (.let1 .id
  (.var 0) (.let2 (.add .w64) (.var 9) (.var 0) (.call 418 [(.var 3), (.var 0)] (.jump 0 [(.var
  0)]))))))) (.jump 0 [(.var 4)]))))) (.let1 .id (.var 49) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 21) (.var 0) (.store 4 (.var 19) (.var 0) (.ret [(.imm 1)])))))))]
  (.jump 0 [(.imm 0), (.imm 0)]))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 16) (.imm 2) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 34) (.imm 16) (.load 8 (.var 0) (.let1 .id (.var 7) (.let2
  (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 27) (.var 0) (.let2 (.add .w64) (.var 0)
  (.imm 1) (.call 418 [(.var 4), (.var 0)] (.let1 .id (.var 12) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 12) (.var 0) (.load 4 (.var 0) (.call 442 [(.var 45), (.var 0), (.var
  4), (.var 20), (.var 24)] (.let2 (.add .w64) (.var 46) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp
  .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 48) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0) (.store 4 (.var 6) (.var 0) (.ret
  [(.imm 1)]))))))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 17) (.imm 3) (.jnz (.var 0) (.let1
  .id (.var 10) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 10) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 10)
  (.var 0) (.load 4 (.var 0) (.call 446 [(.var 43), (.var 4), (.var 0), (.var 22)] (.let2 (.add
  .w64) (.var 44) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var
  0) (.ret [(.imm 0)]) (.let1 .id (.var 46) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 18) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm 1)])))))))))))))))))) (.let2 (.cmp
  .eq .w32) (.var 18) (.imm 4) (.jnz (.var 0) (.let1 .id (.var 11) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 7) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 11) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 11) (.var 0) (.load 4 (.var 0) (.call 447 [(.var
  44), (.var 4), (.var 0), (.var 23)] (.let2 (.add .w64) (.var 45) (.imm 120) (.load 4 (.var 0)
  (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 47)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0) (.store 4 (.var 6)
  (.var 0) (.ret [(.imm 1)])))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 19) (.imm 5) (.jnz (.var
  0) (.let1 .id (.var 12) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 8) (.var 0)
  (.load 4 (.var 0) (.let1 .id (.var 12) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 12) (.var 0) (.load 4 (.var 0) (.call 448 [(.var 45), (.var 4), (.var 0), (.var 24)] (.let2
  (.add .w64) (.var 46) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 48) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 20) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm 1)])))))))))))))))))) (.let2
  (.cmp .eq .w32) (.var 20) (.imm 6) (.jnz (.var 0) (.let1 .id (.var 13) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 13) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 13) (.var 0) (.load 4 (.var 0) (.call 450
  [(.var 46), (.var 4), (.var 0), (.var 25)] (.let2 (.add .w64) (.var 47) (.imm 120) (.load 4 (.var
  0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 49)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0) (.store 4 (.var 6)
  (.var 0) (.ret [(.imm 1)])))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 21) (.imm 10) (.jnz
  (.var 0) (.let1 .id (.var 14) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 10)
  (.var 0) (.load 4 (.var 0) (.call 444 [(.var 43), (.var 0), (.var 22)] (.let2 (.add .w64) (.var
  44) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret
  [(.imm 0)]) (.let1 .id (.var 46) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  18) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm 1)])))))))))))))) (.let2 (.cmp .eq .w32)
  (.var 22) (.imm 17) (.jnz (.var 0) (.let2 (.add .w64) (.var 40) (.imm 16) (.load 8 (.var 0)
  (.let1 .id (.var 17) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 33) (.var 0)
  (.let2 (.add .w64) (.var 0) (.imm 1) (.call 418 [(.var 4), (.var 0)] (.let2 (.add .w64) (.var 47)
  (.imm 16) (.load 8 (.var 0) (.let1 .id (.var 20) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2
  (.add .w64) (.var 40) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.call 418 [(.var 4), (.var
  0)] (.let1 .id (.var 29) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 25) (.var
  0) (.load 4 (.var 0) (.let1 .id (.var 29) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 29) (.var 0) (.load 4 (.var 0) (.call 443 [(.var 62), (.var 4), (.var 15), (.var 0), (.var
  8)] (.let2 (.add .w64) (.var 63) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0)
  (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 65) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 37) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm
  1)])))))))))))))))))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 23) (.imm 22) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 41) (.imm 16) (.load 8 (.var 0) (.let1 .id (.var 18) (.let2 (.mul .w64)
  (.var 0) (.imm 5) (.let2 (.add .w64) (.var 34) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1)
  (.call 418 [(.var 4), (.var 0)] (.let1 .id (.var 23) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 19) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 23) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.load 4 (.var 0) (.call 451 [(.var 56), (.var 4),
  (.var 0), (.var 8)] (.let2 (.add .w64) (.var 57) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne
  .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 59) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm
  1)]))))))))))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 24) (.imm 23) (.jnz (.var 0) (.let2
  (.add .w64) (.var 42) (.imm 16) (.load 8 (.var 0) (.let1 .id (.var 19) (.let2 (.mul .w64) (.var
  0) (.imm 5) (.let2 (.add .w64) (.var 35) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.call 418
  [(.var 4), (.var 0)] (.let1 .id (.var 24) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 20) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 24) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 24) (.var 0) (.load 4 (.var 0) (.call 452 [(.var 57), (.var 4), (.var
  0), (.var 8)] (.let2 (.add .w64) (.var 58) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 60) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm
  1)]))))))))))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 25) (.imm 24) (.jnz (.var 0) (.let2
  (.add .w64) (.var 43) (.imm 16) (.load 8 (.var 0) (.let1 .id (.var 20) (.let2 (.mul .w64) (.var
  0) (.imm 5) (.let2 (.add .w64) (.var 36) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.call 418
  [(.var 4), (.var 0)] (.let1 .id (.var 25) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 21) (.var 0) (.load 4 (.var 0) (.call 453 [(.var 54), (.var 0), (.var 4), (.var 25)] (.let2
  (.add .w64) (.var 55) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 57) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 29) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm 1)]))))))))))))))))))))) (.ret
  [(.imm 0)])))))))))))))))))))))))))))))))))))))))))))))))))))))))

public theorem ok_475 : UTblOkAt kbRawMod kbSigs 0 475 (.leaf uf_475) :=
  utbl_leaf_of_bb_src (localIdx := 0)
    mem_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `bv_eval_ops_shift_mul` (id 476, `Src.Driver[1]`). -/
@[expose] public noncomputable def uf_476 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 80) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.imm 8) (.var 0) (.let2
  (.add .w64) (.var 7) (.imm 88) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 3)
  (.var 0) (.let1 .id (.var 10) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 2)
  (.var 0) (.let2 (.add .w64) (.var 14) (.imm 16) (.load 8 (.var 0) (.call 418 [(.var 0), (.var 2)]
  (.let2 (.add .w64) (.var 17) (.imm 16) (.load 8 (.var 0) (.let2 (.add .w64) (.var 5) (.imm 1)
  (.call 418 [(.var 1), (.var 0)] (.let2 (.add .w64) (.var 21) (.imm 16) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 9) (.imm 2) (.call 418 [(.var 1), (.var 0)] (.let2 (.add .w64) (.var 25) (.imm
  16) (.load 8 (.var 0) (.let2 (.add .w64) (.var 13) (.imm 3) (.call 418 [(.var 1), (.var 0)]
  (.let2 (.add .w64) (.var 29) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .eq .w32) (.var 14) (.imm
  11) (.jnz (.var 0) (.let1 .id (.var 7) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 3) (.var 0) (.load 4 (.var 0) (.call 456 [(.var 36), (.var 0), (.var 15), (.var 7)] (.let2
  (.add .w64) (.var 37) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 39) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 11) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm 1)])))))))))))))) (.let2 (.cmp
  .eq .w32) (.var 15) (.imm 12) (.jnz (.var 0) (.let1 .id (.var 8) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 4) (.var 0) (.load 4 (.var 0) (.call 457 [(.var 37), (.var 0),
  (.var 16), (.var 8)] (.let2 (.add .w64) (.var 38) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne
  .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 40) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm
  1)])))))))))))))) (.let2 (.cmp .eq .w32) (.var 16) (.imm 13) (.jnz (.var 0) (.let1 .id (.var 9)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 5) (.var 0) (.load 4 (.var 0)
  (.call 458 [(.var 38), (.var 0), (.var 17), (.var 9)] (.let2 (.add .w64) (.var 39) (.imm 120)
  (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let1 .id (.var 41) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 13) (.var 0)
  (.store 4 (.var 6) (.var 0) (.ret [(.imm 1)])))))))))))))) (.let2 (.cmp .eq .w32) (.var 17) (.imm
  14) (.jnz (.var 0) (.let1 .id (.var 10) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 6) (.var 0) (.load 4 (.var 0) (.call 459 [(.var 39), (.var 0), (.var 18)] (.let2 (.add
  .w64) (.var 40) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var
  0) (.ret [(.imm 0)]) (.let1 .id (.var 42) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 14) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm 1)])))))))))))))) (.let2 (.cmp .eq
  .w32) (.var 18) (.imm 15) (.jnz (.var 0) (.let1 .id (.var 11) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 7) (.var 0) (.load 4 (.var 0) (.call 465 [(.var 40), (.var 0), (.var
  19)] (.let2 (.add .w64) (.var 41) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0)
  (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 43) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 15) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm
  1)])))))))))))))) (.let2 (.cmp .eq .w32) (.var 19) (.imm 18) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 37) (.imm 16) (.load 8 (.var 0) (.let1 .id (.var 14) (.let2 (.mul .w64) (.var 0) (.imm 5)
  (.let2 (.add .w64) (.var 30) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.call 418 [(.var 4),
  (.var 0)] (.let1 .id (.var 19) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 15)
  (.var 0) (.load 4 (.var 0) (.call 455 [(.var 48), (.var 0), (.var 4), (.var 19)] (.let2 (.add
  .w64) (.var 49) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var
  0) (.ret [(.imm 0)]) (.let1 .id (.var 51) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 23) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm 1)]))))))))))))))))))))) (.let2 (.cmp
  .eq .w32) (.var 20) (.imm 19) (.jnz (.var 0) (.let2 (.add .w64) (.var 38) (.imm 16) (.load 8
  (.var 0) (.let1 .id (.var 11) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 31)
  (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.call 418 [(.var 4), (.var 0)] (.let1 .id (.var
  20) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 16) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 20) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0)
  (.load 4 (.var 0) (.call 461 [(.var 53), (.var 4), (.var 32), (.var 0), (.var 8)] (.let2 (.add
  .w64) (.var 54) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var
  0) (.ret [(.imm 0)]) (.let1 .id (.var 56) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 28) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm 1)]))))))))))))))))))))))))) (.let2
  (.cmp .eq .w32) (.var 21) (.imm 20) (.jnz (.var 0) (.let2 (.add .w64) (.var 39) (.imm 16) (.load
  8 (.var 0) (.let1 .id (.var 12) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 32)
  (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.call 418 [(.var 4), (.var 0)] (.let1 .id (.var
  21) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 21) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0)
  (.load 4 (.var 0) (.call 462 [(.var 54), (.var 4), (.var 33), (.var 0), (.var 8)] (.let2 (.add
  .w64) (.var 55) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var
  0) (.ret [(.imm 0)]) (.let1 .id (.var 57) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 29) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm 1)]))))))))))))))))))))))))) (.let2
  (.cmp .eq .w32) (.var 22) (.imm 21) (.jnz (.var 0) (.let2 (.add .w64) (.var 40) (.imm 16) (.load
  8 (.var 0) (.let1 .id (.var 13) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 33)
  (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.call 418 [(.var 4), (.var 0)] (.let1 .id (.var
  22) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 22) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 22) (.var 0)
  (.load 4 (.var 0) (.call 463 [(.var 55), (.var 4), (.var 34), (.var 0), (.var 8)] (.let2 (.add
  .w64) (.var 56) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var
  0) (.ret [(.imm 0)]) (.let1 .id (.var 58) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 30) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm 1)]))))))))))))))))))))))))) (.let2
  (.cmp .eq .w32) (.var 23) (.imm 7) (.jnz (.var 0) (.let1 .id (.var 16) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 16) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 16) (.var 0) (.load 4 (.var 0) (.call 464
  [(.var 49), (.var 4), (.var 0), (.var 28)] (.let2 (.add .w64) (.var 50) (.imm 120) (.load 4 (.var
  0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 52)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0) (.store 4 (.var 6)
  (.var 0) (.ret [(.imm 1)])))))))))))))))))) (.ret [(.imm
  0)])))))))))))))))))))))))))))))))))))))))))))))))))))

public theorem ok_476 : UTblOkAt kbRawMod kbSigs 0 476 (.leaf uf_476) :=
  utbl_leaf_of_bb_src (localIdx := 1)
    mem_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `bv_eval_node` (id 478, `Src.Driver[3]`). -/
@[expose] public noncomputable def uf_478 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 80) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.imm 8) (.var 0) (.let2
  (.add .w64) (.var 7) (.imm 88) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 3)
  (.var 0) (.let1 .id (.var 10) (.let2 (.mul .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 2)
  (.var 0) (.let2 (.add .w64) (.var 14) (.imm 16) (.load 8 (.var 0) (.call 418 [(.var 0), (.var 2)]
  (.let2 (.add .w64) (.var 17) (.imm 16) (.load 8 (.var 0) (.let2 (.add .w64) (.var 5) (.imm 2)
  (.call 418 [(.var 1), (.var 0)] (.let2 (.add .w64) (.var 21) (.imm 16) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 9) (.imm 3) (.call 418 [(.var 1), (.var 0)] (.let2 (.add .w64) (.var 25) (.imm
  16) (.load 8 (.var 0) (.let2 (.add .w64) (.var 13) (.imm 4) (.call 418 [(.var 1), (.var 0)]
  (.let2 (.add .w64) (.var 29) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .eq .w32) (.var 14) (.imm
  25) (.jnz (.var 0) (.let1 .id (.var 31) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 3) (.var 0) (.let2 .and (.var 14) (.imm 1) (.store 4 (.var 0) (.var 1) (.ret [(.imm
  1)])))))) (.let2 (.cmp .eq .w32) (.var 15) (.imm 26) (.jnz (.var 0) (.let1 .id (.var 32) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 4) (.var 0) (.let1 .id (.var 15) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 7) (.var 0) (.load 4 (.var 0) (.call 425
  [(.var 0)] (.store 4 (.var 0) (.var 5) (.ret [(.imm 1)])))))))))) (.let2 (.cmp .eq .w32) (.var
  16) (.imm 27) (.jnz (.var 0) (.let1 .id (.var 13) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 5) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 13) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.load 4 (.var 0) (.call 424 [(.var 42), (.var 4),
  (.var 0)] (.let2 (.add .w64) (.var 43) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var
  0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 45) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm
  1)])))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 17) (.imm 28) (.jnz (.var 0) (.let1 .id (.var
  14) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 14) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 10) (.var 0)
  (.load 4 (.var 0) (.call 427 [(.var 43), (.var 4), (.var 0)] (.let2 (.add .w64) (.var 44) (.imm
  120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let1 .id (.var 46) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0)
  (.store 4 (.var 6) (.var 0) (.ret [(.imm 1)])))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 18)
  (.imm 29) (.jnz (.var 0) (.let1 .id (.var 15) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 7) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 15) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 11) (.var 0) (.load 4 (.var 0) (.call 428 [(.var 44), (.var 4), (.var
  0)] (.let2 (.add .w64) (.var 45) (.imm 120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0)
  (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 47) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 19) (.var 0) (.store 4 (.var 6) (.var 0) (.ret [(.imm
  1)])))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 19) (.imm 30) (.jnz (.var 0) (.let1 .id (.var
  16) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 8) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 16) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0)
  (.load 4 (.var 0) (.call 426 [(.var 45), (.var 4), (.var 0)] (.let2 (.add .w64) (.var 46) (.imm
  120) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let1 .id (.var 48) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0)
  (.store 4 (.var 6) (.var 0) (.ret [(.imm 1)])))))))))))))))))) (.let2 (.cmp .eq .w32) (.var 20)
  (.imm 31) (.jnz (.var 0) (.let1 .id (.var 17) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 9) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 17) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 13) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 17) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0) (.load 4 (.var 0) (.call 429 [(.var
  50), (.var 8), (.var 4), (.var 0)] (.let2 (.add .w64) (.var 51) (.imm 120) (.load 4 (.var 0)
  (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 53)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 25) (.var 0) (.store 4 (.var 6)
  (.var 0) (.ret [(.imm 1)])))))))))))))))))))))) (.group [(.call 475 [(.var 38), (.var 37)] (.ret
  [(.var 0)]))] (.let2 (.cmp .ule .w32) (.var 21) (.imm 6) (.jnz (.var 0) (.jump 0 []) (.let2 (.cmp
  .eq .w32) (.var 22) (.imm 10) (.jnz (.var 0) (.jump 0 []) (.let2 (.cmp .eq .w32) (.var 23) (.imm
  17) (.jnz (.var 0) (.jump 0 []) (.let2 (.cmp .eq .w32) (.var 24) (.imm 22) (.jnz (.var 0) (.jump
  0 []) (.let2 (.cmp .eq .w32) (.var 25) (.imm 23) (.jnz (.var 0) (.jump 0 []) (.let2 (.cmp .eq
  .w32) (.var 26) (.imm 24) (.jnz (.var 0) (.jump 0 []) (.group [(.call 477 [(.var 44), (.var 43)]
  (.ret [(.var 0)]))] (.let2 (.cmp .eq .w32) (.var 27) (.imm 8) (.jnz (.var 0) (.jump 0 []) (.let2
  (.cmp .eq .w32) (.var 28) (.imm 9) (.jnz (.var 0) (.jump 0 []) (.let2 (.cmp .eq .w32) (.var 29)
  (.imm 16) (.jnz (.var 0) (.jump 0 []) (.call 476 [(.var 47), (.var 46)] (.ret [(.var
  0)]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

public theorem ok_478 : UTblOkAt kbRawMod kbSigs 0 478 (.leaf uf_478) :=
  utbl_leaf_of_bb_src (localIdx := 3)
    mem_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `bv_eval_program` (id 479, `Src.Driver[4]`). -/
@[expose] public noncomputable def uf_479 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 84) (.load 4 (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0)
  (.var 1) (.jnz (.var 0) (.call 478 [(.var 4), (.var 1)] (.jnz (.var 0) (.let2 (.add .w32) (.var
  2) (.imm 1) (.jump 0 [(.var 0)])) (.ret [(.imm 0)]))) (.ret [(.imm 1)])))] (.jump 0 [(.imm
  0)]))))

public theorem ok_479 : UTblOkAt kbRawMod kbSigs 0 479 (.leaf uf_479) :=
  utbl_leaf_of_bb_src (localIdx := 4)
    mem_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `bv_init_workspace` (id 480, `Src.Driver[5]`). -/
@[expose] public noncomputable def uf_480 : UFlat :=
  (.let2 (.cmp .ult .w64) (.var 1) (.imm 128) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 418 [(.var
  1), (.imm 2)] (.call 418 [(.var 2), (.imm 3)] (.call 418 [(.var 3), (.imm 4)] (.call 418 [(.var
  4), (.imm 5)] (.call 419 [(.var 5), (.var 3)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w64) (.var 1) (.imm 1) (.let1 (.trunc .w32) (.var 0)
  (.let1 .id (.var 7) (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2
  (.add .w64) (.var 0) (.imm 7) (.let1 (.not .w64) (.imm 7) (.let2 .and (.var 1) (.var 0) (.let1
  .id (.var 12) (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add
  .w64) (.var 0) (.imm 7) (.let1 (.not .w64) (.imm 7) (.let2 .and (.var 1) (.var 0) (.let2 (.add
  .w64) (.imm 128) (.var 6) (.let2 (.add .w64) (.var 0) (.var 1) (.let2 (.cmp .ule .w64) (.var 24)
  (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w64) (.var 25) (.var 1) (.let2 (.cmp .ult
  .w64) (.var 0) (.imm 64) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w64) (.var 27) (.var 3)
  (.let1 (.sext .w32 .w64) (.imm 5) (.let2 (.lshr .w64) (.var 1) (.var 0) (.group [(.let1 .id (.var
  21) (.let2 (.cmp .uge .w64) (.var 0) (.var 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 (.sext .w32
  .w64) (.imm 3) (.let2 (.shl .w64) (.var 3) (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.lshr .w64) (.var 8) (.var 0) (.group [(.group [(.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.shl
  .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 5) (.var 0) (.let2 (.cmp .ult .w64) (.var 13)
  (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 43) (.var 18) (.let2 (.add
  .w64) (.var 0) (.var 8) (.let2 (.add .w64) (.var 0) (.var 4) (.let2 (.add .w64) (.var 46) (.var
  45) (.let2 (.sub .w64) (.var 0) (.var 1) (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.lshr .w64)
  (.var 1) (.var 0) (.group [(.store 8 (.var 51) (.var 52) (.let2 (.add .w64) (.var 51) (.var 50)
  (.let2 (.add .w64) (.var 53) (.imm 8) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 54)
  (.imm 16) (.store 8 (.var 52) (.var 0) (.let2 (.add .w64) (.var 54) (.imm 128) (.let2 (.add .w64)
  (.var 56) (.imm 40) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 56) (.imm 128) (.let2
  (.add .w64) (.var 0) (.var 40) (.let2 (.add .w64) (.var 59) (.imm 48) (.store 8 (.var 1) (.var 0)
  (.let2 (.add .w64) (.var 60) (.imm 56) (.store 8 (.var 14) (.var 0) (.let2 (.add .w64) (.var 61)
  (.imm 64) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 62) (.imm 72) (.store 8 (.imm 0)
  (.var 0) (.let2 (.add .w64) (.var 63) (.imm 80) (.store 4 (.var 59) (.var 0) (.let2 (.add .w64)
  (.var 64) (.imm 84) (.store 4 (.var 59) (.var 0) (.let2 (.add .w64) (.var 65) (.imm 88) (.store 4
  (.var 59) (.var 0) (.let2 (.add .w64) (.var 66) (.imm 92) (.store 4 (.var 59) (.var 0) (.let2
  (.add .w64) (.var 67) (.imm 112) (.store 4 (.imm 0) (.var 0) (.let1 (.trunc .w32) (.var 16)
  (.let2 (.add .w64) (.var 69) (.imm 116) (.store 4 (.var 1) (.var 0) (.let2 (.add .w64) (.var 70)
  (.imm 124) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 71) (.imm 40) (.load 8 (.var 0)
  (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 70) (.jnz (.var 0) (.let1 .id (.var 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 5) (.var 0) (.store 4 (.var 5) (.var 0)
  (.let1 .id (.var 4) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2
  (.add .w64) (.imm 8) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.call 418 [(.var 81), (.var
  0)] (.let2 (.add .w32) (.var 11) (.var 0) (.let2 (.add .w32) (.var 11) (.imm 1) (.jump 0 [(.var
  1), (.var 0)]))))))))))))) (.let1 (.trunc .w32) (.var 43) (.let2 (.sub .w64) (.var 37) (.imm 1)
  (.let1 (.trunc .w32) (.var 0) (.call 423 [(.var 79), (.var 34), (.var 2), (.var 33), (.var 0),
  (.var 67)] (.ret [(.imm 1)])))))))] (.jump 0 [(.imm 1), (.imm
  0)]))))))))))))))))))))))))))))))))))))))] (.let2 (.cmp .uge .w64) (.var 0) (.imm 4294967295)
  (.jnz (.var 0) (.jump 0 [(.imm 4294967294)]) (.jump 0 [(.var 1)]))))))))))))))))] (.let1 (.sext
  .w32 .w64) (.imm 3) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.cmp .ule .w64) (.var 0) (.var
  3) (.jnz (.var 0) (.let2 (.cmp .ult .w64) (.var 3) (.imm 1073741824) (.jnz (.var 0) (.let1 (.sext
  .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 5) (.var 0) (.jump 1 [(.var 0)]))) (.jump 0 [])))
  (.jump 0 []))))))] (.jump 0 [(.imm 1)])))))))))] (.let2 (.cmp .uge .w64) (.var 0) (.imm
  268435456) (.jnz (.var 0) (.let2 (.sub .w64) (.imm 268435456) (.imm 1) (.jump 0 [(.var 0)]))
  (.jump 0 [(.var 1)])))))))))))))))))))))))))))))))))))))

public theorem ok_480 : UTblOkAt kbRawMod kbSigs 0 480 (.leaf uf_480) :=
  utbl_leaf_of_bb_src (localIdx := 5)
    mem_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `bv_solve_bytes` (id 481, `Src.Driver[6]`). -/
@[expose] public noncomputable def uf_481 : UFlat :=
  (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .eq .w64)
  (.var 5) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .eq .w64) (.var 4) (.imm 0) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w64) (.imm 18446744073709551615) (.var 5) (.let2 (.cmp
  .ugt .w64) (.var 5) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 .and (.var 7) (.imm 7)
  (.let2 (.sub .w64) (.imm 8) (.var 0) (.let2 .and (.var 0) (.imm 7) (.let2 (.add .w64) (.var 0)
  (.imm 128) (.let2 (.cmp .ult .w64) (.var 10) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2
  (.add .w64) (.var 12) (.var 2) (.let2 (.sub .w64) (.var 12) (.var 3) (.call 421 [(.var 16), (.var
  15)] (.jnz (.var 0) (.call 480 [(.var 2), (.var 2), (.var 1), (.var 17)] (.jnz (.var 0) (.call
  479 [(.var 3)] (.jnz (.var 0) (.let2 (.add .w64) (.var 4) (.imm 48) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 6) (.imm 92) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 4) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0)
  (.imm 0) (.jnz (.var 0) (.ret [(.imm 20)]) (.let2 (.cmp .eq .w32) (.var 1) (.imm 1) (.jnz (.var
  0) (.store 8 (.imm 4780100766894805825) (.var 14) (.ret [(.imm 10)])) (.let2 (.add .w64) (.var
  14) (.imm 24) (.load 8 (.var 0) (.let2 (.add .w64) (.var 16) (.imm 100) (.load 4 (.var 0) (.let1
  .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add
  .w64) (.var 5) (.var 0) (.let2 (.add .w64) (.var 22) (.imm 64) (.store 8 (.var 1) (.var 0)
  (.group [(.store 8 (.imm 0) (.var 23) (.ret [(.imm 0)]))] (.let2 (.add .w64) (.var 23) (.imm 64)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 25) (.imm 8) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64)
  (.var 2) (.var 0) (.jnz (.var 0) (.jump 0 []) (.let2 (.add .w64) (.var 28) (.imm 100) (.load 4
  (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 31) (.imm 8) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 33) (.imm 64) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 2) (.var 0) (.let2 (.cmp
  .ugt .w64) (.var 5) (.var 0) (.jnz (.var 0) (.jump 0 []) (.call 433 [(.var 37), (.var 25)] (.call
  440 [(.var 37), (.var 25)] (.jnz (.var 0) (.let2 (.add .w64) (.var 38) (.imm 72) (.load 8 (.var
  0) (.let2 (.add .w64) (.var 40) (.imm 124) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.sub
  .w64) (.var 3) (.var 43) (.store 8 (.imm 0) (.var 44) (.call 417 [(.var 4), (.var 1), (.var 44),
  (.var 0), (.var 55)] (.ret [(.var 0)]))))))))) (.store 8 (.imm 0) (.var 38) (.ret [(.imm
  0)])))))))))))))))))))))))))))))))))))))))))))) (.store 8 (.imm 0) (.var 4) (.ret [(.imm 0)]))))
  (.store 8 (.imm 0) (.var 3) (.ret [(.imm 0)])))) (.store 8 (.imm 0) (.var 2) (.ret [(.imm
  0)])))))))))))))))))))))

public theorem ok_481 : UTblOkAt kbRawMod kbSigs 0 481 (.leaf uf_481) :=
  utbl_leaf_of_bb_src (localIdx := 6)
    mem_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

end LeanQbe.T.Examples.Bitblast.NvCdcl
