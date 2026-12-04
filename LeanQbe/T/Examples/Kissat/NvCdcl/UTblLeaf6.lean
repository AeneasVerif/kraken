/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.NvCdcl.Sigs
import LeanQbe.T.FlatLemmas

/-!
# Kissat `UTbl` Leaf Certification Partition 6 (`NvCdcl.UTblLeaf6`)

Certifies 17 pre-compiled `UFlat` leaves via `utbl_leaf_of_src` + `t_kernel_rfl`
(`0` `Kissat.Proof.*` imports, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full

public section

/-- `UFlat` for `kissat_enter_dense_mode_extended` (id 244, `Src.Dense[1]`). -/
@[expose] def uf_244 : UFlat :=
  (.group [(.let2 (.add .w64) (.var 1) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var
  0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 4) (.imm 1016) (.load 8
  (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 1)]) (.let2 (.add
  .w64) (.var 7) (.imm 512) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.call 120
  [(.var 10)] (.let2 (.cmp .ne .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.group
  [(.call 132 [(.var 12)] (.group [(.let2 (.add .w64) (.var 12) (.imm 1016) (.store 8 (.imm 1)
  (.var 0) (.ret [(.imm 1)])))] (.jnz (.var 11) (.let2 (.add .w64) (.var 12) (.imm 64) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 14) (.imm 112) (.load 8 (.var 0) (.let2 (.add .w64) (.var 16)
  (.imm 776) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var
  0) (.group [(.let2 (.add .w64) (.var 21) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .ult .w64)
  (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var
  9) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 6) (.imm 2) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 13) (.var 0) (.load 4 (.var 0) (.group [(.let1 (.trunc .w32)
  (.var 10) (.call 39 [(.var 32), (.var 0)] (.let1 .id (.var 0) (.jump 1 [(.var 0)]))))] (.let2
  .or (.imm 524288) (.imm 4194304) (.let2 .and (.var 5) (.var 0) (.let2 (.cmp .eq .w32) (.var 0)
  (.imm 0) (.jnz (.var 0) (.let2 (.cmp .uge .w32) (.var 3) (.imm 3) (.jnz (.var 0) (.group
  [(.group [(.jump 2 [])] (.jnz (.var 1) (.let2 (.mul .w64) (.var 16) (.imm 4) (.let2 (.add .w64)
  (.var 22) (.var 0) (.let2 .or (.var 12) (.imm 524288) (.store 4 (.var 0) (.var 1) (.let2 (.add
  .w64) (.var 40) (.imm 472) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 3) (.let1 .id
  (.var 12) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 45) (.imm 472) (.store 8
  (.var 1) (.var 0) (.group [(.jump 1 [(.var 9)])] (.let2 (.add .w64) (.var 46) (.imm 488) (.load
  8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 49)
  (.imm 488) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 52)
  (.imm 488) (.store 8 (.var 1) (.var 0) (.jump 0 [])))))) (.jump 0 []))))))))))))))))) (.group
  [(.let2 (.cmp .ult .w32) (.var 0) (.var 7) (.jnz (.var 0) (.let2 (.add .w64) (.var 18) (.imm 3)
  (.let1 .id (.var 2) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 27) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 14) (.imm 2147483647)
  (.let1 (.trunc .w32) (.var 25) (.call 47 [(.var 47), (.var 2), (.var 1), (.var 0), (.imm 2)]
  (.jnz (.var 0) (.let2 (.add .w32) (.var 10) (.imm 1) (.jump 0 [(.var 0)])) (.let2 (.add .w64)
  (.var 48) (.imm 760) (.store 8 (.imm 0) (.var 0) (.call 140 [(.var 49)] (.ret [(.imm
  0)])))))))))))))) (.jump 1 [(.var 1)])))] (.jump 0 [(.imm 0)]))))] (.group [(.let2 (.cmp .ult
  .w32) (.var 0) (.var 5) (.jnz (.var 0) (.let2 (.add .w64) (.var 16) (.imm 3) (.let1 .id (.var 2)
  (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 25) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.add .w32) (.var 7) (.imm 1) (.jump 1
  [(.var 0)]))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 24) (.jnz (.var 0)
  (.let1 .id (.var 2) (.let2 (.add .w64) (.var 32) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8)
  (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sgt
  .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 2 [(.imm 1), (.var 16)]) (.jump 0 [])))))))))
  (.jump 0 []))))))))))) (.jump 1 [(.imm 0), (.var 1)])))] (.jump 0 [(.imm 0)]))) (.jump 0 [])))
  (.jump 0 []))))))))))))) (.jump 1 [])))))] (.jump 0 [(.imm 0)])))))))))) (.jump 0 []))))] (.jnz
  (.var 2) (.call 140 [(.var 12)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 2) (.jnz (.var 0) (.let2
  (.add .w64) (.var 14) (.imm 1024) (.store 8 (.imm 1) (.var 0) (.ret [(.imm 0)]))) (.call 119
  [(.var 14)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.let2 (.add .w64) (.var 16)
  (.imm 1024) (.store 8 (.imm 1) (.var 0) (.ret [(.imm 0)]))) (.call 120 [(.var 16)] (.let2 (.cmp
  .ne .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 18) (.imm
  512) (.store 8 (.imm 0) (.var 0) (.jump 0 [])))))))))))) (.jump 0 [])))))))))))))))))] (.let2
  (.add .w64) (.var 1) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.call 66 [(.var 4), (.imm 0)] (.jump 0 [])) (.jump 0 []))))))

theorem ok_244 : UTblOkAt kissatModule kissatSigs 0 244 (.leaf uf_244) :=
  utbl_leaf_of_src (localIdx := 1) mem_of_Dense rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_enter_dense_mode` (id 245, `Src.Dense[2]`). -/
@[expose] def uf_245 : UFlat :=
  (.call 244 [(.var 0), (.imm 1)] (.ret [(.var 0)]))

theorem ok_245 : UTblOkAt kissatModule kissatSigs 0 245 (.leaf uf_245) :=
  utbl_leaf_of_src (localIdx := 2) mem_of_Dense rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_resume_sparse_nosort` (id 246, `Src.Dense[3]`). -/
@[expose] def uf_246 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 1016) (.store 8 (.imm 0) (.var 0) (.group [(.ret [(.imm 1)])]
  (.group [(.jnz (.imm 1) (.call 140 [(.var 1)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 2) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1024) (.store 8 (.imm 1) (.var 0) (.ret [(.imm
  20)]))) (.let2 (.cmp .eq .w64) (.var 1) (.imm 3) (.jnz (.var 0) (.ret [(.imm 0)]) (.group
  [(.call 119 [(.var 4)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 6) (.imm 1024) (.store 8 (.imm 1) (.var 0) (.ret [(.imm 20)]))) (.let2 (.cmp .eq
  .w64) (.var 4) (.imm 0) (.jnz (.var 0) (.jump 2 []) (.jump 1 []))))))] (.let2 (.cmp .eq .w64)
  (.var 2) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 5) (.imm 512) (.store 8 (.imm 0) (.var
  0) (.jump 0 []))) (.jump 0 []))))))))) (.jump 1 []))] (.jump 0 [])))))

theorem ok_246 : UTblOkAt kissatModule kissatSigs 0 246 (.leaf uf_246) :=
  utbl_leaf_of_src (localIdx := 3) mem_of_Dense rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_congruence` (id 284, `Src.Congruence[31]`). -/
@[expose] def uf_284 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 928) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.imm
  256) (.jnz (.var 0) (.ret [(.imm 1)]) (.let2 (.cmp .eq .w64) (.var 3) (.imm 0) (.jnz (.var 0)
  (.ret [(.imm 1)]) (.let2 (.add .w64) (.var 5) (.imm 1136) (.store 8 (.imm 0) (.var 0) (.call 265
  [(.var 6), (.var 5)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 8) (.imm 1136) (.store 8 (.imm 0) (.var 0) (.ret [(.imm 20)]))) (.let2 (.add .w64) (.var
  8) (.imm 776) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1)
  (.var 0) (.let2 (.add .w64) (.var 12) (.imm 816) (.load 8 (.var 0) (.let2 (.add .w64) (.var 14)
  (.imm 864) (.load 8 (.var 0) (.let2 (.add .w64) (.var 16) (.imm 920) (.load 8 (.var 0) (.group
  [(.let2 (.cmp .ult .w64) (.var 0) (.var 7) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4)
  (.let2 (.add .w64) (.var 7) (.var 0) (.let1 (.trunc .w32) (.var 3) (.store 4 (.var 0) (.var 1)
  (.let2 (.add .w64) (.var 4) (.imm 1) (.jump 0 [(.var 0)])))))) (.group [(.let2 (.cmp .ult .w64)
  (.var 0) (.var 11) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var
  7) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0 [(.var
  0)]))))) (.let2 (.add .w64) (.var 22) (.imm 928) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 3) (.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.lshr .w64) (.var 1) (.var 0) (.group [(.call
  268 [(.var 28), (.imm 0), (.var 0), (.var 27)] (.group [(.let2 (.add .w64) (.var 30) (.imm 112)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 32) (.imm 64) (.load 8 (.var 0) (.group [(.group
  [(.group [(.group [(.group [(.group [(.let2 (.add .w64) (.var 41) (.imm 104) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 43) (.imm 120) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var
  0) (.var 34) (.jnz (.var 0) (.let2 (.shl .w64) (.var 1) (.imm 1) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.shl
  .w64) (.var 6) (.imm 1) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 12) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.group [(.let2
  (.add .w64) (.var 12) (.imm 1) (.jump 1 [(.var 0)]))] (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 7) (.var 1) (.group [(.let2 (.cmp .ult .w64) (.var 1)
  (.var 2) (.jnz (.var 0) (.let2 (.mul .w64) (.var 2) (.imm 4) (.let2 (.add .w64) (.var 19) (.var
  0) (.load 4 (.var 0) (.group [(.jump 1 [(.var 1), (.var 0)])] (.let2 .and (.var 0) (.imm
  2147483648) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 6)
  (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0) (.store 4 (.var 4) (.var 0) (.let2 (.add .w64)
  (.var 8) (.imm 1) (.let2 (.add .w64) (.var 10) (.imm 1) (.jump 0 [(.var 0), (.var 1)]))))))
  (.let2 (.add .w64) (.var 7) (.imm 2) (.jump 0 [(.var 0), (.var 7)]))))))))) (.let2 (.shl .w64)
  (.var 17) (.imm 1) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 23) (.var 0) (.let2 (.sub .w64) (.var 5) (.var 15) (.let1 (.trunc .w32)
  (.var 0) (.store 4 (.var 0) (.var 2) (.group [(.jump 2 [])] (.let2 (.cmp .ult .w64) (.var 7)
  (.var 9) (.jnz (.var 0) (.let2 (.add .w64) (.var 70) (.imm 464) (.load 8 (.var 0) (.let2 (.sub
  .w64) (.var 12) (.var 10) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 74)
  (.imm 464) (.store 8 (.var 1) (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 16) (.jnz
  (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 33) (.var 0) (.store 4
  (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0)]))))) (.jump
  1 [(.var 1)])))] (.jump 0 [(.var 13)])))))))) (.jump 0 [(.var 8)])))))))))))))] (.jump 0 [(.var
  8), (.var 8)]))) (.jump 0 []))))))))))))))) (.group [(.jnz (.var 6) (.group [(.let2 (.cmp .ult
  .w64) (.var 0) (.var 38) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64)
  (.var 34) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0
  [(.var 0)]))))) (.let2 (.add .w64) (.var 49) (.imm 1144) (.store 8 (.imm 0) (.var 0) (.let2
  (.add .w64) (.var 50) (.imm 1136) (.store 8 (.imm 0) (.var 0) (.ret [(.imm 20)])))))))] (.jump 0
  [(.imm 0)])) (.call 276 [(.var 47), (.var 46)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz
  (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 40) (.jnz (.var 0) (.let2 (.mul .w64)
  (.var 1) (.imm 4) (.let2 (.add .w64) (.var 36) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add
  .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0)]))))) (.let2 (.add .w64) (.var 51) (.imm 1144)
  (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 52) (.imm 1136) (.store 8 (.imm 0) (.var 0)
  (.ret [(.imm 20)])))))))] (.jump 0 [(.imm 0)])) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var
  40) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 36) (.var 0)
  (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0)]))))) (.let2
  (.add .w64) (.var 51) (.imm 1144) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 52) (.imm
  1136) (.store 8 (.imm 0) (.var 0) (.group [(.ret [(.var 0)])] (.let2 (.add .w64) (.var 53) (.imm
  1024) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm
  20)]) (.jump 0 [(.imm 1)]))))))))))))] (.jump 0 [(.imm 0)]))))))] (.let2 (.add .w64) (.var 47)
  (.imm 464) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 2) (.let2 (.add .w64) (.var 50)
  (.imm 40) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.call 46
  [(.var 53)] (.jump 0 [])) (.jump 0 [])))))))))))] (.jump 0 [(.imm 0)]))))))] (.jnz (.var 0)
  (.jump 0 [(.var 18), (.var 0)]) (.let2 (.cmp .ugt .w64) (.var 9) (.imm 0) (.jnz (.var 0) (.let2
  (.cmp .ule .w64) (.var 10) (.var 12) (.jnz (.var 0) (.let2 (.add .w64) (.var 41) (.imm 928)
  (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.var 13) (.group [(.group [(.let2 (.add .w64)
  (.var 45) (.imm 928) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.var 2) (.let2 (.sub .w64)
  (.var 0) (.var 18) (.group [(.group [(.let2 (.sub .w64) (.var 2) (.var 0) (.let2 (.sub .w64)
  (.var 0) (.var 1) (.let2 (.sub .w64) (.var 0) (.var 2) (.let2 (.sub .w64) (.var 0) (.imm 8)
  (.group [(.group [(.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 1) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 9) (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 41) (.var
  0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 4) (.imm 1) (.jump 0 [(.var
  0)])))))) (.let2 (.add .w64) (.var 57) (.imm 1144) (.store 8 (.imm 0) (.var 0) (.let2 (.mul
  .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 41) (.var 0) (.let1 (.trunc .w32) (.var 10)
  (.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 7) (.imm 1) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 45) (.var 0) (.let1 (.trunc .w32) (.var 13) (.store 4 (.var 0)
  (.var 1) (.let2 (.add .w64) (.var 11) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 49) (.var 0) (.let1 (.trunc .w32) (.var 16) (.store 4 (.var 0) (.var 1) (.let2 (.add
  .w64) (.var 15) (.imm 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 53) (.var
  0) (.let1 (.trunc .w32) (.var 19) (.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 19) (.imm
  4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 57) (.var 0) (.store 4 (.imm 0)
  (.var 0) (.let2 (.add .w64) (.var 22) (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 60) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 25) (.imm 6)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 63) (.var 0) (.let1 (.trunc .w32)
  (.var 34) (.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 29) (.imm 7) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 67) (.var 0) (.let1 (.trunc .w32) (.var 31) (.store 4
  (.var 0) (.var 1) (.group [(.jump 8 [(.var 32), (.var 0)])] (.call 273 [(.var 87), (.var 57),
  (.var 33), (.var 86)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.jump 0 [(.imm
  1)]) (.jump 0 [(.var 50)]))))))))))))))))))))))))))))))))))))))))))))))] (.jump 0 [(.imm 0)]))]
  (.let2 (.cmp .ult .w64) (.var 0) (.var 25) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 2) (.var 0) (.let2 (.cmp .ule .w64) (.var 0) (.var 13) (.jnz (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 5) (.var 0) (.jump 1 [(.var 0)])))
  (.jump 0 []))))) (.jump 0 []))))] (.jump 0 [(.imm 64)]))))))] (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.cmp .ule .w64) (.var 0) (.imm 2097152) (.jnz (.var
  0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 4) (.var 0) (.let2 (.cmp .ult
  .w64) (.var 0) (.var 43) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64)
  (.var 7) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 16) (.let2 (.cmp .ule .w64) (.var 0) (.var
  10) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 11) (.var 0)
  (.jump 1 [(.var 0)]))) (.jump 0 [])))))) (.jump 0 []))))) (.jump 0 []))))))] (.jump 0 [(.imm
  16)]))))))] (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.cmp .ule .w64) (.var 0) (.var 2) (.jnz
  (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.imm 8388608) (.jnz (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 1) (.let2 (.shl .w64) (.var 4) (.var 0) (.jump 1 [(.var 0)]))) (.jump 0 []))) (.jump 0
  [])))))] (.jump 0 [(.imm 64)]))))) (.jump 0 [(.var 20), (.var 2)]))) (.jump 0 [(.var 19), (.var
  1)])))))] (.jnz (.var 0) (.jump 0 [(.var 0)]) (.let2 (.add .w64) (.var 38) (.imm 152) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 40) (.imm 144) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var
  2) (.var 0) (.jnz (.var 0) (.call 249 [(.var 43)] (.jnz (.var 0) (.jump 0 [(.var 6)]) (.jump 0
  [(.imm 1)]))) (.jump 0 [(.var 5)])))))))))] (.jnz (.var 0) (.jump 0 [(.var 0)]) (.call 266
  [(.var 37)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump
  0 [(.var 2)]))))))] (.let2 (.add .w64) (.var 36) (.imm 152) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 38) (.imm 144) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0)
  (.call 249 [(.var 41)] (.jnz (.var 0) (.jump 0 [(.imm 0)]) (.jump 0 [(.imm 1)]))) (.jump 0
  [(.imm 0)]))))))))] (.let2 (.add .w64) (.var 36) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .ult
  .w64) (.var 3) (.var 0) (.jnz (.var 0) (.jnz (.var 3) (.let2 (.mul .w64) (.var 4) (.imm 4)
  (.let2 (.add .w64) (.var 8) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 7) (.imm 2)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0) (.load 4 (.var 0)
  (.let1 (.trunc .w32) (.var 11) (.call 39 [(.var 47), (.var 0)] (.let1 .id (.var 0) (.group
  [(.jump 2 [(.var 1), (.var 0)])] (.let2 .and (.var 7) (.imm 524288) (.let2 (.cmp .eq .w32) (.var
  0) (.imm 0) (.jnz (.var 0) (.let2 (.cmp .uge .w32) (.var 5) (.imm 3) (.jnz (.var 0) (.group
  [(.group [(.jump 2 [(.var 1)])] (.jnz (.var 1) (.let2 (.mul .w64) (.var 19) (.imm 4) (.let2
  (.add .w64) (.var 23) (.var 0) (.let2 .or (.var 14) (.imm 524288) (.store 4 (.var 0) (.var 1)
  (.let2 (.add .w64) (.var 57) (.imm 472) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 3)
  (.let1 .id (.var 14) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 62) (.imm
  472) (.store 8 (.var 1) (.var 0) (.jump 0 [(.var 27), (.var 9)])))))))))))) (.let2 .and (.var 8)
  (.imm 2147483647) (.group [(.jump 1 [(.var 1), (.var 0)])] (.group [(.let2 (.cmp .ult .w32)
  (.var 0) (.var 10) (.jnz (.var 0) (.let2 (.add .w64) (.var 22) (.imm 3) (.let1 .id (.var 2)
  (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 29) (.var 0) (.load 4 (.var 0) (.let1 (.trunc .w32) (.var 28) (.call 47 [(.var 64), (.var
  1), (.var 9), (.var 0), (.imm 2)] (.jnz (.var 0) (.let2 (.add .w32) (.var 9) (.imm 1) (.jump 0
  [(.var 0)])) (.let2 (.add .w64) (.var 65) (.imm 760) (.store 8 (.imm 0) (.var 0) (.jump 1 [(.imm
  0), (.var 10)])))))))))))) (.jump 1 [(.var 21), (.var 1)])))] (.jump 0 [(.imm 0)]))))))] (.group
  [(.let2 (.cmp .ult .w32) (.var 0) (.var 7) (.jnz (.var 0) (.let2 (.add .w64) (.var 19) (.imm 3)
  (.let1 .id (.var 2) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 26) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.add .w32) (.var 7)
  (.imm 1) (.jump 1 [(.var 0)]))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 49)
  (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 29) (.var 0) (.load 1 (.var 0)
  (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1)
  (.let2 (.cmp .sgt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 2 [(.imm 1), (.var 16)]) (.jump
  0 []))))))))) (.jump 0 []))))))))))) (.jump 1 [(.imm 0), (.var 1)])))] (.jump 0 [(.imm 0)])))
  (.jump 0 [(.var 16)]))) (.jump 0 [(.var 15)]))))))))))))))) (.jump 0 [])) (.jump 0 []))))))]
  (.jump 0 [(.imm 0), (.imm 1)]))))))] (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64) (.var
  2) (.var 0) (.let2 (.cmp .ule .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let1 (.trunc .w32) (.var
  3) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64) (.var 6) (.var 0) (.let1 (.trunc .w32)
  (.var 0) (.call 283 [(.var 36), (.var 3), (.var 0), (.var 35)] (.let1 .id (.var 0) (.jump 0
  [(.var 0)]))))))) (.jump 0 [(.var 3)])))))))] (.let2 (.cmp .ugt .w64) (.var 0) (.imm 67108863)
  (.jnz (.var 0) (.jump 0 [(.imm 67108863)]) (.jump 0 [(.var 1)])))))))))))] (.jump 0 [(.imm
  0)]))))] (.jump 0 [(.imm 0)])))))))))))))))))))))))

theorem ok_284 : UTblOkAt kissatModule kissatSigs 0 284 (.leaf uf_284) :=
  utbl_leaf_of_src (localIdx := 31) mem_of_Congruence rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kitten_max_vars` (id 285, `Src.Kitten[0]`). -/
@[expose] def uf_285 : UFlat :=
  (.let2 (.cmp .ult .w64) (.var 0) (.imm 24576) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .uge
  .w64) (.var 1) (.imm 524288) (.jnz (.var 0) (.ret [(.imm 8192)]) (.let2 (.sub .w64) (.var 2)
  (.imm 1312) (.let2D .udiv (.var 0) (.imm 45) (.let2 .and (.var 0) (.imm 18446744073709551552)
  (.let2 (.cmp .ult .w64) (.var 0) (.imm 512) (.jnz (.var 0) (.ret [(.imm 512)]) (.let2 (.cmp .ugt
  .w64) (.var 1) (.imm 8192) (.jnz (.var 0) (.ret [(.imm 8192)]) (.ret [(.var 2)]))))))))))))

theorem ok_285 : UTblOkAt kissatModule kissatSigs 0 285 (.leaf uf_285) :=
  utbl_leaf_of_src (localIdx := 0) mem_of_Kitten rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_sweep` (id 318, `Src.Sweep[19]`). -/
@[expose] def uf_318 : UFlat :=
  (.let2 (.add .w64) (.var 2) (.imm 928) (.load 8 (.var 0) (.call 285 [(.var 0)] (.let2 (.cmp .eq
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 1)]) (.let2 (.cmp .eq .w64) (.var 5) (.imm
  0) (.jnz (.var 0) (.ret [(.imm 1)]) (.let2 (.cmp .eq .w64) (.var 5) (.imm 0) (.jnz (.var 0)
  (.ret [(.imm 1)]) (.let2 (.add .w64) (.var 8) (.imm 864) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 10) (.imm 776) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 1) (.jnz
  (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 5) (.var 0) (.store 4
  (.imm 0) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0)]))))) (.call 317
  [(.var 14), (.var 13), (.var 12)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.ret
  [(.imm 20)]) (.group [(.ret [(.var 0)])] (.let2 (.add .w64) (.var 16) (.imm 1024) (.load 8 (.var
  0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 20)]) (.jump 0 [(.imm
  1)])))))))))))] (.jump 0 [(.imm 0)])))))))))))))))

theorem ok_318 : UTblOkAt kissatModule kissatSigs 0 318 (.leaf uf_318) :=
  utbl_leaf_of_src (localIdx := 19) mem_of_Sweep rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_forward_flush_large` (id 320, `Src.Forward[1]`). -/
@[expose] def uf_320 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 776) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 4) (.imm 104) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 6) (.imm 120) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var
  0) (.var 5) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 2) (.var
  0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 7) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 8) (.var 0)
  (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 14) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.group [(.let2 (.add .w64) (.var 14)
  (.imm 1) (.jump 1 [(.var 0)]))] (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2
  (.add .w64) (.var 8) (.var 1) (.group [(.let2 (.cmp .ult .w64) (.var 1) (.var 2) (.jnz (.var 0)
  (.let2 (.mul .w64) (.var 2) (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0) (.load 4 (.var 0)
  (.let2 (.add .w64) (.var 5) (.imm 1) (.group [(.jump 1 [(.var 1), (.var 0)])] (.let2 .and (.var
  1) (.imm 2147483648) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.mul .w64)
  (.var 7) (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0) (.store 4 (.var 5) (.var 0) (.let2 (.add
  .w64) (.var 9) (.imm 1) (.jump 0 [(.var 5), (.var 0)]))))) (.group [(.jump 1 [(.var 0), (.var
  8)])] (.let2 (.cmp .ult .w64) (.var 2) (.var 9) (.jnz (.var 0) (.let2 (.add .w64) (.var 3) (.imm
  1) (.jump 0 [(.var 0)])) (.jump 0 [(.var 3)])))))))))))) (.group [(.let2 (.cmp .ult .w64) (.var
  0) (.var 4) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 23)
  (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0
  [(.var 0)]))))) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 22) (.var 0) (.let2
  (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 28)
  (.var 0) (.let2 (.sub .w64) (.var 8) (.var 19) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0)
  (.var 2) (.let2 (.add .w64) (.var 37) (.imm 464) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 14)
  (.var 12) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 41) (.imm 464) (.store 8
  (.var 1) (.var 0) (.jump 2 [])))))))))))))))))] (.jump 0 [(.var 1)]))))] (.jump 0 [(.var 9),
  (.var 9)]))) (.jump 0 []))))))))))))))))) (.group [(.ret [])] (.let2 (.add .w64) (.var 10) (.imm
  464) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 2) (.let2 (.add .w64) (.var 13) (.imm
  40) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.call 46 [(.var
  16)] (.jump 0 [])) (.jump 0 [])))))))))))] (.jump 0 [(.imm 0)]))))))))))

theorem ok_320 : UTblOkAt kissatModule kissatSigs 0 320 (.leaf uf_320) :=
  utbl_leaf_of_src (localIdx := 1) mem_of_Forward rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_forward_dense_roundtrip` (id 321, `Src.Forward[2]`). -/
@[expose] def uf_321 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 776) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.ret []) (.call 320 [(.var 5)] (.let2 (.add .w64) (.var 5) (.imm 504) (.load 8 (.var 0) (.let2
  (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 8) (.imm 40)
  (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret []) (.let2 (.add
  .w64) (.var 11) (.imm 104) (.load 8 (.var 0) (.let2 (.add .w64) (.var 13) (.imm 120) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 15) (.imm 64) (.load 8 (.var 0) (.let2 (.add .w64) (.var 17)
  (.imm 808) (.load 8 (.var 0) (.let2 (.add .w64) (.var 19) (.imm 920) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 21) (.imm 928) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.lshr .w64) (.var 1) (.var 0) (.group [(.group [(.jnz (.var 1) (.call 132 [(.var 28)] (.ret
  [])) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 3) (.jnz (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 1) (.let2 (.shl .w64) (.var 2) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 12) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 6) (.imm 1) (.group [(.group
  [(.let2 (.sub .w64) (.var 0) (.var 8) (.group [(.jump 3 [(.var 1)])] (.let2 (.cmp .ugt .w64)
  (.var 0) (.imm 1) (.jnz (.var 0) (.group [(.jump 1 [])] (.let2 (.cmp .ult .w64) (.var 1) (.imm
  32) (.jnz (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 3) (.jnz (.var 0) (.let2
  (.add .w64) (.var 13) (.var 1) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1)
  (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 26) (.var 0) (.load 4 (.var 0) (.group [(.group [(.let2 (.add .w64) (.var 21) (.var
  0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64)
  (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 34) (.var 0)
  (.store 4 (.var 7) (.var 0) (.let2 (.add .w64) (.var 15) (.imm 1) (.jump 2 [(.var 0)])))))))))]
  (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 22) (.var 1)
  (.let2 (.sub .w64) (.var 0) (.imm 1) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var
  1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 36) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32) (.var 0) (.var 10)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 31) (.var 10) (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 44) (.var 0) (.let2 (.add .w64) (.var 37) (.var 16) (.let2
  (.sub .w64) (.var 0) (.imm 1) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1)
  (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 51) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 8) (.let2 (.sub .w64) (.var
  24) (.imm 1) (.jump 1 [(.var 0)]))))))))))))))))) (.jump 0 []))))))))))) (.jump 0 []))))] (.jump
  0 [(.var 8)]))))))))) (.jump 1 [])))] (.jump 0 [(.imm 1)])) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.lshr .w64) (.var 3) (.var 0) (.group [(.let2 (.cmp .ugt .w64) (.var 0) (.imm 1) (.jnz
  (.var 0) (.group [(.group [(.jump 2 [(.var 3), (.var 2)])] (.group [(.let1 (.sext .w32 .w64)
  (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.cmp
  .ult .w64) (.var 0) (.var 5) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64)
  (.var 5) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 27) (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var
  0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 40) (.var 0) (.load 4
  (.var 0) (.group [(.let2 (.add .w64) (.var 36) (.var 16) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 49) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ult
  .w32) (.var 0) (.var 7) (.jnz (.var 0) (.let2 (.add .w64) (.var 44) (.var 24) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 57) (.var 0) (.store 4 (.var 14) (.var 0)
  (.let2 (.add .w64) (.var 50) (.var 15) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64)
  (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 63) (.var 0) (.store 4 (.var 13) (.var 0) (.jump 1 [(.var
  21)]))))))))))))))) (.jump 2 [(.var 24)]))))))))))] (.let2 (.add .w64) (.var 7) (.imm 1) (.let2
  (.cmp .ult .w64) (.var 0) (.var 17) (.jnz (.var 0) (.let2 (.add .w64) (.var 36) (.var 9) (.let2
  (.add .w64) (.var 0) (.imm 1) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1)
  (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 50) (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [(.var 1), (.var 0)])] (.let2 (.cmp
  .ugt .w32) (.var 0) (.var 10) (.jnz (.var 0) (.let2 (.add .w64) (.var 18) (.imm 1) (.jump 0
  [(.var 0), (.var 2)])) (.jump 0 [(.var 18), (.var 11)])))))))))))) (.jump 0 [(.var 9), (.var
  2)]))))))))))))))) (.jump 1 [(.var 4)]))))))] (.jump 0 [(.var 0)])))] (.let2 (.cmp .ugt .w64)
  (.var 2) (.imm 0) (.jnz (.var 0) (.let2 (.sub .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0), (.var
  3), (.var 0)])) (.let2 (.sub .w64) (.var 2) (.imm 1) (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.shl .w64) (.var 19) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0) (.load 4 (.var 0) (.let1 (.sext .w32 .w64) (.imm
  1) (.let2 (.shl .w64) (.var 25) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 36) (.var 0) (.let2 (.add .w64) (.var 29) (.var 11)
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var
  0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 42) (.var 0) (.load 4
  (.var 0) (.store 4 (.var 0) (.var 7) (.let2 (.add .w64) (.var 36) (.var 18) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 49) (.var 0) (.store 4 (.var 18) (.var 0)
  (.jump 0 [(.var 28), (.var 24), (.imm 0)]))))))))))))))))))))))))))))))) (.jump 1 [])))] (.jump
  0 [(.var 0), (.var 4)]))))))) (.jump 0 [])))))] (.let2 (.cmp .ult .w64) (.var 0) (.var 11) (.jnz
  (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 2) (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq
  .w32) (.var 0) (.var 8) (.jnz (.var 0) (.let2 (.add .w64) (.var 7) (.imm 1) (.jump 1 [(.var
  0)])) (.jump 0 [])))))))) (.jump 0 []))))] (.jump 0 [(.var 0)])))))))) (.group [(.let2 (.cmp
  .ult .w64) (.var 0) (.var 27) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl
  .w64) (.var 2) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 22) (.var
  0) (.store 4 (.imm 0) (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 6)
  (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 27) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 10) (.imm 1)
  (.jump 0 [(.var 0)]))))))))))))) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64)
  (.var 35) (.imm 56) (.store 8 (.imm 1) (.var 0) (.let2 (.add .w64) (.var 36) (.imm 464) (.store
  8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 37) (.imm 504) (.store 8 (.var 12) (.var 0) (.group
  [(.ret [])] (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 13) (.jnz (.var 0) (.let1 (.sext
  .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 2) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 22) (.var 0) (.load 4 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.shl .w64) (.var 7) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm
  2147483647) (.let2 .or (.var 0) (.imm 2147483648) (.call 47 [(.var 53), (.var 8), (.var 0),
  (.imm 0), (.imm 1)] (.jnz (.var 0) (.let2 .and (.var 9) (.imm 2147483647) (.let2 .or (.var 0)
  (.imm 2147483648) (.call 47 [(.var 56), (.var 5), (.var 0), (.imm 0), (.imm 1)] (.jnz (.var 0)
  (.let2 (.add .w64) (.var 18) (.imm 1) (.jump 0 [(.var 0)])) (.let2 (.add .w64) (.var 57) (.imm
  760) (.store 8 (.imm 1) (.var 0) (.jump 1 [(.var 19)]))))))) (.let2 (.add .w64) (.var 54) (.imm
  760) (.store 8 (.imm 1) (.var 0) (.jump 1 [(.var 16)])))))))))))))))))) (.jump 1 [(.var 1)])))]
  (.jump 0 [(.imm 0)])))))))))))))))] (.jump 0 [(.imm 0)]))))] (.jump 0 [(.imm 0)])))] (.let2
  (.cmp .ult .w64) (.var 0) (.var 24) (.jnz (.var 0) (.jnz (.var 2) (.jump 0 []) (.let1 (.sext
  .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 2) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 19) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 8) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 26) (.var 0) (.load 4 (.var 0) (.let1 .id
  (.var 0) (.group [(.let2 (.add .w64) (.var 16) (.imm 1) (.jump 2 [(.var 2), (.var 1), (.var
  0)]))] (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 26)
  (.var 15) (.load 1 (.var 0) (.let2 (.add .w64) (.var 10) (.var 3) (.group [(.group [(.let2 (.cmp
  .ult .w64) (.var 0) (.var 4) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add
  .w64) (.var 37) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 4) (.imm 1) (.group [(.jump
  1 [(.var 0)])] (.let2 .and (.var 1) (.imm 2147483648) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0)
  (.jnz (.var 0) (.let2 .and (.var 3) (.imm 2147483647) (.group [(.jump 1 [(.var 3)])] (.let1 .id
  (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 55) (.jnz (.var 0) (.let1 .id (.var 2) (.let2
  (.add .w64) (.var 42) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.jump 0
  []))))) (.jump 0 [])))))) (.group [(.jump 1 [(.var 0)])] (.let2 (.cmp .ult .w64) (.var 2) (.var
  11) (.jnz (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0)])) (.jump 0 [(.var
  3)])))))))))))) (.jump 2 [(.var 4), (.var 3)])))] (.jump 0 [(.var 14)]))] (.group [(.let2 (.cmp
  .ult .w64) (.var 0) (.var 2) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add
  .w64) (.var 35) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 4) (.imm 1) (.group [(.jump
  1 [(.var 2), (.var 0)])] (.let2 .and (.var 1) (.imm 2147483648) (.let2 (.cmp .ne .w32) (.var 0)
  (.imm 0) (.jnz (.var 0) (.let2 .and (.var 3) (.imm 2147483647) (.group [(.jump 1 [(.var 1),
  (.var 0), (.var 5)])] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 53) (.jnz (.var
  0) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 40) (.var 0) (.load 1 (.var 0) (.let1 (.trunc
  .w8) (.imm 0) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0)
  (.jnz (.var 0) (.let1 .id (.var 9) (.let2 (.add .w64) (.var 47) (.var 0) (.let1 (.trunc .w8)
  (.imm 1) (.store 1 (.var 0) (.var 1) (.group [(.jump 1 [(.var 1), (.var 0)])] (.let1 (.trunc
  .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 24) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp
  .sle .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.var 16) (.let2 (.add .w64) (.var 56)
  (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1
  (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sle .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id
  (.var 23) (.let2 (.cmp .ult .w64) (.var 52) (.var 0) (.jnz (.var 0) (.let2 (.cmp .ult .w64)
  (.var 34) (.var 56) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var
  36) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 64) (.var 0) (.let1
  (.trunc .w32) (.var 58) (.store 4 (.var 0) (.var 1) (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.shl .w64) (.var 41) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 70) (.var 0) (.store 4 (.var 36) (.var 0) (.let2 (.add .w64)
  (.var 45) (.imm 1) (.jump 0 [(.var 0), (.var 66)])))))))))))))) (.jump 4 [(.var 35), (.imm 1),
  (.var 29)]))) (.jump 0 [(.var 34), (.var 54)])))) (.jump 0 [(.var 32), (.var 52)])))))))))
  (.jump 0 [(.var 25), (.var 45)]))))))))))) (.jump 0 [(.var 18), (.var 38)]))))))))) (.jump 0
  [(.var 11), (.var 31)])))))) (.group [(.jump 1 [(.var 9), (.var 29), (.var 0)])] (.let2 (.cmp
  .ult .w64) (.var 2) (.var 9) (.jnz (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0 [(.var
  0)])) (.jump 0 [(.var 3)])))))))))))) (.jump 1 [(.var 2), (.var 22), (.var 1)])))] (.jump 0
  [(.var 20), (.var 11)])))))) (.jump 0 [(.var 17), (.var 16)])))))))))))))))))) (.jump 0 []))))]
  (.jump 0 [(.imm 0), (.imm 0), (.imm 0)])))))))))))))))))))))))))))))))

theorem ok_321 : UTblOkAt kissatModule kissatSigs 0 321 (.leaf uf_321) :=
  utbl_leaf_of_src (localIdx := 2) mem_of_Forward rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_factor_steps_cap` (id 383, `Src.Factor[0]`). -/
@[expose] def uf_383 : UFlat :=
  (.let2 (.cmp .uge .w64) (.var 0) (.imm 8192) (.jnz (.var 0) (.ret [(.imm 256)]) (.let2 (.cmp
  .uge .w64) (.var 1) (.imm 1024) (.jnz (.var 0) (.ret [(.imm 64)]) (.let2 (.cmp .uge .w64) (.var
  2) (.imm 256) (.jnz (.var 0) (.ret [(.imm 32)]) (.let2 (.cmp .uge .w64) (.var 3) (.imm 64) (.jnz
  (.var 0) (.ret [(.imm 8)]) (.ret [(.imm 0)])))))))))

theorem ok_383 : UTblOkAt kissatModule kissatSigs 0 383 (.leaf uf_383) :=
  utbl_leaf_of_src (localIdx := 0) mem_of_Factor rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_factor` (id 396, `Src.Factor[13]`). -/
@[expose] def uf_396 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 928) (.load 8 (.var 0) (.call 383 [(.var 0)] (.let2 (.add
  .w64) (.var 4) (.imm 776) (.load 8 (.var 0) (.let2 (.add .w64) (.var 6) (.imm 768) (.load 8
  (.var 0) (.let2 (.cmp .uge .w64) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 1)]) (.let2 (.cmp
  .eq .w32) (.var 5) (.imm 0) (.jnz (.var 0) (.ret [(.imm 1)]) (.let2 (.cmp .eq .w64) (.var 9)
  (.imm 0) (.jnz (.var 0) (.ret [(.imm 1)]) (.call 388 [(.var 11)] (.let2 (.add .w64) (.var 11)
  (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 57
  [(.var 14)] (.ret [(.imm 1)])) (.let2 (.add .w64) (.var 14) (.imm 1136) (.store 8 (.var 14)
  (.var 0) (.let2 (.add .w64) (.var 15) (.imm 776) (.load 8 (.var 0) (.let2 (.add .w64) (.var 17)
  (.imm 768) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var
  0) (.let2 (.add .w64) (.var 21) (.imm 408) (.load 8 (.var 0) (.let2 (.add .w64) (.var 23) (.imm
  864) (.load 8 (.var 0) (.let2 (.add .w64) (.var 25) (.imm 872) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 27) (.imm 800) (.load 8 (.var 0) (.let2 (.add .w64) (.var 29) (.imm 816) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 31) (.imm 64) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult
  .w64) (.var 0) (.var 13) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64)
  (.var 13) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add
  .w64) (.var 13) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.mul .w64) (.var 5) (.imm 4) (.let2
  (.add .w64) (.var 13) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 7)
  (.imm 1) (.jump 0 [(.var 0)]))))))))))) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 20)
  (.jnz (.var 0) (.group [(.let2 (.add .w64) (.var 2) (.imm 1) (.jump 1 [(.var 1), (.var 0)]))]
  (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 10) (.var 0) (.load 4 (.var 0)
  (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 7) (.var 0) (.let2 (.add .w64) (.var 12)
  (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1
  (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 (.sext
  .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 15) (.var 0) (.let1 (.trunc .w32) (.var 0) (.let2
  .or (.var 0) (.imm 1) (.group [(.group [(.jump 2 [(.var 0)])] (.let2 (.mul .w64) (.var 19) (.imm
  4) (.let2 (.add .w64) (.var 28) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 64) (.let2
  (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 .id (.var 6) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32) (.var
  0) (.imm 1) (.jnz (.var 0) (.let1 .id (.var 10) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 43) (.var 0) (.store 4 (.var 14) (.var 0) (.let1 .id (.var 14) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 44) (.var 0) (.store 4 (.var 16) (.var 0)
  (.call 385 [(.var 47), (.var 45), (.var 41), (.var 16)] (.let2 (.add .w32) (.var 16) (.imm 1)
  (.jump 0 [(.var 0)]))))))))))) (.jump 0 [(.var 10)]))))))) (.jump 0 [(.var 5)]))))))))] (.let2
  (.mul .w64) (.var 18) (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0) (.load 4 (.var 0) (.let2
  .and (.var 0) (.imm 32) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 .id (.var
  6) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.load 4 (.var 0)
  (.let2 (.cmp .ugt .w32) (.var 0) (.imm 1) (.jnz (.var 0) (.let1 .id (.var 29) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 42) (.var 0) (.store 4 (.var 14) (.var 0) (.let1 .id
  (.var 14) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 43) (.var 0) (.store 4
  (.var 35) (.var 0) (.call 385 [(.var 46), (.var 44), (.var 40), (.var 35)] (.let2 (.add .w32)
  (.var 35) (.imm 1) (.jump 0 [(.var 0)]))))))))))) (.jump 0 [(.var 29)]))))))) (.jump 0 [(.var
  24)])))))))))))) (.jump 0 [(.var 15)])))))))))) (.jump 0 [(.var 7)])))))))) (.group [(.group
  [(.let2 (.add .w64) (.var 39) (.imm 776) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 1) (.jnz
  (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0) (.store 4
  (.imm 0) (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0)
  (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 5) (.imm 1) (.jump 0 [(.var 0)]))))))))
  (.group [(.call 57 [(.var 45)] (.ret [(.imm 1)]))] (.let2 (.add .w64) (.var 45) (.imm 776)
  (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.var 30) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 48) (.imm 776) (.load 8 (.var 0) (.let2 (.add .w64) (.var 50) (.imm 376) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 52) (.imm 384) (.load 8 (.var 0) (.let2 (.add .w64) (.var 54) (.imm
  608) (.load 8 (.var 0) (.group [(.group [(.let2 (.add .w64) (.var 58) (.imm 640) (.store 8 (.var
  1) (.var 0) (.let2 (.add .w64) (.var 59) (.imm 616) (.load 8 (.var 0) (.let2 (.add .w64) (.var
  61) (.imm 624) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 62) (.imm 632) (.store 8
  (.var 5) (.var 0) (.jump 2 [])))))))))] (.let2 (.cmp .ult .w64) (.var 1) (.var 8) (.jnz (.var 0)
  (.let2 (.cmp .ult .w64) (.var 1) (.var 9) (.jnz (.var 0) (.let2 (.add .w64) (.var 2) (.imm 1)
  (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 8) (.var 0) (.let1 (.trunc .w32)
  (.var 2) (.store 4 (.var 0) (.var 1) (.let2 (.mul .w64) (.var 7) (.imm 4) (.let2 (.add .w64)
  (.var 13) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.jump 1 [(.var 0), (.var 7)]))))))))))
  (.jump 0 []))) (.jump 0 []))))] (.jump 0 [(.var 0), (.imm 0)])))))))))) (.jump 0 []))))))))]
  (.jump 0 [(.imm 0)]))))))] (.let2 (.cmp .ugt .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 40) (.imm 776) (.load 8 (.var 0) (.let2 (.add .w64) (.var 42) (.imm 768) (.load 8
  (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 45)
  (.imm 1136) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2
  (.add .w64) (.var 48) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 28) (.var 0) (.load 4 (.var 0) (.let2 (.sub .w32) (.var 16) (.imm 1) (.let1
  .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.store
  4 (.imm 4294967295) (.var 0) (.group [(.let2 (.lshr .w32) (.var 4) (.imm 1) (.group [(.let1 .id
  (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 34) (.var 0) (.load 4
  (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0)
  (.jump 3 [(.var 11)]) (.let1 .id (.var 7) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 40) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.var 10) (.let2 (.cmp .eq .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.jump 3 [(.var 17)]) (.let1 .id (.var 18) (.let2 (.add .w64)
  (.var 41) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var
  1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0)
  (.jump 3 [(.var 24)]) (.let1 .id (.var 20) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 53) (.var 0) (.let1 .id (.var 23) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 56) (.var 0) (.load 4 (.var 0) (.let1 (.not .w32) (.var 26) (.let2 .and (.var 1)
  (.var 0) (.store 4 (.var 0) (.var 6) (.let1 .id (.var 34) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 60) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ule .w32) (.var 0) (.imm
  1) (.jnz (.var 0) (.jump 3 [(.var 38)]) (.group [(.jump 4 [(.var 0)])] (.call 394 [(.var 94),
  (.var 39), (.var 77)] (.jnz (.var 0) (.let2 (.add .w64) (.var 95) (.imm 920) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 97) (.imm 112) (.load 8 (.var 0) (.let2 (.add .w64) (.var 99) (.imm
  928) (.load 8 (.var 0) (.call 383 [(.var 0)] (.let2 (.add .w64) (.var 102) (.imm 1144) (.load 8
  (.var 0) (.let1 (.trunc .w32) (.var 0) (.let2 (.add .w64) (.var 105) (.imm 776) (.load 8 (.var
  0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64)
  (.var 109) (.imm 808) (.load 8 (.var 0) (.let2 (.add .w64) (.var 111) (.imm 856) (.load 8 (.var
  0) (.let2 (.add .w32) (.var 8) (.imm 1) (.group [(.let2 (.cmp .ugt .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let2 (.sub .w32) (.var 1) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.load 4 (.var 0) (.let2 .xor (.var 0) (.imm 1)
  (.group [(.group [(.let2 (.add .w32) (.var 23) (.var 7) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.load 4 (.var 0) (.let2 (.mul .w32)
  (.imm 2) (.var 28) (.let2 (.add .w32) (.var 0) (.var 13) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 37) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.cmp
  .ult .w32) (.var 0) (.var 2) (.jnz (.var 0) (.let2 (.add .w32) (.var 9) (.var 1) (.let1 .id
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 45) (.var 0) (.load 4
  (.var 0) (.group [(.let2 (.add .w32) (.var 7) (.imm 1) (.jump 1 [(.var 1), (.var 0)]))] (.let2
  .and (.var 0) (.imm 2147483648) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2
  .and (.var 2) (.imm 2147483647) (.group [(.jump 1 [(.var 0)])] (.let1 .id (.var 0) (.let2 (.cmp
  .ult .w64) (.var 0) (.var 39) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 39)
  (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 1) (.let1 .id (.var 1)
  (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.cmp .ult .w64) (.var 19) (.var
  47) (.jnz (.var 0) (.let1 .id (.var 10) (.let2 (.add .w64) (.var 47) (.var 0) (.let1 (.trunc
  .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.let2 (.mul .w64) (.var 23) (.imm 4) (.let2 (.add
  .w64) (.var 48) (.var 0) (.store 4 (.var 15) (.var 0) (.let2 (.add .w64) (.var 25) (.imm 1)
  (.jump 0 [(.var 0)]))))))))) (.jump 0 [(.var 20)]))) (.jump 0 [(.var 19)]))))))))) (.jump 0
  [(.var 12)])))))) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 0) (.imm 2) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 50) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.cmp
  .ult .w32) (.var 0) (.var 2) (.jnz (.var 0) (.let1 .id (.var 10) (.let2 (.add .w64) (.var 0)
  (.imm 3) (.let1 .id (.var 3) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 60) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.add .w32)
  (.var 9) (.imm 1) (.jump 1 [(.var 1), (.var 0)]))] (.let2 (.cmp .ne .w32) (.var 0) (.var 39)
  (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.cmp .ult .w64) (.var 0) (.var 54) (.jnz (.var 0)
  (.let1 .id (.var 3) (.let2 (.add .w64) (.var 54) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8)
  (.imm 0) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz
  (.var 0) (.let2 (.cmp .ult .w64) (.var 19) (.var 62) (.jnz (.var 0) (.let1 .id (.var 11) (.let2
  (.add .w64) (.var 62) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.let2
  (.mul .w64) (.var 23) (.imm 4) (.let2 (.add .w64) (.var 63) (.var 0) (.store 4 (.var 16) (.var
  0) (.let2 (.add .w64) (.var 25) (.imm 1) (.jump 0 [(.var 0)]))))))))) (.jump 0 [(.var 20)])))
  (.jump 0 [(.var 19)]))))))))) (.jump 0 [(.var 12)])))) (.jump 0 [(.var 10)]))))))))))) (.jump 1
  [(.var 2)])))] (.jump 0 [(.var 14), (.imm 0)])))))))))))))))) (.jump 3 [(.var 2), (.var 21)])))]
  (.jump 0 [(.var 11), (.imm 0)])))))))))))))] (.let1 .id (.var 1) (.let2 (.cmp .ult .w64) (.var
  0) (.var 16) (.jnz (.var 0) (.let1 .id (.var 3) (.let2 (.add .w64) (.var 16) (.var 0) (.load 1
  (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq
  .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.cmp .ult .w64) (.var 9) (.var 24) (.jnz (.var 0)
  (.let1 .id (.var 11) (.let2 (.add .w64) (.var 24) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store
  1 (.var 0) (.var 1) (.let2 (.mul .w64) (.var 13) (.imm 4) (.let2 (.add .w64) (.var 25) (.var 0)
  (.store 4 (.var 16) (.var 0) (.let2 (.add .w64) (.var 15) (.imm 1) (.jump 0 [(.var 0)])))))))))
  (.jump 0 [(.var 10)]))) (.jump 0 [(.var 9)]))))))))) (.jump 0 [(.var 2)])))))] (.let1 .id (.var
  1) (.let2 (.cmp .ult .w64) (.var 0) (.var 15) (.jnz (.var 0) (.let1 .id (.var 3) (.let2 (.add
  .w64) (.var 15) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 1)
  (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.cmp .ult
  .w64) (.var 17) (.var 23) (.jnz (.var 0) (.let1 .id (.var 11) (.let2 (.add .w64) (.var 23) (.var
  0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.let2 (.mul .w64) (.var 21) (.imm
  4) (.let2 (.add .w64) (.var 24) (.var 0) (.store 4 (.var 16) (.var 0) (.let2 (.add .w64) (.var
  23) (.imm 1) (.jump 0 [(.var 0)]))))))))) (.jump 0 [(.var 18)]))) (.jump 0 [(.var 17)])))))))))
  (.jump 0 [(.var 10)]))))))))))) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 3) (.jnz (.var
  0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 7) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let2 (.add .w64) (.var 12) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.store 1
  (.var 0) (.var 1) (.let2 (.add .w64) (.var 7) (.imm 1) (.jump 0 [(.var 0)]))))))))) (.group
  [(.let2 (.cmp .ult .w64) (.var 0) (.var 6) (.jnz (.var 0) (.let1 .id (.var 2) (.let1 (.sext .w32
  .w64) (.imm 32) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2
  (.add .w64) (.var 13) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 .or (.var 4) (.var
  0) (.call 395 [(.var 130), (.var 105), (.var 103), (.var 99), (.var 21), (.var 0)] (.let2 (.add
  .w64) (.var 10) (.imm 1) (.jump 0 [(.var 1), (.var 0)]))))))))))) (.jump 3 [(.var 2)])))] (.jump
  0 [(.var 63), (.imm 0)]))))] (.jump 0 [(.imm 0)]))))] (.jump 0 [(.imm 0), (.var
  0)]))))))))))))))))))))) (.jump 0 [(.var 39)]))))))))))))))))))))))))))))))))))))))))))] (.let2
  .and (.var 5) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm
  64)]) (.jump 0 [(.imm 32)]))))))] (.let2 (.cmp .ugt .w32) (.var 3) (.imm 0) (.jnz (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  37) (.var 0) (.let1 .id (.var 7) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  40) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 4) (.let1 (.sext .w32 .w64) (.imm 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 44) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 46) (.var 0)
  (.store 4 (.imm 0) (.var 0) (.call 386 [(.var 49), (.var 47), (.var 43), (.imm 0), (.var 18)]
  (.jump 0 [])))))))))))))))))) (.jump 0 []))))))))))))) (.jump 0 []))))) (.jump 0 []))))) (.jump
  0 []))))))) (.jump 0 []))))] (.jump 0 [(.var 2)]))))] (.jump 0 [(.imm 0), (.imm 0)]))))] (.jump
  0 [(.imm 0)]))))))))))))))))))))))))))))))))))))))))

theorem ok_396 : UTblOkAt kissatModule kissatSigs 0 396 (.leaf uf_396) :=
  utbl_leaf_of_src (localIdx := 13) mem_of_Factor rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_has_factor_candidates` (id 397, `Src.Factor[14]`). -/
@[expose] def uf_397 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 776) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 800)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 4) (.imm 64) (.load 8 (.var 0) (.group [(.let2 (.cmp
  .ult .w64) (.var 0) (.var 5) (.jnz (.var 0) (.group [(.let2 (.add .w64) (.var 1) (.imm 1) (.jump
  1 [(.var 0)]))] (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 5) (.var 0) (.load
  4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 7) (.var 0) (.let2 (.add .w64) (.var
  9) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1)
  (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2
  (.mul .w64) (.var 14) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0) (.load 4 (.var 0) (.let2
  .or (.imm 32) (.imm 64) (.let2 .and (.var 1) (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0)
  (.jnz (.var 0) (.ret [(.imm 1)]) (.jump 0 [])))))))) (.jump 0 [])))))))))) (.jump 0 []))))))))
  (.ret [(.imm 0)])))] (.jump 0 [(.imm 0)]))))))))

theorem ok_397 : UTblOkAt kissatModule kissatSigs 0 397 (.leaf uf_397) :=
  utbl_leaf_of_src (localIdx := 14) mem_of_Factor rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_probe_delta_ticks` (id 401, `Src.Probe[0]`). -/
@[expose] def uf_401 : UFlat :=
  (.jnz (.var 0) (.ret [(.imm 10000000)]) (.call 85 [(.var 1), (.imm 0)] (.group [(.group [(.ret
  [(.var 0)])] (.let2 (.cmp .ugt .w64) (.var 0) (.imm 10000000) (.jnz (.var 0) (.jump 0 [(.var
  1)]) (.jump 0 [(.imm 10000000)]))))] (.let2 (.add .w64) (.var 2) (.imm 600) (.load 8 (.var 0)
  (.let2 (.cmp .ugt .w64) (.var 0) (.var 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 5) (.imm 600)
  (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.var 5) (.jump 0 [(.var 0)])))) (.jump 0 [(.imm
  0)]))))))))

theorem ok_401 : UTblOkAt kissatModule kissatSigs 0 401 (.leaf uf_401) :=
  utbl_leaf_of_src (localIdx := 0) mem_of_Probe rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_probe` (id 402, `Src.Probe[1]`). -/
@[expose] def uf_402 : UFlat :=
  (.call 401 [(.var 1), (.var 0)] (.let2 (.add .w64) (.var 2) (.imm 984) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 5) (.imm 984) (.store 8 (.var 1) (.var 0)
  (.let2 (.add .w64) (.var 6) (.imm 520) (.load 8 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 520)
  (.store 8 (.imm 1) (.var 0) (.group [(.call 113 [(.var 9)] (.group [(.let2 (.add .w64) (.var 9)
  (.imm 520) (.store 8 (.var 2) (.var 0) (.let2 (.add .w64) (.var 10) (.imm 600) (.load 8 (.var 0)
  (.call 86 [(.var 12), (.imm 0), (.var 0)] (.ret [(.imm 1)]))))))] (.jnz (.var 8) (.jump 0 [])
  (.let2 (.add .w64) (.var 9) (.imm 984) (.load 8 (.var 0) (.call 12 [(.var 0), (.imm 1)] (.call 5
  [(.imm 4636737291354636288), (.var 0)] (.let2 (.add .w64) (.var 13) (.imm 336) (.load 8 (.var 0)
  (.call 9 [(.var 2)] (.call 27 [(.var 16), (.var 0)] (.let2 (.add .w64) (.var 2) (.var 0) (.let2
  (.add .w64) (.var 18) (.imm 976) (.store 8 (.var 1) (.var 0) (.jump 0 [])))))))))))))))] (.jnz
  (.var 8) (.group [(.group [(.group [(.group [(.let2 (.add .w64) (.var 11) (.imm 792) (.load 8
  (.var 0) (.let2D .udiv (.var 0) (.imm 10) (.group [(.group [(.group [(.group [(.jump 8 [])]
  (.let2 (.add .w64) (.var 17) (.imm 792) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.let2 (.cmp .ule .w64) (.var 5) (.var 3) (.jnz (.var 0) (.call 397 [(.var
  21)] (.jnz (.var 0) (.group [(.jump 1 [])] (.call 244 [(.var 22), (.imm 0)] (.jnz (.var 0)
  (.call 85 [(.var 23), (.imm 1)] (.let2 (.add .w64) (.var 0) (.imm 1) (.call 86 [(.var 25), (.imm
  1), (.var 0)] (.group [(.call 396 [(.var 26), (.var 0)] (.call 246 [(.var 27)] (.let2 (.cmp .eq
  .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.let2 (.add .w64) (.var 29) (.imm 520) (.store 8 (.var
  22) (.var 0) (.let2 (.add .w64) (.var 30) (.imm 600) (.load 8 (.var 0) (.call 86 [(.var 32),
  (.imm 0), (.var 0)] (.ret [(.imm 20)])))))) (.jump 1 [])))))] (.let2 (.cmp .ule .w64) (.var 0)
  (.imm 1) (.jnz (.var 0) (.jump 0 [(.imm 700000000)]) (.let2D .udiv (.var 24) (.imm 20) (.jump 0
  [(.var 0)])))))))) (.let2 (.add .w64) (.var 23) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .ne
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 26) (.imm 520) (.store 8 (.var
  19) (.var 0) (.let2 (.add .w64) (.var 27) (.imm 600) (.load 8 (.var 0) (.call 86 [(.var 29),
  (.imm 0), (.var 0)] (.ret [(.imm 20)])))))) (.jump 0 [])))))))) (.jump 0 []))) (.jump 0 [])))
  (.jump 0 []))))))] (.let2 (.add .w64) (.var 16) (.imm 1000) (.load 8 (.var 0) (.let1 (.not .w64)
  (.imm 0) (.let2 (.sub .w64) (.var 0) (.imm 4) (.let2 (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz
  (.var 0) (.let1 (.not .w64) (.imm 0) (.jump 0 [(.var 0)])) (.let2 (.add .w64) (.var 21) (.imm
  1000) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 4) (.jump 0 [(.var 0)])))))))))))]
  (.let2 (.cmp .uge .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.imm
  19) (.jnz (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.let2 (.mul .w64) (.var 3) (.imm 10)
  (.jump 1 [(.var 1), (.var 0)]))) (.jump 0 []))) (.jump 0 []))))] (.jump 0 [(.imm 1), (.imm
  10)])))))] (.jnz (.var 0) (.let2 (.add .w64) (.var 11) (.imm 504) (.load 8 (.var 0) (.let2 (.cmp
  .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 242 [(.var 14)] (.let2 (.cmp .eq .w64) (.var
  0) (.imm 20) (.jnz (.var 0) (.let2 (.add .w64) (.var 16) (.imm 520) (.store 8 (.var 9) (.var 0)
  (.let2 (.add .w64) (.var 17) (.imm 600) (.load 8 (.var 0) (.call 86 [(.var 19), (.imm 0), (.var
  0)] (.ret [(.imm 20)])))))) (.jump 0 [])))) (.jump 0 []))))) (.jump 0 [])))] (.call 82 [(.var
  10), (.imm 2)] (.jnz (.var 0) (.jump 0 [(.var 1)]) (.group [(.jump 1 [(.var 0)])] (.call 245
  [(.var 11)] (.jnz (.var 0) (.let2 (.add .w64) (.var 12) (.imm 432) (.load 8 (.var 0) (.let1 .id
  (.imm 32) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.store 4
  (.imm 0) (.var 0) (.let2 (.add .w64) (.var 17) (.imm 1080) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 19) (.imm 776) (.load 8 (.var 0) (.let2D .udiv (.var 19) (.imm 10) (.call 318 [(.var 22),
  (.var 1), (.var 0)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.call 246 [(.var
  24)] (.let2 (.add .w64) (.var 25) (.imm 520) (.store 8 (.var 18) (.var 0) (.let2 (.add .w64)
  (.var 26) (.imm 600) (.load 8 (.var 0) (.call 86 [(.var 28), (.imm 0), (.var 0)] (.ret [(.imm
  20)]))))))) (.let2 (.add .w64) (.var 24) (.imm 1080) (.load 8 (.var 0) (.let1 .id (.imm 32)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.group [(.call 246 [(.var 31)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 33) (.imm 520) (.store 8 (.var 26) (.var 0) (.let2 (.add
  .w64) (.var 34) (.imm 600) (.load 8 (.var 0) (.call 86 [(.var 36), (.imm 0), (.var 0)] (.ret
  [(.imm 20)])))))) (.group [(.jump 2 [(.var 0)])] (.let2 (.cmp .ugt .w64) (.var 7) (.var 14)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 34) (.imm 504) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.call 242 [(.var 37)] (.let2 (.cmp .eq .w64) (.var 0) (.imm
  20) (.jnz (.var 0) (.let2 (.add .w64) (.var 39) (.imm 520) (.store 8 (.var 32) (.var 0) (.let2
  (.add .w64) (.var 40) (.imm 600) (.load 8 (.var 0) (.call 86 [(.var 42), (.imm 0), (.var 0)]
  (.ret [(.imm 20)])))))) (.jump 0 [(.imm 0)])))) (.jump 0 [(.imm 0)]))))) (.jump 0 [(.var
  24)])))))))] (.group [(.call 83 [(.var 31), (.imm 2)] (.jump 1 []))] (.let2 (.cmp .ugt .w64)
  (.var 5) (.var 12) (.jnz (.var 0) (.let2 (.cmp .ugt .w64) (.var 1) (.imm 0) (.jnz (.var 0)
  (.let2 (.sub .w64) (.var 7) (.var 14) (.let2 (.mul .w64) (.var 0) (.imm 1000) (.let2 (.cmp .uge
  .w64) (.var 0) (.var 4) (.jnz (.var 0) (.call 84 [(.var 36), (.imm 2)] (.jump 1 [])) (.jump 0
  []))))) (.jump 0 []))) (.jump 0 [])))))))))))))))))))))))))) (.let2 (.add .w64) (.var 12) (.imm
  1024) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 15) (.imm 520) (.store 8 (.var 8) (.var 0) (.let2 (.add .w64) (.var 16) (.imm 600)
  (.load 8 (.var 0) (.call 86 [(.var 18), (.imm 0), (.var 0)] (.ret [(.imm 20)])))))) (.jump 0
  [(.var 5)])))))))))))] (.let2 (.add .w64) (.var 10) (.imm 504) (.load 8 (.var 0) (.let2 (.cmp
  .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2D .udiv (.var 11) (.imm 50) (.call 233 [(.var
  14), (.var 0)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.let2 (.add .w64) (.var
  16) (.imm 520) (.store 8 (.var 9) (.var 0) (.let2 (.add .w64) (.var 17) (.imm 600) (.load 8
  (.var 0) (.call 86 [(.var 19), (.imm 0), (.var 0)] (.ret [(.imm 20)])))))) (.jump 0 [])))))
  (.jump 0 []))))))] (.call 82 [(.var 9), (.imm 1)] (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.group
  [(.jump 1 [(.var 0)])] (.call 244 [(.var 10), (.imm 0)] (.jnz (.var 0) (.let2 (.add .w64) (.var
  11) (.imm 1072) (.load 8 (.var 0) (.call 284 [(.var 13), (.imm 18446744073709551615)] (.let2
  (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.call 321 [(.var 15)] (.call 246 [(.var 15)]
  (.let2 (.add .w64) (.var 16) (.imm 520) (.store 8 (.var 9) (.var 0) (.let2 (.add .w64) (.var 17)
  (.imm 600) (.load 8 (.var 0) (.call 86 [(.var 19), (.imm 0), (.var 0)] (.ret [(.imm 20)]))))))))
  (.let2 (.add .w64) (.var 15) (.imm 1072) (.load 8 (.var 0) (.group [(.call 321 [(.var 17)]
  (.call 246 [(.var 17)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 19) (.imm 520) (.store 8 (.var 12) (.var 0) (.let2 (.add .w64) (.var 20) (.imm 600)
  (.load 8 (.var 0) (.call 86 [(.var 22), (.imm 0), (.var 0)] (.ret [(.imm 20)])))))) (.group
  [(.jump 2 [(.var 0)])] (.let2 (.cmp .ugt .w64) (.var 2) (.var 6) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 20) (.imm 504) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.call 242 [(.var 23)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.let2
  (.add .w64) (.var 25) (.imm 520) (.store 8 (.var 18) (.var 0) (.let2 (.add .w64) (.var 26) (.imm
  600) (.load 8 (.var 0) (.call 86 [(.var 28), (.imm 0), (.var 0)] (.ret [(.imm 20)])))))) (.jump
  0 [(.imm 0)])))) (.jump 0 [(.imm 0)]))))) (.jump 0 [(.imm 1)]))))))))] (.group [(.call 83 [(.var
  17), (.imm 1)] (.jump 1 []))] (.let2 (.cmp .ugt .w64) (.var 0) (.var 4) (.jnz (.var 0) (.let2
  (.sub .w64) (.var 1) (.var 5) (.let2 (.mul .w64) (.var 0) (.imm 1000) (.let2 (.add .w64) (.var
  20) (.imm 792) (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 2) (.var 0) (.jnz (.var 0) (.call
  84 [(.var 23), (.imm 1)] (.jump 1 [])) (.jump 0 []))))))) (.jump 0 [])))))))))))) (.let2 (.add
  .w64) (.var 11) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 14) (.imm 520) (.store 8 (.var 7) (.var 0) (.let2 (.add .w64)
  (.var 15) (.imm 600) (.load 8 (.var 0) (.call 86 [(.var 17), (.imm 0), (.var 0)] (.ret [(.imm
  20)])))))) (.jump 0 [(.imm 1)]))))))))))) (.group [(.jump 1 [])] (.group [(.let2 (.cmp .ult
  .w64) (.var 0) (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 11) (.imm 800) (.load 8 (.var 0)
  (.group [(.let2 (.add .w64) (.var 15) (.imm 776) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var
  2) (.var 0) (.jnz (.var 0) (.group [(.let2 (.add .w64) (.var 4) (.imm 1) (.jump 1 [(.var 1),
  (.var 0)]))] (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0) (.load 4
  (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 9) (.imm 1) (.jump 0 [(.var 0)])) (.jump 0 [(.var 9)])))))))) (.group
  [(.group [(.group [(.call 226 [(.var 18)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var
  0) (.let2 (.add .w64) (.var 20) (.imm 520) (.store 8 (.var 13) (.var 0) (.let2 (.add .w64) (.var
  21) (.imm 600) (.load 8 (.var 0) (.call 86 [(.var 23), (.imm 0), (.var 0)] (.ret [(.imm
  20)])))))) (.group [(.group [(.let2D .udiv (.var 18) (.imm 50) (.group [(.group [(.let2 (.add
  .w64) (.var 21) (.imm 792) (.load 8 (.var 0) (.let2D .udiv (.var 0) (.imm 10) (.group [(.group
  [(.group [(.group [(.let2 (.add .w64) (.var 27) (.imm 800) (.load 8 (.var 0) (.group [(.let2
  (.add .w64) (.var 31) (.imm 776) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 3) (.var 0)
  (.jnz (.var 0) (.group [(.let2 (.add .w64) (.var 5) (.imm 1) (.jump 1 [(.var 0), (.var 1)]))]
  (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0) (.load 4 (.var 0)
  (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2
  (.add .w64) (.var 8) (.imm 1) (.jump 0 [(.var 0)])) (.jump 0 [(.var 8)])))))))) (.let2 (.cmp .eq
  .w64) (.var 20) (.var 3) (.jnz (.var 0) (.jump 14 [(.var 25)]) (.let2 (.add .w64) (.var 25)
  (.imm 1) (.jump 13 [(.var 0)]))))))))] (.jump 0 [(.imm 0), (.imm 0)]))))] (.let2 (.add .w64)
  (.var 27) (.imm 792) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.let2 (.cmp .ule .w64) (.var 5) (.var 3) (.jnz (.var 0) (.call 397 [(.var 31)] (.jnz (.var 0)
  (.group [(.jump 1 [])] (.call 244 [(.var 32), (.imm 0)] (.jnz (.var 0) (.call 85 [(.var 33),
  (.imm 1)] (.let2 (.add .w64) (.var 0) (.imm 1) (.call 86 [(.var 35), (.imm 1), (.var 0)] (.group
  [(.call 396 [(.var 36), (.var 0)] (.call 246 [(.var 37)] (.let2 (.cmp .eq .w64) (.var 0) (.imm
  20) (.jnz (.var 0) (.let2 (.add .w64) (.var 39) (.imm 520) (.store 8 (.var 32) (.var 0) (.let2
  (.add .w64) (.var 40) (.imm 600) (.load 8 (.var 0) (.call 86 [(.var 42), (.imm 0), (.var 0)]
  (.ret [(.imm 20)])))))) (.jump 1 [])))))] (.let2 (.cmp .ule .w64) (.var 0) (.imm 1) (.jnz (.var
  0) (.jump 0 [(.imm 700000000)]) (.let2D .udiv (.var 34) (.imm 20) (.jump 0 [(.var 0)]))))))))
  (.let2 (.add .w64) (.var 33) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.let2 (.add .w64) (.var 36) (.imm 520) (.store 8 (.var 29) (.var 0) (.let2
  (.add .w64) (.var 37) (.imm 600) (.load 8 (.var 0) (.call 86 [(.var 39), (.imm 0), (.var 0)]
  (.ret [(.imm 20)])))))) (.jump 0 [])))))))) (.jump 0 []))) (.jump 0 []))) (.jump 0 []))))))]
  (.let2 (.add .w64) (.var 26) (.imm 1000) (.load 8 (.var 0) (.let1 (.not .w64) (.imm 0) (.let2
  (.sub .w64) (.var 0) (.imm 4) (.let2 (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let1
  (.not .w64) (.imm 0) (.jump 0 [(.var 0)])) (.let2 (.add .w64) (.var 31) (.imm 1000) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 0) (.imm 4) (.jump 0 [(.var 0)])))))))))))] (.let2 (.cmp .uge
  .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.imm 19) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 3) (.imm 1) (.let2 (.mul .w64) (.var 3) (.imm 10) (.jump 1 [(.var 1),
  (.var 0)]))) (.jump 0 []))) (.jump 0 []))))] (.jump 0 [(.imm 1), (.imm 10)])))))] (.let2 (.add
  .w64) (.var 21) (.imm 504) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let2D .udiv (.var 22) (.imm 50) (.call 233 [(.var 25), (.var 0)] (.let2 (.cmp .eq
  .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.let2 (.add .w64) (.var 27) (.imm 520) (.store 8 (.var
  20) (.var 0) (.let2 (.add .w64) (.var 28) (.imm 600) (.load 8 (.var 0) (.call 86 [(.var 30),
  (.imm 0), (.var 0)] (.ret [(.imm 20)])))))) (.jump 0 []))))) (.jump 0 []))))))] (.let2 (.add
  .w64) (.var 21) (.imm 504) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.call 236 [(.var 24), (.var 3)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var
  0) (.let2 (.add .w64) (.var 26) (.imm 520) (.store 8 (.var 19) (.var 0) (.let2 (.add .w64) (.var
  27) (.imm 600) (.load 8 (.var 0) (.call 86 [(.var 29), (.imm 0), (.var 0)] (.ret [(.imm
  20)])))))) (.jump 0 [])))) (.jump 0 [])))))))] (.let2 (.add .w64) (.var 20) (.imm 504) (.load 8
  (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 242 [(.var 23)] (.let2
  (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.let2 (.add .w64) (.var 25) (.imm 520)
  (.store 8 (.var 18) (.var 0) (.let2 (.add .w64) (.var 26) (.imm 600) (.load 8 (.var 0) (.call 86
  [(.var 28), (.imm 0), (.var 0)] (.ret [(.imm 20)])))))) (.jump 0 [])))) (.jump 0 []))))))]
  (.call 82 [(.var 20), (.imm 2)] (.jnz (.var 0) (.jump 0 []) (.group [(.jump 1 [])] (.call 245
  [(.var 21)] (.jnz (.var 0) (.let2 (.add .w64) (.var 22) (.imm 432) (.load 8 (.var 0) (.let1 .id
  (.imm 32) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.store 4
  (.imm 0) (.var 0) (.let2 (.add .w64) (.var 27) (.imm 1080) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 29) (.imm 776) (.load 8 (.var 0) (.let2D .udiv (.var 29) (.imm 10) (.call 318 [(.var 32),
  (.var 1), (.var 0)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.call 246 [(.var
  34)] (.let2 (.add .w64) (.var 35) (.imm 520) (.store 8 (.var 28) (.var 0) (.let2 (.add .w64)
  (.var 36) (.imm 600) (.load 8 (.var 0) (.call 86 [(.var 38), (.imm 0), (.var 0)] (.ret [(.imm
  20)]))))))) (.let1 .id (.imm 32) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  12) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.group [(.call 246 [(.var 39)] (.let2 (.cmp
  .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.let2 (.add .w64) (.var 41) (.imm 520) (.store 8
  (.var 34) (.var 0) (.let2 (.add .w64) (.var 42) (.imm 600) (.load 8 (.var 0) (.call 86 [(.var
  44), (.imm 0), (.var 0)] (.ret [(.imm 20)])))))) (.jump 1 []))))] (.group [(.call 83 [(.var 39),
  (.imm 2)] (.jump 1 []))] (.let2 (.add .w64) (.var 39) (.imm 1080) (.load 8 (.var 0) (.let2 (.cmp
  .ugt .w64) (.var 0) (.var 12) (.jnz (.var 0) (.let2 (.cmp .ugt .w64) (.var 3) (.imm 0) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 43) (.imm 1080) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0)
  (.var 16) (.let2 (.mul .w64) (.var 0) (.imm 1000) (.let2 (.cmp .uge .w64) (.var 0) (.var 8)
  (.jnz (.var 0) (.call 84 [(.var 48), (.imm 2)] (.jump 1 [])) (.jump 0 []))))))) (.jump 0 [])))
  (.jump 0 [])))))))))))))))))))))))))) (.let2 (.add .w64) (.var 22) (.imm 1024) (.load 8 (.var 0)
  (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 25) (.imm 520)
  (.store 8 (.var 18) (.var 0) (.let2 (.add .w64) (.var 26) (.imm 600) (.load 8 (.var 0) (.call 86
  [(.var 28), (.imm 0), (.var 0)] (.ret [(.imm 20)])))))) (.jump 0 []))))))))))))))] (.let2 (.add
  .w64) (.var 18) (.imm 504) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let2D .udiv (.var 19) (.imm 50) (.call 233 [(.var 22), (.var 0)] (.let2 (.cmp .eq
  .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.let2 (.add .w64) (.var 24) (.imm 520) (.store 8 (.var
  17) (.var 0) (.let2 (.add .w64) (.var 25) (.imm 600) (.load 8 (.var 0) (.call 86 [(.var 27),
  (.imm 0), (.var 0)] (.ret [(.imm 20)])))))) (.jump 0 []))))) (.jump 0 []))))))] (.let2 (.add
  .w64) (.var 18) (.imm 504) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.call 242 [(.var 21)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.let2
  (.add .w64) (.var 23) (.imm 520) (.store 8 (.var 16) (.var 0) (.let2 (.add .w64) (.var 24) (.imm
  600) (.load 8 (.var 0) (.call 86 [(.var 26), (.imm 0), (.var 0)] (.ret [(.imm 20)])))))) (.jump
  0 [])))) (.jump 0 []))))))] (.call 82 [(.var 18), (.imm 1)] (.jnz (.var 0) (.jump 0 []) (.group
  [(.jump 1 [])] (.call 244 [(.var 19), (.imm 0)] (.jnz (.var 0) (.let2 (.add .w64) (.var 20)
  (.imm 1072) (.load 8 (.var 0) (.call 284 [(.var 22), (.imm 18446744073709551615)] (.let2 (.cmp
  .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.call 321 [(.var 24)] (.call 246 [(.var 24)] (.let2
  (.add .w64) (.var 25) (.imm 520) (.store 8 (.var 18) (.var 0) (.let2 (.add .w64) (.var 26) (.imm
  600) (.load 8 (.var 0) (.call 86 [(.var 28), (.imm 0), (.var 0)] (.ret [(.imm 20)]))))))))
  (.let2 (.add .w64) (.var 24) (.imm 1072) (.load 8 (.var 0) (.group [(.call 321 [(.var 26)]
  (.call 246 [(.var 26)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 28) (.imm 520) (.store 8 (.var 21) (.var 0) (.let2 (.add .w64) (.var 29) (.imm 600)
  (.load 8 (.var 0) (.call 86 [(.var 31), (.imm 0), (.var 0)] (.ret [(.imm 20)])))))) (.jump 1
  [])))))] (.group [(.call 83 [(.var 26), (.imm 1)] (.jump 1 []))] (.let2 (.cmp .ugt .w64) (.var
  0) (.var 4) (.jnz (.var 0) (.let2 (.sub .w64) (.var 1) (.var 5) (.let2 (.mul .w64) (.var 0)
  (.imm 1000) (.let2 (.add .w64) (.var 29) (.imm 792) (.load 8 (.var 0) (.let2 (.cmp .uge .w64)
  (.var 2) (.var 0) (.jnz (.var 0) (.call 84 [(.var 32), (.imm 1)] (.jump 1 [])) (.jump 0
  []))))))) (.jump 0 [])))))))))))) (.let2 (.add .w64) (.var 20) (.imm 1024) (.load 8 (.var 0)
  (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 23) (.imm 520)
  (.store 8 (.var 16) (.var 0) (.let2 (.add .w64) (.var 24) (.imm 600) (.load 8 (.var 0) (.call 86
  [(.var 26), (.imm 0), (.var 0)] (.ret [(.imm 20)])))))) (.jump 0 [])))))))))))))))] (.jump 0
  [(.imm 0), (.imm 0)])))) (.jump 1 [(.var 1)])))] (.jump 0 [(.imm 0)])))))))))))))))

theorem ok_402 : UTblOkAt kissatModule kissatSigs 0 402 (.leaf uf_402) :=
  utbl_leaf_of_src (localIdx := 1) mem_of_Probe rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_preprocess` (id 416, `Src.Search[0]`). -/
@[expose] def uf_416 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 3) (.imm 168) (.load 8 (.var 0)
  (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64)
  (.var 6) (.imm 600) (.load 8 (.var 0) (.call 198 [(.var 8)] (.let2 (.add .w64) (.var 9) (.imm
  600) (.store 8 (.var 2) (.var 0) (.let2 (.cmp .eq .w64) (.var 1) (.imm 20) (.jnz (.var 0) (.ret
  [(.var 2)]) (.let2 (.cmp .eq .w64) (.var 2) (.imm 10) (.jnz (.var 0) (.ret [(.var 3)]) (.let2
  (.add .w64) (.var 12) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.ret [(.imm 20)]) (.call 119 [(.var 15)] (.let2 (.cmp .eq .w64) (.var 0) (.imm
  1) (.jnz (.var 0) (.ret [(.imm 20)]) (.let2 (.add .w64) (.var 17) (.imm 760) (.load 8 (.var 0)
  (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64)
  (.var 20) (.imm 168) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.group [(.group [(.let2 (.add .w64) (.var 23) (.imm 1024) (.load 8 (.var 0)
  (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 20)]) (.let2 (.add .w64)
  (.var 26) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 29) (.imm 792) (.load 8 (.var 0) (.let2 (.cmp .eq
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 10)]) (.call 27 [(.var 32), (.imm 100)]
  (.let2 (.add .w64) (.var 33) (.imm 976) (.store 8 (.var 1) (.var 0) (.call 27 [(.var 34), (.imm
  500)] (.let2 (.add .w64) (.var 35) (.imm 992) (.store 8 (.var 1) (.var 0) (.call 402 [(.var 36),
  (.imm 1)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.ret [(.imm 20)]) (.let2
  (.add .w64) (.var 38) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.ret [(.imm 20)]) (.let2 (.add .w64) (.var 41) (.imm 760) (.load 8 (.var 0)
  (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64)
  (.var 44) (.imm 168) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.group [(.let2 (.add .w64) (.var 47) (.imm 1024) (.load 8 (.var 0) (.let2
  (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 20)]) (.let2 (.add .w64) (.var 50)
  (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret
  [(.imm 0)]) (.let2 (.add .w64) (.var 53) (.imm 792) (.load 8 (.var 0) (.let2 (.cmp .eq .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 10)]) (.call 27 [(.var 56), (.imm 100)] (.let2
  (.add .w64) (.var 57) (.imm 976) (.store 8 (.var 1) (.var 0) (.call 27 [(.var 58), (.imm 500)]
  (.let2 (.add .w64) (.var 59) (.imm 992) (.store 8 (.var 1) (.var 0) (.ret [(.imm
  1)])))))))))))))))))))] (.call 142 [(.var 47)] (.jnz (.var 0) (.call 154 [(.var 48)] (.let2
  (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.ret [(.imm 20)]) (.let2 (.cmp .ne .w64)
  (.var 1) (.imm 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.jump 0 [])))))) (.jump 0
  [])))))))))))))))))))))))))))))))))))))] (.let2 (.add .w64) (.var 23) (.imm 144) (.load 8 (.var
  0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 26) (.imm
  792) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 154
  [(.var 29)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.ret [(.imm 20)]) (.let2
  (.cmp .ne .w64) (.var 1) (.imm 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.jump 0 [])))))) (.jump 0
  []))))) (.jump 0 []))))))] (.group [(.group [(.let2 (.add .w64) (.var 23) (.imm 512) (.store 8
  (.imm 0) (.var 0) (.jump 2 [])))] (.group [(.jnz (.imm 1) (.call 140 [(.var 23)] (.let2 (.cmp
  .eq .w64) (.var 0) (.imm 2) (.jnz (.var 0) (.ret [(.imm 20)]) (.let2 (.cmp .eq .w64) (.var 1)
  (.imm 3) (.jnz (.var 0) (.jump 1 []) (.let2 (.add .w64) (.var 26) (.imm 760) (.load 8 (.var 0)
  (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 1 []) (.call 119 [(.var 29)]
  (.let2 (.cmp .eq .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.ret [(.imm 20)]) (.let2 (.cmp .eq
  .w64) (.var 1) (.imm 2) (.jnz (.var 0) (.jump 1 []) (.let2 (.cmp .eq .w64) (.var 8) (.imm 0)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 33) (.imm 152) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 35) (.imm 144) (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 2) (.var 0) (.jnz (.var 0)
  (.jump 1 []) (.jump 0 []))))))) (.jump 0 []))))))))))))))))) (.jump 1 []))] (.jump 0 [])))]
  (.let2 (.add .w64) (.var 23) (.imm 512) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.jump 0 []) (.let2 (.add .w64) (.var 26) (.imm 144) (.load 8 (.var 0) (.let2
  (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.jump 1
  [])))))))))))))))))))))))))))))))))))))))))))

theorem ok_416 : UTblOkAt kissatModule kissatSigs 0 416 (.leaf uf_416) :=
  utbl_leaf_of_src (localIdx := 0) mem_of_Search rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_search` (id 418, `Src.Search[2]`). -/
@[expose] def uf_418 : UFlat :=
  (.call 198 [(.var 0)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 10) (.jnz (.var 0) (.ret [(.var 1)])
  (.let2 (.cmp .eq .w64) (.var 1) (.imm 20) (.jnz (.var 0) (.ret [(.var 2)]) (.let2 (.add .w64)
  (.var 3) (.imm 600) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 4) (.imm 592) (.store 8
  (.imm 0) (.var 0) (.call 113 [(.var 5)] (.call 86 [(.var 5), (.imm 0), (.imm 0)] (.let2 (.add
  .w64) (.var 5) (.imm 1128) (.store 8 (.imm 0) (.var 0) (.group [(.jnz (.imm 1) (.let2 (.add
  .w64) (.var 9) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var
  0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 12) (.imm 168) (.load 8 (.var 0) (.let2 (.cmp .eq
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 119 [(.var 15)] (.let2 (.cmp .eq
  .w64) (.var 0) (.imm 2) (.jnz (.var 0) (.ret [(.imm 0)]) (.group [(.jump 1 [(.var 2), (.var 1),
  (.var 0)])] (.let2 (.cmp .eq .w64) (.var 1) (.imm 1) (.jnz (.var 0) (.call 181 [(.var 18)]
  (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.ret [(.imm 20)]) (.let2 (.cmp .ne
  .w64) (.var 1) (.imm 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.jump 0 [(.var 14), (.var 13), (.var
  12)])))))) (.let2 (.add .w64) (.var 18) (.imm 792) (.load 8 (.var 0) (.let2 (.cmp .eq .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 10)]) (.let2 (.add .w64) (.var 21) (.imm 168)
  (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)])
  (.group [(.jump 1 [(.var 2), (.var 1), (.var 0)])] (.group [(.group [(.jump 2 [(.var 1), (.var
  0), (.var 17)])] (.group [(.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 26) (.imm 168) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 (.add
  .w64) (.var 29) (.imm 168) (.store 8 (.var 1) (.var 0) (.call 189 [(.var 30)] (.jump 1 [(.var
  23), (.var 22)]))))))) (.group [(.jump 2 [(.var 1), (.var 0)])] (.call 187 [(.var 26)] (.let2
  (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 28) (.imm 168) (.load
  8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 31) (.imm 168) (.store
  8 (.var 1) (.var 0) (.call 188 [(.var 32)] (.jump 0 [(.var 25), (.var 24)]))))))) (.group
  [(.jump 1 [(.var 1), (.var 0)])] (.group [(.group [(.jump 2 [(.var 21), (.var 20)])] (.group
  [(.group [(.jump 2 [])] (.group [(.group [(.jump 2 [])] (.group [(.call 186 [(.var 28)] (.let2
  (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.ret [(.var 0)])] (.let2 (.add .w64)
  (.var 30) (.imm 792) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.jump 0 [(.imm 10)]) (.jump 0 [(.imm 0)])))))) (.jump 1 []))))] (.let2 (.add .w64) (.var 28)
  (.imm 336) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.var 21) (.jnz (.var 0) (.let2
  (.add .w64) (.var 31) (.imm 336) (.load 8 (.var 0) (.let2 (.add .w64) (.var 33) (.imm 992)
  (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 36) (.imm 488) (.load 8 (.var 0) (.let2 (.add .w64) (.var 38) (.imm 504) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 2) (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 42) (.imm 168) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1)
  (.let2 (.add .w64) (.var 45) (.imm 168) (.store 8 (.var 1) (.var 0) (.call 417 [(.var 46), (.imm
  0), (.imm 1)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.ret [(.imm 20)]) (.let2
  (.cmp .ne .w64) (.var 1) (.imm 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.jump 1 []))))))))))) (.jump
  0 [])))))))) (.jump 0 []))))))) (.jump 0 [])))))))] (.let2 (.add .w64) (.var 28) (.imm 336)
  (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.var 21) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 31) (.imm 336) (.load 8 (.var 0) (.let2 (.add .w64) (.var 33) (.imm 976) (.load 8 (.var 0)
  (.let2 (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 36) (.imm 168)
  (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 39) (.imm 168)
  (.store 8 (.var 1) (.var 0) (.call 417 [(.var 40), (.imm 1), (.imm 0)] (.let2 (.cmp .eq .w64)
  (.var 0) (.imm 20) (.jnz (.var 0) (.ret [(.imm 20)]) (.let2 (.cmp .ne .w64) (.var 1) (.imm 1)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.jump 1 []))))))))))) (.jump 0 []))))))) (.jump 0 [])))))))]
  (.let2 (.add .w64) (.var 28) (.imm 552) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.let2 (.add .w64) (.var 31) (.imm 336) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 33) (.imm 664) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 36) (.imm 168) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1)
  (.let2 (.add .w64) (.var 39) (.imm 168) (.store 8 (.var 1) (.var 0) (.call 415 [(.var 40)]
  (.jump 1 []))))))) (.jump 0 []))))))) (.jump 0 [])))))))] (.let2 (.add .w64) (.var 28) (.imm
  160) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 31) (.imm 336) (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.var 26) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 26) (.imm 1) (.let2 (.add .w64) (.var 35) (.imm 336) (.load 8
  (.var 0) (.let2 (.mul .w64) (.imm 10000) (.var 2) (.let2 (.add .w64) (.var 1) (.var 0) (.let2
  (.add .w64) (.var 39) (.imm 168) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2
  (.add .w64) (.var 42) (.imm 168) (.store 8 (.var 1) (.var 0) (.call 400 [(.var 43), (.imm 256)]
  (.jump 1 [(.var 5), (.var 9)])))))))))))) (.jump 0 []))))) (.jump 0 [])))))))))))))] (.let2
  (.add .w64) (.var 24) (.imm 552) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 27) (.imm 336) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 29) (.imm 576) (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 2) (.var 0) (.let1 .id
  (.var 0) (.jump 0 [(.var 0)]))))))) (.let2 (.add .w64) (.var 27) (.imm 600) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 29) (.imm 584) (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 2) (.var
  0) (.let1 .id (.var 0) (.jump 0 [(.var 0)])))))))))))))] (.let2 (.add .w64) (.var 24) (.imm 496)
  (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 27) (.imm 336) (.load 8 (.var 0) (.let2 (.add .w64) (.var 29) (.imm 680) (.load 8 (.var 0)
  (.let2 (.cmp .uge .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 32) (.imm 336)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 34) (.imm 168) (.load 8 (.var 0) (.let2 (.sub .w64)
  (.var 0) (.imm 1) (.let2 (.add .w64) (.var 37) (.imm 168) (.store 8 (.var 1) (.var 0) (.call 158
  [(.var 38), (.imm 0)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.ret [(.imm
  20)]) (.let2 (.cmp .ne .w64) (.var 1) (.imm 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.jump 1 [(.var
  34), (.var 33), (.var 7)]))))))))))))) (.jump 0 []))))))) (.jump 0
  []))))))))))))))))))))))))))))) .hlt)] (.jump 0 [(.imm 10000), (.imm 0), (.imm
  18446744073709551615)])))))))))))))))

theorem ok_418 : UTblOkAt kissatModule kissatSigs 0 418 (.leaf uf_418) :=
  utbl_leaf_of_src (localIdx := 2) mem_of_Search rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_solve_bytes_seeded` (id 419, `Src.Search[3]`). -/
@[expose] def uf_419 : UFlat :=
  (.let2 (.cmp .eq .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .eq .w64)
  (.var 6) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .eq .w64) (.var 5) (.imm 0)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 (.not .w64) (.imm 0) (.let2 (.sub .w64) (.var 0) (.var
  9) (.let2 (.cmp .ugt .w64) (.var 9) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 (.not .w64)
  (.imm 0) (.let2 (.sub .w64) (.var 0) (.var 10) (.let2 (.cmp .ugt .w64) (.var 10) (.var 0) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.let2 .and (.var 12) (.imm 7) (.let2 (.sub .w64) (.imm 8) (.var 0)
  (.let2 .and (.var 0) (.imm 7) (.let2 (.add .w64) (.var 0) (.imm 3456) (.let2 (.cmp .ult .w64)
  (.var 15) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 17) (.var 2) (.let2
  (.sub .w64) (.var 17) (.var 3) (.let2 (.add .w64) (.var 21) (.var 20) (.call 110 [(.var 22),
  (.var 0), (.var 2), (.var 1), (.var 18)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.call 126 [(.var 1), (.var 2)] (.let2 (.cmp .ne .w64) (.var 0) (.imm 1) (.jnz
  (.var 0) (.ret [(.var 1)]) (.load 8 (.var 3) (.call 416 [(.var 4)] (.let2 (.cmp .eq .w64) (.var
  0) (.imm 20) (.jnz (.var 0) (.ret [(.imm 20)]) (.group [(.let2 (.cmp .eq .w64) (.var 0) (.imm
  10) (.jnz (.var 0) (.call 194 [(.var 8)] (.store 8 (.var 4) (.var 8) (.let2 (.add .w64) (.var 8)
  (.imm 768) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.var 6) (.let2 (.add .w64) (.var 11)
  (.imm 784) (.store 8 (.var 1) (.var 0) (.let1 (.sext .w32 .w64) (.imm 63) (.let2 (.lshr .w64)
  (.var 31) (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 15) (.imm 64) (.load 8 (.var 0) (.call 22 [(.var 40), (.var 18), (.var 17), (.var 0),
  (.var 13)] (.group [(.ret [(.var 0)])] (.let2 (.cmp .eq .w64) (.var 0) (.imm 1) (.jnz (.var 0)
  (.jump 0 [(.imm 10)]) (.jump 0 [(.imm 0)]))))))) (.ret [(.imm 10)])))))))))))) (.ret [(.var
  1)])))] (.let2 (.cmp .eq .w64) (.var 1) (.imm 10) (.jnz (.var 0) (.jump 0 [(.imm 10)]) (.group
  [(.jump 1 [(.var 0)])] (.let2 (.cmp .ne .w64) (.var 2) (.imm 0) (.jnz (.var 0) (.let2 .and (.var
  26) (.imm 4294967295) (.let2 (.add .w64) (.var 9) (.imm 944) (.store 8 (.var 1) (.var 0) (.call
  418 [(.var 10)] (.jump 0 [(.var 0)]))))) (.jump 0 [(.imm
  0)]))))))))))))))))))))))))))))))))))))))))

theorem ok_419 : UTblOkAt kissatModule kissatSigs 0 419 (.leaf uf_419) :=
  utbl_leaf_of_src (localIdx := 3) mem_of_Search rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_solve_bytes` (id 420, `Src.Search[4]`). -/
@[expose] def uf_420 : UFlat :=
  (.call 419 [(.var 4), (.var 3), (.var 2), (.var 1), (.var 0), (.imm 0)] (.ret [(.var 0)]))

theorem ok_420 : UTblOkAt kissatModule kissatSigs 0 420 (.leaf uf_420) :=
  utbl_leaf_of_src (localIdx := 4) mem_of_Search rfl rfl (by t_kernel_rfl)

end

end LeanQbe.T.Examples.Kissat.NvCdcl
