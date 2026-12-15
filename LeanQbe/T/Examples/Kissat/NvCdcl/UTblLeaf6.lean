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

/-- `UFlat` for `kissat_substitute` (id 246, `Src.Substitute[5]`). -/
@[expose] noncomputable def uf_246 : UFlat :=
  (.call 14 [(.var 0)] (.let1 (.not .w64) (.imm 262144) (.let2 .and (.var 1) (.var 0) (.call 15
  [(.var 3), (.var 0)] (.let2 (.add .w64) (.var 3) (.imm 432) (.load 8 (.var 0) (.let1 (.sext .w32
  .w64) (.imm 34) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.load
  4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.let1 (.sext .w32 .w64) (.imm 34) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 7) (.var 0) (.store 4 (.imm 0) (.var 0)
  (.group [(.let2 (.add .w64) (.var 13) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var
  0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 1)]) (.call 90 [(.var 16), (.imm 0)] (.group [(.call 8
  [(.var 0)] (.call 5 [(.imm 4576918229304087675), (.var 0)] (.call 9 [(.var 0)] (.group [(.group
  [(.group [(.group [(.ret [(.var 0)])] (.let2 (.add .w64) (.var 23) (.imm 1024) (.load 8 (.var 0)
  (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 20)]) (.jump 0 [(.imm
  1)]))))))] (.let2 (.add .w64) (.var 23) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .eq .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 26) (.imm 760) (.load 8 (.var 0) (.let2
  (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 29) (.imm 160) (.load 8
  (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 32)
  (.imm 512) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 124
  [(.var 35)] (.let2 (.cmp .ne .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.group [(.ret [(.var 0)])]
  (.let2 (.add .w64) (.var 37) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.jump 0 [(.imm 20)]) (.jump 0 [(.imm 1)])))))) (.jump 0 [])))) (.jump 0
  []))))) (.jump 0 []))))) (.jump 0 []))))) (.jump 0 []))))))] (.jnz (.var 1) (.let2 (.add .w64)
  (.var 23) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 26) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.call 135 [(.var 29)] (.let2 (.add .w64) (.var 29) (.imm 760) (.load 8 (.var
  0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 1)]) (.call 14 [(.var
  32)] (.let2 .or (.var 0) (.imm 262144) (.call 15 [(.var 34), (.var 0)] (.let2 (.add .w64) (.var
  34) (.imm 152) (.store 8 (.imm 0) (.var 0) (.call 123 [(.var 35)] (.let2 (.cmp .eq .w64) (.var 0)
  (.imm 1) (.jnz (.var 0) (.ret [(.imm 20)]) (.jump 0 [])))))))))))))) (.jump 0 []))))) (.jump 0
  []))))) (.jump 0 [])))] (.group [(.let2 (.cmp .ult .w64) (.var 0) (.imm 2) (.jnz (.var 0) (.let2
  (.add .w64) (.var 24) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 27) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .eq .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 30) (.imm 1064) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 32) (.imm 792) (.load 8 (.var 0) (.call 242 [(.var 34)] (.let2 (.add
  .w64) (.var 35) (.imm 1136) (.load 8 (.var 0) (.let2 (.add .w64) (.var 37) (.imm 1024) (.load 8
  (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 20)]) (.call 243
  [(.var 40), (.var 5)] (.jnz (.var 0) (.group [(.group [(.group [(.let2 (.add .w64) (.var 43)
  (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 4
  [(.var 3), (.var 23)]) (.call 245 [(.var 46)] (.jnz (.var 0) (.let2 (.add .w64) (.var 47) (.imm
  760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 4 [(.var
  7), (.var 27)]) (.call 243 [(.var 50), (.imm 18446744073709551615)] (.jnz (.var 0) (.group
  [(.let2 (.add .w64) (.var 28) (.imm 1) (.jnz (.var 42) (.jump 4 [(.var 9), (.var 0)]) (.let2
  (.cmp .ugt .w64) (.var 15) (.var 31) (.jnz (.var 0) (.jump 5 [(.var 10), (.var 1)]) (.jump 4
  [(.var 10), (.var 1)])))))] (.let2 (.add .w64) (.var 51) (.imm 1064) (.load 8 (.var 0) (.let2
  (.cmp .eq .w64) (.var 0) (.var 21) (.jnz (.var 0) (.let2 (.add .w64) (.var 54) (.imm 792) (.load
  8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.var 22) (.jnz (.var 0) (.jump 5 [(.var 14), (.var
  34)]) (.jump 0 []))))) (.jump 0 [])))))) (.ret [(.imm 20)]))))))) (.ret [(.imm 20)])))))))]
  (.group [(.call 244 [(.var 42)] (.jnz (.var 0) (.jump 1 [(.imm 1)]) (.ret [(.imm 20)])))] (.let2
  (.cmp .eq .w64) (.var 19) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.jnz (.var 1) (.jump 0 []) (.jump
  1 [(.var 21)]))))))] (.let2 (.cmp .ugt .w64) (.var 19) (.imm 0) (.jnz (.var 0) (.jnz (.var 1)
  (.jump 0 []) (.jump 3 [(.var 21), (.var 20)])) (.jump 0 []))))] (.let2 (.cmp .ugt .w64) (.var 6)
  (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.let2 (.add .w64) (.var 42) (.imm 1144) (.load 8
  (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0
  [(.imm 0)])))))))) (.ret [(.imm 20)])))))))))))))) (.jump 1 [(.var 8), (.var 7)]))))) (.jump 1
  [(.var 5), (.var 4)]))))) (.jump 1 [(.var 2), (.var 1)])))] (.jump 0 [(.imm 0), (.imm 0)]))))))]
  (.let2 (.add .w64) (.var 17) (.imm 600) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.var
  2) (.jnz (.var 0) (.let2 (.add .w64) (.var 20) (.imm 600) (.load 8 (.var 0) (.let2 (.sub .w64)
  (.var 0) (.var 5) (.jump 0 [(.var 0)])))) (.jump 0 [(.imm 0)])))))))))))] (.let2 (.add .w64)
  (.var 13) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.call 70 [(.var 16), (.imm 0)] (.jump 0 [])) (.jump 0 [])))))))))))))))))))))

theorem ok_246 : UTblOkAt kissatModule kissatSigs 0 246 (.leaf uf_246) :=
  utbl_leaf_of_src (localIdx := 5) mem_of_Substitute rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_enter_dense_mode_opts` (id 248, `Src.Dense[1]`). -/
@[expose] noncomputable def uf_248 : UFlat :=
  (.group [(.let2 (.add .w64) (.var 2) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0)
  (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 5) (.imm 1016) (.load 8 (.var
  0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 1)]) (.call 124 [(.var
  8)] (.let2 (.cmp .ne .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.group [(.group
  [(.let2 (.add .w64) (.var 10) (.imm 1016) (.store 8 (.imm 1) (.var 0) (.ret [(.imm 1)])))] (.jnz
  (.var 9) (.let2 (.add .w64) (.var 10) (.imm 64) (.load 8 (.var 0) (.let2 (.add .w64) (.var 12)
  (.imm 112) (.load 8 (.var 0) (.let2 (.add .w64) (.var 14) (.imm 776) (.load 8 (.var 0) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.group [(.let2 (.add .w64) (.var
  19) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2
  (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.load 4 (.var 0) (.let2 (.add
  .w64) (.var 6) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 13) (.var
  0) (.load 4 (.var 0) (.group [(.let1 (.trunc .w32) (.var 10) (.call 42 [(.var 30), (.var 0)]
  (.let1 .id (.var 0) (.jump 1 [(.var 0)]))))] (.let2 .or (.imm 524288) (.imm 4194304) (.let2 .and
  (.var 5) (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.cmp .uge .w32)
  (.var 3) (.imm 3) (.jnz (.var 0) (.group [(.group [(.jump 2 [])] (.jnz (.var 1) (.let2 (.add
  .w64) (.var 35) (.imm 800) (.load 8 (.var 0) (.let2 (.add .w64) (.var 37) (.imm 776) (.load 8
  (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 11) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 22) (.imm 3) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32)
  (.var 0) (.imm 1) (.group [(.let2 (.add .w32) (.var 8) (.imm 1) (.jump 1 [(.var 0)]))] (.let1 .id
  (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 10) (.jnz (.var 0) (.let1 .id (.var 2) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 41)
  (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1
  (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id
  (.var 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0) (.let1 .id
  (.var 14) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0) (.load 4
  (.var 0) (.let2 .or (.var 0) (.imm 16) (.store 4 (.var 0) (.var 5) (.jump 0 [])))))))))) (.jump 0
  []))))))))))) (.jump 0 [])))))))))))) (.let2 (.mul .w64) (.var 22) (.imm 4) (.let2 (.add .w64)
  (.var 28) (.var 0) (.let2 .or (.var 18) (.imm 524288) (.store 4 (.var 0) (.var 1) (.let2 (.add
  .w64) (.var 44) (.imm 472) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 3) (.let1 .id
  (.var 18) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 49) (.imm 472) (.store 8
  (.var 1) (.var 0) (.group [(.jump 2 [(.var 15)])] (.let2 (.add .w64) (.var 50) (.imm 488) (.load
  8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 53)
  (.imm 488) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 56)
  (.imm 488) (.store 8 (.var 1) (.var 0) (.jump 0 [])))))) (.jump 0 [])))))))))))))))))))] (.jump 0
  [(.imm 0)])))))) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 7) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 18) (.imm 3) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0) (.load 4 (.var 0) (.let2 .and (.var
  14) (.imm 2147483647) (.let1 (.trunc .w32) (.var 25) (.call 50 [(.var 45), (.var 2), (.var 1),
  (.var 0), (.imm 2)] (.jnz (.var 0) (.let2 (.add .w32) (.var 10) (.imm 1) (.jump 0 [(.var 0)]))
  (.let2 (.add .w64) (.var 46) (.imm 760) (.store 8 (.imm 1) (.var 0) (.call 149 [(.var 47)] (.ret
  [(.imm 0)])))))))))))))) (.jump 1 [(.var 1)])))] (.jump 0 [(.imm 0)]))))] (.group [(.let2 (.cmp
  .ult .w32) (.var 0) (.var 5) (.jnz (.var 0) (.let2 (.add .w64) (.var 16) (.imm 3) (.let1 .id
  (.var 2) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 25) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.add .w32) (.var 7) (.imm 1) (.jump 1
  [(.var 0)]))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 24) (.jnz (.var 0)
  (.let1 .id (.var 2) (.let2 (.add .w64) (.var 32) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8)
  (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sgt
  .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 2 [(.imm 1), (.var 16)]) (.jump 0 [])))))))))
  (.jump 0 []))))))))))) (.jump 1 [(.imm 0), (.var 1)])))] (.jump 0 [(.imm 0)]))) (.jump 0 [])))
  (.jump 0 []))))))))))))) (.jump 1 [])))))] (.jump 0 [(.imm 0)])))))))))) (.jump 0 [])))] (.jnz
  (.var 8) (.call 140 [(.var 10)] (.jump 0 [])) (.call 137 [(.var 10)] (.jump 0 [])))))))))))))))]
  (.let2 (.add .w64) (.var 2) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.call 70 [(.var 5), (.imm 0)] (.jump 0 [])) (.jump 0 []))))))

theorem ok_248 : UTblOkAt kissatModule kissatSigs 0 248 (.leaf uf_248) :=
  utbl_leaf_of_src (localIdx := 1) mem_of_Dense rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_enter_dense_mode_extended` (id 249, `Src.Dense[2]`). -/
@[expose] noncomputable def uf_249 : UFlat :=
  (.call 248 [(.var 1), (.var 0), (.imm 0)] (.ret [(.var 0)]))

theorem ok_249 : UTblOkAt kissatModule kissatSigs 0 249 (.leaf uf_249) :=
  utbl_leaf_of_src (localIdx := 2) mem_of_Dense rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_enter_dense_mode_cong` (id 250, `Src.Dense[3]`). -/
@[expose] noncomputable def uf_250 : UFlat :=
  (.call 248 [(.var 0), (.imm 0), (.imm 1)] (.ret [(.var 0)]))

theorem ok_250 : UTblOkAt kissatModule kissatSigs 0 250 (.leaf uf_250) :=
  utbl_leaf_of_src (localIdx := 3) mem_of_Dense rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_enter_dense_mode` (id 251, `Src.Dense[4]`). -/
@[expose] noncomputable def uf_251 : UFlat :=
  (.call 248 [(.var 0), (.imm 1), (.imm 0)] (.ret [(.var 0)]))

theorem ok_251 : UTblOkAt kissatModule kissatSigs 0 251 (.leaf uf_251) :=
  utbl_leaf_of_src (localIdx := 4) mem_of_Dense rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_resume_sparse_nosort` (id 252, `Src.Dense[5]`). -/
@[expose] noncomputable def uf_252 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 1016) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 1)
  (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret
  [(.imm 20)]) (.let2 (.add .w64) (.var 4) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 136 [(.var 7)] (.call 135 [(.var 7)]
  (.let2 (.add .w64) (.var 7) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 10) (.imm 152) (.store 8 (.imm 0) (.var
  0) (.call 123 [(.var 11)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 13) (.imm 1024) (.store 8 (.imm 1) (.var 0) (.ret [(.imm 20)]))) (.let2 (.add .w64)
  (.var 13) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.group [(.ret [(.imm 1)])] (.let2 (.add .w64) (.var 16) (.imm 160) (.load 8
  (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 19)
  (.imm 512) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 124
  [(.var 22)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.ret [(.imm 20)]) (.let2
  (.cmp .ne .w64) (.var 1) (.imm 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.jump 0 [])))))) (.jump 0
  []))))) (.jump 0 [])))))))))))))))))))))))))))))))

theorem ok_252 : UTblOkAt kissatModule kissatSigs 0 252 (.leaf uf_252) :=
  utbl_leaf_of_src (localIdx := 5) mem_of_Dense rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_congruence` (id 296, `Src.Congruence[38]`). -/
@[expose] noncomputable def uf_296 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 928) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.imm
  256) (.jnz (.var 0) (.ret [(.imm 1)]) (.let2 (.cmp .eq .w64) (.var 3) (.imm 0) (.jnz (.var 0)
  (.ret [(.imm 1)]) (.let2 (.add .w64) (.var 5) (.imm 1136) (.store 8 (.imm 0) (.var 0) (.call 274
  [(.var 6), (.var 5)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 8) (.imm 1136) (.store 8 (.imm 0) (.var 0) (.ret [(.imm 20)]))) (.let2 (.add .w64) (.var 8)
  (.imm 776) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var
  0) (.let2 (.add .w64) (.var 12) (.imm 816) (.load 8 (.var 0) (.let2 (.add .w64) (.var 14) (.imm
  864) (.load 8 (.var 0) (.let2 (.add .w64) (.var 16) (.imm 920) (.load 8 (.var 0) (.group [(.let2
  (.cmp .ult .w64) (.var 0) (.var 7) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2
  (.add .w64) (.var 7) (.var 0) (.let1 (.trunc .w32) (.var 3) (.store 4 (.var 0) (.var 1) (.let2
  (.add .w64) (.var 4) (.imm 1) (.jump 0 [(.var 0)])))))) (.group [(.let2 (.cmp .ult .w64) (.var 0)
  (.var 11) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 7) (.var
  0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0)])))))
  (.let2 (.add .w64) (.var 22) (.imm 144) (.load 8 (.var 0) (.let2 (.add .w64) (.var 24) (.imm 928)
  (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 3) (.let1 (.sext .w32 .w64) (.imm 3) (.let2
  (.lshr .w64) (.var 1) (.var 0) (.group [(.call 277 [(.var 30), (.imm 0), (.var 0), (.var 29)]
  (.group [(.let2 (.add .w64) (.var 32) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var
  0) (.imm 0) (.group [(.group [(.let2 (.add .w64) (.var 40) (.imm 112) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 42) (.imm 64) (.load 8 (.var 0) (.let1 .bnot (.var 6) (.group [(.group [(.group
  [(.group [(.group [(.group [(.let2 (.add .w64) (.var 51) (.imm 104) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 53) (.imm 120) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0)
  (.var 44) (.jnz (.var 0) (.let2 (.shl .w64) (.var 1) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 6) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.shl .w64)
  (.var 6) (.imm 1) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 12) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.group [(.let2 (.add
  .w64) (.var 12) (.imm 1) (.jump 1 [(.var 0)]))] (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 7) (.var 1) (.group [(.let2 (.cmp .ult .w64) (.var 1) (.var 2)
  (.jnz (.var 0) (.let2 (.mul .w64) (.var 2) (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0) (.load
  4 (.var 0) (.group [(.jump 1 [(.var 1), (.var 0)])] (.let2 .and (.var 0) (.imm 2147483648) (.let2
  (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 6) (.imm 4) (.let2
  (.add .w64) (.var 24) (.var 0) (.store 4 (.var 4) (.var 0) (.let2 (.add .w64) (.var 8) (.imm 1)
  (.let2 (.add .w64) (.var 10) (.imm 1) (.jump 0 [(.var 0), (.var 1)])))))) (.let2 (.add .w64)
  (.var 7) (.imm 2) (.jump 0 [(.var 0), (.var 7)]))))))))) (.let2 (.shl .w64) (.var 17) (.imm 1)
  (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 23) (.var 0) (.let2 (.sub .w64) (.var 5) (.var 15) (.let1 (.trunc .w32) (.var 0) (.store 4
  (.var 0) (.var 2) (.group [(.jump 2 [])] (.let2 (.cmp .ult .w64) (.var 7) (.var 9) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 80) (.imm 464) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 12) (.var 10)
  (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 84) (.imm 464) (.store 8 (.var 1)
  (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 16) (.jnz (.var 0) (.let2 (.mul .w64)
  (.var 1) (.imm 4) (.let2 (.add .w64) (.var 33) (.var 0) (.store 4 (.imm 4294967295) (.var 0)
  (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0)]))))) (.jump 1 [(.var 1)])))] (.jump 0
  [(.var 13)])))))))) (.jump 0 [(.var 8)])))))))))))))] (.jump 0 [(.var 8), (.var 8)]))) (.jump 0
  []))))))))))))))) (.group [(.jnz (.var 6) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 48)
  (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 44) (.var 0) (.store
  4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0)]))))) (.let2 (.add
  .w64) (.var 59) (.imm 1144) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 60) (.imm 1136)
  (.store 8 (.imm 0) (.var 0) (.ret [(.imm 20)])))))))] (.jump 0 [(.imm 0)])) (.group [(.let1
  (.sext .w32 .w64) (.imm 0) (.group [(.call 286 [(.var 64), (.var 63)] (.let2 (.cmp .eq .w64)
  (.var 0) (.imm 20) (.jnz (.var 0) (.group [(.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 57)
  (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 53) (.var 0) (.store
  4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0)]))))) (.let2 (.add
  .w64) (.var 68) (.imm 1144) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 69) (.imm 1136)
  (.store 8 (.imm 0) (.var 0) (.ret [(.imm 20)])))))))] (.jump 0 [(.imm 0)]))] (.jnz (.var 5)
  (.call 295 [(.var 66), (.var 4), (.var 2)] (.jump 0 [])) (.jump 0 []))) (.group [(.group [(.group
  [(.let2 (.cmp .ult .w64) (.var 0) (.var 57) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4)
  (.let2 (.add .w64) (.var 53) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 3)
  (.imm 1) (.jump 0 [(.var 0)]))))) (.let2 (.add .w64) (.var 68) (.imm 1144) (.store 8 (.imm 0)
  (.var 0) (.let2 (.add .w64) (.var 69) (.imm 1136) (.store 8 (.imm 0) (.var 0) (.group [(.ret
  [(.var 0)])] (.let2 (.add .w64) (.var 70) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .ne .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 20)]) (.jump 0 [(.imm 1)]))))))))))))] (.jump 0
  [(.imm 0)]))] (.let2 (.add .w64) (.var 66) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .eq .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 61) (.jnz (.var
  0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 2) (.var 0) (.let1 (.trunc .w32)
  (.var 0) (.group [(.let2 (.add .w64) (.var 5) (.imm 1) (.jump 1 [(.var 1), (.var 0)]))] (.let1
  .id (.var 0) (.let2 (.add .w64) (.var 32) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0)
  (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq .w32) (.var 1)
  (.var 0) (.jnz (.var 0) (.let1 .id (.var 7) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 70) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.var 11) (.jnz (.var
  0) (.let2 (.add .w64) (.var 17) (.imm 1) (.jump 0 [(.var 0)])) (.jump 0 [(.var 17)]))))))) (.jump
  0 [(.var 12)]))))))))))))) (.group [(.jump 2 [])] (.let2 (.cmp .ugt .w64) (.var 2) (.imm 0) (.jnz
  (.var 0) (.jnz (.var 12) (.jump 0 []) (.call 140 [(.var 73)] (.jump 0 []))) (.jump 0 []))))))]
  (.jump 0 [(.imm 0), (.imm 0)])) (.jump 0 []))))))] (.jnz (.var 5) (.let2 (.add .w64) (.var 66)
  (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 295
  [(.var 69), (.var 7), (.var 5)] (.jump 0 [])) (.jump 0 []))))) (.jump 0 []))))))] (.jnz (.var 2)
  (.let2 (.add .w64) (.var 60) (.imm 504) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 4) (.group [(.group
  [(.jump 2 [(.var 1), (.var 3), (.var 2), (.var 0)])] (.let2 (.cmp .ne .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.call 294 [(.var 68), (.var 2), (.var 1)] (.jump 0 [(.var 11), (.var 0)])) (.jump
  0 [(.imm 0), (.imm 0)]))))] (.group [(.group [(.jump 2 [(.var 1), (.var 0)])] (.let2 (.add .w64)
  (.var 65) (.imm 440) (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.var 2) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 68) (.imm 424) (.load 8 (.var 0) (.let2 (.add .w64) (.var 70) (.imm 440)
  (.load 8 (.var 0) (.jump 0 [(.var 2), (.var 0)]))))) (.group [(.jump 1 [(.var 1), (.var 0)])]
  (.let2 (.add .w64) (.var 68) (.imm 768) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.var 7) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 73) (.imm 848) (.load 8 (.var 0) (.let2 (.add .w64) (.var 75) (.imm 768)
  (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.jump 0
  [(.var 4), (.var 0)]))))))) (.jump 0 [(.var 13), (.imm 0)])))))))))))))] (.let2 (.add .w64) (.var
  65) (.imm 32) (.load 8 (.var 0) (.let2 (.add .w64) (.var 67) (.imm 48) (.load 8 (.var 0) (.let2
  (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 70) (.imm 32) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 72) (.imm 48) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 2)
  (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.var 10) (.jnz (.var 0) (.let2 (.add .w64) (.var 76)
  (.imm 112) (.load 8 (.var 0) (.let2 (.add .w64) (.var 78) (.imm 48) (.load 8 (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0) (.let2 (.add .w64) (.var 82)
  (.imm 32) (.load 8 (.var 0) (.let2 (.add .w64) (.var 84) (.imm 48) (.load 8 (.var 0) (.let2 (.sub
  .w64) (.var 2) (.var 0) (.jump 1 [(.var 5), (.var 0)])))))))))))) (.jump 0 [])))))))) (.jump 0
  [])))))))))))))) (.jump 0 [(.var 2), (.var 0), (.imm 0), (.imm 0)]))))] (.group [(.let2 (.cmp
  .ult .w64) (.var 0) (.var 48) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64)
  (.var 2) (.var 0) (.let1 (.trunc .w32) (.var 0) (.group [(.let2 (.add .w64) (.var 4) (.imm 1)
  (.jump 1 [(.var 0)]))] (.let1 .id (.var 0) (.let2 (.add .w64) (.var 19) (.var 0) (.load 1 (.var
  0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1)
  (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.call 258 [(.var 55), (.var 7)] (.let2
  (.cmp .ne .w32) (.var 0) (.var 8) (.jnz (.var 0) (.jump 2 [(.imm 1), (.var 13)]) (.jump 0 []))))
  (.jump 0 []))))))))))))) (.jump 1 [(.imm 0), (.var 1)])))] (.jump 0 [(.imm 0)]))))] (.let2 (.add
  .w64) (.var 57) (.imm 464) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 2) (.let2 (.add
  .w64) (.var 60) (.imm 40) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var
  0) (.call 49 [(.var 63)] (.jump 0 [])) (.jump 0 [])))))))))))] (.jump 0 [(.imm 0)]))))))] (.jnz
  (.var 0) (.jump 0 [(.var 0)]) (.jnz (.var 10) (.group [(.jump 1 [(.var 0)])] (.call 283 [(.var
  50), (.var 18), (.var 11), (.var 49)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0)
  (.jump 0 [(.imm 1)]) (.jump 0 [(.var 2)]))))) (.jump 0 [(.var 0)]))))] (.jnz (.var 0) (.jump 0
  [(.var 0)]) (.let2 (.add .w64) (.var 49) (.imm 152) (.load 8 (.var 0) (.let2 (.add .w64) (.var
  51) (.imm 144) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0) (.call
  255 [(.var 54)] (.jnz (.var 0) (.jump 0 [(.var 6)]) (.jump 0 [(.imm 1)]))) (.jump 0 [(.var
  5)])))))))))] (.jnz (.var 0) (.jump 0 [(.var 0)]) (.call 275 [(.var 48), (.var 9)] (.let2 (.cmp
  .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.var 2)]))))))] (.jnz
  (.var 9) (.jump 0 [(.var 9)]) (.let2 (.add .w64) (.var 47) (.imm 152) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 49) (.imm 144) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0)
  (.jnz (.var 0) (.call 255 [(.var 52)] (.jnz (.var 0) (.jump 0 [(.var 15)]) (.jump 0 [(.imm 1)])))
  (.jump 0 [(.var 14)])))))))))] (.let2 (.add .w64) (.var 47) (.imm 48) (.load 8 (.var 0) (.let2
  (.cmp .ult .w64) (.var 3) (.var 0) (.jnz (.var 0) (.jnz (.var 3) (.let2 (.mul .w64) (.var 4)
  (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 7) (.imm
  2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 13) (.var 0) (.load 4 (.var 0)
  (.let1 (.trunc .w32) (.var 11) (.call 42 [(.var 58), (.var 0)] (.let1 .id (.var 0) (.group
  [(.jump 2 [(.var 1), (.var 0)])] (.let2 .or (.imm 524288) (.imm 4194304) (.let2 .and (.var 8)
  (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.cmp .uge .w32) (.var 6)
  (.imm 3) (.jnz (.var 0) (.group [(.group [(.jump 2 [(.var 1)])] (.jnz (.var 1) (.let2 (.mul .w64)
  (.var 20) (.imm 4) (.let2 (.add .w64) (.var 25) (.var 0) (.let2 .or (.var 15) (.imm 524288)
  (.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 69) (.imm 472) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 0) (.imm 3) (.let1 .id (.var 15) (.let2 (.add .w64) (.var 1) (.var 0) (.let2
  (.add .w64) (.var 74) (.imm 472) (.store 8 (.var 1) (.var 0) (.group [(.jump 1 [(.var 28), (.var
  9)])] (.let2 (.add .w64) (.var 75) (.imm 488) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0)
  (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 78) (.imm 488) (.load 8 (.var 0) (.let2 (.sub
  .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 81) (.imm 488) (.store 8 (.var 1) (.var 0)
  (.jump 0 [])))))) (.jump 0 []))))))))))))))))) (.let2 .and (.var 9) (.imm 2147483647) (.group
  [(.jump 1 [(.var 1), (.var 0)])] (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 11) (.jnz (.var
  0) (.let2 (.add .w64) (.var 23) (.imm 3) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 1) (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.load 4 (.var 0)
  (.let1 (.trunc .w32) (.var 29) (.call 50 [(.var 76), (.var 1), (.var 9), (.var 0), (.imm 2)]
  (.jnz (.var 0) (.let2 (.add .w32) (.var 9) (.imm 1) (.jump 0 [(.var 0)])) (.let2 (.add .w64)
  (.var 77) (.imm 760) (.store 8 (.imm 1) (.var 0) (.jump 1 [(.imm 0), (.var 10)]))))))))))))
  (.jump 1 [(.var 22), (.var 1)])))] (.jump 0 [(.imm 0)]))))))] (.group [(.let2 (.cmp .ult .w32)
  (.var 0) (.var 8) (.jnz (.var 0) (.let2 (.add .w64) (.var 20) (.imm 3) (.let1 .id (.var 2) (.let2
  (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 28)
  (.var 0) (.load 4 (.var 0) (.group [(.let2 (.add .w32) (.var 7) (.imm 1) (.jump 1 [(.var 0)]))]
  (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 61) (.jnz (.var 0) (.let1 .id (.var 2)
  (.let2 (.add .w64) (.var 31) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1
  (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sgt .w32) (.var 1) (.var
  0) (.jnz (.var 0) (.jump 2 [(.imm 1), (.var 16)]) (.jump 0 []))))))))) (.jump 0 [])))))))))))
  (.jump 1 [(.imm 0), (.var 1)])))] (.jump 0 [(.imm 0)]))) (.jump 0 [(.var 17)]))) (.jump 0 [(.var
  16)])))))))))))))))) (.jump 0 [])) (.jump 0 []))))))] (.jump 0 [(.imm 0), (.var 0)])))))))] (.jnz
  (.var 0) (.let2 (.add .w64) (.var 36) (.imm 928) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0)
  (.var 6) (.group [(.group [(.let2 (.add .w64) (.var 40) (.imm 928) (.load 8 (.var 0) (.let2 (.sub
  .w64) (.var 0) (.var 2) (.let2 (.sub .w64) (.var 0) (.var 11) (.let2 (.add .w64) (.var 34) (.imm
  31) (.let1 (.sext .w32 .w64) (.imm 5) (.let2 (.lshr .w64) (.var 1) (.var 0) (.group [(.group
  [(.jump 4 [(.var 3), (.var 2), (.var 1), (.var 0)])] (.let2 (.add .w64) (.var 0) (.imm 60) (.let2
  (.cmp .ult .w64) (.var 5) (.var 0) (.jnz (.var 0) (.jump 0 [(.var 29), (.var 15), (.imm 0), (.imm
  0)]) (.group [(.group [(.let2 (.sub .w64) (.var 8) (.var 0) (.let2 (.sub .w64) (.var 0) (.var 1)
  (.let2 (.sub .w64) (.var 0) (.var 5) (.let2 (.sub .w64) (.var 0) (.var 3) (.let2 (.sub .w64)
  (.var 0) (.imm 12) (.group [(.group [(.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 1) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 16) (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 43) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 4) (.imm
  1) (.jump 0 [(.var 0)])))))) (.let2 (.add .w64) (.var 59) (.imm 1144) (.store 8 (.imm 0) (.var 0)
  (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 43) (.var 0) (.let1 (.trunc .w32)
  (.var 11) (.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 7) (.imm 1) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 47) (.var 0) (.let1 (.trunc .w32) (.var 14) (.store 4
  (.var 0) (.var 1) (.let2 (.add .w64) (.var 11) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 51) (.var 0) (.let1 (.trunc .w32) (.var 16) (.store 4 (.var 0) (.var 1)
  (.let2 (.add .w64) (.var 15) (.imm 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 55) (.var 0) (.let1 (.trunc .w32) (.var 19) (.store 4 (.var 0) (.var 1) (.let2 (.add .w64)
  (.var 19) (.imm 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 59) (.var 0)
  (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 22) (.imm 5) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 62) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64)
  (.var 25) (.imm 6) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 65) (.var 0)
  (.let1 (.trunc .w32) (.var 41) (.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 29) (.imm 7)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 69) (.var 0) (.let1 (.trunc .w32)
  (.var 31) (.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 33) (.imm 8) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 73) (.var 0) (.let1 (.trunc .w32) (.var 68) (.store 4
  (.var 0) (.var 1) (.let2 (.add .w64) (.var 37) (.imm 9) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 77) (.var 0) (.let1 (.trunc .w32) (.var 43) (.store 4 (.var 0) (.var 1)
  (.group [(.jump 6 [(.var 40), (.var 0), (.var 42), (.var 62)])] (.call 282 [(.var 97), (.var 65),
  (.var 41), (.var 96)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.jump 0 [(.imm
  1)]) (.jump 0 [(.var 64)]))))))))))))))))))))))))))))))))))))))))))))))))))))))))] (.jump 0
  [(.imm 0)]))] (.let2 (.cmp .ult .w64) (.var 0) (.var 25) (.jnz (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 1) (.let2 (.shl .w64) (.var 2) (.var 0) (.let2 (.cmp .ule .w64) (.var 0) (.var 20) (.jnz
  (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 5) (.var 0) (.jump 1 [(.var
  0)]))) (.jump 0 []))))) (.jump 0 []))))] (.jump 0 [(.imm 64)])))))))] (.let1 (.sext .w32 .w64)
  (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.cmp .ule .w64) (.var 0) (.imm 4194304)
  (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 4) (.var 0) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 45) (.var 0) (.let2 (.cmp .ult .w64) (.var 2)
  (.var 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 9) (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 19) (.let2 (.add .w64) (.var 0) (.var 14) (.let2 (.add .w64)
  (.var 0) (.imm 12) (.let2 (.cmp .ule .w64) (.var 0) (.var 20) (.jnz (.var 0) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 15) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 20) (.let2
  (.cmp .ule .w64) (.var 0) (.var 24) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl
  .w64) (.var 19) (.var 0) (.jump 1 [(.var 0)]))) (.jump 0 [])))))) (.jump 0 [])))))))) (.jump 0
  []))))))) (.jump 0 []))))))] (.jump 0 [(.imm 16)]))))))] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.var 1)])))))))))))] (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.cmp .ule .w64) (.var 0) (.var 2) (.jnz (.var 0) (.let2 (.cmp .ult .w64) (.var
  2) (.imm 8388608) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 4)
  (.var 0) (.jump 1 [(.var 0)]))) (.jump 0 []))) (.jump 0 [])))))] (.jump 0 [(.imm 64)]))))) (.jump
  0 [(.var 15), (.var 1), (.imm 0), (.var 0)])))] (.jnz (.var 0) (.jump 0 [(.imm 0)]) (.let2 (.cmp
  .ugt .w64) (.var 3) (.imm 0) (.jnz (.var 0) (.let2 (.cmp .ule .w64) (.var 4) (.var 6) (.jnz (.var
  0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)]))) (.jump 0 [(.imm 0)]))))))))] (.let2 (.cmp .ult
  .w64) (.var 0) (.var 1) (.jnz (.var 0) (.let1 (.trunc .w32) (.var 1) (.let1 (.trunc .w32) (.var
  3) (.call 293 [(.var 34), (.var 1), (.var 0), (.var 33)] (.let1 .id (.var 0) (.jump 0 [(.var
  0)]))))) (.jump 0 [(.var 1)])))))] (.let2 (.cmp .ugt .w64) (.var 0) (.imm 67108863) (.jnz (.var
  0) (.jump 0 [(.imm 67108863)]) (.jump 0 [(.var 1)])))))))))))))] (.jump 0 [(.imm 0)]))))] (.jump
  0 [(.imm 0)])))))))))))))))))))))))

theorem ok_296 : UTblOkAt kissatModule kissatSigs 0 296 (.leaf uf_296) :=
  utbl_leaf_of_src (localIdx := 38) mem_of_Congruence rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kitten_max_vars` (id 297, `Src.Kitten[0]`). -/
@[expose] noncomputable def uf_297 : UFlat :=
  (.let2 (.cmp .ult .w64) (.var 0) (.imm 24576) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .uge
  .w64) (.var 1) (.imm 524288) (.jnz (.var 0) (.ret [(.imm 8192)]) (.let2 (.sub .w64) (.var 2)
  (.imm 1312) (.let2D .udiv (.var 0) (.imm 45) (.let2 .and (.var 0) (.imm 18446744073709551552)
  (.let2 (.cmp .ult .w64) (.var 0) (.imm 512) (.jnz (.var 0) (.ret [(.imm 512)]) (.let2 (.cmp .ugt
  .w64) (.var 1) (.imm 8192) (.jnz (.var 0) (.ret [(.imm 8192)]) (.ret [(.var 2)]))))))))))))

theorem ok_297 : UTblOkAt kissatModule kissatSigs 0 297 (.leaf uf_297) :=
  utbl_leaf_of_src (localIdx := 0) mem_of_Kitten rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_sweep` (id 331, `Src.Sweep[18]`). -/
@[expose] noncomputable def uf_331 : UFlat :=
  (.let2 (.add .w64) (.var 2) (.imm 928) (.load 8 (.var 0) (.call 297 [(.var 0)] (.let2 (.cmp .eq
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 1)]) (.let2 (.cmp .eq .w64) (.var 5) (.imm 0)
  (.jnz (.var 0) (.ret [(.imm 1)]) (.let2 (.cmp .eq .w64) (.var 5) (.imm 0) (.jnz (.var 0) (.ret
  [(.imm 1)]) (.let2 (.add .w64) (.var 8) (.imm 864) (.load 8 (.var 0) (.let2 (.add .w64) (.var 10)
  (.imm 776) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 1) (.jnz (.var 0)
  (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 5) (.var 0) (.store 4 (.imm 0)
  (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0)]))))) (.call 330 [(.var 14),
  (.var 13), (.var 12)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.ret [(.imm 20)])
  (.group [(.ret [(.var 0)])] (.let2 (.add .w64) (.var 16) (.imm 1024) (.load 8 (.var 0) (.let2
  (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 20)]) (.jump 0 [(.imm
  1)])))))))))))] (.jump 0 [(.imm 0)])))))))))))))))

theorem ok_331 : UTblOkAt kissatModule kissatSigs 0 331 (.leaf uf_331) :=
  utbl_leaf_of_src (localIdx := 18) mem_of_Sweep rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_factor_steps_cap` (id 380, `Src.Factor[0]`). -/
@[expose] noncomputable def uf_380 : UFlat :=
  (.let2 (.cmp .uge .w64) (.var 0) (.imm 131072) (.jnz (.var 0) (.ret [(.imm 4096)]) (.let2 (.cmp
  .uge .w64) (.var 1) (.imm 32768) (.jnz (.var 0) (.ret [(.imm 1024)]) (.let2 (.cmp .uge .w64)
  (.var 2) (.imm 8192) (.jnz (.var 0) (.ret [(.imm 256)]) (.let2 (.cmp .uge .w64) (.var 3) (.imm
  1024) (.jnz (.var 0) (.ret [(.imm 64)]) (.let2 (.cmp .uge .w64) (.var 4) (.imm 256) (.jnz (.var
  0) (.ret [(.imm 32)]) (.let2 (.cmp .uge .w64) (.var 5) (.imm 64) (.jnz (.var 0) (.ret [(.imm 8)])
  (.ret [(.imm 0)])))))))))))))

theorem ok_380 : UTblOkAt kissatModule kissatSigs 0 380 (.leaf uf_380) :=
  utbl_leaf_of_src (localIdx := 0) mem_of_Factor rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_factor` (id 393, `Src.Factor[13]`). -/
@[expose] noncomputable def uf_393 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 928) (.load 8 (.var 0) (.call 380 [(.var 0)] (.let2 (.add .w64)
  (.var 4) (.imm 776) (.load 8 (.var 0) (.let2 (.add .w64) (.var 6) (.imm 768) (.load 8 (.var 0)
  (.let2 (.cmp .uge .w64) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 1)]) (.let2 (.cmp .eq .w32)
  (.var 5) (.imm 0) (.jnz (.var 0) (.ret [(.imm 1)]) (.let2 (.cmp .eq .w64) (.var 9) (.imm 0) (.jnz
  (.var 0) (.ret [(.imm 1)]) (.call 385 [(.var 11)] (.let2 (.add .w64) (.var 11) (.imm 760) (.load
  8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 60 [(.var 14)] (.ret
  [(.imm 1)])) (.let2 (.add .w64) (.var 14) (.imm 1136) (.store 8 (.var 14) (.var 0) (.let2 (.add
  .w64) (.var 15) (.imm 776) (.load 8 (.var 0) (.let2 (.add .w64) (.var 17) (.imm 768) (.load 8
  (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add
  .w64) (.var 21) (.imm 408) (.load 8 (.var 0) (.let2 (.add .w64) (.var 23) (.imm 864) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 25) (.imm 872) (.load 8 (.var 0) (.let2 (.add .w64) (.var 27)
  (.imm 800) (.load 8 (.var 0) (.let2 (.add .w64) (.var 29) (.imm 816) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 31) (.imm 64) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var
  13) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 13) (.var 0)
  (.store 4 (.imm 0) (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 13)
  (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.mul .w64) (.var 5) (.imm 4) (.let2 (.add .w64)
  (.var 13) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 7) (.imm 1)
  (.jump 0 [(.var 0)]))))))))))) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 20) (.jnz (.var 0)
  (.group [(.let2 (.add .w64) (.var 2) (.imm 1) (.jump 1 [(.var 1), (.var 0)]))] (.let2 (.mul .w64)
  (.var 1) (.imm 4) (.let2 (.add .w64) (.var 10) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0)
  (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm
  1) (.let2 (.shl .w64) (.var 7) (.var 0) (.let2 (.add .w64) (.var 12) (.var 0) (.load 1 (.var 0)
  (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1)
  (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.shl .w64) (.var 15) (.var 0) (.let1 (.trunc .w32) (.var 0) (.let2 .or (.var 0) (.imm 1) (.group
  [(.group [(.jump 2 [(.var 0)])] (.let2 (.mul .w64) (.var 19) (.imm 4) (.let2 (.add .w64) (.var
  28) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 64) (.let2 (.cmp .ne .w32) (.var 0)
  (.imm 0) (.jnz (.var 0) (.group [(.jump 1 [(.var 0)])] (.let1 .id (.var 6) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32)
  (.var 0) (.imm 1) (.jnz (.var 0) (.let1 .id (.var 10) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 43) (.var 0) (.store 4 (.var 14) (.var 0) (.let1 .id (.var 14) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 44) (.var 0) (.store 4 (.var 16) (.var 0) (.call
  382 [(.var 47), (.var 45), (.var 41), (.var 16)] (.let2 (.add .w32) (.var 16) (.imm 1) (.jump 0
  [(.var 0)]))))))))))) (.jump 0 [(.var 10)])))))))) (.jump 0 [(.var 5)]))))))))] (.let2 (.mul
  .w64) (.var 18) (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0) (.load 4 (.var 0) (.let2 .and
  (.var 0) (.imm 32) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.jump 1
  [(.var 0)])] (.let1 .id (.var 6) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  31) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32) (.var 0) (.imm 1) (.jnz (.var 0) (.let1
  .id (.var 29) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 42) (.var 0) (.store
  4 (.var 14) (.var 0) (.let1 .id (.var 14) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 43) (.var 0) (.store 4 (.var 35) (.var 0) (.call 382 [(.var 46), (.var 44), (.var 40),
  (.var 35)] (.let2 (.add .w32) (.var 35) (.imm 1) (.jump 0 [(.var 0)]))))))))))) (.jump 0 [(.var
  29)])))))))) (.jump 0 [(.var 24)])))))))))))) (.jump 0 [(.var 15)])))))))))) (.jump 0 [(.var
  7)])))))))) (.group [(.group [(.let2 (.add .w64) (.var 39) (.imm 776) (.load 8 (.var 0) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.group [(.let2 (.cmp .ult .w64)
  (.var 0) (.var 1) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var
  21) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64)
  (.var 21) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 5) (.imm 1) (.jump 0
  [(.var 0)])))))))) (.let2 (.add .w64) (.var 45) (.imm 216) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 47) (.imm 776) (.load 8 (.var 0) (.group [(.let2 (.cmp .ugt .w64) (.var 0) (.var 33) (.jnz
  (.var 0) (.let2 (.sub .w64) (.var 1) (.imm 1) (.group [(.jump 1 [(.var 0)])] (.let2 (.mul .w64)
  (.var 0) (.imm 8) (.let2 (.add .w64) (.var 6) (.var 0) (.load 8 (.var 0) (.let2 (.cmp .ne .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 4) (.imm 8) (.let2 (.add .w64) (.var
  10) (.var 0) (.store 8 (.imm 0) (.var 0) (.let1 (.trunc .w32) (.var 6) (.call 62 [(.var 59),
  (.var 0)] (.jump 0 [])))))) (.jump 0 [])))))))) (.let2 (.add .w64) (.var 51) (.imm 776) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 53) (.imm 376) (.load 8 (.var 0) (.let2 (.add .w64) (.var 55)
  (.imm 384) (.load 8 (.var 0) (.let2 (.add .w64) (.var 57) (.imm 608) (.load 8 (.var 0) (.group
  [(.group [(.let2 (.add .w64) (.var 61) (.imm 640) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64)
  (.var 62) (.imm 616) (.load 8 (.var 0) (.let2 (.add .w64) (.var 64) (.imm 624) (.store 8 (.var 1)
  (.var 0) (.let2 (.add .w64) (.var 65) (.imm 632) (.store 8 (.var 5) (.var 0) (.group [(.call 60
  [(.var 66)] (.ret [(.imm 1)]))] (.let2 (.cmp .eq .w32) (.var 27) (.imm 0) (.jnz (.var 0) (.let2
  (.add .w64) (.var 67) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 70) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var
  0) (.imm 0) (.jnz (.var 0) (.call 36 [(.var 73), (.imm 24)] (.call 37 [(.var 74), (.imm 26),
  (.var 0)] (.jump 0 []))) (.jump 0 []))))) (.jump 0 []))))) (.jump 0 []))))))))))))] (.let2 (.cmp
  .ult .w64) (.var 1) (.var 8) (.jnz (.var 0) (.let2 (.cmp .ult .w64) (.var 1) (.var 9) (.jnz (.var
  0) (.let2 (.add .w64) (.var 2) (.imm 1) (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64)
  (.var 8) (.var 0) (.let1 (.trunc .w32) (.var 2) (.store 4 (.var 0) (.var 1) (.let2 (.mul .w64)
  (.var 7) (.imm 4) (.let2 (.add .w64) (.var 13) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0)
  (.jump 1 [(.var 0), (.var 7)])))))))))) (.jump 0 []))) (.jump 0 []))))] (.jump 0 [(.var 0), (.imm
  0)]))))))))))))] (.jump 0 [(.var 0)]))))))))] (.jump 0 [(.imm 0)]))))))] (.let2 (.cmp .ugt .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 40) (.imm 776) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 42) (.imm 768) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 45) (.imm 1136) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 48) (.imm 760) (.load 8 (.var 0) (.let2
  (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.load 4 (.var 0) (.let2 (.sub
  .w32) (.var 16) (.imm 1) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 31) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.group [(.let2 (.lshr .w32) (.var
  4) (.imm 1) (.group [(.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 34) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .eq .w32) (.var
  0) (.imm 0) (.jnz (.var 0) (.jump 3 [(.var 11)]) (.let1 .id (.var 7) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 40) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.var 10)
  (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 3 [(.var 17)]) (.let1 .id (.var
  18) (.let2 (.add .w64) (.var 41) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1
  (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .ne .w32) (.var 1) (.var
  0) (.jnz (.var 0) (.jump 3 [(.var 24)]) (.let1 .id (.var 20) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 53) (.var 0) (.let1 .id (.var 23) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 56) (.var 0) (.load 4 (.var 0) (.let1 (.not .w32) (.var 26) (.let2 .and
  (.var 1) (.var 0) (.store 4 (.var 0) (.var 6) (.let1 .id (.var 34) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 60) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ule .w32) (.var 0)
  (.imm 1) (.jnz (.var 0) (.jump 3 [(.var 38)]) (.group [(.jump 4 [(.var 0)])] (.call 391 [(.var
  94), (.var 39), (.var 77)] (.jnz (.var 0) (.let2 (.add .w64) (.var 95) (.imm 920) (.load 8 (.var
  0) (.let2 (.add .w64) (.var 97) (.imm 112) (.load 8 (.var 0) (.let2 (.add .w64) (.var 99) (.imm
  928) (.load 8 (.var 0) (.call 380 [(.var 0)] (.let2 (.add .w64) (.var 102) (.imm 1144) (.load 8
  (.var 0) (.let1 (.trunc .w32) (.var 0) (.let2 (.add .w64) (.var 105) (.imm 776) (.load 8 (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var
  109) (.imm 808) (.load 8 (.var 0) (.let2 (.add .w64) (.var 111) (.imm 856) (.load 8 (.var 0)
  (.let2 (.add .w32) (.var 8) (.imm 1) (.group [(.let2 (.cmp .ugt .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let2 (.sub .w32) (.var 1) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.load 4 (.var 0) (.let2 .xor (.var 0) (.imm 1)
  (.group [(.group [(.let2 (.add .w32) (.var 23) (.var 7) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.load 4 (.var 0) (.let2 (.mul .w32)
  (.imm 2) (.var 28) (.let2 (.add .w32) (.var 0) (.var 13) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 37) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.cmp
  .ult .w32) (.var 0) (.var 2) (.jnz (.var 0) (.let2 (.add .w32) (.var 9) (.var 1) (.let1 .id (.var
  0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 45) (.var 0) (.load 4 (.var 0)
  (.group [(.let2 (.add .w32) (.var 7) (.imm 1) (.jump 1 [(.var 1), (.var 0)]))] (.let2 .and (.var
  0) (.imm 2147483648) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 .and (.var 2)
  (.imm 2147483647) (.group [(.jump 1 [(.var 0)])] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64)
  (.var 0) (.var 39) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 39) (.var 0)
  (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2
  (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.cmp .ult .w64) (.var 19) (.var 47)
  (.jnz (.var 0) (.let1 .id (.var 10) (.let2 (.add .w64) (.var 47) (.var 0) (.let1 (.trunc .w8)
  (.imm 1) (.store 1 (.var 0) (.var 1) (.let2 (.mul .w64) (.var 23) (.imm 4) (.let2 (.add .w64)
  (.var 48) (.var 0) (.store 4 (.var 15) (.var 0) (.let2 (.add .w64) (.var 25) (.imm 1) (.jump 0
  [(.var 0)]))))))))) (.jump 0 [(.var 20)]))) (.jump 0 [(.var 19)]))))))))) (.jump 0 [(.var
  12)])))))) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 0) (.imm 2) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 50) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.cmp .ult .w32)
  (.var 0) (.var 2) (.jnz (.var 0) (.let1 .id (.var 10) (.let2 (.add .w64) (.var 0) (.imm 3) (.let1
  .id (.var 3) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 60) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.add .w32) (.var 9) (.imm 1)
  (.jump 1 [(.var 1), (.var 0)]))] (.let2 (.cmp .ne .w32) (.var 0) (.var 39) (.jnz (.var 0) (.let1
  .id (.var 1) (.let2 (.cmp .ult .w64) (.var 0) (.var 54) (.jnz (.var 0) (.let1 .id (.var 3) (.let2
  (.add .w64) (.var 54) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 1)
  (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.cmp .ult
  .w64) (.var 19) (.var 62) (.jnz (.var 0) (.let1 .id (.var 11) (.let2 (.add .w64) (.var 62) (.var
  0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.let2 (.mul .w64) (.var 23) (.imm 4)
  (.let2 (.add .w64) (.var 63) (.var 0) (.store 4 (.var 16) (.var 0) (.let2 (.add .w64) (.var 25)
  (.imm 1) (.jump 0 [(.var 0)]))))))))) (.jump 0 [(.var 20)]))) (.jump 0 [(.var 19)])))))))))
  (.jump 0 [(.var 12)])))) (.jump 0 [(.var 10)]))))))))))) (.jump 1 [(.var 2)])))] (.jump 0 [(.var
  14), (.imm 0)])))))))))))))))) (.jump 3 [(.var 2), (.var 21)])))] (.jump 0 [(.var 11), (.imm
  0)])))))))))))))] (.let1 .id (.var 1) (.let2 (.cmp .ult .w64) (.var 0) (.var 16) (.jnz (.var 0)
  (.let1 .id (.var 3) (.let2 (.add .w64) (.var 16) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8)
  (.imm 0) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz
  (.var 0) (.let2 (.cmp .ult .w64) (.var 9) (.var 24) (.jnz (.var 0) (.let1 .id (.var 11) (.let2
  (.add .w64) (.var 24) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.let2
  (.mul .w64) (.var 13) (.imm 4) (.let2 (.add .w64) (.var 25) (.var 0) (.store 4 (.var 16) (.var 0)
  (.let2 (.add .w64) (.var 15) (.imm 1) (.jump 0 [(.var 0)]))))))))) (.jump 0 [(.var 10)]))) (.jump
  0 [(.var 9)]))))))))) (.jump 0 [(.var 2)])))))] (.let1 .id (.var 1) (.let2 (.cmp .ult .w64) (.var
  0) (.var 15) (.jnz (.var 0) (.let1 .id (.var 3) (.let2 (.add .w64) (.var 15) (.var 0) (.load 1
  (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq
  .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.cmp .ult .w64) (.var 17) (.var 23) (.jnz (.var 0)
  (.let1 .id (.var 11) (.let2 (.add .w64) (.var 23) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1
  (.var 0) (.var 1) (.let2 (.mul .w64) (.var 21) (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0)
  (.store 4 (.var 16) (.var 0) (.let2 (.add .w64) (.var 23) (.imm 1) (.jump 0 [(.var 0)])))))))))
  (.jump 0 [(.var 18)]))) (.jump 0 [(.var 17)]))))))))) (.jump 0 [(.var 10)]))))))))))) (.group
  [(.let2 (.cmp .ult .w64) (.var 0) (.var 3) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4)
  (.let2 (.add .w64) (.var 7) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64)
  (.var 12) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64)
  (.var 7) (.imm 1) (.jump 0 [(.var 0)]))))))))) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 6)
  (.jnz (.var 0) (.let1 .id (.var 2) (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.shl .w64) (.var 1)
  (.var 0) (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 13) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 0) (.let2 .or (.var 4) (.var 0) (.call 392 [(.var 130), (.var 105),
  (.var 103), (.var 99), (.var 21), (.var 0)] (.let2 (.add .w64) (.var 10) (.imm 1) (.jump 0 [(.var
  1), (.var 0)]))))))))))) (.jump 3 [(.var 2)])))] (.jump 0 [(.var 63), (.imm 0)]))))] (.jump 0
  [(.imm 0)]))))] (.jump 0 [(.imm 0), (.var 0)]))))))))))))))))))))) (.jump 0 [(.var
  39)]))))))))))))))))))))))))))))))))))))))))))] (.let2 .and (.var 5) (.imm 1) (.let2 (.cmp .ne
  .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 64)]) (.jump 0 [(.imm 32)]))))))] (.let2
  (.cmp .ugt .w32) (.var 3) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 37) (.var 0) (.let1 .id (.var 7) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 40) (.var 0) (.load 4 (.var 0) (.store 4 (.var
  0) (.var 4) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 44) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 46) (.var 0) (.store 4 (.imm 0) (.var 0) (.call 383 [(.var 49), (.var
  47), (.var 43), (.imm 0), (.var 18)] (.jump 0 [])))))))))))))))))) (.jump 0 [])))))))))))))
  (.jump 0 []))))) (.jump 0 []))))) (.jump 0 []))))))) (.jump 0 []))))] (.jump 0 [(.var 2)]))))]
  (.jump 0 [(.imm 0), (.imm 0)]))))] (.jump 0 [(.imm 0)]))))))))))))))))))))))))))))))))))))))))

theorem ok_393 : UTblOkAt kissatModule kissatSigs 0 393 (.leaf uf_393) :=
  utbl_leaf_of_src (localIdx := 13) mem_of_Factor rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_probe_delta_ticks` (id 397, `Src.Probe[0]`). -/
@[expose] noncomputable def uf_397 : UFlat :=
  (.jnz (.var 0) (.ret [(.imm 10000000)]) (.call 90 [(.var 1), (.imm 0)] (.group [(.group [(.ret
  [(.var 0)])] (.let2 (.cmp .ugt .w64) (.var 0) (.imm 10000000) (.jnz (.var 0) (.jump 0 [(.var 1)])
  (.jump 0 [(.imm 10000000)]))))] (.let2 (.add .w64) (.var 2) (.imm 600) (.load 8 (.var 0) (.let2
  (.cmp .ugt .w64) (.var 0) (.var 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 5) (.imm 600) (.load 8
  (.var 0) (.let2 (.sub .w64) (.var 0) (.var 5) (.jump 0 [(.var 0)])))) (.jump 0 [(.imm 0)]))))))))

theorem ok_397 : UTblOkAt kissatModule kissatSigs 0 397 (.leaf uf_397) :=
  utbl_leaf_of_src (localIdx := 0) mem_of_Probe rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_probe` (id 398, `Src.Probe[1]`). -/
@[expose] noncomputable def uf_398 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 520) (.load 8 (.var 0) (.let2 (.add .w64) (.var 3) (.imm 520)
  (.store 8 (.imm 1) (.var 0) (.group [(.call 397 [(.var 4), (.var 3)] (.let2 (.add .w64) (.var 5)
  (.imm 984) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 8)
  (.imm 984) (.store 8 (.var 1) (.var 0) (.group [(.group [(.call 117 [(.var 9)] (.group [(.let2
  (.add .w64) (.var 9) (.imm 520) (.store 8 (.var 7) (.var 0) (.let2 (.add .w64) (.var 10) (.imm
  600) (.load 8 (.var 0) (.call 91 [(.var 12), (.imm 0), (.var 0)] (.ret [(.imm 1)]))))))] (.jnz
  (.var 8) (.jump 0 []) (.let2 (.add .w64) (.var 9) (.imm 984) (.load 8 (.var 0) (.call 13 [(.var
  0), (.imm 1)] (.call 5 [(.imm 4636737291354636288), (.var 0)] (.let2 (.add .w64) (.var 13) (.imm
  336) (.load 8 (.var 0) (.call 9 [(.var 2)] (.call 28 [(.var 16), (.var 0)] (.let2 (.add .w64)
  (.var 2) (.var 0) (.let2 (.add .w64) (.var 18) (.imm 976) (.store 8 (.var 1) (.var 0) (.jump 0
  [])))))))))))))))] (.let2 (.add .w64) (.var 9) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .eq
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 12) (.imm 760) (.load 8 (.var 0)
  (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.call 124 [(.var 15)] (.let2
  (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.let2 (.add .w64) (.var 17) (.imm 520) (.store
  8 (.var 15) (.var 0) (.let2 (.add .w64) (.var 18) (.imm 600) (.load 8 (.var 0) (.call 91 [(.var
  20), (.imm 0), (.var 0)] (.ret [(.imm 20)])))))) (.jump 1 []))))] (.let2 (.add .w64) (.var 15)
  (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [])
  (.let2 (.add .w64) (.var 18) (.imm 512) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.jump 0 []) (.jump 1 [])))))))))) (.jump 0 []))))) (.jump 0 []))))))] (.jnz
  (.var 8) (.group [(.let2D .udiv (.var 5) (.imm 50) (.call 235 [(.var 11), (.var 0)] (.let2 (.cmp
  .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.let2 (.add .w64) (.var 13) (.imm 520) (.store 8
  (.var 11) (.var 0) (.let2 (.add .w64) (.var 14) (.imm 600) (.load 8 (.var 0) (.call 91 [(.var
  16), (.imm 0), (.var 0)] (.ret [(.imm 20)])))))) (.group [(.group [(.let2 (.add .w64) (.var 14)
  (.imm 792) (.load 8 (.var 0) (.let2D .udiv (.var 0) (.imm 10) (.group [(.group [(.group [(.group
  [(.jump 7 [])] (.let2 (.add .w64) (.var 20) (.imm 792) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.cmp .ule .w64) (.var 5) (.var 3) (.jnz (.var 0) (.call
  36 [(.var 24), (.imm 24)] (.call 36 [(.var 25), (.imm 26)] (.let2 (.cmp .ugt .w64) (.var 1) (.var
  0) (.jnz (.var 0) (.group [(.jump 1 [])] (.call 249 [(.var 27), (.imm 0)] (.jnz (.var 0) (.call
  90 [(.var 28), (.imm 1)] (.let2 .and (.var 0) (.imm 4294967295) (.let2 (.add .w64) (.var 0) (.imm
  1) (.let1 (.not .w64) (.imm 4294967295) (.let2 .and (.var 3) (.var 0) (.let2 .and (.var 2) (.imm
  4294967295) (.let2 .or (.var 1) (.var 0) (.call 91 [(.var 35), (.imm 1), (.var 0)] (.group
  [(.call 393 [(.var 36), (.var 0)] (.call 252 [(.var 37)] (.let2 (.cmp .eq .w64) (.var 0) (.imm
  20) (.jnz (.var 0) (.let2 (.add .w64) (.var 39) (.imm 520) (.store 8 (.var 37) (.var 0) (.let2
  (.add .w64) (.var 40) (.imm 600) (.load 8 (.var 0) (.call 91 [(.var 42), (.imm 0), (.var 0)]
  (.ret [(.imm 20)])))))) (.jump 1 [])))))] (.let2 (.cmp .ule .w64) (.var 4) (.imm 1) (.jnz (.var
  0) (.jump 0 [(.imm 700000000)]) (.let2D .udiv (.var 31) (.imm 20) (.jump 0 [(.var
  0)]))))))))))))) (.let2 (.add .w64) (.var 28) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .ne
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 31) (.imm 520) (.store 8 (.var
  29) (.var 0) (.let2 (.add .w64) (.var 32) (.imm 600) (.load 8 (.var 0) (.call 91 [(.var 34),
  (.imm 0), (.var 0)] (.ret [(.imm 20)])))))) (.jump 0 [])))))))) (.jump 0 []))))) (.jump 0 [])))
  (.jump 0 []))))))] (.let2 (.add .w64) (.var 19) (.imm 1000) (.load 8 (.var 0) (.let1 (.not .w64)
  (.imm 0) (.let2 (.sub .w64) (.var 0) (.imm 4) (.let2 (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz
  (.var 0) (.let1 (.not .w64) (.imm 0) (.jump 0 [(.var 0)])) (.let2 (.add .w64) (.var 24) (.imm
  1000) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 4) (.jump 0 [(.var 0)])))))))))))]
  (.let2 (.cmp .uge .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.imm
  19) (.jnz (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.let2 (.mul .w64) (.var 3) (.imm 10)
  (.jump 1 [(.var 1), (.var 0)]))) (.jump 0 []))) (.jump 0 []))))] (.jump 0 [(.imm 1), (.imm
  10)])))))] (.jnz (.var 0) (.call 246 [(.var 14)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 16) (.imm 520) (.store 8 (.var 14) (.var 0) (.let2 (.add .w64)
  (.var 17) (.imm 600) (.load 8 (.var 0) (.call 91 [(.var 19), (.imm 0), (.var 0)] (.ret [(.imm
  20)])))))) (.jump 0 [])))) (.jump 0 [])))] (.call 87 [(.var 13), (.imm 2)] (.jnz (.var 0) (.jump
  0 [(.var 4)]) (.group [(.jump 1 [(.var 0)])] (.call 251 [(.var 14)] (.jnz (.var 0) (.let2 (.add
  .w64) (.var 15) (.imm 432) (.load 8 (.var 0) (.let1 .id (.imm 32) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64)
  (.var 20) (.imm 1080) (.load 8 (.var 0) (.let2 (.add .w64) (.var 22) (.imm 776) (.load 8 (.var 0)
  (.let2D .udiv (.var 19) (.imm 10) (.call 331 [(.var 25), (.var 1), (.var 0)] (.let2 (.cmp .eq
  .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.call 252 [(.var 27)] (.let2 (.add .w64) (.var 28) (.imm
  520) (.store 8 (.var 26) (.var 0) (.let2 (.add .w64) (.var 29) (.imm 600) (.load 8 (.var 0)
  (.call 91 [(.var 31), (.imm 0), (.var 0)] (.ret [(.imm 20)]))))))) (.let2 (.add .w64) (.var 27)
  (.imm 1080) (.load 8 (.var 0) (.let1 .id (.imm 32) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 14) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.group [(.call 252 [(.var
  34)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.let2 (.add .w64) (.var 36) (.imm
  520) (.store 8 (.var 34) (.var 0) (.let2 (.add .w64) (.var 37) (.imm 600) (.load 8 (.var 0)
  (.call 91 [(.var 39), (.imm 0), (.var 0)] (.ret [(.imm 20)])))))) (.group [(.jump 2 [(.var 0)])]
  (.let2 (.cmp .ugt .w64) (.var 7) (.var 14) (.jnz (.var 0) (.let2 (.add .w64) (.var 37) (.imm 432)
  (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 34) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 2) (.var 0) (.store 4 (.imm 1) (.var 0) (.call 246 [(.var 42)] (.let2 (.cmp .eq
  .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.let2 (.add .w64) (.var 44) (.imm 520) (.store 8 (.var
  42) (.var 0) (.let2 (.add .w64) (.var 45) (.imm 600) (.load 8 (.var 0) (.call 91 [(.var 47),
  (.imm 0), (.var 0)] (.ret [(.imm 20)])))))) (.jump 0 [(.imm 0)])))))))))) (.jump 0 [(.var
  27)])))))))] (.group [(.call 88 [(.var 34), (.imm 2)] (.jump 1 []))] (.let2 (.cmp .ugt .w64)
  (.var 5) (.var 12) (.jnz (.var 0) (.let2 (.cmp .ugt .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.let2
  (.sub .w64) (.var 7) (.var 14) (.let2 (.mul .w64) (.var 0) (.imm 1000) (.let2 (.cmp .uge .w64)
  (.var 0) (.var 4) (.jnz (.var 0) (.call 89 [(.var 39), (.imm 2)] (.jump 1 [])) (.jump 0 [])))))
  (.jump 0 []))) (.jump 0 [])))))))))))))))))))))))))) (.let2 (.add .w64) (.var 15) (.imm 1024)
  (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 18) (.imm 520) (.store 8 (.var 16) (.var 0) (.let2 (.add .w64) (.var 19) (.imm 600) (.load
  8 (.var 0) (.call 91 [(.var 21), (.imm 0), (.var 0)] (.ret [(.imm 20)])))))) (.jump 0 [(.var
  8)])))))))))))))))] (.call 87 [(.var 9), (.imm 1)] (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.group
  [(.jump 1 [(.var 0)])] (.call 250 [(.var 10)] (.jnz (.var 0) (.let2 (.add .w64) (.var 11) (.imm
  1072) (.load 8 (.var 0) (.call 296 [(.var 13), (.imm 18446744073709551615)] (.let2 (.cmp .eq
  .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.call 252 [(.var 15)] (.let2 (.add .w64) (.var 16) (.imm
  520) (.store 8 (.var 14) (.var 0) (.let2 (.add .w64) (.var 17) (.imm 600) (.load 8 (.var 0)
  (.call 91 [(.var 19), (.imm 0), (.var 0)] (.ret [(.imm 20)]))))))) (.let2 (.add .w64) (.var 15)
  (.imm 1072) (.load 8 (.var 0) (.group [(.call 252 [(.var 17)] (.let2 (.cmp .eq .w64) (.var 0)
  (.imm 20) (.jnz (.var 0) (.let2 (.add .w64) (.var 19) (.imm 520) (.store 8 (.var 17) (.var 0)
  (.let2 (.add .w64) (.var 20) (.imm 600) (.load 8 (.var 0) (.call 91 [(.var 22), (.imm 0), (.var
  0)] (.ret [(.imm 20)])))))) (.group [(.jump 2 [(.var 0)])] (.let2 (.cmp .ugt .w64) (.var 2) (.var
  6) (.jnz (.var 0) (.let2 (.add .w64) (.var 20) (.imm 432) (.load 8 (.var 0) (.let1 (.sext .w32
  .w64) (.imm 34) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.store
  4 (.imm 1) (.var 0) (.call 246 [(.var 25)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var
  0) (.let2 (.add .w64) (.var 27) (.imm 520) (.store 8 (.var 25) (.var 0) (.let2 (.add .w64) (.var
  28) (.imm 600) (.load 8 (.var 0) (.call 91 [(.var 30), (.imm 0), (.var 0)] (.ret [(.imm
  20)])))))) (.jump 0 [(.imm 0)])))))))))) (.jump 0 [(.imm 1)])))))))] (.group [(.call 88 [(.var
  17), (.imm 1)] (.jump 1 []))] (.let2 (.cmp .ugt .w64) (.var 0) (.var 4) (.jnz (.var 0) (.let2
  (.sub .w64) (.var 1) (.var 5) (.let2 (.mul .w64) (.var 0) (.imm 1000) (.let2 (.add .w64) (.var
  20) (.imm 792) (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 2) (.var 0) (.jnz (.var 0) (.call
  89 [(.var 23), (.imm 1)] (.jump 1 [])) (.jump 0 []))))))) (.jump 0 [])))))))))))) (.let2 (.add
  .w64) (.var 11) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 14) (.imm 520) (.store 8 (.var 12) (.var 0) (.let2 (.add .w64)
  (.var 15) (.imm 600) (.load 8 (.var 0) (.call 91 [(.var 17), (.imm 0), (.var 0)] (.ret [(.imm
  20)])))))) (.jump 0 [(.imm 1)]))))))))))) (.group [(.jump 1 [])] (.group [(.let2 (.cmp .ult .w64)
  (.var 0) (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 11) (.imm 800) (.load 8 (.var 0)
  (.group [(.let2 (.add .w64) (.var 15) (.imm 776) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var
  2) (.var 0) (.jnz (.var 0) (.group [(.let2 (.add .w64) (.var 4) (.imm 1) (.jump 1 [(.var 1),
  (.var 0)]))] (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0) (.load 4
  (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 9) (.imm 1) (.jump 0 [(.var 0)])) (.jump 0 [(.var 9)])))))))) (.group
  [(.call 246 [(.var 18)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 20) (.imm 520) (.store 8 (.var 18) (.var 0) (.let2 (.add .w64) (.var 21) (.imm 600)
  (.load 8 (.var 0) (.call 91 [(.var 23), (.imm 0), (.var 0)] (.ret [(.imm 20)])))))) (.let2D .udiv
  (.var 15) (.imm 50) (.call 235 [(.var 21), (.var 0)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 23) (.imm 520) (.store 8 (.var 21) (.var 0) (.let2 (.add
  .w64) (.var 24) (.imm 600) (.load 8 (.var 0) (.call 91 [(.var 26), (.imm 0), (.var 0)] (.ret
  [(.imm 20)])))))) (.call 228 [(.var 23)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 25) (.imm 520) (.store 8 (.var 23) (.var 0) (.let2 (.add .w64) (.var 26)
  (.imm 600) (.load 8 (.var 0) (.call 91 [(.var 28), (.imm 0), (.var 0)] (.ret [(.imm 20)]))))))
  (.group [(.call 246 [(.var 25)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.let2
  (.add .w64) (.var 27) (.imm 520) (.store 8 (.var 25) (.var 0) (.let2 (.add .w64) (.var 28) (.imm
  600) (.load 8 (.var 0) (.call 91 [(.var 30), (.imm 0), (.var 0)] (.ret [(.imm 20)])))))) (.let2D
  .udiv (.var 22) (.imm 50) (.call 240 [(.var 28), (.var 0)] (.let2 (.cmp .eq .w64) (.var 0) (.imm
  20) (.jnz (.var 0) (.let2 (.add .w64) (.var 30) (.imm 520) (.store 8 (.var 28) (.var 0) (.let2
  (.add .w64) (.var 31) (.imm 600) (.load 8 (.var 0) (.call 91 [(.var 33), (.imm 0), (.var 0)]
  (.ret [(.imm 20)])))))) (.let2D .udiv (.var 25) (.imm 50) (.call 235 [(.var 31), (.var 0)] (.let2
  (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.let2 (.add .w64) (.var 33) (.imm 520) (.store
  8 (.var 31) (.var 0) (.let2 (.add .w64) (.var 34) (.imm 600) (.load 8 (.var 0) (.call 91 [(.var
  36), (.imm 0), (.var 0)] (.ret [(.imm 20)])))))) (.let2 (.add .w64) (.var 33) (.imm 792) (.load 8
  (.var 0) (.let2D .udiv (.var 0) (.imm 10) (.group [(.group [(.group [(.group [(.let2 (.add .w64)
  (.var 39) (.imm 800) (.load 8 (.var 0) (.group [(.let2 (.add .w64) (.var 43) (.imm 776) (.load 8
  (.var 0) (.let2 (.cmp .ult .w64) (.var 3) (.var 0) (.jnz (.var 0) (.group [(.let2 (.add .w64)
  (.var 5) (.imm 1) (.jump 1 [(.var 0), (.var 1)]))] (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2
  (.add .w64) (.var 6) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne
  .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 8) (.imm 1) (.jump 0 [(.var 0)]))
  (.jump 0 [(.var 8)])))))))) (.let2 (.cmp .eq .w64) (.var 32) (.var 3) (.jnz (.var 0) (.jump 9
  [(.var 37)]) (.let2 (.add .w64) (.var 37) (.imm 1) (.jump 8 [(.var 0)]))))))))] (.jump 0 [(.imm
  0), (.imm 0)]))))] (.let2 (.add .w64) (.var 39) (.imm 792) (.load 8 (.var 0) (.let2 (.cmp .ugt
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.cmp .ule .w64) (.var 5) (.var 3) (.jnz (.var 0)
  (.call 36 [(.var 43), (.imm 24)] (.call 36 [(.var 44), (.imm 26)] (.let2 (.cmp .ugt .w64) (.var
  1) (.var 0) (.jnz (.var 0) (.group [(.jump 1 [])] (.call 249 [(.var 46), (.imm 0)] (.jnz (.var 0)
  (.call 90 [(.var 47), (.imm 1)] (.let2 .and (.var 0) (.imm 4294967295) (.let2 (.add .w64) (.var
  0) (.imm 1) (.let1 (.not .w64) (.imm 4294967295) (.let2 .and (.var 3) (.var 0) (.let2 .and (.var
  2) (.imm 4294967295) (.let2 .or (.var 1) (.var 0) (.call 91 [(.var 54), (.imm 1), (.var 0)]
  (.group [(.call 393 [(.var 55), (.var 0)] (.call 252 [(.var 56)] (.let2 (.cmp .eq .w64) (.var 0)
  (.imm 20) (.jnz (.var 0) (.let2 (.add .w64) (.var 58) (.imm 520) (.store 8 (.var 56) (.var 0)
  (.let2 (.add .w64) (.var 59) (.imm 600) (.load 8 (.var 0) (.call 91 [(.var 61), (.imm 0), (.var
  0)] (.ret [(.imm 20)])))))) (.jump 1 [])))))] (.let2 (.cmp .ule .w64) (.var 4) (.imm 1) (.jnz
  (.var 0) (.jump 0 [(.imm 700000000)]) (.let2D .udiv (.var 50) (.imm 20) (.jump 0 [(.var
  0)]))))))))))))) (.let2 (.add .w64) (.var 47) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .ne
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 50) (.imm 520) (.store 8 (.var
  48) (.var 0) (.let2 (.add .w64) (.var 51) (.imm 600) (.load 8 (.var 0) (.call 91 [(.var 53),
  (.imm 0), (.var 0)] (.ret [(.imm 20)])))))) (.jump 0 [])))))))) (.jump 0 []))))) (.jump 0 [])))
  (.jump 0 []))))))] (.let2 (.add .w64) (.var 38) (.imm 1000) (.load 8 (.var 0) (.let1 (.not .w64)
  (.imm 0) (.let2 (.sub .w64) (.var 0) (.imm 4) (.let2 (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz
  (.var 0) (.let1 (.not .w64) (.imm 0) (.jump 0 [(.var 0)])) (.let2 (.add .w64) (.var 43) (.imm
  1000) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 4) (.jump 0 [(.var 0)])))))))))))]
  (.let2 (.cmp .uge .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.imm
  19) (.jnz (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.let2 (.mul .w64) (.var 3) (.imm 10)
  (.jump 1 [(.var 1), (.var 0)]))) (.jump 0 []))) (.jump 0 []))))] (.jump 0 [(.imm 1), (.imm
  10)]))))))))))))))))] (.call 87 [(.var 25), (.imm 2)] (.jnz (.var 0) (.jump 0 []) (.group [(.jump
  1 [])] (.call 251 [(.var 26)] (.jnz (.var 0) (.let2 (.add .w64) (.var 27) (.imm 432) (.load 8
  (.var 0) (.let1 .id (.imm 32) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2)
  (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 32) (.imm 1080) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 34) (.imm 776) (.load 8 (.var 0) (.let2D .udiv (.var 31) (.imm 10)
  (.call 331 [(.var 37), (.var 1), (.var 0)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var
  0) (.call 252 [(.var 39)] (.let2 (.add .w64) (.var 40) (.imm 520) (.store 8 (.var 38) (.var 0)
  (.let2 (.add .w64) (.var 41) (.imm 600) (.load 8 (.var 0) (.call 91 [(.var 43), (.imm 0), (.var
  0)] (.ret [(.imm 20)]))))))) (.let1 .id (.imm 32) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 12) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.group [(.call 252 [(.var
  44)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.let2 (.add .w64) (.var 46) (.imm
  520) (.store 8 (.var 44) (.var 0) (.let2 (.add .w64) (.var 47) (.imm 600) (.load 8 (.var 0)
  (.call 91 [(.var 49), (.imm 0), (.var 0)] (.ret [(.imm 20)])))))) (.jump 1 []))))] (.group
  [(.call 88 [(.var 44), (.imm 2)] (.jump 1 []))] (.let2 (.add .w64) (.var 44) (.imm 1080) (.load 8
  (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.var 12) (.jnz (.var 0) (.let2 (.cmp .ugt .w64) (.var
  3) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 48) (.imm 1080) (.load 8 (.var 0) (.let2
  (.sub .w64) (.var 0) (.var 16) (.let2 (.mul .w64) (.var 0) (.imm 1000) (.let2 (.cmp .uge .w64)
  (.var 0) (.var 8) (.jnz (.var 0) (.call 89 [(.var 53), (.imm 2)] (.jump 1 [])) (.jump 0 [])))))))
  (.jump 0 []))) (.jump 0 [])))))))))))))))))))))))))) (.let2 (.add .w64) (.var 27) (.imm 1024)
  (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 30) (.imm 520) (.store 8 (.var 28) (.var 0) (.let2 (.add .w64) (.var 31) (.imm 600) (.load
  8 (.var 0) (.call 91 [(.var 33), (.imm 0), (.var 0)] (.ret [(.imm 20)])))))) (.jump 0
  [])))))))))))))))))))))] (.call 87 [(.var 18), (.imm 1)] (.jnz (.var 0) (.jump 0 []) (.group
  [(.jump 1 [])] (.call 250 [(.var 19)] (.jnz (.var 0) (.let2 (.add .w64) (.var 20) (.imm 1072)
  (.load 8 (.var 0) (.call 296 [(.var 22), (.imm 18446744073709551615)] (.let2 (.cmp .eq .w64)
  (.var 0) (.imm 20) (.jnz (.var 0) (.call 252 [(.var 24)] (.let2 (.add .w64) (.var 25) (.imm 520)
  (.store 8 (.var 23) (.var 0) (.let2 (.add .w64) (.var 26) (.imm 600) (.load 8 (.var 0) (.call 91
  [(.var 28), (.imm 0), (.var 0)] (.ret [(.imm 20)]))))))) (.let2 (.add .w64) (.var 24) (.imm 1072)
  (.load 8 (.var 0) (.group [(.call 252 [(.var 26)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 28) (.imm 520) (.store 8 (.var 26) (.var 0) (.let2 (.add .w64)
  (.var 29) (.imm 600) (.load 8 (.var 0) (.call 91 [(.var 31), (.imm 0), (.var 0)] (.ret [(.imm
  20)])))))) (.jump 1 []))))] (.group [(.call 88 [(.var 26), (.imm 1)] (.jump 1 []))] (.let2 (.cmp
  .ugt .w64) (.var 0) (.var 4) (.jnz (.var 0) (.let2 (.sub .w64) (.var 1) (.var 5) (.let2 (.mul
  .w64) (.var 0) (.imm 1000) (.let2 (.add .w64) (.var 29) (.imm 792) (.load 8 (.var 0) (.let2 (.cmp
  .uge .w64) (.var 2) (.var 0) (.jnz (.var 0) (.call 89 [(.var 32), (.imm 1)] (.jump 1 [])) (.jump
  0 []))))))) (.jump 0 [])))))))))))) (.let2 (.add .w64) (.var 20) (.imm 1024) (.load 8 (.var 0)
  (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 23) (.imm 520)
  (.store 8 (.var 21) (.var 0) (.let2 (.add .w64) (.var 24) (.imm 600) (.load 8 (.var 0) (.call 91
  [(.var 26), (.imm 0), (.var 0)] (.ret [(.imm 20)])))))) (.jump 0 [])))))))))))))))] (.jump 0
  [(.imm 0), (.imm 0)])))) (.jump 1 [(.var 1)])))] (.jump 0 [(.imm 0)])))))))))))] (.group [(.call
  124 [(.var 4)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.let2 (.add .w64) (.var
  6) (.imm 520) (.store 8 (.var 4) (.var 0) (.ret [(.imm 20)]))) (.jump 1 []))))] (.let2 (.add
  .w64) (.var 4) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var
  0) (.jump 0 []) (.let2 (.add .w64) (.var 7) (.imm 512) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.let2 (.add .w64) (.var 10) (.imm 152) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 12) (.imm 144) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var
  2) (.var 0) (.jnz (.var 0) (.jump 0 []) (.jump 1 [])))))))))))))))))))))

theorem ok_398 : UTblOkAt kissatModule kissatSigs 0 398 (.leaf uf_398) :=
  utbl_leaf_of_src (localIdx := 1) mem_of_Probe rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_preprocess` (id 413, `Src.Search[0]`). -/
@[expose] noncomputable def uf_413 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 3) (.imm 168) (.load 8 (.var 0) (.let2
  (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 6)
  (.imm 600) (.load 8 (.var 0) (.call 206 [(.var 8)] (.let2 (.add .w64) (.var 9) (.imm 600) (.store
  8 (.var 2) (.var 0) (.let2 (.cmp .eq .w64) (.var 1) (.imm 20) (.jnz (.var 0) (.ret [(.var 2)])
  (.let2 (.cmp .eq .w64) (.var 2) (.imm 10) (.jnz (.var 0) (.ret [(.var 3)]) (.let2 (.add .w64)
  (.var 12) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.ret [(.imm 20)]) (.call 123 [(.var 15)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 1) (.jnz (.var 0)
  (.ret [(.imm 20)]) (.let2 (.add .w64) (.var 17) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 20) (.imm 168)
  (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let2 (.add .w64) (.var 23) (.imm 64) (.load 8 (.var 0) (.let2 (.add .w64) (.var 25) (.imm 80)
  (.load 8 (.var 0) (.group [(.let2 (.add .w64) (.var 29) (.imm 776) (.load 8 (.var 0) (.let2 (.cmp
  .ult .w64) (.var 2) (.var 0) (.jnz (.var 0) (.group [(.let2 (.add .w64) (.var 4) (.imm 1) (.jump
  1 [(.var 1), (.var 0)]))] (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 6) (.var
  0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 8) (.var 0) (.let2 (.add .w64) (.var 13) (.var 0) (.load
  1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32)
  (.var 1) (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 16)
  (.imm 1) (.jump 0 [(.var 0)])) (.jump 0 [(.var 16)])))))))))) (.jump 0 [(.var 8)]))))))) (.group
  [(.group [(.let2 (.add .w64) (.var 32) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var
  0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 20)]) (.let2 (.add .w64) (.var 35) (.imm 760) (.load 8
  (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add
  .w64) (.var 38) (.imm 792) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var
  0) (.ret [(.imm 10)]) (.call 28 [(.var 41), (.imm 100)] (.let2 (.add .w64) (.var 42) (.imm 976)
  (.store 8 (.var 1) (.var 0) (.call 28 [(.var 43), (.imm 500)] (.let2 (.add .w64) (.var 44) (.imm
  992) (.store 8 (.var 1) (.var 0) (.call 398 [(.var 45), (.imm 1)] (.let2 (.cmp .eq .w64) (.var 0)
  (.imm 20) (.jnz (.var 0) (.ret [(.imm 20)]) (.let2 (.add .w64) (.var 47) (.imm 1024) (.load 8
  (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 20)]) (.let2 (.add
  .w64) (.var 50) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var
  0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 53) (.imm 168) (.load 8 (.var 0) (.let2 (.cmp .eq
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 56) (.imm 1024)
  (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 20)])
  (.let2 (.add .w64) (.var 59) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 62) (.imm 792) (.load 8 (.var 0)
  (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 10)]) (.call 28 [(.var 65),
  (.imm 100)] (.let2 (.add .w64) (.var 66) (.imm 976) (.store 8 (.var 1) (.var 0) (.call 28 [(.var
  67), (.imm 500)] (.let2 (.add .w64) (.var 68) (.imm 992) (.store 8 (.var 1) (.var 0) (.ret [(.imm
  1)]))))))))))))))))))))))))))))))))))))))))))))))))))))] (.group [(.let2 (.add .w64) (.var 32)
  (.imm 792) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 162
  [(.var 35)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.ret [(.imm 20)]) (.let2
  (.cmp .ne .w64) (.var 1) (.imm 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.jump 1 [])))))) (.jump 1
  [])))))] (.let2 (.add .w64) (.var 32) (.imm 144) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var
  0) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.let2 (.cmp .ugt .w64) (.var 7) (.imm 0) (.jnz (.var 0)
  (.jump 0 []) (.jump 1 [])))))))))] (.group [(.group [(.let2 (.add .w64) (.var 32) (.imm 512)
  (.store 8 (.imm 0) (.var 0) (.jump 2 [])))] (.group [(.jnz (.imm 1) (.call 149 [(.var 32)] (.let2
  (.cmp .eq .w64) (.var 0) (.imm 2) (.jnz (.var 0) (.ret [(.imm 20)]) (.let2 (.cmp .eq .w64) (.var
  1) (.imm 3) (.jnz (.var 0) (.jump 1 []) (.let2 (.add .w64) (.var 35) (.imm 760) (.load 8 (.var 0)
  (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 1 []) (.call 123 [(.var 38)]
  (.let2 (.cmp .eq .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.ret [(.imm 20)]) (.let2 (.cmp .eq .w64)
  (.var 1) (.imm 2) (.jnz (.var 0) (.jump 1 []) (.let2 (.cmp .eq .w64) (.var 8) (.imm 0) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 42) (.imm 152) (.load 8 (.var 0) (.let2 (.add .w64) (.var 44)
  (.imm 144) (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 2) (.var 0) (.jnz (.var 0) (.jump 1
  []) (.jump 0 []))))))) (.jump 0 []))))))))))))))))) (.jump 1 []))] (.jump 0 [])))] (.let2 (.add
  .w64) (.var 32) (.imm 512) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.jump 0 []) (.let2 (.add .w64) (.var 35) (.imm 144) (.load 8 (.var 0) (.let2 (.cmp .ugt
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.let2 (.cmp .ugt .w64) (.var 10) (.imm 0)
  (.jnz (.var 0) (.jump 0 []) (.jump 1 [])))))))))))))))))] (.jump 0 [(.imm 0), (.imm
  0)]))))))))))))))))))))))))))))))))))))))

theorem ok_413 : UTblOkAt kissatModule kissatSigs 0 413 (.leaf uf_413) :=
  utbl_leaf_of_src (localIdx := 0) mem_of_Search rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_search` (id 415, `Src.Search[2]`). -/
@[expose] noncomputable def uf_415 : UFlat :=
  (.group [(.let2 (.add .w64) (.var 0) (.imm 600) (.load 8 (.var 0) (.call 206 [(.var 2)] (.let2
  (.add .w64) (.var 3) (.imm 600) (.store 8 (.var 2) (.var 0) (.let2 (.cmp .eq .w64) (.var 1) (.imm
  10) (.jnz (.var 0) (.ret [(.var 2)]) (.let2 (.cmp .eq .w64) (.var 2) (.imm 20) (.jnz (.var 0)
  (.ret [(.var 3)]) (.let2 (.add .w64) (.var 6) (.imm 600) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 8) (.imm 592) (.store 8 (.var 1) (.var 0) (.call 117 [(.var 9)] (.call 91 [(.var 9), (.imm
  0), (.imm 0)] (.call 91 [(.var 9), (.imm 4), (.imm 0)] (.group [(.jnz (.imm 1) (.group [(.let2
  (.add .w64) (.var 12) (.imm 552) (.store 8 (.imm 0) (.var 0) (.ret [(.imm 0)])))] (.let2 (.add
  .w64) (.var 12) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var
  0) (.jump 0 []) (.let2 (.add .w64) (.var 15) (.imm 168) (.load 8 (.var 0) (.let2 (.cmp .eq .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.call 123 [(.var 18)] (.let2 (.cmp .eq .w64) (.var
  0) (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 20) (.imm 552) (.store 8 (.imm 0) (.var 0)
  (.ret [(.imm 0)]))) (.group [(.jump 2 [(.var 2), (.var 1), (.var 0)])] (.let2 (.cmp .eq .w64)
  (.var 1) (.imm 1) (.jnz (.var 0) (.call 189 [(.var 21)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 23) (.imm 552) (.store 8 (.imm 0) (.var 0) (.ret [(.imm
  20)]))) (.let2 (.cmp .ne .w64) (.var 1) (.imm 1) (.jnz (.var 0) (.let2 (.add .w64) (.var 24)
  (.imm 552) (.store 8 (.imm 0) (.var 0) (.ret [(.imm 0)]))) (.jump 0 [(.var 14), (.var 13), (.var
  12)])))))) (.let2 (.add .w64) (.var 21) (.imm 792) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var
  0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 24) (.imm 552) (.store 8 (.imm 0) (.var 0)
  (.ret [(.imm 10)]))) (.let2 (.add .w64) (.var 24) (.imm 168) (.load 8 (.var 0) (.let2 (.cmp .eq
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 27) (.imm 552) (.store 8 (.imm 0)
  (.var 0) (.ret [(.imm 0)]))) (.group [(.jump 1 [(.var 2), (.var 1), (.var 0)])] (.group [(.group
  [(.jump 2 [(.var 1), (.var 0), (.var 17)])] (.group [(.let2 (.cmp .ne .w32) (.var 0) (.imm 0)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 29) (.imm 168) (.load 8 (.var 0) (.let2 (.sub .w64) (.var
  0) (.imm 1) (.let2 (.add .w64) (.var 32) (.imm 168) (.store 8 (.var 1) (.var 0) (.call 197 [(.var
  33)] (.jump 1 [(.var 23), (.var 22)]))))))) (.group [(.jump 2 [(.var 1), (.var 0)])] (.call 195
  [(.var 29)] (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 31)
  (.imm 168) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 34)
  (.imm 168) (.store 8 (.var 1) (.var 0) (.call 196 [(.var 35)] (.jump 0 [(.var 25), (.var
  24)]))))))) (.group [(.jump 1 [(.var 1), (.var 0)])] (.group [(.group [(.jump 2 [(.var 21), (.var
  20)])] (.group [(.group [(.jump 2 [])] (.group [(.group [(.jump 2 [])] (.group [(.call 194 [(.var
  31)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 33) (.imm
  552) (.store 8 (.imm 0) (.var 0) (.group [(.ret [(.var 0)])] (.let2 (.add .w64) (.var 34) (.imm
  792) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm
  10)]) (.jump 0 [(.imm 0)])))))))) (.jump 1 []))))] (.let2 (.add .w64) (.var 31) (.imm 336) (.load
  8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.var 21) (.jnz (.var 0) (.let2 (.add .w64) (.var 34)
  (.imm 336) (.load 8 (.var 0) (.let2 (.add .w64) (.var 36) (.imm 992) (.load 8 (.var 0) (.let2
  (.cmp .uge .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 39) (.imm 488) (.load
  8 (.var 0) (.let2 (.add .w64) (.var 41) (.imm 504) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2)
  (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 378 [(.var 45)] (.jnz
  (.var 0) (.let2 (.add .w64) (.var 46) (.imm 168) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0)
  (.imm 1) (.let2 (.add .w64) (.var 49) (.imm 168) (.store 8 (.var 1) (.var 0) (.call 414 [(.var
  50), (.imm 0), (.imm 1)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 52) (.imm 552) (.store 8 (.imm 0) (.var 0) (.ret [(.imm 20)]))) (.let2 (.cmp .ne
  .w64) (.var 1) (.imm 1) (.jnz (.var 0) (.let2 (.add .w64) (.var 53) (.imm 552) (.store 8 (.imm 0)
  (.var 0) (.ret [(.imm 0)]))) (.jump 1 []))))))))))) (.jump 0 []))) (.jump 0 [])))))))) (.jump 0
  []))))))) (.jump 0 [])))))))] (.let2 (.add .w64) (.var 31) (.imm 336) (.load 8 (.var 0) (.let2
  (.cmp .ne .w64) (.var 0) (.var 21) (.jnz (.var 0) (.let2 (.add .w64) (.var 34) (.imm 336) (.load
  8 (.var 0) (.let2 (.add .w64) (.var 36) (.imm 976) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64)
  (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 39) (.imm 168) (.load 8 (.var 0) (.let2
  (.sub .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 42) (.imm 168) (.store 8 (.var 1) (.var 0)
  (.call 414 [(.var 43), (.imm 1), (.imm 0)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var
  0) (.let2 (.add .w64) (.var 45) (.imm 552) (.store 8 (.imm 0) (.var 0) (.ret [(.imm 20)])))
  (.let2 (.cmp .ne .w64) (.var 1) (.imm 1) (.jnz (.var 0) (.let2 (.add .w64) (.var 46) (.imm 552)
  (.store 8 (.imm 0) (.var 0) (.ret [(.imm 0)]))) (.jump 1 []))))))))))) (.jump 0 []))))))) (.jump
  0 [])))))))] (.let2 (.add .w64) (.var 31) (.imm 552) (.load 8 (.var 0) (.let2 (.cmp .ne .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 34) (.imm 336) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 36) (.imm 664) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 2) (.var 0)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 39) (.imm 168) (.load 8 (.var 0) (.let2 (.sub .w64) (.var
  0) (.imm 1) (.let2 (.add .w64) (.var 42) (.imm 168) (.store 8 (.var 1) (.var 0) (.call 412 [(.var
  43)] (.jump 1 []))))))) (.jump 0 []))))))) (.jump 0 [])))))))] (.let2 (.add .w64) (.var 31) (.imm
  160) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 34) (.imm 336) (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.var 26) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 26) (.imm 1) (.let2 (.add .w64) (.var 38) (.imm 336) (.load 8 (.var 0)
  (.let2 (.mul .w64) (.imm 10000) (.var 2) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.add .w64)
  (.var 42) (.imm 168) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 (.add .w64)
  (.var 45) (.imm 168) (.store 8 (.var 1) (.var 0) (.call 396 [(.var 46), (.imm 256)] (.jump 1
  [(.var 5), (.var 9)])))))))))))) (.jump 0 []))))) (.jump 0 [])))))))))))))] (.let2 (.add .w64)
  (.var 27) (.imm 552) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 30) (.imm 336) (.load 8 (.var 0) (.let2 (.add .w64) (.var 32) (.imm 576)
  (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 2) (.var 0) (.let1 .id (.var 0) (.jump 0 [(.var
  0)]))))))) (.let2 (.add .w64) (.var 30) (.imm 600) (.load 8 (.var 0) (.let2 (.add .w64) (.var 32)
  (.imm 584) (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 2) (.var 0) (.let1 .id (.var 0) (.jump
  0 [(.var 0)])))))))))))))] (.let2 (.add .w64) (.var 27) (.imm 496) (.load 8 (.var 0) (.let2 (.cmp
  .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 30) (.imm 336) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 32) (.imm 680) (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var
  2) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 35) (.imm 336) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 37) (.imm 168) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 (.add
  .w64) (.var 40) (.imm 168) (.store 8 (.var 1) (.var 0) (.call 166 [(.var 41), (.imm 0)] (.let2
  (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.let2 (.add .w64) (.var 43) (.imm 552) (.store
  8 (.imm 0) (.var 0) (.ret [(.imm 20)]))) (.let2 (.cmp .ne .w64) (.var 1) (.imm 1) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 44) (.imm 552) (.store 8 (.imm 0) (.var 0) (.ret [(.imm 0)]))) (.jump 1
  [(.var 34), (.var 33), (.var 7)]))))))))))))) (.jump 0 []))))))) (.jump 0
  [])))))))))))))))))))))))))))))) .hlt)] (.jump 0 [(.imm 10000), (.imm 0), (.imm
  18446744073709551615)]))))))))))))))))))] (.let2 (.add .w64) (.var 0) (.imm 160) (.load 8 (.var
  0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.call 124 [(.var 3)] (.let2
  (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.ret [(.imm 20)]) (.jump 1 []))))] (.let2
  (.add .w64) (.var 3) (.imm 512) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.jump 0 []) (.let2 (.add .w64) (.var 6) (.imm 152) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 8) (.imm 144) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0)
  (.jump 0 []) (.jump 1 [])))))))))))) (.jump 0 []))))))

theorem ok_415 : UTblOkAt kissatModule kissatSigs 0 415 (.leaf uf_415) :=
  utbl_leaf_of_src (localIdx := 2) mem_of_Search rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_solve_bytes_seeded` (id 416, `Src.Search[3]`). -/
@[expose] noncomputable def uf_416 : UFlat :=
  (.let2 (.cmp .eq .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .eq .w64)
  (.var 6) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .eq .w64) (.var 5) (.imm 0) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.let1 (.not .w64) (.imm 0) (.let2 (.sub .w64) (.var 0) (.var 9)
  (.let2 (.cmp .ugt .w64) (.var 9) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 (.not .w64)
  (.imm 0) (.let2 (.sub .w64) (.var 0) (.var 10) (.let2 (.cmp .ugt .w64) (.var 10) (.var 0) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.let2 .and (.var 12) (.imm 7) (.let2 (.sub .w64) (.imm 8) (.var 0)
  (.let2 .and (.var 0) (.imm 7) (.let2 (.add .w64) (.var 0) (.imm 3456) (.let2 (.cmp .ult .w64)
  (.var 15) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 17) (.var 2) (.let2
  (.sub .w64) (.var 17) (.var 3) (.let2 (.add .w64) (.var 21) (.var 20) (.call 115 [(.var 22),
  (.var 0), (.var 2), (.var 1), (.var 18)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.call 130 [(.var 1), (.var 2)] (.let2 (.cmp .ne .w64) (.var 0) (.imm 1) (.jnz
  (.var 0) (.ret [(.var 1)]) (.load 8 (.var 3) (.call 413 [(.var 4)] (.let2 (.cmp .eq .w64) (.var
  0) (.imm 20) (.jnz (.var 0) (.ret [(.imm 20)]) (.group [(.let2 (.cmp .eq .w64) (.var 0) (.imm 10)
  (.jnz (.var 0) (.call 202 [(.var 8)] (.store 8 (.var 4) (.var 8) (.let2 (.add .w64) (.var 8)
  (.imm 768) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.var 6) (.let2 (.add .w64) (.var 11)
  (.imm 784) (.store 8 (.var 1) (.var 0) (.let1 (.sext .w32 .w64) (.imm 63) (.let2 (.lshr .w64)
  (.var 31) (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 15) (.imm 64) (.load 8 (.var 0) (.call 23 [(.var 40), (.var 18), (.var 17), (.var 0), (.var
  13)] (.group [(.ret [(.var 0)])] (.let2 (.cmp .eq .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.jump 0
  [(.imm 10)]) (.jump 0 [(.imm 0)]))))))) (.ret [(.imm 10)])))))))))))) (.ret [(.var 1)])))] (.let2
  (.cmp .eq .w64) (.var 1) (.imm 10) (.jnz (.var 0) (.jump 0 [(.imm 10)]) (.group [(.jump 1 [(.var
  0)])] (.let2 (.cmp .ne .w64) (.var 2) (.imm 0) (.jnz (.var 0) (.let2 .and (.var 26) (.imm
  4294967295) (.let2 (.add .w64) (.var 9) (.imm 944) (.store 8 (.var 1) (.var 0) (.call 415 [(.var
  10)] (.jump 0 [(.var 0)]))))) (.jump 0 [(.imm 0)]))))))))))))))))))))))))))))))))))))))))

theorem ok_416 : UTblOkAt kissatModule kissatSigs 0 416 (.leaf uf_416) :=
  utbl_leaf_of_src (localIdx := 3) mem_of_Search rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_solve_bytes` (id 417, `Src.Search[4]`). -/
@[expose] noncomputable def uf_417 : UFlat :=
  (.call 416 [(.var 4), (.var 3), (.var 2), (.var 1), (.var 0), (.imm 0)] (.ret [(.var 0)]))

theorem ok_417 : UTblOkAt kissatModule kissatSigs 0 417 (.leaf uf_417) :=
  utbl_leaf_of_src (localIdx := 4) mem_of_Search rfl rfl (by t_kernel_rfl)

end

end LeanQbe.T.Examples.Kissat.NvCdcl
