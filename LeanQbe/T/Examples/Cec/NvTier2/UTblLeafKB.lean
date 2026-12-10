/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.NvTier2.Sigs
import LeanQbe.T.FlatLemmas

/-!
# CEC Tier-2 Leaf Certification Partition 1 (`Cec.NvTier2.UTblLeafKB`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.NvTier2

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples

public section

/-- `UFlat` for `f64u_msb64` (id 0, `Kissat.Src.Float64[0]`). -/
@[expose] def uf_0 : UFlat :=
  (.group [(.group [(.group [(.group [(.group [(.group [(.ret [(.var 0)])] (.let2 (.cmp .uge .w64)
  (.var 1) (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 1) (.imm 1) (.jump 0 [(.var 0)]))
  (.jump 0 [(.var 1)]))))] (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.shl .w64) (.imm 1) (.var 0)
  (.let2 (.cmp .uge .w64) (.var 3) (.var 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 2)
  (.let2 (.lshr .w64) (.var 5) (.var 0) (.let2 (.add .w64) (.var 5) (.imm 2) (.jump 0 [(.var 1),
  (.var 0)])))) (.jump 0 [(.var 4), (.var 3)]))))))] (.let1 (.sext .w32 .w64) (.imm 4) (.let2
  (.shl .w64) (.imm 1) (.var 0) (.let2 (.cmp .uge .w64) (.var 3) (.var 0) (.jnz (.var 0) (.let1
  (.sext .w32 .w64) (.imm 4) (.let2 (.lshr .w64) (.var 5) (.var 0) (.let2 (.add .w64) (.var 5)
  (.imm 4) (.jump 0 [(.var 1), (.var 0)])))) (.jump 0 [(.var 4), (.var 3)]))))))] (.let1 (.sext
  .w32 .w64) (.imm 8) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.cmp .uge .w64) (.var 3) (.var
  0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 8) (.let2 (.lshr .w64) (.var 5) (.var 0) (.let2
  (.add .w64) (.var 5) (.imm 8) (.jump 0 [(.var 1), (.var 0)])))) (.jump 0 [(.var 4), (.var
  3)]))))))] (.let1 (.sext .w32 .w64) (.imm 16) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.cmp
  .uge .w64) (.var 3) (.var 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 16) (.let2 (.lshr
  .w64) (.var 5) (.var 0) (.let2 (.add .w64) (.var 5) (.imm 16) (.jump 0 [(.var 1), (.var 0)]))))
  (.jump 0 [(.var 4), (.var 3)]))))))] (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.shl .w64) (.imm
  1) (.var 0) (.let2 (.cmp .uge .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 32) (.let2 (.lshr .w64) (.var 4) (.var 0) (.let2 (.add .w64) (.imm 0) (.imm 32) (.jump 0
  [(.var 1), (.var 0)])))) (.jump 0 [(.var 3), (.imm 0)]))))))

theorem ok_0 : UTblOkAt cecRawMod cecSigs 0 0 (.leaf uf_0) :=
  utbl_leaf_of_kissat_src (localIdx := 0) Kissat.NvCdcl.mem_of_Float64 rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `f64u_round_pack` (id 1, `Kissat.Src.Float64[1]`). -/
@[expose] def uf_1 : UFlat :=
  (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.group [(.group
  [(.let2 (.cmp .uge .w64) (.var 1) (.imm 2047) (.jnz (.var 0) (.ret [(.imm 9218868437227405312)])
  (.let2 .and (.var 1) (.imm 7) (.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.lshr .w64) (.var 3)
  (.var 0) (.group [(.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.var 2) (.var 0) (.let1
  (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.sub .w64) (.var 0)
  (.imm 1) (.let2 .and (.var 5) (.var 0) (.let2 .or (.var 4) (.var 0) (.ret [(.var 0)]))))))))]
  (.group [(.let2 (.add .w64) (.var 0) (.imm 1) (.group [(.jump 2 [(.var 1), (.var 0)])] (.let1
  (.sext .w32 .w64) (.imm 53) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.cmp .uge .w64) (.var
  2) (.var 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64) (.var 4) (.var
  0) (.let2 (.add .w64) (.var 11) (.imm 1) (.let2 (.cmp .uge .w64) (.var 0) (.imm 2047) (.jnz
  (.var 0) (.ret [(.imm 9218868437227405312)]) (.jump 0 [(.var 1), (.var 2)])))))) (.jump 0 [(.var
  9), (.var 3)])))))))] (.let2 (.cmp .ugt .w64) (.var 2) (.imm 4) (.jnz (.var 0) (.jump 0 [])
  (.let2 (.cmp .eq .w64) (.var 3) (.imm 4) (.jnz (.var 0) (.let2 .and (.var 2) (.imm 1) (.let2
  (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.jump 1 [(.var 9), (.var 4)]))))
  (.jump 1 [(.var 7), (.var 2)]))))))))))))] (.let2 (.cmp .eq .w64) (.var 1) (.imm 1) (.jnz (.var
  0) (.let1 (.sext .w32 .w64) (.imm 55) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.cmp .ult
  .w64) (.var 3) (.var 0) (.jnz (.var 0) (.let2 .and (.var 4) (.imm 7) (.let1 (.sext .w32 .w64)
  (.imm 3) (.let2 (.lshr .w64) (.var 6) (.var 0) (.group [(.ret [(.var 0)])] (.group [(.let2 (.add
  .w64) (.var 0) (.imm 1) (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0)
  (.let2 (.cmp .eq .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 52)
  (.let2 (.shl .w64) (.imm 1) (.var 0) (.ret [(.var 0)]))) (.jump 1 [(.var 3)]))))))] (.let2 (.cmp
  .ugt .w64) (.var 2) (.imm 4) (.jnz (.var 0) (.jump 0 []) (.let2 (.cmp .eq .w64) (.var 3) (.imm
  4) (.jnz (.var 0) (.let2 .and (.var 2) (.imm 1) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.jump 0 []) (.jump 1 [(.var 4)])))) (.jump 1 [(.var 2)])))))))))) (.jump 0 [])))))
  (.jump 0 []))))] (.let1 (.sext .w32 .w64) (.imm 56) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2
  (.cmp .uge .w64) (.var 3) (.var 0) (.jnz (.var 0) (.call 0 [(.var 4)] (.let2 (.sub .w64) (.var
  0) (.imm 55) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2
  .and (.var 8) (.var 0) (.let2 (.lshr .w64) (.var 9) (.var 3) (.group [(.let2 .or (.var 1) (.var
  0) (.let2 (.add .w64) (.var 13) (.var 6) (.jump 1 [(.var 0), (.var 1)])))] (.let2 (.cmp .ne
  .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)]))))))))))
  (.group [(.jump 1 [(.var 1), (.var 0)])] (.let1 (.sext .w32 .w64) (.imm 55) (.let2 (.shl .w64)
  (.imm 1) (.var 0) (.let2 (.cmp .ult .w64) (.var 6) (.var 0) (.jnz (.var 0) (.let2 (.cmp .ugt
  .w64) (.var 8) (.imm 1) (.jnz (.var 0) (.call 0 [(.var 8)] (.let2 (.sub .w64) (.imm 55) (.var 0)
  (.group [(.let2 (.shl .w64) (.var 11) (.var 0) (.let2 (.sub .w64) (.var 13) (.var 1) (.jump 1
  [(.var 0), (.var 1)])))] (.let2 (.sub .w64) (.var 11) (.imm 1) (.let2 (.cmp .ult .w64) (.var 1)
  (.var 0) (.jnz (.var 0) (.jump 0 [(.var 2)]) (.let2 (.sub .w64) (.var 13) (.imm 1) (.jump 0
  [(.var 0)])))))))) (.jump 0 [(.var 9), (.var 8)]))) (.jump 0 [(.var 8), (.var 7)])))))))))))))

theorem ok_1 : UTblOkAt cecRawMod cecSigs 0 1 (.leaf uf_1) :=
  utbl_leaf_of_kissat_src (localIdx := 1) Kissat.NvCdcl.mem_of_Float64 rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `f64u_sub` (id 4, `Kissat.Src.Float64[4]`). -/
@[expose] def uf_4 : UFlat :=
  (.let2 (.cmp .ule .w64) (.var 1) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .eq
  .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.ret [(.var 3)]) (.let1 (.sext .w32 .w64) (.imm 52)
  (.let2 (.lshr .w64) (.var 4) (.var 0) (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.lshr .w64)
  (.var 5) (.var 0) (.let2 (.cmp .uge .w64) (.var 2) (.imm 2047) (.jnz (.var 0) (.ret [(.var 8)])
  (.group [(.group [(.group [(.group [(.let2 (.sub .w64) (.var 1) (.var 0) (.let2 (.cmp .ugt .w64)
  (.var 0) (.imm 57) (.jnz (.var 0) (.ret [(.var 14)]) (.group [(.let2 (.sub .w64) (.var 6) (.var
  0) (.let2 (.cmp .eq .w64) (.var 11) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 3)
  (.let2 (.lshr .w64) (.var 2) (.var 0) (.ret [(.var 0)]))) (.let1 (.sext .w32 .w64) (.imm 55)
  (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.cmp .uge .w64) (.var 3) (.var 0) (.jnz (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.lshr .w64) (.var 5) (.var 0) (.group [(.let2 (.add
  .w64) (.var 1) (.var 0) (.group [(.let2 (.lshr .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var
  15) (.var 1) (.let2 (.cmp .uge .w64) (.var 0) (.imm 2047) (.jnz (.var 0) (.ret [(.imm
  9218868437227405312)]) (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.var 2) (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.sub .w64) (.var
  0) (.imm 1) (.let2 .and (.var 7) (.var 0) (.let2 .or (.var 4) (.var 0) (.ret [(.var
  0)]))))))))))))] (.let1 (.sext .w32 .w64) (.imm 53) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2
  (.cmp .uge .w64) (.var 2) (.var 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm
  0)])))))))] (.let2 .and (.var 6) (.imm 7) (.let2 .and (.var 1) (.imm 1) (.let2 (.add .w64) (.var
  1) (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 4) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump
  0 [(.imm 0)]))))))))) (.call 1 [(.var 9), (.var 4)] (.ret [(.var 0)])))))))))] (.let2 (.cmp .ugt
  .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.let2 (.shl .w64) (.imm 1) (.var 2) (.let2 (.sub .w64)
  (.var 0) (.imm 1) (.let2 .and (.var 7) (.var 0) (.let2 (.lshr .w64) (.var 8) (.var 5) (.group
  [(.let2 .or (.var 1) (.var 0) (.jump 1 [(.var 0)]))] (.let2 (.cmp .ne .w64) (.var 1) (.imm 0)
  (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)])))))))) (.jump 0 [(.var 5)])))))))]
  (.let2 (.cmp .eq .w64) (.var 4) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.var
  5)]))))] (.let2 (.cmp .eq .w64) (.var 5) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0
  [(.var 6)]))))] (.let2 (.cmp .eq .w64) (.var 2) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 .and
  (.var 12) (.var 0) (.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.shl .w64) (.var 1) (.var 0) (.jump
  0 [(.var 0)]))))))) (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.sub .w64) (.var
  0) (.imm 1) (.let2 .and (.var 14) (.var 0) (.let2 .or (.var 4) (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 3) (.let2 (.shl .w64) (.var 1) (.var 0) (.jump 0 [(.var 0)])))))))))))))] (.let2 (.cmp .eq
  .w64) (.var 3) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64)
  (.imm 1) (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 .and (.var 12) (.var 0) (.let1
  (.sext .w32 .w64) (.imm 3) (.let2 (.shl .w64) (.var 1) (.var 0) (.jump 0 [(.var 0)])))))))
  (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 .and
  (.var 14) (.var 0) (.let2 .or (.var 4) (.var 0) (.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.shl
  .w64) (.var 1) (.var 0) (.jump 0 [(.var 0)])))))))))))))))))))))))

theorem ok_4 : UTblOkAt cecRawMod cecSigs 0 4 (.leaf uf_4) :=
  utbl_leaf_of_kissat_src (localIdx := 4) Kissat.NvCdcl.mem_of_Float64 rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `f64u_inv_u64` (id 7, `Kissat.Src.Float64[7]`). -/
@[expose] def uf_7 : UFlat :=
  (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 9218868437227405312)])
  (.let2 (.cmp .eq .w64) (.var 1) (.imm 1) (.jnz (.var 0) (.ret [(.imm 4607182418800017408)])
  (.call 0 [(.var 2)] (.let2 (.sub .w64) (.var 3) (.imm 1) (.let2 .and (.var 4) (.var 0) (.let2
  (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.cmp .uge .w64) (.var 3) (.imm 1023)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w64) (.imm 1023) (.var 4) (.let1 (.sext .w32
  .w64) (.imm 52) (.let2 (.shl .w64) (.var 1) (.var 0) (.ret [(.var 0)])))))) (.group [(.let2
  (.sub .w64) (.imm 1023) (.var 2) (.let2 (.cmp .ule .w64) (.var 1) (.imm 8) (.jnz (.var 0) (.let2
  (.add .w64) (.imm 55) (.var 2) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2D .udiv (.var 0) (.var
  5) (.let2 (.mul .w64) (.var 0) (.var 6) (.let2 (.sub .w64) (.var 2) (.var 0) (.group [(.call 1
  [(.var 7), (.var 0)] (.ret [(.var 0)]))] (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.let2 .or (.var 3) (.imm 1) (.jump 0 [(.var 0)])) (.jump 0 [(.var 3)]))))))))) (.let2 (.sub
  .w64) (.var 2) (.imm 8) (.let1 (.sext .w32 .w64) (.imm 63) (.let2 (.shl .w64) (.imm 1) (.var 0)
  (.let2D .udiv (.var 0) (.var 6) (.let1 (.sext .w32 .w64) (.imm 63) (.let2 (.shl .w64) (.imm 1)
  (.var 0) (.let2 (.mul .w64) (.var 2) (.var 9) (.let2 (.sub .w64) (.var 1) (.var 0) (.let2 (.cmp
  .ule .w64) (.var 10) (.imm 32) (.jnz (.var 0) (.let2 (.shl .w64) (.var 1) (.var 8) (.let2D .udiv
  (.var 0) (.var 13) (.let2 (.shl .w64) (.var 3) (.var 10) (.let2 (.mul .w64) (.var 1) (.var 15)
  (.let2 (.sub .w64) (.var 1) (.var 0) (.let2 (.shl .w64) (.var 10) (.var 13) (.let2 (.add .w64)
  (.var 0) (.var 4) (.group [(.call 1 [(.var 18), (.var 0)] (.ret [(.var 0)]))] (.let2 (.cmp .ne
  .w64) (.var 2) (.imm 0) (.jnz (.var 0) (.let2 .or (.var 1) (.imm 1) (.jump 0 [(.var 0)])) (.jump
  0 [(.var 1)]))))))))))) (.group [(.let2 (.cmp .ugt .w64) (.var 2) (.imm 0) (.jnz (.var 0)
  (.group [(.let2 (.shl .w64) (.var 2) (.var 0) (.let2D .udiv (.var 0) (.var 18) (.let2 (.mul
  .w64) (.var 0) (.var 19) (.let2 (.sub .w64) (.var 2) (.var 0) (.let2 (.shl .w64) (.var 7) (.var
  4) (.let2 (.add .w64) (.var 0) (.var 3) (.let2 (.sub .w64) (.var 10) (.var 6) (.jump 1 [(.var
  0), (.var 1), (.var 3)]))))))))] (.let2 (.cmp .ugt .w64) (.var 3) (.imm 11) (.jnz (.var 0)
  (.jump 0 [(.imm 11)]) (.jump 0 [(.var 4)])))) (.group [(.call 1 [(.var 15), (.var 0)] (.ret
  [(.var 0)]))] (.let2 (.cmp .ne .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.let2 .or (.var 3) (.imm
  1) (.jump 0 [(.var 0)])) (.jump 0 [(.var 3)]))))))] (.jump 0 [(.var 8), (.var 5), (.var
  1)])))))))))))))))] (.let2 (.cmp .ugt .w64) (.var 3) (.imm 52) (.jnz (.var 0) (.let2 (.sub .w64)
  (.var 4) (.imm 52) (.let2 (.lshr .w64) (.var 8) (.var 0) (.let2 (.shl .w64) (.imm 1) (.var 1)
  (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 .and (.var 11) (.var 0) (.let2 (.sub .w64) (.var 4)
  (.imm 1) (.let2 (.shl .w64) (.imm 1) (.var 0) (.group [(.jump 1 [(.var 1), (.var 0), (.imm
  52)])] (.group [(.let2 (.add .w64) (.var 5) (.imm 1) (.group [(.jump 2 [(.var 1), (.var 0)])]
  (.let1 (.sext .w32 .w64) (.imm 53) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.cmp .uge .w64)
  (.var 2) (.var 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64) (.var 4)
  (.var 0) (.let2 (.add .w64) (.var 17) (.imm 1) (.jump 0 [(.var 0), (.var 1)])))) (.jump 0 [(.var
  15), (.var 3)])))))))] (.let2 (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.jump 0 [])
  (.let2 (.cmp .eq .w64) (.var 3) (.var 1) (.jnz (.var 0) (.let2 .and (.var 7) (.imm 1) (.let2
  (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.jump 1 [(.var 15), (.var 9)]))))
  (.jump 1 [(.var 13), (.var 7)])))))))))))))) (.jump 0 [(.var 4), (.var 7), (.var
  4)])))))))))))))

theorem ok_7 : UTblOkAt cecRawMod cecSigs 0 7 (.leaf uf_7) :=
  utbl_leaf_of_kissat_src (localIdx := 7) Kissat.NvCdcl.mem_of_Float64 rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_get_watermark4` (id 14, `Kissat.Src.Float64[14]`). -/
@[expose] def uf_14 : UFlat :=
  (.let2 (.sub .w64) (.var 0) (.imm 2304) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64)
  (.var 0) (.imm 8) (.let2 (.add .w64) (.var 2) (.var 0) (.load 8 (.var 0) (.let2 (.cmp .ne .w64)
  (.var 0) (.imm 5563713847938078769) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.mul .w64) (.imm
  25) (.imm 8) (.let2 (.add .w64) (.var 6) (.var 0) (.load 8 (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 32) (.let2 (.lshr .w64) (.var 1) (.var 0) (.ret [(.var 0)])))))))))))))

theorem ok_14 : UTblOkAt cecRawMod cecSigs 0 14 (.leaf uf_14) :=
  utbl_leaf_of_kissat_src (localIdx := 14) Kissat.NvCdcl.mem_of_Float64 rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_is_ws` (id 16, `Kissat.Src.Dimacs[0]`). -/
@[expose] def uf_16 : UFlat :=
  (.group [(.ret [(.var 0)])] (.let2 (.cmp .eq .w64) (.var 0) (.imm 32) (.jnz (.var 0) (.jump 0
  [(.imm 1)]) (.let2 (.cmp .uge .w64) (.var 1) (.imm 9) (.jnz (.var 0) (.let2 (.cmp .ule .w64)
  (.var 2) (.imm 13) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)]))) (.jump 0 [(.imm
  0)]))))))

theorem ok_16 : UTblOkAt cecRawMod cecSigs 0 16 (.leaf uf_16) :=
  utbl_leaf_of_kissat_src (localIdx := 0) Kissat.NvCdcl.mem_of_Dimacs rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_is_digit` (id 17, `Kissat.Src.Dimacs[1]`). -/
@[expose] def uf_17 : UFlat :=
  (.group [(.ret [(.var 0)])] (.let2 (.cmp .uge .w64) (.var 0) (.imm 48) (.jnz (.var 0) (.let2
  (.cmp .ule .w64) (.var 1) (.imm 57) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)])))
  (.jump 0 [(.imm 0)]))))

theorem ok_17 : UTblOkAt cecRawMod cecSigs 0 17 (.leaf uf_17) :=
  utbl_leaf_of_kissat_src (localIdx := 1) Kissat.NvCdcl.mem_of_Dimacs rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_skip_ws_comments` (id 18, `Kissat.Src.Dimacs[2]`). -/
@[expose] def uf_18 : UFlat :=
  (.group [(.ret [(.var 0)])] (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 1) (.jnz (.var 0)
  (.load 1 (.var 1) (.let1 .id (.var 0) (.group [(.jump 1 [(.var 0)])] (.call 16 [(.var 0)] (.jnz
  (.var 0) (.let2 (.add .w64) (.var 4) (.imm 1) (.jump 0 [(.var 0)])) (.let2 (.cmp .eq .w64) (.var
  1) (.imm 99) (.jnz (.var 0) (.let2 (.add .w64) (.var 5) (.imm 1) (.group [(.jump 1 [(.var 0)])]
  (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 8) (.jnz (.var 0) (.load 1 (.var 1) (.let1 .id
  (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.let2 (.cmp .eq .w64) (.var 1) (.imm 10) (.jnz
  (.var 0) (.jump 1 [(.var 1)]) (.jump 0 [(.var 1)])))))) (.jump 1 [(.var 1)])))] (.jump 0 [(.var
  0)])))) (.jump 2 [(.var 5)])))))))) (.jump 1 [(.var 1)])))] (.jump 0 [(.var 1)])))

theorem ok_18 : UTblOkAt cecRawMod cecSigs 0 18 (.leaf uf_18) :=
  utbl_leaf_of_kissat_src (localIdx := 2) Kissat.NvCdcl.mem_of_Dimacs rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_skip_ws1` (id 19, `Kissat.Src.Dimacs[3]`). -/
@[expose] def uf_19 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 16) (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.var
  3) (.jnz (.var 0) (.ret [(.imm 0)]) (.load 1 (.var 1) (.let1 .id (.var 0) (.call 16 [(.var 0)]
  (.jnz (.var 0) (.let2 (.add .w64) (.var 4) (.imm 1) (.group [(.let2 (.add .w64) (.var 8) (.imm
  16) (.store 8 (.var 1) (.var 0) (.ret [(.imm 1)])))] (.group [(.let2 (.cmp .ult .w64) (.var 0)
  (.var 9) (.jnz (.var 0) (.load 1 (.var 1) (.let1 .id (.var 0) (.call 16 [(.var 0)] (.jnz (.var
  0) (.let2 (.add .w64) (.var 4) (.imm 1) (.jump 0 [(.var 0)])) (.jump 1 [(.var 4)]))))) (.jump 1
  [(.var 1)])))] (.jump 0 [(.var 0)])))) (.ret [(.imm 0)])))))))))

theorem ok_19 : UTblOkAt cecRawMod cecSigs 0 19 (.leaf uf_19) :=
  utbl_leaf_of_kissat_src (localIdx := 3) Kissat.NvCdcl.mem_of_Dimacs rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_read_nat` (id 20, `Kissat.Src.Dimacs[4]`). -/
@[expose] def uf_20 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 16) (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.var
  3) (.jnz (.var 0) (.ret [(.imm 0)]) (.load 1 (.var 1) (.let1 .id (.var 0) (.call 17 [(.var 0)]
  (.jnz (.var 0) (.let2 (.sub .w64) (.var 1) (.imm 48) (.let2 (.add .w64) (.var 5) (.imm 1)
  (.group [(.let2 (.add .w64) (.var 10) (.imm 16) (.store 8 (.var 2) (.var 0) (.let2 (.add .w64)
  (.var 11) (.imm 24) (.store 8 (.var 2) (.var 0) (.ret [(.imm 1)])))))] (.group [(.let2 (.cmp
  .ult .w64) (.var 1) (.var 11) (.jnz (.var 0) (.load 1 (.var 2) (.let1 .id (.var 0) (.call 17
  [(.var 0)] (.jnz (.var 0) (.let2 (.mul .w64) (.var 4) (.imm 10) (.let2 (.sub .w64) (.var 2)
  (.imm 48) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.imm 268435456)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 9) (.imm 1) (.jump 0 [(.var 0), (.var
  2)]))))))) (.call 16 [(.var 1)] (.jnz (.var 0) (.jump 1 [(.var 6), (.var 5)]) (.ret [(.imm
  0)]))))))) (.jump 1 [(.var 2), (.var 1)])))] (.jump 0 [(.var 0), (.var 1)]))))) (.ret [(.imm
  0)])))))))))

theorem ok_20 : UTblOkAt cecRawMod cecSigs 0 20 (.leaf uf_20) :=
  utbl_leaf_of_kissat_src (localIdx := 4) Kissat.NvCdcl.mem_of_Dimacs rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_parse_header` (id 21, `Kissat.Src.Dimacs[5]`). -/
@[expose] def uf_21 : UFlat :=
  (.call 18 [(.var 2), (.var 1)] (.let2 (.cmp .uge .w64) (.var 0) (.var 2) (.jnz (.var 0) (.ret
  [(.imm 0)]) (.load 1 (.var 1) (.let1 (.trunc .w8) (.imm 112) (.let1 .id (.var 1) (.let1 .id
  (.var 1) (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add
  .w64) (.var 6) (.imm 1) (.let2 (.add .w64) (.var 8) (.imm 16) (.store 8 (.var 1) (.var 0) (.call
  19 [(.var 10), (.var 9)] (.jnz (.var 0) (.let2 (.add .w64) (.var 10) (.imm 16) (.load 8 (.var 0)
  (.let2 (.cmp .ugt .w64) (.var 0) (.var 13) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w64)
  (.var 14) (.var 1) (.let2 (.cmp .ult .w64) (.var 0) (.imm 3) (.jnz (.var 0) (.ret [(.imm 0)])
  (.load 1 (.var 3) (.let1 (.trunc .w8) (.imm 99) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2
  (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 8)
  (.imm 1) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 110) (.let1 .id (.var 1) (.let1 .id (.var
  1) (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64)
  (.var 14) (.imm 2) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 102) (.let1 .id (.var 1) (.let1
  .id (.var 1) (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2
  (.add .w64) (.var 20) (.imm 3) (.let2 (.add .w64) (.var 33) (.imm 16) (.store 8 (.var 1) (.var
  0) (.call 19 [(.var 35), (.var 34)] (.jnz (.var 0) (.call 20 [(.var 36), (.var 35)] (.jnz (.var
  0) (.let2 (.add .w64) (.var 36) (.imm 24) (.load 8 (.var 0) (.call 19 [(.var 39), (.var 38)]
  (.jnz (.var 0) (.call 20 [(.var 40), (.var 39)] (.jnz (.var 0) (.let2 (.add .w64) (.var 40)
  (.imm 24) (.load 8 (.var 0) (.store 8 (.var 4) (.var 42) (.let2 (.add .w64) (.var 42) (.imm 8)
  (.store 8 (.var 1) (.var 0) (.ret [(.imm 1)])))))) (.ret [(.imm 0)]))) (.ret [(.imm 0)])))))
  (.ret [(.imm 0)]))) (.ret [(.imm 0)]))))))))))))))))))))))))))))))))) (.ret [(.imm
  0)])))))))))))))))

theorem ok_21 : UTblOkAt cecRawMod cecSigs 0 21 (.leaf uf_21) :=
  utbl_leaf_of_kissat_src (localIdx := 5) Kissat.NvCdcl.mem_of_Dimacs rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_next_lit` (id 22, `Kissat.Src.Dimacs[6]`). -/
@[expose] def uf_22 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 16) (.load 8 (.var 0) (.call 18 [(.var 0), (.var 3)] (.let2
  (.cmp .uge .w64) (.var 0) (.var 4) (.jnz (.var 0) (.ret [(.imm 0)]) (.load 1 (.var 1) (.let1 .id
  (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 45) (.jnz (.var 0) (.let2 (.add .w64) (.var 4)
  (.imm 1) (.let2 (.add .w64) (.var 8) (.imm 16) (.store 8 (.var 1) (.var 0) (.call 20 [(.var 10),
  (.var 9)] (.jnz (.var 0) (.let2 (.add .w64) (.var 10) (.imm 24) (.load 8 (.var 0) (.let2 (.cmp
  .ult .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.load 8 (.var 13) (.let2 (.cmp
  .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w64) (.var 3) (.imm
  1) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 .or (.var 0)
  (.imm 1) (.let2 (.add .w64) (.var 19) (.imm 24) (.store 8 (.var 1) (.var 0) (.ret [(.imm
  2)])))))))))))))) (.ret [(.imm 0)])))))) (.let2 (.add .w64) (.var 7) (.imm 16) (.store 8 (.var
  5) (.var 0) (.call 20 [(.var 9), (.var 8)] (.jnz (.var 0) (.let2 (.add .w64) (.var 9) (.imm 24)
  (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 1)])
  (.load 8 (.var 12) (.let2 (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let2 (.sub .w64) (.var 3) (.imm 1) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var
  1) (.var 0) (.let2 (.add .w64) (.var 17) (.imm 24) (.store 8 (.var 1) (.var 0) (.ret [(.imm
  2)]))))))))))))) (.ret [(.imm 0)]))))))))))))))

theorem ok_22 : UTblOkAt cecRawMod cecSigs 0 22 (.leaf uf_22) :=
  utbl_leaf_of_kissat_src (localIdx := 6) Kissat.NvCdcl.mem_of_Dimacs rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_ext_get64` (id 36, `Kissat.Src.Limits[11]`). -/
@[expose] def uf_36 : UFlat :=
  (.let2 (.cmp .uge .w64) (.var 0) (.imm 63) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64)
  (.var 2) (.imm 432) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64)
  (.var 1) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 7) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.shl .w64) (.var 1) (.var 0)
  (.let2 .or (.var 7) (.var 0) (.ret [(.var 0)])))))))))))))))))

theorem ok_36 : UTblOkAt cecRawMod cecSigs 0 36 (.leaf uf_36) :=
  utbl_leaf_of_kissat_src (localIdx := 11) Kissat.NvCdcl.mem_of_Limits rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_ext_set64` (id 37, `Kissat.Src.Limits[12]`). -/
@[expose] def uf_37 : UFlat :=
  (.let2 (.cmp .uge .w64) (.var 1) (.imm 63) (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 3)
  (.imm 432) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 1)
  (.var 0) (.let1 (.trunc .w32) (.var 5) (.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 7)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 5) (.var 0) (.let1 (.sext
  .w32 .w64) (.imm 32) (.let2 (.lshr .w64) (.var 10) (.var 0) (.let1 (.trunc .w32) (.var 0)
  (.store 4 (.var 0) (.var 3) (.ret []))))))))))))))))

theorem ok_37 : UTblOkAt cecRawMod cecSigs 0 37 (.leaf uf_37) :=
  utbl_leaf_of_kissat_src (localIdx := 12) Kissat.NvCdcl.mem_of_Limits rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_mark_added_literal` (id 39, `Kissat.Src.Limits[14]`). -/
@[expose] def uf_39 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 776) (.load 8 (.var 0) (.let2 (.lshr .w32) (.var 2) (.imm 1)
  (.let1 .id (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.var 2) (.jnz (.var 0) (.ret []) (.let2
  (.add .w64) (.var 6) (.imm 800) (.load 8 (.var 0) (.let1 .id (.var 4) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.load 4 (.var 0) (.group [(.let1 .id (.var 9)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 7) (.var 0) (.let2 .or (.var 4)
  (.imm 8) (.let2 .or (.var 0) (.var 4) (.store 4 (.var 0) (.var 2) (.group [(.ret [])] (.let2
  .and (.var 6) (.var 5) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.call 36 [(.var
  20), (.imm 24)] (.let2 (.add .w64) (.var 0) (.imm 1) (.call 37 [(.var 22), (.imm 24), (.var 0)]
  (.jump 0 [])))) (.jump 0 [])))))))))))] (.let2 .and (.var 11) (.imm 1) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 64)]) (.jump 0 [(.imm 32)])))))))))))))))))

theorem ok_39 : UTblOkAt cecRawMod cecSigs 0 39 (.leaf uf_39) :=
  utbl_leaf_of_kissat_src (localIdx := 14) Kissat.NvCdcl.mem_of_Limits rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_arena_next` (id 42, `Kissat.Src.Arena[0]`). -/
@[expose] def uf_42 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 112) (.load 8 (.var 0) (.let2 (.add .w64) (.var 3) (.imm 48)
  (.load 8 (.var 0) (.let1 .id (.var 4) (.let2 (.add .w64) (.var 0) (.imm 3) (.let2 (.cmp .ugt
  .w64) (.var 0) (.var 2) (.jnz (.var 0) (.let1 (.trunc .w32) (.var 3) (.ret [(.var 0)])) (.let1
  .id (.var 7) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 7) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 11) (.let2 (.add .w64) (.var 0) (.imm 2) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 16) (.let2
  (.add .w64) (.var 0) (.imm 3) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 1) (.var 0) (.let2
  (.cmp .ugt .w64) (.var 0) (.var 16) (.jnz (.var 0) (.let1 (.trunc .w32) (.var 17) (.ret [(.var
  0)])) (.group [(.let1 (.trunc .w32) (.var 0) (.ret [(.var 0)]))] (.let2 .and (.var 10) (.imm
  8388608) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.group [(.group
  [(.jump 3 [(.var 0)])] (.let2 (.cmp .ult .w64) (.var 0) (.var 20) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 1) (.imm 1) (.jump 0 [(.var 0)])) (.jump 0 [(.var 1)]))))] (.let2 (.cmp .ult .w64)
  (.var 0) (.var 20) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var
  24) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 5) (.imm 1) (.jump 1 [(.var 0)])) (.jump 0 [])))))) (.jump 0 []))))]
  (.jump 0 [(.var 3)])) (.jump 0 [(.var 3)]))))))))))))))))))))))))))))

theorem ok_42 : UTblOkAt cecRawMod cecSigs 0 42 (.leaf uf_42) :=
  utbl_leaf_of_kissat_src (localIdx := 0) Kissat.NvCdcl.mem_of_Arena rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_allocate_clause` (id 43, `Kissat.Src.Arena[1]`). -/
@[expose] def uf_43 : UFlat :=
  (.let1 .id (.var 2) (.let2 (.add .w64) (.imm 3) (.var 0) (.let2 (.add .w64) (.var 5) (.imm 32)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 7) (.imm 48) (.load 8 (.var 0) (.let2 (.sub .w64)
  (.var 2) (.var 0) (.let2 (.cmp .ugt .w64) (.var 5) (.var 0) (.jnz (.var 0) (.ret [(.imm
  4294967295)]) (.let2 (.add .w64) (.var 11) (.imm 48) (.load 8 (.var 0) (.let2 (.add .w64) (.var
  0) (.var 8) (.let2 (.add .w64) (.var 14) (.imm 48) (.store 8 (.var 1) (.var 0) (.let2 (.add
  .w64) (.var 15) (.imm 112) (.load 8 (.var 0) (.group [(.let2 (.mul .w64) (.var 5) (.imm 4)
  (.let2 (.add .w64) (.var 2) (.var 0) (.group [(.let2 .or (.var 3) (.var 0) (.store 4 (.var 0)
  (.var 2) (.let2 (.add .w64) (.var 9) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 7) (.var 0) (.store 4 (.imm 2) (.var 0) (.let2 (.add .w64) (.var 12) (.imm 2) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 10) (.var 0) (.store 4 (.var 27) (.var 0)
  (.ret [(.var 15)])))))))))))] (.jnz (.var 17) (.jump 0 [(.imm 4194304)]) (.jump 0 [(.imm
  0)])))))] (.let2 (.cmp .ugt .w32) (.var 15) (.imm 524287) (.jnz (.var 0) (.jump 0 [(.imm
  524287)]) (.jump 0 [(.var 16)]))))))))))))))))))))

theorem ok_43 : UTblOkAt cecRawMod cecSigs 0 43 (.leaf uf_43) :=
  utbl_leaf_of_kissat_src (localIdx := 1) Kissat.NvCdcl.mem_of_Arena rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_vector_radix_sort` (id 45, `Kissat.Src.Watch[1]`). -/
@[expose] def uf_45 : UFlat :=
  (.group [(.let2 (.cmp .ult .w64) (.var 0) (.imm 32) (.jnz (.var 0) (.let2 (.lshr .w64) (.var 2)
  (.var 1) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.let2 (.cmp .ult
  .w64) (.var 0) (.imm 256) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64)
  (.var 9) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0
  [(.var 0)]))))) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 8) (.jnz (.var 0) (.let2 (.mul
  .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 13) (.var 0) (.load 4 (.var 0) (.let1 .id (.var
  0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0)
  (.let2 (.lshr .w64) (.var 0) (.var 17) (.let2 .and (.var 0) (.imm 255) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.let2 (.mul .w64) (.var 2) (.imm 4) (.let2
  (.add .w64) (.var 25) (.var 0) (.load 4 (.var 0) (.let2 (.add .w32) (.var 0) (.imm 1) (.store 4
  (.var 0) (.var 4) (.let2 (.add .w64) (.var 19) (.imm 1) (.jump 0 [(.var 0)])))))))))))))))))))))
  (.group [(.let2 (.cmp .ult .w64) (.var 1) (.imm 256) (.jnz (.var 0) (.let2 (.mul .w64) (.var 2)
  (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2
  (.mul .w64) (.var 6) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0) (.let1 (.trunc .w32) (.var
  7) (.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 8) (.var 3) (.let2 (.add .w64) (.var 10)
  (.imm 1) (.jump 0 [(.var 0), (.var 1)]))))))))))) (.group [(.let2 (.cmp .ult .w64) (.var 0)
  (.var 13) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 18) (.var
  0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64)
  (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 25) (.var 0)
  (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.lshr .w64) (.var 0) (.var 22) (.let2 .and (.var
  0) (.imm 255) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.load
  4 (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 32)
  (.var 0) (.let2 (.add .w64) (.var 2) (.imm 1) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0)
  (.var 2) (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 37) (.var 0) (.store 4
  (.var 19) (.var 0) (.let2 (.add .w64) (.var 23) (.imm 1) (.jump 0 [(.var
  0)])))))))))))))))))))))))))) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 15) (.jnz (.var 0)
  (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0) (.let2 (.mul .w64)
  (.var 3) (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0)
  (.var 3) (.let2 (.add .w64) (.var 6) (.imm 1) (.jump 0 [(.var 0)])))))))) (.let2 (.add .w64)
  (.var 14) (.imm 8) (.jump 5 [(.var 0)]))))] (.jump 0 [(.imm 0)]))))] (.jump 0 [(.imm 0)]))))]
  (.jump 0 [(.imm 0), (.imm 0)]))))] (.jump 0 [(.imm 0)]))))] (.jump 0 [(.imm 0)])) (.ret []))))
  (.ret [])))] (.jump 0 [(.imm 0)]))

theorem ok_45 : UTblOkAt cecRawMod cecSigs 0 45 (.leaf uf_45) :=
  utbl_leaf_of_kissat_src (localIdx := 1) Kissat.NvCdcl.mem_of_Watch rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_defrag_vectors_impl` (id 46, `Kissat.Src.Watch[2]`). -/
@[expose] def uf_46 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 56) (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 0) (.imm
  1) (.jnz (.var 0) (.let2 (.add .w64) (.var 3) (.imm 464) (.store 8 (.imm 0) (.var 0) (.ret [])))
  (.let2 (.add .w64) (.var 3) (.imm 776) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 7) (.imm 104) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 9) (.imm 120) (.load 8 (.var 0) (.let2 (.add .w64) (.var 11) (.imm 408)
  (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 3) (.var 11) (.jnz (.var 0) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 5) (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 13) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.group
  [(.let2 (.add .w64) (.var 14) (.imm 1) (.jump 1 [(.var 4), (.var 0), (.var 3), (.var 2), (.var
  1)]))] (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 11) (.var 0) (.let2 (.add
  .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20) (.var
  0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 18) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 26) (.var 0) (.store 4 (.imm 0) (.var 0) (.jump 0 [(.var 22), (.var 20), (.var
  19), (.var 18)])))))) (.group [(.group [(.let2 (.mul .w64) (.var 20) (.imm 4) (.let2 (.add .w64)
  (.var 22) (.var 0) (.let1 (.trunc .w32) (.var 21) (.store 4 (.var 0) (.var 1) (.let2 (.add .w64)
  (.var 23) (.imm 1) (.jump 2 [(.var 0), (.var 4), (.var 13), (.var 5)]))))))] (.let2 (.cmp .ugt
  .w64) (.var 8) (.var 17) (.jnz (.var 0) (.jump 0 [(.var 9)]) (.jump 0 [(.var 18)]))))] (.let2
  (.cmp .ult .w64) (.var 7) (.var 15) (.jnz (.var 0) (.jump 0 [(.imm 0)]) (.jump 0 [(.var
  15)]))))))))))))))))))) (.let2 (.cmp .eq .w64) (.var 5) (.imm 0) (.jnz (.var 0) (.let1 (.sext
  .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 11) (.var 0)
  (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 23) (.imm 56) (.store 8 (.imm 1) (.var 0)
  (.let2 (.add .w64) (.var 24) (.imm 464) (.store 8 (.imm 0) (.var 0) (.ret []))))))))) (.group
  [(.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 8) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1)
  (.imm 4) (.let2 (.add .w64) (.var 11) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 .id
  (.var 7) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add
  .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 29) (.var
  0) (.load 4 (.var 0) (.let1 .id (.var 0) (.group [(.let2 (.add .w64) (.var 20) (.var 0) (.let2
  (.add .w64) (.var 20) (.imm 1) (.jump 1 [(.var 1), (.var 0)])))] (.let2 (.cmp .ne .w64) (.var 8)
  (.var 20) (.jnz (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 2) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 23) (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 35) (.var 0) (.let2 (.add .w64) (.var 14) (.var 4) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 38) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 4) (.let2 (.add
  .w64) (.var 8) (.imm 1) (.jump 0 [(.var 0)])))))))))) (.let1 .id (.var 18) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 39) (.var 0) (.let1 (.trunc .w32) (.var 28) (.store 4 (.var 0) (.var 1) (.jump
  1 []))))))))))] (.jump 0 [(.imm 0)])) (.jump 0 [])))))))))))))))))))))) (.let2 (.add .w64) (.var
  23) (.imm 56) (.store 8 (.var 3) (.var 0) (.let2 (.add .w64) (.var 24) (.imm 464) (.store 8
  (.imm 0) (.var 0) (.ret [])))))))] (.jump 0 [(.imm 1), (.imm 0)]))] (.jnz (.var 2) (.jump 0 [])
  (.let2 (.cmp .ugt .w64) (.var 6) (.imm 1) (.jnz (.var 0) (.group [(.jump 1 [])] (.let1 (.sext
  .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 8) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 256)
  (.let2 (.add .w64) (.var 24) (.imm 768) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.cmp .ule .w64) (.var 4) (.var 0) (.jnz (.var 0)
  (.let2 (.mul .w64) (.var 15) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 18) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 21) (.var 0) (.call 45 [(.var 26), (.var 22), (.var 4), (.var 0), (.var 21),
  (.var 19)] (.jump 0 [])))))))) (.group [(.jump 1 [])] (.let2 (.add .w64) (.var 29) (.imm 40)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 31) (.imm 56) (.load 8 (.var 0) (.let2 (.sub .w64)
  (.var 2) (.var 0) (.let2 (.add .w64) (.var 20) (.imm 256) (.let2 (.cmp .uge .w64) (.var 1) (.var
  0) (.jnz (.var 0) (.let2 (.add .w64) (.var 36) (.imm 56) (.load 8 (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.let2 (.add .w64) (.var 40) (.imm 56)
  (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0)
  (.let2 (.mul .w64) (.var 30) (.imm 4) (.let2 (.add .w64) (.var 1) (.var 0) (.call 45 [(.var 37),
  (.var 33), (.var 6), (.var 0), (.var 32), (.var 30)] (.jump 0 [])))))))))))) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.lshr .w64) (.var 23) (.var 0) (.group [(.let2 (.cmp .ugt .w64) (.var 0)
  (.imm 0) (.jnz (.var 0) (.let2 (.sub .w64) (.var 1) (.imm 1) (.call 44 [(.var 32), (.var 28),
  (.var 0), (.var 27)] (.jump 0 [(.var 0)]))) (.let2 (.sub .w64) (.var 26) (.imm 1) (.group
  [(.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.load 4 (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  36) (.var 0) (.let2 (.mul .w64) (.var 8) (.imm 4) (.let2 (.add .w64) (.var 38) (.var 0) (.load 4
  (.var 0) (.store 4 (.var 0) (.var 3) (.let2 (.mul .w64) (.var 11) (.imm 4) (.let2 (.add .w64)
  (.var 41) (.var 0) (.store 4 (.var 8) (.var 0) (.call 44 [(.var 46), (.var 42), (.imm 0), (.var
  13)] (.let2 (.sub .w64) (.var 13) (.imm 1) (.jump 0 [(.var 0)]))))))))))))))))) (.jump 2 [])))]
  (.jump 0 [(.var 0)])))))] (.jump 0 [(.var 0)]))))))))))))))))))))))) (.jump 0 [])))))))))]
  (.jump 0 [(.imm 0), (.imm 0), (.imm 0), (.imm 0), (.imm 1)]))))))))))))))))

theorem ok_46 : UTblOkAt cecRawMod cecSigs 0 46 (.leaf uf_46) :=
  utbl_leaf_of_kissat_src (localIdx := 2) Kissat.NvCdcl.mem_of_Watch rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_push_watch_slow` (id 47, `Kissat.Src.Watch[3]`). -/
@[expose] def uf_47 : UFlat :=
  (.let1 .id (.var 3) (.let2 (.add .w64) (.var 5) (.imm 776) (.load 8 (.var 0) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.cmp .uge .w64) (.var 4) (.var 0)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.group [(.group [(.group [(.let2 (.add .w64) (.var 12) (.imm
  104) (.load 8 (.var 0) (.let2 (.add .w64) (.var 14) (.imm 120) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 16) (.imm 40) (.load 8 (.var 0) (.let1 .id (.var 17) (.let1 (.sext .w32 .w64) (.imm
  1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 8) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 .id (.var 24) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 16) (.var 0) (.load 4 (.var 0) (.let1 .id
  (.var 0) (.let1 .id (.var 29) (.group [(.group [(.group [(.group [(.group [(.let2 (.add .w64)
  (.var 39) (.imm 56) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 4) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 2) (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 29) (.var 0) (.let2 (.add .w64) (.var 9) (.var 4) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 32) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 4) (.let2
  (.add .w64) (.var 13) (.var 8) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 36)
  (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 11) (.imm 1) (.jump 0
  [(.var 0)])))))))))))))) (.let2 (.add .w64) (.var 2) (.var 5) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 29) (.var 0) (.store 4 (.var 44) (.var 0) (.group [(.let2 (.add
  .w64) (.var 8) (.var 12) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 9) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 8) (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 35) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 4) (.imm 1)
  (.jump 0 [(.var 0)])))))) (.let1 .id (.var 48) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl
  .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 39) (.var
  0) (.let1 (.trunc .w32) (.var 13) (.store 4 (.var 0) (.var 1) (.let1 .id (.var 54) (.let1 (.sext
  .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 46) (.var 0) (.let2 (.add .w64)
  (.var 23) (.var 27) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 2) (.let2 (.add .w64)
  (.var 63) (.imm 464) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.var 27) (.let2 (.add .w64)
  (.var 28) (.var 32) (.let2 (.sub .w64) (.var 28) (.var 0) (.let2 (.add .w64) (.var 2) (.var 0)
  (.let2 (.add .w64) (.var 69) (.imm 464) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 29)
  (.var 31) (.let2 (.add .w64) (.var 71) (.imm 56) (.store 8 (.var 1) (.var 0) (.ret [(.imm
  1)]))))))))))))))))))))))))))))))] (.jump 0 [(.var 0)])))] (.let2 (.cmp .eq .w32) (.var 42)
  (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 6) (.var 9) (.let2 (.add .w64) (.var 0) (.imm
  1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 34) (.var 0) (.store 4 (.var
  48) (.var 0) (.jump 0 [])))))) (.jump 0 []))))))))))] (.jump 0 [(.imm 0)]))))] (.let2 (.add
  .w64) (.var 36) (.imm 56) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 20) (.var 0) (.let2 (.cmp
  .ugt .w64) (.var 3) (.var 0) (.jnz (.var 0) (.group [(.group [(.let2 (.add .w64) (.var 43) (.imm
  56) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 27) (.var 0) (.let2 (.cmp .ugt .w64) (.var 3)
  (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.jump 2 [(.var 6), (.var 5), (.var 4)]))))))] (.let2
  (.add .w64) (.var 42) (.imm 56) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 26) (.var 0) (.let2
  (.cmp .ugt .w64) (.var 9) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 4) (.var 12) (.jump 0
  [(.var 0)])) (.jump 0 [(.var 10)])))))))] (.let2 (.add .w64) (.var 40) (.imm 464) (.load 8 (.var
  0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 46 [(.var 43)] (.let1 .id
  (.var 42) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 33) (.var 0) (.load 4 (.var 0) (.let1 .id (.var
  0) (.let1 .id (.var 49) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0)
  (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 41) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.jump 0 [(.var 8), (.var
  0)]))))))))))))))))) (.jump 0 [(.var 18), (.var 10)])))))) (.jump 0 [(.var 15), (.var 7), (.var
  4)])))))))] (.let2 (.add .w64) (.var 2) (.var 1) (.let2 (.cmp .ult .w64) (.var 1) (.var 0) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 4) (.var 3) (.jump 0 [(.var 0)])) (.jump 0 [(.var 2)])))))]
  (.let2 (.cmp .eq .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 2)]) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 3) (.var 0) (.jump 0 [(.var 0)]))))))] (.jnz (.var 22)
  (.let2 (.add .w64) (.var 9) (.var 1) (.group [(.let2 (.add .w64) (.var 0) (.var 1) (.let2 (.add
  .w64) (.var 36) (.imm 56) (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 2) (.var 0) (.jnz
  (.var 0) (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0) (.load 4
  (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.group [(.let2 (.mul
  .w64) (.var 8) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.store 4 (.var 43) (.var 0)
  (.group [(.let1 .id (.var 44) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1)
  (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 36) (.var 0) (.let2 (.add .w64) (.var 18) (.var 17) (.let1 (.trunc .w32) (.var 0)
  (.store 4 (.var 0) (.var 2) (.group [(.ret [(.imm 1)])] (.let2 (.add .w64) (.var 53) (.imm 464)
  (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.var 21) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 56) (.imm 464) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.var 24) (.let2 (.add .w64)
  (.var 59) (.imm 464) (.store 8 (.var 1) (.var 0) (.jump 0 [])))))) (.jump 0 [])))))))))))))))]
  (.let2 (.cmp .eq .w32) (.var 41) (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 11) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.store 4 (.var 46)
  (.var 0) (.jump 0 []))))) (.jump 0 [])))))))] (.let2 (.cmp .eq .w32) (.var 39) (.imm 1) (.jnz
  (.var 0) (.jump 0 []) (.let2 (.add .w64) (.var 9) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 30) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm
  4294967295) (.jnz (.var 0) (.jump 0 []) (.jump 2 [])))))))))) (.jump 1 [])))))) (.jump 1
  []))))))] (.let2 (.add .w64) (.var 35) (.imm 56) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var
  2) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 38) (.imm 56) (.load 8 (.var 0) (.let2 (.sub
  .w64) (.var 22) (.var 0) (.let2 (.cmp .ule .w64) (.var 7) (.var 0) (.jnz (.var 0) (.let2 (.mul
  .w64) (.var 7) (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0) (.store 4 (.var 42) (.var 0)
  (.group [(.let1 .id (.var 43) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1)
  (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 35) (.var 0) (.let2 (.add .w64) (.var 17) (.var 16) (.let1 (.trunc .w32) (.var 0)
  (.store 4 (.var 0) (.var 2) (.let2 (.add .w64) (.var 17) (.var 18) (.let2 (.add .w64) (.var 53)
  (.imm 56) (.store 8 (.var 1) (.var 0) (.ret [(.imm 1)])))))))))))))] (.let2 (.cmp .eq .w32)
  (.var 40) (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 10) (.imm 1) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.store 4 (.var 45) (.var 0) (.jump 0 [])))))
  (.jump 0 []))))))) (.jump 0 [])))))) (.jump 0 []))))))) (.jump 0 [])))] (.let2 (.cmp .eq .w64)
  (.var 1) (.imm 0) (.jnz (.var 0) (.let2 (.cmp .eq .w64) (.var 10) (.imm 0) (.jnz (.var 0)
  (.group [(.let2 (.add .w64) (.var 36) (.imm 56) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 20)
  (.var 0) (.let2 (.cmp .ugt .w64) (.var 5) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add
  .w64) (.var 40) (.imm 56) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 27) (.var 0) (.store 4 (.var 42) (.var 0) (.group [(.let1 .id (.var 43) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 34) (.var 0) (.let1 (.trunc .w32) (.var 7) (.store 4 (.var 0)
  (.var 1) (.let1 .id (.var 49) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1)
  (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 41) (.var 0) (.store 4 (.var 52) (.var 0) (.let2 (.add .w64) (.var 14) (.var 22)
  (.let2 (.add .w64) (.var 57) (.imm 56) (.store 8 (.var 1) (.var 0) (.ret [(.imm
  1)]))))))))))))))))))] (.let2 (.cmp .eq .w32) (.var 40) (.imm 2) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 3) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 31) (.var
  0) (.store 4 (.var 45) (.var 0) (.jump 0 []))))) (.jump 0 []))))))))))))))] (.let2 (.add .w64)
  (.var 36) (.imm 56) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 20) (.var 0) (.let2 (.cmp .ugt
  .w64) (.var 5) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 40) (.imm 464) (.load 8 (.var 0)
  (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 46 [(.var 43)] (.jump 0 []))
  (.jump 0 []))))) (.jump 0 []))))))) (.jump 0 []))) (.jump 0 []))))))))))))))))))))))))))]
  (.group [(.let2 (.add .w64) (.var 11) (.imm 464) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 14) (.imm 56) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 3) (.let2 (.cmp .uge .w64) (.var 3) (.var 0) (.jnz (.var 0) (.call 46 [(.var 18)] (.jump 1
  [(.imm 1)])) (.jump 1 [(.var 7)])))))))))] (.let2 (.add .w64) (.var 11) (.imm 56) (.load 8 (.var
  0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 262144) (.jnz (.var 0) (.jump 0 []) (.let2 (.add .w64)
  (.var 14) (.imm 56) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 17) (.imm 40) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 3) (.let2 (.cmp .uge
  .w64) (.var 3) (.var 0) (.jnz (.var 0) (.jump 0 []) (.jump 1 [(.var 10)])))))))))))))))] (.let2
  (.add .w64) (.var 10) (.imm 56) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 13) (.imm 40) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var
  0) (.imm 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 16) (.imm 120) (.load 8
  (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 2) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 21) (.imm 56)
  (.store 8 (.imm 1) (.var 0) (.jump 0 [(.imm 1)]))))))))))))) (.jump 0 [(.imm 0)]))))))] (.let2
  (.cmp .ne .w32) (.var 6) (.imm 1) (.jnz (.var 0) (.let2 (.cmp .ne .w32) (.var 7) (.imm 2) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.jump 0 []))) (.jump 0 [])))))))))))

theorem ok_47 : UTblOkAt cecRawMod cecSigs 0 47 (.leaf uf_47) :=
  utbl_leaf_of_kissat_src (localIdx := 3) Kissat.NvCdcl.mem_of_Watch rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_push_watch_impl` (id 48, `Kissat.Src.Watch[4]`). -/
@[expose] def uf_48 : UFlat :=
  (.let1 .id (.var 3) (.let2 (.add .w64) (.var 5) (.imm 776) (.load 8 (.var 0) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.cmp .uge .w64) (.var 4) (.var 0)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.group [(.let1 .id (.var 6) (.let2 (.add .w64) (.var 11) (.imm
  56) (.load 8 (.var 0) (.let2 (.add .w64) (.var 13) (.imm 40) (.load 8 (.var 0) (.group [(.let1
  (.trunc .w32) (.var 4) (.call 47 [(.var 16), (.var 15), (.var 14), (.var 13), (.var 0)] (.ret
  [(.var 0)])))] (.let2 (.cmp .ne .w64) (.var 2) (.imm 0) (.jnz (.var 0) (.group [(.let1 .id (.var
  15) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64)
  (.var 19) (.imm 104) (.load 8 (.var 0) (.let2 (.add .w64) (.var 21) (.imm 120) (.load 8 (.var 0)
  (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let2 (.add .w64) (.var 8) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 8) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64)
  (.var 5) (.var 0) (.group [(.jump 2 [])] (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var
  0) (.group [(.let2 (.cmp .eq .w64) (.var 1) (.var 21) (.jnz (.var 0) (.let2 (.sub .w64) (.var
  20) (.var 22) (.let2 (.cmp .ule .w64) (.var 25) (.var 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var
  4) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.store 4 (.var 37) (.var 0) (.group [(.let2
  (.add .w64) (.var 20) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20)
  (.var 0) (.let1 (.trunc .w32) (.var 10) (.let1 (.trunc .w32) (.var 32) (.let2 (.add .w32) (.var
  1) (.var 0) (.store 4 (.var 0) (.var 3) (.let2 (.add .w64) (.var 12) (.var 34) (.let2 (.add
  .w64) (.var 46) (.imm 56) (.store 8 (.var 1) (.var 0) (.ret [(.imm 1)])))))))))))] (.let2 (.cmp
  .eq .w64) (.var 28) (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 7) (.imm 1) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0) (.store 4 (.var 40) (.var 0)
  (.jump 0 []))))) (.jump 0 []))))))) (.jump 1 [])))) (.jump 1 [])))] (.let2 (.add .w64) (.var 1)
  (.var 23) (.let2 (.cmp .ule .w64) (.var 0) (.var 22) (.jnz (.var 0) (.let2 (.mul .w64) (.var 3)
  (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0)
  (.imm 4294967295) (.jnz (.var 0) (.group [(.let2 (.mul .w64) (.var 7) (.imm 4) (.let2 (.add
  .w64) (.var 18) (.var 0) (.store 4 (.var 40) (.var 0) (.group [(.let2 (.add .w64) (.var 23)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.let1
  (.trunc .w32) (.var 13) (.let1 (.trunc .w32) (.var 35) (.let2 (.add .w32) (.var 1) (.var 0)
  (.store 4 (.var 0) (.var 3) (.group [(.ret [(.imm 1)])] (.let2 (.add .w64) (.var 48) (.imm 464)
  (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.var 39) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 51) (.imm 464) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.var 42) (.let2 (.add .w64)
  (.var 54) (.imm 464) (.store 8 (.var 1) (.var 0) (.jump 0 [])))))) (.jump 0 [])))))))))))))]
  (.let2 (.cmp .eq .w64) (.var 31) (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 10) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 22) (.var 0) (.store 4 (.var 43)
  (.var 0) (.jump 0 []))))) (.jump 0 [])))))))] (.let2 (.cmp .eq .w64) (.var 29) (.imm 1) (.jnz
  (.var 0) (.jump 0 []) (.let2 (.add .w64) (.var 8) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 20) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm
  4294967295) (.jnz (.var 0) (.jump 0 []) (.jump 1 [])))))))))) (.jump 0 [])))))) (.jump 0 [])))))
  (.let2 (.sub .w64) (.var 19) (.var 21) (.let2 (.cmp .ule .w64) (.var 24) (.var 0) (.jnz (.var 0)
  (.let2 (.mul .w64) (.var 23) (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0) (.store 4 (.var 36)
  (.var 0) (.group [(.let2 (.mul .w64) (.var 19) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0)
  (.let1 (.trunc .w32) (.var 27) (.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 22) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 22) (.var 0) (.let1 (.trunc .w32)
  (.var 33) (.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 32) (.var 34) (.let2 (.add .w64)
  (.var 46) (.imm 56) (.store 8 (.var 1) (.var 0) (.ret [(.imm 1)])))))))))))))] (.let2 (.cmp .eq
  .w64) (.var 27) (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 26) (.imm 1) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0) (.store 4 (.var 39) (.var 0) (.jump 0
  []))))) (.jump 0 []))))))) (.jump 0 []))))))))))))))))))))))))] (.group [(.let2 (.add .w64)
  (.var 16) (.imm 464) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.mul .w64)
  (.var 6) (.imm 3) (.let2 (.cmp .ult .w64) (.var 1) (.var 0) (.jnz (.var 0) (.jump 1 []) (.jump 2
  [])))))))] (.let2 (.cmp .ule .w64) (.var 3) (.imm 262144) (.jnz (.var 0) (.let2 (.mul .w64)
  (.var 4) (.imm 4) (.let2 (.mul .w64) (.var 3) (.imm 3) (.let2 (.cmp .ult .w64) (.var 1) (.var 0)
  (.jnz (.var 0) (.jump 1 []) (.jump 0 []))))) (.jump 0 []))))) (.jump 0 [])))))))))] (.let2 (.cmp
  .ne .w32) (.var 6) (.imm 1) (.jnz (.var 0) (.let2 (.cmp .ne .w32) (.var 7) (.imm 2) (.jnz (.var
  0) (.ret [(.imm 0)]) (.jump 0 []))) (.jump 0 [])))))))))))

theorem ok_48 : UTblOkAt cecRawMod cecSigs 0 48 (.leaf uf_48) :=
  utbl_leaf_of_kissat_src (localIdx := 4) Kissat.NvCdcl.mem_of_Watch rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_defrag_vectors` (id 49, `Kissat.Src.Watch[5]`). -/
@[expose] def uf_49 : UFlat :=
  (.call 46 [(.var 0)] (.ret []))

theorem ok_49 : UTblOkAt cecRawMod cecSigs 0 49 (.leaf uf_49) :=
  utbl_leaf_of_kissat_src (localIdx := 5) Kissat.NvCdcl.mem_of_Watch rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_push_watch` (id 50, `Kissat.Src.Watch[6]`). -/
@[expose] def uf_50 : UFlat :=
  (.call 48 [(.var 4), (.var 3), (.var 2), (.var 1), (.var 0)] (.ret [(.var 0)]))

theorem ok_50 : UTblOkAt cecRawMod cecSigs 0 50 (.leaf uf_50) :=
  utbl_leaf_of_kissat_src (localIdx := 6) Kissat.NvCdcl.mem_of_Watch rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_deactivate_variable` (id 65, `Kissat.Src.Backtrack[0]`). -/
@[expose] def uf_65 : UFlat :=
  (.let2 (.add .w64) (.var 2) (.imm 776) (.load 8 (.var 0) (.let1 .id (.var 3) (.let2 (.cmp .uge
  .w64) (.var 0) (.var 1) (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 6) (.imm 800) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 8) (.imm 64) (.load 8 (.var 0) (.let1 .id (.var 9) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 4) (.var 0) (.load 4 (.var 0) (.let2 .and
  (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.group [(.let1 .id (.var 15) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 10) (.var 0) (.let1 .id (.var 18) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 13) (.var 0) (.load 4 (.var 0) (.let1
  (.not .w32) (.imm 1) (.let2 .and (.var 1) (.var 0) (.let2 .or (.var 0) (.var 23) (.store 4 (.var
  0) (.var 7) (.let2 (.add .w64) (.var 26) (.imm 368) (.load 8 (.var 0) (.let2 (.add .w64) (.var
  28) (.imm 376) (.load 8 (.var 0) (.let2 (.add .w64) (.var 30) (.imm 384) (.load 8 (.var 0)
  (.let1 .id (.var 31) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0)
  (.load 4 (.var 0) (.let1 .id (.var 35) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 8) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.add .w64) (.var 40) (.imm 208) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 42) (.imm 200) (.load 8 (.var 0) (.let2 (.add .w64) (.var 44)
  (.imm 248) (.load 8 (.var 0) (.let1 .id (.var 45) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 6) (.var 0) (.load 4 (.var 0) (.group [(.ret [])] (.let2 (.cmp .ugt .w64)
  (.var 4) (.imm 0) (.jnz (.var 0) (.let2 (.cmp .ule .w64) (.var 5) (.var 47) (.jnz (.var 0)
  (.let1 .id (.var 2) (.let2 (.cmp .ult .w64) (.var 0) (.var 7) (.jnz (.var 0) (.let1 .id (.var 4)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0) (.load 4 (.var 0)
  (.let2 (.cmp .eq .w32) (.var 0) (.var 57) (.jnz (.var 0) (.let2 (.sub .w64) (.var 13) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0) (.load 4 (.var 0)
  (.let2 (.sub .w64) (.var 17) (.imm 1) (.let2 (.add .w64) (.var 64) (.imm 248) (.store 8 (.var 1)
  (.var 0) (.let1 .id (.var 64) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 25)
  (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.group [(.jump 1 [])] (.let2 (.cmp .ne .w32)
  (.var 5) (.var 67) (.jnz (.var 0) (.let1 .id (.var 6) (.let2 (.cmp .ult .w64) (.var 0) (.var 66)
  (.jnz (.var 0) (.let1 .id (.var 21) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 29) (.var 0) (.store 4 (.var 11) (.var 0) (.let1 .id (.var 11) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 34) (.var 0) (.store 4 (.var 27) (.var 0) (.call 61 [(.var
  77), (.var 14)] (.call 62 [(.var 77), (.var 14)] (.jump 0 []))))))))))) (.jump 0 [])))) (.jump 0
  []))))))))))))))) (.jump 0 []))))))) (.jump 0 [])))) (.jump 0 []))) (.jump 0 []))))))))))))))]
  (.group [(.group [(.let1 .id (.var 39) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 14) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let1 .id (.var 42) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.store 4 (.imm 4294967295) (.var 0)
  (.group [(.group [(.jump 4 [])] (.let1 .id (.var 6) (.let2 (.cmp .uge .w64) (.var 0) (.var 43)
  (.jnz (.var 0) (.let1 .id (.var 12) (.let2 (.add .w64) (.var 49) (.imm 616) (.store 8 (.var 1)
  (.var 0) (.jump 0 [])))) (.let1 .id (.var 8) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 22) (.var 0) (.store 4 (.var 15) (.var 0) (.jump 0 [])))))))))] (.let1 .id (.var 10)
  (.let2 (.cmp .uge .w64) (.var 0) (.var 43) (.jnz (.var 0) (.let1 .id (.var 8) (.let2 (.add .w64)
  (.var 49) (.imm 608) (.store 8 (.var 1) (.var 0) (.jump 0 [])))) (.let1 .id (.var 12) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0) (.store 4 (.var 11) (.var 0)
  (.jump 0 [])))))))))))))))))] (.let2 (.add .w64) (.var 40) (.imm 624) (.load 8 (.var 0) (.let1
  .id (.var 41) (.let2 (.cmp .eq .w64) (.var 1) (.var 0) (.jnz (.var 0) (.group [(.group [(.jump 2
  [])] (.let1 .id (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.var 42) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 47) (.imm 624) (.store 8 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 48)
  (.imm 632) (.store 8 (.imm 0) (.var 0) (.jump 0 []))))) (.let1 .id (.var 2) (.let2 (.add .w64)
  (.var 48) (.imm 624) (.store 8 (.var 1) (.var 0) (.let1 .id (.var 4) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2
  (.add .w64) (.var 54) (.imm 632) (.store 8 (.var 1) (.var 0) (.jump 0 [])))))))))))))))] (.let1
  .id (.var 4) (.let2 (.cmp .uge .w64) (.var 0) (.var 41) (.jnz (.var 0) (.jump 0 [(.var 10)])
  (.jump 0 [(.var 6)]))))) (.jump 0 [])))))))] (.let1 .id (.var 4) (.let2 (.cmp .ult .w64) (.var
  0) (.var 37) (.jnz (.var 0) (.jump 0 []) (.let1 .id (.var 2) (.let2 (.cmp .ult .w64) (.var 0)
  (.var 39) (.jnz (.var 0) (.jump 0 []) (.let2 (.add .w64) (.var 44) (.imm 608) (.load 8 (.var 0)
  (.let1 .id (.var 45) (.let2 (.cmp .eq .w64) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 []) (.let2
  (.add .w64) (.var 48) (.imm 616) (.load 8 (.var 0) (.let1 .id (.var 49) (.let2 (.cmp .eq .w64)
  (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 []) (.jump 1
  []))))))))))))))))))))))))))))))))))))))))))))] (.jnz (.var 0) (.let1 .id (.var 15) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 9)
  (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1
  (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 25) (.imm 792) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 28) (.imm 792) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0)
  (.imm 1) (.let2 (.add .w64) (.var 31) (.imm 792) (.store 8 (.var 1) (.var 0) (.jump 0 []))))))
  (.jump 0 []))))) (.jump 0 []))))))))))) (.jump 0 []))))))))))))))))))

theorem ok_65 : UTblOkAt cecRawMod cecSigs 0 65 (.leaf uf_65) :=
  utbl_leaf_of_kissat_src (localIdx := 0) Kissat.NvCdcl.mem_of_Backtrack rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_assign_at_level` (id 66, `Kissat.Src.Backtrack[1]`). -/
@[expose] def uf_66 : UFlat :=
  (.let2 (.lshr .w32) (.var 2) (.imm 1) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 5) (.imm 776)
  (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 2) (.var 0) (.jnz (.var 0) (.ret []) (.let2
  (.add .w64) (.var 8) (.imm 144) (.load 8 (.var 0) (.let2 (.add .w64) (.var 10) (.imm 768) (.load
  8 (.var 0) (.let2 (.cmp .uge .w64) (.var 2) (.var 0) (.jnz (.var 0) (.ret []) (.let2 (.add .w64)
  (.var 13) (.imm 64) (.load 8 (.var 0) (.let1 .id (.var 14) (.let2 (.add .w64) (.var 1) (.var 0)
  (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext
  .w8 .w32) (.var 1) (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0) (.ret []) (.let2
  (.add .w64) (.var 22) (.imm 224) (.load 8 (.var 0) (.let2 (.add .w64) (.var 24) (.imm 80) (.load
  8 (.var 0) (.let2 (.add .w64) (.var 26) (.imm 88) (.load 8 (.var 0) (.let2 (.add .w64) (.var 28)
  (.imm 96) (.load 8 (.var 0) (.let2 (.add .w64) (.var 30) (.imm 360) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 32) (.imm 800) (.load 8 (.var 0) (.let1 .id (.var 33) (.let2 (.add .w64) (.var
  20) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.let2 .xor (.var 36)
  (.imm 1) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 24) (.var 0) (.let1 (.neg .w32) (.imm 1)
  (.let1 (.trunc .w8) (.var 0) (.store 1 (.var 0) (.var 2) (.group [(.group [(.let1 .id (.var 38)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0) (.store 4 (.var 42)
  (.var 0) (.group [(.let1 .id (.var 41) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 15) (.var 0) (.let2 (.add .w64) (.var 48) (.imm 144) (.load 8 (.var 0) (.let1 (.trunc
  .w32) (.var 0) (.store 4 (.var 0) (.var 3) (.let2 (.add .w64) (.var 51) (.imm 144) (.load 8
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0) (.store 4
  (.var 54) (.var 0) (.let2 (.add .w64) (.var 55) (.imm 144) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 0) (.imm 1) (.let2 (.add .w64) (.var 58) (.imm 144) (.store 8 (.var 1) (.var 0) (.ret
  []))))))))))))))))))] (.let2 (.cmp .eq .w32) (.var 42) (.imm 0) (.jnz (.var 0) (.let1 .id (.var
  42) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0) (.store 4 (.imm
  4294967295) (.var 0) (.call 65 [(.var 49), (.var 45), (.imm 0)] (.let2 (.add .w64) (.var 49)
  (.imm 512) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 52)
  (.imm 512) (.store 8 (.var 1) (.var 0) (.jump 0 []))))))))))) (.let1 .id (.var 42) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0) (.store 4 (.var 47) (.var 0)
  (.jump 0 []))))))))))))] (.let2 (.add .w64) (.var 42) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp
  .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 .id (.var 41) (.let2 (.add .w64) (.var 22)
  (.var 0) (.group [(.let1 (.trunc .w8) (.var 0) (.store 1 (.var 0) (.var 2) (.jump 1 [])))]
  (.let2 .and (.var 46) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1
  (.neg .w32) (.imm 1) (.let1 (.trunc .w8) (.var 0) (.let1 (.sext .w8 .w32) (.var 0) (.jump 0
  [(.var 0)])))) (.let1 (.trunc .w8) (.imm 1) (.let1 (.sext .w8 .w32) (.var 0) (.jump 0 [(.var
  0)]))))))))) (.jump 0 []))))))] (.let1 .id (.var 38) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 10) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne
  .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 48) (.imm 792) (.load 8 (.var 0)
  (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 51) (.imm 792)
  (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 54) (.imm 792)
  (.store 8 (.var 1) (.var 0) (.jump 0 [])))))) (.jump 0 []))))) (.jump 0
  [])))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem ok_66 : UTblOkAt cecRawMod cecSigs 0 66 (.leaf uf_66) :=
  utbl_leaf_of_kissat_src (localIdx := 1) Kissat.NvCdcl.mem_of_Backtrack rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_assign` (id 67, `Kissat.Src.Backtrack[2]`). -/
@[expose] def uf_67 : UFlat :=
  (.let2 (.add .w64) (.var 2) (.imm 160) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0) (.call 66
  [(.var 5), (.var 4), (.var 3), (.var 0)] (.ret [])))))

theorem ok_67 : UTblOkAt cecRawMod cecSigs 0 67 (.leaf uf_67) :=
  utbl_leaf_of_kissat_src (localIdx := 2) Kissat.NvCdcl.mem_of_Backtrack rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_update_target_and_best_phases` (id 68, `Kissat.Src.Backtrack[3]`). -/
@[expose] def uf_68 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 3) (.imm 552) (.load 8 (.var 0) (.let2
  (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 6) (.imm 64)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 392) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 10) (.imm 400) (.load 8 (.var 0) (.let2 (.add .w64) (.var 12) (.imm 776) (.load 8 (.var 0)
  (.group [(.group [(.group [(.ret [])] (.let2 (.add .w64) (.var 15) (.imm 656) (.load 8 (.var 0)
  (.let2 (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 18) (.imm 656)
  (.store 8 (.var 4) (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 6) (.jnz (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 2) (.var 0) (.let2 (.add .w64) (.var
  15) (.var 0) (.load 1 (.var 0) (.group [(.let2 (.add .w64) (.var 5) (.imm 1) (.jump 1 [(.var
  0)]))] (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32)
  (.var 1) (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 17)
  (.var 9) (.store 1 (.var 5) (.var 0) (.jump 0 []))) (.jump 0 []))))))))))) (.jump 1 [])))]
  (.jump 0 [(.imm 0)])))) (.jump 0 []))))))] (.let2 (.add .w64) (.var 15) (.imm 648) (.load 8
  (.var 0) (.let2 (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 18)
  (.imm 648) (.store 8 (.var 4) (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 6) (.jnz
  (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 2) (.var 0) (.let2 (.add
  .w64) (.var 15) (.var 0) (.load 1 (.var 0) (.group [(.let2 (.add .w64) (.var 5) (.imm 1) (.jump
  1 [(.var 0)]))] (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8
  .w32) (.var 1) (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var
  19) (.var 9) (.store 1 (.var 5) (.var 0) (.jump 0 []))) (.jump 0 []))))))))))) (.jump 1 [])))]
  (.jump 0 [(.imm 0)])))) (.jump 0 []))))))] (.let2 (.add .w64) (.var 14) (.imm 792) (.load 8
  (.var 0) (.let2 (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 17)
  (.imm 792) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 5) (.var 0) (.jump 0 [(.var 0)])))) (.jump
  0 [(.imm 0)]))))))))))))))))))))))

theorem ok_68 : UTblOkAt cecRawMod cecSigs 0 68 (.leaf uf_68) :=
  utbl_leaf_of_kissat_src (localIdx := 3) Kissat.NvCdcl.mem_of_Backtrack rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_backtrack_without_updating_phases` (id 69, `Kissat.Src.Backtrack[4]`). -/
@[expose] def uf_69 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 0) (.var
  2) (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 4) (.imm 832) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 6) (.imm 144) (.load 8 (.var 0) (.let2 (.add .w64) (.var 7) (.imm 1) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 4) (.var 0) (.load 4 (.var 0) (.let1 .id (.var
  0) (.group [(.group [(.let2 (.add .w64) (.var 17) (.imm 792) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 0) (.var 2) (.let2 (.add .w64) (.var 20) (.imm 792) (.store 8 (.var 1) (.var 0) (.let2
  (.add .w64) (.var 21) (.imm 144) (.store 8 (.var 7) (.var 0) (.group [(.group [(.let2 (.add .w64)
  (.var 22) (.imm 160) (.store 8 (.var 22) (.var 0) (.ret [])))] (.let2 (.add .w64) (.var 22) (.imm
  152) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.var 9) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 25) (.imm 152) (.store 8 (.var 11) (.var 0) (.jump 0 []))) (.jump 0 []))))))] (.let2
  (.add .w64) (.var 22) (.imm 152) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.var 10)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 25) (.imm 152) (.store 8 (.var 12) (.var 0) (.jump 0
  []))) (.jump 0 [])))))))))))))] (.let2 (.add .w64) (.var 14) (.imm 552) (.load 8 (.var 0) (.let2
  (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 17) (.imm 64) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 19) (.imm 80) (.load 8 (.var 0) (.let2 (.add .w64) (.var 21)
  (.imm 88) (.load 8 (.var 0) (.let2 (.add .w64) (.var 23) (.imm 96) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 25) (.imm 360) (.load 8 (.var 0) (.let2 (.add .w64) (.var 27) (.imm 800) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 29) (.imm 776) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult
  .w64) (.var 1) (.var 26) (.jnz (.var 0) (.let2 (.mul .w64) (.var 2) (.imm 4) (.let2 (.add .w64)
  (.var 11) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.group [(.let2 (.add
  .w64) (.var 8) (.imm 1) (.jump 1 [(.var 2), (.var 0), (.var 1)]))] (.group [(.group [(.jump 2
  [(.var 8), (.var 0)])] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 9) (.jnz (.var
  0) (.let1 .id (.var 3) (.let2 (.add .w64) (.var 23) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.store
  1 (.var 0) (.var 1) (.let2 .xor (.var 6) (.imm 1) (.let1 .id (.var 0) (.let2 (.add .w64) (.var
  27) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.let1 .id (.var 9) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 29) (.var 0) (.store 4 (.imm 0) (.var 0)
  (.let1 .id (.var 12) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0)
  (.store 4 (.imm 4294967295) (.var 0) (.group [(.call 63 [(.var 55), (.var 16)] (.jump 1 [(.var
  0)]))] (.let1 .id (.var 15) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 27)
  (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 26) (.imm 1) (.jump 0 [(.var 0)])) (.jump 0 [(.var
  26)])))))))))))))))))))))))))) (.jump 0 [(.var 7)])))))] (.let1 .id (.var 0) (.let2 (.cmp .ult
  .w64) (.var 0) (.var 9) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 22) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.cmp .ule
  .w64) (.var 0) (.var 45) (.jnz (.var 0) (.let2 (.mul .w64) (.var 15) (.imm 4) (.let2 (.add .w64)
  (.var 23) (.var 0) (.store 4 (.var 11) (.var 0) (.let1 .id (.var 10) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0) (.let1 (.trunc .w32) (.var 20) (.store 4 (.var 0)
  (.var 1) (.let2 (.add .w64) (.var 21) (.imm 1) (.jump 1 [(.var 0), (.var 20)])))))))))) (.jump 0
  [])))))))) (.jump 0 [])))))))))) (.jump 1 [(.var 3), (.var 2), (.var 1)])))] (.jump 0 [(.var 17),
  (.var 17), (.imm 0)])))))))))))))))) (.let2 (.add .w64) (.var 17) (.imm 64) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 19) (.imm 80) (.load 8 (.var 0) (.let2 (.add .w64) (.var 21) (.imm 88)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 23) (.imm 96) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 25) (.imm 360) (.load 8 (.var 0) (.let2 (.add .w64) (.var 27) (.imm 384) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 29) (.imm 800) (.load 8 (.var 0) (.let2 (.add .w64) (.var 31) (.imm 776)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 33) (.imm 632) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 35) (.imm 624) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 3) (.var 34) (.jnz
  (.var 0) (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0) (.load 4
  (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.group [(.let2 (.add .w64) (.var 12) (.imm 1)
  (.jump 1 [(.var 4), (.var 0), (.var 3), (.var 2), (.var 1)]))] (.group [(.group [(.jump 2 [(.var
  12), (.var 2), (.var 1), (.var 0)])] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var
  15) (.jnz (.var 0) (.let1 .id (.var 3) (.let2 (.add .w64) (.var 31) (.var 0) (.let1 (.trunc .w8)
  (.imm 0) (.store 1 (.var 0) (.var 1) (.let2 .xor (.var 6) (.imm 1) (.let1 .id (.var 0) (.let2
  (.add .w64) (.var 35) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.let1
  .id (.var 9) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 37) (.var 0) (.store 4
  (.imm 0) (.var 0) (.let1 .id (.var 12) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 38) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.group [(.let1 .id (.var 16) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 36) (.var 0) (.load 4 (.var 0) (.let1 .id
  (.var 0) (.group [(.jump 2 [(.var 7), (.var 1), (.var 0)])] (.let2 (.cmp .ugt .w64) (.var 0)
  (.var 27) (.jnz (.var 0) (.let1 .id (.var 22) (.jump 0 [(.var 2), (.var 0)])) (.jump 0 [(.var
  28), (.var 27)])))))))))] (.let1 .id (.var 15) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 33) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 28) (.imm 1) (.jump 0 [(.var 0)]))
  (.jump 0 [(.var 28)])))))))))))))))))))))))))) (.jump 0 [(.var 9), (.var 8), (.var 7)])))))]
  (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 15) (.jnz (.var 0) (.let1 .id (.var 2)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let2 (.cmp .ule .w64) (.var 0) (.var 53) (.jnz (.var 0) (.let2 (.mul .w64)
  (.var 17) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.store 4 (.var 11) (.var 0) (.let1 .id
  (.var 10) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.let1
  (.trunc .w32) (.var 22) (.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 23) (.imm 1) (.jump
  1 [(.var 0), (.var 22), (.var 21), (.var 20)])))))))))) (.jump 0 [])))))))) (.jump 0 []))))))))))
  (.let2 (.add .w64) (.var 43) (.imm 624) (.store 8 (.var 2) (.var 0) (.let2 (.add .w64) (.var 44)
  (.imm 632) (.store 8 (.var 4) (.var 0) (.jump 1 [(.var 7), (.var 6), (.var 5)])))))))] (.jump 0
  [(.var 23), (.var 23), (.imm 0), (.var 2), (.var 0)])))))))))))))))))))))))))))] (.let2 (.cmp
  .ugt .w64) (.var 0) (.var 5) (.jnz (.var 0) (.jump 0 [(.var 6)]) (.jump 0 [(.var
  1)])))))))))))))))))

theorem ok_69 : UTblOkAt cecRawMod cecSigs 0 69 (.leaf uf_69) :=
  utbl_leaf_of_kissat_src (localIdx := 4) Kissat.NvCdcl.mem_of_Backtrack rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_backtrack` (id 70, `Kissat.Src.Backtrack[5]`). -/
@[expose] def uf_70 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 0) (.var
  2) (.jnz (.var 0) (.ret []) (.call 68 [(.var 4)] (.let2 (.add .w64) (.var 4) (.imm 520) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 6) (.imm 520) (.store 8 (.imm 1) (.var 0) (.call 69 [(.var 7),
  (.var 6)] (.let2 (.add .w64) (.var 7) (.imm 520) (.store 8 (.var 2) (.var 0) (.ret
  [])))))))))))))

theorem ok_70 : UTblOkAt cecRawMod cecSigs 0 70 (.leaf uf_70) :=
  utbl_leaf_of_kissat_src (localIdx := 5) Kissat.NvCdcl.mem_of_Backtrack rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_new_clause` (id 72, `Kissat.Src.Clause[0]`). -/
@[expose] def uf_72 : UFlat :=
  (.let2 (.add .w64) (.var 3) (.imm 136) (.load 8 (.var 0) (.let2 (.cmp .eq .w32) (.var 4) (.imm
  2) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 3) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 2147483647) (.let2
  .or (.var 0) (.imm 2147483648) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm
  2147483647) (.let2 .or (.var 0) (.imm 2147483648) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.load 4 (.var 0) (.call 50 [(.var
  22), (.var 0), (.var 10), (.imm 0), (.imm 1)] (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0) (.load 4 (.var 0)
  (.call 50 [(.var 27), (.var 0), (.var 9), (.imm 0), (.imm 1)] (.jnz (.var 0) (.let1 (.sext .w32
  .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 25) (.var 0) (.load
  4 (.var 0) (.call 39 [(.var 32), (.var 0)] (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 29) (.var 0) (.load 4 (.var 0) (.call 39 [(.var 36),
  (.var 0)] (.let2 (.add .w64) (.var 36) (.imm 504) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0)
  (.imm 1) (.let2 (.add .w64) (.var 39) (.imm 504) (.store 8 (.var 1) (.var 0) (.ret [(.imm
  4294967294)])))))))))))))))) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 25) (.var 0) (.load 4 (.var 0) (.call 51 [(.var 32), (.var 0), (.imm
  1)] (.ret [(.imm 4294967295)])))))))))))) (.ret [(.imm 4294967295)]))))))))))))))))))) (.let2
  (.cmp .ult .w32) (.var 5) (.imm 3) (.jnz (.var 0) (.ret [(.imm 4294967295)]) (.call 43 [(.var
  7), (.var 6), (.var 5), (.var 4)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 4294967295) (.jnz (.var
  0) (.ret [(.imm 4294967295)]) (.let2 (.add .w64) (.var 9) (.imm 112) (.load 8 (.var 0) (.group
  [(.let2 (.cmp .ult .w32) (.var 0) (.var 11) (.jnz (.var 0) (.let2 (.add .w64) (.var 5) (.imm 3)
  (.let1 .id (.var 2) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 6) (.var 0) (.let1 .id (.var 6) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 15) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 4) (.let2 (.add
  .w32) (.var 10) (.imm 1) (.jump 0 [(.var 0)])))))))))))) (.let1 (.sext .w32 .w64) (.imm 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 10) (.var 0) (.load 4 (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  14) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 2147483647) (.let1 (.trunc .w32) (.var
  14) (.call 50 [(.var 23), (.var 6), (.var 1), (.var 0), (.imm 2)] (.jnz (.var 0) (.let1 (.sext
  .w32 .w64) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0)
  (.load 4 (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 25) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 2147483647) (.let1
  (.trunc .w32) (.var 25) (.call 50 [(.var 34), (.var 6), (.var 1), (.var 0), (.imm 2)] (.jnz
  (.var 0) (.group [(.ret [(.var 27)])] (.jnz (.var 32) (.let2 (.add .w64) (.var 35) (.imm 496)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 38) (.imm 496)
  (.store 8 (.var 1) (.var 0) (.group [(.jump 1 [])] (.let2 (.add .w64) (.var 39) (.imm 480)
  (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 42) (.imm 480) (.store 8 (.var 35) (.var 0) (.jump 0 []))) (.jump 0 [])))))))))))
  (.let2 (.add .w64) (.var 35) (.imm 488) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1)
  (.let2 (.add .w64) (.var 38) (.imm 488) (.store 8 (.var 1) (.var 0) (.group [(.let2 (.cmp .ult
  .w32) (.var 0) (.var 39) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 38) (.var 0) (.load 4 (.var 0) (.call 39 [(.var 45), (.var 0)] (.let2
  (.add .w32) (.var 5) (.imm 1) (.jump 0 [(.var 0)]))))))) (.jump 1 [])))] (.jump 0 [(.imm
  0)]))))))))) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 32) (.var 0) (.load 4 (.var 0) (.call 51 [(.var 39), (.var 0), (.imm 2)] (.let2
  (.add .w64) (.var 39) (.imm 48) (.store 8 (.var 32) (.var 0) (.ret [(.imm
  4294967295)])))))))))))))))))))) (.let2 (.add .w64) (.var 24) (.imm 48) (.store 8 (.var 17)
  (.var 0) (.ret [(.imm 4294967295)])))))))))))))))))] (.jump 0 [(.imm 0)])))))))))))))

theorem ok_72 : UTblOkAt cecRawMod cecSigs 0 72 (.leaf uf_72) :=
  utbl_leaf_of_kissat_src (localIdx := 0) Kissat.NvCdcl.mem_of_Clause rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_tiers_init` (id 77, `Kissat.Src.Tiers[0]`). -/
@[expose] def uf_77 : UFlat :=
  (.let2 (.sub .w64) (.var 0) (.imm 2304) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.imm 288)
  (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 8) (.let2 (.add .w64) (.var 3) (.var 0) (.store
  8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0)]))))) (.let2 (.add
  .w64) (.var 3) (.imm 560) (.load 8 (.var 0) (.let2 .and (.var 0) (.imm 127) (.let2 (.mul .w64)
  (.imm 1) (.imm 8) (.let2 (.add .w64) (.var 6) (.var 0) (.let1 (.sext .w32 .w64) (.imm 63) (.let2
  (.shl .w64) (.imm 1) (.var 0) (.let1 (.sext .w32 .w64) (.imm 56) (.let2 (.shl .w64) (.var 5)
  (.var 0) (.let2 .or (.var 2) (.var 0) (.store 8 (.var 0) (.var 5) (.let2 (.mul .w64) (.imm 6)
  (.imm 8) (.let2 (.add .w64) (.var 13) (.var 0) (.store 8 (.imm 4607182418800017408) (.var 0)
  (.let2 (.add .w64) (.imm 6) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64)
  (.var 16) (.var 0) (.store 8 (.imm 4607182418800017408) (.var 0) (.let2 (.mul .w64) (.imm 8)
  (.imm 8) (.let2 (.add .w64) (.var 18) (.var 0) (.store 8 (.imm 2) (.var 0) (.let2 (.add .w64)
  (.imm 8) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 21) (.var 0)
  (.store 8 (.imm 2) (.var 0) (.let2 (.mul .w64) (.imm 10) (.imm 8) (.let2 (.add .w64) (.var 23)
  (.var 0) (.store 8 (.imm 6) (.var 0) (.let2 (.add .w64) (.imm 10) (.imm 1) (.let2 (.mul .w64)
  (.var 0) (.imm 8) (.let2 (.add .w64) (.var 26) (.var 0) (.store 8 (.imm 6) (.var 0) (.let2 (.mul
  .w64) (.imm 13) (.imm 8) (.let2 (.add .w64) (.var 28) (.var 0) (.store 8 (.imm 2) (.var 0)
  (.let2 (.mul .w64) (.imm 24) (.imm 8) (.let2 (.add .w64) (.var 30) (.var 0) (.store 8 (.imm 0)
  (.var 0) (.let2 (.add .w64) (.imm 24) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add
  .w64) (.var 33) (.var 0) (.store 8 (.imm 0) (.var 0) (.let2 (.mul .w64) (.imm 0) (.imm 8) (.let2
  (.add .w64) (.var 35) (.var 0) (.store 8 (.imm 5563713847938078769) (.var 0) (.ret
  []))))))))))))))))))))))))))))))))))))))))))))))))] (.jump 0 [(.imm 0)])))

theorem ok_77 : UTblOkAt cecRawMod cecSigs 0 77 (.leaf uf_77) :=
  utbl_leaf_of_kissat_src (localIdx := 0) Kissat.NvCdcl.mem_of_Tiers rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_tiers_ensure_init` (id 78, `Kissat.Src.Tiers[1]`). -/
@[expose] def uf_78 : UFlat :=
  (.let2 (.sub .w64) (.var 0) (.imm 2304) (.group [(.ret [])] (.let2 (.mul .w64) (.imm 0) (.imm 8)
  (.let2 (.add .w64) (.var 1) (.var 0) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm
  5563713847938078769) (.jnz (.var 0) (.call 77 [(.var 5)] (.jump 0 [])) (.jump 0 []))))))))

theorem ok_78 : UTblOkAt cecRawMod cecSigs 0 78 (.leaf uf_78) :=
  utbl_leaf_of_kissat_src (localIdx := 1) Kissat.NvCdcl.mem_of_Tiers rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_add_ticks` (id 79, `Kissat.Src.Tiers[2]`). -/
@[expose] def uf_79 : UFlat :=
  (.call 78 [(.var 1)] (.let2 (.sub .w64) (.var 1) (.imm 2304) (.let2 (.add .w64) (.var 2) (.imm
  520) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add
  .w64) (.imm 24) (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 5) (.var
  0) (.let2 (.add .w64) (.imm 24) (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64)
  (.var 8) (.var 0) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.var 11) (.store 8 (.var 0)
  (.var 5) (.ret [])))))))))) (.let2 (.add .w64) (.var 5) (.imm 600) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 0) (.var 6) (.let2 (.add .w64) (.var 8) (.imm 600) (.store 8 (.var 1) (.var 0)
  (.group [(.let2 (.add .w64) (.imm 24) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add
  .w64) (.var 10) (.var 0) (.let2 (.add .w64) (.imm 24) (.var 3) (.let2 (.mul .w64) (.var 0) (.imm
  8) (.let2 (.add .w64) (.var 13) (.var 0) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.var 16)
  (.store 8 (.var 0) (.var 5) (.ret []))))))))))] (.let2 (.add .w64) (.var 9) (.imm 552) (.load 8
  (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 7)]) (.jump 0
  [(.imm 6)])))))))))))))))))

theorem ok_79 : UTblOkAt cecRawMod cecSigs 0 79 (.leaf uf_79) :=
  utbl_leaf_of_kissat_src (localIdx := 2) Kissat.NvCdcl.mem_of_Tiers rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_bump_analyzed` (id 103, `Kissat.Src.Bump[8]`). -/
@[expose] def uf_103 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 4) (.imm 848) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 6) (.imm 80) (.load 8 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 88) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 10) (.imm 136) (.load 8 (.var 0) (.let2 (.add .w64) (.var 12)
  (.imm 112) (.load 8 (.var 0) (.let2 (.add .w64) (.var 14) (.imm 800) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 16) (.imm 72) (.load 8 (.var 0) (.let2 (.add .w64) (.var 18) (.imm 776) (.load
  8 (.var 0) (.let2 (.add .w64) (.var 20) (.imm 272) (.load 8 (.var 0) (.group [(.let2 (.add .w64)
  (.var 22) (.imm 272) (.load 8 (.var 0) (.group [(.ret [])] (.let2 (.add .w64) (.var 24) (.imm
  552) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.group
  [(.let2 (.cmp .ult .w64) (.var 0) (.var 4) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4)
  (.let2 (.add .w64) (.var 24) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.add .w64) (.var 4)
  (.imm 1) (.jump 1 [(.var 0)]))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 13)
  (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  20) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0)
  (.imm 0) (.jnz (.var 0) (.call 100 [(.var 40), (.var 8)] (.jump 0 [])) (.jump 0 []))))))))
  (.jump 0 [])))))))) (.jump 2 [])))] (.jump 0 [(.imm 0)]))] (.let2 (.cmp .ule .w64) (.var 3)
  (.var 7) (.jnz (.var 0) (.call 102 [(.var 28), (.var 4)] (.jump 0 [])) (.jump 0 [])))) (.group
  [(.let2 (.cmp .ult .w64) (.var 0) (.var 4) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4)
  (.let2 (.add .w64) (.var 24) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.add .w64) (.var 4)
  (.imm 1) (.jump 1 [(.var 0)]))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 13)
  (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  20) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0)
  (.imm 0) (.jnz (.var 0) (.call 97 [(.var 40), (.var 8)] (.jump 0 [])) (.jump 0 [])))))))) (.jump
  0 [])))))))) (.call 98 [(.var 29)] (.jump 1 []))))] (.jump 0 [(.imm 0)])))))))))] (.jnz (.var
  21) (.call 87 [(.var 22), (.imm 0)] (.jnz (.var 0) (.jump 0 []) (.call 94 [(.var 23)] (.jnz
  (.var 0) (.let2 (.mul .w64) (.var 2) (.imm 10) (.let2 (.add .w64) (.var 25) (.imm 192) (.load 8
  (.var 0) (.group [(.group [(.group [(.group [(.jump 4 [])] (.let2 (.add .w64) (.var 29) (.imm
  272) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.var 6) (.jnz (.var 0) (.group [(.let2
  (.add .w64) (.var 32) (.imm 272) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.var 12)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 35) (.imm 272) (.load 8 (.var 0) (.let2 (.sub .w64)
  (.var 0) (.imm 1) (.let2 (.add .w64) (.var 38) (.imm 272) (.store 8 (.var 1) (.var 0) (.let2
  (.add .w64) (.var 39) (.imm 272) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 36) (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [])] (.let1 .id (.var 0)
  (.let2 (.cmp .ult .w64) (.var 0) (.var 25) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.add .w64)
  (.var 29) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.jump 0 [])))))
  (.jump 0 []))))))))))))))) (.call 88 [(.var 35), (.imm 0)] (.jump 1 []))))))] (.jump 0 []))
  (.call 89 [(.var 32), (.imm 0)] (.jump 0 [])))))))] (.let2 (.cmp .ult .w64) (.var 0) (.var 1)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 30) (.imm 272) (.load 8 (.var 0) (.let2 (.cmp .ule .w64)
  (.var 0) (.var 7) (.jnz (.var 0) (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var
  22) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.group [(.group [(.let2
  (.add .w64) (.var 9) (.imm 1) (.jump 3 [(.var 0)]))] (.group [(.group [(.jump 2 [])] (.let2
  (.cmp .ne .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.add .w64)
  (.var 0) (.imm 3) (.let2 (.add .w64) (.var 41) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .ule
  .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let1 .id (.var 6) (.let2 (.add .w64) (.var 0) (.imm 2)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 33) (.var 0) (.load 4 (.var 0)
  (.group [(.jump 1 [])] (.let2 (.cmp .uge .w32) (.var 0) (.imm 3) (.jnz (.var 0) (.let1 .id (.var
  12) (.let2 (.add .w64) (.var 0) (.imm 3) (.let1 .id (.var 3) (.let2 (.add .w64) (.var 1) (.var
  0) (.let2 (.add .w64) (.var 54) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 2)
  (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 57) (.imm 600) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 60) (.imm 600) (.store 8 (.var 1) (.var 0)
  (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 13) (.jnz (.var 0) (.let2 (.add .w64) (.var 63)
  (.imm 272) (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 0) (.var 40) (.jnz (.var 0) (.let1
  .id (.var 28) (.let2 (.add .w64) (.var 0) (.imm 3) (.let1 .id (.var 6) (.let2 (.add .w64) (.var
  1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 57) (.var 0) (.load 4
  (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.group [(.let2 (.add .w32) (.var 12) (.imm 1)
  (.jump 1 [(.var 0)]))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 55) (.jnz
  (.var 0) (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 70)
  (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 .id
  (.var 7) (.let2 (.add .w64) (.var 64) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0)
  (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 88) (.imm 272) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var
  70) (.jnz (.var 0) (.let1 .id (.var 17) (.let2 (.add .w64) (.var 74) (.var 0) (.let1 (.trunc
  .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 94) (.imm 272) (.load 8 (.var
  0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 91) (.var 0) (.store 4 (.var
  24) (.var 0) (.let2 (.add .w64) (.var 98) (.imm 272) (.load 8 (.var 0) (.let2 (.add .w64) (.var
  0) (.imm 1) (.let2 (.add .w64) (.var 101) (.imm 272) (.store 8 (.var 1) (.var 0) (.jump 0
  []))))))))))))))) (.jump 0 []))))) (.jump 0 []))))))))) (.jump 0 []))))))) (.jump 0
  []))))))))))))) (.jump 1 []))))) (.jump 1 [])))] (.jump 0 [(.imm 0)]))))))) (.jump 0 [])))))))))
  (.jump 0 []))))))))) (.jump 0 []))))))) (.jump 0 []))))] (.let2 (.cmp .ne .w32) (.var 0) (.imm
  4294967295) (.jnz (.var 0) (.let2 .and (.var 1) (.imm 2147483648) (.let2 (.cmp .ne .w32) (.var
  0) (.imm 0) (.jnz (.var 0) (.let2 .and (.var 3) (.imm 2147483647) (.let2 (.lshr .w32) (.var 0)
  (.imm 1) (.group [(.jump 2 [])] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 24)
  (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  39) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1
  .id (.var 7) (.let2 (.add .w64) (.var 33) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm
  0) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var
  0) (.let2 (.add .w64) (.var 57) (.imm 272) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 0)
  (.var 39) (.jnz (.var 0) (.let1 .id (.var 17) (.let2 (.add .w64) (.var 43) (.var 0) (.let1
  (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 63) (.imm 272) (.load
  8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 60) (.var 0) (.store 4
  (.var 24) (.var 0) (.let2 (.add .w64) (.var 67) (.imm 272) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 0) (.imm 1) (.let2 (.add .w64) (.var 70) (.imm 272) (.store 8 (.var 1) (.var 0) (.jump 0
  []))))))))))))))) (.jump 0 []))))) (.jump 0 []))))))))) (.jump 0 []))))))) (.jump 0 [])))))))
  (.jump 0 [])))) (.jump 0 [])))))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 18)
  (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  31) (.var 0) (.load 4 (.var 0) (.jump 0 [(.var 0)]))))) (.jump 0 [(.imm 4294967295)])))))))))
  (.jump 0 []))))) (.jump 0 []))))] (.jump 0 [(.imm 0)]))] (.let2 (.cmp .ugt .w64) (.var 0) (.var
  7) (.jnz (.var 0) (.jump 0 [(.var 8)]) (.jump 0 [(.var 1)]))))))) (.jump 0 []))))) (.jump 0
  [])))))))))))))))))))))))))

theorem ok_103 : UTblOkAt cecRawMod cecSigs 0 103 (.leaf uf_103) :=
  utbl_leaf_of_kissat_src (localIdx := 8) Kissat.NvCdcl.mem_of_Bump rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_zero_tables_part1` (id 104, `Kissat.Src.Internal[0]`). -/
@[expose] def uf_104 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 768) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 4) (.imm 64) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 6) (.imm 880) (.load 8 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 808)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 10) (.imm 104) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 12) (.imm 816) (.load 8 (.var 0) (.let2 (.add .w64) (.var 14) (.imm 864) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 16) (.imm 872) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var
  0) (.var 15) (.jnz (.var 0) (.let2 (.add .w64) (.var 14) (.var 1) (.let1 (.trunc .w8) (.imm 0)
  (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 14) (.var 3) (.let1 (.trunc .w8) (.imm 0)
  (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 14) (.var 5) (.let1 (.trunc .w8) (.imm 0)
  (.store 1 (.var 0) (.var 1) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 8) (.var
  0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0) (.store 4 (.imm 0)
  (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 12) (.var 0) (.let2 (.add
  .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 22) (.var
  0) (.store 4 (.imm 0) (.var 0) (.let2 (.mul .w64) (.var 16) (.imm 4) (.let2 (.add .w64) (.var
  22) (.var 0) (.let1 (.trunc .w32) (.var 18) (.store 4 (.var 0) (.var 1) (.let2 (.mul .w64) (.var
  19) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.mul
  .w64) (.var 21) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.store 4 (.imm 0) (.var 0)
  (.let2 (.add .w64) (.var 23) (.imm 1) (.jump 0 [(.var 0)])))))))))))))))))))))))))))))))) (.let2
  (.add .w64) (.var 20) (.imm 120) (.load 8 (.var 0) (.group [(.let2 (.add .w64) (.var 22) (.imm
  232) (.load 8 (.var 0) (.let2 (.add .w64) (.var 24) (.imm 264) (.load 8 (.var 0) (.let1 (.sext
  .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var
  0) (.var 1) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 7)
  (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0 [(.var
  0)]))))) (.let2 (.add .w64) (.var 30) (.imm 432) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult
  .w64) (.var 0) (.imm 64) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64)
  (.var 3) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0
  [(.var 0)]))))) (.let2 (.add .w64) (.var 34) (.imm 936) (.load 8 (.var 0) (.group [(.let2 (.cmp
  .ult .w64) (.var 0) (.imm 16) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add
  .w64) (.var 3) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 3) (.imm
  1) (.jump 0 [(.var 0)]))))) (.ret [])))] (.jump 0 [(.imm 0)]))))))] (.jump 0 [(.imm 0)]))))))]
  (.jump 0 [(.imm 0)]))))))))] (.let2 (.add .w64) (.var 22) (.imm 40) (.load 8 (.var 0) (.let2
  (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 5) (.var 0) (.store 4 (.imm 0) (.var 0) (.jump
  0 []))))) (.jump 0 []))))))))))] (.jump 0 [(.imm 0)]))))))))))))))))))))

theorem ok_104 : UTblOkAt cecRawMod cecSigs 0 104 (.leaf uf_104) :=
  utbl_leaf_of_kissat_src (localIdx := 0) Kissat.NvCdcl.mem_of_Internal rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_zero_tables_part2` (id 105, `Kissat.Src.Internal[1]`). -/
@[expose] def uf_105 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 768) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 72)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 4) (.imm 224) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 6) (.imm 392) (.load 8 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 400) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 10) (.imm 888) (.load 8 (.var 0) (.let2 (.add .w64) (.var 12) (.imm
  800) (.load 8 (.var 0) (.let2 (.add .w64) (.var 14) (.imm 80) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 16) (.imm 88) (.load 8 (.var 0) (.let2 (.add .w64) (.var 18) (.imm 200) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 20) (.imm 208) (.load 8 (.var 0) (.let2 (.add .w64) (.var 22)
  (.imm 368) (.load 8 (.var 0) (.let2 (.add .w64) (.var 24) (.imm 376) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 26) (.imm 384) (.load 8 (.var 0) (.let2 (.add .w64) (.var 28) (.imm 832)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 30) (.imm 840) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 32) (.imm 216) (.load 8 (.var 0) (.let2 (.add .w64) (.var 34) (.imm 824) (.load 8 (.var 0)
  (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 35) (.jnz (.var 0) (.let2 (.add .w64) (.var 34)
  (.var 1) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 34)
  (.var 3) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 34)
  (.var 5) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 34)
  (.var 7) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 34)
  (.var 9) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.let2 (.mul .w64) (.var 11)
  (.imm 4) (.let2 (.add .w64) (.var 33) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.mul .w64)
  (.var 13) (.imm 4) (.let2 (.add .w64) (.var 33) (.var 0) (.store 4 (.imm 4294967295) (.var 0)
  (.let2 (.mul .w64) (.var 15) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.store 4 (.imm 0)
  (.var 0) (.let2 (.mul .w64) (.var 17) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.store 4
  (.imm 4294967295) (.var 0) (.let2 (.mul .w64) (.var 19) (.imm 8) (.let2 (.add .w64) (.var 23)
  (.var 0) (.store 8 (.imm 0) (.var 0) (.let2 (.mul .w64) (.var 21) (.imm 8) (.let2 (.add .w64)
  (.var 23) (.var 0) (.store 8 (.imm 0) (.var 0) (.let2 (.mul .w64) (.var 23) (.imm 4) (.let2
  (.add .w64) (.var 47) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.mul .w64) (.var 25) (.imm 4)
  (.let2 (.add .w64) (.var 43) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.mul .w64) (.var 27)
  (.imm 4) (.let2 (.add .w64) (.var 43) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.mul
  .w64) (.var 29) (.imm 4) (.let2 (.add .w64) (.var 43) (.var 0) (.store 4 (.imm 4294967295) (.var
  0) (.let2 (.mul .w64) (.var 31) (.imm 4) (.let2 (.add .w64) (.var 43) (.var 0) (.store 4 (.imm
  4294967295) (.var 0) (.let2 (.mul .w64) (.var 33) (.imm 4) (.let2 (.add .w64) (.var 43) (.var 0)
  (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 35) (.imm 1) (.jump 0 [(.var
  0)]))))))))))))))))))))))))))))))))))))))))))))))))))))) (.let2 (.mul .w64) (.var 36) (.imm 4)
  (.let2 (.add .w64) (.var 9) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.mul .w64) (.var 38)
  (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.ret
  [])))))))))] (.jump 0 [(.imm 0)]))))))))))))))))))))))))))))))))))))))

theorem ok_105 : UTblOkAt cecRawMod cecSigs 0 105 (.leaf uf_105) :=
  utbl_leaf_of_kissat_src (localIdx := 1) Kissat.NvCdcl.mem_of_Internal rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_fixed_bytes` (id 106, `Kissat.Src.Internal[2]`). -/
@[expose] def uf_106 : UFlat :=
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var
  0) (.imm 7) (.let1 (.not .w64) (.imm 7) (.let2 .and (.var 1) (.var 0) (.let2 (.add .w64) (.var
  5) (.imm 7) (.let1 (.not .w64) (.imm 7) (.let2 .and (.var 1) (.var 0) (.let2 (.add .w64) (.var
  8) (.imm 1) (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add
  .w64) (.var 0) (.imm 7) (.let1 (.not .w64) (.imm 7) (.let2 .and (.var 1) (.var 0) (.group
  [(.let2 (.add .w64) (.imm 1152) (.imm 320) (.let2 (.mul .w64) (.var 11) (.imm 3) (.let2 (.add
  .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 10) (.imm 5) (.let2 (.add .w64) (.var 1) (.var
  0) (.let2 (.mul .w64) (.var 6) (.imm 16) (.let2 (.add .w64) (.var 1) (.var 0) (.let1 (.sext .w32
  .w64) (.imm 3) (.let2 (.shl .w64) (.var 21) (.var 0) (.let2 (.add .w64) (.var 2) (.var 0) (.let1
  (.sext .w32 .w64) (.imm 6) (.let2 (.shl .w64) (.var 26) (.var 0) (.let2 (.add .w64) (.var 2)
  (.var 0) (.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.shl .w64) (.var 14) (.var 0) (.let2 (.add
  .w64) (.var 2) (.var 0) (.ret [(.var 0)])))))))))))))))))] (.let2 (.add .w64) (.var 14) (.imm 1)
  (.let2 (.cmp .ult .w64) (.var 0) (.imm 1000) (.jnz (.var 0) (.let2 (.add .w64) (.var 16) (.imm
  1) (.jump 0 [(.var 0)])) (.jump 0 [(.imm 1000)])))))))))))))))))))

theorem ok_106 : UTblOkAt cecRawMod cecSigs 0 106 (.leaf uf_106) :=
  utbl_leaf_of_kissat_src (localIdx := 2) Kissat.NvCdcl.mem_of_Internal rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_init_ptrs` (id 107, `Kissat.Src.Internal[3]`). -/
@[expose] def uf_107 : UFlat :=
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var
  0) (.imm 7) (.let1 (.not .w64) (.imm 7) (.let2 .and (.var 1) (.var 0) (.let2 (.add .w64) (.var
  5) (.imm 7) (.let1 (.not .w64) (.imm 7) (.let2 .and (.var 1) (.var 0) (.let2 (.add .w64) (.var
  8) (.imm 1) (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add
  .w64) (.var 0) (.imm 7) (.let1 (.not .w64) (.imm 7) (.let2 .and (.var 1) (.var 0) (.let1 (.sext
  .w32 .w64) (.imm 3) (.let2 (.shl .w64) (.var 15) (.var 0) (.group [(.let2 (.add .w64) (.var 18)
  (.imm 1152) (.let2 (.add .w64) (.var 20) (.imm 64) (.store 8 (.var 1) (.var 0) (.let2 (.add
  .w64) (.var 1) (.var 14) (.let2 (.add .w64) (.var 22) (.imm 880) (.store 8 (.var 1) (.var 0)
  (.let2 (.add .w64) (.var 1) (.var 16) (.let2 (.add .w64) (.var 24) (.imm 808) (.store 8 (.var 1)
  (.var 0) (.let2 (.add .w64) (.var 1) (.var 18) (.let2 (.add .w64) (.var 26) (.imm 72) (.store 8
  (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 17) (.let2 (.add .w64) (.var 28) (.imm 224)
  (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 19) (.let2 (.add .w64) (.var 30)
  (.imm 392) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 21) (.let2 (.add .w64)
  (.var 32) (.imm 400) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 23) (.let2
  (.add .w64) (.var 34) (.imm 888) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var
  25) (.let2 (.add .w64) (.var 36) (.imm 800) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var
  1) (.var 21) (.let2 (.add .w64) (.var 38) (.imm 80) (.store 8 (.var 1) (.var 0) (.let2 (.add
  .w64) (.var 1) (.var 23) (.let2 (.add .w64) (.var 40) (.imm 88) (.store 8 (.var 1) (.var 0)
  (.let2 (.add .w64) (.var 1) (.var 25) (.let2 (.add .w64) (.var 42) (.imm 96) (.store 8 (.var 1)
  (.var 0) (.let2 (.add .w64) (.var 1) (.var 27) (.let2 (.add .w64) (.var 44) (.imm 360) (.store 8
  (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 29) (.let2 (.add .w64) (.var 46) (.imm 136)
  (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 31) (.let2 (.add .w64) (.var 48)
  (.imm 200) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 33) (.let2 (.add .w64)
  (.var 50) (.imm 208) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 35) (.let2
  (.add .w64) (.var 52) (.imm 240) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var
  37) (.let2 (.add .w64) (.var 54) (.imm 416) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var
  1) (.var 39) (.let2 (.add .w64) (.var 56) (.imm 368) (.store 8 (.var 1) (.var 0) (.let2 (.add
  .w64) (.var 1) (.var 41) (.let2 (.add .w64) (.var 58) (.imm 376) (.store 8 (.var 1) (.var 0)
  (.let2 (.add .w64) (.var 1) (.var 43) (.let2 (.add .w64) (.var 60) (.imm 384) (.store 8 (.var 1)
  (.var 0) (.let2 (.add .w64) (.var 1) (.var 45) (.let2 (.add .w64) (.var 62) (.imm 832) (.store 8
  (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 47) (.let2 (.add .w64) (.var 64) (.imm 840)
  (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 49) (.let2 (.add .w64) (.var 66)
  (.imm 104) (.store 8 (.var 1) (.var 0) (.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.shl .w64)
  (.var 64) (.var 0) (.let2 (.add .w64) (.var 3) (.var 0) (.let2 (.add .w64) (.var 70) (.imm 816)
  (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 53) (.let2 (.add .w64) (.var 72)
  (.imm 408) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 55) (.let2 (.add .w64)
  (.var 74) (.imm 848) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 57) (.let2
  (.add .w64) (.var 76) (.imm 856) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var
  59) (.let2 (.add .w64) (.var 78) (.imm 864) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var
  1) (.var 61) (.let2 (.add .w64) (.var 80) (.imm 872) (.store 8 (.var 1) (.var 0) (.let2 (.add
  .w64) (.var 1) (.var 63) (.let2 (.add .w64) (.var 82) (.imm 216) (.store 8 (.var 1) (.var 0)
  (.let2 (.add .w64) (.var 1) (.var 65) (.let2 (.add .w64) (.var 84) (.imm 824) (.store 8 (.var 1)
  (.var 0) (.let2 (.add .w64) (.var 1) (.var 67) (.let2 (.add .w64) (.var 86) (.imm 232) (.store 8
  (.var 1) (.var 0) (.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.shl .w64) (.var 69) (.var 0) (.let2
  (.add .w64) (.var 3) (.var 0) (.let2 (.add .w64) (.var 90) (.imm 432) (.store 8 (.var 1) (.var
  0) (.let2 (.add .w64) (.var 1) (.imm 256) (.let2 (.add .w64) (.var 92) (.imm 936) (.store 8
  (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.imm 64) (.let2 (.add .w64) (.var 0) (.var 78)
  (.let2 (.add .w64) (.var 95) (.imm 112) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 96)
  (.imm 264) (.store 8 (.var 78) (.var 0) (.ret
  []))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  ))))))))))))))))))))))] (.let2 (.add .w64) (.var 16) (.imm 1) (.let2 (.cmp .ult .w64) (.var 0)
  (.imm 1000) (.jnz (.var 0) (.let2 (.add .w64) (.var 18) (.imm 1) (.jump 0 [(.var 0)])) (.jump 0
  [(.imm 1000)])))))))))))))))))))))

theorem ok_107 : UTblOkAt cecRawMod cecSigs 0 107 (.leaf uf_107) :=
  utbl_leaf_of_kissat_src (localIdx := 3) Kissat.NvCdcl.mem_of_Internal rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_init_header` (id 108, `Kissat.Src.Internal[4]`). -/
@[expose] def uf_108 : UFlat :=
  (.let2 (.add .w64) (.var 3) (.imm 768) (.store 8 (.var 2) (.var 0) (.let2 (.add .w64) (.var 4)
  (.imm 776) (.store 8 (.var 4) (.var 0) (.let2 (.sub .w64) (.var 3) (.var 4) (.let2 (.add .w64)
  (.var 6) (.imm 784) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 7) (.imm 792) (.store 8
  (.imm 0) (.var 0) (.let2 (.add .w64) (.var 8) (.imm 456) (.store 8 (.imm 0) (.var 0) (.let2
  (.add .w64) (.var 9) (.imm 48) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 10) (.imm
  56) (.store 8 (.imm 1) (.var 0) (.let2 (.add .w64) (.var 11) (.imm 464) (.store 8 (.imm 0) (.var
  0) (.let2 (.add .w64) (.var 12) (.imm 472) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var
  13) (.imm 480) (.store 8 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 14) (.imm 488)
  (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 15) (.imm 496) (.store 8 (.imm 0) (.var 0)
  (.let2 (.add .w64) (.var 16) (.imm 504) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 17)
  (.imm 512) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 18) (.imm 520) (.store 8 (.imm
  0) (.var 0) (.let2 (.add .w64) (.var 19) (.imm 144) (.store 8 (.imm 0) (.var 0) (.let2 (.add
  .w64) (.var 20) (.imm 152) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 21) (.imm 160)
  (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 22) (.imm 168) (.store 8 (.var 20) (.var 0)
  (.let2 (.add .w64) (.var 23) (.imm 176) (.store 8 (.imm 4294967295) (.var 0) (.let2 (.add .w64)
  (.var 24) (.imm 528) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 25) (.imm 536) (.store
  8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 26) (.imm 544) (.store 8 (.imm 0) (.var 0) (.let2
  (.add .w64) (.var 27) (.imm 184) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 28) (.imm
  192) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 29) (.imm 248) (.store 8 (.imm 0)
  (.var 0) (.let2 (.add .w64) (.var 30) (.imm 256) (.store 8 (.imm 4607182418800017408) (.var 0)
  (.let2 (.add .w64) (.var 31) (.imm 272) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 32)
  (.imm 280) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 33) (.imm 288) (.store 8 (.imm
  1024) (.var 0) (.let2 (.add .w64) (.var 34) (.imm 296) (.store 8 (.imm 1048576) (.var 0) (.let2
  (.add .w64) (.var 35) (.imm 304) (.store 8 (.imm 1024) (.var 0) (.let2 (.add .w64) (.var 36)
  (.imm 312) (.store 8 (.imm 1) (.var 0) (.let2 (.add .w64) (.var 37) (.imm 320) (.store 8 (.imm
  1) (.var 0) (.let2 (.add .w64) (.var 38) (.imm 328) (.store 8 (.imm 0) (.var 0) (.let2 (.add
  .w64) (.var 39) (.imm 336) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 40) (.imm 344)
  (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 41) (.imm 352) (.store 8 (.imm 0) (.var 0)
  (.let2 (.add .w64) (.var 42) (.imm 552) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 43)
  (.imm 560) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 44) (.imm 568) (.store 8 (.imm
  0) (.var 0) (.let2 (.add .w64) (.var 45) (.imm 576) (.store 8 (.imm 1000) (.var 0) (.let2 (.add
  .w64) (.var 46) (.imm 584) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 47) (.imm 592)
  (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 48) (.imm 600) (.store 8 (.imm 0) (.var 0)
  (.let2 (.add .w64) (.var 49) (.imm 608) (.store 8 (.imm 4294967295) (.var 0) (.let2 (.add .w64)
  (.var 50) (.imm 616) (.store 8 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 51) (.imm
  624) (.store 8 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 52) (.imm 632) (.store 8
  (.imm 0) (.var 0) (.let2 (.add .w64) (.var 53) (.imm 640) (.store 8 (.imm 0) (.var 0) (.let2
  (.add .w64) (.var 54) (.imm 648) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 55) (.imm
  656) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 56) (.imm 664) (.store 8 (.imm 1000)
  (.var 0) (.let2 (.add .w64) (.var 57) (.imm 672) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64)
  (.var 58) (.imm 680) (.store 8 (.imm 1000) (.var 0) (.let2 (.add .w64) (.var 59) (.imm 688)
  (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 60) (.imm 696) (.store 8 (.imm 2) (.var 0)
  (.let2 (.add .w64) (.var 61) (.imm 704) (.store 8 (.imm 6) (.var 0) (.let2 (.add .w64) (.var 62)
  (.imm 712) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 63) (.imm 720) (.store 8 (.imm
  1) (.var 0) (.let2 (.add .w64) (.var 64) (.imm 728) (.store 8 (.imm 0) (.var 0) (.let2 (.add
  .w64) (.var 65) (.imm 736) (.store 8 (.imm 4607182418800017408) (.var 0) (.let2 (.add .w64)
  (.var 66) (.imm 744) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 67) (.imm 752) (.store
  8 (.imm 4607182418800017408) (.var 0) (.let2 (.add .w64) (.var 68) (.imm 760) (.store 8 (.imm 0)
  (.var 0) (.let2 (.add .w64) (.var 69) (.imm 912) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64)
  (.var 69) (.imm 1) (.let2 .xor (.imm 11400714819323198485) (.var 0) (.let2 (.add .w64) (.var 72)
  (.imm 944) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 73) (.imm 952) (.store 8 (.imm
  100) (.var 0) (.let2 (.add .w64) (.var 74) (.imm 960) (.store 8 (.imm 0) (.var 0) (.let2 (.add
  .w64) (.var 75) (.imm 968) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 76) (.imm 976)
  (.store 8 (.imm 2000) (.var 0) (.let2 (.add .w64) (.var 77) (.imm 984) (.store 8 (.imm 0) (.var
  0) (.let2 (.add .w64) (.var 78) (.imm 992) (.store 8 (.imm 5000) (.var 0) (.let2 (.add .w64)
  (.var 79) (.imm 1000) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 80) (.imm 1008)
  (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 81) (.imm 1016) (.store 8 (.imm 0) (.var 0)
  (.let2 (.add .w64) (.var 82) (.imm 1024) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var
  83) (.imm 1032) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 84) (.imm 1040) (.store 8
  (.imm 0) (.var 0) (.let2 (.add .w64) (.var 85) (.imm 1048) (.store 8 (.imm 0) (.var 0) (.let2
  (.add .w64) (.var 86) (.imm 1056) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 87) (.imm
  1064) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 88) (.imm 1072) (.store 8 (.imm 0)
  (.var 0) (.let2 (.add .w64) (.var 89) (.imm 1080) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64)
  (.var 90) (.imm 1088) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 91) (.imm 1096)
  (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 92) (.imm 1104) (.store 8 (.imm 0) (.var 0)
  (.let2 (.add .w64) (.var 93) (.imm 1112) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var
  94) (.imm 1120) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 95) (.imm 1128) (.store 8
  (.imm 0) (.var 0) (.let2 (.add .w64) (.var 96) (.imm 1136) (.store 8 (.imm 0) (.var 0) (.let2
  (.add .w64) (.var 97) (.imm 1144) (.store 8 (.imm 0) (.var 0) (.ret
  []))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem ok_108 : UTblOkAt cecRawMod cecSigs 0 108 (.leaf uf_108) :=
  utbl_leaf_of_kissat_src (localIdx := 4) Kissat.NvCdcl.mem_of_Internal rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_calc_max_vars` (id 109, `Kissat.Src.Internal[5]`). -/
@[expose] def uf_109 : UFlat :=
  (.let2 (.sub .w64) (.var 3) (.var 0) (.group [(.let2 (.add .w64) (.var 4) (.var 0) (.call 106
  [(.var 0)] (.let2 (.cmp .ult .w64) (.var 7) (.var 0) (.jnz (.var 0) (.ret [(.var 7)]) (.let2
  (.sub .w64) (.var 8) (.var 1) (.let2 (.mul .w64) (.var 7) (.imm 40) (.let2 (.add .w64) (.var 0)
  (.imm 136) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.var 11)]) (.ret
  [(.var 6)]))))))))))] (.let2 (.cmp .uge .w64) (.var 3) (.imm 2) (.jnz (.var 0) (.let2 (.mul
  .w64) (.var 3) (.imm 48) (.let2 (.add .w64) (.var 0) (.imm 8192) (.let2 (.cmp .ugt .w64) (.var
  3) (.var 0) (.jnz (.var 0) (.group [(.group [(.let2 (.mul .w64) (.var 8) (.imm 48) (.let2 (.sub
  .w64) (.var 7) (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 4096) (.let2D .udiv (.var 0) (.imm
  2688) (.group [(.jump 3 [(.var 0)])] (.let2 (.cmp .ult .w64) (.var 4) (.var 0) (.jnz (.var 0)
  (.jump 0 [(.var 5)]) (.jump 0 [(.var 1)]))))))))] (.let2 (.cmp .ult .w64) (.var 0) (.imm 256)
  (.jnz (.var 0) (.jump 0 [(.imm 256)]) (.jump 0 [(.var 1)]))))] (.let2 (.cmp .ult .w64) (.var 7)
  (.imm 8192) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.shl .w64) (.var 9) (.var
  0) (.jump 0 [(.var 0)]))) (.jump 0 [(.imm 32768)])))) (.jump 0 [(.imm 0)]))))) (.jump 0 [(.imm
  0)])))))

theorem ok_109 : UTblOkAt cecRawMod cecSigs 0 109 (.leaf uf_109) :=
  utbl_leaf_of_kissat_src (localIdx := 5) Kissat.NvCdcl.mem_of_Internal rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_calc_extend_cap` (id 110, `Kissat.Src.Internal[6]`). -/
@[expose] def uf_110 : UFlat :=
  (.let2 (.cmp .ult .w64) (.var 0) (.imm 8192) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 (.sext .w32
  .w64) (.imm 5) (.let2 (.lshr .w64) (.var 2) (.var 0) (.group [(.let1 (.not .w64) (.imm 1) (.let2
  .and (.var 1) (.var 0) (.ret [(.var 0)])))] (.let2 (.cmp .ugt .w64) (.var 0) (.imm 4194304)
  (.jnz (.var 0) (.jump 0 [(.imm 4194304)]) (.jump 0 [(.var 1)]))))))))

theorem ok_110 : UTblOkAt cecRawMod cecSigs 0 110 (.leaf uf_110) :=
  utbl_leaf_of_kissat_src (localIdx := 6) Kissat.NvCdcl.mem_of_Internal rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_calc_scratch_cap` (id 111, `Kissat.Src.Internal[7]`). -/
@[expose] def uf_111 : UFlat :=
  (.let2 (.cmp .ult .w64) (.var 0) (.imm 8192) (.jnz (.var 0) (.ret [(.imm 0)]) (.group [(.group
  [(.let1 (.not .w64) (.imm 1) (.let2 .and (.var 1) (.var 0) (.ret [(.var 0)])))] (.let2 (.cmp
  .ugt .w64) (.var 0) (.imm 67108864) (.jnz (.var 0) (.jump 0 [(.imm 67108864)]) (.jump 0 [(.var
  1)]))))] (.let2 (.cmp .uge .w64) (.var 1) (.imm 16384) (.jnz (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 4) (.let2 (.lshr .w64) (.var 3) (.var 0) (.jump 0 [(.var 0)]))) (.let1 (.sext .w32 .w64)
  (.imm 5) (.let2 (.lshr .w64) (.var 3) (.var 0) (.jump 0 [(.var 0)]))))))))

theorem ok_111 : UTblOkAt cecRawMod cecSigs 0 111 (.leaf uf_111) :=
  utbl_leaf_of_kissat_src (localIdx := 7) Kissat.NvCdcl.mem_of_Internal rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_init_arenas` (id 112, `Kissat.Src.Internal[8]`). -/
@[expose] def uf_112 : UFlat :=
  (.let2 (.add .w64) (.var 3) (.imm 448) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 12)
  (.let2 (.add .w64) (.var 6) (.imm 904) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 3)
  (.let2 (.lshr .w64) (.var 6) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 3) (.let2D .udiv (.var
  0) (.imm 5) (.group [(.let2 (.add .w64) (.var 0) (.imm 5) (.let2D .udiv (.var 0) (.imm 6) (.let2
  (.sub .w64) (.var 5) (.var 2) (.let2 (.sub .w64) (.var 0) (.var 1) (.group [(.call 107 [(.var
  18), (.var 17), (.var 16)] (.let2 (.add .w64) (.var 18) (.imm 112) (.load 8 (.var 0) (.let1
  (.sext .w32 .w64) (.imm 3) (.let2 (.shl .w64) (.var 8) (.var 0) (.let2 (.add .w64) (.var 2)
  (.var 0) (.let2 (.add .w64) (.var 23) (.imm 120) (.store 8 (.var 1) (.var 0) (.let1 (.sext .w32
  .w64) (.imm 3) (.let2 (.shl .w64) (.var 7) (.var 0) (.let2 (.add .w64) (.var 3) (.var 0) (.let2
  (.add .w64) (.var 27) (.imm 128) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var
  22) (.let2 (.add .w64) (.var 29) (.imm 424) (.store 8 (.var 1) (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 3) (.let2 (.shl .w64) (.var 16) (.var 0) (.let2 (.add .w64) (.var 3) (.var 0) (.let2 (.add
  .w64) (.var 33) (.imm 896) (.store 8 (.var 1) (.var 0) (.let1 (.sext .w32 .w64) (.imm 2) (.let2
  (.shl .w64) (.var 27) (.var 0) (.let2 (.add .w64) (.var 3) (.var 0) (.let2 (.add .w64) (.var 37)
  (.imm 920) (.store 8 (.var 1) (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64)
  (.var 26) (.var 0) (.let2 (.add .w64) (.var 40) (.imm 32) (.store 8 (.var 1) (.var 0) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 24) (.var 0) (.let2 (.add .w64) (.var 43)
  (.imm 40) (.store 8 (.var 1) (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var
  30) (.var 0) (.let2 (.add .w64) (.var 46) (.imm 440) (.store 8 (.var 1) (.var 0) (.ret
  [])))))))))))))))))))))))))))))))))))))))] (.let2 (.cmp .ugt .w64) (.var 0) (.imm 134217727)
  (.jnz (.var 0) (.jump 0 [(.imm 134217727)]) (.jump 0 [(.var 1)]))))))))] (.let2 (.cmp .ugt .w64)
  (.var 0) (.imm 134217727) (.jnz (.var 0) (.jump 0 [(.imm 134217727)]) (.jump 0 [(.var
  1)])))))))))))))

theorem ok_112 : UTblOkAt cecRawMod cecSigs 0 112 (.leaf uf_112) :=
  utbl_leaf_of_kissat_src (localIdx := 8) Kissat.NvCdcl.mem_of_Internal rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_init_state_impl` (id 113, `Kissat.Src.Internal[9]`). -/
@[expose] def uf_113 : UFlat :=
  (.call 21 [(.var 4), (.var 3), (.var 2)] (.jnz (.var 0) (.load 8 (.var 3) (.let2 (.add .w64)
  (.var 4) (.imm 8) (.load 8 (.var 0) (.call 106 [(.var 2)] (.let2 (.cmp .ult .w64) (.var 6) (.var
  0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w64) (.var 7) (.var 1) (.let2 (.mul .w64) (.var
  3) (.imm 40) (.let2 (.add .w64) (.var 0) (.imm 136) (.let2 (.cmp .ult .w64) (.var 2) (.var 0)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.call 109 [(.var 11), (.var 8), (.var 6), (.var 5)] (.call 106
  [(.var 0)] (.let2 (.sub .w64) (.var 13) (.var 0) (.group [(.let2 (.mul .w64) (.var 0) (.imm 12)
  (.call 110 [(.var 2)] (.call 111 [(.var 3)] (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.shl .w64)
  (.var 2) (.var 0) (.let2 (.add .w64) (.var 4) (.var 0) (.let1 (.sext .w32 .w64) (.imm 2) (.let2
  (.shl .w64) (.var 4) (.var 0) (.let2 (.add .w64) (.var 2) (.var 0) (.group [(.let2 (.add .w64)
  (.var 28) (.imm 448) (.store 8 (.var 13) (.var 0) (.let2 (.add .w64) (.var 29) (.imm 904) (.store
  8 (.var 4) (.var 0) (.let2 (.add .w64) (.var 30) (.imm 928) (.store 8 (.var 4) (.var 0) (.let2
  (.sub .w64) (.var 16) (.var 3) (.call 112 [(.var 32), (.var 32), (.var 19), (.var 0)] (.call 108
  [(.var 32), (.var 28), (.var 19), (.var 30)] (.call 104 [(.var 32)] (.call 105 [(.var 32)] (.ret
  [(.imm 1)]))))))))))))] (.let2 (.mul .w64) (.var 19) (.imm 40) (.let2 (.add .w64) (.var 1) (.var
  0) (.let2 (.add .w64) (.var 0) (.imm 136) (.let2 (.cmp .ult .w64) (.var 13) (.var 0) (.jnz (.var
  0) (.group [(.group [(.jump 2 [(.var 2), (.var 1), (.var 0)])] (.let2 (.mul .w64) (.var 25) (.imm
  40) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 136) (.let2 (.cmp .ult
  .w64) (.var 19) (.var 0) (.jnz (.var 0) (.let2 (.cmp .uge .w64) (.var 20) (.imm 8192) (.jnz (.var
  0) (.let2 (.add .w64) (.var 36) (.imm 760) (.store 8 (.imm 1) (.var 0) (.ret [(.imm 0)]))) (.jump
  0 [(.imm 0), (.imm 0), (.var 19)]))) (.jump 0 [(.var 17), (.var 5), (.var 4)])))))))] (.let2
  (.cmp .ugt .w64) (.var 10) (.imm 8388608) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 2) (.let2
  (.shl .w64) (.var 13) (.var 0) (.let2 (.add .w64) (.var 15) (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 2) (.let2 (.shl .w64) (.imm 8388608) (.var 0) (.let2 (.add .w64) (.var 2) (.var 0) (.jump 0
  [(.imm 8388608), (.var 0)]))))))) (.jump 0 [(.var 11), (.var 5)])))) (.jump 0 [(.var 11), (.var
  10), (.var 4)]))))))))))))))))] (.let2 (.cmp .uge .w64) (.var 0) (.imm 524288) (.jnz (.var 0)
  (.jump 0 [(.imm 4096)]) (.jump 0 [(.imm 8)])))))))))))))))))) (.ret [(.imm 0)])))

theorem ok_113 : UTblOkAt cecRawMod cecSigs 0 113 (.leaf uf_113) :=
  utbl_leaf_of_kissat_src (localIdx := 9) Kissat.NvCdcl.mem_of_Internal rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_init_state` (id 114, `Kissat.Src.Internal[10]`). -/
@[expose] def uf_114 : UFlat :=
  (.call 113 [(.var 4), (.var 3), (.var 2), (.var 1), (.var 0)] (.ret [(.var 0)]))

theorem ok_114 : UTblOkAt cecRawMod cecSigs 0 114 (.leaf uf_114) :=
  utbl_leaf_of_kissat_src (localIdx := 10) Kissat.NvCdcl.mem_of_Internal rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_init_workspace` (id 115, `Kissat.Src.Internal[11]`). -/
@[expose] def uf_115 : UFlat :=
  (.let2 (.cmp .ult .w64) (.var 1) (.imm 3456) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w64)
  (.imm 18446744073709551615) (.var 2) (.let2 (.cmp .ugt .w64) (.var 4) (.var 0) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 5) (.imm 2304) (.let2 (.sub .w64) (.var 5) (.imm
  2304) (.call 114 [(.var 9), (.var 8), (.var 1), (.var 0), (.var 5)] (.jnz (.var 0) (.call 77
  [(.var 2)] (.ret [(.var 2)])) (.ret [(.imm 0)]))))))))))

theorem ok_115 : UTblOkAt cecRawMod cecSigs 0 115 (.leaf uf_115) :=
  utbl_leaf_of_kissat_src (localIdx := 11) Kissat.NvCdcl.mem_of_Internal rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_flush_delayed_slow` (id 119, `Kissat.Src.PropSearch[1]`). -/
@[expose] def uf_119 : UFlat :=
  (.let2 (.add .w64) (.var 2) (.imm 128) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 4)
  (.let2 (.add .w64) (.var 1) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 6) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 5) (.var 0) (.load 4 (.var 0)
  (.let2 (.add .w64) (.var 10) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 9) (.var 0) (.load 4 (.var 0) (.call 50 [(.var 15), (.var 8), (.var 4), (.var 0), (.imm
  2)] (.jnz (.var 0) (.let2 (.add .w64) (.var 15) (.imm 3) (.let2 (.add .w64) (.var 17) (.imm 104)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 19) (.imm 120) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 21) (.imm 40) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 1) (.var 23) (.jnz
  (.var 0) (.let2 (.mul .w64) (.var 2) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.load 4
  (.var 0) (.let2 (.add .w64) (.var 5) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 27) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 9) (.imm 2) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.load 4 (.var 0) (.let2 (.add
  .w64) (.var 37) (.imm 56) (.load 8 (.var 0) (.let2 (.add .w64) (.var 39) (.imm 464) (.load 8
  (.var 0) (.let1 .id (.var 12) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1)
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 26) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 4) (.imm 1) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.group
  [(.let2 (.add .w64) (.var 30) (.imm 3) (.jump 1 [(.var 0), (.var 1)]))] (.group [(.group [(.jump
  2 [(.var 0)])] (.group [(.group [(.jump 2 [(.var 0)])] (.group [(.call 50 [(.var 53), (.var 24),
  (.var 20), (.var 16), (.imm 2)] (.jnz (.var 0) (.let2 (.add .w64) (.var 54) (.imm 120) (.load 8
  (.var 0) (.jump 1 [(.var 0)]))) (.ret [(.imm 0)])))] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.let2 (.cmp .ugt .w64) (.var 15) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 16) (.imm 2) (.let2 (.cmp .ule .w64) (.var 0) (.var 33) (.jnz (.var 0) (.let2 (.mul .w64)
  (.var 13) (.imm 4) (.let2 (.add .w64) (.var 39) (.var 0) (.let1 (.trunc .w32) (.var 20) (.store
  4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 16) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 43) (.var 0) (.store 4 (.imm 2) (.var 0) (.let2 (.mul .w64) (.var 24)
  (.imm 4) (.let2 (.add .w64) (.var 39) (.var 0) (.store 4 (.var 32) (.var 0) (.let2 (.add .w64)
  (.var 26) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 42) (.var 0)
  (.store 4 (.var 31) (.var 0) (.let2 (.add .w64) (.var 29) (.imm 2) (.let2 (.add .w64) (.var 69)
  (.imm 56) (.store 8 (.var 1) (.var 0) (.jump 1 [(.var 45)]))))))))))))))))))) (.jump 0 []))))
  (.jump 0 []))) (.jump 0 [])))))] (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2
  (.add .w64) (.var 6) (.var 1) (.let2 (.cmp .eq .w64) (.var 0) (.var 16) (.jnz (.var 0) (.let2
  (.add .w64) (.var 17) (.imm 2) (.let2 (.cmp .ule .w64) (.var 0) (.var 34) (.jnz (.var 0) (.let2
  (.mul .w64) (.var 19) (.imm 4) (.let2 (.add .w64) (.var 34) (.var 0) (.store 4 (.var 27) (.var
  0) (.let2 (.add .w64) (.var 21) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 37) (.var 0) (.store 4 (.var 26) (.var 0) (.let2 (.add .w64) (.var 19) (.imm 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 46) (.var 0) (.let2 (.add .w64) (.var 13)
  (.imm 2) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 2) (.let2 (.add .w64) (.var 29)
  (.imm 2) (.let2 (.add .w64) (.var 69) (.imm 56) (.store 8 (.var 1) (.var 0) (.jump 1 [(.var
  45)]))))))))))))))))) (.jump 0 [])))) (.jump 0 [])))) (.jump 0 [])))))] (.let2 (.cmp .ugt .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 6) (.var 1) (.let2 (.add .w64) (.var
  0) (.imm 2) (.let2 (.cmp .ule .w64) (.var 0) (.var 17) (.jnz (.var 0) (.let2 (.add .w64) (.var
  9) (.var 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 34) (.var 0) (.load 4
  (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 14) (.var 9) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 40) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm
  4294967295) (.jnz (.var 0) (.let2 (.add .w64) (.var 20) (.var 15) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 45) (.var 0) (.store 4 (.var 38) (.var 0) (.let2 (.add .w64)
  (.var 23) (.var 18) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 49) (.var 0) (.store 4 (.var 38) (.var 0) (.let2 (.add .w64) (.var 31)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 58) (.var 0) (.let2 (.add
  .w64) (.var 25) (.imm 2) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 2) (.group
  [(.jump 2 [(.var 55)])] (.let2 (.cmp .uge .w64) (.var 39) (.imm 2) (.jnz (.var 0) (.let2 (.sub
  .w64) (.var 40) (.imm 2) (.let2 (.add .w64) (.var 82) (.imm 464) (.store 8 (.var 1) (.var 0)
  (.jump 0 [])))) (.jump 0 []))))))))))))))))))) (.jump 0 [])))))))) (.jump 0 []))))))) (.jump 0
  []))))) (.jump 0 [])))))))))))))))))))))))))))))))) (.ret [(.imm 1)])))] (.jump 0 [(.var 6),
  (.var 2)]))))))))) (.ret [(.imm 0)]))))))))))))))))

theorem ok_119 : UTblOkAt cecRawMod cecSigs 0 119 (.leaf uf_119) :=
  utbl_leaf_of_kissat_src (localIdx := 1) Kissat.NvCdcl.mem_of_PropSearch rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_propagate_ignore_hot` (id 121, `Kissat.Src.PropSearch[3]`). -/
@[expose] def uf_121 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 152) (.load 8 (.var 0) (.let2 (.add .w64) (.var 3) (.imm 144)
  (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let2 (.add .w64) (.var 6) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.ret [(.imm 2)]) (.let2 (.add .w64) (.var 9) (.imm 64) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 11) (.imm 104) (.load 8 (.var 0) (.let2 (.add .w64) (.var 13) (.imm 120) (.load
  8 (.var 0) (.let2 (.add .w64) (.var 15) (.imm 112) (.load 8 (.var 0) (.let2 (.add .w64) (.var 17)
  (.imm 80) (.load 8 (.var 0) (.let2 (.add .w64) (.var 19) (.imm 88) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 21) (.imm 96) (.load 8 (.var 0) (.let2 (.add .w64) (.var 23) (.imm 360) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 25) (.imm 800) (.load 8 (.var 0) (.let2 (.add .w64) (.var 27)
  (.imm 224) (.load 8 (.var 0) (.let2 (.add .w64) (.var 29) (.imm 128) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 31) (.imm 448) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 3) (.let2
  (.add .w64) (.var 34) (.imm 160) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0) (.let2 (.add
  .w64) (.var 37) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.call 14
  [(.var 40)] (.let2 .and (.var 0) (.imm 2) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.let2 (.add
  .w64) (.var 43) (.imm 168) (.load 8 (.var 0) (.let2 (.add .w64) (.var 45) (.imm 792) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 47) (.imm 512) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult
  .w64) (.var 6) (.var 5) (.jnz (.var 0) (.let2 (.cmp .eq .w64) (.var 4) (.imm 0) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 58) (.imm 168) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 59)
  (.imm 152) (.store 8 (.var 10) (.var 0) (.let2 (.add .w64) (.var 60) (.imm 144) (.store 8 (.var
  10) (.var 0) (.let2 (.add .w64) (.var 61) (.imm 792) (.store 8 (.var 8) (.var 0) (.let2 (.add
  .w64) (.var 62) (.imm 512) (.store 8 (.var 8) (.var 0) (.group [(.ret [(.imm 2)])] (.let2 (.add
  .w64) (.var 63) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var
  0) (.call 79 [(.var 66), (.var 10)] (.jump 0 [])) (.let2 (.add .w64) (.var 66) (.imm 600) (.load
  8 (.var 0) (.let2 (.add .w64) (.var 0) (.var 12) (.let2 (.add .w64) (.var 69) (.imm 600) (.store
  8 (.var 1) (.var 0) (.jump 0 []))))))))))))))))))))) (.let2 (.sub .w64) (.var 5) (.imm 1) (.let2
  (.mul .w64) (.var 9) (.imm 4) (.let2 (.add .w64) (.var 37) (.var 0) (.load 4 (.var 0) (.let2 .xor
  (.var 0) (.imm 1) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var
  1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 54) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 4) (.imm 1) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 59) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.cmp
  .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 20) (.imm 1) (.let2 (.add
  .w64) (.var 27) (.imm 1) (.jump 0 [(.var 0), (.var 27), (.var 26), (.var 19), (.var 24), (.var
  23), (.var 1)]))) (.let2 (.mul .w64) (.var 6) (.imm 4) (.let2 (.add .w64) (.var 25) (.var 0)
  (.let2 (.add .w64) (.var 22) (.imm 1) (.let2 (.add .w64) (.var 4) (.imm 31) (.let2 (.lshr .w64)
  (.var 0) (.imm 5) (.let2 (.add .w64) (.var 2) (.var 0) (.let2 (.lshr .w32) (.var 19) (.imm 1)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 66) (.var 0)
  (.load 4 (.var 0) (.let2 (.add .w64) (.var 17) (.var 12) (.group [(.group [(.let2 (.cmp .ult
  .w64) (.var 1) (.var 5) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64)
  (.var 51) (.var 0) (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 53) (.var 0)
  (.load 4 (.var 0) (.store 4 (.var 0) (.var 3) (.let2 (.add .w64) (.var 6) (.imm 1) (.let2 (.add
  .w64) (.var 8) (.imm 1) (.jump 0 [(.var 0), (.var 1)]))))))))) (.let2 (.add .w64) (.var 36) (.imm
  1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 91) (.var 0) (.let2 (.sub .w64)
  (.var 4) (.var 12) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 2) (.group [(.group
  [(.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.let2 (.add .w64) (.var 110)
  (.imm 168) (.store 8 (.var 52) (.var 0) (.let2 (.add .w64) (.var 61) (.imm 1) (.let2 (.add .w64)
  (.var 112) (.imm 152) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 113) (.imm 144)
  (.store 8 (.var 25) (.var 0) (.let2 (.add .w64) (.var 114) (.imm 792) (.store 8 (.var 25) (.var
  0) (.let2 (.add .w64) (.var 115) (.imm 512) (.store 8 (.var 25) (.var 0) (.group [(.ret [(.var
  7)])] (.let2 (.add .w64) (.var 116) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0)
  (.imm 0) (.jnz (.var 0) (.call 79 [(.var 119), (.var 27)] (.jump 0 [])) (.let2 (.add .w64) (.var
  119) (.imm 600) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.var 29) (.let2 (.add .w64) (.var
  122) (.imm 600) (.store 8 (.var 1) (.var 0) (.jump 0 []))))))))))))))))))))))] (.let2 (.cmp .eq
  .w64) (.var 1) (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 111) (.imm 760) (.store 8 (.imm
  1) (.var 0) (.jump 0 []))) (.jump 0 [])))) (.let2 (.add .w64) (.var 60) (.imm 1) (.jump 4 [(.var
  0), (.var 22), (.var 3), (.var 52), (.var 21), (.var 20), (.var 19)]))))] (.let2 (.cmp .ugt .w64)
  (.var 10) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 108) (.imm 40) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 110) (.imm 56) (.load 8 (.var 0) (.let2 (.add .w64) (.var 112) (.imm
  464) (.load 8 (.var 0) (.group [(.group [(.jump 2 [(.var 4), (.var 3)])] (.let2 (.cmp .uge .w64)
  (.var 0) (.var 22) (.jnz (.var 0) (.let2 (.add .w64) (.var 120) (.imm 56) (.store 8 (.var 4)
  (.var 0) (.let2 (.add .w64) (.var 121) (.imm 464) (.store 8 (.var 4) (.var 0) (.jump 0 [])))))
  (.jump 0 []))))] (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 20) (.jnz (.var 0) (.let2 (.mul
  .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 88) (.var 0) (.load 4 (.var 0) (.let2 (.add
  .w64) (.var 4) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 92) (.var
  0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 96) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 8) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 120) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 4)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 125) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 0) (.group [(.group [(.let2 (.add .w64) (.var 28) (.imm 3) (.jump 2
  [(.var 2), (.var 1), (.var 0)]))] (.group [(.group [(.jump 2 [(.var 3), (.var 2), (.var 1), (.var
  0)])] (.group [(.group [(.let2 (.add .w64) (.var 141) (.imm 56) (.store 8 (.var 27) (.var 0)
  (.let2 (.add .w64) (.var 142) (.imm 464) (.store 8 (.var 27) (.var 0) (.group [(.let2 (.add .w64)
  (.var 144) (.imm 56) (.load 8 (.var 0) (.let2 (.add .w64) (.var 146) (.imm 464) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 148) (.imm 120) (.load 8 (.var 0) (.jump 8 [(.var 0), (.var 6), (.var
  4), (.var 2), (.var 33)])))))))] (.call 119 [(.var 143), (.var 26), (.var 46)] (.jnz (.var 0)
  (.jump 0 [(.var 46)]) (.jump 0 [(.imm 2)]))))))))] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let2 (.cmp .ugt .w64) (.var 27) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 28)
  (.imm 2) (.let2 (.cmp .ule .w64) (.var 0) (.var 34) (.jnz (.var 0) (.let2 (.mul .w64) (.var 13)
  (.imm 4) (.let2 (.add .w64) (.var 133) (.var 0) (.let1 (.trunc .w32) (.var 32) (.store 4 (.var 0)
  (.var 1) (.let2 (.add .w64) (.var 16) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 137) (.var 0) (.store 4 (.imm 2) (.var 0) (.let2 (.mul .w64) (.var 36) (.imm 4)
  (.let2 (.add .w64) (.var 100) (.var 0) (.store 4 (.var 28) (.var 0) (.let2 (.add .w64) (.var 38)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 103) (.var 0) (.store 4
  (.var 27) (.var 0) (.let2 (.add .w64) (.var 41) (.imm 2) (.jump 2 [(.var 105), (.var 59), (.var
  0), (.var 41)]))))))))))))))))) (.jump 0 [])))) (.jump 0 []))) (.jump 0 []))))] (.let2 (.cmp .ugt
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 6) (.var 1) (.let2 (.cmp .eq
  .w64) (.var 0) (.var 28) (.jnz (.var 0) (.let2 (.add .w64) (.var 29) (.imm 2) (.let2 (.cmp .ule
  .w64) (.var 0) (.var 35) (.jnz (.var 0) (.let2 (.mul .w64) (.var 31) (.imm 4) (.let2 (.add .w64)
  (.var 95) (.var 0) (.store 4 (.var 23) (.var 0) (.let2 (.add .w64) (.var 33) (.imm 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 98) (.var 0) (.store 4 (.var 22) (.var 0)
  (.let2 (.add .w64) (.var 19) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 140) (.var 0) (.let2 (.add .w64) (.var 13) (.imm 2) (.let1 (.trunc .w32) (.var 0) (.store 4
  (.var 0) (.var 2) (.let2 (.add .w64) (.var 41) (.imm 2) (.jump 1 [(.var 105), (.var 59), (.var
  0), (.var 41)]))))))))))))))) (.jump 0 [])))) (.jump 0 [])))) (.jump 0 [])))))] (.let2 (.cmp .ugt
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 6) (.var 1) (.let2 (.add .w64)
  (.var 0) (.imm 2) (.let2 (.cmp .ule .w64) (.var 0) (.var 29) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 9) (.var 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 95) (.var 0)
  (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 14) (.var 9) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 101) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm
  4294967295) (.jnz (.var 0) (.let2 (.add .w64) (.var 20) (.var 15) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 106) (.var 0) (.store 4 (.var 34) (.var 0) (.let2 (.add .w64)
  (.var 23) (.var 18) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 110) (.var 0) (.store 4 (.var 34) (.var 0) (.let2 (.add .w64) (.var 31)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 152) (.var 0) (.let2 (.add
  .w64) (.var 25) (.imm 2) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 2) (.group
  [(.jump 2 [(.var 117), (.var 71), (.var 54), (.var 0)])] (.let2 (.cmp .uge .w64) (.var 52) (.imm
  2) (.jnz (.var 0) (.let2 (.sub .w64) (.var 53) (.imm 2) (.jump 0 [(.var 0)])) (.jump 0 [(.var
  53)]))))))))))))))))))) (.jump 0 [])))))))) (.jump 0 []))))))) (.jump 0 []))))) (.jump 0 [])))))]
  (.let2 (.add .w64) (.var 24) (.imm 3) (.let2 (.cmp .ult .w64) (.var 0) (.var 45) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 26) (.imm 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 114) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 138) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 4) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 143) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let2 (.add .w64) (.var 5) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 109) (.var 0) (.jump 0 [])))))))))))))))))))) (.jump 0
  [])))))))))))))))))))))))))))) (.jump 1 [(.var 66), (.var 20), (.var 3), (.var 2), (.var 1)])))]
  (.jump 0 [(.var 2), (.var 0), (.imm 0)]))))))))) (.jump 0 [(.var 56), (.var 10)]))))] (.let2
  (.cmp .ult .w64) (.var 6) (.var 11) (.jnz (.var 0) (.let2 (.add .w64) (.var 108) (.imm 464)
  (.load 8 (.var 0) (.let2 (.sub .w64) (.var 14) (.var 9) (.let2 (.add .w64) (.var 1) (.var 0)
  (.let2 (.add .w64) (.var 112) (.imm 464) (.store 8 (.var 1) (.var 0) (.group [(.let2 (.cmp .ult
  .w64) (.var 0) (.var 18) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64)
  (.var 64) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1)
  (.jump 0 [(.var 0)]))))) (.jump 1 [])))] (.jump 0 [(.var 12)])))))))) (.jump 0 []))))))))))))]
  (.jump 0 [(.var 5), (.var 4)]))] (.group [(.jnz (.var 0) (.group [(.group [(.jump 2 [(.var 18),
  (.var 17), (.var 16), (.var 15), (.var 5), (.var 4), (.var 3), (.var 2), (.var 1), (.var 0),
  (.var 10)])] (.jnz (.var 4) (.group [(.group [(.let2 (.mul .w64) (.var 49) (.imm 4) (.let2 (.add
  .w64) (.var 103) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.group [(.jnz (.var 8) (.let1
  .id (.var 12) (.let2 (.add .w64) (.var 0) (.imm 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 109) (.var 0) (.let2 (.mul .w64) (.imm 0) (.imm 4) (.let2 (.add .w64) (.var 1)
  (.var 0) (.store 4 (.var 19) (.var 0) (.let2 (.mul .w64) (.imm 1) (.imm 4) (.let2 (.add .w64)
  (.var 3) (.var 0) (.store 4 (.var 22) (.var 0) (.let2 (.mul .w64) (.var 19) (.imm 4) (.let2 (.add
  .w64) (.var 5) (.var 0) (.store 4 (.var 70) (.var 0) (.jump 3 [(.var 13), (.var 12), (.var 11),
  (.var 10), (.var 20), (.var 26)])))))))))))))) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add
  .w64) (.var 72) (.var 0) (.store 4 (.var 15) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 75) (.var 0) (.store 4 (.var 17) (.var 0)
  (.let2 (.add .w64) (.var 6) (.imm 2) (.jump 6 [(.var 29), (.var 28), (.var 27), (.var 26), (.var
  9), (.var 8), (.var 0), (.var 6), (.var 16), (.imm 2), (.var 21)]))))))))))] (.let2 (.cmp .ne
  .w64) (.var 0) (.var 26) (.jnz (.var 0) (.let2 (.sub .w64) (.var 15) (.var 27) (.let2 (.add .w64)
  (.var 2) (.var 0) (.let2 (.sub .w64) (.var 18) (.var 29) (.let2 (.add .w64) (.var 4) (.var 0)
  (.let2 (.sub .w64) (.var 28) (.var 31) (.let2 (.add .w64) (.var 6) (.var 0) (.jump 0 [(.var 7),
  (.var 2), (.var 4), (.var 0)]))))))) (.jump 0 [(.var 27), (.var 16), (.var 15), (.var
  24)]))))))))] (.jnz (.var 0) (.call 118 [(.var 114), (.var 5), (.var 4), (.var 3)] (.jump 0
  [(.var 0)])) (.jump 0 [(.imm 0)])))] (.let2 (.cmp .ugt .w64) (.var 6) (.imm 0) (.jnz (.var 0)
  (.call 120 [(.var 113), (.var 7)] (.jump 0 [(.imm 0), (.var 0)])) (.jump 0 [(.var 7), (.imm
  1)])))) (.jump 0 [(.var 19), (.var 8), (.var 7), (.var 16), (.var 6), (.var 5)])))] (.group
  [(.let2 (.cmp .ult .w64) (.var 2) (.var 10) (.jnz (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 4)
  (.let2 (.add .w64) (.var 56) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 2147483648)
  (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 8) (.imm 1)
  (.let2 .and (.var 3) (.imm 2147483647) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 104) (.var 0)
  (.load 1 (.var 0) (.let2 (.mul .w64) (.var 12) (.imm 4) (.let2 (.add .w64) (.var 66) (.var 0)
  (.store 4 (.var 9) (.var 0) (.let2 (.add .w64) (.var 14) (.imm 1) (.let1 (.trunc .w8) (.imm 0)
  (.let1 (.sext .w8 .w32) (.var 4) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sgt .w32) (.var
  1) (.var 0) (.jnz (.var 0) (.jump 0 [(.var 24), (.var 23), (.var 22), (.var 21), (.var 11), (.var
  4), (.var 18)]) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 8) (.let1 (.sext .w8
  .w32) (.var 1) (.let2 (.cmp .slt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var
  128) (.imm 528) (.store 8 (.imm 1) (.var 0) (.let1 .id (.var 66) (.let2 (.add .w64) (.var 130)
  (.imm 536) (.store 8 (.var 1) (.var 0) (.let1 .id (.var 17) (.let2 (.add .w64) (.var 132) (.imm
  544) (.store 8 (.var 1) (.var 0) (.jump 1 [(.var 33), (.var 32), (.var 31), (.var 30), (.var 20),
  (.var 13), (.var 27), (.imm 1), (.imm 0), (.imm 0), (.imm 0), (.imm 0), (.imm 0)]))))))))) (.let2
  (.add .w64) (.var 25) (.imm 1) (.let2 (.lshr .w32) (.var 15) (.imm 1) (.let1 .id (.var 0) (.let1
  .id (.var 17) (.let2 (.add .w64) (.var 121) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var
  0) (.var 1) (.let2 .xor (.var 20) (.imm 1) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 125)
  (.var 0) (.let1 (.neg .w32) (.imm 1) (.let1 (.trunc .w8) (.var 0) (.store 1 (.var 0) (.var 2)
  (.let2 (.sub .w64) (.var 38) (.imm 1) (.group [(.let2 (.mul .w64) (.var 9) (.imm 4) (.let2 (.add
  .w64) (.var 122) (.var 0) (.store 4 (.var 55) (.var 0) (.group [(.let2 (.mul .w64) (.var 12)
  (.imm 4) (.let2 (.add .w64) (.var 119) (.var 0) (.let1 (.trunc .w32) (.var 45) (.store 4 (.var 0)
  (.var 1) (.let2 (.mul .w64) (.var 46) (.imm 4) (.let2 (.add .w64) (.var 124) (.var 0) (.store 4
  (.var 34) (.var 0) (.let2 (.add .w64) (.var 48) (.imm 1) (.let2 .xor (.var 35) (.imm 1) (.let1
  .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 141) (.var 0) (.load 4 (.var 0) (.let1 .id (.var
  0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 106) (.var 0) (.jump 2 [(.var
  10), (.var 19), (.var 16), (.var 30), (.var 46), (.var 39), (.var 53)])))))))))))))))))))] (.let2
  (.cmp .eq .w32) (.var 55) (.imm 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 12) (.imm 4) (.let2
  (.add .w64) (.var 123) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let1 (.trunc .w32) (.var
  14) (.call 65 [(.var 146), (.var 0), (.imm 0)] (.let2 (.add .w64) (.var 44) (.imm 1) (.jump 0
  [(.var 0)]))))))) (.let2 .or (.imm 2147483648) (.var 80) (.group [(.let2 (.mul .w64) (.var 14)
  (.imm 4) (.let2 (.add .w64) (.var 125) (.var 0) (.store 4 (.var 2) (.var 0) (.jump 1 [(.var
  45)]))))] (.jnz (.var 101) (.let2 (.lshr .w32) (.var 81) (.imm 1) (.let1 .id (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 126) (.var 0) (.load 4 (.var 0) (.group
  [(.jump 1 [(.var 0)])] (.let2 (.cmp .ne .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let2
  .and (.var 1) (.imm 2147483648) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0
  [(.var 3)]) (.jump 0 [(.var 8)])))) (.jump 0 [(.var 6)]))))))))) (.jump 0 [(.var 0)]))))))))))]
  (.jnz (.var 100) (.group [(.jump 1 [])] (.let2 .and (.var 26) (.imm 1) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 113) (.var 11) (.let1 (.neg .w32) (.imm
  1) (.let1 (.trunc .w8) (.var 0) (.store 1 (.var 0) (.var 2) (.jump 0 []))))) (.let2 (.add .w64)
  (.var 113) (.var 11) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.jump 0 []))))))))
  (.jump 0 [])))))))))))))))))))))))))))))))))))) (.let2 (.add .w64) (.var 8) (.imm 1) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 62) (.var 0) (.load 4 (.var 0) (.let2 (.add
  .w64) (.var 12) (.imm 2) (.let1 .id (.var 7) (.let2 (.add .w64) (.var 107) (.var 0) (.load 1
  (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32)
  (.var 1) (.let2 (.cmp .sgt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 19)
  (.imm 4) (.let2 (.add .w64) (.var 73) (.var 0) (.store 4 (.var 16) (.var 0) (.let2 (.add .w64)
  (.var 21) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 76) (.var 0)
  (.store 4 (.var 13) (.var 0) (.let2 (.add .w64) (.var 24) (.imm 2) (.jump 0 [(.var 30), (.var
  29), (.var 28), (.var 27), (.var 13), (.var 0), (.var 24)]))))))))) (.group [(.let2 (.add .w64)
  (.var 21) (.imm 1) (.let1 .id (.var 9) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 110) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 524288) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.jump 1 [(.var 31), (.var 30), (.var 29), (.var 6), (.var 14),
  (.var 26), (.var 25)]) (.let1 .id (.var 15) (.let2 (.add .w64) (.var 0) (.imm 3) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 117) (.var 0) (.let2 (.mul .w64) (.imm 0) (.imm
  4) (.let2 (.add .w64) (.var 1) (.var 0) (.load 4 (.var 0) (.let2 (.mul .w64) (.imm 1) (.imm 4)
  (.let2 (.add .w64) (.var 4) (.var 0) (.load 4 (.var 0) (.let2 .xor (.var 3) (.var 0) (.let2 .xor
  (.var 0) (.var 79) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 133) (.var 0) (.load 1 (.var 0)
  (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1)
  (.let2 (.cmp .sgt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 45) (.imm 4)
  (.let2 (.add .w64) (.var 99) (.var 0) (.store 4 (.var 9) (.var 0) (.let2 (.add .w64) (.var 47)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 102) (.var 0) (.store 4
  (.var 39) (.var 0) (.let2 (.add .w64) (.var 50) (.imm 2) (.jump 1 [(.var 56), (.var 55), (.var
  54), (.var 31), (.var 39), (.var 0), (.var 50)]))))))))) (.let1 .id (.var 34) (.let2 (.add .w64)
  (.var 0) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 136) (.var 0)
  (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 .id (.var 40) (.let2 (.add .w64) (.var 0) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 142) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.group [(.group [(.jnz (.var 0) (.let2 (.add .w64) (.var 43) (.imm 1) (.let1
  .id (.var 53) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 155) (.var 0) (.let1 (.trunc .w32) (.var 7) (.store 4 (.var 0) (.var 1) (.group
  [(.jump 4 [(.var 81), (.var 80), (.var 79), (.var 12), (.var 64), (.var 6), (.var 5)])] (.let2
  (.cmp .eq .w32) (.var 7) (.var 111) (.jnz (.var 0) (.let2 (.mul .w64) (.imm 0) (.imm 4) (.let2
  (.add .w64) (.var 41) (.var 0) (.store 4 (.var 34) (.var 0) (.let2 (.mul .w64) (.imm 1) (.imm 4)
  (.let2 (.add .w64) (.var 43) (.var 0) (.store 4 (.var 12) (.var 0) (.let2 (.mul .w64) (.var 13)
  (.imm 4) (.let2 (.add .w64) (.var 45) (.var 0) (.store 4 (.var 118) (.var 0) (.let2 (.mul .w64)
  (.var 76) (.imm 4) (.let2 (.add .w64) (.var 130) (.var 0) (.store 4 (.var 40) (.var 0) (.let2
  (.add .w64) (.var 78) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 133)
  (.var 0) (.store 4 (.var 70) (.var 0) (.let2 (.add .w64) (.var 81) (.imm 2) (.jump 0 [(.var 0),
  (.var 81), (.imm 0), (.imm 0), (.imm 0), (.imm 0), (.imm 0)])))))))))))))))))) (.let2 (.cmp .ult
  .w64) (.var 69) (.var 141) (.jnz (.var 0) (.let2 (.mul .w64) (.imm 0) (.imm 4) (.let2 (.add .w64)
  (.var 42) (.var 0) (.store 4 (.var 35) (.var 0) (.let2 (.mul .w64) (.imm 1) (.imm 4) (.let2 (.add
  .w64) (.var 44) (.var 0) (.store 4 (.var 13) (.var 0) (.let2 (.mul .w64) (.var 14) (.imm 4)
  (.let2 (.add .w64) (.var 46) (.var 0) (.store 4 (.var 119) (.var 0) (.let2 (.mul .w64) (.var 76)
  (.imm 4) (.let2 (.add .w64) (.var 152) (.var 0) (.store 4 (.var 17) (.var 0) (.let2 (.add .w64)
  (.var 78) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 155) (.var 0)
  (.store 4 (.var 44) (.var 0) (.let2 (.add .w64) (.var 81) (.imm 2) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 158) (.var 0) (.store 4 (.var 74) (.var 0) (.let2 (.add .w64)
  (.var 84) (.imm 3) (.jump 0 [(.var 86), (.var 0), (.imm 0), (.imm 0), (.imm 0), (.imm 0), (.imm
  0)])))))))))))))))))))))) (.jump 5 [(.var 76), (.var 75), (.var 74), (.var 7), (.var 59), (.var
  71), (.var 70), (.var 78), (.imm 1), (.var 9), (.var 33), (.var 60), (.var 10)])))))))))))))
  (.let2 (.mul .w64) (.var 63) (.imm 4) (.let2 (.add .w64) (.var 117) (.var 0) (.store 4 (.var 60)
  (.var 0) (.let2 (.add .w64) (.var 65) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 120) (.var 0) (.store 4 (.var 57) (.var 0) (.let2 (.add .w64) (.var 68) (.imm 2)
  (.let1 .id (.var 58) (.let2 (.cmp .eq .w64) (.var 0) (.var 174) (.jnz (.var 0) (.jump 3 [(.var
  76), (.var 75), (.var 74), (.var 51), (.var 59), (.var 2), (.var 70)]) (.let1 (.trunc .w8) (.imm
  0) (.let1 (.sext .w8 .w32) (.var 31) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .slt .w32)
  (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 180) (.imm 528) (.store 8 (.imm 2)
  (.var 0) (.let1 .id (.var 65) (.let2 (.add .w64) (.var 182) (.imm 176) (.store 8 (.var 1) (.var
  0) (.jump 4 [(.var 83), (.var 82), (.var 81), (.var 58), (.var 66), (.var 9), (.var 77), (.imm
  1), (.imm 0), (.imm 0), (.imm 0), (.imm 0), (.imm 0)])))))) (.let2 (.add .w64) (.var 55) (.imm 1)
  (.group [(.let2 (.lshr .w32) (.var 39) (.imm 1) (.let1 .id (.var 0) (.let1 .id (.var 41) (.let2
  (.add .w64) (.var 174) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.let2
  .xor (.var 44) (.imm 1) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 178) (.var 0) (.let1 (.neg
  .w32) (.imm 1) (.let1 (.trunc .w8) (.var 0) (.store 1 (.var 0) (.var 2) (.let2 (.sub .w64) (.var
  91) (.imm 1) (.group [(.let2 (.mul .w64) (.var 9) (.imm 4) (.let2 (.add .w64) (.var 175) (.var 0)
  (.store 4 (.var 13) (.var 0) (.group [(.let2 (.mul .w64) (.var 12) (.imm 4) (.let2 (.add .w64)
  (.var 172) (.var 0) (.let1 (.trunc .w32) (.var 98) (.store 4 (.var 0) (.var 1) (.let2 (.mul .w64)
  (.var 99) (.imm 4) (.let2 (.add .w64) (.var 177) (.var 0) (.store 4 (.var 58) (.var 0) (.let2
  (.add .w64) (.var 101) (.imm 1) (.let2 .xor (.var 59) (.imm 1) (.let1 .id (.var 0) (.let1 (.sext
  .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 194) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 159) (.var 0) (.jump 6 [(.var 10), (.var 19), (.var
  16), (.var 31), (.var 95), (.var 38), (.var 106)])))))))))))))))))))] (.let2 (.cmp .eq .w32)
  (.var 13) (.imm 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 12) (.imm 4) (.let2 (.add .w64) (.var
  176) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let1 (.trunc .w32) (.var 14) (.call 65
  [(.var 199), (.var 0), (.imm 0)] (.let2 (.add .w64) (.var 97) (.imm 1) (.jump 0 [(.var 0)])))))))
  (.let2 (.mul .w64) (.var 12) (.imm 4) (.let2 (.add .w64) (.var 176) (.var 0) (.store 4 (.var 82)
  (.var 0) (.jump 0 [(.var 96)]))))))))))] (.jnz (.var 153) (.group [(.jump 1 [])] (.let2 .and
  (.var 50) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 166) (.var 11) (.let1 (.neg .w32) (.imm 1) (.let1 (.trunc .w8) (.var 0) (.store 1 (.var 0)
  (.var 2) (.jump 0 []))))) (.let2 (.add .w64) (.var 166) (.var 11) (.let1 (.trunc .w8) (.imm 1)
  (.store 1 (.var 0) (.var 1) (.jump 0 [])))))))) (.jump 0 []))))))))))))))))] (.let2 (.cmp .ult
  .w32) (.var 94) (.var 144) (.jnz (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 28)
  (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 51) (.var 0) (.load
  4 (.var 0) (.group [(.let2 (.add .w64) (.var 5) (.imm 1) (.jump 1 [(.var 1), (.var 0)]))] (.let2
  (.cmp .ne .w32) (.var 0) (.var 45) (.jnz (.var 0) (.let2 (.lshr .w32) (.var 1) (.imm 1) (.let1
  .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 173) (.var 0) (.load 4
  (.var 0) (.group [(.jump 1 [(.var 0)])] (.let2 (.cmp .ugt .w32) (.var 0) (.var 11) (.jnz (.var 0)
  (.jump 0 [(.var 1)]) (.jump 0 [(.var 12)]))))))))) (.jump 0 [(.var 6)]))))))) (.jump 1 [(.var
  2)])))] (.jump 0 [(.imm 0), (.imm 0)])) (.jump 0 [(.var 95)]))))))))))))))))))))))] (.jnz (.var
  0) (.jump 0 [(.var 2), (.var 1), (.var 0)]) (.group [(.jump 1 [(.var 2), (.var 1), (.var 0)])]
  (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 4) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1)
  (.imm 4) (.let2 (.add .w64) (.var 33) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add
  .w64) (.var 160) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32)
  (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sge .w32) (.var 1) (.var 0) (.jnz (.var
  0) (.jump 1 [(.var 11), (.var 7), (.imm 1)]) (.let2 (.add .w64) (.var 11) (.imm 1) (.jump 0
  [(.var 0)]))))))))))))) (.jump 1 [(.var 1), (.var 3), (.var 2)])))] (.jump 0 [(.imm 2)])))))]
  (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 7) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1)
  (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add
  .w64) (.var 157) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32)
  (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sge .w32) (.var 1) (.var 0) (.jnz (.var
  0) (.jump 1 [(.var 11), (.var 7), (.imm 1)]) (.let2 (.add .w64) (.var 11) (.imm 1) (.jump 0
  [(.var 0)]))))))))))))) (.jump 1 [(.var 1), (.imm 0), (.imm 0)])))] (.jump 0 [(.var
  0)])))))))))))))))))))))))))))))))))))))))))))] (.let2 (.add .w64) (.var 7) (.imm 1) (.let2 (.cmp
  .ult .w64) (.var 0) (.var 29) (.jnz (.var 0) (.let2 (.mul .w64) (.var 9) (.imm 4) (.let2 (.add
  .w64) (.var 75) (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [])] (.let2 .and (.var 0) (.imm
  2147483648) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 14)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 81) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 120)
  (.var 0) (.jump 0 [])))))))) (.jump 0 [])))))))) (.jump 0 [])))))))))))))))))))))))) (.jump 1
  [(.var 7), (.var 6), (.var 5), (.var 4), (.var 3), (.var 2), (.var 1), (.var 9), (.imm 0), (.imm
  0), (.imm 0), (.imm 0), (.imm 0)])))] (.jump 0 [(.var 10), (.var 9), (.var 8), (.var 7), (.var
  5), (.var 4), (.var 2)]))) (.jump 1 [(.var 10), (.var 9), (.var 8), (.var 7), (.var 6), (.var 5),
  (.var 4), (.var 3), (.var 2), (.var 1), (.var 0)]))] (.jump 0 [(.var 37), (.var 34), (.var 33),
  (.var 6), (.var 18), (.var 18), (.var 18), (.var 0), (.imm 0), (.imm 0), (.imm
  1)])))))))))))))))))))))))))))))))))))) (.let2 (.add .w64) (.var 57) (.imm 168) (.store 8 (.var
  5) (.var 0) (.let2 (.add .w64) (.var 58) (.imm 152) (.store 8 (.var 9) (.var 0) (.let2 (.add
  .w64) (.var 59) (.imm 144) (.store 8 (.var 9) (.var 0) (.let2 (.add .w64) (.var 60) (.imm 792)
  (.store 8 (.var 7) (.var 0) (.let2 (.add .w64) (.var 61) (.imm 512) (.store 8 (.var 7) (.var 0)
  (.group [(.ret [(.imm 0)])] (.let2 (.add .w64) (.var 62) (.imm 520) (.load 8 (.var 0) (.let2
  (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 79 [(.var 65), (.var 9)] (.jump 0 []))
  (.let2 (.add .w64) (.var 65) (.imm 600) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.var 11)
  (.let2 (.add .w64) (.var 68) (.imm 600) (.store 8 (.var 1) (.var 0) (.jump 0
  [])))))))))))))))))))))))] (.jump 0 [(.var 46), (.var 44), (.var 34), (.var 4), (.var 2), (.var
  0), (.imm 0)]))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem ok_121 : UTblOkAt cecRawMod cecSigs 0 121 (.leaf uf_121) :=
  utbl_leaf_of_kissat_src (localIdx := 3) Kissat.NvCdcl.mem_of_PropSearch rfl rfl (by t_kernel_rfl)

end

end LeanQbe.T.Examples.Cec.NvTier2
