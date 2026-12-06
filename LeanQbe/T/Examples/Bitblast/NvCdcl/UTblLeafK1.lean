/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.NvCdcl.Sigs
import LeanQbe.T.FlatLemmas

/-!
# Bitblast+Kissat `UTbl` Leaf Certification Partition `K1`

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
/-- `UFlat` for `f64u_div` (id 6, `Src.Float64[6]`). -/
@[expose] def uf_6 : UFlat :=
(.let2 (.cmp .eq .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .eq .w64)
  (.var 1) (.imm 0) (.jnz (.var 0) (.ret [(.imm 9218868437227405312)]) (.let1 (.sext .w32 .w64)
  (.imm 52) (.let2 (.lshr .w64) (.var 4) (.var 0) (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.lshr
  .w64) (.var 5) (.var 0) (.group [(.group [(.group [(.group [(.group [(.group [(.group [(.let2
  (.add .w64) (.imm 1023) (.var 1) (.let2 (.add .w64) (.var 9) (.var 1) (.group [(.let2 (.cmp .ult
  .w64) (.var 0) (.imm 56) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var
  4) (.var 0) (.group [(.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2
  (.add .w64) (.var 7) (.imm 1) (.jump 1 [(.var 4), (.var 1), (.var 0)]))))] (.let2 (.cmp .uge .w64)
  (.var 4) (.var 12) (.jnz (.var 0) (.let2 (.sub .w64) (.var 5) (.var 13) (.let2 .or (.var 2) (.imm
  1) (.jump 0 [(.var 0), (.var 1)]))) (.jump 0 [(.var 1), (.var 5)])))))) (.group [(.let2 (.cmp .ule
  .w64) (.var 6) (.var 5) (.jnz (.var 0) (.let2 (.sub .w64) (.var 6) (.var 7) (.let2 (.add .w64)
  (.var 0) (.imm 1) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 56) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let2 (.shl .w64) (.imm 1) (.var 1) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 .and (.var 6)
  (.var 0) (.let2 (.lshr .w64) (.var 7) (.var 4) (.group [(.let2 .or (.var 1) (.var 0) (.call 1
  [(.imm 1), (.var 0)] (.ret [(.var 0)])))] (.let2 (.cmp .ne .w64) (.var 1) (.imm 0) (.jnz (.var 0)
  (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)])))))))))))) (.let2 (.sub .w64) (.var 7) (.var 6) (.call 1
  [(.var 0), (.var 2)] (.ret [(.var 0)])))))] (.let2 (.cmp .ne .w64) (.var 2) (.imm 0) (.jnz (.var
  0) (.let2 .or (.var 4) (.imm 1) (.jump 0 [(.var 0)])) (.jump 0 [(.var 4)]))))))] (.jump 0 [(.imm
  0), (.var 4), (.imm 0)]))))] (.let2 (.cmp .ult .w64) (.var 4) (.var 1) (.jnz (.var 0) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 6) (.var 0) (.group [(.jump 1 [(.var 2), (.var
  1), (.var 0)])] (.let2 (.cmp .ugt .w64) (.var 3) (.imm 0) (.jnz (.var 0) (.let2 (.sub .w64) (.var
  4) (.imm 1) (.jump 0 [(.var 0), (.var 7)])) (.let2 (.add .w64) (.var 6) (.imm 1) (.jump 0 [(.var
  5), (.var 0)]))))))) (.jump 0 [(.var 5), (.var 1), (.var 3)]))))] (.let2 (.cmp .eq .w64) (.var 7)
  (.imm 0) (.jnz (.var 0) (.call 0 [(.var 6)] (.let2 (.sub .w64) (.imm 52) (.var 0) (.let2 (.shl
  .w64) (.var 8) (.var 0) (.let2 (.add .w64) (.var 5) (.var 1) (.jump 0 [(.var 1), (.var 0)])))))
  (.jump 0 [(.var 6), (.var 2)]))))] (.let2 (.cmp .eq .w64) (.var 6) (.imm 0) (.jnz (.var 0) (.call
  0 [(.var 4)] (.let2 (.sub .w64) (.imm 52) (.var 0) (.let2 (.shl .w64) (.var 6) (.var 0) (.group
  [(.jump 1 [(.var 2), (.var 1), (.var 0)])] (.let2 (.cmp .uge .w64) (.var 5) (.var 1) (.jnz (.var
  0) (.let2 (.sub .w64) (.var 6) (.var 2) (.jump 0 [(.var 0), (.imm 0)])) (.let2 (.sub .w64) (.var
  2) (.var 6) (.jump 0 [(.imm 0), (.var 0)])))))))) (.jump 0 [(.var 4), (.var 2), (.imm 0)]))))]
  (.let2 (.cmp .eq .w64) (.var 3) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.var
  4)]))))] (.let2 (.cmp .eq .w64) (.var 4) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0
  [(.var 5)]))))] (.let2 (.cmp .eq .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 .and
  (.var 11) (.var 0) (.jump 0 [(.var 0)]))))) (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64)
  (.imm 1) (.var 0) (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2
  (.sub .w64) (.var 0) (.imm 1) (.let2 .and (.var 13) (.var 0) (.let2 .or (.var 4) (.var 0) (.jump 0
  [(.var 0)])))))))))))] (.let2 (.cmp .eq .w64) (.var 2) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32
  .w64) (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2
  .and (.var 11) (.var 0) (.jump 0 [(.var 0)]))))) (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl
  .w64) (.imm 1) (.var 0) (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0)
  (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 .and (.var 13) (.var 0) (.let2 .or (.var 4) (.var 0)
  (.jump 0 [(.var 0)])))))))))))))))))))

theorem ok_6 : UTblOkAt kbRawMod kbSigs 0 6 (.leaf uf_6) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 6)
      Kissat.NvCdcl.mem_of_Float64 rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_reduce_delay` (id 89, `Src.Tiers[12]`). -/
@[expose] def uf_89 : UFlat :=
(.let2 (.cmp .uge .w64) (.var 0) (.imm 4) (.jnz (.var 0) (.ret []) (.call 78 [(.var 2)] (.let2 (.sub
  .w64) (.var 2) (.imm 2304) (.let2 (.add .w64) (.imm 20) (.var 2) (.let2 (.mul .w64) (.var 0) (.imm
  8) (.let2 (.add .w64) (.var 2) (.var 0) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.lshr .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.imm 20) (.var 8) (.let2 (.mul .w64) (.var 0)
  (.imm 8) (.let2 (.add .w64) (.var 8) (.var 0) (.store 8 (.var 3) (.var 0) (.let2 (.add .w64) (.imm
  16) (.var 11) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 11) (.var 0) (.store 8
  (.var 6) (.var 0) (.ret [])))))))))))))))))))

theorem ok_89 : UTblOkAt kbRawMod kbSigs 0 89 (.leaf uf_89) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 12)
      Kissat.NvCdcl.mem_of_Tiers rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_decision_rate_allow` (id 94, `Src.Tiers[17]`). -/
@[expose] def uf_94 : UFlat :=
(.call 78 [(.var 0)] (.let2 (.sub .w64) (.var 0) (.imm 2304) (.let2 (.mul .w64) (.imm 1) (.imm 8)
  (.let2 (.add .w64) (.var 1) (.var 0) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 63) (.let2
  (.lshr .w64) (.var 1) (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret
  [(.imm 1)]) (.group [(.let2 (.add .w64) (.imm 4) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 8)
  (.let2 (.add .w64) (.var 9) (.var 0) (.load 8 (.var 0) (.let2 (.add .w64) (.imm 6) (.var 4) (.let2
  (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 13) (.var 0) (.load 8 (.var 0) (.group
  [(.let2 (.cmp .ult .w64) (.var 0) (.imm 4621819117588971520) (.ret [(.var 0)]))] (.let2 (.cmp .ne
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 4 [(.imm 4607182418800017408), (.var 1)] (.let2
  (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 1)]) (.call 6 [(.var 7), (.var 1)]
  (.jump 0 [(.var 0)]))))) (.jump 0 [(.var 5)]))))))))))))] (.let2 (.add .w64) (.var 7) (.imm 552)
  (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 1)])
  (.jump 0 [(.imm 0)])))))))))))))))

theorem ok_94 : UTblOkAt kbRawMod kbSigs 0 94 (.leaf uf_94) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 17)
      Kissat.NvCdcl.mem_of_Tiers rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_flush_binary_watches_range` (id 132, `Src.Collect[1]`). -/
@[expose] def uf_132 : UFlat :=
(.let2 (.add .w64) (.var 1) (.imm 776) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 5) (.imm 64) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 7) (.imm 80) (.load 8 (.var 0) (.let2 (.add .w64) (.var 9) (.imm 104) (.load 8 (.var
  0) (.let2 (.add .w64) (.var 11) (.imm 120) (.load 8 (.var 0) (.let2 (.add .w64) (.var 13) (.imm
  408) (.load 8 (.var 0) (.let2 (.add .w64) (.var 15) (.imm 152) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 17) (.imm 144) (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 2) (.var 0) (.group
  [(.let2 (.cmp .ult .w64) (.var 0) (.var 16) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4)
  (.let2 (.add .w64) (.var 8) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var
  3) (.imm 1) (.jump 0 [(.var 0)]))))) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 18) (.jnz
  (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 2) (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 16) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 8) (.var 0) (.let2 (.add .w64) (.var 0)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.load 4 (.var
  0) (.let1 .id (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 15) (.imm 1) (.jump 0 [(.var 0)])) (.group [(.let2 (.add .w64) (.var 9) (.var 2) (.group
  [(.let2 (.cmp .ult .w64) (.var 1) (.var 2) (.jnz (.var 0) (.let2 (.mul .w64) (.var 2) (.imm 4)
  (.let2 (.add .w64) (.var 31) (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [(.var 1), (.var 0)])]
  (.let2 .and (.var 0) (.imm 2147483648) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0)
  (.let2 .and (.var 2) (.imm 2147483647) (.group [(.group [(.let2 (.add .w64) (.var 10) (.imm 1)
  (.jump 2 [(.var 0), (.var 1)]))] (.group [(.group [(.jump 2 [(.var 8)])] (.let1 .id (.var 1)
  (.let2 (.cmp .ult .w64) (.var 28) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 52) (.imm 504)
  (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 55) (.imm 504) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 (.add .w64)
  (.var 58) (.imm 504) (.store 8 (.var 1) (.var 0) (.jump 0 [])))))) (.jump 0 []))))) (.jump 0
  [])))))] (.jnz (.var 11) (.jump 0 []) (.jnz (.var 0) (.jump 0 []) (.group [(.jump 2 [(.var 0)])]
  (.jnz (.var 11) (.jump 0 [(.var 8)]) (.group [(.jump 1 [(.var 0)])] (.group [(.group [(.let2 (.mul
  .w64) (.var 8) (.imm 4) (.let2 (.add .w64) (.var 38) (.var 0) (.store 4 (.var 6) (.var 0) (.let2
  (.add .w64) (.var 10) (.imm 1) (.jump 2 [(.var 0)])))))] (.let1 .id (.var 1) (.let2 (.cmp .ult
  .w64) (.var 0) (.var 46) (.jnz (.var 0) (.let1 .id (.var 3) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 39) (.var 0) (.let1 (.trunc .w32) (.var 32) (.store 4 (.var 0) (.var 1)
  (.jump 0 [])))))) (.jump 0 [])))))] (.let1 .id (.var 1) (.let2 (.cmp .ult .w64) (.var 0) (.var 46)
  (.jnz (.var 0) (.let1 .id (.var 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  39) (.var 0) (.load 4 (.var 0) (.let1 (.trunc .w32) (.var 33) (.let2 (.cmp .eq .w32) (.var 1)
  (.var 0) (.jnz (.var 0) (.group [(.jump 2 [(.var 16)])] (.let1 .id (.var 9) (.let2 (.cmp .ult
  .w64) (.var 36) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 60) (.imm 504) (.load 8 (.var 0)
  (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 63) (.imm 504)
  (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 66) (.imm 504)
  (.store 8 (.var 1) (.var 0) (.jump 0 [])))))) (.jump 0 []))))) (.jump 0 []))))) (.jump 0
  [])))))))) (.jump 0 []))))))))))))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 45)
  (.jnz (.var 0) (.let2 (.lshr .w32) (.var 2) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 45) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var
  0) (.imm 0) (.jnz (.var 0) (.let1 .id (.var 8) (.let2 (.add .w64) (.var 51) (.var 0) (.load 1
  (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32)
  (.var 1) (.let2 (.cmp .sgt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jnz (.var
  44) (.let1 .id (.var 15) (.let2 (.add .w64) (.var 58) (.var 0) (.load 1 (.var 0) (.let1 (.trunc
  .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .slt
  .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)]))))))))) (.jump 0
  [(.imm 0)])))))))))) (.jump 0 [(.imm 0)])))))))) (.jump 0 [(.imm 0)])))))) (.group [(.let2 (.add
  .w64) (.var 8) (.imm 2) (.jump 1 [(.var 0), (.var 1)]))] (.let2 (.add .w64) (.var 7) (.imm 1)
  (.let2 (.cmp .ult .w64) (.var 0) (.var 9) (.jnz (.var 0) (.let2 (.add .w64) (.var 9) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 39) (.var 0) (.load 4 (.var 0)
  (.group [(.jump 1 [(.var 0)])] (.jnz (.var 15) (.jump 0 [(.var 12)]) (.let2 (.cmp .ugt .w64) (.var
  53) (.imm 0) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.cmp .ult .w64) (.var 0) (.var 55) (.jnz
  (.var 0) (.let2 (.mul .w64) (.var 15) (.imm 4) (.let2 (.add .w64) (.var 45) (.var 0) (.store 4
  (.var 13) (.var 0) (.let2 (.add .w64) (.var 17) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 48) (.var 0) (.store 4 (.var 8) (.var 0) (.let2 (.add .w64) (.var 20)
  (.imm 2) (.jump 0 [(.var 0)]))))))))) (.jump 0 [(.var 15)])))) (.jump 0 [(.var 13)])))))))))
  (.jump 0 [(.var 8)])))))))))))) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 4) (.jnz (.var 0)
  (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 33) (.var 0) (.store 4 (.imm
  4294967295) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0)]))))) (.let1 (.sext
  .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 23) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 38) (.var 0) (.let2 (.sub .w64)
  (.var 8) (.var 20) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 2) (.let2 (.add .w64)
  (.var 52) (.imm 464) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 14) (.var 12) (.let2 (.add .w64)
  (.var 1) (.var 0) (.let2 (.add .w64) (.var 56) (.imm 464) (.store 8 (.var 1) (.var 0) (.let2 (.add
  .w64) (.var 34) (.imm 1) (.jump 3 [(.var 0)]))))))))))))))))))] (.jump 0 [(.var 1)]))))] (.jump 0
  [(.var 10), (.var 10)])))] (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64) (.var 16) (.var
  0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.load 4 (.var 0)
  (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 37) (.var 21)
  (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8
  .w32) (.var 1) (.let2 (.cmp .sgt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jnz
  (.var 30) (.let2 (.add .w64) (.var 43) (.var 27) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0)
  (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .slt .w32) (.var 1)
  (.var 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)])))))))) (.jump 0 [(.imm
  0)]))))))))) (.jump 0 [(.imm 0)])))))))))))))))))))))))) (.group [(.ret [])] (.group [(.let2 (.add
  .w64) (.var 24) (.imm 464) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 27) (.imm 56) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 3) (.let2 (.cmp .uge
  .w64) (.var 3) (.var 0) (.jnz (.var 0) (.call 46 [(.var 31)] (.jump 1 [])) (.jump 1 [])))))))))]
  (.let2 (.add .w64) (.var 24) (.imm 56) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm
  262144) (.jnz (.var 0) (.jump 0 []) (.let2 (.add .w64) (.var 27) (.imm 56) (.load 8 (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 30) (.imm 40) (.load 8 (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 3) (.let2 (.cmp .uge .w64) (.var 3) (.var 0) (.jnz (.var 0)
  (.jump 0 []) (.jump 1 [])))))))))))))))))] (.jump 0 [(.imm 0)]))))] (.jump 0 [(.imm
  0)])))))))))))))))))))))

theorem ok_132 : UTblOkAt kbRawMod kbSigs 0 132 (.leaf uf_132) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 1)
      Kissat.NvCdcl.mem_of_Collect rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_rewatch_clauses_range` (id 133, `Src.Collect[2]`). -/
@[expose] def uf_133 : UFlat :=
(.let2 (.add .w64) (.var 2) (.imm 112) (.load 8 (.var 0) (.let2 (.add .w64) (.var 4) (.imm 64)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 6) (.imm 80) (.load 8 (.var 0) (.group [(.let2 (.cmp
  .ult .w64) (.var 0) (.var 7) (.jnz (.var 0) (.let2 (.add .w64) (.var 1) (.imm 2) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 8) (.var 0) (.load 4 (.var 0) (.group [(.let2
  (.add .w64) (.var 5) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 12)
  (.var 0) (.store 4 (.imm 2) (.var 0) (.let2 (.add .w64) (.var 8) (.imm 3) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 12)
  (.imm 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0) (.load 4 (.var
  0) (.group [(.let2 (.add .w64) (.var 25) (.imm 760) (.store 8 (.imm 1) (.var 0) (.ret [(.imm
  0)])))] (.let2 .and (.var 0) (.imm 2147483647) (.let1 (.trunc .w32) (.var 17) (.call 48 [(.var
  27), (.var 6), (.var 1), (.var 0), (.imm 2)] (.jnz (.var 0) (.let2 .and (.var 7) (.imm 2147483647)
  (.let1 (.trunc .w32) (.var 20) (.call 48 [(.var 30), (.var 5), (.var 1), (.var 0), (.imm 2)] (.jnz
  (.var 0) (.let2 (.add .w64) (.var 22) (.imm 3) (.let1 .id (.var 18) (.let2 (.add .w64) (.var 1)
  (.var 0) (.jump 2 [(.var 0)])))) (.jump 0 []))))) (.jump 0 []))))))))))))))))))] (.let2 (.cmp .uge
  .w32) (.var 0) (.imm 3) (.jnz (.var 0) (.let2 (.add .w64) (.var 6) (.imm 3) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 13) (.var 0) (.load 4 (.var 0) (.call 131 [(.var 13),
  (.var 11), (.var 0)] (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 9) (.jnz (.var 0) (.let2
  (.add .w64) (.var 15) (.imm 3) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 1) (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0) (.load 4 (.var 0) (.call 131
  [(.var 24), (.var 22), (.var 0)] (.group [(.let2 (.add .w32) (.var 10) (.imm 1) (.jump 1 [(.var
  2), (.var 1), (.var 0)]))] (.let2 (.cmp .ugt .w64) (.var 0) (.var 9) (.jnz (.var 0) (.jump 0
  [(.var 9), (.var 1)]) (.jump 0 [(.var 11), (.var 10)]))))))))))) (.group [(.let2 (.add .w64) (.var
  15) (.imm 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 22) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 23) (.var 0) (.load 1 (.var 0) (.let1
  (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2
  (.cmp .sge .w32) (.var 1) (.var 0) (.group [(.group [(.jump 4 [])] (.let2 (.cmp .ne .w32) (.var 0)
  (.imm 1) (.jnz (.var 0) (.let2 (.add .w64) (.var 29) (.imm 4) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 36) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 33) (.imm 4)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 40) (.var 0) (.let2 (.add .w64)
  (.var 36) (.imm 3) (.let1 .id (.var 9) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 45) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var
  6) (.let2 (.add .w64) (.var 42) (.imm 3) (.let1 .id (.var 15) (.let2 (.add .w64) (.var 1) (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 51) (.var 0) (.store 4 (.var 14)
  (.var 0) (.jump 0 []))))))))))))))))))))) (.jump 0 []))))] (.group [(.let2 (.add .w64) (.var 26)
  (.imm 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 33) (.var 0) (.load 4 (.var
  0) (.call 131 [(.var 33), (.var 31), (.var 0)] (.group [(.jump 2 [(.var 2), (.var 1)])] (.group
  [(.let2 (.cmp .ult .w32) (.var 2) (.var 29) (.jnz (.var 0) (.let2 (.add .w64) (.var 35) (.imm 3)
  (.let1 .id (.var 4) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 44) (.var 0) (.load 4 (.var 0) (.group [(.call 131 [(.var 44), (.var 42),
  (.var 0)] (.group [(.let2 (.add .w32) (.var 12) (.imm 1) (.jump 2 [(.var 0), (.var 2), (.var
  1)]))] (.let2 (.cmp .ugt .w64) (.var 0) (.var 8) (.jnz (.var 0) (.jump 0 [(.var 11), (.var 1)])
  (.jump 0 [(.var 10), (.var 9)])))))] (.jnz (.var 15) (.let1 .id (.var 0) (.let2 (.add .w64) (.var
  45) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1)
  (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sge .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 2
  [(.var 16), (.var 16), (.var 14)]) (.jump 0 []))))))))) (.jump 0 []))))))))) (.jump 1 [(.var 3),
  (.var 2), (.var 1)])))] (.jump 0 [(.imm 2), (.imm 1), (.var 0)]))))))))] (.jnz (.var 0) (.let2
  (.add .w64) (.var 26) (.imm 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 33)
  (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 34) (.var 0) (.load 1
  (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32)
  (.var 1) (.let2 (.cmp .slt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 []) (.jump 1 [(.var
  23), (.imm 1)]))))))))))))) (.jump 0 [])))))))))))))))] (.let2 (.cmp .ne .w32) (.var 3) (.imm 0)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 16) (.imm 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 23) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 20) (.imm 3) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0) (.let2 (.add .w64) (.var 23)
  (.imm 3) (.let1 .id (.var 12) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 6)
  (.let2 (.add .w64) (.var 29) (.imm 3) (.let1 .id (.var 18) (.let2 (.add .w64) (.var 1) (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 38) (.var 0) (.store 4 (.var 14)
  (.var 0) (.jump 0 []))))))))))))))))))))) (.jump 0 []))))))] (.jump 0 [(.imm 0), (.var 0), (.imm
  1)]))))))) (.jump 0 [])))))))) (.ret [(.imm 1)])))] (.jump 0 [(.var 7)]))))))))

theorem ok_133 : UTblOkAt kbRawMod kbSigs 0 133 (.leaf uf_133) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 2)
      Kissat.NvCdcl.mem_of_Collect rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_sparse_sweep_clause` (id 141, `Src.Collect[10]`). -/
@[expose] def uf_141 : UFlat :=
(.let2 (.add .w64) (.var 4) (.imm 112) (.load 8 (.var 0) (.let2 (.add .w64) (.var 6) (.imm 64)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 800) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 10) (.imm 80) (.load 8 (.var 0) (.let2 (.add .w64) (.var 12) (.imm 776) (.load 8 (.var 0)
  (.let2 (.mul .w64) (.var 13) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.load 4 (.var 0)
  (.let2 .and (.var 0) (.imm 4194304) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.let2 (.mul .w64)
  (.var 18) (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0)
  (.imm 2097152) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.group [(.let2 (.cmp .ult .w32) (.var 0)
  (.var 23) (.jnz (.var 0) (.let2 (.add .w64) (.var 26) (.imm 3) (.let1 .id (.var 2) (.let2 (.add
  .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 25) (.var 0)
  (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.group [(.let2 (.add .w32) (.var 9) (.imm
  1) (.jump 1 [(.var 1), (.var 0)]))] (.group [(.group [(.let2 (.add .w64) (.var 32) (.imm 3) (.let1
  .id (.var 10) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 32) (.var 0) (.store 4 (.var 6) (.var 0) (.let2 (.add .w32) (.var 14) (.imm 1)
  (.jump 2 [(.var 0)]))))))))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 21) (.jnz
  (.var 0) (.jnz (.var 17) (.jnz (.var 12) (.jump 0 []) (.let1 .id (.var 2) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1)
  (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 4294967295)]) (.jump 0
  []))))))))) (.jump 0 [])) (.jump 0 [])))))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0)
  (.var 21) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 26) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0)
  (.let1 .id (.var 8) (.let2 (.add .w64) (.var 34) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8)
  (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .ne .w32)
  (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.var 15) (.let2 (.add .w64) (.var 41) (.var 0) (.load
  1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32)
  (.var 1) (.let2 (.cmp .sgt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.ret [(.imm 4294967295)])
  (.jump 1 [(.var 30)]))))))))) (.jump 0 []))))))))) (.jump 0 []))))))) (.jump 0 [])))))))))))))
  (.let2 (.cmp .eq .w32) (.var 2) (.imm 0) (.jnz (.var 0) (.group [(.ret [(.imm 4294967294)])]
  (.let2 (.add .w64) (.var 28) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.call 70 [(.var 31), (.imm 0)] (.jump 0 [])) (.jump 0 [])))))) (.let2 (.cmp .eq
  .w32) (.var 3) (.imm 1) (.jnz (.var 0) (.let2 (.add .w64) (.var 27) (.imm 3) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 25) (.var 0) (.load 4 (.var 0) (.group [(.let1 .id
  (.var 0) (.let2 (.add .w64) (.var 26) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0)
  (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .slt .w32) (.var 1)
  (.var 0) (.jnz (.var 0) (.ret [(.imm 4294967294)]) (.let1 .id (.var 7) (.let2 (.add .w64) (.var
  33) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1)
  (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.call 66
  [(.var 47), (.var 14), (.imm 4294967295), (.imm 0)] (.ret [(.imm 1)])) (.ret [(.imm
  4294967295)])))))))))))))))))] (.let2 (.add .w64) (.var 33) (.imm 160) (.load 8 (.var 0) (.let2
  (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 70 [(.var 36), (.imm 0)] (.jump 0 []))
  (.jump 0 [])))))))))) (.let2 (.cmp .eq .w32) (.var 4) (.imm 2) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 28) (.imm 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 26) (.var 0)
  (.load 4 (.var 0) (.let2 (.add .w64) (.var 32) (.imm 4) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 30) (.var 0) (.load 4 (.var 0) (.group [(.let2 .and (.var 0) (.imm
  2147483647) (.let2 .or (.var 0) (.imm 2147483648) (.let2 .and (.var 6) (.imm 2147483647) (.let2
  .or (.var 0) (.imm 2147483648) (.call 50 [(.var 42), (.var 8), (.var 2), (.imm 0), (.imm 1)] (.jnz
  (.var 0) (.call 50 [(.var 43), (.var 5), (.var 1), (.imm 0), (.imm 1)] (.jnz (.var 0) (.let2 (.add
  .w64) (.var 44) (.imm 504) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add
  .w64) (.var 47) (.imm 504) (.store 8 (.var 1) (.var 0) (.ret [(.imm 4294967295)])))))) (.call 51
  [(.var 44), (.var 10), (.imm 1)] (.group [(.let2 (.add .w64) (.var 44) (.imm 760) (.store 8 (.imm
  1) (.var 0) (.ret [(.imm 4294967293)])))] (.let2 (.add .w64) (.var 44) (.imm 160) (.load 8 (.var
  0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 70 [(.var 47), (.imm 0)] (.jump
  0 [])) (.jump 0 []))))))))) (.group [(.let2 (.add .w64) (.var 43) (.imm 760) (.store 8 (.imm 1)
  (.var 0) (.ret [(.imm 4294967293)])))] (.let2 (.add .w64) (.var 43) (.imm 160) (.load 8 (.var 0)
  (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 70 [(.var 46), (.imm 0)] (.jump 0
  [])) (.jump 0 []))))))))))))] (.jnz (.var 14) (.let2 (.add .w64) (.var 38) (.imm 88) (.load 8
  (.var 0) (.group [(.jump 1 [])] (.group [(.group [(.jump 2 [])] (.let2 (.lshr .w32) (.var 2) (.imm
  1) (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 28) (.jnz (.var 0) (.let2 (.lshr
  .w32) (.var 5) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 6) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.cmp .eq .w64) (.var 0)
  (.var 48) (.jnz (.var 0) (.let2 (.lshr .w32) (.var 12) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 13) (.var 0) (.let2 .and (.var 20) (.imm
  2147483647) (.let2 .or (.var 0) (.imm 2147483648) (.store 4 (.var 0) (.var 2) (.jump 0 []))))))))
  (.jump 0 []))))))))) (.jump 0 []))))))] (.let2 (.lshr .w32) (.var 6) (.imm 1) (.let1 .id (.var 0)
  (.let2 (.cmp .ult .w64) (.var 0) (.var 28) (.jnz (.var 0) (.let2 (.lshr .w32) (.var 9) (.imm 1)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0)
  (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.var 48) (.jnz (.var 0)
  (.let2 (.lshr .w32) (.var 16) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 13) (.var 0) (.let2 .and (.var 16) (.imm 2147483647) (.let2 .or (.var 0)
  (.imm 2147483648) (.store 4 (.var 0) (.var 2) (.jump 1 [])))))))) (.jump 0 []))))))))) (.jump 0
  []))))))))) (.jump 0 []))))))))))) (.let1 .id (.var 5) (.ret [(.var 0)]))))))))))] (.jump 0 [(.imm
  0), (.imm 0)]))))))))))))))))))))))

theorem ok_141 : UTblOkAt kbRawMod kbSigs 0 141 (.leaf uf_141) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 10)
      Kissat.NvCdcl.mem_of_Collect rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_sparse_collect_impl` (id 146, `Src.Collect[15]`). -/
@[expose] def uf_146 : UFlat :=
(.let2 (.add .w64) (.var 1) (.imm 112) (.load 8 (.var 0) (.let2 (.add .w64) (.var 3) (.imm 64)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 5) (.imm 88) (.load 8 (.var 0) (.let2 (.add .w64) (.var
  7) (.imm 776) (.load 8 (.var 0) (.let2 (.add .w64) (.var 9) (.imm 48) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 11) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0)
  (.group [(.call 132 [(.var 17), (.var 2)] (.group [(.group [(.let2 (.add .w64) (.var 26) (.imm 48)
  (.store 8 (.var 7) (.var 0) (.let2 (.add .w64) (.var 27) (.imm 472) (.store 8 (.var 11) (.var 0)
  (.let2 (.add .w64) (.var 28) (.imm 488) (.store 8 (.var 7) (.var 0) (.let2 (.add .w64) (.var 29)
  (.imm 496) (.store 8 (.var 7) (.var 0) (.let2 (.add .w64) (.var 30) (.imm 936) (.load 8 (.var 0)
  (.group [(.let2 (.cmp .ult .w64) (.var 0) (.imm 16) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1)
  (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add
  .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0)]))))) (.jnz (.var 9) (.ret [(.imm 2)]) (.let2 (.add
  .w64) (.var 34) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var
  0) (.ret [(.imm 3)]) (.call 133 [(.var 37), (.var 22), (.var 17)] (.jnz (.var 0) (.group [(.ret
  [(.var 0)])] (.jnz (.var 12) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)]))) (.ret [(.imm
  3)]))))))))))] (.jump 0 [(.imm 0)]))))))))))))] (.group [(.let2 (.add .w64) (.var 26) (.imm 480)
  (.store 8 (.var 6) (.var 0) (.group [(.jump 2 [])] (.jnz (.var 9) (.jump 0 []) (.let2 (.cmp .ult
  .w64) (.var 6) (.var 7) (.jnz (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 9) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 1) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 29) (.var 0) (.load 4 (.var 0) (.let2 (.mul .w64) (.var 5) (.imm 4) (.let2 (.add .w64)
  (.var 32) (.var 0) (.let2 (.mul .w64) (.var 7) (.imm 4) (.let2 (.add .w64) (.var 34) (.var 0)
  (.load 4 (.var 0) (.let1 (.not .w32) (.imm 2097152) (.let2 .and (.var 1) (.var 0) (.store 4 (.var
  0) (.var 5) (.let2 (.add .w64) (.var 12) (.imm 3) (.let1 .id (.var 8) (.let2 (.add .w64) (.var 1)
  (.var 0) (.jump 0 [(.var 0)])))))))))))))))) (.jump 1 [])))] (.jump 0 [(.var 7)])) (.jump 0
  [])))))))] (.jnz (.var 1) (.jump 0 []) (.let2 (.add .w64) (.var 26) (.imm 760) (.load 8 (.var 0)
  (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jnz (.var 5) (.let2 (.cmp .ult .w64)
  (.var 8) (.var 9) (.jnz (.var 0) (.call 145 [(.var 30), (.var 9), (.var 10)] (.jump 1 [])) (.jump
  0 []))) (.jump 0 [])) (.jump 0 []))))))))] (.group [(.let2 (.cmp .ult .w64) (.var 6) (.var 14)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 7) (.imm 3) (.let2 (.cmp .ugt .w64) (.var 0) (.var 16)
  (.jnz (.var 0) (.jump 1 [(.var 10), (.var 9), (.var 8), (.var 7), (.var 6), (.var 5), (.var 4),
  (.imm 0), (.var 3)]) (.let2 (.mul .w64) (.var 9) (.imm 4) (.let2 (.add .w64) (.var 26) (.var 0)
  (.load 4 (.var 0) (.let2 (.add .w64) (.var 12) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 30) (.var 0) (.load 4 (.var 0) (.let1 (.trunc .w32) (.var 16) (.call 42
  [(.var 36), (.var 0)] (.let1 .id (.var 0) (.let2 .and (.var 7) (.imm 524288) (.let2 (.cmp .ne
  .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.var 22), (.var 2), (.var 20), (.var 19), (.var
  18), (.var 17), (.var 16), (.var 15)]) (.let2 (.cmp .ult .w32) (.var 5) (.imm 3) (.jnz (.var 0)
  (.jump 0 [(.var 23), (.var 3), (.var 21), (.var 20), (.var 19), (.var 18), (.var 17), (.var 16)])
  (.let2 (.add .w64) (.var 22) (.imm 3) (.let1 .id (.var 7) (.let2 (.add .w64) (.var 1) (.var 0)
  (.let2 (.cmp .ugt .w64) (.var 0) (.var 33) (.jnz (.var 0) (.jump 0 [(.var 27), (.var 7), (.var
  25), (.var 24), (.var 23), (.var 22), (.var 21), (.var 20)]) (.call 141 [(.var 45), (.var 26),
  (.var 25), (.var 10), (.var 27)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 4294967294) (.jnz (.var 0)
  (.jump 1 [(.var 29), (.var 28), (.var 27), (.var 26), (.var 25), (.var 24), (.var 23), (.imm 1),
  (.var 22)]) (.let2 (.cmp .eq .w64) (.var 1) (.imm 4294967293) (.jnz (.var 0) (.jump 1 [(.var 30),
  (.var 29), (.var 28), (.var 27), (.var 26), (.var 25), (.var 24), (.imm 0), (.var 23)]) (.let2
  (.cmp .eq .w64) (.var 2) (.imm 1) (.jnz (.var 0) (.let2 (.add .w64) (.var 49) (.imm 160) (.load 8
  (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jump 0 [(.var 0), (.var 14), (.var 32), (.var
  31), (.var 30), (.var 29), (.var 28), (.imm 1)])))) (.let2 (.cmp .eq .w64) (.var 3) (.imm
  4294967295) (.jnz (.var 0) (.let2 (.add .w64) (.var 50) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp
  .eq .w64) (.var 0) (.imm 0) (.jump 0 [(.var 0), (.var 15), (.var 33), (.var 32), (.var 31), (.var
  30), (.var 29), (.var 28)])))) (.let1 (.trunc .w32) (.var 4) (.let2 .or (.imm 8388608) (.imm
  2097152) (.let1 (.not .w32) (.var 0) (.let2 .and (.var 22) (.var 0) (.let2 (.mul .w64) (.var 34)
  (.imm 4) (.let2 (.add .w64) (.var 52) (.var 0) (.store 4 (.var 2) (.var 0) (.let2 (.add .w64)
  (.var 36) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 55) (.var 0)
  (.store 4 (.imm 2) (.var 0) (.let2 (.add .w64) (.var 39) (.imm 2) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 58) (.var 0) (.store 4 (.var 11) (.var 0) (.group [(.group
  [(.let2 (.add .w64) (.var 46) (.imm 3) (.let1 .id (.var 16) (.let2 (.add .w64) (.var 1) (.var 0)
  (.jump 2 [(.var 51), (.var 31), (.var 0), (.var 6), (.var 5), (.var 4), (.var 3), (.var 44)]))))]
  (.let2 .and (.var 31) (.imm 4194304) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0)
  (.group [(.let2 (.add .w64) (.var 42) (.imm 1) (.jump 1 [(.var 1), (.var 44), (.var 0), (.var
  42)]))] (.let2 (.cmp .eq .w64) (.var 43) (.imm 4294967295) (.jnz (.var 0) (.jump 0 [(.var 45)])
  (.jump 0 [(.var 44)])))) (.group [(.let2 (.add .w64) (.var 43) (.imm 1) (.jump 1 [(.var 45), (.var
  0), (.var 43), (.var 1)]))] (.let2 (.cmp .ne .w64) (.var 43) (.imm 4294967295) (.jnz (.var 0)
  (.jump 0 [(.imm 1)]) (.jump 0 [(.var 41)]))))))))] (.let2 .and (.var 31) (.imm 2097152) (.let2
  (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.jump 1 [])] (.group [(.let2 (.cmp .ult
  .w32) (.var 0) (.var 14) (.jnz (.var 0) (.let2 (.add .w64) (.var 46) (.imm 3) (.let1 .id (.var 2)
  (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  67) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.group [(.let2 (.add .w32)
  (.var 8) (.imm 1) (.jump 1 [(.var 0)]))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0)
  (.var 65) (.jnz (.var 0) (.let1 .id (.var 3) (.let2 (.add .w64) (.var 71) (.var 0) (.load 1 (.var
  0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1)
  (.let2 (.cmp .sgt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.var 9) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 77) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0)
  (.let2 (.cmp .eq .w64) (.var 0) (.var 68) (.jnz (.var 0) (.let1 .id (.var 15) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 83) (.var 0) (.let1 (.trunc .w32) (.var 71) (.store 4
  (.var 0) (.var 1) (.group [(.jump 3 [(.var 27)])] (.jnz (.var 74) (.jump 0 []) (.group [(.let2
  (.mul .w64) (.var 72) (.imm 4) (.let2 (.add .w64) (.var 90) (.var 0) (.let2 .or (.var 40) (.imm
  2097152) (.store 4 (.var 0) (.var 1) (.jump 1 [])))))] (.let2 (.cmp .ne .w64) (.var 71) (.imm
  4294967295) (.jnz (.var 0) (.jump 0 []) (.let2 .and (.var 62) (.imm 4194304) (.let2 (.cmp .ne
  .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.jump 1 [])))))))))))))) (.jump 0 []))))))))
  (.jump 0 []))))))))) (.jump 0 [])))))))))))) (.jump 1 [(.var 1)])))] (.jump 0 [(.imm 0)]))) (.jump
  0 [])))))))))))))))))))))))))))))))))))))))))))))))))))) (.jump 1 [(.var 8), (.var 7), (.var 6),
  (.var 5), (.var 4), (.var 3), (.var 2), (.imm 0), (.var 1)])))] (.jump 0 [(.var 3), (.var 2),
  (.var 2), (.imm 4294967295), (.var 1), (.imm 0), (.imm 0), (.imm 0)]))))] (.group [(.let2 (.add
  .w64) (.var 14) (.imm 480) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var
  0) (.let2 (.add .w64) (.var 17) (.imm 480) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 0)
  (.var 8) (.jnz (.var 0) (.let2 (.add .w64) (.var 20) (.imm 480) (.load 8 (.var 0) (.group [(.group
  [(.jump 3 [(.var 2), (.var 1), (.var 0)])] (.jnz (.var 0) (.let2 (.cmp .eq .w64) (.var 3) (.var 4)
  (.jnz (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 6) (.jnz (.var 0) (.let2 (.mul
  .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0) (.load 4 (.var 0) (.let1 (.trunc
  .w32) (.var 4) (.call 42 [(.var 33), (.var 0)] (.let1 .id (.var 0) (.group [(.jump 1 [(.var 0)])]
  (.let2 .and (.var 3) (.imm 2097152) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2
  (.mul .w64) (.var 9) (.imm 4) (.let2 (.add .w64) (.var 35) (.var 0) (.let1 (.not .w32) (.imm
  2097152) (.let2 .and (.var 8) (.var 0) (.store 4 (.var 0) (.var 2) (.jump 0 [])))))) (.jump 0
  []))))))))))) (.jump 1 [(.var 7), (.var 5), (.var 4)])))] (.jump 0 [(.imm 0)])) (.jump 0 [(.imm
  0), (.imm 0), (.imm 0)]))) (.jump 0 [(.imm 0), (.imm 0), (.imm 0)])))] (.group [(.let2 (.cmp .ult
  .w64) (.var 2) (.var 3) (.jnz (.var 0) (.let2 (.add .w64) (.var 3) (.imm 3) (.let2 (.cmp .ugt
  .w64) (.var 0) (.var 5) (.jnz (.var 0) (.jump 1 [(.var 5), (.var 4), (.var 3), (.imm 0)]) (.let2
  (.mul .w64) (.var 5) (.imm 4) (.let2 (.add .w64) (.var 26) (.var 0) (.load 4 (.var 0) (.let2 (.add
  .w64) (.var 8) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0)
  (.load 4 (.var 0) (.let1 (.trunc .w32) (.var 12) (.call 42 [(.var 36), (.var 0)] (.let1 .id (.var
  0) (.let2 .and (.var 7) (.imm 4194304) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0)
  (.jump 1 [(.var 17), (.var 16), (.var 15), (.imm 0)]) (.let2 (.cmp .ult .w32) (.var 5) (.imm 3)
  (.jnz (.var 0) (.jump 1 [(.var 18), (.var 17), (.var 16), (.imm 0)]) (.let2 (.cmp .ule .w64) (.var
  3) (.var 18) (.jnz (.var 0) (.jump 1 [(.var 19), (.var 18), (.var 17), (.imm 0)]) (.let2 (.cmp
  .ugt .w64) (.var 4) (.var 20) (.jnz (.var 0) (.jump 1 [(.var 20), (.var 19), (.var 18), (.imm 0)])
  (.group [(.jump 1 [(.var 7), (.var 1), (.var 0)])] (.let2 .and (.var 12) (.imm 524288) (.let2
  (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 20) (.imm 3) (.let1 .id
  (.var 11) (.let2 (.add .w64) (.var 1) (.var 0) (.jump 0 [(.var 24), (.var 0)])))) (.let2 (.add
  .w64) (.var 21) (.imm 1) (.jump 0 [(.var 0), (.var 21)])))))))))))))))))))))))))))) (.jump 1
  [(.var 3), (.var 2), (.var 1), (.imm 1)])))] (.jump 0 [(.imm 0), (.imm 0), (.imm 0)]))))) (.jump 1
  [(.imm 0), (.imm 0), (.imm 0)]))))) (.jump 1 [(.imm 0), (.imm 0), (.imm 0)])))))] (.jnz (.var 13)
  (.jump 0 []) (.jnz (.var 0) (.jump 1 [(.imm 0), (.imm 0), (.imm 0)]) (.let2 (.add .w64) (.var 14)
  (.imm 512) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [])
  (.jump 1 [(.imm 0), (.imm 0), (.imm 0)]))))))))))))))))))))))

theorem ok_146 : UTblOkAt kbRawMod kbSigs 0 146 (.leaf uf_146) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 15)
      Kissat.NvCdcl.mem_of_Collect rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_sparse_collect` (id 149, `Src.Collect[18]`). -/
@[expose] def uf_149 : UFlat :=
  (.call 146 [(.var 0), (.imm 0)] (.ret [(.var 0)]))

theorem ok_149 : UTblOkAt kbRawMod kbSigs 0 149 (.leaf uf_149) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 18)
      Kissat.NvCdcl.mem_of_Collect rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_compact_flush_trail` (id 153, `Src.Compact[1]`). -/
@[expose] def uf_153 : UFlat :=
(.group [(.call 124 [(.var 0)] (.ret [(.var 0)]))] (.let2 (.add .w64) (.var 0) (.imm 160) (.load 8
  (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.let2 (.add .w64)
  (.var 3) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.jump 0 []) (.let2 (.add .w64) (.var 6) (.imm 512) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.let2 (.add .w64) (.var 9) (.imm 152) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 11) (.imm 144) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var
  2) (.var 0) (.jnz (.var 0) (.jump 0 []) (.let2 (.add .w64) (.var 14) (.imm 144) (.load 8 (.var 0)
  (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.ret [(.imm
  1)]))))))))))))))))))))))))

theorem ok_153 : UTblOkAt kbRawMod kbSigs 0 153 (.leaf uf_153) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 1)
      Kissat.NvCdcl.mem_of_Compact rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_compact_assign_map` (id 155, `Src.Compact[3]`). -/
@[expose] def uf_155 : UFlat :=
(.let2 (.add .w64) (.var 0) (.imm 776) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 64)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 4) (.imm 800) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 6) (.imm 80) (.load 8 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 848) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 10) (.imm 856) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var
  0) (.var 13) (.jnz (.var 0) (.group [(.let2 (.add .w64) (.var 3) (.imm 1) (.jump 1 [(.var 2),
  (.var 1), (.var 0)]))] (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 11) (.var 0)
  (.load 4 (.var 0) (.let2 .or (.imm 2) (.imm 4) (.let2 .and (.var 1) (.var 0) (.let2 (.cmp .ne
  .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 7) (.imm 4) (.let2 (.add .w64)
  (.var 13) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.jump 0 [(.var 11), (.var 10)]))))
  (.group [(.jump 1 [(.var 1), (.var 0)])] (.group [(.group [(.jump 2 [(.var 0), (.var 9)])] (.let2
  (.mul .w64) (.var 7) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0) (.load 4 (.var 0) (.let2 .and
  (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var
  12) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0) (.let1 (.trunc .w32) (.var 16) (.store 4 (.var
  0) (.var 1) (.let2 (.mul .w64) (.var 17) (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0) (.let1
  (.trunc .w32) (.var 17) (.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 20) (.imm 1) (.jump 0
  [(.var 0)])))))))))) (.let2 (.mul .w64) (.var 12) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0)
  (.store 4 (.imm 4294967295) (.var 0) (.jump 0 [(.var 16)])))))))))))] (.let2 (.mul .w64) (.var 7)
  (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0)
  (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 12) (.var 0)
  (.let2 (.add .w64) (.var 24) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext
  .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz
  (.var 0) (.group [(.jump 2 [(.var 1), (.var 0)])] (.jnz (.var 20) (.let2 (.mul .w64) (.var 19)
  (.imm 4) (.let2 (.add .w64) (.var 25) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.jump 0
  [(.var 23), (.var 22)])))) (.let2 (.mul .w64) (.var 19) (.imm 4) (.let2 (.add .w64) (.var 25)
  (.var 0) (.let1 (.trunc .w32) (.var 23) (.store 4 (.var 0) (.var 1) (.let2 (.mul .w64) (.var 24)
  (.imm 4) (.let2 (.add .w64) (.var 26) (.var 0) (.let1 (.trunc .w32) (.var 24) (.store 4 (.var 0)
  (.var 1) (.let2 (.add .w64) (.var 27) (.imm 1) (.jump 0 [(.var 0), (.imm 1)])))))))))))) (.jump 0
  [])))))))))) (.jump 0 [])))))))))))))))) (.ret [(.var 3)])))] (.jump 0 [(.imm 0), (.imm 0), (.imm
  0)]))))))))))))))

theorem ok_155 : UTblOkAt kbRawMod kbSigs 0 155 (.leaf uf_155) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 3)
      Kissat.NvCdcl.mem_of_Compact rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_compact_record_extend` (id 156, `Src.Compact[4]`). -/
@[expose] def uf_156 : UFlat :=
(.let2 (.cmp .uge .w64) (.var 0) (.var 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var
  3) (.imm 912) (.load 8 (.var 0) (.let2 (.add .w64) (.var 5) (.imm 904) (.load 8 (.var 0) (.let2
  (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 8)
  (.imm 64) (.load 8 (.var 0) (.let2 (.add .w64) (.var 10) (.imm 80) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 12) (.imm 856) (.load 8 (.var 0) (.let2 (.add .w64) (.var 14) (.imm 896) (.load 8
  (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 17) (.jnz (.var 0) (.group [(.let2 (.add
  .w64) (.var 2) (.imm 1) (.jump 1 [(.var 1), (.var 0)]))] (.let2 (.mul .w64) (.var 1) (.imm 4)
  (.let2 (.add .w64) (.var 8) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0)
  (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 6) (.var 0) (.let2 (.add
  .w64) (.var 15) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32)
  (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 14) (.imm 1) (.jump 0 [(.var 0)])) (.jump 0 [(.var 14)])))))))))) (.jump
  0 [(.var 6)]))))))) (.let2 (.add .w64) (.var 2) (.var 17) (.let2 (.add .w64) (.var 0) (.imm 1)
  (.let2 (.add .w64) (.var 21) (.imm 904) (.load 8 (.var 0) (.let2 (.add .w64) (.var 23) (.imm 912)
  (.load 8 (.var 0) (.let2 (.sub .w64) (.var 2) (.var 0) (.let2 (.cmp .ugt .w64) (.var 5) (.var 0)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 27) (.imm 912) (.load 8 (.var 0) (.group
  [(.let2 (.cmp .ult .w64) (.var 1) (.var 30) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 3) (.var 0) (.let2 (.add .w64) (.var 24) (.var 0) (.load 1 (.var 0)
  (.group [(.let2 (.add .w64) (.var 7) (.imm 1) (.jump 1 [(.var 0), (.var 1)]))] (.let2 (.mul .w64)
  (.var 6) (.imm 4) (.let2 (.add .w64) (.var 25) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 5)
  (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 15) (.var 0) (.let1 (.trunc .w32) (.var 0)
  (.group [(.let2 .or (.var 1) (.var 0) (.let2 (.mul .w64) (.var 18) (.imm 4) (.let2 (.add .w64)
  (.var 34) (.var 0) (.let2 .or (.var 2) (.imm 2147483648) (.store 4 (.var 0) (.var 1) (.let2 (.add
  .w64) (.var 21) (.imm 1) (.jump 1 [(.var 0)])))))))] (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext
  .w8 .w32) (.var 12) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .slt .w32) (.var 1) (.var 0)
  (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)])))))))))) (.jump 0 [(.var 13)]))))))
  (.jump 0 [(.var 9)]))))))))))) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 17)
  (.var 0) (.let2 .or (.imm 2147483648) (.imm 1073741824) (.let1 (.trunc .w32) (.var 33) (.let2 .and
  (.var 0) (.imm 1073741823) (.let2 .or (.var 2) (.var 0) (.store 4 (.var 0) (.var 4) (.let2 (.add
  .w64) (.var 7) (.imm 1) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 39) (.jnz (.var 0) (.let2
  (.mul .w64) (.var 2) (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0) (.let2 (.mul .w64) (.var 3)
  (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 3)
  (.let2 (.add .w64) (.var 7) (.imm 1) (.let2 (.add .w64) (.var 7) (.imm 1) (.jump 0 [(.var 1),
  (.var 0)]))))))))) (.let2 (.add .w64) (.var 42) (.imm 912) (.store 8 (.var 3) (.var 0) (.ret
  [(.imm 1)])))))] (.jump 0 [(.var 0), (.imm 0)]))))))))))))] (.jump 0 [(.imm 0), (.var
  0)])))))))))))))))] (.jump 0 [(.imm 0), (.imm 0)]))))))))))))))))))

theorem ok_156 : UTblOkAt kbRawMod kbSigs 0 156 (.leaf uf_156) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 4)
      Kissat.NvCdcl.mem_of_Compact rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_compact` (id 164, `Src.Compact[12]`). -/
@[expose] def uf_164 : UFlat :=
(.let2 (.add .w64) (.var 0) (.imm 1016) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.ret [(.imm 1)]) (.call 153 [(.var 3)] (.let2 (.cmp .ne .w64) (.var 0) (.imm 1)
  (.jnz (.var 0) (.ret [(.var 1)]) (.let2 (.add .w64) (.var 5) (.imm 776) (.load 8 (.var 0) (.let2
  (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 1)]) (.call 155 [(.var 8)] (.let2
  (.cmp .eq .w64) (.var 0) (.var 2) (.jnz (.var 0) (.ret [(.imm 1)]) (.call 156 [(.var 10), (.var
  3), (.var 1)] (.jnz (.var 0) (.group [(.call 157 [(.var 11), (.var 4), (.var 2)] (.call 49 [(.var
  11)] (.call 158 [(.var 11), (.var 4)] (.call 159 [(.var 12), (.var 5), (.var 3)] (.call 161 [(.var
  12), (.var 3)] (.call 163 [(.var 12), (.var 3)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 2) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 13) (.imm 1024) (.store 8 (.imm 1) (.var 0) (.ret [(.imm 20)])))
  (.let2 (.cmp .eq .w64) (.var 1) (.imm 3) (.jnz (.var 0) (.let2 (.add .w64) (.var 14) (.imm 760)
  (.store 8 (.imm 1) (.var 0) (.ret [(.imm 0)]))) (.let2 (.add .w64) (.var 14) (.imm 48) (.load 8
  (.var 0) (.call 142 [(.var 16), (.var 0)] (.jnz (.var 0) (.ret [(.imm 1)]) (.let2 (.add .w64)
  (.var 17) (.imm 760) (.store 8 (.imm 1) (.var 0) (.ret [(.imm 0)])))))))))))))))))] (.let2 (.add
  .w64) (.var 11) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var
  0) (.call 147 [(.var 14), (.imm 1)] (.jump 0 [])) (.jump 0 [])))))) (.ret [(.imm
  1)])))))))))))))))))

theorem ok_164 : UTblOkAt kbRawMod kbSigs 0 164 (.leaf uf_164) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 12)
      Kissat.NvCdcl.mem_of_Compact rfl rfl (by t_kernel_rfl))

end

end LeanQbe.T.Examples.Bitblast.NvCdcl
