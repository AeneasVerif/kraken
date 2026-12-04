/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.NvCdcl.Sigs
import LeanQbe.T.FlatLemmas

/-!
# Bitblast+Kissat `UTbl` Leaf Certification Partition `K1`

Certifies 16 pre-compiled `UFlat` leaves via `t_kernel_rfl` (`<= std3`,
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
  .w64) (.var 0) (.imm 56) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64)
  (.var 4) (.var 0) (.group [(.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var
  0) (.let2 (.add .w64) (.var 7) (.imm 1) (.jump 1 [(.var 4), (.var 1), (.var 0)]))))] (.let2
  (.cmp .uge .w64) (.var 4) (.var 12) (.jnz (.var 0) (.let2 (.sub .w64) (.var 5) (.var 13) (.let2
  .or (.var 2) (.imm 1) (.jump 0 [(.var 0), (.var 1)]))) (.jump 0 [(.var 1), (.var 5)]))))))
  (.group [(.let2 (.cmp .ule .w64) (.var 6) (.var 5) (.jnz (.var 0) (.let2 (.sub .w64) (.var 6)
  (.var 7) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 56) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.let2 (.shl .w64) (.imm 1) (.var 1) (.let2 (.sub .w64) (.var 0)
  (.imm 1) (.let2 .and (.var 6) (.var 0) (.let2 (.lshr .w64) (.var 7) (.var 4) (.group [(.let2 .or
  (.var 1) (.var 0) (.call 1 [(.imm 1), (.var 0)] (.ret [(.var 0)])))] (.let2 (.cmp .ne .w64)
  (.var 1) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)])))))))))))) (.let2
  (.sub .w64) (.var 7) (.var 6) (.call 1 [(.var 0), (.var 2)] (.ret [(.var 0)])))))] (.let2 (.cmp
  .ne .w64) (.var 2) (.imm 0) (.jnz (.var 0) (.let2 .or (.var 4) (.imm 1) (.jump 0 [(.var 0)]))
  (.jump 0 [(.var 4)]))))))] (.jump 0 [(.imm 0), (.var 4), (.imm 0)]))))] (.let2 (.cmp .ult .w64)
  (.var 4) (.var 1) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 6)
  (.var 0) (.group [(.jump 1 [(.var 2), (.var 1), (.var 0)])] (.let2 (.cmp .ugt .w64) (.var 3)
  (.imm 0) (.jnz (.var 0) (.let2 (.sub .w64) (.var 4) (.imm 1) (.jump 0 [(.var 0), (.var 7)]))
  (.let2 (.add .w64) (.var 6) (.imm 1) (.jump 0 [(.var 5), (.var 0)]))))))) (.jump 0 [(.var 5),
  (.var 1), (.var 3)]))))] (.let2 (.cmp .eq .w64) (.var 7) (.imm 0) (.jnz (.var 0) (.call 0 [(.var
  6)] (.let2 (.sub .w64) (.imm 52) (.var 0) (.let2 (.shl .w64) (.var 8) (.var 0) (.let2 (.add
  .w64) (.var 5) (.var 1) (.jump 0 [(.var 1), (.var 0)]))))) (.jump 0 [(.var 6), (.var 2)]))))]
  (.let2 (.cmp .eq .w64) (.var 6) (.imm 0) (.jnz (.var 0) (.call 0 [(.var 4)] (.let2 (.sub .w64)
  (.imm 52) (.var 0) (.let2 (.shl .w64) (.var 6) (.var 0) (.group [(.jump 1 [(.var 2), (.var 1),
  (.var 0)])] (.let2 (.cmp .uge .w64) (.var 5) (.var 1) (.jnz (.var 0) (.let2 (.sub .w64) (.var 6)
  (.var 2) (.jump 0 [(.var 0), (.imm 0)])) (.let2 (.sub .w64) (.var 2) (.var 6) (.jump 0 [(.imm
  0), (.var 0)])))))))) (.jump 0 [(.var 4), (.var 2), (.imm 0)]))))] (.let2 (.cmp .eq .w64) (.var
  3) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.var 4)]))))] (.let2 (.cmp .eq .w64)
  (.var 4) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.var 5)]))))] (.let2 (.cmp .eq
  .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64)
  (.imm 1) (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 .and (.var 11) (.var 0) (.jump 0
  [(.var 0)]))))) (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let1
  (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.sub .w64) (.var 0)
  (.imm 1) (.let2 .and (.var 13) (.var 0) (.let2 .or (.var 4) (.var 0) (.jump 0 [(.var
  0)])))))))))))] (.let2 (.cmp .eq .w64) (.var 2) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 .and
  (.var 11) (.var 0) (.jump 0 [(.var 0)]))))) (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl
  .w64) (.imm 1) (.var 0) (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0)
  (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 .and (.var 13) (.var 0) (.let2 .or (.var 4) (.var 0)
  (.jump 0 [(.var 0)])))))))))))))))))))

theorem ok_6 : UTblOkAt kbRawMod kbSigs 0 6 (.leaf uf_6) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 6)
      Kissat.NvCdcl.mem_of_Float64 rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_prioritize_binaries` (id 53, `Src.Watch[12]`). -/
@[expose] def uf_53 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 776) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 4) (.imm 104) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 6) (.imm 120) (.load 8 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 920)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 10) (.imm 928) (.load 8 (.var 0) (.group [(.let2
  (.cmp .ult .w64) (.var 0) (.var 10) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.shl .w64) (.var 2) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 12)
  (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl
  .w64) (.var 8) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 19) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.group [(.let2
  (.add .w64) (.var 15) (.imm 1) (.jump 1 [(.var 1), (.var 0)]))] (.let2 (.cmp .ugt .w64) (.var 0)
  (.imm 1) (.jnz (.var 0) (.group [(.jump 1 [(.var 0)])] (.let2 (.cmp .ugt .w64) (.var 1) (.var
  17) (.jnz (.var 0) (.jump 0 [(.imm 0)]) (.let2 (.add .w64) (.var 9) (.var 2) (.group [(.let2
  (.cmp .ult .w64) (.var 2) (.var 3) (.jnz (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2
  (.add .w64) (.var 28) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 6) (.imm 1) (.group
  [(.jump 1 [(.var 2), (.var 1), (.var 0)])] (.let2 .and (.var 1) (.imm 2147483648) (.let2 (.cmp
  .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 8) (.imm 4) (.let2 (.add
  .w64) (.var 34) (.var 0) (.store 4 (.var 5) (.var 0) (.let2 (.add .w64) (.var 10) (.imm 1)
  (.jump 0 [(.var 5), (.var 0), (.var 10)]))))) (.group [(.jump 1 [(.var 1), (.var 10), (.var
  0)])] (.let2 (.cmp .ult .w64) (.var 2) (.var 10) (.jnz (.var 0) (.let2 (.mul .w64) (.var 3)
  (.imm 4) (.let2 (.add .w64) (.var 35) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 6)
  (.imm 1) (.let2 (.mul .w64) (.var 12) (.imm 4) (.let2 (.add .w64) (.var 37) (.var 0) (.store 4
  (.var 10) (.var 0) (.let2 (.add .w64) (.var 14) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 40) (.var 0) (.store 4 (.var 6) (.var 0) (.let2 (.add .w64) (.var 17)
  (.imm 2) (.jump 0 [(.var 6), (.var 0)]))))))))))))) (.jump 0 [(.var 3), (.var 8)]))))))))))))
  (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 4)
  (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.let2 (.mul
  .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.load 4 (.var 0) (.store 4 (.var
  0) (.var 3) (.let2 (.add .w64) (.var 7) (.imm 1) (.jump 0 [(.var 0)]))))))))) (.jump 2 [(.var
  24)])))] (.jump 0 [(.imm 0)]))))] (.jump 0 [(.var 10), (.var 10), (.imm 0)])))))) (.jump 0
  [(.var 16)]))))))))))))))))) (.ret [(.var 2)])))] (.jump 0 [(.imm 1), (.imm 0)]))))))))))))))

theorem ok_53 : UTblOkAt kbRawMod kbSigs 0 53 (.leaf uf_53) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 12)
      Kissat.NvCdcl.mem_of_Watch rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_reduce_delay` (id 84, `Src.Tiers[12]`). -/
@[expose] def uf_84 : UFlat :=
  (.let2 (.cmp .uge .w64) (.var 0) (.imm 4) (.jnz (.var 0) (.ret []) (.call 73 [(.var 2)] (.let2
  (.sub .w64) (.var 2) (.imm 2304) (.let2 (.add .w64) (.imm 20) (.var 2) (.let2 (.mul .w64) (.var
  0) (.imm 8) (.let2 (.add .w64) (.var 2) (.var 0) (.load 8 (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 1) (.let2 (.lshr .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.imm 20) (.var 8) (.let2
  (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 8) (.var 0) (.store 8 (.var 3) (.var 0)
  (.let2 (.add .w64) (.imm 16) (.var 11) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64)
  (.var 11) (.var 0) (.store 8 (.var 6) (.var 0) (.ret [])))))))))))))))))))

theorem ok_84 : UTblOkAt kbRawMod kbSigs 0 84 (.leaf uf_84) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 12)
      Kissat.NvCdcl.mem_of_Tiers rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_decision_rate_allow` (id 89, `Src.Tiers[17]`). -/
@[expose] def uf_89 : UFlat :=
  (.call 73 [(.var 0)] (.let2 (.sub .w64) (.var 0) (.imm 2304) (.let2 (.mul .w64) (.imm 1) (.imm
  8) (.let2 (.add .w64) (.var 1) (.var 0) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 63)
  (.let2 (.lshr .w64) (.var 1) (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.ret [(.imm 1)]) (.group [(.let2 (.add .w64) (.imm 4) (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 8) (.let2 (.add .w64) (.var 9) (.var 0) (.load 8 (.var 0) (.let2 (.add .w64) (.imm 6)
  (.var 4) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 13) (.var 0) (.load 8
  (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.imm 4621819117588971520) (.ret [(.var
  0)]))] (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 4 [(.imm
  4607182418800017408), (.var 1)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret
  [(.imm 1)]) (.call 6 [(.var 7), (.var 1)] (.jump 0 [(.var 0)]))))) (.jump 0 [(.var
  5)]))))))))))))] (.let2 (.add .w64) (.var 7) (.imm 552) (.load 8 (.var 0) (.let2 (.cmp .ne .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)])))))))))))))))

theorem ok_89 : UTblOkAt kbRawMod kbSigs 0 89 (.leaf uf_89) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 17)
      Kissat.NvCdcl.mem_of_Tiers rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_compact_flush_trail` (id 143, `Src.Compact[1]`). -/
@[expose] def uf_143 : UFlat :=
  (.call 120 [(.var 0)] (.ret [(.var 0)]))

theorem ok_143 : UTblOkAt kbRawMod kbSigs 0 143 (.leaf uf_143) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 1)
      Kissat.NvCdcl.mem_of_Compact rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_compact_mark_live` (id 144, `Src.Compact[2]`). -/
@[expose] def uf_144 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 776) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 4) (.imm 64) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 6) (.imm 800) (.load 8 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 848)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 10) (.imm 104) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 12) (.imm 120) (.load 8 (.var 0) (.let2 (.add .w64) (.var 14) (.imm 112) (.load 8 (.var 0)
  (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 15) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1)
  (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.group [(.store 4 (.var 0) (.var 1) (.let2 (.add
  .w64) (.var 4) (.imm 1) (.jump 1 [(.var 0)])))] (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2
  (.add .w64) (.var 13) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne
  .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64)
  (.var 9) (.var 0) (.let2 (.add .w64) (.var 21) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8)
  (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq
  .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)])))))))))) (.jump
  0 [(.imm 0)])))))))))) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 15) (.jnz (.var 0) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 2) (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 11) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 8) (.var 0) (.let2 (.add .w64) (.var 0)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 7) (.var 0) (.let1 (.trunc .w32) (.var 15)
  (.let2 .xor (.var 0) (.imm 1) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 3) (.jnz (.var 0)
  (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 25) (.var 0) (.load 4 (.var 0)
  (.group [(.jump 1 [(.var 0)])] (.let2 .and (.var 0) (.imm 2147483648) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 .and (.var 2) (.imm 2147483647) (.group [(.let2 (.add
  .w64) (.var 7) (.imm 1) (.jump 1 [(.var 0)]))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var
  0) (.var 41) (.jnz (.var 0) (.let2 (.cmp .ne .w32) (.var 2) (.var 10) (.jnz (.var 0) (.let2
  (.add .w64) (.var 41) (.var 28) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8
  .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz
  (.var 0) (.let1 .id (.var 9) (.let2 (.add .w64) (.var 48) (.var 0) (.load 1 (.var 0) (.let1
  (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2
  (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr
  .w64) (.var 42) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 55) (.var
  0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0)
  (.jnz (.var 0) (.let2 (.lshr .w32) (.var 23) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 62) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0)
  (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm
  1) (.let2 (.lshr .w64) (.var 56) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 67) (.var 0) (.store 4 (.imm 1) (.var 0) (.let2 (.lshr .w32) (.var 34) (.imm 1)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 71) (.var 0)
  (.store 4 (.imm 1) (.var 0) (.jump 0 []))))))))))) (.jump 0 []))))))))) (.jump 0 [])))))))))
  (.jump 0 []))))))))) (.jump 0 [])))))))) (.jump 0 []))) (.jump 0 [])))))) (.let2 (.add .w64)
  (.var 6) (.imm 2) (.jump 0 [(.var 0)]))))))))) (.let2 (.add .w64) (.var 19) (.imm 1) (.jump 1
  [(.var 0)]))))] (.jump 0 [(.var 10)])))))))))))))))))) (.let2 (.add .w64) (.var 20) (.imm 48)
  (.load 8 (.var 0) (.group [(.ret [])] (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 1) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 1) (.imm 3) (.let2 (.cmp .ugt .w64) (.var 0) (.var 3) (.jnz
  (.var 0) (.jump 1 [(.var 3)]) (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 11)
  (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 6) (.imm 2) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.load 4 (.var 0) (.let1 (.trunc .w32) (.var 10)
  (.call 39 [(.var 34), (.var 0)] (.let1 .id (.var 0) (.group [(.jump 1 [(.var 0)])] (.let2 .and
  (.var 7) (.imm 524288) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.cmp .uge
  .w32) (.var 5) (.imm 3) (.jnz (.var 0) (.let2 (.add .w64) (.var 16) (.imm 3) (.let1 .id (.var 7)
  (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.cmp .ule .w64) (.var 0) (.var 20) (.jnz (.var 0)
  (.group [(.group [(.jump 2 [])] (.jnz (.var 3) (.jump 0 [(.var 0)]) (.group [(.let2 (.cmp .uge
  .w32) (.var 1) (.imm 1) (.jnz (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 16) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 27) (.imm 3) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 1)
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 38) (.var 0) (.load 4
  (.var 0) (.group [(.let2 (.add .w32) (.var 7) (.imm 1) (.jump 1 [(.var 0)]))] (.let1 .id (.var
  0) (.let2 (.cmp .ult .w64) (.var 0) (.var 53) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.add
  .w64) (.var 53) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32)
  (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var
  0) (.let2 (.lshr .w32) (.var 9) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 60) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2
  (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.lshr .w32) (.var 16) (.imm 1) (.let1
  .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 65) (.var 0) (.store
  4 (.imm 1) (.var 0) (.jump 0 [])))))) (.jump 0 []))))))))) (.jump 0 []))))))))) (.jump 0
  []))))))))))) (.jump 2 [(.var 1)])))] (.jump 0 [(.imm 0)])) (.jump 1 [(.var 1)])))] (.let2 .and
  (.var 18) (.imm 4194304) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.jnz (.var 4)
  (.jump 1 [(.var 2)]) (.jump 0 [])) (.jump 0 [])))))))] (.group [(.let2 (.cmp .ult .w32) (.var 0)
  (.var 13) (.jnz (.var 0) (.let2 (.add .w64) (.var 24) (.imm 3) (.let1 .id (.var 2) (.let2 (.add
  .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 35) (.var
  0) (.load 4 (.var 0) (.group [(.let2 (.add .w32) (.var 10) (.imm 1) (.jump 1 [(.var 2), (.var
  1), (.var 0)]))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 50) (.jnz (.var 0)
  (.let1 .id (.var 2) (.let2 (.add .w64) (.var 50) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8)
  (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sgt
  .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 2 [(.imm 1), (.var 18), (.var 17), (.var 16)])
  (.group [(.jump 1 [(.imm 0), (.var 1), (.var 0)])] (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext
  .w8 .w32) (.var 5) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0)
  (.jnz (.var 0) (.group [(.jump 1 [(.var 1), (.var 0)])] (.let2 (.lshr .w32) (.var 13) (.imm 1)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 61) (.var 0)
  (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.jump 0 [(.imm 1), (.var 28)]) (.let2 (.add .w32) (.var 28) (.imm 1) (.jump 0 [(.var
  30), (.var 0)]))))))))))) (.jump 0 [(.var 22), (.var 21)]))))))))))))))) (.jump 0 [(.imm 0),
  (.var 11), (.var 10)]))))))))))) (.jump 1 [(.imm 0), (.var 3), (.var 2), (.var 1)])))] (.jump 0
  [(.imm 0), (.imm 0), (.imm 0)]))) (.jump 0 [])))))) (.jump 0 []))) (.jump 0 []))))))))))))))))))
  (.jump 1 [(.var 1)])))] (.jump 0 [(.imm 0)])))))))] (.jump 0 [(.imm 0)]))))] (.jump 0 [(.imm
  0)]))))))))))))))))))

theorem ok_144 : UTblOkAt kbRawMod kbSigs 0 144 (.leaf uf_144) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 2)
      Kissat.NvCdcl.mem_of_Compact rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_compact_assign_map` (id 145, `Src.Compact[3]`). -/
@[expose] def uf_145 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 776) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 64)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 4) (.imm 848) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 6) (.imm 856) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 8) (.jnz
  (.var 0) (.group [(.let2 (.add .w64) (.var 2) (.imm 1) (.jump 1 [(.var 1), (.var 0)]))] (.group
  [(.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0) (.store 4 (.imm
  4294967295) (.var 0) (.jump 1 [(.var 4)]))))] (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add
  .w64) (.var 6) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var
  0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 6) (.var 0) (.let2 (.add .w64)
  (.var 13) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var
  1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0)
  (.let2 (.mul .w64) (.var 13) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0) (.let1 (.trunc .w32)
  (.var 16) (.store 4 (.var 0) (.var 1) (.let2 (.mul .w64) (.var 17) (.imm 4) (.let2 (.add .w64)
  (.var 19) (.var 0) (.let1 (.trunc .w32) (.var 18) (.store 4 (.var 0) (.var 1) (.let2 (.add .w64)
  (.var 20) (.imm 1) (.jump 1 [(.var 0)])))))))))) (.jump 0 [])))))))))) (.jump 0 [])))))))) (.ret
  [(.var 2)])))] (.jump 0 [(.imm 0), (.imm 0)]))))))))))

theorem ok_145 : UTblOkAt kbRawMod kbSigs 0 145 (.leaf uf_145) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 3)
      Kissat.NvCdcl.mem_of_Compact rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_compact_record_extend` (id 146, `Src.Compact[4]`). -/
@[expose] def uf_146 : UFlat :=
  (.let2 (.cmp .uge .w64) (.var 0) (.var 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64)
  (.var 3) (.imm 912) (.load 8 (.var 0) (.let2 (.add .w64) (.var 5) (.imm 904) (.load 8 (.var 0)
  (.let2 (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64)
  (.var 8) (.imm 64) (.load 8 (.var 0) (.let2 (.add .w64) (.var 10) (.imm 856) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 12) (.imm 896) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var
  0) (.var 15) (.jnz (.var 0) (.group [(.let2 (.add .w64) (.var 2) (.imm 1) (.jump 1 [(.var 1),
  (.var 0)]))] (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 2) (.var 0) (.let2 (.add
  .w64) (.var 9) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32)
  (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var
  0) (.let2 (.add .w64) (.var 10) (.imm 1) (.jump 0 [(.var 0)])) (.jump 0 [(.var 10)])))))))))))
  (.let2 (.add .w64) (.var 2) (.var 15) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64)
  (.var 19) (.imm 904) (.load 8 (.var 0) (.let2 (.add .w64) (.var 21) (.imm 912) (.load 8 (.var 0)
  (.let2 (.sub .w64) (.var 2) (.var 0) (.let2 (.cmp .ugt .w64) (.var 5) (.var 0) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 25) (.imm 912) (.load 8 (.var 0) (.group [(.let2
  (.cmp .ult .w64) (.var 1) (.var 28) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.shl .w64) (.var 3) (.var 0) (.let2 (.add .w64) (.var 22) (.var 0) (.load 1 (.var 0) (.group
  [(.let2 (.add .w64) (.var 7) (.imm 1) (.jump 1 [(.var 0), (.var 1)]))] (.let1 (.trunc .w8) (.imm
  0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .ne .w32)
  (.var 1) (.var 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 11)
  (.var 0) (.let1 (.trunc .w32) (.var 0) (.group [(.let2 .or (.var 1) (.var 0) (.let2 (.mul .w64)
  (.var 14) (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0) (.let2 .or (.var 2) (.imm 2147483648)
  (.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 17) (.imm 1) (.jump 1 [(.var 0)])))))))]
  (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 8) (.let1 (.sext .w8 .w32) (.var 1)
  (.let2 (.cmp .slt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm
  0)])))))))))) (.jump 0 [(.var 9)]))))))))))) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add
  .w64) (.var 17) (.var 0) (.let2 .or (.imm 2147483648) (.imm 1073741824) (.let1 (.trunc .w32)
  (.var 31) (.let2 .and (.var 0) (.imm 1073741823) (.let2 .or (.var 2) (.var 0) (.store 4 (.var 0)
  (.var 4) (.let2 (.add .w64) (.var 7) (.imm 1) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var
  37) (.jnz (.var 0) (.let2 (.mul .w64) (.var 2) (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0)
  (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.load 4 (.var 0)
  (.store 4 (.var 0) (.var 3) (.let2 (.add .w64) (.var 7) (.imm 1) (.let2 (.add .w64) (.var 7)
  (.imm 1) (.jump 0 [(.var 1), (.var 0)]))))))))) (.let2 (.add .w64) (.var 40) (.imm 912) (.store
  8 (.var 3) (.var 0) (.ret [(.imm 1)])))))] (.jump 0 [(.var 0), (.imm 0)]))))))))))))] (.jump 0
  [(.imm 0), (.var 0)])))))))))))))))] (.jump 0 [(.imm 0), (.imm 0)]))))))))))))))))

theorem ok_146 : UTblOkAt kbRawMod kbSigs 0 146 (.leaf uf_146) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 4)
      Kissat.NvCdcl.mem_of_Compact rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_compact` (id 154, `Src.Compact[12]`). -/
@[expose] def uf_154 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 1016) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.ret [(.imm 1)]) (.call 143 [(.var 3)] (.let2 (.cmp .ne .w64) (.var 0) (.imm
  1) (.jnz (.var 0) (.ret [(.var 1)]) (.let2 (.add .w64) (.var 5) (.imm 776) (.load 8 (.var 0)
  (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 1)]) (.call 144 [(.var 8)]
  (.call 145 [(.var 8)] (.let2 (.cmp .eq .w64) (.var 0) (.var 2) (.jnz (.var 0) (.ret [(.imm 1)])
  (.call 146 [(.var 10), (.var 3), (.var 1)] (.jnz (.var 0) (.call 147 [(.var 11), (.var 4), (.var
  2)] (.call 46 [(.var 11)] (.call 148 [(.var 11), (.var 4)] (.call 149 [(.var 12), (.var 5),
  (.var 3)] (.call 151 [(.var 12), (.var 3)] (.call 153 [(.var 12), (.var 3)] (.let2 (.cmp .eq
  .w64) (.var 0) (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 13) (.imm 1024) (.store 8 (.imm
  1) (.var 0) (.ret [(.imm 20)]))) (.let2 (.cmp .eq .w64) (.var 1) (.imm 3) (.jnz (.var 0) (.let2
  (.add .w64) (.var 14) (.imm 760) (.store 8 (.imm 1) (.var 0) (.ret [(.imm 0)]))) (.let2 (.add
  .w64) (.var 14) (.imm 48) (.load 8 (.var 0) (.call 134 [(.var 16), (.var 0)] (.jnz (.var 0)
  (.ret [(.imm 1)]) (.let2 (.add .w64) (.var 17) (.imm 760) (.store 8 (.imm 1) (.var 0) (.ret
  [(.imm 0)]))))))))))))))))) (.ret [(.imm 1)]))))))))))))))))))

theorem ok_154 : UTblOkAt kbRawMod kbSigs 0 154 (.leaf uf_154) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 12)
      Kissat.NvCdcl.mem_of_Compact rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_minimize_mark` (id 167, `Src.Minimize[0]`). -/
@[expose] def uf_167 : UFlat :=
  (.let2 (.add .w64) (.var 2) (.imm 776) (.load 8 (.var 0) (.let1 .id (.var 3) (.let2 (.cmp .uge
  .w64) (.var 0) (.var 1) (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 6) (.imm 72) (.load 8
  (.var 0) (.let1 .id (.var 7) (.let2 (.add .w64) (.var 1) (.var 0) (.load 1 (.var 0) (.let1 .id
  (.var 0) (.let1 .id (.var 10) (.let2 .and (.var 1) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1
  .id (.var 0) (.let2 (.cmp .ne .w32) (.var 2) (.var 0) (.jnz (.var 0) (.ret []) (.group [(.let1
  .id (.var 16) (.let2 (.add .w64) (.var 10) (.var 0) (.let1 .id (.var 18) (.let2 (.add .w64)
  (.var 12) (.var 0) (.load 1 (.var 0) (.let1 .id (.var 0) (.let1 .id (.var 21) (.let2 .or (.var
  1) (.var 0) (.let1 (.trunc .w8) (.var 0) (.store 1 (.var 0) (.var 7) (.ret [])))))))))))] (.let1
  .id (.var 16) (.let2 (.add .w64) (.var 10) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm
  0) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var
  0) (.group [(.jump 1 [])] (.let2 (.add .w64) (.var 24) (.imm 272) (.load 8 (.var 0) (.let2 (.cmp
  .ult .w64) (.var 0) (.var 22) (.jnz (.var 0) (.let2 (.add .w64) (.var 27) (.imm 240) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 29) (.imm 272) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0) (.store 4 (.var 32) (.var 0) (.let2 (.add .w64)
  (.var 33) (.imm 272) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64)
  (.var 36) (.imm 272) (.store 8 (.var 1) (.var 0) (.jump 0 []))))))))))))) (.let2 (.add .w64)
  (.var 27) (.imm 280) (.store 8 (.imm 1) (.var 0) (.jump 0 [])))))))) (.jump 0
  [])))))))))))))))))))))))))))

theorem ok_167 : UTblOkAt kbRawMod kbSigs 0 167 (.leaf uf_167) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 0)
      Kissat.NvCdcl.mem_of_Minimize rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_sort_deduced_clause` (id 168, `Src.Minimize[1]`). -/
@[expose] def uf_168 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 192) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 768)
  (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 2) (.imm 2) (.jnz (.var 0) (.ret []) (.let2
  (.cmp .ugt .w64) (.var 3) (.var 1) (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 6) (.imm
  136) (.load 8 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 80) (.load 8 (.var 0) (.let2 (.cmp .ule
  .w64) (.var 8) (.imm 32) (.jnz (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 10)
  (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0) (.load
  4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64) (.var 1)
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 10) (.var 0) (.load 4
  (.var 0) (.group [(.group [(.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 16)
  (.var 0) (.store 4 (.var 9) (.var 0) (.let2 (.add .w64) (.var 13) (.imm 1) (.jump 2 [(.var
  0)])))))] (.let2 (.cmp .ugt .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.let2 (.sub .w64) (.var 1)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64) (.var 1)
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 22) (.var 0) (.load 4
  (.var 0) (.let2 (.cmp .ugt .w32) (.var 0) (.var 12) (.jnz (.var 0) (.let2 (.mul .w64) (.var 12)
  (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.let2 (.sub .w64) (.var 14) (.imm 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.load 4 (.var 0) (.store 4
  (.var 0) (.var 4) (.let2 (.sub .w64) (.var 18) (.imm 1) (.jump 1 [(.var 0)]))))))))) (.jump 0
  []))))))))))))) (.jump 0 []))))] (.jump 0 [(.var 10)]))))))))))) (.ret [])))] (.jump 0 [(.imm
  2)])) (.let2 (.add .w64) (.var 11) (.imm 408) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm
  1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 7) (.var 0) (.load 4 (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  6) (.var 0) (.store 4 (.var 3) (.var 0) (.let1 .id (.var 3) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.lshr .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 14) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 27) (.jnz
  (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.load 4
  (.var 0) (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0) (.store 4
  (.var 2) (.var 0) (.let1 .id (.var 2) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64)
  (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 29) (.var 0)
  (.load 4 (.var 0) (.group [(.group [(.let2 (.add .w64) (.var 14) (.imm 1) (.jump 2 [(.var 2),
  (.var 1), (.var 0)]))] (.let2 (.cmp .ugt .w32) (.var 1) (.var 14) (.jnz (.var 0) (.jump 0 [(.var
  2)]) (.jump 0 [(.var 15)]))))] (.let2 (.cmp .ult .w32) (.var 0) (.var 14) (.jnz (.var 0) (.jump
  0 [(.var 1)]) (.jump 0 [(.var 15)])))))))))))))))) (.let1 .id (.var 2) (.let1 .id (.var 4)
  (.let2 (.sub .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.sub .w64)
  (.var 32) (.imm 1) (.let2 (.cmp .eq .w64) (.var 1) (.imm 1) (.jnz (.var 0) (.ret []) (.group
  [(.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 2) (.jnz (.var 0) (.group [(.let2 (.cmp .ult
  .w64) (.var 0) (.var 37) (.jnz (.var 0) (.group [(.group [(.group [(.group [(.group [(.let2
  (.cmp .ult .w64) (.var 1) (.var 6) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2
  (.add .w64) (.var 36) (.var 0) (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 43)
  (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 3) (.let2 (.add .w64) (.var 7) (.imm 1)
  (.let2 (.add .w64) (.var 7) (.imm 1) (.jump 0 [(.var 1), (.var 0)]))))))))) (.group [(.let2
  (.cmp .ult .w64) (.var 1) (.var 8) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2
  (.add .w64) (.var 39) (.var 0) (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 46)
  (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 3) (.let2 (.add .w64) (.var 7) (.imm 1)
  (.let2 (.add .w64) (.var 7) (.imm 1) (.jump 0 [(.var 1), (.var 0)]))))))))) (.group [(.let2
  (.cmp .ult .w64) (.var 0) (.var 10) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2
  (.add .w64) (.var 46) (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 43)
  (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 3) (.let2 (.add .w64) (.var 6) (.imm 1)
  (.jump 0 [(.var 0)])))))))) (.jump 7 [(.var 11)])))] (.jump 0 [(.var 12)]))))] (.jump 0 [(.var
  4), (.var 1)]))))] (.jump 0 [(.var 2), (.var 0)]))] (.let2 (.cmp .ult .w64) (.var 2) (.var 4)
  (.jnz (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 4) (.jnz (.var 0) (.group [(.let2 (.add
  .w64) (.var 4) (.imm 1) (.jump 2 [(.var 2), (.var 1), (.var 0)]))] (.let2 (.mul .w64) (.var 4)
  (.imm 4) (.let2 (.add .w64) (.var 40) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 44) (.var 0) (.load 4 (.var 0) (.let2 (.mul .w64) (.var 12)
  (.imm 4) (.let2 (.add .w64) (.var 49) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 53) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ule .w32) (.var
  9) (.var 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 21) (.imm 4) (.let2 (.add .w64) (.var 54)
  (.var 0) (.let2 (.mul .w64) (.var 25) (.imm 4) (.let2 (.add .w64) (.var 61) (.var 0) (.load 4
  (.var 0) (.store 4 (.var 0) (.var 3) (.let2 (.add .w64) (.var 28) (.imm 1) (.jump 0 [(.var 0),
  (.var 28)])))))))) (.let2 (.mul .w64) (.var 21) (.imm 4) (.let2 (.add .w64) (.var 54) (.var 0)
  (.let2 (.mul .w64) (.var 24) (.imm 4) (.let2 (.add .w64) (.var 61) (.var 0) (.load 4 (.var 0)
  (.store 4 (.var 0) (.var 3) (.let2 (.add .w64) (.var 27) (.imm 1) (.jump 0 [(.var 29), (.var
  0)]))))))))))))))))))))))))))))) (.jump 0 []))) (.jump 0 []))))] (.jump 0 [(.var 3), (.var 1),
  (.var 3)]))] (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 5) (.var 0) (.let2 (.add
  .w64) (.var 4) (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 42) (.jnz (.var 0) (.let1 (.sext
  .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 9) (.var 0) (.let2 (.add .w64) (.var 8) (.var 0)
  (.jump 0 [(.var 0)])))) (.jump 0 [(.var 43)])))))))] (.let2 (.add .w64) (.var 1) (.var 3) (.let2
  (.cmp .ult .w64) (.var 0) (.var 39) (.jnz (.var 0) (.let2 (.add .w64) (.var 3) (.var 5) (.jump 0
  [(.var 0)])) (.jump 0 [(.var 40)]))))) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64)
  (.var 4) (.var 0) (.jump 1 [(.var 0)])))))] (.jump 0 [(.imm 1)])) (.ret [])))] (.jump 0 [(.imm
  1)]))] (.let2 (.cmp .ule .w64) (.var 2) (.var 32) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm
  2) (.let2 (.shl .w64) (.var 3) (.var 0) (.let2 (.cmp .ule .w64) (.var 5) (.var 0) (.jnz (.var 0)
  (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 7) (.jnz (.var 0) (.let2 (.add .w64) (.var 38)
  (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.store 4
  (.imm 0) (.var 0) (.let2 (.add .w64) (.var 4) (.imm 1) (.jump 0 [(.var 0)])))))) (.group [(.let2
  (.cmp .ult .w64) (.var 0) (.var 41) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2
  (.add .w64) (.var 32) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 1) (.let2 (.lshr .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 41) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 .id (.var 27) (.let2 (.sub
  .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 52) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 45) (.var 0) (.let2 (.add .w64) (.var 55) (.var 3) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 48) (.var 0) (.load 4 (.var 0) (.let2 (.add
  .w32) (.var 0) (.imm 1) (.store 4 (.var 0) (.var 5) (.let2 (.add .w64) (.var 21) (.imm 1) (.jump
  0 [(.var 0)]))))))))))))))))))))))) (.group [(.let2 (.cmp .ult .w64) (.var 1) (.var 12) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 43) (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 36) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 47) (.var 6) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 40) (.var 0) (.let1 (.trunc .w32) (.var 8)
  (.store 4 (.var 0) (.var 1) (.let1 .id (.var 4) (.let2 (.add .w64) (.var 10) (.var 0) (.let2
  (.add .w64) (.var 12) (.imm 1) (.jump 0 [(.var 0), (.var 1)]))))))))))))) (.group [(.let2 (.cmp
  .ult .w64) (.var 0) (.var 46) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add
  .w64) (.var 37) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.lshr .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 46) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 .id (.var 32) (.let2 (.sub .w64)
  (.var 1) (.var 0) (.let2 (.add .w64) (.var 57) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 50) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64)
  (.var 62) (.var 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 55) (.var 0)
  (.let2 (.add .w64) (.var 3) (.imm 1) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 2)
  (.let2 (.mul .w64) (.var 5) (.imm 4) (.let2 (.add .w64) (.var 64) (.var 0) (.store 4 (.var 21)
  (.var 0) (.let2 (.add .w64) (.var 25) (.imm 1) (.jump 0 [(.var 0)]))))))))))))))))))))))))))))
  (.ret [])))] (.jump 0 [(.imm 1)]))))] (.jump 0 [(.imm 0), (.imm 1)]))))] (.jump 0 [(.imm
  1)]))))] (.jump 0 [(.imm 0)])) (.jump 0 []))))) (.jump 0 [])))))))))))))] (.jump 0 [(.var 0),
  (.var 0), (.imm 2)]))))))))))))))))))))))))))))))))

theorem ok_168 : UTblOkAt kbRawMod kbSigs 0 168 (.leaf uf_168) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 1)
      Kissat.NvCdcl.mem_of_Minimize rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_shrink_block` (id 171, `Src.Minimize[4]`). -/
@[expose] def uf_171 : UFlat :=
  (.let2 (.add .w64) (.var 4) (.imm 136) (.load 8 (.var 0) (.let2 (.add .w64) (.var 6) (.imm 72)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 80) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 10) (.imm 88) (.load 8 (.var 0) (.let2 (.add .w64) (.var 12) (.imm 96) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 14) (.imm 416) (.load 8 (.var 0) (.let2 (.add .w64) (.var 16) (.imm
  112) (.load 8 (.var 0) (.let2 (.add .w64) (.var 18) (.imm 776) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 20) (.imm 48) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 20) (.var 21) (.group
  [(.let2 (.cmp .ult .w64) (.var 0) (.var 23) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4)
  (.let2 (.add .w64) (.var 21) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1)
  (.let1 .id (.var 0) (.let2 (.add .w64) (.var 23) (.var 0) (.let1 .id (.var 2) (.let2 (.add .w64)
  (.var 25) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 8) (.let1 .id (.var 1) (.let1 .id
  (.var 1) (.let2 .or (.var 1) (.var 0) (.let1 (.trunc .w8) (.var 0) (.store 1 (.var 0) (.var 8)
  (.let2 (.mul .w64) (.var 16) (.imm 4) (.let2 (.add .w64) (.var 25) (.var 0) (.store 4 (.var 12)
  (.var 0) (.let2 (.add .w64) (.var 18) (.imm 1) (.let2 (.add .w64) (.var 18) (.imm 1) (.jump 0
  [(.var 1), (.var 0)]))))))))))))))))))))) (.group [(.group [(.group [(.let2 (.cmp .ult .w64)
  (.var 0) (.var 4) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var
  18) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 29) (.var 0) (.let1
  .id (.var 2) (.let2 (.add .w64) (.var 31) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm
  247) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 .and (.var 1) (.var 0) (.let1 (.trunc .w8)
  (.var 0) (.store 1 (.var 0) (.var 8) (.let2 (.add .w64) (.var 14) (.imm 1) (.jump 0 [(.var
  0)])))))))))))))))) (.ret [(.imm 0)])))] (.jump 0 [(.imm 0)]))] (.jnz (.var 2) (.jump 0 [])
  (.let2 (.cmp .eq .w32) (.var 1) (.imm 4294967295) (.jnz (.var 0) (.jump 0 []) (.group [(.let2
  (.cmp .ult .w64) (.var 0) (.var 31) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2
  (.add .w64) (.var 29) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 3)
  (.imm 1) (.jump 0 [(.var 0)]))))) (.let2 (.mul .w64) (.var 33) (.imm 4) (.let2 (.add .w64) (.var
  29) (.var 0) (.let2 .xor (.var 6) (.imm 1) (.store 4 (.var 0) (.var 1) (.group [(.let2 (.cmp
  .ult .w64) (.var 0) (.var 10) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add
  .w64) (.var 24) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 35)
  (.var 0) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 37) (.var 0) (.load 1 (.var 0) (.let1
  (.trunc .w8) (.imm 247) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 .and (.var 1) (.var 0)
  (.let1 (.trunc .w8) (.var 0) (.store 1 (.var 0) (.var 8) (.let1 (.trunc .w8) (.imm 2) (.call 167
  [(.var 53), (.var 11), (.var 0)] (.let2 (.add .w64) (.var 15) (.imm 1) (.jump 0 [(.var
  0)])))))))))))))))))) (.ret [(.imm 1)])))] (.jump 0 [(.imm 0)]))))))))] (.jump 0 [(.var
  31)]))))))] (.group [(.jnz (.var 2) (.jump 1 [(.var 4), (.var 3), (.var 2), (.var 1), (.var 0)])
  (.group [(.group [(.group [(.jump 4 [(.var 8), (.var 7), (.var 0), (.var 2), (.var 1)])] (.let2
  (.cmp .ne .w64) (.var 7) (.imm 1) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.var 3)]))))]
  (.jnz (.var 2) (.jump 0 []) (.let2 (.cmp .eq .w64) (.var 7) (.imm 1) (.jnz (.var 0) (.jump 0 [])
  (.let2 (.cmp .eq .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.let2 (.sub .w64) (.var 2)
  (.imm 1) (.let2 (.lshr .w32) (.var 4) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0)
  (.imm 4294967295) (.jnz (.var 0) (.jump 3 [(.var 16), (.var 15), (.imm 1), (.var 10), (.var 6)])
  (.let2 .and (.var 1) (.imm 2147483648) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.group [(.group
  [(.group [(.group [(.jump 6 [(.var 0), (.var 3), (.var 2), (.var 19), (.var 15)])] (.jnz (.var
  1) (.jump 0 [(.var 3)]) (.let2 (.sub .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0)]))))] (.let2
  (.cmp .ult .w32) (.var 0) (.var 4) (.jnz (.var 0) (.jnz (.var 2) (.jump 0 []) (.group [(.let2
  (.lshr .w32) (.var 0) (.imm 1) (.group [(.let2 (.add .w32) (.var 6) (.imm 1) (.jump 3 [(.var 3),
  (.var 2), (.var 1), (.var 0)]))] (.let2 (.cmp .ne .w32) (.var 1) (.var 21) (.jnz (.var 0) (.let1
  .id (.var 1) (.let2 (.cmp .ult .w64) (.var 0) (.var 36) (.jnz (.var 0) (.let1 .id (.var 3)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 49) (.var 0) (.load 4 (.var 0)
  (.let2 (.cmp .ugt .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 .id (.var 8) (.let2 (.add .w64)
  (.var 55) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 8) (.let1 .id (.var 1) (.let1 .id
  (.var 1) (.let2 .and (.var 1) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 0) (.let2
  (.cmp .eq .w32) (.var 2) (.var 0) (.jnz (.var 0) (.group [(.jump 1 [(.var 2), (.var 1), (.var
  0)])] (.let1 .id (.var 18) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 64)
  (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ult .w32) (.var 0) (.var 73) (.jnz (.var 0) (.group
  [(.jump 1 [(.var 30), (.var 29), (.var 0)])] (.call 170 [(.var 77), (.var 24), (.var 23)] (.jnz
  (.var 0) (.jump 0 [(.var 28)]) (.jump 0 [(.imm 1)])))) (.group [(.jump 1 [(.var 2), (.var 1),
  (.var 0)])] (.let1 .id (.var 23) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  69) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.var 78) (.jnz (.var 0) (.let2
  (.cmp .ult .w64) (.var 33) (.var 62) (.jnz (.var 0) (.let1 .id (.var 29) (.let2 (.add .w64)
  (.var 76) (.var 0) (.let1 .id (.var 31) (.let2 (.add .w64) (.var 78) (.var 0) (.load 1 (.var 0)
  (.let1 (.trunc .w8) (.imm 8) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 .or (.var 1) (.var
  0) (.let1 (.trunc .w8) (.var 0) (.store 1 (.var 0) (.var 8) (.let2 (.mul .w64) (.var 44) (.imm
  4) (.let2 (.add .w64) (.var 78) (.var 0) (.store 4 (.var 41) (.var 0) (.let2 (.add .w64) (.var
  46) (.imm 1) (.let2 (.add .w64) (.var 48) (.imm 1) (.jump 0 [(.var 0), (.var 1), (.var
  47)]))))))))))))))))) (.jump 0 [(.var 35), (.var 34), (.imm 1)]))) (.jump 0 [(.var 34), (.var
  33), (.imm 1)]))))))))))))))) (.jump 0 [(.var 24), (.var 23), (.var 22)])))))))))))) (.jump 0
  [(.var 14), (.var 13), (.var 12)]))))))) (.jump 0 [(.var 9), (.var 8), (.var 7)])))) (.jump 0
  [(.var 7), (.var 6), (.var 5)])))))] (.jnz (.var 7) (.let2 .and (.var 10) (.imm 2147483647)
  (.jump 0 [(.var 0)])) (.let1 .id (.var 10) (.let2 (.add .w64) (.var 0) (.imm 3) (.let1 .id (.var
  3) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 39) (.var 0) (.load 4 (.var 0) (.jump 0 [(.var 0)]))))))))))) (.jump 0 []))))] (.jump 0
  [(.var 20), (.var 19), (.var 1), (.imm 0)]))] (.jnz (.var 0) (.jump 0 [(.var 13), (.imm 1)])
  (.let1 .id (.var 3) (.let2 (.add .w64) (.var 0) (.imm 3) (.let2 (.cmp .ugt .w64) (.var 0) (.var
  25) (.jnz (.var 0) (.jump 4 [(.var 21), (.var 20), (.imm 1), (.var 15), (.var 11)]) (.let1 .id
  (.var 6) (.let2 (.add .w64) (.var 0) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 33) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ult .w32) (.var 0) (.imm 3) (.jnz (.var
  0) (.jump 4 [(.var 27), (.var 26), (.imm 1), (.var 21), (.var 17)]) (.let1 .id (.var 12) (.let2
  (.add .w64) (.var 0) (.imm 3) (.let1 .id (.var 3) (.let2 (.add .w64) (.var 1) (.var 0) (.let2
  (.cmp .ugt .w64) (.var 0) (.var 36) (.jnz (.var 0) (.jump 4 [(.var 32), (.var 31), (.imm 1),
  (.var 26), (.var 22)]) (.group [(.jump 1 [(.var 27), (.var 6)])] (.let2 (.add .w64) (.var 59)
  (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2
  (.add .w64) (.var 62) (.imm 600) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2
  (.add .w64) (.var 65) (.imm 600) (.store 8 (.var 1) (.var 0) (.jump 0 [])))))) (.jump 0
  [])))))))))))))))))))))))))))))))))))))))))] (.group [(.jnz (.imm 1) (.let2 (.add .w64) (.var
  32) (.imm 144) (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 2) (.var 0) (.jnz (.var 0) (.jump
  1 [(.imm 1), (.var 5), (.var 3)]) (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var
  22) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.let1 .id (.var 0) (.let2
  (.add .w64) (.var 32) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 8) (.let1 .id (.var
  1) (.let1 .id (.var 1) (.let2 .and (.var 1) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id
  (.var 0) (.let2 (.cmp .ne .w32) (.var 2) (.var 0) (.jnz (.var 0) (.jump 1 [(.var 20), (.var 11),
  (.var 17)]) (.let2 (.cmp .eq .w64) (.var 17) (.imm 0) (.jnz (.var 0) (.jump 1 [(.imm 1), (.var
  20), (.var 18)]) (.let2 (.sub .w64) (.var 18) (.imm 1) (.jump 0 [(.var
  0)]))))))))))))))))))))))) (.jump 1 [(.var 3), (.var 2), (.var 0)]))] (.jump 0 [(.var 0)]))))]
  (.jump 0 [(.var 3), (.var 2), (.imm 0), (.imm 4294967295), (.var 22)])))))] (.jump 0 [(.imm 0),
  (.var 22)])))))))))))))))))))))

theorem ok_171 : UTblOkAt kbRawMod kbSigs 0 171 (.leaf uf_171) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 4)
      Kissat.NvCdcl.mem_of_Minimize rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_shrink_and_minimize_impl` (id 172, `Src.Minimize[5]`). -/
@[expose] def uf_172 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 776) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 192)
  (.load 8 (.var 0) (.group [(.group [(.let2 (.add .w64) (.var 4) (.imm 344) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 0) (.var 2) (.let2 (.add .w64) (.var 7) (.imm 344) (.store 8 (.var 1)
  (.var 0) (.ret []))))))] (.let2 (.cmp .ule .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.jump 0 [])
  (.let2 (.cmp .ugt .w64) (.var 1) (.var 3) (.jnz (.var 0) (.jump 0 []) (.call 168 [(.var 6)]
  (.let2 (.add .w64) (.var 6) (.imm 136) (.load 8 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 80)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 10) (.imm 360) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 12) (.imm 272) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 13) (.imm 280) (.store
  8 (.imm 0) (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 11) (.jnz (.var 0) (.let2
  (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.load 4 (.var 0) (.let2
  (.lshr .w32) (.var 0) (.imm 1) (.let1 (.trunc .w8) (.imm 2) (.call 167 [(.var 21), (.var 1),
  (.var 0)] (.let2 (.add .w64) (.var 6) (.imm 1) (.jump 0 [(.var 0)])))))))) (.group [(.let2 (.cmp
  .ult .w64) (.var 0) (.var 13) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add
  .w64) (.var 11) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.let1 .id
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0) (.load 4
  (.var 0) (.let2 (.mul .w64) (.var 9) (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0) (.load 4
  (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2
  (.add .w64) (.var 18) (.imm 1) (.group [(.group [(.group [(.jump 3 [(.var 0)])] (.let2 (.sub
  .w64) (.var 0) (.var 21) (.let2 (.cmp .uge .w64) (.var 0) (.imm 2) (.jnz (.var 0) (.group
  [(.jump 1 [])] (.call 171 [(.var 40), (.var 23), (.var 2), (.var 14), (.var 3)] (.jnz (.var 0)
  (.let2 (.add .w64) (.var 41) (.imm 848) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 26) (.imm 4)
  (.let2 (.add .w64) (.var 36) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1)
  (.group [(.jump 1 [])] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 46) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 49) (.imm 1144) (.load 8 (.var 0) (.let2 (.cmp .ult .w64)
  (.var 0) (.var 49) (.jnz (.var 0) (.let2 (.add .w64) (.var 52) (.imm 1144) (.load 8 (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0) (.store 4 (.var 9)
  (.var 0) (.let2 (.add .w64) (.var 56) (.imm 1144) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0)
  (.imm 1) (.let2 (.add .w64) (.var 59) (.imm 1144) (.store 8 (.var 1) (.var 0) (.jump 0
  []))))))))))) (.jump 0 []))))) (.jump 0 []))))))))))) (.group [(.let2 (.cmp .ult .w64) (.var 0)
  (.var 4) (.jnz (.var 0) (.group [(.let2 (.add .w64) (.var 1) (.imm 1) (.jump 1 [(.var 0)]))]
  (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 36) (.var 0) (.load 4 (.var 0)
  (.call 169 [(.var 46), (.var 0), (.imm 0), (.imm 0)] (.jnz (.var 0) (.let2 (.mul .w64) (.var 5)
  (.imm 4) (.let2 (.add .w64) (.var 40) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.jump 0
  [])))) (.jump 0 []))))))) (.jump 1 [])))] (.jump 0 [(.var 24)]))))) (.jump 0 [])))))] (.let2
  (.cmp .ult .w64) (.var 0) (.var 34) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2
  (.add .w64) (.var 32) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.let1
  .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 35) (.var 0) (.load 4
  (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.var 21) (.jnz (.var 0) (.let2 (.mul .w64) (.var 10)
  (.imm 4) (.let2 (.add .w64) (.var 41) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0)
  (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 42)
  (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.group [(.let2 (.add .w64) (.var 20) (.imm 1)
  (.jump 2 [(.var 1), (.var 0)]))] (.let2 (.cmp .ugt .w64) (.var 0) (.var 20) (.jnz (.var 0)
  (.jump 0 [(.var 1)]) (.jump 0 [(.var 21)]))))))))))))) (.jump 0 []))))))))))) (.jump 0 []))))]
  (.jump 0 [(.var 1), (.var 0)])))))))))))))))))))) (.group [(.let2 (.cmp .ult .w64) (.var 0)
  (.var 16) (.jnz (.var 0) (.group [(.let2 (.add .w64) (.var 2) (.imm 1) (.jump 1 [(.var 1), (.var
  0)]))] (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0) (.load 4 (.var
  0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let2 (.mul .w64) (.var 6)
  (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0) (.let2 (.mul .w64) (.var 7) (.imm 4) (.let2 (.add
  .w64) (.var 20) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 3) (.let2 (.add .w64) (.var
  11) (.imm 1) (.jump 0 [(.var 0)])))))))) (.jump 0 [(.var 6)]))))))) (.let2 (.add .w64) (.var 21)
  (.imm 72) (.load 8 (.var 0) (.group [(.let2 (.add .w64) (.var 23) (.imm 272) (.store 8 (.imm 0)
  (.var 0) (.let2 (.add .w64) (.var 24) (.imm 280) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64)
  (.var 25) (.imm 192) (.store 8 (.var 7) (.var 0) (.group [(.let2 (.add .w64) (.var 26) (.imm
  352) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 24) (.var 9) (.let2 (.add .w64) (.var 1) (.var
  0) (.let2 (.add .w64) (.var 30) (.imm 352) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var
  31) (.imm 344) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.var 14) (.let2 (.add .w64) (.var
  34) (.imm 344) (.store 8 (.var 1) (.var 0) (.ret []))))))))))))] (.let2 (.cmp .ugt .w64) (.var
  7) (.imm 2) (.jnz (.var 0) (.let2 (.sub .w64) (.var 8) (.imm 1) (.group [(.let2 (.cmp .ult .w64)
  (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 2) (.imm 4) (.let2 (.add .w64) (.var
  24) (.var 0) (.load 4 (.var 0) (.let2 (.mul .w64) (.var 5) (.imm 4) (.let2 (.add .w64) (.var 27)
  (.var 0) (.let2 (.mul .w64) (.var 6) (.imm 4) (.let2 (.add .w64) (.var 29) (.var 0) (.load 4
  (.var 0) (.store 4 (.var 0) (.var 3) (.let2 (.mul .w64) (.var 9) (.imm 4) (.let2 (.add .w64)
  (.var 32) (.var 0) (.store 4 (.var 7) (.var 0) (.let2 (.add .w64) (.var 12) (.imm 1) (.let2
  (.sub .w64) (.var 12) (.imm 1) (.jump 0 [(.var 1), (.var 0)]))))))))))))))) (.group [(.let2
  (.cmp .ult .w64) (.var 0) (.var 13) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2
  (.add .w64) (.var 26) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 1) (.let2 (.lshr .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 30) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 10) (.imm 1) (.group
  [(.group [(.let2 (.sub .w64) (.var 0) (.imm 1) (.group [(.let2 (.cmp .ult .w64) (.var 1) (.var
  0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 2) (.imm 4) (.let2 (.add .w64) (.var 41) (.var 0)
  (.load 4 (.var 0) (.let2 (.mul .w64) (.var 5) (.imm 4) (.let2 (.add .w64) (.var 44) (.var 0)
  (.let2 (.mul .w64) (.var 6) (.imm 4) (.let2 (.add .w64) (.var 46) (.var 0) (.load 4 (.var 0)
  (.store 4 (.var 0) (.var 3) (.let2 (.mul .w64) (.var 9) (.imm 4) (.let2 (.add .w64) (.var 49)
  (.var 0) (.store 4 (.var 7) (.var 0) (.let2 (.add .w64) (.var 12) (.imm 1) (.let2 (.sub .w64)
  (.var 12) (.imm 1) (.jump 0 [(.var 1), (.var 0)]))))))))))))))) (.jump 3 [(.var 4)])))] (.jump 0
  [(.var 13), (.var 0)])))] (.let2 (.cmp .ult .w64) (.var 0) (.var 25) (.jnz (.var 0) (.let2 (.mul
  .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 38) (.var 0) (.load 4 (.var 0) (.let1 .id (.var
  0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64) (.var 1) (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 42) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32)
  (.var 0) (.var 12) (.jnz (.var 0) (.let2 (.add .w64) (.var 11) (.imm 1) (.jump 1 [(.var 0)]))
  (.jump 0 [])))))))))))) (.jump 0 []))))] (.jump 0 [(.var 0)])))))))))))) (.jump 2 [])))] (.jump
  0 [(.imm 1)]))))] (.jump 0 [(.imm 1), (.var 0)]))) (.jump 0 []))))))))))] (.let2 (.add .w64)
  (.var 23) (.imm 280) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 25) (.jnz (.var 0) (.let2 (.add .w64) (.var 5)
  (.var 1) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 3)
  (.imm 1) (.jump 0 [(.var 0)]))))) (.jump 1 [])))] (.jump 0 [(.imm 0)])) (.let2 (.add .w64) (.var
  26) (.imm 240) (.load 8 (.var 0) (.group [(.let2 (.add .w64) (.var 29) (.imm 272) (.load 8 (.var
  0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 4)
  (.let2 (.add .w64) (.var 5) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.add .w64) (.var 6)
  (.imm 1) (.jump 1 [(.var 0)]))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 34)
  (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 15) (.var 0) (.let1 (.trunc .w8)
  (.imm 0) (.store 1 (.var 0) (.var 1) (.jump 0 []))))) (.jump 0 [])))))))) (.jump 1 [])))))]
  (.jump 0 [(.imm 0)])))))))))))))] (.jump 0 [(.imm 1), (.imm 1)]))))] (.jump 0 [(.imm 1)]))))]
  (.jump 0 [(.imm 0)]))))))))))))))))))] (.let2 (.add .w64) (.var 4) (.imm 520) (.load 8 (.var 0)
  (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 7) (.imm 336)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 10) (.imm 336)
  (.store 8 (.var 1) (.var 0) (.jump 0 [])))))) (.jump 0 []))))))))))

theorem ok_172 : UTblOkAt kbRawMod kbSigs 0 172 (.leaf uf_172) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 5)
      Kissat.NvCdcl.mem_of_Minimize rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_eagerly_subsume_last_learned` (id 175, `Src.Learn[2]`). -/
@[expose] def uf_175 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 808) (.load 8 (.var 0) (.let2 (.add .w64) (.var 3) (.imm 136)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 5) (.imm 112) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 7) (.imm 936) (.load 8 (.var 0) (.let2 (.add .w64) (.var 9) (.imm 64) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 11) (.imm 80) (.load 8 (.var 0) (.let2 (.add .w64) (.var 13) (.imm 88)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 15) (.imm 192) (.load 8 (.var 0) (.group [(.let2
  (.cmp .ult .w64) (.var 0) (.var 1) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2
  (.add .w64) (.var 15) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var
  20) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var
  7) (.imm 1) (.jump 0 [(.var 0)]))))))))) (.group [(.let2 (.cmp .ult .w64) (.var 1) (.imm 4)
  (.jnz (.var 0) (.let2 (.mul .w64) (.var 2) (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0) (.load
  4 (.var 0) (.group [(.let2 (.add .w64) (.var 6) (.imm 1) (.jump 1 [(.var 0), (.var 1)]))] (.let2
  (.cmp .ne .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.add .w64)
  (.var 0) (.imm 3) (.let2 (.add .w64) (.var 28) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .ule
  .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let1 .id (.var 6) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 26) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 10) (.let2 (.add .w64)
  (.var 0) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0)
  (.load 4 (.var 0) (.group [(.jump 1 [(.var 0)])] (.let2 .and (.var 5) (.imm 524288) (.let2 (.cmp
  .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 .and (.var 7) (.imm 4194304) (.let2 (.cmp .ne
  .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 .id (.var 4) (.let2 (.cmp .ugt .w64) (.var 0)
  (.var 28) (.jnz (.var 0) (.let1 .id (.var 21) (.let2 (.add .w64) (.var 0) (.imm 3) (.let1 .id
  (.var 8) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 50) (.imm 48) (.load 8
  (.var 0) (.let2 (.cmp .ule .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let1 .id (.var 13) (.group
  [(.group [(.jump 2 [(.var 0)])] (.let2 (.cmp .eq .w64) (.var 2) (.imm 0) (.jnz (.var 0) (.group
  [(.group [(.jump 2 [(.var 0)])] (.jnz (.var 1) (.jump 0 [(.var 39)]) (.let1 .id (.var 35) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 55) (.var 0) (.let2 .or (.var 28) (.imm
  524288) (.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 64) (.imm 472) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 0) (.imm 3) (.let1 .id (.var 27) (.let2 (.add .w64) (.var 1) (.var 0)
  (.let2 (.add .w64) (.var 69) (.imm 472) (.store 8 (.var 1) (.var 0) (.group [(.let2 (.mul .w64)
  (.var 50) (.imm 4) (.let2 (.add .w64) (.var 62) (.var 0) (.store 4 (.imm 4294967295) (.var 0)
  (.let2 (.add .w64) (.var 72) (.imm 968) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1)
  (.let2 (.add .w64) (.var 75) (.imm 968) (.store 8 (.var 1) (.var 0) (.jump 1 [(.imm
  1)])))))))))] (.let2 (.add .w64) (.var 70) (.imm 496) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 73) (.imm 496) (.load 8 (.var 0)
  (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 76) (.imm 496) (.store 8 (.var 1)
  (.var 0) (.jump 0 [])))))) (.jump 0 []))))))))))))))))))))] (.group [(.let2 (.cmp .ult .w32)
  (.var 0) (.var 19) (.jnz (.var 0) (.let1 .id (.var 35) (.let2 (.add .w64) (.var 0) (.imm 3)
  (.let1 .id (.var 3) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 58) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.add .w32) (.var 8)
  (.imm 1) (.jump 1 [(.var 0)]))] (.let1 .id (.var 0) (.let2 (.add .w64) (.var 68) (.imm 776)
  (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2
  (.cmp .ult .w64) (.var 4) (.var 0) (.jnz (.var 0) (.let1 .id (.var 6) (.let2 (.add .w64) (.var
  63) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1)
  (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sgt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2
  (.lshr .w32) (.var 13) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 70) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let2 (.lshr .w32) (.var 19) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 74) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0)
  (.var 66) (.jnz (.var 0) (.jump 2 [(.imm 1), (.var 33)]) (.jump 0 [])))))))) (.jump 0 []))))))))
  (.jump 0 []))))))))) (.jump 0 [])))))))))))))))) (.jump 1 [(.imm 0), (.var 1)])))] (.jump 0
  [(.imm 0)]))) (.jump 0 [(.var 37)]))))] (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 17)
  (.jnz (.var 0) (.group [(.let2 (.add .w32) (.var 3) (.imm 1) (.jump 1 [(.var 2), (.var 1), (.var
  0)]))] (.let1 .id (.var 33) (.let2 (.add .w64) (.var 0) (.imm 3) (.let1 .id (.var 3) (.let2
  (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 56)
  (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 63) (.var 0) (.load 1
  (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .ne
  .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.sub .w64) (.var 17) (.imm 1) (.let2 (.cmp .eq
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 2 [(.var 1), (.var 18), (.var 17)]) (.jump 0
  [(.var 1), (.var 18)])))) (.let2 (.sub .w64) (.var 16) (.imm 1) (.let2 (.cmp .ult .w64) (.var 0)
  (.var 18) (.jnz (.var 0) (.jump 2 [(.var 19), (.var 1), (.var 17)]) (.jump 0 [(.var 19), (.var
  1)])))))))))))))))))))) (.jump 1 [(.var 3), (.var 2), (.var 1)])))] (.jump 0 [(.var 37), (.var
  0), (.imm 0)])))) (.jump 0 [(.var 32)]))))))))) (.jump 0 [(.var 25)])))) (.jump 0 [(.var
  23)])))) (.jump 0 [(.var 21)])))))))))))))) (.jump 0 [(.var 10)]))))))) (.jump 0 [(.var
  5)]))))))) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 6) (.jnz (.var 0) (.let2 (.mul .w64)
  (.var 1) (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0)
  (.let2 (.add .w64) (.var 25) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1)
  (.let2 (.add .w64) (.var 7) (.imm 1) (.jump 0 [(.var 0)]))))))))) (.group [(.group [(.ret [])]
  (.let2 (.cmp .ult .w64) (.var 23) (.imm 2147483648) (.jnz (.var 0) (.group [(.let2 (.cmp .ugt
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64)
  (.var 19) (.var 0) (.let2 (.sub .w64) (.var 3) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 22) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 4) (.let2 (.sub
  .w64) (.var 7) (.imm 1) (.jump 0 [(.var 0)]))))))))) (.let1 (.sext .w32 .w64) (.imm 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0) (.let1 (.trunc .w32) (.var
  29) (.store 4 (.var 0) (.var 1) (.jump 1 []))))))))] (.jump 0 [(.imm 3)])) (.jump 0 []))))]
  (.jnz (.var 3) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.imm 4) (.jnz (.var 0) (.let2 (.mul
  .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0) (.load 4 (.var 0) (.group [(.let2
  (.add .w64) (.var 5) (.imm 1) (.jump 1 [(.var 1), (.var 0)]))] (.let2 (.cmp .ne .w32) (.var 0)
  (.imm 4294967295) (.jnz (.var 0) (.let2 (.mul .w64) (.var 6) (.imm 4) (.let2 (.add .w64) (.var
  23) (.var 0) (.store 4 (.var 3) (.var 0) (.let2 (.add .w64) (.var 8) (.imm 1) (.jump 0 [(.var
  0)]))))) (.jump 0 [(.var 6)]))))))) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.imm 4) (.jnz
  (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0) (.store 4
  (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0)]))))) (.jump
  2 [])))] (.jump 0 [(.var 2)]))))] (.jump 0 [(.imm 0), (.imm 0)])) (.jump 0 [])))))] (.jump 0
  [(.imm 0)]))))] (.jump 0 [(.imm 0), (.imm 0)]))))] (.jump 0 [(.imm 0)]))))))))))))))))))

theorem ok_175 : UTblOkAt kbRawMod kbSigs 0 175 (.leaf uf_175) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 2)
      Kissat.NvCdcl.mem_of_Learn rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_learn_clause` (id 176, `Src.Learn[3]`). -/
@[expose] def uf_176 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 136) (.load 8 (.var 0) (.let2 (.add .w64) (.var 3) (.imm 80)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 5) (.imm 64) (.load 8 (.var 0) (.let1 (.sext .w32
  .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0) (.load
  4 (.var 0) (.let2 (.add .w64) (.var 11) (.imm 192) (.load 8 (.var 0) (.let2 (.cmp .eq .w64)
  (.var 0) (.imm 1) (.jnz (.var 0) (.call 173 [(.var 14), (.imm 0)] (.call 67 [(.var 15), (.var
  0)] (.let1 .id (.var 4) (.let2 (.add .w64) (.var 9) (.var 0) (.load 1 (.var 0) (.let1 (.trunc
  .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .ne
  .w32) (.var 1) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 62 [(.var 22), (.var 11), (.imm
  4294967295), (.imm 0)] (.group [(.call 175 [(.var 22), (.imm 4294967295)] (.ret [(.imm 1)]))]
  (.let2 (.add .w64) (.var 22) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.let2 (.add .w64) (.var 25) (.imm 1032) (.store 8 (.imm 1) (.var 0) (.jump 0
  []))) (.jump 0 []))))))))))))))))) (.let2 (.add .w64) (.var 14) (.imm 192) (.load 8 (.var 0)
  (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 1) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1)
  (.imm 4) (.let2 (.add .w64) (.var 16) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0) (.load 4 (.var 0) (.group [(.group [(.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 26) (.var 0) (.store 4 (.var 9) (.var 0) (.let2
  (.add .w64) (.var 13) (.imm 1) (.jump 2 [(.var 0)])))))] (.let2 (.cmp .ugt .w64) (.var 0) (.imm
  1) (.jnz (.var 0) (.let2 (.sub .w64) (.var 1) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 28) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.lshr .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 32) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ult .w32) (.var 0) (.var 12)
  (.jnz (.var 0) (.let2 (.mul .w64) (.var 12) (.imm 4) (.let2 (.add .w64) (.var 38) (.var 0)
  (.let2 (.sub .w64) (.var 14) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 41) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 4) (.let2 (.sub .w64) (.var 18)
  (.imm 1) (.jump 1 [(.var 0)]))))))))) (.jump 0 []))))))))))))) (.jump 0 []))))] (.jump 0 [(.var
  10)]))))))))))) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 17) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 1) (.let2 (.lshr .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 21) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.group [(.call 173 [(.var 30),
  (.var 0)] (.call 67 [(.var 31), (.var 0)] (.group [(.let2 (.add .w64) (.var 31) (.imm 192)
  (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0) (.let1 (.trunc .w32) (.var 33) (.call 68 [(.var
  35), (.var 1), (.var 0), (.imm 1)] (.group [(.group [(.let2 (.cmp .eq .w64) (.var 1) (.imm
  4294967295) (.jnz (.var 0) (.let2 (.add .w64) (.var 39) (.imm 760) (.store 8 (.imm 1) (.var 0)
  (.ret [(.imm 0)]))) (.let1 .id (.var 28) (.let2 (.add .w64) (.var 33) (.var 0) (.load 1 (.var 0)
  (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1)
  (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.group [(.let1
  (.trunc .w32) (.var 9) (.group [(.let1 (.trunc .w32) (.var 18) (.call 62 [(.var 49), (.var 38),
  (.var 1), (.var 0)] (.call 175 [(.var 49), (.var 12)] (.ret [(.imm 1)]))))] (.let2 (.cmp .eq
  .w64) (.var 10) (.imm 4294967294) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 47) (.var 0) (.load 4 (.var 0) (.let2 .and
  (.var 0) (.imm 2147483647) (.let2 .or (.var 0) (.imm 2147483648) (.group [(.jump 1 [(.var 0)])]
  (.let2 (.cmp .ugt .w64) (.var 24) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 55) (.imm 88)
  (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 56) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.let1
  .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 7) (.var 0) (.load 4
  (.var 0) (.group [(.jump 1 [(.var 0)])] (.let2 (.cmp .ne .w32) (.var 0) (.imm 4294967295) (.jnz
  (.var 0) (.let2 .and (.var 1) (.imm 2147483648) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.jump 0 [(.var 3)]) (.jump 0 [(.var 15)])))) (.jump 0 [(.var 13)])))))))))))))))
  (.jump 0 [(.var 1)])))))))))) (.jump 0 [(.var 1)])))))] (.let2 (.cmp .ne .w64) (.var 9) (.imm
  4294967294) (.jnz (.var 0) (.let2 (.add .w64) (.var 47) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp
  .ult .w64) (.var 12) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 50) (.imm 112) (.load 8
  (.var 0) (.let2 (.mul .w64) (.var 15) (.imm 4) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul
  .w64) (.var 17) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0) (.load 4 (.var 0) (.let2 (.shl
  .w32) (.imm 31) (.imm 27) (.let2 .or (.var 1) (.var 0) (.store 4 (.var 0) (.var 5) (.jump 0
  []))))))))))) (.jump 0 []))))) (.jump 0 []))))))))))))))] (.let2 (.cmp .eq .w64) (.var 1) (.imm
  4294967295) (.jnz (.var 0) (.let2 (.cmp .ult .w64) (.var 1) (.imm 3) (.jnz (.var 0) (.group
  [(.let2 (.add .w64) (.var 40) (.imm 192) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0) (.let1
  (.trunc .w32) (.var 42) (.call 68 [(.var 44), (.var 1), (.var 0), (.imm 1)] (.let2 (.add .w64)
  (.var 7) (.imm 1) (.jump 2 [(.var 1), (.var 0)])))))))] (.let2 (.cmp .eq .w64) (.var 2) (.imm 0)
  (.jnz (.var 0) (.group [(.jump 1 [])] (.let2 (.add .w64) (.var 41) (.imm 464) (.load 8 (.var 0)
  (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 46 [(.var 44)] (.jump 0 []))
  (.jump 0 [])))))) (.group [(.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.ret [(.imm
  20)]) (.let2 (.cmp .ne .w64) (.var 1) (.imm 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add
  .w64) (.var 44) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.var 15) (.jnz
  (.var 0) (.ret [(.imm 1)]) (.let1 .id (.var 36) (.let2 (.add .w64) (.var 41) (.var 0) (.load 1
  (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32)
  (.var 1) (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0) (.ret [(.imm 1)]) (.jump 1
  [])))))))))))))))))] (.let2 (.cmp .eq .w64) (.var 3) (.imm 1) (.jnz (.var 0) (.call 158 [(.var
  42), (.imm 1)] (.jump 0 [(.var 0)])) (.call 159 [(.var 42)] (.jump 0 [(.var 0)])))))))) (.jump 0
  []))) (.jump 0 []))))] (.jump 0 [(.var 0), (.imm 0)])))))))] (.group [(.group [(.group [(.jump 3
  [])] (.let2 (.add .w64) (.var 31) (.imm 48) (.load 8 (.var 0) (.let2 (.add .w64) (.var 33) (.imm
  192) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 8)
  (.let2 (.add .w64) (.var 37) (.imm 32) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 2) (.var
  0) (.jnz (.var 0) (.call 158 [(.var 40), (.imm 1)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20)
  (.jnz (.var 0) (.ret [(.imm 20)]) (.let2 (.cmp .ne .w64) (.var 1) (.imm 1) (.jnz (.var 0) (.ret
  [(.imm 0)]) (.let2 (.add .w64) (.var 43) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .ne .w64)
  (.var 0) (.var 14) (.jnz (.var 0) (.ret [(.imm 1)]) (.let1 .id (.var 35) (.let2 (.add .w64)
  (.var 40) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var
  1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0)
  (.ret [(.imm 1)]) (.jump 0 [])))))))))))))))))) (.jump 0 []))))))))))))] (.let2 (.add .w64)
  (.var 31) (.imm 464) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.call 46 [(.var 34)] (.jump 0 [])) (.jump 0 []))))))] (.let2 (.add .w64) (.var 31) (.imm 48)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 33) (.imm 192) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 2) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 37) (.imm 32)
  (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.jump 0 []) (.let2
  (.add .w64) (.var 40) (.imm 40) (.load 8 (.var 0) (.let2 (.add .w64) (.var 42) (.imm 56) (.load
  8 (.var 0) (.let2 (.sub .w64) (.var 2) (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.imm 32) (.jnz
  (.var 0) (.jump 0 []) (.jump 1 []))))))))))))))))))))))] (.let2 (.add .w64) (.var 29) (.imm 160)
  (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 32) (.imm 160) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.jump 0 [(.var
  0)])))) (.jump 0 [(.var 3)])))))))))))))))))))] (.jump 0 [(.imm 2)]))))))))))))))))))

theorem ok_176 : UTblOkAt kbRawMod kbSigs 0 176 (.leaf uf_176) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 3)
      Kissat.NvCdcl.mem_of_Learn rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_analyze_reason_side_literals` (id 179, `Src.Analyze[2]`). -/
@[expose] def uf_179 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 3) (.imm 776) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 5) (.imm 1144) (.load 8 (.var 0) (.group [(.let2 (.add .w64) (.var 8) (.imm
  72) (.load 8 (.var 0) (.let2 (.add .w64) (.var 10) (.imm 848) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 12) (.imm 136) (.load 8 (.var 0) (.let2 (.add .w64) (.var 14) (.imm 80) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 16) (.imm 88) (.load 8 (.var 0) (.let2 (.add .w64) (.var 18)
  (.imm 112) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 14) (.jnz (.var 0)
  (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0) (.load 4 (.var 0)
  (.group [(.let2 (.add .w64) (.var 5) (.imm 1) (.jump 1 [(.var 1), (.var 0)]))] (.let1 .id (.var
  0) (.let2 (.cmp .ult .w64) (.var 0) (.var 22) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.add
  .w64) (.var 19) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 1)
  (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.var 9)
  (.let2 (.add .w64) (.var 26) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1)
  (.let2 (.mul .w64) (.var 17) (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0) (.store 4 (.var 14)
  (.var 0) (.let2 (.add .w64) (.var 19) (.imm 1) (.jump 0 [(.var 0)]))))))))) (.jump 0 [(.var
  14)]))))))))) (.jump 0 [(.var 7)])))))))) (.let2 (.add .w64) (.var 23) (.imm 192) (.load 8 (.var
  0) (.group [(.let2 (.add .w64) (.var 26) (.imm 272) (.store 8 (.var 1) (.var 0) (.let2 (.cmp .eq
  .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.ret []) (.group [(.group [(.let2 (.add .w64) (.var 29)
  (.imm 272) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2
  (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0) (.load 4 (.var 0) (.group
  [(.let2 (.add .w64) (.var 6) (.imm 1) (.jump 1 [(.var 0)]))] (.let1 .id (.var 0) (.let2 (.cmp
  .ult .w64) (.var 0) (.var 31) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 28)
  (.var 0) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.jump 0 []))))) (.jump 0
  [])))))))) (.ret [])))))] (.jump 0 [(.imm 0)]))] (.call 82 [(.var 28), (.imm 0)] (.jnz (.var 0)
  (.jump 0 []) (.call 89 [(.var 29)] (.jnz (.var 0) (.let2 (.mul .w64) (.var 4) (.imm 10) (.let2
  (.add .w64) (.var 31) (.imm 192) (.load 8 (.var 0) (.group [(.group [(.group [(.group [(.jump 4
  [])] (.let2 (.add .w64) (.var 35) (.imm 272) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0)
  (.var 6) (.jnz (.var 0) (.group [(.let2 (.add .w64) (.var 38) (.imm 272) (.load 8 (.var 0)
  (.let2 (.cmp .ugt .w64) (.var 0) (.var 14) (.jnz (.var 0) (.let2 (.add .w64) (.var 41) (.imm
  272) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 44) (.imm
  272) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 45) (.imm 272) (.load 8 (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 36) (.var 0) (.load 4 (.var 0)
  (.group [(.jump 1 [])] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 46) (.jnz
  (.var 0) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 43) (.var 0) (.let1 (.trunc .w8) (.imm 0)
  (.store 1 (.var 0) (.var 1) (.jump 0 []))))) (.jump 0 []))))))))))))))) (.call 83 [(.var 41),
  (.imm 0)] (.jump 1 []))))))] (.jump 0 [])) (.call 84 [(.var 38), (.imm 0)] (.jump 0 [])))))))]
  (.let2 (.cmp .ult .w64) (.var 0) (.var 1) (.jnz (.var 0) (.let2 (.add .w64) (.var 36) (.imm 272)
  (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 0) (.var 7) (.jnz (.var 0) (.let2 (.mul .w64)
  (.var 4) (.imm 4) (.let2 (.add .w64) (.var 26) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32)
  (.var 0) (.imm 1) (.group [(.group [(.let2 (.add .w64) (.var 9) (.imm 1) (.jump 3 [(.var 0)]))]
  (.group [(.group [(.jump 2 [])] (.let2 (.cmp .ne .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0)
  (.let1 .id (.var 1) (.let2 (.add .w64) (.var 0) (.imm 3) (.let2 (.add .w64) (.var 47) (.imm 48)
  (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let1 .id (.var 6)
  (.let2 (.add .w64) (.var 0) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 33) (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [])] (.let2 (.cmp .uge .w32) (.var 0)
  (.imm 3) (.jnz (.var 0) (.let1 .id (.var 12) (.let2 (.add .w64) (.var 0) (.imm 3) (.let1 .id
  (.var 3) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 60) (.imm 48) (.load 8
  (.var 0) (.let2 (.cmp .ule .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 63)
  (.imm 600) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 66)
  (.imm 600) (.store 8 (.var 1) (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 13) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 69) (.imm 272) (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var
  0) (.var 40) (.jnz (.var 0) (.let1 .id (.var 28) (.let2 (.add .w64) (.var 0) (.imm 3) (.let1 .id
  (.var 6) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 57) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.group [(.let2
  (.add .w32) (.var 12) (.imm 1) (.jump 1 [(.var 0)]))] (.let1 .id (.var 0) (.let2 (.cmp .ult
  .w64) (.var 0) (.var 76) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 68) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32) (.var 0) (.imm
  0) (.jnz (.var 0) (.let1 .id (.var 7) (.let2 (.add .w64) (.var 78) (.var 0) (.load 1 (.var 0)
  (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32)
  (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 94) (.imm 272) (.load 8 (.var 0)
  (.let2 (.cmp .ult .w64) (.var 0) (.var 91) (.jnz (.var 0) (.let1 .id (.var 17) (.let2 (.add
  .w64) (.var 88) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.let2 (.add
  .w64) (.var 100) (.imm 272) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 91) (.var 0) (.store 4 (.var 24) (.var 0) (.let2 (.add .w64) (.var 104) (.imm 272)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 107) (.imm 272)
  (.store 8 (.var 1) (.var 0) (.jump 0 []))))))))))))))) (.jump 0 []))))) (.jump 0 [])))))))))
  (.jump 0 []))))))) (.jump 0 []))))))))))))) (.jump 1 []))))) (.jump 1 [])))] (.jump 0 [(.imm
  0)]))))))) (.jump 0 []))))))))) (.jump 0 []))))))))) (.jump 0 []))))))) (.jump 0 []))))] (.let2
  (.cmp .ne .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let2 .and (.var 1) (.imm 2147483648)
  (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 .and (.var 3) (.imm 2147483647)
  (.let2 (.lshr .w32) (.var 0) (.imm 1) (.group [(.jump 2 [])] (.let1 .id (.var 0) (.let2 (.cmp
  .ult .w64) (.var 0) (.var 45) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 37) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32) (.var
  0) (.imm 0) (.jnz (.var 0) (.let1 .id (.var 7) (.let2 (.add .w64) (.var 47) (.var 0) (.load 1
  (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq
  .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 63) (.imm 272) (.load 8 (.var 0)
  (.let2 (.cmp .ult .w64) (.var 0) (.var 60) (.jnz (.var 0) (.let1 .id (.var 17) (.let2 (.add
  .w64) (.var 57) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.let2 (.add
  .w64) (.var 69) (.imm 272) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 60) (.var 0) (.store 4 (.var 24) (.var 0) (.let2 (.add .w64) (.var 73) (.imm 272)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 76) (.imm 272)
  (.store 8 (.var 1) (.var 0) (.jump 0 []))))))))))))))) (.jump 0 []))))) (.jump 0 [])))))))))
  (.jump 0 []))))))) (.jump 0 []))))))) (.jump 0 [])))) (.jump 0 [])))))] (.let1 .id (.var 0)
  (.let2 (.cmp .ult .w64) (.var 0) (.var 39) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 29) (.var 0) (.load 4 (.var 0) (.jump 0 [(.var
  0)]))))) (.jump 0 [(.imm 4294967295)]))))))))) (.jump 0 []))))) (.jump 0 []))))] (.jump 0 [(.imm
  0)]))] (.let2 (.cmp .ugt .w64) (.var 0) (.var 28) (.jnz (.var 0) (.jump 0 [(.var 29)]) (.jump 0
  [(.var 1)]))))))) (.jump 0 []))))))))))] (.let2 (.cmp .ule .w64) (.var 0) (.var 20) (.jnz (.var
  0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 3) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1)
  (.imm 4) (.let2 (.add .w64) (.var 16) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0)
  (.imm 1) (.group [(.let2 (.add .w64) (.var 6) (.imm 1) (.jump 1 [(.var 1), (.var 0)]))] (.let1
  .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 29) (.jnz (.var 0) (.let1 .id (.var 2)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0) (.load 4 (.var 0)
  (.let2 (.cmp .ugt .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 .id (.var 7) (.let2 (.add .w64)
  (.var 31) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 1) (.let1 .id
  (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.cmp .ult .w64) (.var
  20) (.var 42) (.jnz (.var 0) (.let1 .id (.var 15) (.let2 (.add .w64) (.var 39) (.var 0) (.let1
  (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.let2 (.mul .w64) (.var 24) (.imm 4) (.let2
  (.add .w64) (.var 40) (.var 0) (.store 4 (.var 20) (.var 0) (.let2 (.add .w64) (.var 26) (.imm
  1) (.jump 0 [(.var 0)]))))))))) (.jump 0 [(.var 21)]))) (.jump 0 [(.var 20)]))))))))) (.jump 0
  [(.var 13)]))))))) (.jump 0 [(.var 8)]))))))))) (.jump 1 [(.var 2)])))] (.jump 0 [(.var 5),
  (.imm 0)])) (.jump 0 [(.var 5)]))))))))] (.jump 0 [(.imm 0), (.imm 0)]))))))))))))))] (.let2
  (.cmp .ugt .w64) (.var 0) (.var 2) (.jnz (.var 0) (.jump 0 [(.var 3)]) (.jump 0 [(.var
  1)]))))))))))))

theorem ok_179 : UTblOkAt kbRawMod kbSigs 0 179 (.leaf uf_179) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 2)
      Kissat.NvCdcl.mem_of_Analyze rfl rfl (by t_kernel_rfl))
end

end LeanQbe.T.Examples.Bitblast.NvCdcl
