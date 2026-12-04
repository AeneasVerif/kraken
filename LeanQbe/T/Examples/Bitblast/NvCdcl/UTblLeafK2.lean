/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.NvCdcl.Sigs
import LeanQbe.T.FlatLemmas

/-!
# Bitblast+Kissat `UTbl` Leaf Certification Partition `K2`

Certifies 10 pre-compiled `UFlat` leaves via `t_kernel_rfl` (`<= std3`,
`0` `Kissat.Proof.*` / `Bitblast.Proofs.*` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Bitblast.Src.Full

public section
/-- `UFlat` for `kissat_schedule_backbone_candidates` (id 227, `Src.Backbone[0]`). -/
@[expose] def uf_227 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 776) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 800)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 4) (.imm 64) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 6) (.imm 848) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 9) (.jnz
  (.var 0) (.group [(.let2 (.add .w64) (.var 3) (.imm 1) (.jump 1 [(.var 2), (.var 1), (.var
  0)]))] (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.load 4 (.var
  0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 7) (.var 0) (.let2 (.add .w64) (.var 13)
  (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1
  (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.group
  [(.group [(.jump 2 [(.var 1), (.var 0)])] (.let2 (.mul .w64) (.var 16) (.imm 4) (.let2 (.add
  .w64) (.var 24) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 256) (.let2 (.cmp .ne
  .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 6) (.imm 4) (.let2 (.add .w64)
  (.var 25) (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 24) (.var 0)
  (.let2 .or (.var 0) (.imm 1) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 4) (.let2
  (.add .w64) (.var 12) (.imm 1) (.jump 0 [(.var 0), (.var 12)]))))))))) (.let2 (.add .w64) (.var
  5) (.imm 1) (.jump 0 [(.var 7), (.var 0)])))))))))] (.let2 (.mul .w64) (.var 14) (.imm 4) (.let2
  (.add .w64) (.var 22) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 128) (.let2 (.cmp
  .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 21) (.imm 4) (.let2 (.add
  .w64) (.var 23) (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 22) (.var 0)
  (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 3) (.let2 (.add .w64) (.var 26) (.imm 1)
  (.jump 0 [(.var 0), (.var 26)])))))))) (.let2 (.add .w64) (.var 20) (.imm 1) (.jump 0 [(.var
  22), (.var 0)]))))))))) (.jump 0 [(.var 16), (.var 15)])))))))))) (.jump 0 [(.var 8), (.var
  7)])))))))) (.group [(.ret [(.var 1)])] (.let2 (.cmp .ugt .w64) (.var 2) (.imm 0) (.jnz (.var 0)
  (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 13) (.jnz (.var 0) (.group [(.let2 (.add .w64)
  (.var 2) (.imm 1) (.jump 1 [(.var 1), (.var 0)]))] (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2
  (.add .w64) (.var 13) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne
  .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64)
  (.var 7) (.var 0) (.let2 (.add .w64) (.var 17) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8)
  (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq
  .w32) (.var 1) (.var 0) (.jnz (.var 0) (.group [(.group [(.jump 2 [(.var 0)])] (.let2 (.mul
  .w64) (.var 15) (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0) (.load 4 (.var 0) (.let2 .and
  (.var 0) (.imm 256) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.mul .w64)
  (.var 5) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.shl .w64) (.var 23) (.var 0) (.let2 .or (.var 0) (.imm 1) (.let1 (.trunc .w32) (.var 0)
  (.store 4 (.var 0) (.var 4) (.let2 (.add .w64) (.var 11) (.imm 1) (.jump 0 [(.var 0)])))))))))
  (.jump 0 [(.var 5)]))))))))] (.let2 (.mul .w64) (.var 14) (.imm 4) (.let2 (.add .w64) (.var 26)
  (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 128) (.let2 (.cmp .eq .w32) (.var 0) (.imm
  0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 20) (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 22) (.var 0) (.let1 (.trunc .w32)
  (.var 0) (.store 4 (.var 0) (.var 3) (.let2 (.add .w64) (.var 25) (.imm 1) (.jump 0 [(.var
  0)])))))))) (.jump 0 [(.var 20)])))))))) (.jump 0 [(.var 15)])))))))))) (.jump 0 [(.var
  7)])))))))) (.jump 1 [(.var 2), (.var 1)])))] (.jump 0 [(.var 4), (.imm 0)])) (.jump 0 [(.var
  4), (.var 2)]))))))] (.jump 0 [(.imm 0), (.imm 0), (.imm 0)]))))))))))

theorem ok_227 : UTblOkAt kbRawMod kbSigs 0 227 (.leaf uf_227) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 0)
      Kissat.NvCdcl.mem_of_Backbone rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_keep_backbone_candidates` (id 228, `Src.Backbone[1]`). -/
@[expose] def uf_228 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 800) (.load 8 (.var 0) (.let2 (.add .w64) (.var 3) (.imm 848)
  (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 7) (.jnz (.var 0) (.let2 (.mul
  .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 5) (.var 0) (.load 4 (.var 0) (.let2 (.lshr
  .w32) (.var 0) (.imm 1) (.group [(.let2 (.add .w64) (.var 7) (.imm 1) (.jump 1 [(.var 2), (.var
  1), (.var 0)]))] (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 12) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var
  0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 12) (.imm 1) (.group [(.group [(.jump 2
  [(.var 0), (.var 2)])] (.let1 .id (.var 8) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 20) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.var 4) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 21) (.imm 1) (.jump 0 [(.var 0)]))
  (.jump 0 [(.var 21)])))))))))] (.let2 .and (.var 8) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0)
  (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 256)]) (.jump 0 [(.imm 128)])))))) (.jump 0 [(.var 13),
  (.var 12)]))))))))))))) (.let2 (.cmp .eq .w64) (.var 2) (.imm 0) (.jnz (.var 0) (.ret []) (.let2
  (.cmp .eq .w64) (.var 4) (.var 3) (.jnz (.var 0) (.ret []) (.let2 (.cmp .ugt .w64) (.var 5)
  (.imm 0) (.jnz (.var 0) (.ret []) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 12) (.jnz
  (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 10) (.var 0) (.load 4
  (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.group [(.let2 (.add .w64) (.var 5) (.imm 1)
  (.jump 1 [(.var 0)]))] (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 17) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.jump 1 [])] (.let2 .and (.var 7) (.imm 1) (.let2
  (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 .id (.var 8) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 25) (.var 0) (.let1 .id (.var 11) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.load 4 (.var 0) (.let2 .or (.var 0) (.imm 128)
  (.store 4 (.var 0) (.var 5) (.jump 0 [])))))))))) (.let1 .id (.var 8) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 25) (.var 0) (.let1 .id (.var 11) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.load 4 (.var 0) (.let2 .or (.var 0) (.imm
  256) (.store 4 (.var 0) (.var 5) (.jump 0 [])))))))))))))) (.jump 0 []))))))))))))) (.ret [])))]
  (.jump 0 [(.imm 0)]))))))))))] (.jump 0 [(.imm 0), (.imm 0), (.imm 0)]))))))

theorem ok_228 : UTblOkAt kbRawMod kbSigs 0 228 (.leaf uf_228) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 1)
      Kissat.NvCdcl.mem_of_Backbone rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_backbone_backtrack` (id 229, `Src.Backbone[2]`). -/
@[expose] def uf_229 : UFlat :=
  (.let2 (.add .w64) (.var 2) (.imm 96) (.load 8 (.var 0) (.let2 (.add .w64) (.var 4) (.imm 64)
  (.load 8 (.var 0) (.group [(.let2 (.add .w64) (.var 6) (.imm 144) (.load 8 (.var 0) (.let2 (.cmp
  .ugt .w64) (.var 0) (.var 7) (.jnz (.var 0) (.let2 (.add .w64) (.var 9) (.imm 144) (.load 8
  (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 12) (.imm 144) (.store 8
  (.var 1) (.var 0) (.let2 (.add .w64) (.var 13) (.imm 144) (.load 8 (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0)
  (.let2 (.add .w64) (.var 13) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1)
  (.let2 .xor (.var 3) (.imm 1) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 17) (.var 0) (.let1
  (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.jump 0 [])))))))))))))))))))) (.let2 (.add
  .w64) (.var 9) (.imm 160) (.store 8 (.var 8) (.var 0) (.ret [])))))))] (.jump 0 []))))))

theorem ok_229 : UTblOkAt kbRawMod kbSigs 0 229 (.leaf uf_229) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 2)
      Kissat.NvCdcl.mem_of_Backbone rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_backbone_propagate` (id 230, `Src.Backbone[3]`). -/
@[expose] def uf_230 : UFlat :=
  (.let2 (.add .w64) (.var 2) (.imm 776) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 6) (.imm 64) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 8) (.imm 80) (.load 8 (.var 0) (.let2 (.add .w64) (.var 10) (.imm 88)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 12) (.imm 96) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 14) (.imm 104) (.load 8 (.var 0) (.let2 (.add .w64) (.var 16) (.imm 120) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 18) (.imm 1136) (.load 8 (.var 0) (.let2 (.add .w64) (.var 20) (.imm
  160) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0) (.group [(.let2 (.add .w64) (.var 25) (.imm
  144) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.mul
  .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.load 4 (.var 0) (.let2 (.add
  .w64) (.var 6) (.imm 1) (.let2 .xor (.var 1) (.imm 1) (.let1 .id (.var 0) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 21) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 .id (.var 7) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 29) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 8) (.var 0) (.group [(.let2 (.sub .w64)
  (.var 1) (.var 11) (.let2 (.add .w64) (.var 0) (.imm 31) (.let1 (.sext .w32 .w64) (.imm 5)
  (.let2 (.lshr .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.imm 1) (.var 0) (.group [(.jnz (.var
  6) (.let2 (.add .w64) (.var 57) (.imm 1136) (.store 8 (.var 1) (.var 0) (.ret [(.imm 0)])))
  (.jump 2 [(.var 0), (.var 25)]))] (.let2 (.cmp .ugt .w64) (.var 32) (.var 0) (.jnz (.var 0)
  (.let2 (.sub .w64) (.var 33) (.var 1) (.jump 0 [(.var 0)])) (.jump 0 [(.imm 0)])))))))))]
  (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 1) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1)
  (.imm 4) (.let2 (.add .w64) (.var 34) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm
  2147483648) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.jnz (.var 54) (.jump 1
  [(.var 6), (.imm 0)]) (.let2 (.add .w64) (.var 6) (.imm 2) (.jump 0 [(.var 0)]))) (.let2 (.add
  .w64) (.var 6) (.imm 1) (.let2 .and (.var 3) (.imm 2147483647) (.group [(.jump 1 [(.var 2)])]
  (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 53) (.jnz (.var 0) (.let1 .id (.var
  2) (.let2 (.add .w64) (.var 53) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1
  (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .slt .w32) (.var 1)
  (.var 0) (.jnz (.var 0) (.let1 .id (.var 34) (.let2 (.add .w64) (.var 68) (.imm 536) (.store 8
  (.var 1) (.var 0) (.let1 .id (.var 11) (.let2 (.add .w64) (.var 70) (.imm 544) (.store 8 (.var
  1) (.var 0) (.jump 2 [(.var 14), (.imm 1)]))))))) (.group [(.jump 1 [(.imm 0)])] (.let1 (.trunc
  .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 5) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq
  .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 71) (.imm 144) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 73) (.imm 768) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var
  0) (.jnz (.var 0) (.let1 .id (.var 18) (.let2 (.add .w64) (.var 69) (.var 0) (.let1 (.trunc .w8)
  (.imm 1) (.store 1 (.var 0) (.var 1) (.let2 .xor (.var 21) (.imm 1) (.let1 .id (.var 0) (.let2
  (.add .w64) (.var 73) (.var 0) (.let1 (.neg .w32) (.imm 1) (.let1 (.trunc .w8) (.var 0) (.store
  1 (.var 0) (.var 2) (.let2 (.lshr .w32) (.var 26) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 77) (.var 0) (.store 4 (.var 65) (.var 0)
  (.let2 (.lshr .w32) (.var 30) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 79) (.var 0) (.let2 .and (.var 59) (.imm 2147483647) (.let2 .or (.var
  0) (.imm 2147483648) (.store 4 (.var 0) (.var 2) (.let2 (.add .w64) (.var 94) (.imm 144) (.load
  8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 83) (.var 0) (.store 4
  (.var 40) (.var 0) (.let2 (.add .w64) (.var 98) (.imm 144) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 0) (.imm 1) (.let2 (.add .w64) (.var 101) (.imm 144) (.store 8 (.var 1) (.var 0) (.jump 0
  []))))))))))))))))))))))))))))))))) (.jump 0 []))))))) (.jump 0 []))))))))))))))) (.jump 0
  [(.imm 0)]))))))))))))) (.jump 1 [(.var 1), (.imm 0)])))] (.jump 0 [(.var
  9)])))))))))))))))))))))))) (.let2 (.add .w64) (.var 28) (.imm 1136) (.store 8 (.var 5) (.var 0)
  (.ret [(.imm 1)])))))))] (.jump 0 [(.var 3), (.var 22)])))))))))))))))))))))))

theorem ok_230 : UTblOkAt kbRawMod kbSigs 0 230 (.leaf uf_230) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 3)
      Kissat.NvCdcl.mem_of_Backbone rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_backbone_round` (id 232, `Src.Backbone[5]`). -/
@[expose] def uf_232 : UFlat :=
  (.let2 (.add .w64) (.var 2) (.imm 144) (.load 8 (.var 0) (.let2 (.add .w64) (.var 4) (.imm 776)
  (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2
  (.add .w64) (.var 8) (.imm 64) (.load 8 (.var 0) (.let2 (.add .w64) (.var 10) (.imm 80) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 12) (.imm 88) (.load 8 (.var 0) (.let2 (.add .w64) (.var 14)
  (.imm 96) (.load 8 (.var 0) (.let2 (.add .w64) (.var 16) (.imm 800) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 18) (.imm 848) (.load 8 (.var 0) (.let2 (.add .w64) (.var 20) (.imm 856)
  (.load 8 (.var 0) (.group [(.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 27) (.jnz (.var 0)
  (.let2 (.mul .w64) (.var 2) (.imm 4) (.let2 (.add .w64) (.var 10) (.var 0) (.let2 (.mul .w64)
  (.var 3) (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0)
  (.var 3) (.let2 (.add .w64) (.var 7) (.imm 1) (.let2 (.add .w64) (.var 7) (.imm 1) (.jump 0
  [(.var 1), (.var 0)]))))))))) (.call 229 [(.var 29), (.var 25), (.imm 0)] (.group [(.group
  [(.let2 .or (.var 8) (.var 0) (.let2 (.add .w64) (.var 32) (.imm 1144) (.store 8 (.var 1) (.var
  0) (.ret [(.var 3)]))))] (.jnz (.var 4) (.jump 0 [(.imm 9223372036854775808)]) (.jump 0 [(.imm
  0)])))] (.jnz (.var 3) (.jump 0 [(.var 2)]) (.group [(.let2 (.cmp .ult .w64) (.var 1) (.var 4)
  (.jnz (.var 0) (.let2 (.mul .w64) (.var 2) (.imm 4) (.let2 (.add .w64) (.var 13) (.var 0) (.load
  4 (.var 0) (.let2 (.add .w64) (.var 5) (.imm 1) (.group [(.jump 1 [(.var 1), (.var 0)])] (.let1
  .id (.var 1) (.let2 (.add .w64) (.var 27) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm
  0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sgt .w32)
  (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.lshr .w32) (.var 8) (.imm 1) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.let1 .id (.var 3)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.load 4 (.var 0)
  (.group [(.let1 (.not .w32) (.var 0) (.let2 .and (.var 2) (.var 0) (.store 4 (.var 0) (.var 7)
  (.jump 1 [(.var 23)]))))] (.let2 .and (.var 16) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm
  0) (.jnz (.var 0) (.jump 0 [(.imm 256)]) (.jump 0 [(.imm 128)]))))))))))))) (.let2 (.mul .w64)
  (.var 12) (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0) (.store 4 (.var 10) (.var 0) (.let2
  (.add .w64) (.var 14) (.imm 1) (.jump 0 [(.var 0)])))))))))))))))))) (.jump 1 [(.var 1)])))]
  (.jump 0 [(.imm 0), (.imm 0)])))))))] (.jump 0 [(.var 2), (.var 1)]))] (.group [(.let2 (.cmp
  .ult .w64) (.var 0) (.var 24) (.jnz (.var 0) (.let2 (.add .w64) (.var 26) (.imm 1136) (.load 8
  (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 29)
  (.imm 144) (.load 8 (.var 0) (.let2 (.add .w64) (.var 31) (.imm 768) (.load 8 (.var 0) (.let2
  (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 9) (.imm 4) (.let2
  (.add .w64) (.var 15) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 12) (.imm 1) (.let1
  .id (.var 1) (.let2 (.add .w64) (.var 29) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm
  0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sgt .w32)
  (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.lshr .w32) (.var 8) (.imm 1) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0) (.let1 .id (.var 3)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 33) (.var 0) (.load 4 (.var 0)
  (.group [(.let1 (.not .w32) (.var 0) (.let2 .and (.var 2) (.var 0) (.store 4 (.var 0) (.var 7)
  (.jump 1 [(.var 33), (.var 32), (.var 18)]))))] (.let2 .and (.var 16) (.imm 1) (.let2 (.cmp .ne
  .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 256)]) (.jump 0 [(.imm 128)])))))))))))))
  (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 5) (.let1 (.sext .w8 .w32) (.var 1)
  (.let2 (.cmp .slt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.group [(.jump 1 [(.var 27), (.var 0),
  (.var 12)])] (.let2 (.lshr .w32) (.var 12) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 40) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 31) (.imm 4) (.let2 (.add .w64) (.var
  36) (.var 0) (.store 4 (.var 20) (.var 0) (.let2 (.add .w64) (.var 33) (.imm 1) (.jump 0 [(.var
  0)]))))) (.jump 0 [(.var 31)]))))))))) (.let2 (.add .w64) (.var 49) (.imm 144) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 51) (.imm 160) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1)
  (.let2 (.add .w64) (.var 54) (.imm 768) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 2) (.var
  0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 33) (.imm 4) (.let2 (.add .w64) (.var 38) (.var 0)
  (.store 4 (.var 22) (.var 0) (.let2 (.add .w64) (.var 35) (.imm 1) (.jump 1 [(.var 37), (.var
  0), (.var 22), (.imm 0)]))))) (.let2 (.add .w64) (.var 57) (.imm 160) (.store 8 (.var 4) (.var
  0) (.let1 .id (.var 21) (.let2 (.add .w64) (.var 49) (.var 0) (.let1 (.trunc .w8) (.imm 1)
  (.store 1 (.var 0) (.var 1) (.let2 .xor (.var 24) (.imm 1) (.let1 .id (.var 0) (.let2 (.add
  .w64) (.var 53) (.var 0) (.let1 (.neg .w32) (.imm 1) (.let1 (.trunc .w8) (.var 0) (.store 1
  (.var 0) (.var 2) (.let2 (.lshr .w32) (.var 29) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 57) (.var 0) (.let1 (.trunc .w32) (.var 16) (.store 4
  (.var 0) (.var 1) (.let2 (.lshr .w32) (.var 34) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 60) (.var 0) (.store 4 (.imm 4294967295) (.var 0)
  (.let2 (.mul .w64) (.var 24) (.imm 4) (.let2 (.add .w64) (.var 60) (.var 0) (.store 4 (.var 40)
  (.var 0) (.let2 (.add .w64) (.var 26) (.imm 1) (.let2 (.add .w64) (.var 78) (.imm 144) (.store 8
  (.var 1) (.var 0) (.call 230 [(.var 79), (.var 28), (.var 77)] (.jnz (.var 0) (.jump 0 [(.var
  57), (.var 56), (.var 42)]) (.let2 (.add .w64) (.var 80) (.imm 536) (.load 8 (.var 0) (.let1
  (.trunc .w32) (.var 0) (.let2 (.add .w64) (.var 83) (.imm 544) (.load 8 (.var 0) (.let1 (.trunc
  .w32) (.var 0) (.let2 (.add .w64) (.var 86) (.imm 1144) (.store 8 (.var 83) (.var 0) (.call 231
  [(.var 87), (.var 4), (.var 1), (.var 36)] (.call 229 [(.var 88), (.var 37), (.var 35)] (.let2
  (.cmp .eq .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let2 (.mul .w64) (.var 65) (.imm 4)
  (.let2 (.add .w64) (.var 70) (.var 0) (.store 4 (.var 54) (.var 0) (.let2 (.add .w64) (.var 67)
  (.imm 1) (.jump 0 [(.var 69), (.var 0), (.var 54)]))))) (.let2 .xor (.var 1) (.imm 1) (.group
  [(.let1 .id (.var 1) (.let2 (.add .w64) (.var 82) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8)
  (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .slt
  .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 2 [(.var 7), (.var 74), (.var 60), (.imm 1)])
  (.group [(.jump 2 [(.var 8), (.var 75), (.var 61)])] (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext
  .w8 .w32) (.var 5) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 102) (.imm 144) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 104) (.imm 768) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 107) (.imm 144) (.load 8 (.var 0) (.let1 .id (.var 19) (.let2 (.add
  .w64) (.var 100) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.let1 .id
  (.var 24) (.let2 (.add .w64) (.var 103) (.var 0) (.let1 (.neg .w32) (.imm 1) (.let1 (.trunc .w8)
  (.var 0) (.store 1 (.var 0) (.var 2) (.let2 (.lshr .w32) (.var 26) (.imm 1) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 107) (.var 0) (.let1 (.trunc .w32)
  (.var 67) (.store 4 (.var 0) (.var 1) (.let2 (.lshr .w32) (.var 31) (.imm 1) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 110) (.var 0) (.store 4 (.imm
  4294967295) (.var 0) (.let2 (.mul .w64) (.var 16) (.imm 4) (.let2 (.add .w64) (.var 110) (.var
  0) (.store 4 (.var 37) (.var 0) (.let2 (.add .w64) (.var 18) (.imm 1) (.let2 (.add .w64) (.var
  128) (.imm 144) (.store 8 (.var 1) (.var 0) (.call 230 [(.var 129), (.var 20), (.var 127)] (.jnz
  (.var 0) (.jump 0 [(.imm 0)]) (.jump 3 [(.var 39), (.var 106), (.var 92), (.imm
  1)]))))))))))))))))))))))))))))))) (.jump 0 [(.imm 0)]))))))) (.jump 0 [(.imm
  0)])))))))))))))))] (.let2 (.cmp .ult .w64) (.var 67) (.var 82) (.jnz (.var 0) (.let2 (.mul
  .w64) (.var 68) (.imm 4) (.let2 (.add .w64) (.var 70) (.var 0) (.store 4 (.var 3) (.var 0)
  (.let2 (.add .w64) (.var 70) (.imm 1) (.jump 0 [(.var 0)]))))) (.jump 0 [(.var
  68)])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.jump 1 [(.var
  11), (.var 10), (.var 9), (.imm 0)]))))))) (.jump 1 [(.var 6), (.var 5), (.var 4), (.imm
  0)]))))) (.jump 1 [(.var 3), (.var 2), (.var 1), (.imm 0)])))] (.jump 0 [(.imm 0), (.imm 0),
  (.imm 0)])))))))))))))))))))))))

theorem ok_232 : UTblOkAt kbRawMod kbSigs 0 232 (.leaf uf_232) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 5)
      Kissat.NvCdcl.mem_of_Backbone rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_binary_clauses_backbone` (id 233, `Src.Backbone[6]`). -/
@[expose] def uf_233 : UFlat :=
  (.group [(.let2 (.add .w64) (.var 1) (.imm 776) (.load 8 (.var 0) (.let2 (.add .w64) (.var 3)
  (.imm 520) (.load 8 (.var 0) (.let2 (.add .w64) (.var 5) (.imm 504) (.load 8 (.var 0) (.let2
  (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 1)]) (.let2 (.cmp .eq .w64) (.var
  7) (.imm 0) (.jnz (.var 0) (.ret [(.imm 1)]) (.let2 (.cmp .eq .w64) (.var 6) (.imm 0) (.jnz
  (.var 0) (.ret [(.imm 1)]) (.let2 (.add .w64) (.var 10) (.imm 520) (.store 8 (.imm 1) (.var 0)
  (.call 119 [(.var 11)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 13) (.imm 520) (.store 8 (.var 9) (.var 0) (.ret [(.imm 20)]))) (.let2 (.cmp .eq
  .w64) (.var 1) (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 14) (.imm 520) (.store 8 (.var
  10) (.var 0) (.ret [(.imm 1)]))) (.call 53 [(.var 14)] (.call 227 [(.var 15)] (.let2 (.add .w64)
  (.var 16) (.imm 1136) (.store 8 (.var 16) (.var 0) (.let2 (.add .w64) (.var 17) (.imm 856)
  (.load 8 (.var 0) (.call 13 [(.var 19)] (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.lshr .w64)
  (.var 1) (.var 0) (.let2 .and (.var 0) (.imm 65535) (.let2 (.add .w64) (.var 0) (.imm 1) (.let1
  (.sext .w32 .w64) (.imm 2) (.let2 (.shl .w64) (.imm 65535) (.var 0) (.let1 (.not .w64) (.var 0)
  (.let2 .and (.var 7) (.var 0) (.let2 .and (.var 4) (.imm 65535) (.let1 (.sext .w32 .w64) (.imm
  2) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 .or (.var 3) (.var 0) (.call 14 [(.var 32), (.var
  0)] (.group [(.group [(.call 228 [(.var 36), (.var 2)] (.let2 (.add .w64) (.var 36) (.imm 520)
  (.store 8 (.var 32) (.var 0) (.ret [(.var 2)]))))] (.group [(.let2 (.cmp .ult .w64) (.var 0)
  (.var 3) (.jnz (.var 0) (.let2 (.cmp .ugt .w64) (.var 3) (.imm 0) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 38) (.imm 1136) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 41) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var
  0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 44) (.imm 168) (.load 8 (.var 0) (.let2
  (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 232 [(.var 47), (.var 13), (.var 32)]
  (.let2 (.add .w64) (.var 48) (.imm 1144) (.load 8 (.var 0) (.let2 .and (.var 0) (.imm
  9223372036854775808) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.let2 (.add .w64) (.var 52) (.imm
  1144) (.load 8 (.var 0) (.let2 .and (.var 0) (.imm 9223372036854775807) (.group [(.jnz (.var 4)
  (.jump 2 [(.var 8), (.var 0), (.var 20)]) (.let2 (.add .w64) (.var 20) (.imm 1) (.jump 1 [(.var
  9), (.var 1), (.var 0)])))] (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.group
  [(.let2 (.cmp .eq .w64) (.var 1) (.imm 20) (.jnz (.var 0) (.jump 3 [(.var 11), (.var 2), (.var
  23)]) (.call 119 [(.var 59)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.jump 3
  [(.var 13), (.imm 20), (.var 25)]) (.let2 (.cmp .eq .w64) (.var 1) (.imm 2) (.jnz (.var 0)
  (.jump 3 [(.var 14), (.var 5), (.var 26)]) (.jump 1 [(.var 5)]))))))))] (.group [(.let2 (.cmp
  .ult .w64) (.var 0) (.var 2) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add
  .w64) (.var 40) (.var 0) (.load 4 (.var 0) (.call 71 [(.var 61), (.var 0)] (.jnz (.var 0) (.let2
  (.add .w64) (.var 62) (.imm 456) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2
  (.add .w64) (.var 65) (.imm 456) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 9) (.imm
  1) (.jump 0 [(.var 0)]))))))) (.jump 1 [(.imm 20), (.var 5)])))))) (.jump 1 [(.var 23), (.var
  1)])))] (.jump 0 [(.imm 0)]))) (.jump 0 [(.var 21)])))))))))))) (.jump 1 [(.var 13), (.var 12),
  (.var 11)]))))) (.jump 1 [(.var 10), (.var 9), (.var 8)]))))) (.jump 1 [(.var 7), (.var 6),
  (.var 5)]))))) (.jump 1 [(.var 4), (.var 3), (.var 2)]))) (.jump 1 [(.var 3), (.var 2), (.var
  1)])))] (.jump 0 [(.var 17), (.imm 1), (.imm 0)])))] (.let2 (.cmp .uge .w64) (.var 8) (.imm 10)
  (.jnz (.var 0) (.jump 0 [(.imm 1000)]) (.let2 (.mul .w64) (.imm 100) (.var 9) (.jump 0 [(.var
  0)]))))))))))))))))))))))))))))))))))))))))))))] (.let2 (.add .w64) (.var 1) (.imm 160) (.load 8
  (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 66 [(.var 4), (.imm 0)]
  (.jump 0 [])) (.jump 0 []))))))

theorem ok_233 : UTblOkAt kbRawMod kbSigs 0 233 (.leaf uf_233) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 6)
      Kissat.NvCdcl.mem_of_Backbone rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_tarjan_pop_scc` (id 237, `Src.Substitute[0]`). -/
@[expose] def uf_237 : UFlat :=
  (.let2 (.add .w64) (.var 3) (.imm 848) (.load 8 (.var 0) (.let2 (.add .w64) (.var 5) (.imm 816)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 7) (.imm 872) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 9) (.imm 864) (.load 8 (.var 0) (.let2 (.add .w64) (.var 11) (.imm 416) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 13) (.imm 184) (.load 8 (.var 0) (.group [(.let2 (.cmp .eq .w32) (.var
  14) (.imm 4294967295) (.group [(.let2 (.add .w64) (.var 20) (.imm 184) (.store 8 (.var 5) (.var
  0) (.ret [(.var 2)])))] (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 5) (.jnz (.var 0) (.let2
  (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0) (.load 4 (.var 0) (.let1 .id
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0) (.store 4
  (.var 10) (.var 0) (.let1 .id (.var 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 20) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 .xor (.var 6) (.imm 1) (.let1 .id
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 26) (.var 0) (.load 4
  (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.var 18) (.jnz (.var 0) (.group [(.let2 (.add .w64)
  (.var 36) (.imm 1024) (.store 8 (.imm 1) (.var 0) (.jump 2 [(.var 18), (.var 17)])))] (.let2
  (.add .w64) (.var 36) (.imm 1144) (.load 8 (.var 0) (.let2 (.add .w64) (.var 38) (.imm 768)
  (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 41) (.imm 1144) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 31) (.var 0) (.store 4 (.var 28) (.var 0) (.let2 (.add .w64) (.var 45) (.imm 1144) (.load
  8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 48) (.imm 1144) (.store
  8 (.var 1) (.var 0) (.jump 0 []))))))))))) (.jump 0 [])))))))) (.group [(.let2 (.add .w64) (.var
  17) (.imm 1) (.jump 1 [(.var 1), (.var 0)]))] (.let2 (.cmp .ne .w32) (.var 1) (.imm 4294967295)
  (.jnz (.var 0) (.jnz (.var 18) (.jump 0 [(.var 18)]) (.let2 .xor (.var 13) (.imm 1) (.let1 .id
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 29) (.var 0) (.load 4
  (.var 0) (.let2 (.cmp .ule .w32) (.var 39) (.var 0) (.jnz (.var 0) (.group [(.jump 1 [(.imm
  1)])] (.let2 (.add .w64) (.var 43) (.imm 1144) (.load 8 (.var 0) (.let2 (.add .w64) (.var 45)
  (.imm 768) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2
  (.add .w64) (.var 48) (.imm 1144) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 38) (.var 0) (.let2 .xor (.var 51) (.imm 1) (.store 4 (.var 0) (.var 1) (.let2
  (.add .w64) (.var 53) (.imm 1144) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2
  (.add .w64) (.var 56) (.imm 1144) (.store 8 (.var 1) (.var 0) (.jump 0 [])))))))))))) (.jump 0
  [])))))))) (.jump 0 [(.var 24)]))))))))) (.jump 0 [(.var 18)])))))))))))))))))))))) (.jump 1
  [(.var 2), (.var 1)])))] (.jump 0 [(.var 0), (.var 2)]))))] (.group [(.let2 (.cmp .ugt .w64)
  (.var 1) (.imm 0) (.jnz (.var 0) (.let2 (.sub .w64) (.var 2) (.imm 1) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.cmp .eq
  .w32) (.var 1) (.var 21) (.jnz (.var 0) (.jump 2 [(.var 5), (.var 1)]) (.jump 1 [(.var 5), (.var
  1)])))] (.let2 (.cmp .ult .w32) (.var 0) (.var 5) (.jnz (.var 0) (.jump 0 [(.var 1)]) (.jump 0
  [(.var 6)])))))))) (.jump 1 [(.var 2), (.var 1)])))] (.jump 0 [(.var 0), (.var
  13)])))))))))))))))

theorem ok_237 : UTblOkAt kbRawMod kbSigs 0 237 (.leaf uf_237) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 0)
      Kissat.NvCdcl.mem_of_Substitute rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_determine_representatives` (id 238, `Src.Substitute[1]`). -/
@[expose] def uf_238 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 776) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 4) (.imm 816) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 6) (.imm 864) (.load 8 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 872)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 10) (.imm 848) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 12) (.imm 856) (.load 8 (.var 0) (.let2 (.add .w64) (.var 14) (.imm 408) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 16) (.imm 104) (.load 8 (.var 0) (.let2 (.add .w64) (.var 18) (.imm
  120) (.load 8 (.var 0) (.let2 (.add .w64) (.var 20) (.imm 800) (.load 8 (.var 0) (.group [(.let2
  (.cmp .ult .w64) (.var 0) (.var 19) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2
  (.add .w64) (.var 19) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.mul .w64) (.var 3)
  (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.mul .w64)
  (.var 5) (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add
  .w64) (.var 7) (.imm 1) (.jump 0 [(.var 0)]))))))))))) (.let2 (.add .w64) (.var 24) (.imm 184)
  (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 25) (.imm 1144) (.store 8 (.imm 0) (.var 0)
  (.group [(.group [(.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 25) (.jnz (.var 0) (.group
  [(.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.store 4 (.imm 0)
  (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.store 4
  (.imm 0) (.var 0) (.let2 (.add .w64) (.var 5) (.imm 1) (.jump 1 [(.var 0)]))))))))] (.let2 (.mul
  .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 25) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq
  .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let2 (.mul .w64) (.var 5) (.imm 4) (.let2
  (.add .w64) (.var 29) (.var 0) (.let1 (.trunc .w32) (.var 7) (.store 4 (.var 0) (.var 1) (.jump
  0 []))))) (.jump 0 []))))))) (.let2 (.add .w64) (.var 30) (.imm 1144) (.load 8 (.var 0) (.ret
  [(.var 0)])))))] (.jump 0 [(.imm 0)]))] (.let2 (.cmp .ult .w64) (.var 0) (.var 24) (.jnz (.var
  0) (.let2 (.add .w64) (.var 29) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0)
  (.imm 0) (.jnz (.var 0) (.group [(.let2 (.add .w64) (.var 5) (.imm 1) (.jump 2 [(.var 1), (.var
  0)]))] (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 25) (.var 0) (.load 4 (.var
  0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.lshr .w64) (.var 9) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 17) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var
  0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w32) (.var 16) (.imm 1) (.let1 (.sext .w32 .w64) (.imm
  0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.let1 (.trunc
  .w32) (.var 19) (.store 4 (.var 0) (.var 1) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 34) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add
  .w32) (.var 24) (.imm 1) (.let2 (.mul .w64) (.var 24) (.imm 4) (.let2 (.add .w64) (.var 45)
  (.var 0) (.store 4 (.var 2) (.var 0) (.let2 (.mul .w64) (.var 26) (.imm 4) (.let2 (.add .w64)
  (.var 45) (.var 0) (.store 4 (.var 4) (.var 0) (.let2 (.add .w64) (.var 56) (.imm 184) (.load 8
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 47) (.var 0) (.let1
  (.trunc .w32) (.var 32) (.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 61) (.imm 184)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 64) (.imm 184)
  (.store 8 (.var 1) (.var 0) (.group [(.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 69) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.let2 (.sub .w64) (.var 4) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 60) (.var 0) (.load 4 (.var 0) (.let2 .xor (.var 0) (.imm 1) (.let2
  (.sub .w64) (.var 9) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 63)
  (.var 0) (.load 4 (.var 0) (.let1 .id (.var 4) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl
  .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 67) (.var
  0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 .id (.var 11) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 75) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ult
  .w32) (.var 14) (.var 0) (.jnz (.var 0) (.let1 .id (.var 15) (.let2 (.add .w64) (.var 9) (.var
  0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 79) (.var 0) (.load 4 (.var 0)
  (.let2 .and (.var 0) (.imm 2147483648) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0)
  (.let2 (.sub .w64) (.var 35) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 89) (.var 0) (.let2 (.add .w32) (.var 25) (.imm 2) (.store 4 (.var 0) (.var 1) (.jump 0
  [(.var 41), (.var 40), (.var 39)])))))) (.let2 (.sub .w64) (.var 35) (.imm 1) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 89) (.var 0) (.let2 (.add .w32) (.var 25) (.imm 1)
  (.store 4 (.var 0) (.var 1) (.let2 .and (.var 6) (.imm 2147483647) (.group [(.jump 1 [(.var 1),
  (.var 43), (.var 0)])] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 105) (.jnz
  (.var 0) (.let2 (.lshr .w32) (.var 2) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 91) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1)
  (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.jump 1 [(.var 1), (.var 0)])]
  (.let1 .id (.var 9) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 111) (.var 0)
  (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w32)
  (.var 56) (.imm 1) (.let1 .id (.var 15) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 117) (.var 0) (.store 4 (.var 3) (.var 0) (.let1 .id (.var 18) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 118) (.var 0) (.store 4 (.var 6) (.var 0) (.let2 (.add .w64)
  (.var 129) (.imm 184) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 120) (.var 0) (.store 4 (.var 25) (.var 0) (.let2 (.add .w64) (.var 133) (.imm 184) (.load
  8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 136) (.imm 184) (.store
  8 (.var 1) (.var 0) (.let2 (.mul .w64) (.var 69) (.imm 4) (.let2 (.add .w64) (.var 124) (.var 0)
  (.store 4 (.var 31) (.var 0) (.let2 (.mul .w64) (.var 71) (.imm 4) (.let2 (.add .w64) (.var 124)
  (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 73) (.imm 1) (.jump 0 [(.var 19),
  (.var 0)]))))))))))))))))))))))))))) (.group [(.jump 1 [(.var 56), (.var 54)])] (.let1 .id (.var
  14) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 114) (.var 0) (.load 4 (.var
  0) (.let1 .id (.var 50) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 118) (.var
  0) (.load 4 (.var 0) (.let2 (.cmp .ult .w32) (.var 4) (.var 0) (.jnz (.var 0) (.let1 .id (.var
  55) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 123) (.var 0) (.let1 .id (.var
  26) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 126) (.var 0) (.load 4 (.var
  0) (.store 4 (.var 0) (.var 4) (.jump 0 []))))))))) (.jump 0 []))))))))))))))))))) (.jump 0
  [(.var 51), (.var 49)]))))))))) (.jump 0 [(.var 44), (.var 42)]))))))))))))))))))) (.let1 .id
  (.var 20) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 88) (.var 0) (.load 4
  (.var 0) (.let2 (.sub .w64) (.var 32) (.imm 1) (.group [(.jump 1 [(.var 36), (.var 0), (.var
  1)])] (.let1 .id (.var 25) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 95)
  (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 5) (.var 0) (.jnz (.var 0) (.let1 .id
  (.var 30) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 98) (.var 0) (.store 4
  (.var 9) (.var 0) (.group [(.jump 1 [(.var 42)])] (.let2 (.cmp .ugt .w64) (.var 8) (.imm 0)
  (.jnz (.var 0) (.let2 (.sub .w64) (.var 9) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 98) (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [])] (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 106) (.var 0) (.load 4 (.var 0)
  (.let2 (.cmp .ult .w32) (.var 18) (.var 0) (.jnz (.var 0) (.let1 .id (.var 5) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 111) (.var 0) (.store 4 (.var 22) (.var 0) (.jump 0
  []))))) (.jump 0 [])))))))))))) (.jump 0 [])))))))) (.group [(.group [(.jump 2 [(.var 0)])]
  (.let1 (.trunc .w32) (.var 79) (.call 237 [(.var 108), (.var 0), (.var 32), (.var 1)] (.jnz
  (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.var 42)])))))] (.jnz (.var 39) (.jump 0 [(.imm
  4294967295)]) (.jump 0 [(.var 62)])))))))))))))))))))))))))))))))))))))))) (.jump 1 [(.var
  6)]))))) (.jump 1 [(.var 3)])))] (.jump 0 [(.var 13), (.imm 0), (.imm
  1)])))))))))))))))))))))))))))))) (.jump 0 [(.var 16)]))))))))) (.jump 0 [(.var 9)])))))))
  (.jump 0 []))))) (.jump 0 []))))] (.jump 0 [(.imm 0), (.imm 0)]))))))))] (.jump 0 [(.imm
  0)]))))))))))))))))))))))))

theorem ok_238 : UTblOkAt kbRawMod kbSigs 0 238 (.leaf uf_238) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 1)
      Kissat.NvCdcl.mem_of_Substitute rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_substitute_eliminate_vars` (id 239, `Src.Substitute[2]`). -/
@[expose] def uf_239 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 416) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var
  0) (.var 3) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 3)
  (.var 0) (.load 4 (.var 0) (.call 71 [(.var 8), (.var 0)] (.jnz (.var 0) (.let2 (.add .w64)
  (.var 5) (.imm 1) (.jump 0 [(.var 0)])) (.ret [(.imm 0)])))))) (.call 119 [(.var 5)] (.let2
  (.cmp .eq .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 7)
  (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret
  [(.imm 0)]) (.let2 (.add .w64) (.var 10) (.imm 816) (.load 8 (.var 0) (.let2 (.add .w64) (.var
  12) (.imm 800) (.load 8 (.var 0) (.let2 (.add .w64) (.var 14) (.imm 776) (.load 8 (.var 0)
  (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 1) (.jnz (.var 0) (.group [(.let2 (.add .w64)
  (.var 1) (.imm 1) (.jump 1 [(.var 0)]))] (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64)
  (.var 5) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var
  0) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 7) (.var
  0) (.let1 (.trunc .w32) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 16) (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [])] (.let2 (.cmp .ne .w32)
  (.var 0) (.var 4) (.jnz (.var 0) (.group [(.jump 1 [])] (.let2 (.add .w64) (.var 31) (.imm 912)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 34) (.imm 904)
  (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 .xor (.var 11)
  (.imm 1) (.call 190 [(.var 38), (.var 0), (.var 8)] (.let2 .xor (.var 9) (.imm 1) (.call 190
  [(.var 40), (.var 14), (.var 0)] (.let1 (.trunc .w32) (.var 24) (.call 111 [(.var 42), (.var 0),
  (.imm 4)] (.let2 (.add .w64) (.var 42) (.imm 1064) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0)
  (.imm 1) (.let2 (.add .w64) (.var 45) (.imm 1064) (.store 8 (.var 1) (.var 0) (.jump 0
  [])))))))))))) (.let1 .id (.var 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 27) (.var 0) (.store 4 (.var 14) (.var 0) (.let2 .xor (.var 14) (.imm 1) (.let1 .id (.var
  0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.let2 .xor (.var
  18) (.imm 1) (.store 4 (.var 0) (.var 1) (.jump 0 []))))))))))))))))))) (.jump 0 [])))))))))))
  (.jump 0 [])))))))) (.ret [(.imm 1)])))] (.jump 0 [(.imm 0)])))))))))))))))))] (.jump 0 [(.imm
  0)]))))

theorem ok_239 : UTblOkAt kbRawMod kbSigs 0 239 (.leaf uf_239) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 2)
      Kissat.NvCdcl.mem_of_Substitute rfl rfl (by t_kernel_rfl))

/-- `UFlat` for `kissat_substitute` (id 242, `Src.Substitute[5]`). -/
@[expose] def uf_242 : UFlat :=
  (.group [(.let2 (.add .w64) (.var 0) (.imm 504) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var
  0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 1)]) (.let2 (.add .w64) (.var 3) (.imm 760) (.load 8
  (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 1)]) (.group
  [(.ret [(.imm 1)])] (.group [(.let2 (.cmp .ult .w64) (.var 0) (.imm 2) (.jnz (.var 0) (.let2
  (.add .w64) (.var 8) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 11) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .eq .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 14) (.imm 1064) (.load 8 (.var 0)
  (.call 238 [(.var 16)] (.let2 (.add .w64) (.var 17) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp
  .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 20)]) (.call 239 [(.var 20), (.var 3)]
  (.jnz (.var 0) (.group [(.call 240 [(.var 21)] (.jnz (.var 0) (.let2 (.add .w64) (.var 22) (.imm
  760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 1)])
  (.call 241 [(.var 25)] (.jnz (.var 0) (.let2 (.add .w64) (.var 26) (.imm 760) (.load 8 (.var 0)
  (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 1)]) (.call 140 [(.var 29)]
  (.let2 (.cmp .eq .w64) (.var 0) (.imm 2) (.jnz (.var 0) (.ret [(.imm 20)]) (.let2 (.cmp .eq
  .w64) (.var 1) (.imm 3) (.jnz (.var 0) (.ret [(.imm 1)]) (.let2 (.add .w64) (.var 32) (.imm 760)
  (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 1)])
  (.call 119 [(.var 35)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.ret [(.imm
  20)]) (.let2 (.add .w64) (.var 30) (.imm 1) (.jump 1 [(.var 0)])))))))))))))))))) (.ret [(.imm
  20)]))))))) (.ret [(.imm 20)])))] (.let2 (.cmp .eq .w64) (.var 4) (.imm 0) (.jnz (.var 0) (.let2
  (.add .w64) (.var 22) (.imm 1064) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.var 8)
  (.jnz (.var 0) (.jump 2 [(.var 18)]) (.jump 0 []))))) (.jump 0 [])))) (.ret [(.imm
  20)])))))))))) (.jump 1 [(.var 7)]))))) (.jump 1 [(.var 4)]))))) (.jump 1 [(.var 1)])))] (.jump
  0 [(.imm 0)])))))))))))] (.let2 (.add .w64) (.var 0) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp
  .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 66 [(.var 3), (.imm 0)] (.jump 0 [])) (.jump 0
  []))))))

theorem ok_242 : UTblOkAt kbRawMod kbSigs 0 242 (.leaf uf_242) :=
  utblOkAt_lift_kissat
    (Kissat.NvCdcl.utbl_leaf_of_src (localIdx := 5)
      Kissat.NvCdcl.mem_of_Substitute rfl rfl (by t_kernel_rfl))
end

end LeanQbe.T.Examples.Bitblast.NvCdcl
