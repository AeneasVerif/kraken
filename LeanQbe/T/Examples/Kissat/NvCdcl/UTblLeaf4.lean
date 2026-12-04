/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.NvCdcl.Sigs
import LeanQbe.T.FlatLemmas

/-!
# Kissat `UTbl` Leaf Certification Partition 4 (`NvCdcl.UTblLeaf4`)

Certifies 19 pre-compiled `UFlat` leaves via `utbl_leaf_of_src` + `t_kernel_rfl`
(`0` `Kissat.Proof.*` imports, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full

public section

/-- `UFlat` for `kissat_flush_trail` (id 120, `Src.PropSearch[6]`). -/
@[expose] def uf_120 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.ret [(.imm 20)]) (.group [(.let2 (.add .w64) (.var 3) (.imm 760) (.load 8
  (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.group
  [(.let2 (.add .w64) (.var 6) (.imm 512) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 7)
  (.imm 176) (.store 8 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 8) (.imm 528) (.store 8
  (.imm 0) (.var 0) (.ret [(.imm 1)])))))))] (.let2 (.add .w64) (.var 6) (.imm 152) (.load 8 (.var
  0) (.let2 (.add .w64) (.var 8) (.imm 144) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2)
  (.var 0) (.jnz (.var 0) (.call 119 [(.var 11)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 1) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 13) (.imm 1024) (.store 8 (.imm 1) (.var 0) (.ret [(.imm
  20)]))) (.let2 (.cmp .ne .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add
  .w64) (.var 14) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.jump 0 [])))))))))) (.jump 0 []))))))))))))] (.let2 (.add .w64)
  (.var 3) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.call 66 [(.var 6), (.imm 0)] (.jump 0 [])) (.jump 0 []))))))))))

theorem ok_120 : UTblOkAt kissatModule kissatSigs 0 120 (.leaf uf_120) :=
  utbl_leaf_of_src (localIdx := 6) mem_of_PropSearch rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_activate_literal` (id 122, `Src.Parse[0]`). -/
@[expose] def uf_122 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 776) (.load 8 (.var 0) (.let1 .id (.var 2) (.let2 (.cmp .uge
  .w64) (.var 0) (.var 1) (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 5) (.imm 800) (.load 8
  (.var 0) (.let1 .id (.var 6) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2)
  (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm
  0) (.jnz (.var 0) (.ret []) (.let2 .or (.imm 1) (.imm 8) (.let2 .or (.var 0) (.imm 16) (.let2
  .or (.var 0) (.imm 32) (.let2 .or (.var 0) (.imm 64) (.let2 .or (.var 0) (.imm 128) (.let2 .or
  (.var 0) (.imm 256) (.let2 .or (.var 0) (.imm 512) (.let2 .or (.var 0) (.imm 1024) (.let1 .id
  (.var 20) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 16) (.var 0) (.let1 .id
  (.var 23) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0) (.load 4
  (.var 0) (.let2 .or (.var 0) (.var 7) (.store 4 (.var 0) (.var 5) (.let2 (.add .w64) (.var 29)
  (.imm 792) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 32)
  (.imm 792) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 33) (.imm 432) (.load 8 (.var 0)
  (.let2 (.mul .w64) (.imm 31) (.imm 4) (.let2 (.add .w64) (.var 1) (.var 0) (.load 4 (.var 0)
  (.group [(.let2 (.mul .w64) (.imm 31) (.imm 4) (.let2 (.add .w64) (.var 5) (.var 0) (.store 4
  (.var 2) (.var 0) (.let2 (.add .w64) (.var 41) (.imm 368) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 43) (.imm 376) (.load 8 (.var 0) (.let2 (.add .w64) (.var 45) (.imm 384) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 47) (.imm 616) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0) (.let1
  .id (.var 49) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.store
  4 (.var 3) (.var 0) (.let1 .id (.var 52) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 10) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let1 .id (.var 55) (.let2 (.add .w64)
  (.var 57) (.imm 616) (.store 8 (.var 1) (.var 0) (.group [(.let2 (.add .w64) (.var 58) (.imm
  640) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 61) (.imm
  640) (.store 8 (.var 1) (.var 0) (.let1 .id (.var 61) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 17) (.var 0) (.let2 (.add .w64) (.var 65) (.imm 640) (.load 8 (.var 0)
  (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 3) (.let1 .id (.var 67) (.let2 (.add
  .w64) (.var 69) (.imm 624) (.store 8 (.var 1) (.var 0) (.let1 .id (.var 69) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 25) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0)
  (.let2 (.add .w64) (.var 75) (.imm 632) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 76)
  (.imm 216) (.load 8 (.var 0) (.let1 .id (.var 39) (.let1 .id (.var 78) (.let2 (.mul .w64) (.var
  0) (.imm 8) (.let2 (.add .w64) (.var 3) (.var 0) (.call 7 [(.var 3)] (.call 4 [(.imm
  4607182418800017408), (.var 0)] (.store 8 (.var 0) (.var 2) (.group [(.ret [])] (.let2 (.add
  .w64) (.var 84) (.imm 552) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.call 60 [(.var 87), (.var 86)] (.jump 0 [])) (.jump 0
  [])))))))))))))))))))))))))))))))))))))] (.let1 .id (.var 8) (.let2 (.cmp .uge .w64) (.var 0)
  (.var 56) (.jnz (.var 0) (.let1 .id (.var 59) (.let2 (.add .w64) (.var 61) (.imm 608) (.store 8
  (.var 1) (.var 0) (.jump 0 [])))) (.let1 .id (.var 10) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 17) (.var 0) (.store 4 (.var 62) (.var 0) (.jump 0
  []))))))))))))))))))))))))))))))))] (.let2 (.cmp .ult .w32) (.var 0) (.imm 4294967295) (.jnz
  (.var 0) (.let2 (.add .w32) (.var 1) (.imm 1) (.jump 0 [(.var 0)])) (.jump 0 [(.var
  1)])))))))))))))))))))))))))))))))))))))))))))))

theorem ok_122 : UTblOkAt kissatModule kissatSigs 0 122 (.leaf uf_122) :=
  utbl_leaf_of_src (localIdx := 0) mem_of_Parse rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_parse_clause` (id 123, `Src.Parse[1]`). -/
@[expose] def uf_123 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 136) (.load 8 (.var 0) (.let2 (.add .w64) (.var 3) (.imm 72)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 5) (.imm 64) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 7) (.imm 840) (.load 8 (.var 0) (.let2 (.add .w64) (.var 9) (.imm 904) (.load 8 (.var 0)
  (.load 8 (.var 11) (.let2 (.cmp .ugt .w64) (.var 1) (.var 0) (.group [(.group [(.let2 (.cmp .ult
  .w32) (.var 0) (.var 3) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 17) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1)
  (.group [(.let2 (.add .w32) (.var 6) (.imm 1) (.jump 1 [(.var 0)]))] (.let1 .id (.var 0) (.load
  8 (.var 24) (.let2 (.cmp .ult .w64) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.var 3) (.let2
  (.add .w64) (.var 22) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.jump 0
  []))))) (.jump 0 []))))))))))) (.jnz (.var 2) (.ret [(.imm 0)]) (.jnz (.var 3) (.ret [(.imm 1)])
  (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 6) (.jnz (.var 0) (.let1 .id (.var 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0) (.load 4 (.var 0) (.let1 .id
  (.var 0) (.let2 (.add .w64) (.var 19) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0)
  (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sgt .w32) (.var
  1) (.var 0) (.jnz (.var 0) (.ret [(.imm 1)]) (.group [(.let2 (.add .w32) (.var 13) (.imm 1)
  (.jump 1 [(.var 1), (.var 0)]))] (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 5)
  (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1
  .id (.var 17) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 35) (.var 0) (.store
  4 (.var 14) (.var 0) (.let2 (.add .w32) (.var 20) (.imm 1) (.jump 0 [(.var 0)])))))) (.jump 0
  [(.var 17)]))))))))))))))))))) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 3) (.jnz (.var 0)
  (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 22) (.var 0)
  (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.call 122 [(.var 28), (.var 0)] (.let2
  (.add .w32) (.var 6) (.imm 1) (.jump 0 [(.var 0)])))))))) (.let2 (.cmp .eq .w32) (.var 4) (.imm
  0) (.jnz (.var 0) (.ret [(.imm 2)]) (.let2 (.cmp .eq .w32) (.var 5) (.imm 1) (.jnz (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  24) (.var 0) (.load 4 (.var 0) (.call 62 [(.var 29), (.var 0), (.imm 4294967295), (.imm 0)]
  (.ret [(.imm 1)])))))) (.call 68 [(.var 25), (.var 6), (.imm 0), (.imm 0)] (.let2 (.cmp .eq
  .w64) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.ret [(.imm 3)]) (.ret [(.imm 1)]))))))))))]
  (.jump 0 [(.imm 0)]))))] (.jump 0 [(.imm 0), (.imm 0)]))))))] (.jump 0 [(.imm 0)]))] (.group
  [(.jnz (.imm 1) (.call 21 [(.var 14), (.var 15)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.jump 1 [(.var 3), (.var 2), (.imm 1)]) (.let2 (.cmp .eq .w64) (.var 1) (.imm 1) (.jnz
  (.var 0) (.jump 1 [(.var 4), (.var 3), (.imm 0)]) (.let2 (.add .w64) (.var 18) (.imm 24) (.load
  8 (.var 0) (.let1 (.trunc .w32) (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.let1 .id (.var
  0) (.load 8 (.var 23) (.let2 (.cmp .uge .w64) (.var 1) (.var 0) (.jnz (.var 0) (.jump 1 [(.var
  11), (.var 10), (.imm 1)]) (.group [(.let2 .and (.var 1) (.imm 1) (.let2 (.add .w32) (.var 0)
  (.imm 1) (.let1 (.trunc .w8) (.var 0) (.let1 .id (.var 3) (.let2 (.add .w64) (.var 27) (.var 0)
  (.load 1 (.var 0) (.group [(.jump 2 [(.var 2), (.var 1)])] (.let1 (.trunc .w8) (.imm 0) (.let1
  .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1
  .id (.var 24) (.load 8 (.var 39) (.let2 (.cmp .uge .w64) (.var 1) (.var 0) (.jnz (.var 0) (.jump
  3 [(.var 27), (.var 26), (.imm 1)]) (.let1 .id (.var 13) (.let2 (.add .w64) (.var 37) (.var 0)
  (.store 1 (.var 12) (.var 0) (.let1 .id (.var 29) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 42) (.var 0) (.store 4 (.var 19) (.var 0) (.let2 (.add .w32) (.var 32) (.imm
  1) (.jump 0 [(.var 0), (.var 32), (.var 21)]))))))))))))) (.group [(.jump 1 [(.var 25), (.var
  0), (.var 13)])] (.let1 .id (.var 4) (.let1 .id (.var 8) (.let2 (.cmp .ne .w32) (.var 1) (.var
  0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.var 26)]))))))))))))))))))] (.jnz (.var 12)
  (.let1 .id (.var 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0)
  (.load 4 (.var 0) (.group [(.let2 (.shl .w32) (.var 0) (.imm 1) (.let2 .and (.var 11) (.imm 1)
  (.let2 .or (.var 1) (.var 0) (.jump 1 [(.var 4), (.var 0), (.var 3)]))))] (.let2 (.cmp .eq .w32)
  (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let2 (.add .w64) (.var 30) (.imm 912) (.load 8 (.var
  0) (.load 8 (.var 32) (.let2 (.cmp .uge .w64) (.var 1) (.var 0) (.jnz (.var 0) (.jump 3 [(.var
  20), (.var 19), (.imm 1)]) (.let1 (.trunc .w32) (.var 2) (.let1 .id (.var 13) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.store 4 (.var 3) (.var 0) (.let2 (.add
  .w64) (.var 6) (.imm 1) (.let2 (.add .w64) (.var 39) (.imm 912) (.store 8 (.var 1) (.var 0)
  (.group [(.jump 1 [(.imm 0), (.var 5)])] (.let2 (.add .w64) (.var 40) (.imm 776) (.load 8 (.var
  0) (.let2 (.cmp .ule .w64) (.var 0) (.var 10) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 12) (.var 0) (.let2 (.add .w64) (.var 38) (.var 0) (.let1 (.trunc .w8)
  (.imm 0) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 2) (.imm 1) (.let2 (.add .w64)
  (.var 41) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64)
  (.var 50) (.imm 104) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64)
  (.var 8) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0)
  (.store 4 (.imm 0) (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 12) (.var
  0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 8) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 16) (.imm 1) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 13) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64)
  (.var 21) (.imm 1) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2
  (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 19)
  (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 40) (.imm 1) (.let2 (.add .w64)
  (.var 73) (.imm 776) (.store 8 (.var 1) (.var 0) (.jump 0
  []))))))))))))))))))))))))))))))))))))))) (.jump 0 []))))))))))))))))))) (.jump 0 [(.imm 0),
  (.var 1)])))))))) (.jump 0 [(.imm 0), (.var 4), (.var 3)])))))))))))))))) (.jump 1 [(.var 1),
  (.var 0), (.imm 0)]))] (.jump 0 [(.imm 0), (.imm 0)])))))))))))))))

theorem ok_123 : UTblOkAt kissatModule kissatSigs 0 123 (.leaf uf_123) :=
  utbl_leaf_of_src (localIdx := 1) mem_of_Parse rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_tumble_finish` (id 124, `Src.Parse[2]`). -/
@[expose] def uf_124 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 904) (.load 8 (.var 0) (.load 8 (.var 2) (.let2 (.cmp .ule
  .w64) (.var 1) (.var 0) (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 4) (.imm 840) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 6) (.imm 896) (.load 8 (.var 0) (.load 8 (.var 8) (.group
  [(.let2 (.cmp .ult .w64) (.var 0) (.var 1) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4)
  (.let2 (.add .w64) (.var 6) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 4) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 8) (.var 0) (.group [(.store 4
  (.var 0) (.var 1) (.let2 (.mul .w64) (.var 8) (.imm 4) (.let2 (.add .w64) (.var 13) (.var 0)
  (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 10) (.imm 1) (.jump 1 [(.var
  0)]))))))] (.let2 (.cmp .eq .w32) (.var 3) (.imm 4294967295) (.jnz (.var 0) (.jump 0 [(.imm
  2147483647)]) (.jump 0 [(.var 4)])))))))))) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 5) (.var 0) (.let2 .or (.imm 2147483648) (.imm
  536870912) (.let1 (.trunc .w32) (.var 6) (.let2 .or (.var 1) (.var 0) (.store 4 (.var 0) (.var
  3) (.let2 (.add .w64) (.var 8) (.imm 1) (.let2 (.add .w64) (.var 18) (.imm 912) (.store 8 (.var
  1) (.var 0) (.ret [])))))))))))))] (.jump 0 [(.imm 0)]))))))))))))

theorem ok_124 : UTblOkAt kissatModule kissatSigs 0 124 (.leaf uf_124) :=
  utbl_leaf_of_src (localIdx := 2) mem_of_Parse rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_parse_dimacs_body_impl` (id 125, `Src.Parse[3]`). -/
@[expose] def uf_125 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 432) (.load 8 (.var 0) (.let2 (.mul .w64) (.imm 31) (.imm 4)
  (.let2 (.add .w64) (.var 1) (.var 0) (.store 4 (.imm 0) (.var 0) (.group [(.group [(.let2 (.add
  .w64) (.var 9) (.imm 8) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var
  0) (.group [(.let2 (.add .w64) (.var 6) (.imm 1) (.jump 1 [(.var 3), (.var 2), (.var 1), (.var
  0)]))] (.jnz (.var 6) (.call 23 [(.var 11), (.var 12)] (.jnz (.var 0) (.jump 0 [(.var 7), (.var
  6), (.var 5)]) (.ret [(.imm 0)]))) (.jnz (.var 5) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 12)
  (.imm 144) (.load 8 (.var 0) (.call 123 [(.var 14), (.var 13)] (.let2 (.cmp .eq .w64) (.var 0)
  (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.group [(.jump 1 [(.var 2), (.var 1), (.var 0)])]
  (.let2 (.cmp .eq .w64) (.var 1) (.imm 2) (.jnz (.var 0) (.jump 0 [(.imm 1), (.var 10), (.var
  9)]) (.group [(.jump 1 [(.var 2), (.var 1), (.var 0)])] (.let2 (.cmp .eq .w64) (.var 2) (.imm 3)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 18) (.imm 760) (.store 8 (.imm 1) (.var 0) (.jump 0
  [(.var 13), (.imm 1), (.var 11)]))) (.group [(.group [(.jump 2 [(.var 1), (.var 0), (.var 2)])]
  (.jnz (.var 0) (.let2 (.add .w64) (.var 19) (.imm 152) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 21) (.imm 144) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 24) (.imm 168) (.load 8 (.var 0) (.let2 (.add .w64) (.var 26) (.imm
  600) (.load 8 (.var 0) (.call 119 [(.var 28)] (.let2 (.add .w64) (.var 29) (.imm 168) (.store 8
  (.var 4) (.var 0) (.let2 (.add .w64) (.var 30) (.imm 600) (.store 8 (.var 3) (.var 0) (.group
  [(.jump 1 [(.var 1), (.var 0)])] (.let2 (.cmp .eq .w64) (.var 2) (.imm 1) (.jnz (.var 0) (.jump
  0 [(.imm 1), (.var 25)]) (.group [(.jump 1 [(.var 27), (.var 0)])] (.let2 (.cmp .eq .w64) (.var
  3) (.imm 2) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.var 26)])))))))))))))))) (.jump 0
  [(.var 18), (.var 17)]))))))) (.jump 0 [(.var 13), (.var 12)])))] (.let2 (.add .w64) (.var 18)
  (.imm 144) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.var 6) (.jnz (.var 0) (.jump 0
  [(.imm 1)]) (.jump 0 [(.var 13)])))))))))))))))))))) (.jnz (.var 5) (.ret [(.imm 0)]) (.let2
  (.add .w64) (.var 12) (.imm 16) (.load 8 (.var 0) (.call 17 [(.var 0), (.var 13)] (.let2 (.add
  .w64) (.var 15) (.imm 16) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 16) (.imm 16)
  (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.var 17) (.jnz (.var 0) (.ret [(.imm 0)])
  (.call 124 [(.var 19)] (.jnz (.var 13) (.ret [(.imm 20)]) (.call 46 [(.var 19)] (.ret [(.imm
  1)]))))))))))))))))))] (.jump 0 [(.imm 0), (.imm 0), (.imm 0), (.imm 0)]))] (.let2 (.add .w64)
  (.var 5) (.imm 904) (.load 8 (.var 0) (.load 8 (.var 7) (.let2 (.cmp .ugt .w64) (.var 1) (.var
  0) (.jnz (.var 0) (.let2 (.add .w64) (.var 9) (.imm 840) (.load 8 (.var 0) (.load 8 (.var 11)
  (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 1) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1)
  (.imm 4) (.let2 (.add .w64) (.var 4) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add
  .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0)]))))) (.let2 (.add .w64) (.var 14) (.imm 912) (.store
  8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 15) (.imm 776) (.store 8 (.imm 0) (.var 0) (.jump 1
  [])))))))] (.jump 0 [(.imm 0)]))))) (.jump 0 []))))))))))))

theorem ok_125 : UTblOkAt kissatModule kissatSigs 0 125 (.leaf uf_125) :=
  utbl_leaf_of_src (localIdx := 3) mem_of_Parse rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_parse_dimacs_body` (id 126, `Src.Parse[4]`). -/
@[expose] def uf_126 : UFlat :=
  (.call 125 [(.var 1), (.var 0)] (.ret [(.var 0)]))

theorem ok_126 : UTblOkAt kissatModule kissatSigs 0 126 (.leaf uf_126) :=
  utbl_leaf_of_src (localIdx := 4) mem_of_Parse rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_collect_lit_rank` (id 127, `Src.Collect[0]`). -/
@[expose] def uf_127 : UFlat :=
  (.let1 .id (.var 0) (.let2 (.add .w64) (.var 3) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8)
  (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq
  .w32) (.var 1) (.var 0) (.jnz (.var 0) (.ret [(.imm 8589934592)]) (.let1 (.trunc .w8) (.imm 0)
  (.let1 (.sext .w8 .w32) (.var 5) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sgt .w32) (.var
  1) (.var 0) (.jnz (.var 0) (.let2 (.lshr .w32) (.var 11) (.imm 1) (.let1 .id (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.load 4 (.var 0) (.let1
  (.not .w32) (.var 0) (.let1 .id (.var 0) (.let2 .or (.imm 4294967296) (.var 0) (.ret [(.var
  0)]))))))))) (.let2 (.lshr .w32) (.var 11) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.ret
  [(.var 0)]))))))))))))))))))))

theorem ok_127 : UTblOkAt kissatModule kissatSigs 0 127 (.leaf uf_127) :=
  utbl_leaf_of_src (localIdx := 0) mem_of_Collect rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_flush_binary_watches_range` (id 128, `Src.Collect[1]`). -/
@[expose] def uf_128 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 776) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 5) (.imm 64) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 7) (.imm 80) (.load 8 (.var 0) (.let2 (.add .w64) (.var 9) (.imm 104)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 11) (.imm 120) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 13) (.imm 408) (.load 8 (.var 0) (.let2 (.add .w64) (.var 15) (.imm 152) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 17) (.imm 144) (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 2) (.var
  0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 16) (.jnz (.var 0) (.let2 (.mul .w64) (.var
  1) (.imm 4) (.let2 (.add .w64) (.var 8) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2
  (.add .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0)]))))) (.group [(.let2 (.cmp .ult .w64) (.var 0)
  (.var 18) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 2) (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 16) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 8) (.var 0)
  (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 23) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.let2 (.add .w64) (.var 15) (.imm 1) (.jump 0 [(.var 0)])) (.group [(.let2
  (.add .w64) (.var 9) (.var 2) (.group [(.let2 (.cmp .ult .w64) (.var 1) (.var 2) (.jnz (.var 0)
  (.let2 (.mul .w64) (.var 2) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.load 4 (.var 0)
  (.group [(.jump 1 [(.var 1), (.var 0)])] (.let2 .and (.var 0) (.imm 2147483648) (.let2 (.cmp .ne
  .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 .and (.var 2) (.imm 2147483647) (.group [(.group
  [(.let2 (.add .w64) (.var 10) (.imm 1) (.jump 2 [(.var 0), (.var 1)]))] (.group [(.group [(.jump
  2 [(.var 8)])] (.let1 .id (.var 1) (.let2 (.cmp .ult .w64) (.var 28) (.var 0) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 52) (.imm 504) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.let2 (.add .w64) (.var 55) (.imm 504) (.load 8 (.var 0) (.let2 (.sub .w64)
  (.var 0) (.imm 1) (.let2 (.add .w64) (.var 58) (.imm 504) (.store 8 (.var 1) (.var 0) (.jump 0
  [])))))) (.jump 0 []))))) (.jump 0 [])))))] (.jnz (.var 11) (.jump 0 []) (.jnz (.var 0) (.jump 0
  []) (.group [(.jump 2 [(.var 0)])] (.jnz (.var 11) (.jump 0 [(.var 8)]) (.group [(.jump 1 [(.var
  0)])] (.group [(.group [(.let2 (.mul .w64) (.var 8) (.imm 4) (.let2 (.add .w64) (.var 38) (.var
  0) (.store 4 (.var 6) (.var 0) (.let2 (.add .w64) (.var 10) (.imm 1) (.jump 2 [(.var 0)])))))]
  (.let1 .id (.var 1) (.let2 (.cmp .ult .w64) (.var 0) (.var 46) (.jnz (.var 0) (.let1 .id (.var
  3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 39) (.var 0) (.let1 (.trunc
  .w32) (.var 32) (.store 4 (.var 0) (.var 1) (.jump 0 [])))))) (.jump 0 [])))))] (.let1 .id (.var
  1) (.let2 (.cmp .ult .w64) (.var 0) (.var 46) (.jnz (.var 0) (.let1 .id (.var 3) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 39) (.var 0) (.load 4 (.var 0) (.let1 (.trunc
  .w32) (.var 33) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.group [(.jump 2 [(.var
  16)])] (.let1 .id (.var 9) (.let2 (.cmp .ult .w64) (.var 36) (.var 0) (.jnz (.var 0) (.let2
  (.add .w64) (.var 60) (.imm 504) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 63) (.imm 504) (.load 8 (.var 0) (.let2 (.sub .w64)
  (.var 0) (.imm 1) (.let2 (.add .w64) (.var 66) (.imm 504) (.store 8 (.var 1) (.var 0) (.jump 0
  [])))))) (.jump 0 []))))) (.jump 0 []))))) (.jump 0 [])))))))) (.jump 0 []))))))))))))] (.let1
  .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 45) (.jnz (.var 0) (.let2 (.lshr .w32) (.var
  2) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  45) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1
  .id (.var 8) (.let2 (.add .w64) (.var 51) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm
  0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sgt .w32)
  (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jnz (.var 44) (.let1 .id (.var 15)
  (.let2 (.add .w64) (.var 58) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1
  (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .slt .w32) (.var 1)
  (.var 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)]))))))))) (.jump 0 [(.imm
  0)])))))))))) (.jump 0 [(.imm 0)])))))))) (.jump 0 [(.imm 0)])))))) (.group [(.let2 (.add .w64)
  (.var 8) (.imm 2) (.jump 1 [(.var 0), (.var 1)]))] (.let2 (.add .w64) (.var 7) (.imm 1) (.let2
  (.cmp .ult .w64) (.var 0) (.var 9) (.jnz (.var 0) (.let2 (.add .w64) (.var 9) (.imm 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 39) (.var 0) (.load 4 (.var 0) (.group
  [(.jump 1 [(.var 0)])] (.let2 (.cmp .ugt .w64) (.var 53) (.imm 0) (.jnz (.var 0) (.let1 .id
  (.var 1) (.let2 (.cmp .ult .w64) (.var 0) (.var 55) (.jnz (.var 0) (.let2 (.mul .w64) (.var 15)
  (.imm 4) (.let2 (.add .w64) (.var 45) (.var 0) (.store 4 (.var 13) (.var 0) (.let2 (.add .w64)
  (.var 17) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 48) (.var 0)
  (.store 4 (.var 8) (.var 0) (.let2 (.add .w64) (.var 20) (.imm 2) (.jump 0 [(.var 0)])))))))))
  (.jump 0 [(.var 15)])))) (.jump 0 [(.var 13)])))))))) (.jump 0 [(.var 8)])))))))))))) (.group
  [(.let2 (.cmp .ult .w64) (.var 0) (.var 4) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4)
  (.let2 (.add .w64) (.var 33) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w64)
  (.var 3) (.imm 1) (.jump 0 [(.var 0)]))))) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64)
  (.var 23) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 38) (.var 0) (.let2 (.sub .w64) (.var 8) (.var 20) (.let1 (.trunc .w32)
  (.var 0) (.store 4 (.var 0) (.var 2) (.let2 (.add .w64) (.var 52) (.imm 464) (.load 8 (.var 0)
  (.let2 (.sub .w64) (.var 14) (.var 12) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.add .w64)
  (.var 56) (.imm 464) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 34) (.imm 1) (.jump 3
  [(.var 0)]))))))))))))))))))] (.jump 0 [(.var 1)]))))] (.jump 0 [(.var 10), (.var 10)])))]
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64) (.var 16) (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 37) (.var 21) (.load 1 (.var 0) (.let1
  (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2
  (.cmp .sgt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jnz (.var 30) (.let2
  (.add .w64) (.var 43) (.var 27) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8
  .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .slt .w32) (.var 1) (.var 0) (.jnz
  (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)])))))))) (.jump 0 [(.imm 0)]))))))))) (.jump 0
  [(.imm 0)])))))))))))))))))))))))) (.group [(.ret [])] (.group [(.let2 (.add .w64) (.var 24)
  (.imm 464) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 27)
  (.imm 56) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 3) (.let2 (.cmp .uge .w64) (.var
  3) (.var 0) (.jnz (.var 0) (.call 43 [(.var 31)] (.jump 1 [])) (.jump 1 [])))))))))] (.let2
  (.add .w64) (.var 24) (.imm 56) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 262144)
  (.jnz (.var 0) (.jump 0 []) (.let2 (.add .w64) (.var 27) (.imm 56) (.load 8 (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 30) (.imm 40) (.load 8 (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 3) (.let2 (.cmp .uge .w64) (.var 3) (.var 0) (.jnz (.var 0) (.jump 0
  []) (.jump 1 [])))))))))))))))))] (.jump 0 [(.imm 0)]))))] (.jump 0 [(.imm
  0)])))))))))))))))))))))

theorem ok_128 : UTblOkAt kissatModule kissatSigs 0 128 (.leaf uf_128) :=
  utbl_leaf_of_src (localIdx := 1) mem_of_Collect rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_rewatch_clauses_range` (id 129, `Src.Collect[2]`). -/
@[expose] def uf_129 : UFlat :=
  (.let2 (.add .w64) (.var 2) (.imm 112) (.load 8 (.var 0) (.let2 (.add .w64) (.var 4) (.imm 64)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 6) (.imm 80) (.load 8 (.var 0) (.group [(.let2 (.cmp
  .ult .w64) (.var 0) (.var 7) (.jnz (.var 0) (.let2 (.add .w64) (.var 1) (.imm 2) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 8) (.var 0) (.load 4 (.var 0) (.group [(.let2
  (.add .w64) (.var 5) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 12)
  (.var 0) (.store 4 (.imm 2) (.var 0) (.let2 (.add .w64) (.var 8) (.imm 3) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64)
  (.var 12) (.imm 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0)
  (.load 4 (.var 0) (.group [(.let2 (.add .w64) (.var 25) (.imm 760) (.store 8 (.imm 1) (.var 0)
  (.ret [(.imm 0)])))] (.let2 .and (.var 0) (.imm 2147483647) (.let1 (.trunc .w32) (.var 17)
  (.call 45 [(.var 27), (.var 6), (.var 1), (.var 0), (.imm 2)] (.jnz (.var 0) (.let2 .and (.var
  7) (.imm 2147483647) (.let1 (.trunc .w32) (.var 20) (.call 45 [(.var 30), (.var 5), (.var 1),
  (.var 0), (.imm 2)] (.jnz (.var 0) (.let2 (.add .w64) (.var 22) (.imm 3) (.let1 .id (.var 18)
  (.let2 (.add .w64) (.var 1) (.var 0) (.jump 2 [(.var 0)])))) (.jump 0 []))))) (.jump 0
  []))))))))))))))))))] (.let2 (.cmp .uge .w32) (.var 0) (.imm 3) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 6) (.imm 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 13) (.var
  0) (.load 4 (.var 0) (.call 127 [(.var 13), (.var 11), (.var 0)] (.group [(.let2 (.cmp .ult
  .w32) (.var 0) (.var 9) (.jnz (.var 0) (.let2 (.add .w64) (.var 15) (.imm 3) (.let1 .id (.var 2)
  (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 24) (.var 0) (.load 4 (.var 0) (.call 127 [(.var 24), (.var 22), (.var 0)] (.group [(.let2
  (.add .w32) (.var 10) (.imm 1) (.jump 1 [(.var 2), (.var 1), (.var 0)]))] (.let2 (.cmp .ugt
  .w64) (.var 0) (.var 9) (.jnz (.var 0) (.jump 0 [(.var 9), (.var 1)]) (.jump 0 [(.var 11), (.var
  10)]))))))))))) (.group [(.let2 (.add .w64) (.var 15) (.imm 3) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 22) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add
  .w64) (.var 23) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32)
  (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sge .w32) (.var 1) (.var 0) (.group
  [(.group [(.jump 4 [])] (.let2 (.cmp .ne .w32) (.var 0) (.imm 1) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 29) (.imm 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 36) (.var
  0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 33) (.imm 4) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 40) (.var 0) (.let2 (.add .w64) (.var 36) (.imm 3) (.let1 .id (.var 9)
  (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 45) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 6) (.let2 (.add .w64) (.var 42)
  (.imm 3) (.let1 .id (.var 15) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 51) (.var 0) (.store 4 (.var 14) (.var 0) (.jump 0
  []))))))))))))))))))))) (.jump 0 []))))] (.group [(.let2 (.add .w64) (.var 26) (.imm 4) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 33) (.var 0) (.load 4 (.var 0) (.call 127
  [(.var 33), (.var 31), (.var 0)] (.group [(.jump 2 [(.var 2), (.var 1)])] (.group [(.let2 (.cmp
  .ult .w32) (.var 2) (.var 29) (.jnz (.var 0) (.let2 (.add .w64) (.var 35) (.imm 3) (.let1 .id
  (.var 4) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 44) (.var 0) (.load 4 (.var 0) (.group [(.call 127 [(.var 44), (.var 42), (.var 0)]
  (.group [(.let2 (.add .w32) (.var 12) (.imm 1) (.jump 2 [(.var 0), (.var 2), (.var 1)]))] (.let2
  (.cmp .ugt .w64) (.var 0) (.var 8) (.jnz (.var 0) (.jump 0 [(.var 11), (.var 1)]) (.jump 0
  [(.var 10), (.var 9)])))))] (.jnz (.var 15) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 45)
  (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1
  (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sge .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 2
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

theorem ok_129 : UTblOkAt kissatModule kissatSigs 0 129 (.leaf uf_129) :=
  utbl_leaf_of_src (localIdx := 2) mem_of_Collect rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_flush_binary_watches_impl` (id 131, `Src.Collect[4]`). -/
@[expose] def uf_131 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 776) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 4) (.imm 64) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 6) (.imm 80) (.load 8 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 104)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 10) (.imm 120) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 12) (.imm 408) (.load 8 (.var 0) (.let2 (.add .w64) (.var 14) (.imm 152) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 16) (.imm 144) (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 2) (.var
  0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 16) (.jnz (.var 0) (.let2 (.mul .w64) (.var
  1) (.imm 4) (.let2 (.add .w64) (.var 8) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2
  (.add .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0)]))))) (.group [(.let2 (.cmp .ult .w64) (.var 0)
  (.var 18) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 2) (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 16) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 8) (.var 0)
  (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 23) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 16) (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0) (.store 4 (.imm 0) (.var 0)
  (.let2 (.add .w64) (.var 19) (.imm 1) (.jump 0 [(.var 0)]))))))) (.group [(.group [(.let1
  (.trunc .w32) (.var 17) (.let2 .xor (.var 0) (.imm 1) (.let2 (.add .w64) (.var 12) (.var 5)
  (.group [(.let2 (.cmp .ult .w64) (.var 1) (.var 2) (.jnz (.var 0) (.let2 (.mul .w64) (.var 2)
  (.imm 4) (.let2 (.add .w64) (.var 34) (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [(.var 1),
  (.var 0)])] (.let2 .and (.var 0) (.imm 2147483648) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0)
  (.jnz (.var 0) (.let2 .and (.var 2) (.imm 2147483647) (.group [(.group [(.group [(.group [(.let2
  (.add .w64) (.var 12) (.imm 1) (.jump 4 [(.var 0), (.var 1)]))] (.jnz (.var 0) (.group [(.jump 1
  [(.var 10)])] (.let1 .id (.var 3) (.let2 (.cmp .ult .w64) (.var 33) (.var 0) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 56) (.imm 504) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.let2 (.add .w64) (.var 59) (.imm 504) (.load 8 (.var 0) (.let2 (.sub .w64)
  (.var 0) (.imm 1) (.let2 (.add .w64) (.var 62) (.imm 504) (.store 8 (.var 1) (.var 0) (.jump 0
  [])))))) (.jump 0 []))))) (.jump 0 []))))) (.group [(.let2 (.mul .w64) (.var 10) (.imm 4) (.let2
  (.add .w64) (.var 43) (.var 0) (.store 4 (.var 8) (.var 0) (.let2 (.add .w64) (.var 12) (.imm 1)
  (.jump 1 [(.var 0)])))))] (.let1 .id (.var 3) (.let2 (.cmp .ult .w64) (.var 0) (.var 51) (.jnz
  (.var 0) (.let1 .id (.var 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 44)
  (.var 0) (.store 4 (.var 19) (.var 0) (.jump 0 []))))) (.jump 0 [])))))))] (.jnz (.var 14)
  (.jump 0 [(.imm 1)]) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.let2 (.cmp .eq .w32) (.var 2) (.var
  12) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.let1 .id (.var 3) (.let2 (.cmp .ult .w64) (.var 0)
  (.var 51) (.jnz (.var 0) (.let1 .id (.var 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 44) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.var 20) (.jnz (.var
  0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)]))))))) (.jump 0 [(.imm 0)])))))))))] (.jnz (.var 0)
  (.jump 0 [(.imm 1)]) (.jnz (.var 33) (.let1 .id (.var 1) (.let2 (.cmp .ult .w64) (.var 0) (.var
  49) (.jnz (.var 0) (.let2 (.lshr .w32) (.var 3) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 49) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let1 .id (.var 9) (.let2 (.add .w64) (.var 55) (.var 0)
  (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext
  .w8 .w32) (.var 1) (.let2 (.cmp .slt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 [(.imm 1)])
  (.jump 0 [(.imm 0)]))))))))) (.jump 0 [(.imm 0)])))))))) (.jump 0 [(.imm 0)])))) (.jump 0 [(.imm
  0)]))))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 48) (.jnz (.var 0) (.let2
  (.lshr .w32) (.var 2) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 48) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let1 .id (.var 8) (.let2 (.add .w64) (.var 54) (.var 0) (.load 1 (.var 0) (.let1
  (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2
  (.cmp .sgt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm
  0)]))))))))) (.jump 0 [(.imm 0)])))))))) (.jump 0 [(.imm 0)])))))) (.let2 (.add .w64) (.var 7)
  (.imm 2) (.jump 0 [(.var 0), (.var 7)]))))))))) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var
  4) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 36) (.var 0)
  (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0 [(.var
  0)]))))) (.group [(.let2 (.add .w64) (.var 47) (.imm 464) (.load 8 (.var 0) (.let2 (.sub .w64)
  (.var 7) (.var 5) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 51) (.imm 464)
  (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 30) (.imm 1) (.jump 5 [(.var 0)]))))))))]
  (.let2 (.cmp .eq .w64) (.var 3) (.var 18) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 27) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 41) (.var 0) (.store 4 (.imm 0) (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl
  .w64) (.var 31) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 46) (.var 0) (.store 4 (.imm 0) (.var 0) (.jump 0 []))))))))))))
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 27) (.var 0) (.let2 (.add .w64) (.var
  0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 42) (.var 0) (.let2
  (.sub .w64) (.var 9) (.var 24) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 2) (.jump
  0 []))))))))))))))] (.jump 0 [(.var 1)]))))] (.jump 0 [(.var 13), (.var 13)])))))] (.jnz (.var
  0) (.jump 0 [(.imm 1)]) (.jnz (.var 19) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64)
  (.var 17) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 33) (.var 0)
  (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 38) (.var 22) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var
  1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .slt .w32) (.var 1) (.var 0) (.jnz (.var 0)
  (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)])))))))) (.jump 0 [(.imm 0)])))))))) (.jump 0 [(.imm
  0)]))))] (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64) (.var 16) (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq
  .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 37) (.var 21) (.load 1 (.var 0)
  (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1)
  (.let2 (.cmp .sgt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm
  0)])))))))) (.jump 0 [(.imm 0)])))))))))))))))))))))))) (.group [(.ret [])] (.group [(.let2
  (.add .w64) (.var 23) (.imm 464) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 26) (.imm 56) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 3) (.let2
  (.cmp .uge .w64) (.var 3) (.var 0) (.jnz (.var 0) (.call 46 [(.var 30)] (.jump 1 [])) (.jump 1
  [])))))))))] (.let2 (.add .w64) (.var 23) (.imm 56) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64)
  (.var 0) (.imm 262144) (.jnz (.var 0) (.jump 0 []) (.let2 (.add .w64) (.var 26) (.imm 56) (.load
  8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 29) (.imm 40) (.load 8
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 3) (.let2 (.cmp .uge .w64) (.var 3) (.var 0) (.jnz
  (.var 0) (.jump 0 []) (.jump 1 [])))))))))))))))))] (.jump 0 [(.imm 0)]))))] (.jump 0 [(.imm
  0)])))))))))))))))))))))

theorem ok_131 : UTblOkAt kissatModule kissatSigs 0 131 (.leaf uf_131) :=
  utbl_leaf_of_src (localIdx := 4) mem_of_Collect rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_flush_binary_watches` (id 132, `Src.Collect[5]`). -/
@[expose] def uf_132 : UFlat :=
  (.call 131 [(.var 0)] (.ret []))

theorem ok_132 : UTblOkAt kissatModule kissatSigs 0 132 (.leaf uf_132) :=
  utbl_leaf_of_src (localIdx := 5) mem_of_Collect rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_sparse_sweep_clause` (id 133, `Src.Collect[6]`). -/
@[expose] def uf_133 : UFlat :=
  (.let2 (.add .w64) (.var 4) (.imm 112) (.load 8 (.var 0) (.let2 (.add .w64) (.var 6) (.imm 64)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 800) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 10) (.imm 80) (.load 8 (.var 0) (.let2 (.add .w64) (.var 12) (.imm 776) (.load 8 (.var 0)
  (.jnz (.var 10) (.let2 (.mul .w64) (.var 13) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0)
  (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 4194304) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0)
  (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 18) (.jnz (.var 0) (.let2 (.add .w64) (.var 21)
  (.imm 3) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0)
  (.imm 1) (.group [(.group [(.let2 (.add .w32) (.var 9) (.imm 1) (.jump 2 [(.var 1), (.var 0)]))]
  (.group [(.let2 (.add .w64) (.var 27) (.imm 3) (.let1 .id (.var 10) (.let2 (.add .w64) (.var 1)
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0) (.store 4
  (.var 6) (.var 0) (.let2 (.add .w32) (.var 14) (.imm 1) (.jump 1 [(.var 0)]))))))))] (.let1 .id
  (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 16) (.jnz (.var 0) (.let1 .id (.var 2) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0) (.load 4 (.var 0) (.let2
  (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 .id (.var 8) (.let2 (.add .w64) (.var
  29) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1)
  (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1
  .id (.var 15) (.let2 (.add .w64) (.var 36) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm
  0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sgt .w32)
  (.var 1) (.var 0) (.jnz (.var 0) (.ret [(.imm 4294967295)]) (.jump 1 [(.var 30)]))))))))) (.jump
  0 []))))))))) (.jump 0 []))))))) (.jump 0 []))))))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64)
  (.var 0) (.var 16) (.jnz (.var 0) (.jnz (.var 12) (.let1 .id (.var 2) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm
  1) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 4294967295)]) (.jump 0
  [])))))))) (.jump 0 [])) (.jump 0 [])))))))))))) (.let2 (.cmp .eq .w32) (.var 2) (.imm 0) (.jnz
  (.var 0) (.ret [(.imm 4294967294)]) (.let2 (.cmp .eq .w32) (.var 3) (.imm 1) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 22) (.imm 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 20) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 21) (.var 0)
  (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext
  .w8 .w32) (.var 1) (.let2 (.cmp .slt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.ret [(.imm
  4294967294)]) (.let1 .id (.var 7) (.let2 (.add .w64) (.var 28) (.var 0) (.load 1 (.var 0) (.let1
  (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2
  (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.call 62 [(.var 42), (.var 14), (.imm
  4294967295), (.imm 0)] (.ret [(.imm 1)])) (.ret [(.imm 4294967295)]))))))))))))))))))))) (.let2
  (.cmp .eq .w32) (.var 4) (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 23) (.imm 3) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0) (.load 4 (.var 0) (.let2
  (.add .w64) (.var 27) (.imm 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 25)
  (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 2147483647) (.let2 .or (.var 0) (.imm
  2147483648) (.let2 .and (.var 6) (.imm 2147483647) (.let2 .or (.var 0) (.imm 2147483648) (.call
  47 [(.var 37), (.var 8), (.var 2), (.imm 0), (.imm 1)] (.jnz (.var 0) (.call 47 [(.var 38),
  (.var 5), (.var 1), (.imm 0), (.imm 1)] (.jnz (.var 0) (.let2 (.add .w64) (.var 39) (.imm 504)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 42) (.imm 504)
  (.store 8 (.var 1) (.var 0) (.ret [(.imm 4294967295)])))))) (.call 48 [(.var 39), (.var 10),
  (.imm 1)] (.let2 (.add .w64) (.var 39) (.imm 760) (.store 8 (.imm 1) (.var 0) (.ret [(.imm
  4294967293)])))))) (.let2 (.add .w64) (.var 38) (.imm 760) (.store 8 (.imm 1) (.var 0) (.ret
  [(.imm 4294967293)]))))))))))))))))) (.let1 .id (.var 5) (.ret [(.var 0)]))))))))))] (.jump 0
  [(.imm 0), (.imm 0)]))))))) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 12) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 14) (.imm 3) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 1) (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0) (.let2 (.add .w64)
  (.var 20) (.imm 3) (.let1 .id (.var 7) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0)
  (.var 6) (.let2 (.add .w32) (.var 12) (.imm 1) (.jump 0 [(.var 0)])))))))))))))) (.let1 .id
  (.var 13) (.ret [(.var 0)]))))] (.jump 0 [(.imm 0)])))))))))))))

theorem ok_133 : UTblOkAt kissatModule kissatSigs 0 133 (.leaf uf_133) :=
  utbl_leaf_of_src (localIdx := 6) mem_of_Collect rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_sparse_collect_impl` (id 138, `Src.Collect[11]`). -/
@[expose] def uf_138 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 112) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 64)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 4) (.imm 88) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 6) (.imm 776) (.load 8 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 48) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 10) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm
  0) (.group [(.call 128 [(.var 15), (.var 1)] (.group [(.group [(.let2 (.add .w64) (.var 23)
  (.imm 48) (.store 8 (.var 7) (.var 0) (.let2 (.add .w64) (.var 24) (.imm 472) (.store 8 (.imm 0)
  (.var 0) (.let2 (.add .w64) (.var 25) (.imm 488) (.store 8 (.var 7) (.var 0) (.let2 (.add .w64)
  (.var 26) (.imm 496) (.store 8 (.var 7) (.var 0) (.let2 (.add .w64) (.var 27) (.imm 936) (.load
  8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.imm 16) (.jnz (.var 0) (.let2 (.mul .w64)
  (.var 1) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0) (.store 4 (.imm 4294967295) (.var 0)
  (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0)]))))) (.jnz (.var 9) (.ret [(.imm 2)])
  (.let2 (.add .w64) (.var 31) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.ret [(.imm 3)]) (.call 129 [(.var 34), (.var 20), (.var 17)] (.jnz (.var 0)
  (.group [(.ret [(.var 0)])] (.jnz (.var 12) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)]))) (.ret
  [(.imm 3)]))))))))))] (.jump 0 [(.imm 0)]))))))))))))] (.group [(.let2 (.add .w64) (.var 23)
  (.imm 480) (.store 8 (.var 6) (.var 0) (.group [(.jump 2 [])] (.jnz (.var 11) (.jump 0 [])
  (.let2 (.cmp .ult .w64) (.var 6) (.var 7) (.jnz (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var
  0) (.var 9) (.jnz (.var 0) (.let2 (.add .w64) (.var 1) (.imm 2) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0) (.load 4 (.var 0) (.let2 (.mul .w64) (.var 5)
  (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0) (.let2 (.mul .w64) (.var 7) (.imm 4) (.let2 (.add
  .w64) (.var 32) (.var 0) (.load 4 (.var 0) (.let1 (.not .w32) (.imm 2097152) (.let2 .and (.var
  1) (.var 0) (.store 4 (.var 0) (.var 5) (.let2 (.add .w64) (.var 12) (.imm 3) (.let1 .id (.var
  8) (.let2 (.add .w64) (.var 1) (.var 0) (.jump 0 [(.var 0)])))))))))))))))) (.jump 1 [])))]
  (.jump 0 [(.var 7)])) (.jump 0 [])))))))] (.jnz (.var 1) (.jump 0 []) (.let2 (.add .w64) (.var
  23) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jnz
  (.var 5) (.let2 (.cmp .ult .w64) (.var 8) (.var 9) (.jnz (.var 0) (.call 137 [(.var 27), (.var
  9), (.var 10)] (.jump 1 [])) (.jump 0 []))) (.jump 0 [])) (.jump 0 []))))))))] (.group [(.let2
  (.cmp .ult .w64) (.var 6) (.var 12) (.jnz (.var 0) (.let2 (.add .w64) (.var 7) (.imm 3) (.let2
  (.cmp .ugt .w64) (.var 0) (.var 14) (.jnz (.var 0) (.jump 1 [(.var 9), (.var 8), (.var 7), (.var
  6), (.var 5), (.var 4), (.imm 0), (.var 3)]) (.let2 (.mul .w64) (.var 9) (.imm 4) (.let2 (.add
  .w64) (.var 24) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 12) (.imm 2) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.load 4 (.var 0) (.let1 (.trunc
  .w32) (.var 16) (.call 39 [(.var 33), (.var 0)] (.let1 .id (.var 0) (.let2 .and (.var 7) (.imm
  524288) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.var 2), (.var 20),
  (.var 19), (.var 18), (.var 17), (.var 16), (.var 15)]) (.let2 (.cmp .ult .w32) (.var 5) (.imm
  3) (.jnz (.var 0) (.jump 0 [(.var 3), (.var 21), (.var 20), (.var 19), (.var 18), (.var 17),
  (.var 16)]) (.let2 (.add .w64) (.var 22) (.imm 3) (.let1 .id (.var 7) (.let2 (.add .w64) (.var
  1) (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.var 31) (.jnz (.var 0) (.jump 0 [(.var 7), (.var
  25), (.var 24), (.var 23), (.var 22), (.var 21), (.var 20)]) (.call 133 [(.var 42), (.var 26),
  (.var 25), (.var 10), (.var 29)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 4294967294) (.jnz (.var
  0) (.jump 1 [(.var 28), (.var 27), (.var 26), (.var 25), (.var 24), (.var 23), (.imm 1), (.var
  22)]) (.let2 (.cmp .eq .w64) (.var 1) (.imm 4294967293) (.jnz (.var 0) (.jump 1 [(.var 29),
  (.var 28), (.var 27), (.var 26), (.var 25), (.var 24), (.imm 0), (.var 23)]) (.let2 (.cmp .eq
  .w64) (.var 2) (.imm 1) (.jnz (.var 0) (.jump 0 [(.var 11), (.var 29), (.var 28), (.var 27),
  (.var 26), (.var 25), (.imm 1)]) (.let2 (.cmp .eq .w64) (.var 3) (.imm 4294967295) (.jnz (.var
  0) (.jump 0 [(.var 12), (.var 30), (.var 29), (.var 28), (.var 27), (.var 26), (.var 25)])
  (.let1 (.trunc .w32) (.var 4) (.let2 .or (.imm 8388608) (.imm 2097152) (.let1 (.not .w32) (.var
  0) (.let2 .and (.var 22) (.var 0) (.let2 (.mul .w64) (.var 34) (.imm 4) (.let2 (.add .w64) (.var
  50) (.var 0) (.store 4 (.var 2) (.var 0) (.let2 (.add .w64) (.var 36) (.imm 1) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 53) (.var 0) (.store 4 (.imm 2) (.var 0) (.let2
  (.add .w64) (.var 39) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 56)
  (.var 0) (.store 4 (.var 11) (.var 0) (.group [(.group [(.let2 (.add .w64) (.var 46) (.imm 3)
  (.let1 .id (.var 16) (.let2 (.add .w64) (.var 1) (.var 0) (.jump 2 [(.var 31), (.var 0), (.var
  6), (.var 5), (.var 4), (.var 3), (.var 44)]))))] (.let2 .and (.var 31) (.imm 4194304) (.let2
  (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.let2 (.add .w64) (.var 42) (.imm 1)
  (.jump 1 [(.var 1), (.var 44), (.var 0), (.var 42)]))] (.let2 (.cmp .eq .w64) (.var 43) (.imm
  4294967295) (.jnz (.var 0) (.jump 0 [(.var 45)]) (.jump 0 [(.var 44)])))) (.group [(.let2 (.add
  .w64) (.var 43) (.imm 1) (.jump 1 [(.var 45), (.var 0), (.var 43), (.var 1)]))] (.let2 (.cmp .ne
  .w64) (.var 43) (.imm 4294967295) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.var
  41)]))))))))] (.let2 .and (.var 31) (.imm 2097152) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0)
  (.jnz (.var 0) (.group [(.jump 1 [])] (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 14) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 46) (.imm 3) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 1)
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 65) (.var 0) (.load 4
  (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.group [(.let2 (.add .w32) (.var 8) (.imm 1)
  (.jump 1 [(.var 0)]))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 63) (.jnz
  (.var 0) (.let1 .id (.var 3) (.let2 (.add .w64) (.var 69) (.var 0) (.load 1 (.var 0) (.let1
  (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2
  (.cmp .sgt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.var 9) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 75) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2
  (.cmp .eq .w64) (.var 0) (.var 68) (.jnz (.var 0) (.let1 .id (.var 15) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 81) (.var 0) (.let1 (.trunc .w32) (.var 71) (.store 4 (.var
  0) (.var 1) (.group [(.jump 3 [(.var 27)])] (.jnz (.var 76) (.jump 0 []) (.group [(.let2 (.mul
  .w64) (.var 72) (.imm 4) (.let2 (.add .w64) (.var 88) (.var 0) (.let2 .or (.var 40) (.imm
  2097152) (.store 4 (.var 0) (.var 1) (.jump 1 [])))))] (.let2 (.cmp .ne .w64) (.var 71) (.imm
  4294967295) (.jnz (.var 0) (.jump 0 []) (.let2 .and (.var 62) (.imm 4194304) (.let2 (.cmp .ne
  .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.jump 1 [])))))))))))))) (.jump 0
  [])))))))) (.jump 0 []))))))))) (.jump 0 [])))))))))))) (.jump 1 [(.var 1)])))] (.jump 0 [(.imm
  0)]))) (.jump 0 [])))))))))))))))))))))))))))))))))))))))))))))))))))) (.jump 1 [(.var 7), (.var
  6), (.var 5), (.var 4), (.var 3), (.var 2), (.imm 0), (.var 1)])))] (.jump 0 [(.var 1), (.var
  1), (.imm 4294967295), (.var 0), (.imm 0), (.imm 0), (.imm 0)]))))] (.jnz (.var 0) (.jump 0
  [(.imm 0), (.imm 0)]) (.let2 (.add .w64) (.var 13) (.imm 512) (.load 8 (.var 0) (.let2 (.cmp .eq
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 16) (.imm 480) (.load 8 (.var 0)
  (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 19) (.imm 480)
  (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 11) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 22) (.imm 480) (.load 8 (.var 0) (.group [(.group [(.jump 2 [(.var 1), (.var 0)])] (.jnz
  (.var 0) (.let2 (.cmp .eq .w64) (.var 2) (.var 3) (.jnz (.var 0) (.group [(.let2 (.cmp .ult
  .w64) (.var 0) (.var 5) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64)
  (.var 29) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 4) (.imm 2) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 33) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.add
  .w64) (.var 8) (.imm 3) (.let1 .id (.var 1) (.let2 (.add .w64) (.var 1) (.var 0) (.jump 1 [(.var
  0)]))))] (.let2 .and (.var 4) (.imm 2097152) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let2 (.mul .w64) (.var 10) (.imm 4) (.let2 (.add .w64) (.var 38) (.var 0) (.let1
  (.not .w32) (.imm 2097152) (.let2 .and (.var 9) (.var 0) (.store 4 (.var 0) (.var 2) (.jump 0
  [])))))) (.jump 0 [])))))))))))) (.jump 1 [(.var 6), (.var 4)])))] (.jump 0 [(.imm 0)])) (.jump
  0 [(.imm 0), (.imm 0)]))) (.jump 0 [(.imm 0), (.imm 0)])))] (.group [(.let2 (.cmp .ult .w64)
  (.var 1) (.var 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 2) (.imm 3) (.let2 (.cmp .ugt .w64)
  (.var 0) (.var 4) (.jnz (.var 0) (.jump 1 [(.var 4), (.var 3), (.imm 0)]) (.let2 (.mul .w64)
  (.var 4) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64)
  (.var 7) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0)
  (.load 4 (.var 0) (.let2 .or (.imm 524288) (.imm 8388608) (.let2 .or (.var 0) (.imm 4194304)
  (.let2 .and (.var 6) (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 1
  [(.var 15), (.var 14), (.imm 0)]) (.let2 (.cmp .ult .w32) (.var 4) (.imm 3) (.jnz (.var 0)
  (.jump 1 [(.var 16), (.var 15), (.imm 0)]) (.let2 (.add .w64) (.var 16) (.imm 3) (.let1 .id
  (.var 6) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.var 20) (.jnz
  (.var 0) (.jump 1 [(.var 20), (.var 19), (.imm 0)]) (.let2 (.add .w64) (.var 20) (.imm 3) (.let1
  .id (.var 10) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 22) (.imm 1) (.jump
  0 [(.var 1), (.var 0)]))))))))))))))))))))))))))) (.jump 1 [(.var 2), (.var 1), (.imm 1)])))]
  (.jump 0 [(.imm 0), (.imm 0)]))))) (.jump 0 [(.imm 0), (.imm 0)]))))) (.jump 0 [(.imm 0), (.imm
  0)]))))) (.jump 0 [(.imm 0), (.imm 0)]))))))))))))))))))))

theorem ok_138 : UTblOkAt kissatModule kissatSigs 0 138 (.leaf uf_138) :=
  utbl_leaf_of_src (localIdx := 11) mem_of_Collect rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_sparse_collect` (id 140, `Src.Collect[13]`). -/
@[expose] def uf_140 : UFlat :=
  (.call 138 [(.var 0)] (.ret [(.var 0)]))

theorem ok_140 : UTblOkAt kissatModule kissatSigs 0 140 (.leaf uf_140) :=
  utbl_leaf_of_src (localIdx := 13) mem_of_Collect rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_compacting` (id 142, `Src.Compact[0]`). -/
@[expose] def uf_142 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 3) (.imm 1016) (.load 8 (.var 0)
  (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64)
  (.var 6) (.imm 776) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.imm 128) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 9) (.imm 792) (.load 8 (.var 0) (.let2 (.cmp .ule
  .w64) (.var 3) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 12) (.imm 792)
  (.load 8 (.var 0) (.let2 (.sub .w64) (.var 6) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 10)
  (.let2 (.cmp .ugt .w64) (.var 0) (.var 8) (.ret [(.var 0)]))))))))))))))))))))))

theorem ok_142 : UTblOkAt kissatModule kissatSigs 0 142 (.leaf uf_142) :=
  utbl_leaf_of_src (localIdx := 0) mem_of_Compact rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_analyze_reason` (id 161, `Src.Deduce[1]`). -/
@[expose] def uf_161 : UFlat :=
  (.let2 (.cmp .eq .w32) (.var 1) (.imm 4294967295) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 .and
  (.var 2) (.imm 2147483648) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 .and
  (.var 4) (.imm 2147483647) (.call 160 [(.var 6), (.var 0), (.var 4)] (.ret [(.var 0)]))) (.let2
  (.add .w64) (.var 5) (.imm 112) (.load 8 (.var 0) (.let1 .id (.var 6) (.let2 (.add .w64) (.var
  0) (.imm 3) (.let2 (.add .w64) (.var 9) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64)
  (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 11) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 7) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 15) (.let2
  (.add .w64) (.var 0) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 12)
  (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ult .w32) (.var 0) (.imm 3) (.jnz (.var 0) (.ret [(.imm
  0)]) (.let1 .id (.var 21) (.let2 (.add .w64) (.var 0) (.imm 3) (.let1 .id (.var 3) (.let2 (.add
  .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 26) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp
  .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.group [(.let2 (.add .w64) (.var
  30) (.imm 72) (.load 8 (.var 0) (.let2 (.add .w64) (.var 32) (.imm 80) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 34) (.imm 136) (.load 8 (.var 0) (.let2 (.add .w64) (.var 36) (.imm 848)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 38) (.imm 776) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 40) (.imm 160) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0) (.let2 (.add .w64) (.var
  43) (.imm 1136) (.load 8 (.var 0) (.let2 (.add .w64) (.var 45) (.imm 1144) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 47) (.imm 272) (.load 8 (.var 0) (.let2 (.add .w64) (.var 49) (.imm
  184) (.load 8 (.var 0) (.let2 (.add .w64) (.var 51) (.imm 192) (.load 8 (.var 0) (.let1 .id
  (.var 52) (.let2 (.add .w64) (.var 0) (.imm 3) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var
  40) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.add .w64) (.var 8) (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 58) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32)
  (.var 0) (.imm 1) (.let1 .id (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.var 29) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 70) (.imm 1136) (.store 8 (.var 15) (.var 0) (.let2 (.add .w64) (.var
  71) (.imm 1144) (.store 8 (.var 15) (.var 0) (.let2 (.add .w64) (.var 72) (.imm 272) (.store 8
  (.var 15) (.var 0) (.let2 (.add .w64) (.var 73) (.imm 184) (.store 8 (.var 15) (.var 0) (.let2
  (.add .w64) (.var 74) (.imm 192) (.store 8 (.var 15) (.var 0) (.ret [(.imm 0)]))))))))))) (.let1
  .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 38) (.var 0) (.load 4
  (.var 0) (.group [(.let2 (.add .w32) (.var 18) (.imm 1) (.jump 1 [(.var 5), (.var 4), (.var 3),
  (.var 2), (.var 1), (.var 0)]))] (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2
  (.cmp .ugt .w32) (.var 1) (.var 32) (.jnz (.var 0) (.let2 (.add .w64) (.var 76) (.imm 1136)
  (.store 8 (.var 21) (.var 0) (.let2 (.add .w64) (.var 77) (.imm 1144) (.store 8 (.var 21) (.var
  0) (.let2 (.add .w64) (.var 78) (.imm 272) (.store 8 (.var 21) (.var 0) (.let2 (.add .w64) (.var
  79) (.imm 184) (.store 8 (.var 21) (.var 0) (.let2 (.add .w64) (.var 80) (.imm 192) (.store 8
  (.var 21) (.var 0) (.ret [(.imm 0)]))))))))))) (.let2 (.add .w64) (.var 20) (.imm 1) (.group
  [(.jump 1 [(.var 4), (.var 3), (.var 2), (.var 1), (.var 0)])] (.let2 (.cmp .ne .w32) (.var 9)
  (.var 75) (.jnz (.var 0) (.let1 .id (.var 10) (.let2 (.add .w64) (.var 47) (.var 0) (.load 1
  (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq
  .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.var 17) (.let2 (.add .w64) (.var 54) (.var
  0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.group [(.let2 (.add .w64) (.var
  32) (.imm 1) (.group [(.jump 2 [(.var 2), (.var 3), (.var 1), (.var 0)])] (.let2 (.cmp .eq .w32)
  (.var 16) (.var 47) (.jnz (.var 0) (.let2 (.add .w64) (.var 32) (.imm 1) (.jump 0 [(.var 0),
  (.var 32)])) (.let2 (.cmp .uge .w64) (.var 31) (.var 51) (.jnz (.var 0) (.let2 (.add .w64) (.var
  92) (.imm 1136) (.store 8 (.var 16) (.var 0) (.let2 (.add .w64) (.var 93) (.imm 1144) (.store 8
  (.var 4) (.var 0) (.let2 (.add .w64) (.var 94) (.imm 272) (.store 8 (.var 6) (.var 0) (.let2
  (.add .w64) (.var 95) (.imm 184) (.store 8 (.var 37) (.var 0) (.let2 (.add .w64) (.var 96) (.imm
  192) (.store 8 (.var 37) (.var 0) (.ret [(.imm 0)]))))))))))) (.let2 (.mul .w64) (.var 32) (.imm
  4) (.let2 (.add .w64) (.var 57) (.var 0) (.store 4 (.var 27) (.var 0) (.let2 (.add .w64) (.var
  34) (.imm 1) (.jump 0 [(.var 36), (.var 0)])))))))))))] (.let2 (.cmp .ult .w64) (.var 30) (.var
  48) (.jnz (.var 0) (.let2 (.mul .w64) (.var 31) (.imm 4) (.let2 (.add .w64) (.var 52) (.var 0)
  (.store 4 (.var 23) (.var 0) (.let2 (.add .w64) (.var 33) (.imm 1) (.jump 0 [(.var 0)])))))
  (.jump 0 [(.var 31)])))))))) (.jump 0 [(.var 28), (.var 27), (.var 26), (.var 25)])))))))))
  (.jump 0 [(.var 21), (.var 20), (.var 19), (.var 18)]))))))) (.jump 0 [(.var 19), (.var 18),
  (.var 17), (.var 16), (.var 15)]))))))))))))))))) (.let2 (.add .w64) (.var 62) (.imm 1136)
  (.store 8 (.var 7) (.var 0) (.let2 (.add .w64) (.var 63) (.imm 1144) (.store 8 (.var 7) (.var 0)
  (.let2 (.add .w64) (.var 64) (.imm 272) (.store 8 (.var 7) (.var 0) (.let2 (.add .w64) (.var 65)
  (.imm 184) (.store 8 (.var 7) (.var 0) (.let2 (.add .w64) (.var 66) (.imm 192) (.store 8 (.var
  7) (.var 0) (.ret [(.imm 1)])))))))))))))] (.jump 0 [(.var 10), (.var 8), (.var 6), (.var 4),
  (.var 2), (.imm 0)])))))))))))))))))))))))))))] (.let2 .and (.var 13) (.imm 4194304) (.let2
  (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 .and (.var 15) (.imm 524287) (.let1 .id
  (.var 0) (.group [(.group [(.let2 (.lshr .w32) (.var 1) (.imm 27) (.let2 .and (.var 0) (.imm 31)
  (.group [(.jump 3 [(.var 3)])] (.let2 (.cmp .ugt .w32) (.imm 31) (.var 0) (.jnz (.var 0) (.let1
  .id (.var 37) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 33) (.var 0) (.let2
  .and (.var 7) (.imm 134217727) (.let2 (.shl .w32) (.imm 31) (.imm 27) (.let2 .or (.var 1) (.var
  0) (.store 4 (.var 0) (.var 3) (.jump 0 [])))))))) (.jump 0 []))))))] (.let2 (.add .w64) (.var
  35) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call
  79 [(.var 38), (.var 3)] (.jump 0 [])) (.jump 0 []))))))] (.let2 (.cmp .ugt .w64) (.var 0) (.imm
  1) (.jnz (.var 0) (.let2 (.add .w64) (.var 34) (.imm 80) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 36) (.imm 832) (.load 8 (.var 0) (.let2 (.add .w64) (.var 38) (.imm 240) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 40) (.imm 776) (.load 8 (.var 0) (.group [(.group [(.let2 (.cmp .ult
  .w64) (.var 0) (.var 2) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64)
  (.var 7) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 13) (.var 0) (.let1 .id (.var 3) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 16) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 2147483647)
  (.store 4 (.var 0) (.var 5) (.let2 (.add .w64) (.var 12) (.imm 1) (.jump 0 [(.var
  0)])))))))))))))) (.group [(.jump 3 [(.var 1), (.var 0)])] (.let2 (.cmp .ugt .w64) (.var 3)
  (.imm 0) (.jnz (.var 0) (.let2 (.cmp .ult .w64) (.var 4) (.var 14) (.jnz (.var 0) (.let1 (.not
  .w32) (.imm 524287) (.let2 .and (.var 33) (.var 0) (.let1 (.trunc .w32) (.var 7) (.let2 .or
  (.var 1) (.var 0) (.let1 .id (.var 51) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 47) (.var 0) (.store 4 (.var 3) (.var 0) (.jump 0 [(.var 3), (.var 12)]))))))))) (.jump 0
  [(.var 32), (.var 15)]))) (.jump 0 [(.var 31), (.var 14)]))))))] (.jump 0 [(.imm 0)]))] (.group
  [(.let2 (.cmp .ult .w32) (.var 0) (.var 23) (.jnz (.var 0) (.let1 .id (.var 44) (.let2 (.add
  .w64) (.var 0) (.imm 3) (.let1 .id (.var 3) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 43) (.var 0) (.load 4 (.var 0) (.let2 (.lshr
  .w32) (.var 0) (.imm 1) (.let1 .id (.var 0) (.group [(.let2 (.add .w32) (.var 11) (.imm 1)
  (.jump 1 [(.var 1), (.var 0)]))] (.let2 (.cmp .ult .w64) (.var 0) (.var 12) (.jnz (.var 0)
  (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.group [(.jump 1 [(.var 0)])] (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 60) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .ule .w64)
  (.var 3) (.var 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var
  26) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 2147483648) (.let2 (.cmp .eq .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 9) (.imm 4) (.let2 (.add .w64) (.var
  31) (.var 0) (.let2 (.mul .w64) (.var 11) (.imm 4) (.let2 (.add .w64) (.var 33) (.var 0) (.load
  4 (.var 0) (.let2 .or (.var 0) (.imm 2147483648) (.store 4 (.var 0) (.var 4) (.let2 (.mul .w64)
  (.var 31) (.imm 4) (.let2 (.add .w64) (.var 35) (.var 0) (.let1 (.trunc .w32) (.var 17) (.store
  4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 34) (.imm 1) (.let2 (.cmp .uge .w64) (.var 0) (.var
  45) (.jnz (.var 0) (.jump 3 [(.var 1), (.var 35)]) (.jump 0 [(.var 1)]))))))))))))))) (.jump 0
  [(.var 25)]))))))) (.jump 0 [(.var 20)]))))) (.jump 0 [(.var 17)])))))))) (.jump 0 [(.var
  12)]))))))))))))) (.jump 1 [(.var 2), (.var 1)])))] (.jump 0 [(.imm 0), (.imm 0)])))))))))))
  (.jump 0 [(.var 18), (.var 1)])))))) (.jump 0 [(.var 15)])))))))))))))))))))))))))))))))))))))

theorem ok_161 : UTblOkAt kissatModule kissatSigs 0 161 (.leaf uf_161) :=
  utbl_leaf_of_src (localIdx := 1) mem_of_Deduce rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_reset_analyzed` (id 162, `Src.Deduce[2]`). -/
@[expose] def uf_162 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 72) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 848)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 4) (.imm 776) (.load 8 (.var 0) (.group [(.let2 (.add
  .w64) (.var 7) (.imm 272) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz
  (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 7) (.var 0) (.load 4
  (.var 0) (.group [(.let2 (.add .w64) (.var 6) (.imm 1) (.jump 1 [(.var 0)]))] (.let1 .id (.var
  0) (.let2 (.cmp .ult .w64) (.var 0) (.var 8) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.add
  .w64) (.var 14) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.jump 0
  []))))) (.jump 0 [])))))))) (.let2 (.add .w64) (.var 10) (.imm 272) (.store 8 (.imm 0) (.var 0)
  (.ret [])))))))] (.jump 0 [(.imm 0)]))))))))

theorem ok_162 : UTblOkAt kissatModule kissatSigs 0 162 (.leaf uf_162) :=
  utbl_leaf_of_src (localIdx := 2) mem_of_Deduce rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_binary_on_the_fly_strengthen` (id 164, `Src.Deduce[4]`). -/
@[expose] def uf_164 : UFlat :=
  (.let2 (.add .w64) (.var 2) (.imm 112) (.load 8 (.var 0) (.let2 (.add .w64) (.var 4) (.imm 80)
  (.load 8 (.var 0) (.let1 .id (.var 5) (.let2 (.add .w64) (.var 0) (.imm 2) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 5) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.cmp
  .eq .w32) (.var 2) (.imm 4294967295) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .eq .w32)
  (.var 2) (.imm 4294967295) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 16) (.imm
  104) (.load 8 (.var 0) (.let2 (.add .w64) (.var 18) (.imm 120) (.load 8 (.var 0) (.let1 .id
  (.var 8) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add
  .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 7) (.var
  0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 .id (.var 15) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0)
  (.group [(.group [(.let1 .id (.var 1) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var
  1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 0) (.let1 .id (.var 8) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl
  .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 32) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add
  .w64) (.var 8) (.var 0) (.group [(.group [(.let1 .id (.var 55) (.let2 (.add .w64) (.var 0) (.imm
  3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 55) (.var 0) (.load 4 (.var 0)
  (.call 49 [(.var 61), (.var 0), (.var 60)] (.let1 .id (.var 60) (.let2 (.add .w64) (.var 0)
  (.imm 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 60) (.var 0) (.load 4
  (.var 0) (.call 49 [(.var 66), (.var 0), (.var 65)] (.call 39 [(.var 66), (.var 65)] (.let1 .id
  (.var 0) (.let1 .id (.var 67) (.let2 (.sub .w64) (.var 1) (.var 0) (.let1 .id (.var 69) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 68) (.var 0) (.let1 .id (.var 72) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 71) (.var 0) (.load 4 (.var 0) (.let2 .or
  (.var 0) (.imm 524288) (.store 4 (.var 0) (.var 5) (.let2 (.add .w64) (.var 78) (.imm 472)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.var 10) (.let2 (.add .w64) (.var 81) (.imm 472)
  (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 82) (.imm 528) (.store 8 (.imm 1) (.var 0)
  (.let1 .id (.var 71) (.let2 (.add .w64) (.var 84) (.imm 536) (.store 8 (.var 1) (.var 0) (.let1
  .id (.var 72) (.let2 (.add .w64) (.var 86) (.imm 544) (.store 8 (.var 1) (.var 0) (.let2 (.add
  .w64) (.var 87) (.imm 176) (.store 8 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 88)
  (.imm 960) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 91)
  (.imm 960) (.store 8 (.var 1) (.var 0) (.ret [(.imm
  1)]))))))))))))))))))))))))))))))))))))))))))))))] (.jnz (.var 1) (.jump 0 []) (.group [(.let2
  .and (.var 43) (.imm 2147483647) (.let2 .or (.var 0) (.imm 2147483648) (.let2 .and (.var 46)
  (.imm 2147483647) (.let2 .or (.var 0) (.imm 2147483648) (.group [(.let2 (.add .w64) (.var 60)
  (.imm 760) (.store 8 (.imm 1) (.var 0) (.ret [(.imm 0)])))] (.call 47 [(.var 60), (.var 48),
  (.var 2), (.imm 0), (.imm 1)] (.jnz (.var 0) (.call 47 [(.var 61), (.var 48), (.var 1), (.imm
  0), (.imm 1)] (.jnz (.var 0) (.let2 (.add .w64) (.var 62) (.imm 504) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 65) (.imm 504) (.store 8 (.var 1) (.var
  0) (.jump 2 [])))))) (.jump 0 []))) (.jump 0 []))))))))] (.let2 (.add .w64) (.var 56) (.imm 40)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 58) (.imm 56) (.load 8 (.var 0) (.let2 (.sub .w64)
  (.var 2) (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.imm 2) (.jnz (.var 0) (.group [(.let2 (.add
  .w64) (.var 62) (.imm 40) (.load 8 (.var 0) (.let2 (.add .w64) (.var 64) (.imm 56) (.load 8
  (.var 0) (.let2 (.sub .w64) (.var 2) (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.imm 2) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 68) (.imm 760) (.store 8 (.imm 1) (.var 0) (.ret [(.imm 0)])))
  (.jump 1 []))))))))] (.let2 (.add .w64) (.var 62) (.imm 464) (.load 8 (.var 0) (.let2 (.cmp .ugt
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 46 [(.var 65)] (.jump 0 [])) (.jump 0 []))))))
  (.jump 0 [])))))))))))] (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 1) (.jnz (.var 0) (.let2
  (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 37) (.var 0) (.load 4 (.var 0) (.group
  [(.jump 1 [(.var 0)])] (.let2 .and (.var 0) (.imm 2147483648) (.let2 (.cmp .ne .w32) (.var 0)
  (.imm 0) (.jnz (.var 0) (.let2 .and (.var 2) (.imm 2147483647) (.let2 (.cmp .eq .w32) (.var 0)
  (.var 24) (.jnz (.var 0) (.jump 2 [(.imm 1), (.var 8)]) (.let2 (.add .w64) (.var 8) (.imm 1)
  (.jump 0 [(.imm 0), (.var 0)]))))) (.let2 (.add .w64) (.var 6) (.imm 2) (.jump 0 [(.imm 0),
  (.var 0)]))))))))) (.jump 1 [(.imm 0), (.var 1)])))] (.jump 0 [(.var 9)])))))))))))))))))))]
  (.let2 (.cmp .ule .w64) (.var 9) (.var 1) (.jnz (.var 0) (.jump 0 [(.var 25)]) (.jump 0 [(.var
  26)]))))] (.let2 (.cmp .ule .w64) (.var 8) (.var 0) (.jnz (.var 0) (.jump 0 [(.var 25)]) (.jump
  0 [(.var 24)]))))))))))))))))))))))))))))] (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 2)
  (.jnz (.var 0) (.let1 .id (.var 13) (.let2 (.add .w64) (.var 0) (.imm 3) (.let1 .id (.var 3)
  (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 15) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.add .w32) (.var 10) (.imm 1) (.jump 1
  [(.var 2), (.var 0)]))] (.let2 (.cmp .ne .w32) (.var 0) (.var 19) (.jnz (.var 0) (.let2 (.lshr
  .w32) (.var 1) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 19) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32) (.var 0) (.imm 0) (.jnz (.var
  0) (.let2 (.cmp .eq .w32) (.var 16) (.imm 4294967295) (.jnz (.var 0) (.jump 0 [(.var 8), (.imm
  4294967295)]) (.jump 2 [(.var 17), (.var 8), (.var 16)]))) (.jump 0 [(.var 16), (.imm
  4294967295)])))))))) (.jump 0 [(.var 10), (.imm 4294967295)]))))))))))) (.jump 1 [(.var 2),
  (.imm 4294967295), (.var 1)])))] (.jump 0 [(.imm 4294967295), (.imm 0)]))))))))))))

theorem ok_164 : UTblOkAt kissatModule kissatSigs 0 164 (.leaf uf_164) :=
  utbl_leaf_of_src (localIdx := 4) mem_of_Deduce rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_on_the_fly_subsume` (id 165, `Src.Deduce[5]`). -/
@[expose] def uf_165 : UFlat :=
  (.let2 (.cmp .ne .w64) (.var 2) (.imm 2) (.jnz (.var 0) (.ret []) (.let2 (.cmp .eq .w64) (.var
  2) (.imm 4294967295) (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 6) (.imm 112) (.load 8
  (.var 0) (.let2 (.mul .w64) (.var 5) (.imm 4) (.let2 (.add .w64) (.var 1) (.var 0) (.load 4
  (.var 0) (.let2 .and (.var 0) (.imm 524288) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var
  0) (.ret []) (.let2 (.mul .w64) (.var 10) (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0) (.let2
  .or (.var 4) (.imm 524288) (.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 16) (.imm 472)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 3) (.let2 (.add .w64) (.var 16) (.imm 2)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 13) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let2 (.add .w64) (.var 5) (.var 0) (.let2 (.add .w64) (.var 25) (.imm 472)
  (.store 8 (.var 1) (.var 0) (.group [(.ret [])] (.let2 .and (.var 15) (.imm 4194304) (.let2
  (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.group [(.jump 2 [])] (.jnz (.var 24)
  (.jump 0 []) (.let1 .id (.var 27) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  22) (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [])] (.let2 .and (.var 0) (.imm 4194304) (.let2
  (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 .and (.var 2) (.imm 524287) (.let2 .and
  (.var 24) (.imm 524287) (.group [(.jump 1 [])] (.let2 (.cmp .ugt .w32) (.var 1) (.var 0) (.jnz
  (.var 0) (.let1 .id (.var 36) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 31)
  (.var 0) (.let1 (.not .w32) (.imm 524287) (.let2 .and (.var 9) (.var 0) (.let2 .or (.var 0)
  (.var 6) (.store 4 (.var 0) (.var 3) (.jump 0 [])))))))) (.jump 0 [])))))) (.jump 0
  [])))))))))))] (.let2 (.add .w64) (.var 28) (.imm 496) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 31) (.imm 496) (.load 8 (.var 0)
  (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 34) (.imm 496) (.store 8 (.var 1)
  (.var 0) (.jump 0 [])))))) (.jump 0 [])))))) (.group [(.group [(.jump 2 [])] (.jnz (.var 24)
  (.jump 0 []) (.let1 .id (.var 27) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  22) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 4194304) (.let2 (.cmp .ne .w32) (.var
  0) (.imm 0) (.jnz (.var 0) (.let1 .id (.var 33) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 28) (.var 0) (.let1 .id (.var 36) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 31) (.var 0) (.load 4 (.var 0) (.let1 (.not .w32) (.imm 4194304) (.let2 .and
  (.var 1) (.var 0) (.store 4 (.var 0) (.var 6) (.group [(.let2 (.add .w64) (.var 43) (.imm 488)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 46) (.imm 488)
  (.store 8 (.var 1) (.var 0) (.jump 1 []))))))] (.let2 (.add .w64) (.var 43) (.imm 496) (.load 8
  (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 46)
  (.imm 496) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 49)
  (.imm 496) (.store 8 (.var 1) (.var 0) (.jump 0 [])))))) (.jump 0 [])))))))))))))))) (.jump 0
  []))))))))))] (.let2 (.add .w64) (.var 28) (.imm 488) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 31) (.imm 488) (.load 8 (.var 0)
  (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 34) (.imm 488) (.store 8 (.var 1)
  (.var 0) (.jump 0 [])))))) (.jump 0 [])))))))))))))))))))))))))))))))))))))

theorem ok_165 : UTblOkAt kissatModule kissatSigs 0 165 (.leaf uf_165) :=
  utbl_leaf_of_src (localIdx := 5) mem_of_Deduce rfl rfl (by t_kernel_rfl)

end

end LeanQbe.T.Examples.Kissat.NvCdcl
