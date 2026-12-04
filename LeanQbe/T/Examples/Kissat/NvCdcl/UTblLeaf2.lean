/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.NvCdcl.Sigs
import LeanQbe.T.FlatLemmas

/-!
# Kissat `UTbl` Leaf Certification Partition 2 (`NvCdcl.UTblLeaf2`)

Certifies 29 pre-compiled `UFlat` leaves via `utbl_leaf_of_src` + `t_kernel_rfl`
(`0` `Kissat.Proof.*` imports, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full

public section

/-- `UFlat` for `kissat_push_watch_impl` (id 45, `Src.Watch[4]`). -/
@[expose] def uf_45 : UFlat :=
  (.let1 .id (.var 3) (.let2 (.add .w64) (.var 5) (.imm 776) (.load 8 (.var 0) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.cmp .uge .w64) (.var 4) (.var 0)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.group [(.let1 .id (.var 6) (.let2 (.add .w64) (.var 11) (.imm
  56) (.load 8 (.var 0) (.let2 (.add .w64) (.var 13) (.imm 40) (.load 8 (.var 0) (.group [(.let1
  (.trunc .w32) (.var 4) (.call 44 [(.var 16), (.var 15), (.var 14), (.var 13), (.var 0)] (.ret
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

theorem ok_45 : UTblOkAt kissatModule kissatSigs 0 45 (.leaf uf_45) :=
  utbl_leaf_of_src (localIdx := 4) mem_of_Watch rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_defrag_vectors` (id 46, `Src.Watch[5]`). -/
@[expose] def uf_46 : UFlat :=
  (.call 43 [(.var 0)] (.ret []))

theorem ok_46 : UTblOkAt kissatModule kissatSigs 0 46 (.leaf uf_46) :=
  utbl_leaf_of_src (localIdx := 5) mem_of_Watch rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_push_watch` (id 47, `Src.Watch[6]`). -/
@[expose] def uf_47 : UFlat :=
  (.call 45 [(.var 4), (.var 3), (.var 2), (.var 1), (.var 0)] (.ret [(.var 0)]))

theorem ok_47 : UTblOkAt kissatModule kissatSigs 0 47 (.leaf uf_47) :=
  utbl_leaf_of_src (localIdx := 6) mem_of_Watch rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_unwatch_large` (id 49, `Src.Watch[8]`). -/
@[expose] def uf_49 : UFlat :=
  (.let1 .id (.var 1) (.let2 (.add .w64) (.var 3) (.imm 776) (.load 8 (.var 0) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.cmp .uge .w64) (.var 4) (.var 0)
  (.jnz (.var 0) (.ret []) (.let2 .and (.var 6) (.imm 2147483648) (.let2 (.cmp .ne .w32) (.var 0)
  (.imm 0) (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 10) (.imm 104) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 12) (.imm 120) (.load 8 (.var 0) (.let1 .id (.var 13) (.let1 (.sext
  .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 6) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 .id (.var 20)
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var
  0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.imm 2) (.jnz (.var 0) (.ret [])
  (.let2 (.add .w64) (.var 9) (.var 1) (.group [(.let2 (.cmp .uge .w64) (.var 0) (.var 1) (.jnz
  (.var 0) (.ret []) (.let2 (.add .w64) (.var 1) (.imm 2) (.group [(.group [(.let2 (.add .w64)
  (.var 0) (.imm 4) (.let2 (.cmp .ule .w64) (.var 0) (.var 8) (.jnz (.var 0) (.let2 (.mul .w64)
  (.var 2) (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0) (.let2 (.mul .w64) (.var 5) (.imm 4)
  (.let2 (.add .w64) (.var 29) (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var
  0) (.imm 8) (.let2 (.add .w64) (.var 4) (.var 0) (.load 8 (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 8) (.var 0) (.load 8
  (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add
  .w64) (.var 10) (.var 0) (.store 8 (.var 7) (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 13) (.var 0) (.store 8 (.var 6) (.var 0)
  (.let2 (.add .w64) (.var 21) (.imm 4) (.let2 (.add .w64) (.var 21) (.imm 4) (.jump 0 [(.var 1),
  (.var 0)]))))))))))))))))))))))) (.group [(.group [(.let2 (.sub .w64) (.var 11) (.imm 2) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0) (.store 4 (.imm 4294967295)
  (.var 0) (.let2 (.sub .w64) (.var 14) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 33) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let1 .id (.var 47) (.let1 (.sext
  .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 41) (.var 0) (.let2 (.sub .w64)
  (.var 25) (.imm 2) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 2) (.let2 (.add .w64)
  (.var 56) (.imm 464) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 2) (.let2 (.add .w64)
  (.var 59) (.imm 464) (.store 8 (.var 1) (.var 0) (.ret [])))))))))))))))))))))))] (.let2 (.cmp
  .ult .w64) (.var 0) (.var 11) (.jnz (.var 0) (.let2 (.mul .w64) (.var 2) (.imm 4) (.let2 (.add
  .w64) (.var 30) (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 32) (.var
  0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 3) (.jump 0 []))))))) (.jump 0 []))))] (.let2
  (.add .w64) (.var 2) (.imm 2) (.let2 (.cmp .ule .w64) (.var 0) (.var 10) (.jnz (.var 0) (.let2
  (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 29) (.var 0) (.let2 (.mul .w64) (.var 7)
  (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul
  .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 2) (.var 0) (.let1 (.sext .w32 .w64) (.imm 0)
  (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 7) (.var 0) (.load 8 (.var 0)
  (.store 8 (.var 0) (.var 4) (.let2 (.add .w64) (.var 16) (.imm 2) (.let2 (.add .w64) (.var 16)
  (.imm 2) (.jump 0 [(.var 1), (.var 0)]))))))))))))))) (.jump 0 [(.var 5), (.var 4)]))))))))]
  (.jump 0 [(.var 1), (.var 0)]))] (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w64) (.var 0)
  (.imm 0) (.jnz (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 5) (.jnz (.var 0) (.let2 (.mul
  .w64) (.var 5) (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0) (.let2 (.mul .w64) (.var 5) (.imm
  4) (.let2 (.add .w64) (.var 26) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 3) (.let2
  (.add .w64) (.var 10) (.imm 1) (.let2 (.add .w64) (.var 9) (.imm 1) (.jump 0 [(.var 1), (.var
  0)]))))))))) (.jump 0 [(.var 5), (.var 3)]))) (.jump 0 [(.var 4), (.var 2)]))))))))] (.let2 .and
  (.var 29) (.imm 1073741824) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 .and
  (.var 31) (.imm 1073741823) (.let2 (.add .w64) (.var 13) (.imm 1) (.group [(.jump 1 [(.var 1)])]
  (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 5) (.jnz (.var 0) (.group [(.let2 (.add .w64)
  (.var 2) (.imm 1) (.jump 1 [(.var 0)]))] (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64)
  (.var 24) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.var 6) (.jnz (.var 0)
  (.let2 (.sub .w64) (.var 5) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 29) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 3221225472) (.let2 (.cmp .eq
  .w32) (.var 0) (.imm 1073741824) (.jnz (.var 0) (.let2 (.sub .w64) (.var 11) (.imm 1) (.jump 2
  [(.var 0), (.var 12)])) (.jump 0 [(.var 16)])))))))) (.jump 0 [(.var 10)]))))))) (.jump 1 [(.var
  6), (.var 1)])))] (.jump 0 [(.var 0)]))))) (.let2 (.add .w64) (.var 12) (.imm 2) (.group [(.jump
  1 [(.var 1)])] (.group [(.let2 (.cmp .uge .w64) (.var 0) (.var 1) (.jnz (.var 0) (.let2 (.sub
  .w64) (.var 1) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 24) (.var
  0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.var 38) (.jnz (.var 0) (.let2 (.sub .w64)
  (.var 6) (.imm 2) (.jump 1 [(.var 0), (.var 7)])) (.let2 (.sub .w64) (.var 6) (.imm 2) (.let2
  (.lshr .w32) (.var 2) (.imm 31) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 2) (.var 0) (.jump
  0 [(.var 0)]))))))))))) (.jump 1 [(.var 5), (.var 1)])))] (.jump 0 [(.var
  3)]))))))))))))))))))))))))))))))))))))))))

theorem ok_49 : UTblOkAt kissatModule kissatSigs 0 49 (.leaf uf_49) :=
  utbl_leaf_of_src (localIdx := 8) mem_of_Watch rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_assign_at_level` (id 62, `Src.Backtrack[0]`). -/
@[expose] def uf_62 : UFlat :=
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
  4294967295) (.var 0) (.let1 .id (.var 45) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 17) (.var 0) (.let1 .id (.var 48) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 20) (.var 0) (.load 4 (.var 0) (.let1 (.not .w32) (.imm 1) (.let2 .and (.var 1)
  (.var 0) (.store 4 (.var 0) (.var 6) (.let2 (.add .w64) (.var 58) (.imm 512) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 61) (.imm 512) (.store 8 (.var 1)
  (.var 0) (.jump 0 [])))))))))))))))))))) (.let1 .id (.var 42) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 20) (.var 0) (.store 4 (.var 47) (.var 0) (.jump 0 []))))))))))))]
  (.let2 (.add .w64) (.var 42) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.let1 .id (.var 41) (.let2 (.add .w64) (.var 22) (.var 0) (.group [(.let1
  (.trunc .w8) (.var 0) (.store 1 (.var 0) (.var 2) (.jump 1 [])))] (.let2 .and (.var 46) (.imm 1)
  (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 (.neg .w32) (.imm 1) (.let1
  (.trunc .w8) (.var 0) (.let1 (.sext .w8 .w32) (.var 0) (.jump 0 [(.var 0)])))) (.let1 (.trunc
  .w8) (.imm 1) (.let1 (.sext .w8 .w32) (.var 0) (.jump 0 [(.var 0)]))))))))) (.jump 0 []))))))]
  (.let1 .id (.var 38) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 10) (.var 0)
  (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 48) (.imm 792) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var
  0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 51) (.imm 792) (.load 8 (.var 0) (.let2
  (.sub .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 54) (.imm 792) (.store 8 (.var 1) (.var
  0) (.jump 0 [])))))) (.jump 0 []))))) (.jump 0
  [])))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem ok_62 : UTblOkAt kissatModule kissatSigs 0 62 (.leaf uf_62) :=
  utbl_leaf_of_src (localIdx := 0) mem_of_Backtrack rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_assign` (id 63, `Src.Backtrack[1]`). -/
@[expose] def uf_63 : UFlat :=
  (.let2 (.add .w64) (.var 2) (.imm 160) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0) (.call 62
  [(.var 5), (.var 4), (.var 3), (.var 0)] (.ret [])))))

theorem ok_63 : UTblOkAt kissatModule kissatSigs 0 63 (.leaf uf_63) :=
  utbl_leaf_of_src (localIdx := 1) mem_of_Backtrack rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_update_target_and_best_phases` (id 64, `Src.Backtrack[2]`). -/
@[expose] def uf_64 : UFlat :=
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

theorem ok_64 : UTblOkAt kissatModule kissatSigs 0 64 (.leaf uf_64) :=
  utbl_leaf_of_src (localIdx := 2) mem_of_Backtrack rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_backtrack_without_updating_phases` (id 65, `Src.Backtrack[3]`). -/
@[expose] def uf_65 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 0) (.var
  2) (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 4) (.imm 64) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 6) (.imm 80) (.load 8 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 88) (.load 8 (.var
  0) (.let2 (.add .w64) (.var 10) (.imm 96) (.load 8 (.var 0) (.let2 (.add .w64) (.var 12) (.imm
  360) (.load 8 (.var 0) (.let2 (.add .w64) (.var 14) (.imm 384) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 16) (.imm 800) (.load 8 (.var 0) (.let2 (.add .w64) (.var 18) (.imm 832) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 20) (.imm 776) (.load 8 (.var 0) (.let2 (.add .w64) (.var 22)
  (.imm 144) (.load 8 (.var 0) (.let2 (.add .w64) (.var 24) (.imm 552) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 26) (.imm 632) (.load 8 (.var 0) (.let2 (.add .w64) (.var 28) (.imm 624)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 29) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 12) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.group [(.group
  [(.let2 (.cmp .ult .w64) (.var 0) (.var 17) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4)
  (.let2 (.add .w64) (.var 31) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1)
  (.group [(.let2 (.add .w64) (.var 9) (.imm 1) (.jump 1 [(.var 4), (.var 3), (.var 2), (.var 1),
  (.var 0)]))] (.group [(.group [(.jump 2 [(.var 2), (.var 1), (.var 0), (.var 9)])] (.let1 .id
  (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 25) (.jnz (.var 0) (.let1 .id (.var 3) (.let2
  (.add .w64) (.var 43) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.let2
  .xor (.var 6) (.imm 1) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 47) (.var 0) (.let1 (.trunc
  .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.let1 .id (.var 9) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 49) (.var 0) (.store 4 (.imm 0) (.var 0) (.let1 .id (.var 12) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 50) (.var 0) (.store 4 (.imm 4294967295)
  (.var 0) (.group [(.group [(.jump 2 [(.var 1), (.var 0), (.var 2)])] (.let2 (.cmp .ne .w64)
  (.var 36) (.imm 0) (.jnz (.var 0) (.call 60 [(.var 63), (.var 17)] (.jump 0 [(.var 26), (.var
  25)])) (.group [(.jump 1 [(.var 1), (.var 0)])] (.let1 .id (.var 17) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 49) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2
  (.cmp .ugt .w64) (.var 0) (.var 31) (.jnz (.var 0) (.let1 .id (.var 23) (.let1 .id (.var 24)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 56) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.jump 0 [(.var 0), (.var 5)]))))))) (.jump 0 [(.var 32), (.var
  31)]))))))))))))] (.let1 .id (.var 15) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 45) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var
  0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 28) (.imm 1) (.jump 0 [(.var 0)])) (.jump 0
  [(.var 28)])))))))))))))))))))))))))) (.jump 0 [(.var 11), (.var 10), (.var 9)])))))] (.let1 .id
  (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 25) (.jnz (.var 0) (.let1 .id (.var 2) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 42) (.var 0) (.load 4 (.var 0) (.let1 .id
  (.var 0) (.let2 (.cmp .ule .w64) (.var 0) (.var 52) (.jnz (.var 0) (.let2 (.mul .w64) (.var 14)
  (.imm 4) (.let2 (.add .w64) (.var 43) (.var 0) (.store 4 (.var 11) (.var 0) (.let1 .id (.var 10)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 44) (.var 0) (.let1 (.trunc .w32)
  (.var 19) (.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 20) (.imm 1) (.jump 1 [(.var 24),
  (.var 23), (.var 22), (.var 0)])))))))))) (.jump 0 [])))))))) (.jump 0 [])))))))))) (.let2 (.add
  .w64) (.var 42) (.imm 792) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.var 5) (.let2 (.add
  .w64) (.var 45) (.imm 792) (.store 8 (.var 1) (.var 0) (.group [(.let2 (.add .w64) (.var 46)
  (.imm 144) (.store 8 (.var 7) (.var 0) (.group [(.group [(.let2 (.add .w64) (.var 47) (.imm 160)
  (.store 8 (.var 47) (.var 0) (.ret [])))] (.let2 (.add .w64) (.var 47) (.imm 152) (.load 8 (.var
  0) (.let2 (.cmp .ugt .w64) (.var 0) (.var 9) (.jnz (.var 0) (.let2 (.add .w64) (.var 50) (.imm
  152) (.store 8 (.var 11) (.var 0) (.jump 0 []))) (.jump 0 []))))))] (.let2 (.add .w64) (.var 47)
  (.imm 152) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.var 13) (.jnz (.var 0) (.let2
  (.add .w64) (.var 50) (.imm 152) (.store 8 (.var 15) (.var 0) (.jump 0 []))) (.jump 0
  []))))))))] (.let2 (.cmp .eq .w64) (.var 20) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var
  47) (.imm 624) (.store 8 (.var 10) (.var 0) (.let2 (.add .w64) (.var 48) (.imm 632) (.store 8
  (.var 12) (.var 0) (.jump 0 []))))) (.jump 0 [])))))))))))] (.jump 0 [(.var 8), (.var 6), (.imm
  0), (.var 0), (.var 0)]))] (.let2 (.cmp .ugt .w64) (.var 0) (.var 11) (.jnz (.var 0) (.jump 0
  [(.var 12)]) (.jump 0 [(.var 1)])))))))))))))))))))))))))))))))))))))))

theorem ok_65 : UTblOkAt kissatModule kissatSigs 0 65 (.leaf uf_65) :=
  utbl_leaf_of_src (localIdx := 3) mem_of_Backtrack rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_backtrack` (id 66, `Src.Backtrack[4]`). -/
@[expose] def uf_66 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 0) (.var
  2) (.jnz (.var 0) (.ret []) (.call 64 [(.var 4)] (.let2 (.add .w64) (.var 4) (.imm 520) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 6) (.imm 520) (.store 8 (.imm 1) (.var 0) (.call 65 [(.var 7),
  (.var 6)] (.let2 (.add .w64) (.var 7) (.imm 520) (.store 8 (.var 2) (.var 0) (.ret
  [])))))))))))))

theorem ok_66 : UTblOkAt kissatModule kissatSigs 0 66 (.leaf uf_66) :=
  utbl_leaf_of_src (localIdx := 4) mem_of_Backtrack rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_backtrack_after_conflict` (id 67, `Src.Backtrack[5]`). -/
@[expose] def uf_67 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 0) (.var
  2) (.jnz (.var 0) (.ret []) (.group [(.let2 (.add .w64) (.var 4) (.imm 520) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 6) (.imm 520) (.store 8 (.imm 1) (.var 0) (.call 65 [(.var 7), (.var
  6)] (.let2 (.add .w64) (.var 7) (.imm 520) (.store 8 (.var 2) (.var 0) (.ret []))))))))] (.let2
  (.add .w64) (.var 4) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 7) (.imm 552) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var
  0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 10) (.imm 160) (.load 8 (.var 0) (.let2
  (.sub .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 13) (.imm 768) (.load 8 (.var 0) (.let2
  (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 16) (.imm 520)
  (.store 8 (.imm 1) (.var 0) (.call 65 [(.var 17), (.var 4)] (.let2 (.add .w64) (.var 17) (.imm
  520) (.store 8 (.imm 0) (.var 0) (.call 64 [(.var 18)] (.group [(.ret [])] (.let2 (.cmp .ult
  .w64) (.var 17) (.var 5) (.jnz (.var 0) (.let2 (.add .w64) (.var 19) (.imm 520) (.store 8 (.imm
  1) (.var 0) (.call 65 [(.var 20), (.var 19)] (.let2 (.add .w64) (.var 20) (.imm 520) (.store 8
  (.imm 0) (.var 0) (.jump 0 [])))))) (.jump 0 [])))))))))) (.call 64 [(.var 16)] (.jump 0
  []))))))))) (.jump 0 []))))) (.jump 0 []))))))))))

theorem ok_67 : UTblOkAt kissatModule kissatSigs 0 67 (.leaf uf_67) :=
  utbl_leaf_of_src (localIdx := 5) mem_of_Backtrack rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_new_clause` (id 68, `Src.Clause[0]`). -/
@[expose] def uf_68 : UFlat :=
  (.let2 (.add .w64) (.var 3) (.imm 136) (.load 8 (.var 0) (.let2 (.cmp .eq .w32) (.var 4) (.imm
  2) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 3) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 2147483647) (.let2
  .or (.var 0) (.imm 2147483648) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm
  2147483647) (.let2 .or (.var 0) (.imm 2147483648) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.load 4 (.var 0) (.call 47 [(.var
  22), (.var 0), (.var 10), (.imm 0), (.imm 1)] (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0) (.load 4 (.var 0)
  (.call 47 [(.var 27), (.var 0), (.var 9), (.imm 0), (.imm 1)] (.jnz (.var 0) (.let2 (.add .w64)
  (.var 28) (.imm 800) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32)
  (.var 0) (.imm 1) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 32) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.let1
  .id (.var 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0) (.let1
  .id (.var 8) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.load 4
  (.var 0) (.let2 .or (.var 0) (.imm 8) (.let2 .or (.var 0) (.imm 16) (.group [(.let2 .or (.var 1)
  (.var 0) (.store 4 (.var 0) (.var 8) (.let1 .id (.var 11) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 23) (.var 0) (.let1 .id (.var 14) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 26) (.var 0) (.load 4 (.var 0) (.let2 .or (.var 0) (.imm 8) (.let2 .or
  (.var 0) (.imm 16) (.group [(.let2 .or (.var 1) (.var 0) (.store 4 (.var 0) (.var 8) (.let2
  (.add .w64) (.var 62) (.imm 504) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2
  (.add .w64) (.var 65) (.imm 504) (.store 8 (.var 1) (.var 0) (.ret [(.imm 4294967294)]))))))))]
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  57) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0)
  (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 64)]) (.jump 0 [(.imm 32)]))))))))))))))))))))] (.let1
  (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 46)
  (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm
  0) (.jnz (.var 0) (.jump 0 [(.imm 64)]) (.jump 0 [(.imm 32)]))))))))))))))))))))))))))))))
  (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  25) (.var 0) (.load 4 (.var 0) (.call 48 [(.var 32), (.var 0), (.imm 1)] (.ret [(.imm
  4294967295)])))))))))))) (.ret [(.imm 4294967295)]))))))))))))))))))) (.let2 (.cmp .ult .w32)
  (.var 5) (.imm 3) (.jnz (.var 0) (.ret [(.imm 4294967295)]) (.call 40 [(.var 7), (.var 6), (.var
  5), (.var 4)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.ret [(.imm
  4294967295)]) (.let2 (.add .w64) (.var 9) (.imm 112) (.load 8 (.var 0) (.group [(.let2 (.cmp
  .ult .w32) (.var 0) (.var 11) (.jnz (.var 0) (.let2 (.add .w64) (.var 5) (.imm 3) (.let1 .id
  (.var 2) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 6) (.var 0) (.let1 .id (.var 6) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 15) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 4) (.let2 (.add .w32) (.var
  10) (.imm 1) (.jump 0 [(.var 0)])))))))))))) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 10) (.var 0) (.load 4 (.var 0) (.let1 (.sext
  .w32 .w64) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0)
  (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 2147483647) (.let1 (.trunc .w32) (.var 14) (.call
  47 [(.var 23), (.var 6), (.var 1), (.var 0), (.imm 2)] (.jnz (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0) (.load 4
  (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 25) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 2147483647) (.let1 (.trunc
  .w32) (.var 25) (.call 47 [(.var 34), (.var 6), (.var 1), (.var 0), (.imm 2)] (.jnz (.var 0)
  (.group [(.ret [(.var 27)])] (.jnz (.var 32) (.let2 (.add .w64) (.var 35) (.imm 496) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 38) (.imm 496) (.store 8
  (.var 1) (.var 0) (.group [(.jump 1 [])] (.let2 (.add .w64) (.var 39) (.imm 480) (.load 8 (.var
  0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let2 (.add .w64) (.var 42)
  (.imm 480) (.store 8 (.var 35) (.var 0) (.jump 0 []))) (.jump 0 []))))))))))) (.let2 (.add .w64)
  (.var 35) (.imm 488) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64)
  (.var 38) (.imm 488) (.store 8 (.var 1) (.var 0) (.jump 0 [])))))))) (.let1 (.sext .w32 .w64)
  (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.load 4
  (.var 0) (.call 48 [(.var 39), (.var 0), (.imm 2)] (.let2 (.add .w64) (.var 39) (.imm 48)
  (.store 8 (.var 32) (.var 0) (.ret [(.imm 4294967295)])))))))))))))))))))) (.let2 (.add .w64)
  (.var 24) (.imm 48) (.store 8 (.var 17) (.var 0) (.ret [(.imm 4294967295)])))))))))))))))))]
  (.jump 0 [(.imm 0)])))))))))))))

theorem ok_68 : UTblOkAt kissatModule kissatSigs 0 68 (.leaf uf_68) :=
  utbl_leaf_of_src (localIdx := 0) mem_of_Clause rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_tiers_init` (id 72, `Src.Tiers[0]`). -/
@[expose] def uf_72 : UFlat :=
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

theorem ok_72 : UTblOkAt kissatModule kissatSigs 0 72 (.leaf uf_72) :=
  utbl_leaf_of_src (localIdx := 0) mem_of_Tiers rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_tiers_ensure_init` (id 73, `Src.Tiers[1]`). -/
@[expose] def uf_73 : UFlat :=
  (.let2 (.sub .w64) (.var 0) (.imm 2304) (.group [(.ret [])] (.let2 (.mul .w64) (.imm 0) (.imm 8)
  (.let2 (.add .w64) (.var 1) (.var 0) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm
  5563713847938078769) (.jnz (.var 0) (.call 72 [(.var 5)] (.jump 0 [])) (.jump 0 []))))))))

theorem ok_73 : UTblOkAt kissatModule kissatSigs 0 73 (.leaf uf_73) :=
  utbl_leaf_of_src (localIdx := 1) mem_of_Tiers rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_add_ticks` (id 74, `Src.Tiers[2]`). -/
@[expose] def uf_74 : UFlat :=
  (.call 73 [(.var 1)] (.let2 (.sub .w64) (.var 1) (.imm 2304) (.let2 (.add .w64) (.var 2) (.imm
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

theorem ok_74 : UTblOkAt kissatModule kissatSigs 0 74 (.leaf uf_74) :=
  utbl_leaf_of_src (localIdx := 2) mem_of_Tiers rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_sync_tier_limits` (id 75, `Src.Tiers[3]`). -/
@[expose] def uf_75 : UFlat :=
  (.call 73 [(.var 0)] (.let2 (.sub .w64) (.var 0) (.imm 2304) (.let2 (.mul .w64) (.imm 8) (.imm
  8) (.let2 (.add .w64) (.var 1) (.var 0) (.load 8 (.var 0) (.let2 (.add .w64) (.imm 10) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 5) (.var 0) (.load 8 (.var 0)
  (.group [(.let2 (.add .w64) (.var 9) (.imm 696) (.store 8 (.var 6) (.var 0) (.let2 (.add .w64)
  (.var 10) (.imm 704) (.store 8 (.var 2) (.var 0) (.ret [])))))] (.let2 (.cmp .ult .w64) (.var 0)
  (.var 4) (.jnz (.var 0) (.jump 0 [(.var 5)]) (.jump 0 [(.var 1)])))))))))))))

theorem ok_75 : UTblOkAt kissatModule kissatSigs 0 75 (.leaf uf_75) :=
  utbl_leaf_of_src (localIdx := 3) mem_of_Tiers rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_compute_tier_limits_mode` (id 76, `Src.Tiers[4]`). -/
@[expose] def uf_76 : UFlat :=
  (.call 73 [(.var 1)] (.let2 (.sub .w64) (.var 1) (.imm 2304) (.group [(.group [(.group [(.let2
  (.cmp .ult .w64) (.var 0) (.imm 128) (.jnz (.var 0) (.let2 (.add .w64) (.var 3) (.var 1) (.let2
  (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 7) (.var 0) (.load 8 (.var 0) (.group
  [(.let2 (.add .w64) (.var 6) (.imm 1) (.jump 1 [(.var 1), (.var 0)]))] (.let2 (.sub .w64) (.imm
  18446744073709551615) (.var 0) (.let2 (.cmp .ule .w64) (.var 7) (.var 0) (.jnz (.var 0) (.let2
  (.add .w64) (.var 8) (.var 2) (.jump 0 [(.var 0)])) (.jump 0 [(.imm
  18446744073709551615)]))))))))) (.let2 (.add .w64) (.imm 14) (.var 4) (.let2 (.mul .w64) (.var
  0) (.imm 8) (.let2 (.add .w64) (.var 7) (.var 0) (.store 8 (.var 5) (.var 0) (.group [(.group
  [(.let2 (.add .w64) (.imm 8) (.var 11) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64)
  (.var 14) (.var 0) (.store 8 (.var 5) (.var 0) (.let2 (.add .w64) (.imm 10) (.var 14) (.let2
  (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 17) (.var 0) (.store 8 (.var 6) (.var 0)
  (.call 75 [(.var 20)] (.ret []))))))))))] (.let2 (.cmp .ult .w64) (.var 0) (.var 1) (.jnz (.var
  0) (.jump 0 [(.var 2)]) (.jump 0 [(.var 1)]))))] (.let2 (.cmp .ugt .w64) (.var 5) (.imm 0) (.jnz
  (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64) (.var 7) (.var 0) (.call 8 [(.var
  8)] (.call 5 [(.var 0), (.imm 4606281698874543309)] (.call 9 [(.var 0)] (.group [(.group [(.jump
  2 [(.var 7), (.var 1), (.var 0)])] (.jnz (.var 1) (.group [(.jump 1 [(.var 5), (.var 0)])] (.jnz
  (.var 0) (.jump 0 [(.var 3)]) (.jump 0 [(.var 4)]))) (.jump 0 [(.imm 2), (.imm 6)])))] (.group
  [(.let2 (.cmp .ult .w64) (.var 3) (.imm 128) (.jnz (.var 0) (.let2 (.add .w64) (.var 17) (.var
  4) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 21) (.var 0) (.load 8 (.var 0)
  (.group [(.group [(.group [(.let2 (.add .w64) (.var 11) (.imm 1) (.jump 3 [(.var 0), (.var 2),
  (.var 3), (.var 1)]))] (.jnz (.imm 0) (.jump 0 []) (.let2 (.cmp .uge .w64) (.var 2) (.var 12)
  (.jnz (.var 0) (.jump 4 [(.var 12), (.var 2), (.var 12), (.var 3), (.var 1), (.imm 1)]) (.jump 0
  [])))))] (.jnz (.var 6) (.jump 0 [(.var 8), (.var 6)]) (.let2 (.cmp .uge .w64) (.var 0) (.var
  13) (.jnz (.var 0) (.jump 0 [(.var 10), (.imm 1)]) (.jump 0 [(.var 9), (.var 7)])))))] (.let2
  (.sub .w64) (.imm 18446744073709551615) (.var 0) (.let2 (.cmp .ule .w64) (.var 7) (.var 0) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 8) (.var 2) (.jump 0 [(.var 0)])) (.jump 0 [(.imm
  18446744073709551615)]))))))))) (.jump 1 [(.var 4), (.var 3), (.imm 6), (.var 2), (.var 1),
  (.imm 0)])))] (.jump 0 [(.imm 0), (.imm 2), (.imm 0), (.imm 0)])))))))) (.jump 0 [(.var 5),
  (.imm 2), (.imm 6)]))))))))))] (.jump 0 [(.imm 0), (.imm 0)]))] (.let2 (.cmp .eq .w64) (.var 0)
  (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 32)]) (.jump 0 [(.imm 160)]))))] (.let2 (.cmp .ne .w64)
  (.var 1) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)]))))))

theorem ok_76 : UTblOkAt kissatModule kissatSigs 0 76 (.leaf uf_76) :=
  utbl_leaf_of_src (localIdx := 4) mem_of_Tiers rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_compute_and_set_tier_limits` (id 77, `Src.Tiers[5]`). -/
@[expose] def uf_77 : UFlat :=
  (.group [(.call 76 [(.var 1), (.var 0)] (.ret []))] (.let2 (.add .w64) (.var 0) (.imm 552)
  (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 1)])
  (.jump 0 [(.imm 0)]))))))

theorem ok_77 : UTblOkAt kissatModule kissatSigs 0 77 (.leaf uf_77) :=
  utbl_leaf_of_src (localIdx := 5) mem_of_Tiers rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_update_tier_limits` (id 78, `Src.Tiers[6]`). -/
@[expose] def uf_78 : UFlat :=
  (.call 73 [(.var 0)] (.let2 (.sub .w64) (.var 0) (.imm 2304) (.let2 (.mul .w64) (.imm 12) (.imm
  8) (.let2 (.add .w64) (.var 1) (.var 0) (.load 8 (.var 0) (.group [(.ret [])] (.let2 (.add .w64)
  (.var 4) (.imm 336) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.var 2) (.jnz (.var 0)
  (.call 77 [(.var 7)] (.let2 (.mul .w64) (.imm 13) (.imm 8) (.let2 (.add .w64) (.var 7) (.var 0)
  (.load 8 (.var 0) (.group [(.let2 (.mul .w64) (.imm 13) (.imm 8) (.let2 (.add .w64) (.var 11)
  (.var 0) (.store 8 (.var 2) (.var 0) (.let2 (.mul .w64) (.imm 12) (.imm 8) (.let2 (.add .w64)
  (.var 13) (.var 0) (.let2 (.add .w64) (.var 15) (.imm 336) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 0) (.var 6) (.store 8 (.var 0) (.var 3) (.jump 1 []))))))))))] (.let2 (.cmp .eq .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 2)]) (.group [(.jump 1 [(.var 0)])] (.let2
  (.cmp .ult .w64) (.var 1) (.imm 65536) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.shl .w64) (.var 3) (.var 0) (.jump 0 [(.var 0)]))) (.jump 0 [(.var 2)]))))))))))) (.jump 0
  [])))))))))))

theorem ok_78 : UTblOkAt kissatModule kissatSigs 0 78 (.leaf uf_78) :=
  utbl_leaf_of_src (localIdx := 6) mem_of_Tiers rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_delaying` (id 82, `Src.Tiers[10]`). -/
@[expose] def uf_82 : UFlat :=
  (.let2 (.cmp .uge .w64) (.var 0) (.imm 4) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 73 [(.var 2)]
  (.let2 (.sub .w64) (.var 2) (.imm 2304) (.let2 (.add .w64) (.imm 16) (.var 2) (.let2 (.mul .w64)
  (.var 0) (.imm 8) (.let2 (.add .w64) (.var 2) (.var 0) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.imm 16) (.var 7) (.let2 (.mul .w64) (.var
  0) (.imm 8) (.let2 (.add .w64) (.var 7) (.var 0) (.let2 (.sub .w64) (.var 4) (.imm 1) (.store 8
  (.var 0) (.var 1) (.ret [(.imm 1)])))))) (.ret [(.imm 0)])))))))))))

theorem ok_82 : UTblOkAt kissatModule kissatSigs 0 82 (.leaf uf_82) :=
  utbl_leaf_of_src (localIdx := 10) mem_of_Tiers rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_bump_delay` (id 83, `Src.Tiers[11]`). -/
@[expose] def uf_83 : UFlat :=
  (.let2 (.cmp .uge .w64) (.var 0) (.imm 4) (.jnz (.var 0) (.ret []) (.call 73 [(.var 2)] (.let2
  (.sub .w64) (.var 2) (.imm 2304) (.let2 (.add .w64) (.imm 20) (.var 2) (.let2 (.mul .w64) (.var
  0) (.imm 8) (.let2 (.add .w64) (.var 2) (.var 0) (.load 8 (.var 0) (.group [(.let2 (.add .w64)
  (.imm 20) (.var 7) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 7) (.var 0)
  (.store 8 (.var 3) (.var 0) (.let2 (.add .w64) (.imm 16) (.var 10) (.let2 (.mul .w64) (.var 0)
  (.imm 8) (.let2 (.add .w64) (.var 10) (.var 0) (.store 8 (.var 6) (.var 0) (.ret [])))))))))]
  (.let2 (.cmp .ult .w64) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let2 (.add .w64) (.var 1)
  (.imm 1) (.jump 0 [(.var 0)])) (.jump 0 [(.var 1)]))))))))))))

theorem ok_83 : UTblOkAt kissatModule kissatSigs 0 83 (.leaf uf_83) :=
  utbl_leaf_of_src (localIdx := 11) mem_of_Tiers rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_get_watermark` (id 85, `Src.Tiers[13]`). -/
@[expose] def uf_85 : UFlat :=
  (.let2 (.cmp .uge .w64) (.var 0) (.imm 8) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 73 [(.var 2)]
  (.let2 (.sub .w64) (.var 2) (.imm 2304) (.let2 (.add .w64) (.imm 24) (.var 2) (.let2 (.mul .w64)
  (.var 0) (.imm 8) (.let2 (.add .w64) (.var 2) (.var 0) (.load 8 (.var 0) (.ret [(.var
  0)])))))))))

theorem ok_85 : UTblOkAt kissatModule kissatSigs 0 85 (.leaf uf_85) :=
  utbl_leaf_of_src (localIdx := 13) mem_of_Tiers rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_set_watermark` (id 86, `Src.Tiers[14]`). -/
@[expose] def uf_86 : UFlat :=
  (.let2 (.cmp .uge .w64) (.var 1) (.imm 8) (.jnz (.var 0) (.ret []) (.call 73 [(.var 3)] (.let2
  (.sub .w64) (.var 3) (.imm 2304) (.let2 (.add .w64) (.imm 24) (.var 3) (.let2 (.mul .w64) (.var
  0) (.imm 8) (.let2 (.add .w64) (.var 2) (.var 0) (.store 8 (.var 5) (.var 0) (.ret [])))))))))

theorem ok_86 : UTblOkAt kissatModule kissatSigs 0 86 (.leaf uf_86) :=
  utbl_leaf_of_src (localIdx := 14) mem_of_Tiers rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_decision_rate_init` (id 87, `Src.Tiers[15]`). -/
@[expose] def uf_87 : UFlat :=
  (.call 73 [(.var 0)] (.let2 (.sub .w64) (.var 0) (.imm 2304) (.let2 (.mul .w64) (.imm 1) (.imm
  8) (.let2 (.add .w64) (.var 1) (.var 0) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 63)
  (.let2 (.lshr .w64) (.var 1) (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.ret []) (.let2 (.add .w64) (.var 7) (.imm 560) (.load 8 (.var 0) (.let2 .and (.var 0) (.imm
  127) (.let2 (.mul .w64) (.imm 1) (.imm 8) (.let2 (.add .w64) (.var 10) (.var 0) (.let1 (.sext
  .w32 .w64) (.imm 63) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let1 (.sext .w32 .w64) (.imm 56)
  (.let2 (.shl .w64) (.var 5) (.var 0) (.let2 .or (.var 2) (.var 0) (.store 8 (.var 0) (.var 5)
  (.let2 (.mul .w64) (.imm 2) (.imm 8) (.let2 (.add .w64) (.var 17) (.var 0) (.store 8 (.imm 0)
  (.var 0) (.let2 (.add .w64) (.imm 2) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add
  .w64) (.var 20) (.var 0) (.store 8 (.imm 0) (.var 0) (.let2 (.mul .w64) (.imm 4) (.imm 8) (.let2
  (.add .w64) (.var 22) (.var 0) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.imm 4) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 25) (.var 0) (.store 8 (.imm 0)
  (.var 0) (.let2 (.mul .w64) (.imm 6) (.imm 8) (.let2 (.add .w64) (.var 27) (.var 0) (.store 8
  (.imm 4607182418800017408) (.var 0) (.let2 (.add .w64) (.imm 6) (.imm 1) (.let2 (.mul .w64)
  (.var 0) (.imm 8) (.let2 (.add .w64) (.var 30) (.var 0) (.store 8 (.imm 4607182418800017408)
  (.var 0) (.ret []))))))))))))))))))))))))))))))))))))))))))

theorem ok_87 : UTblOkAt kissatModule kissatSigs 0 87 (.leaf uf_87) :=
  utbl_leaf_of_src (localIdx := 15) mem_of_Tiers rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_decision_rate_update` (id 88, `Src.Tiers[16]`). -/
@[expose] def uf_88 : UFlat :=
  (.call 87 [(.var 0)] (.let2 (.sub .w64) (.var 0) (.imm 2304) (.let2 (.mul .w64) (.imm 1) (.imm
  8) (.let2 (.add .w64) (.var 1) (.var 0) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 56)
  (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 .and (.var 3)
  (.var 0) (.let1 (.sext .w32 .w64) (.imm 56) (.let2 (.lshr .w64) (.var 5) (.var 0) (.let2 .and
  (.var 0) (.imm 127) (.let2 (.add .w64) (.var 11) (.imm 560) (.load 8 (.var 0) (.let2 .and (.var
  0) (.imm 127) (.group [(.let2 (.cmp .ne .w64) (.var 1) (.var 4) (.jnz (.var 0) (.let2 (.mul
  .w64) (.imm 1) (.imm 8) (.let2 (.add .w64) (.var 16) (.var 0) (.let1 (.sext .w32 .w64) (.imm 63)
  (.let2 (.shl .w64) (.imm 1) (.var 0) (.let1 (.sext .w32 .w64) (.imm 56) (.let2 (.shl .w64) (.var
  7) (.var 0) (.let2 .or (.var 2) (.var 0) (.let2 .or (.var 0) (.var 15) (.store 8 (.var 0) (.var
  6) (.let2 (.add .w64) (.imm 2) (.var 9) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64)
  (.var 25) (.var 0) (.store 8 (.var 19) (.var 0) (.ret [])))))))))))))) (.let2 (.add .w64) (.imm
  2) (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 17) (.var 0) (.load 8
  (.var 0) (.let2 (.add .w64) (.imm 2) (.var 5) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add
  .w64) (.var 21) (.var 0) (.store 8 (.var 15) (.var 0) (.group [(.call 8 [(.var 0)] (.let2 (.add
  .w64) (.imm 4) (.var 10) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 26) (.var
  0) (.load 8 (.var 0) (.let2 (.add .w64) (.imm 6) (.var 14) (.let2 (.mul .w64) (.var 0) (.imm 8)
  (.let2 (.add .w64) (.var 30) (.var 0) (.load 8 (.var 0) (.group [(.group [(.let2 (.add .w64)
  (.imm 4) (.var 20) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 36) (.var 0)
  (.store 8 (.var 4) (.var 0) (.let2 (.add .w64) (.imm 6) (.var 23) (.let2 (.mul .w64) (.var 0)
  (.imm 8) (.let2 (.add .w64) (.var 39) (.var 0) (.store 8 (.var 6) (.var 0) (.ret [])))))))))]
  (.let2 (.cmp .ne .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.call 5 [(.var 2), (.imm
  4607182328728024861)] (.group [(.jump 1 [(.var 0)])] (.let2 (.cmp .eq .w64) (.var 0) (.var 3)
  (.jnz (.var 0) (.jump 0 [(.imm 0)]) (.jump 0 [(.var 1)]))))) (.jump 0 [(.var 2)]))))] (.let2
  (.cmp .uge .w64) (.var 8) (.var 4) (.jnz (.var 0) (.call 4 [(.var 9), (.var 5)] (.call 5 [(.imm
  4532020583610935537), (.var 0)] (.call 3 [(.var 7), (.var 0)] (.jump 0 [(.var 0)])))) (.call 4
  [(.var 5), (.var 9)] (.call 5 [(.imm 4532020583610935537), (.var 0)] (.call 4 [(.var 7), (.var
  0)] (.jump 0 [(.var 0)]))))))))))))))))] (.let2 (.cmp .uge .w64) (.var 15) (.var 3) (.jnz (.var
  0) (.let2 (.sub .w64) (.var 16) (.var 4) (.jump 0 [(.var 0)])) (.jump 0 [(.imm
  0)]))))))))))))))] (.let2 (.add .w64) (.var 14) (.imm 552) (.load 8 (.var 0) (.let2 (.cmp .ne
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm
  0)])))))))))))))))))))))

theorem ok_88 : UTblOkAt kissatModule kissatSigs 0 88 (.leaf uf_88) :=
  utbl_leaf_of_src (localIdx := 16) mem_of_Tiers rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_move_to_front` (id 95, `Src.Bump[5]`). -/
@[expose] def uf_95 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 776) (.load 8 (.var 0) (.let1 .id (.var 2) (.let2 (.cmp .uge
  .w64) (.var 0) (.var 1) (.jnz (.var 0) (.ret []) (.let1 .id (.var 4) (.let2 (.add .w64) (.var 6)
  (.imm 616) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 2) (.var 0) (.jnz (.var 0) (.ret [])
  (.let2 (.add .w64) (.var 9) (.imm 368) (.load 8 (.var 0) (.let2 (.add .w64) (.var 11) (.imm 376)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 13) (.imm 384) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 15) (.imm 64) (.load 8 (.var 0) (.group [(.let1 .id (.var 16) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 8) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 20) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 10) (.var 0) (.load 4 (.var 0) (.let1 .id
  (.var 24) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 16) (.var 0) (.store 4
  (.imm 4294967295) (.var 0) (.let1 .id (.var 27) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 17) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.group [(.group [(.let2
  (.add .w64) (.var 31) (.imm 616) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0) (.let1 .id
  (.var 33) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 25) (.var 0) (.store 4
  (.var 3) (.var 0) (.let1 .id (.var 36) (.let2 (.add .w64) (.var 38) (.imm 616) (.store 8 (.var
  1) (.var 0) (.group [(.group [(.group [(.ret [])] (.let1 .id (.var 38) (.let1 (.sext .w32 .w64)
  (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 25) (.var 0) (.load 1
  (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32)
  (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.var 47) (.let2
  (.add .w64) (.var 49) (.imm 624) (.store 8 (.var 1) (.var 0) (.let1 .id (.var 49) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 37) (.var 0) (.load 4 (.var 0) (.let1 .id (.var
  0) (.let2 (.add .w64) (.var 55) (.imm 632) (.store 8 (.var 1) (.var 0) (.jump 0 [])))))))))))
  (.jump 0 []))))))))))))] (.let2 (.add .w64) (.var 39) (.imm 640) (.load 8 (.var 0) (.let2 (.cmp
  .uge .w64) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.call 94 [(.var 42)] (.jump 0 [])) (.let2
  (.add .w64) (.var 42) (.imm 640) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2
  (.add .w64) (.var 45) (.imm 640) (.store 8 (.var 1) (.var 0) (.let1 .id (.var 45) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 33) (.var 0) (.let2 (.add .w64) (.var 49) (.imm
  640) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 3) (.jump 0
  []))))))))))))))))))] (.let1 .id (.var 5) (.let2 (.cmp .uge .w64) (.var 0) (.var 37) (.jnz (.var
  0) (.let1 .id (.var 40) (.let2 (.add .w64) (.var 42) (.imm 608) (.store 8 (.var 1) (.var 0)
  (.jump 0 [])))) (.let1 .id (.var 7) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 30) (.var 0) (.store 4 (.var 43) (.var 0) (.jump 0 [])))))))))))))))))))] (.let1 .id (.var
  6) (.let2 (.cmp .uge .w64) (.var 0) (.var 29) (.jnz (.var 0) (.let1 .id (.var 12) (.let2 (.add
  .w64) (.var 34) (.imm 616) (.store 8 (.var 1) (.var 0) (.jump 0 [])))) (.let1 .id (.var 8)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0) (.store 4 (.var 15)
  (.var 0) (.jump 0 [])))))))))] (.let1 .id (.var 10) (.let2 (.cmp .uge .w64) (.var 0) (.var 29)
  (.jnz (.var 0) (.let1 .id (.var 8) (.let2 (.add .w64) (.var 34) (.imm 608) (.store 8 (.var 1)
  (.var 0) (.jump 0 [])))) (.let1 .id (.var 12) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 22) (.var 0) (.store 4 (.var 11) (.var 0) (.jump 0 [])))))))))))))))))))))))))]
  (.let1 .id (.var 16) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0)
  (.let2 (.add .w64) (.var 3) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1
  (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .ne .w32) (.var 1) (.var
  0) (.jnz (.var 0) (.let1 .id (.var 25) (.let2 (.add .w64) (.var 27) (.imm 624) (.load 8 (.var 0)
  (.let2 (.cmp .eq .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let1 .id (.var 29) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [])]
  (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 32) (.jnz (.var 0) (.let1 .id (.var
  2) (.let2 (.add .w64) (.var 37) (.imm 624) (.store 8 (.var 1) (.var 0) (.let1 .id (.var 4)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 25) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let2 (.add .w64) (.var 43) (.imm 632) (.store 8 (.var 1) (.var 0) (.jump 0
  []))))))))))) (.let1 .id (.var 35) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  25) (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [])] (.let1 .id (.var 0) (.let2 (.cmp .ult
  .w64) (.var 0) (.var 38) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 43) (.imm
  624) (.store 8 (.var 1) (.var 0) (.let1 .id (.var 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 31) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var
  49) (.imm 632) (.store 8 (.var 1) (.var 0) (.jump 0 []))))))))))) (.jump 0 [])))))))))))))))))
  (.jump 0 [])))))) (.jump 0 []))))))))))))))))))))))))))))))

theorem ok_95 : UTblOkAt kissatModule kissatSigs 0 95 (.leaf uf_95) :=
  utbl_leaf_of_src (localIdx := 5) mem_of_Bump rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_sort_bump_queue` (id 97, `Src.Bump[7]`). -/
@[expose] def uf_97 : UFlat :=
  (.let2 (.cmp .ule .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 2)
  (.imm 776) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 3) (.var 0) (.jnz (.var 0) (.ret [])
  (.let2 (.add .w64) (.var 5) (.imm 384) (.load 8 (.var 0) (.let2 (.add .w64) (.var 7) (.imm 848)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 9) (.imm 816) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 11) (.imm 408) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 12) (.imm 64) (.jnz (.var
  0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 14) (.jnz (.var 0) (.let2 (.mul .w64) (.var
  1) (.imm 4) (.let2 (.add .w64) (.var 8) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.mul .w64)
  (.var 5) (.imm 8) (.let2 (.add .w64) (.var 10) (.var 0) (.let1 .id (.var 2) (.let1 (.sext .w32
  .w64) (.imm 32) (.let2 (.shl .w64) (.var 1) (.var 0) (.let1 .id (.var 6) (.let2 .or (.var 1)
  (.var 0) (.store 8 (.var 0) (.var 5) (.let2 (.add .w64) (.var 12) (.imm 1) (.jump 1 [(.var
  0)]))))))))))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 16) (.jnz (.var 0)
  (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 16) (.var 0)
  (.load 4 (.var 0) (.jump 0 [(.var 0)]))))) (.jump 0 [(.imm 0)])))))))) (.group [(.let2 (.cmp
  .ult .w64) (.var 0) (.var 16) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 8) (.let2 (.add
  .w64) (.var 8) (.var 0) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.lshr .w64)
  (.var 1) (.var 0) (.group [(.group [(.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64)
  (.var 14) (.var 0) (.store 8 (.var 5) (.var 0) (.let2 (.add .w64) (.var 9) (.imm 1) (.jump 2
  [(.var 0)])))))] (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.sub .w64)
  (.var 1) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 16) (.var 0)
  (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.lshr .w64) (.var 1) (.var 0)
  (.let2 (.cmp .ugt .w64) (.var 0) (.var 8) (.jnz (.var 0) (.let2 (.mul .w64) (.var 8) (.imm 8)
  (.let2 (.add .w64) (.var 22) (.var 0) (.let2 (.sub .w64) (.var 10) (.imm 1) (.let2 (.mul .w64)
  (.var 0) (.imm 8) (.let2 (.add .w64) (.var 25) (.var 0) (.load 8 (.var 0) (.store 8 (.var 0)
  (.var 4) (.let2 (.sub .w64) (.var 14) (.imm 1) (.jump 1 [(.var 0)]))))))))) (.jump 0 [])))))))))
  (.jump 0 []))))] (.jump 0 [(.var 6)]))))))) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 18)
  (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0) (.let2
  (.mul .w64) (.var 3) (.imm 8) (.let2 (.add .w64) (.var 12) (.var 0) (.load 8 (.var 0) (.let1
  (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 4) (.let2 (.add .w64) (.var 7) (.imm 1) (.jump 0
  [(.var 0)]))))))))) (.ret [])))] (.jump 0 [(.imm 0)]))))] (.jump 0 [(.imm 1)]))))] (.jump 0
  [(.imm 0)])) (.let2 (.add .w64) (.var 14) (.imm 928) (.load 8 (.var 0) (.let2 (.cmp .uge .w64)
  (.var 0) (.imm 512) (.jnz (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 18) (.jnz
  (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0) (.load 4
  (.var 0) (.group [(.let1 .id (.var 0) (.let2 .or (.var 7) (.var 0) (.let2 (.mul .w64) (.var 7)
  (.imm 8) (.let2 (.add .w64) (.var 16) (.var 0) (.let1 .id (.var 4) (.let1 (.sext .w32 .w64)
  (.imm 32) (.let2 (.shl .w64) (.var 1) (.var 0) (.let1 .id (.var 8) (.let2 .or (.var 1) (.var 0)
  (.store 8 (.var 0) (.var 5) (.let2 (.add .w64) (.var 14) (.imm 1) (.jump 1 [(.var 8), (.var
  0)]))))))))))))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 20) (.jnz (.var 0)
  (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0)
  (.load 4 (.var 0) (.jump 0 [(.var 0)]))))) (.jump 0 [(.imm 0)])))))))) (.let2 (.add .w64) (.var
  20) (.imm 920) (.load 8 (.var 0) (.group [(.group [(.group [(.let2 (.cmp .ult .w64) (.var 0)
  (.var 26) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 20) (.var
  0) (.let2 (.mul .w64) (.var 3) (.imm 8) (.let2 (.add .w64) (.var 7) (.var 0) (.load 8 (.var 0)
  (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 4) (.let2 (.add .w64) (.var 7) (.imm 1)
  (.jump 0 [(.var 0)]))))))))) (.ret [])))] (.jump 0 [(.imm 0)]))] (.let2 (.cmp .ult .w64) (.var
  0) (.imm 64) (.jnz (.var 0) (.let2 (.sub .w64) (.var 1) (.imm 32) (.let2 (.lshr .w64) (.var 10)
  (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.let2 (.cmp .ult
  .w64) (.var 0) (.imm 256) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64)
  (.var 11) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0
  [(.var 0)]))))) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 32) (.jnz (.var 0) (.let2 (.mul
  .w64) (.var 1) (.imm 8) (.let2 (.add .w64) (.var 11) (.var 0) (.load 8 (.var 0) (.let2 (.lshr
  .w64) (.var 0) (.var 11) (.let2 .and (.var 0) (.imm 255) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 18) (.var 0) (.let2 (.mul .w64) (.var 2) (.imm 4) (.let2 (.add .w64)
  (.var 20) (.var 0) (.load 4 (.var 0) (.let2 (.add .w32) (.var 0) (.imm 1) (.store 4 (.var 0)
  (.var 4) (.let2 (.add .w64) (.var 12) (.imm 1) (.jump 0 [(.var 0)])))))))))))))) (.let1 (.sext
  .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 12) (.var 0)
  (.load 8 (.var 0) (.let2 (.lshr .w64) (.var 0) (.var 12) (.let2 .and (.var 0) (.imm 255) (.group
  [(.let2 (.add .w64) (.var 18) (.imm 8) (.jump 4 [(.var 4), (.var 3), (.var 2), (.var 0)]))]
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.var 43) (.jnz (.var 0) (.group [(.let2
  (.cmp .ult .w64) (.var 1) (.imm 256) (.jnz (.var 0) (.let2 (.mul .w64) (.var 2) (.imm 4) (.let2
  (.add .w64) (.var 27) (.var 0) (.load 4 (.var 0) (.let2 (.mul .w64) (.var 5) (.imm 4) (.let2
  (.add .w64) (.var 30) (.var 0) (.store 4 (.var 6) (.var 0) (.let2 (.add .w32) (.var 6) (.var 2)
  (.let2 (.add .w64) (.var 8) (.imm 1) (.jump 0 [(.var 0), (.var 1)]))))))))) (.group [(.let2
  (.cmp .ult .w64) (.var 0) (.var 48) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 8) (.let2
  (.add .w64) (.var 27) (.var 0) (.load 8 (.var 0) (.let2 (.lshr .w64) (.var 0) (.var 27) (.let2
  .and (.var 0) (.imm 255) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 34) (.var
  0) (.load 4 (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 37) (.var 0)
  (.let2 (.add .w32) (.var 2) (.imm 1) (.store 4 (.var 0) (.var 1) (.let1 .id (.var 3) (.let2
  (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 38) (.var 0) (.store 8 (.var 11) (.var 0)
  (.let2 (.add .w64) (.var 15) (.imm 1) (.jump 0 [(.var 0)])))))))))))))))))) (.jump 2 [(.var 1),
  (.var 25), (.var 26), (.var 4)])))] (.jump 0 [(.imm 0)]))))] (.jump 0 [(.imm 0), (.imm 0)]))
  (.jump 0 [(.var 12), (.var 21), (.var 20), (.var 14)]))))))))))))))))] (.jump 0 [(.imm 0)]))))]
  (.jump 0 [(.imm 0)])) (.jump 0 []))))) (.jump 0 []))))] (.jump 0 [(.var 3), (.var 11), (.var 9),
  (.imm 32)]))))))] (.jump 0 [(.imm 0), (.imm 0)])) (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.lshr .w64) (.var 17) (.var 0) (.group [(.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var
  0) (.let2 (.sub .w64) (.var 1) (.imm 1) (.call 96 [(.var 15), (.var 13), (.var 18), (.var 0),
  (.var 21)] (.jump 0 [(.var 0)]))) (.let2 (.sub .w64) (.var 20) (.imm 1) (.group [(.let2 (.cmp
  .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0) (.load 4 (.var 0) (.let1 (.sext .w32
  .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0) (.let2
  (.mul .w64) (.var 8) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.load 4 (.var 0) (.store 4
  (.var 0) (.var 3) (.let2 (.mul .w64) (.var 11) (.imm 4) (.let2 (.add .w64) (.var 26) (.var 0)
  (.store 4 (.var 8) (.var 0) (.call 96 [(.var 29), (.var 27), (.var 32), (.imm 0), (.var 13)]
  (.let2 (.sub .w64) (.var 13) (.imm 1) (.jump 0 [(.var 0)]))))))))))))))))) (.ret [])))] (.jump 0
  [(.var 0)])))))] (.jump 0 [(.var 0)]))))))))))))))))))))))))

theorem ok_97 : UTblOkAt kissatModule kissatSigs 0 97 (.leaf uf_97) :=
  utbl_leaf_of_src (localIdx := 7) mem_of_Bump rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_bump_analyzed` (id 98, `Src.Bump[8]`). -/
@[expose] def uf_98 : UFlat :=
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
  (.imm 0) (.jnz (.var 0) (.call 95 [(.var 40), (.var 8)] (.jump 0 [])) (.jump 0 [])))))))) (.jump
  0 [])))))))) (.jump 2 [])))] (.jump 0 [(.imm 0)]))] (.let2 (.cmp .ule .w64) (.var 3) (.var 7)
  (.jnz (.var 0) (.call 97 [(.var 28), (.var 4)] (.jump 0 [])) (.jump 0 [])))) (.group [(.let2
  (.cmp .ult .w64) (.var 0) (.var 4) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2
  (.add .w64) (.var 24) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.add .w64) (.var 4) (.imm 1)
  (.jump 1 [(.var 0)]))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 13) (.jnz
  (.var 0) (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20)
  (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm
  0) (.jnz (.var 0) (.call 92 [(.var 40), (.var 8)] (.jump 0 [])) (.jump 0 [])))))))) (.jump 0
  [])))))))) (.call 93 [(.var 29)] (.jump 1 []))))] (.jump 0 [(.imm 0)])))))))))] (.jnz (.var 21)
  (.call 82 [(.var 22), (.imm 0)] (.jnz (.var 0) (.jump 0 []) (.call 89 [(.var 23)] (.jnz (.var 0)
  (.let2 (.mul .w64) (.var 2) (.imm 10) (.let2 (.add .w64) (.var 25) (.imm 192) (.load 8 (.var 0)
  (.group [(.group [(.group [(.group [(.jump 4 [])] (.let2 (.add .w64) (.var 29) (.imm 272) (.load
  8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.var 6) (.jnz (.var 0) (.group [(.let2 (.add .w64)
  (.var 32) (.imm 272) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.var 12) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 35) (.imm 272) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1)
  (.let2 (.add .w64) (.var 38) (.imm 272) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 39)
  (.imm 272) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 36)
  (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [])] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64)
  (.var 0) (.var 25) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 29) (.var 0)
  (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.jump 0 []))))) (.jump 0
  []))))))))))))))) (.call 83 [(.var 35), (.imm 0)] (.jump 1 []))))))] (.jump 0 [])) (.call 84
  [(.var 32), (.imm 0)] (.jump 0 [])))))))] (.let2 (.cmp .ult .w64) (.var 0) (.var 1) (.jnz (.var
  0) (.let2 (.add .w64) (.var 30) (.imm 272) (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 0)
  (.var 7) (.jnz (.var 0) (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 22) (.var
  0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.group [(.group [(.let2 (.add .w64)
  (.var 9) (.imm 1) (.jump 3 [(.var 0)]))] (.group [(.group [(.jump 2 [])] (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.add .w64) (.var 0) (.imm
  3) (.let2 (.add .w64) (.var 41) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 2)
  (.var 0) (.jnz (.var 0) (.let1 .id (.var 6) (.let2 (.add .w64) (.var 0) (.imm 2) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 33) (.var 0) (.load 4 (.var 0) (.group [(.jump
  1 [])] (.let2 (.cmp .uge .w32) (.var 0) (.imm 3) (.jnz (.var 0) (.let1 .id (.var 12) (.let2
  (.add .w64) (.var 0) (.imm 3) (.let1 .id (.var 3) (.let2 (.add .w64) (.var 1) (.var 0) (.let2
  (.add .w64) (.var 54) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 2) (.var 0)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 57) (.imm 600) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 0) (.imm 1) (.let2 (.add .w64) (.var 60) (.imm 600) (.store 8 (.var 1) (.var 0) (.group
  [(.let2 (.cmp .ult .w32) (.var 0) (.var 13) (.jnz (.var 0) (.let2 (.add .w64) (.var 63) (.imm
  272) (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 0) (.var 40) (.jnz (.var 0) (.let1 .id
  (.var 28) (.let2 (.add .w64) (.var 0) (.imm 3) (.let1 .id (.var 6) (.let2 (.add .w64) (.var 1)
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 57) (.var 0) (.load 4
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

theorem ok_98 : UTblOkAt kissatModule kissatSigs 0 98 (.leaf uf_98) :=
  utbl_leaf_of_src (localIdx := 8) mem_of_Bump rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_zero_tables_part1` (id 99, `Src.Internal[0]`). -/
@[expose] def uf_99 : UFlat :=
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

theorem ok_99 : UTblOkAt kissatModule kissatSigs 0 99 (.leaf uf_99) :=
  utbl_leaf_of_src (localIdx := 0) mem_of_Internal rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_zero_tables_part2` (id 100, `Src.Internal[1]`). -/
@[expose] def uf_100 : UFlat :=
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

theorem ok_100 : UTblOkAt kissatModule kissatSigs 0 100 (.leaf uf_100) :=
  utbl_leaf_of_src (localIdx := 1) mem_of_Internal rfl rfl (by t_kernel_rfl)

end

end LeanQbe.T.Examples.Kissat.NvCdcl
