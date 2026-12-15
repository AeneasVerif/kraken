/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.NvCdcl.Sigs
import LeanQbe.T.FlatLemmas

/-!
# Kissat `UTbl` Leaf Certification Partition 1 (`NvCdcl.UTblLeaf1`)

Certifies 37 pre-compiled `UFlat` leaves via `utbl_leaf_of_src` + `t_kernel_rfl`
(`0` `Kissat.Proof.*` imports, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full

public section

/-- `UFlat` for `f64u_msb64` (id 0, `Src.Float64[0]`). -/
@[expose] noncomputable def uf_0 : UFlat :=
  (.group [(.group [(.group [(.group [(.group [(.group [(.ret [(.var 0)])] (.let2 (.cmp .uge .w64)
  (.var 1) (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 1) (.imm 1) (.jump 0 [(.var 0)]))
  (.jump 0 [(.var 1)]))))] (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.shl .w64) (.imm 1) (.var 0)
  (.let2 (.cmp .uge .w64) (.var 3) (.var 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 2) (.let2
  (.lshr .w64) (.var 5) (.var 0) (.let2 (.add .w64) (.var 5) (.imm 2) (.jump 0 [(.var 1), (.var
  0)])))) (.jump 0 [(.var 4), (.var 3)]))))))] (.let1 (.sext .w32 .w64) (.imm 4) (.let2 (.shl .w64)
  (.imm 1) (.var 0) (.let2 (.cmp .uge .w64) (.var 3) (.var 0) (.jnz (.var 0) (.let1 (.sext .w32
  .w64) (.imm 4) (.let2 (.lshr .w64) (.var 5) (.var 0) (.let2 (.add .w64) (.var 5) (.imm 4) (.jump
  0 [(.var 1), (.var 0)])))) (.jump 0 [(.var 4), (.var 3)]))))))] (.let1 (.sext .w32 .w64) (.imm 8)
  (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.cmp .uge .w64) (.var 3) (.var 0) (.jnz (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 8) (.let2 (.lshr .w64) (.var 5) (.var 0) (.let2 (.add .w64) (.var
  5) (.imm 8) (.jump 0 [(.var 1), (.var 0)])))) (.jump 0 [(.var 4), (.var 3)]))))))] (.let1 (.sext
  .w32 .w64) (.imm 16) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.cmp .uge .w64) (.var 3) (.var
  0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 16) (.let2 (.lshr .w64) (.var 5) (.var 0) (.let2
  (.add .w64) (.var 5) (.imm 16) (.jump 0 [(.var 1), (.var 0)])))) (.jump 0 [(.var 4), (.var
  3)]))))))] (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.cmp
  .uge .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.lshr
  .w64) (.var 4) (.var 0) (.let2 (.add .w64) (.imm 0) (.imm 32) (.jump 0 [(.var 1), (.var 0)]))))
  (.jump 0 [(.var 3), (.imm 0)]))))))

theorem ok_0 : UTblOkAt kissatModule kissatSigs 0 0 (.leaf uf_0) :=
  utbl_leaf_of_src (localIdx := 0) mem_of_Float64 rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `f64u_round_pack` (id 1, `Src.Float64[1]`). -/
@[expose] noncomputable def uf_1 : UFlat :=
  (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.group [(.group
  [(.let2 (.cmp .uge .w64) (.var 1) (.imm 2047) (.jnz (.var 0) (.ret [(.imm 9218868437227405312)])
  (.let2 .and (.var 1) (.imm 7) (.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.lshr .w64) (.var 3)
  (.var 0) (.group [(.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.var 2) (.var 0) (.let1
  (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.sub .w64) (.var 0)
  (.imm 1) (.let2 .and (.var 5) (.var 0) (.let2 .or (.var 4) (.var 0) (.ret [(.var 0)]))))))))]
  (.group [(.let2 (.add .w64) (.var 0) (.imm 1) (.group [(.jump 2 [(.var 1), (.var 0)])] (.let1
  (.sext .w32 .w64) (.imm 53) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.cmp .uge .w64) (.var 2)
  (.var 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64) (.var 4) (.var 0)
  (.let2 (.add .w64) (.var 11) (.imm 1) (.let2 (.cmp .uge .w64) (.var 0) (.imm 2047) (.jnz (.var 0)
  (.ret [(.imm 9218868437227405312)]) (.jump 0 [(.var 1), (.var 2)])))))) (.jump 0 [(.var 9), (.var
  3)])))))))] (.let2 (.cmp .ugt .w64) (.var 2) (.imm 4) (.jnz (.var 0) (.jump 0 []) (.let2 (.cmp
  .eq .w64) (.var 3) (.imm 4) (.jnz (.var 0) (.let2 .and (.var 2) (.imm 1) (.let2 (.cmp .ne .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.jump 1 [(.var 9), (.var 4)])))) (.jump 1 [(.var
  7), (.var 2)]))))))))))))] (.let2 (.cmp .eq .w64) (.var 1) (.imm 1) (.jnz (.var 0) (.let1 (.sext
  .w32 .w64) (.imm 55) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.cmp .ult .w64) (.var 3) (.var
  0) (.jnz (.var 0) (.let2 .and (.var 4) (.imm 7) (.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.lshr
  .w64) (.var 6) (.var 0) (.group [(.ret [(.var 0)])] (.group [(.let2 (.add .w64) (.var 0) (.imm 1)
  (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.cmp .eq .w64)
  (.var 2) (.var 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.imm 1)
  (.var 0) (.ret [(.var 0)]))) (.jump 1 [(.var 3)]))))))] (.let2 (.cmp .ugt .w64) (.var 2) (.imm 4)
  (.jnz (.var 0) (.jump 0 []) (.let2 (.cmp .eq .w64) (.var 3) (.imm 4) (.jnz (.var 0) (.let2 .and
  (.var 2) (.imm 1) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.jump 1
  [(.var 4)])))) (.jump 1 [(.var 2)])))))))))) (.jump 0 []))))) (.jump 0 []))))] (.let1 (.sext .w32
  .w64) (.imm 56) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.cmp .uge .w64) (.var 3) (.var 0)
  (.jnz (.var 0) (.call 0 [(.var 4)] (.let2 (.sub .w64) (.var 0) (.imm 55) (.let2 (.shl .w64) (.imm
  1) (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 .and (.var 8) (.var 0) (.let2 (.lshr
  .w64) (.var 9) (.var 3) (.group [(.let2 .or (.var 1) (.var 0) (.let2 (.add .w64) (.var 13) (.var
  6) (.jump 1 [(.var 0), (.var 1)])))] (.let2 (.cmp .ne .w64) (.var 1) (.imm 0) (.jnz (.var 0)
  (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)])))))))))) (.group [(.jump 1 [(.var 1), (.var 0)])]
  (.let1 (.sext .w32 .w64) (.imm 55) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.cmp .ult .w64)
  (.var 6) (.var 0) (.jnz (.var 0) (.let2 (.cmp .ugt .w64) (.var 8) (.imm 1) (.jnz (.var 0) (.call
  0 [(.var 8)] (.let2 (.sub .w64) (.imm 55) (.var 0) (.group [(.let2 (.shl .w64) (.var 11) (.var 0)
  (.let2 (.sub .w64) (.var 13) (.var 1) (.jump 1 [(.var 0), (.var 1)])))] (.let2 (.sub .w64) (.var
  11) (.imm 1) (.let2 (.cmp .ult .w64) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 [(.var 2)]) (.let2
  (.sub .w64) (.var 13) (.imm 1) (.jump 0 [(.var 0)])))))))) (.jump 0 [(.var 9), (.var 8)])))
  (.jump 0 [(.var 8), (.var 7)])))))))))))))

theorem ok_1 : UTblOkAt kissatModule kissatSigs 0 1 (.leaf uf_1) :=
  utbl_leaf_of_src (localIdx := 1) mem_of_Float64 rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `f64u_add_slow` (id 2, `Src.Float64[2]`). -/
@[expose] noncomputable def uf_2 : UFlat :=
  (.let2 (.cmp .eq .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.ret [(.var 1)]) (.let2 (.cmp .eq .w64)
  (.var 1) (.imm 0) (.jnz (.var 0) (.ret [(.var 3)]) (.group [(.let1 (.sext .w32 .w64) (.imm 52)
  (.let2 (.lshr .w64) (.var 2) (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.imm 2047) (.jnz (.var 0)
  (.ret [(.var 4)]) (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2
  (.sub .w64) (.var 0) (.imm 1) (.group [(.let2 .and (.var 7) (.var 1) (.let1 (.sext .w32 .w64)
  (.imm 3) (.let2 (.shl .w64) (.var 1) (.var 0) (.group [(.let2 (.sub .w64) (.var 0) (.imm 1)
  (.let2 (.cmp .ugt .w64) (.var 0) (.imm 56) (.jnz (.var 0) (.ret [(.var 14)]) (.group [(.let2
  (.add .w64) (.var 7) (.var 0) (.let2 (.cmp .eq .w64) (.var 13) (.imm 0) (.jnz (.var 0) (.let1
  (.sext .w32 .w64) (.imm 55) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.cmp .uge .w64) (.var 3)
  (.var 0) (.jnz (.var 0) (.call 1 [(.imm 1), (.var 4)] (.ret [(.var 0)])) (.let1 (.sext .w32 .w64)
  (.imm 3) (.let2 (.lshr .w64) (.var 5) (.var 0) (.ret [(.var 0)]))))))) (.call 1 [(.var 5), (.var
  1)] (.ret [(.var 0)])))))] (.let2 (.cmp .ugt .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.let2 (.shl
  .w64) (.imm 1) (.var 2) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 .and (.var 6) (.var 0) (.let2
  (.lshr .w64) (.var 7) (.var 5) (.group [(.let2 .or (.var 1) (.var 0) (.jump 1 [(.var 0)]))]
  (.let2 (.cmp .ne .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm
  0)])))))))) (.jump 0 [(.var 4)])))))))] (.let2 (.cmp .eq .w64) (.var 8) (.imm 0) (.jnz (.var 0)
  (.jump 0 [(.imm 1)]) (.jump 0 [(.var 9)])))))))] (.let2 (.cmp .eq .w64) (.var 4) (.imm 0) (.jnz
  (.var 0) (.let2 .and (.var 8) (.var 1) (.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.shl .w64) (.var
  1) (.var 0) (.jump 0 [(.var 0)])))) (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.imm
  1) (.var 0) (.let2 .and (.var 10) (.var 3) (.let2 .or (.var 1) (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 3) (.let2 (.shl .w64) (.var 1) (.var 0) (.jump 0 [(.var 0)])))))))))))))))))] (.let2 (.cmp
  .ult .w64) (.var 3) (.var 2) (.jnz (.var 0) (.jump 0 [(.var 3), (.var 4)]) (.jump 0 [(.var 4),
  (.var 3)]))))))))

theorem ok_2 : UTblOkAt kissatModule kissatSigs 0 2 (.leaf uf_2) :=
  utbl_leaf_of_src (localIdx := 2) mem_of_Float64 rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `f64u_add` (id 3, `Src.Float64[3]`). -/
@[expose] noncomputable def uf_3 : UFlat :=
  (.group [(.group [(.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.lshr .w64) (.var 2) (.var 0) (.let1
  (.sext .w32 .w64) (.imm 52) (.let2 (.lshr .w64) (.var 3) (.var 0) (.group [(.call 2 [(.var 5),
  (.var 4)] (.ret [(.var 0)]))] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0
  []) (.let2 (.cmp .uge .w64) (.var 3) (.imm 2047) (.jnz (.var 0) (.jump 0 []) (.let2 (.sub .w64)
  (.var 4) (.var 2) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 56) (.jnz (.var 0) (.ret [(.var 9)])
  (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.sub .w64) (.var
  0) (.imm 1) (.let1 (.sext .w32 .w64) (.imm 56) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 .and
  (.var 14) (.var 2) (.let2 .or (.var 4) (.var 0) (.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.shl
  .w64) (.var 1) (.var 0) (.let2 .and (.var 17) (.var 6) (.let2 .or (.var 8) (.var 0) (.let1 (.sext
  .w32 .w64) (.imm 3) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.shl .w64) (.imm 1) (.var 14)
  (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 .and (.var 2) (.var 0) (.let2 (.lshr .w64) (.var 3)
  (.var 17) (.group [(.let2 .or (.var 1) (.var 0) (.let2 (.add .w64) (.var 10) (.var 0) (.group
  [(.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.lshr .w64) (.var 2) (.var 0) (.group [(.let2 (.add
  .w64) (.var 1) (.var 0) (.group [(.let2 (.lshr .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var
  6) (.var 1) (.let2 (.cmp .uge .w64) (.var 0) (.imm 2047) (.jnz (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 52) (.let2 (.shl .w64) (.imm 2047) (.var 0) (.ret [(.var 0)]))) (.let1 (.sext .w32 .w64)
  (.imm 52) (.let2 (.shl .w64) (.var 2) (.var 0) (.let2 .and (.var 4) (.var 29) (.let2 .or (.var 1)
  (.var 0) (.ret [(.var 0)])))))))))] (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var
  25) (.var 0) (.let2 (.cmp .uge .w64) (.var 2) (.var 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump
  0 [(.imm 0)])))))))] (.let2 .and (.var 3) (.imm 7) (.let2 .and (.var 1) (.imm 1) (.let2 (.add
  .w64) (.var 1) (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 4) (.jnz (.var 0) (.jump 0 [(.imm
  1)]) (.jump 0 [(.imm 0)])))))))))] (.let2 (.cmp .uge .w64) (.var 0) (.var 15) (.jnz (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64) (.var 2) (.var 0) (.let2 .and (.var 3)
  (.imm 1) (.let2 .or (.var 1) (.var 0) (.let2 (.add .w64) (.var 31) (.imm 1) (.jump 0 [(.var 1),
  (.var 0)])))))) (.jump 0 [(.var 1), (.var 27)]))))))] (.let2 (.cmp .ne .w64) (.var 1) (.imm 0)
  (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)])))))))))))))))))))))))))))))))))] (.let2
  (.cmp .uge .w64) (.var 2) (.var 1) (.jnz (.var 0) (.jump 0 [(.var 2)]) (.jump 0 [(.var 3)]))))]
  (.let2 (.cmp .uge .w64) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 [(.var 2)]) (.jump 0 [(.var
  1)]))))

theorem ok_3 : UTblOkAt kissatModule kissatSigs 0 3 (.leaf uf_3) :=
  utbl_leaf_of_src (localIdx := 3) mem_of_Float64 rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `f64u_sub` (id 4, `Src.Float64[4]`). -/
@[expose] noncomputable def uf_4 : UFlat :=
  (.let2 (.cmp .ule .w64) (.var 1) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .eq .w64)
  (.var 1) (.imm 0) (.jnz (.var 0) (.ret [(.var 3)]) (.let1 (.sext .w32 .w64) (.imm 52) (.let2
  (.lshr .w64) (.var 4) (.var 0) (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.lshr .w64) (.var 5)
  (.var 0) (.let2 (.cmp .uge .w64) (.var 2) (.imm 2047) (.jnz (.var 0) (.ret [(.var 8)]) (.group
  [(.group [(.group [(.group [(.let2 (.sub .w64) (.var 1) (.var 0) (.let2 (.cmp .ugt .w64) (.var 0)
  (.imm 57) (.jnz (.var 0) (.ret [(.var 14)]) (.group [(.let2 (.sub .w64) (.var 6) (.var 0) (.let2
  (.cmp .eq .w64) (.var 11) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.lshr
  .w64) (.var 2) (.var 0) (.ret [(.var 0)]))) (.let1 (.sext .w32 .w64) (.imm 55) (.let2 (.shl .w64)
  (.imm 1) (.var 0) (.let2 (.cmp .uge .w64) (.var 3) (.var 0) (.jnz (.var 0) (.let1 (.sext .w32
  .w64) (.imm 3) (.let2 (.lshr .w64) (.var 5) (.var 0) (.group [(.let2 (.add .w64) (.var 1) (.var
  0) (.group [(.let2 (.lshr .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 15) (.var 1) (.let2
  (.cmp .uge .w64) (.var 0) (.imm 2047) (.jnz (.var 0) (.ret [(.imm 9218868437227405312)]) (.let1
  (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.var 2) (.var 0) (.let1 (.sext .w32 .w64) (.imm
  52) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 .and (.var
  7) (.var 0) (.let2 .or (.var 4) (.var 0) (.ret [(.var 0)]))))))))))))] (.let1 (.sext .w32 .w64)
  (.imm 53) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.cmp .uge .w64) (.var 2) (.var 0) (.jnz
  (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)])))))))] (.let2 .and (.var 6) (.imm 7) (.let2
  .and (.var 1) (.imm 1) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.cmp .ugt .w64) (.var 0)
  (.imm 4) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)]))))))))) (.call 1 [(.var 9),
  (.var 4)] (.ret [(.var 0)])))))))))] (.let2 (.cmp .ugt .w64) (.var 1) (.imm 0) (.jnz (.var 0)
  (.let2 (.shl .w64) (.imm 1) (.var 2) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 .and (.var 7)
  (.var 0) (.let2 (.lshr .w64) (.var 8) (.var 5) (.group [(.let2 .or (.var 1) (.var 0) (.jump 1
  [(.var 0)]))] (.let2 (.cmp .ne .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump
  0 [(.imm 0)])))))))) (.jump 0 [(.var 5)])))))))] (.let2 (.cmp .eq .w64) (.var 4) (.imm 0) (.jnz
  (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.var 5)]))))] (.let2 (.cmp .eq .w64) (.var 5) (.imm 0)
  (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.var 6)]))))] (.let2 (.cmp .eq .w64) (.var 2)
  (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0)
  (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 .and (.var 12) (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 3) (.let2 (.shl .w64) (.var 1) (.var 0) (.jump 0 [(.var 0)]))))))) (.let1 (.sext .w32 .w64)
  (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl
  .w64) (.imm 1) (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 .and (.var 14) (.var 0)
  (.let2 .or (.var 4) (.var 0) (.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.shl .w64) (.var 1) (.var
  0) (.jump 0 [(.var 0)])))))))))))))] (.let2 (.cmp .eq .w64) (.var 3) (.imm 0) (.jnz (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.sub .w64) (.var
  0) (.imm 1) (.let2 .and (.var 12) (.var 0) (.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.shl .w64)
  (.var 1) (.var 0) (.jump 0 [(.var 0)]))))))) (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl
  .w64) (.imm 1) (.var 0) (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0)
  (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 .and (.var 14) (.var 0) (.let2 .or (.var 4) (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.shl .w64) (.var 1) (.var 0) (.jump 0 [(.var
  0)])))))))))))))))))))))))

theorem ok_4 : UTblOkAt kissatModule kissatSigs 0 4 (.leaf uf_4) :=
  utbl_leaf_of_src (localIdx := 4) mem_of_Float64 rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `f64u_mul` (id 5, `Src.Float64[5]`). -/
@[expose] noncomputable def uf_5 : UFlat :=
  (.let2 (.cmp .eq .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .eq .w64)
  (.var 1) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 (.sext .w32 .w64) (.imm 52) (.let2
  (.lshr .w64) (.var 4) (.var 0) (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.lshr .w64) (.var 5)
  (.var 0) (.let2 (.cmp .uge .w64) (.var 2) (.imm 2047) (.jnz (.var 0) (.ret [(.imm
  9218868437227405312)]) (.let2 (.cmp .uge .w64) (.var 1) (.imm 2047) (.jnz (.var 0) (.ret [(.imm
  9218868437227405312)]) (.group [(.group [(.group [(.group [(.let2 (.add .w64) (.var 1) (.var 0)
  (.group [(.group [(.let1 (.sext .w32 .w64) (.imm 26) (.let2 (.lshr .w64) (.var 4) (.var 0) (.let1
  (.sext .w32 .w64) (.imm 26) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.sub .w64) (.var 0)
  (.imm 1) (.let2 .and (.var 8) (.var 0) (.let1 (.sext .w32 .w64) (.imm 26) (.let2 (.lshr .w64)
  (.var 8) (.var 0) (.let1 (.sext .w32 .w64) (.imm 26) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2
  (.sub .w64) (.var 0) (.imm 1) (.let2 .and (.var 12) (.var 0) (.let2 (.mul .w64) (.var 6) (.var 0)
  (.let2 (.mul .w64) (.var 7) (.var 5) (.let2 (.mul .w64) (.var 12) (.var 2) (.let2 (.mul .w64)
  (.var 13) (.var 7) (.let2 (.add .w64) (.var 2) (.var 1) (.let1 (.sext .w32 .w64) (.imm 26) (.let2
  (.lshr .w64) (.var 5) (.var 0) (.let2 (.add .w64) (.var 2) (.var 0) (.group [(.let1 (.sext .w32
  .w64) (.imm 3) (.let2 (.shl .w64) (.var 6) (.var 0) (.let1 (.sext .w32 .w64) (.imm 23) (.let2
  (.lshr .w64) (.var 4) (.var 0) (.let2 (.add .w64) (.var 2) (.var 0) (.group [(.let2 .or (.var 1)
  (.var 0) (.group [(.let2 (.cmp .ule .w64) (.var 1) (.imm 1023) (.jnz (.var 0) (.let2 (.sub .w64)
  (.imm 1024) (.var 2) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 56) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let2 (.shl .w64) (.imm 1) (.var 1) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 .and (.var 5)
  (.var 0) (.let2 (.lshr .w64) (.var 6) (.var 4) (.group [(.let2 .or (.var 1) (.var 0) (.call 1
  [(.imm 1), (.var 0)] (.ret [(.var 0)])))] (.let2 (.cmp .ne .w64) (.var 1) (.imm 0) (.jnz (.var 0)
  (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)]))))))))))) (.let2 (.sub .w64) (.var 2) (.imm 1023)
  (.let2 (.cmp .uge .w64) (.var 0) (.imm 2047) (.jnz (.var 0) (.ret [(.imm 9218868437227405312)])
  (.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.lshr .w64) (.var 4) (.var 0) (.group [(.let2 (.add
  .w64) (.var 1) (.var 0) (.group [(.let2 (.lshr .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var
  7) (.var 1) (.let2 (.cmp .uge .w64) (.var 0) (.imm 2047) (.jnz (.var 0) (.ret [(.imm
  9218868437227405312)]) (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.var 2) (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.sub .w64) (.var
  0) (.imm 1) (.let2 .and (.var 7) (.var 0) (.let2 .or (.var 4) (.var 0) (.ret [(.var
  0)]))))))))))))] (.let1 (.sext .w32 .w64) (.imm 53) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2
  (.cmp .uge .w64) (.var 2) (.var 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm
  0)])))))))] (.let2 .and (.var 5) (.imm 7) (.let2 .and (.var 1) (.imm 1) (.let2 (.add .w64) (.var
  1) (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 4) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump
  0 [(.imm 0)]))))))))))))))] (.let1 (.sext .w32 .w64) (.imm 56) (.let2 (.shl .w64) (.imm 1) (.var
  0) (.let2 (.cmp .uge .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.lshr .w64) (.var 4) (.var 0) (.let2 .and (.var 5) (.imm 1) (.let2 .or (.var 1) (.var 0)
  (.let2 (.add .w64) (.var 35) (.imm 1) (.jump 0 [(.var 0), (.var 1)])))))) (.jump 0 [(.var 31),
  (.var 3)])))))))] (.let1 (.sext .w32 .w64) (.imm 23) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2
  (.sub .w64) (.var 0) (.imm 1) (.let2 .and (.var 9) (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.var 10)])))))))))))))] (.let1 (.sext .w32
  .w64) (.imm 26) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2
  .and (.var 10) (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm
  1)]) (.jump 0 [(.imm 0)]))))))))))))))))))))))))))))] (.let2 (.cmp .eq .w64) (.var 9) (.imm 0)
  (.jnz (.var 0) (.call 0 [(.var 6)] (.let2 (.sub .w64) (.imm 52) (.var 0) (.let2 (.shl .w64) (.var
  8) (.var 0) (.let2 (.cmp .ule .w64) (.var 4) (.var 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2
  (.sub .w64) (.var 5) (.var 2) (.jump 0 [(.var 2), (.var 0)]))))))) (.jump 0 [(.var 6), (.var
  1)]))))] (.let2 (.cmp .eq .w64) (.var 9) (.imm 0) (.jnz (.var 0) (.call 0 [(.var 5)] (.let2 (.sub
  .w64) (.imm 52) (.var 0) (.let2 (.shl .w64) (.var 7) (.var 0) (.let2 (.cmp .ule .w64) (.var 4)
  (.var 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w64) (.var 5) (.var 2) (.jump 0 [(.var
  2), (.var 0)]))))))) (.jump 0 [(.var 5), (.var 1)])))))] (.let2 (.cmp .eq .w64) (.var 5) (.imm 0)
  (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.var 6)]))))] (.let2 (.cmp .eq .w64) (.var 6)
  (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.var 7)]))))] (.let2 (.cmp .eq .w64)
  (.var 3) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.imm 1)
  (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 .and (.var 13) (.var 0) (.jump 0 [(.var
  0)]))))) (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let1 (.sext
  .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1)
  (.let2 .and (.var 15) (.var 0) (.let2 .or (.var 4) (.var 0) (.jump 0 [(.var 0)])))))))))))]
  (.let2 (.cmp .eq .w64) (.var 4) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 52) (.let2
  (.shl .w64) (.imm 1) (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 .and (.var 13) (.var 0)
  (.jump 0 [(.var 0)]))))) (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.sub .w64) (.var
  0) (.imm 1) (.let2 .and (.var 15) (.var 0) (.let2 .or (.var 4) (.var 0) (.jump 0 [(.var
  0)])))))))))))))))))))))))

theorem ok_5 : UTblOkAt kissatModule kissatSigs 0 5 (.leaf uf_5) :=
  utbl_leaf_of_src (localIdx := 5) mem_of_Float64 rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `f64u_inv_u64` (id 7, `Src.Float64[7]`). -/
@[expose] noncomputable def uf_7 : UFlat :=
  (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 9218868437227405312)])
  (.let2 (.cmp .eq .w64) (.var 1) (.imm 1) (.jnz (.var 0) (.ret [(.imm 4607182418800017408)])
  (.call 0 [(.var 2)] (.let2 (.sub .w64) (.var 3) (.imm 1) (.let2 .and (.var 4) (.var 0) (.let2
  (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.cmp .uge .w64) (.var 3) (.imm 1023)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w64) (.imm 1023) (.var 4) (.let1 (.sext .w32 .w64)
  (.imm 52) (.let2 (.shl .w64) (.var 1) (.var 0) (.ret [(.var 0)])))))) (.group [(.let2 (.sub .w64)
  (.imm 1023) (.var 2) (.let2 (.cmp .ule .w64) (.var 1) (.imm 8) (.jnz (.var 0) (.let2 (.add .w64)
  (.imm 55) (.var 2) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2D .udiv (.var 0) (.var 5) (.let2
  (.mul .w64) (.var 0) (.var 6) (.let2 (.sub .w64) (.var 2) (.var 0) (.group [(.call 1 [(.var 7),
  (.var 0)] (.ret [(.var 0)]))] (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 .or
  (.var 3) (.imm 1) (.jump 0 [(.var 0)])) (.jump 0 [(.var 3)]))))))))) (.let2 (.sub .w64) (.var 2)
  (.imm 8) (.let1 (.sext .w32 .w64) (.imm 63) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2D .udiv
  (.var 0) (.var 6) (.let1 (.sext .w32 .w64) (.imm 63) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2
  (.mul .w64) (.var 2) (.var 9) (.let2 (.sub .w64) (.var 1) (.var 0) (.let2 (.cmp .ule .w64) (.var
  10) (.imm 32) (.jnz (.var 0) (.let2 (.shl .w64) (.var 1) (.var 8) (.let2D .udiv (.var 0) (.var
  13) (.let2 (.shl .w64) (.var 3) (.var 10) (.let2 (.mul .w64) (.var 1) (.var 15) (.let2 (.sub
  .w64) (.var 1) (.var 0) (.let2 (.shl .w64) (.var 10) (.var 13) (.let2 (.add .w64) (.var 0) (.var
  4) (.group [(.call 1 [(.var 18), (.var 0)] (.ret [(.var 0)]))] (.let2 (.cmp .ne .w64) (.var 2)
  (.imm 0) (.jnz (.var 0) (.let2 .or (.var 1) (.imm 1) (.jump 0 [(.var 0)])) (.jump 0 [(.var
  1)]))))))))))) (.group [(.let2 (.cmp .ugt .w64) (.var 2) (.imm 0) (.jnz (.var 0) (.group [(.let2
  (.shl .w64) (.var 2) (.var 0) (.let2D .udiv (.var 0) (.var 18) (.let2 (.mul .w64) (.var 0) (.var
  19) (.let2 (.sub .w64) (.var 2) (.var 0) (.let2 (.shl .w64) (.var 7) (.var 4) (.let2 (.add .w64)
  (.var 0) (.var 3) (.let2 (.sub .w64) (.var 10) (.var 6) (.jump 1 [(.var 0), (.var 1), (.var
  3)]))))))))] (.let2 (.cmp .ugt .w64) (.var 3) (.imm 11) (.jnz (.var 0) (.jump 0 [(.imm 11)])
  (.jump 0 [(.var 4)])))) (.group [(.call 1 [(.var 15), (.var 0)] (.ret [(.var 0)]))] (.let2 (.cmp
  .ne .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.let2 .or (.var 3) (.imm 1) (.jump 0 [(.var 0)]))
  (.jump 0 [(.var 3)]))))))] (.jump 0 [(.var 8), (.var 5), (.var 1)])))))))))))))))] (.let2 (.cmp
  .ugt .w64) (.var 3) (.imm 52) (.jnz (.var 0) (.let2 (.sub .w64) (.var 4) (.imm 52) (.let2 (.lshr
  .w64) (.var 8) (.var 0) (.let2 (.shl .w64) (.imm 1) (.var 1) (.let2 (.sub .w64) (.var 0) (.imm 1)
  (.let2 .and (.var 11) (.var 0) (.let2 (.sub .w64) (.var 4) (.imm 1) (.let2 (.shl .w64) (.imm 1)
  (.var 0) (.group [(.jump 1 [(.var 1), (.var 0), (.imm 52)])] (.group [(.let2 (.add .w64) (.var 5)
  (.imm 1) (.group [(.jump 2 [(.var 1), (.var 0)])] (.let1 (.sext .w32 .w64) (.imm 53) (.let2 (.shl
  .w64) (.imm 1) (.var 0) (.let2 (.cmp .uge .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let1 (.sext
  .w32 .w64) (.imm 1) (.let2 (.lshr .w64) (.var 4) (.var 0) (.let2 (.add .w64) (.var 17) (.imm 1)
  (.jump 0 [(.var 0), (.var 1)])))) (.jump 0 [(.var 15), (.var 3)])))))))] (.let2 (.cmp .ugt .w64)
  (.var 2) (.var 0) (.jnz (.var 0) (.jump 0 []) (.let2 (.cmp .eq .w64) (.var 3) (.var 1) (.jnz
  (.var 0) (.let2 .and (.var 7) (.imm 1) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.jump 0 []) (.jump 1 [(.var 15), (.var 9)])))) (.jump 1 [(.var 13), (.var 7)]))))))))))))))
  (.jump 0 [(.var 4), (.var 7), (.var 4)])))))))))))))

theorem ok_7 : UTblOkAt kissatModule kissatSigs 0 7 (.leaf uf_7) :=
  utbl_leaf_of_src (localIdx := 7) mem_of_Float64 rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `f64u_from_u64` (id 8, `Src.Float64[8]`). -/
@[expose] noncomputable def uf_8 : UFlat :=
  (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 0 [(.var 1)]
  (.let2 (.add .w64) (.imm 1023) (.var 0) (.let2 (.cmp .ule .w64) (.var 1) (.imm 52) (.jnz (.var 0)
  (.let2 (.sub .w64) (.imm 52) (.var 2) (.let2 (.shl .w64) (.var 5) (.var 0) (.let1 (.sext .w32
  .w64) (.imm 52) (.let2 (.shl .w64) (.var 4) (.var 0) (.let1 (.sext .w32 .w64) (.imm 52) (.let2
  (.shl .w64) (.imm 1) (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 .and (.var 5) (.var 0)
  (.let2 .or (.var 4) (.var 0) (.ret [(.var 0)])))))))))) (.let2 (.sub .w64) (.var 2) (.imm 52)
  (.let2 (.lshr .w64) (.var 5) (.var 0) (.let2 (.shl .w64) (.imm 1) (.var 1) (.let2 (.sub .w64)
  (.var 0) (.imm 1) (.let2 .and (.var 8) (.var 0) (.let2 (.sub .w64) (.var 4) (.imm 1) (.let2 (.shl
  .w64) (.imm 1) (.var 0) (.group [(.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.var 2)
  (.var 0) (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.sub
  .w64) (.var 0) (.imm 1) (.let2 .and (.var 5) (.var 0) (.let2 .or (.var 4) (.var 0) (.ret [(.var
  0)]))))))))] (.group [(.let2 (.add .w64) (.var 5) (.imm 1) (.group [(.jump 2 [(.var 1), (.var
  0)])] (.let1 (.sext .w32 .w64) (.imm 53) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.cmp .uge
  .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64)
  (.var 4) (.var 0) (.let2 (.add .w64) (.var 14) (.imm 1) (.jump 0 [(.var 0), (.var 1)])))) (.jump
  0 [(.var 12), (.var 3)])))))))] (.let2 (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.jump 0
  []) (.let2 (.cmp .eq .w64) (.var 3) (.var 1) (.jnz (.var 0) (.let2 .and (.var 7) (.imm 1) (.let2
  (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.jump 1 [(.var 12), (.var 9)]))))
  (.jump 1 [(.var 10), (.var 7)]))))))))))))))))))))

theorem ok_8 : UTblOkAt kissatModule kissatSigs 0 8 (.leaf uf_8) :=
  utbl_leaf_of_src (localIdx := 8) mem_of_Float64 rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `f64u_to_u64` (id 9, `Src.Float64[9]`). -/
@[expose] noncomputable def uf_9 : UFlat :=
  (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.lshr .w64) (.var 1) (.var 0) (.let2 (.cmp .ult .w64)
  (.var 0) (.imm 1023) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w64) (.var 1) (.imm 1023)
  (.let2 (.cmp .uge .w64) (.var 0) (.imm 64) (.jnz (.var 0) (.ret [(.imm 18446744073709551615)])
  (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 .and
  (.var 10) (.var 0) (.let2 .or (.var 4) (.var 0) (.let2 (.cmp .uge .w64) (.var 8) (.imm 52) (.jnz
  (.var 0) (.let2 (.sub .w64) (.var 9) (.imm 52) (.let2 (.shl .w64) (.var 2) (.var 0) (.ret [(.var
  0)]))) (.let2 (.sub .w64) (.imm 52) (.var 9) (.let2 (.lshr .w64) (.var 2) (.var 0) (.ret [(.var
  0)])))))))))))))))))))

theorem ok_9 : UTblOkAt kissatModule kissatSigs 0 9 (.leaf uf_9) :=
  utbl_leaf_of_src (localIdx := 9) mem_of_Float64 rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `u64_mul128` (id 10, `Src.Float64[10]`). -/
@[expose] noncomputable def uf_10 : UFlat :=
  (.let2 .and (.var 1) (.imm 4294967295) (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.lshr .w64)
  (.var 3) (.var 0) (.let2 .and (.var 3) (.imm 4294967295) (.let1 (.sext .w32 .w64) (.imm 32)
  (.let2 (.lshr .w64) (.var 5) (.var 0) (.let2 (.mul .w64) (.var 5) (.var 2) (.let2 (.mul .w64)
  (.var 6) (.var 1) (.let2 (.mul .w64) (.var 5) (.var 4) (.let2 (.mul .w64) (.var 6) (.var 3)
  (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.lshr .w64) (.var 4) (.var 0) (.let2 .and (.var 4)
  (.imm 4294967295) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 .and (.var 5) (.imm 4294967295)
  (.let2 (.add .w64) (.var 1) (.var 0) (.let2 .and (.var 9) (.imm 4294967295) (.let1 (.sext .w32
  .w64) (.imm 32) (.let2 (.shl .w64) (.var 2) (.var 0) (.let2 .or (.var 2) (.var 0) (.let1 (.sext
  .w32 .w64) (.imm 32) (.let2 (.lshr .w64) (.var 13) (.var 0) (.let2 (.add .w64) (.var 12) (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.lshr .w64) (.var 15) (.var 0) (.let2 (.add .w64)
  (.var 2) (.var 0) (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.lshr .w64) (.var 11) (.var 0)
  (.let2 (.add .w64) (.var 2) (.var 0) (.ret [(.var 9), (.var 0)]))))))))))))))))))))))))))))))

theorem ok_10 : UTblOkAt kissatModule kissatSigs 0 10 (.leaf uf_10) :=
  utbl_leaf_of_src (localIdx := 10) mem_of_Float64 rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `f64u_log10_u64` (id 12, `Src.Float64[12]`). -/
@[expose] noncomputable def uf_12 : UFlat :=
  (.let2 (.cmp .ule .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 0 [(.var 1)]
  (.group [(.group [(.let2 (.cmp .ult .w64) (.var 0) (.imm 64) (.jnz (.var 0) (.call 10 [(.var 3),
  (.var 3)] (.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.shl .w64) (.var 1) (.var 0) (.let1 (.sext
  .w32 .w64) (.imm 61) (.let2 (.lshr .w64) (.var 4) (.var 0) (.let2 .or (.var 2) (.var 0) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 10) (.var 0) (.group [(.let2 (.add .w64)
  (.var 12) (.imm 1) (.jump 1 [(.var 2), (.var 1), (.var 0)]))] (.let1 (.sext .w32 .w64) (.imm 62)
  (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.cmp .uge .w64) (.var 4) (.var 0) (.jnz (.var 0)
  (.let2 .or (.var 3) (.imm 1) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64) (.var 7) (.var
  0) (.jump 0 [(.var 0), (.var 2)])))) (.jump 0 [(.var 5), (.var 3)])))))))))))))) (.let1 (.sext
  .w32 .w64) (.imm 58) (.let2 (.shl .w64) (.var 6) (.var 0) (.let1 (.sext .w32 .w64) (.imm 6)
  (.let2 (.lshr .w64) (.var 5) (.var 0) (.let2 .or (.var 2) (.var 0) (.call 10 [(.var 0), (.imm
  5553023288523357132)] (.group [(.let2 .and (.var 2) (.imm 255) (.group [(.let2 .or (.var 1) (.var
  0) (.let1 (.sext .w32 .w64) (.imm 8) (.let2 (.lshr .w64) (.var 6) (.var 0) (.group [(.let2 .or
  (.var 1) (.var 0) (.call 1 [(.var 7), (.var 0)] (.ret [(.var 0)])))] (.let2 (.cmp .ne .w64) (.var
  2) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)])))))))] (.let2 (.cmp .ne
  .w64) (.var 2) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)])))))] (.let2
  (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.cmp .eq .w64) (.var 2) (.imm 0) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.call 0 [(.var 3)] (.let2 (.sub .w64) (.imm 63) (.var 0) (.let2 (.sub
  .w64) (.imm 64) (.var 0) (.let2 (.lshr .w64) (.var 6) (.var 0) (.group [(.let2 (.sub .w64) (.imm
  1028) (.var 3) (.jump 1 [(.var 1), (.imm 0), (.var 0)]))] (.let2 (.cmp .eq .w64) (.var 2) (.imm
  64) (.jnz (.var 0) (.jump 0 [(.var 8)]) (.jump 0 [(.var 1)])))))))))) (.group [(.jump 1 [(.var
  2), (.var 1), (.var 0)])] (.let1 (.sext .w32 .w64) (.imm 63) (.let2 (.shl .w64) (.imm 1) (.var 0)
  (.let2 (.cmp .ult .w64) (.var 3) (.var 0) (.jnz (.var 0) (.call 0 [(.var 4)] (.let2 (.sub .w64)
  (.imm 63) (.var 0) (.let2 (.shl .w64) (.var 6) (.var 0) (.let2 (.sub .w64) (.imm 64) (.var 1)
  (.let2 (.lshr .w64) (.var 9) (.var 0) (.let2 .or (.var 2) (.var 0) (.let2 (.shl .w64) (.var 11)
  (.var 4) (.let2 (.sub .w64) (.imm 1028) (.var 5) (.jump 0 [(.var 2), (.var 1), (.var 0)])))))))))
  (.jump 0 [(.var 4), (.var 5), (.imm 1028)])))))))))))))))))] (.jump 0 [(.var 0), (.imm 0), (.imm
  0)]))] (.let2 (.cmp .ule .w64) (.var 0) (.imm 61) (.jnz (.var 0) (.let2 (.sub .w64) (.imm 61)
  (.var 1) (.let2 (.shl .w64) (.var 4) (.var 0) (.jump 0 [(.var 0)]))) (.let2 (.sub .w64) (.var 1)
  (.imm 61) (.let2 (.lshr .w64) (.var 4) (.var 0) (.jump 0 [(.var 0)])))))))))

theorem ok_12 : UTblOkAt kissatModule kissatSigs 0 12 (.leaf uf_12) :=
  utbl_leaf_of_src (localIdx := 12) mem_of_Float64 rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_get_watermark4` (id 14, `Src.Float64[14]`). -/
@[expose] noncomputable def uf_14 : UFlat :=
  (.let2 (.sub .w64) (.var 0) (.imm 2304) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64)
  (.var 0) (.imm 8) (.let2 (.add .w64) (.var 2) (.var 0) (.load 8 (.var 0) (.let2 (.cmp .ne .w64)
  (.var 0) (.imm 5563713847938078769) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.mul .w64) (.imm 25)
  (.imm 8) (.let2 (.add .w64) (.var 6) (.var 0) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm
  32) (.let2 (.lshr .w64) (.var 1) (.var 0) (.ret [(.var 0)])))))))))))))

theorem ok_14 : UTblOkAt kissatModule kissatSigs 0 14 (.leaf uf_14) :=
  utbl_leaf_of_src (localIdx := 14) mem_of_Float64 rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_set_watermark4` (id 15, `Src.Float64[15]`). -/
@[expose] noncomputable def uf_15 : UFlat :=
  (.let2 (.sub .w64) (.var 1) (.imm 2304) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64)
  (.var 0) (.imm 8) (.let2 (.add .w64) (.var 2) (.var 0) (.load 8 (.var 0) (.let2 (.cmp .ne .w64)
  (.var 0) (.imm 5563713847938078769) (.jnz (.var 0) (.ret []) (.let2 (.mul .w64) (.imm 25) (.imm
  8) (.let2 (.add .w64) (.var 6) (.var 0) (.let2 (.mul .w64) (.imm 25) (.imm 8) (.let2 (.add .w64)
  (.var 8) (.var 0) (.load 8 (.var 0) (.let2 .and (.var 0) (.imm 4294967295) (.let2 .and (.var 12)
  (.imm 4294967295) (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2
  .or (.var 3) (.var 0) (.store 8 (.var 0) (.var 8) (.ret [])))))))))))))))))))

theorem ok_15 : UTblOkAt kissatModule kissatSigs 0 15 (.leaf uf_15) :=
  utbl_leaf_of_src (localIdx := 15) mem_of_Float64 rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_is_ws` (id 16, `Src.Dimacs[0]`). -/
@[expose] noncomputable def uf_16 : UFlat :=
  (.group [(.ret [(.var 0)])] (.let2 (.cmp .eq .w64) (.var 0) (.imm 32) (.jnz (.var 0) (.jump 0
  [(.imm 1)]) (.let2 (.cmp .uge .w64) (.var 1) (.imm 9) (.jnz (.var 0) (.let2 (.cmp .ule .w64)
  (.var 2) (.imm 13) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)]))) (.jump 0 [(.imm
  0)]))))))

theorem ok_16 : UTblOkAt kissatModule kissatSigs 0 16 (.leaf uf_16) :=
  utbl_leaf_of_src (localIdx := 0) mem_of_Dimacs rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_is_digit` (id 17, `Src.Dimacs[1]`). -/
@[expose] noncomputable def uf_17 : UFlat :=
  (.group [(.ret [(.var 0)])] (.let2 (.cmp .uge .w64) (.var 0) (.imm 48) (.jnz (.var 0) (.let2
  (.cmp .ule .w64) (.var 1) (.imm 57) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)])))
  (.jump 0 [(.imm 0)]))))

theorem ok_17 : UTblOkAt kissatModule kissatSigs 0 17 (.leaf uf_17) :=
  utbl_leaf_of_src (localIdx := 1) mem_of_Dimacs rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_skip_ws_comments` (id 18, `Src.Dimacs[2]`). -/
@[expose] noncomputable def uf_18 : UFlat :=
  (.group [(.ret [(.var 0)])] (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 1) (.jnz (.var 0)
  (.load 1 (.var 1) (.let1 .id (.var 0) (.group [(.jump 1 [(.var 0)])] (.call 16 [(.var 0)] (.jnz
  (.var 0) (.let2 (.add .w64) (.var 4) (.imm 1) (.jump 0 [(.var 0)])) (.let2 (.cmp .eq .w64) (.var
  1) (.imm 99) (.jnz (.var 0) (.let2 (.add .w64) (.var 5) (.imm 1) (.group [(.jump 1 [(.var 0)])]
  (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 8) (.jnz (.var 0) (.load 1 (.var 1) (.let1 .id
  (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.let2 (.cmp .eq .w64) (.var 1) (.imm 10) (.jnz
  (.var 0) (.jump 1 [(.var 1)]) (.jump 0 [(.var 1)])))))) (.jump 1 [(.var 1)])))] (.jump 0 [(.var
  0)])))) (.jump 2 [(.var 5)])))))))) (.jump 1 [(.var 1)])))] (.jump 0 [(.var 1)])))

theorem ok_18 : UTblOkAt kissatModule kissatSigs 0 18 (.leaf uf_18) :=
  utbl_leaf_of_src (localIdx := 2) mem_of_Dimacs rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_skip_ws1` (id 19, `Src.Dimacs[3]`). -/
@[expose] noncomputable def uf_19 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 16) (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.var 3)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.load 1 (.var 1) (.let1 .id (.var 0) (.call 16 [(.var 0)] (.jnz
  (.var 0) (.let2 (.add .w64) (.var 4) (.imm 1) (.group [(.let2 (.add .w64) (.var 8) (.imm 16)
  (.store 8 (.var 1) (.var 0) (.ret [(.imm 1)])))] (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var
  9) (.jnz (.var 0) (.load 1 (.var 1) (.let1 .id (.var 0) (.call 16 [(.var 0)] (.jnz (.var 0)
  (.let2 (.add .w64) (.var 4) (.imm 1) (.jump 0 [(.var 0)])) (.jump 1 [(.var 4)]))))) (.jump 1
  [(.var 1)])))] (.jump 0 [(.var 0)])))) (.ret [(.imm 0)])))))))))

theorem ok_19 : UTblOkAt kissatModule kissatSigs 0 19 (.leaf uf_19) :=
  utbl_leaf_of_src (localIdx := 3) mem_of_Dimacs rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_read_nat` (id 20, `Src.Dimacs[4]`). -/
@[expose] noncomputable def uf_20 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 16) (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.var 3)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.load 1 (.var 1) (.let1 .id (.var 0) (.call 17 [(.var 0)] (.jnz
  (.var 0) (.let2 (.sub .w64) (.var 1) (.imm 48) (.let2 (.add .w64) (.var 5) (.imm 1) (.group
  [(.let2 (.add .w64) (.var 10) (.imm 16) (.store 8 (.var 2) (.var 0) (.let2 (.add .w64) (.var 11)
  (.imm 24) (.store 8 (.var 2) (.var 0) (.ret [(.imm 1)])))))] (.group [(.let2 (.cmp .ult .w64)
  (.var 1) (.var 11) (.jnz (.var 0) (.load 1 (.var 2) (.let1 .id (.var 0) (.call 17 [(.var 0)]
  (.jnz (.var 0) (.let2 (.mul .w64) (.var 4) (.imm 10) (.let2 (.sub .w64) (.var 2) (.imm 48) (.let2
  (.add .w64) (.var 1) (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.imm 268435456) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 9) (.imm 1) (.jump 0 [(.var 0), (.var 2)])))))))
  (.call 16 [(.var 1)] (.jnz (.var 0) (.jump 1 [(.var 6), (.var 5)]) (.ret [(.imm 0)]))))))) (.jump
  1 [(.var 2), (.var 1)])))] (.jump 0 [(.var 0), (.var 1)]))))) (.ret [(.imm 0)])))))))))

theorem ok_20 : UTblOkAt kissatModule kissatSigs 0 20 (.leaf uf_20) :=
  utbl_leaf_of_src (localIdx := 4) mem_of_Dimacs rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_parse_header` (id 21, `Src.Dimacs[5]`). -/
@[expose] noncomputable def uf_21 : UFlat :=
  (.call 18 [(.var 2), (.var 1)] (.let2 (.cmp .uge .w64) (.var 0) (.var 2) (.jnz (.var 0) (.ret
  [(.imm 0)]) (.load 1 (.var 1) (.let1 (.trunc .w8) (.imm 112) (.let1 .id (.var 1) (.let1 .id (.var
  1) (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64)
  (.var 6) (.imm 1) (.let2 (.add .w64) (.var 8) (.imm 16) (.store 8 (.var 1) (.var 0) (.call 19
  [(.var 10), (.var 9)] (.jnz (.var 0) (.let2 (.add .w64) (.var 10) (.imm 16) (.load 8 (.var 0)
  (.let2 (.cmp .ugt .w64) (.var 0) (.var 13) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w64)
  (.var 14) (.var 1) (.let2 (.cmp .ult .w64) (.var 0) (.imm 3) (.jnz (.var 0) (.ret [(.imm 0)])
  (.load 1 (.var 3) (.let1 (.trunc .w8) (.imm 99) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2
  (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 8)
  (.imm 1) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 110) (.let1 .id (.var 1) (.let1 .id (.var 1)
  (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64)
  (.var 14) (.imm 2) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 102) (.let1 .id (.var 1) (.let1
  .id (.var 1) (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2
  (.add .w64) (.var 20) (.imm 3) (.let2 (.add .w64) (.var 33) (.imm 16) (.store 8 (.var 1) (.var 0)
  (.call 19 [(.var 35), (.var 34)] (.jnz (.var 0) (.call 20 [(.var 36), (.var 35)] (.jnz (.var 0)
  (.let2 (.add .w64) (.var 36) (.imm 24) (.load 8 (.var 0) (.call 19 [(.var 39), (.var 38)] (.jnz
  (.var 0) (.call 20 [(.var 40), (.var 39)] (.jnz (.var 0) (.let2 (.add .w64) (.var 40) (.imm 24)
  (.load 8 (.var 0) (.store 8 (.var 4) (.var 42) (.let2 (.add .w64) (.var 42) (.imm 8) (.store 8
  (.var 1) (.var 0) (.ret [(.imm 1)])))))) (.ret [(.imm 0)]))) (.ret [(.imm 0)]))))) (.ret [(.imm
  0)]))) (.ret [(.imm 0)]))))))))))))))))))))))))))))))))) (.ret [(.imm 0)])))))))))))))))

theorem ok_21 : UTblOkAt kissatModule kissatSigs 0 21 (.leaf uf_21) :=
  utbl_leaf_of_src (localIdx := 5) mem_of_Dimacs rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_next_lit` (id 22, `Src.Dimacs[6]`). -/
@[expose] noncomputable def uf_22 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 16) (.load 8 (.var 0) (.call 18 [(.var 0), (.var 3)] (.let2
  (.cmp .uge .w64) (.var 0) (.var 4) (.jnz (.var 0) (.ret [(.imm 0)]) (.load 1 (.var 1) (.let1 .id
  (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 45) (.jnz (.var 0) (.let2 (.add .w64) (.var 4)
  (.imm 1) (.let2 (.add .w64) (.var 8) (.imm 16) (.store 8 (.var 1) (.var 0) (.call 20 [(.var 10),
  (.var 9)] (.jnz (.var 0) (.let2 (.add .w64) (.var 10) (.imm 24) (.load 8 (.var 0) (.let2 (.cmp
  .ult .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.load 8 (.var 13) (.let2 (.cmp
  .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w64) (.var 3) (.imm
  1) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 .or (.var 0)
  (.imm 1) (.let2 (.add .w64) (.var 19) (.imm 24) (.store 8 (.var 1) (.var 0) (.ret [(.imm
  2)])))))))))))))) (.ret [(.imm 0)])))))) (.let2 (.add .w64) (.var 7) (.imm 16) (.store 8 (.var 5)
  (.var 0) (.call 20 [(.var 9), (.var 8)] (.jnz (.var 0) (.let2 (.add .w64) (.var 9) (.imm 24)
  (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 1)])
  (.load 8 (.var 12) (.let2 (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let2 (.sub .w64) (.var 3) (.imm 1) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var
  1) (.var 0) (.let2 (.add .w64) (.var 17) (.imm 24) (.store 8 (.var 1) (.var 0) (.ret [(.imm
  2)]))))))))))))) (.ret [(.imm 0)]))))))))))))))

theorem ok_22 : UTblOkAt kissatModule kissatSigs 0 22 (.leaf uf_22) :=
  utbl_leaf_of_src (localIdx := 6) mem_of_Dimacs rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_tick_reluctant` (id 27, `Src.Limits[2]`). -/
@[expose] noncomputable def uf_27 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 552) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 3) (.imm 288) (.load 8 (.var 0) (.let2 (.cmp
  .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 6) (.imm 328)
  (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret []) (.group
  [(.let2 (.add .w64) (.var 9) (.imm 304) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 12) (.imm 312) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 14) (.imm 320) (.load 8 (.var 0) (.group [(.group [(.group [(.let2 (.add .w64)
  (.var 22) (.imm 288) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 2) (.var 0) (.group [(.let2 (.add
  .w64) (.var 28) (.imm 328) (.store 8 (.imm 1) (.var 0) (.let2 (.add .w64) (.var 29) (.imm 304)
  (.store 8 (.var 2) (.var 0) (.let2 (.add .w64) (.var 30) (.imm 312) (.store 8 (.var 5) (.var 0)
  (.let2 (.add .w64) (.var 31) (.imm 320) (.store 8 (.var 5) (.var 0) (.ret [])))))))))] (.let2
  (.add .w64) (.var 25) (.imm 296) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 28) (.imm 296) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64)
  (.var 5) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 31) (.imm 288) (.load 8 (.var 0) (.jump
  0 [(.imm 1), (.imm 1), (.var 0)]))) (.jump 0 [(.var 10), (.var 9), (.var 6)]))))) (.jump 0 [(.var
  7), (.var 6), (.var 3)])))))))))] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump
  0 [(.imm 1), (.imm 1)]) (.let1 (.sext .w32 .w64) (.imm 30) (.let2 (.shl .w64) (.imm 1) (.var 0)
  (.let2 (.cmp .ugt .w64) (.var 3) (.var 0) (.jnz (.var 0) (.jump 0 [(.imm 1), (.imm 1)]) (.let2
  (.add .w64) (.var 24) (.imm 288) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 30) (.let2
  (.shl .w64) (.imm 1) (.var 0) (.let2 (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.jump 0
  [(.imm 1), (.imm 1)]) (.jump 0 [(.var 10), (.var 9)]))))))))))))))] (.let2 (.sub .w64) (.imm 0)
  (.var 1) (.let2 .and (.var 2) (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.var 2) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 4) (.imm 1) (.jump 0 [(.var 0), (.imm 1)])) (.let2 (.shl .w64) (.var 3)
  (.imm 1) (.jump 0 [(.var 5), (.var 0)])))))))] (.let2 (.cmp .eq .w64) (.var 2) (.imm 0) (.jnz
  (.var 0) (.jump 0 [(.imm 1), (.imm 1)]) (.let2 (.cmp .eq .w64) (.var 1) (.imm 0) (.jnz (.var 0)
  (.jump 0 [(.imm 1), (.imm 1)]) (.jump 0 [(.var 4), (.var 2)]))))))))))))))] (.let2 (.add .w64)
  (.var 9) (.imm 304) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 12) (.imm 304) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1)
  (.let2 (.add .w64) (.var 15) (.imm 304) (.store 8 (.var 1) (.var 0) (.jump 0 [])))))) (.jump 0
  []))))))))))))))))))

theorem ok_27 : UTblOkAt kissatModule kissatSigs 0 27 (.leaf uf_27) :=
  utbl_leaf_of_src (localIdx := 2) mem_of_Limits rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_scale_delta_probe` (id 28, `Src.Limits[3]`). -/
@[expose] noncomputable def uf_28 : UFlat :=
  (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64)
  (.var 2) (.imm 488) (.load 8 (.var 0) (.let2 (.add .w64) (.var 4) (.imm 504) (.load 8 (.var 0)
  (.group [(.group [(.call 12 [(.var 0)] (.group [(.group [(.call 5 [(.var 0), (.var 0)] (.call 5
  [(.imm 4616752568008179712), (.var 0)] (.call 3 [(.var 0), (.imm 4627730092099895296)] (.call 8
  [(.var 13)] (.call 5 [(.var 1), (.var 0)] (.call 9 [(.var 0)] (.ret [(.var 0)])))))))] (.let2
  (.cmp .uge .w64) (.var 0) (.imm 4617315517961601024) (.jnz (.var 0) (.call 4 [(.var 1), (.imm
  4617315517961601024)] (.jump 0 [(.var 0)])) (.call 4 [(.imm 4617315517961601024), (.var 1)]
  (.jump 0 [(.var 0)])))))] (.let2 (.cmp .ult .w64) (.var 0) (.imm 4607182418800017408) (.jnz (.var
  0) (.jump 0 [(.imm 4607182418800017408)]) (.jump 0 [(.var 1)])))))] (.let2 (.cmp .ugt .w64) (.var
  0) (.imm 18446744073709551605) (.jnz (.var 0) (.jump 0 [(.imm 18446744073709551615)]) (.let2
  (.add .w64) (.var 1) (.imm 10) (.jump 0 [(.var 0)])))))] (.let2 (.sub .w64) (.imm
  18446744073709551615) (.var 0) (.let2 (.cmp .ugt .w64) (.var 3) (.var 0) (.jnz (.var 0) (.jump 0
  [(.imm 18446744073709551615)]) (.let2 (.add .w64) (.var 4) (.var 2) (.jump 0 [(.var
  0)]))))))))))))

theorem ok_28 : UTblOkAt kissatModule kissatSigs 0 28 (.leaf uf_28) :=
  utbl_leaf_of_src (localIdx := 3) mem_of_Limits rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_update_smooth` (id 29, `Src.Limits[4]`). -/
@[expose] noncomputable def uf_29 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 552) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.ret []) (.call 8 [(.var 3)] (.let2 (.add .w64) (.var 5) (.imm 728) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 7) (.imm 736) (.load 8 (.var 0) (.let2 (.add .w64) (.var 9)
  (.imm 744) (.load 8 (.var 0) (.let2 (.add .w64) (.var 11) (.imm 752) (.load 8 (.var 0) (.group
  [(.let2 (.add .w64) (.var 14) (.imm 728) (.store 8 (.var 1) (.var 0) (.group [(.group [(.let2
  (.add .w64) (.var 16) (.imm 744) (.store 8 (.var 1) (.var 0) (.group [(.ret [])] (.let2 (.cmp .ne
  .w64) (.var 4) (.imm 0) (.jnz (.var 0) (.call 5 [(.var 5), (.imm 4607182328728024861)] (.group
  [(.let2 (.add .w64) (.var 20) (.imm 752) (.store 8 (.var 1) (.var 0) (.jump 1 [])))] (.let2 (.cmp
  .eq .w64) (.var 0) (.var 6) (.jnz (.var 0) (.jump 0 [(.imm 0)]) (.jump 0 [(.var 1)]))))) (.jump 0
  []))))))] (.let2 (.cmp .uge .w64) (.var 10) (.var 4) (.jnz (.var 0) (.call 4 [(.var 11), (.var
  5)] (.call 5 [(.imm 4532020583610935537), (.var 0)] (.call 3 [(.var 7), (.var 0)] (.jump 0 [(.var
  0)])))) (.call 4 [(.var 5), (.var 11)] (.call 5 [(.imm 4532020583610935537), (.var 0)] (.call 4
  [(.var 7), (.var 0)] (.jump 0 [(.var 0)])))))))] (.let2 (.cmp .ne .w64) (.var 6) (.imm 0) (.jnz
  (.var 0) (.call 5 [(.var 7), (.imm 4606909473368055560)] (.group [(.let2 (.add .w64) (.var 18)
  (.imm 736) (.store 8 (.var 1) (.var 0) (.jump 1 [])))] (.let2 (.cmp .eq .w64) (.var 0) (.var 8)
  (.jnz (.var 0) (.jump 0 [(.imm 0)]) (.jump 0 [(.var 1)]))))) (.jump 0 []))))))] (.let2 (.cmp .uge
  .w64) (.var 8) (.var 6) (.jnz (.var 0) (.call 4 [(.var 9), (.var 7)] (.call 5 [(.imm
  4584391475231203080), (.var 0)] (.call 3 [(.var 9), (.var 0)] (.jump 0 [(.var 0)])))) (.call 4
  [(.var 7), (.var 9)] (.call 5 [(.imm 4584391475231203080), (.var 0)] (.call 4 [(.var 9), (.var
  0)] (.jump 0 [(.var 0)]))))))))))))))))))))

theorem ok_29 : UTblOkAt kissatModule kissatSigs 0 29 (.leaf uf_29) :=
  utbl_leaf_of_src (localIdx := 4) mem_of_Limits rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_ext_get64` (id 36, `Src.Limits[11]`). -/
@[expose] noncomputable def uf_36 : UFlat :=
  (.let2 (.cmp .uge .w64) (.var 0) (.imm 63) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64)
  (.var 2) (.imm 432) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64)
  (.var 1) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 7) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.shl .w64) (.var 1) (.var 0)
  (.let2 .or (.var 7) (.var 0) (.ret [(.var 0)])))))))))))))))))

theorem ok_36 : UTblOkAt kissatModule kissatSigs 0 36 (.leaf uf_36) :=
  utbl_leaf_of_src (localIdx := 11) mem_of_Limits rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_ext_set64` (id 37, `Src.Limits[12]`). -/
@[expose] noncomputable def uf_37 : UFlat :=
  (.let2 (.cmp .uge .w64) (.var 1) (.imm 63) (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 3)
  (.imm 432) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 1)
  (.var 0) (.let1 (.trunc .w32) (.var 5) (.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 7)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 5) (.var 0) (.let1 (.sext
  .w32 .w64) (.imm 32) (.let2 (.lshr .w64) (.var 10) (.var 0) (.let1 (.trunc .w32) (.var 0) (.store
  4 (.var 0) (.var 3) (.ret []))))))))))))))))

theorem ok_37 : UTblOkAt kissatModule kissatSigs 0 37 (.leaf uf_37) :=
  utbl_leaf_of_src (localIdx := 12) mem_of_Limits rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_dec_clause_count` (id 38, `Src.Limits[13]`). -/
@[expose] noncomputable def uf_38 : UFlat :=
  (.let2 .and (.var 0) (.imm 524288) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret
  []) (.group [(.ret [])] (.let2 .and (.var 2) (.imm 4194304) (.let2 (.cmp .ne .w32) (.var 0) (.imm
  0) (.jnz (.var 0) (.group [(.jump 1 [])] (.let2 (.add .w64) (.var 5) (.imm 496) (.load 8 (.var 0)
  (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 8) (.imm 496)
  (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 11) (.imm 496)
  (.store 8 (.var 1) (.var 0) (.jump 0 [])))))) (.jump 0 [])))))) (.group [(.jump 1 [])] (.let2
  (.add .w64) (.var 5) (.imm 488) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 8) (.imm 488) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0)
  (.imm 1) (.let2 (.add .w64) (.var 11) (.imm 488) (.store 8 (.var 1) (.var 0) (.jump 0 []))))))
  (.jump 0 [])))))))))))))

theorem ok_38 : UTblOkAt kissatModule kissatSigs 0 38 (.leaf uf_38) :=
  utbl_leaf_of_src (localIdx := 13) mem_of_Limits rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_mark_added_literal` (id 39, `Src.Limits[14]`). -/
@[expose] noncomputable def uf_39 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 776) (.load 8 (.var 0) (.let2 (.lshr .w32) (.var 2) (.imm 1)
  (.let1 .id (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.var 2) (.jnz (.var 0) (.ret []) (.let2
  (.add .w64) (.var 6) (.imm 800) (.load 8 (.var 0) (.let1 .id (.var 4) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.load 4 (.var 0) (.group [(.let1 .id (.var 9)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 7) (.var 0) (.let2 .or (.var 4)
  (.imm 8) (.let2 .or (.var 0) (.var 4) (.store 4 (.var 0) (.var 2) (.group [(.ret [])] (.let2 .and
  (.var 6) (.var 5) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.call 36 [(.var 20),
  (.imm 24)] (.let2 (.add .w64) (.var 0) (.imm 1) (.call 37 [(.var 22), (.imm 24), (.var 0)] (.jump
  0 [])))) (.jump 0 [])))))))))))] (.let2 .and (.var 11) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0)
  (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 64)]) (.jump 0 [(.imm 32)])))))))))))))))))

theorem ok_39 : UTblOkAt kissatModule kissatSigs 0 39 (.leaf uf_39) :=
  utbl_leaf_of_src (localIdx := 14) mem_of_Limits rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_mode_state_init` (id 40, `Src.Limits[15]`). -/
@[expose] noncomputable def uf_40 : UFlat :=
  (.call 36 [(.var 0), (.imm 36)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 5564007421553296200) (.jnz
  (.var 0) (.ret []) (.call 37 [(.var 2), (.imm 36), (.imm 5564007421553296200)] (.group [(.let2
  (.shl .w64) (.imm 1) (.var 0) (.call 37 [(.var 4), (.imm 38), (.var 0)] (.group [(.call 37 [(.var
  4), (.imm 56), (.imm 0)] (.let2 (.add .w64) (.var 4) (.imm 336) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 0) (.imm 500) (.call 37 [(.var 7), (.imm 58), (.var 0)] (.call 37 [(.var 7), (.imm
  60), (.imm 0)] (.let2 (.add .w64) (.var 7) (.imm 336) (.load 8 (.var 0) (.call 37 [(.var 9),
  (.imm 62), (.var 0)] (.ret []))))))))))] (.let2 (.cmp .eq .w64) (.var 1) (.imm 0) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 5) (.imm 728) (.load 8 (.var 0) (.call 37 [(.var 7), (.imm 40), (.var
  0)] (.let2 (.add .w64) (.var 7) (.imm 736) (.load 8 (.var 0) (.call 37 [(.var 9), (.imm 42),
  (.var 0)] (.let2 (.add .w64) (.var 9) (.imm 744) (.load 8 (.var 0) (.call 37 [(.var 11), (.imm
  44), (.var 0)] (.let2 (.add .w64) (.var 11) (.imm 752) (.load 8 (.var 0) (.call 37 [(.var 13),
  (.imm 46), (.var 0)] (.call 37 [(.var 13), (.imm 48), (.imm 0)] (.call 37 [(.var 13), (.imm 50),
  (.imm 4607182418800017408)] (.call 37 [(.var 13), (.imm 52), (.imm 0)] (.call 37 [(.var 13),
  (.imm 54), (.imm 4607182418800017408)] (.jump 0 []))))))))))))))))) (.let2 (.add .w64) (.var 5)
  (.imm 728) (.load 8 (.var 0) (.call 37 [(.var 7), (.imm 48), (.var 0)] (.let2 (.add .w64) (.var
  7) (.imm 736) (.load 8 (.var 0) (.call 37 [(.var 9), (.imm 50), (.var 0)] (.let2 (.add .w64)
  (.var 9) (.imm 744) (.load 8 (.var 0) (.call 37 [(.var 11), (.imm 52), (.var 0)] (.let2 (.add
  .w64) (.var 11) (.imm 752) (.load 8 (.var 0) (.call 37 [(.var 13), (.imm 54), (.var 0)] (.call 37
  [(.var 13), (.imm 40), (.imm 0)] (.call 37 [(.var 13), (.imm 42), (.imm 4607182418800017408)]
  (.call 37 [(.var 13), (.imm 44), (.imm 0)] (.call 37 [(.var 13), (.imm 46), (.imm
  4607182418800017408)] (.jump 0 []))))))))))))))))))))))] (.let2 (.add .w64) (.var 2) (.imm 552)
  (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 1)])
  (.jump 0 [(.imm 0)]))))))))))

theorem ok_40 : UTblOkAt kissatModule kissatSigs 0 40 (.leaf uf_40) :=
  utbl_leaf_of_src (localIdx := 15) mem_of_Limits rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_arena_next` (id 42, `Src.Arena[0]`). -/
@[expose] noncomputable def uf_42 : UFlat :=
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

theorem ok_42 : UTblOkAt kissatModule kissatSigs 0 42 (.leaf uf_42) :=
  utbl_leaf_of_src (localIdx := 0) mem_of_Arena rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_allocate_clause` (id 43, `Src.Arena[1]`). -/
@[expose] noncomputable def uf_43 : UFlat :=
  (.let1 .id (.var 2) (.let2 (.add .w64) (.imm 3) (.var 0) (.let2 (.add .w64) (.var 5) (.imm 32)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 7) (.imm 48) (.load 8 (.var 0) (.let2 (.sub .w64)
  (.var 2) (.var 0) (.let2 (.cmp .ugt .w64) (.var 5) (.var 0) (.jnz (.var 0) (.ret [(.imm
  4294967295)]) (.let2 (.add .w64) (.var 11) (.imm 48) (.load 8 (.var 0) (.let2 (.add .w64) (.var
  0) (.var 8) (.let2 (.add .w64) (.var 14) (.imm 48) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64)
  (.var 15) (.imm 112) (.load 8 (.var 0) (.group [(.let2 (.mul .w64) (.var 5) (.imm 4) (.let2 (.add
  .w64) (.var 2) (.var 0) (.group [(.let2 .or (.var 3) (.var 0) (.store 4 (.var 0) (.var 2) (.let2
  (.add .w64) (.var 9) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 7)
  (.var 0) (.store 4 (.imm 2) (.var 0) (.let2 (.add .w64) (.var 12) (.imm 2) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 10) (.var 0) (.store 4 (.var 27) (.var 0) (.ret [(.var
  15)])))))))))))] (.jnz (.var 17) (.jump 0 [(.imm 4194304)]) (.jump 0 [(.imm 0)])))))] (.let2
  (.cmp .ugt .w32) (.var 15) (.imm 524287) (.jnz (.var 0) (.jump 0 [(.imm 524287)]) (.jump 0 [(.var
  16)]))))))))))))))))))))

theorem ok_43 : UTblOkAt kissatModule kissatSigs 0 43 (.leaf uf_43) :=
  utbl_leaf_of_src (localIdx := 1) mem_of_Arena rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_vector_sift` (id 44, `Src.Watch[0]`). -/
@[expose] noncomputable def uf_44 : UFlat :=
  (.group [(.ret [])] (.group [(.jnz (.imm 1) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64)
  (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.cmp .uge .w64) (.var 0) (.var 4)
  (.jnz (.var 0) (.jump 1 [(.var 4)]) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var
  8) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl
  .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 15) (.var
  0) (.load 4 (.var 0) (.group [(.let2 (.mul .w64) (.var 15) (.imm 4) (.let2 (.add .w64) (.var 19)
  (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl
  .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 26) (.var
  0) (.load 4 (.var 0) (.let2 (.cmp .uge .w32) (.var 0) (.var 9) (.jnz (.var 0) (.jump 2 [(.var
  25)]) (.let2 (.mul .w64) (.var 25) (.imm 4) (.let2 (.add .w64) (.var 29) (.var 0) (.let2 (.mul
  .w64) (.var 13) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.load 4 (.var 0) (.store 4 (.var
  0) (.var 3) (.let2 (.mul .w64) (.var 16) (.imm 4) (.let2 (.add .w64) (.var 34) (.var 0) (.store 4
  (.var 14) (.var 0) (.jump 1 [(.var 18)])))))))))))))))))))))] (.let2 (.add .w64) (.var 10) (.imm
  1) (.let2 (.cmp .ult .w64) (.var 0) (.var 15) (.jnz (.var 0) (.let2 (.add .w64) (.var 12) (.imm
  1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0) (.load 4 (.var 0) (.group
  [(.jump 1 [(.var 1), (.var 0)])] (.let2 (.cmp .ugt .w32) (.var 0) (.var 12) (.jnz (.var 0) (.let2
  (.add .w64) (.var 23) (.imm 1) (.jump 0 [(.var 0), (.var 2)])) (.jump 0 [(.var 23), (.var
  13)])))))))))))))) (.jump 0 [(.var 12), (.var 2)]))))))))))))))))))) (.jump 1 [(.var 0)]))]
  (.jump 0 [(.var 1)])))

theorem ok_44 : UTblOkAt kissatModule kissatSigs 0 44 (.leaf uf_44) :=
  utbl_leaf_of_src (localIdx := 0) mem_of_Watch rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_defrag_vectors_impl` (id 46, `Src.Watch[2]`). -/
@[expose] noncomputable def uf_46 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 56) (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 0) (.imm 1)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 3) (.imm 464) (.store 8 (.imm 0) (.var 0) (.ret [])))
  (.let2 (.add .w64) (.var 3) (.imm 776) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 7) (.imm 104) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 9) (.imm 120) (.load 8 (.var 0) (.let2 (.add .w64) (.var 11) (.imm 408) (.load
  8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 3) (.var 11) (.jnz (.var 0) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 5) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 13) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.group [(.let2 (.add .w64)
  (.var 14) (.imm 1) (.jump 1 [(.var 4), (.var 0), (.var 3), (.var 2), (.var 1)]))] (.let1 (.sext
  .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 11) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0) (.load 4 (.var 0)
  (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.shl .w64) (.var 18) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 26)
  (.var 0) (.store 4 (.imm 0) (.var 0) (.jump 0 [(.var 22), (.var 20), (.var 19), (.var 18)]))))))
  (.group [(.group [(.let2 (.mul .w64) (.var 20) (.imm 4) (.let2 (.add .w64) (.var 22) (.var 0)
  (.let1 (.trunc .w32) (.var 21) (.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 23) (.imm 1)
  (.jump 2 [(.var 0), (.var 4), (.var 13), (.var 5)]))))))] (.let2 (.cmp .ugt .w64) (.var 8) (.var
  17) (.jnz (.var 0) (.jump 0 [(.var 9)]) (.jump 0 [(.var 18)]))))] (.let2 (.cmp .ult .w64) (.var
  7) (.var 15) (.jnz (.var 0) (.jump 0 [(.imm 0)]) (.jump 0 [(.var 15)]))))))))))))))))))) (.let2
  (.cmp .eq .w64) (.var 5) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 11) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2
  (.add .w64) (.var 23) (.imm 56) (.store 8 (.imm 1) (.var 0) (.let2 (.add .w64) (.var 24) (.imm
  464) (.store 8 (.imm 0) (.var 0) (.ret []))))))))) (.group [(.group [(.let2 (.cmp .ult .w64)
  (.var 0) (.var 8) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var
  11) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl
  .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 21) (.var
  0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 .id (.var 7) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 29) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0)
  (.group [(.let2 (.add .w64) (.var 20) (.var 0) (.let2 (.add .w64) (.var 20) (.imm 1) (.jump 1
  [(.var 1), (.var 0)])))] (.let2 (.cmp .ne .w64) (.var 8) (.var 20) (.jnz (.var 0) (.group [(.let2
  (.cmp .ult .w64) (.var 0) (.var 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 23) (.var 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 35) (.var 0) (.let2 (.add .w64) (.var 14)
  (.var 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 38) (.var 0) (.load 4
  (.var 0) (.store 4 (.var 0) (.var 4) (.let2 (.add .w64) (.var 8) (.imm 1) (.jump 0 [(.var
  0)])))))))))) (.let1 .id (.var 18) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1)
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 39) (.var 0) (.let1
  (.trunc .w32) (.var 28) (.store 4 (.var 0) (.var 1) (.jump 1 []))))))))))] (.jump 0 [(.imm 0)]))
  (.jump 0 [])))))))))))))))))))))) (.let2 (.add .w64) (.var 23) (.imm 56) (.store 8 (.var 3) (.var
  0) (.let2 (.add .w64) (.var 24) (.imm 464) (.store 8 (.imm 0) (.var 0) (.ret [])))))))] (.jump 0
  [(.imm 1), (.imm 0)]))] (.jnz (.var 2) (.jump 0 []) (.let2 (.cmp .ugt .w64) (.var 6) (.imm 1)
  (.jnz (.var 0) (.group [(.jump 1 [])] (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var
  8) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 256) (.let2 (.add .w64) (.var 24) (.imm 768) (.load
  8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.cmp
  .ule .w64) (.var 4) (.var 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 15) (.imm 4) (.let2 (.add
  .w64) (.var 17) (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 18) (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0) (.call 45 [(.var 26),
  (.var 22), (.var 4), (.var 0), (.var 21), (.var 19)] (.jump 0 [])))))))) (.group [(.jump 1 [])]
  (.let2 (.add .w64) (.var 29) (.imm 40) (.load 8 (.var 0) (.let2 (.add .w64) (.var 31) (.imm 56)
  (.load 8 (.var 0) (.let2 (.sub .w64) (.var 2) (.var 0) (.let2 (.add .w64) (.var 20) (.imm 256)
  (.let2 (.cmp .uge .w64) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 36) (.imm 56)
  (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0)
  (.let2 (.add .w64) (.var 40) (.imm 56) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 32) (.var 0) (.let2 (.mul .w64) (.var 30) (.imm 4) (.let2 (.add .w64)
  (.var 1) (.var 0) (.call 45 [(.var 37), (.var 33), (.var 6), (.var 0), (.var 32), (.var 30)]
  (.jump 0 [])))))))))))) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64) (.var 23) (.var 0)
  (.group [(.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.sub .w64) (.var 1)
  (.imm 1) (.call 44 [(.var 32), (.var 28), (.var 0), (.var 27)] (.jump 0 [(.var 0)]))) (.let2
  (.sub .w64) (.var 26) (.imm 1) (.group [(.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  32) (.var 0) (.load 4 (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 36) (.var 0) (.let2 (.mul .w64) (.var 8) (.imm 4) (.let2 (.add
  .w64) (.var 38) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 3) (.let2 (.mul .w64) (.var
  11) (.imm 4) (.let2 (.add .w64) (.var 41) (.var 0) (.store 4 (.var 8) (.var 0) (.call 44 [(.var
  46), (.var 42), (.imm 0), (.var 13)] (.let2 (.sub .w64) (.var 13) (.imm 1) (.jump 0 [(.var
  0)]))))))))))))))))) (.jump 2 [])))] (.jump 0 [(.var 0)])))))] (.jump 0 [(.var
  0)]))))))))))))))))))))))) (.jump 0 [])))))))))] (.jump 0 [(.imm 0), (.imm 0), (.imm 0), (.imm
  0), (.imm 1)]))))))))))))))))

theorem ok_46 : UTblOkAt kissatModule kissatSigs 0 46 (.leaf uf_46) :=
  utbl_leaf_of_src (localIdx := 2) mem_of_Watch rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_push_watch_slow` (id 47, `Src.Watch[3]`). -/
@[expose] noncomputable def uf_47 : UFlat :=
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
  4) (.let2 (.add .w64) (.var 29) (.var 0) (.store 4 (.var 44) (.var 0) (.group [(.let2 (.add .w64)
  (.var 8) (.var 12) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 9) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 8) (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 35) (.var
  0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 4) (.imm 1) (.jump 0 [(.var
  0)])))))) (.let1 .id (.var 48) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1)
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 39) (.var 0) (.let1
  (.trunc .w32) (.var 13) (.store 4 (.var 0) (.var 1) (.let1 .id (.var 54) (.let1 (.sext .w32 .w64)
  (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 46) (.var 0) (.let2 (.add .w64) (.var 23) (.var
  27) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 2) (.let2 (.add .w64) (.var 63) (.imm
  464) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.var 27) (.let2 (.add .w64) (.var 28) (.var
  32) (.let2 (.sub .w64) (.var 28) (.var 0) (.let2 (.add .w64) (.var 2) (.var 0) (.let2 (.add .w64)
  (.var 69) (.imm 464) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 29) (.var 31) (.let2
  (.add .w64) (.var 71) (.imm 56) (.store 8 (.var 1) (.var 0) (.ret [(.imm
  1)]))))))))))))))))))))))))))))))] (.jump 0 [(.var 0)])))] (.let2 (.cmp .eq .w32) (.var 42) (.imm
  2) (.jnz (.var 0) (.let2 (.add .w64) (.var 6) (.var 9) (.let2 (.add .w64) (.var 0) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 34) (.var 0) (.store 4 (.var 48)
  (.var 0) (.jump 0 [])))))) (.jump 0 []))))))))))] (.jump 0 [(.imm 0)]))))] (.let2 (.add .w64)
  (.var 36) (.imm 56) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 20) (.var 0) (.let2 (.cmp .ugt
  .w64) (.var 3) (.var 0) (.jnz (.var 0) (.group [(.group [(.let2 (.add .w64) (.var 43) (.imm 56)
  (.load 8 (.var 0) (.let2 (.sub .w64) (.var 27) (.var 0) (.let2 (.cmp .ugt .w64) (.var 3) (.var 0)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.jump 2 [(.var 6), (.var 5), (.var 4)]))))))] (.let2 (.add
  .w64) (.var 42) (.imm 56) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 26) (.var 0) (.let2 (.cmp
  .ugt .w64) (.var 9) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 4) (.var 12) (.jump 0 [(.var
  0)])) (.jump 0 [(.var 10)])))))))] (.let2 (.add .w64) (.var 40) (.imm 464) (.load 8 (.var 0)
  (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 46 [(.var 43)] (.let1 .id (.var
  42) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 33) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0)
  (.let1 .id (.var 49) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0)
  (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 41) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.jump 0 [(.var 8), (.var
  0)]))))))))))))))))) (.jump 0 [(.var 18), (.var 10)])))))) (.jump 0 [(.var 15), (.var 7), (.var
  4)])))))))] (.let2 (.add .w64) (.var 2) (.var 1) (.let2 (.cmp .ult .w64) (.var 1) (.var 0) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 4) (.var 3) (.jump 0 [(.var 0)])) (.jump 0 [(.var 2)])))))]
  (.let2 (.cmp .eq .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 2)]) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 3) (.var 0) (.jump 0 [(.var 0)]))))))] (.jnz (.var 22)
  (.let2 (.add .w64) (.var 9) (.var 1) (.group [(.let2 (.add .w64) (.var 0) (.var 1) (.let2 (.add
  .w64) (.var 36) (.imm 56) (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 2) (.var 0) (.jnz (.var
  0) (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0) (.load 4 (.var 0)
  (.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.group [(.let2 (.mul .w64)
  (.var 8) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.store 4 (.var 43) (.var 0) (.group
  [(.let1 .id (.var 44) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0)
  (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 36) (.var 0) (.let2 (.add .w64) (.var 18) (.var 17) (.let1 (.trunc .w32) (.var 0) (.store 4
  (.var 0) (.var 2) (.group [(.ret [(.imm 1)])] (.let2 (.add .w64) (.var 53) (.imm 464) (.load 8
  (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.var 21) (.jnz (.var 0) (.let2 (.add .w64) (.var 56)
  (.imm 464) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.var 24) (.let2 (.add .w64) (.var 59)
  (.imm 464) (.store 8 (.var 1) (.var 0) (.jump 0 [])))))) (.jump 0 [])))))))))))))))] (.let2 (.cmp
  .eq .w32) (.var 41) (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 11) (.imm 1) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.store 4 (.var 46) (.var 0) (.jump
  0 []))))) (.jump 0 [])))))))] (.let2 (.cmp .eq .w32) (.var 39) (.imm 1) (.jnz (.var 0) (.jump 0
  []) (.let2 (.add .w64) (.var 9) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 30) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295) (.jnz
  (.var 0) (.jump 0 []) (.jump 2 [])))))))))) (.jump 1 [])))))) (.jump 1 []))))))] (.let2 (.add
  .w64) (.var 35) (.imm 56) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 2) (.var 0) (.jnz (.var
  0) (.let2 (.add .w64) (.var 38) (.imm 56) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 22) (.var 0)
  (.let2 (.cmp .ule .w64) (.var 7) (.var 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 7) (.imm 4)
  (.let2 (.add .w64) (.var 27) (.var 0) (.store 4 (.var 42) (.var 0) (.group [(.let1 .id (.var 43)
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var
  0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 35) (.var 0) (.let2
  (.add .w64) (.var 17) (.var 16) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 2) (.let2
  (.add .w64) (.var 17) (.var 18) (.let2 (.add .w64) (.var 53) (.imm 56) (.store 8 (.var 1) (.var
  0) (.ret [(.imm 1)])))))))))))))] (.let2 (.cmp .eq .w32) (.var 40) (.imm 2) (.jnz (.var 0) (.let2
  (.add .w64) (.var 10) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 31)
  (.var 0) (.store 4 (.var 45) (.var 0) (.jump 0 []))))) (.jump 0 []))))))) (.jump 0 []))))))
  (.jump 0 []))))))) (.jump 0 [])))] (.let2 (.cmp .eq .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.let2
  (.cmp .eq .w64) (.var 10) (.imm 0) (.jnz (.var 0) (.group [(.let2 (.add .w64) (.var 36) (.imm 56)
  (.load 8 (.var 0) (.let2 (.sub .w64) (.var 20) (.var 0) (.let2 (.cmp .ugt .w64) (.var 5) (.var 0)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 40) (.imm 56) (.load 8 (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0) (.store 4 (.var 42) (.var 0)
  (.group [(.let1 .id (.var 43) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var
  0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 34) (.var 0) (.let1 (.trunc
  .w32) (.var 7) (.store 4 (.var 0) (.var 1) (.let1 .id (.var 49) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 41) (.var 0) (.store 4 (.var 52) (.var 0) (.let2 (.add
  .w64) (.var 14) (.var 22) (.let2 (.add .w64) (.var 57) (.imm 56) (.store 8 (.var 1) (.var 0)
  (.ret [(.imm 1)]))))))))))))))))))] (.let2 (.cmp .eq .w32) (.var 40) (.imm 2) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 3) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 31) (.var 0) (.store 4 (.var 45) (.var 0) (.jump 0 []))))) (.jump 0 []))))))))))))))]
  (.let2 (.add .w64) (.var 36) (.imm 56) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 20) (.var 0)
  (.let2 (.cmp .ugt .w64) (.var 5) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 40) (.imm 464)
  (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 46 [(.var 43)]
  (.jump 0 [])) (.jump 0 []))))) (.jump 0 []))))))) (.jump 0 []))) (.jump 0
  []))))))))))))))))))))))))))] (.group [(.let2 (.add .w64) (.var 11) (.imm 464) (.load 8 (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 14) (.imm 56) (.load 8 (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 3) (.let2 (.cmp .uge .w64) (.var 3) (.var 0) (.jnz (.var 0)
  (.call 46 [(.var 18)] (.jump 1 [(.imm 1)])) (.jump 1 [(.var 7)])))))))))] (.let2 (.add .w64)
  (.var 11) (.imm 56) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 262144) (.jnz (.var
  0) (.jump 0 []) (.let2 (.add .w64) (.var 14) (.imm 56) (.load 8 (.var 0) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 17) (.imm 40) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 3) (.let2 (.cmp .uge .w64) (.var 3) (.var 0) (.jnz (.var 0) (.jump 0 []) (.jump 1 [(.var
  10)])))))))))))))))] (.let2 (.add .w64) (.var 10) (.imm 56) (.load 8 (.var 0) (.let2 (.cmp .eq
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 13) (.imm 40) (.load 8 (.var 0)
  (.let2 (.cmp .ult .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64)
  (.var 16) (.imm 120) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64)
  (.var 21) (.imm 56) (.store 8 (.imm 1) (.var 0) (.jump 0 [(.imm 1)]))))))))))))) (.jump 0 [(.imm
  0)]))))))] (.let2 (.cmp .ne .w32) (.var 6) (.imm 1) (.jnz (.var 0) (.let2 (.cmp .ne .w32) (.var
  7) (.imm 2) (.jnz (.var 0) (.ret [(.imm 0)]) (.jump 0 []))) (.jump 0 [])))))))))))

theorem ok_47 : UTblOkAt kissatModule kissatSigs 0 47 (.leaf uf_47) :=
  utbl_leaf_of_src (localIdx := 3) mem_of_Watch rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_push_watch_impl` (id 48, `Src.Watch[4]`). -/
@[expose] noncomputable def uf_48 : UFlat :=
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
  (.var 5) (.var 0) (.group [(.jump 2 [])] (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.group [(.let2 (.cmp .eq .w64) (.var 1) (.var 21) (.jnz (.var 0) (.let2 (.sub .w64) (.var 20)
  (.var 22) (.let2 (.cmp .ule .w64) (.var 25) (.var 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 4)
  (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.store 4 (.var 37) (.var 0) (.group [(.let2 (.add
  .w64) (.var 20) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20) (.var
  0) (.let1 (.trunc .w32) (.var 10) (.let1 (.trunc .w32) (.var 32) (.let2 (.add .w32) (.var 1)
  (.var 0) (.store 4 (.var 0) (.var 3) (.let2 (.add .w64) (.var 12) (.var 34) (.let2 (.add .w64)
  (.var 46) (.imm 56) (.store 8 (.var 1) (.var 0) (.ret [(.imm 1)])))))))))))] (.let2 (.cmp .eq
  .w64) (.var 28) (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 7) (.imm 1) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0) (.store 4 (.var 40) (.var 0) (.jump 0
  []))))) (.jump 0 []))))))) (.jump 1 [])))) (.jump 1 [])))] (.let2 (.add .w64) (.var 1) (.var 23)
  (.let2 (.cmp .ule .w64) (.var 0) (.var 22) (.jnz (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 4)
  (.let2 (.add .w64) (.var 14) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm
  4294967295) (.jnz (.var 0) (.group [(.let2 (.mul .w64) (.var 7) (.imm 4) (.let2 (.add .w64) (.var
  18) (.var 0) (.store 4 (.var 40) (.var 0) (.group [(.let2 (.add .w64) (.var 23) (.imm 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.let1 (.trunc .w32) (.var
  13) (.let1 (.trunc .w32) (.var 35) (.let2 (.add .w32) (.var 1) (.var 0) (.store 4 (.var 0) (.var
  3) (.group [(.ret [(.imm 1)])] (.let2 (.add .w64) (.var 48) (.imm 464) (.load 8 (.var 0) (.let2
  (.cmp .uge .w64) (.var 0) (.var 39) (.jnz (.var 0) (.let2 (.add .w64) (.var 51) (.imm 464) (.load
  8 (.var 0) (.let2 (.sub .w64) (.var 0) (.var 42) (.let2 (.add .w64) (.var 54) (.imm 464) (.store
  8 (.var 1) (.var 0) (.jump 0 [])))))) (.jump 0 [])))))))))))))] (.let2 (.cmp .eq .w64) (.var 31)
  (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 10) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 22) (.var 0) (.store 4 (.var 43) (.var 0) (.jump 0 []))))) (.jump 0
  [])))))))] (.let2 (.cmp .eq .w64) (.var 29) (.imm 1) (.jnz (.var 0) (.jump 0 []) (.let2 (.add
  .w64) (.var 8) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20) (.var
  0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.jump 0
  []) (.jump 1 [])))))))))) (.jump 0 [])))))) (.jump 0 []))))) (.let2 (.sub .w64) (.var 19) (.var
  21) (.let2 (.cmp .ule .w64) (.var 24) (.var 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 23) (.imm
  4) (.let2 (.add .w64) (.var 14) (.var 0) (.store 4 (.var 36) (.var 0) (.group [(.let2 (.mul .w64)
  (.var 19) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0) (.let1 (.trunc .w32) (.var 27) (.store 4
  (.var 0) (.var 1) (.let2 (.add .w64) (.var 22) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 22) (.var 0) (.let1 (.trunc .w32) (.var 33) (.store 4 (.var 0) (.var 1)
  (.let2 (.add .w64) (.var 32) (.var 34) (.let2 (.add .w64) (.var 46) (.imm 56) (.store 8 (.var 1)
  (.var 0) (.ret [(.imm 1)])))))))))))))] (.let2 (.cmp .eq .w64) (.var 27) (.imm 2) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 26) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 18) (.var 0) (.store 4 (.var 39) (.var 0) (.jump 0 []))))) (.jump 0 []))))))) (.jump 0
  []))))))))))))))))))))))))] (.group [(.let2 (.add .w64) (.var 16) (.imm 464) (.load 8 (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.mul .w64) (.var 6) (.imm 3) (.let2 (.cmp .ult .w64)
  (.var 1) (.var 0) (.jnz (.var 0) (.jump 1 []) (.jump 2 [])))))))] (.let2 (.cmp .ule .w64) (.var
  3) (.imm 262144) (.jnz (.var 0) (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.mul .w64) (.var 3)
  (.imm 3) (.let2 (.cmp .ult .w64) (.var 1) (.var 0) (.jnz (.var 0) (.jump 1 []) (.jump 0 [])))))
  (.jump 0 []))))) (.jump 0 [])))))))))] (.let2 (.cmp .ne .w32) (.var 6) (.imm 1) (.jnz (.var 0)
  (.let2 (.cmp .ne .w32) (.var 7) (.imm 2) (.jnz (.var 0) (.ret [(.imm 0)]) (.jump 0 []))) (.jump 0
  [])))))))))))

theorem ok_48 : UTblOkAt kissatModule kissatSigs 0 48 (.leaf uf_48) :=
  utbl_leaf_of_src (localIdx := 4) mem_of_Watch rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_defrag_vectors` (id 49, `Src.Watch[5]`). -/
@[expose] noncomputable def uf_49 : UFlat :=
  (.call 46 [(.var 0)] (.ret []))

theorem ok_49 : UTblOkAt kissatModule kissatSigs 0 49 (.leaf uf_49) :=
  utbl_leaf_of_src (localIdx := 5) mem_of_Watch rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_push_watch` (id 50, `Src.Watch[6]`). -/
@[expose] noncomputable def uf_50 : UFlat :=
  (.call 48 [(.var 4), (.var 3), (.var 2), (.var 1), (.var 0)] (.ret [(.var 0)]))

theorem ok_50 : UTblOkAt kissatModule kissatSigs 0 50 (.leaf uf_50) :=
  utbl_leaf_of_src (localIdx := 6) mem_of_Watch rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_unwatch_large` (id 52, `Src.Watch[8]`). -/
@[expose] noncomputable def uf_52 : UFlat :=
  (.let1 .id (.var 1) (.let2 (.add .w64) (.var 3) (.imm 776) (.load 8 (.var 0) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.cmp .uge .w64) (.var 4) (.var 0)
  (.jnz (.var 0) (.ret []) (.let2 .and (.var 6) (.imm 2147483648) (.let2 (.cmp .ne .w32) (.var 0)
  (.imm 0) (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 10) (.imm 104) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 12) (.imm 120) (.load 8 (.var 0) (.let1 .id (.var 13) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 6) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 .id (.var 20) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm
  1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.imm 2) (.jnz (.var 0) (.ret []) (.let2
  (.add .w64) (.var 9) (.var 1) (.group [(.let2 (.cmp .uge .w64) (.var 0) (.var 1) (.jnz (.var 0)
  (.ret []) (.let2 (.add .w64) (.var 1) (.imm 2) (.group [(.group [(.let2 (.add .w64) (.var 0)
  (.imm 4) (.let2 (.cmp .ule .w64) (.var 0) (.var 8) (.jnz (.var 0) (.let2 (.mul .w64) (.var 2)
  (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0) (.let2 (.mul .w64) (.var 5) (.imm 4) (.let2 (.add
  .w64) (.var 29) (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 8)
  (.let2 (.add .w64) (.var 4) (.var 0) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 8) (.var 0) (.load 8 (.var 0) (.let1
  (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 10)
  (.var 0) (.store 8 (.var 7) (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.mul .w64) (.var
  0) (.imm 8) (.let2 (.add .w64) (.var 13) (.var 0) (.store 8 (.var 6) (.var 0) (.let2 (.add .w64)
  (.var 21) (.imm 4) (.let2 (.add .w64) (.var 21) (.imm 4) (.jump 0 [(.var 1), (.var
  0)]))))))))))))))))))))))) (.group [(.group [(.let2 (.sub .w64) (.var 11) (.imm 2) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0) (.store 4 (.imm 4294967295) (.var
  0) (.let2 (.sub .w64) (.var 14) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 33) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let1 .id (.var 47) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 41) (.var 0) (.let2 (.sub .w64) (.var 25)
  (.imm 2) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 2) (.let2 (.add .w64) (.var 56)
  (.imm 464) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 2) (.let2 (.add .w64) (.var 59)
  (.imm 464) (.store 8 (.var 1) (.var 0) (.ret [])))))))))))))))))))))))] (.let2 (.cmp .ult .w64)
  (.var 0) (.var 11) (.jnz (.var 0) (.let2 (.mul .w64) (.var 2) (.imm 4) (.let2 (.add .w64) (.var
  30) (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.load 4
  (.var 0) (.store 4 (.var 0) (.var 3) (.jump 0 []))))))) (.jump 0 []))))] (.let2 (.add .w64) (.var
  2) (.imm 2) (.let2 (.cmp .ule .w64) (.var 0) (.var 10) (.jnz (.var 0) (.let2 (.mul .w64) (.var 4)
  (.imm 4) (.let2 (.add .w64) (.var 29) (.var 0) (.let2 (.mul .w64) (.var 7) (.imm 4) (.let2 (.add
  .w64) (.var 31) (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 8)
  (.let2 (.add .w64) (.var 2) (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var
  0) (.imm 8) (.let2 (.add .w64) (.var 7) (.var 0) (.load 8 (.var 0) (.store 8 (.var 0) (.var 4)
  (.let2 (.add .w64) (.var 16) (.imm 2) (.let2 (.add .w64) (.var 16) (.imm 2) (.jump 0 [(.var 1),
  (.var 0)]))))))))))))))) (.jump 0 [(.var 5), (.var 4)]))))))))] (.jump 0 [(.var 1), (.var 0)]))]
  (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2
  (.cmp .ult .w64) (.var 2) (.var 5) (.jnz (.var 0) (.let2 (.mul .w64) (.var 5) (.imm 4) (.let2
  (.add .w64) (.var 24) (.var 0) (.let2 (.mul .w64) (.var 5) (.imm 4) (.let2 (.add .w64) (.var 26)
  (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 3) (.let2 (.add .w64) (.var 10) (.imm 1)
  (.let2 (.add .w64) (.var 9) (.imm 1) (.jump 0 [(.var 1), (.var 0)]))))))))) (.jump 0 [(.var 5),
  (.var 3)]))) (.jump 0 [(.var 4), (.var 2)]))))))))] (.let2 .and (.var 29) (.imm 1073741824)
  (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 .and (.var 31) (.imm 1073741823)
  (.let2 (.add .w64) (.var 13) (.imm 1) (.group [(.jump 1 [(.var 1)])] (.group [(.let2 (.cmp .ult
  .w64) (.var 0) (.var 5) (.jnz (.var 0) (.group [(.let2 (.add .w64) (.var 2) (.imm 1) (.jump 1
  [(.var 0)]))] (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0) (.load 4
  (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.var 6) (.jnz (.var 0) (.let2 (.sub .w64) (.var 5)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 29) (.var 0) (.load 4
  (.var 0) (.let2 .and (.var 0) (.imm 3221225472) (.let2 (.cmp .eq .w32) (.var 0) (.imm 1073741824)
  (.jnz (.var 0) (.let2 (.sub .w64) (.var 11) (.imm 1) (.jump 2 [(.var 0), (.var 12)])) (.jump 0
  [(.var 16)])))))))) (.jump 0 [(.var 10)]))))))) (.jump 1 [(.var 6), (.var 1)])))] (.jump 0 [(.var
  0)]))))) (.let2 (.add .w64) (.var 12) (.imm 2) (.group [(.jump 1 [(.var 1)])] (.group [(.let2
  (.cmp .uge .w64) (.var 0) (.var 1) (.jnz (.var 0) (.let2 (.sub .w64) (.var 1) (.imm 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0) (.load 4 (.var 0) (.let2
  (.cmp .eq .w32) (.var 0) (.var 38) (.jnz (.var 0) (.let2 (.sub .w64) (.var 6) (.imm 2) (.jump 1
  [(.var 0), (.var 7)])) (.let2 (.sub .w64) (.var 6) (.imm 2) (.let2 (.lshr .w32) (.var 2) (.imm
  31) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 2) (.var 0) (.jump 0 [(.var 0)])))))))))))
  (.jump 1 [(.var 5), (.var 1)])))] (.jump 0 [(.var 3)]))))))))))))))))))))))))))))))))))))))))

theorem ok_52 : UTblOkAt kissatModule kissatSigs 0 52 (.leaf uf_52) :=
  utbl_leaf_of_src (localIdx := 8) mem_of_Watch rfl rfl (by t_kernel_rfl)

end

end LeanQbe.T.Examples.Kissat.NvCdcl
