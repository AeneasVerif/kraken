/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.NvTier2.Sigs
import LeanQbe.T.FlatLemmas

/-!
# CEC Tier-2 CEC Core Leaf Certification Partition 2 (`Cec.NvTier2.UTblLeafC2`)

Certifies the remaining 16 CEC Core `UFlat` leaves (`ConeSat`, `Driver`, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.NvTier2

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.NvCdcl

public section
/-- `UFlat` for `cec_cone_dimacs_bytes` (id 500, `Cec.Src.ConeSat[6]`). -/
@[expose] def uf_500 : UFlat :=
  (.let2 (.mul .w32) (.imm 3) (.var 1) (.let2 (.add .w32) (.var 0) (.imm 2) (.group [(.call 437
  [(.var 3)] (.let2 (.add .w64) (.imm 8) (.var 0) (.call 437 [(.var 2)] (.let2 (.add .w64) (.var
  1) (.var 0) (.let2 (.add .w64) (.var 11) (.imm 120) (.load 8 (.var 0) (.let2 (.add .w64) (.var
  13) (.imm 72) (.load 8 (.var 0) (.let2 (.add .w64) (.var 15) (.imm 104) (.load 8 (.var 0)
  (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 16) (.jnz (.var 0) (.let1 .id (.var 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.load 4 (.var 0) (.let1
  .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 11) (.var 0) (.load
  8 (.var 0) (.let2 .and (.var 0) (.imm 4294967295) (.let1 (.trunc .w32) (.var 0) (.let1 (.sext
  .w32 .w64) (.imm 32) (.let2 (.lshr .w64) (.var 3) (.var 0) (.let1 (.trunc .w32) (.var 0)
  (.let1 .id (.var 9) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0)
  (.load 4 (.var 0) (.let2 (.shl .w32) (.var 0) (.imm 1) (.let2 (.lshr .w32) (.var 8) (.imm 1)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0)
  (.load 4 (.var 0) (.let2 (.shl .w32) (.var 0) (.imm 1) (.let2 .and (.var 14) (.imm 1) (.let2
  .or (.var 1) (.var 0) (.let2 (.lshr .w32) (.var 13) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.load 4 (.var 0) (.let2 (.shl
  .w32) (.var 0) (.imm 1) (.let2 .and (.var 19) (.imm 1) (.let2 .or (.var 1) (.var 0) (.let2
  .xor (.var 16) (.imm 1) (.call 438 [(.var 0)] (.let2 (.add .w64) (.var 38) (.var 0) (.call 438
  [(.var 11)] (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 2) (.let2
  .xor (.var 22) (.imm 1) (.call 438 [(.var 0)] (.let2 (.add .w64) (.var 2) (.var 0) (.call 438
  [(.var 9)] (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 2) (.call
  438 [(.var 28)] (.let2 (.add .w64) (.var 1) (.var 0) (.let2 .xor (.var 22) (.imm 1) (.call 438
  [(.var 0)] (.let2 (.add .w64) (.var 2) (.var 0) (.let2 .xor (.var 17) (.imm 1) (.call 438
  [(.var 0)] (.let2 (.add .w64) (.var 2) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 2) (.let2
  (.add .w32) (.var 56) (.imm 1) (.jump 0 [(.var 1), (.var
  0)]))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.let2 (.lshr .w32) (.var 19)
  (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 6)
  (.var 0) (.load 4 (.var 0) (.let2 (.shl .w32) (.var 0) (.imm 1) (.let2 .and (.var 25) (.imm 1)
  (.let2 .or (.var 1) (.var 0) (.let2 (.cmp .ule .w32) (.var 26) (.imm 1) (.jnz (.var 0) (.let2
  .and (.var 27) (.imm 1) (.let2 .xor (.var 2) (.var 0) (.call 438 [(.var 0)] (.let2 (.add .w64)
  (.var 14) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 2) (.ret [(.var 0)])))))) (.let2 (.lshr
  .w32) (.var 27) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 15) (.var 0) (.load 4 (.var 0) (.let2 (.shl .w32) (.var 0) (.imm 1) (.let2 .and
  (.var 33) (.imm 1) (.let2 .or (.var 1) (.var 0) (.call 438 [(.var 9)] (.let2 (.add .w64) (.var
  20) (.var 0) (.call 438 [(.var 2)] (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.add .w64)
  (.var 0) (.imm 2) (.let2 .xor (.var 14) (.imm 1) (.call 438 [(.var 0)] (.let2 (.add .w64)
  (.var 2) (.var 0) (.let2 .xor (.var 8) (.imm 1) (.call 438 [(.var 0)] (.let2 (.add .w64) (.var
  2) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 2) (.ret [(.var
  0)])))))))))))))))))))))))))))))))))] (.jump 0 [(.var 6), (.imm 0)]))))))))))))] (.let2 (.cmp
  .ule .w32) (.var 4) (.imm 1) (.jnz (.var 0) (.let2 (.mul .w32) (.imm 3) (.var 4) (.let2 (.add
  .w32) (.var 0) (.imm 1) (.jump 0 [(.var 0)]))) (.jump 0 [(.var 1)]))))))

theorem ok_500 : UTblOkAt cecRawMod cecSigs 0 500 (.leaf uf_500) :=
  utbl_leaf_of_cec_src (localIdx := 6) mem_cec_of_ConeSat rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_write_cone_dimacs` (id 501, `Cec.Src.ConeSat[7]`). -/
@[expose] def uf_501 : UFlat :=
  (.let2 (.mul .w32) (.imm 3) (.var 1) (.let2 (.add .w32) (.var 0) (.imm 2) (.group [(.let2
  (.add .w64) (.var 7) (.imm 136) (.load 8 (.var 0) (.call 441 [(.var 0), (.var 5), (.var 2)]
  (.let2 (.add .w64) (.var 10) (.imm 120) (.load 8 (.var 0) (.let2 (.add .w64) (.var 12) (.imm
  72) (.load 8 (.var 0) (.let2 (.add .w64) (.var 14) (.imm 104) (.load 8 (.var 0) (.group
  [(.let2 (.cmp .ult .w32) (.var 0) (.var 15) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.load 4 (.var 0) (.let1 .id
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 11) (.var 0) (.load 8
  (.var 0) (.let2 .and (.var 0) (.imm 4294967295) (.let1 (.trunc .w32) (.var 0) (.let1 (.sext
  .w32 .w64) (.imm 32) (.let2 (.lshr .w64) (.var 3) (.var 0) (.let1 (.trunc .w32) (.var 0)
  (.let1 .id (.var 9) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0)
  (.load 4 (.var 0) (.let2 (.shl .w32) (.var 0) (.imm 1) (.let2 (.lshr .w32) (.var 8) (.imm 1)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0)
  (.load 4 (.var 0) (.let2 (.shl .w32) (.var 0) (.imm 1) (.let2 .and (.var 14) (.imm 1) (.let2
  .or (.var 1) (.var 0) (.let2 (.lshr .w32) (.var 13) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.load 4 (.var 0) (.let2 (.shl
  .w32) (.var 0) (.imm 1) (.let2 .and (.var 19) (.imm 1) (.let2 .or (.var 1) (.var 0) (.let2
  .xor (.var 16) (.imm 1) (.call 440 [(.var 37), (.var 0)] (.call 440 [(.var 0), (.var 10)]
  (.call 442 [(.var 0)] (.let2 .xor (.var 20) (.imm 1) (.call 440 [(.var 1), (.var 0)] (.call
  440 [(.var 0), (.var 6)] (.call 442 [(.var 0)] (.call 440 [(.var 0), (.var 24)] (.let2 .xor
  (.var 17) (.imm 1) (.call 440 [(.var 1), (.var 0)] (.let2 .xor (.var 11) (.imm 1) (.call 440
  [(.var 1), (.var 0)] (.call 442 [(.var 0)] (.let2 (.add .w32) (.var 49) (.imm 1) (.jump 0
  [(.var 1), (.var 0)])))))))))))))))))))))))))))))))))))))))))))))))))) (.let2 (.lshr .w32)
  (.var 18) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 6) (.var 0) (.load 4 (.var 0) (.let2 (.shl .w32) (.var 0) (.imm 1) (.let2 .and (.var 24)
  (.imm 1) (.let2 .or (.var 1) (.var 0) (.let2 (.cmp .ule .w32) (.var 25) (.imm 1) (.jnz (.var
  0) (.let2 .and (.var 26) (.imm 1) (.let2 .xor (.var 2) (.var 0) (.call 440 [(.var 13), (.var
  0)] (.call 442 [(.var 0)] (.let2 (.add .w64) (.var 32) (.imm 136) (.load 8 (.var 0) (.let2
  (.sub .w64) (.var 2) (.var 0) (.ret [(.var 0)])))))))) (.let2 (.lshr .w32) (.var 26) (.imm 1)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0)
  (.load 4 (.var 0) (.let2 (.shl .w32) (.var 0) (.imm 1) (.let2 .and (.var 32) (.imm 1) (.let2
  .or (.var 1) (.var 0) (.call 440 [(.var 19), (.var 9)] (.call 440 [(.var 0), (.var 1)] (.call
  442 [(.var 0)] (.let2 .xor (.var 12) (.imm 1) (.call 440 [(.var 1), (.var 0)] (.let2 .xor
  (.var 5) (.imm 1) (.call 440 [(.var 1), (.var 0)] (.call 442 [(.var 0)] (.let2 (.add .w64)
  (.var 44) (.imm 136) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 2) (.var 0) (.ret [(.var
  0)]))))))))))))))))))))))))))))))))] (.jump 0 [(.var 6), (.imm 0)])))))))))))] (.let2 (.cmp
  .ule .w32) (.var 4) (.imm 1) (.jnz (.var 0) (.let2 (.mul .w32) (.imm 3) (.var 4) (.let2 (.add
  .w32) (.var 0) (.imm 1) (.jump 0 [(.var 0)]))) (.jump 0 [(.var 1)]))))))

theorem ok_501 : UTblOkAt cecRawMod cecSigs 0 501 (.leaf uf_501) :=
  utbl_leaf_of_cec_src (localIdx := 7) mem_cec_of_ConeSat rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_cone_refute_kissat` (id 502, `Cec.Src.ConeSat[8]`). -/
@[expose] def uf_502 : UFlat :=
  (.call 500 [(.var 4), (.var 3), (.var 2), (.var 1), (.var 0)] (.let2 (.add .w64) (.var 5)
  (.imm 220) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.cmp .ugt .w64) (.var 3) (.var 0)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.call 501 [(.var 9), (.var 8), (.var 7), (.var 6), (.var 5)]
  (.let2 (.cmp .ne .w64) (.var 0) (.var 5) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64)
  (.var 11) (.imm 224) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 12) (.imm 228)
  (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 13) (.imm 136) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 15) (.imm 144) (.load 8 (.var 0) (.let2 (.add .w64) (.var 17) (.imm 8)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 19) (.imm 144) (.load 8 (.var 0) (.let2 (.sub .w64)
  (.var 2) (.var 0) (.let2 (.add .w64) (.var 22) (.imm 176) (.load 8 (.var 0) (.call 420 [(.var
  9), (.var 14), (.var 7), (.var 2), (.var 0)] (.call 497 [(.var 25)] (.let2 (.cmp .eq .w64)
  (.var 1) (.imm 20) (.ret [(.var 0)]))))))))))))))))))))))))))))

theorem ok_502 : UTblOkAt cecRawMod cecSigs 0 502 (.leaf uf_502) :=
  utbl_leaf_of_cec_src (localIdx := 8) mem_cec_of_ConeSat rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_cone_refute` (id 503, `Cec.Src.ConeSat[9]`). -/
@[expose] def uf_503 : UFlat :=
  (.let2 (.cmp .eq .w32) (.var 3) (.var 2) (.jnz (.var 0) (.ret [(.imm 1)]) (.let2 .xor (.var 3)
  (.imm 1) (.let2 (.cmp .eq .w32) (.var 5) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.group
  [(.let2 (.cmp .ult .w32) (.var 1) (.imm 2) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.lshr
  .w32) (.var 2) (.imm 1) (.let2 (.add .w64) (.var 11) (.imm 208) (.load 4 (.var 0) (.let2 (.cmp
  .uge .w32) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.group [(.call 496 [(.var 14),
  (.var 6), (.var 5), (.var 11)] (.jnz (.var 1) (.call 499 [(.var 16), (.var 8), (.var 7), (.var
  13), (.var 0), (.var 12)] (.group [(.call 495 [(.var 18), (.var 2)] (.ret [(.var 0)]))] (.jnz
  (.var 0) (.jump 0 [(.var 0)]) (.call 502 [(.var 17), (.var 9), (.var 8), (.var 14), (.var 1)]
  (.jump 0 [(.var 0)]))))) (.ret [(.imm 0)])))] (.let2 (.cmp .uge .w32) (.var 5) (.imm 2) (.jnz
  (.var 0) (.let2 (.lshr .w32) (.var 6) (.imm 1) (.let2 (.add .w64) (.var 16) (.imm 208) (.load
  4 (.var 0) (.let2 (.cmp .uge .w32) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.jump 0
  [])))))) (.jump 0 [])))))))))))] (.let2 (.cmp .ult .w32) (.var 6) (.imm 2) (.jnz (.var 0)
  (.jump 0 [(.var 6), (.var 7)]) (.jump 0 [(.var 7), (.var 6)])))))))))

theorem ok_503 : UTblOkAt cecRawMod cecSigs 0 503 (.leaf uf_503) :=
  utbl_leaf_of_cec_src (localIdx := 9) mem_cec_of_ConeSat rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_check_equiv_sat` (id 504, `Cec.Src.ConeSat[10]`). -/
@[expose] def uf_504 : UFlat :=
  (.let2 (.add .w64) (.var 4) (.imm 184) (.load 4 (.var 0) (.let2 (.cmp .ule .w32) (.var 5)
  (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 7) (.imm 204) (.load 4
  (.var 0) (.let2 (.cmp .uge .w32) (.var 8) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2
  .and (.var 7) (.imm 1) (.let2 (.lshr .w32) (.var 8) (.imm 1) (.let1 .id (.var 0) (.group
  [(.let2 (.add .w64) (.var 14) (.imm 80) (.load 8 (.var 0) (.group [(.call 489 [(.var 17),
  (.var 13)] (.jnz (.var 0) (.let1 .id (.var 17) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 4) (.var 0) (.load 4 (.var 0) (.call 503 [(.var 22), (.var 0), (.var 5),
  (.var 18), (.var 8)] (.jnz (.var 0) (.let1 .id (.var 22) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 9) (.var 0) (.store 4 (.var 9) (.var 0) (.ret [(.imm 1)]))))) (.ret
  [(.imm 0)]))))))) (.ret [(.imm 0)])))] (.let2 (.cmp .eq .w32) (.var 5) (.imm 0) (.jnz (.var 0)
  (.let2 (.lshr .w32) (.var 15) (.imm 1) (.let2 (.add .w64) (.var 18) (.imm 208) (.load 4 (.var
  0) (.let2 (.cmp .uge .w32) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.jump 0 [(.var
  19)])))))) (.let2 (.lshr .w32) (.var 15) (.imm 1) (.let2 (.add .w64) (.var 18) (.imm 204)
  (.load 4 (.var 0) (.let2 (.cmp .uge .w32) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)])
  (.call 488 [(.var 5), (.var 19)] (.jump 0 [(.var 0)]))))))))))))] (.let2 (.cmp .eq .w64) (.var
  0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 16384)]) (.group [(.jump 1 [(.var 0)])] (.let2
  (.cmp .ugt .w64) (.var 1) (.imm 1048576) (.jnz (.var 0) (.jump 0 [(.imm 1048576)]) (.jump 0
  [(.var 2)]))))))))))))))))))

theorem ok_504 : UTblOkAt cecRawMod cecSigs 0 504 (.leaf uf_504) :=
  utbl_leaf_of_cec_src (localIdx := 10) mem_cec_of_ConeSat rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_fold_miter_xor` (id 505, `Cec.Src.ConeSat[11]`). -/
@[expose] def uf_505 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 96) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 80)
  (.load 8 (.var 0) (.group [(.let2 (.add .w64) (.var 6) (.imm 196) (.load 4 (.var 0) (.let2
  (.cmp .ult .w32) (.var 2) (.var 0) (.jnz (.var 0) (.let1 .id (.var 3) (.let2 (.mul .w64) (.var
  0) (.imm 8) (.let2 (.add .w64) (.var 9) (.var 0) (.load 8 (.var 0) (.let2 .and (.var 0) (.imm
  4294967295) (.let1 (.trunc .w32) (.var 0) (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.lshr
  .w64) (.var 3) (.var 0) (.let1 (.trunc .w32) (.var 0) (.call 488 [(.var 14), (.var 3)] (.call
  488 [(.var 15), (.var 1)] (.call 491 [(.var 20), (.var 1), (.var 0)] (.let2 (.cmp .eq .w32)
  (.var 0) (.imm 4294967295) (.jnz (.var 0) (.ret [(.imm 4294967295)]) (.call 492 [(.var 22),
  (.var 17), (.var 1)] (.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.ret
  [(.imm 4294967295)]) (.let2 (.add .w32) (.var 18) (.imm 1) (.jump 0 [(.var 2), (.var
  0)]))))))))))))))))))) (.ret [(.var 4)])))))] (.jump 0 [(.imm 0), (.imm 0)]))))))

theorem ok_505 : UTblOkAt cecRawMod cecSigs 0 505 (.leaf uf_505) :=
  utbl_leaf_of_cec_src (localIdx := 11) mem_cec_of_ConeSat rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_check_output_sat` (id 506, `Cec.Src.ConeSat[12]`). -/
@[expose] def uf_506 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 204) (.load 4 (.var 0) (.let2 (.add .w64) (.var 3) (.imm
  192) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm
  0)]) (.let2 (.add .w64) (.var 6) (.imm 232) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0)
  (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 9) (.imm 236) (.load 4
  (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 505
  [(.var 12)] (.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.ret [(.imm 0)])
  (.call 489 [(.var 14), (.var 13)] (.jnz (.var 0) (.call 503 [(.var 15), (.var 2), (.imm 0),
  (.var 14), (.imm 16384)] (.jnz (.var 0) (.let2 (.add .w64) (.var 16) (.imm 232) (.store 4
  (.imm 1) (.var 0) (.ret [(.imm 1)]))) (.ret [(.imm 0)]))) (.ret [(.imm 0)]))))))))))))))))))))

theorem ok_506 : UTblOkAt cecRawMod cecSigs 0 506 (.leaf uf_506) :=
  utbl_leaf_of_cec_src (localIdx := 12) mem_cec_of_ConeSat rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_compute_layout` (id 511, `Cec.Src.Driver[0]`). -/
@[expose] def uf_511 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 212) (.load 4 (.var 0) (.let2 (.mul .w32) (.imm 2) (.var 0)
  (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 1) (.jnz (.var 0) (.let2 (.cmp .uge .w32)
  (.var 1) (.imm 268435456) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.mul .w32) (.var 2) (.imm
  2) (.jump 0 [(.var 0)])))) (.let2 (.add .w64) (.var 5) (.imm 216) (.store 4 (.var 2) (.var 0)
  (.load 8 (.var 6) (.let2 (.add .w64) (.var 0) (.imm 240) (.let2 (.add .w64) (.var 8) (.imm
  212) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 12) (.imm 192) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 8) (.let2 (.add .w64) (.var 16) (.imm 212) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 20) (.imm 192) (.load 4 (.var 0) (.let1
  .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 0) (.imm 7) (.let2
  .and (.var 0) (.imm 18446744073709551608) (.let1 .id (.var 22) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 0) (.imm 7) (.let2 .and (.var 0) (.imm 18446744073709551608)
  (.let2 (.add .w64) (.var 30) (.imm 196) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 18) (.var 14) (.let2 (.add .w64) (.var 0)
  (.var 9) (.let2 (.add .w64) (.var 0) (.var 6) (.let2 (.add .w64) (.var 0) (.var 3) (.let2
  (.mul .w64) (.imm 3) (.var 26) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var
  0) (.imm 16) (.let2 (.add .w64) (.var 41) (.imm 8) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64)
  (.var 35) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 44) (.imm 8)
  (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.var 38) (.let2 (.add .w64) (.var 6) (.imm 128)
  (.let2 (.cmp .ult .w64) (.var 1) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64)
  (.var 49) (.imm 64) (.store 8 (.var 42) (.var 0) (.let2 (.add .w64) (.var 42) (.var 34) (.let2
  (.add .w64) (.var 51) (.imm 72) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var
  32) (.let2 (.add .w64) (.var 53) (.imm 80) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64)
  (.var 1) (.var 28) (.let2 (.add .w64) (.var 55) (.imm 88) (.store 8 (.var 1) (.var 0) (.let2
  (.add .w64) (.var 1) (.var 26) (.let2 (.add .w64) (.var 57) (.imm 96) (.store 8 (.var 1) (.var
  0) (.let2 (.add .w64) (.var 1) (.var 24) (.let2 (.add .w64) (.var 59) (.imm 104) (.store 8
  (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 48) (.let2 (.add .w64) (.var 61) (.imm
  112) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 50) (.let2 (.add .w64)
  (.var 63) (.imm 120) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 52) (.let2
  (.add .w64) (.var 65) (.imm 128) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.imm
  16) (.let2 (.add .w64) (.var 67) (.imm 8) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.var
  2) (.let2 (.add .w64) (.var 70) (.imm 212) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.mul
  .w64) (.imm 128) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 128) (.group [(.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.lshr .w64) (.var 7) (.var 0) (.group [(.group [(.let2 .and (.var 0)
  (.imm 18446744073709551608) (.let2 (.cmp .ult .w64) (.var 0) (.imm 64) (.jnz (.var 0) (.ret
  [(.imm 0)]) (.let2 (.cmp .ule .w64) (.var 12) (.var 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2
  (.add .w64) (.var 83) (.imm 136) (.store 8 (.var 17) (.var 0) (.let1 (.trunc .w32) (.var 3)
  (.let2 (.add .w64) (.var 85) (.imm 220) (.store 4 (.var 1) (.var 0) (.let2 (.add .w64) (.var
  19) (.var 5) (.let2 (.add .w64) (.var 87) (.imm 144) (.store 8 (.var 1) (.var 0) (.ret [(.imm
  1)]))))))))))))))] (.let2 (.cmp .ugt .w64) (.var 3) (.var 0) (.jnz (.var 0) (.jump 0 [(.var
  1)]) (.jump 0 [(.var 4)]))))] (.let2 (.add .w64) (.imm 524288) (.imm 65536) (.let2 (.cmp .uge
  .w64) (.var 9) (.var 0) (.jnz (.var 0) (.let2 (.sub .w64) (.var 10) (.imm 524288) (.jump 0
  [(.var 0)])) (.jump 0 [(.var 2)])))))))] (.let2 (.cmp .ugt .w64) (.var 0) (.imm 268435456)
  (.jnz (.var 0) (.jump 0 [(.imm 268435456)]) (.jump 0 [(.var
  1)]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))]
  (.jump 0 [(.imm 16)])))))

theorem ok_511 : UTblOkAt cecRawMod cecSigs 0 511 (.leaf uf_511) :=
  utbl_leaf_of_cec_src (localIdx := 0) mem_cec_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_init_tables` (id 512, `Cec.Src.Driver[1]`). -/
@[expose] def uf_512 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 80) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.store 4 (.imm 0)
  (.var 0) (.group [(.let2 (.add .w64) (.var 6) (.imm 184) (.load 4 (.var 0) (.let2 (.cmp .ule
  .w32) (.var 2) (.var 0) (.jnz (.var 0) (.let1 .id (.var 3) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 9) (.var 0) (.let2 (.mul .w32) (.imm 2) (.var 6) (.store 4 (.var
  0) (.var 1) (.let2 (.add .w32) (.var 7) (.imm 1) (.jump 0 [(.var 0)]))))))) (.group [(.let2
  (.add .w64) (.var 10) (.imm 192) (.load 4 (.var 0) (.let2 (.cmp .ult .w32) (.var 2) (.var 0)
  (.jnz (.var 0) (.let1 .id (.var 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 13) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w32) (.var 6) (.imm 1)
  (.jump 0 [(.var 0)])))))) (.let2 (.add .w64) (.var 13) (.imm 88) (.load 8 (.var 0) (.group
  [(.let2 (.add .w64) (.var 16) (.imm 216) (.load 4 (.var 0) (.let2 (.cmp .ult .w32) (.var 2)
  (.var 0) (.jnz (.var 0) (.let1 .id (.var 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 6) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w32) (.var 6) (.imm
  1) (.jump 0 [(.var 0)])))))) (.let2 (.add .w64) (.var 19) (.imm 104) (.load 8 (.var 0) (.group
  [(.let2 (.add .w64) (.var 22) (.imm 212) (.load 4 (.var 0) (.let2 (.cmp .ult .w32) (.var 2)
  (.var 0) (.jnz (.var 0) (.let1 .id (.var 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 6) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w32) (.var 6) (.imm
  1) (.jump 0 [(.var 0)])))))) (.let2 (.add .w64) (.var 25) (.imm 184) (.load 4 (.var 0) (.let2
  (.add .w32) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 28) (.imm 204) (.store 4 (.var 1) (.var
  0) (.let2 (.add .w64) (.var 29) (.imm 184) (.load 4 (.var 0) (.let2 (.add .w32) (.var 0) (.imm
  1) (.let2 (.add .w64) (.var 32) (.imm 208) (.store 4 (.var 1) (.var 0) (.let2 (.add .w64)
  (.var 33) (.imm 232) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 34) (.imm 236)
  (.store 4 (.imm 0) (.var 0) (.ret [])))))))))))))))))))] (.jump 0 [(.imm 0)]))))))))] (.jump 0
  [(.imm 0)]))))))))] (.jump 0 [(.var 3)]))))))] (.jump 0 [(.imm 1)]))))))))

theorem ok_512 : UTblOkAt cecRawMod cecSigs 0 512 (.leaf uf_512) :=
  utbl_leaf_of_cec_src (localIdx := 1) mem_cec_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_parse_gates` (id 513, `Cec.Src.Driver[2]`). -/
@[expose] def uf_513 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 64) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 184)
  (.load 4 (.var 0) (.let2 (.add .w32) (.var 0) (.imm 1) (.group [(.let2 (.add .w64) (.var 9)
  (.imm 192) (.load 4 (.var 0) (.let2 (.cmp .ult .w32) (.var 5) (.var 0) (.jnz (.var 0) (.call
  486 [(.var 12)] (.jnz (.var 1) (.call 486 [(.var 14)] (.jnz (.var 1) (.let2 (.lshr .w32) (.var
  2) (.imm 1) (.let2 (.cmp .uge .w32) (.var 0) (.var 11) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2
  (.lshr .w32) (.var 2) (.imm 1) (.let2 (.cmp .uge .w32) (.var 0) (.var 13) (.jnz (.var 0) (.ret
  [(.imm 0)]) (.let1 .id (.var 14) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var
  20) (.var 0) (.let1 .id (.var 9) (.let1 .id (.var 8) (.let1 (.sext .w32 .w64) (.imm 32) (.let2
  (.shl .w64) (.var 1) (.var 0) (.let2 .or (.var 3) (.var 0) (.store 8 (.var 0) (.var 5) (.let2
  (.add .w32) (.var 22) (.imm 1) (.jump 0 [(.var 0), (.var 14), (.var 15), (.var
  13)]))))))))))))))))) (.ret [(.imm 0)]))) (.ret [(.imm 0)]))) (.ret [(.imm 1)])))))] (.jump 0
  [(.var 0), (.imm 0), (.imm 0), (.imm 0)])))))))

theorem ok_513 : UTblOkAt cecRawMod cecSigs 0 513 (.leaf uf_513) :=
  utbl_leaf_of_cec_src (localIdx := 2) mem_cec_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_parse_outs` (id 514, `Cec.Src.Driver[3]`). -/
@[expose] def uf_514 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 96) (.load 8 (.var 0) (.group [(.let2 (.add .w64) (.var 6)
  (.imm 196) (.load 4 (.var 0) (.let2 (.cmp .ult .w32) (.var 5) (.var 0) (.jnz (.var 0) (.call
  486 [(.var 9)] (.jnz (.var 1) (.call 486 [(.var 11)] (.jnz (.var 1) (.let2 (.lshr .w32) (.var
  2) (.imm 1) (.let2 (.add .w64) (.var 14) (.imm 192) (.load 4 (.var 0) (.let2 (.cmp .uge .w32)
  (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.lshr .w32) (.var 4) (.imm 1)
  (.let2 (.add .w64) (.var 18) (.imm 192) (.load 4 (.var 0) (.let2 (.cmp .uge .w32) (.var 2)
  (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 18) (.let2 (.mul .w64) (.var 0)
  (.imm 8) (.let2 (.add .w64) (.var 21) (.var 0) (.let1 .id (.var 13) (.let1 .id (.var 12)
  (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 .or (.var 3)
  (.var 0) (.store 8 (.var 0) (.var 5) (.let2 (.add .w32) (.var 26) (.imm 1) (.jump 0 [(.var 0),
  (.var 18), (.var 19), (.var 17)]))))))))))))))))))))) (.ret [(.imm 0)]))) (.ret [(.imm 0)])))
  (.let2 (.add .w64) (.var 9) (.imm 24) (.load 8 (.var 0) (.let2 (.add .w64) (.var 11) (.imm 32)
  (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 2) (.var 0) (.ret [(.var 0)]))))))))))] (.jump
  0 [(.imm 0), (.imm 0), (.imm 0), (.imm 0)]))))

theorem ok_514 : UTblOkAt cecRawMod cecSigs 0 514 (.leaf uf_514) :=
  utbl_leaf_of_cec_src (localIdx := 3) mem_cec_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_parse_problem` (id 515, `Cec.Src.Driver[4]`). -/
@[expose] def uf_515 : UFlat :=
  (.call 486 [(.var 0)] (.jnz (.var 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 843269443) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.call 486 [(.var 3)] (.jnz (.var 1) (.let2 (.cmp .ne .w32) (.var
  0) (.imm 2) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 486 [(.var 6)] (.jnz (.var 1) (.let2 (.sub
  .w32) (.imm 67108864) (.imm 1) (.let2 (.cmp .uge .w32) (.var 1) (.var 0) (.jnz (.var 0) (.ret
  [(.imm 0)]) (.call 486 [(.var 10)] (.jnz (.var 1) (.let2 (.sub .w32) (.imm 67108864) (.imm 1)
  (.let2 (.sub .w32) (.var 0) (.var 5) (.let2 (.cmp .uge .w32) (.var 2) (.var 0) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.call 486 [(.var 15)] (.jnz (.var 1) (.let2 (.cmp .eq .w32) (.var 0) (.imm
  0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .ugt .w32) (.var 1) (.imm 1048576) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 19) (.imm 184) (.store 4 (.var 12) (.var
  0) (.let2 (.add .w64) (.var 20) (.imm 188) (.store 4 (.var 9) (.var 0) (.let2 (.add .w32)
  (.var 13) (.imm 1) (.let2 (.add .w32) (.var 0) (.var 10) (.let2 (.add .w64) (.var 23) (.imm
  192) (.store 4 (.var 1) (.var 0) (.let2 (.add .w64) (.var 24) (.imm 196) (.store 4 (.var 8)
  (.var 0) (.let2 (.add .w64) (.var 25) (.imm 192) (.load 4 (.var 0) (.let2 (.mul .w32) (.imm 4)
  (.var 10) (.let2 (.add .w32) (.var 1) (.var 0) (.let2 (.add .w32) (.var 0) (.imm 1) (.let2
  .and (.var 0) (.imm 4294967294) (.let2 (.add .w64) (.var 31) (.imm 212) (.store 4 (.var 1)
  (.var 0) (.call 511 [(.var 32)] (.jnz (.var 0) (.call 512 [(.var 33)] (.call 513 [(.var 33)]
  (.jnz (.var 0) (.call 514 [(.var 34)] (.ret [(.var 0)])) (.ret [(.imm 0)])))) (.ret [(.imm
  0)]))))))))))))))))))))))))) (.ret [(.imm 0)]))))))) (.ret [(.imm 0)])))))) (.ret [(.imm
  0)]))))) (.ret [(.imm 0)]))))) (.ret [(.imm 0)])))

theorem ok_515 : UTblOkAt cecRawMod cecSigs 0 515 (.leaf uf_515) :=
  utbl_leaf_of_cec_src (localIdx := 4) mem_cec_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_exec_hint_op` (id 518, `Cec.Src.Driver[7]`). -/
@[expose] def uf_518 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 232) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm
  0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 3) (.imm 236) (.load 4 (.var 0)
  (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 487 [(.var
  6)] (.jnz (.var 1) (.call 487 [(.var 8)] (.jnz (.var 1) (.let2 (.cmp .eq .w32) (.var 2) (.imm
  1) (.jnz (.var 0) (.let2 (.cmp .ne .w32) (.var 1) (.imm 4) (.jnz (.var 0) (.ret [(.imm 0)])
  (.call 487 [(.var 12)] (.group [(.ret [(.var 0)])] (.jnz (.var 1) (.call 493 [(.var 14), (.var
  0)] (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)]))) (.jump 0 [(.imm 0)]))))))
  (.let2 (.cmp .eq .w32) (.var 3) (.imm 2) (.jnz (.var 0) (.let2 (.cmp .ult .w32) (.var 2) (.imm
  16) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w32) (.var 3) (.imm 16) (.let2 .and (.var
  0) (.imm 3) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.call
  487 [(.var 16)] (.jnz (.var 1) (.call 487 [(.var 18)] (.jnz (.var 1) (.call 487 [(.var 20)]
  (.jnz (.var 1) (.call 487 [(.var 22)] (.jnz (.var 1) (.let2 (.sub .w32) (.var 14) (.imm 16)
  (.let2 (.lshr .w32) (.var 0) (.imm 2) (.let2 (.cmp .ne .w32) (.var 2) (.var 0) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.call 504 [(.var 27), (.var 9), (.var 7), (.var 5), (.var 3)] (.ret [(.var
  0)])))))) (.ret [(.imm 0)]))) (.ret [(.imm 0)]))) (.ret [(.imm 0)]))) (.ret [(.imm
  0)]))))))))) (.let2 (.cmp .eq .w32) (.var 4) (.imm 6) (.jnz (.var 0) (.let2 (.cmp .ult .w32)
  (.var 3) (.imm 20) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w32) (.var 4) (.imm 20)
  (.let2 .and (.var 0) (.imm 3) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret
  [(.imm 0)]) (.call 487 [(.var 17)] (.jnz (.var 1) (.call 487 [(.var 19)] (.jnz (.var 1) (.call
  487 [(.var 21)] (.jnz (.var 1) (.call 487 [(.var 23)] (.jnz (.var 1) (.call 487 [(.var 25)]
  (.jnz (.var 1) (.let1 .id (.var 2) (.let1 .id (.var 1) (.let2 (.add .w64) (.var 1) (.var 0)
  (.let2 (.sub .w32) (.var 20) (.imm 20) (.let2 (.lshr .w32) (.var 0) (.imm 2) (.let1 .id (.var
  0) (.let2 (.cmp .ne .w64) (.var 3) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 510 [(.var
  34), (.var 15), (.var 13), (.var 11), (.var 9), (.var 7)] (.ret [(.var 0)])))))))))) (.ret
  [(.imm 0)]))) (.ret [(.imm 0)]))) (.ret [(.imm 0)]))) (.ret [(.imm 0)]))) (.ret [(.imm
  0)]))))))))) (.let2 (.cmp .eq .w32) (.var 5) (.imm 4) (.jnz (.var 0) (.let2 (.cmp .ult .w32)
  (.var 4) (.imm 4) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w32) (.var 5) (.imm 4) (.let2
  .and (.var 0) (.imm 3) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm
  0)]) (.call 487 [(.var 18)] (.jnz (.var 1) (.let2 (.sub .w32) (.var 10) (.imm 4) (.let2 (.lshr
  .w32) (.var 0) (.imm 2) (.let2 (.cmp .ne .w32) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm
  0)]) (.call 506 [(.var 23), (.var 3)] (.ret [(.var 0)])))))) (.ret [(.imm 0)]))))))))) (.let2
  (.cmp .eq .w32) (.var 6) (.imm 5) (.jnz (.var 0) (.call 517 [(.var 15), (.var 5)] (.ret [(.var
  0)])) (.ret [(.imm 0)]))))))))))) (.ret [(.imm 0)]))) (.ret [(.imm 0)])))))))))))

theorem ok_518 : UTblOkAt cecRawMod cecSigs 0 518 (.leaf uf_518) :=
  utbl_leaf_of_cec_src (localIdx := 7) mem_cec_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_init_ctx` (id 520, `Cec.Src.Driver[9]`). -/
@[expose] def uf_520 : UFlat :=
  (.let2 (.cmp .eq .w64) (.var 5) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .eq
  .w64) (.var 4) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .ult .w64) (.var 6)
  (.imm 240) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 .and (.var 8) (.imm 7) (.let2 (.cmp .ne
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 10) (.var 9)
  (.let2 (.add .w64) (.var 9) (.var 8) (.let2 (.cmp .ult .w64) (.var 1) (.var 12) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.let2 (.cmp .ult .w64) (.var 1) (.var 11) (.jnz (.var 0) (.ret [(.imm 0)])
  (.store 8 (.var 14) (.var 14) (.let2 (.add .w64) (.var 14) (.imm 8) (.store 8 (.var 4) (.var
  0) (.let2 (.add .w64) (.var 15) (.imm 16) (.store 8 (.var 14) (.var 0) (.let2 (.add .w64)
  (.var 16) (.imm 24) (.store 8 (.var 15) (.var 0) (.let2 (.add .w64) (.var 17) (.imm 32)
  (.store 8 (.var 6) (.var 0) (.let2 (.add .w64) (.var 18) (.imm 160) (.store 8 (.imm 0) (.var
  0) (.let2 (.add .w64) (.var 19) (.imm 168) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64)
  (.var 20) (.imm 176) (.store 8 (.imm 100000000) (.var 0) (.let2 (.add .w64) (.var 21) (.imm
  224) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 22) (.imm 228) (.store 4 (.imm 0)
  (.var 0) (.group [(.call 515 [(.var 23)] (.jnz (.var 0) (.call 497 [(.var 24)] (.ret [(.var
  25)])) (.ret [(.imm 0)])))] (.let2 (.cmp .eq .w64) (.var 18) (.imm 0) (.jnz (.var 0) (.let2
  (.add .w64) (.var 24) (.imm 40) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 25) (.imm
  48) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 26) (.imm 56) (.store 8 (.imm 0)
  (.var 0) (.let2 (.add .w64) (.var 27) (.imm 200) (.store 4 (.imm 0) (.var 0) (.jump 0
  []))))))))) (.let2 (.cmp .eq .w64) (.var 20) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2
  (.add .w64) (.var 21) (.var 20) (.let2 (.cmp .ult .w64) (.var 0) (.var 22) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 27) (.imm 40) (.store 8 (.var 24) (.var 0) (.let2
  (.add .w64) (.var 28) (.imm 48) (.store 8 (.var 25) (.var 0) (.let2 (.add .w64) (.var 29)
  (.imm 56) (.store 8 (.var 4) (.var 0) (.call 487 [(.var 30)] (.jnz (.var 1) (.let2 (.cmp .ne
  .w32) (.var 0) (.imm 843597123) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 487 [(.var 33)] (.jnz
  (.var 1) (.let2 (.add .w64) (.var 35) (.imm 200) (.store 4 (.var 1) (.var 0) (.jump 0 [])))
  (.ret [(.imm 0)]))))) (.ret [(.imm 0)])))))))))))))))))))))))))))))))))))))))))))))))))))

theorem ok_520 : UTblOkAt cecRawMod cecSigs 0 520 (.leaf uf_520) :=
  utbl_leaf_of_cec_src (localIdx := 9) mem_cec_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_run_ctx` (id 521, `Cec.Src.Driver[10]`). -/
@[expose] def uf_521 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 40) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 56)
  (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 2) (.var 0) (.jnz (.var 0) (.call 519 [(.var
  5)] (.jnz (.var 0) (.ret [(.imm 20)]) (.ret [(.imm 0)]))) (.group [(.let2 (.add .w64) (.var 6)
  (.imm 200) (.load 4 (.var 0) (.let2 (.cmp .ult .w32) (.var 2) (.var 0) (.jnz (.var 0) (.call
  518 [(.var 9)] (.jnz (.var 0) (.let2 (.add .w32) (.var 4) (.imm 1) (.jump 0 [(.var 0)])) (.ret
  [(.imm 0)]))) (.let2 (.add .w64) (.var 9) (.imm 48) (.load 8 (.var 0) (.let2 (.add .w64) (.var
  11) (.imm 56) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 2) (.var 0) (.jnz (.var 0) (.ret
  [(.imm 0)]) (.let2 (.add .w64) (.var 14) (.imm 236) (.load 4 (.var 0) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 10)]) (.let2 (.add .w64) (.var 17) (.imm 232)
  (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 20)])
  (.ret [(.imm 0)])))))))))))))))))))] (.jump 0 [(.imm 0)]))))))))

theorem ok_521 : UTblOkAt cecRawMod cecSigs 0 521 (.leaf uf_521) :=
  utbl_leaf_of_cec_src (localIdx := 10) mem_cec_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_check_bytes` (id 522, `Cec.Src.Driver[11]`). -/
@[expose] def uf_522 : UFlat :=
  (.call 520 [(.var 1), (.var 0), (.var 5), (.var 4), (.var 3), (.var 2)] (.let2 (.cmp .eq .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 521 [(.var 1)] (.ret [(.var 0)])))))

theorem ok_522 : UTblOkAt cecRawMod cecSigs 0 522 (.leaf uf_522) :=
  utbl_leaf_of_cec_src (localIdx := 11) mem_cec_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

end

end LeanQbe.T.Examples.Cec.NvTier2
