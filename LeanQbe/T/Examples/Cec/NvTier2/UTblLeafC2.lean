/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.NvTier2.Sigs
import LeanQbe.T.FlatLemmas

/-!
# CEC Tier-2 CEC Core Leaf Certification Partition 2 (`Cec.NvTier2.UTblLeafC2`)

Certifies 16 CEC Core `UFlat` leaves (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.NvTier2

open LeanQbe.T
open LeanQbe.T.NvKit

public section
/-- `UFlat` for `cec_cone_dimacs_bytes` (id 533, `Cec.Src.ConeSat[6]`). -/
@[expose] def uf_533 : UFlat :=
(.let2 (.mul .w32) (.imm 3) (.var 1) (.let2 (.add .w32) (.var 0) (.imm 2) (.group [(.call 470 [(.var
  3)] (.let2 (.add .w64) (.imm 8) (.var 0) (.call 470 [(.var 2)] (.let2 (.add .w64) (.var 1) (.var
  0) (.let2 (.add .w64) (.var 11) (.imm 120) (.load 8 (.var 0) (.let2 (.add .w64) (.var 13) (.imm
  72) (.load 8 (.var 0) (.let2 (.add .w64) (.var 15) (.imm 104) (.load 8 (.var 0) (.group [(.let2
  (.cmp .ult .w32) (.var 0) (.var 16) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 11) (.var 0) (.load 8 (.var 0) (.let2 .and (.var
  0) (.imm 4294967295) (.let1 (.trunc .w32) (.var 0) (.let1 (.sext .w32 .w64) (.imm 32) (.let2
  (.lshr .w64) (.var 3) (.var 0) (.let1 (.trunc .w32) (.var 0) (.let1 .id (.var 9) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0) (.load 4 (.var 0) (.let2 (.shl .w32)
  (.var 0) (.imm 1) (.let2 (.lshr .w32) (.var 8) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0) (.load 4 (.var 0) (.let2 (.shl .w32) (.var
  0) (.imm 1) (.let2 .and (.var 14) (.imm 1) (.let2 .or (.var 1) (.var 0) (.let2 (.lshr .w32) (.var
  13) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32)
  (.var 0) (.load 4 (.var 0) (.let2 (.shl .w32) (.var 0) (.imm 1) (.let2 .and (.var 19) (.imm 1)
  (.let2 .or (.var 1) (.var 0) (.let2 .xor (.var 16) (.imm 1) (.call 471 [(.var 0)] (.let2 (.add
  .w64) (.var 38) (.var 0) (.call 471 [(.var 11)] (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.add
  .w64) (.var 0) (.imm 2) (.let2 .xor (.var 22) (.imm 1) (.call 471 [(.var 0)] (.let2 (.add .w64)
  (.var 2) (.var 0) (.call 471 [(.var 9)] (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.add .w64)
  (.var 0) (.imm 2) (.call 471 [(.var 28)] (.let2 (.add .w64) (.var 1) (.var 0) (.let2 .xor (.var
  22) (.imm 1) (.call 471 [(.var 0)] (.let2 (.add .w64) (.var 2) (.var 0) (.let2 .xor (.var 17)
  (.imm 1) (.call 471 [(.var 0)] (.let2 (.add .w64) (.var 2) (.var 0) (.let2 (.add .w64) (.var 0)
  (.imm 2) (.let2 (.add .w32) (.var 56) (.imm 1) (.jump 0 [(.var 1), (.var
  0)]))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.let2 (.lshr .w32) (.var 19) (.imm
  1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0)
  (.load 4 (.var 0) (.let2 (.shl .w32) (.var 0) (.imm 1) (.let2 .and (.var 25) (.imm 1) (.let2 .or
  (.var 1) (.var 0) (.let2 (.cmp .ule .w32) (.var 26) (.imm 1) (.jnz (.var 0) (.let2 .and (.var 27)
  (.imm 1) (.let2 .xor (.var 2) (.var 0) (.call 471 [(.var 0)] (.let2 (.add .w64) (.var 14) (.var 0)
  (.let2 (.add .w64) (.var 0) (.imm 2) (.ret [(.var 0)])))))) (.let2 (.lshr .w32) (.var 27) (.imm 1)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0)
  (.load 4 (.var 0) (.let2 (.shl .w32) (.var 0) (.imm 1) (.let2 .and (.var 33) (.imm 1) (.let2 .or
  (.var 1) (.var 0) (.call 471 [(.var 9)] (.let2 (.add .w64) (.var 20) (.var 0) (.call 471 [(.var
  2)] (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 2) (.let2 .xor (.var
  14) (.imm 1) (.call 471 [(.var 0)] (.let2 (.add .w64) (.var 2) (.var 0) (.let2 .xor (.var 8) (.imm
  1) (.call 471 [(.var 0)] (.let2 (.add .w64) (.var 2) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 2)
  (.ret [(.var 0)])))))))))))))))))))))))))))))))))] (.jump 0 [(.var 6), (.imm 0)]))))))))))))]
  (.let2 (.cmp .ule .w32) (.var 4) (.imm 1) (.jnz (.var 0) (.let2 (.mul .w32) (.imm 3) (.var 4)
  (.let2 (.add .w32) (.var 0) (.imm 1) (.jump 0 [(.var 0)]))) (.jump 0 [(.var 1)]))))))

theorem ok_533 : UTblOkAt cecRawMod cecSigs 0 533 (.leaf uf_533) :=
  utbl_leaf_of_cec_src (localIdx := 6) mem_cec_of_ConeSat rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_write_cone_dimacs` (id 534, `Cec.Src.ConeSat[7]`). -/
@[expose] def uf_534 : UFlat :=
(.let2 (.mul .w32) (.imm 3) (.var 1) (.let2 (.add .w32) (.var 0) (.imm 2) (.group [(.let2 (.add
  .w64) (.var 7) (.imm 136) (.load 8 (.var 0) (.call 474 [(.var 0), (.var 5), (.var 2)] (.let2 (.add
  .w64) (.var 10) (.imm 120) (.load 8 (.var 0) (.let2 (.add .w64) (.var 12) (.imm 72) (.load 8 (.var
  0) (.let2 (.add .w64) (.var 14) (.imm 104) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w32)
  (.var 0) (.var 15) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 9) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 8) (.let2 (.add .w64) (.var 11) (.var 0) (.load 8 (.var 0) (.let2 .and (.var 0) (.imm
  4294967295) (.let1 (.trunc .w32) (.var 0) (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.lshr .w64)
  (.var 3) (.var 0) (.let1 (.trunc .w32) (.var 0) (.let1 .id (.var 9) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0) (.load 4 (.var 0) (.let2 (.shl .w32) (.var 0) (.imm
  1) (.let2 (.lshr .w32) (.var 8) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 24) (.var 0) (.load 4 (.var 0) (.let2 (.shl .w32) (.var 0) (.imm 1)
  (.let2 .and (.var 14) (.imm 1) (.let2 .or (.var 1) (.var 0) (.let2 (.lshr .w32) (.var 13) (.imm 1)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0)
  (.load 4 (.var 0) (.let2 (.shl .w32) (.var 0) (.imm 1) (.let2 .and (.var 19) (.imm 1) (.let2 .or
  (.var 1) (.var 0) (.let2 .xor (.var 16) (.imm 1) (.call 473 [(.var 37), (.var 0)] (.call 473
  [(.var 0), (.var 10)] (.call 475 [(.var 0)] (.let2 .xor (.var 20) (.imm 1) (.call 473 [(.var 1),
  (.var 0)] (.call 473 [(.var 0), (.var 6)] (.call 475 [(.var 0)] (.call 473 [(.var 0), (.var 24)]
  (.let2 .xor (.var 17) (.imm 1) (.call 473 [(.var 1), (.var 0)] (.let2 .xor (.var 11) (.imm 1)
  (.call 473 [(.var 1), (.var 0)] (.call 475 [(.var 0)] (.let2 (.add .w32) (.var 49) (.imm 1) (.jump
  0 [(.var 1), (.var 0)])))))))))))))))))))))))))))))))))))))))))))))))))) (.let2 (.lshr .w32) (.var
  18) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 6)
  (.var 0) (.load 4 (.var 0) (.let2 (.shl .w32) (.var 0) (.imm 1) (.let2 .and (.var 24) (.imm 1)
  (.let2 .or (.var 1) (.var 0) (.let2 (.cmp .ule .w32) (.var 25) (.imm 1) (.jnz (.var 0) (.let2 .and
  (.var 26) (.imm 1) (.let2 .xor (.var 2) (.var 0) (.call 473 [(.var 13), (.var 0)] (.call 475
  [(.var 0)] (.let2 (.add .w64) (.var 32) (.imm 136) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 2)
  (.var 0) (.ret [(.var 0)])))))))) (.let2 (.lshr .w32) (.var 26) (.imm 1) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.load 4 (.var 0)
  (.let2 (.shl .w32) (.var 0) (.imm 1) (.let2 .and (.var 32) (.imm 1) (.let2 .or (.var 1) (.var 0)
  (.call 473 [(.var 19), (.var 9)] (.call 473 [(.var 0), (.var 1)] (.call 475 [(.var 0)] (.let2 .xor
  (.var 12) (.imm 1) (.call 473 [(.var 1), (.var 0)] (.let2 .xor (.var 5) (.imm 1) (.call 473 [(.var
  1), (.var 0)] (.call 475 [(.var 0)] (.let2 (.add .w64) (.var 44) (.imm 136) (.load 8 (.var 0)
  (.let2 (.sub .w64) (.var 2) (.var 0) (.ret [(.var 0)]))))))))))))))))))))))))))))))))] (.jump 0
  [(.var 6), (.imm 0)])))))))))))] (.let2 (.cmp .ule .w32) (.var 4) (.imm 1) (.jnz (.var 0) (.let2
  (.mul .w32) (.imm 3) (.var 4) (.let2 (.add .w32) (.var 0) (.imm 1) (.jump 0 [(.var 0)]))) (.jump 0
  [(.var 1)]))))))

theorem ok_534 : UTblOkAt cecRawMod cecSigs 0 534 (.leaf uf_534) :=
  utbl_leaf_of_cec_src (localIdx := 7) mem_cec_of_ConeSat rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_cone_refute_kissat` (id 535, `Cec.Src.ConeSat[8]`). -/
@[expose] def uf_535 : UFlat :=
(.call 533 [(.var 4), (.var 3), (.var 2), (.var 1), (.var 0)] (.let2 (.add .w64) (.var 5) (.imm 220)
  (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.cmp .ugt .w64) (.var 3) (.var 0) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.call 534 [(.var 9), (.var 8), (.var 7), (.var 6), (.var 5)] (.let2 (.cmp .ne
  .w64) (.var 0) (.var 5) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 11) (.imm 224)
  (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 12) (.imm 228) (.store 4 (.imm 0) (.var 0)
  (.let2 (.add .w64) (.var 13) (.imm 136) (.load 8 (.var 0) (.let2 (.add .w64) (.var 15) (.imm 144)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 17) (.imm 8) (.load 8 (.var 0) (.let2 (.add .w64) (.var
  19) (.imm 144) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 2) (.var 0) (.let2 (.add .w64) (.var 22)
  (.imm 176) (.load 8 (.var 0) (.call 453 [(.var 9), (.var 14), (.var 7), (.var 2), (.var 0)] (.call
  530 [(.var 25)] (.let2 (.cmp .eq .w64) (.var 1) (.imm 20) (.ret [(.var
  0)]))))))))))))))))))))))))))))

theorem ok_535 : UTblOkAt cecRawMod cecSigs 0 535 (.leaf uf_535) :=
  utbl_leaf_of_cec_src (localIdx := 8) mem_cec_of_ConeSat rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_cone_refute` (id 536, `Cec.Src.ConeSat[9]`). -/
@[expose] def uf_536 : UFlat :=
(.let2 (.cmp .eq .w32) (.var 3) (.var 2) (.jnz (.var 0) (.ret [(.imm 1)]) (.let2 .xor (.var 3) (.imm
  1) (.let2 (.cmp .eq .w32) (.var 5) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.group [(.let2 (.cmp
  .ult .w32) (.var 1) (.imm 2) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.lshr .w32) (.var 2) (.imm
  1) (.let2 (.add .w64) (.var 11) (.imm 208) (.load 4 (.var 0) (.let2 (.cmp .uge .w32) (.var 2)
  (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.group [(.call 529 [(.var 14), (.var 6), (.var 5),
  (.var 11)] (.jnz (.var 1) (.call 532 [(.var 16), (.var 8), (.var 7), (.var 13), (.var 0), (.var
  12)] (.group [(.call 528 [(.var 18), (.var 2)] (.ret [(.var 0)]))] (.jnz (.var 0) (.jump 0 [(.var
  0)]) (.call 535 [(.var 17), (.var 9), (.var 8), (.var 14), (.var 1)] (.jump 0 [(.var 0)])))))
  (.ret [(.imm 0)])))] (.let2 (.cmp .uge .w32) (.var 5) (.imm 2) (.jnz (.var 0) (.let2 (.lshr .w32)
  (.var 6) (.imm 1) (.let2 (.add .w64) (.var 16) (.imm 208) (.load 4 (.var 0) (.let2 (.cmp .uge
  .w32) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.jump 0 [])))))) (.jump 0 [])))))))))))]
  (.let2 (.cmp .ult .w32) (.var 6) (.imm 2) (.jnz (.var 0) (.jump 0 [(.var 6), (.var 7)]) (.jump 0
  [(.var 7), (.var 6)])))))))))

theorem ok_536 : UTblOkAt cecRawMod cecSigs 0 536 (.leaf uf_536) :=
  utbl_leaf_of_cec_src (localIdx := 9) mem_cec_of_ConeSat rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_check_equiv_sat` (id 537, `Cec.Src.ConeSat[10]`). -/
@[expose] def uf_537 : UFlat :=
(.let2 (.add .w64) (.var 4) (.imm 184) (.load 4 (.var 0) (.let2 (.cmp .ule .w32) (.var 5) (.var 0)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 7) (.imm 204) (.load 4 (.var 0) (.let2
  (.cmp .uge .w32) (.var 8) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 .and (.var 7) (.imm 1)
  (.let2 (.lshr .w32) (.var 8) (.imm 1) (.let1 .id (.var 0) (.group [(.let2 (.add .w64) (.var 14)
  (.imm 80) (.load 8 (.var 0) (.group [(.call 522 [(.var 17), (.var 13)] (.jnz (.var 0) (.let1 .id
  (.var 17) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 4) (.var 0) (.load 4 (.var
  0) (.call 536 [(.var 22), (.var 0), (.var 5), (.var 18), (.var 8)] (.jnz (.var 0) (.let1 .id (.var
  22) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.store 4 (.var 9)
  (.var 0) (.ret [(.imm 1)]))))) (.ret [(.imm 0)]))))))) (.ret [(.imm 0)])))] (.let2 (.cmp .eq .w32)
  (.var 5) (.imm 0) (.jnz (.var 0) (.let2 (.lshr .w32) (.var 15) (.imm 1) (.let2 (.add .w64) (.var
  18) (.imm 208) (.load 4 (.var 0) (.let2 (.cmp .uge .w32) (.var 2) (.var 0) (.jnz (.var 0) (.ret
  [(.imm 0)]) (.jump 0 [(.var 19)])))))) (.let2 (.lshr .w32) (.var 15) (.imm 1) (.let2 (.add .w64)
  (.var 18) (.imm 204) (.load 4 (.var 0) (.let2 (.cmp .uge .w32) (.var 2) (.var 0) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.call 521 [(.var 5), (.var 19)] (.jump 0 [(.var 0)]))))))))))))] (.let2 (.cmp
  .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 16384)]) (.group [(.jump 1 [(.var 0)])]
  (.let2 (.cmp .ugt .w64) (.var 1) (.imm 1048576) (.jnz (.var 0) (.jump 0 [(.imm 1048576)]) (.jump 0
  [(.var 2)]))))))))))))))))))

theorem ok_537 : UTblOkAt cecRawMod cecSigs 0 537 (.leaf uf_537) :=
  utbl_leaf_of_cec_src (localIdx := 10) mem_cec_of_ConeSat rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_fold_miter_xor` (id 538, `Cec.Src.ConeSat[11]`). -/
@[expose] def uf_538 : UFlat :=
(.let2 (.add .w64) (.var 0) (.imm 96) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 80) (.load
  8 (.var 0) (.group [(.let2 (.add .w64) (.var 6) (.imm 196) (.load 4 (.var 0) (.let2 (.cmp .ult
  .w32) (.var 2) (.var 0) (.jnz (.var 0) (.let1 .id (.var 3) (.let2 (.mul .w64) (.var 0) (.imm 8)
  (.let2 (.add .w64) (.var 9) (.var 0) (.load 8 (.var 0) (.let2 .and (.var 0) (.imm 4294967295)
  (.let1 (.trunc .w32) (.var 0) (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.lshr .w64) (.var 3)
  (.var 0) (.let1 (.trunc .w32) (.var 0) (.call 521 [(.var 14), (.var 3)] (.call 521 [(.var 15),
  (.var 1)] (.call 524 [(.var 20), (.var 1), (.var 0)] (.let2 (.cmp .eq .w32) (.var 0) (.imm
  4294967295) (.jnz (.var 0) (.ret [(.imm 4294967295)]) (.call 525 [(.var 22), (.var 17), (.var 1)]
  (.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.ret [(.imm 4294967295)]) (.let2
  (.add .w32) (.var 18) (.imm 1) (.jump 0 [(.var 2), (.var 0)]))))))))))))))))))) (.ret [(.var
  4)])))))] (.jump 0 [(.imm 0), (.imm 0)]))))))

theorem ok_538 : UTblOkAt cecRawMod cecSigs 0 538 (.leaf uf_538) :=
  utbl_leaf_of_cec_src (localIdx := 11) mem_cec_of_ConeSat rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_check_output_sat` (id 539, `Cec.Src.ConeSat[12]`). -/
@[expose] def uf_539 : UFlat :=
(.let2 (.add .w64) (.var 1) (.imm 204) (.load 4 (.var 0) (.let2 (.add .w64) (.var 3) (.imm 192)
  (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2
  (.add .w64) (.var 6) (.imm 232) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 9) (.imm 236) (.load 4 (.var 0) (.let2 (.cmp
  .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 538 [(.var 12)] (.let2 (.cmp
  .eq .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 522 [(.var 14), (.var
  13)] (.jnz (.var 0) (.call 536 [(.var 15), (.var 2), (.imm 0), (.var 14), (.imm 16384)] (.jnz
  (.var 0) (.let2 (.add .w64) (.var 16) (.imm 232) (.store 4 (.imm 1) (.var 0) (.ret [(.imm 1)])))
  (.ret [(.imm 0)]))) (.ret [(.imm 0)]))))))))))))))))))))

theorem ok_539 : UTblOkAt cecRawMod cecSigs 0 539 (.leaf uf_539) :=
  utbl_leaf_of_cec_src (localIdx := 12) mem_cec_of_ConeSat rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_compute_layout` (id 544, `Cec.Src.Driver[0]`). -/
@[expose] def uf_544 : UFlat :=
(.let2 (.add .w64) (.var 0) (.imm 212) (.load 4 (.var 0) (.let2 (.mul .w32) (.imm 2) (.var 0)
  (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 1) (.jnz (.var 0) (.let2 (.cmp .uge .w32) (.var 1)
  (.imm 268435456) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.mul .w32) (.var 2) (.imm 2) (.jump 0
  [(.var 0)])))) (.let2 (.add .w64) (.var 5) (.imm 216) (.store 4 (.var 2) (.var 0) (.load 8 (.var
  6) (.let2 (.add .w64) (.var 0) (.imm 240) (.let2 (.add .w64) (.var 8) (.imm 212) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 12) (.imm 192)
  (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64)
  (.var 16) (.imm 212) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 8)
  (.let2 (.add .w64) (.var 20) (.imm 192) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 0) (.imm 7) (.let2 .and (.var 0) (.imm
  18446744073709551608) (.let1 .id (.var 22) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 0) (.imm 7) (.let2 .and (.var 0) (.imm 18446744073709551608) (.let2 (.add .w64) (.var 30)
  (.imm 196) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add
  .w64) (.var 18) (.var 14) (.let2 (.add .w64) (.var 0) (.var 9) (.let2 (.add .w64) (.var 0) (.var
  6) (.let2 (.add .w64) (.var 0) (.var 3) (.let2 (.mul .w64) (.imm 3) (.var 26) (.let2 (.add .w64)
  (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 16) (.let2 (.add .w64) (.var 41) (.imm 8)
  (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 35) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let2 (.add .w64) (.var 44) (.imm 8) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.var 38)
  (.let2 (.add .w64) (.var 6) (.imm 128) (.let2 (.cmp .ult .w64) (.var 1) (.var 0) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 49) (.imm 64) (.store 8 (.var 42) (.var 0) (.let2 (.add
  .w64) (.var 42) (.var 34) (.let2 (.add .w64) (.var 51) (.imm 72) (.store 8 (.var 1) (.var 0)
  (.let2 (.add .w64) (.var 1) (.var 32) (.let2 (.add .w64) (.var 53) (.imm 80) (.store 8 (.var 1)
  (.var 0) (.let2 (.add .w64) (.var 1) (.var 28) (.let2 (.add .w64) (.var 55) (.imm 88) (.store 8
  (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 26) (.let2 (.add .w64) (.var 57) (.imm 96)
  (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 24) (.let2 (.add .w64) (.var 59)
  (.imm 104) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 48) (.let2 (.add .w64)
  (.var 61) (.imm 112) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 50) (.let2
  (.add .w64) (.var 63) (.imm 120) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 52)
  (.let2 (.add .w64) (.var 65) (.imm 128) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1)
  (.imm 16) (.let2 (.add .w64) (.var 67) (.imm 8) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0)
  (.var 2) (.let2 (.add .w64) (.var 70) (.imm 212) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2
  (.mul .w64) (.imm 128) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 128) (.group [(.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.lshr .w64) (.var 7) (.var 0) (.group [(.group [(.let2 .and (.var 0) (.imm
  18446744073709551608) (.let2 (.cmp .ult .w64) (.var 0) (.imm 64) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let2 (.cmp .ule .w64) (.var 12) (.var 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64)
  (.var 83) (.imm 136) (.store 8 (.var 17) (.var 0) (.let1 (.trunc .w32) (.var 3) (.let2 (.add .w64)
  (.var 85) (.imm 220) (.store 4 (.var 1) (.var 0) (.let2 (.add .w64) (.var 19) (.var 5) (.let2
  (.add .w64) (.var 87) (.imm 144) (.store 8 (.var 1) (.var 0) (.ret [(.imm 1)]))))))))))))))]
  (.let2 (.cmp .ugt .w64) (.var 3) (.var 0) (.jnz (.var 0) (.jump 0 [(.var 1)]) (.jump 0 [(.var
  4)]))))] (.let2 (.add .w64) (.imm 524288) (.imm 65536) (.let2 (.cmp .uge .w64) (.var 9) (.var 0)
  (.jnz (.var 0) (.let2 (.sub .w64) (.var 10) (.imm 524288) (.jump 0 [(.var 0)])) (.jump 0 [(.var
  2)])))))))] (.let2 (.cmp .ugt .w64) (.var 0) (.imm 268435456) (.jnz (.var 0) (.jump 0 [(.imm
  268435456)]) (.jump 0 [(.var
  1)]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))]
  (.jump 0 [(.imm 16)])))))

theorem ok_544 : UTblOkAt cecRawMod cecSigs 0 544 (.leaf uf_544) :=
  utbl_leaf_of_cec_src (localIdx := 0) mem_cec_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_init_tables` (id 545, `Cec.Src.Driver[1]`). -/
@[expose] def uf_545 : UFlat :=
(.let2 (.add .w64) (.var 0) (.imm 80) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.store 4 (.imm 0) (.var 0)
  (.group [(.let2 (.add .w64) (.var 6) (.imm 184) (.load 4 (.var 0) (.let2 (.cmp .ule .w32) (.var 2)
  (.var 0) (.jnz (.var 0) (.let1 .id (.var 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 9) (.var 0) (.let2 (.mul .w32) (.imm 2) (.var 6) (.store 4 (.var 0) (.var 1) (.let2
  (.add .w32) (.var 7) (.imm 1) (.jump 0 [(.var 0)]))))))) (.group [(.let2 (.add .w64) (.var 10)
  (.imm 192) (.load 4 (.var 0) (.let2 (.cmp .ult .w32) (.var 2) (.var 0) (.jnz (.var 0) (.let1 .id
  (.var 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 13) (.var 0) (.store 4
  (.imm 4294967295) (.var 0) (.let2 (.add .w32) (.var 6) (.imm 1) (.jump 0 [(.var 0)])))))) (.let2
  (.add .w64) (.var 13) (.imm 88) (.load 8 (.var 0) (.group [(.let2 (.add .w64) (.var 16) (.imm 216)
  (.load 4 (.var 0) (.let2 (.cmp .ult .w32) (.var 2) (.var 0) (.jnz (.var 0) (.let1 .id (.var 3)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0) (.store 4 (.imm
  4294967295) (.var 0) (.let2 (.add .w32) (.var 6) (.imm 1) (.jump 0 [(.var 0)])))))) (.let2 (.add
  .w64) (.var 19) (.imm 104) (.load 8 (.var 0) (.group [(.let2 (.add .w64) (.var 22) (.imm 212)
  (.load 4 (.var 0) (.let2 (.cmp .ult .w32) (.var 2) (.var 0) (.jnz (.var 0) (.let1 .id (.var 3)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0) (.store 4 (.imm
  4294967295) (.var 0) (.let2 (.add .w32) (.var 6) (.imm 1) (.jump 0 [(.var 0)])))))) (.let2 (.add
  .w64) (.var 25) (.imm 184) (.load 4 (.var 0) (.let2 (.add .w32) (.var 0) (.imm 1) (.let2 (.add
  .w64) (.var 28) (.imm 204) (.store 4 (.var 1) (.var 0) (.let2 (.add .w64) (.var 29) (.imm 184)
  (.load 4 (.var 0) (.let2 (.add .w32) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 32) (.imm 208)
  (.store 4 (.var 1) (.var 0) (.let2 (.add .w64) (.var 33) (.imm 232) (.store 4 (.imm 0) (.var 0)
  (.let2 (.add .w64) (.var 34) (.imm 236) (.store 4 (.imm 0) (.var 0) (.ret [])))))))))))))))))))]
  (.jump 0 [(.imm 0)]))))))))] (.jump 0 [(.imm 0)]))))))))] (.jump 0 [(.var 3)]))))))] (.jump 0
  [(.imm 1)]))))))))

theorem ok_545 : UTblOkAt cecRawMod cecSigs 0 545 (.leaf uf_545) :=
  utbl_leaf_of_cec_src (localIdx := 1) mem_cec_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_parse_gates` (id 546, `Cec.Src.Driver[2]`). -/
@[expose] def uf_546 : UFlat :=
(.let2 (.add .w64) (.var 0) (.imm 64) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 184)
  (.load 4 (.var 0) (.let2 (.add .w32) (.var 0) (.imm 1) (.group [(.let2 (.add .w64) (.var 9) (.imm
  192) (.load 4 (.var 0) (.let2 (.cmp .ult .w32) (.var 5) (.var 0) (.jnz (.var 0) (.call 519 [(.var
  12)] (.jnz (.var 1) (.call 519 [(.var 14)] (.jnz (.var 1) (.let2 (.lshr .w32) (.var 2) (.imm 1)
  (.let2 (.cmp .uge .w32) (.var 0) (.var 11) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.lshr .w32)
  (.var 2) (.imm 1) (.let2 (.cmp .uge .w32) (.var 0) (.var 13) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let1 .id (.var 14) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 20) (.var 0)
  (.let1 .id (.var 9) (.let1 .id (.var 8) (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.shl .w64)
  (.var 1) (.var 0) (.let2 .or (.var 3) (.var 0) (.store 8 (.var 0) (.var 5) (.let2 (.add .w32)
  (.var 22) (.imm 1) (.jump 0 [(.var 0), (.var 14), (.var 15), (.var 13)]))))))))))))))))) (.ret
  [(.imm 0)]))) (.ret [(.imm 0)]))) (.ret [(.imm 1)])))))] (.jump 0 [(.var 0), (.imm 0), (.imm 0),
  (.imm 0)])))))))

theorem ok_546 : UTblOkAt cecRawMod cecSigs 0 546 (.leaf uf_546) :=
  utbl_leaf_of_cec_src (localIdx := 2) mem_cec_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_parse_outs` (id 547, `Cec.Src.Driver[3]`). -/
@[expose] def uf_547 : UFlat :=
(.let2 (.add .w64) (.var 0) (.imm 96) (.load 8 (.var 0) (.group [(.let2 (.add .w64) (.var 6) (.imm
  196) (.load 4 (.var 0) (.let2 (.cmp .ult .w32) (.var 5) (.var 0) (.jnz (.var 0) (.call 519 [(.var
  9)] (.jnz (.var 1) (.call 519 [(.var 11)] (.jnz (.var 1) (.let2 (.lshr .w32) (.var 2) (.imm 1)
  (.let2 (.add .w64) (.var 14) (.imm 192) (.load 4 (.var 0) (.let2 (.cmp .uge .w32) (.var 2) (.var
  0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.lshr .w32) (.var 4) (.imm 1) (.let2 (.add .w64) (.var
  18) (.imm 192) (.load 4 (.var 0) (.let2 (.cmp .uge .w32) (.var 2) (.var 0) (.jnz (.var 0) (.ret
  [(.imm 0)]) (.let1 .id (.var 18) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 21)
  (.var 0) (.let1 .id (.var 13) (.let1 .id (.var 12) (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.shl
  .w64) (.var 1) (.var 0) (.let2 .or (.var 3) (.var 0) (.store 8 (.var 0) (.var 5) (.let2 (.add
  .w32) (.var 26) (.imm 1) (.jump 0 [(.var 0), (.var 18), (.var 19), (.var 17)])))))))))))))))))))))
  (.ret [(.imm 0)]))) (.ret [(.imm 0)]))) (.let2 (.add .w64) (.var 9) (.imm 24) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 11) (.imm 32) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 2) (.var 0)
  (.ret [(.var 0)]))))))))))] (.jump 0 [(.imm 0), (.imm 0), (.imm 0), (.imm 0)]))))

theorem ok_547 : UTblOkAt cecRawMod cecSigs 0 547 (.leaf uf_547) :=
  utbl_leaf_of_cec_src (localIdx := 3) mem_cec_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_parse_problem` (id 548, `Cec.Src.Driver[4]`). -/
@[expose] def uf_548 : UFlat :=
(.call 519 [(.var 0)] (.jnz (.var 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 843269443) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.call 519 [(.var 3)] (.jnz (.var 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 2)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.call 519 [(.var 6)] (.jnz (.var 1) (.let2 (.sub .w32) (.imm
  67108864) (.imm 1) (.let2 (.cmp .uge .w32) (.var 1) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)])
  (.call 519 [(.var 10)] (.jnz (.var 1) (.let2 (.sub .w32) (.imm 67108864) (.imm 1) (.let2 (.sub
  .w32) (.var 0) (.var 5) (.let2 (.cmp .uge .w32) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)])
  (.call 519 [(.var 15)] (.jnz (.var 1) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.let2 (.cmp .ugt .w32) (.var 1) (.imm 1048576) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let2 (.add .w64) (.var 19) (.imm 184) (.store 4 (.var 12) (.var 0) (.let2 (.add .w64) (.var 20)
  (.imm 188) (.store 4 (.var 9) (.var 0) (.let2 (.add .w32) (.var 13) (.imm 1) (.let2 (.add .w32)
  (.var 0) (.var 10) (.let2 (.add .w64) (.var 23) (.imm 192) (.store 4 (.var 1) (.var 0) (.let2
  (.add .w64) (.var 24) (.imm 196) (.store 4 (.var 8) (.var 0) (.let2 (.add .w64) (.var 25) (.imm
  192) (.load 4 (.var 0) (.let2 (.mul .w32) (.imm 4) (.var 10) (.let2 (.add .w32) (.var 1) (.var 0)
  (.let2 (.add .w32) (.var 0) (.imm 1) (.let2 .and (.var 0) (.imm 4294967294) (.let2 (.add .w64)
  (.var 31) (.imm 212) (.store 4 (.var 1) (.var 0) (.call 544 [(.var 32)] (.jnz (.var 0) (.call 545
  [(.var 33)] (.call 546 [(.var 33)] (.jnz (.var 0) (.call 547 [(.var 34)] (.ret [(.var 0)])) (.ret
  [(.imm 0)])))) (.ret [(.imm 0)]))))))))))))))))))))))))) (.ret [(.imm 0)]))))))) (.ret [(.imm
  0)])))))) (.ret [(.imm 0)]))))) (.ret [(.imm 0)]))))) (.ret [(.imm 0)])))

theorem ok_548 : UTblOkAt cecRawMod cecSigs 0 548 (.leaf uf_548) :=
  utbl_leaf_of_cec_src (localIdx := 4) mem_cec_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_exec_hint_op` (id 551, `Cec.Src.Driver[7]`). -/
@[expose] def uf_551 : UFlat :=
(.let2 (.add .w64) (.var 0) (.imm 232) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 3) (.imm 236) (.load 4 (.var 0) (.let2
  (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 520 [(.var 6)] (.jnz
  (.var 1) (.call 520 [(.var 8)] (.jnz (.var 1) (.let2 (.cmp .eq .w32) (.var 2) (.imm 1) (.jnz (.var
  0) (.let2 (.cmp .ne .w32) (.var 1) (.imm 4) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 520 [(.var
  12)] (.group [(.ret [(.var 0)])] (.jnz (.var 1) (.call 526 [(.var 14), (.var 0)] (.jnz (.var 0)
  (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)]))) (.jump 0 [(.imm 0)])))))) (.let2 (.cmp .eq .w32) (.var
  3) (.imm 2) (.jnz (.var 0) (.let2 (.cmp .ult .w32) (.var 2) (.imm 16) (.jnz (.var 0) (.ret [(.imm
  0)]) (.let2 (.sub .w32) (.var 3) (.imm 16) (.let2 .and (.var 0) (.imm 3) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 520 [(.var 16)] (.jnz (.var 1) (.call
  520 [(.var 18)] (.jnz (.var 1) (.call 520 [(.var 20)] (.jnz (.var 1) (.call 520 [(.var 22)] (.jnz
  (.var 1) (.let2 (.sub .w32) (.var 14) (.imm 16) (.let2 (.lshr .w32) (.var 0) (.imm 2) (.let2 (.cmp
  .ne .w32) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 537 [(.var 27), (.var 9),
  (.var 7), (.var 5), (.var 3)] (.ret [(.var 0)])))))) (.ret [(.imm 0)]))) (.ret [(.imm 0)]))) (.ret
  [(.imm 0)]))) (.ret [(.imm 0)]))))))))) (.let2 (.cmp .eq .w32) (.var 4) (.imm 6) (.jnz (.var 0)
  (.let2 (.cmp .ult .w32) (.var 3) (.imm 20) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w32)
  (.var 4) (.imm 20) (.let2 .and (.var 0) (.imm 3) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.call 520 [(.var 17)] (.jnz (.var 1) (.call 520 [(.var 19)] (.jnz
  (.var 1) (.call 520 [(.var 21)] (.jnz (.var 1) (.call 520 [(.var 23)] (.jnz (.var 1) (.call 520
  [(.var 25)] (.jnz (.var 1) (.let1 .id (.var 2) (.let1 .id (.var 1) (.let2 (.add .w64) (.var 1)
  (.var 0) (.let2 (.sub .w32) (.var 20) (.imm 20) (.let2 (.lshr .w32) (.var 0) (.imm 2) (.let1 .id
  (.var 0) (.let2 (.cmp .ne .w64) (.var 3) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 543
  [(.var 34), (.var 15), (.var 13), (.var 11), (.var 9), (.var 7)] (.ret [(.var 0)])))))))))) (.ret
  [(.imm 0)]))) (.ret [(.imm 0)]))) (.ret [(.imm 0)]))) (.ret [(.imm 0)]))) (.ret [(.imm
  0)]))))))))) (.let2 (.cmp .eq .w32) (.var 5) (.imm 4) (.jnz (.var 0) (.let2 (.cmp .ult .w32) (.var
  4) (.imm 4) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w32) (.var 5) (.imm 4) (.let2 .and
  (.var 0) (.imm 3) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.call
  520 [(.var 18)] (.jnz (.var 1) (.let2 (.sub .w32) (.var 10) (.imm 4) (.let2 (.lshr .w32) (.var 0)
  (.imm 2) (.let2 (.cmp .ne .w32) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 539
  [(.var 23), (.var 3)] (.ret [(.var 0)])))))) (.ret [(.imm 0)]))))))))) (.let2 (.cmp .eq .w32)
  (.var 6) (.imm 5) (.jnz (.var 0) (.call 550 [(.var 15), (.var 5)] (.ret [(.var 0)])) (.ret [(.imm
  0)]))))))))))) (.ret [(.imm 0)]))) (.ret [(.imm 0)])))))))))))

theorem ok_551 : UTblOkAt cecRawMod cecSigs 0 551 (.leaf uf_551) :=
  utbl_leaf_of_cec_src (localIdx := 7) mem_cec_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_init_ctx` (id 553, `Cec.Src.Driver[9]`). -/
@[expose] def uf_553 : UFlat :=
(.let2 (.cmp .eq .w64) (.var 5) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .eq .w64)
  (.var 4) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .ult .w64) (.var 6) (.imm 240)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 .and (.var 8) (.imm 7) (.let2 (.cmp .ne .w64) (.var 0)
  (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 10) (.var 9) (.let2 (.add .w64)
  (.var 9) (.var 8) (.let2 (.cmp .ult .w64) (.var 1) (.var 12) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let2 (.cmp .ult .w64) (.var 1) (.var 11) (.jnz (.var 0) (.ret [(.imm 0)]) (.store 8 (.var 14)
  (.var 14) (.let2 (.add .w64) (.var 14) (.imm 8) (.store 8 (.var 4) (.var 0) (.let2 (.add .w64)
  (.var 15) (.imm 16) (.store 8 (.var 14) (.var 0) (.let2 (.add .w64) (.var 16) (.imm 24) (.store 8
  (.var 15) (.var 0) (.let2 (.add .w64) (.var 17) (.imm 32) (.store 8 (.var 6) (.var 0) (.let2 (.add
  .w64) (.var 18) (.imm 160) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 19) (.imm 168)
  (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 20) (.imm 176) (.store 8 (.imm 100000000)
  (.var 0) (.let2 (.add .w64) (.var 21) (.imm 224) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64)
  (.var 22) (.imm 228) (.store 4 (.imm 0) (.var 0) (.group [(.call 548 [(.var 23)] (.jnz (.var 0)
  (.call 530 [(.var 24)] (.ret [(.var 25)])) (.ret [(.imm 0)])))] (.let2 (.cmp .eq .w64) (.var 18)
  (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 24) (.imm 40) (.store 8 (.imm 0) (.var 0) (.let2
  (.add .w64) (.var 25) (.imm 48) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 26) (.imm 56)
  (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 27) (.imm 200) (.store 4 (.imm 0) (.var 0)
  (.jump 0 []))))))))) (.let2 (.cmp .eq .w64) (.var 20) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let2 (.add .w64) (.var 21) (.var 20) (.let2 (.cmp .ult .w64) (.var 0) (.var 22) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 27) (.imm 40) (.store 8 (.var 24) (.var 0) (.let2 (.add
  .w64) (.var 28) (.imm 48) (.store 8 (.var 25) (.var 0) (.let2 (.add .w64) (.var 29) (.imm 56)
  (.store 8 (.var 4) (.var 0) (.call 520 [(.var 30)] (.jnz (.var 1) (.let2 (.cmp .ne .w32) (.var 0)
  (.imm 843597123) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 520 [(.var 33)] (.jnz (.var 1) (.let2
  (.add .w64) (.var 35) (.imm 200) (.store 4 (.var 1) (.var 0) (.jump 0 []))) (.ret [(.imm 0)])))))
  (.ret [(.imm 0)])))))))))))))))))))))))))))))))))))))))))))))))))))

theorem ok_553 : UTblOkAt cecRawMod cecSigs 0 553 (.leaf uf_553) :=
  utbl_leaf_of_cec_src (localIdx := 9) mem_cec_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_run_ctx` (id 554, `Cec.Src.Driver[10]`). -/
@[expose] def uf_554 : UFlat :=
(.let2 (.add .w64) (.var 0) (.imm 40) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 56) (.load
  8 (.var 0) (.let2 (.cmp .eq .w64) (.var 2) (.var 0) (.jnz (.var 0) (.call 552 [(.var 5)] (.jnz
  (.var 0) (.ret [(.imm 20)]) (.ret [(.imm 0)]))) (.group [(.let2 (.add .w64) (.var 6) (.imm 200)
  (.load 4 (.var 0) (.let2 (.cmp .ult .w32) (.var 2) (.var 0) (.jnz (.var 0) (.call 551 [(.var 9)]
  (.jnz (.var 0) (.let2 (.add .w32) (.var 4) (.imm 1) (.jump 0 [(.var 0)])) (.ret [(.imm 0)])))
  (.let2 (.add .w64) (.var 9) (.imm 48) (.load 8 (.var 0) (.let2 (.add .w64) (.var 11) (.imm 56)
  (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2
  (.add .w64) (.var 14) (.imm 236) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.ret [(.imm 10)]) (.let2 (.add .w64) (.var 17) (.imm 232) (.load 4 (.var 0) (.let2 (.cmp
  .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 20)]) (.ret [(.imm 0)])))))))))))))))))))]
  (.jump 0 [(.imm 0)]))))))))

theorem ok_554 : UTblOkAt cecRawMod cecSigs 0 554 (.leaf uf_554) :=
  utbl_leaf_of_cec_src (localIdx := 10) mem_cec_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_check_bytes` (id 555, `Cec.Src.Driver[11]`). -/
@[expose] def uf_555 : UFlat :=
(.call 553 [(.var 1), (.var 0), (.var 5), (.var 4), (.var 3), (.var 2)] (.let2 (.cmp .eq .w64) (.var
  0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 554 [(.var 1)] (.ret [(.var 0)])))))

theorem ok_555 : UTblOkAt cecRawMod cecSigs 0 555 (.leaf uf_555) :=
  utbl_leaf_of_cec_src (localIdx := 11) mem_cec_of_Driver rfl (by t_kernel_rfl) (by t_kernel_rfl)

end

end LeanQbe.T.Examples.Cec.NvTier2
