/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.NvTier2.Sigs
import LeanQbe.T.FlatLemmas

/-!
# CEC Tier-2 CEC Core Leaf Certification Partition 1 (`Cec.NvTier2.UTblLeafC1`)

Certifies the first 16 CEC Core `UFlat` leaves (`Header`, `AigStrash`, `ConeSat`, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.NvTier2

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.NvCdcl

public section
/-- `UFlat` for `cec_rd32` (id 484, `Cec.Src.Header[0]`). -/
@[expose] def uf_484 : UFlat :=
  (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.add .w64) (.var 1) (.var 0) (.load 1 (.var 0)
  (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.add .w64) (.var 5) (.var 0)
  (.load 1 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.add .w64)
  (.var 9) (.var 0) (.load 1 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 3)
  (.let2 (.add .w64) (.var 13) (.var 0) (.load 1 (.var 0) (.let1 .id (.var 0) (.let2 (.shl .w32)
  (.var 8) (.imm 8) (.let2 .or (.var 13) (.var 0) (.let2 (.shl .w32) (.var 6) (.imm 16) (.let2
  .or (.var 1) (.var 0) (.let2 (.shl .w32) (.var 4) (.imm 24) (.let2 .or (.var 1) (.var 0) (.ret
  [(.var 0)])))))))))))))))))))))))

theorem ok_484 : UTblOkAt cecRawMod cecSigs 0 484 (.leaf uf_484) :=
  utbl_leaf_of_cec_src (localIdx := 0) mem_cec_of_Header rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_rd32_at` (id 485, `Cec.Src.Header[1]`). -/
@[expose] def uf_485 : UFlat :=
  (.let2 (.cmp .ugt .w64) (.var 1) (.var 0) (.jnz (.var 0) (.ret [(.imm 0), (.imm 0)]) (.let2
  (.sub .w64) (.var 1) (.var 2) (.let2 (.cmp .ult .w64) (.var 0) (.imm 4) (.jnz (.var 0) (.ret
  [(.imm 0), (.imm 0)]) (.call 484 [(.var 4)] (.ret [(.imm 1), (.var 0)])))))))

theorem ok_485 : UTblOkAt cecRawMod cecSigs 0 485 (.leaf uf_485) :=
  utbl_leaf_of_cec_src (localIdx := 1) mem_cec_of_Header rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_next_u32` (id 486, `Cec.Src.Header[2]`). -/
@[expose] def uf_486 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 24) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 32)
  (.load 8 (.var 0) (.call 485 [(.var 2), (.var 0)] (.jnz (.var 1) (.let2 (.add .w64) (.var 6)
  (.imm 24) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 9)
  (.imm 24) (.store 8 (.var 1) (.var 0) (.ret [(.imm 1), (.var 4)])))))) (.ret [(.imm 0), (.imm
  0)])))))))

theorem ok_486 : UTblOkAt cecRawMod cecSigs 0 486 (.leaf uf_486) :=
  utbl_leaf_of_cec_src (localIdx := 2) mem_cec_of_Header rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_hint_u32` (id 487, `Cec.Src.Header[3]`). -/
@[expose] def uf_487 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 48) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 56)
  (.load 8 (.var 0) (.call 485 [(.var 2), (.var 0)] (.jnz (.var 1) (.let2 (.add .w64) (.var 6)
  (.imm 48) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 9)
  (.imm 48) (.store 8 (.var 1) (.var 0) (.ret [(.imm 1), (.var 4)])))))) (.ret [(.imm 0), (.imm
  0)])))))))

theorem ok_487 : UTblOkAt cecRawMod cecSigs 0 487 (.leaf uf_487) :=
  utbl_leaf_of_cec_src (localIdx := 3) mem_cec_of_Header rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_subst_lit` (id 488, `Cec.Src.Header[4]`). -/
@[expose] def uf_488 : UFlat :=
  (.let2 (.lshr .w32) (.var 0) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 4) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 5) (.imm 1) (.let2
  .xor (.var 1) (.var 0) (.ret [(.var 0)]))))))))

theorem ok_488 : UTblOkAt cecRawMod cecSigs 0 488 (.leaf uf_488) :=
  utbl_leaf_of_cec_src (localIdx := 4) mem_cec_of_Header rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_read_cone` (id 489, `Cec.Src.Header[5]`). -/
@[expose] def uf_489 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 208) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32) (.var 2)
  (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 4) (.imm 120) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 6) (.imm 184) (.load 4 (.var 0) (.group [(.let2 (.cmp .ult
  .w32) (.var 2) (.var 11) (.jnz (.var 0) (.call 487 [(.var 13)] (.jnz (.var 1) (.let2 (.cmp
  .ule .w32) (.var 0) (.var 6) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 16)
  (.imm 208) (.load 4 (.var 0) (.let2 (.cmp .uge .w32) (.var 3) (.var 0) (.jnz (.var 0) (.ret
  [(.imm 0)]) (.let1 .id (.var 9) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  15) (.var 0) (.store 4 (.var 7) (.var 0) (.let2 (.add .w32) (.var 12) (.imm 1) (.jump 0 [(.var
  8), (.var 0), (.var 9), (.var 8)])))))))))))) (.ret [(.imm 0)]))) (.ret [(.imm 1)])))] (.jump
  0 [(.var 0), (.imm 0), (.imm 0), (.imm 0)]))))))))))

theorem ok_489 : UTblOkAt cecRawMod cecSigs 0 489 (.leaf uf_489) :=
  utbl_leaf_of_cec_src (localIdx := 5) mem_cec_of_Header rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_mk_and` (id 490, `Cec.Src.AigStrash[0]`). -/
@[expose] def uf_490 : UFlat :=
  (.let2 (.lshr .w32) (.var 1) (.imm 1) (.let2 (.add .w64) (.var 3) (.imm 208) (.load 4 (.var 0)
  (.let2 (.cmp .uge .w32) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 4294967295)]) (.let2
  (.lshr .w32) (.var 4) (.imm 1) (.let2 (.add .w64) (.var 7) (.imm 208) (.load 4 (.var 0) (.let2
  (.cmp .uge .w32) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 4294967295)]) (.let2 (.cmp .eq
  .w32) (.var 9) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .eq .w32) (.var 9) (.imm
  0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .eq .w32) (.var 11) (.imm 1) (.jnz (.var 0)
  (.ret [(.var 11)]) (.let2 (.cmp .eq .w32) (.var 11) (.imm 1) (.jnz (.var 0) (.ret [(.var 13)])
  (.let2 (.cmp .eq .w32) (.var 13) (.var 12) (.jnz (.var 0) (.ret [(.var 14)]) (.let2 .xor (.var
  13) (.imm 1) (.let2 (.cmp .eq .w32) (.var 15) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)])
  (.group [(.let1 .id (.var 1) (.let1 .id (.var 1) (.let1 (.sext .w32 .w64) (.imm 32) (.let2
  (.shl .w64) (.var 1) (.var 0) (.let2 .or (.var 3) (.var 0) (.let2 (.add .w64) (.var 24) (.imm
  88) (.load 8 (.var 0) (.let2 (.add .w64) (.var 26) (.imm 72) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 28) (.imm 216) (.load 4 (.var 0) (.let2 (.sub .w32) (.var 0) (.imm 1) (.call 425
  [(.var 13), (.var 12)] (.let2 .and (.var 0) (.var 1) (.group [(.let2 (.cmp .ult .w32) (.var 0)
  (.var 5) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 12) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 41) (.imm 208) (.load 4 (.var 0) (.let2 (.add .w64)
  (.var 43) (.imm 212) (.load 4 (.var 0) (.let2 (.cmp .uge .w32) (.var 2) (.var 0) (.jnz (.var
  0) (.ret [(.imm 4294967295)]) (.let2 (.add .w64) (.var 46) (.imm 208) (.load 4 (.var 0) (.let1
  .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 22) (.var 0)
  (.store 8 (.var 27) (.var 0) (.let2 (.add .w32) (.var 3) (.imm 1) (.let2 (.add .w64) (.var 52)
  (.imm 208) (.store 4 (.var 1) (.var 0) (.let1 .id (.var 19) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 29) (.var 0) (.store 4 (.var 8) (.var 0) (.let2 (.mul .w32) (.var
  8) (.imm 2) (.ret [(.var 0)]))))))))))))))))))))) (.group [(.let2 (.add .w32) (.var 7) (.imm
  1) (.let2 .and (.var 0) (.var 11) (.let2 (.add .w32) (.var 8) (.imm 1) (.jump 1 [(.var 1),
  (.var 0)]))))] (.let2 (.add .w64) (.var 41) (.imm 184) (.load 4 (.var 0) (.let2 (.cmp .ugt
  .w32) (.var 3) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 44) (.imm 208) (.load 4 (.var
  0) (.let2 (.cmp .ult .w32) (.var 6) (.var 0) (.jnz (.var 0) (.let1 .id (.var 7) (.let2 (.mul
  .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 21) (.var 0) (.load 8 (.var 0) (.let2 (.cmp
  .eq .w64) (.var 0) (.var 27) (.jnz (.var 0) (.let2 (.mul .w32) (.var 12) (.imm 2) (.ret [(.var
  0)])) (.jump 0 []))))))) (.jump 0 []))))) (.jump 0 [])))))))))))) (.ret [(.imm
  4294967295)])))] (.jump 0 [(.var 0), (.imm 0)]))))))))))))))))] (.let2 (.cmp .ugt .w32) (.var
  16) (.var 15) (.jnz (.var 0) (.jump 0 [(.var 16), (.var 17)]) (.jump 0 [(.var 17), (.var
  16)])))))))))))))))))))))))))))

theorem ok_490 : UTblOkAt cecRawMod cecSigs 0 490 (.leaf uf_490) :=
  utbl_leaf_of_cec_src (localIdx := 0) mem_cec_of_AigStrash rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_aig_xor` (id 491, `Cec.Src.AigStrash[1]`). -/
@[expose] def uf_491 : UFlat :=
  (.call 490 [(.var 2), (.var 1), (.var 0)] (.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295)
  (.jnz (.var 0) (.ret [(.imm 4294967295)]) (.let2 .xor (.var 3) (.imm 1) (.let2 .xor (.var 3)
  (.imm 1) (.call 490 [(.var 6), (.var 1), (.var 0)] (.let2 (.cmp .eq .w32) (.var 0) (.imm
  4294967295) (.jnz (.var 0) (.ret [(.imm 4294967295)]) (.let2 .xor (.var 5) (.imm 1) (.let2
  .xor (.var 2) (.imm 1) (.call 490 [(.var 10), (.var 1), (.var 0)] (.ret [(.var 0)]))))))))))))

theorem ok_491 : UTblOkAt cecRawMod cecSigs 0 491 (.leaf uf_491) :=
  utbl_leaf_of_cec_src (localIdx := 1) mem_cec_of_AigStrash rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_aig_or` (id 492, `Cec.Src.AigStrash[2]`). -/
@[expose] def uf_492 : UFlat :=
  (.let2 .xor (.var 1) (.imm 1) (.let2 .xor (.var 1) (.imm 1) (.call 490 [(.var 4), (.var 1),
  (.var 0)] (.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.ret [(.imm
  4294967295)]) (.let2 .xor (.var 1) (.imm 1) (.ret [(.var 0)])))))))

theorem ok_492 : UTblOkAt cecRawMod cecSigs 0 492 (.leaf uf_492) :=
  utbl_leaf_of_cec_src (localIdx := 2) mem_cec_of_AigStrash rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_strash_step` (id 493, `Cec.Src.AigStrash[3]`). -/
@[expose] def uf_493 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 204) (.load 4 (.var 0) (.let2 (.cmp .ult .w32) (.var 2)
  (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 4) (.imm 192) (.load 4
  (.var 0) (.let2 (.cmp .ugt .w32) (.var 5) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2
  (.add .w64) (.var 7) (.imm 64) (.load 8 (.var 0) (.let2 (.add .w64) (.var 9) (.imm 80) (.load
  8 (.var 0) (.group [(.let2 (.add .w64) (.var 11) (.imm 204) (.load 4 (.var 0) (.let2 (.cmp
  .ult .w32) (.var 0) (.var 12) (.jnz (.var 0) (.let2 (.add .w64) (.var 14) (.imm 204) (.load 4
  (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 9)
  (.var 0) (.load 8 (.var 0) (.let2 .and (.var 0) (.imm 4294967295) (.let1 (.trunc .w32) (.var
  0) (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.lshr .w64) (.var 3) (.var 0) (.let1 (.trunc
  .w32) (.var 0) (.call 488 [(.var 14), (.var 3)] (.call 488 [(.var 15), (.var 1)] (.call 490
  [(.var 27), (.var 1), (.var 0)] (.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295) (.jnz (.var
  0) (.ret [(.imm 0)]) (.let1 .id (.var 13) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 20) (.var 0) (.store 4 (.var 4) (.var 0) (.let2 (.add .w32) (.var 16) (.imm 1)
  (.let2 (.add .w64) (.var 33) (.imm 204) (.store 4 (.var 1) (.var 0) (.jump 0
  [])))))))))))))))))))))))) (.ret [(.imm 1)])))))] (.jump 0 []))))))))))))))

theorem ok_493 : UTblOkAt cecRawMod cecSigs 0 493 (.leaf uf_493) :=
  utbl_leaf_of_cec_src (localIdx := 3) mem_cec_of_AigStrash rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_map_local` (id 494, `Cec.Src.ConeSat[0]`). -/
@[expose] def uf_494 : UFlat :=
  (.let2 (.lshr .w32) (.var 1) (.imm 1) (.let2 (.add .w64) (.var 3) (.imm 104) (.load 8 (.var 0)
  (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0)
  (.load 4 (.var 0) (.group [(.let2 (.shl .w32) (.var 0) (.imm 1) (.let2 .and (.var 11) (.imm 1)
  (.let2 .or (.var 1) (.var 0) (.ret [(.var 0), (.var 4)]))))] (.let2 (.cmp .eq .w32) (.var 0)
  (.imm 4294967295) (.jnz (.var 0) (.let1 .id (.var 7) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 7) (.var 0) (.store 4 (.var 11) (.var 0) (.let2 (.add .w64) (.var 13)
  (.imm 112) (.load 8 (.var 0) (.let1 .id (.var 13) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 2) (.var 0) (.store 4 (.var 15) (.var 0) (.let2 (.add .w32) (.var 16) (.imm
  1) (.jump 0 [(.var 0), (.var 17)])))))))))))) (.jump 0 [(.var 8), (.var 1)])))))))))))

theorem ok_494 : UTblOkAt cecRawMod cecSigs 0 494 (.leaf uf_494) :=
  utbl_leaf_of_cec_src (localIdx := 0) mem_cec_of_ConeSat rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_clear_local` (id 495, `Cec.Src.ConeSat[1]`). -/
@[expose] def uf_495 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 104) (.load 8 (.var 0) (.let2 (.add .w64) (.var 3) (.imm
  112) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 5) (.jnz (.var 0)
  (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 4) (.var 0)
  (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 10) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w32) (.var 8) (.imm 1)
  (.jump 0 [(.var 0)])))))))))) (.ret [])))] (.jump 0 [(.imm 0)]))))))

theorem ok_495 : UTblOkAt cecRawMod cecSigs 0 495 (.leaf uf_495) :=
  utbl_leaf_of_cec_src (localIdx := 1) mem_cec_of_ConeSat rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_assign_cone_vars` (id 496, `Cec.Src.ConeSat[2]`). -/
@[expose] def uf_496 : UFlat :=
  (.let2 (.add .w64) (.var 3) (.imm 120) (.load 8 (.var 0) (.let2 (.add .w64) (.var 5) (.imm 72)
  (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 7) (.jnz (.var 0) (.let1 .id
  (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 8) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 10)
  (.var 0) (.load 8 (.var 0) (.let2 .and (.var 0) (.imm 4294967295) (.let1 (.trunc .w32) (.var
  0) (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.lshr .w64) (.var 3) (.var 0) (.let1 (.trunc
  .w32) (.var 0) (.group [(.call 495 [(.var 24), (.var 16)] (.ret [(.imm 0), (.imm 0)]))] (.let2
  (.cmp .ult .w32) (.var 3) (.imm 2) (.jnz (.var 0) (.jump 0 []) (.let2 (.cmp .ult .w32) (.var
  1) (.imm 2) (.jnz (.var 0) (.jump 0 []) (.let2 (.lshr .w32) (.var 5) (.imm 1) (.let2 (.cmp
  .uge .w32) (.var 0) (.var 12) (.jnz (.var 0) (.jump 0 []) (.let2 (.lshr .w32) (.var 4) (.imm
  1) (.let2 (.cmp .uge .w32) (.var 0) (.var 14) (.jnz (.var 0) (.jump 0 []) (.let2 (.shl .w32)
  (.var 15) (.imm 1) (.call 494 [(.var 31), (.var 0), (.var 23)] (.let2 (.add .w32) (.var 23)
  (.imm 1) (.jump 1 [(.var 1), (.var 2), (.var 0)])))))))))))))))))))))))))))) (.group [(.let2
  (.cmp .ult .w32) (.var 0) (.var 11) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 14) (.var 0) (.load 8 (.var 0)
  (.let2 .and (.var 0) (.imm 4294967295) (.let1 (.trunc .w32) (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 32) (.let2 (.lshr .w64) (.var 3) (.var 0) (.let1 (.trunc .w32) (.var 0) (.call 494
  [(.var 28), (.var 3), (.var 16)] (.call 494 [(.var 30), (.var 2), (.var 0)] (.let2 (.add .w32)
  (.var 18) (.imm 1) (.jump 0 [(.var 1), (.var 2), (.var 0)]))))))))))))))))) (.call 494 [(.var
  15), (.var 14), (.var 3)] (.group [(.ret [(.imm 1), (.var 1)])] (.let2 (.cmp .uge .w32) (.var
  15) (.imm 2) (.jnz (.var 0) (.call 494 [(.var 18), (.var 16), (.var 1)] (.jump 0 [(.var 0),
  (.var 1)])) (.jump 0 [(.var 1), (.var 2)])))))))] (.jump 0 [(.var 3), (.var 2), (.imm 0)]))))]
  (.jump 0 [(.imm 0), (.imm 0), (.imm 0)]))))))

theorem ok_496 : UTblOkAt cecRawMod cecSigs 0 496 (.leaf uf_496) :=
  utbl_leaf_of_cec_src (localIdx := 2) mem_cec_of_ConeSat rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_init_kitten` (id 497, `Cec.Src.ConeSat[3]`). -/
@[expose] def uf_497 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 8) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 144)
  (.load 8 (.var 0) (.let2 (.sub .w64) (.var 2) (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.imm
  524288) (.jnz (.var 0) (.let2 (.add .w64) (.var 6) (.imm 224) (.store 4 (.imm 0) (.var 0)
  (.let2 (.add .w64) (.var 7) (.imm 228) (.store 4 (.imm 0) (.var 0) (.ret [(.imm 0)])))))
  (.let2 (.add .w64) (.var 6) (.imm 136) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 0)
  (.let2 (.add .w64) (.var 1) (.var 0) (.let1 (.trunc .w8) (.imm 112) (.store 1 (.var 0) (.var
  1) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.add .w64) (.var 4) (.var 0) (.let1 (.trunc .w8)
  (.imm 32) (.store 1 (.var 0) (.var 1) (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.add .w64)
  (.var 7) (.var 0) (.let1 (.trunc .w8) (.imm 99) (.store 1 (.var 0) (.var 1) (.let1 (.sext .w32
  .w64) (.imm 3) (.let2 (.add .w64) (.var 10) (.var 0) (.let1 (.trunc .w8) (.imm 110) (.store 1
  (.var 0) (.var 1) (.let1 (.sext .w32 .w64) (.imm 4) (.let2 (.add .w64) (.var 13) (.var 0)
  (.let1 (.trunc .w8) (.imm 102) (.store 1 (.var 0) (.var 1) (.let1 (.sext .w32 .w64) (.imm 5)
  (.let2 (.add .w64) (.var 16) (.var 0) (.let1 (.trunc .w8) (.imm 32) (.store 1 (.var 0) (.var
  1) (.let1 (.sext .w32 .w64) (.imm 6) (.let2 (.add .w64) (.var 19) (.var 0) (.let1 (.trunc .w8)
  (.imm 49) (.store 1 (.var 0) (.var 1) (.let1 (.sext .w32 .w64) (.imm 7) (.let2 (.add .w64)
  (.var 22) (.var 0) (.let1 (.trunc .w8) (.imm 32) (.store 1 (.var 0) (.var 1) (.let1 (.sext
  .w32 .w64) (.imm 8) (.let2 (.add .w64) (.var 25) (.var 0) (.let1 (.trunc .w8) (.imm 48)
  (.store 1 (.var 0) (.var 1) (.let1 (.sext .w32 .w64) (.imm 9) (.let2 (.add .w64) (.var 28)
  (.var 0) (.let1 (.trunc .w8) (.imm 10) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var
  38) (.imm 136) (.load 8 (.var 0) (.let2 (.add .w64) (.var 40) (.imm 136) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 0) (.imm 10) (.let2 (.add .w64) (.var 43) (.imm 144) (.load 8 (.var
  0) (.call 110 [(.var 5), (.var 2), (.var 0), (.var 40), (.imm 1000000)] (.let2 (.cmp .eq .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 47) (.imm 224) (.store 4 (.imm 0)
  (.var 0) (.let2 (.add .w64) (.var 48) (.imm 228) (.store 4 (.imm 0) (.var 0) (.ret [(.imm
  0)]))))) (.let2 (.add .w64) (.var 1) (.imm 928) (.load 8 (.var 0) (.call 285 [(.var 0)] (.let2
  (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 51) (.imm 224)
  (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 52) (.imm 228) (.store 4 (.imm 0) (.var
  0) (.ret [(.imm 0)]))))) (.let2 (.add .w64) (.var 51) (.imm 152) (.store 8 (.var 6) (.var 0)
  (.let1 (.trunc .w32) (.var 2) (.let2 (.add .w64) (.var 53) (.imm 228) (.store 4 (.var 1) (.var
  0) (.let2 (.add .w64) (.var 54) (.imm 224) (.store 4 (.imm 1) (.var 0) (.ret [(.imm
  1)]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem ok_497 : UTblOkAt cecRawMod cecSigs 0 497 (.leaf uf_497) :=
  utbl_leaf_of_cec_src (localIdx := 3) mem_cec_of_ConeSat rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_fill_gate_lits` (id 498, `Cec.Src.ConeSat[4]`). -/
@[expose] def uf_498 : UFlat :=
  (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 5) (.var 0)
  (.load 8 (.var 0) (.let2 .and (.var 0) (.imm 4294967295) (.let1 (.trunc .w32) (.var 0) (.let1
  (.sext .w32 .w64) (.imm 32) (.let2 (.lshr .w64) (.var 3) (.var 0) (.let1 (.trunc .w32) (.var
  0) (.let1 .id (.var 10) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 13)
  (.var 0) (.load 4 (.var 0) (.let2 (.shl .w32) (.var 0) (.imm 1) (.let2 (.lshr .w32) (.var 8)
  (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 19)
  (.var 0) (.load 4 (.var 0) (.let2 (.shl .w32) (.var 0) (.imm 1) (.let2 .and (.var 14) (.imm 1)
  (.let2 .or (.var 1) (.var 0) (.let2 (.lshr .w32) (.var 13) (.imm 1) (.let1 .id (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0) (.load 4 (.var 0) (.let2
  (.shl .w32) (.var 0) (.imm 1) (.let2 .and (.var 19) (.imm 1) (.let2 .or (.var 1) (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 32) (.var 0) (.let2 .xor (.var 19) (.imm 1) (.store 4 (.var 0) (.var 1) (.let1 (.sext
  .w32 .w64) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 36) (.var 0)
  (.store 4 (.var 15) (.var 0) (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 39) (.var 0) (.store 4 (.var 10) (.var 0) (.ret
  []))))))))))))))))))))))))))))))))))))))))))))

theorem ok_498 : UTblOkAt cecRawMod cecSigs 0 498 (.leaf uf_498) :=
  utbl_leaf_of_cec_src (localIdx := 4) mem_cec_of_ConeSat rfl (by t_kernel_rfl) (by t_kernel_rfl)

/-- `UFlat` for `cec_cone_refute_kitten` (id 499, `Cec.Src.ConeSat[5]`). -/
@[expose] def uf_499 : UFlat :=
  (.let2 (.add .w64) (.var 5) (.imm 224) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm
  0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .eq .w32) (.var 4) (.imm 0) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 9) (.imm 228) (.load 4 (.var 0) (.let2 (.cmp .ugt
  .w32) (.var 7) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .ugt .w32) (.var 8)
  (.imm 8192) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 13) (.imm 152) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 0) (.imm 168) (.store 8 (.imm 1000000) (.var 0) (.let2 (.add
  .w64) (.var 1) (.imm 432) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 33) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.store 4 (.imm 4294967295) (.var
  0) (.call 287 [(.var 6), (.var 17)] (.let2 (.add .w64) (.var 21) (.imm 128) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 23) (.imm 120) (.load 8 (.var 0) (.let2 (.add .w64) (.var 25) (.imm
  72) (.load 8 (.var 0) (.let2 (.add .w64) (.var 27) (.imm 104) (.load 8 (.var 0) (.group
  [(.let2 (.cmp .ult .w32) (.var 0) (.var 27) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 8) (.var 0) (.load 4 (.var 0) (.call 498
  [(.var 8), (.var 6), (.var 0), (.var 12)] (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0) (.load 4 (.var 0) (.let1 (.sext .w32
  .w64) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0)
  (.load 4 (.var 0) (.call 290 [(.var 28), (.var 20), (.imm 2)] (.jnz (.var 0) (.let1 (.sext
  .w32 .w64) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0)
  (.store 4 (.var 4) (.var 0) (.call 290 [(.var 32), (.var 24), (.imm 2)] (.jnz (.var 0) (.let1
  (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 27)
  (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 30) (.var 0) (.load 4 (.var 0) (.let2 .xor (.var 0) (.imm 1) (.store 4 (.var 0)
  (.var 5) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 35) (.var 0) (.let2 .xor (.var 20) (.imm 1) (.store 4 (.var 0) (.var 1) (.let1
  (.sext .w32 .w64) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 39)
  (.var 0) (.let2 .xor (.var 20) (.imm 1) (.store 4 (.var 0) (.var 1) (.call 290 [(.var 49),
  (.var 41), (.imm 3)] (.jnz (.var 0) (.let2 (.add .w32) (.var 35) (.imm 1) (.jump 0 [(.var
  0)])) (.ret [(.imm 0)])))))))))))))))))))))) (.ret [(.imm 0)]))))))) (.ret [(.imm
  0)])))))))))))))))) (.let2 (.lshr .w32) (.var 30) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 5) (.var 0) (.load 4 (.var 0) (.let2 (.shl
  .w32) (.var 0) (.imm 1) (.let2 .and (.var 36) (.imm 1) (.let2 .or (.var 1) (.var 0) (.let2
  (.cmp .ule .w32) (.var 37) (.imm 1) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0) (.let2 .and (.var 41)
  (.imm 1) (.let2 .xor (.var 5) (.var 0) (.store 4 (.var 0) (.var 2) (.call 290 [(.var 30),
  (.var 22), (.imm 1)] (.jnz (.var 0) (.call 296 [(.var 31), (.var 41)] (.let2 (.cmp .eq .w64)
  (.var 0) (.imm 20) (.ret [(.var 0)]))) (.ret [(.imm 0)]))))))))) (.let2 (.lshr .w32) (.var 38)
  (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 14)
  (.var 0) (.load 4 (.var 0) (.let2 (.shl .w32) (.var 0) (.imm 1) (.let2 .and (.var 44) (.imm 1)
  (.let2 .or (.var 1) (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0) (.store 4 (.var 12) (.var 0) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0)
  (.store 4 (.var 6) (.var 0) (.call 290 [(.var 39), (.var 31), (.imm 2)] (.jnz (.var 0) (.let1
  (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 34)
  (.var 0) (.let2 .xor (.var 19) (.imm 1) (.store 4 (.var 0) (.var 1) (.let1 (.sext .w32 .w64)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 38) (.var 0) (.let2
  .xor (.var 14) (.imm 1) (.store 4 (.var 0) (.var 1) (.call 290 [(.var 48), (.var 40), (.imm
  2)] (.jnz (.var 0) (.call 296 [(.var 49), (.var 59)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20)
  (.ret [(.var 0)]))) (.ret [(.imm 0)]))))))))))))) (.ret [(.imm
  0)])))))))))))))))))))))))))))))))] (.jump 0 [(.imm 0)])))))))))))))))))))))))))))))))))

theorem ok_499 : UTblOkAt cecRawMod cecSigs 0 499 (.leaf uf_499) :=
  utbl_leaf_of_cec_src (localIdx := 5) mem_cec_of_ConeSat rfl (by t_kernel_rfl) (by t_kernel_rfl)

end

end LeanQbe.T.Examples.Cec.NvTier2
