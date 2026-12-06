/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.NvCdcl.Sigs
import LeanQbe.T.FlatLemmas

/-!
# Kissat `UTbl` Leaf Certification Partition 3 (`NvCdcl.UTblLeaf3`)

Certifies 16 pre-compiled `UFlat` leaves via `utbl_leaf_of_src` + `t_kernel_rfl`
(`0` `Kissat.Proof.*` imports, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full

public section

/-- `UFlat` for `kissat_init_state_impl` (id 113, `Src.Internal[9]`). -/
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
  .w64) (.var 19) (.var 0) (.jnz (.var 0) (.jump 0 [(.imm 0), (.imm 0), (.var 18)]) (.jump 0 [(.var
  17), (.var 5), (.var 4)])))))))] (.let2 (.cmp .ugt .w64) (.var 10) (.imm 8388608) (.jnz (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.shl .w64) (.var 13) (.var 0) (.let2 (.add .w64) (.var
  15) (.var 0) (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.shl .w64) (.imm 8388608) (.var 0) (.let2
  (.add .w64) (.var 2) (.var 0) (.jump 0 [(.imm 8388608), (.var 0)]))))))) (.jump 0 [(.var 11),
  (.var 5)])))) (.jump 0 [(.var 11), (.var 10), (.var 4)]))))))))))))))))] (.let2 (.cmp .uge .w64)
  (.var 0) (.imm 524288) (.jnz (.var 0) (.jump 0 [(.imm 4096)]) (.jump 0 [(.imm
  8)])))))))))))))))))) (.ret [(.imm 0)])))

theorem ok_113 : UTblOkAt kissatModule kissatSigs 0 113 (.leaf uf_113) :=
  utbl_leaf_of_src (localIdx := 9) mem_of_Internal rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_init_state` (id 114, `Src.Internal[10]`). -/
@[expose] def uf_114 : UFlat :=
  (.call 113 [(.var 4), (.var 3), (.var 2), (.var 1), (.var 0)] (.ret [(.var 0)]))

theorem ok_114 : UTblOkAt kissatModule kissatSigs 0 114 (.leaf uf_114) :=
  utbl_leaf_of_src (localIdx := 10) mem_of_Internal rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_init_workspace` (id 115, `Src.Internal[11]`). -/
@[expose] def uf_115 : UFlat :=
  (.let2 (.cmp .ult .w64) (.var 1) (.imm 3456) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w64)
  (.imm 18446744073709551615) (.var 2) (.let2 (.cmp .ugt .w64) (.var 4) (.var 0) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 5) (.imm 2304) (.let2 (.sub .w64) (.var 5) (.imm 2304)
  (.call 114 [(.var 9), (.var 8), (.var 1), (.var 0), (.var 5)] (.jnz (.var 0) (.call 77 [(.var 2)]
  (.ret [(.var 2)])) (.ret [(.imm 0)]))))))))))

theorem ok_115 : UTblOkAt kissatModule kissatSigs 0 115 (.leaf uf_115) :=
  utbl_leaf_of_src (localIdx := 11) mem_of_Internal rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_classify` (id 117, `Src.Internal[13]`). -/
@[expose] def uf_117 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 504) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 488)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.var 0) (.group [(.call 14 [(.var 6)] (.group
  [(.call 15 [(.var 8), (.var 0)] (.ret []))] (.jnz (.var 1) (.let2 .or (.var 0) (.imm 2) (.jump 0
  [(.var 0)])) (.let1 (.not .w64) (.imm 2) (.let2 .and (.var 1) (.var 0) (.jump 0 [(.var 0)]))))))]
  (.let2 (.cmp .ugt .w64) (.var 0) (.imm 100000) (.jnz (.var 0) (.let2 (.add .w64) (.var 6) (.imm
  504) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 1000) (.let2 (.mul .w64) (.var 4) (.imm
  990) (.let2 (.cmp .uge .w64) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0
  [(.imm 0)]))))))) (.jump 0 [(.imm 0)])))))))))

theorem ok_117 : UTblOkAt kissatModule kissatSigs 0 117 (.leaf uf_117) :=
  utbl_leaf_of_src (localIdx := 13) mem_of_Internal rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_flush_delayed_slow` (id 119, `Src.PropSearch[1]`). -/
@[expose] def uf_119 : UFlat :=
  (.let2 (.add .w64) (.var 2) (.imm 128) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 4)
  (.let2 (.add .w64) (.var 1) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 6) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 5) (.var 0) (.load 4 (.var 0)
  (.let2 (.add .w64) (.var 10) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 9) (.var 0) (.load 4 (.var 0) (.call 50 [(.var 15), (.var 8), (.var 4), (.var 0), (.imm 2)]
  (.jnz (.var 0) (.let2 (.add .w64) (.var 15) (.imm 3) (.let2 (.add .w64) (.var 17) (.imm 104)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 19) (.imm 120) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 21) (.imm 40) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 1) (.var 23) (.jnz
  (.var 0) (.let2 (.mul .w64) (.var 2) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.load 4
  (.var 0) (.let2 (.add .w64) (.var 5) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 27) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 9) (.imm 2) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.load 4 (.var 0) (.let2 (.add
  .w64) (.var 37) (.imm 56) (.load 8 (.var 0) (.let2 (.add .w64) (.var 39) (.imm 464) (.load 8
  (.var 0) (.let1 .id (.var 12) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var
  0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 26) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let2 (.add .w64) (.var 4) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 31) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.group [(.let2 (.add
  .w64) (.var 30) (.imm 3) (.jump 1 [(.var 0), (.var 1)]))] (.group [(.group [(.jump 2 [(.var 0)])]
  (.group [(.group [(.jump 2 [(.var 0)])] (.group [(.call 50 [(.var 53), (.var 24), (.var 20),
  (.var 16), (.imm 2)] (.jnz (.var 0) (.let2 (.add .w64) (.var 54) (.imm 120) (.load 8 (.var 0)
  (.jump 1 [(.var 0)]))) (.ret [(.imm 0)])))] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var
  0) (.let2 (.cmp .ugt .w64) (.var 15) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 16) (.imm
  2) (.let2 (.cmp .ule .w64) (.var 0) (.var 33) (.jnz (.var 0) (.let2 (.mul .w64) (.var 13) (.imm
  4) (.let2 (.add .w64) (.var 39) (.var 0) (.let1 (.trunc .w32) (.var 20) (.store 4 (.var 0) (.var
  1) (.let2 (.add .w64) (.var 16) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 43) (.var 0) (.store 4 (.imm 2) (.var 0) (.let2 (.mul .w64) (.var 24) (.imm 4) (.let2 (.add
  .w64) (.var 39) (.var 0) (.store 4 (.var 32) (.var 0) (.let2 (.add .w64) (.var 26) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 42) (.var 0) (.store 4 (.var 31)
  (.var 0) (.let2 (.add .w64) (.var 29) (.imm 2) (.let2 (.add .w64) (.var 69) (.imm 56) (.store 8
  (.var 1) (.var 0) (.jump 1 [(.var 45)]))))))))))))))))))) (.jump 0 [])))) (.jump 0 []))) (.jump 0
  [])))))] (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 6)
  (.var 1) (.let2 (.cmp .eq .w64) (.var 0) (.var 16) (.jnz (.var 0) (.let2 (.add .w64) (.var 17)
  (.imm 2) (.let2 (.cmp .ule .w64) (.var 0) (.var 34) (.jnz (.var 0) (.let2 (.mul .w64) (.var 19)
  (.imm 4) (.let2 (.add .w64) (.var 34) (.var 0) (.store 4 (.var 27) (.var 0) (.let2 (.add .w64)
  (.var 21) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 37) (.var 0)
  (.store 4 (.var 26) (.var 0) (.let2 (.add .w64) (.var 19) (.imm 1) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 46) (.var 0) (.let2 (.add .w64) (.var 13) (.imm 2) (.let1
  (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 2) (.let2 (.add .w64) (.var 29) (.imm 2) (.let2
  (.add .w64) (.var 69) (.imm 56) (.store 8 (.var 1) (.var 0) (.jump 1 [(.var 45)])))))))))))))))))
  (.jump 0 [])))) (.jump 0 [])))) (.jump 0 [])))))] (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 6) (.var 1) (.let2 (.add .w64) (.var 0) (.imm 2) (.let2 (.cmp
  .ule .w64) (.var 0) (.var 17) (.jnz (.var 0) (.let2 (.add .w64) (.var 9) (.var 4) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 34) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq
  .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let2 (.add .w64) (.var 14) (.var 9) (.let2
  (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 40)
  (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 20) (.var 15) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 45) (.var 0) (.store 4 (.var 38) (.var 0) (.let2 (.add .w64) (.var 23) (.var 18) (.let2
  (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 49)
  (.var 0) (.store 4 (.var 38) (.var 0) (.let2 (.add .w64) (.var 31) (.imm 1) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 58) (.var 0) (.let2 (.add .w64) (.var 25) (.imm 2)
  (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 2) (.group [(.jump 2 [(.var 55)])] (.let2
  (.cmp .uge .w64) (.var 39) (.imm 2) (.jnz (.var 0) (.let2 (.sub .w64) (.var 40) (.imm 2) (.let2
  (.add .w64) (.var 82) (.imm 464) (.store 8 (.var 1) (.var 0) (.jump 0 [])))) (.jump 0
  []))))))))))))))))))) (.jump 0 [])))))))) (.jump 0 []))))))) (.jump 0 []))))) (.jump 0
  [])))))))))))))))))))))))))))))))) (.ret [(.imm 1)])))] (.jump 0 [(.var 6), (.var 2)])))))))))
  (.ret [(.imm 0)]))))))))))))))))

theorem ok_119 : UTblOkAt kissatModule kissatSigs 0 119 (.leaf uf_119) :=
  utbl_leaf_of_src (localIdx := 1) mem_of_PropSearch rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_propagate_ignore_hot` (id 121, `Src.PropSearch[3]`). -/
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
  23), (.var 1)]))) (.let2 (.add .w64) (.var 20) (.imm 1) (.let2 (.add .w64) (.var 2) (.imm 31)
  (.let2 (.lshr .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 2) (.var 0) (.let2 (.lshr .w32)
  (.var 17) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 64) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 15) (.var 10) (.group [(.group
  [(.let2 (.cmp .ult .w64) (.var 1) (.var 5) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4)
  (.let2 (.add .w64) (.var 49) (.var 0) (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64)
  (.var 51) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 3) (.let2 (.add .w64) (.var 6)
  (.imm 1) (.let2 (.add .w64) (.var 8) (.imm 1) (.jump 0 [(.var 0), (.var 1)]))))))))) (.let2 (.add
  .w64) (.var 34) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 89) (.var
  0) (.let2 (.sub .w64) (.var 4) (.var 12) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var
  2) (.group [(.group [(.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.let2
  (.add .w64) (.var 108) (.imm 168) (.store 8 (.var 50) (.var 0) (.let2 (.add .w64) (.var 59) (.imm
  1) (.let2 (.add .w64) (.var 110) (.imm 152) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var
  111) (.imm 144) (.store 8 (.var 25) (.var 0) (.let2 (.add .w64) (.var 112) (.imm 792) (.store 8
  (.var 25) (.var 0) (.let2 (.add .w64) (.var 113) (.imm 512) (.store 8 (.var 25) (.var 0) (.group
  [(.ret [(.var 7)])] (.let2 (.add .w64) (.var 114) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .ne
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 79 [(.var 117), (.var 27)] (.jump 0 [])) (.let2
  (.add .w64) (.var 117) (.imm 600) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.var 29) (.let2
  (.add .w64) (.var 120) (.imm 600) (.store 8 (.var 1) (.var 0) (.jump 0 []))))))))))))))))))))))]
  (.let2 (.cmp .eq .w64) (.var 1) (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 109) (.imm 760)
  (.store 8 (.imm 1) (.var 0) (.jump 0 []))) (.jump 0 [])))) (.let2 (.add .w64) (.var 58) (.imm 1)
  (.jump 4 [(.var 0), (.var 22), (.var 3), (.var 50), (.var 21), (.var 20), (.var 19)]))))] (.let2
  (.cmp .ugt .w64) (.var 10) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 106) (.imm 40) (.load
  8 (.var 0) (.let2 (.add .w64) (.var 108) (.imm 56) (.load 8 (.var 0) (.let2 (.add .w64) (.var
  110) (.imm 464) (.load 8 (.var 0) (.group [(.group [(.jump 2 [(.var 4), (.var 3)])] (.let2 (.cmp
  .uge .w64) (.var 0) (.var 22) (.jnz (.var 0) (.let2 (.add .w64) (.var 118) (.imm 56) (.store 8
  (.var 4) (.var 0) (.let2 (.add .w64) (.var 119) (.imm 464) (.store 8 (.var 4) (.var 0) (.jump 0
  []))))) (.jump 0 []))))] (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 20) (.jnz (.var 0)
  (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 86) (.var 0) (.load 4 (.var 0)
  (.let2 (.add .w64) (.var 4) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 90) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 2) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 94) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 8)
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 118) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2
  (.add .w64) (.var 4) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 123)
  (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.group [(.let2 (.add .w64) (.var 28) (.imm 3)
  (.jump 1 [(.var 2), (.var 1), (.var 0)]))] (.group [(.group [(.jump 2 [(.var 3), (.var 2), (.var
  1), (.var 0)])] (.group [(.group [(.let2 (.add .w64) (.var 139) (.imm 56) (.store 8 (.var 27)
  (.var 0) (.let2 (.add .w64) (.var 140) (.imm 464) (.store 8 (.var 27) (.var 0) (.group [(.let2
  (.add .w64) (.var 142) (.imm 56) (.load 8 (.var 0) (.let2 (.add .w64) (.var 144) (.imm 464)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 146) (.imm 120) (.load 8 (.var 0) (.jump 7 [(.var 0),
  (.var 6), (.var 4), (.var 2), (.var 33)])))))))] (.call 119 [(.var 141), (.var 26), (.var 46)]
  (.jnz (.var 0) (.jump 0 [(.var 46)]) (.jump 0 [(.imm 2)]))))))))] (.let2 (.cmp .eq .w64) (.var 0)
  (.imm 0) (.jnz (.var 0) (.let2 (.cmp .ugt .w64) (.var 27) (.imm 0) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 28) (.imm 2) (.let2 (.cmp .ule .w64) (.var 0) (.var 34) (.jnz (.var 0) (.let2 (.mul
  .w64) (.var 13) (.imm 4) (.let2 (.add .w64) (.var 131) (.var 0) (.let1 (.trunc .w32) (.var 32)
  (.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 16) (.imm 1) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 135) (.var 0) (.store 4 (.imm 2) (.var 0) (.let2 (.mul .w64)
  (.var 36) (.imm 4) (.let2 (.add .w64) (.var 98) (.var 0) (.store 4 (.var 28) (.var 0) (.let2
  (.add .w64) (.var 38) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 101)
  (.var 0) (.store 4 (.var 27) (.var 0) (.let2 (.add .w64) (.var 41) (.imm 2) (.jump 2 [(.var 103),
  (.var 59), (.var 0), (.var 41)]))))))))))))))))) (.jump 0 [])))) (.jump 0 []))) (.jump 0 []))))]
  (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 6) (.var 1)
  (.let2 (.cmp .eq .w64) (.var 0) (.var 28) (.jnz (.var 0) (.let2 (.add .w64) (.var 29) (.imm 2)
  (.let2 (.cmp .ule .w64) (.var 0) (.var 35) (.jnz (.var 0) (.let2 (.mul .w64) (.var 31) (.imm 4)
  (.let2 (.add .w64) (.var 93) (.var 0) (.store 4 (.var 23) (.var 0) (.let2 (.add .w64) (.var 33)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 96) (.var 0) (.store 4
  (.var 22) (.var 0) (.let2 (.add .w64) (.var 19) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 138) (.var 0) (.let2 (.add .w64) (.var 13) (.imm 2) (.let1 (.trunc .w32)
  (.var 0) (.store 4 (.var 0) (.var 2) (.let2 (.add .w64) (.var 41) (.imm 2) (.jump 1 [(.var 103),
  (.var 59), (.var 0), (.var 41)]))))))))))))))) (.jump 0 [])))) (.jump 0 [])))) (.jump 0 [])))))]
  (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 6) (.var 1)
  (.let2 (.add .w64) (.var 0) (.imm 2) (.let2 (.cmp .ule .w64) (.var 0) (.var 29) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 9) (.var 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 93) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 14) (.var 9) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 99) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq
  .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let2 (.add .w64) (.var 20) (.var 15) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 104) (.var 0) (.store 4 (.var 34) (.var 0)
  (.let2 (.add .w64) (.var 23) (.var 18) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 108) (.var 0) (.store 4 (.var 34) (.var 0) (.let2
  (.add .w64) (.var 31) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 150)
  (.var 0) (.let2 (.add .w64) (.var 25) (.imm 2) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0)
  (.var 2) (.group [(.jump 2 [(.var 115), (.var 71), (.var 54), (.var 0)])] (.let2 (.cmp .uge .w64)
  (.var 52) (.imm 2) (.jnz (.var 0) (.let2 (.sub .w64) (.var 53) (.imm 2) (.jump 0 [(.var 0)]))
  (.jump 0 [(.var 53)]))))))))))))))))))) (.jump 0 [])))))))) (.jump 0 []))))))) (.jump 0 [])))))
  (.jump 0 [])))))))))))))))))))))))))))) (.jump 1 [(.var 64), (.var 20), (.var 3), (.var 2), (.var
  1)])))] (.jump 0 [(.var 2), (.var 0), (.imm 0)]))))))))) (.jump 0 [(.var 54), (.var 10)]))))]
  (.let2 (.cmp .ult .w64) (.var 6) (.var 11) (.jnz (.var 0) (.let2 (.add .w64) (.var 106) (.imm
  464) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 14) (.var 9) (.let2 (.add .w64) (.var 1) (.var 0)
  (.let2 (.add .w64) (.var 110) (.imm 464) (.store 8 (.var 1) (.var 0) (.group [(.let2 (.cmp .ult
  .w64) (.var 0) (.var 18) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64)
  (.var 62) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1)
  (.jump 0 [(.var 0)]))))) (.jump 1 [])))] (.jump 0 [(.var 12)])))))))) (.jump 0 []))))))))))))]
  (.jump 0 [(.var 5), (.var 4)]))] (.group [(.jnz (.var 0) (.group [(.group [(.jump 2 [(.var 18),
  (.var 17), (.var 16), (.var 15), (.var 5), (.var 4), (.var 3), (.var 2), (.var 1), (.var 0),
  (.var 10)])] (.jnz (.var 4) (.group [(.group [(.let2 (.mul .w64) (.var 47) (.imm 4) (.let2 (.add
  .w64) (.var 101) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.group [(.jnz (.var 8) (.let1
  .id (.var 12) (.let2 (.add .w64) (.var 0) (.imm 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 107) (.var 0) (.store 4 (.var 17) (.var 0) (.let2 (.add .w64) (.var 2) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 110) (.var 0) (.store 4 (.var 21)
  (.var 0) (.let2 (.add .w64) (.var 5) (.var 18) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 113) (.var 0) (.store 4 (.var 68) (.var 0) (.jump 3 [(.var 13), (.var 12), (.var 11),
  (.var 10), (.var 20), (.var 26)])))))))))))))) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add
  .w64) (.var 70) (.var 0) (.store 4 (.var 15) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 73) (.var 0) (.store 4 (.var 17) (.var 0)
  (.let2 (.add .w64) (.var 6) (.imm 2) (.jump 6 [(.var 29), (.var 28), (.var 27), (.var 26), (.var
  9), (.var 8), (.var 0), (.var 6), (.var 16), (.imm 2), (.var 21)]))))))))))] (.let2 (.cmp .ne
  .w64) (.var 0) (.var 26) (.jnz (.var 0) (.let2 (.sub .w64) (.var 15) (.var 27) (.let2 (.add .w64)
  (.var 2) (.var 0) (.let2 (.sub .w64) (.var 18) (.var 29) (.let2 (.add .w64) (.var 4) (.var 0)
  (.let2 (.sub .w64) (.var 28) (.var 31) (.let2 (.add .w64) (.var 6) (.var 0) (.jump 0 [(.var 7),
  (.var 2), (.var 4), (.var 0)]))))))) (.jump 0 [(.var 27), (.var 16), (.var 15), (.var
  24)]))))))))] (.jnz (.var 0) (.call 118 [(.var 112), (.var 5), (.var 4), (.var 3)] (.jump 0
  [(.var 0)])) (.jump 0 [(.imm 0)])))] (.let2 (.cmp .ugt .w64) (.var 6) (.imm 0) (.jnz (.var 0)
  (.call 120 [(.var 111), (.var 7)] (.jump 0 [(.imm 0), (.var 0)])) (.jump 0 [(.var 7), (.imm
  1)])))) (.jump 0 [(.var 19), (.var 8), (.var 7), (.var 16), (.var 6), (.var 5)])))] (.group
  [(.let2 (.cmp .ult .w64) (.var 2) (.var 10) (.jnz (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 4)
  (.let2 (.add .w64) (.var 54) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 2147483648)
  (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 8) (.imm 1)
  (.let2 .and (.var 3) (.imm 2147483647) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 102) (.var 0)
  (.load 1 (.var 0) (.let2 (.mul .w64) (.var 12) (.imm 4) (.let2 (.add .w64) (.var 64) (.var 0)
  (.store 4 (.var 9) (.var 0) (.let2 (.add .w64) (.var 14) (.imm 1) (.let1 (.trunc .w8) (.imm 0)
  (.let1 (.sext .w8 .w32) (.var 4) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sgt .w32) (.var
  1) (.var 0) (.jnz (.var 0) (.jump 0 [(.var 24), (.var 23), (.var 22), (.var 21), (.var 11), (.var
  4), (.var 18)]) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 8) (.let1 (.sext .w8
  .w32) (.var 1) (.let2 (.cmp .slt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var
  126) (.imm 528) (.store 8 (.imm 1) (.var 0) (.let1 .id (.var 64) (.let2 (.add .w64) (.var 128)
  (.imm 536) (.store 8 (.var 1) (.var 0) (.let1 .id (.var 17) (.let2 (.add .w64) (.var 130) (.imm
  544) (.store 8 (.var 1) (.var 0) (.jump 1 [(.var 33), (.var 32), (.var 31), (.var 30), (.var 20),
  (.var 13), (.var 27), (.imm 1), (.imm 0), (.imm 0), (.imm 0), (.imm 0), (.imm 0)]))))))))) (.let2
  (.add .w64) (.var 25) (.imm 1) (.let2 (.lshr .w32) (.var 15) (.imm 1) (.let1 .id (.var 0) (.let1
  .id (.var 17) (.let2 (.add .w64) (.var 119) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var
  0) (.var 1) (.let2 .xor (.var 20) (.imm 1) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 123)
  (.var 0) (.let1 (.neg .w32) (.imm 1) (.let1 (.trunc .w8) (.var 0) (.store 1 (.var 0) (.var 2)
  (.let2 (.sub .w64) (.var 38) (.imm 1) (.group [(.let2 (.mul .w64) (.var 9) (.imm 4) (.let2 (.add
  .w64) (.var 120) (.var 0) (.store 4 (.var 55) (.var 0) (.group [(.let2 (.mul .w64) (.var 12)
  (.imm 4) (.let2 (.add .w64) (.var 117) (.var 0) (.let1 (.trunc .w32) (.var 45) (.store 4 (.var 0)
  (.var 1) (.let2 (.mul .w64) (.var 46) (.imm 4) (.let2 (.add .w64) (.var 122) (.var 0) (.store 4
  (.var 34) (.var 0) (.let2 (.add .w64) (.var 48) (.imm 1) (.jump 2 [(.var 0), (.var 9), (.var 6),
  (.var 20), (.var 36), (.var 29), (.var 43)])))))))))] (.let2 (.cmp .eq .w32) (.var 55) (.imm 0)
  (.jnz (.var 0) (.let2 (.mul .w64) (.var 12) (.imm 4) (.let2 (.add .w64) (.var 121) (.var 0)
  (.store 4 (.imm 4294967295) (.var 0) (.let1 (.trunc .w32) (.var 14) (.call 65 [(.var 144), (.var
  0), (.imm 0)] (.let2 (.add .w64) (.var 44) (.imm 1) (.jump 0 [(.var 0)]))))))) (.let2 .or (.imm
  2147483648) (.var 78) (.group [(.let2 (.mul .w64) (.var 14) (.imm 4) (.let2 (.add .w64) (.var
  123) (.var 0) (.store 4 (.var 2) (.var 0) (.jump 1 [(.var 45)]))))] (.jnz (.var 99) (.let2 (.lshr
  .w32) (.var 79) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 124) (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [(.var 0)])] (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let2 .and (.var 1) (.imm 2147483648) (.let2 (.cmp .ne
  .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.var 3)]) (.jump 0 [(.var 8)])))) (.jump 0
  [(.var 6)]))))))))) (.jump 0 [(.var 0)]))))))))))] (.jnz (.var 98) (.group [(.jump 1 [])] (.let2
  .and (.var 26) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 111) (.var 11) (.let1 (.neg .w32) (.imm 1) (.let1 (.trunc .w8) (.var 0) (.store 1
  (.var 0) (.var 2) (.jump 0 []))))) (.let2 (.add .w64) (.var 111) (.var 11) (.let1 (.trunc .w8)
  (.imm 1) (.store 1 (.var 0) (.var 1) (.jump 0 [])))))))) (.jump 0
  [])))))))))))))))))))))))))))))))))))) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 100) (.var 0)
  (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8
  .w32) (.var 1) (.let2 (.cmp .sgt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var
  15) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 67) (.var 0) (.load 4
  (.var 0) (.let2 (.add .w64) (.var 19) (.imm 2) (.let2 (.mul .w64) (.var 19) (.imm 4) (.let2 (.add
  .w64) (.var 71) (.var 0) (.store 4 (.var 16) (.var 0) (.let2 (.add .w64) (.var 21) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 74) (.var 0) (.store 4 (.var 6)
  (.var 0) (.let2 (.add .w64) (.var 24) (.imm 2) (.jump 0 [(.var 30), (.var 29), (.var 28), (.var
  27), (.var 6), (.var 0), (.var 24)])))))))))))))) (.let2 (.add .w64) (.var 15) (.imm 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 67) (.var 0) (.load 4 (.var 0) (.let2
  (.add .w64) (.var 19) (.imm 2) (.let2 (.add .w64) (.var 21) (.imm 1) (.let1 .id (.var 2) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 108) (.var 0) (.load 4 (.var 0) (.let2
  .and (.var 0) (.imm 524288) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0
  [(.var 31), (.var 30), (.var 29), (.var 6), (.var 7), (.var 26), (.var 25)]) (.let1 .id (.var 8)
  (.let2 (.add .w64) (.var 0) (.imm 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 115) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 119) (.var 0) (.load 4 (.var 0) (.let2 .xor (.var 4)
  (.var 0) (.let2 .xor (.var 0) (.var 76) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 130) (.var
  0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext
  .w8 .w32) (.var 1) (.let2 (.cmp .sgt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.mul .w64)
  (.var 44) (.imm 4) (.let2 (.add .w64) (.var 96) (.var 0) (.store 4 (.var 9) (.var 0) (.let2 (.add
  .w64) (.var 46) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 99) (.var
  0) (.store 4 (.var 31) (.var 0) (.let2 (.add .w64) (.var 49) (.imm 2) (.jump 0 [(.var 55), (.var
  54), (.var 53), (.var 30), (.var 31), (.var 0), (.var 49)]))))))))) (.let1 .id (.var 26) (.let2
  (.add .w64) (.var 0) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 133)
  (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 .id (.var 32) (.let2 (.add .w64) (.var 0)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 139) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 0) (.group [(.group [(.jnz (.var 0) (.let2 (.add .w64) (.var 42) (.imm
  1) (.let1 .id (.var 45) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 152) (.var 0) (.let1 (.trunc .w32) (.var 7) (.store 4 (.var 0) (.var 1)
  (.group [(.jump 3 [(.var 80), (.var 79), (.var 78), (.var 12), (.var 56), (.var 6), (.var 5)])]
  (.let2 (.cmp .eq .w32) (.var 7) (.var 108) (.jnz (.var 0) (.let2 (.mul .w64) (.var 41) (.imm 4)
  (.let2 (.add .w64) (.var 156) (.var 0) (.store 4 (.var 34) (.var 0) (.let2 (.add .w64) (.var 43)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 159) (.var 0) (.store 4
  (.var 13) (.var 0) (.let2 (.add .w64) (.var 46) (.var 14) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 162) (.var 0) (.store 4 (.var 117) (.var 0) (.let2 (.mul .w64) (.var 77)
  (.imm 4) (.let2 (.add .w64) (.var 129) (.var 0) (.store 4 (.var 42) (.var 0) (.let2 (.add .w64)
  (.var 79) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 132) (.var 0)
  (.store 4 (.var 64) (.var 0) (.let2 (.add .w64) (.var 82) (.imm 2) (.jump 0 [(.var 0), (.var 82),
  (.imm 0), (.imm 0), (.imm 0), (.imm 0), (.imm 0)])))))))))))))))))))) (.let2 (.cmp .ult .w64)
  (.var 68) (.var 138) (.jnz (.var 0) (.let2 (.mul .w64) (.var 42) (.imm 4) (.let2 (.add .w64)
  (.var 157) (.var 0) (.store 4 (.var 35) (.var 0) (.let2 (.add .w64) (.var 44) (.imm 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 160) (.var 0) (.store 4 (.var 14) (.var 0)
  (.let2 (.add .w64) (.var 47) (.var 15) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 163) (.var 0) (.store 4 (.var 118) (.var 0) (.let2 (.mul .w64) (.var 77) (.imm 4) (.let2
  (.add .w64) (.var 151) (.var 0) (.store 4 (.var 19) (.var 0) (.let2 (.add .w64) (.var 79) (.imm
  1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 154) (.var 0) (.store 4 (.var
  46) (.var 0) (.let2 (.add .w64) (.var 82) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 157) (.var 0) (.store 4 (.var 68) (.var 0) (.let2 (.add .w64) (.var 85) (.imm
  3) (.jump 0 [(.var 87), (.var 0), (.imm 0), (.imm 0), (.imm 0), (.imm 0), (.imm
  0)])))))))))))))))))))))))) (.jump 4 [(.var 75), (.var 74), (.var 73), (.var 7), (.var 51), (.var
  70), (.var 69), (.var 77), (.imm 1), (.var 9), (.var 33), (.var 52), (.var 10)])))))))))))))
  (.let2 (.mul .w64) (.var 62) (.imm 4) (.let2 (.add .w64) (.var 114) (.var 0) (.store 4 (.var 59)
  (.var 0) (.let2 (.add .w64) (.var 64) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 117) (.var 0) (.store 4 (.var 49) (.var 0) (.let2 (.add .w64) (.var 67) (.imm 2)
  (.let1 .id (.var 50) (.let2 (.cmp .eq .w64) (.var 0) (.var 171) (.jnz (.var 0) (.jump 2 [(.var
  75), (.var 74), (.var 73), (.var 50), (.var 51), (.var 2), (.var 69)]) (.let1 (.trunc .w8) (.imm
  0) (.let1 (.sext .w8 .w32) (.var 31) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .slt .w32)
  (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 177) (.imm 528) (.store 8 (.imm 2)
  (.var 0) (.let1 .id (.var 57) (.let2 (.add .w64) (.var 179) (.imm 176) (.store 8 (.var 1) (.var
  0) (.jump 3 [(.var 82), (.var 81), (.var 80), (.var 57), (.var 58), (.var 9), (.var 76), (.imm
  1), (.imm 0), (.imm 0), (.imm 0), (.imm 0), (.imm 0)])))))) (.let2 (.add .w64) (.var 54) (.imm 1)
  (.group [(.let2 (.lshr .w32) (.var 39) (.imm 1) (.let1 .id (.var 0) (.let1 .id (.var 41) (.let2
  (.add .w64) (.var 171) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.let2
  .xor (.var 44) (.imm 1) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 175) (.var 0) (.let1 (.neg
  .w32) (.imm 1) (.let1 (.trunc .w8) (.var 0) (.store 1 (.var 0) (.var 2) (.let2 (.sub .w64) (.var
  90) (.imm 1) (.group [(.let2 (.mul .w64) (.var 9) (.imm 4) (.let2 (.add .w64) (.var 172) (.var 0)
  (.store 4 (.var 13) (.var 0) (.group [(.let2 (.mul .w64) (.var 12) (.imm 4) (.let2 (.add .w64)
  (.var 169) (.var 0) (.let1 (.trunc .w32) (.var 97) (.store 4 (.var 0) (.var 1) (.let2 (.mul .w64)
  (.var 98) (.imm 4) (.let2 (.add .w64) (.var 174) (.var 0) (.store 4 (.var 58) (.var 0) (.let2
  (.add .w64) (.var 100) (.imm 1) (.jump 5 [(.var 0), (.var 9), (.var 6), (.var 21), (.var 77),
  (.var 28), (.var 95)])))))))))] (.let2 (.cmp .eq .w32) (.var 13) (.imm 0) (.jnz (.var 0) (.let2
  (.mul .w64) (.var 12) (.imm 4) (.let2 (.add .w64) (.var 173) (.var 0) (.store 4 (.imm 4294967295)
  (.var 0) (.let1 (.trunc .w32) (.var 14) (.call 65 [(.var 196), (.var 0), (.imm 0)] (.let2 (.add
  .w64) (.var 96) (.imm 1) (.jump 0 [(.var 0)]))))))) (.let2 (.mul .w64) (.var 12) (.imm 4) (.let2
  (.add .w64) (.var 173) (.var 0) (.store 4 (.var 74) (.var 0) (.jump 0 [(.var 95)]))))))))))]
  (.jnz (.var 150) (.group [(.jump 1 [])] (.let2 .and (.var 50) (.imm 1) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 163) (.var 11) (.let1 (.neg .w32) (.imm
  1) (.let1 (.trunc .w8) (.var 0) (.store 1 (.var 0) (.var 2) (.jump 0 []))))) (.let2 (.add .w64)
  (.var 163) (.var 11) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.jump 0 []))))))))
  (.jump 0 []))))))))))))))))] (.let2 (.cmp .ult .w32) (.var 93) (.var 141) (.jnz (.var 0) (.group
  [(.let2 (.cmp .ult .w64) (.var 0) (.var 28) (.jnz (.var 0) (.let2 (.add .w64) (.var 51) (.var 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 167) (.var 0) (.load 4 (.var 0)
  (.group [(.let2 (.add .w64) (.var 6) (.imm 1) (.jump 1 [(.var 1), (.var 0)]))] (.let2 (.cmp .ne
  .w32) (.var 0) (.var 46) (.jnz (.var 0) (.let2 (.lshr .w32) (.var 1) (.imm 1) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 171) (.var 0) (.load 4 (.var 0)
  (.group [(.jump 1 [(.var 0)])] (.let2 (.cmp .ugt .w32) (.var 0) (.var 12) (.jnz (.var 0) (.jump 0
  [(.var 1)]) (.jump 0 [(.var 13)]))))))))) (.jump 0 [(.var 7)])))))))) (.jump 1 [(.var 2)])))]
  (.jump 0 [(.imm 0), (.imm 0)])) (.jump 0 [(.var 94)]))))))))))))))))))))))] (.jnz (.var 0) (.jump
  0 [(.var 2), (.var 1), (.var 0)]) (.group [(.jump 1 [(.var 2), (.var 1), (.var 0)])] (.group
  [(.let2 (.cmp .ult .w64) (.var 0) (.var 4) (.jnz (.var 0) (.let2 (.add .w64) (.var 33) (.var 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 149) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let2 (.add .w64) (.var 158) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8)
  (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sge
  .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 1 [(.var 12), (.var 7), (.imm 1)]) (.let2 (.add
  .w64) (.var 12) (.imm 1) (.jump 0 [(.var 0)])))))))))))))) (.jump 1 [(.var 1), (.var 3), (.var
  2)])))] (.jump 0 [(.imm 2)])))))] (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 7) (.jnz (.var
  0) (.let2 (.add .w64) (.var 30) (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 146) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 155) (.var 0)
  (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8
  .w32) (.var 1) (.let2 (.cmp .sge .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 1 [(.var 12),
  (.var 7), (.imm 1)]) (.let2 (.add .w64) (.var 12) (.imm 1) (.jump 0 [(.var 0)]))))))))))))))
  (.jump 1 [(.var 1), (.imm 0), (.imm 0)])))] (.jump 0 [(.var
  0)]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.jump 1 [(.var 7), (.var 6),
  (.var 5), (.var 4), (.var 3), (.var 2), (.var 1), (.var 9), (.imm 0), (.imm 0), (.imm 0), (.imm
  0), (.imm 0)])))] (.jump 0 [(.var 10), (.var 9), (.var 8), (.var 7), (.var 5), (.var 4), (.var
  2)]))) (.jump 1 [(.var 10), (.var 9), (.var 8), (.var 7), (.var 6), (.var 5), (.var 4), (.var 3),
  (.var 2), (.var 1), (.var 0)]))] (.jump 0 [(.var 35), (.var 32), (.var 31), (.var 6), (.var 16),
  (.var 16), (.var 16), (.var 0), (.imm 0), (.imm 0), (.imm 1)]))))))))))))))))))))))))))))))))))
  (.let2 (.add .w64) (.var 57) (.imm 168) (.store 8 (.var 5) (.var 0) (.let2 (.add .w64) (.var 58)
  (.imm 152) (.store 8 (.var 9) (.var 0) (.let2 (.add .w64) (.var 59) (.imm 144) (.store 8 (.var 9)
  (.var 0) (.let2 (.add .w64) (.var 60) (.imm 792) (.store 8 (.var 7) (.var 0) (.let2 (.add .w64)
  (.var 61) (.imm 512) (.store 8 (.var 7) (.var 0) (.group [(.ret [(.imm 0)])] (.let2 (.add .w64)
  (.var 62) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.call 79 [(.var 65), (.var 9)] (.jump 0 [])) (.let2 (.add .w64) (.var 65) (.imm 600) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 0) (.var 11) (.let2 (.add .w64) (.var 68) (.imm 600) (.store 8
  (.var 1) (.var 0) (.jump 0 [])))))))))))))))))))))))] (.jump 0 [(.var 46), (.var 44), (.var 34),
  (.var 4), (.var 2), (.var 0), (.imm 0)]))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem ok_121 : UTblOkAt kissatModule kissatSigs 0 121 (.leaf uf_121) :=
  utbl_leaf_of_src (localIdx := 3) mem_of_PropSearch rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_search_propagate` (id 123, `Src.PropSearch[5]`). -/
@[expose] def uf_123 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 152) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 144)
  (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 2) (.var 0) (.jnz (.var 0) (.group [(.ret [(.imm
  0)])] (.let2 (.add .w64) (.var 5) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0)
  (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 8) (.imm 512) (.load 8 (.var 0) (.let2 (.cmp
  .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 11) (.imm 520) (.load 8
  (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 14)
  (.imm 144) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 15) (.imm 152) (.store 8 (.imm 0)
  (.var 0) (.let2 (.add .w64) (.var 16) (.imm 512) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64)
  (.var 17) (.imm 176) (.store 8 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 18) (.imm 528)
  (.store 8 (.imm 0) (.var 0) (.jump 0 []))))))))))) (.jump 0 []))))) (.jump 0 []))))) (.jump 0
  [])))))) (.let2 (.add .w64) (.var 5) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0)
  (.imm 0) (.jnz (.var 0) (.ret [(.imm 2)]) (.let2 (.add .w64) (.var 8) (.imm 520) (.load 8 (.var
  0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 121 [(.var 11), (.imm
  4294967295)] (.ret [(.var 0)])) (.let2 (.add .w64) (.var 11) (.imm 64) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 13) (.imm 104) (.load 8 (.var 0) (.let2 (.add .w64) (.var 15) (.imm 120) (.load
  8 (.var 0) (.let2 (.add .w64) (.var 17) (.imm 112) (.load 8 (.var 0) (.let2 (.add .w64) (.var 19)
  (.imm 80) (.load 8 (.var 0) (.let2 (.add .w64) (.var 21) (.imm 88) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 23) (.imm 96) (.load 8 (.var 0) (.let2 (.add .w64) (.var 25) (.imm 360) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 27) (.imm 800) (.load 8 (.var 0) (.let2 (.add .w64) (.var 29)
  (.imm 224) (.load 8 (.var 0) (.let2 (.add .w64) (.var 31) (.imm 128) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 33) (.imm 448) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 3) (.let2
  (.add .w64) (.var 36) (.imm 160) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0) (.call 14 [(.var
  39)] (.let2 .and (.var 0) (.imm 2) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.let2 (.add .w64)
  (.var 42) (.imm 168) (.load 8 (.var 0) (.let2 (.add .w64) (.var 44) (.imm 792) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 46) (.imm 512) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var
  6) (.var 5) (.jnz (.var 0) (.let2 (.cmp .eq .w64) (.var 4) (.imm 0) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 57) (.imm 168) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 58) (.imm 152)
  (.store 8 (.var 10) (.var 0) (.let2 (.add .w64) (.var 59) (.imm 144) (.store 8 (.var 10) (.var 0)
  (.let2 (.add .w64) (.var 60) (.imm 792) (.store 8 (.var 8) (.var 0) (.let2 (.add .w64) (.var 61)
  (.imm 512) (.store 8 (.var 8) (.var 0) (.let2 (.add .w64) (.var 62) (.imm 600) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 0) (.var 9) (.let2 (.add .w64) (.var 65) (.imm 600) (.store 8 (.var 1)
  (.var 0) (.ret [(.imm 2)])))))))))))))))) (.let2 (.sub .w64) (.var 5) (.imm 1) (.let2 (.mul .w64)
  (.var 9) (.imm 4) (.let2 (.add .w64) (.var 34) (.var 0) (.load 4 (.var 0) (.let2 .xor (.var 0)
  (.imm 1) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var
  0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 51) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let2 (.add .w64) (.var 4) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 56) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.cmp .eq
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 20) (.imm 1) (.let2 (.add .w64)
  (.var 27) (.imm 1) (.jump 0 [(.var 0), (.var 27), (.var 26), (.var 19), (.var 24), (.var 23),
  (.var 1)]))) (.let2 (.add .w64) (.var 20) (.imm 1) (.let2 (.add .w64) (.var 2) (.imm 31) (.let2
  (.lshr .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 2) (.var 0) (.let2 (.lshr .w32) (.var 17)
  (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 61)
  (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 15) (.var 10) (.group [(.group [(.let2 (.cmp
  .ult .w64) (.var 1) (.var 5) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add
  .w64) (.var 49) (.var 0) (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 51) (.var
  0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 3) (.let2 (.add .w64) (.var 6) (.imm 1) (.let2
  (.add .w64) (.var 8) (.imm 1) (.jump 0 [(.var 0), (.var 1)]))))))))) (.let2 (.add .w64) (.var 34)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 86) (.var 0) (.let2 (.sub
  .w64) (.var 4) (.var 12) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 2) (.group
  [(.group [(.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.group [(.let2 (.add
  .w64) (.var 107) (.imm 168) (.store 8 (.var 50) (.var 0) (.let2 (.add .w64) (.var 59) (.imm 1)
  (.let2 (.add .w64) (.var 109) (.imm 152) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var
  110) (.imm 144) (.store 8 (.var 25) (.var 0) (.let2 (.add .w64) (.var 111) (.imm 792) (.store 8
  (.var 25) (.var 0) (.let2 (.add .w64) (.var 112) (.imm 512) (.store 8 (.var 25) (.var 0) (.let2
  (.add .w64) (.var 113) (.imm 600) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.var 26) (.let2
  (.add .w64) (.var 116) (.imm 600) (.store 8 (.var 1) (.var 0) (.ret [(.var 11)])))))))))))))))))]
  (.let2 (.cmp .eq .w64) (.var 1) (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 108) (.imm 760)
  (.store 8 (.imm 1) (.var 0) (.jump 0 []))) (.jump 0 []))))] (.let2 (.cmp .eq .w64) (.var 1) (.imm
  1) (.jnz (.var 0) (.let2 (.add .w64) (.var 108) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .eq
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 36 [(.var 111), (.imm 56)] (.group [(.jump 1 [])]
  (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.sub .w64) (.var 1) (.imm 1)
  (.call 37 [(.var 114), (.imm 56), (.var 0)] (.jump 0 []))) (.jump 0 []))))) (.jump 0 [])))))
  (.jump 0 [])))) (.let2 (.add .w64) (.var 58) (.imm 1) (.jump 4 [(.var 0), (.var 22), (.var 3),
  (.var 50), (.var 21), (.var 20), (.var 19)]))))] (.let2 (.cmp .ugt .w64) (.var 10) (.imm 0) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 105) (.imm 40) (.load 8 (.var 0) (.let2 (.add .w64) (.var 107)
  (.imm 56) (.load 8 (.var 0) (.let2 (.add .w64) (.var 109) (.imm 464) (.load 8 (.var 0) (.group
  [(.group [(.jump 2 [(.var 4), (.var 3)])] (.let2 (.cmp .uge .w64) (.var 0) (.var 22) (.jnz (.var
  0) (.let2 (.add .w64) (.var 117) (.imm 56) (.store 8 (.var 4) (.var 0) (.let2 (.add .w64) (.var
  118) (.imm 464) (.store 8 (.var 4) (.var 0) (.jump 0 []))))) (.jump 0 []))))] (.group [(.let2
  (.cmp .ult .w64) (.var 0) (.var 20) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2
  (.add .w64) (.var 83) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 4) (.imm 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 87) (.var 0) (.load 4 (.var 0) (.let2
  (.add .w64) (.var 8) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 91)
  (.var 0) (.load 4 (.var 0) (.let1 .id (.var 8) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl
  .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 115) (.var
  0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 4) (.imm 1) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 120) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0)
  (.group [(.let2 (.add .w64) (.var 28) (.imm 3) (.jump 1 [(.var 2), (.var 1), (.var 0)]))] (.group
  [(.group [(.jump 2 [(.var 3), (.var 2), (.var 1), (.var 0)])] (.group [(.group [(.let2 (.add
  .w64) (.var 138) (.imm 56) (.store 8 (.var 27) (.var 0) (.let2 (.add .w64) (.var 139) (.imm 464)
  (.store 8 (.var 27) (.var 0) (.group [(.let2 (.add .w64) (.var 141) (.imm 56) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 143) (.imm 464) (.load 8 (.var 0) (.let2 (.add .w64) (.var 145) (.imm
  120) (.load 8 (.var 0) (.jump 7 [(.var 0), (.var 6), (.var 4), (.var 2), (.var 33)])))))))]
  (.call 119 [(.var 140), (.var 26), (.var 46)] (.jnz (.var 0) (.jump 0 [(.var 46)]) (.jump 0
  [(.imm 2)]))))))))] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.cmp .ugt
  .w64) (.var 27) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 28) (.imm 2) (.let2 (.cmp .ule
  .w64) (.var 0) (.var 34) (.jnz (.var 0) (.let2 (.mul .w64) (.var 13) (.imm 4) (.let2 (.add .w64)
  (.var 128) (.var 0) (.let1 (.trunc .w32) (.var 32) (.store 4 (.var 0) (.var 1) (.let2 (.add .w64)
  (.var 16) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 132) (.var 0)
  (.store 4 (.imm 2) (.var 0) (.let2 (.mul .w64) (.var 36) (.imm 4) (.let2 (.add .w64) (.var 98)
  (.var 0) (.store 4 (.var 28) (.var 0) (.let2 (.add .w64) (.var 38) (.imm 1) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 101) (.var 0) (.store 4 (.var 27) (.var 0) (.let2
  (.add .w64) (.var 41) (.imm 2) (.jump 2 [(.var 103), (.var 59), (.var 0), (.var
  41)]))))))))))))))))) (.jump 0 [])))) (.jump 0 []))) (.jump 0 []))))] (.let2 (.cmp .ugt .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 6) (.var 1) (.let2 (.cmp .eq .w64)
  (.var 0) (.var 28) (.jnz (.var 0) (.let2 (.add .w64) (.var 29) (.imm 2) (.let2 (.cmp .ule .w64)
  (.var 0) (.var 35) (.jnz (.var 0) (.let2 (.mul .w64) (.var 31) (.imm 4) (.let2 (.add .w64) (.var
  93) (.var 0) (.store 4 (.var 23) (.var 0) (.let2 (.add .w64) (.var 33) (.imm 1) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 96) (.var 0) (.store 4 (.var 22) (.var 0) (.let2
  (.add .w64) (.var 19) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 135)
  (.var 0) (.let2 (.add .w64) (.var 13) (.imm 2) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0)
  (.var 2) (.let2 (.add .w64) (.var 41) (.imm 2) (.jump 1 [(.var 103), (.var 59), (.var 0), (.var
  41)]))))))))))))))) (.jump 0 [])))) (.jump 0 [])))) (.jump 0 [])))))] (.let2 (.cmp .ugt .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 6) (.var 1) (.let2 (.add .w64) (.var 0)
  (.imm 2) (.let2 (.cmp .ule .w64) (.var 0) (.var 29) (.jnz (.var 0) (.let2 (.add .w64) (.var 9)
  (.var 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 93) (.var 0) (.load 4
  (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 14) (.var 9) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 99) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm
  4294967295) (.jnz (.var 0) (.let2 (.add .w64) (.var 20) (.var 15) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 104) (.var 0) (.store 4 (.var 34) (.var 0) (.let2 (.add .w64)
  (.var 23) (.var 18) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 108) (.var 0) (.store 4 (.var 34) (.var 0) (.let2 (.add .w64) (.var 31)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 147) (.var 0) (.let2 (.add
  .w64) (.var 25) (.imm 2) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 2) (.group
  [(.jump 2 [(.var 115), (.var 71), (.var 54), (.var 0)])] (.let2 (.cmp .uge .w64) (.var 52) (.imm
  2) (.jnz (.var 0) (.let2 (.sub .w64) (.var 53) (.imm 2) (.jump 0 [(.var 0)])) (.jump 0 [(.var
  53)]))))))))))))))))))) (.jump 0 [])))))))) (.jump 0 []))))))) (.jump 0 []))))) (.jump 0
  [])))))))))))))))))))))))))))) (.jump 1 [(.var 64), (.var 20), (.var 3), (.var 2), (.var 1)])))]
  (.jump 0 [(.var 2), (.var 0), (.imm 0)]))))))))) (.jump 0 [(.var 54), (.var 10)]))))] (.let2
  (.cmp .ult .w64) (.var 6) (.var 11) (.jnz (.var 0) (.let2 (.add .w64) (.var 105) (.imm 464)
  (.load 8 (.var 0) (.let2 (.sub .w64) (.var 14) (.var 9) (.let2 (.add .w64) (.var 1) (.var 0)
  (.let2 (.add .w64) (.var 109) (.imm 464) (.store 8 (.var 1) (.var 0) (.group [(.let2 (.cmp .ult
  .w64) (.var 0) (.var 18) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64)
  (.var 62) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1)
  (.jump 0 [(.var 0)]))))) (.jump 1 [])))] (.jump 0 [(.var 12)])))))))) (.jump 0 []))))))))))))]
  (.jump 0 [(.var 5), (.var 4)]))] (.group [(.jnz (.var 0) (.group [(.group [(.jump 2 [(.var 18),
  (.var 17), (.var 16), (.var 15), (.var 5), (.var 4), (.var 3), (.var 2), (.var 1), (.var 0),
  (.var 10)])] (.jnz (.var 4) (.group [(.group [(.let2 (.mul .w64) (.var 47) (.imm 4) (.let2 (.add
  .w64) (.var 98) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.group [(.jnz (.var 8) (.let1 .id
  (.var 12) (.let2 (.add .w64) (.var 0) (.imm 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 104) (.var 0) (.store 4 (.var 17) (.var 0) (.let2 (.add .w64) (.var 2) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 107) (.var 0) (.store 4 (.var 21)
  (.var 0) (.let2 (.add .w64) (.var 5) (.var 18) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 110) (.var 0) (.store 4 (.var 68) (.var 0) (.jump 3 [(.var 13), (.var 12), (.var 11),
  (.var 10), (.var 20), (.var 26)])))))))))))))) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add
  .w64) (.var 70) (.var 0) (.store 4 (.var 15) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 73) (.var 0) (.store 4 (.var 17) (.var 0)
  (.let2 (.add .w64) (.var 6) (.imm 2) (.jump 6 [(.var 29), (.var 28), (.var 27), (.var 26), (.var
  9), (.var 8), (.var 0), (.var 6), (.var 16), (.imm 2), (.var 21)]))))))))))] (.let2 (.cmp .ne
  .w64) (.var 0) (.var 26) (.jnz (.var 0) (.let2 (.sub .w64) (.var 15) (.var 27) (.let2 (.add .w64)
  (.var 2) (.var 0) (.let2 (.sub .w64) (.var 18) (.var 29) (.let2 (.add .w64) (.var 4) (.var 0)
  (.let2 (.sub .w64) (.var 28) (.var 31) (.let2 (.add .w64) (.var 6) (.var 0) (.jump 0 [(.var 7),
  (.var 2), (.var 4), (.var 0)]))))))) (.jump 0 [(.var 27), (.var 16), (.var 15), (.var
  24)]))))))))] (.jnz (.var 0) (.call 118 [(.var 111), (.var 5), (.var 4), (.var 3)] (.jump 0
  [(.var 0)])) (.jump 0 [(.imm 0)])))] (.let2 (.cmp .ugt .w64) (.var 6) (.imm 0) (.jnz (.var 0)
  (.call 120 [(.var 110), (.var 7)] (.jump 0 [(.imm 0), (.var 0)])) (.jump 0 [(.var 7), (.imm
  1)])))) (.jump 0 [(.var 19), (.var 8), (.var 7), (.var 16), (.var 6), (.var 5)])))] (.group
  [(.let2 (.cmp .ult .w64) (.var 2) (.var 10) (.jnz (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 4)
  (.let2 (.add .w64) (.var 54) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 2147483648)
  (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 8) (.imm 1)
  (.let2 .and (.var 3) (.imm 2147483647) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 99) (.var 0)
  (.load 1 (.var 0) (.let2 (.mul .w64) (.var 12) (.imm 4) (.let2 (.add .w64) (.var 64) (.var 0)
  (.store 4 (.var 9) (.var 0) (.let2 (.add .w64) (.var 14) (.imm 1) (.let1 (.trunc .w8) (.imm 0)
  (.let1 (.sext .w8 .w32) (.var 4) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sgt .w32) (.var
  1) (.var 0) (.jnz (.var 0) (.jump 0 [(.var 24), (.var 23), (.var 22), (.var 21), (.var 11), (.var
  4), (.var 18)]) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 8) (.let1 (.sext .w8
  .w32) (.var 1) (.let2 (.cmp .slt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var
  125) (.imm 528) (.store 8 (.imm 1) (.var 0) (.let1 .id (.var 64) (.let2 (.add .w64) (.var 127)
  (.imm 536) (.store 8 (.var 1) (.var 0) (.let1 .id (.var 17) (.let2 (.add .w64) (.var 129) (.imm
  544) (.store 8 (.var 1) (.var 0) (.jump 1 [(.var 33), (.var 32), (.var 31), (.var 30), (.var 20),
  (.var 13), (.var 27), (.imm 1), (.imm 0), (.imm 0), (.imm 0), (.imm 0), (.imm 0)]))))))))) (.let2
  (.add .w64) (.var 25) (.imm 1) (.let2 (.lshr .w32) (.var 15) (.imm 1) (.let1 .id (.var 0) (.let1
  .id (.var 17) (.let2 (.add .w64) (.var 116) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var
  0) (.var 1) (.let2 .xor (.var 20) (.imm 1) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 120)
  (.var 0) (.let1 (.neg .w32) (.imm 1) (.let1 (.trunc .w8) (.var 0) (.store 1 (.var 0) (.var 2)
  (.let2 (.sub .w64) (.var 38) (.imm 1) (.group [(.let2 (.mul .w64) (.var 9) (.imm 4) (.let2 (.add
  .w64) (.var 117) (.var 0) (.store 4 (.var 55) (.var 0) (.group [(.let2 (.mul .w64) (.var 12)
  (.imm 4) (.let2 (.add .w64) (.var 114) (.var 0) (.let1 (.trunc .w32) (.var 45) (.store 4 (.var 0)
  (.var 1) (.let2 (.mul .w64) (.var 46) (.imm 4) (.let2 (.add .w64) (.var 119) (.var 0) (.store 4
  (.var 34) (.var 0) (.let2 (.add .w64) (.var 48) (.imm 1) (.jump 2 [(.var 0), (.var 9), (.var 6),
  (.var 20), (.var 36), (.var 29), (.var 43)])))))))))] (.let2 (.cmp .eq .w32) (.var 55) (.imm 0)
  (.jnz (.var 0) (.let2 (.mul .w64) (.var 12) (.imm 4) (.let2 (.add .w64) (.var 118) (.var 0)
  (.store 4 (.imm 4294967295) (.var 0) (.let1 (.trunc .w32) (.var 14) (.call 65 [(.var 143), (.var
  0), (.imm 0)] (.let2 (.add .w64) (.var 44) (.imm 1) (.jump 0 [(.var 0)]))))))) (.let2 .or (.imm
  2147483648) (.var 78) (.group [(.let2 (.mul .w64) (.var 14) (.imm 4) (.let2 (.add .w64) (.var
  120) (.var 0) (.store 4 (.var 2) (.var 0) (.jump 1 [(.var 45)]))))] (.jnz (.var 99) (.let2 (.lshr
  .w32) (.var 79) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 121) (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [(.var 0)])] (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let2 .and (.var 1) (.imm 2147483648) (.let2 (.cmp .ne
  .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.var 3)]) (.jump 0 [(.var 8)])))) (.jump 0
  [(.var 6)]))))))))) (.jump 0 [(.var 0)]))))))))))] (.let2 .and (.var 26) (.imm 1) (.let2 (.cmp
  .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 108) (.var 11) (.let1 (.neg
  .w32) (.imm 1) (.let1 (.trunc .w8) (.var 0) (.store 1 (.var 0) (.var 2) (.jump 0 []))))) (.let2
  (.add .w64) (.var 108) (.var 11) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.jump
  0 []))))))))))))))))))))))))))))))))))))))))) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 97)
  (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1
  (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sgt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 15) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 67) (.var
  0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 19) (.imm 2) (.let2 (.mul .w64) (.var 19) (.imm 4)
  (.let2 (.add .w64) (.var 71) (.var 0) (.store 4 (.var 16) (.var 0) (.let2 (.add .w64) (.var 21)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 74) (.var 0) (.store 4
  (.var 6) (.var 0) (.let2 (.add .w64) (.var 24) (.imm 2) (.jump 0 [(.var 30), (.var 29), (.var
  28), (.var 27), (.var 6), (.var 0), (.var 24)])))))))))))))) (.let2 (.add .w64) (.var 15) (.imm
  1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 67) (.var 0) (.load 4 (.var 0)
  (.let2 (.add .w64) (.var 19) (.imm 2) (.let2 (.add .w64) (.var 21) (.imm 1) (.let1 .id (.var 2)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 105) (.var 0) (.load 4 (.var 0)
  (.let2 .and (.var 0) (.imm 524288) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.jump
  0 [(.var 31), (.var 30), (.var 29), (.var 6), (.var 7), (.var 26), (.var 25)]) (.let1 .id (.var
  8) (.let2 (.add .w64) (.var 0) (.imm 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 112) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 116) (.var 0) (.load 4 (.var 0) (.let2 .xor (.var 4)
  (.var 0) (.let2 .xor (.var 0) (.var 76) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 127) (.var
  0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext
  .w8 .w32) (.var 1) (.let2 (.cmp .sgt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.mul .w64)
  (.var 44) (.imm 4) (.let2 (.add .w64) (.var 96) (.var 0) (.store 4 (.var 9) (.var 0) (.let2 (.add
  .w64) (.var 46) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 99) (.var
  0) (.store 4 (.var 31) (.var 0) (.let2 (.add .w64) (.var 49) (.imm 2) (.jump 0 [(.var 55), (.var
  54), (.var 53), (.var 30), (.var 31), (.var 0), (.var 49)]))))))))) (.let1 .id (.var 26) (.let2
  (.add .w64) (.var 0) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 130)
  (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 .id (.var 32) (.let2 (.add .w64) (.var 0)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 136) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 0) (.group [(.group [(.jnz (.var 0) (.let2 (.add .w64) (.var 42) (.imm
  1) (.let1 .id (.var 45) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 149) (.var 0) (.let1 (.trunc .w32) (.var 7) (.store 4 (.var 0) (.var 1)
  (.let2 (.cmp .ult .w64) (.var 67) (.var 134) (.jnz (.var 0) (.let2 (.mul .w64) (.var 41) (.imm 4)
  (.let2 (.add .w64) (.var 153) (.var 0) (.store 4 (.var 34) (.var 0) (.let2 (.add .w64) (.var 43)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 156) (.var 0) (.store 4
  (.var 13) (.var 0) (.let2 (.add .w64) (.var 46) (.var 14) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 159) (.var 0) (.store 4 (.var 117) (.var 0) (.let2 (.mul .w64) (.var 76)
  (.imm 4) (.let2 (.add .w64) (.var 147) (.var 0) (.store 4 (.var 18) (.var 0) (.let2 (.add .w64)
  (.var 78) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 150) (.var 0)
  (.store 4 (.var 45) (.var 0) (.let2 (.add .w64) (.var 81) (.imm 2) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 153) (.var 0) (.store 4 (.var 67) (.var 0) (.let2 (.add .w64)
  (.var 84) (.imm 3) (.jump 2 [(.var 91), (.var 90), (.var 89), (.var 23), (.var 67), (.var 86),
  (.var 0)])))))))))))))))))))))))) (.jump 3 [(.var 74), (.var 73), (.var 72), (.var 6), (.var 50),
  (.var 69), (.var 68), (.var 76), (.imm 1), (.var 8), (.var 32), (.var 51), (.var 9)]))))))))))
  (.let2 (.mul .w64) (.var 62) (.imm 4) (.let2 (.add .w64) (.var 114) (.var 0) (.store 4 (.var 59)
  (.var 0) (.let2 (.add .w64) (.var 64) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 117) (.var 0) (.store 4 (.var 49) (.var 0) (.let2 (.add .w64) (.var 67) (.imm 2)
  (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 29) (.let1 (.sext .w8 .w32) (.var 1)
  (.let2 (.cmp .slt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 174) (.imm 528)
  (.store 8 (.imm 2) (.var 0) (.let1 .id (.var 55) (.let2 (.add .w64) (.var 176) (.imm 176) (.store
  8 (.var 1) (.var 0) (.jump 3 [(.var 80), (.var 79), (.var 78), (.var 55), (.var 56), (.var 7),
  (.var 74), (.imm 1), (.imm 0), (.imm 0), (.imm 0), (.imm 0), (.imm 0)])))))) (.let2 (.add .w64)
  (.var 52) (.imm 1) (.group [(.let2 (.lshr .w32) (.var 37) (.imm 1) (.let1 .id (.var 0) (.let1 .id
  (.var 39) (.let2 (.add .w64) (.var 166) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0)
  (.var 1) (.let2 .xor (.var 42) (.imm 1) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 170) (.var
  0) (.let1 (.neg .w32) (.imm 1) (.let1 (.trunc .w8) (.var 0) (.store 1 (.var 0) (.var 2) (.let2
  (.sub .w64) (.var 88) (.imm 1) (.group [(.let2 (.mul .w64) (.var 9) (.imm 4) (.let2 (.add .w64)
  (.var 167) (.var 0) (.store 4 (.var 13) (.var 0) (.group [(.let2 (.mul .w64) (.var 12) (.imm 4)
  (.let2 (.add .w64) (.var 164) (.var 0) (.let1 (.trunc .w32) (.var 95) (.store 4 (.var 0) (.var 1)
  (.let2 (.mul .w64) (.var 96) (.imm 4) (.let2 (.add .w64) (.var 169) (.var 0) (.store 4 (.var 56)
  (.var 0) (.let2 (.add .w64) (.var 98) (.imm 1) (.jump 5 [(.var 0), (.var 9), (.var 6), (.var 21),
  (.var 75), (.var 26), (.var 93)])))))))))] (.let2 (.cmp .eq .w32) (.var 13) (.imm 0) (.jnz (.var
  0) (.let2 (.mul .w64) (.var 12) (.imm 4) (.let2 (.add .w64) (.var 168) (.var 0) (.store 4 (.imm
  4294967295) (.var 0) (.let1 (.trunc .w32) (.var 14) (.call 65 [(.var 193), (.var 0), (.imm 0)]
  (.let2 (.add .w64) (.var 94) (.imm 1) (.jump 0 [(.var 0)]))))))) (.let2 (.mul .w64) (.var 12)
  (.imm 4) (.let2 (.add .w64) (.var 168) (.var 0) (.store 4 (.var 72) (.var 0) (.jump 0 [(.var
  93)]))))))))))] (.let2 .and (.var 48) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 158) (.var 11) (.let1 (.neg .w32) (.imm 1) (.let1 (.trunc .w8)
  (.var 0) (.store 1 (.var 0) (.var 2) (.jump 0 []))))) (.let2 (.add .w64) (.var 158) (.var 11)
  (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.jump 0 [])))))))))))))))))))))] (.let2
  (.cmp .ult .w32) (.var 91) (.var 136) (.jnz (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0)
  (.var 26) (.jnz (.var 0) (.let2 (.add .w64) (.var 49) (.var 1) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 162) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.add .w64) (.var 6)
  (.imm 1) (.jump 1 [(.var 1), (.var 0)]))] (.let2 (.cmp .ne .w32) (.var 0) (.var 44) (.jnz (.var
  0) (.let2 (.lshr .w32) (.var 1) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 166) (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [(.var 0)])] (.let2
  (.cmp .ugt .w32) (.var 0) (.var 12) (.jnz (.var 0) (.jump 0 [(.var 1)]) (.jump 0 [(.var
  13)]))))))))) (.jump 0 [(.var 7)])))))))) (.jump 1 [(.var 2)])))] (.jump 0 [(.imm 0), (.imm 0)]))
  (.jump 0 [(.var 92)])))))))))))))))))))] (.jnz (.var 0) (.jump 0 [(.var 2), (.var 1), (.var 0)])
  (.group [(.jump 1 [(.var 2), (.var 1), (.var 0)])] (.group [(.let2 (.cmp .ult .w64) (.var 0)
  (.var 4) (.jnz (.var 0) (.let2 (.add .w64) (.var 33) (.var 1) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 146) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add
  .w64) (.var 155) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32)
  (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sge .w32) (.var 1) (.var 0) (.jnz (.var
  0) (.jump 1 [(.var 12), (.var 7), (.imm 1)]) (.let2 (.add .w64) (.var 12) (.imm 1) (.jump 0
  [(.var 0)])))))))))))))) (.jump 1 [(.var 1), (.var 3), (.var 2)])))] (.jump 0 [(.imm 2)])))))]
  (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 7) (.jnz (.var 0) (.let2 (.add .w64) (.var 30)
  (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 143) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 152) (.var 0) (.load 1 (.var 0) (.let1
  (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2
  (.cmp .sge .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 1 [(.var 12), (.var 7), (.imm 1)])
  (.let2 (.add .w64) (.var 12) (.imm 1) (.jump 0 [(.var 0)])))))))))))))) (.jump 1 [(.var 1), (.imm
  0), (.imm 0)])))] (.jump 0 [(.var
  0)]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.jump 1 [(.var 7), (.var 6),
  (.var 5), (.var 4), (.var 3), (.var 2), (.var 1), (.var 9), (.imm 0), (.imm 0), (.imm 0), (.imm
  0), (.imm 0)])))] (.jump 0 [(.var 10), (.var 9), (.var 8), (.var 7), (.var 5), (.var 4), (.var
  2)]))) (.jump 1 [(.var 10), (.var 9), (.var 8), (.var 7), (.var 6), (.var 5), (.var 4), (.var 3),
  (.var 2), (.var 1), (.var 0)]))] (.jump 0 [(.var 35), (.var 32), (.var 31), (.var 6), (.var 16),
  (.var 16), (.var 16), (.var 0), (.imm 0), (.imm 0), (.imm 1)]))))))))))))))))))))))))))))))))))
  (.let2 (.add .w64) (.var 56) (.imm 168) (.store 8 (.var 5) (.var 0) (.let2 (.add .w64) (.var 57)
  (.imm 152) (.store 8 (.var 9) (.var 0) (.let2 (.add .w64) (.var 58) (.imm 144) (.store 8 (.var 9)
  (.var 0) (.let2 (.add .w64) (.var 59) (.imm 792) (.store 8 (.var 7) (.var 0) (.let2 (.add .w64)
  (.var 60) (.imm 512) (.store 8 (.var 7) (.var 0) (.let2 (.add .w64) (.var 61) (.imm 600) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 0) (.var 8) (.let2 (.add .w64) (.var 64) (.imm 600) (.store 8
  (.var 1) (.var 0) (.group [(.ret [(.imm 0)])] (.let2 (.add .w64) (.var 65) (.imm 160) (.load 8
  (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.cmp .ugt .w64) (.var
  14) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 69) (.imm 520) (.load 8 (.var 0) (.let2
  (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 72) (.imm 144) (.store
  8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 73) (.imm 152) (.store 8 (.imm 0) (.var 0) (.let2
  (.add .w64) (.var 74) (.imm 512) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 75) (.imm
  176) (.store 8 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 76) (.imm 528) (.store 8 (.imm
  0) (.var 0) (.jump 0 []))))))))))) (.jump 0 []))))) (.jump 0 []))) (.jump 0
  [])))))))))))))))))))))))] (.jump 0 [(.var 46), (.var 44), (.var 31), (.var 4), (.var 2), (.var
  0), (.imm 0)])))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem ok_123 : UTblOkAt kissatModule kissatSigs 0 123 (.leaf uf_123) :=
  utbl_leaf_of_src (localIdx := 5) mem_of_PropSearch rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_flush_trail` (id 124, `Src.PropSearch[6]`). -/
@[expose] def uf_124 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.ret [(.imm 20)]) (.group [(.let2 (.add .w64) (.var 3) (.imm 760) (.load 8
  (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.group
  [(.let2 (.add .w64) (.var 6) (.imm 144) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 7)
  (.imm 152) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 8) (.imm 512) (.store 8 (.imm 0)
  (.var 0) (.let2 (.add .w64) (.var 9) (.imm 176) (.store 8 (.imm 4294967295) (.var 0) (.let2 (.add
  .w64) (.var 10) (.imm 528) (.store 8 (.imm 0) (.var 0) (.ret [(.imm 1)])))))))))))] (.let2 (.add
  .w64) (.var 6) (.imm 152) (.load 8 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 144) (.load 8 (.var
  0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0) (.call 123 [(.var 11)] (.let2 (.cmp
  .eq .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.let2 (.add .w64) (.var 13) (.imm 1024) (.store 8
  (.imm 1) (.var 0) (.ret [(.imm 20)]))) (.let2 (.cmp .ne .w64) (.var 1) (.imm 0) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 14) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.jump 0 [])))))))))) (.jump 0
  []))))))))))))] (.let2 (.add .w64) (.var 3) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .ne .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.call 70 [(.var 6), (.imm 0)] (.jump 0 [])) (.jump 0
  []))))))))))

theorem ok_124 : UTblOkAt kissatModule kissatSigs 0 124 (.leaf uf_124) :=
  utbl_leaf_of_src (localIdx := 6) mem_of_PropSearch rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_activate_literal` (id 126, `Src.Parse[0]`). -/
@[expose] def uf_126 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 776) (.load 8 (.var 0) (.let1 .id (.var 2) (.let2 (.cmp .uge
  .w64) (.var 0) (.var 1) (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 5) (.imm 800) (.load 8
  (.var 0) (.let1 .id (.var 6) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2)
  (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0)
  (.jnz (.var 0) (.ret []) (.let2 .or (.imm 1) (.imm 8) (.let2 .or (.var 0) (.imm 16) (.let2 .or
  (.var 0) (.imm 1024) (.let1 .id (.var 15) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 11) (.var 0) (.let1 .id (.var 18) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 14) (.var 0) (.load 4 (.var 0) (.let2 .or (.var 0) (.var 7) (.store 4 (.var 0) (.var 5)
  (.let2 (.shl .w32) (.var 23) (.imm 1) (.call 39 [(.var 25), (.var 0)] (.let2 (.add .w64) (.var
  25) (.imm 792) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var
  28) (.imm 792) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 29) (.imm 432) (.load 8 (.var
  0) (.let2 (.mul .w64) (.imm 31) (.imm 4) (.let2 (.add .w64) (.var 1) (.var 0) (.load 4 (.var 0)
  (.group [(.let2 (.mul .w64) (.imm 31) (.imm 4) (.let2 (.add .w64) (.var 5) (.var 0) (.store 4
  (.var 2) (.var 0) (.let2 (.add .w64) (.var 37) (.imm 368) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 39) (.imm 376) (.load 8 (.var 0) (.let2 (.add .w64) (.var 41) (.imm 384) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 43) (.imm 616) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0) (.let1
  .id (.var 45) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.store 4
  (.var 3) (.var 0) (.let1 .id (.var 48) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 10) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let1 .id (.var 51) (.let2 (.add .w64)
  (.var 53) (.imm 616) (.store 8 (.var 1) (.var 0) (.group [(.let2 (.add .w64) (.var 54) (.imm 640)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 57) (.imm 640)
  (.store 8 (.var 1) (.var 0) (.let1 .id (.var 57) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 17) (.var 0) (.let2 (.add .w64) (.var 61) (.imm 640) (.load 8 (.var 0) (.let1
  (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 3) (.let1 .id (.var 63) (.let2 (.add .w64) (.var
  65) (.imm 624) (.store 8 (.var 1) (.var 0) (.let1 .id (.var 65) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 25) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64)
  (.var 71) (.imm 632) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 72) (.imm 216) (.load 8
  (.var 0) (.let1 .id (.var 39) (.let1 .id (.var 74) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2
  (.add .w64) (.var 3) (.var 0) (.call 7 [(.var 3)] (.call 4 [(.imm 4607182418800017408), (.var 0)]
  (.store 8 (.var 0) (.var 2) (.group [(.ret [])] (.let2 (.add .w64) (.var 80) (.imm 552) (.load 8
  (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 63 [(.var 83), (.var 82)]
  (.jump 0 [])) (.jump 0 [])))))))))))))))))))))))))))))))))))))] (.let1 .id (.var 8) (.let2 (.cmp
  .uge .w64) (.var 0) (.var 52) (.jnz (.var 0) (.let1 .id (.var 55) (.let2 (.add .w64) (.var 57)
  (.imm 608) (.store 8 (.var 1) (.var 0) (.jump 0 [])))) (.let1 .id (.var 10) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0) (.store 4 (.var 58) (.var 0) (.jump 0
  []))))))))))))))))))))))))))))))))] (.let2 (.cmp .ult .w32) (.var 0) (.imm 4294967295) (.jnz
  (.var 0) (.let2 (.add .w32) (.var 1) (.imm 1) (.jump 0 [(.var 0)])) (.jump 0 [(.var
  1)]))))))))))))))))))))))))))))))))))))))))))

theorem ok_126 : UTblOkAt kissatModule kissatSigs 0 126 (.leaf uf_126) :=
  utbl_leaf_of_src (localIdx := 0) mem_of_Parse rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_parse_clause` (id 127, `Src.Parse[1]`). -/
@[expose] def uf_127 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 136) (.load 8 (.var 0) (.let2 (.add .w64) (.var 3) (.imm 72)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 5) (.imm 64) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 7) (.imm 840) (.load 8 (.var 0) (.let2 (.add .w64) (.var 9) (.imm 904) (.load 8 (.var 0)
  (.load 8 (.var 11) (.let2 (.cmp .ugt .w64) (.var 1) (.var 0) (.group [(.group [(.let2 (.cmp .ult
  .w32) (.var 0) (.var 3) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 17) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1)
  (.group [(.let2 (.add .w32) (.var 6) (.imm 1) (.jump 1 [(.var 0)]))] (.let1 .id (.var 0) (.load 8
  (.var 24) (.let2 (.cmp .ult .w64) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.var 3) (.let2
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
  (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.call 126 [(.var 28), (.var 0)] (.let2
  (.add .w32) (.var 6) (.imm 1) (.jump 0 [(.var 0)])))))))) (.let2 (.cmp .eq .w32) (.var 4) (.imm
  0) (.jnz (.var 0) (.ret [(.imm 2)]) (.let2 (.cmp .eq .w32) (.var 5) (.imm 1) (.jnz (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  24) (.var 0) (.load 4 (.var 0) (.call 66 [(.var 29), (.var 0), (.imm 4294967295), (.imm 0)] (.ret
  [(.imm 1)])))))) (.call 72 [(.var 25), (.var 6), (.imm 0), (.imm 0)] (.let2 (.cmp .eq .w64) (.var
  0) (.imm 4294967295) (.jnz (.var 0) (.ret [(.imm 3)]) (.ret [(.imm 1)]))))))))))] (.jump 0 [(.imm
  0)]))))] (.jump 0 [(.imm 0), (.imm 0)]))))))] (.jump 0 [(.imm 0)]))] (.group [(.jnz (.imm 1)
  (.call 22 [(.var 14), (.var 15)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 1
  [(.var 3), (.var 2), (.imm 1)]) (.let2 (.cmp .eq .w64) (.var 1) (.imm 1) (.jnz (.var 0) (.jump 1
  [(.var 4), (.var 3), (.imm 0)]) (.let2 (.add .w64) (.var 18) (.imm 24) (.load 8 (.var 0) (.let1
  (.trunc .w32) (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.let1 .id (.var 0) (.load 8 (.var
  23) (.let2 (.cmp .uge .w64) (.var 1) (.var 0) (.jnz (.var 0) (.jump 1 [(.var 11), (.var 10),
  (.imm 1)]) (.group [(.let2 .and (.var 1) (.imm 1) (.let2 (.add .w32) (.var 0) (.imm 1) (.let1
  (.trunc .w8) (.var 0) (.let1 .id (.var 3) (.let2 (.add .w64) (.var 27) (.var 0) (.load 1 (.var 0)
  (.group [(.jump 2 [(.var 2), (.var 1)])] (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 1) (.let1
  .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.var 24) (.load
  8 (.var 39) (.let2 (.cmp .uge .w64) (.var 1) (.var 0) (.jnz (.var 0) (.jump 3 [(.var 27), (.var
  26), (.imm 1)]) (.let1 .id (.var 13) (.let2 (.add .w64) (.var 37) (.var 0) (.store 1 (.var 12)
  (.var 0) (.let1 .id (.var 29) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 42)
  (.var 0) (.store 4 (.var 19) (.var 0) (.let2 (.add .w32) (.var 32) (.imm 1) (.jump 0 [(.var 0),
  (.var 32), (.var 21)]))))))))))))) (.group [(.jump 1 [(.var 25), (.var 0), (.var 13)])] (.let1
  .id (.var 4) (.let1 .id (.var 8) (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0
  [(.imm 1)]) (.jump 0 [(.var 26)]))))))))))))))))))] (.jnz (.var 12) (.let1 .id (.var 3) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0) (.load 4 (.var 0) (.group
  [(.let2 (.shl .w32) (.var 0) (.imm 1) (.let2 .and (.var 11) (.imm 1) (.let2 .or (.var 1) (.var 0)
  (.jump 1 [(.var 4), (.var 0), (.var 3)]))))] (.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 30) (.imm 912) (.load 8 (.var 0) (.load 8 (.var 32)
  (.let2 (.cmp .uge .w64) (.var 1) (.var 0) (.jnz (.var 0) (.jump 3 [(.var 20), (.var 19), (.imm
  1)]) (.let1 (.trunc .w32) (.var 2) (.let1 .id (.var 13) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 28) (.var 0) (.store 4 (.var 3) (.var 0) (.let2 (.add .w64) (.var 6)
  (.imm 1) (.let2 (.add .w64) (.var 39) (.imm 912) (.store 8 (.var 1) (.var 0) (.group [(.jump 1
  [(.imm 0), (.var 5)])] (.let2 (.add .w64) (.var 40) (.imm 776) (.load 8 (.var 0) (.let2 (.cmp
  .ule .w64) (.var 0) (.var 10) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64)
  (.var 12) (.var 0) (.let2 (.add .w64) (.var 38) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.store 1
  (.var 0) (.var 1) (.let2 (.add .w64) (.var 2) (.imm 1) (.let2 (.add .w64) (.var 41) (.var 0)
  (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 50) (.imm 104)
  (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 8) (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0) (.store 4 (.imm 0) (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 12) (.var 0) (.let2 (.add .w64) (.var
  0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 8) (.var 0) (.store 4
  (.imm 0) (.var 0) (.let2 (.add .w64) (.var 16) (.imm 1) (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.shl .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 13)
  (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 21) (.imm 1) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0) (.store 4 (.imm 0) (.var 0)
  (.let2 (.add .w64) (.var 40) (.imm 1) (.let2 (.add .w64) (.var 73) (.imm 776) (.store 8 (.var 1)
  (.var 0) (.jump 0 []))))))))))))))))))))))))))))))))))))))) (.jump 0 []))))))))))))))))))) (.jump
  0 [(.imm 0), (.var 1)])))))))) (.jump 0 [(.imm 0), (.var 4), (.var 3)])))))))))))))))) (.jump 1
  [(.var 1), (.var 0), (.imm 0)]))] (.jump 0 [(.imm 0), (.imm 0)])))))))))))))))

theorem ok_127 : UTblOkAt kissatModule kissatSigs 0 127 (.leaf uf_127) :=
  utbl_leaf_of_src (localIdx := 1) mem_of_Parse rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_tumble_finish` (id 128, `Src.Parse[2]`). -/
@[expose] def uf_128 : UFlat :=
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
  536870912) (.let1 (.trunc .w32) (.var 6) (.let2 .or (.var 1) (.var 0) (.store 4 (.var 0) (.var 3)
  (.let2 (.add .w64) (.var 8) (.imm 1) (.let2 (.add .w64) (.var 18) (.imm 912) (.store 8 (.var 1)
  (.var 0) (.ret [])))))))))))))] (.jump 0 [(.imm 0)]))))))))))))

theorem ok_128 : UTblOkAt kissatModule kissatSigs 0 128 (.leaf uf_128) :=
  utbl_leaf_of_src (localIdx := 2) mem_of_Parse rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_parse_dimacs_body_impl` (id 129, `Src.Parse[3]`). -/
@[expose] def uf_129 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 432) (.load 8 (.var 0) (.let2 (.mul .w64) (.imm 31) (.imm 4)
  (.let2 (.add .w64) (.var 1) (.var 0) (.store 4 (.imm 0) (.var 0) (.group [(.group [(.let2 (.add
  .w64) (.var 9) (.imm 8) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var
  0) (.group [(.let2 (.add .w64) (.var 6) (.imm 1) (.jump 1 [(.var 3), (.var 2), (.var 1), (.var
  0)]))] (.jnz (.var 6) (.call 24 [(.var 11), (.var 12)] (.jnz (.var 0) (.jump 0 [(.var 7), (.var
  6), (.var 5)]) (.ret [(.imm 0)]))) (.jnz (.var 5) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 12)
  (.imm 144) (.load 8 (.var 0) (.call 127 [(.var 14), (.var 13)] (.let2 (.cmp .eq .w64) (.var 0)
  (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.group [(.jump 1 [(.var 2), (.var 1), (.var 0)])]
  (.let2 (.cmp .eq .w64) (.var 1) (.imm 2) (.jnz (.var 0) (.jump 0 [(.imm 1), (.var 10), (.var 9)])
  (.group [(.jump 1 [(.var 2), (.var 1), (.var 0)])] (.let2 (.cmp .eq .w64) (.var 2) (.imm 3) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 18) (.imm 760) (.store 8 (.imm 1) (.var 0) (.jump 0 [(.var 13),
  (.imm 1), (.var 11)]))) (.group [(.group [(.jump 2 [(.var 1), (.var 0), (.var 2)])] (.jnz (.var
  0) (.let2 (.add .w64) (.var 19) (.imm 152) (.load 8 (.var 0) (.let2 (.add .w64) (.var 21) (.imm
  144) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 24) (.imm 168) (.load 8 (.var 0) (.call 123 [(.var 26)] (.let2 (.add .w64) (.var 27)
  (.imm 168) (.store 8 (.var 2) (.var 0) (.group [(.jump 1 [(.var 1), (.var 0)])] (.let2 (.cmp .eq
  .w64) (.var 1) (.imm 1) (.jnz (.var 0) (.jump 0 [(.imm 1), (.var 22)]) (.group [(.jump 1 [(.var
  24), (.var 0)])] (.let2 (.cmp .eq .w64) (.var 2) (.imm 2) (.jnz (.var 0) (.jump 0 [(.imm 1)])
  (.jump 0 [(.var 23)])))))))))))) (.jump 0 [(.var 18), (.var 17)]))))))) (.jump 0 [(.var 13),
  (.var 12)])))] (.let2 (.add .w64) (.var 18) (.imm 144) (.load 8 (.var 0) (.let2 (.cmp .eq .w64)
  (.var 0) (.var 6) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.var 13)]))))))))))))))))))))
  (.jnz (.var 5) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 12) (.imm 16) (.load 8 (.var 0) (.call
  18 [(.var 0), (.var 13)] (.let2 (.add .w64) (.var 15) (.imm 16) (.store 8 (.var 1) (.var 0)
  (.let2 (.add .w64) (.var 16) (.imm 16) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.var
  17) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 128 [(.var 19)] (.jnz (.var 13) (.ret [(.imm 20)])
  (.call 49 [(.var 19)] (.ret [(.imm 1)]))))))))))))))))))] (.jump 0 [(.imm 0), (.imm 0), (.imm 0),
  (.imm 0)]))] (.let2 (.add .w64) (.var 5) (.imm 904) (.load 8 (.var 0) (.load 8 (.var 7) (.let2
  (.cmp .ugt .w64) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 9) (.imm 840) (.load 8
  (.var 0) (.load 8 (.var 11) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 1) (.jnz (.var 0)
  (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 4) (.var 0) (.store 4 (.imm
  4294967295) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0)]))))) (.let2 (.add
  .w64) (.var 14) (.imm 912) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 15) (.imm 776)
  (.store 8 (.imm 0) (.var 0) (.jump 1 [])))))))] (.jump 0 [(.imm 0)]))))) (.jump 0 []))))))))))))

theorem ok_129 : UTblOkAt kissatModule kissatSigs 0 129 (.leaf uf_129) :=
  utbl_leaf_of_src (localIdx := 3) mem_of_Parse rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_parse_dimacs_body` (id 130, `Src.Parse[4]`). -/
@[expose] def uf_130 : UFlat :=
  (.call 129 [(.var 1), (.var 0)] (.ret [(.var 0)]))

theorem ok_130 : UTblOkAt kissatModule kissatSigs 0 130 (.leaf uf_130) :=
  utbl_leaf_of_src (localIdx := 4) mem_of_Parse rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_collect_lit_rank` (id 131, `Src.Collect[0]`). -/
@[expose] def uf_131 : UFlat :=
  (.let1 .id (.var 0) (.let2 (.add .w64) (.var 3) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8)
  (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq .w32)
  (.var 1) (.var 0) (.jnz (.var 0) (.ret [(.imm 8589934592)]) (.let1 (.trunc .w8) (.imm 0) (.let1
  (.sext .w8 .w32) (.var 5) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sgt .w32) (.var 1) (.var
  0) (.jnz (.var 0) (.let2 (.lshr .w32) (.var 11) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.load 4 (.var 0) (.let1 (.not .w32)
  (.var 0) (.let1 .id (.var 0) (.let2 .or (.imm 4294967296) (.var 0) (.ret [(.var 0)])))))))))
  (.let2 (.lshr .w32) (.var 11) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 15) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.ret [(.var
  0)]))))))))))))))))))))

theorem ok_131 : UTblOkAt kissatModule kissatSigs 0 131 (.leaf uf_131) :=
  utbl_leaf_of_src (localIdx := 0) mem_of_Collect rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_watch_large_clauses` (id 135, `Src.Collect[4]`). -/
@[expose] def uf_135 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 112) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 64)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 4) (.imm 80) (.load 8 (.var 0) (.group [(.ret [])]
  (.group [(.let2 (.add .w64) (.var 7) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2)
  (.var 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0)
  (.load 4 (.var 0) (.let2 (.add .w64) (.var 6) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 13) (.var 0) (.load 4 (.var 0) (.let1 (.trunc .w32) (.var 10) (.call 42
  [(.var 18), (.var 0)] (.let1 .id (.var 0) (.group [(.let2 (.cmp .ule .w64) (.var 0) (.var 13)
  (.jnz (.var 0) (.jump 2 [(.var 14)]) (.jump 1 [(.var 1)])))] (.let2 .and (.var 7) (.imm 524288)
  (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.cmp .uge .w32) (.var 5) (.imm 3)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 16) (.imm 3) (.let1 .id (.var 7) (.let2 (.add .w64) (.var
  1) (.var 0) (.let2 (.add .w64) (.var 26) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .ule .w64)
  (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 22) (.imm 3) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 29) (.var 0) (.load 4 (.var 0) (.call 131 [(.var 29), (.var
  27), (.var 0)] (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 20) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 31) (.imm 3) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 40) (.var 0) (.load 4 (.var 0) (.call 131 [(.var
  40), (.var 38), (.var 0)] (.group [(.let2 (.add .w32) (.var 10) (.imm 1) (.jump 1 [(.var 2),
  (.var 1), (.var 0)]))] (.let2 (.cmp .ugt .w64) (.var 0) (.var 9) (.jnz (.var 0) (.jump 0 [(.var
  9), (.var 1)]) (.jump 0 [(.var 11), (.var 10)]))))))))))) (.group [(.let2 (.add .w64) (.var 31)
  (.imm 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 38) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 39) (.var 0) (.load 1 (.var 0) (.let1
  (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2
  (.cmp .sge .w32) (.var 1) (.var 0) (.group [(.group [(.let2 (.add .w64) (.var 44) (.imm 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 51) (.var 0) (.store 4 (.imm 2) (.var 0)
  (.let2 (.add .w64) (.var 47) (.imm 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 54) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 51) (.imm 4) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 58) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.add
  .w64) (.var 62) (.imm 760) (.store 8 (.imm 1) (.var 0) (.ret [])))] (.let2 .and (.var 0) (.imm
  2147483647) (.let1 (.trunc .w32) (.var 56) (.call 48 [(.var 64), (.var 6), (.var 1), (.var 0),
  (.imm 2)] (.jnz (.var 0) (.let2 .and (.var 7) (.imm 2147483647) (.let1 (.trunc .w32) (.var 59)
  (.call 48 [(.var 67), (.var 5), (.var 1), (.var 0), (.imm 2)] (.jnz (.var 0) (.jump 5 []) (.jump
  0 []))))) (.jump 0 []))))))))))))))))))] (.let2 (.cmp .ne .w32) (.var 0) (.imm 1) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 45) (.imm 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 52) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 49) (.imm 4) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 56) (.var 0) (.let2 (.add .w64) (.var 52) (.imm 3)
  (.let1 .id (.var 9) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 61) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 6) (.let2 (.add
  .w64) (.var 58) (.imm 3) (.let1 .id (.var 15) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 67) (.var 0) (.store 4 (.var 14) (.var 0) (.jump
  0 []))))))))))))))))))))) (.jump 0 []))))] (.group [(.let2 (.add .w64) (.var 42) (.imm 4) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 49) (.var 0) (.load 4 (.var 0) (.call 131
  [(.var 49), (.var 47), (.var 0)] (.group [(.jump 2 [(.var 2), (.var 1)])] (.group [(.let2 (.cmp
  .ult .w32) (.var 2) (.var 40) (.jnz (.var 0) (.let2 (.add .w64) (.var 51) (.imm 3) (.let1 .id
  (.var 4) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 60) (.var 0) (.load 4 (.var 0) (.group [(.call 131 [(.var 60), (.var 58), (.var 0)]
  (.group [(.let2 (.add .w32) (.var 12) (.imm 1) (.jump 2 [(.var 0), (.var 2), (.var 1)]))] (.let2
  (.cmp .ugt .w64) (.var 0) (.var 8) (.jnz (.var 0) (.jump 0 [(.var 11), (.var 1)]) (.jump 0 [(.var
  10), (.var 9)])))))] (.jnz (.var 15) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 61) (.var 0)
  (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8
  .w32) (.var 1) (.let2 (.cmp .sge .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 2 [(.var 16),
  (.var 16), (.var 14)]) (.jump 0 []))))))))) (.jump 0 []))))))))) (.jump 1 [(.var 3), (.var 2),
  (.var 1)])))] (.jump 0 [(.imm 2), (.imm 1), (.var 0)]))))))))] (.jnz (.var 0) (.let2 (.add .w64)
  (.var 42) (.imm 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 49) (.var 0)
  (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 50) (.var 0) (.load 1 (.var 0)
  (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1)
  (.let2 (.cmp .slt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 []) (.jump 1 [(.var 23), (.imm
  1)]))))))))))))) (.jump 0 [])))))))))))))))] (.let2 (.cmp .ne .w32) (.var 3) (.imm 0) (.jnz (.var
  0) (.let2 (.add .w64) (.var 32) (.imm 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 39) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 36) (.imm 3) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 43) (.var 0) (.let2 (.add .w64) (.var 39) (.imm 3)
  (.let1 .id (.var 12) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 48) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 6) (.let2 (.add
  .w64) (.var 45) (.imm 3) (.let1 .id (.var 18) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 54) (.var 0) (.store 4 (.var 14) (.var 0) (.jump
  0 []))))))))))))))))))))) (.jump 0 []))))))] (.jump 0 [(.imm 0), (.var 0), (.imm 1)])))))))
  (.jump 0 [])))))))) (.jump 0 []))) (.jump 0 []))))))))))))))) (.jump 1 [(.var 3)])))))] (.jump 0
  [(.imm 0)])))))))))

theorem ok_135 : UTblOkAt kissatModule kissatSigs 0 135 (.leaf uf_135) :=
  utbl_leaf_of_src (localIdx := 4) mem_of_Collect rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_flush_large_connected` (id 136, `Src.Collect[5]`). -/
@[expose] def uf_136 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 776) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 4) (.imm 104) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 6) (.imm 120) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var
  5) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 2) (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 7) (.var 0) (.load 4 (.var 0) (.let1 .id
  (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 8) (.var 0) (.let2 (.add
  .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 14) (.var
  0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 16) (.var 0) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64)
  (.var 19) (.imm 1) (.jump 0 [(.var 0)]))))))) (.let2 (.add .w64) (.var 8) (.var 1) (.group
  [(.let2 (.cmp .ult .w64) (.var 1) (.var 2) (.jnz (.var 0) (.let2 (.mul .w64) (.var 2) (.imm 4)
  (.let2 (.add .w64) (.var 21) (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [(.var 1), (.var 0)])]
  (.let2 .and (.var 0) (.imm 2147483648) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0)
  (.let2 (.mul .w64) (.var 6) (.imm 4) (.let2 (.add .w64) (.var 26) (.var 0) (.store 4 (.var 4)
  (.var 0) (.let2 (.add .w64) (.var 8) (.imm 1) (.let2 (.add .w64) (.var 10) (.imm 1) (.jump 0
  [(.var 0), (.var 1)])))))) (.let2 (.add .w64) (.var 7) (.imm 2) (.jump 0 [(.var 0), (.var
  7)]))))))))) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 4) (.jnz (.var 0) (.let2 (.mul .w64)
  (.var 1) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.store 4 (.imm 4294967295) (.var 0)
  (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0)]))))) (.group [(.let2 (.add .w64) (.var
  30) (.imm 464) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 7) (.var 5) (.let2 (.add .w64) (.var 1)
  (.var 0) (.let2 (.add .w64) (.var 34) (.imm 464) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64)
  (.var 26) (.imm 1) (.jump 3 [(.var 0)]))))))))] (.let2 (.cmp .eq .w64) (.var 3) (.var 14) (.jnz
  (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 23) (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.store 4 (.imm 0) (.var 0) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 27) (.var 0) (.let2 (.add .w64) (.var 0)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 33) (.var 0) (.store 4
  (.imm 0) (.var 0) (.jump 0 [])))))))))))) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64)
  (.var 23) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 29) (.var 0) (.let2 (.sub .w64) (.var 9) (.var 20) (.let1 (.trunc .w32)
  (.var 0) (.store 4 (.var 0) (.var 2) (.jump 0 []))))))))))))))] (.jump 0 [(.var 1)]))))] (.jump 0
  [(.var 9), (.var 9)])))))))))))))))))) (.group [(.ret [])] (.group [(.let2 (.add .w64) (.var 10)
  (.imm 464) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 13)
  (.imm 56) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 3) (.let2 (.cmp .uge .w64) (.var 3)
  (.var 0) (.jnz (.var 0) (.call 46 [(.var 17)] (.jump 1 [])) (.jump 1 [])))))))))] (.let2 (.add
  .w64) (.var 10) (.imm 56) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 262144) (.jnz
  (.var 0) (.jump 0 []) (.let2 (.add .w64) (.var 13) (.imm 56) (.load 8 (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 16) (.imm 40) (.load 8 (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 3) (.let2 (.cmp .uge .w64) (.var 3) (.var 0) (.jnz (.var 0) (.jump 0 []) (.jump 1
  [])))))))))))))))))] (.jump 0 [(.imm 0)]))))))))))

theorem ok_136 : UTblOkAt kissatModule kissatSigs 0 136 (.leaf uf_136) :=
  utbl_leaf_of_src (localIdx := 5) mem_of_Collect rfl rfl (by t_kernel_rfl)

end

end LeanQbe.T.Examples.Kissat.NvCdcl
