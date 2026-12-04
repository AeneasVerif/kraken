/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.NvCdcl.Sigs
import LeanQbe.T.FlatLemmas

/-!
# Kissat `UTbl` Leaf Certification Partition 5 (`NvCdcl.UTblLeaf5`)

Certifies 17 pre-compiled `UFlat` leaves via `utbl_leaf_of_src` + `t_kernel_rfl`
(`0` `Kissat.Proof.*` imports, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full

public section

/-- `UFlat` for `kissat_deduce_first_uip_clause` (id 166, `Src.Deduce[6]`). -/
@[expose] def uf_166 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 184) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 1)
  (.imm 192) (.store 8 (.imm 1) (.var 0) (.let2 (.add .w64) (.var 2) (.imm 272) (.store 8 (.imm 0)
  (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1136) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64)
  (.var 4) (.imm 1144) (.store 8 (.imm 0) (.var 0) (.group [(.let2 (.add .w64) (.var 6) (.imm
  1144) (.load 8 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 184) (.load 8 (.var 0) (.group [(.call
  162 [(.var 10)] (.jnz (.var 4) (.let2 (.add .w64) (.var 10) (.imm 192) (.load 8 (.var 0) (.let2
  (.cmp .eq .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.ret [(.imm 20)]) (.ret [(.imm 0)]))))) (.ret
  [(.imm 0)])))] (.jnz (.var 4) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0
  []) (.let2 (.add .w64) (.var 11) (.imm 72) (.load 8 (.var 0) (.let2 (.add .w64) (.var 13) (.imm
  80) (.load 8 (.var 0) (.let2 (.add .w64) (.var 15) (.imm 88) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 17) (.imm 96) (.load 8 (.var 0) (.let2 (.add .w64) (.var 19) (.imm 136) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 21) (.imm 776) (.load 8 (.var 0) (.let2 (.add .w64) (.var 23)
  (.imm 160) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0) (.let2 (.add .w64) (.var 26) (.imm
  144) (.load 8 (.var 0) (.group [(.let2 (.cmp .eq .w32) (.var 1) (.imm 4294967295) (.jnz (.var 0)
  (.call 162 [(.var 33)] (.ret [(.imm 0)])) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0) (.store 4 (.var 5) (.var 0) (.let2 (.add
  .w64) (.var 36) (.imm 272) (.load 8 (.var 0) (.let2 (.add .w64) (.var 38) (.imm 1144) (.store 8
  (.var 1) (.var 0) (.call 162 [(.var 39)] (.ret [(.imm 1)]))))))))))))] (.group [(.let2 (.cmp
  .ugt .w64) (.var 2) (.imm 0) (.jnz (.var 0) (.let2 (.cmp .eq .w64) (.var 2) (.imm 0) (.jnz (.var
  0) (.call 162 [(.var 33)] (.ret [(.imm 0)])) (.let2 (.sub .w64) (.var 3) (.imm 1) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 16) (.var 0) (.load 4 (.var 0) (.let2 (.lshr
  .w32) (.var 0) (.imm 1) (.let1 .id (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.var 16) (.jnz
  (.var 0) (.call 162 [(.var 40)] (.ret [(.imm 0)])) (.group [(.jump 1 [(.var 2), (.var 9), (.var
  0)])] (.let1 .id (.var 2) (.let2 (.add .w64) (.var 28) (.var 0) (.load 1 (.var 0) (.let1 (.trunc
  .w8) (.imm 0) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .ne .w32) (.var 1) (.var 0)
  (.jnz (.var 0) (.let1 .id (.var 9) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  34) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.var 25) (.jnz (.var 0) (.let2
  (.sub .w64) (.var 23) (.imm 1) (.let2 (.add .w64) (.var 53) (.imm 184) (.store 8 (.var 1) (.var
  0) (.let2 (.cmp .eq .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.let2 .xor (.var 18) (.imm 1) (.jump
  2 [(.var 3), (.var 22), (.var 0), (.var 25)])) (.let1 .id (.var 17) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 40) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 59)
  (.imm 1136) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 29) (.imm 1) (.call 161 [(.var
  61), (.var 2), (.var 23)] (.jnz (.var 0) (.let2 (.add .w64) (.var 62) (.imm 184) (.load 8 (.var
  0) (.let2 (.add .w64) (.var 64) (.imm 1144) (.load 8 (.var 0) (.group [(.let2 (.add .w64) (.var
  67) (.imm 1136) (.load 8 (.var 0) (.group [(.jump 2 [(.var 5), (.imm 4294967295), (.var 8)])]
  (.let2 (.cmp .uge .w64) (.var 0) (.imm 3) (.jnz (.var 0) (.let2 (.cmp .ult .w64) (.var 3) (.var
  1) (.jnz (.var 0) (.let2 .and (.var 12) (.imm 2147483648) (.let2 (.cmp .eq .w32) (.var 0) (.imm
  0) (.jnz (.var 0) (.let2 (.add .w64) (.var 73) (.imm 528) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 75) (.imm 176) (.load 8 (.var 0) (.group [(.jump 1 [])] (.let2 (.cmp .eq .w64) (.var 8)
  (.imm 3) (.jnz (.var 0) (.call 164 [(.var 78), (.var 19), (.var 41)] (.jnz (.var 0) (.let2 (.add
  .w64) (.var 79) (.imm 112) (.load 8 (.var 0) (.let1 .id (.var 22) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm
  4194304) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.group [(.group [(.let2 (.add .w64) (.var 87)
  (.imm 272) (.load 8 (.var 0) (.let2 (.add .w64) (.var 89) (.imm 1144) (.store 8 (.var 1) (.var
  0) (.call 162 [(.var 90)] (.ret [(.imm 2)]))))))] (.let2 (.cmp .eq .w64) (.var 26) (.imm 1)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 88) (.imm 1144) (.load 8 (.var 0) (.let2 (.cmp .ult
  .w64) (.var 0) (.var 82) (.jnz (.var 0) (.call 165 [(.var 91), (.imm 0), (.var 16), (.var 14),
  (.imm 1)] (.jump 0 [])) (.jump 0 []))))) (.jump 0 []))))] (.jnz (.var 0) (.group [(.jump 1 [])]
  (.let2 (.add .w64) (.var 87) (.imm 496) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.let2 (.add .w64) (.var 90) (.imm 496) (.load 8 (.var 0) (.let2 (.sub .w64)
  (.var 0) (.imm 1) (.let2 (.add .w64) (.var 93) (.imm 496) (.store 8 (.var 1) (.var 0) (.jump 0
  [])))))) (.jump 0 [])))))) (.group [(.jump 1 [])] (.let2 (.add .w64) (.var 87) (.imm 488) (.load
  8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 90)
  (.imm 488) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 93)
  (.imm 488) (.store 8 (.var 1) (.var 0) (.jump 0 [])))))) (.jump 0 [])))))))))))))))) (.jump 0
  []))) (.call 163 [(.var 78), (.var 19), (.var 41)] (.jnz (.var 0) (.let2 (.add .w64) (.var 79)
  (.imm 528) (.store 8 (.imm 2) (.var 0) (.let1 .id (.var 21) (.let2 (.add .w64) (.var 81) (.imm
  176) (.store 8 (.var 1) (.var 0) (.group [(.let2 (.add .w64) (.var 82) (.imm 272) (.load 8 (.var
  0) (.let2 (.add .w64) (.var 84) (.imm 1144) (.store 8 (.var 1) (.var 0) (.call 162 [(.var 85)]
  (.ret [(.imm 2)]))))))] (.let2 (.cmp .eq .w64) (.var 21) (.imm 1) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 83) (.imm 1144) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 77) (.jnz
  (.var 0) (.call 165 [(.var 86), (.var 27), (.var 11), (.var 9), (.imm 0)] (.jump 0 [])) (.jump 0
  []))))) (.jump 0 []))))))))) (.jump 0 [])))))))))) (.jump 0 [])))) (.jump 0 []))) (.jump 0
  []))))))] (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.sub .w64) (.var 1)
  (.imm 1) (.let2 (.add .w64) (.var 68) (.imm 1144) (.store 8 (.var 1) (.var 0) (.jump 0 [(.var
  1)])))) (.jump 0 [(.var 1)])))))))) (.call 162 [(.var 62)] (.ret [(.imm 0)]))))))))))))))))
  (.jump 0 [(.var 23), (.imm 4294967295), (.var 21)]))))))) (.jump 0 [(.var 18), (.imm
  4294967295), (.var 16)])))))))))))))))))))) (.jump 1 [(.var 3), (.var 2), (.imm 4294967295),
  (.var 1)])))] (.jump 0 [(.var 18), (.var 0), (.imm 0)])))))))))))))))))))))) (.jump 0 [])))))))]
  (.let2 (.add .w64) (.var 5) (.imm 528) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm
  1) (.jnz (.var 0) (.group [(.jump 1 [(.var 0)])] (.let2 (.add .w64) (.var 8) (.imm 536) (.load 8
  (.var 0) (.let1 (.trunc .w32) (.var 0) (.call 160 [(.var 11), (.var 0), (.imm 4294967295)] (.jnz
  (.var 0) (.let2 (.add .w64) (.var 12) (.imm 544) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0)
  (.call 160 [(.var 15), (.var 0), (.imm 4294967295)] (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0
  [(.imm 0)])))))) (.jump 0 [(.imm 0)]))))))) (.group [(.jump 1 [(.var 0)])] (.let2 (.add .w64)
  (.var 8) (.imm 176) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 3) (.let2 (.add .w64)
  (.var 11) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 2) (.var 0) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 14) (.imm 176) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0) (.call
  161 [(.var 17), (.var 0), (.imm 4294967295)] (.jump 0 [(.var 0)]))))) (.jump 0 [(.imm
  0)]))))))))))))))))))))))))

theorem ok_166 : UTblOkAt kissatModule kissatSigs 0 166 (.leaf uf_166) :=
  utbl_leaf_of_src (localIdx := 6) mem_of_Deduce rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_determine_new_level` (id 173, `Src.Learn[0]`). -/
@[expose] def uf_173 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 4) (.imm 160) (.load 8 (.var 0)
  (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 (.cmp .uge .w64) (.var 6) (.var 0) (.jnz (.var 0)
  (.ret [(.var 7)]) (.let2 (.sub .w64) (.var 1) (.var 7) (.let2 (.add .w64) (.var 9) (.imm 952)
  (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.var 5)])
  (.ret [(.var 11)])))))))))))))))

theorem ok_173 : UTblOkAt kissatModule kissatSigs 0 173 (.leaf uf_173) :=
  utbl_leaf_of_src (localIdx := 0) mem_of_Learn rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_one_literal_on_conflict_level` (id 174, `Src.Learn[1]`). -/
@[expose] def uf_174 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 80) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 112)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 4) (.imm 528) (.load 8 (.var 0) (.let2 (.cmp .eq
  .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.let2 (.add .w64) (.var 7) (.imm 536) (.load 8 (.var 0)
  (.let1 (.trunc .w32) (.var 0) (.let2 (.add .w64) (.var 10) (.imm 544) (.load 8 (.var 0) (.let1
  (.trunc .w32) (.var 0) (.let2 (.lshr .w32) (.var 3) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0) (.load 4 (.var 0) (.let2 (.lshr
  .w32) (.var 5) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 19) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.cmp .eq .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.ret [(.imm 20)]) (.group [(.let2 (.cmp .eq .w32) (.var 7) (.var 2) (.jnz (.var
  0) (.ret [(.imm 0)]) (.group [(.group [(.group [(.call 173 [(.var 29), (.var 0)] (.call 67
  [(.var 30), (.var 0)] (.let2 .and (.var 2) (.imm 2147483647) (.let2 .or (.var 0) (.imm
  2147483648) (.group [(.let1 (.trunc .w32) (.var 4) (.call 62 [(.var 34), (.var 7), (.var 1),
  (.var 0)] (.ret [(.imm 1)])))] (.let2 (.cmp .ugt .w64) (.var 3) (.imm 0) (.jnz (.var 0) (.let2
  (.add .w64) (.var 33) (.imm 88) (.load 8 (.var 0) (.let2 (.lshr .w32) (.var 7) (.imm 1) (.let1
  .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0) (.load 4
  (.var 0) (.group [(.jump 1 [(.var 0)])] (.let2 (.cmp .ne .w32) (.var 0) (.imm 4294967295) (.jnz
  (.var 0) (.let2 .and (.var 1) (.imm 2147483648) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.jump 0 [(.var 3)]) (.jump 0 [(.var 11)])))) (.jump 0 [(.var 9)]))))))))))) (.jump 0
  [(.var 1)]))))))))] (.let2 (.cmp .ugt .w32) (.var 10) (.var 5) (.jnz (.var 0) (.let1 .id (.var
  6) (.jump 0 [(.var 0)])) (.let1 .id (.var 11) (.jump 0 [(.var 0)])))))] (.let2 (.cmp .ugt .w32)
  (.var 9) (.var 4) (.jnz (.var 0) (.jump 0 [(.var 15)]) (.jump 0 [(.var 18)]))))] (.let2 (.cmp
  .ugt .w32) (.var 8) (.var 3) (.jnz (.var 0) (.jump 0 [(.var 17)]) (.jump 0 [(.var 14)]))))))]
  (.let2 (.add .w64) (.var 25) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 3) (.var
  0) (.jnz (.var 0) (.call 67 [(.var 28), (.var 4)] (.jump 0 [])) (.jump 0 []))))))))] (.let2
  (.cmp .uge .w32) (.var 5) (.var 0) (.jnz (.var 0) (.let1 .id (.var 6) (.jump 0 [(.var 0)]))
  (.let1 .id (.var 1) (.jump 0 [(.var 0)]))))))))))))))))))))) (.let2 (.add .w64) (.var 7) (.imm
  176) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64)
  (.var 0) (.imm 3) (.let2 (.add .w64) (.var 12) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .ugt
  .w64) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 2)]) (.let1 .id (.var 5) (.let2 (.add .w64)
  (.var 0) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0)
  (.load 4 (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 5) (.jnz (.var 0) (.let1 .id
  (.var 16) (.let2 (.add .w64) (.var 0) (.imm 3) (.let1 .id (.var 3) (.let2 (.add .w64) (.var 1)
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0) (.load 4
  (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 34) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.group
  [(.let2 (.add .w32) (.var 18) (.imm 1) (.jump 1 [(.var 4), (.var 3), (.var 2), (.var 1), (.var
  0)]))] (.group [(.group [(.jump 2 [(.var 1), (.var 0), (.imm 1), (.var 7)])] (.let2 (.cmp .eq
  .w64) (.var 16) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 0)]) (.jump 0 [(.var 19)]))))] (.let2
  (.cmp .eq .w64) (.var 16) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.let2 (.cmp .ugt .w64) (.var 1)
  (.var 19) (.jnz (.var 0) (.jump 0 []) (.group [(.jump 2 [(.var 22), (.var 1), (.var 0), (.var
  19)])] (.let2 (.cmp .eq .w64) (.var 2) (.var 20) (.jnz (.var 0) (.group [(.let2 (.add .w64)
  (.var 20) (.imm 1) (.jump 1 [(.var 1), (.var 0)]))] (.let2 (.cmp .ugt .w64) (.var 21) (.var 20)
  (.jnz (.var 0) (.jump 0 [(.var 4)]) (.jump 0 [(.var 21)])))) (.group [(.jump 1 [(.var 0), (.var
  20)])] (.let2 (.cmp .ugt .w64) (.var 3) (.var 20) (.jnz (.var 0) (.jump 0 [(.var 4)]) (.jump 0
  [(.var 21)])))))))))))))))))))))))))) (.let2 (.cmp .eq .w64) (.var 5) (.imm 0) (.jnz (.var 0)
  (.ret [(.imm 20)]) (.group [(.group [(.let2 (.cmp .ult .w32) (.var 0) (.imm 2) (.jnz (.var 0)
  (.let1 .id (.var 19) (.let2 (.add .w64) (.var 0) (.imm 3) (.let1 .id (.var 3) (.let2 (.add .w64)
  (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0)
  (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 37) (.var 0) (.load 4 (.var 0) (.let2 (.add .w32)
  (.var 13) (.imm 1) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 25) (.jnz (.var 0) (.let1 .id
  (.var 36) (.let2 (.add .w64) (.var 0) (.imm 3) (.let1 .id (.var 3) (.let2 (.add .w64) (.var 1)
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 47) (.var 0) (.load 4
  (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 54) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.add .w32)
  (.var 15) (.imm 1) (.jump 1 [(.var 2), (.var 1), (.var 0)]))] (.let2 (.cmp .ugt .w32) (.var 0)
  (.var 15) (.jnz (.var 0) (.jump 0 [(.var 1), (.var 14)]) (.jump 0 [(.var 16), (.var
  15)])))))))))))))))) (.group [(.let2 (.add .w32) (.var 18) (.imm 1) (.jump 2 [(.var 0)]))]
  (.let2 (.cmp .ne .w32) (.var 2) (.var 18) (.jnz (.var 0) (.let1 .id (.var 37) (.let2 (.add .w64)
  (.var 0) (.imm 3) (.let1 .id (.var 5) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 48) (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [])]
  (.let2 (.cmp .ugt .w32) (.var 10) (.imm 1) (.jnz (.var 0) (.let1 .id (.var 45) (.let2 (.add
  .w64) (.var 0) (.imm 3) (.let2 .xor (.var 29) (.imm 1) (.let1 .id (.var 0) (.let2 (.add .w64)
  (.var 2) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 57) (.var 0)
  (.load 4 (.var 0) (.group [(.let2 .and (.var 0) (.imm 2147483647) (.call 47 [(.var 64), (.var
  10), (.var 0), (.var 54), (.imm 2)] (.jnz (.var 0) (.let1 .id (.var 55) (.let2 (.add .w64) (.var
  0) (.imm 3) (.let1 .id (.var 39) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 66) (.var 0) (.store 4 (.var 17) (.var 0) (.let1 .id (.var
  61) (.let2 (.add .w64) (.var 0) (.imm 3) (.let1 .id (.var 29) (.let2 (.add .w64) (.var 1) (.var
  0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 72) (.var 0) (.store 4 (.var
  41) (.var 0) (.call 49 [(.var 77), (.var 41), (.var 67)] (.jump 1 [])))))))))))))))) (.let2
  (.add .w64) (.var 65) (.imm 760) (.store 8 (.imm 1) (.var 0) (.ret [(.imm 2)]))))))] (.let2
  (.add .w64) (.var 63) (.imm 40) (.load 8 (.var 0) (.let2 (.add .w64) (.var 65) (.imm 56) (.load
  8 (.var 0) (.let2 (.sub .w64) (.var 2) (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.imm 2) (.jnz
  (.var 0) (.group [(.let2 (.add .w64) (.var 69) (.imm 40) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 71) (.imm 56) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 2) (.var 0) (.let2 (.cmp .ult
  .w64) (.var 0) (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 75) (.imm 760) (.store 8 (.imm
  1) (.var 0) (.ret [(.imm 2)]))) (.jump 1 []))))))))] (.let2 (.add .w64) (.var 69) (.imm 464)
  (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 46 [(.var 72)]
  (.jump 0 [])) (.jump 0 [])))))) (.jump 0 []))))))))))))))))) (.let1 .id (.var 45) (.let2 (.add
  .w64) (.var 0) (.imm 3) (.let1 .id (.var 29) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 56) (.var 0) (.store 4 (.var 7) (.var 0) (.let1
  .id (.var 51) (.let2 (.add .w64) (.var 0) (.imm 3) (.let1 .id (.var 19) (.let2 (.add .w64) (.var
  1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 62) (.var 0) (.store 4
  (.var 31) (.var 0) (.jump 0 []))))))))))))))))))))))))) (.jump 0 []))))))] (.jump 0 [(.var 1),
  (.var 14), (.var 0)]))))))))))))))) (.let2 (.cmp .ugt .w64) (.var 6) (.imm 1) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.call 173 [(.var 30), (.var 8)] (.call 67 [(.var 31), (.var 0)] (.let1
  (.trunc .w32) (.var 9) (.call 62 [(.var 32), (.var 8), (.var 22), (.var 0)] (.ret [(.imm
  1)])))))))))] (.jump 0 [(.imm 0)]))] (.let2 (.add .w64) (.var 27) (.imm 160) (.load 8 (.var 0)
  (.let2 (.cmp .ult .w64) (.var 8) (.var 0) (.jnz (.var 0) (.call 67 [(.var 30), (.var 9)] (.jump
  0 [])) (.jump 0 []))))))))))] (.jump 0 [(.imm 0), (.imm 0), (.imm 0), (.imm 4294967295), (.imm
  0)]))))))))))))))))))))))))

theorem ok_174 : UTblOkAt kissatModule kissatSigs 0 174 (.leaf uf_174) :=
  utbl_leaf_of_src (localIdx := 1) mem_of_Learn rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_analyze_failed_literal` (id 177, `Src.Analyze[0]`). -/
@[expose] def uf_177 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 776) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 160)
  (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let2 (.cmp .eq .w64) (.var 3) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64)
  (.var 6) (.imm 840) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0)
  (.imm 1) (.let2 .xor (.var 1) (.imm 1) (.let1 .id (.var 1) (.let2 (.cmp .uge .w64) (.var 0)
  (.var 13) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 16) (.imm 64) (.load 8 (.var
  0) (.let2 (.add .w64) (.var 18) (.imm 80) (.load 8 (.var 0) (.let2 (.add .w64) (.var 20) (.imm
  88) (.load 8 (.var 0) (.let1 .id (.var 10) (.let2 (.add .w64) (.var 5) (.var 0) (.load 1 (.var
  0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var
  1) (.let2 (.cmp .sle .w32) (.var 1) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var
  16) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 11) (.var 0) (.load 4 (.var 0)
  (.let2 (.cmp .ne .w32) (.var 0) (.imm 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 21)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0) (.load 4 (.var 0)
  (.let2 (.cmp .ne .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add
  .w64) (.var 39) (.imm 72) (.load 8 (.var 0) (.let2 (.add .w64) (.var 41) (.imm 96) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 43) (.imm 136) (.load 8 (.var 0) (.let2 (.add .w64) (.var 45)
  (.imm 112) (.load 8 (.var 0) (.let2 (.add .w64) (.var 47) (.imm 848) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 49) (.imm 272) (.store 8 (.imm 0) (.var 0) (.group [(.let2 (.add .w64) (.var
  52) (.imm 144) (.load 8 (.var 0) (.group [(.jnz (.var 0) (.call 162 [(.var 60)] (.ret [(.imm
  0)])) (.let2 (.cmp .uge .w64) (.var 4) (.var 58) (.jnz (.var 0) (.call 162 [(.var 61)] (.ret
  [(.imm 0)])) (.let2 (.mul .w64) (.var 5) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0) (.store
  4 (.var 49) (.var 0) (.let2 (.add .w64) (.var 7) (.imm 1) (.let2 (.add .w64) (.var 64) (.imm
  192) (.store 8 (.var 1) (.var 0) (.call 98 [(.var 65), (.imm 0)] (.call 162 [(.var 65)] (.call
  67 [(.var 65), (.imm 0)] (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 2) (.jnz (.var 0)
  (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let2 (.add .w64) (.var 53) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8)
  (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .slt
  .w32) (.var 1) (.var 0) (.jnz (.var 0) (.ret [(.imm 20)]) (.group [(.let2 (.add .w64) (.var 11)
  (.imm 1) (.jump 1 [(.var 0)]))] (.let1 .id (.var 7) (.let2 (.add .w64) (.var 60) (.var 0) (.load
  1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32)
  (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.call 62 [(.var 84), (.var
  14), (.imm 4294967295), (.imm 0)] (.jump 0 [])) (.jump 0 []))))))))))))))))))))) (.group [(.let2
  (.add .w64) (.var 67) (.imm 344) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2
  (.add .w64) (.var 70) (.imm 344) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 71) (.imm
  1032) (.store 8 (.imm 1) (.var 0) (.ret [(.imm 1)]))))))))] (.let2 (.add .w64) (.var 67) (.imm
  520) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 26 [(.var
  70)] (.call 28 [(.var 70), (.imm 0)] (.let2 (.add .w64) (.var 70) (.imm 336) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 73) (.imm 336) (.store 8 (.var 1)
  (.var 0) (.jump 0 [])))))))) (.jump 0 []))))))))] (.jump 0 [(.imm 0)]))))))))))))))] (.group
  [(.jnz (.var 3) (.jump 1 [(.var 5), (.var 4), (.var 3), (.var 2), (.var 1), (.var 0)]) (.jnz
  (.var 0) (.jump 1 [(.var 5), (.var 4), (.var 3), (.var 2), (.var 1), (.var 0)]) (.group [(.jnz
  (.var 1) (.jump 2 [(.var 8), (.var 7), (.var 6), (.var 2), (.var 4), (.imm 1)]) (.let2 (.cmp .eq
  .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.jump 2 [(.var 9), (.var 8), (.var 7), (.var
  3), (.var 5), (.imm 1)]) (.group [(.let2 (.lshr .w32) (.var 4) (.imm 1) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 48) (.var 0) (.load 4 (.var 0)
  (.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.jump 3 [(.var 18), (.var 8),
  (.var 16), (.var 12), (.var 7), (.imm 1)]) (.group [(.jnz (.var 1) (.jump 4 [(.var 2), (.var
  11), (.var 1), (.var 15), (.var 10), (.var 0)]) (.jnz (.var 0) (.jump 4 [(.var 2), (.var 11),
  (.var 1), (.var 15), (.var 10), (.var 0)]) (.let2 (.cmp .eq .w64) (.var 2) (.imm 0) (.jnz (.var
  0) (.jump 4 [(.var 3), (.var 12), (.var 2), (.var 16), (.var 11), (.imm 1)]) (.let2 (.sub .w64)
  (.var 3) (.imm 1) (.jump 3 [(.var 0), (.var 13), (.var 3), (.var 17), (.var 12), (.var
  2)]))))))] (.let2 .and (.var 1) (.imm 2147483648) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let2 .and (.var 3) (.imm 2147483647) (.let2 (.cmp .eq .w32) (.var 0) (.var 62) (.jnz
  (.var 0) (.jump 4 [(.var 22), (.var 12), (.imm 1), (.var 16), (.var 11), (.var 10)]) (.let2
  (.lshr .w32) (.var 1) (.imm 1) (.let1 .id (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.var 77)
  (.jnz (.var 0) (.jump 4 [(.var 25), (.var 15), (.var 23), (.var 19), (.var 14), (.imm 1)])
  (.group [(.jump 1 [(.var 0), (.var 24), (.var 14)])] (.let1 .id (.var 2) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 62) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ugt
  .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 .id (.var 7) (.let2 (.add .w64) (.var 45) (.var 0)
  (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2
  (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.var 14) (.let2 (.add .w64) (.var
  52) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.group [(.let2 (.add
  .w64) (.var 40) (.imm 1) (.jump 1 [(.var 0)]))] (.let2 (.add .w64) (.var 95) (.imm 272) (.load 8
  (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 95) (.jnz (.var 0) (.let2 (.add .w64) (.var 98)
  (.imm 272) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 52)
  (.var 0) (.store 4 (.var 24) (.var 0) (.let2 (.add .w64) (.var 102) (.imm 272) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 105) (.imm 272) (.store 8 (.var 1)
  (.var 0) (.jump 0 []))))))))))) (.jump 0 [])))))))))) (.jump 0 [(.var 37)]))))))))) (.jump 0
  [(.var 30)]))))))))))))))) (.let1 .id (.var 3) (.let2 (.add .w64) (.var 0) (.imm 3) (.let2 (.add
  .w64) (.var 77) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz
  (.var 0) (.jump 4 [(.var 25), (.var 15), (.var 23), (.var 19), (.var 14), (.imm 1)]) (.let1 .id
  (.var 8) (.let2 (.add .w64) (.var 0) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 36) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ult .w32) (.var 0) (.imm 3) (.jnz (.var
  0) (.jump 4 [(.var 31), (.var 21), (.var 29), (.var 25), (.var 20), (.imm 1)]) (.let1 .id (.var
  14) (.let2 (.add .w64) (.var 0) (.imm 3) (.let1 .id (.var 3) (.let2 (.add .w64) (.var 1) (.var
  0) (.let2 (.add .w64) (.var 90) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 2)
  (.var 0) (.jnz (.var 0) (.jump 4 [(.var 38), (.var 28), (.var 36), (.var 32), (.var 27), (.imm
  1)]) (.group [(.jump 1 [(.var 3), (.var 2), (.var 1)])] (.group [(.let2 (.cmp .ult .w32) (.var
  0) (.var 10) (.jnz (.var 0) (.let1 .id (.var 24) (.let2 (.add .w64) (.var 0) (.imm 3) (.let1 .id
  (.var 3) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 54) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.add .w32) (.var 11) (.imm 1) (.jump
  1 [(.var 3), (.var 0)]))] (.let2 (.cmp .ne .w32) (.var 0) (.var 40) (.jnz (.var 0) (.let2 (.cmp
  .eq .w32) (.var 1) (.var 90) (.jnz (.var 0) (.jump 2 [(.var 11), (.imm 1), (.var 38), (.var
  10)]) (.let2 (.lshr .w32) (.var 2) (.imm 1) (.let1 .id (.var 0) (.let2 (.cmp .uge .w64) (.var 0)
  (.var 105) (.jnz (.var 0) (.jump 2 [(.var 14), (.var 51), (.imm 1), (.var 13)]) (.group [(.jump
  1 [(.var 0), (.var 52), (.var 42)])] (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 90) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32) (.var 0) (.imm
  0) (.jnz (.var 0) (.let1 .id (.var 7) (.let2 (.add .w64) (.var 73) (.var 0) (.load 1 (.var 0)
  (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32)
  (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.var 14) (.let2 (.add .w64) (.var 80) (.var 0)
  (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.group [(.let2 (.add .w64) (.var 29)
  (.imm 1) (.jump 1 [(.var 0)]))] (.let2 (.add .w64) (.var 123) (.imm 272) (.load 8 (.var 0)
  (.let2 (.cmp .ult .w64) (.var 0) (.var 123) (.jnz (.var 0) (.let2 (.add .w64) (.var 126) (.imm
  272) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 80) (.var
  0) (.store 4 (.var 24) (.var 0) (.let2 (.add .w64) (.var 130) (.imm 272) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 133) (.imm 272) (.store 8 (.var 1)
  (.var 0) (.jump 0 []))))))))))) (.jump 0 [])))))))))) (.jump 0 [(.var 26)]))))))))) (.jump 0
  [(.var 19)])))))))))))))) (.jump 0 [(.var 10), (.var 47), (.var 37)]))))))))))) (.jump 1 [(.var
  2), (.var 39), (.var 29), (.var 1)])))] (.jump 0 [(.var 38), (.imm
  0)])))))))))))))))))))))))))))))))))))] (.let2 (.cmp .eq .w64) (.var 9) (.imm 1) (.jnz (.var 0)
  (.let2 .xor (.var 2) (.imm 1) (.let2 (.cmp .ult .w64) (.var 10) (.var 64) (.jnz (.var 0) (.let2
  (.mul .w64) (.var 11) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.store 4 (.var 3) (.var 0)
  (.let2 (.add .w64) (.var 13) (.imm 1) (.jump 0 [(.var 0), (.var 4), (.var 8)]))))) (.jump 3
  [(.var 12), (.var 11), (.var 10), (.var 6), (.var 1), (.imm 1)])))) (.jump 0 [(.var 9), (.var
  6), (.var 3)])))))))] (.group [(.jnz (.imm 1) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.jump 1 [(.var 1), (.imm 1), (.imm 4294967295)]) (.let2 (.sub .w64) (.var 1) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0) (.load 4 (.var 0)
  (.let2 (.lshr .w32) (.var 0) (.imm 1) (.let1 .id (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.var
  66) (.jnz (.var 0) (.jump 1 [(.var 6), (.imm 1), (.imm 4294967295)]) (.let1 .id (.var 2) (.let2
  (.add .w64) (.var 29) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var
  1) (.let1 .id (.var 1) (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 1 [(.var
  13), (.var 16), (.var 10)]) (.jump 0 [(.var 13)]))))))))))))))))))) (.jump 1 [(.var 0), (.var
  1), (.imm 4294967295)]))] (.jump 0 [(.var 2)])))))] (.jump 0 [(.var 3), (.imm 0), (.var 2),
  (.var 0), (.imm 4294967295), (.imm 0)])))))] (.let2 (.add .w64) (.var 50) (.imm 528) (.load 8
  (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.let2 (.add .w64) (.var 53)
  (.imm 536) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0) (.let2 (.add .w64) (.var 56) (.imm
  544) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0) (.group [(.jump 1 [(.var 1), (.var 0)])]
  (.let2 (.cmp .eq .w32) (.var 3) (.var 45) (.jnz (.var 0) (.jump 0 [(.imm 0), (.imm 1)]) (.let2
  (.cmp .eq .w32) (.var 1) (.var 46) (.jnz (.var 0) (.jump 0 [(.imm 0), (.imm 1)]) (.let2 (.lshr
  .w32) (.var 5) (.imm 1) (.let2 (.lshr .w32) (.var 3) (.imm 1) (.let1 .id (.var 1) (.let2 (.cmp
  .uge .w64) (.var 0) (.var 62) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 2) (.let2 (.cmp
  .uge .w64) (.var 0) (.var 64) (.jnz (.var 0) (.ret [(.imm 0)]) (.group [(.group [(.jump 2 [(.var
  0), (.imm 0)])] (.let1 .id (.var 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 50) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32) (.var 0) (.imm 0) (.jnz (.var 0)
  (.let1 .id (.var 10) (.let2 (.add .w64) (.var 33) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8)
  (.imm 0) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz
  (.var 0) (.let1 .id (.var 17) (.let2 (.add .w64) (.var 40) (.var 0) (.let1 (.trunc .w8) (.imm 1)
  (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 83) (.imm 272) (.load 8 (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 37) (.var 0) (.store 4 (.var 24) (.var 0)
  (.let2 (.add .w64) (.var 87) (.imm 272) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1)
  (.let2 (.add .w64) (.var 90) (.imm 272) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 23)
  (.imm 1) (.jump 0 [(.var 0)])))))))))))))))) (.jump 0 [(.var 12)]))))))))) (.jump 0 [(.var
  5)]))))))))] (.let1 .id (.var 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  49) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1
  .id (.var 10) (.let2 (.add .w64) (.var 32) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm
  0) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var
  0) (.let1 .id (.var 17) (.let2 (.add .w64) (.var 39) (.var 0) (.let1 (.trunc .w8) (.imm 1)
  (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 82) (.imm 272) (.load 8 (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 36) (.var 0) (.store 4 (.var 24) (.var 0)
  (.let2 (.add .w64) (.var 86) (.imm 272) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1)
  (.let2 (.add .w64) (.var 89) (.imm 272) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.imm 0)
  (.imm 1) (.jump 0 [(.var 0)])))))))))))))))) (.jump 0 [(.imm 0)]))))))))) (.jump 0 [(.imm
  0)]))))))))))))))))))))))))))) (.let2 (.add .w64) (.var 53) (.imm 176) (.load 8 (.var 0) (.let1
  (.trunc .w32) (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 0) (.imm 3) (.let2 (.add
  .w64) (.var 58) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.let1 .id (.var 5) (.let2 (.add .w64) (.var 0) (.imm 2) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0) (.load 4 (.var 0) (.let1 .id (.var
  10) (.let2 (.add .w64) (.var 0) (.imm 3) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 1) (.var
  0) (.let2 (.add .w64) (.var 70) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 2)
  (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.group [(.jump 1 [(.var 2), (.var 1)])] (.group
  [(.let2 (.cmp .ult .w32) (.var 0) (.var 9) (.jnz (.var 0) (.let1 .id (.var 20) (.let2 (.add
  .w64) (.var 0) (.imm 3) (.let1 .id (.var 3) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 34) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq
  .w32) (.var 0) (.var 69) (.jnz (.var 0) (.jump 1 [(.var 10), (.imm 1), (.var 9)]) (.let2 (.lshr
  .w32) (.var 1) (.imm 1) (.let1 .id (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.var 84) (.jnz
  (.var 0) (.call 162 [(.var 87)] (.ret [(.imm 0)])) (.group [(.let2 (.add .w32) (.var 13) (.imm
  1) (.jump 1 [(.var 1), (.var 0)]))] (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 69) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32) (.var 0) (.imm
  0) (.jnz (.var 0) (.let1 .id (.var 7) (.let2 (.add .w64) (.var 52) (.var 0) (.load 1 (.var 0)
  (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32)
  (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.var 14) (.let2 (.add .w64) (.var 59) (.var 0)
  (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.group [(.let2 (.add .w64) (.var 28)
  (.imm 1) (.jump 1 [(.var 0)]))] (.let2 (.add .w64) (.var 102) (.imm 272) (.load 8 (.var 0)
  (.let2 (.cmp .ult .w64) (.var 0) (.var 102) (.jnz (.var 0) (.let2 (.add .w64) (.var 105) (.imm
  272) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 59) (.var
  0) (.store 4 (.var 24) (.var 0) (.let2 (.add .w64) (.var 109) (.imm 272) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 112) (.imm 272) (.store 8 (.var 1)
  (.var 0) (.jump 0 []))))))))))) (.jump 0 [])))))))))) (.jump 0 [(.var 25)]))))))))) (.jump 0
  [(.var 18)]))))))))))))))))))))) (.jump 1 [(.var 2), (.imm 0), (.var 1)])))] (.jump 0 [(.imm 0),
  (.imm 0)])))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  ))))))))))))))))))))))))))))))

theorem ok_177 : UTblOkAt kissatModule kissatSigs 0 177 (.leaf uf_177) :=
  utbl_leaf_of_src (localIdx := 0) mem_of_Analyze rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_restore_bump_analyzed_mode` (id 178, `Src.Analyze[1]`). -/
@[expose] def uf_178 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 4) (.imm 776) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 6) (.imm 1144) (.load 8 (.var 0) (.group [(.let2 (.add .w64) (.var 9) (.imm
  72) (.load 8 (.var 0) (.let2 (.add .w64) (.var 11) (.imm 848) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 13) (.imm 136) (.load 8 (.var 0) (.let2 (.add .w64) (.var 15) (.imm 80) (.load 8
  (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 10) (.jnz (.var 0) (.let2 (.mul .w64)
  (.var 1) (.imm 4) (.let2 (.add .w64) (.var 8) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.add
  .w64) (.var 5) (.imm 1) (.jump 1 [(.var 1), (.var 0)]))] (.let1 .id (.var 0) (.let2 (.cmp .ult
  .w64) (.var 0) (.var 18) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 15) (.var
  0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2
  (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.var 9) (.let2 (.add .w64) (.var
  22) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.let2 (.mul .w64) (.var
  17) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.store 4 (.var 14) (.var 0) (.let2 (.add
  .w64) (.var 19) (.imm 1) (.jump 0 [(.var 0)]))))))))) (.jump 0 [(.var 14)]))))))))) (.jump 0
  [(.var 7)])))))))) (.let2 (.add .w64) (.var 20) (.imm 192) (.load 8 (.var 0) (.group [(.let2
  (.add .w64) (.var 23) (.imm 272) (.store 8 (.var 1) (.var 0) (.group [(.ret [])] (.let2 (.cmp
  .ugt .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.call 98 [(.var 25), (.var 24)] (.call 162 [(.var
  25)] (.jump 0 []))) (.jump 0 []))))))] (.let2 (.cmp .ule .w64) (.var 0) (.var 16) (.jnz (.var 0)
  (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 3) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1)
  (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0)
  (.imm 1) (.group [(.let2 (.add .w64) (.var 6) (.imm 1) (.jump 1 [(.var 1), (.var 0)]))] (.let1
  .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 25) (.jnz (.var 0) (.let1 .id (.var 2)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0) (.load 4 (.var 0)
  (.let2 (.cmp .ugt .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 .id (.var 7) (.let2 (.add .w64)
  (.var 27) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 1) (.let1 .id
  (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.cmp .ult .w64) (.var
  20) (.var 38) (.jnz (.var 0) (.let1 .id (.var 15) (.let2 (.add .w64) (.var 35) (.var 0) (.let1
  (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.let2 (.mul .w64) (.var 24) (.imm 4) (.let2
  (.add .w64) (.var 36) (.var 0) (.store 4 (.var 20) (.var 0) (.let2 (.add .w64) (.var 26) (.imm
  1) (.jump 0 [(.var 0)]))))))))) (.jump 0 [(.var 21)]))) (.jump 0 [(.var 20)]))))))))) (.jump 0
  [(.var 13)]))))))) (.jump 0 [(.var 8)]))))))))) (.jump 1 [(.var 2)])))] (.jump 0 [(.var 5),
  (.imm 0)])) (.jump 0 [(.var 5)]))))))))] (.jump 0 [(.imm 0), (.imm 0)]))))))))))] (.let2 (.cmp
  .ugt .w64) (.var 0) (.var 2) (.jnz (.var 0) (.jump 0 [(.var 3)]) (.jump 0 [(.var 1)]))))))))))))

theorem ok_178 : UTblOkAt kissatModule kissatSigs 0 178 (.leaf uf_178) :=
  utbl_leaf_of_src (localIdx := 1) mem_of_Analyze rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_analyze_core` (id 180, `Src.Analyze[3]`). -/
@[expose] def uf_180 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 80) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 136)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 4) (.imm 112) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 6) (.imm 776) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 64) (.group [(.let2
  (.cmp .ult .w64) (.var 0) (.var 1) (.jnz (.var 0) (.let2 (.add .w64) (.var 1) (.imm 1) (.call
  174 [(.var 12)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.ret [(.imm 20)])
  (.let2 (.cmp .eq .w64) (.var 1) (.imm 1) (.jnz (.var 0) (.group [(.ret [(.imm 1)])] (.let2 (.add
  .w64) (.var 15) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 18) (.imm 336) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0)
  (.imm 1) (.let2 (.add .w64) (.var 21) (.imm 336) (.store 8 (.var 1) (.var 0) (.jump 0 []))))))
  (.jump 0 [])))))) (.let2 (.cmp .eq .w64) (.var 2) (.imm 2) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let2 (.add .w64) (.var 16) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm
  1) (.jnz (.var 0) (.call 177 [(.var 19)] (.ret [(.var 0)])) (.call 166 [(.var 19)] (.let2 (.cmp
  .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.ret [(.imm 20)]) (.let2 (.cmp .eq .w64) (.var 1)
  (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .eq .w64) (.var 2) (.imm 2) (.jnz (.var
  0) (.group [(.jump 1 [(.var 11)])] (.let2 (.add .w64) (.var 23) (.imm 520) (.load 8 (.var 0)
  (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 26) (.imm 336)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 29) (.imm 336)
  (.store 8 (.var 1) (.var 0) (.call 78 [(.var 30)] (.group [(.call 178 [(.var 30), (.imm 0)]
  (.jump 1 []))] (.let2 (.add .w64) (.var 30) (.imm 776) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.jump 1 [])] (.let2 (.add .w64) (.var 33) (.imm 528)
  (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.let1 (.sext .w32
  .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 34) (.var 0) (.let2
  (.add .w64) (.var 39) (.imm 536) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var
  0) (.var 3) (.let2 (.add .w64) (.var 42) (.imm 192) (.store 8 (.imm 1) (.var 0) (.jump 0
  [])))))))))) (.group [(.jump 1 [])] (.let2 (.add .w64) (.var 36) (.imm 528) (.load 8 (.var 0)
  (.let2 (.cmp .eq .w64) (.var 0) (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 39) (.imm 176)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 41) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .ult
  .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 44) (.imm 48) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 46) (.imm 176) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 2) (.var 0)
  (.let2 (.cmp .ult .w64) (.imm 3) (.var 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 48) (.var 0) (.let2 (.add .w64)
  (.var 53) (.imm 176) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 3) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 51) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0)
  (.var 6) (.let2 (.add .w64) (.var 59) (.imm 192) (.store 8 (.imm 1) (.var 0) (.jump 0
  []))))))))))))) (.jump 0 [])))))))) (.jump 0 []))))))) (.jump 0 []))))))))))) (.jump 0
  [])))))))))))) (.jump 0 [])))))) (.call 172 [(.var 23)] (.group [(.group [(.let2 (.add .w64)
  (.var 26) (.imm 192) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0)
  (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 26) (.var 0) (.load 4 (.var 0)
  (.let2 (.lshr .w32) (.var 0) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 33) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.add .w64) (.var 13)
  (.imm 1) (.jump 1 [(.var 2), (.var 1), (.var 0)]))] (.let2 (.cmp .ne .w32) (.var 0) (.var 12)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 14) (.imm 1) (.jump 0 [(.var 0), (.var 2)])) (.jump 0
  [(.var 14), (.var 13)])))))))))))) (.group [(.call 176 [(.var 29), (.var 5)] (.group [(.ret
  [(.var 0)])] (.let2 (.add .w64) (.var 30) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .eq .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 33) (.imm 272) (.load 8 (.var 0)
  (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.call 162 [(.var 36)] (.jump
  1 []))] (.let2 (.cmp .eq .w64) (.var 6) (.imm 1) (.jnz (.var 0) (.call 98 [(.var 37), (.imm 0)]
  (.jump 0 [])) (.jump 0 [])))) (.jump 0 []))))) (.jump 0 [])))))))] (.let2 (.add .w64) (.var 29)
  (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 28
  [(.var 32), (.var 8)] (.jump 0 [])) (.jump 0 []))))))))))] (.jump 0 [(.imm 0), (.imm 0), (.imm
  1)]))] (.let2 (.add .w64) (.var 23) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0)
  (.imm 0) (.jnz (.var 0) (.call 179 [(.var 26)] (.call 26 [(.var 26)] (.jump 0 []))) (.jump 0
  [])))))))))))))))))))))))))) (.ret [(.imm 0)])))] (.jump 0 [(.imm 0)])))))))))))

theorem ok_180 : UTblOkAt kissatModule kissatSigs 0 180 (.leaf uf_180) :=
  utbl_leaf_of_src (localIdx := 3) mem_of_Analyze rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_analyze` (id 181, `Src.Analyze[4]`). -/
@[expose] def uf_181 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.ret [(.imm 20)]) (.group [(.call 180 [(.var 3)] (.ret [(.var 0)]))] (.let2
  (.add .w64) (.var 3) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.call 88 [(.var 6)] (.jump 0 [])) (.jump 0 []))))))))))

theorem ok_181 : UTblOkAt kissatModule kissatSigs 0 181 (.leaf uf_181) :=
  utbl_leaf_of_src (localIdx := 4) mem_of_Analyze rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_next_decision_variable` (id 182, `Src.Decide[0]`). -/
@[expose] def uf_182 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 64) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 800)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 4) (.imm 776) (.load 8 (.var 0) (.group [(.group
  [(.let2 (.cmp .ult .w64) (.var 0) (.var 1) (.jnz (.var 0) (.group [(.let2 (.add .w64) (.var 1)
  (.imm 1) (.jump 1 [(.var 0)]))] (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 5)
  (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm
  0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 7) (.var 0) (.let2
  (.add .w64) (.var 13) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8
  .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz
  (.var 0) (.ret [(.var 14)]) (.jump 0 [])))))))))) (.jump 0 [])))))))) (.ret [(.imm
  18446744073709551615)])))] (.jump 0 [(.imm 0)]))] (.let2 (.add .w64) (.var 6) (.imm 552) (.load
  8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 9)
  (.imm 200) (.load 8 (.var 0) (.let2 (.add .w64) (.var 11) (.imm 248) (.load 8 (.var 0) (.group
  [(.jump 1 [])] (.group [(.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.cmp
  .ule .w64) (.var 1) (.var 9) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 7) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0)
  (.let2 (.cmp .uge .w64) (.var 0) (.var 15) (.jnz (.var 0) (.jump 1 [(.var 8)]) (.group [(.call
  61 [(.var 22)] (.let2 (.add .w64) (.var 23) (.imm 248) (.load 8 (.var 0) (.jump 1 [(.var
  0)]))))] (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20)
  (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm
  0) (.jnz (.var 0) (.let1 .id (.var 8) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var
  1) (.var 0) (.let2 (.add .w64) (.var 29) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0)
  (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq .w32) (.var
  1) (.var 0) (.jnz (.var 0) (.let1 .id (.var 17) (.ret [(.var 0)])) (.jump 0 []))))))))))) (.jump
  0 [])))))))))))))))) (.jump 1 [(.var 2)]))) (.jump 1 [(.var 1)])))] (.jump 0 [(.var 0)])))))))
  (.let2 (.add .w64) (.var 9) (.imm 368) (.load 8 (.var 0) (.let2 (.add .w64) (.var 11) (.imm 624)
  (.load 8 (.var 0) (.group [(.group [(.let2 (.add .w64) (.var 15) (.imm 616) (.load 8 (.var 0)
  (.group [(.let2 (.cmp .ult .w64) (.var 1) (.var 13) (.jnz (.var 0) (.let2 (.cmp .ult .w64) (.var
  1) (.var 14) (.jnz (.var 0) (.group [(.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64)
  (.var 11) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 6) (.imm 1)
  (.jump 1 [(.var 1), (.var 0)]))))))] (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64)
  (.var 18) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var
  0) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 9) (.var
  0) (.let2 (.add .w64) (.var 26) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1
  (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var
  0) (.jnz (.var 0) (.let2 (.add .w64) (.var 34) (.imm 384) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 36) (.imm 624) (.store 8 (.var 19) (.var 0) (.let2 (.mul .w64) (.var 19) (.imm 4) (.let2
  (.add .w64) (.var 2) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 41)
  (.imm 632) (.store 8 (.var 1) (.var 0) (.ret [(.var 24)]))))))))))) (.jump 0 [])))))))))) (.jump
  0 [])))))))) (.jump 3 []))) (.jump 3 [])))] (.jump 0 [(.var 0), (.imm 0)]))))] (.let2 (.cmp .ult
  .w64) (.var 1) (.var 9) (.jnz (.var 0) (.let2 (.cmp .ult .w64) (.var 1) (.var 10) (.jnz (.var 0)
  (.group [(.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 7) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 6) (.imm 1) (.jump 2 [(.var 1), (.var
  0)]))))))] (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0) (.load 4
  (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 9) (.var 0) (.let2 (.add .w64) (.var
  22) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1)
  (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2
  (.add .w64) (.var 30) (.imm 384) (.load 8 (.var 0) (.let2 (.add .w64) (.var 32) (.imm 624)
  (.store 8 (.var 19) (.var 0) (.let2 (.mul .w64) (.var 19) (.imm 4) (.let2 (.add .w64) (.var 2)
  (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 37) (.imm 632) (.store 8
  (.var 1) (.var 0) (.ret [(.var 24)]))))))))))) (.jump 0 [])))))))))) (.jump 0 [])))))))) (.jump
  0 []))) (.jump 0 []))))] (.jump 0 [(.var 0), (.imm 0)])))))))))))))))))

theorem ok_182 : UTblOkAt kissatModule kissatSigs 0 182 (.leaf uf_182) :=
  utbl_leaf_of_src (localIdx := 0) mem_of_Decide rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_next_random_decision_level` (id 183, `Src.Decide[1]`). -/
@[expose] def uf_183 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 776) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.ret [(.imm 18446744073709551615)]) (.let2 (.add .w64) (.var 4) (.imm 552)
  (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm
  18446744073709551615)]) (.let2 (.add .w64) (.var 7) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp
  .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 18446744073709551615)]) (.call 37 [(.var
  10)] (.call 35 [(.var 10), (.imm 56)] (.call 35 [(.var 11), (.imm 62)] (.group [(.group [(.let2
  (.add .w64) (.var 14) (.imm 64) (.load 8 (.var 0) (.let2 (.add .w64) (.var 16) (.imm 800) (.load
  8 (.var 0) (.group [(.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 1) (.jnz (.var 0) (.call 34
  [(.var 21)] (.let2D .urem (.var 0) (.var 19) (.group [(.let2 (.add .w64) (.var 3) (.imm 1)
  (.jump 1 [(.var 0)]))] (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0)
  (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 6) (.var 0) (.let2 (.add
  .w64) (.var 14) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32)
  (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var
  0) (.ret [(.var 13)]) (.jump 0 [])))))))))) (.jump 0 [])))))))))) (.ret [(.imm
  18446744073709551615)])))] (.jump 0 [(.imm 0)]))] (.let2 (.cmp .ult .w64) (.var 15) (.imm 4096)
  (.jnz (.var 0) (.let2 (.mul .w64) (.var 16) (.imm 4) (.let2 (.add .w64) (.var 0) (.imm 16)
  (.jump 0 [(.var 0)]))) (.jump 0 [(.imm 16384)]))))))))] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 14) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64)
  (.var 0) (.var 15) (.jnz (.var 0) (.ret [(.imm 18446744073709551615)]) (.call 35 [(.var 17),
  (.imm 58)] (.let2 (.add .w64) (.var 18) (.imm 336) (.load 8 (.var 0) (.let2 (.cmp .ult .w64)
  (.var 0) (.var 2) (.jnz (.var 0) (.ret [(.imm 18446744073709551615)]) (.call 35 [(.var 21),
  (.imm 60)] (.let2 (.add .w64) (.var 0) (.imm 1) (.call 36 [(.var 23), (.imm 60), (.var 0)]
  (.group [(.call 11 [(.var 0)] (.call 5 [(.imm 4621819117588971520), (.var 0)] (.call 9 [(.var
  0)] (.group [(.call 5 [(.imm 4647503709213818880), (.var 3)] (.call 9 [(.var 0)] (.call 36
  [(.var 30), (.imm 56), (.var 2)] (.let2 (.add .w64) (.var 30) (.imm 336) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 0) (.var 2) (.call 36 [(.var 33), (.imm 58), (.var 0)] (.jump 2 [(.var
  5)]))))))))] (.let2 (.cmp .ult .w64) (.var 0) (.imm 10) (.jnz (.var 0) (.jump 0 [(.imm 10)])
  (.jump 0 [(.var 1)])))))))] (.let1 (.not .w64) (.imm 0) (.let2 (.sub .w64) (.var 0) (.imm 9)
  (.let2 (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let1 (.not .w64) (.imm 0) (.jump 0
  [(.var 0)])) (.let2 (.add .w64) (.var 3) (.imm 9) (.jump 0 [(.var 0)]))))))))))))))))))) (.jump
  0 [(.var 1)]))))] (.let2 (.add .w64) (.var 12) (.imm 336) (.load 8 (.var 0) (.let2 (.cmp .ugt
  .w64) (.var 0) (.var 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 15) (.imm 336) (.load 8 (.var 0)
  (.let2 (.sub .w64) (.var 0) (.var 5) (.group [(.call 36 [(.var 19), (.imm 56), (.var 0)] (.let2
  (.add .w64) (.var 19) (.imm 336) (.load 8 (.var 0) (.call 36 [(.var 21), (.imm 62), (.var 0)]
  (.jump 1 [(.var 2)])))))] (.let2 (.cmp .ugt .w64) (.var 7) (.var 0) (.jnz (.var 0) (.let2 (.sub
  .w64) (.var 8) (.var 1) (.jump 0 [(.var 0)])) (.jump 0 [(.imm 0)]))))))) (.jump 0 [(.var
  4)])))))))))))))))))))))

theorem ok_183 : UTblOkAt kissatModule kissatSigs 0 183 (.leaf uf_183) :=
  utbl_leaf_of_src (localIdx := 1) mem_of_Decide rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_next_random_decision` (id 184, `Src.Decide[2]`). -/
@[expose] def uf_184 : UFlat :=
  (.call 183 [(.var 0), (.imm 0)] (.ret [(.var 0)]))

theorem ok_184 : UTblOkAt kissatModule kissatSigs 0 184 (.leaf uf_184) :=
  utbl_leaf_of_src (localIdx := 2) mem_of_Decide rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_decide_core` (id 185, `Src.Decide[3]`). -/
@[expose] def uf_185 : UFlat :=
  (.call 184 [(.var 0)] (.group [(.let2 (.cmp .eq .w64) (.var 0) (.imm 18446744073709551615) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 3) (.imm 224) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 5) (.imm 392) (.load 8 (.var 0) (.let2 (.add .w64) (.var 7) (.imm 832) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 9) (.imm 840) (.load 8 (.var 0) (.let1 (.trunc .w8) (.imm 0)
  (.group [(.group [(.group [(.group [(.let2 (.add .w64) (.var 16) (.imm 160) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 19) (.imm 768) (.load 8 (.var 0)
  (.let2 (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.mul .w64)
  (.var 3) (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0) (.let2 (.add .w64) (.var 24) (.imm 144)
  (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 3) (.let2 (.mul .w64)
  (.var 8) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0) (.store 4 (.var 13) (.var 0) (.let2
  (.add .w64) (.var 29) (.imm 160) (.store 8 (.var 11) (.var 0) (.call 63 [(.var 30), (.var 14),
  (.imm 4294967295)] (.ret [(.imm 1)]))))))))))))))))))))] (.let1 (.trunc .w8) (.imm 0) (.let1
  (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .slt .w32) (.var 1)
  (.var 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 18) (.var 0)
  (.let1 (.trunc .w32) (.var 0) (.let2 .or (.var 0) (.imm 1) (.jump 0 [(.var 0)]))))) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 18) (.var 0) (.let1 (.trunc .w32) (.var 0)
  (.jump 0 [(.var 0)]))))))))))] (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1)
  (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2
  (.add .w64) (.var 13) (.var 16) (.load 1 (.var 0) (.jump 0 [(.var 0)]))) (.jump 0 [(.var
  4)])))))))] (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8
  .w32) (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var
  17) (.imm 552) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2
  (.add .w64) (.var 13) (.var 18) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8
  .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 19) (.var 24) (.load 1 (.var 0) (.jump 0 [(.var 0)]))) (.jump
  0 [(.var 13)])))))))) (.jump 0 [(.var 7)]))))) (.jump 0 [(.var 4)])))))))] (.let2 (.add .w64)
  (.var 12) (.imm 552) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 15) (.imm 560) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.lshr .w64) (.var 1) (.var 0) (.let2 .and (.var 0) (.imm 7) (.group [(.jump 1 [(.var
  0)])] (.let2 (.cmp .eq .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.let1 (.trunc .w8) (.imm 1)
  (.jump 0 [(.var 0)])) (.group [(.jump 1 [(.var 0)])] (.let2 (.cmp .eq .w64) (.var 1) (.imm 3)
  (.jnz (.var 0) (.let1 (.neg .w32) (.imm 1) (.let1 (.trunc .w8) (.var 0) (.jump 0 [(.var 0)])))
  (.jump 0 [(.var 10)])))))))))))) (.jump 0 [(.var 3)])))))))))))))))))] (.let2 (.cmp .eq .w64)
  (.var 0) (.imm 18446744073709551615) (.jnz (.var 0) (.call 182 [(.var 2)] (.jump 0 [(.var 0)]))
  (.jump 0 [(.var 1)])))))

theorem ok_185 : UTblOkAt kissatModule kissatSigs 0 185 (.leaf uf_185) :=
  utbl_leaf_of_src (localIdx := 3) mem_of_Decide rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_decide` (id 186, `Src.Decide[4]`). -/
@[expose] def uf_186 : UFlat :=
  (.call 185 [(.var 0)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let2 (.sub .w64) (.var 2) (.imm 2304) (.let2 (.mul .w64) (.imm 1) (.imm 8) (.let2 (.add .w64)
  (.var 1) (.var 0) (.load 8 (.var 0) (.group [(.let1 (.sext .w32 .w64) (.imm 56) (.let2 (.shl
  .w64) (.imm 1) (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let1 (.not .w64) (.var 0) (.let2
  .and (.var 4) (.var 0) (.let2 .and (.var 5) (.var 2) (.group [(.ret [(.imm 1)])] (.let2 (.cmp
  .ult .w64) (.var 0) (.var 3) (.jnz (.var 0) (.let2 (.mul .w64) (.imm 1) (.imm 8) (.let2 (.add
  .w64) (.var 12) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.let2 .or (.var 5) (.var 0)
  (.store 8 (.var 0) (.var 2) (.jump 0 [])))))) (.jump 0 []))))))))))] (.group [(.call 87 [(.var
  6)] (.let2 (.mul .w64) (.imm 1) (.imm 8) (.let2 (.add .w64) (.var 4) (.var 0) (.load 8 (.var 0)
  (.jump 1 [(.var 0)])))))] (.let2 (.mul .w64) (.imm 0) (.imm 8) (.let2 (.add .w64) (.var 4) (.var
  0) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 5563713847938078769) (.jnz (.var 0)
  (.jump 0 []) (.let1 (.sext .w32 .w64) (.imm 63) (.let2 (.lshr .w64) (.var 5) (.var 0) (.let2
  (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.jump 1 [(.var
  7)])))))))))))))))))))

theorem ok_186 : UTblOkAt kissatModule kissatSigs 0 186 (.leaf uf_186) :=
  utbl_leaf_of_src (localIdx := 4) mem_of_Decide rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_restarting` (id 187, `Src.Restart[0]`). -/
@[expose] def uf_187 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 3) (.imm 336) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 5) (.imm 720) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var
  0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 8) (.imm 552) (.load 8 (.var 0)
  (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 11) (.imm 328)
  (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 14) (.imm 328) (.store 8 (.imm 0) (.var 0) (.ret [(.imm 1)]))) (.ret [(.imm 0)])))))
  (.let2 (.add .w64) (.var 11) (.imm 736) (.load 8 (.var 0) (.let2 (.add .w64) (.var 13) (.imm
  752) (.load 8 (.var 0) (.let2 (.add .w64) (.var 15) (.imm 728) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 17) (.imm 744) (.load 8 (.var 0) (.group [(.jnz (.var 0) (.group [(.let2 (.add .w64)
  (.var 0) (.imm 9) (.call 11 [(.var 0)] (.call 9 [(.var 0)] (.group [(.let2 (.add .w64) (.var 25)
  (.imm 336) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.var 2) (.let2 (.add .w64) (.var 28)
  (.imm 720) (.store 8 (.var 1) (.var 0) (.ret [(.imm 1)]))))))] (.let2 (.cmp .ult .w64) (.var 0)
  (.imm 1) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.var 1)])))))))] (.let2 (.add .w64)
  (.var 20) (.imm 712) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.imm 1000000000000)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 23) (.imm 712) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 0) (.imm 1) (.jump 0 [(.var 0)])))) (.jump 0 [(.imm 1000000000000)])))))) (.ret [(.imm
  0)]))] (.group [(.group [(.group [(.let2 (.cmp .eq .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.ret
  [(.imm 0)]) (.let2 (.cmp .eq .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 5
  [(.imm 4607632778762754458), (.var 4)] (.call 5 [(.var 0), (.var 4)] (.call 5 [(.var 8), (.var
  4)] (.let2 (.cmp .ule .w64) (.var 1) (.var 0) (.jump 3 [(.var 0)])))))))))] (.let2 (.cmp .eq
  .w64) (.var 5) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 4607182418800017408)]) (.call 4 [(.imm
  4607182418800017408), (.var 6)] (.jump 0 [(.var 0)])))))] (.let2 (.cmp .eq .w64) (.var 6) (.imm
  0) (.jnz (.var 0) (.jump 0 [(.imm 4607182418800017408)]) (.call 4 [(.imm 4607182418800017408),
  (.var 7)] (.jump 0 [(.var 0)])))))] (.let2 (.cmp .eq .w64) (.var 6) (.imm 0) (.jnz (.var 0)
  (.let2 (.cmp .eq .w64) (.var 5) (.imm 0) (.jnz (.var 0) (.call 5 [(.imm 4607632778762754458),
  (.var 2)] (.let2 (.cmp .ule .w64) (.var 0) (.var 5) (.jump 1 [(.var 0)]))) (.jump 0 []))) (.jump
  0 [])))))))))))))))))))))))))))

theorem ok_187 : UTblOkAt kissatModule kissatSigs 0 187 (.leaf uf_187) :=
  utbl_leaf_of_src (localIdx := 0) mem_of_Restart rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_lucky_order` (id 195, `Src.Lucky[0]`). -/
@[expose] def uf_195 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 776) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 768)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 4) (.imm 872) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 6) (.imm 864) (.load 8 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 896) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 10) (.imm 912) (.load 8 (.var 0) (.group [(.jnz (.var 1) (.group
  [(.let2 (.cmp .ult .w64) (.var 0) (.var 1) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4)
  (.let2 (.add .w64) (.var 11) (.var 0) (.let2 (.add .w64) (.imm 1) (.var 3) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 10) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0)
  (.var 4) (.let2 (.add .w64) (.var 7) (.imm 1) (.jump 0 [(.var 0)]))))))))) (.let2 (.add .w64)
  (.imm 1) (.var 2) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 7) (.jnz (.var 0) (.let2 (.mul
  .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 11) (.var 0) (.load 4 (.var 0) (.group [(.jump
  1 [(.var 1), (.var 0)])] (.let2 .or (.imm 2147483648) (.imm 1073741824) (.let2 .and (.var 1)
  (.var 0) (.let2 .or (.imm 2147483648) (.imm 1073741824) (.let2 (.cmp .eq .w32) (.var 1) (.var 0)
  (.jnz (.var 0) (.let2 .and (.var 4) (.imm 1073741823) (.let1 .id (.var 0) (.group [(.jump 1
  [(.var 1), (.var 0)])] (.group [(.let2 (.add .w64) (.var 10) (.imm 1) (.jump 1 [(.var 12), (.var
  0)]))] (.let2 (.cmp .ule .w64) (.var 0) (.var 25) (.jnz (.var 0) (.let2 (.add .w64) (.var 11)
  (.imm 1) (.let2 (.add .w64) (.var 0) (.var 2) (.let2 (.cmp .ule .w64) (.var 0) (.var 20) (.jnz
  (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 30) (.jnz (.var 0) (.let2 (.mul .w64)
  (.var 1) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.store 4 (.imm 2147483647) (.var 0)
  (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0)]))))) (.group [(.let2 (.cmp .ult .w64)
  (.var 0) (.var 7) (.jnz (.var 0) (.let2 (.add .w64) (.var 18) (.imm 1) (.let2 (.add .w64) (.var
  0) (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0) (.load 4
  (.var 0) (.group [(.let2 (.add .w64) (.var 6) (.imm 1) (.jump 1 [(.var 0)]))] (.let1 .id (.var
  0) (.let2 (.cmp .ult .w64) (.var 0) (.var 39) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 38) (.var 0) (.let1 (.trunc .w32) (.var 11)
  (.store 4 (.var 0) (.var 1) (.jump 0 [])))))) (.jump 0 [])))))))))) (.group [(.let2 (.cmp .ult
  .w64) (.var 0) (.var 24) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64)
  (.var 34) (.var 0) (.load 4 (.var 0) (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64)
  (.var 37) (.var 0) (.group [(.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 7) (.imm 1)
  (.jump 1 [(.var 0)])))] (.let1 .id (.var 2) (.let2 (.cmp .ult .w64) (.var 0) (.var 41) (.jnz
  (.var 0) (.let1 .id (.var 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 40)
  (.var 0) (.load 4 (.var 0) (.jump 0 [(.var 0)]))))) (.jump 0 [(.imm 2147483647)]))))))))))
  (.let2 (.add .w64) (.var 20) (.imm 1) (.let2 (.add .w64) (.var 0) (.var 11) (.jump 4 [(.var 3),
  (.var 0)])))))] (.jump 0 [(.imm 0)]))))] (.jump 0 [(.imm 0)]))))] (.jump 0 [(.imm 0)])) (.jump 0
  []))))) (.jump 0 []))))))) (.let2 (.add .w64) (.var 8) (.imm 1) (.group [(.let2 (.cmp .ult .w64)
  (.var 0) (.var 17) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var
  21) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 2147483648) (.let2 (.cmp .eq .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 6) (.imm 1) (.jump 0 [(.var 0)]))
  (.jump 1 [(.var 17), (.var 6)]))))))) (.jump 1 [(.var 12), (.var 1)])))] (.jump 0 [(.var
  0)])))))))))))) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 19) (.jnz (.var 0) (.let2 (.mul
  .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2
  (.add .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0)]))))) (.group [(.let2 (.cmp .ult .w64) (.var 1)
  (.var 10) (.jnz (.var 0) (.let2 (.mul .w64) (.var 2) (.imm 4) (.let2 (.add .w64) (.var 20) (.var
  0) (.load 4 (.var 0) (.group [(.let2 (.add .w64) (.var 6) (.imm 1) (.jump 1 [(.var 0), (.var
  1)]))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 27) (.jnz (.var 0) (.let1 .id
  (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0) (.load 4
  (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.cmp .ult .w64) (.var
  11) (.var 33) (.jnz (.var 0) (.let1 .id (.var 8) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 30) (.var 0) (.store 4 (.imm 1) (.var 0) (.let2 (.mul .w64) (.var 15) (.imm 4)
  (.let2 (.add .w64) (.var 34) (.var 0) (.store 4 (.var 13) (.var 0) (.let2 (.add .w64) (.var 17)
  (.imm 1) (.jump 0 [(.var 0)]))))))))) (.jump 0 [(.var 12)]))) (.jump 0 [(.var 11)]))))))) (.jump
  0 [(.var 6)])))))))) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 25) (.jnz (.var 0) (.group
  [(.let2 (.add .w64) (.var 2) (.imm 1) (.jump 1 [(.var 1), (.var 0)]))] (.let2 (.mul .w64) (.var
  1) (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var
  0) (.imm 0) (.jnz (.var 0) (.let2 (.cmp .ult .w64) (.var 6) (.var 30) (.jnz (.var 0) (.let2
  (.mul .w64) (.var 7) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.let1 (.trunc .w32) (.var
  8) (.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 10) (.imm 1) (.jump 0 [(.var 0)]))))))
  (.jump 0 [(.var 7)]))) (.jump 0 [(.var 6)]))))))) (.ret [(.var 2)])))] (.jump 0 [(.var 1), (.imm
  0)]))))] (.jump 0 [(.imm 0), (.imm 0)]))))] (.jump 0 [(.imm 0)]))))] (.jump 0 [(.var 2), (.var
  0)])))))] (.jump 0 [(.imm 0)])) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 13) (.jnz (.var
  0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 11) (.var 0) (.let1 (.trunc
  .w32) (.var 3) (.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 4) (.imm 1) (.jump 0 [(.var
  0)])))))) (.ret [(.var 14)])))] (.jump 0 [(.imm 0)])))] (.let2 (.cmp .ugt .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.let2 (.add .w64) (.var 13) (.imm 904) (.load 8 (.var 0) (.let2 (.cmp .ule
  .w64) (.var 3) (.var 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 8) (.var 0) (.load 4 (.var 0) (.group [(.jump 1
  [(.var 1), (.var 0)])] (.let2 .or (.imm 2147483648) (.imm 1073741824) (.let2 .or (.var 0) (.imm
  536870912) (.let2 .and (.var 2) (.var 0) (.let2 .or (.imm 2147483648) (.imm 536870912) (.let2
  (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 .and (.var 5) (.imm 536870911) (.let1
  .id (.var 0) (.group [(.jump 1 [(.var 0), (.var 1)])] (.let2 (.cmp .ule .w64) (.var 0) (.var 23)
  (.jnz (.var 0) (.let2 (.add .w64) (.imm 1) (.var 1) (.let2 (.cmp .ule .w64) (.var 0) (.var 17)
  (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)])))) (.jump 0 [(.imm 0)])))))) (.jump 0
  [(.imm 0), (.imm 0)])))))))))))) (.jump 0 [(.imm 0), (.imm 0)]))))) (.jump 0 [(.imm 0), (.imm
  0)]))))))))))))))))

theorem ok_195 : UTblOkAt kissatModule kissatSigs 0 195 (.leaf uf_195) :=
  utbl_leaf_of_src (localIdx := 0) mem_of_Lucky rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_lucky_scan` (id 196, `Src.Lucky[1]`). -/
@[expose] def uf_196 : UFlat :=
  (.let2 (.add .w64) (.var 2) (.imm 776) (.load 8 (.var 0) (.call 195 [(.var 4)] (.let2 (.add
  .w64) (.var 5) (.imm 64) (.load 8 (.var 0) (.let2 (.add .w64) (.var 7) (.imm 800) (.load 8 (.var
  0) (.let2 (.add .w64) (.var 9) (.imm 832) (.load 8 (.var 0) (.let2 (.add .w64) (.var 11) (.imm
  840) (.load 8 (.var 0) (.let2 (.add .w64) (.var 13) (.imm 872) (.load 8 (.var 0) (.group [(.let2
  (.cmp .ult .w64) (.var 0) (.var 11) (.jnz (.var 0) (.group [(.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 4) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.group [(.let2 (.add
  .w64) (.var 6) (.imm 1) (.jump 2 [(.var 0)]))] (.let2 (.cmp .ult .w64) (.var 0) (.var 18) (.jnz
  (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.load 4
  (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 7) (.var 0) (.let2 (.add .w64) (.var
  23) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1)
  (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2
  (.add .w64) (.var 36) (.imm 168) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.call 66 [(.var 39), (.imm 0)] (.ret [(.imm 2)])) (.let2 (.add .w64) (.var 39)
  (.imm 168) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 42)
  (.imm 168) (.store 8 (.var 1) (.var 0) (.group [(.let2 (.add .w64) (.var 44) (.imm 160) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 47) (.imm 768) (.load 8
  (.var 0) (.let2 (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.call 66 [(.var 50), (.imm
  0)] (.ret [(.imm 0)])) (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 40) (.var
  0) (.let2 (.add .w64) (.var 52) (.imm 144) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0)
  (.store 4 (.var 0) (.var 3) (.let2 (.mul .w64) (.var 8) (.imm 4) (.let2 (.add .w64) (.var 43)
  (.var 0) (.store 4 (.var 13) (.var 0) (.let2 (.add .w64) (.var 57) (.imm 160) (.store 8 (.var
  11) (.var 0) (.call 63 [(.var 58), (.var 14), (.imm 4294967295)] (.call 119 [(.var 58)] (.let2
  (.cmp .eq .w64) (.var 0) (.imm 2) (.jnz (.var 0) (.call 66 [(.var 60), (.imm 0)] (.ret [(.imm
  2)])) (.group [(.jump 2 [])] (.let2 (.cmp .eq .w64) (.var 1) (.imm 1) (.jnz (.var 0) (.group
  [(.jump 1 [(.var 0)])] (.let2 (.add .w64) (.var 61) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp
  .ugt .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.let2 (.add .w64) (.var 64) (.imm 160) (.load 8
  (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.call 66 [(.var 67), (.var 0)] (.let2 (.add .w64)
  (.var 67) (.imm 168) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.call 66 [(.var 70), (.imm 0)] (.ret [(.imm 2)])) (.let2 (.add .w64) (.var 70) (.imm 168)
  (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 73) (.imm 168)
  (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 74) (.imm 160) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 77) (.imm 768) (.load 8 (.var 0) (.let2
  (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.call 66 [(.var 80), (.imm 0)] (.ret [(.imm
  0)])) (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 70) (.var 0) (.let2 (.add
  .w64) (.var 82) (.imm 144) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0)
  (.var 3) (.let2 (.mul .w64) (.var 8) (.imm 4) (.let2 (.add .w64) (.var 73) (.var 0) (.let2 .xor
  (.var 43) (.imm 1) (.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 88) (.imm 160) (.store 8
  (.var 12) (.var 0) (.let2 .xor (.var 45) (.imm 1) (.call 63 [(.var 90), (.var 0), (.imm
  4294967295)] (.call 119 [(.var 90)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 2) (.jnz (.var 0)
  (.call 66 [(.var 92), (.imm 0)] (.ret [(.imm 2)])) (.let2 (.cmp .eq .w64) (.var 1) (.imm 1)
  (.jnz (.var 0) (.call 66 [(.var 93), (.imm 0)] (.ret [(.imm 0)])) (.jump 0 [(.var
  16)])))))))))))))))))))))))))))))))))))))))) (.call 181 [(.var 64)] (.let2 (.cmp .eq .w64) (.var
  0) (.imm 20) (.jnz (.var 0) (.ret [(.imm 20)]) (.let2 (.cmp .ne .w64) (.var 1) (.imm 1) (.jnz
  (.var 0) (.call 66 [(.var 67), (.imm 0)] (.ret [(.imm 2)])) (.call 119 [(.var 67)] (.let2 (.cmp
  .eq .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.let2 (.add .w64) (.var 69) (.imm 1024) (.store 8
  (.imm 1) (.var 0) (.ret [(.imm 20)]))) (.let2 (.cmp .eq .w64) (.var 1) (.imm 2) (.jnz (.var 0)
  (.call 66 [(.var 70), (.imm 0)] (.ret [(.imm 2)])) (.jump 0 [(.var 23)])))))))))))))))) (.jump 0
  [(.var 14)]))))))))))))))))))))))))))] (.jnz (.var 42) (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.shl .w64) (.var 22) (.var 0) (.let1 (.trunc .w32) (.var 0) (.jump 0 [(.var 0)])))) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 22) (.var 0) (.let1 (.trunc .w32) (.var 0)
  (.let2 .or (.var 0) (.imm 1) (.jump 0 [(.var 0)])))))))))))))))) (.jump 0 [])))))))))) (.jump 0
  []))))))) (.jump 0 []))))))))] (.jnz (.var 15) (.jump 0 [(.var 1)]) (.let2 (.sub .w64) (.var 12)
  (.imm 1) (.let2 (.sub .w64) (.var 0) (.var 2) (.jump 0 [(.var 0)]))))) (.ret [(.imm 10)])))]
  (.jump 0 [(.imm 0)])))))))))))))))

theorem ok_196 : UTblOkAt kissatModule kissatSigs 0 196 (.leaf uf_196) :=
  utbl_leaf_of_src (localIdx := 1) mem_of_Lucky rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_lucky_polar` (id 197, `Src.Lucky[2]`). -/
@[expose] def uf_197 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 776) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 4) (.imm 64) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 6) (.imm 800) (.load 8 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 112)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 10) (.imm 104) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 12) (.imm 120) (.load 8 (.var 0) (.group [(.group [(.group [(.group [(.group [(.ret [(.var
  0)])] (.jnz (.var 2) (.jump 0 [(.imm 2)]) (.jump 0 [(.imm 1)])))] (.jnz (.var 2) (.jnz (.var 1)
  (.ret [(.imm 0)]) (.jump 0 [])) (.jump 0 [])))] (.let2 (.cmp .ult .w64) (.var 0) (.var 18) (.jnz
  (.var 0) (.group [(.group [(.let2 (.add .w64) (.var 3) (.imm 1) (.jump 3 [(.var 2), (.var 1),
  (.var 0)]))] (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0) (.load 4
  (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 7) (.var 0) (.let2 (.add .w64) (.var
  22) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1)
  (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 15) (.var 0) (.let2 .or (.var 0) (.imm 1)
  (.let1 (.trunc .w32) (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl
  .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 30) (.var
  0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 .id (.var 7) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 38) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0)
  (.group [(.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 36) (.var 0) (.let1 (.trunc
  .w32) (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1)
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 50) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 0) (.let1 .id (.var 7) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl
  .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 58) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.group [(.jump 2
  [(.var 21), (.var 1)])] (.let2 (.add .w64) (.var 73) (.imm 56) (.load 8 (.var 0) (.let2 (.cmp
  .ule .w64) (.var 10) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 76) (.imm 56) (.load 8
  (.var 0) (.let2 (.sub .w64) (.var 0) (.var 13) (.let2 (.cmp .ule .w64) (.var 6) (.var 0) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 15) (.var 7) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var
  2) (.jnz (.var 0) (.jnz (.var 2) (.jump 1 [(.var 2), (.var 1)]) (.let2 (.mul .w64) (.var 1)
  (.imm 4) (.let2 (.add .w64) (.var 71) (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [(.var 1),
  (.var 0)])] (.let2 .and (.var 0) (.imm 2147483648) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0)
  (.jnz (.var 0) (.let2 .and (.var 2) (.imm 2147483647) (.group [(.let2 (.add .w64) (.var 8) (.imm
  1) (.jump 1 [(.var 1), (.var 0)]))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var
  87) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 87) (.var 0) (.load 1 (.var 0)
  (.group [(.jump 1 [(.var 0)])] (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1)
  (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .slt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump
  0 [(.imm 1)]) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 5) (.let1 (.sext .w8
  .w32) (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 .and (.var 13)
  (.imm 1) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0
  [(.var 23)])))) (.jump 0 [(.var 21)]))))))))))))))) (.jump 0 [(.var 10)])))))) (.let2 (.add
  .w64) (.var 6) (.imm 2) (.jump 0 [(.var 8), (.var 0)])))))))))) (.jump 1 [(.var 2), (.var
  1)])))] (.jump 0 [(.var 62), (.var 16)]))) (.jump 0 [(.var 61), (.var 15)])))))) (.jump 0 [(.var
  57), (.var 11)]))))))))))))))))))))))))] (.let2 (.add .w64) (.var 53) (.imm 56) (.load 8 (.var
  0) (.let2 (.cmp .ule .w64) (.var 10) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 56) (.imm
  56) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.var 13) (.let2 (.cmp .ule .w64) (.var 6)
  (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 15) (.var 7) (.group [(.let2 (.cmp .ult .w64)
  (.var 0) (.var 2) (.jnz (.var 0) (.jnz (.var 2) (.jump 1 [(.var 2), (.var 1)]) (.let2 (.mul
  .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 51) (.var 0) (.load 4 (.var 0) (.group [(.jump
  1 [(.var 1), (.var 0)])] (.let2 .and (.var 0) (.imm 2147483648) (.let2 (.cmp .ne .w32) (.var 0)
  (.imm 0) (.jnz (.var 0) (.let2 .and (.var 2) (.imm 2147483647) (.group [(.let2 (.add .w64) (.var
  8) (.imm 1) (.jump 1 [(.var 1), (.var 0)]))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var
  0) (.var 67) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 67) (.var 0) (.load 1
  (.var 0) (.group [(.jump 1 [(.var 0)])] (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32)
  (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .slt .w32) (.var 1) (.var 0) (.jnz (.var
  0) (.jump 0 [(.imm 1)]) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 5) (.let1
  (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 .and
  (.var 13) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 1)])
  (.jump 0 [(.var 23)])))) (.jump 0 [(.var 21)]))))))))))))))) (.jump 0 [(.var 10)])))))) (.let2
  (.add .w64) (.var 6) (.imm 2) (.jump 0 [(.var 8), (.var 0)])))))))))) (.jump 1 [(.var 2), (.var
  1)])))] (.jump 0 [(.var 43), (.var 16)]))) (.jump 0 [(.var 42), (.var 15)])))))) (.jump 0 [(.var
  38), (.var 11)]))))))))))))))))))))))))) (.jump 0 [(.var 16), (.var 15)])))))))))) (.jump 0
  [(.var 8), (.var 7)]))))))))] (.jnz (.var 3) (.jnz (.var 2) (.jump 1 []) (.jump 0 [])) (.jump 0
  []))) (.jump 0 []))))] (.jump 0 [(.var 2), (.var 1), (.imm 0)]))] (.group [(.let2 (.add .w64)
  (.var 17) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0)
  (.group [(.let1 (.trunc .w32) (.var 3) (.call 39 [(.var 21), (.var 0)] (.let1 .id (.var 0)
  (.group [(.let2 (.cmp .ule .w64) (.var 2) (.var 8) (.jnz (.var 0) (.jump 3 [(.var 2), (.var 1),
  (.var 9)]) (.jump 2 [(.var 2), (.var 1), (.var 3)])))] (.let2 (.add .w64) (.var 6) (.imm 3)
  (.let2 (.add .w64) (.var 24) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 2) (.var
  0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 10) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0)
  (.load 4 (.var 0) (.let2 (.add .w64) (.var 13) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 22) (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [(.var 1), (.var 0)])]
  (.let2 .and (.var 4) (.imm 524288) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0)
  (.let2 .and (.var 6) (.imm 4194304) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0)
  (.let2 (.cmp .uge .w32) (.var 4) (.imm 3) (.jnz (.var 0) (.let2 (.add .w64) (.var 22) (.imm 3)
  (.let1 .id (.var 6) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 42) (.imm 48)
  (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 2) (.var 0) (.jnz (.var 0) (.group [(.group
  [(.jump 2 [(.var 1), (.var 0)])] (.jnz (.var 3) (.jump 0 [(.var 34), (.var 33)]) (.group
  [(.group [(.jump 2 [(.var 1), (.var 0)])] (.jnz (.var 2) (.jump 0 [(.var 34)]) (.jump 0 [(.imm
  1)])))] (.jnz (.var 2) (.jump 0 [(.var 34)]) (.jump 0 [(.imm 1)])))))] (.group [(.let2 (.cmp
  .ult .w32) (.var 0) (.var 14) (.jnz (.var 0) (.let2 (.add .w64) (.var 32) (.imm 3) (.let1 .id
  (.var 2) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 43) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.add .w32) (.var 10) (.imm 1) (.jump
  1 [(.var 2), (.var 1), (.var 0)]))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var
  52) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 52) (.var 0) (.load 1 (.var 0)
  (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1)
  (.let2 (.cmp .sgt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 2 [(.imm 1), (.var 18), (.var
  17), (.var 16)]) (.group [(.jump 1 [(.imm 0), (.var 1), (.var 0)])] (.let1 (.trunc .w8) (.imm 0)
  (.let1 (.sext .w8 .w32) (.var 5) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sge .w32) (.var
  1) (.var 0) (.jnz (.var 0) (.group [(.jump 1 [(.var 1), (.var 0)])] (.let2 .and (.var 13) (.imm
  1) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 1), (.var 23)])
  (.jump 0 [(.var 24), (.imm 1)]))))) (.jump 0 [(.var 22), (.var 21)]))))))))))))))) (.jump 0
  [(.imm 0), (.var 11), (.var 10)]))))))))))) (.jump 1 [(.imm 0), (.var 3), (.var 2), (.var
  1)])))] (.jump 0 [(.imm 0), (.imm 0), (.imm 0)]))) (.jump 0 [(.var 30), (.var 29)]))))))))
  (.jump 0 [(.var 24), (.var 23)]))) (.jump 0 [(.var 23), (.var 22)])))) (.jump 0 [(.var 21),
  (.var 20)])))))))))))) (.jump 0 [(.var 12), (.var 11)]))))))))))] (.jnz (.var 5) (.jnz (.var 4)
  (.jump 2 [(.var 5), (.var 4), (.var 3)]) (.jump 0 [])) (.jump 0 []))) (.jump 1 [(.var 5), (.var
  4), (.var 3)])))))] (.jump 0 [(.imm 0), (.imm 0), (.imm 0)])))))))))))))))))

theorem ok_197 : UTblOkAt kissatModule kissatSigs 0 197 (.leaf uf_197) :=
  utbl_leaf_of_src (localIdx := 2) mem_of_Lucky rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_lucky` (id 198, `Src.Lucky[3]`). -/
@[expose] def uf_198 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.let2 (.add .w64) (.var 3) (.imm 520) (.store 8 (.imm 0) (.var 0) (.ret
  [(.imm 20)]))) (.group [(.group [(.let2 (.add .w64) (.var 3) (.imm 520) (.store 8 (.imm 1) (.var
  0) (.call 197 [(.var 4)] (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.cmp
  .eq .w64) (.var 1) (.imm 1) (.let2 (.add .w64) (.var 7) (.imm 64) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 9) (.imm 800) (.load 8 (.var 0) (.let2 (.add .w64) (.var 11) (.imm 832) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 13) (.imm 840) (.load 8 (.var 0) (.group [(.let2 (.add .w64)
  (.var 16) (.imm 776) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0)
  (.group [(.let2 (.add .w64) (.var 3) (.imm 1) (.jump 1 [(.var 0)]))] (.let2 (.mul .w64) (.var 3)
  (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1)
  (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.shl .w64) (.var 9) (.var 0) (.let2 (.add .w64) (.var 17) (.var 0) (.load 1 (.var 0) (.let1
  (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2
  (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 32) (.imm 168) (.load
  8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 66 [(.var 35), (.imm
  0)] (.let2 (.add .w64) (.var 35) (.imm 520) (.store 8 (.imm 0) (.var 0) (.ret [(.imm 2)]))))
  (.let2 (.add .w64) (.var 35) (.imm 168) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1)
  (.let2 (.add .w64) (.var 38) (.imm 168) (.store 8 (.var 1) (.var 0) (.group [(.let2 (.add .w64)
  (.var 40) (.imm 160) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64)
  (.var 43) (.imm 768) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0)
  (.call 66 [(.var 46), (.imm 0)] (.let2 (.add .w64) (.var 46) (.imm 520) (.store 8 (.imm 0) (.var
  0) (.ret [(.imm 0)])))) (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 34) (.var
  0) (.let2 (.add .w64) (.var 48) (.imm 144) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0)
  (.store 4 (.var 0) (.var 3) (.let2 (.mul .w64) (.var 8) (.imm 4) (.let2 (.add .w64) (.var 37)
  (.var 0) (.store 4 (.var 13) (.var 0) (.let2 (.add .w64) (.var 53) (.imm 160) (.store 8 (.var
  11) (.var 0) (.call 63 [(.var 54), (.var 14), (.imm 4294967295)] (.call 119 [(.var 54)] (.let2
  (.cmp .eq .w64) (.var 0) (.imm 2) (.jnz (.var 0) (.call 66 [(.var 56), (.imm 0)] (.let2 (.add
  .w64) (.var 56) (.imm 520) (.store 8 (.imm 0) (.var 0) (.ret [(.imm 2)])))) (.let2 (.cmp .eq
  .w64) (.var 1) (.imm 1) (.jnz (.var 0) (.call 66 [(.var 57), (.imm 0)] (.let2 (.add .w64) (.var
  57) (.imm 520) (.store 8 (.imm 0) (.var 0) (.ret [(.imm 0)])))) (.jump 1
  [])))))))))))))))))))))))))] (.jnz (.var 32) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl
  .w64) (.var 24) (.var 0) (.let1 (.trunc .w32) (.var 0) (.jump 0 [(.var 0)])))) (.let1 (.sext
  .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 24) (.var 0) (.let1 (.trunc .w32) (.var 0) (.let2
  .or (.var 0) (.imm 1) (.jump 0 [(.var 0)])))))))))))))))) (.jump 0 [])))))))))) (.jump 0
  [])))))))) (.let2 (.add .w64) (.var 19) (.imm 520) (.store 8 (.imm 0) (.var 0) (.ret [(.imm
  10)])))))))] (.jump 0 [(.imm 0)]))))))))))) (.call 196 [(.var 6), (.imm 0), (.imm 1)] (.group
  [(.group [(.group [(.let2 (.add .w64) (.var 10) (.imm 520) (.store 8 (.imm 0) (.var 0) (.ret
  [(.var 1)])))] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 196 [(.var 10),
  (.imm 1), (.imm 0)] (.jump 0 [(.var 0)])) (.jump 0 [(.var 1)]))))] (.let2 (.cmp .eq .w64) (.var
  0) (.imm 0) (.jnz (.var 0) (.call 196 [(.var 9), (.imm 0), (.imm 0)] (.jump 0 [(.var 0)]))
  (.jump 0 [(.var 1)]))))] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 196
  [(.var 8), (.imm 1), (.imm 1)] (.jump 0 [(.var 0)])) (.jump 0 [(.var 1)]))))))))))] (.let2 (.add
  .w64) (.var 3) (.imm 152) (.load 8 (.var 0) (.let2 (.add .w64) (.var 5) (.imm 144) (.load 8
  (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0) (.call 119 [(.var 8)] (.let2
  (.cmp .eq .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.let2 (.add .w64) (.var 10) (.imm 1024)
  (.store 8 (.imm 1) (.var 0) (.let2 (.add .w64) (.var 11) (.imm 520) (.store 8 (.imm 0) (.var 0)
  (.ret [(.imm 20)]))))) (.let2 (.cmp .eq .w64) (.var 1) (.imm 2) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 11) (.imm 520) (.store 8 (.imm 0) (.var 0) (.ret [(.imm 2)]))) (.jump 0 []))))))
  (.jump 0 []))))))))] (.let2 (.add .w64) (.var 3) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .ugt
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 66 [(.var 6), (.imm 0)] (.jump 0 [])) (.jump 0
  []))))))))))

theorem ok_198 : UTblOkAt kissatModule kissatSigs 0 198 (.leaf uf_198) :=
  utbl_leaf_of_src (localIdx := 3) mem_of_Lucky rfl rfl (by t_kernel_rfl)

end

end LeanQbe.T.Examples.Kissat.NvCdcl
