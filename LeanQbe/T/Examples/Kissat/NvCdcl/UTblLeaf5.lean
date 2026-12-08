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

/-- `UFlat` for `kissat_restarting` (id 195, `Src.Restart[0]`). -/
@[expose] def uf_195 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 3) (.imm 336) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 5) (.imm 720) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 8) (.imm 552) (.load 8 (.var 0) (.let2 (.cmp
  .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 11) (.imm 328) (.load 8 (.var
  0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 14) (.imm
  328) (.store 8 (.imm 0) (.var 0) (.ret [(.imm 1)]))) (.ret [(.imm 0)]))))) (.let2 (.add .w64)
  (.var 11) (.imm 736) (.load 8 (.var 0) (.let2 (.add .w64) (.var 13) (.imm 752) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 15) (.imm 728) (.load 8 (.var 0) (.let2 (.add .w64) (.var 17) (.imm 744)
  (.load 8 (.var 0) (.group [(.jnz (.var 0) (.group [(.let2 (.add .w64) (.var 0) (.imm 9) (.call 26
  [(.var 0)] (.group [(.let2 (.add .w64) (.var 24) (.imm 336) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 0) (.var 2) (.let2 (.add .w64) (.var 27) (.imm 720) (.store 8 (.var 1) (.var 0) (.ret
  [(.imm 1)]))))))] (.let2 (.cmp .ult .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.jump 0 [(.imm 1)])
  (.jump 0 [(.var 1)]))))))] (.let2 (.add .w64) (.var 20) (.imm 712) (.load 8 (.var 0) (.let2 (.cmp
  .ult .w64) (.var 0) (.imm 1000000000000) (.jnz (.var 0) (.let2 (.add .w64) (.var 23) (.imm 712)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.jump 0 [(.var 0)])))) (.jump 0 [(.imm
  1000000000000)])))))) (.ret [(.imm 0)]))] (.group [(.group [(.group [(.let2 (.cmp .eq .w64) (.var
  1) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .eq .w64) (.var 1) (.imm 0) (.jnz (.var
  0) (.ret [(.imm 0)]) (.call 5 [(.imm 4607632778762754458), (.var 4)] (.call 5 [(.var 0), (.var
  4)] (.call 5 [(.var 8), (.var 4)] (.let2 (.cmp .ule .w64) (.var 1) (.var 0) (.jump 3 [(.var
  0)])))))))))] (.let2 (.cmp .eq .w64) (.var 5) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm
  4607182418800017408)]) (.call 4 [(.imm 4607182418800017408), (.var 6)] (.jump 0 [(.var 0)])))))]
  (.let2 (.cmp .eq .w64) (.var 6) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 4607182418800017408)])
  (.call 4 [(.imm 4607182418800017408), (.var 7)] (.jump 0 [(.var 0)])))))] (.let2 (.cmp .eq .w64)
  (.var 6) (.imm 0) (.jnz (.var 0) (.let2 (.cmp .eq .w64) (.var 5) (.imm 0) (.jnz (.var 0) (.call 5
  [(.imm 4607632778762754458), (.var 2)] (.let2 (.cmp .ule .w64) (.var 0) (.var 5) (.jump 1 [(.var
  0)]))) (.jump 0 []))) (.jump 0 [])))))))))))))))))))))))))))

theorem ok_195 : UTblOkAt kissatModule kissatSigs 0 195 (.leaf uf_195) :=
  utbl_leaf_of_src (localIdx := 0) mem_of_Restart rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_lucky_order` (id 203, `Src.Lucky[0]`). -/
@[expose] def uf_203 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 776) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 768)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 4) (.imm 872) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 6) (.imm 864) (.load 8 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 896) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 10) (.imm 912) (.load 8 (.var 0) (.group [(.jnz (.var 1) (.group [(.let2
  (.cmp .ult .w64) (.var 0) (.var 1) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2
  (.add .w64) (.var 11) (.var 0) (.let2 (.add .w64) (.imm 1) (.var 3) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 10) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 4)
  (.let2 (.add .w64) (.var 7) (.imm 1) (.jump 0 [(.var 0)]))))))))) (.let2 (.add .w64) (.imm 1)
  (.var 2) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 7) (.jnz (.var 0) (.let2 (.mul .w64)
  (.var 1) (.imm 4) (.let2 (.add .w64) (.var 11) (.var 0) (.load 4 (.var 0) (.group [(.jump 1
  [(.var 1), (.var 0)])] (.let2 .or (.imm 2147483648) (.imm 1073741824) (.let2 .and (.var 1) (.var
  0) (.let2 .or (.imm 2147483648) (.imm 1073741824) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz
  (.var 0) (.let2 .and (.var 4) (.imm 1073741823) (.let1 .id (.var 0) (.group [(.jump 1 [(.var 1),
  (.var 0)])] (.group [(.let2 (.add .w64) (.var 10) (.imm 1) (.jump 1 [(.var 12), (.var 0)]))]
  (.let2 (.cmp .ule .w64) (.var 0) (.var 25) (.jnz (.var 0) (.let2 (.add .w64) (.var 11) (.imm 1)
  (.let2 (.add .w64) (.var 0) (.var 2) (.let2 (.cmp .ule .w64) (.var 0) (.var 20) (.jnz (.var 0)
  (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 30) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1)
  (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.store 4 (.imm 2147483647) (.var 0) (.let2 (.add
  .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0)]))))) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var
  7) (.jnz (.var 0) (.let2 (.add .w64) (.var 18) (.imm 1) (.let2 (.add .w64) (.var 0) (.var 2)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0) (.load 4 (.var 0)
  (.group [(.let2 (.add .w64) (.var 6) (.imm 1) (.jump 1 [(.var 0)]))] (.let1 .id (.var 0) (.let2
  (.cmp .ult .w64) (.var 0) (.var 39) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 38) (.var 0) (.let1 (.trunc .w32) (.var 11) (.store 4 (.var
  0) (.var 1) (.jump 0 [])))))) (.jump 0 [])))))))))) (.group [(.let2 (.cmp .ult .w64) (.var 0)
  (.var 24) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 34) (.var
  0) (.load 4 (.var 0) (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 37) (.var 0)
  (.group [(.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 7) (.imm 1) (.jump 1 [(.var 0)])))]
  (.let1 .id (.var 2) (.let2 (.cmp .ult .w64) (.var 0) (.var 41) (.jnz (.var 0) (.let1 .id (.var 4)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 40) (.var 0) (.load 4 (.var 0)
  (.jump 0 [(.var 0)]))))) (.jump 0 [(.imm 2147483647)])))))))))) (.let2 (.add .w64) (.var 20)
  (.imm 1) (.let2 (.add .w64) (.var 0) (.var 11) (.jump 4 [(.var 3), (.var 0)])))))] (.jump 0
  [(.imm 0)]))))] (.jump 0 [(.imm 0)]))))] (.jump 0 [(.imm 0)])) (.jump 0 []))))) (.jump 0
  []))))))) (.let2 (.add .w64) (.var 8) (.imm 1) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var
  17) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0)
  (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 2147483648) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 6) (.imm 1) (.jump 0 [(.var 0)])) (.jump 1 [(.var 17),
  (.var 6)]))))))) (.jump 1 [(.var 12), (.var 1)])))] (.jump 0 [(.var 0)])))))))))))) (.group
  [(.let2 (.cmp .ult .w64) (.var 0) (.var 19) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4)
  (.let2 (.add .w64) (.var 15) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 3)
  (.imm 1) (.jump 0 [(.var 0)]))))) (.group [(.let2 (.cmp .ult .w64) (.var 1) (.var 10) (.jnz (.var
  0) (.let2 (.mul .w64) (.var 2) (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0) (.load 4 (.var 0)
  (.group [(.let2 (.add .w64) (.var 6) (.imm 1) (.jump 1 [(.var 0), (.var 1)]))] (.let1 .id (.var
  0) (.let2 (.cmp .ult .w64) (.var 0) (.var 27) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq
  .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.cmp .ult .w64) (.var 11) (.var 33) (.jnz (.var 0)
  (.let1 .id (.var 8) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0)
  (.store 4 (.imm 1) (.var 0) (.let2 (.mul .w64) (.var 15) (.imm 4) (.let2 (.add .w64) (.var 34)
  (.var 0) (.store 4 (.var 13) (.var 0) (.let2 (.add .w64) (.var 17) (.imm 1) (.jump 0 [(.var
  0)]))))))))) (.jump 0 [(.var 12)]))) (.jump 0 [(.var 11)]))))))) (.jump 0 [(.var 6)]))))))))
  (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 25) (.jnz (.var 0) (.group [(.let2 (.add .w64)
  (.var 2) (.imm 1) (.jump 1 [(.var 1), (.var 0)]))] (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2
  (.add .w64) (.var 21) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let2 (.cmp .ult .w64) (.var 6) (.var 30) (.jnz (.var 0) (.let2 (.mul .w64) (.var 7)
  (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.let1 (.trunc .w32) (.var 8) (.store 4 (.var 0)
  (.var 1) (.let2 (.add .w64) (.var 10) (.imm 1) (.jump 0 [(.var 0)])))))) (.jump 0 [(.var 7)])))
  (.jump 0 [(.var 6)]))))))) (.ret [(.var 2)])))] (.jump 0 [(.var 1), (.imm 0)]))))] (.jump 0
  [(.imm 0), (.imm 0)]))))] (.jump 0 [(.imm 0)]))))] (.jump 0 [(.var 2), (.var 0)])))))] (.jump 0
  [(.imm 0)])) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 13) (.jnz (.var 0) (.let2 (.mul
  .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 11) (.var 0) (.let1 (.trunc .w32) (.var 3)
  (.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 4) (.imm 1) (.jump 0 [(.var 0)])))))) (.ret
  [(.var 14)])))] (.jump 0 [(.imm 0)])))] (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 13) (.imm 904) (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 3) (.var
  0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 8) (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [(.var 1), (.var 0)])] (.let2
  .or (.imm 2147483648) (.imm 1073741824) (.let2 .or (.var 0) (.imm 536870912) (.let2 .and (.var 2)
  (.var 0) (.let2 .or (.imm 2147483648) (.imm 536870912) (.let2 (.cmp .eq .w32) (.var 1) (.var 0)
  (.jnz (.var 0) (.let2 .and (.var 5) (.imm 536870911) (.let1 .id (.var 0) (.group [(.jump 1 [(.var
  0), (.var 1)])] (.let2 (.cmp .ule .w64) (.var 0) (.var 23) (.jnz (.var 0) (.let2 (.add .w64)
  (.imm 1) (.var 1) (.let2 (.cmp .ule .w64) (.var 0) (.var 17) (.jnz (.var 0) (.jump 0 [(.imm 1)])
  (.jump 0 [(.imm 0)])))) (.jump 0 [(.imm 0)])))))) (.jump 0 [(.imm 0), (.imm 0)]))))))))))))
  (.jump 0 [(.imm 0), (.imm 0)]))))) (.jump 0 [(.imm 0), (.imm 0)]))))))))))))))))

theorem ok_203 : UTblOkAt kissatModule kissatSigs 0 203 (.leaf uf_203) :=
  utbl_leaf_of_src (localIdx := 0) mem_of_Lucky rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_lucky_scan` (id 204, `Src.Lucky[1]`). -/
@[expose] def uf_204 : UFlat :=
  (.let2 (.add .w64) (.var 2) (.imm 776) (.load 8 (.var 0) (.call 203 [(.var 4)] (.let2 (.add .w64)
  (.var 5) (.imm 64) (.load 8 (.var 0) (.let2 (.add .w64) (.var 7) (.imm 800) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 9) (.imm 832) (.load 8 (.var 0) (.let2 (.add .w64) (.var 11) (.imm 840)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 13) (.imm 872) (.load 8 (.var 0) (.group [(.let2 (.cmp
  .ult .w64) (.var 0) (.var 11) (.jnz (.var 0) (.group [(.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 4) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.group [(.let2 (.add .w64)
  (.var 6) (.imm 1) (.jump 2 [(.var 0)]))] (.let2 (.cmp .ult .w64) (.var 0) (.var 18) (.jnz (.var
  0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.load 4 (.var 0)
  (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 7) (.var 0) (.let2 (.add .w64) (.var 23)
  (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1
  (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 36) (.imm 168) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var
  0) (.call 70 [(.var 39), (.imm 0)] (.ret [(.imm 2)])) (.let2 (.add .w64) (.var 39) (.imm 168)
  (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 42) (.imm 168)
  (.store 8 (.var 1) (.var 0) (.group [(.let2 (.add .w64) (.var 44) (.imm 160) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 47) (.imm 768) (.load 8 (.var 0)
  (.let2 (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.call 70 [(.var 50), (.imm 0)] (.ret
  [(.imm 0)])) (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 40) (.var 0) (.let2
  (.add .w64) (.var 52) (.imm 144) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var
  0) (.var 3) (.let2 (.mul .w64) (.var 8) (.imm 4) (.let2 (.add .w64) (.var 43) (.var 0) (.store 4
  (.var 13) (.var 0) (.let2 (.add .w64) (.var 57) (.imm 160) (.store 8 (.var 11) (.var 0) (.call 67
  [(.var 58), (.var 14), (.imm 4294967295)] (.call 123 [(.var 58)] (.let2 (.cmp .eq .w64) (.var 0)
  (.imm 2) (.jnz (.var 0) (.call 70 [(.var 60), (.imm 0)] (.ret [(.imm 2)])) (.group [(.jump 2 [])]
  (.let2 (.cmp .eq .w64) (.var 1) (.imm 1) (.jnz (.var 0) (.group [(.jump 1 [(.var 0)])] (.let2
  (.add .w64) (.var 61) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 1)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 64) (.imm 160) (.load 8 (.var 0) (.let2 (.sub .w64) (.var
  0) (.imm 1) (.call 70 [(.var 67), (.var 0)] (.let2 (.add .w64) (.var 67) (.imm 168) (.load 8
  (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 70 [(.var 70), (.imm 0)]
  (.ret [(.imm 2)])) (.let2 (.add .w64) (.var 70) (.imm 168) (.load 8 (.var 0) (.let2 (.sub .w64)
  (.var 0) (.imm 1) (.let2 (.add .w64) (.var 73) (.imm 168) (.store 8 (.var 1) (.var 0) (.let2
  (.add .w64) (.var 74) (.imm 160) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2
  (.add .w64) (.var 77) (.imm 768) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 2) (.var 0)
  (.jnz (.var 0) (.call 70 [(.var 80), (.imm 0)] (.ret [(.imm 0)])) (.let2 (.mul .w64) (.var 3)
  (.imm 4) (.let2 (.add .w64) (.var 70) (.var 0) (.let2 (.add .w64) (.var 82) (.imm 144) (.load 8
  (.var 0) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 3) (.let2 (.mul .w64) (.var 8)
  (.imm 4) (.let2 (.add .w64) (.var 73) (.var 0) (.let2 .xor (.var 43) (.imm 1) (.store 4 (.var 0)
  (.var 1) (.let2 (.add .w64) (.var 88) (.imm 160) (.store 8 (.var 12) (.var 0) (.let2 .xor (.var
  45) (.imm 1) (.call 67 [(.var 90), (.var 0), (.imm 4294967295)] (.call 123 [(.var 90)] (.let2
  (.cmp .eq .w64) (.var 0) (.imm 2) (.jnz (.var 0) (.call 70 [(.var 92), (.imm 0)] (.ret [(.imm
  2)])) (.let2 (.cmp .eq .w64) (.var 1) (.imm 1) (.jnz (.var 0) (.call 70 [(.var 93), (.imm 0)]
  (.ret [(.imm 0)])) (.jump 0 [(.var 16)])))))))))))))))))))))))))))))))))))))))) (.call 189 [(.var
  64)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.ret [(.imm 20)]) (.let2 (.cmp .ne
  .w64) (.var 1) (.imm 1) (.jnz (.var 0) (.call 70 [(.var 67), (.imm 0)] (.ret [(.imm 2)])) (.call
  123 [(.var 67)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.let2 (.add .w64) (.var
  69) (.imm 1024) (.store 8 (.imm 1) (.var 0) (.ret [(.imm 20)]))) (.let2 (.cmp .eq .w64) (.var 1)
  (.imm 2) (.jnz (.var 0) (.call 70 [(.var 70), (.imm 0)] (.ret [(.imm 2)])) (.jump 0 [(.var
  23)])))))))))))))))) (.jump 0 [(.var 14)]))))))))))))))))))))))))))] (.jnz (.var 42) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 22) (.var 0) (.let1 (.trunc .w32) (.var 0)
  (.jump 0 [(.var 0)])))) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 22) (.var 0)
  (.let1 (.trunc .w32) (.var 0) (.let2 .or (.var 0) (.imm 1) (.jump 0 [(.var 0)]))))))))))))))))
  (.jump 0 [])))))))))) (.jump 0 []))))))) (.jump 0 []))))))))] (.jnz (.var 15) (.jump 0 [(.var
  1)]) (.let2 (.sub .w64) (.var 12) (.imm 1) (.let2 (.sub .w64) (.var 0) (.var 2) (.jump 0 [(.var
  0)]))))) (.ret [(.imm 10)])))] (.jump 0 [(.imm 0)])))))))))))))))

theorem ok_204 : UTblOkAt kissatModule kissatSigs 0 204 (.leaf uf_204) :=
  utbl_leaf_of_src (localIdx := 1) mem_of_Lucky rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_lucky_polar` (id 205, `Src.Lucky[2]`). -/
@[expose] def uf_205 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 776) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 4) (.imm 64) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 6) (.imm 800) (.load 8 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 112) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 10) (.imm 104) (.load 8 (.var 0) (.let2 (.add .w64) (.var 12)
  (.imm 120) (.load 8 (.var 0) (.group [(.group [(.group [(.group [(.group [(.ret [(.var 0)])]
  (.jnz (.var 2) (.jump 0 [(.imm 2)]) (.jump 0 [(.imm 1)])))] (.jnz (.var 2) (.jnz (.var 1) (.ret
  [(.imm 0)]) (.jump 0 [])) (.jump 0 [])))] (.let2 (.cmp .ult .w64) (.var 0) (.var 18) (.jnz (.var
  0) (.group [(.group [(.let2 (.add .w64) (.var 3) (.imm 1) (.jump 3 [(.var 2), (.var 1), (.var
  0)]))] (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0) (.load 4 (.var
  0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 7) (.var 0) (.let2 (.add .w64) (.var 22)
  (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1
  (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 (.sext
  .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 15) (.var 0) (.let2 .or (.var 0) (.imm 1) (.let1
  (.trunc .w32) (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64)
  (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0)
  (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 .id (.var 7) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 38) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0)
  (.group [(.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 36) (.var 0) (.let1 (.trunc
  .w32) (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1)
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 50) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 0) (.let1 .id (.var 7) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl
  .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 58) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.group [(.jump 2
  [(.var 21), (.var 1)])] (.let2 (.add .w64) (.var 73) (.imm 56) (.load 8 (.var 0) (.let2 (.cmp
  .ule .w64) (.var 10) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 76) (.imm 56) (.load 8
  (.var 0) (.let2 (.sub .w64) (.var 0) (.var 13) (.let2 (.cmp .ule .w64) (.var 6) (.var 0) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 15) (.var 7) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 2)
  (.jnz (.var 0) (.jnz (.var 2) (.jump 1 [(.var 2), (.var 1)]) (.let2 (.mul .w64) (.var 1) (.imm 4)
  (.let2 (.add .w64) (.var 71) (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [(.var 1), (.var 0)])]
  (.let2 .and (.var 0) (.imm 2147483648) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0)
  (.let2 .and (.var 2) (.imm 2147483647) (.group [(.let2 (.add .w64) (.var 8) (.imm 1) (.jump 1
  [(.var 1), (.var 0)]))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 87) (.jnz
  (.var 0) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 87) (.var 0) (.load 1 (.var 0) (.group
  [(.jump 1 [(.var 0)])] (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1
  (.sext .w8 .w32) (.var 1) (.let2 (.cmp .slt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0
  [(.imm 1)]) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 5) (.let1 (.sext .w8 .w32)
  (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 .and (.var 13) (.imm 1)
  (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.var
  23)])))) (.jump 0 [(.var 21)]))))))))))))))) (.jump 0 [(.var 10)])))))) (.let2 (.add .w64) (.var
  6) (.imm 2) (.jump 0 [(.var 8), (.var 0)])))))))))) (.jump 1 [(.var 2), (.var 1)])))] (.jump 0
  [(.var 62), (.var 16)]))) (.jump 0 [(.var 61), (.var 15)])))))) (.jump 0 [(.var 57), (.var
  11)]))))))))))))))))))))))))] (.let2 (.add .w64) (.var 53) (.imm 56) (.load 8 (.var 0) (.let2
  (.cmp .ule .w64) (.var 10) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 56) (.imm 56) (.load
  8 (.var 0) (.let2 (.sub .w64) (.var 0) (.var 13) (.let2 (.cmp .ule .w64) (.var 6) (.var 0) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 15) (.var 7) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 2)
  (.jnz (.var 0) (.jnz (.var 2) (.jump 1 [(.var 2), (.var 1)]) (.let2 (.mul .w64) (.var 1) (.imm 4)
  (.let2 (.add .w64) (.var 51) (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [(.var 1), (.var 0)])]
  (.let2 .and (.var 0) (.imm 2147483648) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0)
  (.let2 .and (.var 2) (.imm 2147483647) (.group [(.let2 (.add .w64) (.var 8) (.imm 1) (.jump 1
  [(.var 1), (.var 0)]))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 67) (.jnz
  (.var 0) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 67) (.var 0) (.load 1 (.var 0) (.group
  [(.jump 1 [(.var 0)])] (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1
  (.sext .w8 .w32) (.var 1) (.let2 (.cmp .slt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0
  [(.imm 1)]) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 5) (.let1 (.sext .w8 .w32)
  (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 .and (.var 13) (.imm 1)
  (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.var
  23)])))) (.jump 0 [(.var 21)]))))))))))))))) (.jump 0 [(.var 10)])))))) (.let2 (.add .w64) (.var
  6) (.imm 2) (.jump 0 [(.var 8), (.var 0)])))))))))) (.jump 1 [(.var 2), (.var 1)])))] (.jump 0
  [(.var 43), (.var 16)]))) (.jump 0 [(.var 42), (.var 15)])))))) (.jump 0 [(.var 38), (.var
  11)]))))))))))))))))))))))))) (.jump 0 [(.var 16), (.var 15)])))))))))) (.jump 0 [(.var 8), (.var
  7)]))))))))] (.jnz (.var 3) (.jnz (.var 2) (.jump 1 []) (.jump 0 [])) (.jump 0 []))) (.jump 0
  []))))] (.jump 0 [(.var 2), (.var 1), (.imm 0)]))] (.group [(.let2 (.add .w64) (.var 17) (.imm
  48) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0) (.group [(.let1
  (.trunc .w32) (.var 3) (.call 42 [(.var 21), (.var 0)] (.let1 .id (.var 0) (.group [(.let2 (.cmp
  .ule .w64) (.var 2) (.var 8) (.jnz (.var 0) (.jump 3 [(.var 2), (.var 1), (.var 9)]) (.jump 2
  [(.var 2), (.var 1), (.var 3)])))] (.let2 (.add .w64) (.var 6) (.imm 3) (.let2 (.add .w64) (.var
  24) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2
  (.mul .w64) (.var 10) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0) (.load 4 (.var 0) (.let2
  (.add .w64) (.var 13) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 22)
  (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [(.var 1), (.var 0)])] (.let2 .and (.var 4) (.imm
  524288) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 .and (.var 6) (.imm
  4194304) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.cmp .uge .w32) (.var 4)
  (.imm 3) (.jnz (.var 0) (.let2 (.add .w64) (.var 22) (.imm 3) (.let1 .id (.var 6) (.let2 (.add
  .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 42) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp
  .ule .w64) (.var 2) (.var 0) (.jnz (.var 0) (.group [(.group [(.jump 2 [(.var 1), (.var 0)])]
  (.jnz (.var 3) (.jump 0 [(.var 34), (.var 33)]) (.group [(.group [(.jump 2 [(.var 1), (.var 0)])]
  (.jnz (.var 2) (.jump 0 [(.var 34)]) (.jump 0 [(.imm 1)])))] (.jnz (.var 2) (.jump 0 [(.var 34)])
  (.jump 0 [(.imm 1)])))))] (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 14) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 32) (.imm 3) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 1) (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 43) (.var 0) (.load 4 (.var 0)
  (.group [(.let2 (.add .w32) (.var 10) (.imm 1) (.jump 1 [(.var 2), (.var 1), (.var 0)]))] (.let1
  .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 52) (.jnz (.var 0) (.let1 .id (.var 2) (.let2
  (.add .w64) (.var 52) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8
  .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sgt .w32) (.var 1) (.var 0) (.jnz
  (.var 0) (.jump 2 [(.imm 1), (.var 18), (.var 17), (.var 16)]) (.group [(.jump 1 [(.imm 0), (.var
  1), (.var 0)])] (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 5) (.let1 (.sext .w8
  .w32) (.var 1) (.let2 (.cmp .sge .w32) (.var 1) (.var 0) (.jnz (.var 0) (.group [(.jump 1 [(.var
  1), (.var 0)])] (.let2 .and (.var 13) (.imm 1) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.jump 0 [(.imm 1), (.var 23)]) (.jump 0 [(.var 24), (.imm 1)]))))) (.jump 0 [(.var 22),
  (.var 21)]))))))))))))))) (.jump 0 [(.imm 0), (.var 11), (.var 10)]))))))))))) (.jump 1 [(.imm
  0), (.var 3), (.var 2), (.var 1)])))] (.jump 0 [(.imm 0), (.imm 0), (.imm 0)]))) (.jump 0 [(.var
  30), (.var 29)])))))))) (.jump 0 [(.var 24), (.var 23)]))) (.jump 0 [(.var 23), (.var 22)]))))
  (.jump 0 [(.var 21), (.var 20)])))))))))))) (.jump 0 [(.var 12), (.var 11)]))))))))))] (.jnz
  (.var 5) (.jnz (.var 4) (.jump 2 [(.var 5), (.var 4), (.var 3)]) (.jump 0 [])) (.jump 0 [])))
  (.jump 1 [(.var 5), (.var 4), (.var 3)])))))] (.jump 0 [(.imm 0), (.imm 0), (.imm
  0)])))))))))))))))))

theorem ok_205 : UTblOkAt kissatModule kissatSigs 0 205 (.leaf uf_205) :=
  utbl_leaf_of_src (localIdx := 2) mem_of_Lucky rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_lucky` (id 206, `Src.Lucky[3]`). -/
@[expose] def uf_206 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.let2 (.add .w64) (.var 3) (.imm 520) (.store 8 (.imm 0) (.var 0) (.ret [(.imm
  20)]))) (.group [(.group [(.let2 (.add .w64) (.var 3) (.imm 520) (.store 8 (.imm 1) (.var 0)
  (.call 205 [(.var 4)] (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.cmp .eq
  .w64) (.var 1) (.imm 1) (.let2 (.add .w64) (.var 7) (.imm 64) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 9) (.imm 800) (.load 8 (.var 0) (.let2 (.add .w64) (.var 11) (.imm 832) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 13) (.imm 840) (.load 8 (.var 0) (.group [(.let2 (.add .w64)
  (.var 16) (.imm 776) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0)
  (.group [(.let2 (.add .w64) (.var 3) (.imm 1) (.jump 1 [(.var 0)]))] (.let2 (.mul .w64) (.var 3)
  (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1)
  (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.shl .w64) (.var 9) (.var 0) (.let2 (.add .w64) (.var 17) (.var 0) (.load 1 (.var 0) (.let1
  (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2
  (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 32) (.imm 168) (.load 8
  (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 70 [(.var 35), (.imm 0)]
  (.let2 (.add .w64) (.var 35) (.imm 520) (.store 8 (.imm 0) (.var 0) (.ret [(.imm 2)])))) (.let2
  (.add .w64) (.var 35) (.imm 168) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2
  (.add .w64) (.var 38) (.imm 168) (.store 8 (.var 1) (.var 0) (.group [(.let2 (.add .w64) (.var
  40) (.imm 160) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var
  43) (.imm 768) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.call
  70 [(.var 46), (.imm 0)] (.let2 (.add .w64) (.var 46) (.imm 520) (.store 8 (.imm 0) (.var 0)
  (.ret [(.imm 0)])))) (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 34) (.var 0)
  (.let2 (.add .w64) (.var 48) (.imm 144) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0) (.store 4
  (.var 0) (.var 3) (.let2 (.mul .w64) (.var 8) (.imm 4) (.let2 (.add .w64) (.var 37) (.var 0)
  (.store 4 (.var 13) (.var 0) (.let2 (.add .w64) (.var 53) (.imm 160) (.store 8 (.var 11) (.var 0)
  (.call 67 [(.var 54), (.var 14), (.imm 4294967295)] (.call 123 [(.var 54)] (.let2 (.cmp .eq .w64)
  (.var 0) (.imm 2) (.jnz (.var 0) (.call 70 [(.var 56), (.imm 0)] (.let2 (.add .w64) (.var 56)
  (.imm 520) (.store 8 (.imm 0) (.var 0) (.ret [(.imm 2)])))) (.let2 (.cmp .eq .w64) (.var 1) (.imm
  1) (.jnz (.var 0) (.call 70 [(.var 57), (.imm 0)] (.let2 (.add .w64) (.var 57) (.imm 520) (.store
  8 (.imm 0) (.var 0) (.ret [(.imm 0)])))) (.jump 1 [])))))))))))))))))))))))))] (.jnz (.var 32)
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 24) (.var 0) (.let1 (.trunc .w32)
  (.var 0) (.jump 0 [(.var 0)])))) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 24)
  (.var 0) (.let1 (.trunc .w32) (.var 0) (.let2 .or (.var 0) (.imm 1) (.jump 0 [(.var
  0)])))))))))))))))) (.jump 0 [])))))))))) (.jump 0 [])))))))) (.let2 (.add .w64) (.var 19) (.imm
  520) (.store 8 (.imm 0) (.var 0) (.ret [(.imm 10)])))))))] (.jump 0 [(.imm 0)]))))))))))) (.call
  204 [(.var 6), (.imm 0), (.imm 1)] (.group [(.group [(.group [(.let2 (.add .w64) (.var 10) (.imm
  520) (.store 8 (.imm 0) (.var 0) (.ret [(.var 1)])))] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.call 204 [(.var 10), (.imm 1), (.imm 0)] (.jump 0 [(.var 0)])) (.jump 0 [(.var
  1)]))))] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 204 [(.var 9), (.imm 0),
  (.imm 0)] (.jump 0 [(.var 0)])) (.jump 0 [(.var 1)]))))] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.call 204 [(.var 8), (.imm 1), (.imm 1)] (.jump 0 [(.var 0)])) (.jump 0 [(.var
  1)]))))))))))] (.let2 (.add .w64) (.var 3) (.imm 152) (.load 8 (.var 0) (.let2 (.add .w64) (.var
  5) (.imm 144) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0) (.call
  123 [(.var 8)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.let2 (.add .w64) (.var
  10) (.imm 1024) (.store 8 (.imm 1) (.var 0) (.let2 (.add .w64) (.var 11) (.imm 520) (.store 8
  (.imm 0) (.var 0) (.ret [(.imm 20)]))))) (.let2 (.cmp .eq .w64) (.var 1) (.imm 2) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 11) (.imm 520) (.store 8 (.imm 0) (.var 0) (.ret [(.imm 2)]))) (.jump 0
  [])))))) (.jump 0 []))))))))] (.let2 (.add .w64) (.var 3) (.imm 160) (.load 8 (.var 0) (.let2
  (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 70 [(.var 6), (.imm 0)] (.jump 0 []))
  (.jump 0 []))))))))))

theorem ok_206 : UTblOkAt kissatModule kissatSigs 0 206 (.leaf uf_206) :=
  utbl_leaf_of_src (localIdx := 3) mem_of_Lucky rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_binary_clauses_backbone` (id 235, `Src.Backbone[6]`). -/
@[expose] def uf_235 : UFlat :=
  (.group [(.let2 (.add .w64) (.var 1) (.imm 776) (.load 8 (.var 0) (.let2 (.add .w64) (.var 3)
  (.imm 520) (.load 8 (.var 0) (.let2 (.add .w64) (.var 5) (.imm 504) (.load 8 (.var 0) (.let2
  (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 1)]) (.let2 (.cmp .eq .w64) (.var
  7) (.imm 0) (.jnz (.var 0) (.ret [(.imm 1)]) (.let2 (.cmp .eq .w64) (.var 6) (.imm 0) (.jnz (.var
  0) (.ret [(.imm 1)]) (.let2 (.add .w64) (.var 10) (.imm 520) (.store 8 (.imm 1) (.var 0) (.call
  123 [(.var 11)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.let2 (.add .w64) (.var
  13) (.imm 520) (.store 8 (.var 9) (.var 0) (.ret [(.imm 20)]))) (.let2 (.cmp .eq .w64) (.var 1)
  (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 14) (.imm 520) (.store 8 (.var 10) (.var 0)
  (.ret [(.imm 1)]))) (.call 14 [(.var 14)] (.let2 .and (.var 0) (.imm 262144) (.let2 (.cmp .ne
  .w64) (.var 0) (.imm 0) (.call 229 [(.var 17)] (.let2 (.add .w64) (.var 17) (.imm 1) (.let2 (.add
  .w64) (.var 19) (.imm 1136) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 20) (.imm 856)
  (.load 8 (.var 0) (.call 14 [(.var 22)] (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.lshr .w64)
  (.var 1) (.var 0) (.let2 .and (.var 0) (.imm 65535) (.let2 (.add .w64) (.var 0) (.imm 1) (.let1
  (.sext .w32 .w64) (.imm 2) (.let2 (.shl .w64) (.imm 65535) (.var 0) (.let1 (.not .w64) (.var 0)
  (.let2 .and (.var 7) (.var 0) (.let2 .and (.var 4) (.imm 65535) (.let1 (.sext .w32 .w64) (.imm 2)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 .or (.var 3) (.var 0) (.call 15 [(.var 35), (.var 0)]
  (.group [(.group [(.call 230 [(.var 39), (.var 2)] (.group [(.let2 (.add .w64) (.var 40) (.imm
  520) (.store 8 (.var 36) (.var 0) (.ret [(.var 1)])))] (.let2 (.cmp .eq .w64) (.var 1) (.imm 1)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 40) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .eq .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 43) (.imm 760) (.load 8 (.var 0) (.let2
  (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 46) (.imm 160) (.load 8
  (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 49)
  (.imm 512) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.group
  [(.jump 1 [(.var 0)])] (.call 124 [(.var 52)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz
  (.var 0) (.jump 0 [(.imm 20)]) (.jump 0 [(.var 16)]))))) (.jump 0 [(.var 14)]))))) (.jump 0
  [(.var 11)]))))) (.jump 0 [(.var 8)]))))) (.jump 0 [(.var 5)]))))) (.jump 0 [(.var 2)])))))]
  (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 3) (.jnz (.var 0) (.let2 (.cmp .ugt .w64) (.var
  3) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 41) (.imm 1136) (.load 8 (.var 0) (.let2
  (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 44) (.imm 760) (.load
  8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 47)
  (.imm 168) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 234
  [(.var 50), (.var 13), (.var 33)] (.let2 (.add .w64) (.var 51) (.imm 1144) (.load 8 (.var 0)
  (.let2 .and (.var 0) (.imm 9223372036854775808) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.let2
  (.add .w64) (.var 55) (.imm 1144) (.load 8 (.var 0) (.let2 .and (.var 0) (.imm
  9223372036854775807) (.group [(.jnz (.var 4) (.jump 2 [(.var 8), (.var 0), (.var 20)]) (.let2
  (.add .w64) (.var 20) (.imm 1) (.jump 1 [(.var 9), (.var 1), (.var 0)])))] (.let2 (.cmp .ugt
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.let2 (.cmp .eq .w64) (.var 1) (.imm 20) (.jnz
  (.var 0) (.jump 3 [(.var 11), (.var 2), (.var 23)]) (.call 123 [(.var 62)] (.let2 (.cmp .eq .w64)
  (.var 0) (.imm 1) (.jnz (.var 0) (.jump 3 [(.var 13), (.imm 20), (.var 25)]) (.let2 (.cmp .eq
  .w64) (.var 1) (.imm 2) (.jnz (.var 0) (.jump 3 [(.var 14), (.var 5), (.var 26)]) (.jump 1 [(.var
  5)]))))))))] (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 2) (.jnz (.var 0) (.let2 (.mul .w64)
  (.var 1) (.imm 4) (.let2 (.add .w64) (.var 40) (.var 0) (.load 4 (.var 0) (.call 76 [(.var 64),
  (.var 0)] (.jnz (.var 0) (.let2 (.add .w64) (.var 65) (.imm 456) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 68) (.imm 456) (.store 8 (.var 1) (.var 0)
  (.let2 (.add .w64) (.var 9) (.imm 1) (.jump 0 [(.var 0)]))))))) (.jump 1 [(.imm 20), (.var
  5)])))))) (.jump 1 [(.var 23), (.var 1)])))] (.jump 0 [(.imm 0)]))) (.jump 0 [(.var
  21)])))))))))))) (.jump 1 [(.var 13), (.var 12), (.var 11)]))))) (.jump 1 [(.var 10), (.var 9),
  (.var 8)]))))) (.jump 1 [(.var 7), (.var 6), (.var 5)]))))) (.jump 1 [(.var 4), (.var 3), (.var
  2)]))) (.jump 1 [(.var 3), (.var 2), (.var 1)])))] (.jump 0 [(.var 18), (.imm 1), (.imm 0)])))]
  (.let2 (.cmp .uge .w64) (.var 8) (.imm 10) (.jnz (.var 0) (.jump 0 [(.imm 1000)]) (.let2 (.mul
  .w64) (.imm 100) (.var 9) (.jump 0 [(.var 0)])))))))))))))))))))))))))))))))))))))))))))))))]
  (.let2 (.add .w64) (.var 1) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.call 70 [(.var 4), (.imm 0)] (.jump 0 [])) (.jump 0 []))))))

theorem ok_235 : UTblOkAt kissatModule kissatSigs 0 235 (.leaf uf_235) :=
  utbl_leaf_of_src (localIdx := 6) mem_of_Backbone rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_tarjan_pop_scc` (id 241, `Src.Substitute[0]`). -/
@[expose] def uf_241 : UFlat :=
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
  (.var 31) (.var 0) (.store 4 (.var 28) (.var 0) (.let2 (.add .w64) (.var 45) (.imm 1144) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 48) (.imm 1144) (.store 8
  (.var 1) (.var 0) (.jump 0 []))))))))))) (.jump 0 [])))))))) (.group [(.let2 (.add .w64) (.var
  17) (.imm 1) (.jump 1 [(.var 1), (.var 0)]))] (.let2 (.cmp .ne .w32) (.var 1) (.imm 4294967295)
  (.jnz (.var 0) (.jnz (.var 18) (.jump 0 [(.var 18)]) (.let2 .xor (.var 13) (.imm 1) (.let1 .id
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 29) (.var 0) (.load 4
  (.var 0) (.let2 (.cmp .ule .w32) (.var 39) (.var 0) (.jnz (.var 0) (.group [(.jump 1 [(.imm 1)])]
  (.let2 (.add .w64) (.var 43) (.imm 1144) (.load 8 (.var 0) (.let2 (.add .w64) (.var 45) (.imm
  768) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 48) (.imm 1144) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 38) (.var 0) (.let2 .xor (.var 51) (.imm 1) (.store 4 (.var 0) (.var 1) (.let2 (.add
  .w64) (.var 53) (.imm 1144) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add
  .w64) (.var 56) (.imm 1144) (.store 8 (.var 1) (.var 0) (.jump 0 [])))))))))))) (.jump 0
  [])))))))) (.jump 0 [(.var 24)]))))))))) (.jump 0 [(.var 18)])))))))))))))))))))))) (.jump 1
  [(.var 2), (.var 1)])))] (.jump 0 [(.var 0), (.var 2)]))))] (.group [(.let2 (.cmp .ugt .w64)
  (.var 1) (.imm 0) (.jnz (.var 0) (.let2 (.sub .w64) (.var 2) (.imm 1) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.cmp .eq .w32)
  (.var 1) (.var 21) (.jnz (.var 0) (.jump 2 [(.var 5), (.var 1)]) (.jump 1 [(.var 5), (.var
  1)])))] (.let2 (.cmp .ult .w32) (.var 0) (.var 5) (.jnz (.var 0) (.jump 0 [(.var 1)]) (.jump 0
  [(.var 6)])))))))) (.jump 1 [(.var 2), (.var 1)])))] (.jump 0 [(.var 0), (.var
  13)])))))))))))))))

theorem ok_241 : UTblOkAt kissatModule kissatSigs 0 241 (.leaf uf_241) :=
  utbl_leaf_of_src (localIdx := 0) mem_of_Substitute rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_determine_representatives` (id 242, `Src.Substitute[1]`). -/
@[expose] def uf_242 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 776) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 4) (.imm 816) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 6) (.imm 864) (.load 8 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 872) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 10) (.imm 848) (.load 8 (.var 0) (.let2 (.add .w64) (.var 12)
  (.imm 856) (.load 8 (.var 0) (.let2 (.add .w64) (.var 14) (.imm 408) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 16) (.imm 104) (.load 8 (.var 0) (.let2 (.add .w64) (.var 18) (.imm 120) (.load
  8 (.var 0) (.let2 (.add .w64) (.var 20) (.imm 800) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult
  .w64) (.var 0) (.var 19) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64)
  (.var 19) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 4)
  (.let2 (.add .w64) (.var 19) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.mul .w64) (.var 5)
  (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64)
  (.var 7) (.imm 1) (.jump 0 [(.var 0)]))))))))))) (.let2 (.add .w64) (.var 24) (.imm 184) (.store
  8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 25) (.imm 1144) (.store 8 (.imm 0) (.var 0) (.group
  [(.group [(.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 26) (.jnz (.var 0) (.group [(.let2
  (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0) (.store 4 (.imm 0) (.var 0)
  (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0) (.store 4 (.imm 0)
  (.var 0) (.let2 (.add .w64) (.var 5) (.imm 1) (.jump 1 [(.var 0)]))))))))] (.let2 (.mul .w64)
  (.var 1) (.imm 4) (.let2 (.add .w64) (.var 26) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32)
  (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let2 (.mul .w64) (.var 5) (.imm 4) (.let2 (.add .w64)
  (.var 30) (.var 0) (.let1 (.trunc .w32) (.var 7) (.store 4 (.var 0) (.var 1) (.jump 0 [])))))
  (.jump 0 []))))))) (.let2 (.add .w64) (.var 31) (.imm 1136) (.store 8 (.var 4) (.var 0) (.let2
  (.add .w64) (.var 32) (.imm 1144) (.load 8 (.var 0) (.ret [(.var 0)])))))))] (.jump 0 [(.imm
  0)]))] (.let2 (.cmp .ult .w64) (.var 0) (.var 25) (.jnz (.var 0) (.let2 (.add .w64) (.var 30)
  (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.group
  [(.let2 (.add .w64) (.var 6) (.imm 1) (.jump 2 [(.var 2), (.var 1), (.var 0)]))] (.let2 (.mul
  .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 26) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq
  .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64)
  (.var 9) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0)
  (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let2 (.add .w32) (.var 17) (.imm 1) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 33) (.var 0) (.let1 (.trunc .w32) (.var 19)
  (.store 4 (.var 0) (.var 1) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 35) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w32) (.var 25)
  (.imm 1) (.let2 (.mul .w64) (.var 24) (.imm 4) (.let2 (.add .w64) (.var 46) (.var 0) (.store 4
  (.var 2) (.var 0) (.let2 (.mul .w64) (.var 26) (.imm 4) (.let2 (.add .w64) (.var 46) (.var 0)
  (.store 4 (.var 4) (.var 0) (.let2 (.add .w64) (.var 57) (.imm 184) (.load 8 (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 48) (.var 0) (.let1 (.trunc .w32) (.var
  32) (.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 62) (.imm 184) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 65) (.imm 184) (.store 8 (.var 1) (.var 0)
  (.group [(.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 71)
  (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2
  (.sub .w64) (.var 4) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 62)
  (.var 0) (.load 4 (.var 0) (.let2 .xor (.var 0) (.imm 1) (.let2 (.sub .w64) (.var 9) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 65) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 4) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 69) (.var 0) (.load 4 (.var 0) (.let1 .id
  (.var 0) (.let1 .id (.var 11) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var
  0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 77) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 15) (.var 1) (.jnz
  (.var 0) (.let1 .id (.var 16) (.let2 (.add .w64) (.var 10) (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 82) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm
  2147483648) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.sub .w64) (.var 36)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 92) (.var 0) (.let2 (.add
  .w32) (.var 26) (.imm 2) (.store 4 (.var 0) (.var 1) (.jump 1 [(.var 43), (.var 12), (.var 41),
  (.var 40)])))))) (.let2 (.sub .w64) (.var 36) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 92) (.var 0) (.let2 (.add .w32) (.var 26) (.imm 1) (.store 4 (.var 0)
  (.var 1) (.let2 .and (.var 6) (.imm 2147483647) (.group [(.jump 2 [(.var 1), (.var 15), (.var
  44), (.var 0)])] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 108) (.jnz (.var 0)
  (.let2 (.lshr .w32) (.var 2) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 94) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2
  (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.jump 1 [(.var 1), (.var 0)])] (.let1
  .id (.var 9) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 114) (.var 0) (.load 4
  (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w32) (.var 58)
  (.imm 1) (.let1 .id (.var 15) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 120)
  (.var 0) (.store 4 (.var 3) (.var 0) (.let1 .id (.var 18) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 121) (.var 0) (.store 4 (.var 6) (.var 0) (.let2 (.add .w64) (.var 132)
  (.imm 184) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 123)
  (.var 0) (.store 4 (.var 25) (.var 0) (.let2 (.add .w64) (.var 136) (.imm 184) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 139) (.imm 184) (.store 8 (.var 1)
  (.var 0) (.let2 (.mul .w64) (.var 70) (.imm 4) (.let2 (.add .w64) (.var 127) (.var 0) (.store 4
  (.var 31) (.var 0) (.let2 (.mul .w64) (.var 72) (.imm 4) (.let2 (.add .w64) (.var 127) (.var 0)
  (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 74) (.imm 1) (.jump 0 [(.var 19), (.var
  0)]))))))))))))))))))))))))))) (.group [(.jump 1 [(.var 58), (.var 55)])] (.let1 .id (.var 14)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 117) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 51) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 121) (.var 0)
  (.load 4 (.var 0) (.let2 (.cmp .ult .w32) (.var 4) (.var 0) (.jnz (.var 0) (.let1 .id (.var 56)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 126) (.var 0) (.let1 .id (.var 26)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 129) (.var 0) (.load 4 (.var 0)
  (.store 4 (.var 0) (.var 4) (.jump 0 []))))))))) (.jump 0 []))))))))))))))))))) (.jump 0 [(.var
  53), (.var 50)]))))))))) (.jump 0 [(.var 46), (.var 43)]))))))))))))))))))) (.let1 .id (.var 21)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 91) (.var 0) (.load 4 (.var 0)
  (.let2 (.add .w64) (.var 5) (.imm 1) (.group [(.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.sub
  .w64) (.var 36) (.imm 1) (.group [(.jump 3 [(.var 41), (.var 2), (.var 0), (.var 1)])] (.let1 .id
  (.var 29) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 101) (.var 0) (.load 4
  (.var 0) (.let2 (.cmp .ne .w32) (.var 8) (.var 0) (.jnz (.var 0) (.let1 .id (.var 34) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 104) (.var 0) (.store 4 (.var 12) (.var 0)
  (.group [(.jump 1 [(.var 46)])] (.let2 (.cmp .ugt .w64) (.var 8) (.imm 0) (.jnz (.var 0) (.let2
  (.sub .w64) (.var 9) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 104)
  (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [])] (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 112) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ult .w32) (.var
  21) (.var 0) (.jnz (.var 0) (.let1 .id (.var 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 117) (.var 0) (.store 4 (.var 25) (.var 0) (.jump 0 []))))) (.jump 0 []))))))))))))
  (.jump 0 [])))))))) (.group [(.group [(.jump 2 [(.var 0)])] (.let1 (.trunc .w32) (.var 84) (.call
  241 [(.var 114), (.var 0), (.var 36), (.var 1)] (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0
  [(.var 46)])))))] (.jnz (.var 43) (.jump 0 [(.imm 4294967295)]) (.jump 0 [(.var 67)]))))))))))))]
  (.let2 (.cmp .ne .w32) (.var 7) (.imm 0) (.jnz (.var 0) (.let1 .id (.var 8) (.let2 (.add .w64)
  (.var 0) (.imm 31) (.let1 (.sext .w32 .w64) (.imm 5) (.let2 (.lshr .w64) (.var 1) (.var 0) (.jump
  0 [(.var 0)]))))) (.jump 0 [(.imm 0)])))))))))))] (.let2 (.cmp .eq .w32) (.var 14) (.imm 0) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 30) (.imm 1) (.group [(.let2 (.add .w64) (.var 1) (.var 0)
  (.jump 1 [(.var 0)]))] (.let2 (.cmp .ne .w32) (.var 2) (.imm 0) (.jnz (.var 0) (.let1 .id (.var
  3) (.let2 (.add .w64) (.var 0) (.imm 31) (.let1 (.sext .w32 .w64) (.imm 5) (.let2 (.lshr .w64)
  (.var 1) (.var 0) (.jump 0 [(.var 0)]))))) (.jump 0 [(.imm 0)]))))) (.jump 0 [(.var
  30)]))))))))))))))))))))))))))) (.jump 1 [(.var 7), (.var 6)]))))) (.jump 1 [(.var 4), (.var
  3)])))] (.jump 0 [(.var 13), (.var 38), (.imm 0), (.imm 1)])))))))))))))))))))))))))))))) (.jump
  0 [(.var 17), (.var 16)]))))))))) (.jump 0 [(.var 10), (.var 9)]))))))) (.jump 0 []))))) (.jump 0
  []))))] (.jump 0 [(.imm 0), (.imm 0), (.imm 0)]))))))))] (.jump 0 [(.imm
  0)]))))))))))))))))))))))))

theorem ok_242 : UTblOkAt kissatModule kissatSigs 0 242 (.leaf uf_242) :=
  utbl_leaf_of_src (localIdx := 1) mem_of_Substitute rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_substitute_eliminate_vars` (id 243, `Src.Substitute[2]`). -/
@[expose] def uf_243 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 416) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var
  0) (.var 3) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 3) (.var
  0) (.load 4 (.var 0) (.call 76 [(.var 8), (.var 0)] (.jnz (.var 0) (.let2 (.add .w64) (.var 5)
  (.imm 1) (.jump 0 [(.var 0)])) (.ret [(.imm 0)])))))) (.call 123 [(.var 5)] (.let2 (.cmp .eq
  .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 7) (.imm 1024)
  (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let2 (.add .w64) (.var 10) (.imm 816) (.load 8 (.var 0) (.let2 (.add .w64) (.var 12) (.imm 800)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 14) (.imm 776) (.load 8 (.var 0) (.group [(.let2 (.cmp
  .ult .w64) (.var 0) (.var 1) (.jnz (.var 0) (.group [(.let2 (.add .w64) (.var 1) (.imm 1) (.jump
  1 [(.var 0)]))] (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 5) (.var 0) (.load
  4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 7) (.var 0) (.let1 (.trunc .w32) (.var
  0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 16) (.var 0)
  (.load 4 (.var 0) (.group [(.jump 1 [])] (.let2 (.cmp .ne .w32) (.var 0) (.var 4) (.jnz (.var 0)
  (.group [(.jump 1 [])] (.let2 (.add .w64) (.var 31) (.imm 912) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 34) (.imm 904) (.load 8 (.var 0) (.let2 (.cmp
  .ule .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 .xor (.var 11) (.imm 1) (.call 198 [(.var 38),
  (.var 0), (.var 8)] (.let2 .xor (.var 9) (.imm 1) (.call 198 [(.var 40), (.var 14), (.var 0)]
  (.let1 (.trunc .w32) (.var 24) (.call 65 [(.var 42), (.var 0), (.imm 4)] (.let2 (.add .w64) (.var
  42) (.imm 1064) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var
  45) (.imm 1064) (.store 8 (.var 1) (.var 0) (.jump 0 [])))))))))))) (.let1 .id (.var 11) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0) (.store 4 (.var 14) (.var 0)
  (.let2 .xor (.var 14) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 31) (.var 0) (.let2 .xor (.var 18) (.imm 1) (.store 4 (.var 0) (.var 1) (.jump
  0 []))))))))))))))))))) (.jump 0 []))))))))))) (.jump 0 [])))))))) (.ret [(.imm 1)])))] (.jump 0
  [(.imm 0)])))))))))))))))))] (.jump 0 [(.imm 0)]))))

theorem ok_243 : UTblOkAt kissatModule kissatSigs 0 243 (.leaf uf_243) :=
  utbl_leaf_of_src (localIdx := 2) mem_of_Substitute rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_substitute_binaries` (id 244, `Src.Substitute[3]`). -/
@[expose] def uf_244 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.ret [(.imm 1)]) (.let2 (.add .w64) (.var 3) (.imm 776) (.load 8 (.var 0) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 7) (.imm
  816) (.load 8 (.var 0) (.let2 (.add .w64) (.var 9) (.imm 104) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 11) (.imm 120) (.load 8 (.var 0) (.let2 (.add .w64) (.var 13) (.imm 808) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 15) (.imm 64) (.load 8 (.var 0) (.let2 (.add .w64) (.var 17)
  (.imm 800) (.load 8 (.var 0) (.let2 (.add .w64) (.var 19) (.imm 80) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 21) (.imm 776) (.load 8 (.var 0) (.let2 (.add .w64) (.var 23) (.imm 920) (.load
  8 (.var 0) (.let2 (.add .w64) (.var 25) (.imm 928) (.load 8 (.var 0) (.let2 (.add .w64) (.var 27)
  (.imm 416) (.load 8 (.var 0) (.let2 (.add .w64) (.var 29) (.imm 768) (.load 8 (.var 0) (.group
  [(.let2 (.cmp .ult .w64) (.var 0) (.var 25) (.jnz (.var 0) (.let2 (.add .w64) (.var 18) (.var 1)
  (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 3) (.imm 1)
  (.jump 0 [(.var 0)]))))) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 30) (.jnz (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 2) (.var 0) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 7) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 8) (.var 0) (.let2 (.add .w64) (.var 0) (.imm
  1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 16) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 21) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 19) (.imm 1)
  (.jump 0 [(.var 23), (.var 22), (.var 21), (.var 0)]))))))) (.let2 (.mul .w64) (.var 15) (.imm 4)
  (.let2 (.add .w64) (.var 44) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 11) (.var 4)
  (.group [(.let2 (.cmp .ult .w64) (.var 1) (.var 5) (.jnz (.var 0) (.let2 (.mul .w64) (.var 2)
  (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 5)
  (.imm 1) (.let2 .and (.var 1) (.imm 2147483648) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.group [(.jump 1 [(.var 12), (.var 11), (.var 10), (.var 0), (.var 8)])] (.let2 (.cmp
  .ult .w64) (.var 2) (.var 12) (.jnz (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0 [(.var
  0)])) (.jump 0 [(.var 3)])))) (.let2 .and (.var 3) (.imm 2147483647) (.group [(.group [(.jump 2
  [(.var 3), (.var 2), (.var 1), (.var 8), (.var 0)])] (.group [(.group [(.jump 2 [(.var 13), (.var
  12), (.var 11), (.var 9)])] (.let1 .id (.var 1) (.let2 (.cmp .ult .w64) (.var 34) (.var 0) (.jnz
  (.var 0) (.group [(.group [(.group [(.jump 3 [])] (.let1 .id (.var 3) (.let1 (.sext .w32 .w64)
  (.imm 1) (.let2 (.lshr .w64) (.var 1) (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 52) (.jnz
  (.var 0) (.group [(.let2 (.lshr .w32) (.var 7) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 60) (.var 0) (.let2 (.lshr .w32) (.var 11) (.imm 1)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 64) (.var 0)
  (.load 4 (.var 0) (.let2 .or (.var 0) (.imm 16) (.store 4 (.var 0) (.var 6) (.jump 1
  []))))))))))))] (.let1 .id (.var 7) (.let2 (.add .w64) (.var 60) (.var 0) (.load 1 (.var 0)
  (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1)
  (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 []) (.let2 (.lshr .w32) (.var
  14) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  65) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0
  []) (.jump 1 []))))))))))))))))) (.jump 0 [])))))))] (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.lshr .w64) (.var 36) (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 51) (.jnz (.var 0) (.group
  [(.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64) (.var 39) (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 59) (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.lshr .w64) (.var 43) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 63)
  (.var 0) (.load 4 (.var 0) (.let2 .or (.var 0) (.imm 16) (.store 4 (.var 0) (.var 6) (.jump 1
  []))))))))))))] (.let2 (.add .w64) (.var 58) (.var 38) (.load 1 (.var 0) (.let1 (.trunc .w8)
  (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq .w32)
  (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 []) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr
  .w64) (.var 45) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 63) (.var
  0) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.jump
  1 [])))))))))))))))) (.jump 0 []))))))] (.let2 (.add .w64) (.var 72) (.imm 504) (.load 8 (.var 0)
  (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 75) (.imm 504)
  (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 78) (.imm 504)
  (.store 8 (.var 1) (.var 0) (.jump 0 [])))))) (.jump 0 [])))))) (.jump 0 [])))))] (.let1 .id
  (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.var 64) (.jnz (.var 0) (.jump 0 []) (.let2 .xor (.var
  17) (.imm 1) (.let2 (.cmp .eq .w32) (.var 3) (.var 0) (.jnz (.var 0) (.jump 0 []) (.group [(.jump
  2 [(.var 3), (.var 2), (.var 1), (.var 0)])] (.let2 (.cmp .eq .w32) (.var 4) (.var 19) (.jnz
  (.var 0) (.group [(.group [(.jump 2 [(.var 0), (.var 18), (.var 17), (.var 15)])] (.let1 .id
  (.var 20) (.let2 (.cmp .ult .w64) (.var 0) (.var 69) (.jnz (.var 0) (.let1 .id (.var 22) (.let2
  (.add .w64) (.var 63) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 1)
  (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.cmp .ult
  .w64) (.var 27) (.var 53) (.jnz (.var 0) (.let1 .id (.var 30) (.let2 (.add .w64) (.var 71) (.var
  0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.let2 (.mul .w64) (.var 31) (.imm 4)
  (.let2 (.add .w64) (.var 60) (.var 0) (.store 4 (.var 35) (.var 0) (.let2 (.add .w64) (.var 33)
  (.imm 1) (.jump 0 [(.var 0)]))))))))) (.jump 0 [(.var 28)]))) (.jump 0 [(.var 27)])))))))))
  (.jump 0 [(.var 20)])))))] (.let1 .id (.var 6) (.let2 (.cmp .ult .w64) (.var 39) (.var 0) (.jnz
  (.var 0) (.group [(.group [(.group [(.jump 3 [])] (.let1 .id (.var 8) (.let1 (.sext .w32 .w64)
  (.imm 1) (.let2 (.lshr .w64) (.var 1) (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 57) (.jnz
  (.var 0) (.group [(.let2 (.lshr .w32) (.var 12) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 65) (.var 0) (.let2 (.lshr .w32) (.var 16) (.imm 1)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 69) (.var 0)
  (.load 4 (.var 0) (.let2 .or (.var 0) (.imm 16) (.store 4 (.var 0) (.var 6) (.jump 1
  []))))))))))))] (.let1 .id (.var 12) (.let2 (.add .w64) (.var 65) (.var 0) (.load 1 (.var 0)
  (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1)
  (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 []) (.let2 (.lshr .w32) (.var
  19) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  70) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0
  []) (.jump 1 []))))))))))))))))) (.jump 0 [])))))))] (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.lshr .w64) (.var 41) (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 56) (.jnz (.var 0) (.group
  [(.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64) (.var 44) (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 64) (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.lshr .w64) (.var 48) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 68)
  (.var 0) (.load 4 (.var 0) (.let2 .or (.var 0) (.imm 16) (.store 4 (.var 0) (.var 6) (.jump 1
  []))))))))))))] (.let2 (.add .w64) (.var 63) (.var 43) (.load 1 (.var 0) (.let1 (.trunc .w8)
  (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq .w32)
  (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 []) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr
  .w64) (.var 50) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 68) (.var
  0) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.jump
  1 [])))))))))))))))) (.jump 0 []))))))] (.let2 (.add .w64) (.var 77) (.imm 504) (.load 8 (.var 0)
  (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 80) (.imm 504)
  (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 83) (.imm 504)
  (.store 8 (.var 1) (.var 0) (.jump 0 [])))))) (.jump 0 [])))))) (.jump 0 []))))) (.let2 .and
  (.var 5) (.imm 2147483647) (.let2 .or (.var 0) (.imm 2147483648) (.group [(.jump 1 [(.var 23),
  (.var 2), (.var 1), (.var 0)])] (.let1 (.trunc .w32) (.var 40) (.let2 (.cmp .eq .w32) (.var 23)
  (.var 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 18) (.imm 4) (.let2 (.add .w64) (.var 45) (.var
  0) (.store 4 (.var 4) (.var 0) (.let2 (.add .w64) (.var 20) (.imm 1) (.jump 0 [(.var 24), (.var
  23), (.var 0)]))))) (.group [(.jump 1 [(.var 1), (.var 0), (.var 20)])] (.let2 (.cmp .ult .w64)
  (.var 21) (.var 52) (.jnz (.var 0) (.let2 (.mul .w64) (.var 22) (.imm 4) (.let2 (.add .w64) (.var
  56) (.var 0) (.store 4 (.var 5) (.var 0) (.let2 (.add .w64) (.var 24) (.imm 1) (.jump 0 [(.var
  0), (.var 24)]))))) (.jump 0 [(.var 22), (.imm 1)])))))))))))))))))))))] (.let1 .id (.var 0)
  (.let2 (.cmp .ult .w64) (.var 0) (.var 63) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 64) (.var 0) (.load 4 (.var 0) (.jump 0 [(.var
  0)]))))) (.jump 0 [(.var 2)]))))))))))))) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 7)
  (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0) (.store
  4 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0)])))))
  (.group [(.let2 (.add .w64) (.var 64) (.imm 464) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 10)
  (.var 5) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 68) (.imm 464) (.store 8
  (.var 1) (.var 0) (.jnz (.var 10) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 13) (.jnz (.var
  0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 43) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let2 (.add .w64) (.var 60) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.store 1
  (.var 0) (.var 1) (.let2 (.add .w64) (.var 7) (.imm 1) (.jump 0 [(.var 0)]))))))))) (.let2 (.add
  .w64) (.var 71) (.imm 760) (.store 8 (.imm 1) (.var 0) (.ret [(.imm 1)])))))] (.jump 0 [(.imm
  0)])) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 14) (.jnz (.var 0) (.let2 (.mul .w64) (.var
  1) (.imm 4) (.let2 (.add .w64) (.var 49) (.var 0) (.load 4 (.var 0) (.call 50 [(.var 76), (.var
  21), (.var 0), (.imm 0), (.imm 1)] (.jnz (.var 0) (.let2 (.add .w64) (.var 77) (.imm 104) (.load
  8 (.var 0) (.let2 (.add .w64) (.var 79) (.imm 120) (.load 8 (.var 0) (.let2 (.add .w64) (.var 9)
  (.imm 1) (.jump 0 [(.var 3), (.var 1), (.var 0)])))))) (.group [(.let2 (.cmp .ult .w64) (.var 0)
  (.var 21) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 51) (.var
  0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 68) (.var 0) (.let1 (.trunc
  .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 7) (.imm 1) (.jump 0 [(.var
  0)]))))))))) (.let2 (.add .w64) (.var 79) (.imm 760) (.store 8 (.imm 1) (.var 0) (.ret [(.imm
  1)])))))] (.jump 0 [(.imm 0)]))))))) (.let2 (.add .w64) (.var 36) (.imm 1) (.jump 4 [(.var 4),
  (.var 3), (.var 17), (.var 0)]))))] (.jump 0 [(.var 35), (.var 34), (.imm 0)])))))))))] (.let2
  (.cmp .eq .w64) (.var 3) (.var 20) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl
  .w64) (.var 29) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 34) (.var
  0) (.store 4 (.imm 0) (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 33)
  (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 39) (.var 0) (.store 4 (.imm 0) (.var 0) (.jump 0 [])))))))))))) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 29) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 35) (.var 0) (.let2 (.sub .w64) (.var 9)
  (.var 26) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 2) (.jump 0 []))))))))))))))]
  (.jump 0 [(.var 1)]))))] (.jump 0 [(.var 20), (.imm 0), (.imm 0), (.var 12), (.var
  12)]))))))))))))))))))))) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 3) (.jnz (.var 0)
  (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let2 (.add .w64) (.var 29) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.store 1
  (.var 0) (.var 1) (.let2 (.add .w64) (.var 7) (.imm 1) (.jump 0 [(.var 0)]))))))))) (.group
  [(.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 5) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1)
  (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add
  .w64) (.var 29) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32)
  (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .slt .w32) (.var 1) (.var 0) (.jnz (.var
  0) (.let2 (.add .w64) (.var 52) (.imm 1024) (.store 8 (.imm 1) (.var 0) (.ret [(.imm 0)])))
  (.group [(.let2 (.add .w64) (.var 11) (.imm 1) (.jump 1 [(.var 0)]))] (.let1 .id (.var 7) (.let2
  (.add .w64) (.var 36) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8
  .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz
  (.var 0) (.call 76 [(.var 59), (.var 14)] (.jnz (.var 0) (.jump 0 []) (.ret [(.imm 0)]))) (.jump
  0 []))))))))))))))))))))) (.group [(.let2 (.add .w64) (.var 42) (.imm 1024) (.load 8 (.var 0)
  (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.ret [(.var 0)]))))] (.let2 (.add .w64) (.var 42) (.imm
  152) (.load 8 (.var 0) (.let2 (.add .w64) (.var 44) (.imm 144) (.load 8 (.var 0) (.let2 (.cmp
  .ult .w64) (.var 2) (.var 0) (.jnz (.var 0) (.call 123 [(.var 47)] (.let2 (.cmp .eq .w64) (.var
  0) (.imm 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.jump 0 [])))) (.jump 0 []))))))))))] (.jump 0
  [(.imm 0)]))] (.group [(.let2 (.add .w64) (.var 40) (.imm 464) (.load 8 (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 43) (.imm 56) (.load 8 (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 3) (.let2 (.cmp .uge .w64) (.var 3) (.var 0) (.jnz (.var 0) (.call 49 [(.var
  47)] (.jump 1 [])) (.jump 1 [])))))))))] (.let2 (.add .w64) (.var 40) (.imm 56) (.load 8 (.var 0)
  (.let2 (.cmp .ugt .w64) (.var 0) (.imm 262144) (.jnz (.var 0) (.jump 0 []) (.let2 (.add .w64)
  (.var 43) (.imm 56) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 46) (.imm 40) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 3) (.let2 (.cmp .uge
  .w64) (.var 3) (.var 0) (.jnz (.var 0) (.jump 0 []) (.jump 1 [])))))))))))))))))] (.jump 0 [(.imm
  0)]))))] (.jump 0 [(.var 22), (.var 20), (.imm 0), (.imm 0)]))))] (.jump 0 [(.imm
  0)]))))))))))))))))))))))))))))))))))

theorem ok_244 : UTblOkAt kissatModule kissatSigs 0 244 (.leaf uf_244) :=
  utbl_leaf_of_src (localIdx := 3) mem_of_Substitute rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_substitute_clauses` (id 245, `Src.Substitute[4]`). -/
@[expose] def uf_245 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.ret [(.imm 1)]) (.let2 (.add .w64) (.var 3) (.imm 112) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 5) (.imm 816) (.load 8 (.var 0) (.let2 (.add .w64) (.var 7) (.imm 64) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 9) (.imm 800) (.load 8 (.var 0) (.let2 (.add .w64) (.var 11)
  (.imm 80) (.load 8 (.var 0) (.let2 (.add .w64) (.var 13) (.imm 776) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 15) (.imm 920) (.load 8 (.var 0) (.let2 (.add .w64) (.var 17) (.imm 928) (.load
  8 (.var 0) (.let2 (.add .w64) (.var 19) (.imm 808) (.load 8 (.var 0) (.let2 (.add .w64) (.var 21)
  (.imm 776) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var
  0) (.let2 (.add .w64) (.var 25) (.imm 848) (.load 8 (.var 0) (.let2 (.add .w64) (.var 27) (.imm
  768) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0)
  (.let2 (.add .w64) (.var 31) (.imm 864) (.load 8 (.var 0) (.group [(.let2 (.add .w64) (.var 35)
  (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.mul
  .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 34) (.var 0) (.load 4 (.var 0) (.let2 (.add
  .w64) (.var 6) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 38) (.var
  0) (.load 4 (.var 0) (.let1 (.trunc .w32) (.var 10) (.call 42 [(.var 46), (.var 0)] (.let1 .id
  (.var 0) (.let2 .and (.var 7) (.imm 524288) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var
  0) (.jump 0 [(.var 16), (.var 2)]) (.let2 (.cmp .ult .w32) (.var 5) (.imm 3) (.jnz (.var 0)
  (.jump 0 [(.var 17), (.var 3)]) (.group [(.jnz (.var 1) (.group [(.group [(.group [(.group
  [(.let2 (.cmp .ult .w32) (.var 0) (.var 1) (.jnz (.var 0) (.let2 (.add .w64) (.var 25) (.imm 3)
  (.let1 .id (.var 2) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 59) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64)
  (.var 46) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.let2 (.add .w32)
  (.var 10) (.imm 1) (.jump 0 [(.var 0)])))))))))))) (.group [(.jump 6 [(.var 0), (.var 13)])]
  (.group [(.group [(.let2 (.mul .w64) (.var 25) (.imm 4) (.let2 (.add .w64) (.var 56) (.var 0)
  (.let2 .or (.var 21) (.imm 524288) (.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 63) (.imm
  472) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 3) (.let1 .id (.var 21) (.let2 (.add
  .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 68) (.imm 472) (.store 8 (.var 1) (.var 0)
  (.group [(.group [(.group [(.group [(.jump 6 [(.var 0)])] (.jnz (.var 13) (.jump 0 []) (.let2
  (.cmp .eq .w32) (.var 12) (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 36) (.imm 3) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 68) (.var 0) (.load 4 (.var 0) (.let2
  (.add .w64) (.var 40) (.imm 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 72)
  (.var 0) (.load 4 (.var 0) (.call 74 [(.var 79), (.var 4), (.var 0)] (.let2 (.cmp .eq .w64) (.var
  0) (.imm 20) (.jnz (.var 0) (.ret [(.imm 0)]) (.group [(.let2 (.add .w64) (.var 81) (.imm 760)
  (.store 8 (.imm 1) (.var 0) (.ret [(.imm 1)])))] (.let2 (.cmp .eq .w64) (.var 1) (.imm 2) (.jnz
  (.var 0) (.jump 0 []) (.let2 (.add .w64) (.var 82) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.jump 1 []))))))))))))))))))) (.jump 0
  [])))))] (.jnz (.var 12) (.jump 0 [(.var 35)]) (.let2 (.cmp .eq .w32) (.var 11) (.imm 1) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 35) (.imm 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 67) (.var 0) (.load 4 (.var 0) (.group [(.group [(.jump 2 [(.var 0)])] (.let2 (.lshr
  .w32) (.var 1) (.imm 1) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 77) (.imm 768) (.load 8
  (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.lshr .w32) (.var 6)
  (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 50)
  (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.var 10) (.let2 (.cmp .eq .w32) (.var 0) (.imm
  0) (.jnz (.var 0) (.let2 (.cmp .ult .w64) (.var 53) (.var 56) (.jnz (.var 0) (.let2 (.lshr .w32)
  (.var 14) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 58) (.var 0) (.let2 (.lshr .w32) (.var 18) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 62) (.var 0) (.load 4 (.var 0) (.let2 .or (.var 0)
  (.var 22) (.store 4 (.var 0) (.var 6) (.let2 (.mul .w64) (.var 64) (.imm 4) (.let2 (.add .w64)
  (.var 72) (.var 0) (.store 4 (.var 26) (.var 0) (.let2 (.add .w64) (.var 66) (.imm 1) (.jump 0
  [(.var 0)])))))))))))))))) (.jump 0 [(.var 54)]))) (.jump 0 [(.var 53)]))))))))) (.jump 0 [(.var
  46)]))))))))] (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var
  0) (.jump 0 [(.imm 2)]) (.jump 0 [(.imm 1)]))))))))) (.jump 0 [(.var 36)])))))] (.jnz (.var 12)
  (.jump 0 []) (.let2 (.cmp .eq .w32) (.var 11) (.imm 0) (.jnz (.var 0) (.group [(.let2 (.cmp .ult
  .w64) (.var 0) (.var 37) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64)
  (.var 46) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 45) (.var 0) (.store 4 (.imm 0)
  (.var 0) (.let2 (.add .w64) (.var 8) (.imm 1) (.jump 0 [(.var 0)])))))))))) (.let2 (.add .w64)
  (.var 72) (.imm 1024) (.store 8 (.imm 1) (.var 0) (.ret [(.imm 0)])))))] (.jump 0 [(.imm 0)]))
  (.jump 0 [])))))] (.let2 .and (.var 28) (.imm 4194304) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0)
  (.jnz (.var 0) (.group [(.jump 1 [])] (.let2 (.add .w64) (.var 71) (.imm 496) (.load 8 (.var 0)
  (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 74) (.imm 496)
  (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 77) (.imm 496)
  (.store 8 (.var 1) (.var 0) (.jump 0 [])))))) (.jump 0 [])))))) (.group [(.jump 1 [])] (.let2
  (.add .w64) (.var 71) (.imm 488) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 74) (.imm 488) (.load 8 (.var 0) (.let2 (.sub .w64) (.var
  0) (.imm 1) (.let2 (.add .w64) (.var 77) (.imm 488) (.store 8 (.var 1) (.var 0) (.jump 0 []))))))
  (.jump 0 [])))))))))))))))))))))] (.let2 .and (.var 19) (.imm 4194304) (.let2 (.cmp .eq .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 18) (.jnz (.var
  0) (.group [(.let2 (.lshr .w32) (.var 0) (.imm 1) (.group [(.let2 (.add .w32) (.var 3) (.imm 1)
  (.jump 2 [(.var 0)]))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 52) (.jnz (.var
  0) (.group [(.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 59)
  (.var 0) (.let1 .id (.var 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 62)
  (.var 0) (.load 4 (.var 0) (.let2 .or (.var 0) (.imm 16) (.store 4 (.var 0) (.var 5) (.jump 1
  []))))))))))] (.let1 .id (.var 3) (.let2 (.add .w64) (.var 60) (.var 0) (.load 1 (.var 0) (.let1
  (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2
  (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 []) (.let1 .id (.var 9) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 64) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ne
  .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.jump 1 [])))))))))))))))) (.jump 0
  []))))))] (.jnz (.var 10) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 49) (.var 0) (.load 4 (.var 0) (.jump 0 [(.var 0)]))))) (.let2 (.add .w64) (.var 29)
  (.imm 3) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 63) (.var 0) (.load 4 (.var 0) (.jump 0 [(.var 0)])))))))))
  (.jump 1 [])))] (.jump 0 [(.imm 0)])) (.jump 0 [])))))] (.jnz (.var 3) (.jump 0 []) (.let2 (.cmp
  .ule .w32) (.var 2) (.imm 2) (.jnz (.var 0) (.jump 0 []) (.group [(.jump 2 [(.var 27)])] (.let2
  (.cmp .ult .w32) (.var 3) (.var 16) (.jnz (.var 0) (.let2 (.add .w64) (.var 27) (.imm 2) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 59) (.var 0) (.store 4 (.var 7) (.var 0)
  (.let2 (.add .w64) (.var 30) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 62) (.var 0) (.store 4 (.imm 2) (.var 0) (.group [(.jump 1 [])] (.let2 .and (.var 27) (.imm
  8388608) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 35)
  (.imm 4) (.let2 (.add .w64) (.var 66) (.var 0) (.let2 .or (.var 31) (.imm 8388608) (.store 4
  (.var 0) (.var 1) (.let2 (.add .w64) (.var 38) (.imm 3) (.let1 .id (.var 29) (.let2 (.add .w64)
  (.var 1) (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 73) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.jump 0
  [])))))))))))) (.jump 0 []))))))))))))) (.jump 0 [])))))))))))] (.jump 0 [(.imm 0)]))] (.group
  [(.let2 (.cmp .ult .w32) (.var 1) (.var 12) (.jnz (.var 0) (.let2 (.add .w64) (.var 23) (.imm 3)
  (.let1 .id (.var 3) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 57) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 59) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0)
  (.let2 (.add .w64) (.var 60) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1
  (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sgt .w32) (.var 1) (.var
  0) (.jnz (.var 0) (.jump 1 [(.var 19), (.imm 1), (.var 18)]) (.let2 .xor (.var 7) (.imm 1) (.let1
  .id (.var 0) (.let2 (.add .w64) (.var 56) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0)
  (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0)
  (.jump 1 [(.var 27), (.imm 1), (.var 26)]) (.group [(.let2 (.add .w32) (.var 28) (.imm 1) (.jump
  1 [(.var 0), (.var 1)]))] (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 13) (.let1
  (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id
  (.var 19) (.let2 (.add .w64) (.var 67) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0)
  (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0)
  (.let1 .id (.var 26) (.let2 (.add .w64) (.var 74) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1
  (.var 0) (.var 1) (.let2 (.add .w64) (.var 62) (.imm 3) (.let1 .id (.var 41) (.let2 (.add .w64)
  (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 96) (.var 0)
  (.store 4 (.var 34) (.var 0) (.let2 (.add .w32) (.var 45) (.imm 1) (.jump 0 [(.var
  0)])))))))))))) (.jump 0 [(.var 37)]))))))))) (.jump 0 [(.var
  30)])))))))))))))))))))))))))))))))))) (.jump 1 [(.var 2), (.imm 0), (.var 1)])))] (.jump 0
  [(.imm 0), (.imm 0)])))] (.jnz (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 10) (.jnz
  (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 41)
  (.var 0) (.let2 (.add .w64) (.var 24) (.imm 3) (.let1 .id (.var 5) (.let2 (.add .w64) (.var 1)
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 58) (.var 0) (.load 4
  (.var 0) (.store 4 (.var 0) (.var 6) (.let2 (.add .w32) (.var 10) (.imm 1) (.jump 0 [(.var
  0)])))))))))))) (.jump 1 [(.var 1)])))] (.jump 0 [(.imm 0)])) (.jump 0 [(.var 1)])))] (.let2 .and
  (.var 12) (.imm 4194304) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 .id (.var
  10) (.let2 (.cmp .ule .w64) (.var 0) (.var 37) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0
  [(.imm 0)])))) (.jump 0 [(.imm 0)]))))) (.jump 1 [(.var 19), (.var 5)]))] (.group [(.let2 (.cmp
  .ult .w32) (.var 0) (.var 7) (.jnz (.var 0) (.let2 (.add .w64) (.var 18) (.imm 3) (.let1 .id
  (.var 2) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 52) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.add .w32) (.var 7) (.imm 1) (.jump 1
  [(.var 0)]))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 35) (.jnz (.var 0)
  (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 56) (.var 0)
  (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.var 6) (.jnz (.var 0) (.jump 2 [(.imm 1),
  (.var 14)]) (.let1 .id (.var 7) (.let2 (.add .w64) (.var 58) (.var 0) (.load 1 (.var 0) (.let1
  (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2
  (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 2 [(.imm 1), (.var 21)]) (.jump 0
  []))))))))))))))) (.jump 0 []))))))))))) (.jump 1 [(.imm 0), (.var 1)])))] (.jump 0 [(.imm
  0)])))))))))))))))))) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 5) (.jnz (.var 0) (.let2
  (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0) (.load 4 (.var 0) (.let2
  (.lshr .w32) (.var 0) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 13) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 8) (.imm 1)
  (.jump 0 [(.var 0)])))))))))) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 7) (.jnz (.var 0)
  (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 16) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let2 (.add .w64) (.var 37) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8)
  (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .slt
  .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 52) (.imm 1024) (.store 8 (.imm
  1) (.var 0) (.ret [(.imm 0)]))) (.group [(.let2 (.add .w64) (.var 11) (.imm 1) (.jump 1 [(.var
  0)]))] (.let1 .id (.var 7) (.let2 (.add .w64) (.var 44) (.var 0) (.load 1 (.var 0) (.let1 (.trunc
  .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq
  .w32) (.var 1) (.var 0) (.jnz (.var 0) (.call 76 [(.var 59), (.var 14)] (.jnz (.var 0) (.jump 0
  []) (.ret [(.imm 0)]))) (.jump 0 []))))))))))))))))))))) (.group [(.let2 (.add .w64) (.var 42)
  (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.ret [(.var 0)]))))]
  (.let2 (.add .w64) (.var 42) (.imm 152) (.load 8 (.var 0) (.let2 (.add .w64) (.var 44) (.imm 144)
  (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0) (.call 123 [(.var 47)]
  (.let2 (.cmp .eq .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.jump 0 [])))) (.jump
  0 []))))))))))] (.jump 0 [(.imm 0)]))))] (.jump 0 [(.imm 0)]))))))] (.jump 0 [(.imm 0), (.imm
  0)]))))))))))))))))))))))))))))))))))))

theorem ok_245 : UTblOkAt kissatModule kissatSigs 0 245 (.leaf uf_245) :=
  utbl_leaf_of_src (localIdx := 4) mem_of_Substitute rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_substitute` (id 246, `Src.Substitute[5]`). -/
@[expose] def uf_246 : UFlat :=
  (.call 14 [(.var 0)] (.let1 (.not .w64) (.imm 262144) (.let2 .and (.var 1) (.var 0) (.call 15
  [(.var 3), (.var 0)] (.let2 (.add .w64) (.var 3) (.imm 432) (.load 8 (.var 0) (.let1 (.sext .w32
  .w64) (.imm 34) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.load
  4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.let1 (.sext .w32 .w64) (.imm 34) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 7) (.var 0) (.store 4 (.imm 0) (.var 0)
  (.group [(.let2 (.add .w64) (.var 13) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var
  0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 1)]) (.call 90 [(.var 16), (.imm 0)] (.group [(.call 8
  [(.var 0)] (.call 5 [(.imm 4576918229304087675), (.var 0)] (.call 9 [(.var 0)] (.group [(.group
  [(.group [(.group [(.ret [(.var 0)])] (.let2 (.add .w64) (.var 23) (.imm 1024) (.load 8 (.var 0)
  (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 20)]) (.jump 0 [(.imm
  1)]))))))] (.let2 (.add .w64) (.var 23) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .eq .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 26) (.imm 760) (.load 8 (.var 0) (.let2
  (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 29) (.imm 160) (.load 8
  (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 32)
  (.imm 512) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 124
  [(.var 35)] (.let2 (.cmp .ne .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.group [(.ret [(.var 0)])]
  (.let2 (.add .w64) (.var 37) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.jump 0 [(.imm 20)]) (.jump 0 [(.imm 1)])))))) (.jump 0 [])))) (.jump 0
  []))))) (.jump 0 []))))) (.jump 0 []))))) (.jump 0 []))))))] (.jnz (.var 1) (.let2 (.add .w64)
  (.var 23) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 26) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.call 135 [(.var 29)] (.let2 (.add .w64) (.var 29) (.imm 760) (.load 8 (.var
  0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 1)]) (.call 14 [(.var
  32)] (.let2 .or (.var 0) (.imm 262144) (.call 15 [(.var 34), (.var 0)] (.let2 (.add .w64) (.var
  34) (.imm 152) (.store 8 (.imm 0) (.var 0) (.call 123 [(.var 35)] (.let2 (.cmp .eq .w64) (.var 0)
  (.imm 1) (.jnz (.var 0) (.ret [(.imm 20)]) (.jump 0 [])))))))))))))) (.jump 0 []))))) (.jump 0
  []))))) (.jump 0 [])))] (.group [(.let2 (.cmp .ult .w64) (.var 0) (.imm 2) (.jnz (.var 0) (.let2
  (.add .w64) (.var 24) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 27) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .eq .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 30) (.imm 1064) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 32) (.imm 792) (.load 8 (.var 0) (.call 242 [(.var 34)] (.let2 (.add
  .w64) (.var 35) (.imm 1136) (.load 8 (.var 0) (.let2 (.add .w64) (.var 37) (.imm 1024) (.load 8
  (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 20)]) (.call 243
  [(.var 40), (.var 5)] (.jnz (.var 0) (.group [(.group [(.group [(.let2 (.add .w64) (.var 43)
  (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 4
  [(.var 3), (.var 23)]) (.call 245 [(.var 46)] (.jnz (.var 0) (.let2 (.add .w64) (.var 47) (.imm
  760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 4 [(.var
  7), (.var 27)]) (.group [(.let2 (.add .w64) (.var 27) (.imm 1) (.jnz (.var 41) (.jump 4 [(.var
  8), (.var 0)]) (.let2 (.cmp .ugt .w64) (.var 14) (.var 30) (.jnz (.var 0) (.jump 5 [(.var 9),
  (.var 1)]) (.jump 4 [(.var 9), (.var 1)])))))] (.let2 (.add .w64) (.var 50) (.imm 1064) (.load 8
  (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.var 20) (.jnz (.var 0) (.let2 (.add .w64) (.var 53)
  (.imm 792) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.var 21) (.jnz (.var 0) (.jump 5
  [(.var 13), (.var 33)]) (.jump 0 []))))) (.jump 0 [])))))))))) (.ret [(.imm 20)])))))))] (.group
  [(.call 244 [(.var 42)] (.jnz (.var 0) (.jump 1 [(.imm 1)]) (.ret [(.imm 20)])))] (.let2 (.cmp
  .eq .w64) (.var 19) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.jnz (.var 1) (.jump 0 []) (.jump 1
  [(.var 21)]))))))] (.let2 (.cmp .ugt .w64) (.var 19) (.imm 0) (.jnz (.var 0) (.jnz (.var 1)
  (.jump 0 []) (.jump 3 [(.var 21), (.var 20)])) (.jump 0 []))))] (.let2 (.cmp .ugt .w64) (.var 6)
  (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.let2 (.add .w64) (.var 42) (.imm 1064) (.load 8
  (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.var 12) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0
  [(.imm 0)])))))))) (.ret [(.imm 20)])))))))))))))) (.jump 1 [(.var 8), (.var 7)]))))) (.jump 1
  [(.var 5), (.var 4)]))))) (.jump 1 [(.var 2), (.var 1)])))] (.jump 0 [(.imm 0), (.imm 0)]))))))]
  (.let2 (.add .w64) (.var 17) (.imm 600) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.var
  2) (.jnz (.var 0) (.let2 (.add .w64) (.var 20) (.imm 600) (.load 8 (.var 0) (.let2 (.sub .w64)
  (.var 0) (.var 5) (.jump 0 [(.var 0)])))) (.jump 0 [(.imm 0)])))))))))))] (.let2 (.add .w64)
  (.var 13) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.call 70 [(.var 16), (.imm 0)] (.jump 0 [])) (.jump 0 [])))))))))))))))))))))

theorem ok_246 : UTblOkAt kissatModule kissatSigs 0 246 (.leaf uf_246) :=
  utbl_leaf_of_src (localIdx := 5) mem_of_Substitute rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_enter_dense_mode_opts` (id 248, `Src.Dense[1]`). -/
@[expose] def uf_248 : UFlat :=
  (.group [(.let2 (.add .w64) (.var 2) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0)
  (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 5) (.imm 1016) (.load 8 (.var
  0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 1)]) (.call 124 [(.var
  8)] (.let2 (.cmp .ne .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.group [(.group
  [(.let2 (.add .w64) (.var 10) (.imm 1016) (.store 8 (.imm 1) (.var 0) (.ret [(.imm 1)])))] (.jnz
  (.var 9) (.let2 (.add .w64) (.var 10) (.imm 64) (.load 8 (.var 0) (.let2 (.add .w64) (.var 12)
  (.imm 112) (.load 8 (.var 0) (.let2 (.add .w64) (.var 14) (.imm 776) (.load 8 (.var 0) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.group [(.let2 (.add .w64) (.var
  19) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2
  (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.load 4 (.var 0) (.let2 (.add
  .w64) (.var 6) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 13) (.var
  0) (.load 4 (.var 0) (.group [(.let1 (.trunc .w32) (.var 10) (.call 42 [(.var 30), (.var 0)]
  (.let1 .id (.var 0) (.jump 1 [(.var 0)]))))] (.let2 .or (.imm 524288) (.imm 4194304) (.let2 .and
  (.var 5) (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.cmp .uge .w32)
  (.var 3) (.imm 3) (.jnz (.var 0) (.group [(.group [(.jump 2 [])] (.jnz (.var 1) (.let2 (.add
  .w64) (.var 35) (.imm 800) (.load 8 (.var 0) (.let2 (.add .w64) (.var 37) (.imm 776) (.load 8
  (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 11) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 22) (.imm 3) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32)
  (.var 0) (.imm 1) (.group [(.let2 (.add .w32) (.var 8) (.imm 1) (.jump 1 [(.var 0)]))] (.let1 .id
  (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 10) (.jnz (.var 0) (.let1 .id (.var 2) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 41)
  (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1
  (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id
  (.var 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0) (.let1 .id
  (.var 14) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0) (.load 4
  (.var 0) (.let2 .or (.var 0) (.imm 16) (.store 4 (.var 0) (.var 5) (.jump 0 [])))))))))) (.jump 0
  []))))))))))) (.jump 0 [])))))))))))) (.let2 (.mul .w64) (.var 22) (.imm 4) (.let2 (.add .w64)
  (.var 28) (.var 0) (.let2 .or (.var 18) (.imm 524288) (.store 4 (.var 0) (.var 1) (.let2 (.add
  .w64) (.var 44) (.imm 472) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 3) (.let1 .id
  (.var 18) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 49) (.imm 472) (.store 8
  (.var 1) (.var 0) (.group [(.jump 2 [(.var 15)])] (.let2 (.add .w64) (.var 50) (.imm 488) (.load
  8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 53)
  (.imm 488) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 56)
  (.imm 488) (.store 8 (.var 1) (.var 0) (.jump 0 [])))))) (.jump 0 [])))))))))))))))))))] (.jump 0
  [(.imm 0)])))))) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 7) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 18) (.imm 3) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0) (.load 4 (.var 0) (.let2 .and (.var
  14) (.imm 2147483647) (.let1 (.trunc .w32) (.var 25) (.call 50 [(.var 45), (.var 2), (.var 1),
  (.var 0), (.imm 2)] (.jnz (.var 0) (.let2 (.add .w32) (.var 10) (.imm 1) (.jump 0 [(.var 0)]))
  (.let2 (.add .w64) (.var 46) (.imm 760) (.store 8 (.imm 0) (.var 0) (.call 149 [(.var 47)] (.ret
  [(.imm 0)])))))))))))))) (.jump 1 [(.var 1)])))] (.jump 0 [(.imm 0)]))))] (.group [(.let2 (.cmp
  .ult .w32) (.var 0) (.var 5) (.jnz (.var 0) (.let2 (.add .w64) (.var 16) (.imm 3) (.let1 .id
  (.var 2) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 25) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.add .w32) (.var 7) (.imm 1) (.jump 1
  [(.var 0)]))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 24) (.jnz (.var 0)
  (.let1 .id (.var 2) (.let2 (.add .w64) (.var 32) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8)
  (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sgt
  .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 2 [(.imm 1), (.var 16)]) (.jump 0 [])))))))))
  (.jump 0 []))))))))))) (.jump 1 [(.imm 0), (.var 1)])))] (.jump 0 [(.imm 0)]))) (.jump 0 [])))
  (.jump 0 []))))))))))))) (.jump 1 [])))))] (.jump 0 [(.imm 0)])))))))))) (.jump 0 [])))] (.jnz
  (.var 8) (.call 140 [(.var 10)] (.jump 0 [])) (.call 137 [(.var 10)] (.jump 0 [])))))))))))))))]
  (.let2 (.add .w64) (.var 2) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.call 70 [(.var 5), (.imm 0)] (.jump 0 [])) (.jump 0 []))))))

theorem ok_248 : UTblOkAt kissatModule kissatSigs 0 248 (.leaf uf_248) :=
  utbl_leaf_of_src (localIdx := 1) mem_of_Dense rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_enter_dense_mode_extended` (id 249, `Src.Dense[2]`). -/
@[expose] def uf_249 : UFlat :=
  (.call 248 [(.var 1), (.var 0), (.imm 0)] (.ret [(.var 0)]))

theorem ok_249 : UTblOkAt kissatModule kissatSigs 0 249 (.leaf uf_249) :=
  utbl_leaf_of_src (localIdx := 2) mem_of_Dense rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_enter_dense_mode_cong` (id 250, `Src.Dense[3]`). -/
@[expose] def uf_250 : UFlat :=
  (.call 248 [(.var 0), (.imm 0), (.imm 1)] (.ret [(.var 0)]))

theorem ok_250 : UTblOkAt kissatModule kissatSigs 0 250 (.leaf uf_250) :=
  utbl_leaf_of_src (localIdx := 3) mem_of_Dense rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_enter_dense_mode` (id 251, `Src.Dense[4]`). -/
@[expose] def uf_251 : UFlat :=
  (.call 248 [(.var 0), (.imm 1), (.imm 0)] (.ret [(.var 0)]))

theorem ok_251 : UTblOkAt kissatModule kissatSigs 0 251 (.leaf uf_251) :=
  utbl_leaf_of_src (localIdx := 4) mem_of_Dense rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_resume_sparse_nosort` (id 252, `Src.Dense[5]`). -/
@[expose] def uf_252 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 1016) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 1)
  (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret
  [(.imm 20)]) (.let2 (.add .w64) (.var 4) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 136 [(.var 7)] (.call 135 [(.var 7)]
  (.let2 (.add .w64) (.var 7) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 10) (.imm 152) (.store 8 (.imm 0) (.var
  0) (.call 123 [(.var 11)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 13) (.imm 1024) (.store 8 (.imm 1) (.var 0) (.ret [(.imm 20)]))) (.let2 (.add .w64)
  (.var 13) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.group [(.ret [(.imm 1)])] (.let2 (.add .w64) (.var 16) (.imm 160) (.load 8
  (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 19)
  (.imm 512) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 124
  [(.var 22)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.ret [(.imm 20)]) (.let2
  (.cmp .ne .w64) (.var 1) (.imm 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.jump 0 [])))))) (.jump 0
  []))))) (.jump 0 [])))))))))))))))))))))))))))))))

theorem ok_252 : UTblOkAt kissatModule kissatSigs 0 252 (.leaf uf_252) :=
  utbl_leaf_of_src (localIdx := 5) mem_of_Dense rfl rfl (by t_kernel_rfl)

end

end LeanQbe.T.Examples.Kissat.NvCdcl
