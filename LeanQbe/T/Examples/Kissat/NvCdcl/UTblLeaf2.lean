/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.NvCdcl.Sigs
import LeanQbe.T.FlatLemmas

/-!
# Kissat `UTbl` Leaf Certification Partition 2 (`NvCdcl.UTblLeaf2`)

Certifies 33 pre-compiled `UFlat` leaves via `utbl_leaf_of_src` + `t_kernel_rfl`
(`0` `Kissat.Proof.*` imports, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full

public section

/-- `UFlat` for `kissat_factor_flush_large` (id 60, `Src.Watch[16]`). -/
@[expose] noncomputable def uf_60 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 776) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 4) (.imm 104) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 6) (.imm 120) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var
  5) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 2) (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 7) (.var 0) (.load 4 (.var 0) (.let1 .id
  (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 8) (.var 0) (.let2 (.add
  .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 14) (.var
  0) (.load 4 (.var 0) (.let1 .id (.var 0) (.group [(.let2 (.add .w64) (.var 14) (.imm 1) (.jump 1
  [(.var 0)]))] (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var
  8) (.var 1) (.group [(.let2 (.cmp .ult .w64) (.var 1) (.var 2) (.jnz (.var 0) (.let2 (.mul .w64)
  (.var 2) (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64)
  (.var 5) (.imm 1) (.group [(.jump 1 [(.var 1), (.var 0)])] (.let2 .and (.var 1) (.imm 2147483648)
  (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 7) (.imm 4)
  (.let2 (.add .w64) (.var 27) (.var 0) (.store 4 (.var 5) (.var 0) (.let2 (.add .w64) (.var 9)
  (.imm 1) (.jump 0 [(.var 0)]))))) (.jump 0 [(.var 7)]))))))))) (.group [(.let2 (.cmp .ult .w64)
  (.var 0) (.var 4) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var
  23) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0
  [(.var 0)]))))) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 22) (.var 0) (.let2
  (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 28)
  (.var 0) (.let2 (.sub .w64) (.var 8) (.var 19) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0)
  (.var 2) (.let2 (.add .w64) (.var 37) (.imm 464) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 14)
  (.var 12) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 41) (.imm 464) (.store 8
  (.var 1) (.var 0) (.jump 2 [])))))))))))))))))] (.jump 0 [(.var 1)]))))] (.jump 0 [(.var 9),
  (.var 9)]))) (.jump 0 []))))))))))))))))) (.group [(.ret [])] (.let2 (.add .w64) (.var 10) (.imm
  464) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 2) (.let2 (.add .w64) (.var 13) (.imm
  40) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.call 49 [(.var
  16)] (.jump 0 [])) (.jump 0 [])))))))))))] (.jump 0 [(.imm 0)]))))))))))

theorem ok_60 : UTblOkAt kissatModule kissatSigs 0 60 (.leaf uf_60) :=
  utbl_leaf_of_src (localIdx := 16) mem_of_Watch rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_deactivate_variable` (id 65, `Src.Backtrack[0]`). -/
@[expose] noncomputable def uf_65 : UFlat :=
  (.let2 (.add .w64) (.var 2) (.imm 776) (.load 8 (.var 0) (.let1 .id (.var 3) (.let2 (.cmp .uge
  .w64) (.var 0) (.var 1) (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 6) (.imm 800) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 8) (.imm 64) (.load 8 (.var 0) (.let1 .id (.var 9) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 4) (.var 0) (.load 4 (.var 0) (.let2 .and (.var
  0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.group [(.let1 .id (.var 15) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 10) (.var 0) (.let1 .id (.var 18) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 13) (.var 0) (.load 4 (.var 0) (.let1 (.not
  .w32) (.imm 1) (.let2 .and (.var 1) (.var 0) (.let2 .or (.var 0) (.var 23) (.store 4 (.var 0)
  (.var 7) (.let2 (.add .w64) (.var 26) (.imm 368) (.load 8 (.var 0) (.let2 (.add .w64) (.var 28)
  (.imm 376) (.load 8 (.var 0) (.let2 (.add .w64) (.var 30) (.imm 384) (.load 8 (.var 0) (.let1 .id
  (.var 31) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 35) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 8)
  (.var 0) (.load 4 (.var 0) (.group [(.let2 (.add .w64) (.var 40) (.imm 208) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 42) (.imm 200) (.load 8 (.var 0) (.let2 (.add .w64) (.var 44) (.imm 248)
  (.load 8 (.var 0) (.let1 .id (.var 45) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 6) (.var 0) (.load 4 (.var 0) (.group [(.ret [])] (.let2 (.cmp .ugt .w64) (.var 4) (.imm 0)
  (.jnz (.var 0) (.let2 (.cmp .ule .w64) (.var 5) (.var 47) (.jnz (.var 0) (.let1 .id (.var 2)
  (.let2 (.cmp .ult .w64) (.var 0) (.var 7) (.jnz (.var 0) (.let1 .id (.var 4) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32)
  (.var 0) (.var 57) (.jnz (.var 0) (.let2 (.sub .w64) (.var 13) (.imm 1) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0) (.load 4 (.var 0) (.let2 (.sub .w64) (.var 17)
  (.imm 1) (.let2 (.add .w64) (.var 64) (.imm 248) (.store 8 (.var 1) (.var 0) (.let1 .id (.var 64)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 25) (.var 0) (.store 4 (.imm
  4294967295) (.var 0) (.group [(.jump 1 [])] (.let2 (.cmp .ne .w32) (.var 5) (.var 67) (.jnz (.var
  0) (.let1 .id (.var 6) (.let2 (.cmp .ult .w64) (.var 0) (.var 66) (.jnz (.var 0) (.let1 .id (.var
  21) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 29) (.var 0) (.store 4 (.var
  11) (.var 0) (.let1 .id (.var 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  34) (.var 0) (.store 4 (.var 27) (.var 0) (.call 61 [(.var 77), (.var 14)] (.call 62 [(.var 77),
  (.var 14)] (.jump 0 []))))))))))) (.jump 0 [])))) (.jump 0 []))))))))))))))) (.jump 0 [])))))))
  (.jump 0 [])))) (.jump 0 []))) (.jump 0 []))))))))))))))] (.group [(.group [(.let1 .id (.var 39)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0) (.store 4 (.imm
  4294967295) (.var 0) (.let1 .id (.var 42) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 15) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.group [(.group [(.jump 4 [])] (.let1
  .id (.var 6) (.let2 (.cmp .uge .w64) (.var 0) (.var 43) (.jnz (.var 0) (.let1 .id (.var 12)
  (.let2 (.add .w64) (.var 49) (.imm 616) (.store 8 (.var 1) (.var 0) (.jump 0 [])))) (.let1 .id
  (.var 8) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 22) (.var 0) (.store 4
  (.var 15) (.var 0) (.jump 0 [])))))))))] (.let1 .id (.var 10) (.let2 (.cmp .uge .w64) (.var 0)
  (.var 43) (.jnz (.var 0) (.let1 .id (.var 8) (.let2 (.add .w64) (.var 49) (.imm 608) (.store 8
  (.var 1) (.var 0) (.jump 0 [])))) (.let1 .id (.var 12) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 20) (.var 0) (.store 4 (.var 11) (.var 0) (.jump 0 [])))))))))))))))))]
  (.let2 (.add .w64) (.var 40) (.imm 624) (.load 8 (.var 0) (.let1 .id (.var 41) (.let2 (.cmp .eq
  .w64) (.var 1) (.var 0) (.jnz (.var 0) (.group [(.group [(.jump 2 [])] (.let1 .id (.var 0) (.let2
  (.cmp .uge .w64) (.var 0) (.var 42) (.jnz (.var 0) (.let2 (.add .w64) (.var 47) (.imm 624)
  (.store 8 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 48) (.imm 632) (.store 8 (.imm 0)
  (.var 0) (.jump 0 []))))) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 48) (.imm 624) (.store 8
  (.var 1) (.var 0) (.let1 .id (.var 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 19) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 54) (.imm 632)
  (.store 8 (.var 1) (.var 0) (.jump 0 [])))))))))))))))] (.let1 .id (.var 4) (.let2 (.cmp .uge
  .w64) (.var 0) (.var 41) (.jnz (.var 0) (.jump 0 [(.var 10)]) (.jump 0 [(.var 6)]))))) (.jump 0
  [])))))))] (.let1 .id (.var 4) (.let2 (.cmp .ult .w64) (.var 0) (.var 37) (.jnz (.var 0) (.jump 0
  []) (.let1 .id (.var 2) (.let2 (.cmp .ult .w64) (.var 0) (.var 39) (.jnz (.var 0) (.jump 0 [])
  (.let2 (.add .w64) (.var 44) (.imm 608) (.load 8 (.var 0) (.let1 .id (.var 45) (.let2 (.cmp .eq
  .w64) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 []) (.let2 (.add .w64) (.var 48) (.imm 616)
  (.load 8 (.var 0) (.let1 .id (.var 49) (.let2 (.cmp .eq .w64) (.var 1) (.var 0) (.jnz (.var 0)
  (.jump 0 []) (.jump 1 []))))))))))))))))))))))))))))))))))))))))))))] (.jnz (.var 0) (.let1 .id
  (.var 15) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add
  .w64) (.var 9) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32)
  (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 25) (.imm 792) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.let2 (.add .w64) (.var 28) (.imm 792) (.load 8 (.var 0) (.let2 (.sub .w64)
  (.var 0) (.imm 1) (.let2 (.add .w64) (.var 31) (.imm 792) (.store 8 (.var 1) (.var 0) (.jump 0
  [])))))) (.jump 0 []))))) (.jump 0 []))))))))))) (.jump 0 []))))))))))))))))))

theorem ok_65 : UTblOkAt kissatModule kissatSigs 0 65 (.leaf uf_65) :=
  utbl_leaf_of_src (localIdx := 0) mem_of_Backtrack rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_assign_at_level` (id 66, `Src.Backtrack[1]`). -/
@[expose] noncomputable def uf_66 : UFlat :=
  (.let2 (.lshr .w32) (.var 2) (.imm 1) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 5) (.imm 776)
  (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 2) (.var 0) (.jnz (.var 0) (.ret []) (.let2 (.add
  .w64) (.var 8) (.imm 144) (.load 8 (.var 0) (.let2 (.add .w64) (.var 10) (.imm 768) (.load 8
  (.var 0) (.let2 (.cmp .uge .w64) (.var 2) (.var 0) (.jnz (.var 0) (.ret []) (.let2 (.add .w64)
  (.var 13) (.imm 64) (.load 8 (.var 0) (.let1 .id (.var 14) (.let2 (.add .w64) (.var 1) (.var 0)
  (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8
  .w32) (.var 1) (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0) (.ret []) (.let2 (.add
  .w64) (.var 22) (.imm 224) (.load 8 (.var 0) (.let2 (.add .w64) (.var 24) (.imm 80) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 26) (.imm 88) (.load 8 (.var 0) (.let2 (.add .w64) (.var 28)
  (.imm 96) (.load 8 (.var 0) (.let2 (.add .w64) (.var 30) (.imm 360) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 32) (.imm 800) (.load 8 (.var 0) (.let1 .id (.var 33) (.let2 (.add .w64) (.var
  20) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.let2 .xor (.var 36) (.imm
  1) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 24) (.var 0) (.let1 (.neg .w32) (.imm 1) (.let1
  (.trunc .w8) (.var 0) (.store 1 (.var 0) (.var 2) (.group [(.group [(.let1 .id (.var 38) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0) (.store 4 (.var 42) (.var 0)
  (.group [(.let1 .id (.var 41) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 15)
  (.var 0) (.let2 (.add .w64) (.var 48) (.imm 144) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0)
  (.store 4 (.var 0) (.var 3) (.let2 (.add .w64) (.var 51) (.imm 144) (.load 8 (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0) (.store 4 (.var 54) (.var 0)
  (.let2 (.add .w64) (.var 55) (.imm 144) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1)
  (.let2 (.add .w64) (.var 58) (.imm 144) (.store 8 (.var 1) (.var 0) (.ret []))))))))))))))))))]
  (.let2 (.cmp .eq .w32) (.var 42) (.imm 0) (.jnz (.var 0) (.let1 .id (.var 42) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0) (.store 4 (.imm 4294967295) (.var 0)
  (.call 65 [(.var 49), (.var 45), (.imm 0)] (.let2 (.add .w64) (.var 49) (.imm 512) (.load 8 (.var
  0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 52) (.imm 512) (.store 8 (.var
  1) (.var 0) (.jump 0 []))))))))))) (.let1 .id (.var 42) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 20) (.var 0) (.store 4 (.var 47) (.var 0) (.jump 0 []))))))))))))]
  (.let2 (.add .w64) (.var 42) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.let1 .id (.var 41) (.let2 (.add .w64) (.var 22) (.var 0) (.group [(.let1
  (.trunc .w8) (.var 0) (.store 1 (.var 0) (.var 2) (.jump 1 [])))] (.let2 .and (.var 46) (.imm 1)
  (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 (.neg .w32) (.imm 1) (.let1
  (.trunc .w8) (.var 0) (.let1 (.sext .w8 .w32) (.var 0) (.jump 0 [(.var 0)])))) (.let1 (.trunc
  .w8) (.imm 1) (.let1 (.sext .w8 .w32) (.var 0) (.jump 0 [(.var 0)]))))))))) (.jump 0 []))))))]
  (.let1 .id (.var 38) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 10) (.var 0)
  (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 48) (.imm 792) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var
  0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 51) (.imm 792) (.load 8 (.var 0) (.let2 (.sub
  .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 54) (.imm 792) (.store 8 (.var 1) (.var 0)
  (.jump 0 [])))))) (.jump 0 []))))) (.jump 0
  [])))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem ok_66 : UTblOkAt kissatModule kissatSigs 0 66 (.leaf uf_66) :=
  utbl_leaf_of_src (localIdx := 1) mem_of_Backtrack rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_assign` (id 67, `Src.Backtrack[2]`). -/
@[expose] noncomputable def uf_67 : UFlat :=
  (.let2 (.add .w64) (.var 2) (.imm 160) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0) (.call 66
  [(.var 5), (.var 4), (.var 3), (.var 0)] (.ret [])))))

theorem ok_67 : UTblOkAt kissatModule kissatSigs 0 67 (.leaf uf_67) :=
  utbl_leaf_of_src (localIdx := 2) mem_of_Backtrack rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_update_target_and_best_phases` (id 68, `Src.Backtrack[3]`). -/
@[expose] noncomputable def uf_68 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 3) (.imm 552) (.load 8 (.var 0) (.let2 (.cmp
  .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 6) (.imm 64) (.load
  8 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 392) (.load 8 (.var 0) (.let2 (.add .w64) (.var 10)
  (.imm 400) (.load 8 (.var 0) (.let2 (.add .w64) (.var 12) (.imm 776) (.load 8 (.var 0) (.group
  [(.group [(.group [(.ret [])] (.let2 (.add .w64) (.var 15) (.imm 656) (.load 8 (.var 0) (.let2
  (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 18) (.imm 656) (.store
  8 (.var 4) (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 6) (.jnz (.var 0) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 2) (.var 0) (.let2 (.add .w64) (.var 15)
  (.var 0) (.load 1 (.var 0) (.group [(.let2 (.add .w64) (.var 5) (.imm 1) (.jump 1 [(.var 0)]))]
  (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1)
  (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 17) (.var 9)
  (.store 1 (.var 5) (.var 0) (.jump 0 []))) (.jump 0 []))))))))))) (.jump 1 [])))] (.jump 0 [(.imm
  0)])))) (.jump 0 []))))))] (.let2 (.add .w64) (.var 15) (.imm 648) (.load 8 (.var 0) (.let2 (.cmp
  .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 18) (.imm 648) (.store 8
  (.var 4) (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 6) (.jnz (.var 0) (.let1 (.sext
  .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 2) (.var 0) (.let2 (.add .w64) (.var 15) (.var 0)
  (.load 1 (.var 0) (.group [(.let2 (.add .w64) (.var 5) (.imm 1) (.jump 1 [(.var 0)]))] (.let1
  (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2
  (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 19) (.var 9) (.store 1
  (.var 5) (.var 0) (.jump 0 []))) (.jump 0 []))))))))))) (.jump 1 [])))] (.jump 0 [(.imm 0)]))))
  (.jump 0 []))))))] (.let2 (.add .w64) (.var 14) (.imm 792) (.load 8 (.var 0) (.let2 (.cmp .ugt
  .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 17) (.imm 792) (.load 8 (.var 0)
  (.let2 (.sub .w64) (.var 5) (.var 0) (.jump 0 [(.var 0)])))) (.jump 0 [(.imm
  0)]))))))))))))))))))))))

theorem ok_68 : UTblOkAt kissatModule kissatSigs 0 68 (.leaf uf_68) :=
  utbl_leaf_of_src (localIdx := 3) mem_of_Backtrack rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_backtrack_without_updating_phases` (id 69, `Src.Backtrack[4]`). -/
@[expose] noncomputable def uf_69 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 0) (.var
  2) (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 4) (.imm 832) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 6) (.imm 144) (.load 8 (.var 0) (.let2 (.add .w64) (.var 7) (.imm 1) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 4) (.var 0) (.load 4 (.var 0) (.let1 .id (.var
  0) (.group [(.group [(.let2 (.add .w64) (.var 17) (.imm 792) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 0) (.var 2) (.let2 (.add .w64) (.var 20) (.imm 792) (.store 8 (.var 1) (.var 0) (.let2
  (.add .w64) (.var 21) (.imm 144) (.store 8 (.var 7) (.var 0) (.group [(.group [(.let2 (.add .w64)
  (.var 22) (.imm 160) (.store 8 (.var 22) (.var 0) (.ret [])))] (.let2 (.add .w64) (.var 22) (.imm
  152) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.var 9) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 25) (.imm 152) (.store 8 (.var 11) (.var 0) (.jump 0 []))) (.jump 0 []))))))] (.let2
  (.add .w64) (.var 22) (.imm 152) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.var 10)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 25) (.imm 152) (.store 8 (.var 12) (.var 0) (.jump 0
  []))) (.jump 0 [])))))))))))))] (.let2 (.add .w64) (.var 14) (.imm 552) (.load 8 (.var 0) (.let2
  (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 17) (.imm 64) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 19) (.imm 80) (.load 8 (.var 0) (.let2 (.add .w64) (.var 21)
  (.imm 88) (.load 8 (.var 0) (.let2 (.add .w64) (.var 23) (.imm 96) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 25) (.imm 360) (.load 8 (.var 0) (.let2 (.add .w64) (.var 27) (.imm 800) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 29) (.imm 776) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult
  .w64) (.var 1) (.var 26) (.jnz (.var 0) (.let2 (.mul .w64) (.var 2) (.imm 4) (.let2 (.add .w64)
  (.var 11) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.group [(.let2 (.add
  .w64) (.var 8) (.imm 1) (.jump 1 [(.var 2), (.var 0), (.var 1)]))] (.group [(.group [(.jump 2
  [(.var 8), (.var 0)])] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 9) (.jnz (.var
  0) (.let1 .id (.var 3) (.let2 (.add .w64) (.var 23) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.store
  1 (.var 0) (.var 1) (.let2 .xor (.var 6) (.imm 1) (.let1 .id (.var 0) (.let2 (.add .w64) (.var
  27) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.let1 .id (.var 9) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 29) (.var 0) (.store 4 (.imm 0) (.var 0)
  (.let1 .id (.var 12) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0)
  (.store 4 (.imm 4294967295) (.var 0) (.group [(.call 63 [(.var 55), (.var 16)] (.jump 1 [(.var
  0)]))] (.let1 .id (.var 15) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 27)
  (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 26) (.imm 1) (.jump 0 [(.var 0)])) (.jump 0 [(.var
  26)])))))))))))))))))))))))))) (.jump 0 [(.var 7)])))))] (.let1 .id (.var 0) (.let2 (.cmp .ult
  .w64) (.var 0) (.var 9) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 22) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.cmp .ule
  .w64) (.var 0) (.var 45) (.jnz (.var 0) (.let2 (.mul .w64) (.var 15) (.imm 4) (.let2 (.add .w64)
  (.var 23) (.var 0) (.store 4 (.var 11) (.var 0) (.let1 .id (.var 10) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0) (.let1 (.trunc .w32) (.var 20) (.store 4 (.var 0)
  (.var 1) (.let2 (.add .w64) (.var 21) (.imm 1) (.jump 1 [(.var 0), (.var 20)])))))))))) (.jump 0
  [])))))))) (.jump 0 [])))))))))) (.jump 1 [(.var 3), (.var 2), (.var 1)])))] (.jump 0 [(.var 17),
  (.var 17), (.imm 0)])))))))))))))))) (.let2 (.add .w64) (.var 17) (.imm 64) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 19) (.imm 80) (.load 8 (.var 0) (.let2 (.add .w64) (.var 21) (.imm 88)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 23) (.imm 96) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 25) (.imm 360) (.load 8 (.var 0) (.let2 (.add .w64) (.var 27) (.imm 384) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 29) (.imm 800) (.load 8 (.var 0) (.let2 (.add .w64) (.var 31) (.imm 776)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 33) (.imm 632) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 35) (.imm 624) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 3) (.var 34) (.jnz
  (.var 0) (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0) (.load 4
  (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.group [(.let2 (.add .w64) (.var 12) (.imm 1)
  (.jump 1 [(.var 4), (.var 0), (.var 3), (.var 2), (.var 1)]))] (.group [(.group [(.jump 2 [(.var
  12), (.var 2), (.var 1), (.var 0)])] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var
  15) (.jnz (.var 0) (.let1 .id (.var 3) (.let2 (.add .w64) (.var 31) (.var 0) (.let1 (.trunc .w8)
  (.imm 0) (.store 1 (.var 0) (.var 1) (.let2 .xor (.var 6) (.imm 1) (.let1 .id (.var 0) (.let2
  (.add .w64) (.var 35) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.let1
  .id (.var 9) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 37) (.var 0) (.store 4
  (.imm 0) (.var 0) (.let1 .id (.var 12) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 38) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.group [(.let1 .id (.var 16) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 36) (.var 0) (.load 4 (.var 0) (.let1 .id
  (.var 0) (.group [(.jump 2 [(.var 7), (.var 1), (.var 0)])] (.let2 (.cmp .ugt .w64) (.var 0)
  (.var 27) (.jnz (.var 0) (.let1 .id (.var 22) (.jump 0 [(.var 2), (.var 0)])) (.jump 0 [(.var
  28), (.var 27)])))))))))] (.let1 .id (.var 15) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 33) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 28) (.imm 1) (.jump 0 [(.var 0)]))
  (.jump 0 [(.var 28)])))))))))))))))))))))))))) (.jump 0 [(.var 9), (.var 8), (.var 7)])))))]
  (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 15) (.jnz (.var 0) (.let1 .id (.var 2)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let2 (.cmp .ule .w64) (.var 0) (.var 53) (.jnz (.var 0) (.let2 (.mul .w64)
  (.var 17) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.store 4 (.var 11) (.var 0) (.let1 .id
  (.var 10) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.let1
  (.trunc .w32) (.var 22) (.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 23) (.imm 1) (.jump
  1 [(.var 0), (.var 22), (.var 21), (.var 20)])))))))))) (.jump 0 [])))))))) (.jump 0 []))))))))))
  (.let2 (.add .w64) (.var 43) (.imm 624) (.store 8 (.var 2) (.var 0) (.let2 (.add .w64) (.var 44)
  (.imm 632) (.store 8 (.var 4) (.var 0) (.jump 1 [(.var 7), (.var 6), (.var 5)])))))))] (.jump 0
  [(.var 23), (.var 23), (.imm 0), (.var 2), (.var 0)])))))))))))))))))))))))))))] (.let2 (.cmp
  .ugt .w64) (.var 0) (.var 5) (.jnz (.var 0) (.jump 0 [(.var 6)]) (.jump 0 [(.var
  1)])))))))))))))))))

theorem ok_69 : UTblOkAt kissatModule kissatSigs 0 69 (.leaf uf_69) :=
  utbl_leaf_of_src (localIdx := 4) mem_of_Backtrack rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_backtrack` (id 70, `Src.Backtrack[5]`). -/
@[expose] noncomputable def uf_70 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 0) (.var
  2) (.jnz (.var 0) (.ret []) (.call 68 [(.var 4)] (.let2 (.add .w64) (.var 4) (.imm 520) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 6) (.imm 520) (.store 8 (.imm 1) (.var 0) (.call 69 [(.var 7),
  (.var 6)] (.let2 (.add .w64) (.var 7) (.imm 520) (.store 8 (.var 2) (.var 0) (.ret
  [])))))))))))))

theorem ok_70 : UTblOkAt kissatModule kissatSigs 0 70 (.leaf uf_70) :=
  utbl_leaf_of_src (localIdx := 5) mem_of_Backtrack rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_backtrack_after_conflict` (id 71, `Src.Backtrack[6]`). -/
@[expose] noncomputable def uf_71 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 0) (.var
  2) (.jnz (.var 0) (.ret []) (.group [(.let2 (.add .w64) (.var 4) (.imm 520) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 6) (.imm 520) (.store 8 (.imm 1) (.var 0) (.call 69 [(.var 7), (.var 6)]
  (.let2 (.add .w64) (.var 7) (.imm 520) (.store 8 (.var 2) (.var 0) (.ret []))))))))] (.let2 (.add
  .w64) (.var 4) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var
  0) (.let2 (.add .w64) (.var 7) (.imm 552) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.let2 (.add .w64) (.var 10) (.imm 160) (.load 8 (.var 0) (.let2 (.sub .w64)
  (.var 0) (.imm 1) (.let2 (.add .w64) (.var 13) (.imm 768) (.load 8 (.var 0) (.let2 (.cmp .ult
  .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 16) (.imm 520) (.store 8 (.imm 1)
  (.var 0) (.call 69 [(.var 17), (.var 4)] (.let2 (.add .w64) (.var 17) (.imm 520) (.store 8 (.imm
  0) (.var 0) (.call 68 [(.var 18)] (.group [(.ret [])] (.let2 (.cmp .ult .w64) (.var 17) (.var 5)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 19) (.imm 520) (.store 8 (.imm 1) (.var 0) (.call 69
  [(.var 20), (.var 19)] (.let2 (.add .w64) (.var 20) (.imm 520) (.store 8 (.imm 0) (.var 0) (.jump
  0 [])))))) (.jump 0 [])))))))))) (.call 68 [(.var 16)] (.jump 0 []))))))))) (.jump 0 [])))))
  (.jump 0 []))))))))))

theorem ok_71 : UTblOkAt kissatModule kissatSigs 0 71 (.leaf uf_71) :=
  utbl_leaf_of_src (localIdx := 6) mem_of_Backtrack rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_new_clause` (id 72, `Src.Clause[0]`). -/
@[expose] noncomputable def uf_72 : UFlat :=
  (.let2 (.add .w64) (.var 3) (.imm 136) (.load 8 (.var 0) (.let2 (.cmp .eq .w32) (.var 4) (.imm 2)
  (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 3) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 2147483647) (.let2 .or
  (.var 0) (.imm 2147483648) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 9) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 2147483647)
  (.let2 .or (.var 0) (.imm 2147483648) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.load 4 (.var 0) (.call 50 [(.var 22), (.var
  0), (.var 10), (.imm 0), (.imm 1)] (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0) (.load 4 (.var 0) (.call 50 [(.var
  27), (.var 0), (.var 9), (.imm 0), (.imm 1)] (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 25) (.var 0) (.load 4 (.var 0)
  (.call 39 [(.var 32), (.var 0)] (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 29) (.var 0) (.load 4 (.var 0) (.call 39 [(.var 36), (.var 0)]
  (.let2 (.add .w64) (.var 36) (.imm 504) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1)
  (.let2 (.add .w64) (.var 39) (.imm 504) (.store 8 (.var 1) (.var 0) (.ret [(.imm
  4294967294)])))))))))))))))) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 25) (.var 0) (.load 4 (.var 0) (.call 51 [(.var 32), (.var 0), (.imm
  1)] (.ret [(.imm 4294967295)])))))))))))) (.ret [(.imm 4294967295)]))))))))))))))))))) (.let2
  (.cmp .ult .w32) (.var 5) (.imm 3) (.jnz (.var 0) (.ret [(.imm 4294967295)]) (.call 43 [(.var 7),
  (.var 6), (.var 5), (.var 4)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 4294967295) (.jnz (.var 0)
  (.ret [(.imm 4294967295)]) (.let2 (.add .w64) (.var 9) (.imm 112) (.load 8 (.var 0) (.group
  [(.let2 (.cmp .ult .w32) (.var 0) (.var 11) (.jnz (.var 0) (.let2 (.add .w64) (.var 5) (.imm 3)
  (.let1 .id (.var 2) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 6) (.var 0) (.let1 .id (.var 6) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 15) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 4) (.let2 (.add
  .w32) (.var 10) (.imm 1) (.jump 0 [(.var 0)])))))))))))) (.let1 (.sext .w32 .w64) (.imm 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 10) (.var 0) (.load 4 (.var 0) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 14)
  (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 2147483647) (.let1 (.trunc .w32) (.var 14)
  (.call 50 [(.var 23), (.var 6), (.var 1), (.var 0), (.imm 2)] (.jnz (.var 0) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0) (.load
  4 (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 25) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 2147483647) (.let1 (.trunc
  .w32) (.var 25) (.call 50 [(.var 34), (.var 6), (.var 1), (.var 0), (.imm 2)] (.jnz (.var 0)
  (.group [(.ret [(.var 27)])] (.jnz (.var 32) (.let2 (.add .w64) (.var 35) (.imm 496) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 38) (.imm 496) (.store 8
  (.var 1) (.var 0) (.group [(.jump 1 [])] (.let2 (.add .w64) (.var 39) (.imm 480) (.load 8 (.var
  0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let2 (.add .w64) (.var 42)
  (.imm 480) (.store 8 (.var 35) (.var 0) (.jump 0 []))) (.jump 0 []))))))))))) (.let2 (.add .w64)
  (.var 35) (.imm 488) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64)
  (.var 38) (.imm 488) (.store 8 (.var 1) (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var
  39) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 38) (.var 0) (.load 4 (.var 0) (.call 39 [(.var 45), (.var 0)] (.let2 (.add .w32) (.var 5)
  (.imm 1) (.jump 0 [(.var 0)]))))))) (.jump 1 [])))] (.jump 0 [(.imm 0)]))))))))) (.let1 (.sext
  .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0)
  (.load 4 (.var 0) (.call 51 [(.var 39), (.var 0), (.imm 2)] (.let2 (.add .w64) (.var 39) (.imm
  48) (.store 8 (.var 32) (.var 0) (.ret [(.imm 4294967295)])))))))))))))))))))) (.let2 (.add .w64)
  (.var 24) (.imm 48) (.store 8 (.var 17) (.var 0) (.ret [(.imm 4294967295)])))))))))))))))))]
  (.jump 0 [(.imm 0)])))))))))))))

theorem ok_72 : UTblOkAt kissatModule kissatSigs 0 72 (.leaf uf_72) :=
  utbl_leaf_of_src (localIdx := 0) mem_of_Clause rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_tiers_init` (id 77, `Src.Tiers[0]`). -/
@[expose] noncomputable def uf_77 : UFlat :=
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
  .w64) (.imm 13) (.imm 8) (.let2 (.add .w64) (.var 28) (.var 0) (.store 8 (.imm 2) (.var 0) (.let2
  (.mul .w64) (.imm 24) (.imm 8) (.let2 (.add .w64) (.var 30) (.var 0) (.store 8 (.imm 0) (.var 0)
  (.let2 (.add .w64) (.imm 24) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64)
  (.var 33) (.var 0) (.store 8 (.imm 0) (.var 0) (.let2 (.mul .w64) (.imm 0) (.imm 8) (.let2 (.add
  .w64) (.var 35) (.var 0) (.store 8 (.imm 5563713847938078769) (.var 0) (.ret
  []))))))))))))))))))))))))))))))))))))))))))))))))] (.jump 0 [(.imm 0)])))

theorem ok_77 : UTblOkAt kissatModule kissatSigs 0 77 (.leaf uf_77) :=
  utbl_leaf_of_src (localIdx := 0) mem_of_Tiers rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_tiers_ensure_init` (id 78, `Src.Tiers[1]`). -/
@[expose] noncomputable def uf_78 : UFlat :=
  (.let2 (.sub .w64) (.var 0) (.imm 2304) (.group [(.ret [])] (.let2 (.mul .w64) (.imm 0) (.imm 8)
  (.let2 (.add .w64) (.var 1) (.var 0) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm
  5563713847938078769) (.jnz (.var 0) (.call 77 [(.var 5)] (.jump 0 [])) (.jump 0 []))))))))

theorem ok_78 : UTblOkAt kissatModule kissatSigs 0 78 (.leaf uf_78) :=
  utbl_leaf_of_src (localIdx := 1) mem_of_Tiers rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_add_ticks` (id 79, `Src.Tiers[2]`). -/
@[expose] noncomputable def uf_79 : UFlat :=
  (.call 78 [(.var 1)] (.let2 (.sub .w64) (.var 1) (.imm 2304) (.let2 (.add .w64) (.var 2) (.imm
  520) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64)
  (.imm 24) (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 5) (.var 0)
  (.let2 (.add .w64) (.imm 24) (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64)
  (.var 8) (.var 0) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.var 11) (.store 8 (.var 0)
  (.var 5) (.ret [])))))))))) (.let2 (.add .w64) (.var 5) (.imm 600) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 0) (.var 6) (.let2 (.add .w64) (.var 8) (.imm 600) (.store 8 (.var 1) (.var 0)
  (.group [(.let2 (.add .w64) (.imm 24) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add
  .w64) (.var 10) (.var 0) (.let2 (.add .w64) (.imm 24) (.var 3) (.let2 (.mul .w64) (.var 0) (.imm
  8) (.let2 (.add .w64) (.var 13) (.var 0) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.var 16)
  (.store 8 (.var 0) (.var 5) (.ret []))))))))))] (.let2 (.add .w64) (.var 9) (.imm 552) (.load 8
  (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 7)]) (.jump 0
  [(.imm 6)])))))))))))))))))

theorem ok_79 : UTblOkAt kissatModule kissatSigs 0 79 (.leaf uf_79) :=
  utbl_leaf_of_src (localIdx := 2) mem_of_Tiers rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_sync_tier_limits` (id 80, `Src.Tiers[3]`). -/
@[expose] noncomputable def uf_80 : UFlat :=
  (.call 78 [(.var 0)] (.let2 (.sub .w64) (.var 0) (.imm 2304) (.let2 (.mul .w64) (.imm 8) (.imm 8)
  (.let2 (.add .w64) (.var 1) (.var 0) (.load 8 (.var 0) (.let2 (.add .w64) (.imm 10) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 5) (.var 0) (.load 8 (.var 0)
  (.group [(.let2 (.add .w64) (.var 9) (.imm 696) (.store 8 (.var 6) (.var 0) (.let2 (.add .w64)
  (.var 10) (.imm 704) (.store 8 (.var 2) (.var 0) (.ret [])))))] (.let2 (.cmp .ult .w64) (.var 0)
  (.var 4) (.jnz (.var 0) (.jump 0 [(.var 5)]) (.jump 0 [(.var 1)])))))))))))))

theorem ok_80 : UTblOkAt kissatModule kissatSigs 0 80 (.leaf uf_80) :=
  utbl_leaf_of_src (localIdx := 3) mem_of_Tiers rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_compute_tier_limits_mode` (id 81, `Src.Tiers[4]`). -/
@[expose] noncomputable def uf_81 : UFlat :=
  (.call 78 [(.var 1)] (.let2 (.sub .w64) (.var 1) (.imm 2304) (.group [(.group [(.group [(.let2
  (.cmp .ult .w64) (.var 0) (.imm 128) (.jnz (.var 0) (.let2 (.add .w64) (.var 3) (.var 1) (.let2
  (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 7) (.var 0) (.load 8 (.var 0) (.group
  [(.let2 (.add .w64) (.var 6) (.imm 1) (.jump 1 [(.var 1), (.var 0)]))] (.let2 (.sub .w64) (.imm
  18446744073709551615) (.var 0) (.let2 (.cmp .ule .w64) (.var 7) (.var 0) (.jnz (.var 0) (.let2
  (.add .w64) (.var 8) (.var 2) (.jump 0 [(.var 0)])) (.jump 0 [(.imm
  18446744073709551615)]))))))))) (.let2 (.add .w64) (.imm 14) (.var 4) (.let2 (.mul .w64) (.var 0)
  (.imm 8) (.let2 (.add .w64) (.var 7) (.var 0) (.store 8 (.var 5) (.var 0) (.group [(.group
  [(.let2 (.add .w64) (.imm 8) (.var 11) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64)
  (.var 14) (.var 0) (.store 8 (.var 5) (.var 0) (.let2 (.add .w64) (.imm 10) (.var 14) (.let2
  (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 17) (.var 0) (.store 8 (.var 6) (.var 0)
  (.call 80 [(.var 20)] (.ret []))))))))))] (.let2 (.cmp .ult .w64) (.var 0) (.var 1) (.jnz (.var
  0) (.jump 0 [(.var 2)]) (.jump 0 [(.var 1)]))))] (.let2 (.cmp .ugt .w64) (.var 5) (.imm 0) (.jnz
  (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64) (.var 7) (.var 0) (.call 8 [(.var
  8)] (.call 5 [(.var 0), (.imm 4606281698874543309)] (.call 9 [(.var 0)] (.group [(.group [(.jump
  2 [(.var 7), (.var 1), (.var 0)])] (.jnz (.var 1) (.group [(.jump 1 [(.var 5), (.var 0)])] (.jnz
  (.var 0) (.jump 0 [(.var 3)]) (.jump 0 [(.var 4)]))) (.jump 0 [(.imm 2), (.imm 6)])))] (.group
  [(.let2 (.cmp .ult .w64) (.var 3) (.imm 128) (.jnz (.var 0) (.let2 (.add .w64) (.var 17) (.var 4)
  (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 21) (.var 0) (.load 8 (.var 0)
  (.group [(.group [(.group [(.let2 (.add .w64) (.var 11) (.imm 1) (.jump 3 [(.var 0), (.var 2),
  (.var 3), (.var 1)]))] (.jnz (.imm 0) (.jump 0 []) (.let2 (.cmp .uge .w64) (.var 2) (.var 12)
  (.jnz (.var 0) (.jump 4 [(.var 12), (.var 2), (.var 12), (.var 3), (.var 1), (.imm 1)]) (.jump 0
  [])))))] (.jnz (.var 6) (.jump 0 [(.var 8), (.var 6)]) (.let2 (.cmp .uge .w64) (.var 0) (.var 13)
  (.jnz (.var 0) (.jump 0 [(.var 10), (.imm 1)]) (.jump 0 [(.var 9), (.var 7)])))))] (.let2 (.sub
  .w64) (.imm 18446744073709551615) (.var 0) (.let2 (.cmp .ule .w64) (.var 7) (.var 0) (.jnz (.var
  0) (.let2 (.add .w64) (.var 8) (.var 2) (.jump 0 [(.var 0)])) (.jump 0 [(.imm
  18446744073709551615)]))))))))) (.jump 1 [(.var 4), (.var 3), (.imm 6), (.var 2), (.var 1), (.imm
  0)])))] (.jump 0 [(.imm 0), (.imm 2), (.imm 0), (.imm 0)])))))))) (.jump 0 [(.var 5), (.imm 2),
  (.imm 6)]))))))))))] (.jump 0 [(.imm 0), (.imm 0)]))] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.jump 0 [(.imm 32)]) (.jump 0 [(.imm 160)]))))] (.let2 (.cmp .ne .w64) (.var 1)
  (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)]))))))

theorem ok_81 : UTblOkAt kissatModule kissatSigs 0 81 (.leaf uf_81) :=
  utbl_leaf_of_src (localIdx := 4) mem_of_Tiers rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_compute_and_set_tier_limits` (id 82, `Src.Tiers[5]`). -/
@[expose] noncomputable def uf_82 : UFlat :=
  (.group [(.call 81 [(.var 1), (.var 0)] (.ret []))] (.let2 (.add .w64) (.var 0) (.imm 552) (.load
  8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0
  [(.imm 0)]))))))

theorem ok_82 : UTblOkAt kissatModule kissatSigs 0 82 (.leaf uf_82) :=
  utbl_leaf_of_src (localIdx := 5) mem_of_Tiers rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_update_tier_limits` (id 83, `Src.Tiers[6]`). -/
@[expose] noncomputable def uf_83 : UFlat :=
  (.call 78 [(.var 0)] (.let2 (.sub .w64) (.var 0) (.imm 2304) (.let2 (.mul .w64) (.imm 12) (.imm
  8) (.let2 (.add .w64) (.var 1) (.var 0) (.load 8 (.var 0) (.group [(.ret [])] (.let2 (.add .w64)
  (.var 4) (.imm 336) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.var 2) (.jnz (.var 0)
  (.call 82 [(.var 7)] (.let2 (.mul .w64) (.imm 13) (.imm 8) (.let2 (.add .w64) (.var 7) (.var 0)
  (.load 8 (.var 0) (.group [(.let2 (.mul .w64) (.imm 13) (.imm 8) (.let2 (.add .w64) (.var 11)
  (.var 0) (.store 8 (.var 2) (.var 0) (.let2 (.mul .w64) (.imm 12) (.imm 8) (.let2 (.add .w64)
  (.var 13) (.var 0) (.let2 (.add .w64) (.var 15) (.imm 336) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 0) (.var 6) (.store 8 (.var 0) (.var 3) (.jump 1 []))))))))))] (.let2 (.cmp .eq .w64) (.var
  0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 2)]) (.group [(.jump 1 [(.var 0)])] (.let2 (.cmp .ult
  .w64) (.var 1) (.imm 65536) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64)
  (.var 3) (.var 0) (.jump 0 [(.var 0)]))) (.jump 0 [(.var 2)]))))))))))) (.jump 0 [])))))))))))

theorem ok_83 : UTblOkAt kissatModule kissatSigs 0 83 (.leaf uf_83) :=
  utbl_leaf_of_src (localIdx := 6) mem_of_Tiers rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_delaying` (id 87, `Src.Tiers[10]`). -/
@[expose] noncomputable def uf_87 : UFlat :=
  (.let2 (.cmp .uge .w64) (.var 0) (.imm 4) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 78 [(.var 2)]
  (.let2 (.sub .w64) (.var 2) (.imm 2304) (.let2 (.add .w64) (.imm 16) (.var 2) (.let2 (.mul .w64)
  (.var 0) (.imm 8) (.let2 (.add .w64) (.var 2) (.var 0) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.imm 16) (.var 7) (.let2 (.mul .w64) (.var
  0) (.imm 8) (.let2 (.add .w64) (.var 7) (.var 0) (.let2 (.sub .w64) (.var 4) (.imm 1) (.store 8
  (.var 0) (.var 1) (.ret [(.imm 1)])))))) (.ret [(.imm 0)])))))))))))

theorem ok_87 : UTblOkAt kissatModule kissatSigs 0 87 (.leaf uf_87) :=
  utbl_leaf_of_src (localIdx := 10) mem_of_Tiers rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_bump_delay` (id 88, `Src.Tiers[11]`). -/
@[expose] noncomputable def uf_88 : UFlat :=
  (.let2 (.cmp .uge .w64) (.var 0) (.imm 4) (.jnz (.var 0) (.ret []) (.call 78 [(.var 2)] (.let2
  (.sub .w64) (.var 2) (.imm 2304) (.let2 (.add .w64) (.imm 20) (.var 2) (.let2 (.mul .w64) (.var
  0) (.imm 8) (.let2 (.add .w64) (.var 2) (.var 0) (.load 8 (.var 0) (.group [(.let2 (.add .w64)
  (.imm 20) (.var 7) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 7) (.var 0)
  (.store 8 (.var 3) (.var 0) (.let2 (.add .w64) (.imm 16) (.var 10) (.let2 (.mul .w64) (.var 0)
  (.imm 8) (.let2 (.add .w64) (.var 10) (.var 0) (.store 8 (.var 6) (.var 0) (.ret [])))))))))]
  (.let2 (.cmp .ult .w64) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let2 (.add .w64) (.var 1)
  (.imm 1) (.jump 0 [(.var 0)])) (.jump 0 [(.var 1)]))))))))))))

theorem ok_88 : UTblOkAt kissatModule kissatSigs 0 88 (.leaf uf_88) :=
  utbl_leaf_of_src (localIdx := 11) mem_of_Tiers rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_get_watermark` (id 90, `Src.Tiers[13]`). -/
@[expose] noncomputable def uf_90 : UFlat :=
  (.let2 (.cmp .uge .w64) (.var 0) (.imm 8) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 78 [(.var 2)]
  (.let2 (.sub .w64) (.var 2) (.imm 2304) (.let2 (.add .w64) (.imm 24) (.var 2) (.let2 (.mul .w64)
  (.var 0) (.imm 8) (.let2 (.add .w64) (.var 2) (.var 0) (.load 8 (.var 0) (.ret [(.var
  0)])))))))))

theorem ok_90 : UTblOkAt kissatModule kissatSigs 0 90 (.leaf uf_90) :=
  utbl_leaf_of_src (localIdx := 13) mem_of_Tiers rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_set_watermark` (id 91, `Src.Tiers[14]`). -/
@[expose] noncomputable def uf_91 : UFlat :=
  (.let2 (.cmp .uge .w64) (.var 1) (.imm 8) (.jnz (.var 0) (.ret []) (.call 78 [(.var 3)] (.let2
  (.sub .w64) (.var 3) (.imm 2304) (.let2 (.add .w64) (.imm 24) (.var 3) (.let2 (.mul .w64) (.var
  0) (.imm 8) (.let2 (.add .w64) (.var 2) (.var 0) (.store 8 (.var 5) (.var 0) (.ret [])))))))))

theorem ok_91 : UTblOkAt kissatModule kissatSigs 0 91 (.leaf uf_91) :=
  utbl_leaf_of_src (localIdx := 14) mem_of_Tiers rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_decision_rate_init` (id 92, `Src.Tiers[15]`). -/
@[expose] noncomputable def uf_92 : UFlat :=
  (.call 78 [(.var 0)] (.let2 (.sub .w64) (.var 0) (.imm 2304) (.let2 (.mul .w64) (.imm 1) (.imm 8)
  (.let2 (.add .w64) (.var 1) (.var 0) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 63) (.let2
  (.lshr .w64) (.var 1) (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [])
  (.let2 (.add .w64) (.var 7) (.imm 560) (.load 8 (.var 0) (.let2 .and (.var 0) (.imm 127) (.let2
  (.mul .w64) (.imm 1) (.imm 8) (.let2 (.add .w64) (.var 10) (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 63) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let1 (.sext .w32 .w64) (.imm 56) (.let2 (.shl
  .w64) (.var 5) (.var 0) (.let2 .or (.var 2) (.var 0) (.store 8 (.var 0) (.var 5) (.let2 (.mul
  .w64) (.imm 2) (.imm 8) (.let2 (.add .w64) (.var 17) (.var 0) (.store 8 (.imm 0) (.var 0) (.let2
  (.add .w64) (.imm 2) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 20)
  (.var 0) (.store 8 (.imm 0) (.var 0) (.let2 (.mul .w64) (.imm 4) (.imm 8) (.let2 (.add .w64)
  (.var 22) (.var 0) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.imm 4) (.imm 1) (.let2 (.mul
  .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 25) (.var 0) (.store 8 (.imm 0) (.var 0) (.let2
  (.mul .w64) (.imm 6) (.imm 8) (.let2 (.add .w64) (.var 27) (.var 0) (.store 8 (.imm
  4607182418800017408) (.var 0) (.let2 (.add .w64) (.imm 6) (.imm 1) (.let2 (.mul .w64) (.var 0)
  (.imm 8) (.let2 (.add .w64) (.var 30) (.var 0) (.store 8 (.imm 4607182418800017408) (.var 0)
  (.ret []))))))))))))))))))))))))))))))))))))))))))

theorem ok_92 : UTblOkAt kissatModule kissatSigs 0 92 (.leaf uf_92) :=
  utbl_leaf_of_src (localIdx := 15) mem_of_Tiers rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_decision_rate_update` (id 93, `Src.Tiers[16]`). -/
@[expose] noncomputable def uf_93 : UFlat :=
  (.call 92 [(.var 0)] (.let2 (.sub .w64) (.var 0) (.imm 2304) (.let2 (.mul .w64) (.imm 1) (.imm 8)
  (.let2 (.add .w64) (.var 1) (.var 0) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 56) (.let2
  (.shl .w64) (.imm 1) (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 .and (.var 3) (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 56) (.let2 (.lshr .w64) (.var 5) (.var 0) (.let2 .and (.var 0)
  (.imm 127) (.let2 (.add .w64) (.var 11) (.imm 560) (.load 8 (.var 0) (.let2 .and (.var 0) (.imm
  127) (.group [(.group [(.let2 (.add .w64) (.imm 2) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 8)
  (.let2 (.add .w64) (.var 16) (.var 0) (.load 8 (.var 0) (.let2 (.add .w64) (.imm 2) (.var 4)
  (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 20) (.var 0) (.store 8 (.var 14)
  (.var 0) (.group [(.call 8 [(.var 0)] (.let2 (.add .w64) (.imm 4) (.var 9) (.let2 (.mul .w64)
  (.var 0) (.imm 8) (.let2 (.add .w64) (.var 25) (.var 0) (.load 8 (.var 0) (.let2 (.add .w64)
  (.imm 6) (.var 13) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 29) (.var 0)
  (.load 8 (.var 0) (.group [(.group [(.let2 (.add .w64) (.imm 4) (.var 19) (.let2 (.mul .w64)
  (.var 0) (.imm 8) (.let2 (.add .w64) (.var 35) (.var 0) (.store 8 (.var 4) (.var 0) (.let2 (.add
  .w64) (.imm 6) (.var 22) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 38) (.var
  0) (.store 8 (.var 6) (.var 0) (.ret [])))))))))] (.let2 (.cmp .ne .w64) (.var 1) (.imm 0) (.jnz
  (.var 0) (.call 5 [(.var 2), (.imm 4607182328728024861)] (.group [(.jump 1 [(.var 0)])] (.let2
  (.cmp .eq .w64) (.var 0) (.var 3) (.jnz (.var 0) (.jump 0 [(.imm 0)]) (.jump 0 [(.var 1)])))))
  (.jump 0 [(.var 2)]))))] (.let2 (.cmp .uge .w64) (.var 8) (.var 4) (.jnz (.var 0) (.call 4 [(.var
  9), (.var 5)] (.call 5 [(.imm 4532020583610935537), (.var 0)] (.call 3 [(.var 7), (.var 0)]
  (.jump 0 [(.var 0)])))) (.call 4 [(.var 5), (.var 9)] (.call 5 [(.imm 4532020583610935537), (.var
  0)] (.call 4 [(.var 7), (.var 0)] (.jump 0 [(.var 0)]))))))))))))))))] (.let2 (.cmp .uge .w64)
  (.var 14) (.var 3) (.jnz (.var 0) (.let2 (.sub .w64) (.var 15) (.var 4) (.jump 0 [(.var 0)]))
  (.jump 0 [(.imm 0)]))))))))))))] (.let2 (.cmp .ne .w64) (.var 1) (.var 4) (.jnz (.var 0) (.let2
  (.mul .w64) (.imm 1) (.imm 8) (.let2 (.add .w64) (.var 16) (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 63) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let1 (.sext .w32 .w64) (.imm 56) (.let2 (.shl
  .w64) (.var 7) (.var 0) (.let2 .or (.var 2) (.var 0) (.let2 .or (.var 0) (.var 15) (.store 8
  (.var 0) (.var 6) (.jump 0 [])))))))))) (.jump 0 []))))] (.let2 (.add .w64) (.var 14) (.imm 552)
  (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 1)])
  (.jump 0 [(.imm 0)])))))))))))))))))))))

theorem ok_93 : UTblOkAt kissatModule kissatSigs 0 93 (.leaf uf_93) :=
  utbl_leaf_of_src (localIdx := 16) mem_of_Tiers rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_move_to_front` (id 100, `Src.Bump[5]`). -/
@[expose] noncomputable def uf_100 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 776) (.load 8 (.var 0) (.let1 .id (.var 2) (.let2 (.cmp .uge
  .w64) (.var 0) (.var 1) (.jnz (.var 0) (.ret []) (.let1 .id (.var 4) (.let2 (.add .w64) (.var 6)
  (.imm 616) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 2) (.var 0) (.jnz (.var 0) (.ret [])
  (.let2 (.add .w64) (.var 9) (.imm 368) (.load 8 (.var 0) (.let2 (.add .w64) (.var 11) (.imm 376)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 13) (.imm 384) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 15) (.imm 64) (.load 8 (.var 0) (.group [(.let1 .id (.var 16) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 8) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 20) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 10) (.var 0) (.load 4 (.var 0) (.let1 .id (.var
  24) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 16) (.var 0) (.store 4 (.imm
  4294967295) (.var 0) (.let1 .id (.var 27) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 17) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.group [(.group [(.let2 (.add .w64)
  (.var 31) (.imm 616) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0) (.let1 .id (.var 33) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 25) (.var 0) (.store 4 (.var 3) (.var 0)
  (.let1 .id (.var 36) (.let2 (.add .w64) (.var 38) (.imm 616) (.store 8 (.var 1) (.var 0) (.group
  [(.group [(.group [(.ret [])] (.let1 .id (.var 38) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl
  .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 25) (.var 0) (.load 1 (.var 0) (.let1 (.trunc
  .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .eq
  .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.var 47) (.let2 (.add .w64) (.var 49) (.imm
  624) (.store 8 (.var 1) (.var 0) (.let1 .id (.var 49) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 37) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 55)
  (.imm 632) (.store 8 (.var 1) (.var 0) (.jump 0 []))))))))))) (.jump 0 []))))))))))))] (.let2
  (.add .w64) (.var 39) (.imm 640) (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.imm
  4294967295) (.jnz (.var 0) (.call 99 [(.var 42)] (.jump 0 [])) (.let2 (.add .w64) (.var 42) (.imm
  640) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 45) (.imm
  640) (.store 8 (.var 1) (.var 0) (.let1 .id (.var 45) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 33) (.var 0) (.let2 (.add .w64) (.var 49) (.imm 640) (.load 8 (.var 0) (.let1
  (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 3) (.jump 0 []))))))))))))))))))] (.let1 .id
  (.var 5) (.let2 (.cmp .uge .w64) (.var 0) (.var 37) (.jnz (.var 0) (.let1 .id (.var 40) (.let2
  (.add .w64) (.var 42) (.imm 608) (.store 8 (.var 1) (.var 0) (.jump 0 [])))) (.let1 .id (.var 7)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0) (.store 4 (.var 43)
  (.var 0) (.jump 0 [])))))))))))))))))))] (.let1 .id (.var 6) (.let2 (.cmp .uge .w64) (.var 0)
  (.var 29) (.jnz (.var 0) (.let1 .id (.var 12) (.let2 (.add .w64) (.var 34) (.imm 616) (.store 8
  (.var 1) (.var 0) (.jump 0 [])))) (.let1 .id (.var 8) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 24) (.var 0) (.store 4 (.var 15) (.var 0) (.jump 0 [])))))))))] (.let1 .id
  (.var 10) (.let2 (.cmp .uge .w64) (.var 0) (.var 29) (.jnz (.var 0) (.let1 .id (.var 8) (.let2
  (.add .w64) (.var 34) (.imm 608) (.store 8 (.var 1) (.var 0) (.jump 0 [])))) (.let1 .id (.var 12)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 22) (.var 0) (.store 4 (.var 11)
  (.var 0) (.jump 0 [])))))))))))))))))))))))))] (.let1 .id (.var 16) (.let1 (.sext .w32 .w64)
  (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 3) (.var 0) (.load 1 (.var
  0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1)
  (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.var 25) (.let2 (.add .w64)
  (.var 27) (.imm 624) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 2) (.var 0) (.jnz (.var 0)
  (.let1 .id (.var 29) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0)
  (.load 4 (.var 0) (.group [(.jump 1 [])] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0)
  (.var 32) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 37) (.imm 624) (.store 8
  (.var 1) (.var 0) (.let1 .id (.var 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 25) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 43) (.imm 632)
  (.store 8 (.var 1) (.var 0) (.jump 0 []))))))))))) (.let1 .id (.var 35) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 25) (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [])] (.let1
  .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 38) (.jnz (.var 0) (.let1 .id (.var 2) (.let2
  (.add .w64) (.var 43) (.imm 624) (.store 8 (.var 1) (.var 0) (.let1 .id (.var 4) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.load 4 (.var 0) (.let1 .id (.var
  0) (.let2 (.add .w64) (.var 49) (.imm 632) (.store 8 (.var 1) (.var 0) (.jump 0 [])))))))))))
  (.jump 0 []))))))))))))))))) (.jump 0 [])))))) (.jump 0 []))))))))))))))))))))))))))))))

theorem ok_100 : UTblOkAt kissatModule kissatSigs 0 100 (.leaf uf_100) :=
  utbl_leaf_of_src (localIdx := 5) mem_of_Bump rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_sort_bump_queue` (id 102, `Src.Bump[7]`). -/
@[expose] noncomputable def uf_102 : UFlat :=
  (.let2 (.cmp .ule .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 2)
  (.imm 776) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 3) (.var 0) (.jnz (.var 0) (.ret [])
  (.let2 (.add .w64) (.var 5) (.imm 384) (.load 8 (.var 0) (.let2 (.add .w64) (.var 7) (.imm 848)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 9) (.imm 816) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 11) (.imm 408) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 12) (.imm 24) (.jnz (.var 0)
  (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 14) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1)
  (.imm 4) (.let2 (.add .w64) (.var 8) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.mul .w64) (.var
  5) (.imm 8) (.let2 (.add .w64) (.var 10) (.var 0) (.let1 .id (.var 2) (.let1 (.sext .w32 .w64)
  (.imm 32) (.let2 (.shl .w64) (.var 1) (.var 0) (.let1 .id (.var 6) (.let2 .or (.var 1) (.var 0)
  (.store 8 (.var 0) (.var 5) (.let2 (.add .w64) (.var 12) (.imm 1) (.jump 1 [(.var 0)]))))))))))]
  (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 16) (.jnz (.var 0) (.let1 .id (.var 2)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 16) (.var 0) (.load 4 (.var 0)
  (.jump 0 [(.var 0)]))))) (.jump 0 [(.imm 0)])))))))) (.group [(.let2 (.cmp .ult .w64) (.var 0)
  (.var 16) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 8) (.let2 (.add .w64) (.var 8) (.var
  0) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.lshr .w64) (.var 1) (.var 0)
  (.group [(.group [(.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 14) (.var 0)
  (.store 8 (.var 5) (.var 0) (.let2 (.add .w64) (.var 9) (.imm 1) (.jump 2 [(.var 0)])))))] (.let2
  (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.sub .w64) (.var 1) (.imm 1) (.let2
  (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 16) (.var 0) (.load 8 (.var 0) (.let1
  (.sext .w32 .w64) (.imm 32) (.let2 (.lshr .w64) (.var 1) (.var 0) (.let2 (.cmp .ugt .w64) (.var
  0) (.var 8) (.jnz (.var 0) (.let2 (.mul .w64) (.var 8) (.imm 8) (.let2 (.add .w64) (.var 22)
  (.var 0) (.let2 (.sub .w64) (.var 10) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add
  .w64) (.var 25) (.var 0) (.load 8 (.var 0) (.store 8 (.var 0) (.var 4) (.let2 (.sub .w64) (.var
  14) (.imm 1) (.jump 1 [(.var 0)]))))))))) (.jump 0 []))))))))) (.jump 0 []))))] (.jump 0 [(.var
  6)]))))))) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 18) (.jnz (.var 0) (.let2 (.mul .w64)
  (.var 1) (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 8)
  (.let2 (.add .w64) (.var 12) (.var 0) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0) (.store 4
  (.var 0) (.var 4) (.let2 (.add .w64) (.var 7) (.imm 1) (.jump 0 [(.var 0)]))))))))) (.ret [])))]
  (.jump 0 [(.imm 0)]))))] (.jump 0 [(.imm 1)]))))] (.jump 0 [(.imm 0)])) (.let2 (.add .w64) (.var
  14) (.imm 928) (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.imm 512) (.jnz (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  10) (.var 0) (.load 4 (.var 0) (.group [(.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 23) (.jnz
  (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0) (.load 4
  (.var 0) (.group [(.let2 .xor (.var 0) (.var 7) (.let1 .id (.var 0) (.let2 .or (.var 8) (.var 0)
  (.let2 (.mul .w64) (.var 8) (.imm 8) (.let2 (.add .w64) (.var 22) (.var 0) (.let1 .id (.var 5)
  (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.shl .w64) (.var 1) (.var 0) (.let1 .id (.var 9)
  (.let2 .or (.var 1) (.var 0) (.store 8 (.var 0) (.var 5) (.let2 (.add .w64) (.var 15) (.imm 1)
  (.jump 1 [(.var 8), (.var 0)])))))))))))))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0)
  (.var 25) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 25) (.var 0) (.load 4 (.var 0) (.jump 0 [(.var 0)]))))) (.jump 0 [(.imm 0)]))))))))
  (.let2 (.add .w64) (.var 25) (.imm 920) (.load 8 (.var 0) (.group [(.group [(.group [(.let2 (.cmp
  .ult .w64) (.var 0) (.var 31) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add
  .w64) (.var 25) (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 8) (.let2 (.add .w64) (.var 7) (.var
  0) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 4) (.let2 (.add .w64)
  (.var 7) (.imm 1) (.jump 0 [(.var 0)]))))))))) (.ret [])))] (.jump 0 [(.imm 0)]))] (.let2 (.cmp
  .ult .w64) (.var 0) (.imm 64) (.jnz (.var 0) (.let2 (.sub .w64) (.var 1) (.imm 32) (.let2 (.lshr
  .w64) (.var 10) (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.let2
  (.add .w64) (.var 7) (.imm 8) (.jump 2 [(.var 3), (.var 2), (.var 1), (.var 0)]))] (.let2 (.sub
  .w64) (.var 4) (.imm 32) (.let2 (.lshr .w64) (.var 13) (.var 0) (.let2 .and (.var 0) (.imm 255)
  (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0)
  (.imm 256) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 15) (.var
  0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0)])))))
  (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 41) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1)
  (.imm 8) (.let2 (.add .w64) (.var 15) (.var 0) (.load 8 (.var 0) (.let2 (.lshr .w64) (.var 0)
  (.var 15) (.let2 .and (.var 0) (.imm 255) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 22) (.var 0) (.let2 (.mul .w64) (.var 2) (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0)
  (.load 4 (.var 0) (.let2 (.add .w32) (.var 0) (.imm 1) (.store 4 (.var 0) (.var 4) (.let2 (.add
  .w64) (.var 12) (.imm 1) (.jump 0 [(.var 0)])))))))))))))) (.let1 (.sext .w32 .w64) (.imm 0)
  (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 16) (.var 0) (.load 8 (.var 0)
  (.let2 (.lshr .w64) (.var 0) (.var 16) (.let2 .and (.var 0) (.imm 255) (.group [(.jump 3 [(.var
  3), (.var 2), (.var 1)])] (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 23) (.var
  0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.var 52) (.jnz (.var 0)
  (.group [(.let2 (.cmp .ult .w64) (.var 1) (.imm 256) (.jnz (.var 0) (.let2 (.mul .w64) (.var 2)
  (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.load 4 (.var 0) (.let2 (.mul .w64) (.var 5)
  (.imm 4) (.let2 (.add .w64) (.var 34) (.var 0) (.store 4 (.var 6) (.var 0) (.let2 (.add .w32)
  (.var 6) (.var 2) (.let2 (.add .w64) (.var 8) (.imm 1) (.jump 0 [(.var 0), (.var 1)])))))))))
  (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 57) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1)
  (.imm 8) (.let2 (.add .w64) (.var 31) (.var 0) (.load 8 (.var 0) (.let2 (.lshr .w64) (.var 0)
  (.var 31) (.let2 .and (.var 0) (.imm 255) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 38) (.var 0) (.load 4 (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64)
  (.var 41) (.var 0) (.let2 (.add .w32) (.var 2) (.imm 1) (.store 4 (.var 0) (.var 1) (.let1 .id
  (.var 3) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 42) (.var 0) (.store 8
  (.var 11) (.var 0) (.let2 (.add .w64) (.var 15) (.imm 1) (.jump 0 [(.var 0)]))))))))))))))))))
  (.jump 2 [(.var 1), (.var 29), (.var 30), (.var 4)])))] (.jump 0 [(.imm 0)]))))] (.jump 0 [(.imm
  0), (.imm 0)])) (.jump 0 [(.var 12), (.var 25), (.var 24), (.var 14)]))))))))))))))))] (.jump 0
  [(.imm 0)]))))] (.jump 0 [(.imm 0)])) (.jump 0 [(.var 11), (.var 10), (.var 9)]))))))) (.jump 0
  []))))) (.jump 0 []))))] (.jump 0 [(.var 3), (.var 16), (.var 14), (.imm 32)]))))))] (.jump 0
  [(.imm 0), (.imm 0)]))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 18) (.jnz
  (.var 0) (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 18)
  (.var 0) (.load 4 (.var 0) (.jump 0 [(.var 0)]))))) (.jump 0 [(.imm 0)]))))))))) (.let1 (.sext
  .w32 .w64) (.imm 1) (.let2 (.lshr .w64) (.var 17) (.var 0) (.group [(.let2 (.cmp .ugt .w64) (.var
  0) (.imm 0) (.jnz (.var 0) (.let2 (.sub .w64) (.var 1) (.imm 1) (.call 101 [(.var 15), (.var 13),
  (.var 18), (.var 0), (.var 21)] (.jump 0 [(.var 0)]))) (.let2 (.sub .w64) (.var 20) (.imm 1)
  (.group [(.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm
  0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0) (.load 4 (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  21) (.var 0) (.let2 (.mul .w64) (.var 8) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.load 4
  (.var 0) (.store 4 (.var 0) (.var 3) (.let2 (.mul .w64) (.var 11) (.imm 4) (.let2 (.add .w64)
  (.var 26) (.var 0) (.store 4 (.var 8) (.var 0) (.call 101 [(.var 29), (.var 27), (.var 32), (.imm
  0), (.var 13)] (.let2 (.sub .w64) (.var 13) (.imm 1) (.jump 0 [(.var 0)]))))))))))))))))) (.ret
  [])))] (.jump 0 [(.var 0)])))))] (.jump 0 [(.var 0)]))))))))))))))))))))))))

theorem ok_102 : UTblOkAt kissatModule kissatSigs 0 102 (.leaf uf_102) :=
  utbl_leaf_of_src (localIdx := 7) mem_of_Bump rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_bump_analyzed` (id 103, `Src.Bump[8]`). -/
@[expose] noncomputable def uf_103 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 4) (.imm 848) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 6) (.imm 80) (.load 8 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 88) (.load 8 (.var
  0) (.let2 (.add .w64) (.var 10) (.imm 136) (.load 8 (.var 0) (.let2 (.add .w64) (.var 12) (.imm
  112) (.load 8 (.var 0) (.let2 (.add .w64) (.var 14) (.imm 800) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 16) (.imm 72) (.load 8 (.var 0) (.let2 (.add .w64) (.var 18) (.imm 776) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 20) (.imm 272) (.load 8 (.var 0) (.group [(.let2 (.add .w64)
  (.var 22) (.imm 272) (.load 8 (.var 0) (.group [(.ret [])] (.let2 (.add .w64) (.var 24) (.imm
  552) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.group
  [(.let2 (.cmp .ult .w64) (.var 0) (.var 4) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4)
  (.let2 (.add .w64) (.var 24) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.add .w64) (.var 4)
  (.imm 1) (.jump 1 [(.var 0)]))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 13)
  (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  20) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0)
  (.imm 0) (.jnz (.var 0) (.call 100 [(.var 40), (.var 8)] (.jump 0 [])) (.jump 0 [])))))))) (.jump
  0 [])))))))) (.jump 2 [])))] (.jump 0 [(.imm 0)]))] (.let2 (.cmp .ule .w64) (.var 3) (.var 7)
  (.jnz (.var 0) (.call 102 [(.var 28), (.var 4)] (.jump 0 [])) (.jump 0 [])))) (.group [(.let2
  (.cmp .ult .w64) (.var 0) (.var 4) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2
  (.add .w64) (.var 24) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.add .w64) (.var 4) (.imm 1)
  (.jump 1 [(.var 0)]))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 13) (.jnz (.var
  0) (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0)
  (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.call 97 [(.var 40), (.var 8)] (.jump 0 [])) (.jump 0 [])))))))) (.jump 0 []))))))))
  (.call 98 [(.var 29)] (.jump 1 []))))] (.jump 0 [(.imm 0)])))))))))] (.jnz (.var 21) (.call 87
  [(.var 22), (.imm 0)] (.jnz (.var 0) (.jump 0 []) (.call 94 [(.var 23)] (.jnz (.var 0) (.let2
  (.mul .w64) (.var 2) (.imm 10) (.let2 (.add .w64) (.var 25) (.imm 192) (.load 8 (.var 0) (.group
  [(.group [(.group [(.group [(.jump 4 [])] (.let2 (.add .w64) (.var 29) (.imm 272) (.load 8 (.var
  0) (.let2 (.cmp .ugt .w64) (.var 0) (.var 6) (.jnz (.var 0) (.group [(.let2 (.add .w64) (.var 32)
  (.imm 272) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.var 12) (.jnz (.var 0) (.let2
  (.add .w64) (.var 35) (.imm 272) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2
  (.add .w64) (.var 38) (.imm 272) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 39) (.imm
  272) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 36) (.var 0)
  (.load 4 (.var 0) (.group [(.jump 1 [])] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0)
  (.var 25) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 29) (.var 0) (.let1 (.trunc
  .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.jump 0 []))))) (.jump 0 []))))))))))))))) (.call 88
  [(.var 35), (.imm 0)] (.jump 1 []))))))] (.jump 0 [])) (.call 89 [(.var 32), (.imm 0)] (.jump 0
  [])))))))] (.let2 (.cmp .ult .w64) (.var 0) (.var 1) (.jnz (.var 0) (.let2 (.add .w64) (.var 30)
  (.imm 272) (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 0) (.var 7) (.jnz (.var 0) (.let2
  (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 22) (.var 0) (.load 4 (.var 0) (.let2
  (.lshr .w32) (.var 0) (.imm 1) (.group [(.group [(.let2 (.add .w64) (.var 9) (.imm 1) (.jump 3
  [(.var 0)]))] (.group [(.group [(.jump 2 [])] (.let2 (.cmp .ne .w32) (.var 0) (.imm 4294967295)
  (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.add .w64) (.var 0) (.imm 3) (.let2 (.add .w64) (.var
  41) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let1
  .id (.var 6) (.let2 (.add .w64) (.var 0) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 33) (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [])] (.let2 (.cmp .uge .w32)
  (.var 0) (.imm 3) (.jnz (.var 0) (.let1 .id (.var 12) (.let2 (.add .w64) (.var 0) (.imm 3) (.let1
  .id (.var 3) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 54) (.imm 48) (.load 8
  (.var 0) (.let2 (.cmp .ule .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 57)
  (.imm 600) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 60)
  (.imm 600) (.store 8 (.var 1) (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 13) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 63) (.imm 272) (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var
  0) (.var 40) (.jnz (.var 0) (.let1 .id (.var 28) (.let2 (.add .w64) (.var 0) (.imm 3) (.let1 .id
  (.var 6) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 57) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.group [(.let2
  (.add .w32) (.var 12) (.imm 1) (.jump 1 [(.var 0)]))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64)
  (.var 0) (.var 55) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 70) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let1 .id (.var 7) (.let2 (.add .w64) (.var 64) (.var 0) (.load 1 (.var 0) (.let1
  (.trunc .w8) (.imm 0) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1)
  (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 88) (.imm 272) (.load 8 (.var 0) (.let2 (.cmp
  .ult .w64) (.var 0) (.var 70) (.jnz (.var 0) (.let1 .id (.var 17) (.let2 (.add .w64) (.var 74)
  (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 94)
  (.imm 272) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 91)
  (.var 0) (.store 4 (.var 24) (.var 0) (.let2 (.add .w64) (.var 98) (.imm 272) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 101) (.imm 272) (.store 8 (.var 1)
  (.var 0) (.jump 0 []))))))))))))))) (.jump 0 []))))) (.jump 0 []))))))))) (.jump 0 [])))))))
  (.jump 0 []))))))))))))) (.jump 1 []))))) (.jump 1 [])))] (.jump 0 [(.imm 0)]))))))) (.jump 0
  []))))))))) (.jump 0 []))))))))) (.jump 0 []))))))) (.jump 0 []))))] (.let2 (.cmp .ne .w32) (.var
  0) (.imm 4294967295) (.jnz (.var 0) (.let2 .and (.var 1) (.imm 2147483648) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 .and (.var 3) (.imm 2147483647) (.let2 (.lshr .w32) (.var
  0) (.imm 1) (.group [(.jump 2 [])] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 24)
  (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  39) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1
  .id (.var 7) (.let2 (.add .w64) (.var 33) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0)
  (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 57) (.imm 272) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var
  39) (.jnz (.var 0) (.let1 .id (.var 17) (.let2 (.add .w64) (.var 43) (.var 0) (.let1 (.trunc .w8)
  (.imm 1) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 63) (.imm 272) (.load 8 (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 60) (.var 0) (.store 4 (.var 24)
  (.var 0) (.let2 (.add .w64) (.var 67) (.imm 272) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0)
  (.imm 1) (.let2 (.add .w64) (.var 70) (.imm 272) (.store 8 (.var 1) (.var 0) (.jump 0
  []))))))))))))))) (.jump 0 []))))) (.jump 0 []))))))))) (.jump 0 []))))))) (.jump 0 [])))))))
  (.jump 0 [])))) (.jump 0 [])))))] (.let1 .id (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 18)
  (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  31) (.var 0) (.load 4 (.var 0) (.jump 0 [(.var 0)]))))) (.jump 0 [(.imm 4294967295)])))))))))
  (.jump 0 []))))) (.jump 0 []))))] (.jump 0 [(.imm 0)]))] (.let2 (.cmp .ugt .w64) (.var 0) (.var
  7) (.jnz (.var 0) (.jump 0 [(.var 8)]) (.jump 0 [(.var 1)]))))))) (.jump 0 []))))) (.jump 0
  [])))))))))))))))))))))))))

theorem ok_103 : UTblOkAt kissatModule kissatSigs 0 103 (.leaf uf_103) :=
  utbl_leaf_of_src (localIdx := 8) mem_of_Bump rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_zero_tables_part1` (id 104, `Src.Internal[0]`). -/
@[expose] noncomputable def uf_104 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 768) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 4) (.imm 64) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 6) (.imm 880) (.load 8 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 808) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 10) (.imm 104) (.load 8 (.var 0) (.let2 (.add .w64) (.var 12)
  (.imm 816) (.load 8 (.var 0) (.let2 (.add .w64) (.var 14) (.imm 864) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 16) (.imm 872) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0)
  (.var 15) (.jnz (.var 0) (.let2 (.add .w64) (.var 14) (.var 1) (.let1 (.trunc .w8) (.imm 0)
  (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 14) (.var 3) (.let1 (.trunc .w8) (.imm 0)
  (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 14) (.var 5) (.let1 (.trunc .w8) (.imm 0)
  (.store 1 (.var 0) (.var 1) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 8) (.var
  0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0) (.store 4 (.imm 0)
  (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 12) (.var 0) (.let2 (.add
  .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 22) (.var
  0) (.store 4 (.imm 0) (.var 0) (.let2 (.mul .w64) (.var 16) (.imm 4) (.let2 (.add .w64) (.var 22)
  (.var 0) (.let1 (.trunc .w32) (.var 18) (.store 4 (.var 0) (.var 1) (.let2 (.mul .w64) (.var 19)
  (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.mul .w64)
  (.var 21) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add
  .w64) (.var 23) (.imm 1) (.jump 0 [(.var 0)])))))))))))))))))))))))))))))))) (.let2 (.add .w64)
  (.var 20) (.imm 120) (.load 8 (.var 0) (.group [(.let2 (.add .w64) (.var 22) (.imm 232) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 24) (.imm 264) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm
  1) (.let2 (.shl .w64) (.var 1) (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 1) (.jnz
  (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 7) (.var 0) (.store 4
  (.imm 0) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0)]))))) (.let2 (.add
  .w64) (.var 30) (.imm 432) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.imm 64)
  (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0) (.store
  4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0)]))))) (.let2 (.add
  .w64) (.var 34) (.imm 936) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.imm 16)
  (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0) (.store
  4 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0)]))))) (.ret
  [])))] (.jump 0 [(.imm 0)]))))))] (.jump 0 [(.imm 0)]))))))] (.jump 0 [(.imm 0)]))))))))] (.let2
  (.add .w64) (.var 22) (.imm 40) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 5) (.var 0) (.store 4 (.imm 0) (.var 0) (.jump 0 []))))) (.jump 0 []))))))))))]
  (.jump 0 [(.imm 0)]))))))))))))))))))))

theorem ok_104 : UTblOkAt kissatModule kissatSigs 0 104 (.leaf uf_104) :=
  utbl_leaf_of_src (localIdx := 0) mem_of_Internal rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_zero_tables_part2` (id 105, `Src.Internal[1]`). -/
@[expose] noncomputable def uf_105 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 768) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 72)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 4) (.imm 224) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 6) (.imm 392) (.load 8 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 400) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 10) (.imm 888) (.load 8 (.var 0) (.let2 (.add .w64) (.var 12) (.imm 800)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 14) (.imm 80) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 16) (.imm 88) (.load 8 (.var 0) (.let2 (.add .w64) (.var 18) (.imm 200) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 20) (.imm 208) (.load 8 (.var 0) (.let2 (.add .w64) (.var 22) (.imm 368)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 24) (.imm 376) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 26) (.imm 384) (.load 8 (.var 0) (.let2 (.add .w64) (.var 28) (.imm 832) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 30) (.imm 840) (.load 8 (.var 0) (.let2 (.add .w64) (.var 32) (.imm 216)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 34) (.imm 824) (.load 8 (.var 0) (.group [(.let2 (.cmp
  .ult .w64) (.var 0) (.var 35) (.jnz (.var 0) (.let2 (.add .w64) (.var 34) (.var 1) (.let1 (.trunc
  .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 34) (.var 3) (.let1 (.trunc
  .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 34) (.var 5) (.let1 (.trunc
  .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 34) (.var 7) (.let1 (.trunc
  .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 34) (.var 9) (.let1 (.trunc
  .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.let2 (.mul .w64) (.var 11) (.imm 4) (.let2 (.add
  .w64) (.var 33) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.mul .w64) (.var 13) (.imm 4) (.let2
  (.add .w64) (.var 33) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.mul .w64) (.var 15)
  (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.mul .w64)
  (.var 17) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.store 4 (.imm 4294967295) (.var 0)
  (.let2 (.mul .w64) (.var 19) (.imm 8) (.let2 (.add .w64) (.var 23) (.var 0) (.store 8 (.imm 0)
  (.var 0) (.let2 (.mul .w64) (.var 21) (.imm 8) (.let2 (.add .w64) (.var 23) (.var 0) (.store 8
  (.imm 0) (.var 0) (.let2 (.mul .w64) (.var 23) (.imm 4) (.let2 (.add .w64) (.var 47) (.var 0)
  (.store 4 (.imm 0) (.var 0) (.let2 (.mul .w64) (.var 25) (.imm 4) (.let2 (.add .w64) (.var 43)
  (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.mul .w64) (.var 27) (.imm 4) (.let2 (.add .w64)
  (.var 43) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.mul .w64) (.var 29) (.imm 4)
  (.let2 (.add .w64) (.var 43) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.mul .w64)
  (.var 31) (.imm 4) (.let2 (.add .w64) (.var 43) (.var 0) (.store 4 (.imm 4294967295) (.var 0)
  (.let2 (.mul .w64) (.var 33) (.imm 4) (.let2 (.add .w64) (.var 43) (.var 0) (.store 4 (.imm 0)
  (.var 0) (.let2 (.add .w64) (.var 35) (.imm 1) (.jump 0 [(.var
  0)]))))))))))))))))))))))))))))))))))))))))))))))))))))) (.let2 (.mul .w64) (.var 36) (.imm 4)
  (.let2 (.add .w64) (.var 9) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.mul .w64) (.var 38)
  (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.ret
  [])))))))))] (.jump 0 [(.imm 0)]))))))))))))))))))))))))))))))))))))))

theorem ok_105 : UTblOkAt kissatModule kissatSigs 0 105 (.leaf uf_105) :=
  utbl_leaf_of_src (localIdx := 1) mem_of_Internal rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_fixed_bytes` (id 106, `Src.Internal[2]`). -/
@[expose] noncomputable def uf_106 : UFlat :=
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var
  0) (.imm 7) (.let1 (.not .w64) (.imm 7) (.let2 .and (.var 1) (.var 0) (.let2 (.add .w64) (.var 5)
  (.imm 7) (.let1 (.not .w64) (.imm 7) (.let2 .and (.var 1) (.var 0) (.let2 (.add .w64) (.var 8)
  (.imm 1) (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add
  .w64) (.var 0) (.imm 7) (.let1 (.not .w64) (.imm 7) (.let2 .and (.var 1) (.var 0) (.group [(.let2
  (.add .w64) (.imm 1152) (.imm 320) (.let2 (.mul .w64) (.var 11) (.imm 3) (.let2 (.add .w64) (.var
  1) (.var 0) (.let2 (.mul .w64) (.var 10) (.imm 5) (.let2 (.add .w64) (.var 1) (.var 0) (.let2
  (.mul .w64) (.var 6) (.imm 16) (.let2 (.add .w64) (.var 1) (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 3) (.let2 (.shl .w64) (.var 21) (.var 0) (.let2 (.add .w64) (.var 2) (.var 0) (.let1 (.sext
  .w32 .w64) (.imm 6) (.let2 (.shl .w64) (.var 26) (.var 0) (.let2 (.add .w64) (.var 2) (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.shl .w64) (.var 14) (.var 0) (.let2 (.add .w64) (.var
  2) (.var 0) (.ret [(.var 0)])))))))))))))))))] (.let2 (.add .w64) (.var 14) (.imm 1) (.let2 (.cmp
  .ult .w64) (.var 0) (.imm 1000) (.jnz (.var 0) (.let2 (.add .w64) (.var 16) (.imm 1) (.jump 0
  [(.var 0)])) (.jump 0 [(.imm 1000)])))))))))))))))))))

theorem ok_106 : UTblOkAt kissatModule kissatSigs 0 106 (.leaf uf_106) :=
  utbl_leaf_of_src (localIdx := 2) mem_of_Internal rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_init_ptrs` (id 107, `Src.Internal[3]`). -/
@[expose] noncomputable def uf_107 : UFlat :=
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var
  0) (.imm 7) (.let1 (.not .w64) (.imm 7) (.let2 .and (.var 1) (.var 0) (.let2 (.add .w64) (.var 5)
  (.imm 7) (.let1 (.not .w64) (.imm 7) (.let2 .and (.var 1) (.var 0) (.let2 (.add .w64) (.var 8)
  (.imm 1) (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add
  .w64) (.var 0) (.imm 7) (.let1 (.not .w64) (.imm 7) (.let2 .and (.var 1) (.var 0) (.let1 (.sext
  .w32 .w64) (.imm 3) (.let2 (.shl .w64) (.var 15) (.var 0) (.group [(.let2 (.add .w64) (.var 18)
  (.imm 1152) (.let2 (.add .w64) (.var 20) (.imm 64) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64)
  (.var 1) (.var 14) (.let2 (.add .w64) (.var 22) (.imm 880) (.store 8 (.var 1) (.var 0) (.let2
  (.add .w64) (.var 1) (.var 16) (.let2 (.add .w64) (.var 24) (.imm 808) (.store 8 (.var 1) (.var
  0) (.let2 (.add .w64) (.var 1) (.var 18) (.let2 (.add .w64) (.var 26) (.imm 72) (.store 8 (.var
  1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 17) (.let2 (.add .w64) (.var 28) (.imm 224) (.store
  8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 19) (.let2 (.add .w64) (.var 30) (.imm 392)
  (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 21) (.let2 (.add .w64) (.var 32)
  (.imm 400) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 23) (.let2 (.add .w64)
  (.var 34) (.imm 888) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 25) (.let2
  (.add .w64) (.var 36) (.imm 800) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var
  21) (.let2 (.add .w64) (.var 38) (.imm 80) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var
  1) (.var 23) (.let2 (.add .w64) (.var 40) (.imm 88) (.store 8 (.var 1) (.var 0) (.let2 (.add
  .w64) (.var 1) (.var 25) (.let2 (.add .w64) (.var 42) (.imm 96) (.store 8 (.var 1) (.var 0)
  (.let2 (.add .w64) (.var 1) (.var 27) (.let2 (.add .w64) (.var 44) (.imm 360) (.store 8 (.var 1)
  (.var 0) (.let2 (.add .w64) (.var 1) (.var 29) (.let2 (.add .w64) (.var 46) (.imm 136) (.store 8
  (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 31) (.let2 (.add .w64) (.var 48) (.imm 200)
  (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 33) (.let2 (.add .w64) (.var 50)
  (.imm 208) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 35) (.let2 (.add .w64)
  (.var 52) (.imm 240) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 37) (.let2
  (.add .w64) (.var 54) (.imm 416) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var
  39) (.let2 (.add .w64) (.var 56) (.imm 368) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var
  1) (.var 41) (.let2 (.add .w64) (.var 58) (.imm 376) (.store 8 (.var 1) (.var 0) (.let2 (.add
  .w64) (.var 1) (.var 43) (.let2 (.add .w64) (.var 60) (.imm 384) (.store 8 (.var 1) (.var 0)
  (.let2 (.add .w64) (.var 1) (.var 45) (.let2 (.add .w64) (.var 62) (.imm 832) (.store 8 (.var 1)
  (.var 0) (.let2 (.add .w64) (.var 1) (.var 47) (.let2 (.add .w64) (.var 64) (.imm 840) (.store 8
  (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 49) (.let2 (.add .w64) (.var 66) (.imm 104)
  (.store 8 (.var 1) (.var 0) (.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.shl .w64) (.var 64) (.var
  0) (.let2 (.add .w64) (.var 3) (.var 0) (.let2 (.add .w64) (.var 70) (.imm 816) (.store 8 (.var
  1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 53) (.let2 (.add .w64) (.var 72) (.imm 408) (.store
  8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 55) (.let2 (.add .w64) (.var 74) (.imm 848)
  (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 57) (.let2 (.add .w64) (.var 76)
  (.imm 856) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 59) (.let2 (.add .w64)
  (.var 78) (.imm 864) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 61) (.let2
  (.add .w64) (.var 80) (.imm 872) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var
  63) (.let2 (.add .w64) (.var 82) (.imm 216) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var
  1) (.var 65) (.let2 (.add .w64) (.var 84) (.imm 824) (.store 8 (.var 1) (.var 0) (.let2 (.add
  .w64) (.var 1) (.var 67) (.let2 (.add .w64) (.var 86) (.imm 232) (.store 8 (.var 1) (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.shl .w64) (.var 69) (.var 0) (.let2 (.add .w64) (.var
  3) (.var 0) (.let2 (.add .w64) (.var 90) (.imm 432) (.store 8 (.var 1) (.var 0) (.let2 (.add
  .w64) (.var 1) (.imm 256) (.let2 (.add .w64) (.var 92) (.imm 936) (.store 8 (.var 1) (.var 0)
  (.let2 (.add .w64) (.var 1) (.imm 64) (.let2 (.add .w64) (.var 0) (.var 78) (.let2 (.add .w64)
  (.var 95) (.imm 112) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 96) (.imm 264) (.store
  8 (.var 78) (.var 0) (.ret
  [])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  )))))))))))))))))))))] (.let2 (.add .w64) (.var 16) (.imm 1) (.let2 (.cmp .ult .w64) (.var 0)
  (.imm 1000) (.jnz (.var 0) (.let2 (.add .w64) (.var 18) (.imm 1) (.jump 0 [(.var 0)])) (.jump 0
  [(.imm 1000)])))))))))))))))))))))

theorem ok_107 : UTblOkAt kissatModule kissatSigs 0 107 (.leaf uf_107) :=
  utbl_leaf_of_src (localIdx := 3) mem_of_Internal rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_init_header` (id 108, `Src.Internal[4]`). -/
@[expose] noncomputable def uf_108 : UFlat :=
  (.let2 (.add .w64) (.var 3) (.imm 768) (.store 8 (.var 2) (.var 0) (.let2 (.add .w64) (.var 4)
  (.imm 776) (.store 8 (.var 4) (.var 0) (.let2 (.sub .w64) (.var 3) (.var 4) (.let2 (.add .w64)
  (.var 6) (.imm 784) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 7) (.imm 792) (.store 8
  (.imm 0) (.var 0) (.let2 (.add .w64) (.var 8) (.imm 456) (.store 8 (.imm 0) (.var 0) (.let2 (.add
  .w64) (.var 9) (.imm 48) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 10) (.imm 56)
  (.store 8 (.imm 1) (.var 0) (.let2 (.add .w64) (.var 11) (.imm 464) (.store 8 (.imm 0) (.var 0)
  (.let2 (.add .w64) (.var 12) (.imm 472) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 13)
  (.imm 480) (.store 8 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 14) (.imm 488) (.store 8
  (.imm 0) (.var 0) (.let2 (.add .w64) (.var 15) (.imm 496) (.store 8 (.imm 0) (.var 0) (.let2
  (.add .w64) (.var 16) (.imm 504) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 17) (.imm
  512) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 18) (.imm 520) (.store 8 (.imm 0) (.var
  0) (.let2 (.add .w64) (.var 19) (.imm 144) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var
  20) (.imm 152) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 21) (.imm 160) (.store 8
  (.imm 0) (.var 0) (.let2 (.add .w64) (.var 22) (.imm 168) (.store 8 (.var 20) (.var 0) (.let2
  (.add .w64) (.var 23) (.imm 176) (.store 8 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var
  24) (.imm 528) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 25) (.imm 536) (.store 8
  (.imm 0) (.var 0) (.let2 (.add .w64) (.var 26) (.imm 544) (.store 8 (.imm 0) (.var 0) (.let2
  (.add .w64) (.var 27) (.imm 184) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 28) (.imm
  192) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 29) (.imm 248) (.store 8 (.imm 0) (.var
  0) (.let2 (.add .w64) (.var 30) (.imm 256) (.store 8 (.imm 4607182418800017408) (.var 0) (.let2
  (.add .w64) (.var 31) (.imm 272) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 32) (.imm
  280) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 33) (.imm 288) (.store 8 (.imm 1024)
  (.var 0) (.let2 (.add .w64) (.var 34) (.imm 296) (.store 8 (.imm 1048576) (.var 0) (.let2 (.add
  .w64) (.var 35) (.imm 304) (.store 8 (.imm 1024) (.var 0) (.let2 (.add .w64) (.var 36) (.imm 312)
  (.store 8 (.imm 1) (.var 0) (.let2 (.add .w64) (.var 37) (.imm 320) (.store 8 (.imm 1) (.var 0)
  (.let2 (.add .w64) (.var 38) (.imm 328) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 39)
  (.imm 336) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 40) (.imm 344) (.store 8 (.imm 0)
  (.var 0) (.let2 (.add .w64) (.var 41) (.imm 352) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64)
  (.var 42) (.imm 552) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 43) (.imm 560) (.store
  8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 44) (.imm 568) (.store 8 (.imm 0) (.var 0) (.let2
  (.add .w64) (.var 45) (.imm 576) (.store 8 (.imm 1000) (.var 0) (.let2 (.add .w64) (.var 46)
  (.imm 584) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 47) (.imm 592) (.store 8 (.imm 0)
  (.var 0) (.let2 (.add .w64) (.var 48) (.imm 600) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64)
  (.var 49) (.imm 608) (.store 8 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 50) (.imm 616)
  (.store 8 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 51) (.imm 624) (.store 8 (.imm
  4294967295) (.var 0) (.let2 (.add .w64) (.var 52) (.imm 632) (.store 8 (.imm 0) (.var 0) (.let2
  (.add .w64) (.var 53) (.imm 640) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 54) (.imm
  648) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 55) (.imm 656) (.store 8 (.imm 0) (.var
  0) (.let2 (.add .w64) (.var 56) (.imm 664) (.store 8 (.imm 1000) (.var 0) (.let2 (.add .w64)
  (.var 57) (.imm 672) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 58) (.imm 680) (.store
  8 (.imm 1000) (.var 0) (.let2 (.add .w64) (.var 59) (.imm 688) (.store 8 (.imm 0) (.var 0) (.let2
  (.add .w64) (.var 60) (.imm 696) (.store 8 (.imm 2) (.var 0) (.let2 (.add .w64) (.var 61) (.imm
  704) (.store 8 (.imm 6) (.var 0) (.let2 (.add .w64) (.var 62) (.imm 712) (.store 8 (.imm 0) (.var
  0) (.let2 (.add .w64) (.var 63) (.imm 720) (.store 8 (.imm 1) (.var 0) (.let2 (.add .w64) (.var
  64) (.imm 728) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 65) (.imm 736) (.store 8
  (.imm 4607182418800017408) (.var 0) (.let2 (.add .w64) (.var 66) (.imm 744) (.store 8 (.imm 0)
  (.var 0) (.let2 (.add .w64) (.var 67) (.imm 752) (.store 8 (.imm 4607182418800017408) (.var 0)
  (.let2 (.add .w64) (.var 68) (.imm 760) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 69)
  (.imm 912) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 69) (.imm 1) (.let2 .xor (.imm
  11400714819323198485) (.var 0) (.let2 (.add .w64) (.var 72) (.imm 944) (.store 8 (.var 1) (.var
  0) (.let2 (.add .w64) (.var 73) (.imm 952) (.store 8 (.imm 100) (.var 0) (.let2 (.add .w64) (.var
  74) (.imm 960) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 75) (.imm 968) (.store 8
  (.imm 0) (.var 0) (.let2 (.add .w64) (.var 76) (.imm 976) (.store 8 (.imm 2000) (.var 0) (.let2
  (.add .w64) (.var 77) (.imm 984) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 78) (.imm
  992) (.store 8 (.imm 5000) (.var 0) (.let2 (.add .w64) (.var 79) (.imm 1000) (.store 8 (.imm 0)
  (.var 0) (.let2 (.add .w64) (.var 80) (.imm 1008) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64)
  (.var 81) (.imm 1016) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 82) (.imm 1024)
  (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 83) (.imm 1032) (.store 8 (.imm 0) (.var 0)
  (.let2 (.add .w64) (.var 84) (.imm 1040) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 85)
  (.imm 1048) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 86) (.imm 1056) (.store 8 (.imm
  0) (.var 0) (.let2 (.add .w64) (.var 87) (.imm 1064) (.store 8 (.imm 0) (.var 0) (.let2 (.add
  .w64) (.var 88) (.imm 1072) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 89) (.imm 1080)
  (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 90) (.imm 1088) (.store 8 (.imm 0) (.var 0)
  (.let2 (.add .w64) (.var 91) (.imm 1096) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 92)
  (.imm 1104) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 93) (.imm 1112) (.store 8 (.imm
  0) (.var 0) (.let2 (.add .w64) (.var 94) (.imm 1120) (.store 8 (.imm 0) (.var 0) (.let2 (.add
  .w64) (.var 95) (.imm 1128) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 96) (.imm 1136)
  (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 97) (.imm 1144) (.store 8 (.imm 0) (.var 0)
  (.ret
  [])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  )))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem ok_108 : UTblOkAt kissatModule kissatSigs 0 108 (.leaf uf_108) :=
  utbl_leaf_of_src (localIdx := 4) mem_of_Internal rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_calc_max_vars` (id 109, `Src.Internal[5]`). -/
@[expose] noncomputable def uf_109 : UFlat :=
  (.let2 (.sub .w64) (.var 3) (.var 0) (.group [(.let2 (.add .w64) (.var 4) (.var 0) (.call 106
  [(.var 0)] (.let2 (.cmp .ult .w64) (.var 7) (.var 0) (.jnz (.var 0) (.ret [(.var 7)]) (.let2
  (.sub .w64) (.var 8) (.var 1) (.let2 (.mul .w64) (.var 7) (.imm 40) (.let2 (.add .w64) (.var 0)
  (.imm 136) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.var 11)]) (.ret
  [(.var 6)]))))))))))] (.let2 (.cmp .uge .w64) (.var 3) (.imm 2) (.jnz (.var 0) (.let2 (.mul .w64)
  (.var 3) (.imm 48) (.let2 (.add .w64) (.var 0) (.imm 8192) (.let2 (.cmp .ugt .w64) (.var 3) (.var
  0) (.jnz (.var 0) (.group [(.group [(.let2 (.mul .w64) (.var 8) (.imm 48) (.let2 (.sub .w64)
  (.var 7) (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 4096) (.let2D .udiv (.var 0) (.imm 2688)
  (.group [(.jump 3 [(.var 0)])] (.let2 (.cmp .ult .w64) (.var 4) (.var 0) (.jnz (.var 0) (.jump 0
  [(.var 5)]) (.jump 0 [(.var 1)]))))))))] (.let2 (.cmp .ult .w64) (.var 0) (.imm 256) (.jnz (.var
  0) (.jump 0 [(.imm 256)]) (.jump 0 [(.var 1)]))))] (.let2 (.cmp .ult .w64) (.var 7) (.imm 8192)
  (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.shl .w64) (.var 9) (.var 0) (.jump 0
  [(.var 0)]))) (.jump 0 [(.imm 32768)])))) (.jump 0 [(.imm 0)]))))) (.jump 0 [(.imm 0)])))))

theorem ok_109 : UTblOkAt kissatModule kissatSigs 0 109 (.leaf uf_109) :=
  utbl_leaf_of_src (localIdx := 5) mem_of_Internal rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_calc_extend_cap` (id 110, `Src.Internal[6]`). -/
@[expose] noncomputable def uf_110 : UFlat :=
  (.let2 (.cmp .ult .w64) (.var 0) (.imm 8192) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 (.sext .w32
  .w64) (.imm 5) (.let2 (.lshr .w64) (.var 2) (.var 0) (.group [(.let1 (.not .w64) (.imm 1) (.let2
  .and (.var 1) (.var 0) (.ret [(.var 0)])))] (.let2 (.cmp .ugt .w64) (.var 0) (.imm 4194304) (.jnz
  (.var 0) (.jump 0 [(.imm 4194304)]) (.jump 0 [(.var 1)]))))))))

theorem ok_110 : UTblOkAt kissatModule kissatSigs 0 110 (.leaf uf_110) :=
  utbl_leaf_of_src (localIdx := 6) mem_of_Internal rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_calc_scratch_cap` (id 111, `Src.Internal[7]`). -/
@[expose] noncomputable def uf_111 : UFlat :=
  (.let2 (.cmp .ult .w64) (.var 0) (.imm 8192) (.jnz (.var 0) (.ret [(.imm 0)]) (.group [(.group
  [(.let1 (.not .w64) (.imm 1) (.let2 .and (.var 1) (.var 0) (.ret [(.var 0)])))] (.let2 (.cmp .ugt
  .w64) (.var 0) (.imm 67108864) (.jnz (.var 0) (.jump 0 [(.imm 67108864)]) (.jump 0 [(.var
  1)]))))] (.let2 (.cmp .uge .w64) (.var 1) (.imm 16384) (.jnz (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 4) (.let2 (.lshr .w64) (.var 3) (.var 0) (.jump 0 [(.var 0)]))) (.let1 (.sext .w32 .w64)
  (.imm 5) (.let2 (.lshr .w64) (.var 3) (.var 0) (.jump 0 [(.var 0)]))))))))

theorem ok_111 : UTblOkAt kissatModule kissatSigs 0 111 (.leaf uf_111) :=
  utbl_leaf_of_src (localIdx := 7) mem_of_Internal rfl rfl (by t_kernel_rfl)

end

end LeanQbe.T.Examples.Kissat.NvCdcl
