/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.NvCdcl.Sigs
import LeanQbe.T.FlatLemmas

/-!
# Kissat `UTbl` Leaf Certification Partition 3 (`NvCdcl.UTblLeaf3`)

Certifies 14 pre-compiled `UFlat` leaves via `utbl_leaf_of_src` + `t_kernel_rfl`
(`0` `Kissat.Proof.*` imports, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full

public section

/-- `UFlat` for `kissat_fixed_bytes` (id 101, `Src.Internal[2]`). -/
@[expose] def uf_101 : UFlat :=
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var
  0) (.imm 7) (.let1 (.not .w64) (.imm 7) (.let2 .and (.var 1) (.var 0) (.let2 (.add .w64) (.var
  5) (.imm 7) (.let1 (.not .w64) (.imm 7) (.let2 .and (.var 1) (.var 0) (.let2 (.add .w64) (.var
  8) (.imm 1) (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add
  .w64) (.var 0) (.imm 7) (.let1 (.not .w64) (.imm 7) (.let2 .and (.var 1) (.var 0) (.group
  [(.let2 (.add .w64) (.imm 1152) (.imm 320) (.let2 (.mul .w64) (.var 11) (.imm 3) (.let2 (.add
  .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 10) (.imm 5) (.let2 (.add .w64) (.var 1) (.var
  0) (.let2 (.mul .w64) (.var 6) (.imm 15) (.let2 (.add .w64) (.var 1) (.var 0) (.let1 (.sext .w32
  .w64) (.imm 3) (.let2 (.shl .w64) (.var 21) (.var 0) (.let2 (.add .w64) (.var 2) (.var 0) (.let1
  (.sext .w32 .w64) (.imm 6) (.let2 (.shl .w64) (.var 26) (.var 0) (.let2 (.add .w64) (.var 2)
  (.var 0) (.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.shl .w64) (.var 14) (.var 0) (.let2 (.add
  .w64) (.var 2) (.var 0) (.ret [(.var 0)])))))))))))))))))] (.let2 (.add .w64) (.var 14) (.imm 1)
  (.let2 (.cmp .ult .w64) (.var 0) (.imm 1000) (.jnz (.var 0) (.let2 (.add .w64) (.var 16) (.imm
  1) (.jump 0 [(.var 0)])) (.jump 0 [(.imm 1000)])))))))))))))))))))

theorem ok_101 : UTblOkAt kissatModule kissatSigs 0 101 (.leaf uf_101) :=
  utbl_leaf_of_src (localIdx := 2) mem_of_Internal rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_init_ptrs` (id 102, `Src.Internal[3]`). -/
@[expose] def uf_102 : UFlat :=
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var
  0) (.imm 7) (.let1 (.not .w64) (.imm 7) (.let2 .and (.var 1) (.var 0) (.let2 (.add .w64) (.var
  5) (.imm 7) (.let1 (.not .w64) (.imm 7) (.let2 .and (.var 1) (.var 0) (.let2 (.add .w64) (.var
  8) (.imm 1) (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add
  .w64) (.var 0) (.imm 7) (.let1 (.not .w64) (.imm 7) (.let2 .and (.var 1) (.var 0) (.let1 (.sext
  .w32 .w64) (.imm 3) (.let2 (.shl .w64) (.var 15) (.var 0) (.group [(.let2 (.add .w64) (.var 18)
  (.imm 1152) (.let2 (.add .w64) (.var 20) (.imm 64) (.store 8 (.var 1) (.var 0) (.let2 (.add
  .w64) (.var 1) (.var 14) (.let2 (.add .w64) (.var 22) (.imm 880) (.store 8 (.var 1) (.var 0)
  (.let2 (.add .w64) (.var 1) (.var 16) (.let2 (.add .w64) (.var 24) (.imm 808) (.store 8 (.var 1)
  (.var 0) (.let2 (.add .w64) (.var 1) (.var 18) (.let2 (.add .w64) (.var 26) (.imm 72) (.store 8
  (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 17) (.let2 (.add .w64) (.var 28) (.imm 224)
  (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 19) (.let2 (.add .w64) (.var 30)
  (.imm 392) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 21) (.let2 (.add .w64)
  (.var 32) (.imm 400) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 23) (.let2
  (.add .w64) (.var 34) (.imm 888) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var
  25) (.let2 (.add .w64) (.var 36) (.imm 800) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var
  1) (.var 21) (.let2 (.add .w64) (.var 38) (.imm 80) (.store 8 (.var 1) (.var 0) (.let2 (.add
  .w64) (.var 1) (.var 23) (.let2 (.add .w64) (.var 40) (.imm 88) (.store 8 (.var 1) (.var 0)
  (.let2 (.add .w64) (.var 1) (.var 25) (.let2 (.add .w64) (.var 42) (.imm 96) (.store 8 (.var 1)
  (.var 0) (.let2 (.add .w64) (.var 1) (.var 27) (.let2 (.add .w64) (.var 44) (.imm 360) (.store 8
  (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 29) (.let2 (.add .w64) (.var 46) (.imm 136)
  (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 31) (.let2 (.add .w64) (.var 48)
  (.imm 200) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 33) (.let2 (.add .w64)
  (.var 50) (.imm 208) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 35) (.let2
  (.add .w64) (.var 52) (.imm 240) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var
  37) (.let2 (.add .w64) (.var 54) (.imm 416) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var
  1) (.var 39) (.let2 (.add .w64) (.var 56) (.imm 368) (.store 8 (.var 1) (.var 0) (.let2 (.add
  .w64) (.var 1) (.var 41) (.let2 (.add .w64) (.var 58) (.imm 376) (.store 8 (.var 1) (.var 0)
  (.let2 (.add .w64) (.var 1) (.var 43) (.let2 (.add .w64) (.var 60) (.imm 384) (.store 8 (.var 1)
  (.var 0) (.let2 (.add .w64) (.var 1) (.var 45) (.let2 (.add .w64) (.var 62) (.imm 832) (.store 8
  (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 47) (.let2 (.add .w64) (.var 64) (.imm 840)
  (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 49) (.let2 (.add .w64) (.var 66)
  (.imm 104) (.store 8 (.var 1) (.var 0) (.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.shl .w64)
  (.var 64) (.var 0) (.let2 (.add .w64) (.var 3) (.var 0) (.let2 (.add .w64) (.var 70) (.imm 816)
  (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 53) (.let2 (.add .w64) (.var 72)
  (.imm 408) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 55) (.let2 (.add .w64)
  (.var 74) (.imm 848) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var 57) (.let2
  (.add .w64) (.var 76) (.imm 856) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var
  59) (.let2 (.add .w64) (.var 78) (.imm 864) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var
  1) (.var 61) (.let2 (.add .w64) (.var 80) (.imm 872) (.store 8 (.var 1) (.var 0) (.let2 (.add
  .w64) (.var 1) (.var 63) (.let2 (.add .w64) (.var 82) (.imm 216) (.store 8 (.var 1) (.var 0)
  (.let2 (.add .w64) (.var 1) (.var 65) (.let2 (.add .w64) (.var 84) (.imm 824) (.store 8 (.var 1)
  (.var 0) (.let2 (.add .w64) (.var 1) (.var 67) (.let2 (.add .w64) (.var 86) (.imm 232) (.store 8
  (.var 1) (.var 0) (.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.shl .w64) (.var 69) (.var 0) (.let2
  (.add .w64) (.var 3) (.var 0) (.let2 (.add .w64) (.var 90) (.imm 432) (.store 8 (.var 1) (.var
  0) (.let2 (.add .w64) (.var 1) (.imm 256) (.let2 (.add .w64) (.var 92) (.imm 936) (.store 8
  (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.imm 64) (.let2 (.add .w64) (.var 94) (.imm 112)
  (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 95) (.imm 264) (.store 8 (.var 77) (.var 0)
  (.ret []))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  )))))))))))))))))))))))))))))))))))))))))))))))))))))))))] (.let2 (.add .w64) (.var 16) (.imm 1)
  (.let2 (.cmp .ult .w64) (.var 0) (.imm 1000) (.jnz (.var 0) (.let2 (.add .w64) (.var 18) (.imm
  1) (.jump 0 [(.var 0)])) (.jump 0 [(.imm 1000)])))))))))))))))))))))

theorem ok_102 : UTblOkAt kissatModule kissatSigs 0 102 (.leaf uf_102) :=
  utbl_leaf_of_src (localIdx := 3) mem_of_Internal rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_init_header` (id 103, `Src.Internal[4]`). -/
@[expose] def uf_103 : UFlat :=
  (.let2 (.add .w64) (.var 3) (.imm 768) (.store 8 (.var 2) (.var 0) (.let2 (.add .w64) (.var 4)
  (.imm 776) (.store 8 (.var 4) (.var 0) (.let2 (.sub .w64) (.var 3) (.var 4) (.let2 (.add .w64)
  (.var 6) (.imm 784) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 7) (.imm 792) (.store 8
  (.imm 0) (.var 0) (.let2 (.add .w64) (.var 8) (.imm 456) (.store 8 (.imm 0) (.var 0) (.let2
  (.add .w64) (.var 9) (.imm 48) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 10) (.imm
  56) (.store 8 (.imm 1) (.var 0) (.let2 (.add .w64) (.var 11) (.imm 464) (.store 8 (.imm 0) (.var
  0) (.let2 (.add .w64) (.var 12) (.imm 472) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var
  13) (.imm 480) (.store 8 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 14) (.imm 488)
  (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 15) (.imm 496) (.store 8 (.imm 0) (.var 0)
  (.let2 (.add .w64) (.var 16) (.imm 504) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 17)
  (.imm 512) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 18) (.imm 520) (.store 8 (.imm
  0) (.var 0) (.let2 (.add .w64) (.var 19) (.imm 144) (.store 8 (.imm 0) (.var 0) (.let2 (.add
  .w64) (.var 20) (.imm 152) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 21) (.imm 160)
  (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 22) (.imm 168) (.store 8 (.var 20) (.var 0)
  (.let2 (.add .w64) (.var 23) (.imm 176) (.store 8 (.imm 4294967295) (.var 0) (.let2 (.add .w64)
  (.var 24) (.imm 528) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 25) (.imm 536) (.store
  8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 26) (.imm 544) (.store 8 (.imm 0) (.var 0) (.let2
  (.add .w64) (.var 27) (.imm 184) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 28) (.imm
  192) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 29) (.imm 248) (.store 8 (.imm 0)
  (.var 0) (.let2 (.add .w64) (.var 30) (.imm 256) (.store 8 (.imm 4607182418800017408) (.var 0)
  (.let2 (.add .w64) (.var 31) (.imm 272) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 32)
  (.imm 280) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 33) (.imm 288) (.store 8 (.imm
  1024) (.var 0) (.let2 (.add .w64) (.var 34) (.imm 296) (.store 8 (.imm 1048576) (.var 0) (.let2
  (.add .w64) (.var 35) (.imm 304) (.store 8 (.imm 1024) (.var 0) (.let2 (.add .w64) (.var 36)
  (.imm 312) (.store 8 (.imm 1) (.var 0) (.let2 (.add .w64) (.var 37) (.imm 320) (.store 8 (.imm
  1) (.var 0) (.let2 (.add .w64) (.var 38) (.imm 328) (.store 8 (.imm 0) (.var 0) (.let2 (.add
  .w64) (.var 39) (.imm 336) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 40) (.imm 344)
  (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 41) (.imm 352) (.store 8 (.imm 0) (.var 0)
  (.let2 (.add .w64) (.var 42) (.imm 552) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 43)
  (.imm 560) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 44) (.imm 568) (.store 8 (.imm
  0) (.var 0) (.let2 (.add .w64) (.var 45) (.imm 576) (.store 8 (.imm 1000) (.var 0) (.let2 (.add
  .w64) (.var 46) (.imm 584) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 47) (.imm 592)
  (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 48) (.imm 600) (.store 8 (.imm 0) (.var 0)
  (.let2 (.add .w64) (.var 49) (.imm 608) (.store 8 (.imm 4294967295) (.var 0) (.let2 (.add .w64)
  (.var 50) (.imm 616) (.store 8 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 51) (.imm
  624) (.store 8 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 52) (.imm 632) (.store 8
  (.imm 0) (.var 0) (.let2 (.add .w64) (.var 53) (.imm 640) (.store 8 (.imm 0) (.var 0) (.let2
  (.add .w64) (.var 54) (.imm 648) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 55) (.imm
  656) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 56) (.imm 664) (.store 8 (.imm 1000)
  (.var 0) (.let2 (.add .w64) (.var 57) (.imm 672) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64)
  (.var 58) (.imm 680) (.store 8 (.imm 1000) (.var 0) (.let2 (.add .w64) (.var 59) (.imm 688)
  (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 60) (.imm 696) (.store 8 (.imm 2) (.var 0)
  (.let2 (.add .w64) (.var 61) (.imm 704) (.store 8 (.imm 6) (.var 0) (.let2 (.add .w64) (.var 62)
  (.imm 712) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 63) (.imm 720) (.store 8 (.imm
  1) (.var 0) (.let2 (.add .w64) (.var 64) (.imm 728) (.store 8 (.imm 0) (.var 0) (.let2 (.add
  .w64) (.var 65) (.imm 736) (.store 8 (.imm 4607182418800017408) (.var 0) (.let2 (.add .w64)
  (.var 66) (.imm 744) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 67) (.imm 752) (.store
  8 (.imm 4607182418800017408) (.var 0) (.let2 (.add .w64) (.var 68) (.imm 760) (.store 8 (.imm 0)
  (.var 0) (.let2 (.add .w64) (.var 69) (.imm 912) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64)
  (.var 69) (.imm 1) (.let2 .xor (.imm 11400714819323198485) (.var 0) (.let2 (.add .w64) (.var 72)
  (.imm 944) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 73) (.imm 952) (.store 8 (.imm
  100) (.var 0) (.let2 (.add .w64) (.var 74) (.imm 960) (.store 8 (.imm 0) (.var 0) (.let2 (.add
  .w64) (.var 75) (.imm 968) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 76) (.imm 976)
  (.store 8 (.imm 2000) (.var 0) (.let2 (.add .w64) (.var 77) (.imm 984) (.store 8 (.imm 0) (.var
  0) (.let2 (.add .w64) (.var 78) (.imm 992) (.store 8 (.imm 5000) (.var 0) (.let2 (.add .w64)
  (.var 79) (.imm 1000) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 80) (.imm 1008)
  (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 81) (.imm 1016) (.store 8 (.imm 0) (.var 0)
  (.let2 (.add .w64) (.var 82) (.imm 1024) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var
  83) (.imm 1032) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 84) (.imm 1040) (.store 8
  (.imm 0) (.var 0) (.let2 (.add .w64) (.var 85) (.imm 1048) (.store 8 (.imm 0) (.var 0) (.let2
  (.add .w64) (.var 86) (.imm 1056) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 87) (.imm
  1064) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 88) (.imm 1072) (.store 8 (.imm 0)
  (.var 0) (.let2 (.add .w64) (.var 89) (.imm 1080) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64)
  (.var 90) (.imm 1088) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 91) (.imm 1096)
  (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 92) (.imm 1104) (.store 8 (.imm 0) (.var 0)
  (.let2 (.add .w64) (.var 93) (.imm 1112) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var
  94) (.imm 1120) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 95) (.imm 1128) (.store 8
  (.imm 0) (.var 0) (.let2 (.add .w64) (.var 96) (.imm 1136) (.store 8 (.imm 0) (.var 0) (.let2
  (.add .w64) (.var 97) (.imm 1144) (.store 8 (.imm 0) (.var 0) (.ret
  []))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  )))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) ))))))))))

theorem ok_103 : UTblOkAt kissatModule kissatSigs 0 103 (.leaf uf_103) :=
  utbl_leaf_of_src (localIdx := 4) mem_of_Internal rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_calc_max_vars` (id 104, `Src.Internal[5]`). -/
@[expose] def uf_104 : UFlat :=
  (.let2 (.sub .w64) (.var 3) (.var 0) (.group [(.let2 (.add .w64) (.var 4) (.var 0) (.call 101
  [(.var 0)] (.let2 (.cmp .ult .w64) (.var 7) (.var 0) (.jnz (.var 0) (.ret [(.var 7)]) (.let2
  (.sub .w64) (.var 8) (.var 1) (.let2 (.mul .w64) (.var 7) (.imm 40) (.let2 (.add .w64) (.var 0)
  (.imm 136) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.var 11)]) (.ret
  [(.var 6)]))))))))))] (.let2 (.cmp .uge .w64) (.var 3) (.imm 2) (.jnz (.var 0) (.let2 (.mul
  .w64) (.var 3) (.imm 48) (.let2 (.add .w64) (.var 0) (.imm 8192) (.let2 (.cmp .ugt .w64) (.var
  3) (.var 0) (.jnz (.var 0) (.group [(.group [(.let2 (.mul .w64) (.var 8) (.imm 48) (.let2 (.sub
  .w64) (.var 7) (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 4096) (.let2D .udiv (.var 0) (.imm
  2688) (.group [(.jump 3 [(.var 0)])] (.let2 (.cmp .ult .w64) (.var 4) (.var 0) (.jnz (.var 0)
  (.jump 0 [(.var 5)]) (.jump 0 [(.var 1)]))))))))] (.let2 (.cmp .ult .w64) (.var 0) (.imm 256)
  (.jnz (.var 0) (.jump 0 [(.imm 256)]) (.jump 0 [(.var 1)]))))] (.let2 (.cmp .ult .w64) (.var 7)
  (.imm 8192) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.shl .w64) (.var 9) (.var
  0) (.jump 0 [(.var 0)]))) (.jump 0 [(.imm 32768)])))) (.jump 0 [(.imm 0)]))))) (.jump 0 [(.imm
  0)])))))

theorem ok_104 : UTblOkAt kissatModule kissatSigs 0 104 (.leaf uf_104) :=
  utbl_leaf_of_src (localIdx := 5) mem_of_Internal rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_calc_extend_cap` (id 105, `Src.Internal[6]`). -/
@[expose] def uf_105 : UFlat :=
  (.let2 (.cmp .ult .w64) (.var 0) (.imm 8192) (.jnz (.var 0) (.ret [(.imm 0)]) (.let1 (.sext .w32
  .w64) (.imm 5) (.let2 (.lshr .w64) (.var 2) (.var 0) (.group [(.let1 (.not .w64) (.imm 1) (.let2
  .and (.var 1) (.var 0) (.ret [(.var 0)])))] (.let2 (.cmp .ugt .w64) (.var 0) (.imm 4194304)
  (.jnz (.var 0) (.jump 0 [(.imm 4194304)]) (.jump 0 [(.var 1)]))))))))

theorem ok_105 : UTblOkAt kissatModule kissatSigs 0 105 (.leaf uf_105) :=
  utbl_leaf_of_src (localIdx := 6) mem_of_Internal rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_calc_scratch_cap` (id 106, `Src.Internal[7]`). -/
@[expose] def uf_106 : UFlat :=
  (.let2 (.cmp .ult .w64) (.var 0) (.imm 8192) (.jnz (.var 0) (.ret [(.imm 0)]) (.group [(.group
  [(.let1 (.not .w64) (.imm 1) (.let2 .and (.var 1) (.var 0) (.ret [(.var 0)])))] (.let2 (.cmp
  .ugt .w64) (.var 0) (.imm 67108864) (.jnz (.var 0) (.jump 0 [(.imm 67108864)]) (.jump 0 [(.var
  1)]))))] (.let2 (.cmp .uge .w64) (.var 1) (.imm 16384) (.jnz (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 4) (.let2 (.lshr .w64) (.var 3) (.var 0) (.jump 0 [(.var 0)]))) (.let1 (.sext .w32 .w64)
  (.imm 5) (.let2 (.lshr .w64) (.var 3) (.var 0) (.jump 0 [(.var 0)]))))))))

theorem ok_106 : UTblOkAt kissatModule kissatSigs 0 106 (.leaf uf_106) :=
  utbl_leaf_of_src (localIdx := 7) mem_of_Internal rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_init_arenas` (id 107, `Src.Internal[8]`). -/
@[expose] def uf_107 : UFlat :=
  (.let2 (.add .w64) (.var 3) (.imm 448) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 12)
  (.let2 (.add .w64) (.var 6) (.imm 904) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 3)
  (.let2 (.lshr .w64) (.var 6) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 3) (.let2D .udiv (.var
  0) (.imm 5) (.group [(.let2 (.add .w64) (.var 0) (.imm 5) (.let2D .udiv (.var 0) (.imm 6) (.let2
  (.sub .w64) (.var 5) (.var 2) (.let2 (.sub .w64) (.var 0) (.var 1) (.group [(.call 102 [(.var
  18), (.var 17), (.var 16)] (.let2 (.add .w64) (.var 18) (.imm 112) (.load 8 (.var 0) (.let1
  (.sext .w32 .w64) (.imm 3) (.let2 (.shl .w64) (.var 8) (.var 0) (.let2 (.add .w64) (.var 2)
  (.var 0) (.let2 (.add .w64) (.var 23) (.imm 120) (.store 8 (.var 1) (.var 0) (.let1 (.sext .w32
  .w64) (.imm 3) (.let2 (.shl .w64) (.var 7) (.var 0) (.let2 (.add .w64) (.var 3) (.var 0) (.let2
  (.add .w64) (.var 27) (.imm 128) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 1) (.var
  22) (.let2 (.add .w64) (.var 29) (.imm 424) (.store 8 (.var 1) (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 3) (.let2 (.shl .w64) (.var 16) (.var 0) (.let2 (.add .w64) (.var 3) (.var 0) (.let2 (.add
  .w64) (.var 33) (.imm 896) (.store 8 (.var 1) (.var 0) (.let1 (.sext .w32 .w64) (.imm 2) (.let2
  (.shl .w64) (.var 27) (.var 0) (.let2 (.add .w64) (.var 3) (.var 0) (.let2 (.add .w64) (.var 37)
  (.imm 920) (.store 8 (.var 1) (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64)
  (.var 26) (.var 0) (.let2 (.add .w64) (.var 40) (.imm 32) (.store 8 (.var 1) (.var 0) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 24) (.var 0) (.let2 (.add .w64) (.var 43)
  (.imm 40) (.store 8 (.var 1) (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var
  30) (.var 0) (.let2 (.add .w64) (.var 46) (.imm 440) (.store 8 (.var 1) (.var 0) (.ret
  [])))))))))))))))))))))))))))))))))))))))] (.let2 (.cmp .ugt .w64) (.var 0) (.imm 134217727)
  (.jnz (.var 0) (.jump 0 [(.imm 134217727)]) (.jump 0 [(.var 1)]))))))))] (.let2 (.cmp .ugt .w64)
  (.var 0) (.imm 134217727) (.jnz (.var 0) (.jump 0 [(.imm 134217727)]) (.jump 0 [(.var
  1)])))))))))))))

theorem ok_107 : UTblOkAt kissatModule kissatSigs 0 107 (.leaf uf_107) :=
  utbl_leaf_of_src (localIdx := 8) mem_of_Internal rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_init_state_impl` (id 108, `Src.Internal[9]`). -/
@[expose] def uf_108 : UFlat :=
  (.call 20 [(.var 4), (.var 3), (.var 2)] (.jnz (.var 0) (.load 8 (.var 3) (.let2 (.add .w64)
  (.var 4) (.imm 8) (.load 8 (.var 0) (.call 101 [(.var 2)] (.let2 (.cmp .ult .w64) (.var 6) (.var
  0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w64) (.var 7) (.var 1) (.let2 (.mul .w64)
  (.var 3) (.imm 40) (.let2 (.add .w64) (.var 0) (.imm 136) (.let2 (.cmp .ult .w64) (.var 2) (.var
  0) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 104 [(.var 11), (.var 8), (.var 6), (.var 5)] (.call
  101 [(.var 0)] (.let2 (.sub .w64) (.var 13) (.var 0) (.group [(.let2 (.mul .w64) (.var 0) (.imm
  12) (.call 105 [(.var 2)] (.call 106 [(.var 3)] (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.shl
  .w64) (.var 2) (.var 0) (.let2 (.add .w64) (.var 4) (.var 0) (.let1 (.sext .w32 .w64) (.imm 2)
  (.let2 (.shl .w64) (.var 4) (.var 0) (.let2 (.add .w64) (.var 2) (.var 0) (.group [(.let2 (.add
  .w64) (.var 28) (.imm 448) (.store 8 (.var 13) (.var 0) (.let2 (.add .w64) (.var 29) (.imm 904)
  (.store 8 (.var 4) (.var 0) (.let2 (.add .w64) (.var 30) (.imm 928) (.store 8 (.var 4) (.var 0)
  (.let2 (.sub .w64) (.var 16) (.var 3) (.call 107 [(.var 32), (.var 32), (.var 19), (.var 0)]
  (.call 103 [(.var 32), (.var 28), (.var 19), (.var 30)] (.call 99 [(.var 32)] (.call 100 [(.var
  32)] (.ret [(.imm 1)]))))))))))))] (.let2 (.mul .w64) (.var 19) (.imm 40) (.let2 (.add .w64)
  (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 136) (.let2 (.cmp .ult .w64) (.var 13) (.var
  0) (.jnz (.var 0) (.group [(.group [(.jump 2 [(.var 2), (.var 1), (.var 0)])] (.let2 (.mul .w64)
  (.var 25) (.imm 40) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 136)
  (.let2 (.cmp .ult .w64) (.var 19) (.var 0) (.jnz (.var 0) (.jump 0 [(.imm 0), (.imm 0), (.var
  18)]) (.jump 0 [(.var 17), (.var 5), (.var 4)])))))))] (.let2 (.cmp .ugt .w64) (.var 10) (.imm
  8388608) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.shl .w64) (.var 13) (.var 0)
  (.let2 (.add .w64) (.var 15) (.var 0) (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.shl .w64) (.imm
  8388608) (.var 0) (.let2 (.add .w64) (.var 2) (.var 0) (.jump 0 [(.imm 8388608), (.var
  0)]))))))) (.jump 0 [(.var 11), (.var 5)])))) (.jump 0 [(.var 11), (.var 10), (.var
  4)]))))))))))))))))] (.let2 (.cmp .uge .w64) (.var 0) (.imm 524288) (.jnz (.var 0) (.jump 0
  [(.imm 4096)]) (.jump 0 [(.imm 8)])))))))))))))))))) (.ret [(.imm 0)])))

theorem ok_108 : UTblOkAt kissatModule kissatSigs 0 108 (.leaf uf_108) :=
  utbl_leaf_of_src (localIdx := 9) mem_of_Internal rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_init_state` (id 109, `Src.Internal[10]`). -/
@[expose] def uf_109 : UFlat :=
  (.call 108 [(.var 4), (.var 3), (.var 2), (.var 1), (.var 0)] (.ret [(.var 0)]))

theorem ok_109 : UTblOkAt kissatModule kissatSigs 0 109 (.leaf uf_109) :=
  utbl_leaf_of_src (localIdx := 10) mem_of_Internal rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_init_workspace` (id 110, `Src.Internal[11]`). -/
@[expose] def uf_110 : UFlat :=
  (.let2 (.cmp .ult .w64) (.var 1) (.imm 3456) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w64)
  (.imm 18446744073709551615) (.var 2) (.let2 (.cmp .ugt .w64) (.var 4) (.var 0) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 5) (.imm 2304) (.let2 (.sub .w64) (.var 5) (.imm
  2304) (.call 109 [(.var 9), (.var 8), (.var 1), (.var 0), (.var 5)] (.jnz (.var 0) (.call 72
  [(.var 2)] (.ret [(.var 2)])) (.ret [(.imm 0)]))))))))))

theorem ok_110 : UTblOkAt kissatModule kissatSigs 0 110 (.leaf uf_110) :=
  utbl_leaf_of_src (localIdx := 11) mem_of_Internal rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_classify` (id 113, `Src.Internal[14]`). -/
@[expose] def uf_113 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 504) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 488)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.var 0) (.group [(.call 13 [(.var 6)] (.group
  [(.call 14 [(.var 8), (.var 0)] (.ret []))] (.jnz (.var 1) (.let2 .or (.var 0) (.imm 2) (.jump 0
  [(.var 0)])) (.let1 (.not .w64) (.imm 2) (.let2 .and (.var 1) (.var 0) (.jump 0 [(.var
  0)]))))))] (.let2 (.cmp .ugt .w64) (.var 0) (.imm 100000) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 6) (.imm 504) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 1000) (.let2 (.mul .w64)
  (.var 4) (.imm 990) (.let2 (.cmp .uge .w64) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 [(.imm
  1)]) (.jump 0 [(.imm 0)]))))))) (.jump 0 [(.imm 0)])))))))))

theorem ok_113 : UTblOkAt kissatModule kissatSigs 0 113 (.leaf uf_113) :=
  utbl_leaf_of_src (localIdx := 14) mem_of_Internal rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_flush_delayed_slow` (id 115, `Src.PropSearch[1]`). -/
@[expose] def uf_115 : UFlat :=
  (.let2 (.add .w64) (.var 2) (.imm 128) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 4)
  (.let2 (.add .w64) (.var 1) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 6) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 5) (.var 0) (.load 4 (.var 0)
  (.let2 (.add .w64) (.var 10) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 9) (.var 0) (.load 4 (.var 0) (.call 47 [(.var 15), (.var 8), (.var 4), (.var 0), (.imm
  2)] (.jnz (.var 0) (.let2 (.add .w64) (.var 15) (.imm 3) (.let2 (.add .w64) (.var 17) (.imm 104)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 19) (.imm 120) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 21) (.imm 40) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 1) (.var 23) (.jnz
  (.var 0) (.let2 (.mul .w64) (.var 2) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.load 4
  (.var 0) (.let2 (.add .w64) (.var 5) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 27) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 9) (.imm 2) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.load 4 (.var 0) (.let2 (.add
  .w64) (.var 37) (.imm 56) (.load 8 (.var 0) (.let2 (.add .w64) (.var 39) (.imm 464) (.load 8
  (.var 0) (.let1 .id (.var 12) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1)
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 26) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 4) (.imm 1) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.group
  [(.let2 (.add .w64) (.var 30) (.imm 3) (.jump 1 [(.var 0), (.var 1)]))] (.group [(.group [(.jump
  2 [(.var 0)])] (.group [(.group [(.jump 2 [(.var 0)])] (.group [(.call 47 [(.var 53), (.var 24),
  (.var 20), (.var 16), (.imm 2)] (.jnz (.var 0) (.let2 (.add .w64) (.var 54) (.imm 120) (.load 8
  (.var 0) (.jump 1 [(.var 0)]))) (.ret [(.imm 0)])))] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.let2 (.cmp .ugt .w64) (.var 15) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 16) (.imm 2) (.let2 (.cmp .ule .w64) (.var 0) (.var 33) (.jnz (.var 0) (.let2 (.mul .w64)
  (.var 13) (.imm 4) (.let2 (.add .w64) (.var 39) (.var 0) (.let1 (.trunc .w32) (.var 20) (.store
  4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 16) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 43) (.var 0) (.store 4 (.imm 2) (.var 0) (.let2 (.mul .w64) (.var 24)
  (.imm 4) (.let2 (.add .w64) (.var 39) (.var 0) (.store 4 (.var 32) (.var 0) (.let2 (.add .w64)
  (.var 26) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 42) (.var 0)
  (.store 4 (.var 31) (.var 0) (.let2 (.add .w64) (.var 29) (.imm 2) (.let2 (.add .w64) (.var 69)
  (.imm 56) (.store 8 (.var 1) (.var 0) (.jump 1 [(.var 45)]))))))))))))))))))) (.jump 0 []))))
  (.jump 0 []))) (.jump 0 [])))))] (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2
  (.add .w64) (.var 6) (.var 1) (.let2 (.cmp .eq .w64) (.var 0) (.var 16) (.jnz (.var 0) (.let2
  (.add .w64) (.var 17) (.imm 2) (.let2 (.cmp .ule .w64) (.var 0) (.var 34) (.jnz (.var 0) (.let2
  (.mul .w64) (.var 19) (.imm 4) (.let2 (.add .w64) (.var 34) (.var 0) (.store 4 (.var 27) (.var
  0) (.let2 (.add .w64) (.var 21) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 37) (.var 0) (.store 4 (.var 26) (.var 0) (.let2 (.add .w64) (.var 19) (.imm 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 46) (.var 0) (.let2 (.add .w64) (.var 13)
  (.imm 2) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 2) (.let2 (.add .w64) (.var 29)
  (.imm 2) (.let2 (.add .w64) (.var 69) (.imm 56) (.store 8 (.var 1) (.var 0) (.jump 1 [(.var
  45)]))))))))))))))))) (.jump 0 [])))) (.jump 0 [])))) (.jump 0 [])))))] (.let2 (.cmp .ugt .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 6) (.var 1) (.let2 (.add .w64) (.var
  0) (.imm 2) (.let2 (.cmp .ule .w64) (.var 0) (.var 17) (.jnz (.var 0) (.let2 (.add .w64) (.var
  9) (.var 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 34) (.var 0) (.load 4
  (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 14) (.var 9) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 40) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm
  4294967295) (.jnz (.var 0) (.let2 (.add .w64) (.var 20) (.var 15) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 45) (.var 0) (.store 4 (.var 38) (.var 0) (.let2 (.add .w64)
  (.var 23) (.var 18) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 49) (.var 0) (.store 4 (.var 38) (.var 0) (.let2 (.add .w64) (.var 31)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 58) (.var 0) (.let2 (.add
  .w64) (.var 25) (.imm 2) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 2) (.group
  [(.jump 2 [(.var 55)])] (.let2 (.cmp .uge .w64) (.var 39) (.imm 2) (.jnz (.var 0) (.let2 (.sub
  .w64) (.var 40) (.imm 2) (.let2 (.add .w64) (.var 82) (.imm 464) (.store 8 (.var 1) (.var 0)
  (.jump 0 [])))) (.jump 0 []))))))))))))))))))) (.jump 0 [])))))))) (.jump 0 []))))))) (.jump 0
  []))))) (.jump 0 [])))))))))))))))))))))))))))))))) (.ret [(.imm 1)])))] (.jump 0 [(.var 6),
  (.var 2)]))))))))) (.ret [(.imm 0)]))))))))))))))))

theorem ok_115 : UTblOkAt kissatModule kissatSigs 0 115 (.leaf uf_115) :=
  utbl_leaf_of_src (localIdx := 1) mem_of_PropSearch rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_propagate_ignore_hot` (id 117, `Src.PropSearch[3]`). -/
@[expose] def uf_117 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 152) (.load 8 (.var 0) (.let2 (.add .w64) (.var 3) (.imm 144)
  (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let2 (.add .w64) (.var 6) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.ret [(.imm 2)]) (.let2 (.add .w64) (.var 9) (.imm 64) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 11) (.imm 104) (.load 8 (.var 0) (.let2 (.add .w64) (.var 13) (.imm
  120) (.load 8 (.var 0) (.let2 (.add .w64) (.var 15) (.imm 112) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 17) (.imm 80) (.load 8 (.var 0) (.let2 (.add .w64) (.var 19) (.imm 88) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 21) (.imm 96) (.load 8 (.var 0) (.let2 (.add .w64) (.var 23)
  (.imm 360) (.load 8 (.var 0) (.let2 (.add .w64) (.var 25) (.imm 800) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 27) (.imm 224) (.load 8 (.var 0) (.let2 (.add .w64) (.var 29) (.imm 128)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 31) (.imm 448) (.load 8 (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 3) (.let2 (.add .w64) (.var 34) (.imm 160) (.load 8 (.var 0) (.let1 (.trunc .w32)
  (.var 0) (.let2 (.add .w64) (.var 37) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var
  0) (.imm 0) (.call 13 [(.var 40)] (.let2 .and (.var 0) (.imm 2) (.let2 (.cmp .ne .w64) (.var 0)
  (.imm 0) (.let2 (.add .w64) (.var 43) (.imm 168) (.load 8 (.var 0) (.let2 (.add .w64) (.var 45)
  (.imm 792) (.load 8 (.var 0) (.let2 (.add .w64) (.var 47) (.imm 512) (.load 8 (.var 0) (.group
  [(.let2 (.cmp .ult .w64) (.var 6) (.var 5) (.jnz (.var 0) (.let2 (.cmp .eq .w64) (.var 4) (.imm
  0) (.jnz (.var 0) (.let2 (.add .w64) (.var 58) (.imm 168) (.store 8 (.imm 0) (.var 0) (.let2
  (.add .w64) (.var 59) (.imm 152) (.store 8 (.var 10) (.var 0) (.let2 (.add .w64) (.var 60) (.imm
  144) (.store 8 (.var 10) (.var 0) (.let2 (.add .w64) (.var 61) (.imm 792) (.store 8 (.var 8)
  (.var 0) (.let2 (.add .w64) (.var 62) (.imm 512) (.store 8 (.var 8) (.var 0) (.group [(.ret
  [(.imm 2)])] (.let2 (.add .w64) (.var 63) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .ne .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.call 74 [(.var 66), (.var 10)] (.jump 0 [])) (.let2 (.add
  .w64) (.var 66) (.imm 600) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.var 12) (.let2 (.add
  .w64) (.var 69) (.imm 600) (.store 8 (.var 1) (.var 0) (.jump 0 []))))))))))))))))))))) (.let2
  (.sub .w64) (.var 5) (.imm 1) (.let2 (.mul .w64) (.var 9) (.imm 4) (.let2 (.add .w64) (.var 37)
  (.var 0) (.load 4 (.var 0) (.let2 .xor (.var 0) (.imm 1) (.let1 .id (.var 0) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 54) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 4)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 59) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2
  (.add .w64) (.var 20) (.imm 1) (.let2 (.add .w64) (.var 27) (.imm 1) (.jump 0 [(.var 0), (.var
  27), (.var 26), (.var 19), (.var 24), (.var 23), (.var 1)]))) (.let2 (.add .w64) (.var 20) (.imm
  1) (.let2 (.add .w64) (.var 2) (.imm 31) (.let2 (.lshr .w64) (.var 0) (.imm 5) (.let2 (.add
  .w64) (.var 2) (.var 0) (.let2 (.lshr .w32) (.var 17) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 64) (.var 0) (.load 4 (.var 0) (.let2 (.add
  .w64) (.var 15) (.var 10) (.group [(.group [(.let2 (.cmp .ult .w64) (.var 1) (.var 5) (.jnz
  (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 49) (.var 0) (.let2 (.mul
  .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 51) (.var 0) (.load 4 (.var 0) (.store 4 (.var
  0) (.var 3) (.let2 (.add .w64) (.var 6) (.imm 1) (.let2 (.add .w64) (.var 8) (.imm 1) (.jump 0
  [(.var 0), (.var 1)]))))))))) (.let2 (.add .w64) (.var 34) (.imm 1) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 89) (.var 0) (.let2 (.sub .w64) (.var 4) (.var 12) (.let1
  (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 2) (.group [(.group [(.let2 (.cmp .ne .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.let2 (.add .w64) (.var 108) (.imm 168) (.store 8
  (.var 50) (.var 0) (.let2 (.add .w64) (.var 59) (.imm 1) (.let2 (.add .w64) (.var 110) (.imm
  152) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 111) (.imm 144) (.store 8 (.var 25)
  (.var 0) (.let2 (.add .w64) (.var 112) (.imm 792) (.store 8 (.var 25) (.var 0) (.let2 (.add
  .w64) (.var 113) (.imm 512) (.store 8 (.var 25) (.var 0) (.group [(.ret [(.var 7)])] (.let2
  (.add .w64) (.var 114) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.call 74 [(.var 117), (.var 27)] (.jump 0 [])) (.let2 (.add .w64) (.var 117)
  (.imm 600) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.var 29) (.let2 (.add .w64) (.var 120)
  (.imm 600) (.store 8 (.var 1) (.var 0) (.jump 0 []))))))))))))))))))))))] (.let2 (.cmp .eq .w64)
  (.var 1) (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 109) (.imm 760) (.store 8 (.imm 1)
  (.var 0) (.jump 0 []))) (.jump 0 [])))) (.let2 (.add .w64) (.var 58) (.imm 1) (.jump 4 [(.var
  0), (.var 22), (.var 3), (.var 50), (.var 21), (.var 20), (.var 19)]))))] (.let2 (.cmp .ugt
  .w64) (.var 10) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 106) (.imm 40) (.load 8 (.var
  0) (.let2 (.add .w64) (.var 108) (.imm 56) (.load 8 (.var 0) (.let2 (.add .w64) (.var 110) (.imm
  464) (.load 8 (.var 0) (.group [(.group [(.jump 2 [(.var 4), (.var 3)])] (.let2 (.cmp .uge .w64)
  (.var 0) (.var 22) (.jnz (.var 0) (.let2 (.add .w64) (.var 118) (.imm 56) (.store 8 (.var 4)
  (.var 0) (.let2 (.add .w64) (.var 119) (.imm 464) (.store 8 (.var 4) (.var 0) (.jump 0 [])))))
  (.jump 0 []))))] (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 20) (.jnz (.var 0) (.let2 (.mul
  .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 86) (.var 0) (.load 4 (.var 0) (.let2 (.add
  .w64) (.var 4) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 90) (.var
  0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 94) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 8) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 118) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var
  4) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 123) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 0) (.group [(.let2 (.add .w64) (.var 28) (.imm 3) (.jump 1 [(.var 2),
  (.var 1), (.var 0)]))] (.group [(.group [(.jump 2 [(.var 3), (.var 2), (.var 1), (.var 0)])]
  (.group [(.group [(.let2 (.add .w64) (.var 139) (.imm 56) (.store 8 (.var 27) (.var 0) (.let2
  (.add .w64) (.var 140) (.imm 464) (.store 8 (.var 27) (.var 0) (.group [(.let2 (.add .w64) (.var
  142) (.imm 56) (.load 8 (.var 0) (.let2 (.add .w64) (.var 144) (.imm 464) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 146) (.imm 120) (.load 8 (.var 0) (.jump 7 [(.var 0), (.var 6), (.var
  4), (.var 2), (.var 33)])))))))] (.call 115 [(.var 141), (.var 26), (.var 46)] (.jnz (.var 0)
  (.jump 0 [(.var 46)]) (.jump 0 [(.imm 2)]))))))))] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.let2 (.cmp .ugt .w64) (.var 27) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 28) (.imm 2) (.let2 (.cmp .ule .w64) (.var 0) (.var 34) (.jnz (.var 0) (.let2 (.mul .w64)
  (.var 13) (.imm 4) (.let2 (.add .w64) (.var 131) (.var 0) (.let1 (.trunc .w32) (.var 32) (.store
  4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 16) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 135) (.var 0) (.store 4 (.imm 2) (.var 0) (.let2 (.mul .w64) (.var 36)
  (.imm 4) (.let2 (.add .w64) (.var 98) (.var 0) (.store 4 (.var 28) (.var 0) (.let2 (.add .w64)
  (.var 38) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 101) (.var 0)
  (.store 4 (.var 27) (.var 0) (.let2 (.add .w64) (.var 41) (.imm 2) (.jump 2 [(.var 103), (.var
  59), (.var 0), (.var 41)]))))))))))))))))) (.jump 0 [])))) (.jump 0 []))) (.jump 0 []))))]
  (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 6) (.var 1)
  (.let2 (.cmp .eq .w64) (.var 0) (.var 28) (.jnz (.var 0) (.let2 (.add .w64) (.var 29) (.imm 2)
  (.let2 (.cmp .ule .w64) (.var 0) (.var 35) (.jnz (.var 0) (.let2 (.mul .w64) (.var 31) (.imm 4)
  (.let2 (.add .w64) (.var 93) (.var 0) (.store 4 (.var 23) (.var 0) (.let2 (.add .w64) (.var 33)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 96) (.var 0) (.store 4
  (.var 22) (.var 0) (.let2 (.add .w64) (.var 19) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 138) (.var 0) (.let2 (.add .w64) (.var 13) (.imm 2) (.let1 (.trunc
  .w32) (.var 0) (.store 4 (.var 0) (.var 2) (.let2 (.add .w64) (.var 41) (.imm 2) (.jump 1 [(.var
  103), (.var 59), (.var 0), (.var 41)]))))))))))))))) (.jump 0 [])))) (.jump 0 [])))) (.jump 0
  [])))))] (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 6)
  (.var 1) (.let2 (.add .w64) (.var 0) (.imm 2) (.let2 (.cmp .ule .w64) (.var 0) (.var 29) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 9) (.var 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 93) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 14) (.var 9) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 99) (.var 0) (.load 4 (.var 0) (.let2
  (.cmp .eq .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let2 (.add .w64) (.var 20) (.var 15)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 104) (.var 0) (.store 4 (.var 34)
  (.var 0) (.let2 (.add .w64) (.var 23) (.var 18) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 108) (.var 0) (.store 4 (.var 34) (.var
  0) (.let2 (.add .w64) (.var 31) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 150) (.var 0) (.let2 (.add .w64) (.var 25) (.imm 2) (.let1 (.trunc .w32) (.var 0) (.store
  4 (.var 0) (.var 2) (.group [(.jump 2 [(.var 115), (.var 71), (.var 54), (.var 0)])] (.let2
  (.cmp .uge .w64) (.var 52) (.imm 2) (.jnz (.var 0) (.let2 (.sub .w64) (.var 53) (.imm 2) (.jump
  0 [(.var 0)])) (.jump 0 [(.var 53)]))))))))))))))))))) (.jump 0 [])))))))) (.jump 0 [])))))))
  (.jump 0 []))))) (.jump 0 [])))))))))))))))))))))))))))) (.jump 1 [(.var 64), (.var 20), (.var
  3), (.var 2), (.var 1)])))] (.jump 0 [(.var 2), (.var 0), (.imm 0)]))))))))) (.jump 0 [(.var
  54), (.var 10)]))))] (.let2 (.cmp .ult .w64) (.var 6) (.var 11) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 106) (.imm 464) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 14) (.var 9) (.let2 (.add
  .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 110) (.imm 464) (.store 8 (.var 1) (.var 0)
  (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 18) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1)
  (.imm 4) (.let2 (.add .w64) (.var 62) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add
  .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0)]))))) (.jump 1 [])))] (.jump 0 [(.var 12)]))))))))
  (.jump 0 []))))))))))))] (.jump 0 [(.var 5), (.var 4)]))] (.group [(.jnz (.var 0) (.group
  [(.group [(.jump 2 [(.var 18), (.var 17), (.var 16), (.var 15), (.var 5), (.var 4), (.var 3),
  (.var 2), (.var 1), (.var 0), (.var 10)])] (.jnz (.var 4) (.group [(.group [(.let2 (.mul .w64)
  (.var 47) (.imm 4) (.let2 (.add .w64) (.var 101) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0)
  (.group [(.jnz (.var 8) (.let1 .id (.var 12) (.let2 (.add .w64) (.var 0) (.imm 3) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 107) (.var 0) (.store 4 (.var 17) (.var 0)
  (.let2 (.add .w64) (.var 2) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 110) (.var 0) (.store 4 (.var 21) (.var 0) (.let2 (.add .w64) (.var 5) (.var 18) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 113) (.var 0) (.store 4 (.var 68) (.var
  0) (.jump 3 [(.var 13), (.var 12), (.var 11), (.var 10), (.var 20), (.var 26)]))))))))))))))
  (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 70) (.var 0) (.store 4 (.var 15)
  (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 73) (.var 0) (.store 4 (.var 17) (.var 0) (.let2 (.add .w64) (.var 6) (.imm 2)
  (.jump 6 [(.var 29), (.var 28), (.var 27), (.var 26), (.var 9), (.var 8), (.var 0), (.var 6),
  (.var 16), (.imm 2), (.var 21)]))))))))))] (.let2 (.cmp .ne .w64) (.var 0) (.var 26) (.jnz (.var
  0) (.let2 (.sub .w64) (.var 15) (.var 27) (.let2 (.add .w64) (.var 2) (.var 0) (.let2 (.sub
  .w64) (.var 18) (.var 29) (.let2 (.add .w64) (.var 4) (.var 0) (.let2 (.sub .w64) (.var 28)
  (.var 31) (.let2 (.add .w64) (.var 6) (.var 0) (.jump 0 [(.var 7), (.var 2), (.var 4), (.var
  0)]))))))) (.jump 0 [(.var 27), (.var 16), (.var 15), (.var 24)]))))))))] (.jnz (.var 0) (.call
  114 [(.var 112), (.var 5), (.var 4), (.var 3)] (.jump 0 [(.var 0)])) (.jump 0 [(.imm 0)])))]
  (.let2 (.cmp .ugt .w64) (.var 6) (.imm 0) (.jnz (.var 0) (.call 116 [(.var 111), (.var 7)]
  (.jump 0 [(.imm 0), (.var 0)])) (.jump 0 [(.var 7), (.imm 1)])))) (.jump 0 [(.var 19), (.var 8),
  (.var 7), (.var 16), (.var 6), (.var 5)])))] (.group [(.let2 (.cmp .ult .w64) (.var 2) (.var 10)
  (.jnz (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 54) (.var 0) (.load
  4 (.var 0) (.let2 .and (.var 0) (.imm 2147483648) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 8) (.imm 1) (.let2 .and (.var 3) (.imm 2147483647) (.let1 .id
  (.var 0) (.let2 (.add .w64) (.var 102) (.var 0) (.load 1 (.var 0) (.let2 (.mul .w64) (.var 12)
  (.imm 4) (.let2 (.add .w64) (.var 64) (.var 0) (.store 4 (.var 9) (.var 0) (.let2 (.add .w64)
  (.var 14) (.imm 1) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 4) (.let1 (.sext
  .w8 .w32) (.var 1) (.let2 (.cmp .sgt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 [(.var 24),
  (.var 23), (.var 22), (.var 21), (.var 11), (.var 4), (.var 18)]) (.let1 (.trunc .w8) (.imm 0)
  (.let1 (.sext .w8 .w32) (.var 8) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .slt .w32) (.var
  1) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 126) (.imm 528) (.store 8 (.imm 1) (.var 0)
  (.let1 .id (.var 64) (.let2 (.add .w64) (.var 128) (.imm 536) (.store 8 (.var 1) (.var 0) (.let1
  .id (.var 17) (.let2 (.add .w64) (.var 130) (.imm 544) (.store 8 (.var 1) (.var 0) (.jump 1
  [(.var 33), (.var 32), (.var 31), (.var 30), (.var 20), (.var 13), (.var 27), (.imm 1), (.imm
  0), (.imm 0), (.imm 0), (.imm 0), (.imm 0)]))))))))) (.let2 (.add .w64) (.var 25) (.imm 1)
  (.let2 (.lshr .w32) (.var 15) (.imm 1) (.let1 .id (.var 0) (.let1 .id (.var 17) (.let2 (.add
  .w64) (.var 119) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.let2 .xor
  (.var 20) (.imm 1) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 123) (.var 0) (.let1 (.neg .w32)
  (.imm 1) (.let1 (.trunc .w8) (.var 0) (.store 1 (.var 0) (.var 2) (.let2 (.sub .w64) (.var 38)
  (.imm 1) (.group [(.let2 (.mul .w64) (.var 9) (.imm 4) (.let2 (.add .w64) (.var 120) (.var 0)
  (.store 4 (.var 55) (.var 0) (.group [(.let2 (.mul .w64) (.var 12) (.imm 4) (.let2 (.add .w64)
  (.var 117) (.var 0) (.let1 (.trunc .w32) (.var 45) (.store 4 (.var 0) (.var 1) (.let2 (.mul
  .w64) (.var 46) (.imm 4) (.let2 (.add .w64) (.var 122) (.var 0) (.store 4 (.var 34) (.var 0)
  (.let2 (.add .w64) (.var 48) (.imm 1) (.jump 2 [(.var 0), (.var 9), (.var 6), (.var 20), (.var
  36), (.var 29), (.var 43)])))))))))] (.let2 (.cmp .eq .w32) (.var 55) (.imm 0) (.jnz (.var 0)
  (.let2 (.mul .w64) (.var 12) (.imm 4) (.let2 (.add .w64) (.var 121) (.var 0) (.store 4 (.imm
  4294967295) (.var 0) (.let2 (.mul .w64) (.var 14) (.imm 4) (.let2 (.add .w64) (.var 117) (.var
  0) (.let2 (.mul .w64) (.var 16) (.imm 4) (.let2 (.add .w64) (.var 119) (.var 0) (.load 4 (.var
  0) (.let1 (.not .w32) (.imm 1) (.let2 .and (.var 1) (.var 0) (.store 4 (.var 0) (.var 5) (.let2
  (.add .w64) (.var 50) (.imm 1) (.jump 0 [(.var 0)]))))))))))))) (.let2 .or (.imm 2147483648)
  (.var 78) (.group [(.let2 (.mul .w64) (.var 14) (.imm 4) (.let2 (.add .w64) (.var 123) (.var 0)
  (.store 4 (.var 2) (.var 0) (.jump 1 [(.var 45)]))))] (.jnz (.var 99) (.let2 (.lshr .w32) (.var
  79) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  124) (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [(.var 0)])] (.let2 (.cmp .ne .w32) (.var 0)
  (.imm 4294967295) (.jnz (.var 0) (.let2 .and (.var 1) (.imm 2147483648) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.var 3)]) (.jump 0 [(.var 8)])))) (.jump 0 [(.var
  6)]))))))))) (.jump 0 [(.var 0)]))))))))))] (.jnz (.var 98) (.group [(.jump 1 [])] (.let2 .and
  (.var 26) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 111) (.var 11) (.let1 (.neg .w32) (.imm 1) (.let1 (.trunc .w8) (.var 0) (.store 1 (.var 0)
  (.var 2) (.jump 0 []))))) (.let2 (.add .w64) (.var 111) (.var 11) (.let1 (.trunc .w8) (.imm 1)
  (.store 1 (.var 0) (.var 1) (.jump 0 [])))))))) (.jump 0 []))))))))))))))))))))))))))))))))))))
  (.let1 .id (.var 2) (.let2 (.add .w64) (.var 100) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8)
  (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sgt
  .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 15) (.imm 1) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 67) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64)
  (.var 19) (.imm 2) (.let2 (.mul .w64) (.var 19) (.imm 4) (.let2 (.add .w64) (.var 71) (.var 0)
  (.store 4 (.var 16) (.var 0) (.let2 (.add .w64) (.var 21) (.imm 1) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 74) (.var 0) (.store 4 (.var 6) (.var 0) (.let2 (.add .w64)
  (.var 24) (.imm 2) (.jump 0 [(.var 30), (.var 29), (.var 28), (.var 27), (.var 6), (.var 0),
  (.var 24)])))))))))))))) (.let2 (.add .w64) (.var 15) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 67) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 19) (.imm 2)
  (.let2 (.add .w64) (.var 21) (.imm 1) (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 108) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 524288)
  (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.var 31), (.var 30), (.var
  29), (.var 6), (.var 7), (.var 26), (.var 25)]) (.let1 .id (.var 8) (.let2 (.add .w64) (.var 0)
  (.imm 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 115) (.var 0) (.load 4
  (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 119) (.var 0) (.load 4 (.var 0) (.let2 .xor (.var 4) (.var 0) (.let2 .xor (.var 0)
  (.var 76) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 130) (.var 0) (.load 1 (.var 0) (.let1
  (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2
  (.cmp .sgt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 44) (.imm 4) (.let2
  (.add .w64) (.var 96) (.var 0) (.store 4 (.var 9) (.var 0) (.let2 (.add .w64) (.var 46) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 99) (.var 0) (.store 4 (.var 31)
  (.var 0) (.let2 (.add .w64) (.var 49) (.imm 2) (.jump 0 [(.var 55), (.var 54), (.var 53), (.var
  30), (.var 31), (.var 0), (.var 49)]))))))))) (.let1 .id (.var 26) (.let2 (.add .w64) (.var 0)
  (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 133) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 0) (.let1 .id (.var 32) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 139) (.var 0) (.load 4 (.var 0) (.let1
  .id (.var 0) (.group [(.group [(.jnz (.var 0) (.let2 (.add .w64) (.var 42) (.imm 1) (.let1 .id
  (.var 45) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 152) (.var 0) (.let1 (.trunc .w32) (.var 7) (.store 4 (.var 0) (.var 1) (.group
  [(.jump 3 [(.var 80), (.var 79), (.var 78), (.var 12), (.var 56), (.var 6), (.var 5)])] (.let2
  (.cmp .eq .w32) (.var 7) (.var 108) (.jnz (.var 0) (.let2 (.mul .w64) (.var 41) (.imm 4) (.let2
  (.add .w64) (.var 156) (.var 0) (.store 4 (.var 34) (.var 0) (.let2 (.add .w64) (.var 43) (.imm
  1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 159) (.var 0) (.store 4 (.var
  13) (.var 0) (.let2 (.add .w64) (.var 46) (.var 14) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 162) (.var 0) (.store 4 (.var 117) (.var 0) (.let2 (.mul .w64) (.var 77) (.imm
  4) (.let2 (.add .w64) (.var 129) (.var 0) (.store 4 (.var 42) (.var 0) (.let2 (.add .w64) (.var
  79) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 132) (.var 0) (.store
  4 (.var 64) (.var 0) (.let2 (.add .w64) (.var 82) (.imm 2) (.jump 0 [(.var 0), (.var 82), (.imm
  0), (.imm 0), (.imm 0), (.imm 0), (.imm 0)])))))))))))))))))))) (.let2 (.cmp .ult .w64) (.var
  68) (.var 138) (.jnz (.var 0) (.let2 (.mul .w64) (.var 42) (.imm 4) (.let2 (.add .w64) (.var
  157) (.var 0) (.store 4 (.var 35) (.var 0) (.let2 (.add .w64) (.var 44) (.imm 1) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 160) (.var 0) (.store 4 (.var 14) (.var 0)
  (.let2 (.add .w64) (.var 47) (.var 15) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 163) (.var 0) (.store 4 (.var 118) (.var 0) (.let2 (.mul .w64) (.var 77) (.imm 4) (.let2
  (.add .w64) (.var 151) (.var 0) (.store 4 (.var 19) (.var 0) (.let2 (.add .w64) (.var 79) (.imm
  1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 154) (.var 0) (.store 4 (.var
  46) (.var 0) (.let2 (.add .w64) (.var 82) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 157) (.var 0) (.store 4 (.var 68) (.var 0) (.let2 (.add .w64) (.var 85) (.imm
  3) (.jump 0 [(.var 87), (.var 0), (.imm 0), (.imm 0), (.imm 0), (.imm 0), (.imm
  0)])))))))))))))))))))))))) (.jump 4 [(.var 75), (.var 74), (.var 73), (.var 7), (.var 51),
  (.var 70), (.var 69), (.var 77), (.imm 1), (.var 9), (.var 33), (.var 52), (.var
  10)]))))))))))))) (.let2 (.mul .w64) (.var 62) (.imm 4) (.let2 (.add .w64) (.var 114) (.var 0)
  (.store 4 (.var 59) (.var 0) (.let2 (.add .w64) (.var 64) (.imm 1) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 117) (.var 0) (.store 4 (.var 49) (.var 0) (.let2 (.add .w64)
  (.var 67) (.imm 2) (.let1 .id (.var 50) (.let2 (.cmp .eq .w64) (.var 0) (.var 171) (.jnz (.var
  0) (.jump 2 [(.var 75), (.var 74), (.var 73), (.var 50), (.var 51), (.var 2), (.var 69)]) (.let1
  (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 31) (.let1 (.sext .w8 .w32) (.var 1) (.let2
  (.cmp .slt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 177) (.imm 528)
  (.store 8 (.imm 2) (.var 0) (.let1 .id (.var 57) (.let2 (.add .w64) (.var 179) (.imm 176)
  (.store 8 (.var 1) (.var 0) (.jump 3 [(.var 82), (.var 81), (.var 80), (.var 57), (.var 58),
  (.var 9), (.var 76), (.imm 1), (.imm 0), (.imm 0), (.imm 0), (.imm 0), (.imm 0)])))))) (.let2
  (.add .w64) (.var 54) (.imm 1) (.group [(.let2 (.lshr .w32) (.var 39) (.imm 1) (.let1 .id (.var
  0) (.let1 .id (.var 41) (.let2 (.add .w64) (.var 171) (.var 0) (.let1 (.trunc .w8) (.imm 1)
  (.store 1 (.var 0) (.var 1) (.let2 .xor (.var 44) (.imm 1) (.let1 .id (.var 0) (.let2 (.add
  .w64) (.var 175) (.var 0) (.let1 (.neg .w32) (.imm 1) (.let1 (.trunc .w8) (.var 0) (.store 1
  (.var 0) (.var 2) (.let2 (.sub .w64) (.var 90) (.imm 1) (.group [(.let2 (.mul .w64) (.var 9)
  (.imm 4) (.let2 (.add .w64) (.var 172) (.var 0) (.store 4 (.var 13) (.var 0) (.group [(.let2
  (.mul .w64) (.var 12) (.imm 4) (.let2 (.add .w64) (.var 169) (.var 0) (.let1 (.trunc .w32) (.var
  97) (.store 4 (.var 0) (.var 1) (.let2 (.mul .w64) (.var 98) (.imm 4) (.let2 (.add .w64) (.var
  174) (.var 0) (.store 4 (.var 58) (.var 0) (.let2 (.add .w64) (.var 100) (.imm 1) (.jump 5
  [(.var 0), (.var 9), (.var 6), (.var 21), (.var 77), (.var 28), (.var 95)])))))))))] (.let2
  (.cmp .eq .w32) (.var 13) (.imm 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 12) (.imm 4) (.let2
  (.add .w64) (.var 173) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.mul .w64) (.var
  14) (.imm 4) (.let2 (.add .w64) (.var 169) (.var 0) (.let2 (.mul .w64) (.var 16) (.imm 4) (.let2
  (.add .w64) (.var 171) (.var 0) (.load 4 (.var 0) (.let1 (.not .w32) (.imm 1) (.let2 .and (.var
  1) (.var 0) (.store 4 (.var 0) (.var 5) (.let2 (.add .w64) (.var 102) (.imm 1) (.jump 0 [(.var
  0)]))))))))))))) (.let2 (.mul .w64) (.var 12) (.imm 4) (.let2 (.add .w64) (.var 173) (.var 0)
  (.store 4 (.var 74) (.var 0) (.jump 0 [(.var 95)]))))))))))] (.jnz (.var 150) (.group [(.jump 1
  [])] (.let2 .and (.var 50) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 163) (.var 11) (.let1 (.neg .w32) (.imm 1) (.let1 (.trunc .w8) (.var 0)
  (.store 1 (.var 0) (.var 2) (.jump 0 []))))) (.let2 (.add .w64) (.var 163) (.var 11) (.let1
  (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.jump 0 [])))))))) (.jump 0
  []))))))))))))))))] (.let2 (.cmp .ult .w32) (.var 93) (.var 141) (.jnz (.var 0) (.group [(.let2
  (.cmp .ult .w64) (.var 0) (.var 28) (.jnz (.var 0) (.let2 (.add .w64) (.var 51) (.var 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 167) (.var 0) (.load 4 (.var 0) (.group
  [(.let2 (.add .w64) (.var 6) (.imm 1) (.jump 1 [(.var 1), (.var 0)]))] (.let2 (.cmp .ne .w32)
  (.var 0) (.var 46) (.jnz (.var 0) (.let2 (.lshr .w32) (.var 1) (.imm 1) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 171) (.var 0) (.load 4 (.var 0)
  (.group [(.jump 1 [(.var 0)])] (.let2 (.cmp .ugt .w32) (.var 0) (.var 12) (.jnz (.var 0) (.jump
  0 [(.var 1)]) (.jump 0 [(.var 13)]))))))))) (.jump 0 [(.var 7)])))))))) (.jump 1 [(.var 2)])))]
  (.jump 0 [(.imm 0), (.imm 0)])) (.jump 0 [(.var 94)]))))))))))))))))))))))] (.jnz (.var 0)
  (.jump 0 [(.var 2), (.var 1), (.var 0)]) (.group [(.jump 1 [(.var 2), (.var 1), (.var 0)])]
  (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 4) (.jnz (.var 0) (.let2 (.add .w64) (.var 33)
  (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 149) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 158) (.var 0) (.load 1 (.var 0) (.let1
  (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2
  (.cmp .sge .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 1 [(.var 12), (.var 7), (.imm 1)])
  (.let2 (.add .w64) (.var 12) (.imm 1) (.jump 0 [(.var 0)])))))))))))))) (.jump 1 [(.var 1),
  (.var 3), (.var 2)])))] (.jump 0 [(.imm 2)])))))] (.group [(.let2 (.cmp .ult .w64) (.var 0)
  (.var 7) (.jnz (.var 0) (.let2 (.add .w64) (.var 30) (.var 1) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 146) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add
  .w64) (.var 155) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32)
  (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sge .w32) (.var 1) (.var 0) (.jnz (.var
  0) (.jump 1 [(.var 12), (.var 7), (.imm 1)]) (.let2 (.add .w64) (.var 12) (.imm 1) (.jump 0
  [(.var 0)])))))))))))))) (.jump 1 [(.var 1), (.imm 0), (.imm 0)])))] (.jump 0 [(.var
  0)]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.jump 1 [(.var 7), (.var 6),
  (.var 5), (.var 4), (.var 3), (.var 2), (.var 1), (.var 9), (.imm 0), (.imm 0), (.imm 0), (.imm
  0), (.imm 0)])))] (.jump 0 [(.var 10), (.var 9), (.var 8), (.var 7), (.var 5), (.var 4), (.var
  2)]))) (.jump 1 [(.var 10), (.var 9), (.var 8), (.var 7), (.var 6), (.var 5), (.var 4), (.var
  3), (.var 2), (.var 1), (.var 0)]))] (.jump 0 [(.var 35), (.var 32), (.var 31), (.var 6), (.var
  16), (.var 16), (.var 16), (.var 0), (.imm 0), (.imm 0), (.imm
  1)])))))))))))))))))))))))))))))))))) (.let2 (.add .w64) (.var 57) (.imm 168) (.store 8 (.var 5)
  (.var 0) (.let2 (.add .w64) (.var 58) (.imm 152) (.store 8 (.var 9) (.var 0) (.let2 (.add .w64)
  (.var 59) (.imm 144) (.store 8 (.var 9) (.var 0) (.let2 (.add .w64) (.var 60) (.imm 792) (.store
  8 (.var 7) (.var 0) (.let2 (.add .w64) (.var 61) (.imm 512) (.store 8 (.var 7) (.var 0) (.group
  [(.ret [(.imm 0)])] (.let2 (.add .w64) (.var 62) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .ne
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 74 [(.var 65), (.var 9)] (.jump 0 [])) (.let2
  (.add .w64) (.var 65) (.imm 600) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.var 11) (.let2
  (.add .w64) (.var 68) (.imm 600) (.store 8 (.var 1) (.var 0) (.jump 0 [])))))))))))))))))))))))]
  (.jump 0 [(.var 46), (.var 44), (.var 34), (.var 4), (.var 2), (.var 0), (.imm
  0)]))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem ok_117 : UTblOkAt kissatModule kissatSigs 0 117 (.leaf uf_117) :=
  utbl_leaf_of_src (localIdx := 3) mem_of_PropSearch rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_search_propagate` (id 119, `Src.PropSearch[5]`). -/
@[expose] def uf_119 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 152) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 144)
  (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let2 (.add .w64) (.var 5) (.imm 760) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.ret [(.imm 2)]) (.let2 (.add .w64) (.var 8) (.imm 520) (.load 8 (.var 0)
  (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 117 [(.var 11), (.imm
  4294967295)] (.ret [(.var 0)])) (.let2 (.add .w64) (.var 11) (.imm 64) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 13) (.imm 104) (.load 8 (.var 0) (.let2 (.add .w64) (.var 15) (.imm 120)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 17) (.imm 112) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 19) (.imm 80) (.load 8 (.var 0) (.let2 (.add .w64) (.var 21) (.imm 88) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 23) (.imm 96) (.load 8 (.var 0) (.let2 (.add .w64) (.var 25) (.imm 360)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 27) (.imm 800) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 29) (.imm 224) (.load 8 (.var 0) (.let2 (.add .w64) (.var 31) (.imm 128) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 33) (.imm 448) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 3)
  (.let2 (.add .w64) (.var 36) (.imm 160) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0) (.call
  13 [(.var 39)] (.let2 .and (.var 0) (.imm 2) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.let2
  (.add .w64) (.var 42) (.imm 168) (.load 8 (.var 0) (.let2 (.add .w64) (.var 44) (.imm 792)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 46) (.imm 512) (.load 8 (.var 0) (.group [(.let2
  (.cmp .ult .w64) (.var 6) (.var 5) (.jnz (.var 0) (.let2 (.cmp .eq .w64) (.var 4) (.imm 0) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 57) (.imm 168) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64)
  (.var 58) (.imm 152) (.store 8 (.var 10) (.var 0) (.let2 (.add .w64) (.var 59) (.imm 144)
  (.store 8 (.var 10) (.var 0) (.let2 (.add .w64) (.var 60) (.imm 792) (.store 8 (.var 8) (.var 0)
  (.let2 (.add .w64) (.var 61) (.imm 512) (.store 8 (.var 8) (.var 0) (.let2 (.add .w64) (.var 62)
  (.imm 600) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.var 9) (.let2 (.add .w64) (.var 65)
  (.imm 600) (.store 8 (.var 1) (.var 0) (.ret [(.imm 2)])))))))))))))))) (.let2 (.sub .w64) (.var
  5) (.imm 1) (.let2 (.mul .w64) (.var 9) (.imm 4) (.let2 (.add .w64) (.var 34) (.var 0) (.load 4
  (.var 0) (.let2 .xor (.var 0) (.imm 1) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 51) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 4) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 56) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 20) (.imm 1) (.let2 (.add .w64) (.var 27) (.imm 1) (.jump 0 [(.var 0), (.var 27), (.var
  26), (.var 19), (.var 24), (.var 23), (.var 1)]))) (.let2 (.add .w64) (.var 20) (.imm 1) (.let2
  (.add .w64) (.var 2) (.imm 31) (.let2 (.lshr .w64) (.var 0) (.imm 5) (.let2 (.add .w64) (.var 2)
  (.var 0) (.let2 (.lshr .w32) (.var 17) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 61) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 15)
  (.var 10) (.group [(.group [(.let2 (.cmp .ult .w64) (.var 1) (.var 5) (.jnz (.var 0) (.let2
  (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 49) (.var 0) (.let2 (.mul .w64) (.var 4)
  (.imm 4) (.let2 (.add .w64) (.var 51) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 3)
  (.let2 (.add .w64) (.var 6) (.imm 1) (.let2 (.add .w64) (.var 8) (.imm 1) (.jump 0 [(.var 0),
  (.var 1)]))))))))) (.let2 (.add .w64) (.var 34) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 86) (.var 0) (.let2 (.sub .w64) (.var 4) (.var 12) (.let1 (.trunc .w32)
  (.var 0) (.store 4 (.var 0) (.var 2) (.group [(.group [(.let2 (.cmp .ne .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.group [(.let2 (.add .w64) (.var 107) (.imm 168) (.store 8 (.var 50) (.var 0)
  (.let2 (.add .w64) (.var 59) (.imm 1) (.let2 (.add .w64) (.var 109) (.imm 152) (.store 8 (.var
  1) (.var 0) (.let2 (.add .w64) (.var 110) (.imm 144) (.store 8 (.var 25) (.var 0) (.let2 (.add
  .w64) (.var 111) (.imm 792) (.store 8 (.var 25) (.var 0) (.let2 (.add .w64) (.var 112) (.imm
  512) (.store 8 (.var 25) (.var 0) (.let2 (.add .w64) (.var 113) (.imm 600) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 0) (.var 26) (.let2 (.add .w64) (.var 116) (.imm 600) (.store 8 (.var
  1) (.var 0) (.ret [(.var 11)])))))))))))))))))] (.let2 (.cmp .eq .w64) (.var 1) (.imm 2) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 108) (.imm 760) (.store 8 (.imm 1) (.var 0) (.jump 0 [])))
  (.jump 0 [])))) (.let2 (.add .w64) (.var 58) (.imm 1) (.jump 4 [(.var 0), (.var 22), (.var 3),
  (.var 50), (.var 21), (.var 20), (.var 19)]))))] (.let2 (.cmp .ugt .w64) (.var 10) (.imm 0)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 105) (.imm 40) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 107) (.imm 56) (.load 8 (.var 0) (.let2 (.add .w64) (.var 109) (.imm 464) (.load 8 (.var
  0) (.group [(.group [(.jump 2 [(.var 4), (.var 3)])] (.let2 (.cmp .uge .w64) (.var 0) (.var 22)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 117) (.imm 56) (.store 8 (.var 4) (.var 0) (.let2 (.add
  .w64) (.var 118) (.imm 464) (.store 8 (.var 4) (.var 0) (.jump 0 []))))) (.jump 0 []))))]
  (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 20) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1)
  (.imm 4) (.let2 (.add .w64) (.var 83) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 4)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 87) (.var 0) (.load 4
  (.var 0) (.let2 (.add .w64) (.var 8) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 91) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 8) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 115) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 4) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 120) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.group [(.let2 (.add .w64) (.var 28) (.imm 3) (.jump 1 [(.var 2), (.var 1),
  (.var 0)]))] (.group [(.group [(.jump 2 [(.var 3), (.var 2), (.var 1), (.var 0)])] (.group
  [(.group [(.let2 (.add .w64) (.var 138) (.imm 56) (.store 8 (.var 27) (.var 0) (.let2 (.add
  .w64) (.var 139) (.imm 464) (.store 8 (.var 27) (.var 0) (.group [(.let2 (.add .w64) (.var 141)
  (.imm 56) (.load 8 (.var 0) (.let2 (.add .w64) (.var 143) (.imm 464) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 145) (.imm 120) (.load 8 (.var 0) (.jump 7 [(.var 0), (.var 6), (.var 4),
  (.var 2), (.var 33)])))))))] (.call 115 [(.var 140), (.var 26), (.var 46)] (.jnz (.var 0) (.jump
  0 [(.var 46)]) (.jump 0 [(.imm 2)]))))))))] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var
  0) (.let2 (.cmp .ugt .w64) (.var 27) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 28) (.imm
  2) (.let2 (.cmp .ule .w64) (.var 0) (.var 34) (.jnz (.var 0) (.let2 (.mul .w64) (.var 13) (.imm
  4) (.let2 (.add .w64) (.var 128) (.var 0) (.let1 (.trunc .w32) (.var 32) (.store 4 (.var 0)
  (.var 1) (.let2 (.add .w64) (.var 16) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 132) (.var 0) (.store 4 (.imm 2) (.var 0) (.let2 (.mul .w64) (.var 36) (.imm 4)
  (.let2 (.add .w64) (.var 98) (.var 0) (.store 4 (.var 28) (.var 0) (.let2 (.add .w64) (.var 38)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 101) (.var 0) (.store 4
  (.var 27) (.var 0) (.let2 (.add .w64) (.var 41) (.imm 2) (.jump 2 [(.var 103), (.var 59), (.var
  0), (.var 41)]))))))))))))))))) (.jump 0 [])))) (.jump 0 []))) (.jump 0 []))))] (.let2 (.cmp
  .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 6) (.var 1) (.let2 (.cmp
  .eq .w64) (.var 0) (.var 28) (.jnz (.var 0) (.let2 (.add .w64) (.var 29) (.imm 2) (.let2 (.cmp
  .ule .w64) (.var 0) (.var 35) (.jnz (.var 0) (.let2 (.mul .w64) (.var 31) (.imm 4) (.let2 (.add
  .w64) (.var 93) (.var 0) (.store 4 (.var 23) (.var 0) (.let2 (.add .w64) (.var 33) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 96) (.var 0) (.store 4 (.var 22)
  (.var 0) (.let2 (.add .w64) (.var 19) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 135) (.var 0) (.let2 (.add .w64) (.var 13) (.imm 2) (.let1 (.trunc .w32) (.var 0)
  (.store 4 (.var 0) (.var 2) (.let2 (.add .w64) (.var 41) (.imm 2) (.jump 1 [(.var 103), (.var
  59), (.var 0), (.var 41)]))))))))))))))) (.jump 0 [])))) (.jump 0 [])))) (.jump 0 [])))))]
  (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 6) (.var 1)
  (.let2 (.add .w64) (.var 0) (.imm 2) (.let2 (.cmp .ule .w64) (.var 0) (.var 29) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 9) (.var 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 93) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 14) (.var 9) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 99) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq
  .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let2 (.add .w64) (.var 20) (.var 15) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 104) (.var 0) (.store 4 (.var 34) (.var
  0) (.let2 (.add .w64) (.var 23) (.var 18) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 108) (.var 0) (.store 4 (.var 34) (.var 0)
  (.let2 (.add .w64) (.var 31) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 147) (.var 0) (.let2 (.add .w64) (.var 25) (.imm 2) (.let1 (.trunc .w32) (.var 0) (.store
  4 (.var 0) (.var 2) (.group [(.jump 2 [(.var 115), (.var 71), (.var 54), (.var 0)])] (.let2
  (.cmp .uge .w64) (.var 52) (.imm 2) (.jnz (.var 0) (.let2 (.sub .w64) (.var 53) (.imm 2) (.jump
  0 [(.var 0)])) (.jump 0 [(.var 53)]))))))))))))))))))) (.jump 0 [])))))))) (.jump 0 [])))))))
  (.jump 0 []))))) (.jump 0 [])))))))))))))))))))))))))))) (.jump 1 [(.var 64), (.var 20), (.var
  3), (.var 2), (.var 1)])))] (.jump 0 [(.var 2), (.var 0), (.imm 0)]))))))))) (.jump 0 [(.var
  54), (.var 10)]))))] (.let2 (.cmp .ult .w64) (.var 6) (.var 11) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 105) (.imm 464) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 14) (.var 9) (.let2 (.add
  .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 109) (.imm 464) (.store 8 (.var 1) (.var 0)
  (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 18) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1)
  (.imm 4) (.let2 (.add .w64) (.var 62) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add
  .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0)]))))) (.jump 1 [])))] (.jump 0 [(.var 12)]))))))))
  (.jump 0 []))))))))))))] (.jump 0 [(.var 5), (.var 4)]))] (.group [(.jnz (.var 0) (.group
  [(.group [(.jump 2 [(.var 18), (.var 17), (.var 16), (.var 15), (.var 5), (.var 4), (.var 3),
  (.var 2), (.var 1), (.var 0), (.var 10)])] (.jnz (.var 4) (.group [(.group [(.let2 (.mul .w64)
  (.var 47) (.imm 4) (.let2 (.add .w64) (.var 98) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0)
  (.group [(.jnz (.var 8) (.let1 .id (.var 12) (.let2 (.add .w64) (.var 0) (.imm 3) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 104) (.var 0) (.store 4 (.var 17) (.var 0)
  (.let2 (.add .w64) (.var 2) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 107) (.var 0) (.store 4 (.var 21) (.var 0) (.let2 (.add .w64) (.var 5) (.var 18) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 110) (.var 0) (.store 4 (.var 68) (.var
  0) (.jump 3 [(.var 13), (.var 12), (.var 11), (.var 10), (.var 20), (.var 26)]))))))))))))))
  (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 70) (.var 0) (.store 4 (.var 15)
  (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 73) (.var 0) (.store 4 (.var 17) (.var 0) (.let2 (.add .w64) (.var 6) (.imm 2)
  (.jump 6 [(.var 29), (.var 28), (.var 27), (.var 26), (.var 9), (.var 8), (.var 0), (.var 6),
  (.var 16), (.imm 2), (.var 21)]))))))))))] (.let2 (.cmp .ne .w64) (.var 0) (.var 26) (.jnz (.var
  0) (.let2 (.sub .w64) (.var 15) (.var 27) (.let2 (.add .w64) (.var 2) (.var 0) (.let2 (.sub
  .w64) (.var 18) (.var 29) (.let2 (.add .w64) (.var 4) (.var 0) (.let2 (.sub .w64) (.var 28)
  (.var 31) (.let2 (.add .w64) (.var 6) (.var 0) (.jump 0 [(.var 7), (.var 2), (.var 4), (.var
  0)]))))))) (.jump 0 [(.var 27), (.var 16), (.var 15), (.var 24)]))))))))] (.jnz (.var 0) (.call
  114 [(.var 111), (.var 5), (.var 4), (.var 3)] (.jump 0 [(.var 0)])) (.jump 0 [(.imm 0)])))]
  (.let2 (.cmp .ugt .w64) (.var 6) (.imm 0) (.jnz (.var 0) (.call 116 [(.var 110), (.var 7)]
  (.jump 0 [(.imm 0), (.var 0)])) (.jump 0 [(.var 7), (.imm 1)])))) (.jump 0 [(.var 19), (.var 8),
  (.var 7), (.var 16), (.var 6), (.var 5)])))] (.group [(.let2 (.cmp .ult .w64) (.var 2) (.var 10)
  (.jnz (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 54) (.var 0) (.load
  4 (.var 0) (.let2 .and (.var 0) (.imm 2147483648) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 8) (.imm 1) (.let2 .and (.var 3) (.imm 2147483647) (.let1 .id
  (.var 0) (.let2 (.add .w64) (.var 99) (.var 0) (.load 1 (.var 0) (.let2 (.mul .w64) (.var 12)
  (.imm 4) (.let2 (.add .w64) (.var 64) (.var 0) (.store 4 (.var 9) (.var 0) (.let2 (.add .w64)
  (.var 14) (.imm 1) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 4) (.let1 (.sext
  .w8 .w32) (.var 1) (.let2 (.cmp .sgt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 [(.var 24),
  (.var 23), (.var 22), (.var 21), (.var 11), (.var 4), (.var 18)]) (.let1 (.trunc .w8) (.imm 0)
  (.let1 (.sext .w8 .w32) (.var 8) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .slt .w32) (.var
  1) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 125) (.imm 528) (.store 8 (.imm 1) (.var 0)
  (.let1 .id (.var 64) (.let2 (.add .w64) (.var 127) (.imm 536) (.store 8 (.var 1) (.var 0) (.let1
  .id (.var 17) (.let2 (.add .w64) (.var 129) (.imm 544) (.store 8 (.var 1) (.var 0) (.jump 1
  [(.var 33), (.var 32), (.var 31), (.var 30), (.var 20), (.var 13), (.var 27), (.imm 1), (.imm
  0), (.imm 0), (.imm 0), (.imm 0), (.imm 0)]))))))))) (.let2 (.add .w64) (.var 25) (.imm 1)
  (.let2 (.lshr .w32) (.var 15) (.imm 1) (.let1 .id (.var 0) (.let1 .id (.var 17) (.let2 (.add
  .w64) (.var 116) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.let2 .xor
  (.var 20) (.imm 1) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 120) (.var 0) (.let1 (.neg .w32)
  (.imm 1) (.let1 (.trunc .w8) (.var 0) (.store 1 (.var 0) (.var 2) (.let2 (.sub .w64) (.var 38)
  (.imm 1) (.group [(.let2 (.mul .w64) (.var 9) (.imm 4) (.let2 (.add .w64) (.var 117) (.var 0)
  (.store 4 (.var 55) (.var 0) (.group [(.let2 (.mul .w64) (.var 12) (.imm 4) (.let2 (.add .w64)
  (.var 114) (.var 0) (.let1 (.trunc .w32) (.var 45) (.store 4 (.var 0) (.var 1) (.let2 (.mul
  .w64) (.var 46) (.imm 4) (.let2 (.add .w64) (.var 119) (.var 0) (.store 4 (.var 34) (.var 0)
  (.let2 (.add .w64) (.var 48) (.imm 1) (.jump 2 [(.var 0), (.var 9), (.var 6), (.var 20), (.var
  36), (.var 29), (.var 43)])))))))))] (.let2 (.cmp .eq .w32) (.var 55) (.imm 0) (.jnz (.var 0)
  (.let2 (.mul .w64) (.var 12) (.imm 4) (.let2 (.add .w64) (.var 118) (.var 0) (.store 4 (.imm
  4294967295) (.var 0) (.let2 (.mul .w64) (.var 14) (.imm 4) (.let2 (.add .w64) (.var 114) (.var
  0) (.let2 (.mul .w64) (.var 16) (.imm 4) (.let2 (.add .w64) (.var 116) (.var 0) (.load 4 (.var
  0) (.let1 (.not .w32) (.imm 1) (.let2 .and (.var 1) (.var 0) (.store 4 (.var 0) (.var 5) (.let2
  (.add .w64) (.var 50) (.imm 1) (.jump 0 [(.var 0)]))))))))))))) (.let2 .or (.imm 2147483648)
  (.var 78) (.group [(.let2 (.mul .w64) (.var 14) (.imm 4) (.let2 (.add .w64) (.var 120) (.var 0)
  (.store 4 (.var 2) (.var 0) (.jump 1 [(.var 45)]))))] (.jnz (.var 99) (.let2 (.lshr .w32) (.var
  79) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  121) (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [(.var 0)])] (.let2 (.cmp .ne .w32) (.var 0)
  (.imm 4294967295) (.jnz (.var 0) (.let2 .and (.var 1) (.imm 2147483648) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.var 3)]) (.jump 0 [(.var 8)])))) (.jump 0 [(.var
  6)]))))))))) (.jump 0 [(.var 0)]))))))))))] (.let2 .and (.var 26) (.imm 1) (.let2 (.cmp .ne
  .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 108) (.var 11) (.let1 (.neg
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
  (.let2 .and (.var 0) (.imm 524288) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0)
  (.jump 0 [(.var 31), (.var 30), (.var 29), (.var 6), (.var 7), (.var 26), (.var 25)]) (.let1 .id
  (.var 8) (.let2 (.add .w64) (.var 0) (.imm 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 112) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 116) (.var 0) (.load 4 (.var 0) (.let2 .xor
  (.var 4) (.var 0) (.let2 .xor (.var 0) (.var 76) (.let1 .id (.var 0) (.let2 (.add .w64) (.var
  127) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1)
  (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sgt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2
  (.mul .w64) (.var 44) (.imm 4) (.let2 (.add .w64) (.var 96) (.var 0) (.store 4 (.var 9) (.var 0)
  (.let2 (.add .w64) (.var 46) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 99) (.var 0) (.store 4 (.var 31) (.var 0) (.let2 (.add .w64) (.var 49) (.imm 2) (.jump 0
  [(.var 55), (.var 54), (.var 53), (.var 30), (.var 31), (.var 0), (.var 49)]))))))))) (.let1 .id
  (.var 26) (.let2 (.add .w64) (.var 0) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 130) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 .id (.var 32) (.let2
  (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 136)
  (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.group [(.group [(.jnz (.var 0) (.let2 (.add
  .w64) (.var 42) (.imm 1) (.let1 .id (.var 45) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 149) (.var 0) (.let1 (.trunc .w32) (.var 7)
  (.store 4 (.var 0) (.var 1) (.let2 (.cmp .ult .w64) (.var 67) (.var 134) (.jnz (.var 0) (.let2
  (.mul .w64) (.var 41) (.imm 4) (.let2 (.add .w64) (.var 153) (.var 0) (.store 4 (.var 34) (.var
  0) (.let2 (.add .w64) (.var 43) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 156) (.var 0) (.store 4 (.var 13) (.var 0) (.let2 (.add .w64) (.var 46) (.var 14) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 159) (.var 0) (.store 4 (.var 117) (.var
  0) (.let2 (.mul .w64) (.var 76) (.imm 4) (.let2 (.add .w64) (.var 147) (.var 0) (.store 4 (.var
  18) (.var 0) (.let2 (.add .w64) (.var 78) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 150) (.var 0) (.store 4 (.var 45) (.var 0) (.let2 (.add .w64) (.var 81) (.imm
  2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 153) (.var 0) (.store 4 (.var
  67) (.var 0) (.let2 (.add .w64) (.var 84) (.imm 3) (.jump 2 [(.var 91), (.var 90), (.var 89),
  (.var 23), (.var 67), (.var 86), (.var 0)])))))))))))))))))))))))) (.jump 3 [(.var 74), (.var
  73), (.var 72), (.var 6), (.var 50), (.var 69), (.var 68), (.var 76), (.imm 1), (.var 8), (.var
  32), (.var 51), (.var 9)])))))))))) (.let2 (.mul .w64) (.var 62) (.imm 4) (.let2 (.add .w64)
  (.var 114) (.var 0) (.store 4 (.var 59) (.var 0) (.let2 (.add .w64) (.var 64) (.imm 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 117) (.var 0) (.store 4 (.var 49) (.var
  0) (.let2 (.add .w64) (.var 67) (.imm 2) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32)
  (.var 29) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .slt .w32) (.var 1) (.var 0) (.jnz (.var
  0) (.let2 (.add .w64) (.var 174) (.imm 528) (.store 8 (.imm 2) (.var 0) (.let1 .id (.var 55)
  (.let2 (.add .w64) (.var 176) (.imm 176) (.store 8 (.var 1) (.var 0) (.jump 3 [(.var 80), (.var
  79), (.var 78), (.var 55), (.var 56), (.var 7), (.var 74), (.imm 1), (.imm 0), (.imm 0), (.imm
  0), (.imm 0), (.imm 0)])))))) (.let2 (.add .w64) (.var 52) (.imm 1) (.group [(.let2 (.lshr .w32)
  (.var 37) (.imm 1) (.let1 .id (.var 0) (.let1 .id (.var 39) (.let2 (.add .w64) (.var 166) (.var
  0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.let2 .xor (.var 42) (.imm 1)
  (.let1 .id (.var 0) (.let2 (.add .w64) (.var 170) (.var 0) (.let1 (.neg .w32) (.imm 1) (.let1
  (.trunc .w8) (.var 0) (.store 1 (.var 0) (.var 2) (.let2 (.sub .w64) (.var 88) (.imm 1) (.group
  [(.let2 (.mul .w64) (.var 9) (.imm 4) (.let2 (.add .w64) (.var 167) (.var 0) (.store 4 (.var 13)
  (.var 0) (.group [(.let2 (.mul .w64) (.var 12) (.imm 4) (.let2 (.add .w64) (.var 164) (.var 0)
  (.let1 (.trunc .w32) (.var 95) (.store 4 (.var 0) (.var 1) (.let2 (.mul .w64) (.var 96) (.imm 4)
  (.let2 (.add .w64) (.var 169) (.var 0) (.store 4 (.var 56) (.var 0) (.let2 (.add .w64) (.var 98)
  (.imm 1) (.jump 5 [(.var 0), (.var 9), (.var 6), (.var 21), (.var 75), (.var 26), (.var
  93)])))))))))] (.let2 (.cmp .eq .w32) (.var 13) (.imm 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var
  12) (.imm 4) (.let2 (.add .w64) (.var 168) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2
  (.mul .w64) (.var 14) (.imm 4) (.let2 (.add .w64) (.var 164) (.var 0) (.let2 (.mul .w64) (.var
  16) (.imm 4) (.let2 (.add .w64) (.var 166) (.var 0) (.load 4 (.var 0) (.let1 (.not .w32) (.imm
  1) (.let2 .and (.var 1) (.var 0) (.store 4 (.var 0) (.var 5) (.let2 (.add .w64) (.var 100) (.imm
  1) (.jump 0 [(.var 0)]))))))))))))) (.let2 (.mul .w64) (.var 12) (.imm 4) (.let2 (.add .w64)
  (.var 168) (.var 0) (.store 4 (.var 72) (.var 0) (.jump 0 [(.var 93)]))))))))))] (.let2 .and
  (.var 48) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 158) (.var 11) (.let1 (.neg .w32) (.imm 1) (.let1 (.trunc .w8) (.var 0) (.store 1 (.var 0)
  (.var 2) (.jump 0 []))))) (.let2 (.add .w64) (.var 158) (.var 11) (.let1 (.trunc .w8) (.imm 1)
  (.store 1 (.var 0) (.var 1) (.jump 0 [])))))))))))))))))))))] (.let2 (.cmp .ult .w32) (.var 91)
  (.var 136) (.jnz (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 26) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 49) (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 162) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.add .w64) (.var 6) (.imm 1) (.jump 1
  [(.var 1), (.var 0)]))] (.let2 (.cmp .ne .w32) (.var 0) (.var 44) (.jnz (.var 0) (.let2 (.lshr
  .w32) (.var 1) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 166) (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [(.var 0)])] (.let2 (.cmp .ugt
  .w32) (.var 0) (.var 12) (.jnz (.var 0) (.jump 0 [(.var 1)]) (.jump 0 [(.var 13)])))))))))
  (.jump 0 [(.var 7)])))))))) (.jump 1 [(.var 2)])))] (.jump 0 [(.imm 0), (.imm 0)])) (.jump 0
  [(.var 92)])))))))))))))))))))] (.jnz (.var 0) (.jump 0 [(.var 2), (.var 1), (.var 0)]) (.group
  [(.jump 1 [(.var 2), (.var 1), (.var 0)])] (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 4)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 33) (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 146) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var
  155) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1)
  (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sge .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump
  1 [(.var 12), (.var 7), (.imm 1)]) (.let2 (.add .w64) (.var 12) (.imm 1) (.jump 0 [(.var
  0)])))))))))))))) (.jump 1 [(.var 1), (.var 3), (.var 2)])))] (.jump 0 [(.imm 2)])))))] (.group
  [(.let2 (.cmp .ult .w64) (.var 0) (.var 7) (.jnz (.var 0) (.let2 (.add .w64) (.var 30) (.var 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 143) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let2 (.add .w64) (.var 152) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8)
  (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sge
  .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 1 [(.var 12), (.var 7), (.imm 1)]) (.let2 (.add
  .w64) (.var 12) (.imm 1) (.jump 0 [(.var 0)])))))))))))))) (.jump 1 [(.var 1), (.imm 0), (.imm
  0)])))] (.jump 0 [(.var 0)]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.jump
  1 [(.var 7), (.var 6), (.var 5), (.var 4), (.var 3), (.var 2), (.var 1), (.var 9), (.imm 0),
  (.imm 0), (.imm 0), (.imm 0), (.imm 0)])))] (.jump 0 [(.var 10), (.var 9), (.var 8), (.var 7),
  (.var 5), (.var 4), (.var 2)]))) (.jump 1 [(.var 10), (.var 9), (.var 8), (.var 7), (.var 6),
  (.var 5), (.var 4), (.var 3), (.var 2), (.var 1), (.var 0)]))] (.jump 0 [(.var 35), (.var 32),
  (.var 31), (.var 6), (.var 16), (.var 16), (.var 16), (.var 0), (.imm 0), (.imm 0), (.imm
  1)])))))))))))))))))))))))))))))))))) (.let2 (.add .w64) (.var 56) (.imm 168) (.store 8 (.var 5)
  (.var 0) (.let2 (.add .w64) (.var 57) (.imm 152) (.store 8 (.var 9) (.var 0) (.let2 (.add .w64)
  (.var 58) (.imm 144) (.store 8 (.var 9) (.var 0) (.let2 (.add .w64) (.var 59) (.imm 792) (.store
  8 (.var 7) (.var 0) (.let2 (.add .w64) (.var 60) (.imm 512) (.store 8 (.var 7) (.var 0) (.let2
  (.add .w64) (.var 61) (.imm 600) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.var 8) (.let2
  (.add .w64) (.var 64) (.imm 600) (.store 8 (.var 1) (.var 0) (.ret [(.imm 0)]))))))))))))))))))]
  (.jump 0 [(.var 46), (.var 44), (.var 31), (.var 4), (.var 2), (.var 0), (.imm
  0)])))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem ok_119 : UTblOkAt kissatModule kissatSigs 0 119 (.leaf uf_119) :=
  utbl_leaf_of_src (localIdx := 5) mem_of_PropSearch rfl rfl (by t_kernel_rfl)

end

end LeanQbe.T.Examples.Kissat.NvCdcl
