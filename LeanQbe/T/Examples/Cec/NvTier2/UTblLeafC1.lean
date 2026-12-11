/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.NvTier2.Sigs
import LeanQbe.T.FlatLemmas

/-!
# CEC Tier-2 Leaf Certification Partition 2 (`Cec.NvTier2.UTblLeafC1`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.NvTier2

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples

public section

/-- `UFlat` for `kissat_search_propagate` (id 123, `Kissat.Src.PropSearch[5]`). -/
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
  (.var 1)]))) (.let2 (.mul .w64) (.var 6) (.imm 4) (.let2 (.add .w64) (.var 25) (.var 0) (.let2
  (.add .w64) (.var 22) (.imm 1) (.let2 (.add .w64) (.var 4) (.imm 31) (.let2 (.lshr .w64) (.var 0)
  (.imm 5) (.let2 (.add .w64) (.var 2) (.var 0) (.let2 (.lshr .w32) (.var 19) (.imm 1) (.let1 .id
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 63) (.var 0) (.load 4
  (.var 0) (.let2 (.add .w64) (.var 17) (.var 12) (.group [(.group [(.let2 (.cmp .ult .w64) (.var
  1) (.var 5) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 51)
  (.var 0) (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 53) (.var 0) (.load 4
  (.var 0) (.store 4 (.var 0) (.var 3) (.let2 (.add .w64) (.var 6) (.imm 1) (.let2 (.add .w64)
  (.var 8) (.imm 1) (.jump 0 [(.var 0), (.var 1)]))))))))) (.let2 (.add .w64) (.var 36) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 88) (.var 0) (.let2 (.sub .w64)
  (.var 4) (.var 12) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 2) (.group [(.group
  [(.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.group [(.let2 (.add .w64)
  (.var 109) (.imm 168) (.store 8 (.var 52) (.var 0) (.let2 (.add .w64) (.var 61) (.imm 1) (.let2
  (.add .w64) (.var 111) (.imm 152) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 112) (.imm
  144) (.store 8 (.var 25) (.var 0) (.let2 (.add .w64) (.var 113) (.imm 792) (.store 8 (.var 25)
  (.var 0) (.let2 (.add .w64) (.var 114) (.imm 512) (.store 8 (.var 25) (.var 0) (.let2 (.add .w64)
  (.var 115) (.imm 600) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.var 26) (.let2 (.add .w64)
  (.var 118) (.imm 600) (.store 8 (.var 1) (.var 0) (.ret [(.var 11)])))))))))))))))))] (.let2
  (.cmp .eq .w64) (.var 1) (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 110) (.imm 760) (.store
  8 (.imm 1) (.var 0) (.jump 0 []))) (.jump 0 []))))] (.let2 (.cmp .eq .w64) (.var 1) (.imm 1)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 110) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .eq .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.call 36 [(.var 113), (.imm 56)] (.group [(.jump 1 [])] (.let2
  (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.sub .w64) (.var 1) (.imm 1) (.call 37
  [(.var 116), (.imm 56), (.var 0)] (.jump 0 []))) (.jump 0 []))))) (.jump 0 []))))) (.jump 0
  [])))) (.let2 (.add .w64) (.var 60) (.imm 1) (.jump 4 [(.var 0), (.var 22), (.var 3), (.var 52),
  (.var 21), (.var 20), (.var 19)]))))] (.let2 (.cmp .ugt .w64) (.var 10) (.imm 0) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 107) (.imm 40) (.load 8 (.var 0) (.let2 (.add .w64) (.var 109) (.imm 56)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 111) (.imm 464) (.load 8 (.var 0) (.group [(.group
  [(.jump 2 [(.var 4), (.var 3)])] (.let2 (.cmp .uge .w64) (.var 0) (.var 22) (.jnz (.var 0) (.let2
  (.add .w64) (.var 119) (.imm 56) (.store 8 (.var 4) (.var 0) (.let2 (.add .w64) (.var 120) (.imm
  464) (.store 8 (.var 4) (.var 0) (.jump 0 []))))) (.jump 0 []))))] (.group [(.let2 (.cmp .ult
  .w64) (.var 0) (.var 20) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64)
  (.var 85) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 4) (.imm 1) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 89) (.var 0) (.load 4 (.var 0) (.let2 (.add .w64)
  (.var 8) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 93) (.var 0)
  (.load 4 (.var 0) (.let1 .id (.var 8) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var
  1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 117) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 4) (.imm 1) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 122) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.group
  [(.group [(.let2 (.add .w64) (.var 28) (.imm 3) (.jump 2 [(.var 2), (.var 1), (.var 0)]))]
  (.group [(.group [(.jump 2 [(.var 3), (.var 2), (.var 1), (.var 0)])] (.group [(.group [(.let2
  (.add .w64) (.var 140) (.imm 56) (.store 8 (.var 27) (.var 0) (.let2 (.add .w64) (.var 141) (.imm
  464) (.store 8 (.var 27) (.var 0) (.group [(.let2 (.add .w64) (.var 143) (.imm 56) (.load 8 (.var
  0) (.let2 (.add .w64) (.var 145) (.imm 464) (.load 8 (.var 0) (.let2 (.add .w64) (.var 147) (.imm
  120) (.load 8 (.var 0) (.jump 8 [(.var 0), (.var 6), (.var 4), (.var 2), (.var 33)])))))))]
  (.call 119 [(.var 142), (.var 26), (.var 46)] (.jnz (.var 0) (.jump 0 [(.var 46)]) (.jump 0
  [(.imm 2)]))))))))] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.cmp .ugt
  .w64) (.var 27) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 28) (.imm 2) (.let2 (.cmp .ule
  .w64) (.var 0) (.var 34) (.jnz (.var 0) (.let2 (.mul .w64) (.var 13) (.imm 4) (.let2 (.add .w64)
  (.var 130) (.var 0) (.let1 (.trunc .w32) (.var 32) (.store 4 (.var 0) (.var 1) (.let2 (.add .w64)
  (.var 16) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 134) (.var 0)
  (.store 4 (.imm 2) (.var 0) (.let2 (.mul .w64) (.var 36) (.imm 4) (.let2 (.add .w64) (.var 100)
  (.var 0) (.store 4 (.var 28) (.var 0) (.let2 (.add .w64) (.var 38) (.imm 1) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 103) (.var 0) (.store 4 (.var 27) (.var 0) (.let2
  (.add .w64) (.var 41) (.imm 2) (.jump 2 [(.var 105), (.var 59), (.var 0), (.var
  41)]))))))))))))))))) (.jump 0 [])))) (.jump 0 []))) (.jump 0 []))))] (.let2 (.cmp .ugt .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 6) (.var 1) (.let2 (.cmp .eq .w64)
  (.var 0) (.var 28) (.jnz (.var 0) (.let2 (.add .w64) (.var 29) (.imm 2) (.let2 (.cmp .ule .w64)
  (.var 0) (.var 35) (.jnz (.var 0) (.let2 (.mul .w64) (.var 31) (.imm 4) (.let2 (.add .w64) (.var
  95) (.var 0) (.store 4 (.var 23) (.var 0) (.let2 (.add .w64) (.var 33) (.imm 1) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 98) (.var 0) (.store 4 (.var 22) (.var 0) (.let2
  (.add .w64) (.var 19) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 137)
  (.var 0) (.let2 (.add .w64) (.var 13) (.imm 2) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0)
  (.var 2) (.let2 (.add .w64) (.var 41) (.imm 2) (.jump 1 [(.var 105), (.var 59), (.var 0), (.var
  41)]))))))))))))))) (.jump 0 [])))) (.jump 0 [])))) (.jump 0 [])))))] (.let2 (.cmp .ugt .w64)
  (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 6) (.var 1) (.let2 (.add .w64) (.var 0)
  (.imm 2) (.let2 (.cmp .ule .w64) (.var 0) (.var 29) (.jnz (.var 0) (.let2 (.add .w64) (.var 9)
  (.var 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 95) (.var 0) (.load 4
  (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 14) (.var 9) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 101) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm
  4294967295) (.jnz (.var 0) (.let2 (.add .w64) (.var 20) (.var 15) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 106) (.var 0) (.store 4 (.var 34) (.var 0) (.let2 (.add .w64)
  (.var 23) (.var 18) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 110) (.var 0) (.store 4 (.var 34) (.var 0) (.let2 (.add .w64) (.var 31)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 149) (.var 0) (.let2 (.add
  .w64) (.var 25) (.imm 2) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 2) (.group
  [(.jump 2 [(.var 117), (.var 71), (.var 54), (.var 0)])] (.let2 (.cmp .uge .w64) (.var 52) (.imm
  2) (.jnz (.var 0) (.let2 (.sub .w64) (.var 53) (.imm 2) (.jump 0 [(.var 0)])) (.jump 0 [(.var
  53)]))))))))))))))))))) (.jump 0 [])))))))) (.jump 0 []))))))) (.jump 0 []))))) (.jump 0 [])))))]
  (.let2 (.add .w64) (.var 24) (.imm 3) (.let2 (.cmp .ult .w64) (.var 0) (.var 45) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 26) (.imm 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 111) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 135) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 4) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 140) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let2 (.add .w64) (.var 5) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 109) (.var 0) (.jump 0 [])))))))))))))))))))) (.jump 0
  [])))))))))))))))))))))))))))) (.jump 1 [(.var 66), (.var 20), (.var 3), (.var 2), (.var 1)])))]
  (.jump 0 [(.var 2), (.var 0), (.imm 0)]))))))))) (.jump 0 [(.var 56), (.var 10)]))))] (.let2
  (.cmp .ult .w64) (.var 6) (.var 11) (.jnz (.var 0) (.let2 (.add .w64) (.var 107) (.imm 464)
  (.load 8 (.var 0) (.let2 (.sub .w64) (.var 14) (.var 9) (.let2 (.add .w64) (.var 1) (.var 0)
  (.let2 (.add .w64) (.var 111) (.imm 464) (.store 8 (.var 1) (.var 0) (.group [(.let2 (.cmp .ult
  .w64) (.var 0) (.var 18) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64)
  (.var 64) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1)
  (.jump 0 [(.var 0)]))))) (.jump 1 [])))] (.jump 0 [(.var 12)])))))))) (.jump 0 []))))))))))))]
  (.jump 0 [(.var 5), (.var 4)]))] (.group [(.jnz (.var 0) (.group [(.group [(.jump 2 [(.var 18),
  (.var 17), (.var 16), (.var 15), (.var 5), (.var 4), (.var 3), (.var 2), (.var 1), (.var 0),
  (.var 10)])] (.jnz (.var 4) (.group [(.group [(.let2 (.mul .w64) (.var 49) (.imm 4) (.let2 (.add
  .w64) (.var 100) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.group [(.jnz (.var 8) (.let1
  .id (.var 12) (.let2 (.add .w64) (.var 0) (.imm 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 106) (.var 0) (.let2 (.mul .w64) (.imm 0) (.imm 4) (.let2 (.add .w64) (.var 1)
  (.var 0) (.store 4 (.var 19) (.var 0) (.let2 (.mul .w64) (.imm 1) (.imm 4) (.let2 (.add .w64)
  (.var 3) (.var 0) (.store 4 (.var 22) (.var 0) (.let2 (.mul .w64) (.var 19) (.imm 4) (.let2 (.add
  .w64) (.var 5) (.var 0) (.store 4 (.var 70) (.var 0) (.jump 3 [(.var 13), (.var 12), (.var 11),
  (.var 10), (.var 20), (.var 26)])))))))))))))) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add
  .w64) (.var 72) (.var 0) (.store 4 (.var 15) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 75) (.var 0) (.store 4 (.var 17) (.var 0)
  (.let2 (.add .w64) (.var 6) (.imm 2) (.jump 6 [(.var 29), (.var 28), (.var 27), (.var 26), (.var
  9), (.var 8), (.var 0), (.var 6), (.var 16), (.imm 2), (.var 21)]))))))))))] (.let2 (.cmp .ne
  .w64) (.var 0) (.var 26) (.jnz (.var 0) (.let2 (.sub .w64) (.var 15) (.var 27) (.let2 (.add .w64)
  (.var 2) (.var 0) (.let2 (.sub .w64) (.var 18) (.var 29) (.let2 (.add .w64) (.var 4) (.var 0)
  (.let2 (.sub .w64) (.var 28) (.var 31) (.let2 (.add .w64) (.var 6) (.var 0) (.jump 0 [(.var 7),
  (.var 2), (.var 4), (.var 0)]))))))) (.jump 0 [(.var 27), (.var 16), (.var 15), (.var
  24)]))))))))] (.jnz (.var 0) (.call 118 [(.var 113), (.var 5), (.var 4), (.var 3)] (.jump 0
  [(.var 0)])) (.jump 0 [(.imm 0)])))] (.let2 (.cmp .ugt .w64) (.var 6) (.imm 0) (.jnz (.var 0)
  (.call 120 [(.var 112), (.var 7)] (.jump 0 [(.imm 0), (.var 0)])) (.jump 0 [(.var 7), (.imm
  1)])))) (.jump 0 [(.var 19), (.var 8), (.var 7), (.var 16), (.var 6), (.var 5)])))] (.group
  [(.let2 (.cmp .ult .w64) (.var 2) (.var 10) (.jnz (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 4)
  (.let2 (.add .w64) (.var 56) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 2147483648)
  (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 8) (.imm 1)
  (.let2 .and (.var 3) (.imm 2147483647) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 101) (.var 0)
  (.load 1 (.var 0) (.let2 (.mul .w64) (.var 12) (.imm 4) (.let2 (.add .w64) (.var 66) (.var 0)
  (.store 4 (.var 9) (.var 0) (.let2 (.add .w64) (.var 14) (.imm 1) (.let1 (.trunc .w8) (.imm 0)
  (.let1 (.sext .w8 .w32) (.var 4) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sgt .w32) (.var
  1) (.var 0) (.jnz (.var 0) (.jump 0 [(.var 24), (.var 23), (.var 22), (.var 21), (.var 11), (.var
  4), (.var 18)]) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 8) (.let1 (.sext .w8
  .w32) (.var 1) (.let2 (.cmp .slt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var
  127) (.imm 528) (.store 8 (.imm 1) (.var 0) (.let1 .id (.var 66) (.let2 (.add .w64) (.var 129)
  (.imm 536) (.store 8 (.var 1) (.var 0) (.let1 .id (.var 17) (.let2 (.add .w64) (.var 131) (.imm
  544) (.store 8 (.var 1) (.var 0) (.jump 1 [(.var 33), (.var 32), (.var 31), (.var 30), (.var 20),
  (.var 13), (.var 27), (.imm 1), (.imm 0), (.imm 0), (.imm 0), (.imm 0), (.imm 0)]))))))))) (.let2
  (.add .w64) (.var 25) (.imm 1) (.let2 (.lshr .w32) (.var 15) (.imm 1) (.let1 .id (.var 0) (.let1
  .id (.var 17) (.let2 (.add .w64) (.var 118) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var
  0) (.var 1) (.let2 .xor (.var 20) (.imm 1) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 122)
  (.var 0) (.let1 (.neg .w32) (.imm 1) (.let1 (.trunc .w8) (.var 0) (.store 1 (.var 0) (.var 2)
  (.let2 (.sub .w64) (.var 38) (.imm 1) (.group [(.let2 (.mul .w64) (.var 9) (.imm 4) (.let2 (.add
  .w64) (.var 119) (.var 0) (.store 4 (.var 55) (.var 0) (.group [(.let2 (.mul .w64) (.var 12)
  (.imm 4) (.let2 (.add .w64) (.var 116) (.var 0) (.let1 (.trunc .w32) (.var 45) (.store 4 (.var 0)
  (.var 1) (.let2 (.mul .w64) (.var 46) (.imm 4) (.let2 (.add .w64) (.var 121) (.var 0) (.store 4
  (.var 34) (.var 0) (.let2 (.add .w64) (.var 48) (.imm 1) (.let2 .xor (.var 35) (.imm 1) (.let1
  .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 138) (.var 0) (.load 4 (.var 0) (.let1 .id (.var
  0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 106) (.var 0) (.jump 2 [(.var
  10), (.var 19), (.var 16), (.var 30), (.var 46), (.var 39), (.var 53)])))))))))))))))))))] (.let2
  (.cmp .eq .w32) (.var 55) (.imm 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var 12) (.imm 4) (.let2
  (.add .w64) (.var 120) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let1 (.trunc .w32) (.var
  14) (.call 65 [(.var 145), (.var 0), (.imm 0)] (.let2 (.add .w64) (.var 44) (.imm 1) (.jump 0
  [(.var 0)]))))))) (.let2 .or (.imm 2147483648) (.var 80) (.group [(.let2 (.mul .w64) (.var 14)
  (.imm 4) (.let2 (.add .w64) (.var 122) (.var 0) (.store 4 (.var 2) (.var 0) (.jump 1 [(.var
  45)]))))] (.jnz (.var 101) (.let2 (.lshr .w32) (.var 81) (.imm 1) (.let1 .id (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 123) (.var 0) (.load 4 (.var 0) (.group
  [(.jump 1 [(.var 0)])] (.let2 (.cmp .ne .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let2
  .and (.var 1) (.imm 2147483648) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0
  [(.var 3)]) (.jump 0 [(.var 8)])))) (.jump 0 [(.var 6)]))))))))) (.jump 0 [(.var 0)]))))))))))]
  (.let2 .and (.var 26) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2
  (.add .w64) (.var 110) (.var 11) (.let1 (.neg .w32) (.imm 1) (.let1 (.trunc .w8) (.var 0) (.store
  1 (.var 0) (.var 2) (.jump 0 []))))) (.let2 (.add .w64) (.var 110) (.var 11) (.let1 (.trunc .w8)
  (.imm 1) (.store 1 (.var 0) (.var 1) (.jump 0 []))))))))))))))))))))))))))))))))))))))))) (.let2
  (.add .w64) (.var 8) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 62)
  (.var 0) (.load 4 (.var 0) (.let2 (.add .w64) (.var 12) (.imm 2) (.let1 .id (.var 7) (.let2 (.add
  .w64) (.var 104) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32)
  (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sgt .w32) (.var 1) (.var 0) (.jnz (.var
  0) (.let2 (.mul .w64) (.var 19) (.imm 4) (.let2 (.add .w64) (.var 73) (.var 0) (.store 4 (.var
  16) (.var 0) (.let2 (.add .w64) (.var 21) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 76) (.var 0) (.store 4 (.var 13) (.var 0) (.let2 (.add .w64) (.var 24) (.imm 2)
  (.jump 0 [(.var 30), (.var 29), (.var 28), (.var 27), (.var 13), (.var 0), (.var 24)])))))))))
  (.group [(.let2 (.add .w64) (.var 21) (.imm 1) (.let1 .id (.var 9) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 107) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm
  524288) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 1 [(.var 31), (.var 30),
  (.var 29), (.var 6), (.var 14), (.var 26), (.var 25)]) (.let1 .id (.var 15) (.let2 (.add .w64)
  (.var 0) (.imm 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 114) (.var 0)
  (.let2 (.mul .w64) (.imm 0) (.imm 4) (.let2 (.add .w64) (.var 1) (.var 0) (.load 4 (.var 0)
  (.let2 (.mul .w64) (.imm 1) (.imm 4) (.let2 (.add .w64) (.var 4) (.var 0) (.load 4 (.var 0)
  (.let2 .xor (.var 3) (.var 0) (.let2 .xor (.var 0) (.var 79) (.let1 .id (.var 0) (.let2 (.add
  .w64) (.var 130) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32)
  (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sgt .w32) (.var 1) (.var 0) (.jnz (.var
  0) (.let2 (.mul .w64) (.var 45) (.imm 4) (.let2 (.add .w64) (.var 99) (.var 0) (.store 4 (.var 9)
  (.var 0) (.let2 (.add .w64) (.var 47) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 102) (.var 0) (.store 4 (.var 39) (.var 0) (.let2 (.add .w64) (.var 50) (.imm 2)
  (.jump 1 [(.var 56), (.var 55), (.var 54), (.var 31), (.var 39), (.var 0), (.var 50)])))))))))
  (.let1 .id (.var 34) (.let2 (.add .w64) (.var 0) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 133) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 .id (.var 40)
  (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 139) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.group [(.group [(.jnz (.var 0) (.let2
  (.add .w64) (.var 43) (.imm 1) (.let1 .id (.var 53) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 152) (.var 0) (.let1 (.trunc .w32) (.var
  7) (.store 4 (.var 0) (.var 1) (.let2 (.cmp .ult .w64) (.var 68) (.var 137) (.jnz (.var 0) (.let2
  (.mul .w64) (.imm 0) (.imm 4) (.let2 (.add .w64) (.var 41) (.var 0) (.store 4 (.var 34) (.var 0)
  (.let2 (.mul .w64) (.imm 1) (.imm 4) (.let2 (.add .w64) (.var 43) (.var 0) (.store 4 (.var 12)
  (.var 0) (.let2 (.mul .w64) (.var 13) (.imm 4) (.let2 (.add .w64) (.var 45) (.var 0) (.store 4
  (.var 118) (.var 0) (.let2 (.mul .w64) (.var 75) (.imm 4) (.let2 (.add .w64) (.var 148) (.var 0)
  (.store 4 (.var 16) (.var 0) (.let2 (.add .w64) (.var 77) (.imm 1) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 151) (.var 0) (.store 4 (.var 43) (.var 0) (.let2 (.add .w64)
  (.var 80) (.imm 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 154) (.var 0)
  (.store 4 (.var 73) (.var 0) (.let2 (.add .w64) (.var 83) (.imm 3) (.jump 3 [(.var 90), (.var
  89), (.var 88), (.var 21), (.var 73), (.var 85), (.var 0)])))))))))))))))))))))) (.jump 4 [(.var
  75), (.var 74), (.var 73), (.var 6), (.var 58), (.var 70), (.var 69), (.var 77), (.imm 1), (.var
  8), (.var 32), (.var 59), (.var 9)])))))))))) (.let2 (.mul .w64) (.var 63) (.imm 4) (.let2 (.add
  .w64) (.var 117) (.var 0) (.store 4 (.var 60) (.var 0) (.let2 (.add .w64) (.var 65) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 120) (.var 0) (.store 4 (.var 57)
  (.var 0) (.let2 (.add .w64) (.var 68) (.imm 2) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8
  .w32) (.var 29) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .slt .w32) (.var 1) (.var 0) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 177) (.imm 528) (.store 8 (.imm 2) (.var 0) (.let1 .id (.var
  63) (.let2 (.add .w64) (.var 179) (.imm 176) (.store 8 (.var 1) (.var 0) (.jump 4 [(.var 81),
  (.var 80), (.var 79), (.var 56), (.var 64), (.var 7), (.var 75), (.imm 1), (.imm 0), (.imm 0),
  (.imm 0), (.imm 0), (.imm 0)])))))) (.let2 (.add .w64) (.var 53) (.imm 1) (.group [(.let2 (.lshr
  .w32) (.var 37) (.imm 1) (.let1 .id (.var 0) (.let1 .id (.var 39) (.let2 (.add .w64) (.var 169)
  (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.let2 .xor (.var 42) (.imm 1)
  (.let1 .id (.var 0) (.let2 (.add .w64) (.var 173) (.var 0) (.let1 (.neg .w32) (.imm 1) (.let1
  (.trunc .w8) (.var 0) (.store 1 (.var 0) (.var 2) (.let2 (.sub .w64) (.var 89) (.imm 1) (.group
  [(.let2 (.mul .w64) (.var 9) (.imm 4) (.let2 (.add .w64) (.var 170) (.var 0) (.store 4 (.var 13)
  (.var 0) (.group [(.let2 (.mul .w64) (.var 12) (.imm 4) (.let2 (.add .w64) (.var 167) (.var 0)
  (.let1 (.trunc .w32) (.var 96) (.store 4 (.var 0) (.var 1) (.let2 (.mul .w64) (.var 97) (.imm 4)
  (.let2 (.add .w64) (.var 172) (.var 0) (.store 4 (.var 56) (.var 0) (.let2 (.add .w64) (.var 99)
  (.imm 1) (.let2 .xor (.var 57) (.imm 1) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 189) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 157) (.var 0) (.jump 6 [(.var 10), (.var 19), (.var 16), (.var 31),
  (.var 93), (.var 36), (.var 104)])))))))))))))))))))] (.let2 (.cmp .eq .w32) (.var 13) (.imm 0)
  (.jnz (.var 0) (.let2 (.mul .w64) (.var 12) (.imm 4) (.let2 (.add .w64) (.var 171) (.var 0)
  (.store 4 (.imm 4294967295) (.var 0) (.let1 (.trunc .w32) (.var 14) (.call 65 [(.var 196), (.var
  0), (.imm 0)] (.let2 (.add .w64) (.var 95) (.imm 1) (.jump 0 [(.var 0)]))))))) (.let2 (.mul .w64)
  (.var 12) (.imm 4) (.let2 (.add .w64) (.var 171) (.var 0) (.store 4 (.var 80) (.var 0) (.jump 0
  [(.var 94)]))))))))))] (.let2 .and (.var 48) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 161) (.var 11) (.let1 (.neg .w32) (.imm 1) (.let1 (.trunc
  .w8) (.var 0) (.store 1 (.var 0) (.var 2) (.jump 0 []))))) (.let2 (.add .w64) (.var 161) (.var
  11) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.jump 0 [])))))))))))))))))))))]
  (.let2 (.cmp .ult .w32) (.var 92) (.var 139) (.jnz (.var 0) (.group [(.let2 (.cmp .ult .w64)
  (.var 0) (.var 26) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var
  49) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.add .w64) (.var 5) (.imm 1) (.jump 1 [(.var 1),
  (.var 0)]))] (.let2 (.cmp .ne .w32) (.var 0) (.var 43) (.jnz (.var 0) (.let2 (.lshr .w32) (.var
  1) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  168) (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [(.var 0)])] (.let2 (.cmp .ugt .w32) (.var 0)
  (.var 11) (.jnz (.var 0) (.jump 0 [(.var 1)]) (.jump 0 [(.var 12)]))))))))) (.jump 0 [(.var
  6)]))))))) (.jump 1 [(.var 2)])))] (.jump 0 [(.imm 0), (.imm 0)])) (.jump 0 [(.var
  93)])))))))))))))))))))] (.jnz (.var 0) (.jump 0 [(.var 2), (.var 1), (.var 0)]) (.group [(.jump
  1 [(.var 2), (.var 1), (.var 0)])] (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 4) (.jnz (.var
  0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 33) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let2 (.add .w64) (.var 157) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8)
  (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sge
  .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 1 [(.var 11), (.var 7), (.imm 1)]) (.let2 (.add
  .w64) (.var 11) (.imm 1) (.jump 0 [(.var 0)]))))))))))))) (.jump 1 [(.var 1), (.var 3), (.var
  2)])))] (.jump 0 [(.imm 2)])))))] (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 7) (.jnz (.var
  0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let2 (.add .w64) (.var 154) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8)
  (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext .w8 .w32) (.var 1) (.let2 (.cmp .sge
  .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 1 [(.var 11), (.var 7), (.imm 1)]) (.let2 (.add
  .w64) (.var 11) (.imm 1) (.jump 0 [(.var 0)]))))))))))))) (.jump 1 [(.var 1), (.imm 0), (.imm
  0)])))] (.jump 0 [(.var 0)])))))))))))))))))))))))))))))))))))))))))))] (.let2 (.add .w64) (.var
  7) (.imm 1) (.let2 (.cmp .ult .w64) (.var 0) (.var 29) (.jnz (.var 0) (.let2 (.mul .w64) (.var 9)
  (.imm 4) (.let2 (.add .w64) (.var 75) (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [])] (.let2
  .and (.var 0) (.imm 2147483648) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let2
  (.add .w64) (.var 14) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 81)
  (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 117) (.var 0) (.jump 0 [])))))))) (.jump 0 [])))))))) (.jump 0
  [])))))))))))))))))))))))) (.jump 1 [(.var 7), (.var 6), (.var 5), (.var 4), (.var 3), (.var 2),
  (.var 1), (.var 9), (.imm 0), (.imm 0), (.imm 0), (.imm 0), (.imm 0)])))] (.jump 0 [(.var 10),
  (.var 9), (.var 8), (.var 7), (.var 5), (.var 4), (.var 2)]))) (.jump 1 [(.var 10), (.var 9),
  (.var 8), (.var 7), (.var 6), (.var 5), (.var 4), (.var 3), (.var 2), (.var 1), (.var 0)]))]
  (.jump 0 [(.var 37), (.var 34), (.var 33), (.var 6), (.var 18), (.var 18), (.var 18), (.var 0),
  (.imm 0), (.imm 0), (.imm 1)])))))))))))))))))))))))))))))))))))) (.let2 (.add .w64) (.var 56)
  (.imm 168) (.store 8 (.var 5) (.var 0) (.let2 (.add .w64) (.var 57) (.imm 152) (.store 8 (.var 9)
  (.var 0) (.let2 (.add .w64) (.var 58) (.imm 144) (.store 8 (.var 9) (.var 0) (.let2 (.add .w64)
  (.var 59) (.imm 792) (.store 8 (.var 7) (.var 0) (.let2 (.add .w64) (.var 60) (.imm 512) (.store
  8 (.var 7) (.var 0) (.let2 (.add .w64) (.var 61) (.imm 600) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 0) (.var 8) (.let2 (.add .w64) (.var 64) (.imm 600) (.store 8 (.var 1) (.var 0) (.group
  [(.ret [(.imm 0)])] (.let2 (.add .w64) (.var 65) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .eq
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.cmp .ugt .w64) (.var 14) (.imm 0) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 69) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.let2 (.add .w64) (.var 72) (.imm 144) (.store 8 (.imm 0) (.var 0) (.let2
  (.add .w64) (.var 73) (.imm 152) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 74) (.imm
  512) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 75) (.imm 176) (.store 8 (.imm
  4294967295) (.var 0) (.let2 (.add .w64) (.var 76) (.imm 528) (.store 8 (.imm 0) (.var 0) (.jump 0
  []))))))))))) (.jump 0 []))))) (.jump 0 []))) (.jump 0 [])))))))))))))))))))))))] (.jump 0 [(.var
  46), (.var 44), (.var 31), (.var 4), (.var 2), (.var 0), (.imm
  0)])))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem ok_123 : UTblOkAt cecRawMod cecSigs 0 123 (.leaf uf_123) :=
  utbl_leaf_of_kissat_src (localIdx := 5) Kissat.NvCdcl.mem_of_PropSearch rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_activate_literal` (id 126, `Kissat.Src.Parse[0]`). -/
@[expose] def uf_126 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 776) (.load 8 (.var 0) (.let1 .id (.var 2) (.let2 (.cmp .uge
  .w64) (.var 0) (.var 1) (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 5) (.imm 800) (.load 8
  (.var 0) (.let1 .id (.var 6) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2)
  (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm
  0) (.jnz (.var 0) (.ret []) (.let2 .or (.imm 1) (.imm 8) (.let2 .or (.var 0) (.imm 16) (.let2
  .or (.var 0) (.imm 1024) (.let1 .id (.var 15) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 11) (.var 0) (.let1 .id (.var 18) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 14) (.var 0) (.load 4 (.var 0) (.let2 .or (.var 0) (.var 7) (.store 4 (.var 0) (.var
  5) (.let2 (.shl .w32) (.var 23) (.imm 1) (.call 39 [(.var 25), (.var 0)] (.let2 (.add .w64)
  (.var 25) (.imm 792) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64)
  (.var 28) (.imm 792) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 29) (.imm 432) (.load
  8 (.var 0) (.let2 (.mul .w64) (.imm 31) (.imm 4) (.let2 (.add .w64) (.var 1) (.var 0) (.load 4
  (.var 0) (.group [(.let2 (.mul .w64) (.imm 31) (.imm 4) (.let2 (.add .w64) (.var 5) (.var 0)
  (.store 4 (.var 2) (.var 0) (.let2 (.add .w64) (.var 37) (.imm 368) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 39) (.imm 376) (.load 8 (.var 0) (.let2 (.add .w64) (.var 41) (.imm 384)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 43) (.imm 616) (.load 8 (.var 0) (.let1 (.trunc .w32)
  (.var 0) (.let1 .id (.var 45) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 9)
  (.var 0) (.store 4 (.var 3) (.var 0) (.let1 .id (.var 48) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 10) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let1 .id (.var 51)
  (.let2 (.add .w64) (.var 53) (.imm 616) (.store 8 (.var 1) (.var 0) (.group [(.let2 (.add .w64)
  (.var 54) (.imm 640) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64)
  (.var 57) (.imm 640) (.store 8 (.var 1) (.var 0) (.let1 .id (.var 57) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0) (.let2 (.add .w64) (.var 61) (.imm 640) (.load
  8 (.var 0) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 3) (.let1 .id (.var 63) (.let2
  (.add .w64) (.var 65) (.imm 624) (.store 8 (.var 1) (.var 0) (.let1 .id (.var 65) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 25) (.var 0) (.load 4 (.var 0) (.let1 .id (.var
  0) (.let2 (.add .w64) (.var 71) (.imm 632) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var
  72) (.imm 216) (.load 8 (.var 0) (.let1 .id (.var 39) (.let1 .id (.var 74) (.let2 (.mul .w64)
  (.var 0) (.imm 8) (.let2 (.add .w64) (.var 3) (.var 0) (.call 7 [(.var 3)] (.call 4 [(.imm
  4607182418800017408), (.var 0)] (.store 8 (.var 0) (.var 2) (.group [(.ret [])] (.let2 (.add
  .w64) (.var 80) (.imm 552) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.call 63 [(.var 83), (.var 82)] (.jump 0 [])) (.jump 0
  [])))))))))))))))))))))))))))))))))))))] (.let1 .id (.var 8) (.let2 (.cmp .uge .w64) (.var 0)
  (.var 52) (.jnz (.var 0) (.let1 .id (.var 55) (.let2 (.add .w64) (.var 57) (.imm 608) (.store 8
  (.var 1) (.var 0) (.jump 0 [])))) (.let1 .id (.var 10) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 17) (.var 0) (.store 4 (.var 58) (.var 0) (.jump 0
  []))))))))))))))))))))))))))))))))] (.let2 (.cmp .ult .w32) (.var 0) (.imm 4294967295) (.jnz
  (.var 0) (.let2 (.add .w32) (.var 1) (.imm 1) (.jump 0 [(.var 0)])) (.jump 0 [(.var
  1)]))))))))))))))))))))))))))))))))))))))))))

theorem ok_126 : UTblOkAt cecRawMod cecSigs 0 126 (.leaf uf_126) :=
  utbl_leaf_of_kissat_src (localIdx := 0) Kissat.NvCdcl.mem_of_Parse rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_parse_clause` (id 127, `Kissat.Src.Parse[1]`). -/
@[expose] def uf_127 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 136) (.load 8 (.var 0) (.let2 (.add .w64) (.var 3) (.imm 72)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 5) (.imm 64) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 7) (.imm 840) (.load 8 (.var 0) (.let2 (.add .w64) (.var 9) (.imm 904) (.load 8 (.var 0)
  (.load 8 (.var 11) (.let2 (.cmp .ugt .w64) (.var 1) (.var 0) (.group [(.group [(.let2 (.cmp .ult
  .w32) (.var 0) (.var 3) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 17) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1)
  (.group [(.let2 (.add .w32) (.var 6) (.imm 1) (.jump 1 [(.var 0)]))] (.let1 .id (.var 0) (.load
  8 (.var 24) (.let2 (.cmp .ult .w64) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.var 3) (.let2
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
  24) (.var 0) (.load 4 (.var 0) (.call 66 [(.var 29), (.var 0), (.imm 4294967295), (.imm 0)]
  (.ret [(.imm 1)])))))) (.call 72 [(.var 25), (.var 6), (.imm 0), (.imm 0)] (.let2 (.cmp .eq
  .w64) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.ret [(.imm 3)]) (.ret [(.imm 1)]))))))))))]
  (.jump 0 [(.imm 0)]))))] (.jump 0 [(.imm 0), (.imm 0)]))))))] (.jump 0 [(.imm 0)]))] (.group
  [(.jnz (.imm 1) (.call 22 [(.var 14), (.var 15)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.jump 1 [(.var 3), (.var 2), (.imm 1)]) (.let2 (.cmp .eq .w64) (.var 1) (.imm 1) (.jnz
  (.var 0) (.jump 1 [(.var 4), (.var 3), (.imm 0)]) (.let2 (.add .w64) (.var 18) (.imm 24) (.load
  8 (.var 0) (.let1 (.trunc .w32) (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.let1 .id (.var
  0) (.load 8 (.var 23) (.let2 (.cmp .uge .w64) (.var 1) (.var 0) (.jnz (.var 0) (.jump 1 [(.var
  11), (.var 10), (.imm 1)]) (.group [(.let2 .and (.var 1) (.imm 1) (.let2 (.add .w32) (.var 0)
  (.imm 1) (.let1 (.trunc .w8) (.var 0) (.let1 .id (.var 3) (.let2 (.add .w64) (.var 27) (.var 0)
  (.load 1 (.var 0) (.group [(.jump 2 [(.var 2), (.var 1)])] (.let1 (.trunc .w8) (.imm 0) (.let1
  .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1
  .id (.var 24) (.load 8 (.var 39) (.let2 (.cmp .uge .w64) (.var 1) (.var 0) (.jnz (.var 0) (.jump
  3 [(.var 27), (.var 26), (.imm 1)]) (.let1 .id (.var 13) (.let2 (.add .w64) (.var 37) (.var 0)
  (.store 1 (.var 12) (.var 0) (.let1 .id (.var 29) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 42) (.var 0) (.store 4 (.var 19) (.var 0) (.let2 (.add .w32) (.var 32) (.imm
  1) (.jump 0 [(.var 0), (.var 32), (.var 21)]))))))))))))) (.group [(.jump 1 [(.var 25), (.var
  0), (.var 13)])] (.let1 .id (.var 4) (.let1 .id (.var 8) (.let2 (.cmp .ne .w32) (.var 1) (.var
  0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.var 26)]))))))))))))))))))] (.jnz (.var 12)
  (.let1 .id (.var 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0)
  (.load 4 (.var 0) (.group [(.let2 (.shl .w32) (.var 0) (.imm 1) (.let2 .and (.var 11) (.imm 1)
  (.let2 .or (.var 1) (.var 0) (.jump 1 [(.var 4), (.var 0), (.var 3)]))))] (.let2 (.cmp .eq .w32)
  (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let2 (.add .w64) (.var 30) (.imm 912) (.load 8 (.var
  0) (.load 8 (.var 32) (.let2 (.cmp .uge .w64) (.var 1) (.var 0) (.jnz (.var 0) (.jump 3 [(.var
  20), (.var 19), (.imm 1)]) (.let1 (.trunc .w32) (.var 2) (.let1 .id (.var 13) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.store 4 (.var 3) (.var 0) (.let2 (.add
  .w64) (.var 6) (.imm 1) (.let2 (.add .w64) (.var 39) (.imm 912) (.store 8 (.var 1) (.var 0)
  (.group [(.jump 1 [(.imm 0), (.var 5)])] (.let2 (.add .w64) (.var 40) (.imm 776) (.load 8 (.var
  0) (.let2 (.cmp .ule .w64) (.var 0) (.var 10) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 12) (.var 0) (.let2 (.add .w64) (.var 38) (.var 0) (.let1 (.trunc .w8)
  (.imm 0) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 2) (.imm 1) (.let2 (.add .w64)
  (.var 41) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64)
  (.var 50) (.imm 104) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64)
  (.var 8) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0)
  (.store 4 (.imm 0) (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 12) (.var
  0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 8) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 16) (.imm 1) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 13) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64)
  (.var 21) (.imm 1) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2
  (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 19)
  (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 40) (.imm 1) (.let2 (.add .w64)
  (.var 73) (.imm 776) (.store 8 (.var 1) (.var 0) (.jump 0
  []))))))))))))))))))))))))))))))))))))))) (.jump 0 []))))))))))))))))))) (.jump 0 [(.imm 0),
  (.var 1)])))))))) (.jump 0 [(.imm 0), (.var 4), (.var 3)])))))))))))))))) (.jump 1 [(.var 1),
  (.var 0), (.imm 0)]))] (.jump 0 [(.imm 0), (.imm 0)])))))))))))))))

theorem ok_127 : UTblOkAt cecRawMod cecSigs 0 127 (.leaf uf_127) :=
  utbl_leaf_of_kissat_src (localIdx := 1) Kissat.NvCdcl.mem_of_Parse rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_tumble_finish` (id 128, `Kissat.Src.Parse[2]`). -/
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
  536870912) (.let1 (.trunc .w32) (.var 6) (.let2 .or (.var 1) (.var 0) (.store 4 (.var 0) (.var
  3) (.let2 (.add .w64) (.var 8) (.imm 1) (.let2 (.add .w64) (.var 18) (.imm 912) (.store 8 (.var
  1) (.var 0) (.ret [])))))))))))))] (.jump 0 [(.imm 0)]))))))))))))

theorem ok_128 : UTblOkAt cecRawMod cecSigs 0 128 (.leaf uf_128) :=
  utbl_leaf_of_kissat_src (localIdx := 2) Kissat.NvCdcl.mem_of_Parse rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_parse_dimacs_body_impl` (id 129, `Kissat.Src.Parse[3]`). -/
@[expose] def uf_129 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 432) (.load 8 (.var 0) (.let2 (.mul .w64) (.imm 31) (.imm 4)
  (.let2 (.add .w64) (.var 1) (.var 0) (.store 4 (.imm 0) (.var 0) (.group [(.group [(.let2 (.add
  .w64) (.var 9) (.imm 8) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var
  0) (.group [(.let2 (.add .w64) (.var 6) (.imm 1) (.jump 1 [(.var 3), (.var 2), (.var 1), (.var
  0)]))] (.jnz (.var 6) (.call 24 [(.var 11), (.var 12)] (.jnz (.var 0) (.jump 0 [(.var 7), (.var
  6), (.var 5)]) (.ret [(.imm 0)]))) (.jnz (.var 5) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 12)
  (.imm 144) (.load 8 (.var 0) (.call 127 [(.var 14), (.var 13)] (.let2 (.cmp .eq .w64) (.var 0)
  (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.group [(.jump 1 [(.var 2), (.var 1), (.var 0)])]
  (.let2 (.cmp .eq .w64) (.var 1) (.imm 2) (.jnz (.var 0) (.jump 0 [(.imm 1), (.var 10), (.var
  9)]) (.group [(.jump 1 [(.var 2), (.var 1), (.var 0)])] (.let2 (.cmp .eq .w64) (.var 2) (.imm 3)
  (.jnz (.var 0) (.let2 (.add .w64) (.var 18) (.imm 760) (.store 8 (.imm 1) (.var 0) (.jump 0
  [(.var 13), (.imm 1), (.var 11)]))) (.group [(.group [(.jump 2 [(.var 1), (.var 0), (.var 2)])]
  (.jnz (.var 0) (.let2 (.add .w64) (.var 19) (.imm 152) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 21) (.imm 144) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 24) (.imm 168) (.load 8 (.var 0) (.call 123 [(.var 26)] (.let2 (.add
  .w64) (.var 27) (.imm 168) (.store 8 (.var 2) (.var 0) (.group [(.jump 1 [(.var 1), (.var 0)])]
  (.let2 (.cmp .eq .w64) (.var 1) (.imm 1) (.jnz (.var 0) (.jump 0 [(.imm 1), (.var 22)]) (.group
  [(.jump 1 [(.var 24), (.var 0)])] (.let2 (.cmp .eq .w64) (.var 2) (.imm 2) (.jnz (.var 0) (.jump
  0 [(.imm 1)]) (.jump 0 [(.var 23)])))))))))))) (.jump 0 [(.var 18), (.var 17)]))))))) (.jump 0
  [(.var 13), (.var 12)])))] (.let2 (.add .w64) (.var 18) (.imm 144) (.load 8 (.var 0) (.let2
  (.cmp .eq .w64) (.var 0) (.var 6) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.var
  13)])))))))))))))))))))) (.jnz (.var 5) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 12) (.imm 16)
  (.load 8 (.var 0) (.call 18 [(.var 0), (.var 13)] (.let2 (.add .w64) (.var 15) (.imm 16) (.store
  8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 16) (.imm 16) (.load 8 (.var 0) (.let2 (.cmp .ne
  .w64) (.var 0) (.var 17) (.jnz (.var 0) (.ret [(.imm 0)]) (.call 128 [(.var 19)] (.jnz (.var 13)
  (.ret [(.imm 20)]) (.call 49 [(.var 19)] (.ret [(.imm 1)]))))))))))))))))))] (.jump 0 [(.imm 0),
  (.imm 0), (.imm 0), (.imm 0)]))] (.let2 (.add .w64) (.var 5) (.imm 904) (.load 8 (.var 0) (.load
  8 (.var 7) (.let2 (.cmp .ugt .w64) (.var 1) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 9)
  (.imm 840) (.load 8 (.var 0) (.load 8 (.var 11) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var
  1) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 4) (.var 0)
  (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0 [(.var
  0)]))))) (.let2 (.add .w64) (.var 14) (.imm 912) (.store 8 (.imm 0) (.var 0) (.let2 (.add .w64)
  (.var 15) (.imm 776) (.store 8 (.imm 0) (.var 0) (.jump 1 [])))))))] (.jump 0 [(.imm 0)])))))
  (.jump 0 []))))))))))))

theorem ok_129 : UTblOkAt cecRawMod cecSigs 0 129 (.leaf uf_129) :=
  utbl_leaf_of_kissat_src (localIdx := 3) Kissat.NvCdcl.mem_of_Parse rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_parse_dimacs_body` (id 130, `Kissat.Src.Parse[4]`). -/
@[expose] def uf_130 : UFlat :=
  (.call 129 [(.var 1), (.var 0)] (.ret [(.var 0)]))

theorem ok_130 : UTblOkAt cecRawMod cecSigs 0 130 (.leaf uf_130) :=
  utbl_leaf_of_kissat_src (localIdx := 4) Kissat.NvCdcl.mem_of_Parse rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_reset_analyzed` (id 170, `Kissat.Src.Deduce[2]`). -/
@[expose] def uf_170 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 72) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 848)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 4) (.imm 776) (.load 8 (.var 0) (.group [(.let2 (.add
  .w64) (.var 7) (.imm 272) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz
  (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 7) (.var 0) (.load 4
  (.var 0) (.group [(.let2 (.add .w64) (.var 6) (.imm 1) (.jump 1 [(.var 0)]))] (.let1 .id (.var
  0) (.let2 (.cmp .ult .w64) (.var 0) (.var 8) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.add
  .w64) (.var 14) (.var 0) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.jump 0
  []))))) (.jump 0 [])))))))) (.let2 (.add .w64) (.var 10) (.imm 272) (.store 8 (.imm 0) (.var 0)
  (.ret [])))))))] (.jump 0 [(.imm 0)]))))))))

theorem ok_170 : UTblOkAt cecRawMod cecSigs 0 170 (.leaf uf_170) :=
  utbl_leaf_of_kissat_src (localIdx := 2) Kissat.NvCdcl.mem_of_Deduce rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_one_literal_on_conflict_level` (id 182, `Kissat.Src.Learn[1]`). -/
@[expose] def uf_182 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 80) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 112)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 4) (.imm 528) (.load 8 (.var 0) (.let2 (.cmp .eq
  .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.let2 (.add .w64) (.var 7) (.imm 536) (.load 8 (.var 0)
  (.let1 (.trunc .w32) (.var 0) (.let2 (.add .w64) (.var 10) (.imm 544) (.load 8 (.var 0) (.let1
  (.trunc .w32) (.var 0) (.let2 (.lshr .w32) (.var 3) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0) (.load 4 (.var 0) (.let2 (.lshr
  .w32) (.var 5) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 19) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.cmp .eq .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.ret [(.imm 20)]) (.group [(.let2 (.cmp .eq .w32) (.var 7) (.var 2) (.jnz (.var
  0) (.ret [(.imm 0)]) (.group [(.group [(.group [(.call 181 [(.var 29), (.var 0)] (.call 71
  [(.var 30), (.var 0)] (.let2 .and (.var 2) (.imm 2147483647) (.let2 .or (.var 0) (.imm
  2147483648) (.group [(.let1 (.trunc .w32) (.var 4) (.call 66 [(.var 34), (.var 7), (.var 1),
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
  0) (.jnz (.var 0) (.call 71 [(.var 28), (.var 4)] (.jump 0 [])) (.jump 0 []))))))))] (.let2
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
  (.load 4 (.var 0) (.group [(.let2 .and (.var 0) (.imm 2147483647) (.call 50 [(.var 64), (.var
  10), (.var 0), (.var 54), (.imm 2)] (.jnz (.var 0) (.let1 .id (.var 55) (.let2 (.add .w64) (.var
  0) (.imm 3) (.let1 .id (.var 39) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 66) (.var 0) (.store 4 (.var 17) (.var 0) (.let1 .id (.var
  61) (.let2 (.add .w64) (.var 0) (.imm 3) (.let1 .id (.var 29) (.let2 (.add .w64) (.var 1) (.var
  0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 72) (.var 0) (.store 4 (.var
  41) (.var 0) (.call 52 [(.var 77), (.var 41), (.var 67)] (.jump 1 [])))))))))))))))) (.let2
  (.add .w64) (.var 65) (.imm 760) (.store 8 (.imm 1) (.var 0) (.ret [(.imm 2)]))))))] (.let2
  (.add .w64) (.var 63) (.imm 40) (.load 8 (.var 0) (.let2 (.add .w64) (.var 65) (.imm 56) (.load
  8 (.var 0) (.let2 (.sub .w64) (.var 2) (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.imm 2) (.jnz
  (.var 0) (.group [(.let2 (.add .w64) (.var 69) (.imm 40) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 71) (.imm 56) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 2) (.var 0) (.let2 (.cmp .ult
  .w64) (.var 0) (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 75) (.imm 760) (.store 8 (.imm
  1) (.var 0) (.ret [(.imm 2)]))) (.jump 1 []))))))))] (.let2 (.add .w64) (.var 69) (.imm 464)
  (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 49 [(.var 72)]
  (.jump 0 [])) (.jump 0 [])))))) (.jump 0 []))))))))))))))))) (.let1 .id (.var 45) (.let2 (.add
  .w64) (.var 0) (.imm 3) (.let1 .id (.var 29) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 56) (.var 0) (.store 4 (.var 7) (.var 0) (.let1
  .id (.var 51) (.let2 (.add .w64) (.var 0) (.imm 3) (.let1 .id (.var 19) (.let2 (.add .w64) (.var
  1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 62) (.var 0) (.store 4
  (.var 31) (.var 0) (.jump 0 []))))))))))))))))))))))))) (.jump 0 []))))))] (.jump 0 [(.var 1),
  (.var 14), (.var 0)]))))))))))))))) (.let2 (.cmp .ugt .w64) (.var 6) (.imm 1) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.call 181 [(.var 30), (.var 8)] (.call 71 [(.var 31), (.var 0)] (.let1
  (.trunc .w32) (.var 9) (.call 66 [(.var 32), (.var 8), (.var 22), (.var 0)] (.ret [(.imm
  1)])))))))))] (.jump 0 [(.imm 0)]))] (.let2 (.add .w64) (.var 27) (.imm 160) (.load 8 (.var 0)
  (.let2 (.cmp .ult .w64) (.var 8) (.var 0) (.jnz (.var 0) (.call 71 [(.var 30), (.var 9)] (.jump
  0 [])) (.jump 0 []))))))))))] (.jump 0 [(.imm 0), (.imm 0), (.imm 0), (.imm 4294967295), (.imm
  0)]))))))))))))))))))))))))

theorem ok_182 : UTblOkAt cecRawMod cecSigs 0 182 (.leaf uf_182) :=
  utbl_leaf_of_kissat_src (localIdx := 1) Kissat.NvCdcl.mem_of_Learn rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_analyze_failed_literal` (id 185, `Kissat.Src.Analyze[0]`). -/
@[expose] def uf_185 : UFlat :=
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
  52) (.imm 144) (.load 8 (.var 0) (.group [(.jnz (.var 0) (.call 170 [(.var 60)] (.ret [(.imm
  0)])) (.let2 (.cmp .uge .w64) (.var 4) (.var 58) (.jnz (.var 0) (.call 170 [(.var 61)] (.ret
  [(.imm 0)])) (.let2 (.mul .w64) (.var 5) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0) (.store
  4 (.var 49) (.var 0) (.let2 (.add .w64) (.var 7) (.imm 1) (.let2 (.add .w64) (.var 64) (.imm
  192) (.store 8 (.var 1) (.var 0) (.call 69 [(.var 65), (.imm 0)] (.group [(.let2 (.cmp .ult
  .w64) (.var 0) (.var 2) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64)
  (.var 23) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 53) (.var 0)
  (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext
  .w8 .w32) (.var 1) (.let2 (.cmp .slt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.call 170 [(.var
  77)] (.group [(.ret [(.imm 20)])] (.let2 (.add .w64) (.var 77) (.imm 520) (.load 8 (.var 0)
  (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 80) (.imm 336)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 83) (.imm 336)
  (.store 8 (.var 1) (.var 0) (.jump 0 [])))))) (.jump 0 []))))))) (.group [(.let2 (.add .w64)
  (.var 11) (.imm 1) (.jump 1 [(.var 0)]))] (.let1 .id (.var 7) (.let2 (.add .w64) (.var 60) (.var
  0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 (.sext .w8 .w32) (.var 1) (.let1 (.sext
  .w8 .w32) (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.call 66 [(.var 84),
  (.var 14), (.imm 4294967295), (.imm 0)] (.jump 0 [])) (.jump 0 []))))))))))))))))))))) (.group
  [(.group [(.let2 (.add .w64) (.var 67) (.imm 344) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0)
  (.imm 1) (.let2 (.add .w64) (.var 70) (.imm 344) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64)
  (.var 71) (.imm 1032) (.store 8 (.imm 1) (.var 0) (.ret [(.imm 1)]))))))))] (.let2 (.add .w64)
  (.var 67) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.call 27 [(.var 70)] (.call 29 [(.var 70), (.imm 0)] (.let2 (.add .w64) (.var 70) (.imm 336)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 73) (.imm 336)
  (.store 8 (.var 1) (.var 0) (.jump 0 [])))))))) (.jump 0 []))))))] (.let2 (.add .w64) (.var 67)
  (.imm 272) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 103
  [(.var 70), (.imm 0)] (.call 170 [(.var 70)] (.jump 0 []))) (.jump 0 []))))))))] (.jump 0 [(.imm
  0)]))))))))))))] (.group [(.jnz (.var 3) (.jump 1 [(.var 5), (.var 4), (.var 3), (.var 2), (.var
  1), (.var 0)]) (.jnz (.var 0) (.jump 1 [(.var 5), (.var 4), (.var 3), (.var 2), (.var 1), (.var
  0)]) (.group [(.jnz (.var 1) (.jump 2 [(.var 8), (.var 7), (.var 6), (.var 2), (.var 4), (.imm
  1)]) (.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.jump 2 [(.var 9), (.var
  8), (.var 7), (.var 3), (.var 5), (.imm 1)]) (.group [(.let2 (.lshr .w32) (.var 4) (.imm 1)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 48) (.var 0)
  (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.jump 3
  [(.var 18), (.var 8), (.var 16), (.var 12), (.var 7), (.imm 1)]) (.group [(.jnz (.var 1) (.jump
  4 [(.var 2), (.var 11), (.var 1), (.var 15), (.var 10), (.var 0)]) (.jnz (.var 0) (.jump 4
  [(.var 2), (.var 11), (.var 1), (.var 15), (.var 10), (.var 0)]) (.let2 (.cmp .eq .w64) (.var 2)
  (.imm 0) (.jnz (.var 0) (.jump 4 [(.var 3), (.var 12), (.var 2), (.var 16), (.var 11), (.imm
  1)]) (.let2 (.sub .w64) (.var 3) (.imm 1) (.jump 3 [(.var 0), (.var 13), (.var 3), (.var 17),
  (.var 12), (.var 2)]))))))] (.let2 .and (.var 1) (.imm 2147483648) (.let2 (.cmp .ne .w32) (.var
  0) (.imm 0) (.jnz (.var 0) (.let2 .and (.var 3) (.imm 2147483647) (.let2 (.cmp .eq .w32) (.var
  0) (.var 62) (.jnz (.var 0) (.jump 4 [(.var 22), (.var 12), (.imm 1), (.var 16), (.var 11),
  (.var 10)]) (.let2 (.lshr .w32) (.var 1) (.imm 1) (.let1 .id (.var 0) (.let2 (.cmp .uge .w64)
  (.var 0) (.var 77) (.jnz (.var 0) (.jump 4 [(.var 25), (.var 15), (.var 23), (.var 19), (.var
  14), (.imm 1)]) (.group [(.jump 1 [(.var 0), (.var 24), (.var 14)])] (.let1 .id (.var 2) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 62) (.var 0) (.load 4 (.var 0) (.let2
  (.cmp .ugt .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 .id (.var 7) (.let2 (.add .w64) (.var
  45) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 1) (.let1 .id (.var
  1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.var 14) (.let2 (.add
  .w64) (.var 52) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.group
  [(.let2 (.add .w64) (.var 40) (.imm 1) (.jump 1 [(.var 0)]))] (.let2 (.add .w64) (.var 95) (.imm
  272) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 95) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 98) (.imm 272) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 52) (.var 0) (.store 4 (.var 24) (.var 0) (.let2 (.add .w64) (.var 102) (.imm 272)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 105) (.imm 272)
  (.store 8 (.var 1) (.var 0) (.jump 0 []))))))))))) (.jump 0 [])))))))))) (.jump 0 [(.var
  37)]))))))))) (.jump 0 [(.var 30)]))))))))))))))) (.let1 .id (.var 3) (.let2 (.add .w64) (.var
  0) (.imm 3) (.let2 (.add .w64) (.var 77) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64)
  (.var 2) (.var 0) (.jnz (.var 0) (.jump 4 [(.var 25), (.var 15), (.var 23), (.var 19), (.var
  14), (.imm 1)]) (.let1 .id (.var 8) (.let2 (.add .w64) (.var 0) (.imm 2) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 36) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ult
  .w32) (.var 0) (.imm 3) (.jnz (.var 0) (.jump 4 [(.var 31), (.var 21), (.var 29), (.var 25),
  (.var 20), (.imm 1)]) (.let1 .id (.var 14) (.let2 (.add .w64) (.var 0) (.imm 3) (.let1 .id (.var
  3) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 90) (.imm 48) (.load 8 (.var 0)
  (.let2 (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.jump 4 [(.var 38), (.var 28), (.var
  36), (.var 32), (.var 27), (.imm 1)]) (.group [(.jump 1 [(.var 3), (.var 2), (.var 1)])] (.group
  [(.let2 (.cmp .ult .w32) (.var 0) (.var 10) (.jnz (.var 0) (.let1 .id (.var 24) (.let2 (.add
  .w64) (.var 0) (.imm 3) (.let1 .id (.var 3) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 54) (.var 0) (.load 4 (.var 0) (.group [(.let2
  (.add .w32) (.var 11) (.imm 1) (.jump 1 [(.var 3), (.var 0)]))] (.let2 (.cmp .ne .w32) (.var 0)
  (.var 40) (.jnz (.var 0) (.let2 (.cmp .eq .w32) (.var 1) (.var 90) (.jnz (.var 0) (.jump 2
  [(.var 11), (.imm 1), (.var 38), (.var 10)]) (.let2 (.lshr .w32) (.var 2) (.imm 1) (.let1 .id
  (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.var 105) (.jnz (.var 0) (.jump 2 [(.var 14), (.var
  51), (.imm 1), (.var 13)]) (.group [(.jump 1 [(.var 0), (.var 52), (.var 42)])] (.let1 .id (.var
  2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 90) (.var 0) (.load 4 (.var 0)
  (.let2 (.cmp .ugt .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 .id (.var 7) (.let2 (.add .w64)
  (.var 73) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 1) (.let1 .id
  (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.var 14) (.let2
  (.add .w64) (.var 80) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.group
  [(.let2 (.add .w64) (.var 29) (.imm 1) (.jump 1 [(.var 0)]))] (.let2 (.add .w64) (.var 123)
  (.imm 272) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var 0) (.var 123) (.jnz (.var 0) (.let2
  (.add .w64) (.var 126) (.imm 272) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 80) (.var 0) (.store 4 (.var 24) (.var 0) (.let2 (.add .w64) (.var 130) (.imm
  272) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 133) (.imm
  272) (.store 8 (.var 1) (.var 0) (.jump 0 []))))))))))) (.jump 0 [])))))))))) (.jump 0 [(.var
  26)]))))))))) (.jump 0 [(.var 19)])))))))))))))) (.jump 0 [(.var 10), (.var 47), (.var
  37)]))))))))))) (.jump 1 [(.var 2), (.var 39), (.var 29), (.var 1)])))] (.jump 0 [(.var 38),
  (.imm 0)])))))))))))))))))))))))))))))))))))] (.let2 (.cmp .eq .w64) (.var 9) (.imm 1) (.jnz
  (.var 0) (.let2 .xor (.var 2) (.imm 1) (.let2 (.cmp .ult .w64) (.var 10) (.var 64) (.jnz (.var
  0) (.let2 (.mul .w64) (.var 11) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.store 4 (.var
  3) (.var 0) (.let2 (.add .w64) (.var 13) (.imm 1) (.jump 0 [(.var 0), (.var 4), (.var 8)])))))
  (.jump 3 [(.var 12), (.var 11), (.var 10), (.var 6), (.var 1), (.imm 1)])))) (.jump 0 [(.var 9),
  (.var 6), (.var 3)])))))))] (.group [(.jnz (.imm 1) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0)
  (.jnz (.var 0) (.jump 1 [(.var 1), (.imm 1), (.imm 4294967295)]) (.let2 (.sub .w64) (.var 1)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0) (.load 4
  (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.let1 .id (.var 0) (.let2 (.cmp .uge .w64) (.var
  0) (.var 66) (.jnz (.var 0) (.jump 1 [(.var 6), (.imm 1), (.imm 4294967295)]) (.let1 .id (.var
  2) (.let2 (.add .w64) (.var 29) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 0) (.let1
  .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump
  1 [(.var 13), (.var 16), (.var 10)]) (.jump 0 [(.var 13)]))))))))))))))))))) (.jump 1 [(.var 0),
  (.var 1), (.imm 4294967295)]))] (.jump 0 [(.var 2)])))))] (.jump 0 [(.var 3), (.imm 0), (.var
  2), (.var 0), (.imm 4294967295), (.imm 0)])))))] (.let2 (.add .w64) (.var 50) (.imm 528) (.load
  8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.let2 (.add .w64) (.var 53)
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
  (.var 0) (.call 170 [(.var 87)] (.ret [(.imm 0)])) (.group [(.let2 (.add .w32) (.var 13) (.imm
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
  (.imm 0)])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem ok_185 : UTblOkAt cecRawMod cecSigs 0 185 (.leaf uf_185) :=
  utbl_leaf_of_kissat_src (localIdx := 0) Kissat.NvCdcl.mem_of_Analyze rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_analyze_core` (id 188, `Kissat.Src.Analyze[3]`). -/
@[expose] def uf_188 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 80) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 136)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 4) (.imm 112) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 6) (.imm 776) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 64) (.group [(.let2
  (.cmp .ult .w64) (.var 0) (.var 1) (.jnz (.var 0) (.let2 (.add .w64) (.var 1) (.imm 1) (.call
  182 [(.var 12)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.group [(.ret [(.imm
  20)])] (.let2 (.add .w64) (.var 14) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0)
  (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 17) (.imm 336) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 20) (.imm 336) (.store 8 (.var 1) (.var 0)
  (.jump 0 [])))))) (.jump 0 [])))))) (.let2 (.cmp .eq .w64) (.var 1) (.imm 1) (.jnz (.var 0)
  (.group [(.ret [(.imm 1)])] (.let2 (.add .w64) (.var 15) (.imm 520) (.load 8 (.var 0) (.let2
  (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 18) (.imm 336) (.load
  8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 21) (.imm 336) (.store
  8 (.var 1) (.var 0) (.jump 0 [])))))) (.jump 0 [])))))) (.let2 (.cmp .eq .w64) (.var 2) (.imm 2)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 16) (.imm 160) (.load 8 (.var 0)
  (.let2 (.cmp .eq .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.call 185 [(.var 19)] (.ret [(.var
  0)])) (.call 174 [(.var 19)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 20) (.jnz (.var 0) (.group
  [(.ret [(.imm 20)])] (.let2 (.add .w64) (.var 21) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .eq
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 24) (.imm 336) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 27) (.imm 336) (.store 8 (.var 1)
  (.var 0) (.jump 0 [])))))) (.jump 0 [])))))) (.let2 (.cmp .eq .w64) (.var 1) (.imm 0) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .eq .w64) (.var 2) (.imm 2) (.jnz (.var 0) (.group
  [(.jump 1 [(.var 11)])] (.let2 (.add .w64) (.var 23) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp
  .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 26) (.imm 336) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 29) (.imm 336) (.store 8
  (.var 1) (.var 0) (.call 83 [(.var 30)] (.group [(.call 186 [(.var 30), (.imm 0)] (.jump 1 []))]
  (.let2 (.add .w64) (.var 30) (.imm 776) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.group [(.jump 1 [])] (.let2 (.add .w64) (.var 33) (.imm 528) (.load 8 (.var
  0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 34) (.var 0) (.let2 (.add .w64)
  (.var 39) (.imm 536) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 3)
  (.let2 (.add .w64) (.var 42) (.imm 192) (.store 8 (.imm 1) (.var 0) (.jump 0 []))))))))))
  (.group [(.jump 1 [])] (.let2 (.add .w64) (.var 36) (.imm 528) (.load 8 (.var 0) (.let2 (.cmp
  .eq .w64) (.var 0) (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 39) (.imm 176) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 41) (.imm 48) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var
  2) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 44) (.imm 48) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 46) (.imm 176) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 2) (.var 0) (.let2 (.cmp
  .ult .w64) (.imm 3) (.var 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 48) (.var 0) (.let2 (.add .w64) (.var 53) (.imm 176)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 3) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 51) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 6) (.let2 (.add
  .w64) (.var 59) (.imm 192) (.store 8 (.imm 1) (.var 0) (.jump 0 []))))))))))))) (.jump 0
  [])))))))) (.jump 0 []))))))) (.jump 0 []))))))))))) (.jump 0 [])))))))))))) (.jump 0 []))))))
  (.call 180 [(.var 23)] (.group [(.group [(.call 184 [(.var 24), (.var 0)] (.group [(.ret [(.var
  0)])] (.let2 (.add .w64) (.var 25) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0)
  (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 28) (.imm 272) (.load 8 (.var 0) (.let2 (.cmp
  .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.call 170 [(.var 31)] (.jump 1 []))]
  (.let2 (.cmp .eq .w64) (.var 6) (.imm 1) (.jnz (.var 0) (.call 103 [(.var 32), (.imm 0)] (.jump
  0 [])) (.jump 0 [])))) (.jump 0 []))))) (.jump 0 [])))))))] (.let2 (.add .w64) (.var 24) (.imm
  520) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 29 [(.var
  27), (.var 3)] (.jump 0 [])) (.jump 0 []))))))] (.let2 (.add .w64) (.var 24) (.imm 520) (.load 8
  (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 187 [(.var 27)] (.call
  27 [(.var 27)] (.jump 0 []))) (.jump 0 [])))))))))))))))))))))))))) (.ret [(.imm 0)])))] (.jump
  0 [(.imm 0)])))))))))))

theorem ok_188 : UTblOkAt cecRawMod cecSigs 0 188 (.leaf uf_188) :=
  utbl_leaf_of_kissat_src (localIdx := 3) Kissat.NvCdcl.mem_of_Analyze rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_analyze` (id 189, `Kissat.Src.Analyze[4]`). -/
@[expose] def uf_189 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.group [(.let2 (.add .w64) (.var 3) (.imm 1024) (.store 8 (.imm 1) (.var 0)
  (.ret [(.imm 20)])))] (.let2 (.add .w64) (.var 3) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .eq
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 6) (.imm 336) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 9) (.imm 336) (.store 8 (.var 1)
  (.var 0) (.jump 0 [])))))) (.jump 0 [])))))) (.group [(.call 188 [(.var 3)] (.ret [(.var 0)]))]
  (.let2 (.add .w64) (.var 3) (.imm 520) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.call 93 [(.var 6)] (.jump 0 [])) (.jump 0 []))))))))))

theorem ok_189 : UTblOkAt cecRawMod cecSigs 0 189 (.leaf uf_189) :=
  utbl_leaf_of_kissat_src (localIdx := 4) Kissat.NvCdcl.mem_of_Analyze rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_lucky_order` (id 203, `Kissat.Src.Lucky[0]`). -/
@[expose] def uf_203 : UFlat :=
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

theorem ok_203 : UTblOkAt cecRawMod cecSigs 0 203 (.leaf uf_203) :=
  utbl_leaf_of_kissat_src (localIdx := 0) Kissat.NvCdcl.mem_of_Lucky rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_lucky_scan` (id 204, `Kissat.Src.Lucky[1]`). -/
@[expose] def uf_204 : UFlat :=
  (.let2 (.add .w64) (.var 2) (.imm 776) (.load 8 (.var 0) (.call 203 [(.var 4)] (.let2 (.add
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
  (.jnz (.var 0) (.call 70 [(.var 39), (.imm 0)] (.ret [(.imm 2)])) (.let2 (.add .w64) (.var 39)
  (.imm 168) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 42)
  (.imm 168) (.store 8 (.var 1) (.var 0) (.group [(.let2 (.add .w64) (.var 44) (.imm 160) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 47) (.imm 768) (.load 8
  (.var 0) (.let2 (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.call 70 [(.var 50), (.imm
  0)] (.ret [(.imm 0)])) (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 40) (.var
  0) (.let2 (.add .w64) (.var 52) (.imm 144) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0)
  (.store 4 (.var 0) (.var 3) (.let2 (.mul .w64) (.var 8) (.imm 4) (.let2 (.add .w64) (.var 43)
  (.var 0) (.store 4 (.var 13) (.var 0) (.let2 (.add .w64) (.var 57) (.imm 160) (.store 8 (.var
  11) (.var 0) (.call 67 [(.var 58), (.var 14), (.imm 4294967295)] (.call 123 [(.var 58)] (.let2
  (.cmp .eq .w64) (.var 0) (.imm 2) (.jnz (.var 0) (.call 70 [(.var 60), (.imm 0)] (.ret [(.imm
  2)])) (.group [(.jump 2 [])] (.let2 (.cmp .eq .w64) (.var 1) (.imm 1) (.jnz (.var 0) (.group
  [(.jump 1 [(.var 0)])] (.let2 (.add .w64) (.var 61) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp
  .ugt .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.let2 (.add .w64) (.var 64) (.imm 160) (.load 8
  (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.call 70 [(.var 67), (.var 0)] (.let2 (.add .w64)
  (.var 67) (.imm 168) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.call 70 [(.var 70), (.imm 0)] (.ret [(.imm 2)])) (.let2 (.add .w64) (.var 70) (.imm 168)
  (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 73) (.imm 168)
  (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 74) (.imm 160) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 77) (.imm 768) (.load 8 (.var 0) (.let2
  (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.call 70 [(.var 80), (.imm 0)] (.ret [(.imm
  0)])) (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 70) (.var 0) (.let2 (.add
  .w64) (.var 82) (.imm 144) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0)
  (.var 3) (.let2 (.mul .w64) (.var 8) (.imm 4) (.let2 (.add .w64) (.var 73) (.var 0) (.let2 .xor
  (.var 43) (.imm 1) (.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 88) (.imm 160) (.store 8
  (.var 12) (.var 0) (.let2 .xor (.var 45) (.imm 1) (.call 67 [(.var 90), (.var 0), (.imm
  4294967295)] (.call 123 [(.var 90)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 2) (.jnz (.var 0)
  (.call 70 [(.var 92), (.imm 0)] (.ret [(.imm 2)])) (.let2 (.cmp .eq .w64) (.var 1) (.imm 1)
  (.jnz (.var 0) (.call 70 [(.var 93), (.imm 0)] (.ret [(.imm 0)])) (.jump 0 [(.var
  16)])))))))))))))))))))))))))))))))))))))))) (.call 189 [(.var 64)] (.let2 (.cmp .eq .w64) (.var
  0) (.imm 20) (.jnz (.var 0) (.ret [(.imm 20)]) (.let2 (.cmp .ne .w64) (.var 1) (.imm 1) (.jnz
  (.var 0) (.call 70 [(.var 67), (.imm 0)] (.ret [(.imm 2)])) (.call 123 [(.var 67)] (.let2 (.cmp
  .eq .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.let2 (.add .w64) (.var 69) (.imm 1024) (.store 8
  (.imm 1) (.var 0) (.ret [(.imm 20)]))) (.let2 (.cmp .eq .w64) (.var 1) (.imm 2) (.jnz (.var 0)
  (.call 70 [(.var 70), (.imm 0)] (.ret [(.imm 2)])) (.jump 0 [(.var 23)])))))))))))))))) (.jump 0
  [(.var 14)]))))))))))))))))))))))))))] (.jnz (.var 42) (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.shl .w64) (.var 22) (.var 0) (.let1 (.trunc .w32) (.var 0) (.jump 0 [(.var 0)])))) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 22) (.var 0) (.let1 (.trunc .w32) (.var 0)
  (.let2 .or (.var 0) (.imm 1) (.jump 0 [(.var 0)])))))))))))))))) (.jump 0 [])))))))))) (.jump 0
  []))))))) (.jump 0 []))))))))] (.jnz (.var 15) (.jump 0 [(.var 1)]) (.let2 (.sub .w64) (.var 12)
  (.imm 1) (.let2 (.sub .w64) (.var 0) (.var 2) (.jump 0 [(.var 0)]))))) (.ret [(.imm 10)])))]
  (.jump 0 [(.imm 0)])))))))))))))))

theorem ok_204 : UTblOkAt cecRawMod cecSigs 0 204 (.leaf uf_204) :=
  utbl_leaf_of_kissat_src (localIdx := 1) Kissat.NvCdcl.mem_of_Lucky rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_lucky_polar` (id 205, `Kissat.Src.Lucky[2]`). -/
@[expose] def uf_205 : UFlat :=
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
  (.group [(.let1 (.trunc .w32) (.var 3) (.call 42 [(.var 21), (.var 0)] (.let1 .id (.var 0)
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

theorem ok_205 : UTblOkAt cecRawMod cecSigs 0 205 (.leaf uf_205) :=
  utbl_leaf_of_kissat_src (localIdx := 2) Kissat.NvCdcl.mem_of_Lucky rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kissat_lucky` (id 206, `Kissat.Src.Lucky[3]`). -/
@[expose] def uf_206 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 1024) (.load 8 (.var 0) (.let2 (.cmp .ne .w64) (.var 0) (.imm
  0) (.jnz (.var 0) (.let2 (.add .w64) (.var 3) (.imm 520) (.store 8 (.imm 0) (.var 0) (.ret
  [(.imm 20)]))) (.group [(.group [(.let2 (.add .w64) (.var 3) (.imm 520) (.store 8 (.imm 1) (.var
  0) (.call 205 [(.var 4)] (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.cmp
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
  8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 70 [(.var 35), (.imm
  0)] (.let2 (.add .w64) (.var 35) (.imm 520) (.store 8 (.imm 0) (.var 0) (.ret [(.imm 2)]))))
  (.let2 (.add .w64) (.var 35) (.imm 168) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1)
  (.let2 (.add .w64) (.var 38) (.imm 168) (.store 8 (.var 1) (.var 0) (.group [(.let2 (.add .w64)
  (.var 40) (.imm 160) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64)
  (.var 43) (.imm 768) (.load 8 (.var 0) (.let2 (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0)
  (.call 70 [(.var 46), (.imm 0)] (.let2 (.add .w64) (.var 46) (.imm 520) (.store 8 (.imm 0) (.var
  0) (.ret [(.imm 0)])))) (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64) (.var 34) (.var
  0) (.let2 (.add .w64) (.var 48) (.imm 144) (.load 8 (.var 0) (.let1 (.trunc .w32) (.var 0)
  (.store 4 (.var 0) (.var 3) (.let2 (.mul .w64) (.var 8) (.imm 4) (.let2 (.add .w64) (.var 37)
  (.var 0) (.store 4 (.var 13) (.var 0) (.let2 (.add .w64) (.var 53) (.imm 160) (.store 8 (.var
  11) (.var 0) (.call 67 [(.var 54), (.var 14), (.imm 4294967295)] (.call 123 [(.var 54)] (.let2
  (.cmp .eq .w64) (.var 0) (.imm 2) (.jnz (.var 0) (.call 70 [(.var 56), (.imm 0)] (.let2 (.add
  .w64) (.var 56) (.imm 520) (.store 8 (.imm 0) (.var 0) (.ret [(.imm 2)])))) (.let2 (.cmp .eq
  .w64) (.var 1) (.imm 1) (.jnz (.var 0) (.call 70 [(.var 57), (.imm 0)] (.let2 (.add .w64) (.var
  57) (.imm 520) (.store 8 (.imm 0) (.var 0) (.ret [(.imm 0)])))) (.jump 1
  [])))))))))))))))))))))))))] (.jnz (.var 32) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl
  .w64) (.var 24) (.var 0) (.let1 (.trunc .w32) (.var 0) (.jump 0 [(.var 0)])))) (.let1 (.sext
  .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 24) (.var 0) (.let1 (.trunc .w32) (.var 0) (.let2
  .or (.var 0) (.imm 1) (.jump 0 [(.var 0)])))))))))))))))) (.jump 0 [])))))))))) (.jump 0
  [])))))))) (.let2 (.add .w64) (.var 19) (.imm 520) (.store 8 (.imm 0) (.var 0) (.ret [(.imm
  10)])))))))] (.jump 0 [(.imm 0)]))))))))))) (.call 204 [(.var 6), (.imm 0), (.imm 1)] (.group
  [(.group [(.group [(.let2 (.add .w64) (.var 10) (.imm 520) (.store 8 (.imm 0) (.var 0) (.ret
  [(.var 1)])))] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 204 [(.var 10),
  (.imm 1), (.imm 0)] (.jump 0 [(.var 0)])) (.jump 0 [(.var 1)]))))] (.let2 (.cmp .eq .w64) (.var
  0) (.imm 0) (.jnz (.var 0) (.call 204 [(.var 9), (.imm 0), (.imm 0)] (.jump 0 [(.var 0)]))
  (.jump 0 [(.var 1)]))))] (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 204
  [(.var 8), (.imm 1), (.imm 1)] (.jump 0 [(.var 0)])) (.jump 0 [(.var 1)]))))))))))] (.let2 (.add
  .w64) (.var 3) (.imm 152) (.load 8 (.var 0) (.let2 (.add .w64) (.var 5) (.imm 144) (.load 8
  (.var 0) (.let2 (.cmp .ult .w64) (.var 2) (.var 0) (.jnz (.var 0) (.call 123 [(.var 8)] (.let2
  (.cmp .eq .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.let2 (.add .w64) (.var 10) (.imm 1024)
  (.store 8 (.imm 1) (.var 0) (.let2 (.add .w64) (.var 11) (.imm 520) (.store 8 (.imm 0) (.var 0)
  (.ret [(.imm 20)]))))) (.let2 (.cmp .eq .w64) (.var 1) (.imm 2) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 11) (.imm 520) (.store 8 (.imm 0) (.var 0) (.ret [(.imm 2)]))) (.jump 0 []))))))
  (.jump 0 []))))))))] (.let2 (.add .w64) (.var 3) (.imm 160) (.load 8 (.var 0) (.let2 (.cmp .ugt
  .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 70 [(.var 6), (.imm 0)] (.jump 0 [])) (.jump 0
  []))))))))))

theorem ok_206 : UTblOkAt cecRawMod cecSigs 0 206 (.leaf uf_206) :=
  utbl_leaf_of_kissat_src (localIdx := 3) Kissat.NvCdcl.mem_of_Lucky rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kitten_max_vars` (id 297, `Kissat.Src.Kitten[0]`). -/
@[expose] def uf_297 : UFlat :=
  (.let2 (.cmp .ult .w64) (.var 0) (.imm 24576) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .uge
  .w64) (.var 1) (.imm 524288) (.jnz (.var 0) (.ret [(.imm 8192)]) (.let2 (.sub .w64) (.var 2)
  (.imm 1312) (.let2D .udiv (.var 0) (.imm 45) (.let2 .and (.var 0) (.imm 18446744073709551552)
  (.let2 (.cmp .ult .w64) (.var 0) (.imm 512) (.jnz (.var 0) (.ret [(.imm 512)]) (.let2 (.cmp .ugt
  .w64) (.var 1) (.imm 8192) (.jnz (.var 0) (.ret [(.imm 8192)]) (.ret [(.var 2)]))))))))))))

theorem ok_297 : UTblOkAt cecRawMod cecSigs 0 297 (.leaf uf_297) :=
  utbl_leaf_of_kissat_src (localIdx := 0) Kissat.NvCdcl.mem_of_Kitten rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kitten_add_ticks` (id 298, `Kissat.Src.Kitten[1]`). -/
@[expose] def uf_298 : UFlat :=
  (.let1 .id (.imm 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0)
  (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.sub .w64) (.imm 4294967295) (.var 0) (.let1 .id
  (.imm 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.group
  [(.store 4 (.var 0) (.var 1) (.ret []))] (.let2 (.cmp .uge .w64) (.var 9) (.var 3) (.jnz (.var
  0) (.jump 0 [(.imm 4294967295)]) (.let2 (.add .w64) (.var 5) (.var 10) (.let1 (.trunc .w32)
  (.var 0) (.jump 0 [(.var 0)])))))))))))))))

theorem ok_298 : UTblOkAt cecRawMod cecSigs 0 298 (.leaf uf_298) :=
  utbl_leaf_of_kissat_src (localIdx := 1) Kissat.NvCdcl.mem_of_Kitten rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kitten_init` (id 299, `Kissat.Src.Kitten[2]`). -/
@[expose] def uf_299 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 928) (.load 8 (.var 0) (.call 297 [(.var 0)] (.let1 (.trunc
  .w32) (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret []) (.let2 (.cmp
  .ugt .w32) (.var 5) (.var 1) (.jnz (.var 0) (.ret []) (.group [(.group [(.group [(.let2 (.shl
  .w32) (.var 0) (.imm 3) (.let2 (.shl .w32) (.var 5) (.imm 2) (.group [(.let2 (.add .w64) (.var
  12) (.imm 432) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 33) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.load 4 (.var 0) (.let2 (.shl .w32) (.var 13)
  (.imm 1) (.let2 (.add .w32) (.imm 1280) (.var 0) (.let2 (.add .w64) (.var 20) (.imm 920) (.load
  8 (.var 0) (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2)
  (.var 0) (.let1 .id (.imm 21) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2)
  (.var 0) (.load 4 (.var 0) (.group [(.group [(.let2 (.cmp .ult .w32) (.var 0) (.imm 32) (.jnz
  (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 9)
  (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w32) (.var 4) (.imm 1) (.jump 0 [(.var
  0)])))))) (.let1 .id (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 9)
  (.var 0) (.store 4 (.var 34) (.var 0) (.let1 .id (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 12) (.var 0) (.store 4 (.var 37) (.var 0) (.let1 .id (.imm 12) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.store 4 (.imm 16384) (.var
  0) (.let1 .id (.imm 26) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 18) (.var
  0) (.store 4 (.imm 4294967295) (.var 0) (.let1 .id (.imm 21) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 21) (.var 0) (.store 4 (.var 38) (.var 0) (.let1 .id (.imm 22)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0) (.let2 (.mul .w32)
  (.var 45) (.imm 3) (.store 4 (.var 0) (.var 1) (.let1 .id (.imm 23) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.store 4 (.var 42) (.var 0) (.let1 .id (.imm 14)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.let2 (.add .w64)
  (.var 57) (.imm 928) (.load 8 (.var 0) (.let2 (.add .w32) (.var 39) (.imm 32) (.let2 (.mul .w32)
  (.imm 15) (.var 51) (.let2 (.add .w32) (.var 1) (.var 0) (.let2 (.lshr .w32) (.var 53) (.imm 1)
  (.let2 (.add .w32) (.var 1) (.var 0) (.let2 (.mul .w32) (.imm 6) (.var 52) (.let2 (.add .w32)
  (.var 1) (.var 0) (.let1 .id (.var 0) (.let2 (.sub .w64) (.var 8) (.var 0) (.let1 (.trunc .w32)
  (.var 0) (.store 4 (.var 0) (.var 12) (.group [(.let1 .id (.imm 32) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 46) (.var 0) (.let2 (.add .w32) (.imm 32) (.var 63) (.let1 .id
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 50) (.var 0) (.let2 (.mul
  .w32) (.imm 2) (.var 67) (.let2 (.add .w32) (.imm 32) (.var 0) (.let1 .id (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 55) (.var 0) (.let2 (.mul .w32) (.imm 3) (.var
  72) (.let2 (.add .w32) (.imm 32) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 60) (.var 0) (.let2 (.mul .w32) (.imm 4) (.var 77) (.let2 (.add
  .w32) (.imm 32) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 65) (.var 0) (.let2 (.mul .w32) (.imm 6) (.var 82) (.let2 (.add .w32) (.imm 32)
  (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 70)
  (.var 0) (.group [(.let2 (.mul .w32) (.imm 10) (.var 88) (.let2 (.add .w32) (.imm 32) (.var 0)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 76) (.var 0)
  (.let2 (.mul .w32) (.imm 10) (.var 93) (.let2 (.add .w32) (.imm 32) (.var 0) (.let2 (.lshr .w32)
  (.var 95) (.imm 1) (.let2 (.add .w32) (.var 1) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 83) (.var 0) (.let2 (.shl .w32) (.var 100) (.imm 1)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0)
  (.let2 (.shl .w32) (.var 101) (.imm 2) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 3) (.var 0) (.let1 .id (.var 105) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 2) (.var 0) (.let1 .id (.var 108) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 2) (.var 0) (.let2 (.shl .w32) (.var 93) (.imm 1) (.group [(.let2 (.cmp
  .ult .w32) (.var 0) (.var 1) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.add .w64) (.var 25)
  (.var 0) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.let2 (.add .w32) (.var 4)
  (.imm 1) (.jump 0 [(.var 0)])))))) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 3) (.jnz
  (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 21)
  (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w32) (.var 4) (.imm 1) (.jump 0
  [(.var 0)])))))) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 5) (.jnz (.var 0) (.let1 .id
  (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.store 4
  (.imm 4294967295) (.var 0) (.let2 (.add .w32) (.var 4) (.imm 1) (.jump 0 [(.var 0)])))))) (.let1
  (.sext .w32 .w64) (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 118)
  (.var 0) (.store 4 (.imm 0) (.var 0) (.group [(.ret [])] (.let2 (.cmp .eq .w32) (.var 132) (.var
  124) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 33) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 122) (.var 0) (.store 4 (.imm 0) (.var 0) (.jump 0 []))))) (.group
  [(.jump 1 [])] (.let2 (.cmp .ne .w32) (.var 105) (.var 125) (.jnz (.var 0) (.let1 (.sext .w32
  .w64) (.imm 33) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 123) (.var 0)
  (.store 4 (.imm 4294967295) (.var 0) (.jump 0 []))))) (.group [(.jump 1 [])] (.let2 (.cmp .ult
  .w32) (.var 117) (.var 134) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 33) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 124) (.var 0) (.store 4 (.var 138) (.var 0) (.jump 0
  []))))) (.jump 0 []))))))))))))))))] (.jump 0 [(.imm 0)]))))] (.jump 0 [(.imm 0)]))))] (.jump 0
  [(.imm 0)])))))))))))))))))))))))))))))] (.let2 (.cmp .ugt .w32) (.var 66) (.imm 0) (.jnz (.var
  0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 68) (.jnz (.var 0) (.let1 .id (.var 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 29) (.var 0) (.store 4 (.imm 0) (.var 0)
  (.let2 (.add .w32) (.var 4) (.imm 1) (.jump 0 [(.var 0)])))))) (.group [(.let2 (.cmp .ult .w32)
  (.var 0) (.var 70) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 27) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w32)
  (.var 4) (.imm 1) (.jump 0 [(.var 0)])))))) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 72)
  (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  9) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w32) (.var 4) (.imm 1) (.jump 0 [(.var
  0)])))))) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 74) (.jnz (.var 0) (.let1 .id (.var 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 16) (.var 0) (.let2 (.add .w32)
  (.var 4) (.imm 1) (.store 4 (.var 0) (.var 1) (.let2 (.add .w32) (.var 5) (.imm 1) (.jump 0
  [(.var 0)]))))))) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 26) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.group [(.let2 (.cmp .ult
  .w32) (.var 0) (.var 79) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 31) (.var 0) (.let2 (.sub .w32) (.var 4) (.imm 1) (.store 4 (.var 0)
  (.var 1) (.let2 (.add .w32) (.var 5) (.imm 1) (.jump 0 [(.var 0)]))))))) (.group [(.let2 (.cmp
  .ult .w32) (.var 0) (.var 81) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.let2 (.add .w32) (.var 4) (.imm 1) (.store 4
  (.var 0) (.var 1) (.let2 (.add .w32) (.var 5) (.imm 1) (.jump 0 [(.var 0)]))))))) (.group
  [(.jump 7 [(.var 1)])] (.let2 (.cmp .ugt .w32) (.var 111) (.imm 0) (.jnz (.var 0) (.let2 (.sub
  .w32) (.var 112) (.imm 1) (.let2 (.cmp .ult .w32) (.var 0) (.var 84) (.jnz (.var 0) (.let2 (.sub
  .w32) (.var 114) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 32) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.jump 0 [])))))) (.jump 0 []))))
  (.jump 0 []))))))] (.jump 0 [(.imm 0)]))))] (.jump 0 [(.imm 1)]))))))))] (.jump 0 [(.imm
  0)]))))] (.jump 0 [(.imm 0)]))))] (.jump 0 [(.imm 0)]))))] (.jump 0 [(.imm 0)])) (.jump 0 [(.var
  66)])))))))))))))))))))))))))))))))] (.let2 (.cmp .eq .w32) (.var 68) (.imm 0) (.jnz (.var 0)
  (.let1 .id (.imm 7) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 47) (.var 0)
  (.store 4 (.imm 4294967295) (.var 0) (.let1 .id (.imm 8) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 50) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let1 .id (.imm 9)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 53) (.var 0) (.store 4 (.imm
  4294967295) (.var 0) (.jump 0 []))))))))))))) (.let1 .id (.imm 7) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 47) (.var 0) (.store 4 (.imm 0) (.var 0) (.let1 .id (.imm 8)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 50) (.var 0) (.let2 (.sub .w32)
  (.var 75) (.imm 1) (.store 4 (.var 0) (.var 1) (.let1 .id (.imm 9) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 54) (.var 0) (.let2 (.sub .w32) (.var 79) (.imm 1) (.store 4
  (.var 0) (.var 1) (.let1 .id (.imm 10) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 58) (.var 0) (.store 4 (.var 83) (.var 0) (.jump 0
  [])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))] (.jump 0 [(.imm 0)]))]
  (.let2 (.cmp .eq .w32) (.var 28) (.var 20) (.jnz (.var 0) (.let2 (.cmp .eq .w32) (.var 1) (.var
  21) (.jnz (.var 0) (.let2 (.cmp .ult .w32) (.var 13) (.var 22) (.jnz (.var 0) (.jump 0 [(.var
  14)]) (.jump 0 [(.var 31)]))) (.jump 0 [(.var 30)]))) (.jump 0 [(.var 29)])))))))))))))))))))))]
  (.let2 (.cmp .ugt .w32) (.var 1) (.var 0) (.jnz (.var 0) (.jump 0 [(.var 1)]) (.jump 0 [(.var
  2)]))))))] (.let2 (.cmp .ugt .w32) (.var 0) (.var 3) (.jnz (.var 0) (.jump 0 [(.var 4)]) (.jump
  0 [(.var 1)]))))] (.let2 (.cmp .ult .w32) (.var 0) (.var 7) (.jnz (.var 0) (.let2 (.cmp .ult
  .w32) (.var 1) (.var 4) (.jnz (.var 0) (.let2 (.shl .w32) (.var 2) (.imm 1) (.jump 1 [(.var
  0)])) (.jump 0 []))) (.jump 0 []))))] (.jump 0 [(.imm 256)]))))))))))

theorem ok_299 : UTblOkAt cecRawMod cecSigs 0 299 (.leaf uf_299) :=
  utbl_leaf_of_kissat_src (localIdx := 2) Kissat.NvCdcl.mem_of_Kitten rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kitten_watch_clause` (id 300, `Kissat.Src.Kitten[3]`). -/
@[expose] def uf_300 : UFlat :=
  (.let1 .id (.imm 21) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 5) (.var 0)
  (.load 4 (.var 0) (.let1 .id (.imm 23) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 9) (.var 0) (.load 4 (.var 0) (.let2 (.mul .w32) (.imm 10) (.var 4) (.let2 (.add .w32)
  (.imm 32) (.var 0) (.let2 (.lshr .w32) (.var 6) (.imm 1) (.let2 (.add .w32) (.var 1) (.var 0)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0)
  (.let2 (.shl .w32) (.var 11) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 3) (.var 0) (.let2 (.shl .w32) (.var 11) (.imm 2) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0) (.let1 .id (.var 15)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.let1 .id (.var 18)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.group [(.let2 (.shl
  .w32) (.var 32) (.imm 1) (.let2 .or (.var 0) (.imm 1) (.let2 (.shl .w32) (.var 1) (.imm 1)
  (.let2 (.shl .w32) (.var 1) (.imm 1) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 17) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w32)
  (.var 4) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 21) (.var 0) (.let2 .or (.var 41) (.var 11) (.store 4 (.var 0) (.var 1) (.group [(.let1
  .id (.var 43) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.store
  4 (.var 14) (.var 0) (.let1 .id (.var 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 28) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w32) (.var 14) (.imm
  1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var
  0) (.let2 .or (.var 53) (.var 22) (.store 4 (.var 0) (.var 1) (.group [(.let1 .id (.var 53)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 26) (.var 0) (.store 4 (.var 24)
  (.var 0) (.ret [])))))] (.let1 .id (.var 53) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 26) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295)
  (.jnz (.var 0) (.let1 .id (.var 58) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 45) (.var 0) (.store 4 (.var 29) (.var 0) (.jump 0 []))))) (.let1 .id (.var 58) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.load 4 (.var 0) (.let2
  (.shl .w32) (.var 0) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 46) (.var 0) (.store 4 (.var 34) (.var 0) (.jump 0
  [])))))))))))))))))))))))))))))))] (.let1 .id (.var 43) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 15) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm
  4294967295) (.jnz (.var 0) (.let1 .id (.var 48) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 34) (.var 0) (.store 4 (.var 19) (.var 0) (.jump 0 []))))) (.let1 .id (.var
  48) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0) (.load 4 (.var 0)
  (.let2 (.shl .w32) (.var 0) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 35) (.var 0) (.store 4 (.var 24) (.var 0) (.jump 0
  [])))))))))))))))))))))))))))))))] (.let1 .id (.var 31) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 5) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 16383) (.let2
  (.cmp .eq .w32) (.var 0) (.imm 2) (.jnz (.var 0) (.jump 0 [(.imm 2147483648)]) (.jump 0 [(.imm
  0)]))))))))))))))))))))))))))))))))))))))

theorem ok_300 : UTblOkAt cecRawMod cecSigs 0 300 (.leaf uf_300) :=
  utbl_leaf_of_kissat_src (localIdx := 3) Kissat.NvCdcl.mem_of_Kitten rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kitten_assign` (id 301, `Kissat.Src.Kitten[4]`). -/
@[expose] def uf_301 : UFlat :=
  (.let1 .id (.imm 21) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 4) (.var 0)
  (.load 4 (.var 0) (.let1 .id (.imm 23) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 8) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 9) (.imm 1) (.let1 .id (.imm 4)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 13) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.imm 32) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0)
  (.let2 (.add .w32) (.imm 32) (.var 12) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 21) (.var 0) (.let2 (.mul .w32) (.imm 5) (.var 16) (.let2 (.add .w32)
  (.imm 32) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 26) (.var 0) (.let2 (.mul .w32) (.imm 6) (.var 21) (.let2 (.add .w32) (.imm 32) (.var 0)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0)
  (.let2 (.mul .w32) (.imm 10) (.var 26) (.let2 (.add .w32) (.imm 32) (.var 0) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 36) (.var 0) (.let1 .id (.imm 2)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 39) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 40) (.let2 (.add .w64) (.var 5) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1
  (.var 0) (.var 1) (.let2 .xor (.var 43) (.imm 1) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 9)
  (.var 0) (.let1 (.trunc .w8) (.imm 2) (.store 1 (.var 0) (.var 1) (.let1 .id (.var 37) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.store 4 (.var 10) (.var 0)
  (.group [(.let1 .id (.var 41) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32)
  (.var 0) (.store 4 (.var 3) (.var 0) (.let1 .id (.var 40) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 30) (.var 0) (.store 4 (.var 57) (.var 0) (.let1 .id (.imm 4) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 60) (.var 0) (.let2 (.add .w32) (.var 46)
  (.imm 1) (.store 4 (.var 0) (.var 1) (.group [(.let1 .id (.var 51) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 55) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 36) (.var 0) (.group [(.store 4 (.var 0)
  (.var 1) (.ret []))] (.let2 .and (.var 68) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0)
  (.jnz (.var 0) (.let2 .or (.var 5) (.imm 1) (.jump 0 [(.var 0)])) (.let1 (.not .w32) (.imm 1)
  (.let2 .and (.var 6) (.var 0) (.jump 0 [(.var 0)]))))))))))))))] (.let1 .id (.imm 5) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 64) (.var 0) (.load 4 (.var 0) (.let2
  (.cmp .ugt .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 .id (.imm 5) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 69) (.var 0) (.let1 .id (.imm 5) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 72) (.var 0) (.load 4 (.var 0) (.let2 (.sub .w32) (.var 0)
  (.imm 1) (.store 4 (.var 0) (.var 5) (.jump 0 [])))))))))) (.jump 0 [])))))))))))))))))))))]
  (.let2 (.cmp .eq .w32) (.var 10) (.imm 0) (.jnz (.var 0) (.let2 (.cmp .ne .w32) (.var 50) (.imm
  4294967295) (.jnz (.var 0) (.let2 (.mul .w32) (.imm 12) (.var 47) (.let2 (.add .w32) (.imm 32)
  (.var 0) (.let2 (.lshr .w32) (.var 49) (.imm 1) (.let2 (.add .w32) (.var 1) (.var 0) (.let2
  (.shl .w32) (.var 47) (.imm 2) (.let2 (.add .w32) (.var 1) (.var 0) (.let1 .id (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 61) (.var 0) (.let1 .id (.var 52) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.let1 .id (.var 55) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.let2 (.mul .w32) (.imm 3)
  (.var 62) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 3)
  (.var 0) (.let1 .id (.var 70) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 9)
  (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [(.var 0)])] (.let2 .and (.var 0) (.imm 16383)
  (.let2 (.cmp .ugt .w32) (.var 0) (.imm 1) (.jnz (.var 0) (.let1 .id (.imm 1) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 80) (.var 0) (.load 4 (.var 0) (.let1 .id (.imm 13)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 84) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.imm 14) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 88) (.var 0)
  (.load 4 (.var 0) (.let2 .and (.var 14) (.imm 16383) (.let1 .id (.var 89) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.load 4 (.var 0) (.group [(.jump 1
  [(.var 0)])] (.let2 (.cmp .ult .w32) (.var 13) (.var 85) (.jnz (.var 0) (.let2 (.add .w32) (.var
  10) (.var 5) (.let2 (.add .w32) (.var 0) (.imm 1) (.let2 (.cmp .ule .w32) (.var 0) (.var 8)
  (.jnz (.var 0) (.let2 (.add .w32) (.var 13) (.imm 0) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0) (.store 4 (.var 101) (.var 0) (.let2
  (.add .w32) (.imm 0) (.imm 1) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 15) (.jnz (.var 0)
  (.let2 (.add .w32) (.var 12) (.var 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 38) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.add .w32) (.var 7)
  (.imm 1) (.jump 1 [(.var 1), (.var 0)]))] (.let2 (.cmp .ne .w32) (.var 0) (.var 111) (.jnz (.var
  0) (.let2 (.lshr .w32) (.var 1) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 94) (.var 0) (.load 4 (.var 0) (.group [(.jump 1 [(.var 0)])] (.let2
  (.cmp .ne .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let2 (.add .w32) (.var 33) (.var 14)
  (.let2 (.add .w32) (.var 0) (.imm 1) (.let2 (.cmp .ult .w32) (.var 0) (.var 31) (.jnz (.var 0)
  (.let2 (.add .w32) (.var 36) (.var 17) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 53) (.var 0) (.store 4 (.var 8) (.var 0) (.let2 (.add .w32) (.var 21)
  (.imm 1) (.jump 0 [(.var 0)]))))))) (.jump 0 [(.var 17)]))))) (.jump 0 [(.var 14)])))))))))
  (.jump 0 [(.var 8)]))))))))) (.let2 (.add .w32) (.var 21) (.var 2) (.let1 .id (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 38) (.var 0) (.store 4 (.var 110) (.var
  0) (.let1 .id (.var 29) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 51) (.var
  0) (.let2 (.add .w32) (.var 28) (.var 9) (.store 4 (.var 0) (.var 1) (.group [(.let1 .id (.var
  34) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 53) (.var 0) (.let2 .or (.imm
  1) (.imm 16384) (.let2 (.shl .w32) (.var 4) (.imm 16) (.let2 .or (.var 1) (.var 0) (.store 4
  (.var 0) (.var 3) (.let1 .id (.imm 13) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 124) (.var 0) (.let2 (.add .w32) (.var 39) (.var 20) (.let2 (.add .w32) (.var 0) (.imm 1)
  (.store 4 (.var 0) (.var 2) (.let1 .id (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 129) (.var 0) (.let2 (.add .w32) (.var 48) (.imm 1) (.store 4 (.var 0) (.var
  1) (.call 298 [(.var 131), (.imm 1)] (.let1 .id (.var 121) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 68) (.var 0) (.let2 (.shl .w32) (.var 128) (.imm 1) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0) (.let1 .id (.imm 29)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 140) (.var 0) (.load 4 (.var 0)
  (.group [(.jump 3 [(.var 60)])] (.let2 (.cmp .ult .w32) (.var 0) (.var 136) (.jnz (.var 0)
  (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 7) (.var 0)
  (.store 4 (.var 64) (.var 0) (.let1 .id (.imm 29) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 148) (.var 0) (.let2 (.add .w32) (.var 7) (.imm 1) (.store 4 (.var 0) (.var 1)
  (.jump 0 [])))))))))) (.jump 0 []))))))))))))))))))))))))))))))))))] (.let2 (.cmp .ugt .w32)
  (.var 10) (.imm 65535) (.jnz (.var 0) (.jump 0 [(.imm 65535)]) (.jump 0 [(.var
  11)]))))))))))))))))] (.jump 0 [(.var 0), (.imm 0)])))))))) (.jump 0 [(.var 97)]))))) (.jump 0
  [(.var 94)]))))))))))))))))))))) (.jump 0 [(.var 76)])))))))))))))))))))))))))))) (.jump 0
  [(.var 51)]))) (.jump 0 [(.var 50)]))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem ok_301 : UTblOkAt cecRawMod cecSigs 0 301 (.leaf uf_301) :=
  utbl_leaf_of_kissat_src (localIdx := 4) Kissat.NvCdcl.mem_of_Kitten rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kitten_add_clause` (id 302, `Kissat.Src.Kitten[5]`). -/
@[expose] def uf_302 : UFlat :=
  (.let2 (.add .w64) (.var 2) (.imm 432) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 33)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.load 4 (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  6) (.var 0) (.load 4 (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 13) (.jnz (.var 0)
  (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0)
  (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 0) (.imm 1) (.let2 (.add .w32) (.var 0) (.imm 1)
  (.group [(.group [(.let2 (.add .w32) (.var 9) (.imm 1) (.jump 2 [(.var 1), (.var 2), (.var
  0)]))] (.let2 (.cmp .ne .w32) (.var 10) (.imm 4294967295) (.jnz (.var 0) (.let2 (.cmp .ugt .w32)
  (.var 2) (.var 11) (.jnz (.var 0) (.jump 0 [(.var 3)]) (.jump 0 [(.var 12)]))) (.jump 0 [(.var
  11)]))))] (.let2 (.cmp .ugt .w32) (.var 0) (.var 8) (.jnz (.var 0) (.jump 0 [(.var 1)]) (.jump 0
  [(.var 9)])))))))))) (.let1 (.sext .w32 .w64) (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 14) (.var 0) (.store 4 (.var 5) (.var 0) (.group [(.let2 (.add .w64)
  (.var 19) (.imm 928) (.load 8 (.var 0) (.call 297 [(.var 0)] (.let1 (.trunc .w32) (.var 0)
  (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64)
  (.var 24) (.imm 920) (.load 8 (.var 0) (.let2 (.shl .w32) (.var 3) (.imm 1) (.let2 (.add .w32)
  (.imm 1280) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 4) (.var 0) (.let1 .id (.imm 21) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 2) (.var 0) (.load 4 (.var 0) (.let1 .id (.imm 23) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 6) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 37) (.imm 0)
  (.jnz (.var 0) (.let1 .id (.imm 6) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  11) (.var 0) (.store 4 (.imm 1) (.var 0) (.call 298 [(.var 12), (.imm 1)] (.ret [(.imm 1)]))))))
  (.let2 (.cmp .eq .w32) (.var 38) (.imm 1) (.jnz (.var 0) (.let1 .id (.imm 1) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0) (.load 4 (.var 0) (.let1 .id (.imm 13)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 16) (.var 0) (.load 4 (.var 0)
  (.let2 (.cmp .uge .w32) (.var 4) (.var 10) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w32)
  (.var 1) (.imm 1) (.let1 .id (.imm 14) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 22) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32) (.var 4) (.var 0) (.jnz (.var 0)
  (.ret [(.imm 0)]) (.let2 (.mul .w32) (.imm 12) (.var 21) (.let2 (.add .w32) (.imm 32) (.var 0)
  (.let2 (.lshr .w32) (.var 23) (.imm 1) (.let2 (.add .w32) (.var 1) (.var 0) (.let2 (.shl .w32)
  (.var 21) (.imm 2) (.let2 (.add .w32) (.var 1) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 33) (.var 0) (.let1 .id (.var 26) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.let1 .id (.var 29) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.let2 (.shl .w32) (.var 36) (.imm 1)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0)
  (.let1 .id (.var 36) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0)
  (.let2 (.mul .w32) (.imm 3) (.var 43) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 3) (.var 0) (.let1 .id (.var 33) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 2) (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 86) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 4)
  (.let1 .id (.imm 13) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 60) (.var 0)
  (.let2 (.add .w32) (.var 43) (.imm 1) (.store 4 (.var 0) (.var 1) (.let1 .id (.var 48) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0) (.store 4 (.var 47) (.var 0)
  (.let1 .id (.var 51) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 30) (.var 0)
  (.store 4 (.imm 1) (.var 0) (.let1 .id (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 70) (.var 0) (.let2 (.add .w32) (.var 57) (.imm 1) (.store 4 (.var 0) (.var 1)
  (.call 298 [(.var 72), (.imm 1)] (.let1 .id (.imm 29) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 74) (.var 0) (.load 4 (.var 0) (.group [(.ret [(.imm 1)])] (.let2 (.cmp
  .ult .w32) (.var 0) (.var 72) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 35) (.var 0) (.store 4 (.var 66) (.var 0) (.let1 .id (.imm 29)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 82) (.var 0) (.let2 (.add .w32)
  (.var 7) (.imm 1) (.store 4 (.var 0) (.var 1) (.jump 0 [])))))))))) (.jump 0
  [])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.let1 .id
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0) (.load 4
  (.var 0) (.let1 .id (.imm 13) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 16)
  (.var 0) (.load 4 (.var 0) (.let2 (.cmp .uge .w32) (.var 4) (.var 10) (.jnz (.var 0) (.ret
  [(.imm 0)]) (.let2 (.cmp .ugt .w32) (.var 48) (.imm 16383) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let2 (.add .w32) (.var 2) (.var 49) (.let1 .id (.imm 14) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 23) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ugt .w32) (.var 4) (.var
  0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.mul .w32) (.imm 12) (.var 22) (.let2 (.add .w32)
  (.imm 32) (.var 0) (.let2 (.lshr .w32) (.var 24) (.imm 1) (.let2 (.add .w32) (.var 1) (.var 0)
  (.let2 (.shl .w32) (.var 22) (.imm 2) (.let2 (.add .w32) (.var 1) (.var 0) (.let1 .id (.var 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 34) (.var 0) (.let1 .id (.var 27)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.let1 .id (.var 30)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.let2 (.mul .w32)
  (.imm 3) (.var 37) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 3) (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 75) (.jnz (.var 0) (.let2
  (.add .w32) (.var 29) (.var 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 5) (.var 0) (.let1 .id (.var 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 83) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 4) (.let2 (.add .w32)
  (.var 9) (.imm 1) (.jump 0 [(.var 0)]))))))))))) (.let1 .id (.imm 13) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 49) (.var 0) (.let2 (.add .w32) (.var 32) (.var 79) (.store
  4 (.var 0) (.var 1) (.let1 .id (.var 37) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 18) (.var 0) (.store 4 (.var 36) (.var 0) (.let1 .id (.var 40) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0) (.store 4 (.var 86) (.var 0) (.let1 .id (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 59) (.var 0) (.let2 (.add .w32)
  (.var 46) (.imm 1) (.store 4 (.var 0) (.var 1) (.call 298 [(.var 61), (.imm 1)] (.let1 (.sext
  .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 93) (.var 0)
  (.load 4 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 97) (.var 0) (.load 4 (.var 0) (.call 300 [(.var 69), (.var 55), (.var 4),
  (.var 0)] (.ret [(.imm 1)])))))))))))))))))))))))))))))))] (.jump 0 [(.imm
  0)])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))] (.let2 (.cmp .ne .w32)
  (.var 6) (.imm 4294967295) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 33) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0) (.store 4 (.var 10) (.var 0) (.jump 0
  []))))) (.jump 0 []))))))))))] (.jump 0 [(.var 4), (.var 0), (.imm 0)]))))))))))))

theorem ok_302 : UTblOkAt cecRawMod cecSigs 0 302 (.leaf uf_302) :=
  utbl_leaf_of_kissat_src (localIdx := 5) Kissat.NvCdcl.mem_of_Kitten rfl rfl (by t_kernel_rfl)

/-- `UFlat` for `kitten_propagate` (id 305, `Kissat.Src.Kitten[8]`). -/
@[expose] def uf_305 : UFlat :=
  (.let1 .id (.imm 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0)
  (.load 4 (.var 0) (.let1 .id (.imm 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 6) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .uge .w32) (.var 4) (.var 0) (.jnz (.var 0)
  (.ret [(.imm 4294967295)]) (.let1 .id (.imm 21) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 11) (.var 0) (.load 4 (.var 0) (.let2 (.mul .w32) (.imm 5) (.var 0) (.let2 (.add
  .w32) (.imm 32) (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 17) (.var 0) (.let1 .id (.var 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 2) (.var 0) (.let2 (.lshr .w32) (.var 8) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0) (.group [(.let2 (.cmp .uge .w32)
  (.var 1) (.var 19) (.jnz (.var 0) (.let1 .id (.imm 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 30) (.var 0) (.store 4 (.var 5) (.var 0) (.let1 .id (.imm 11) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 33) (.var 0) (.load 4 (.var 0) (.let1 .id (.var
  0) (.let2 (.sub .w64) (.imm 4294967295) (.var 0) (.let1 .id (.imm 11) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 39) (.var 0) (.group [(.store 4 (.var 0) (.var 1) (.ret [(.imm
  4294967295)]))] (.let2 (.cmp .uge .w64) (.var 13) (.var 3) (.jnz (.var 0) (.jump 0 [(.imm
  4294967295)]) (.let2 (.add .w64) (.var 5) (.var 14) (.let1 (.trunc .w32) (.var 0) (.jump 0 [(.var
  0)]))))))))))))))))))) (.let1 .id (.imm 23) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 30) (.var 0) (.load 4 (.var 0) (.let2 (.shl .w32) (.var 19) (.imm 1) (.let1 .id (.var
  0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 10) (.var 0) (.let2 (.shl .w32)
  (.var 4) (.imm 2) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 3) (.var 0) (.let1 .id (.var 8) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 2) (.var 0) (.let1 .id (.var 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 2) (.var 0) (.let2 (.mul .w32) (.imm 3) (.var 33) (.let1 .id (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0) (.group [(.let2 (.cmp .ult .w32) (.var 2)
  (.var 1) (.jnz (.var 0) (.let1 .id (.var 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 38) (.var 0) (.load 4 (.var 0) (.let2 (.add .w32) (.var 7) (.imm 1) (.let2 .xor (.var
  1) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 37)
  (.var 0) (.load 4 (.var 0) (.group [(.let2 (.cmp .ne .w32) (.var 0) (.imm 4294967295) (.jnz (.var
  0) (.let2 (.shl .w32) (.var 1) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 37) (.var 0) (.load 4 (.var 0) (.let2 (.add .w32) (.var 4) (.imm 1)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 42) (.var 0)
  (.load 4 (.var 0) (.let2 (.add .w64) (.var 13) (.imm 1) (.let2 .and (.var 1) (.imm 2147483647)
  (.let1 .id (.var 0) (.let2 (.add .w64) (.var 62) (.var 0) (.load 1 (.var 0) (.let1 (.trunc .w8)
  (.imm 1) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz
  (.var 0) (.jump 0 [(.var 24), (.var 23), (.var 8), (.var 20), (.var 14)]) (.let2 (.lshr .w32)
  (.var 20) (.imm 1) (.let2 .and (.var 10) (.imm 2147483648) (.let2 (.cmp .ne .w32) (.var 0) (.imm
  0) (.jnz (.var 0) (.let1 (.trunc .w8) (.imm 2) (.let1 .id (.var 8) (.let1 .id (.var 1) (.let2
  (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.group [(.let2 (.cmp .ne .w32) (.var 0) (.imm
  4294967295) (.jnz (.var 0) (.let2 (.add .w64) (.var 2) (.imm 1) (.let2 (.shl .w32) (.var 2) (.imm
  1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 67) (.var 0)
  (.load 4 (.var 0) (.jump 0 [(.var 5), (.var 0)]))))))) (.let1 .id (.imm 3) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 101) (.var 0) (.store 4 (.var 43) (.var 0) (.let1 .id
  (.imm 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 104) (.var 0) (.store 4
  (.var 40) (.var 0) (.let1 .id (.imm 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 107) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 4)
  (.let2 (.lshr .w64) (.var 14) (.var 0) (.let2 (.add .w64) (.var 46) (.var 0) (.let2 (.add .w64)
  (.var 0) (.imm 1) (.let2 (.sub .w64) (.imm 4294967295) (.var 4) (.let1 .id (.imm 11) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 117) (.var 0) (.group [(.store 4 (.var 0) (.var
  1) (.ret [(.var 29)]))] (.let2 (.cmp .uge .w64) (.var 4) (.var 3) (.jnz (.var 0) (.jump 0 [(.imm
  4294967295)]) (.let2 (.add .w64) (.var 9) (.var 5) (.let1 (.trunc .w32) (.var 0) (.jump 0 [(.var
  0)])))))))))))))))))))))))))))))] (.jump 0 [(.var 15), (.var 21)])) (.group [(.jump 1 [(.var 0),
  (.var 31), (.var 16), (.var 28), (.var 22)])] (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 12)
  (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.imm 2)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 102) (.var 0) (.load 4 (.var 0)
  (.group [(.jump 1 [(.var 0)])] (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 .id
  (.imm 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 107) (.var 0) (.store 4
  (.var 43) (.var 0) (.call 301 [(.var 108), (.var 26), (.var 18)] (.let1 .id (.imm 4) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 110) (.var 0) (.load 4 (.var 0) (.jump 0 [(.var
  0)])))))))))) (.let1 .id (.imm 21) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  107) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 27) (.imm 1) (.let1 .id (.var 28)
  (.let2 (.add .w64) (.var 90) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1)
  (.let2 .xor (.var 31) (.imm 1) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 94) (.var 0) (.let1
  (.trunc .w8) (.imm 2) (.store 1 (.var 0) (.var 1) (.let2 (.add .w32) (.imm 32) (.var 7) (.let1
  .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 120) (.var 0) (.store
  4 (.var 17) (.var 0) (.let2 (.add .w32) (.imm 32) (.var 12) (.let2 (.add .w32) (.var 0) (.var 12)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 125) (.var 0)
  (.store 4 (.var 36) (.var 0) (.let1 .id (.var 61) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 110) (.var 0) (.store 4 (.var 47) (.var 0) (.let2 (.add .w32) (.var 64) (.imm
  1) (.let1 .id (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 132) (.var
  0) (.load 4 (.var 0) (.group [(.let1 .id (.var 25) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 118) (.var 0) (.let1 .id (.var 27) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 2) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 31) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0) (.group [(.store 4 (.var 0) (.var 1) (.jump 2
  [(.var 15)]))] (.let2 .and (.var 62) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let2 .or (.var 5) (.imm 1) (.jump 0 [(.var 0)])) (.let1 (.not .w32) (.imm 1) (.let2
  .and (.var 6) (.var 0) (.jump 0 [(.var 0)])))))))))))))))))] (.let2 (.cmp .ugt .w32) (.var 0)
  (.imm 0) (.jnz (.var 0) (.let1 .id (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 137) (.var 0) (.let2 (.sub .w32) (.var 4) (.imm 1) (.store 4 (.var 0) (.var 1) (.jump
  0 [])))))) (.jump 0 []))))))))))))))))))))))))))))))))))))))))))))) (.jump 0 [(.var
  35)])))))))))))) (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 54) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 48) (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.load 4 (.var 0) (.let1 (.sext .w32 .w64) (.imm
  1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0) (.load 4 (.var 0)
  (.let2 .xor (.var 4) (.var 0) (.let2 .xor (.var 0) (.var 48) (.let2 (.add .w64) (.var 43) (.imm
  1) (.let1 .id (.var 1) (.let2 (.add .w64) (.var 90) (.var 0) (.load 1 (.var 0) (.let1 (.trunc
  .w8) (.imm 1) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0)
  (.jnz (.var 0) (.let2 (.add .w32) (.var 46) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 84) (.var 0) (.store 4 (.var 12) (.var 0) (.jump 0 [(.var
  56), (.var 11), (.var 40), (.var 52), (.var 46)])))))) (.let1 .id (.var 27) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 76) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0)
  (.imm 16383) (.group [(.let2 (.cmp .ne .w32) (.var 1) (.imm 4294967295) (.jnz (.var 0) (.let1
  (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 29)
  (.var 0) (.store 4 (.var 20) (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.store 4 (.var 7) (.var 0) (.let1 .id (.var 8)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 35) (.var 0) (.store 4 (.var 75)
  (.var 0) (.group [(.group [(.let1 .id (.var 64) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 101) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w32) (.var 67) (.imm
  1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 105) (.var
  0) (.store 4 (.var 33) (.var 0) (.group [(.let1 .id (.var 17) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 98) (.var 0) (.store 4 (.var 76) (.var 0) (.jump 4 [(.var 80), (.var
  35), (.var 64), (.var 77), (.var 70)])))))] (.let1 .id (.var 17) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 98) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0)
  (.imm 4294967295) (.jnz (.var 0) (.let1 .id (.var 22) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 124) (.var 0) (.store 4 (.var 81) (.var 0) (.jump 0 []))))) (.let1 .id (.var
  22) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 103) (.var 0) (.load 4 (.var 0)
  (.let2 (.shl .w32) (.var 0) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 118) (.var 0) (.store 4 (.var 86) (.var 0) (.jump 0
  []))))))))))))))))))))))))))] (.let2 (.cmp .eq .w32) (.var 60) (.imm 4294967295) (.jnz (.var 0)
  (.let1 .id (.var 76) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 92) (.var 0)
  (.store 4 (.var 71) (.var 0) (.jump 0 []))))) (.jump 0 []))))] (.let2 (.cmp .eq .w32) (.var 67)
  (.imm 4294967295) (.jnz (.var 0) (.let1 .id (.var 76) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 113) (.var 0) (.store 4 (.var 64) (.var 0) (.jump 0 []))))) (.let2 (.shl .w32)
  (.var 68) (.imm 1) (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 103) (.var 0) (.store 4 (.var 65) (.var 0) (.jump 0 []))))))))))))))))))))) (.let1 (.trunc
  .w8) (.imm 2) (.let1 .id (.var 14) (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0)
  (.jnz (.var 0) (.group [(.let2 (.cmp .ne .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let2
  (.add .w64) (.var 2) (.imm 1) (.let2 (.shl .w32) (.var 2) (.imm 1) (.let1 .id (.var 0) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 101) (.var 0) (.load 4 (.var 0) (.jump 0
  [(.var 5), (.var 0)]))))))) (.let1 .id (.imm 3) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 135) (.var 0) (.store 4 (.var 77) (.var 0) (.let1 .id (.imm 4) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 138) (.var 0) (.store 4 (.var 74) (.var 0) (.let1 .id
  (.imm 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 141) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 4) (.let2 (.lshr .w64) (.var 14)
  (.var 0) (.let2 (.add .w64) (.var 36) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.sub
  .w64) (.imm 4294967295) (.var 4) (.let1 .id (.imm 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 151) (.var 0) (.group [(.store 4 (.var 0) (.var 1) (.ret [(.var 63)]))] (.let2
  (.cmp .uge .w64) (.var 4) (.var 3) (.jnz (.var 0) (.jump 0 [(.imm 4294967295)]) (.let2 (.add
  .w64) (.var 9) (.var 5) (.let1 (.trunc .w32) (.var 0) (.jump 0 [(.var
  0)])))))))))))))))))))))))))))))] (.jump 0 [(.var 49), (.var 55)])) (.group [(.jump 2 [(.var 0),
  (.var 21), (.var 50), (.var 62), (.var 56)])] (.let1 (.trunc .w8) (.imm 0) (.let1 .id (.var 18)
  (.let1 .id (.var 1) (.let2 (.cmp .eq .w32) (.var 1) (.var 0) (.jnz (.var 0) (.let1 .id (.imm 2)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 136) (.var 0) (.load 4 (.var 0)
  (.group [(.jump 1 [(.var 0)])] (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 .id
  (.imm 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 141) (.var 0) (.store 4
  (.var 77) (.var 0) (.call 301 [(.var 142), (.var 33), (.var 52)] (.let1 .id (.imm 4) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 144) (.var 0) (.load 4 (.var 0) (.jump 0 [(.var
  0)])))))))))) (.let1 .id (.imm 21) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  141) (.var 0) (.load 4 (.var 0) (.let2 (.lshr .w32) (.var 34) (.imm 1) (.let1 .id (.var 35)
  (.let2 (.add .w64) (.var 124) (.var 0) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1)
  (.let2 .xor (.var 38) (.imm 1) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 128) (.var 0) (.let1
  (.trunc .w8) (.imm 2) (.store 1 (.var 0) (.var 1) (.let2 (.add .w32) (.imm 32) (.var 7) (.let1
  .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 154) (.var 0) (.store
  4 (.var 17) (.var 0) (.let2 (.add .w32) (.imm 32) (.var 12) (.let2 (.add .w32) (.var 0) (.var 12)
  (.let1 .id (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 159) (.var 0)
  (.store 4 (.var 70) (.var 0) (.let1 .id (.var 95) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 144) (.var 0) (.store 4 (.var 54) (.var 0) (.let2 (.add .w32) (.var 98) (.imm
  1) (.let1 .id (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 166) (.var
  0) (.load 4 (.var 0) (.group [(.let1 .id (.var 25) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 152) (.var 0) (.let1 .id (.var 27) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 2) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 31) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0) (.group [(.store 4 (.var 0) (.var 1) (.jump 2
  [(.var 15)]))] (.let2 .and (.var 69) (.imm 1) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let2 .or (.var 5) (.imm 1) (.jump 0 [(.var 0)])) (.let1 (.not .w32) (.imm 1) (.let2
  .and (.var 6) (.var 0) (.jump 0 [(.var 0)])))))))))))))))))] (.let2 (.cmp .ugt .w32) (.var 0)
  (.imm 0) (.jnz (.var 0) (.let1 .id (.imm 5) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 171) (.var 0) (.let2 (.sub .w32) (.var 4) (.imm 1) (.store 4 (.var 0) (.var 1) (.jump
  0 [])))))) (.jump 0 []))))))))))))))))))))))))))))))))))))))))))))) (.jump 0 [(.var
  69)]))))))))))))))] (.group [(.let2 (.cmp .ult .w32) (.var 0) (.var 1) (.jnz (.var 0) (.let1 .id
  (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 108) (.var 0) (.load 1 (.var 0) (.let1
  (.trunc .w8) (.imm 2) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2 (.cmp .ne .w32) (.var 1)
  (.var 0) (.jnz (.var 0) (.jump 1 [(.var 12), (.var 12), (.var 7)]) (.let2 (.add .w32) (.var 12)
  (.imm 1) (.jump 0 [(.var 0)])))))))))))))) (.jump 1 [(.var 1), (.imm 4294967295), (.imm 0)])))]
  (.jump 0 [(.imm 2)])))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.let1 (.sext .w32
  .w64) (.imm 4) (.let2 (.lshr .w64) (.var 4) (.var 0) (.let2 (.add .w64) (.var 6) (.var 0) (.let2
  (.add .w64) (.var 0) (.imm 1) (.jump 1 [(.var 15), (.var 9), (.var 0)])))))))] (.jump 0 [(.var
  12), (.var 11), (.imm 0), (.imm 4294967295), (.var 0)])))))))))))) (.let1 .id (.imm 3) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 56) (.var 0) (.store 4 (.var 6) (.var 0)
  (.let1 .id (.imm 4) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 59) (.var 0)
  (.store 4 (.var 8) (.var 0) (.let1 .id (.imm 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 62) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.sub .w64) (.imm
  4294967295) (.var 0) (.let1 .id (.imm 11) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 68) (.var 0) (.group [(.store 4 (.var 0) (.var 1) (.ret [(.imm 4294967295)]))] (.let2 (.cmp
  .uge .w64) (.var 16) (.var 3) (.jnz (.var 0) (.jump 0 [(.imm 4294967295)]) (.let2 (.add .w64)
  (.var 5) (.var 17) (.let1 (.trunc .w32) (.var 0) (.jump 0 [(.var 0)])))))))))))))))))))))))))]
  (.jump 0 [(.var 24), (.var 42), (.var 23)]))))))))))))))))))))))))))] (.group [(.let2 (.cmp .ult
  .w32) (.var 1) (.var 19) (.jnz (.var 0) (.let1 .id (.var 2) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 12) (.var 0) (.load 4 (.var 0) (.let2 .xor (.var 0) (.imm 1) (.let1 .id
  (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 10) (.var 0) (.load 4
  (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.jump 1 [(.var 12),
  (.var 11)]) (.let2 (.add .w32) (.var 12) (.imm 1) (.let2 (.add .w64) (.var 12) (.imm 1) (.jump 0
  [(.var 1), (.var 0)])))))))))))))) (.jump 1 [(.var 2), (.var 1)])))] (.jump 0 [(.var 21), (.imm
  0)])))))))))))))))))))))))))))))

theorem ok_305 : UTblOkAt cecRawMod cecSigs 0 305 (.leaf uf_305) :=
  utbl_leaf_of_kissat_src (localIdx := 8) Kissat.NvCdcl.mem_of_Kitten rfl rfl (by t_kernel_rfl)

end

end LeanQbe.T.Examples.Cec.NvTier2
