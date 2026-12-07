module

import LeanQbe.T.PrintC
import LeanQbe.T.Examples.UnionFindProg
import LeanQbe.T.Examples.BignumProg
import LeanQbe.T.Examples.ChaChaProg
import LeanQbe.T.Examples.LratBytesProg
import LeanQbe.T.Legal
import LeanQbeTest.T.Common.EmitKit
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Examples.UnionFindProg
meta import LeanQbe.T.Examples.BignumProg
meta import LeanQbe.T.Examples.ChaChaProg
meta import LeanQbe.T.Examples.LratBytesProg
meta import LeanQbe.T.Legal
meta import LeanQbeTest.T.Common.EmitKit

/-!
# C99 & Header Code-Generation Tests for `LeanQbe.T.PrintC`

Unit checks and standalone C99 + `.h` generator for external UBSan/ASan/differential execution:
1. Identifier mangling (`baseMangle`, `buildSymMap`), C string escaping (`escapeCString`),
   type encoding (`ppTyEnc`, `ppTy`, `ppRetTy`), and duplicate-symbol rejection.
2. Pre- and post-`Legal` edge-case functions (`coreEdgeFns`, `extPreFns`), `UnionFind`,
   `LratBytes`, `Bignum`, `ChaCha`, and `ppTModule`/`ppTHeader` extern declarations.
3. `runGenerate` / `main`: emits standalone wrapping-safe `.c` translation units and matching
   C99/C++20 `extern "C"` `.h` headers.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.PrintCTest

open LeanQbe.T
open LeanQbe.T.PrintC
open LeanQbeTest.T.Common.EmitKit

private def let1 {V : Ty → Type} {L : List Ty → Type} {rs sig : List Ty} {r : Ty}
    (c : OpCode sig [r]) (args : Tup (Arg V) sig) (k : V r → Expr V L rs) : Expr V L rs :=
  .let_ { code := c, args := args } (fun (v, _) => k v)

private def let2 {V : Ty → Type} {L : List Ty → Type} {rs sig : List Ty} {r1 r2 : Ty}
    (c : OpCode sig [r1, r2]) (args : Tup (Arg V) sig)
    (k : V r1 → V r2 → Expr V L rs) : Expr V L rs :=
  .let_ { code := c, args := args } (fun (v1, v2, _) => k v1 v2)

-- Pure Lean unit checks for PrintC naming, headers, escaping, and types
#guard baseMangle "union" == "fn_union"
#guard baseMangle "restrict" == "fn_restrict"
#guard baseMangle "auto" == "fn_auto"
#guard baseMangle "class" == "fn_class"
#guard baseMangle "main" == "fn_main"
#guard baseMangle "memcpy" == "fn_memcpy"
#guard baseMangle "tqbe_foo" == "fn_tqbe_foo"
#guard baseMangle "v0" == "fn_v0"
#guard baseMangle "s3" == "fn_s3"
#guard baseMangle "p12" == "fn_p12"
#guard baseMangle "b3_p0" == "fn_b3_p0"
#guard baseMangle "L_7" == "fn_L_7"
#guard baseMangle "_priv" == "fn__priv"
#guard baseMangle "123abc" == "fn_123abc"
#guard baseMangle "" == "fn_empty"
#guard baseMangle "foo.bar" == "foo_bar"
#guard escapeCString "a\"b\\c\nd\te\x01" == "a\\\"b\\\\c\\nd\\te\\001"
#guard escapeCString "ext\x01abc\x017" == "ext\\001abc\\0017"
#guard escapeCString "café€" == "caf\\303\\251\\342\\202\\254"

#guard ppTy .bool == "bool"
#guard ppTy (Ty.bits 0) == "tqbe_bits_0_t"
#guard ppTy (Ty.bits 4) == "uint8_t"
#guard ppTy i8 == "uint8_t"
#guard ppTy (Ty.bits 12) == "uint16_t"
#guard ppTy i32 == "uint32_t"
#guard ppTy i64 == "uint64_t"
#guard ppTy (Ty.bits 128) == "tqbe_bits_128_t"
#guard ppTy (Ty.float .h) == "tqbe_f16_t"
#guard ppTy (Ty.float .s) == "float"
#guard ppTy (Ty.float .d) == "double"
#guard ppTy (Ty.float .q) == "tqbe_f128_t"
#guard ppRetTy [] == "void"
#guard ppRetTy [i64] == "uint64_t"
#guard ppRetTy [i32, .bool] == "tqbe_ret_u32_b_t"
#guard ppTyEnc (.pair (.pair .bool i8) (Ty.bits 32)) !=
  ppTyEnc (.pair .bool (.pair i8 (Ty.bits 32)))

private def mkTrivialFn (name : Sym) : Fn where
  name := name
  as := []
  rs := [i64]
  body := fun _ _ _ => .ret (.imm 0#64, PUnit.unit)

#guard (ppModule [mkTrivialFn "dup", mkTrivialFn "dup"]).isOk == false
#guard (ppHeader [mkTrivialFn "dup", mkTrivialFn "dup"]).isOk == false

#guard match buildSymMap [mkTrivialFn "foo.bar", mkTrivialFn "foo_bar",
    mkTrivialFn "foo_bar_2"] with
  | .ok m => m "foo.bar" == "foo_bar" && m "foo_bar" == "foo_bar_2" &&
      m "foo_bar_2" == "foo_bar_2_2"
  | .error _ => false

def fnBoolEdge : Fn where
  name := "bool_edge"
  as := [.bool, .bool]
  rs := [.bool, .bool, .bool, .bool, .bool, .bool]
  body := fun _ _ (a, b, _) =>
    let1 (.cmp .slt .bool) (.var a, .var b, PUnit.unit) fun slt =>
    let1 (.cmp .sle .bool) (.var a, .var b, PUnit.unit) fun sle =>
    let1 (.cmp .sgt .bool) (.var a, .var b, PUnit.unit) fun sgt =>
    let1 (.cmp .ult .bool) (.var a, .var b, PUnit.unit) fun ult =>
    let1 (.add .bool) (.var a, .var b, PUnit.unit) fun xorAdd =>
    let1 (.shl .bool) (.var a, .var b, PUnit.unit) fun shlKeep =>
      .ret (.var slt, .var sle, .var sgt, .var ult, .var xorAdd, .var shlKeep, PUnit.unit)

def fnDivEdge : Fn where
  name := "div_edge"
  as := [i64, i64, Ty.bits 4]
  rs := [i64, i64, Ty.bits 4, i64]
  body := fun _ _ (a, b, mode, _) =>
    let1 (.cmp .eq (Ty.bits 4)) (.var mode, .imm 0#4, PUnit.unit) fun isSafe =>
    .jnz (.var isSafe)
      (let1 (.sdiv0 64) (.var a, .var b, PUnit.unit) fun sd0 =>
       let1 (.udiv0 64) (.var a, .var b, PUnit.unit) fun ud0 =>
       let1 (.sdiv0 4) (.imm 8#4, .imm 15#4, PUnit.unit) fun sdiv4MinNeg1 =>
       let1 (.srem 64) (.imm 0xFFFFFFFFFFFFFFF9#64, .imm 3#64, PUnit.unit) fun sr =>
         .ret (.var sd0, .var ud0, .var sdiv4MinNeg1, .var sr, PUnit.unit))
      (let1 (.cmp .eq (Ty.bits 4)) (.var mode, .imm 1#4, PUnit.unit) fun isSdivUb =>
       .jnz (.var isSdivUb)
         (let1 (.sdiv 64) (.var a, .var b, PUnit.unit) fun r =>
           .ret (.var r, .imm 0#64, .imm 0#4, .imm 0#64, PUnit.unit))
         (let1 (.cmp .eq (Ty.bits 4)) (.var mode, .imm 2#4, PUnit.unit) fun isSremUb =>
          .jnz (.var isSremUb)
            (let1 (.srem 64) (.var a, .var b, PUnit.unit) fun r =>
              .ret (.var r, .imm 0#64, .imm 0#4, .imm 0#64, PUnit.unit))
            (let1 (.udiv 64) (.var a, .var b, PUnit.unit) fun r =>
              .ret (.var r, .imm 0#64, .imm 0#4, .imm 0#64, PUnit.unit))))

def fnShiftEdge : Fn where
  name := "shift_edge"
  as := [i64, i64]
  rs := [i64, i64, i64, i64, i64, i64, i64]
  body := fun _ _ (x, s, _) =>
    let1 (.shl i64) (.var x, .var s, PUnit.unit) fun v1 =>
    let1 (.lshr i64) (.var x, .var s, PUnit.unit) fun v2 =>
    let1 (.ashr i64) (.var x, .var s, PUnit.unit) fun v3 =>
    let1 (.rotl i64) (.var x, .var s, PUnit.unit) fun v4 =>
    let1 (.rotr i64) (.var x, .var s, PUnit.unit) fun v5 =>
    let1 (.fshl 64) (.var x, .imm 0x0123456789ABCDEF#64, .var s, PUnit.unit) fun v6 =>
    let1 (.fshr 64) (.imm 0xFEDCBA9876543210#64, .var x, .var s, PUnit.unit) fun v7 =>
      .ret (.var v1, .var v2, .var v3, .var v4, .var v5, .var v6, .var v7, PUnit.unit)

def fnPairEdge : Fn where
  name := "pair_edge"
  as := [i64, i64]
  rs := [.pair .bool i8, .pair .bool .bool, .pair i8 i8, .pair .bool .bool, .pair i16 i16]
  body := fun _ _ (addr1, addr2, _) =>
    .store (t := .pair .bool i8) (.imm (true, 0xAA#8)) (.var addr1) <|
    .store (t := .pair .bool .bool) (.imm (true, false)) (.var addr2) <|
    .load (.pair .bool i8) (.var addr1) fun loaded1 =>
    .load (.pair .bool .bool) (.var addr2) fun loaded2 =>
    let1 (.add (.pair i8 i8)) (.imm (0xFF#8, 0#8), .imm (1#8, 0#8), PUnit.unit) fun pAdd =>
    let1 (.cmp .slt (.pair i8 i8)) (.imm (0xFF#8, 1#8), .imm (0#8, 2#8), PUnit.unit) fun pCmp =>
    let1 (.bswap (.pair i16 i16)) (.imm (0x1234#16, 0x5678#16), PUnit.unit) fun pSwap =>
      .ret (.var loaded1, .var loaded2, .var pAdd, .var pCmp, .var pSwap, PUnit.unit)

def fnJnzHlt : Fn where
  name := "jnz_hlt"
  as := [.bool, i64]
  rs := [i64]
  body := fun _ _ (c, x, _) =>
    .jnz (.var c)
      (let1 (.add i64) (.var x, .imm 42#64, PUnit.unit) fun res => .ret (.var res, PUnit.unit))
      .hlt

def fnMemUbEdge : Fn where
  name := "mem_ub_edge"
  as := [.bool, i64]
  rs := [.bool]
  body := fun _ _ (doLoad, addr, _) =>
    .jnz (.var doLoad)
      (.load .bool (.var addr) fun b => .ret (.var b, PUnit.unit))
      (.store (t := i64) (.imm 99#64) (.var addr) <| .ret (.imm false, PUnit.unit))

def fnWideBitOps : Fn where
  name := "wide_bit_ops"
  as := [i64, i64, .bool]
  rs := [i64, .bool, i64, .bool, i64, i64, i64, i64, i64, i64, i64, i64]
  body := fun _ _ (a, b, c, _) =>
    let2 (.addc 64) (.var a, .var b, .var c, PUnit.unit) fun addS addC =>
    let2 (.subb 64) (.var a, .var b, .var c, PUnit.unit) fun subD subB =>
    let2 (.umulw 64) (.var a, .var b, PUnit.unit) fun uLo uHi =>
    let2 (.smulw 64) (.var a, .var b, PUnit.unit) fun sLo sHi =>
    let1 (.clz 64) (.var a, PUnit.unit) fun clzV =>
    let1 (.ctz 64) (.var a, PUnit.unit) fun ctzV =>
    let1 (.cls 64) (.var a, PUnit.unit) fun clsV =>
    let1 (.popcnt 64) (.var a, PUnit.unit) fun popV =>
      .ret (.var addS, .var addC, .var subD, .var subB, .var uLo, .var uHi, .var sLo, .var sHi,
            .var clzV, .var ctzV, .var clsV, .var popV, PUnit.unit)

def fnParallelSwapAndDead : Fn where
  name := "fib_swap"
  as := [i64]
  rs := [i64]
  body := fun _ _ (n, _) =>
    let1 (.copy i64) (.imm 123#64, PUnit.unit) fun _unused =>
    .group (sig := [[i64, i64, i64], [i64]])
      (fun (lblLoop, lblDead, _) =>
        .cons (fun (k, a, b, _) =>
          let1 (.cmp .eq i64) (.var k, .imm 0#64, PUnit.unit) fun done =>
          .jnz (.var done)
            (.ret (.var a, PUnit.unit))
            (let1 (.sub i64) (.var k, .imm 1#64, PUnit.unit) fun k1 =>
             let1 (.add i64) (.var a, .var b, PUnit.unit) fun ab =>
               .jump (ts := [i64, i64, i64]) lblLoop (.var k1, .var b, .var ab, PUnit.unit)))
        (.cons (fun (x, _) => .jump (ts := [i64]) lblDead (.var x, PUnit.unit)) .nil))
      (fun (lblLoop, _, _) =>
        .jump (ts := [i64, i64, i64]) lblLoop (.var n, .imm 0#64, .imm 1#64, PUnit.unit))

def fnEven : Fn where
  name := "even"
  as := [i64]
  rs := [.bool]
  body := fun _ _ (n, _) =>
    let1 (.cmp .eq i64) (.var n, .imm 0#64, PUnit.unit) fun z =>
    .jnz (.var z) (.ret (.imm true, PUnit.unit))
      (let1 (.sub i64) (.var n, .imm 1#64, PUnit.unit) fun n1 =>
        .call "odd" (as := [i64]) (bs := [.bool]) (.var n1, PUnit.unit) fun (r, _) =>
          .ret (.var r, PUnit.unit))

def fnOdd : Fn where
  name := "odd"
  as := [i64]
  rs := [.bool]
  body := fun _ _ (n, _) =>
    let1 (.cmp .eq i64) (.var n, .imm 0#64, PUnit.unit) fun z =>
    .jnz (.var z) (.ret (.imm false, PUnit.unit))
      (let1 (.sub i64) (.var n, .imm 1#64, PUnit.unit) fun n1 =>
        .call "even" (as := [i64]) (bs := [.bool]) (.var n1, PUnit.unit) fun (r, _) =>
          .ret (.var r, PUnit.unit))

def fnKeywordUnion : Fn where
  name := "union"
  as := [i64]
  rs := [i64]
  body := fun _ _ (x, _) =>
    let1 (.add i64) (.var x, .imm 7#64, PUnit.unit) fun r => .ret (.var r, PUnit.unit)

def fnCollisionA : Fn where
  name := "foo.bar"
  as := [i64]
  rs := [i64]
  body := fun _ _ (x, _) =>
    let1 (.add i64) (.var x, .imm 100#64, PUnit.unit) fun r => .ret (.var r, PUnit.unit)

def fnCollisionB : Fn where
  name := "foo_bar"
  as := [i64]
  rs := [i64]
  body := fun _ _ (x, _) =>
    let1 (.add i64) (.var x, .imm 200#64, PUnit.unit) fun r => .ret (.var r, PUnit.unit)

def fnLocalV0 : Fn where
  name := "v0"
  as := [i64]
  rs := [i64]
  body := fun _ _ (x, _) =>
    let1 (.add i64) (.var x, .imm 300#64, PUnit.unit) fun y =>
    let1 (.add i64) (.var y, .imm 1#64, PUnit.unit) fun z => .ret (.var z, PUnit.unit)

def fnZeroRet : Fn where
  name := "noop_ret"
  as := [i64]
  rs := []
  body := fun _ _ (a, _) =>
    .store (t := i64) (.imm 0xCAFE#64) (.var a) (.ret PUnit.unit)

def fnCallKeywords : Fn where
  name := "call_keywords"
  as := [i64, i64]
  rs := [.bool, i64]
  body := fun _ _ (n, addr, _) =>
    .call "even" (as := [i64]) (bs := [.bool]) (.var n, PUnit.unit) fun (ev, _) =>
    .call "noop_ret" (as := [i64]) (bs := []) (.var addr, PUnit.unit) fun _ =>
    .call "union" (as := [i64]) (bs := [i64]) (.var n, PUnit.unit) fun (u, _) =>
    .call "foo.bar" (as := [i64]) (bs := [i64]) (.var u, PUnit.unit) fun (a, _) =>
    .call "foo_bar" (as := [i64]) (bs := [i64]) (.var a, PUnit.unit) fun (b, _) =>
    .call "v0" (as := [i64]) (bs := [i64]) (.var b, PUnit.unit) fun (c, _) =>
      .ret (.var ev, .var c, PUnit.unit)

def fnFloatStd : Fn where
  name := "float_std"
  as := [Ty.float .s, Ty.float .d, Ty.float .d, Ty.float .d]
  rs := [Ty.float .d, Ty.float .d, .bool, .bool, i64, i64]
  body := fun _ _ (s0, d0, d1, d2, _) =>
    let1 (.fcvt .s .d) (.var s0, PUnit.unit) fun dFromS =>
    let1 (.ffma (Ty.float .d)) (.var dFromS, .var d0, .var d1, PUnit.unit) fun fmaV =>
    let1 (.fsqrt (Ty.float .d)) (.var d2, PUnit.unit) fun sqrtV =>
    let1 (.fcmp .ne (Ty.float .d)) (.var d0, .var d1, PUnit.unit) fun cmpNe =>
    let1 (.fcmp .eq (Ty.float .d)) (.var d0, .var d1, PUnit.unit) fun cmpEq =>
    let1 (.fptoui .d 64) (.var d0, PUnit.unit) fun u64 =>
    let1 (.fptosi .d 64) (.var d1, PUnit.unit) fun s64 =>
      .ret (.var fmaV, .var sqrtV, .var cmpNe, .var cmpEq, .var u64, .var s64, PUnit.unit)

def fnSimdSha : Fn where
  name := "simd_sha"
  as := [v4i32, v4i32, v4i32]
  rs := [v4i32, v4i32, v4i32, v4i32, v4i32, v4i32, v4i32]
  body := fun _ _ (a, b, c, _) =>
    let1 (.shufd v4i32 0x1B#8) (.var a, PUnit.unit) fun rShufd =>
    let1 (.shufb v4i32) (.var a, .var b, PUnit.unit) fun rShufb =>
    let1 (.alignr v4i32 4#8) (.var a, .var b, PUnit.unit) fun rAlign =>
    let1 (.blendw v4i32 0xAA#8) (.var a, .var b, PUnit.unit) fun rBlendw =>
    let1 .sha256rnds2 (.var a, .var b, .var c, PUnit.unit) fun rRnds2 =>
    let1 .sha256msg1 (.var a, .var b, PUnit.unit) fun rMsg1 =>
    let1 .sha256msg2 (.var a, .var b, PUnit.unit) fun rMsg2 =>
      .ret (.var rShufd, .var rShufb, .var rAlign, .var rBlendw,
            .var rRnds2, .var rMsg1, .var rMsg2, PUnit.unit)

def coreEdgeFns : List Fn :=
  [ fnBoolEdge, fnDivEdge, fnShiftEdge, fnPairEdge, fnJnzHlt, fnMemUbEdge, fnWideBitOps
  , fnParallelSwapAndDead, fnEven, fnOdd, fnKeywordUnion, fnCollisionA, fnCollisionB
  , fnLocalV0, fnZeroRet, fnCallKeywords, fnFloatStd, fnSimdSha
  ]

def fnBits0And128 : Fn where
  name := "bits0_128"
  as := [Ty.bits 0, Ty.bits 128, Ty.bits 128, .bool]
  rs := [Ty.bits 0, Ty.bits 128, Ty.bits 128, Ty.bits 128, Ty.bits 128, Ty.bits 128]
  body := fun _ _ (b0, x, y, doDiv0Ub, _) =>
    let1 (.add (Ty.bits 0)) (.var b0, .var b0, PUnit.unit) fun z0 =>
    let1 (.clz 128) (.var x, PUnit.unit) fun clzV =>
    let1 (.cls 128) (.var x, PUnit.unit) fun clsV =>
    let1 (.sdiv0 128) (.var x, .var y, PUnit.unit) fun sd0 =>
    let1 (.shl (Ty.bits 128)) (.var x, .var y, PUnit.unit) fun sh =>
    .jnz (.var doDiv0Ub)
      (let1 (.udiv 0) (.var z0, .var z0, PUnit.unit) fun _ =>
        .ret (.var z0, .var clzV, .var clsV, .var sd0, .var sh, .var y, PUnit.unit))
      (let1 (.udiv 128) (.var x, .var y, PUnit.unit) fun ud =>
        .ret (.var z0, .var clzV, .var clsV, .var sd0, .var sh, .var ud, PUnit.unit))

def fnFloatHalfQuad : Fn where
  name := "float_hq"
  as := [Ty.float .h, Ty.float .h, Ty.float .q, Ty.float .q, Ty.float .q]
  rs := [Ty.float .h, Ty.float .q, Ty.float .q, Ty.bits 128]
  body := fun _ _ (h0, h1, q0, q1, q2, _) =>
    let1 (.fadd (Ty.float .h)) (.var h0, .var h1, PUnit.unit) fun hSum =>
    let1 (.fcvt .h .q) (.var hSum, PUnit.unit) fun qFromH =>
    let1 (.ffma (Ty.float .q)) (.var q0, .var q1, .var q2, PUnit.unit) fun qFma =>
    let1 (.fsqrt (Ty.float .q)) (.var qFromH, PUnit.unit) fun qSqrt =>
    let1 (.fptoui .q 128) (.var q2, PUnit.unit) fun u128 =>
      .ret (.var hSum, .var qFma, .var qSqrt, .var u128, PUnit.unit)

def fnExitEdge : Fn where
  name := "exit_edge"
  as := [.bool, Ty.float .q]
  rs := []
  body := fun _ _ (emptyExit, qv, _) =>
    .jnz (.var emptyExit)
      (.exit "abort_zero" (as := []) PUnit.unit)
      (.exit "ext\"line\n1" (as := [Ty.float .q, .bool, Ty.bits 0, .pair .bool i8])
        (.var qv, .imm true, .imm 0#0, .imm (true, 0xAB#8), PUnit.unit))

def fnFloatPairAndTernlog : Fn where
  name := "float_pair_ternlog"
  as := [.pair (Ty.float .s) (Ty.float .d), .pair (Ty.float .s) (Ty.float .d),
         i64, i64, i64]
  rs := [.pair (Ty.float .s) (Ty.float .d), .pair .bool .bool,
         .pair (Ty.float .s) (Ty.float .d), i64]
  body := fun _ _ (p0, p1, a, b, c, _) =>
    let1 (.fadd (.pair (Ty.float .s) (Ty.float .d))) (.var p0, .var p1, PUnit.unit) fun fpSum =>
    let1 (.fcmp .gt (.pair (Ty.float .s) (Ty.float .d))) (.var p0, .var p1, PUnit.unit) fun gt =>
    let1 (.blend (.pair (Ty.float .s) (Ty.float .d))) (.var gt, .var p0, .var p1, PUnit.unit)
      fun fpBlend =>
    let1 (.ternlog i64 0xE8#8) (.var a, .var b, .var c, PUnit.unit) fun maj3 =>
      .ret (.var fpSum, .var gt, .var fpBlend, .var maj3, PUnit.unit)

def fnQuadHugeFptoui : Fn where
  name := "quad_huge_fptoui"
  as := [Ty.float .q]
  rs := [i64]
  body := fun _ _ (q, _) =>
    let1 (.fptoui .q 64) (.var q, PUnit.unit) fun r => .ret (.var r, PUnit.unit)

def fnExitEscapes : Fn where
  name := "exit_escapes"
  as := []
  rs := []
  body := fun _ _ _ =>
    .exit "ext\x01abc\x017café€" (as := []) PUnit.unit

def extPreFns : List Fn :=
  [fnBits0And128, fnFloatHalfQuad, fnExitEdge, fnFloatPairAndTernlog,
   fnQuadHugeFptoui, fnExitEscapes]

#guard (ppModule Examples.UnionFind.ufFns).isOk
#guard (ppHeader Examples.UnionFind.ufFns).isOk
#guard (ppModule (Examples.UnionFind.ufFns.map (Fn.legal .aarch64))).isOk
#guard (ppModule (Examples.UnionFind.ufFns.map (Fn.legal .x64AVX2))).isOk
#guard (ppModule (coreEdgeFns ++ extPreFns)).isOk
#guard (ppHeader (coreEdgeFns ++ extPreFns)).isOk
#guard (ppModule (coreEdgeFns.map (Fn.legal .aarch64))).isOk
#guard (ppModule (coreEdgeFns.map (Fn.legal .scalar64))).isOk
#guard (ppModule (coreEdgeFns.map (Fn.legal .x64SSE))).isOk
#guard (ppModule (coreEdgeFns.map (Fn.legal .x64AVX2))).isOk
#guard (ppModule (coreEdgeFns.map (Fn.legal .x64AVX512))).isOk
#guard (ppModule Examples.LratBytes.lratBytesFns).isOk
#guard (ppModule [Examples.Bignum.mul4x4Fn]).isOk
#guard (ppModule [Examples.ChaCha.chacha20Fn]).isOk

#guard
  let s := ppFn (fn := fnExitEscapes)
  strContains s "\"ext\\001abc\\0017caf\\303\\251\\342\\202\\254\""

#guard
  let ex : Extern := ⟨"ext_inc", [i64], [i64]⟩
  let caller : Fn := ⟨"call_ext", [i64], [i64], fun _ _ (x, ()) =>
    .call "ext_inc" (as := [i64]) (bs := [i64]) (.var x, ()) fun (r, ()) =>
      .ret (.var r, ())⟩
  let m : Module := { fns := [caller], externs := [ex] }
  match ppTModule m, ppTHeader m with
  | .ok csrc, .ok hsrc =>
    strContains csrc "uint64_t ext_inc(uint64_t p0);" &&
    strContains csrc "uint64_t call_ext(uint64_t p0);" &&
    strContains csrc "ext_inc(p0);" &&
    strContains hsrc "extern \"C\" {" &&
    strContains hsrc "uint64_t call_ext(uint64_t p0);" &&
    !strContains hsrc "tqbe_rt.h" &&
    !strContains hsrc "ext_inc"
  | _, _ => false

#guard
  let dup : Module := {
    fns := [⟨"dup_sym", [], [], fun _ _ () => .ret ()⟩],
    externs := [⟨"dup_sym", [], []⟩]
  }
  !(ppTModule dup).isOk && !(ppTHeader dup).isOk

#guard
  let ex : Extern := ⟨"c0_free_obj", [i64], []⟩
  let caller : Fn := ⟨"union", [i64], [i64], fun _ _ (x, ()) =>
    .call "c0_free_obj" (as := [i64]) (bs := []) (.var x, ()) fun () =>
      .ret (.var x, ())⟩
  let m : Module := { fns := [caller], externs := [ex] }
  match ppTModulePrefixed "c0_" "" m, ppTHeaderPrefixed "c0_" "" m with
  | .ok csrc, .ok hsrc =>
    strContains csrc "void c0_free_obj(uint64_t p0);" &&
    strContains csrc "uint64_t c0_union(uint64_t p0);" &&
    strContains hsrc "uint64_t c0_union(uint64_t p0);" &&
    !strContains hsrc "c0_free_obj"
  | _, _ => false

/-- Generate standalone `.c` and `.h` suites into `outDir`. -/
def runGenerate (outDir : String) : IO UInt32 := do
  let uf := Examples.UnionFind.ufFns
  let lrat := Examples.LratBytes.lratBytesFns
  let chacha := [Examples.ChaCha.chacha20Fn]
  let bignum := [Examples.Bignum.mul4x4Fn]
  let edgeA64 := coreEdgeFns.map (Fn.legal .aarch64)
  let edgeAvx512 := coreEdgeFns.map (Fn.legal .x64AVX512)
  let ex : Extern := ⟨"ext_inc", [i64], [i64]⟩
  let extCaller : Fn := ⟨"call_ext_inc", [i64], [i64], fun _ _ (x, ()) =>
    .call "ext_inc" (as := [i64]) (bs := [i64]) (.var x, ()) fun (r, ()) =>
      .ret (.var r, ())⟩
  let extMod : Module := { fns := [extCaller], externs := [ex] }
  writeCheckedFile outDir "gen_uf.c" (ppModule uf)
  writeCheckedFile outDir "gen_uf.h" (ppHeader uf)
  writeCheckedFile outDir "gen_uf_avx2.c" (ppModule (uf.map (Fn.legal .x64AVX2)))
  writeCheckedFile outDir "gen_edge.c" (ppModule (coreEdgeFns ++ extPreFns))
  writeCheckedFile outDir "gen_edge.h" (ppHeader (coreEdgeFns ++ extPreFns))
  writeCheckedFile outDir "gen_edge_aarch64.c" (ppModule edgeA64)
  writeCheckedFile outDir "gen_edge_aarch64.h" (ppHeader edgeA64)
  writeCheckedFile outDir "gen_edge_avx512.c" (ppModule edgeAvx512)
  writeCheckedFile outDir "gen_lrat.c" (ppModule lrat)
  writeCheckedFile outDir "gen_lrat.h" (ppHeader lrat)
  writeCheckedFile outDir "gen_chacha.c" (ppModule chacha)
  writeCheckedFile outDir "gen_chacha.h" (ppHeader chacha)
  writeCheckedFile outDir "gen_bignum.c" (ppModule bignum)
  writeCheckedFile outDir "gen_bignum.h" (ppHeader bignum)
  writeCheckedFile outDir "gen_ext.c" (ppTModule extMod)
  writeCheckedFile outDir "gen_ext.h" (ppTHeader extMod)
  IO.println s!"Generated C99 translation units and headers in {outDir}."
  pure 0

end LeanQbeTest.T.PrintCTest

/-- Entrypoint for standalone C99 codegen CLI execution (`args[0]` = output directory). -/
public def main (args : List String) : IO UInt32 :=
  LeanQbeTest.T.PrintCTest.runGenerate (args.headD "/tmp/leanqbe-printc")
