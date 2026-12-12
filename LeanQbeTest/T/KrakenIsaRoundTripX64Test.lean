module

import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.PrintATTAlign
import LeanQbe.T.Notation
import Kraken.X64.Parser
import Kraken.X64.PrintATT
import LeanQbeTest.T.KrakenIsaRoundTripCommon
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.PrintATTAlign
meta import LeanQbe.T.Notation
meta import Kraken.X64.Parser
meta import Kraken.X64.PrintATT
meta import LeanQbeTest.T.KrakenIsaRoundTripCommon

/-! # x86-64 Printer/Parser Round-Trip Tests (`KrakenIsaRoundTripX64Test`) -/

set_option autoImplicit false

section
namespace LeanQbeTest.T.KrakenIsaRoundTripX64Test

open Kraken.X64 Kraken.X64.Parser LeanQbe.T LeanQbe.T.Amd64 LeanQbeTest.T.KrakenIsaRoundTripCommon

private meta def scalarBitSimdFn : Fn :=
  ⟨"rt_x64_forms", [i8, i16, i32, i64, i64, v4i32, v4i32, v4f32, v4f32], [i64, v4i32, v4f32],
    fun _ _ (a8, a16, a32, a64, ptr, v0, v1, f0, f1, ()) =>
    .load i8 (.var ptr) fun m8 => .load i16 (.var ptr) fun m16 =>
    .store (.var m8) (.var ptr) <| .store (.var m16) (.var ptr) <|
    .let_ (op2 (.udiv 16) (.var a16) (.imm 3#16)) fun (u16, ()) =>
    .let_ (op2 (.sdiv 32) (.var a32) (.imm 5#32)) fun (s32, ()) =>
    .let_ (op2 (.urem 64) (.var a64) (.imm 7#64)) fun (r64, ()) =>
    .let_ (op2 (.srem 8) (.var a8) (.imm 3#8)) fun (s8, ()) =>
    .let_ (op1 (.clz 32) (.var s32)) fun (lz, ()) =>
    .let_ (op1 (.ctz 64) (.var r64)) fun (tz, ()) =>
    .let_ (op1 (.popcnt 64) (.var tz)) fun (pp, ()) =>
    .let_ (op1 (.bswap i32) (.var lz)) fun (bs, ()) =>
    .let_ (op3 (.fshl 32) (.var bs) (.var s32) (.imm 5#32)) fun (fl, ()) =>
    .let_ (op3 (.fshr 64) (.var pp) (.var a64) (.imm 7#64)) fun (fr, ()) =>
    .let_ (op2 (.rotl i16) (.var u16) (.imm 3#16)) fun (rl, ()) =>
    .let_ (op2 (.rotr i64) (.var fr) (.var a64)) fun (rr, ()) =>
    .let_ (op3 (.addc 32) (.var fl) (.var s32) (.imm false)) fun (ac, cy, ()) =>
    .let_ (op3 (.subb 64) (.var rr) (.var a64) (.var cy)) fun (sb, _, ()) =>
    .let_ (op2 (.smulw 64) (.var sb) (.var a64)) fun (slo, shi, ()) =>
    .let_ (op2 (.cmp .sge i8 .bool rfl) (.var s8) (.imm 1#8)) fun (c0, ()) =>
    .let_ (op3 (.select i16) (.var c0) (.var rl) (.imm 9#16)) fun (sl16, ()) =>
    .let_ (op1 (.sext 16 64) (.var sl16)) fun (x64, ()) =>
    .let_ (op1 (.zext 32 64) (.var ac)) fun (f64, ()) =>
    .let_ (op2 (.mkpair i32 i32) (.var s32) (.var fl)) fun (vp, ()) =>
    .let_ (op1 (.unpair i32 i32) (.var vp)) fun (u0, u1, ()) =>
    .let_ (op2 (.add i32) (.var u0) (.var u1)) fun (usum, ()) =>
    .let_ (op1 (.zext 32 64) (.var usum)) fun (u64, ()) =>
    .let_ (op2 (.add i64) (.var u64) (.var slo)) fun (t0, ()) =>
    .let_ (op2 (.add i64) (.var t0) (.var shi)) fun (t1, ()) =>
    .let_ (op2 (.add i64) (.var t1) (.var x64)) fun (t2, ()) =>
    .let_ (op2 (.add i64) (.var t2) (.var f64)) fun (out64, ()) =>
    .let_ (op2 (.add v4i32) (.var v0) (.var v1)) fun (va, ()) =>
    .let_ (op3 (.ternlog v4i32 0x96#8) (.var va) (.var v0) (.var v1)) fun (vt, ()) =>
    .let_ (op2 (.rotr v4i32) (.var vt) (.imm ((4#32, 4#32), (4#32, 4#32)))) fun (vr, ()) =>
    .let_ (op1 (.shufd v4i32 0x1b#8) (.var vr)) fun (vs, ()) =>
    .let_ (op2 (.shufb v4i32) (.var vs) (.var v1)) fun (vb, ()) =>
    .let_ (op2 (OpCode.alignr v4i32 4#8) (.var vb) (.var v0)) fun (val, ()) =>
    .let_ (op2 (.blendw v4i32 0x0f#8) (.var val) (.var v1)) fun (vout, ()) =>
    .let_ (op2 (.fadd v4f32) (.var f0) (.var f1)) fun (fa, ()) =>
    .let_ (op2 (.fsub v4f32) (.var fa) (.var f0)) fun (fout, ()) =>
    .ret (.var out64, .var vout, .var fout, ())⟩

run_meta
  runIsaRoundTripSuites "KrakenIsaRoundTripX64Test" x64Isa x64LegalTarget
    [loopAlignDirective, innerLoopAlignDirective, entryAlignDirective]
    Kraken.X64.toATT toATTAligned Meta.parse ("rt_x64_forms", [scalarBitSimdFn])

end LeanQbeTest.T.KrakenIsaRoundTripX64Test
end
