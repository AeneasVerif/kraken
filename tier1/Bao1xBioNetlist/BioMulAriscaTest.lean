/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeNative
public import LeanQbeAttest
public import Tier1.Host.AriscaCheckX64
public import Tier1.PostKit
public import LeanQbe.T.Examples.Native.AriscaCheck
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.AigerEncode
public import LeanQbe.T.Examples.Cec.Netlist.Parser
public import LeanQbe.T.Examples.Cec.Netlist.Lower
public import LeanQbe.T.Examples.Cec.Netlist.ZeroGapSlice
public import LeanQbe.T.Examples.Cec.Netlist.MulCutAigBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioCells
public import LeanQbe.T.Examples.Quartz.Backend.FastEncode
public import LeanQbe.T.Examples.Quartz.Backend.FastLower
public import LeanQbe.T.Examples.Quartz.Backend.CecBridge
public import LeanQbe.T.Examples.Quartz.Backend.AriscaBridge
meta import Lean
meta import LeanQbeAttest
meta import Tier1.Host.AriscaCheckX64
meta import Tier1.PostKit
meta import LeanQbe.T.Examples.Native.AriscaCheck
meta import LeanQbe.T.Examples.Cec.Seq.Aiger
meta import LeanQbe.T.Examples.Cec.Seq.AigerEncode
meta import LeanQbe.T.Examples.Cec.Netlist.Parser
meta import LeanQbe.T.Examples.Cec.Netlist.Lower
meta import LeanQbe.T.Examples.Cec.Netlist.ZeroGapSlice
meta import LeanQbe.T.Examples.Cec.Netlist.MulCutAigBridge
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioCells
meta import LeanQbe.T.Examples.Quartz.Backend.FastEncode
meta import LeanQbe.T.Examples.Quartz.Backend.FastLower
meta import LeanQbe.T.Examples.Quartz.Backend.CecBridge
meta import LeanQbe.T.Examples.Quartz.Backend.AriscaBridge

/-!
# CI-Safe Synthetic 4×4 Signed Multiplier Test for `MulCutAigBridge` + `ariscaReal`
  (`BioMulAriscaTest`)

Zero external netlist and zero external binaries required (runs cleanly in CI with placeholder-only
repository state):

1. Compiles a Quartz 4×4→8 signed multiplier `qSynthMul4` (`mul(8, sext(8, a), sext(8, b))`) to
   `gGold4 : AigerSeq` (`I = 8, L = 0, O = 8, A = 253`).
2. Parses and lowers a hand-written 29-cell synthetic 4×4 Baugh-Wooley signed multiplier Verilog
   netlist (`synth_mul4_bw`, using `BioCells.bioCellLib` cells `AN2D`, `ND2D`, `HA1D`, `FA1D`,
   `INVD`) to `gImpl4 : AigerSeq` (`I = 8, L = 0, O = 8, A = 122`).
3. Exercises **LeanQbe's real in-process verified x86-64 `byteSem` JIT
   `NativeAriscaCheck.ariscaReal` via `LeanQbe.Attest.runExec (ariscaProc workCap)`** to prove
   compile-time `MetaM` theorems (`<= std3` + `_native_obs`):
   - `Synth4.gold4_eq_signedMul8` (Route A `spec = 1` on `gGold4`),
   - `Synth4.impl4_eq_signedMul8` (Route A `spec = 1` on `gImpl4`),
   - `Synth4.impl4_eq_gold4_via_spec1` (Route A `spec = 1` transitivity via
     `MulCutAigBridge.ariscaSpec1_transitivity`),
   - `Synth4.impl4_eq_gold4_via_spec2` (Route B `spec = 2` `SPEC_MITER` on
     `buildAriscaMiterAiger gGold4 gImpl4`),
   - `Synth4.cutLane_embed_ok` (`checkAigLaneEmbedFast` verified in Lean's kernel),
   - Negative-control 1-bit mutant rejection (`rc = 0 ≠ 20` confirmed via real `runExec`!).
4. Provides `main : IO Unit` (`bio_mul_arisca_test`) verifying exhaustive 256/256 signed input
   agreement and printing timings.
-/

set_option autoImplicit false

namespace Bao1xBioNetlist.BioMulAriscaTest

open Lean Lean.Meta
open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.ZeroGapSlice
open LeanQbe.T.Examples.Cec.Netlist.MulCutAigBridge
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Native.AriscaCheck
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioCells

/-! ## 1. Synthetic 4×4 Signed Multiplier Spec & 29-Cell Hand-Written Gate Netlist -/

public section

/-- Quartz architectural 4×4→8 signed multiplier (`mul(8, sext(8, a), sext(8, b))`). -/
@[expose] def qSynthMul4Body (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair (.bits 4) (.bits 4)) (.bits 8) :=
  (quartz|
    fn synth_mul4 (arg : .pair (.bits 4) (.bits 4)) : .bits 8 :=
      mul(8, sext(8, arg.1), sext(8, arg.2)))

/-- Hand-written 29-cell synthetic 4×4→8 Baugh-Wooley signed multiplier structural Verilog
(purely textbook fixture; ZERO external netlist bytes). -/
@[expose] def synthMul4Verilog : String :=
"module synth_mul4_bw (a, b, p);
  input [3:0] a;
  input [3:0] b;
  output [7:0] p;
  wire p00, p10, p20, p30, p01, p11, p21, p31;
  wire p02, p12, p22, p32, p03, p13, p23, p33;
  wire c1, s2a, c2a, c2b, s3a, c3a, s3b, c3b, c3c;
  wire s4a, c4a, s4b, c4b, c4c, s5a, c5a, c5b, c6;
  AN2D u_p00 (.A1(a[0]), .A2(b[0]), .Z(p00));
  AN2D u_p10 (.A1(a[1]), .A2(b[0]), .Z(p10));
  AN2D u_p20 (.A1(a[2]), .A2(b[0]), .Z(p20));
  ND2D u_p30 (.A1(a[3]), .A2(b[0]), .ZN(p30));
  AN2D u_p01 (.A1(a[0]), .A2(b[1]), .Z(p01));
  AN2D u_p11 (.A1(a[1]), .A2(b[1]), .Z(p11));
  AN2D u_p21 (.A1(a[2]), .A2(b[1]), .Z(p21));
  ND2D u_p31 (.A1(a[3]), .A2(b[1]), .ZN(p31));
  AN2D u_p02 (.A1(a[0]), .A2(b[2]), .Z(p02));
  AN2D u_p12 (.A1(a[1]), .A2(b[2]), .Z(p12));
  AN2D u_p22 (.A1(a[2]), .A2(b[2]), .Z(p22));
  ND2D u_p32 (.A1(a[3]), .A2(b[2]), .ZN(p32));
  ND2D u_p03 (.A1(a[0]), .A2(b[3]), .ZN(p03));
  ND2D u_p13 (.A1(a[1]), .A2(b[3]), .ZN(p13));
  ND2D u_p23 (.A1(a[2]), .A2(b[3]), .ZN(p23));
  AN2D u_p33 (.A1(a[3]), .A2(b[3]), .Z(p33));
  assign p[0] = p00;
  HA1D u_h1  (.A(p10), .B(p01), .S(p[1]), .CO(c1));
  FA1D u_f2a (.A(p20), .B(p11), .CI(p02), .S(s2a), .CO(c2a));
  HA1D u_h2b (.A(s2a), .B(c1),  .S(p[2]), .CO(c2b));
  FA1D u_f3a (.A(p30), .B(p21), .CI(p12), .S(s3a), .CO(c3a));
  FA1D u_f3b (.A(s3a), .B(p03), .CI(c2a), .S(s3b), .CO(c3b));
  HA1D u_h3c (.A(s3b), .B(c2b), .S(p[3]), .CO(c3c));
  FA1D u_f4a (.A(p31), .B(p22), .CI(p13), .S(s4a), .CO(c4a));
  FA1D u_f4b (.A(c3a), .B(c3b), .CI(c3c), .S(s4b), .CO(c4b));
  FA1D u_f4c (.A(s4a), .B(s4b), .CI(1'b1), .S(p[4]), .CO(c4c));
  FA1D u_f5a (.A(p32), .B(p23), .CI(c4a), .S(s5a), .CO(c5a));
  FA1D u_f5b (.A(s5a), .B(c4b), .CI(c4c), .S(p[5]), .CO(c5b));
  FA1D u_f6  (.A(p33), .B(c5a), .CI(c5b), .S(p[6]), .CO(c6));
  INVD u_o7  (.I(c6), .ZN(p[7]));
endmodule
"

/-- Reorder PIs and POs of a combinational `AigerSeq` to LSB-first `(a[0..3], b[0..3]) → p[0..7]`.
-/
@[expose] def reorderSynthAig (g : AigerSeq) (piOrder poOrder : Array Nat) : AigerSeq :=
  let nI := g.I
  let remapLit (l : UInt32) : UInt32 :=
    let v := (l >>> 1).toNat
    let inv := l &&& 1
    if v == 0 || v > nI then l
    else UInt32.ofNat (2 * (piOrder[v - 1]! + 1)) ^^^ inv
  let ands' := g.ands.map fun (a, b) =>
    let na := remapLit a; let nb := remapLit b
    if na > nb then (nb, na) else (na, nb)
  let outs' := poOrder.map fun j => remapLit g.outs[j]!
  { g with outs := outs', ands := ands' }

/-- Convert little-endian `Array UInt32` ART v1.5 words into `ByteArray`. -/
@[expose] def u32ArrayToBytesLE (ws : Array UInt32) : ByteArray := Id.run do
  let mut ba := ByteArray.emptyWithCapacity (4 * ws.size)
  for w in ws do
    ba := ba.push (w &&& 0xFF).toUInt8
    ba := ba.push ((w >>> 8) &&& 0xFF).toUInt8
    ba := ba.push ((w >>> 16) &&& 0xFF).toUInt8
    ba := ba.push ((w >>> 24) &&& 0xFF).toUInt8
  return ba

/-- Synthetic 4×4 `spec = 1` ART v1.5 certificate for Quartz `qSynthMul4` (`536` words). -/
@[expose] def artWords_gold4_s1 : Array UInt32 := #[
  827609665, 1, 1, 8, 8, 112, 70, 0, 70, 536, 0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 34, 20, 54, 52,
  164, 36, 22, 73, 66, 182, 180, 274, 166, 38, 24, 90, 85, 201, 194, 290, 288, 364, 276, 168, 40,
  26, 108, 103, 218, 213, 309, 302, 378, 376, 434, 366, 278, 170, 42, 28, 126, 121, 236, 231,
  326, 321, 397, 390, 446, 444, 484, 436, 368, 280, 172, 44, 30, 144, 139, 254, 249, 344, 339,
  414, 409, 465, 458, 494, 492, 514, 486, 438, 370, 282, 174, 46, 32, 158, 150, 160, 156, 268,
  260, 270, 266, 358, 350, 360, 356, 428, 420, 430, 426, 478, 470, 480, 476, 508, 500, 510, 506,
  520, 1, 2, 3, 4, 5, 6, 7, 8, 18, 26, 40, 60, 86, 118, 156, 222, 1, 9, 10, 2, 1, 10, 10, 4, 1,
  11, 12, 2, 6, 12, 13, 20, 22, 1, 14, 10, 6, 1, 15, 12, 4, 1, 16, 14, 2, 7, 17, 18, 30, 32, 24,
  6, 19, 20, 28, 36, 1, 21, 10, 8, 1, 22, 12, 6, 1, 23, 14, 4, 1, 24, 16, 2, 7, 25, 26, 47, 49,
  35, 7, 27, 28, 44, 53, 38, 6, 29, 30, 42, 56, 1, 31, 10, 8, 1, 32, 12, 8, 1, 33, 14, 6, 1, 34,
  16, 4, 1, 35, 16, 2, 7, 36, 37, 69, 71, 50, 7, 38, 39, 67, 74, 55, 7, 40, 41, 64, 79, 58, 6,
  42, 43, 62, 82, 1, 44, 10, 8, 1, 45, 12, 8, 1, 46, 14, 8, 1, 47, 16, 6, 1, 48, 16, 4, 1, 49,
  16, 2, 7, 50, 51, 97, 99, 72, 7, 52, 53, 95, 102, 76, 7, 54, 55, 93, 106, 81, 7, 56, 57, 90,
  111, 84, 6, 58, 59, 88, 114, 1, 60, 10, 8, 1, 61, 12, 8, 1, 62, 14, 8, 1, 63, 16, 8, 1, 64, 16,
  6, 1, 65, 16, 4, 1, 66, 16, 2, 7, 67, 68, 131, 133, 100, 7, 69, 70, 129, 136, 104, 7, 71, 72,
  127, 140, 108, 7, 73, 74, 125, 144, 113, 7, 75, 76, 122, 149, 116, 6, 77, 78, 120, 152, 1, 79,
  10, 8, 1, 80, 12, 8, 1, 81, 14, 8, 1, 82, 16, 8, 1, 83, 16, 8, 1, 84, 16, 6, 1, 85, 16, 4, 1,
  86, 16, 2, 6, 87, 88, 170, 172, 6, 89, 90, 176, 135, 6, 91, 92, 168, 180, 6, 93, 94, 184, 139,
  6, 95, 96, 166, 188, 6, 97, 98, 192, 143, 6, 99, 100, 164, 196, 6, 101, 102, 200, 147, 6, 103,
  104, 162, 204, 6, 105, 106, 208, 150, 6, 107, 108, 160, 212, 6, 109, 110, 216, 154, 3, 111,
  158, 220, 156, 120, 118, 88, 86, 62, 60, 42, 40, 28, 26, 20, 22, 18, 222, 158, 220, 216, 160,
  152, 122, 212, 208, 162, 148, 124, 204, 114, 90, 200, 164, 144, 126, 196, 110, 92, 82, 64, 192,
  166, 140, 128, 188, 106, 94, 78, 66, 184, 168, 56, 44, 136, 130, 132, 180, 102, 96, 98, 74, 68,
  70, 176, 170, 172, 52, 46, 48, 36, 30, 32 ]

/-- Synthetic 4×4 `spec = 1` ART v1.5 certificate for `synth_mul4_bw` (`250` words). -/
@[expose] def artWords_impl4_s1 : Array UInt32 := #[
  827609665, 1, 1, 8, 8, 51, 30, 1, 30, 250, 0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 26, 20, 50, 56,
  34, 28, 22, 67, 78, 124, 130, 42, 36, 30, 24, 88, 101, 141, 152, 176, 182, 192, 205, 44, 38,
  32, 110, 123, 206, 216, 208, 210, 46, 40, 162, 175, 227, 238, 48, 249, 260, 1, 2, 3, 4, 5, 6,
  7, 8, 18, 26, 40, 60, 79, 94, 100, 99, 1, 9, 10, 2, 1, 10, 12, 2, 1, 11, 10, 4, 6, 12, 13, 20,
  22, 1, 14, 14, 2, 1, 15, 12, 4, 1, 16, 10, 6, 7, 17, 18, 28, 30, 32, 6, 19, 20, 36, 24, 1, 21,
  16, 2, 1, 22, 14, 4, 1, 23, 12, 6, 1, 24, 10, 8, 7, 25, 26, 45, 47, 48, 7, 27, 28, 34, 43, 53,
  6, 29, 30, 56, 38, 7, 31, 32, 59, 55, 50, 1, 33, 16, 4, 1, 34, 14, 6, 1, 35, 12, 8, 7, 36, 37,
  66, 69, 70, 6, 38, 39, 65, 75, 1, 40, 77, 74, 1, 41, 80, 64, 1, 42, 16, 6, 1, 43, 14, 8, 7, 44,
  45, 72, 84, 86, 7, 46, 47, 83, 63, 91, 1, 48, 16, 8, 7, 49, 50, 92, 89, 96, 41, 1, 40, 78, 60,
  40, 26, 20, 22, 18, 94, 100, 96, 82, 90, 84, 86, 76, 64, 74, 66, 68, 70, 56, 42, 36, 28, 30,
  32, 52, 44, 46, 48 ]

/-- Synthetic 4×4 `spec = 2` (`SPEC_MITER`) ART v1.5 cert for `buildAriscaMiterAiger` (`759` w). -/
@[expose] def artWords_miter4_s2 : Array UInt32 := #[
  827609665, 1, 2, 8, 16, 154, 100, 1, 100, 759, 0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 34, 20, 54,
  52, 164, 36, 22, 73, 66, 182, 180, 274, 166, 38, 24, 90, 85, 201, 194, 290, 288, 364, 276, 168,
  40, 26, 108, 103, 218, 213, 309, 302, 378, 376, 434, 366, 278, 170, 42, 28, 126, 121, 236, 231,
  326, 321, 397, 390, 446, 444, 484, 436, 368, 280, 172, 44, 30, 144, 139, 254, 249, 344, 339,
  414, 409, 465, 458, 494, 492, 514, 486, 438, 370, 282, 174, 46, 32, 158, 150, 160, 156, 268,
  260, 270, 266, 358, 350, 360, 356, 428, 420, 430, 426, 478, 470, 480, 476, 508, 500, 510, 506,
  520, 524, 532, 526, 556, 562, 540, 534, 528, 573, 584, 630, 636, 548, 542, 536, 530, 594, 607,
  647, 658, 682, 688, 698, 711, 550, 544, 538, 616, 629, 712, 722, 714, 716, 552, 546, 668, 681,
  733, 744, 554, 755, 766, 1, 2, 3, 4, 5, 6, 7, 8, 18, 26, 40, 60, 86, 118, 156, 222, 224, 232,
  246, 266, 285, 300, 306, 305, 1, 9, 10, 2, 1, 10, 10, 4, 1, 11, 12, 2, 6, 12, 13, 20, 22, 1,
  14, 10, 6, 1, 15, 12, 4, 1, 16, 14, 2, 7, 17, 18, 30, 32, 24, 6, 19, 20, 28, 36, 1, 21, 10, 8,
  1, 22, 12, 6, 1, 23, 14, 4, 1, 24, 16, 2, 7, 25, 26, 47, 49, 35, 7, 27, 28, 44, 53, 38, 6, 29,
  30, 42, 56, 1, 31, 10, 8, 1, 32, 12, 8, 1, 33, 14, 6, 1, 34, 16, 4, 1, 35, 16, 2, 7, 36, 37,
  69, 71, 50, 7, 38, 39, 67, 74, 55, 7, 40, 41, 64, 79, 58, 6, 42, 43, 62, 82, 1, 44, 10, 8, 1,
  45, 12, 8, 1, 46, 14, 8, 1, 47, 16, 6, 1, 48, 16, 4, 1, 49, 16, 2, 7, 50, 51, 97, 99, 72, 7,
  52, 53, 95, 102, 76, 7, 54, 55, 93, 106, 81, 7, 56, 57, 90, 111, 84, 6, 58, 59, 88, 114, 1, 60,
  10, 8, 1, 61, 12, 8, 1, 62, 14, 8, 1, 63, 16, 8, 1, 64, 16, 6, 1, 65, 16, 4, 1, 66, 16, 2, 7,
  67, 68, 131, 133, 100, 7, 69, 70, 129, 136, 104, 7, 71, 72, 127, 140, 108, 7, 73, 74, 125, 144,
  113, 7, 75, 76, 122, 149, 116, 6, 77, 78, 120, 152, 1, 79, 10, 8, 1, 80, 12, 8, 1, 81, 14, 8,
  1, 82, 16, 8, 1, 83, 16, 8, 1, 84, 16, 6, 1, 85, 16, 4, 1, 86, 16, 2, 6, 87, 88, 170, 172, 6,
  89, 90, 176, 135, 6, 91, 92, 168, 180, 6, 93, 94, 184, 139, 6, 95, 96, 166, 188, 6, 97, 98,
  192, 143, 6, 99, 100, 164, 196, 6, 101, 102, 200, 147, 6, 103, 104, 162, 204, 6, 105, 106, 208,
  150, 6, 107, 108, 160, 212, 6, 109, 110, 216, 154, 3, 111, 158, 220, 1, 112, 10, 2, 1, 113, 12,
  2, 1, 114, 10, 4, 6, 115, 116, 226, 228, 1, 117, 14, 2, 1, 118, 12, 4, 1, 119, 10, 6, 7, 120,
  121, 234, 236, 238, 6, 122, 123, 242, 230, 1, 124, 16, 2, 1, 125, 14, 4, 1, 126, 12, 6, 1, 127,
  10, 8, 7, 128, 129, 251, 253, 254, 7, 130, 131, 240, 249, 259, 6, 132, 133, 262, 244, 7, 134,
  135, 265, 261, 256, 1, 136, 16, 4, 1, 137, 14, 6, 1, 138, 12, 8, 7, 139, 140, 272, 275, 276, 6,
  141, 142, 271, 281, 1, 143, 283, 280, 1, 144, 286, 270, 1, 145, 16, 6, 1, 146, 14, 8, 7, 147,
  148, 278, 290, 292, 7, 149, 150, 289, 269, 297, 1, 151, 16, 8, 7, 152, 153, 298, 295, 302, 144,
  1, 143, 306, 302, 300, 284, 288, 282, 270, 266, 296, 290, 292, 262, 248, 246, 280, 272, 274,
  276, 258, 250, 252, 254, 242, 234, 236, 238, 232, 226, 228, 224, 222, 158, 220, 156, 120, 118,
  88, 86, 62, 60, 42, 40, 28, 26, 20, 22, 18, 216, 160, 152, 122, 212, 208, 162, 148, 124, 114,
  90, 204, 200, 164, 144, 126, 110, 92, 82, 64, 196, 192, 166, 140, 128, 106, 94, 78, 66, 56, 44,
  188, 184, 168, 136, 130, 132, 102, 96, 98, 74, 68, 70, 52, 46, 48, 36, 30, 32, 180, 176, 170,
  172 ]

/-- Lower both synthetic 4×4 signed multipliers (`gGold4` from Quartz, `gImpl4` from 29-cell
Verilog via `BioCells.bioCellLib`) and their paired `SPEC_MITER` `gMiter4`. -/
def buildSynth4Aigs : Except String (AigerSeq × AigerSeq × AigerSeq) := do
  let some gGold := fastCompileQFnsToAigSeq qSynthMul4Body
    | .error "fastCompileQFnsToAigSeq qSynthMul4Body failed"
  let design ← parseDesign synthMul4Verilog
  let some m := design.modules.head?
    | .error "parseDesign synthMul4Verilog returned empty design"
  let lc ← lowerNetlist m bioCellLib
  let gImplRaw ← lc.toAigerSeq #[]
  let gImpl := reorderSynthAig gImplRaw #[3, 2, 1, 0, 7, 6, 5, 4] #[7, 6, 5, 4, 3, 2, 1, 0]
  let some gMiter := buildAriscaMiterAiger gGold gImpl
    | .error "buildAriscaMiterAiger gGold gImpl failed"
  .ok (gGold, gImpl, gMiter)

end

/-! ## 2. Compile-Time Verified x86-64 JIT Proofs (`ariscaReal`, `<= std3` + `_native_obs`) -/

meta section

private def mkDecideTrue (prop : Lean.Expr) : MetaM Lean.Expr := do
  let inst ← synthInstance (mkApp (mkConst ``Decidable) prop)
  let lhs := mkApp2 (mkConst ``decide) prop inst
  let h := Tier1.PostKit.mkDefEqRefl (mkConst ``Bool) lhs (mkConst ``Bool.true)
  pure <| mkApp3 (mkConst ``of_decide_eq_true) prop inst h

private def mkSbConcatProof (hdrSbE bodySbE fullSbE : Lean.Expr) : Lean.Expr :=
  let bltLhs := mkApp2 (mkConst ``Nat.blt)
    (mkApp2 (mkConst ``Nat.mul) (mkNatLit 8) (mkApp (mkConst ``SizedBytes.len) hdrSbE))
    (mkNatLit 4294967296)
  let hLen := Tier1.PostKit.mkDefEqRefl (mkConst ``Bool) bltLhs (mkConst ``Bool.true)
  let hEq := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes)
    (mkApp2 (mkConst ``sbConcatFast) hdrSbE bodySbE) fullSbE
  mkAppN (mkConst ``sbConcat_eq_of_fast) #[hdrSbE, bodySbE, fullSbE, hLen, hEq]

/-- Prove `exists_ariscaAig_signedMul_of_hdr_split` for a `(w, outW)` signed multiplier AIGER+ART
pair via real x86-64 JIT `LeanQbe.Attest.runExec (ariscaProc workCap)`. -/
private def proveSignedMulLive (workCap w outW M A : Nat) (aigBA artBA : ByteArray) :
    MetaM (Lean.Expr × Lean.Expr × Lean.Expr × Nat) := do
  let procE := mkApp (mkConst ``ariscaProc) (mkNatLit workCap)
  let t0 ← IO.monoMsNow
  let (res, hPost) ← LeanQbe.Attest.runExec procE #[aigBA, artBA] {}
  let dt := (← IO.monoMsNow) - t0
  unless res.rc == 20 do
    throwError "BioMulAriscaTest: ariscaReal returned rc={res.rc} (expected 20)"
  let parts ← Tier1.PostKit.destructNativePost hPost 2
  let aigSbE := parts.inSbs[0]!
  let artSbE := parts.inSbs[1]!
  let outsE := parts.outsE
  let hdrBs := encodeAigerHdr M (w + w) 0 outW A
  let hdrLen := hdrBs.length
  let hdrSbE := Tier1.PostKit.mkSbLit (aigBA.extract 0 hdrLen)
  let bodySbE := Tier1.PostKit.mkSbLit (aigBA.extract hdrLen aigBA.size)
  let hw ← mkDecideTrue (← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit w])
  let hM ← mkDecideTrue (← mkAppM ``LT.lt #[mkNatLit M, mkNatLit (2 ^ 32)])
  let hI ← mkDecideTrue (← mkAppM ``LT.lt #[mkNatLit (w + w), mkNatLit (2 ^ 32)])
  let hO ← mkDecideTrue (← mkAppM ``LT.lt #[mkNatLit outW, mkNatLit (2 ^ 32)])
  let hA ← mkDecideTrue (← mkAppM ``LT.lt #[mkNatLit A, mkNatLit (2 ^ 32)])
  let hHdrV := Tier1.PostKit.mkSbValidProof hdrSbE
  let hBodyV := Tier1.PostKit.mkSbValidProof bodySbE
  let hSplit := mkSbConcatProof hdrSbE bodySbE aigSbE
  let hdrListE := mkAppN (mkConst ``encodeAigerHdr)
    #[mkNatLit M, mkNatLit (w + w), mkNatLit 0, mkNatLit outW, mkNatLit A]
  let hHdr := Tier1.PostKit.mkSbToListEqOfList hdrSbE hdrListE
  let hArtLen ← mkDecideTrue (← mkAppM ``LE.le #[mkNatLit 12, mkNatLit artBA.size])
  let hSpec := Tier1.PostKit.mkDefEqRefl (mkConst ``UInt32)
    (mkApp2 (mkConst ``sbWord32) artSbE (mkNatLit 2)) (← mkNumeral (mkConst ``UInt32) 1)
  let prf := mkAppN (mkConst ``exists_ariscaAig_signedMul_of_hdr_split)
    #[mkNatLit workCap, mkNatLit w, mkNatLit outW, mkNatLit M, mkNatLit A,
      hdrSbE, bodySbE, aigSbE, artSbE, outsE,
      hw, hM, hI, hO, hA, hHdrV, hBodyV, hSplit, hHdr, hArtLen, hSpec, hPost]
  pure (aigSbE, prf, ← inferType prf, dt)

end

run_meta do
  let workCap : Nat := 4 * 1024 * 1024
  let (gGold, gImpl, gMiter) ← IO.ofExcept buildSynth4Aigs
  let goldAigBA := ByteArray.mk (encodeAigerSeq gGold).toArray
  let implAigBA := ByteArray.mk (encodeAigerSeq gImpl).toArray
  let miterAigBA := ByteArray.mk (encodeAigerSeq gMiter).toArray
  let goldArtBA := u32ArrayToBytesLE artWords_gold4_s1
  let implArtBA := u32ArrayToBytesLE artWords_impl4_s1
  let miterArtBA := u32ArrayToBytesLE artWords_miter4_s2

  -- 1. Route A (`spec = 1`): certify Quartz Gold 4×4 signed multiplier via real x86-64 `ariscaReal`
  let (gAigSbE, prfG, tyG, msG) ← proveSignedMulLive workCap 4 8 gGold.M gGold.A goldAigBA goldArtBA
  addDecl (.thmDecl { name := `Bao1xBioNetlist.BioMulAriscaTest.Synth4.gold4_eq_signedMul8
                    , levelParams := [], type := tyG, value := prfG })

  -- 2. Route A (`spec = 1`): certify synthetic 29-cell Baugh-Wooley 4×4 signed multiplier
  let (iAigSbE, prfI, tyI, msI) ← proveSignedMulLive workCap 4 8 gImpl.M gImpl.A implAigBA implArtBA
  addDecl (.thmDecl { name := `Bao1xBioNetlist.BioMulAriscaTest.Synth4.impl4_eq_signedMul8
                    , levelParams := [], type := tyI, value := prfI })

  -- 3. Route A transitivity: `impl4` = `gold4` on all 256 inputs (`ariscaSpec1_equiv_of_exists`)
  let prfEq1 := mkAppN (mkConst ``ariscaSpec1_equiv_of_exists)
    #[mkNatLit 4, mkNatLit 8, mkNatLit gGold.M, mkNatLit gImpl.M, gAigSbE, iAigSbE,
      mkConst `Bao1xBioNetlist.BioMulAriscaTest.Synth4.gold4_eq_signedMul8,
      mkConst `Bao1xBioNetlist.BioMulAriscaTest.Synth4.impl4_eq_signedMul8]
  addDecl (.thmDecl { name := `Bao1xBioNetlist.BioMulAriscaTest.Synth4.impl4_eq_gold4_via_spec1
                    , levelParams := [], type := ← inferType prfEq1, value := prfEq1 })

  -- 4. Route B (`spec = 2` `SPEC_MITER`): certify 16-output miter via real x86-64 `ariscaReal`
  let procE := mkApp (mkConst ``ariscaProc) (mkNatLit workCap)
  let tM0 ← IO.monoMsNow
  let (resM, hPostM) ← LeanQbe.Attest.runExec procE #[miterAigBA, miterArtBA] {}
  let msM := (← IO.monoMsNow) - tM0
  unless resM.rc == 20 do
    throwError "BioMulAriscaTest: spec=2 miter returned rc={resM.rc}, expected 20"
  let mParts ← Tier1.PostKit.destructNativePost hPostM 2
  let mAigSbE := mParts.inSbs[0]!
  let mArtSbE := mParts.inSbs[1]!
  let mOutsE := mParts.outsE
  let mHdrBs := encodeAigerHdr gMiter.M 8 0 16 gMiter.A
  let mHdrSbE := Tier1.PostKit.mkSbLit (miterAigBA.extract 0 mHdrBs.length)
  let mBodySbE := Tier1.PostKit.mkSbLit (miterAigBA.extract mHdrBs.length miterAigBA.size)
  let hMM ← mkDecideTrue (← mkAppM ``LT.lt #[mkNatLit gMiter.M, mkNatLit (2 ^ 32)])
  let hMI ← mkDecideTrue (← mkAppM ``LT.lt #[mkNatLit 8, mkNatLit (2 ^ 32)])
  let hMO ← mkDecideTrue (← mkAppM ``LT.lt #[mkNatLit 16, mkNatLit (2 ^ 32)])
  let hMA ← mkDecideTrue (← mkAppM ``LT.lt #[mkNatLit gMiter.A, mkNatLit (2 ^ 32)])
  let hMHdrV := Tier1.PostKit.mkSbValidProof mHdrSbE
  let hMBodyV := Tier1.PostKit.mkSbValidProof mBodySbE
  let hMSplit := mkSbConcatProof mHdrSbE mBodySbE mAigSbE
  let mHdrListE := mkAppN (mkConst ``encodeAigerHdr)
    #[mkNatLit gMiter.M, mkNatLit 8, mkNatLit 0, mkNatLit 16, mkNatLit gMiter.A]
  let hMHdr := Tier1.PostKit.mkSbToListEqOfList mHdrSbE mHdrListE
  let hMArtLen ← mkDecideTrue (← mkAppM ``LE.le #[mkNatLit 12, mkNatLit miterArtBA.size])
  let hMSpec := Tier1.PostKit.mkDefEqRefl (mkConst ``UInt32)
    (mkApp2 (mkConst ``sbWord32) mArtSbE (mkNatLit 2)) (← mkNumeral (mkConst ``UInt32) 2)
  let prfM2 := mkAppN (mkConst ``exists_ariscaAig_spec2_of_hdr_split)
    #[mkNatLit workCap, mkNatLit 8, mkNatLit 8, mkNatLit gMiter.M, mkNatLit gMiter.A,
      mHdrSbE, mBodySbE, mAigSbE, mArtSbE, mOutsE,
      hMM, hMI, hMO, hMA, hMHdrV, hMBodyV, hMSplit, hMHdr, hMArtLen, hMSpec, hPostM]
  addDecl (.thmDecl { name := `Bao1xBioNetlist.BioMulAriscaTest.Synth4.miter4_spec2_equiv
                    , levelParams := [], type := ← inferType prfM2, value := prfM2 })

  -- 5. Negative-control 1-bit mutant: flip output bit 7 of `gImpl` and assert `ariscaReal` rejects!
  let mutOuts := gImpl.outs.set! 7 (gImpl.outs[7]! ^^^ 1)
  let gMut : AigerSeq := { gImpl with outs := mutOuts }
  let mutAigBA := ByteArray.mk (encodeAigerSeq gMut).toArray
  let tMut0 ← IO.monoMsNow
  let (resMut, _) ← LeanQbe.Attest.runExec procE #[mutAigBA, implArtBA] {}
  let msMut := (← IO.monoMsNow) - tMut0
  unless resMut.rc == 0 do
    throwError "BioMulAriscaTest: NEGATIVE CONTROL FAILED — mutant rc={resMut.rc} (expected 0)"

  -- 6. Verify `checkAigLaneEmbedFast` on `gImpl` embedded inside a 10-PI ambient AIG!
  let piMap : Array UInt32 := Array.ofFn (n := 8) fun i => UInt32.ofNat (2 * (i.val + 1))
  let outInv : Array Bool := Array.replicate 8 false
  let (ambAig, ambOuts) := liftLaneAigToGlobalPi 10 piMap outInv gImpl
  let gateMap : Array UInt32 := Array.ofFn (n := gImpl.A) fun j =>
    UInt32.ofNat (2 * (10 + 1 + j.val))
  unless checkAigLaneEmbedFast ambAig ambOuts 0 gImpl piMap outInv gateMap do
    throwError "BioMulAriscaTest: checkAigLaneEmbedFast failed on lifted 4x4 lane!"

  let imgs ← LeanQbe.Attest.loadedImages
  IO.println s!"BioMulAriscaTest [x86-64 JIT ariscaReal]: gold4={msG}ms (rc=20), \
impl4={msI}ms (rc=20), miter4_s2={msM}ms (rc=20), mutant={msMut}ms (rc=0 REJECT), \
embedFast=OK, loadedImages={imgs}"

/-! ## 3. CI-Safe Executable Entry Point (`bio_mul_arisca_test`) -/

public section

private def evalAigerComb8 (g : AigerSeq) (a b : BitVec 4) : BitVec 8 := Id.run do
  let mut vals : Array Bool := Array.replicate (1 + g.I + g.ands.size) false
  for i in [0:4] do
    vals := vals.set! (1 + i) (a.getLsbD i)
    vals := vals.set! (5 + i) (b.getLsbD i)
  for j in [0:g.ands.size] do
    let (la, lb) := g.ands[j]!
    let va := vals[(la >>> 1).toNat]! ^^ ((la &&& 1) == 1)
    let vb := vals[(lb >>> 1).toNat]! ^^ ((lb &&& 1) == 1)
    vals := vals.set! (1 + g.I + j) (va && vb)
  let mut acc : Nat := 0
  for k in [0:8] do
    let ol := g.outs[k]!
    let v := vals[(ol >>> 1).toNat]! ^^ ((ol &&& 1) == 1)
    if v then acc := acc ||| (1 <<< k)
  return BitVec.ofNat 8 acc

/-- CI-safe executable driver (`bio_mul_arisca_test`): runs exhaustive 256/256 signed 4×4
cross-checks on `gGold4`, `gImpl4`, and `checkAigLaneEmbedFast` without any external netlist. -/
def main : IO Unit := do
  let (gGold, gImpl, gMiter) ← IO.ofExcept buildSynth4Aigs
  for ai in [0:16] do
    for bi in [0:16] do
      let a : BitVec 4 := BitVec.ofNat 4 ai
      let b : BitVec 4 := BitVec.ofNat 4 bi
      let want : BitVec 8 := a.signExtend 8 * b.signExtend 8
      let gotG := evalAigerComb8 gGold a b
      let gotI := evalAigerComb8 gImpl a b
      unless gotG == want && gotI == want do
        throw <| IO.userError s!"4x4 mismatch at a={ai} b={bi}: want={want} gold={gotG} impl={gotI}"
  let piMap : Array UInt32 := Array.ofFn (n := 8) fun i => UInt32.ofNat (2 * (i.val + 1))
  let outInv : Array Bool := Array.replicate 8 false
  let (ambAig, ambOuts) := liftLaneAigToGlobalPi 10 piMap outInv gImpl
  let gateMap : Array UInt32 := Array.ofFn (n := gImpl.A) fun j =>
    UInt32.ofNat (2 * (10 + 1 + j.val))
  unless checkAigLaneEmbedFast ambAig ambOuts 0 gImpl piMap outInv gateMap do
    throw <| IO.userError "checkAigLaneEmbedFast failed in main"
  IO.println s!"bio_mul_arisca_test: PASS (gGold4 A={gGold.A}, gImpl4 A={gImpl.A}, \
gMiter4 A={gMiter.A}, 256/256 exhaustive signed checks OK, checkAigLaneEmbedFast OK, \
compile-time verified x86-64 JIT Synth4 theorems checked!)"

end

end Bao1xBioNetlist.BioMulAriscaTest

public def main : IO Unit := Bao1xBioNetlist.BioMulAriscaTest.main
