/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Quartz.Syntax
import LeanQbe.T.Examples.Quartz.Transform
import LeanQbe.T.Examples.Quartz.Wf
import LeanQbe.T.Examples.Quartz.Emit.Sv
import LeanQbe.T.Examples.Quartz.Emit.Cpp
import LeanQbe.T.Examples.Cec.BvAigOps
import LeanQbe.T.Examples.Cec.BvAigBridge
import LeanQbe.T.Examples.Bitblast.Ref.BVProg
import LeanQbe.T.Examples.Bitblast.Src.ArtSolver
import LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver.bv_solve_bytes_arisca_native
import LeanQbe.T.FlatInterp
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Notation
import LeanQbe.T.Native.InterpVM
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Quartz.Syntax
meta import LeanQbe.T.Examples.Quartz.Transform
meta import LeanQbe.T.Examples.Quartz.Emit.Sv
meta import LeanQbe.T.Examples.Quartz.Emit.Cpp
meta import LeanQbe.T.Examples.Cec.BvAigOps
meta import LeanQbe.T.Examples.Cec.BvAigBridge
meta import LeanQbe.T.Examples.Bitblast.Ref.BVProg
meta import LeanQbe.T.Examples.Bitblast.Src.ArtSolver
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Notation
meta import LeanQbe.T.Native.InterpVM

/-!
# Soundness P0-4 Regression Suite (`Quartz.Emit`, `Cec.BvAigBridge`, `Bitblast.ArtSolver`)

M6 private-import leaf test covering:
1. `S5-09`: `Quartz/Emit/Cpp.lean` `QBits<N>::mul<M, Z>` widening carry propagation
   (`64×64→128`, `2×64→65`, `40×40→80`).
2. `S5-10`: `Quartz/Emit/Sv.lean` IEEE 1800-2017 `$unsigned(...)` context-width barriers
   in `QBinop.mul` and `QUnop.slice`.
3. `S5-11`: `Quartz/Emit/Cpp.lean` (`upstreamBitInt`) UB-free `bitint_slice` (`s ≥ n`),
   1-bit signed `resize`/`compare`/`srs` without `signed _BitInt(1)`, `0`-bit ops without
   `unsigned _BitInt(0)`, `> 64`-bit `bitint_from_hex` constants, and `<cstdint>`.
4. `S5-06`: `Cec.BvAigOps.mkAndChecked` / `Cec.blastWordsTo{CecProb,AigerMiter}` `aigerMaxM`
   boundary rejection on trivial folded AND (matching fixed `BvDecideQbe.CecEncode`).
5. `S5-07`: `bv_solve_bytes_arisca_native` `mem_len` clamp (`0x120000 > 0x110000`) across
   `wmem_cap ∈ [0x120000, 0x23FFFF]` including `tier0WmemCap = 0x200000`.
6. Kernel `#assert_std3` audit across all verified theorems (`<= std3`, `0` sorry).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SoundnessP0QuartzBvDecideTest

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Emit
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Seq

private def hasSubstr (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def hasSvErr (s : String) : Bool :=
  hasSubstr s "`error"

private def hasCpp17Err (s : String) : Bool :=
  hasSubstr s "static_assert(false,"

private def evalHex {a b : QType}
    (fs : ∀ var fn, QFns var fn a b) (inp : a.interp := a.default) : String :=
  Pp.ppBitsHex (b.pack ((fs QType.interp QType.interpFn).interp inp))

/-! ## 1. `S5-09`: `QBits<N>::mul<M, Z>` Final Carry Propagation (`cpp17Portable`) -/

private def mul64x64_to_128 (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 128) :=
  .retFn "mul64x64_128" "u" fun _ =>
    .ret (.binop (.mul (n := 64) (m := 64) (z := 128))
      (.const 0xffffffffffffffff#64) (.const 0xffffffffffffffff#64))

private def mul2x64_to_65 (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 65) :=
  .retFn "mul2x64_65" "u" fun _ =>
    .ret (.binop (.mul (n := 2) (m := 64) (z := 65))
      (.const 2#2) (.const 0x8000000000000000#64))

private def mul40x40_to_80 (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 80) :=
  .retFn "mul40x40_80" "u" fun _ =>
    .ret (.binop (.mul (n := 40) (m := 40) (z := 80))
      (.const 0xffffffffff#40) (.const 0xffffffffff#40))

#guard evalHex mul64x64_to_128 == "128'hfffffffffffffffe0000000000000001"
#guard evalHex mul2x64_to_65 == "65'h10000000000000000"
#guard evalHex mul40x40_to_80 == "80'hfffffffffe0000000001"

#guard !hasCpp17Err (EmitCpp.ppCpp17TestDriver (mul64x64_to_128 Pp.QVar Pp.QFnName))
#guard !hasCpp17Err (EmitCpp.ppCpp17TestDriver (mul2x64_to_65 Pp.QVar Pp.QFnName))
#guard !hasCpp17Err (EmitCpp.ppCpp17TestDriver (mul40x40_to_80 Pp.QVar Pp.QFnName))
#guard hasSubstr (EmitCpp.ppCpp17 (mul64x64_to_128 Pp.QVar Pp.QFnName))
  "for (std::size_t k = i + bL; carry != 0 && k < zL; ++k)"

/-! ## 2. `S5-10`: SystemVerilog `$unsigned(...)` Context-Width Barriers -/

private def svMulAddContext (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 8) :=
  .retFn "sv_mul_add_ctx" "u" fun _ =>
    .ret (.binop (.mul (n := 4) (m := 4) (z := 8))
      (.binop .add (.const 15#4) (.const 1#4)) (.const 1#4))

private def svSliceNotContext (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 8) :=
  .retFn "sv_slice_not_ctx" "u" fun _ =>
    .ret (.unop (.slice (n := 4) 0 8) (.unop .not (.const 0#4)))

#guard evalHex svMulAddContext == "8'h0"
#guard evalHex svSliceNotContext == "8'hf"

#guard
  let sv := EmitSv.ppUpstream (svMulAddContext Pp.QVar Pp.QFnName)
  !hasSvErr sv && hasSubstr sv "8'($unsigned((4'd15 + 4'd1)) * $unsigned(4'd1))"

#guard
  let sv := EmitSv.ppUpstream (svSliceNotContext Pp.QVar Pp.QFnName)
  !hasSvErr sv && hasSubstr sv "8'($unsigned((~4'd0)) >> 0)"

/-! ## 3. `S5-11`: `upstreamBitInt` Shift UB, 1-Bit Signed, `0`-Bit & `>64`-Bit Constants -/

private def sliceGeWidth (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 8) :=
  .retFn "slice_ge_w" "u" fun _ =>
    .ret (.unop (.slice (n := 4) 4 8) (.const 15#4))

private def signedResize1Bit (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 8) :=
  .retFn "sresize_1_8" "u" fun _ =>
    .ret (.unop (.resize true (n := 1) (m := 8)) (.const 1#1))

private def signedCmp1Bit (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit .bool :=
  .retFn "scmp_1_lt" "u" fun _ =>
    .ret (.binop (.compare true .lt (n := 1)) (.const 1#1) (.const 0#1))

private def srs1Bit (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 1) :=
  .retFn "srs_1" "u" fun _ =>
    .ret (.binop (.srs (n := 1)) (.const 1#1) (.const 1#1))

private def zeroBitEdge (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 8) :=
  .retFn "zero_bit_edge" "u" fun _ =>
    .letE "z0" (.unop (.resize false (n := 0) (m := 8)) (.const 0#0)) fun z0 =>
    .letE "s0" (.unop (.slice (n := 0) 0 8) (.const 0#0)) fun s0 =>
    .letE "b0" (.unop (.isZero (n := 0)) (.const 0#0)) fun b0 =>
    .letE "e0" (.binop (.eqBits (n := 0)) (.const 0#0) (.const 0#0)) fun e0 =>
    .letE "a0" (.binop (.app (n := 8) (m := 0)) (.var z0) (.const 0#0)) fun a0 =>
    .ret (.binop .add (.binop .or (.var a0) (.var s0))
      (.unop (.resize false) (.binop .and (.var b0) (.var e0))))

private def wideConst128 (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn .unit (.bits 128) :=
  .retFn "wide_const_128" "u" fun _ =>
    .ret (.const 0xfffffffffffffffe0000000000000001#128)

#guard evalHex sliceGeWidth == "8'h0"
#guard evalHex signedResize1Bit == "8'hff"
#guard evalHex signedCmp1Bit == "1'h1"
#guard evalHex srs1Bit == "1'h1"
#guard evalHex zeroBitEdge == "8'h1"
#guard evalHex wideConst128 == "128'hfffffffffffffffe0000000000000001"

#guard
  let cpp := EmitCpp.ppUpstreamTestDriver (sliceGeWidth Pp.QVar Pp.QFnName)
  !hasSvErr cpp && hasSubstr cpp "bitint_slice<4, 4, 8>" && hasSubstr cpp "#include <cstdint>"

#guard
  let cpp := EmitCpp.ppUpstreamTestDriver (signedResize1Bit Pp.QVar Pp.QFnName)
  !hasSvErr cpp && hasSubstr cpp "bitint_sext1<8>" && !hasSubstr cpp "(signed _BitInt(1)"

#guard
  let cpp := EmitCpp.ppUpstreamTestDriver (signedCmp1Bit Pp.QVar Pp.QFnName)
  !hasSvErr cpp && !hasSubstr cpp "(signed _BitInt(1)"

#guard
  let cpp := EmitCpp.ppUpstreamTestDriver (srs1Bit Pp.QVar Pp.QFnName)
  !hasSvErr cpp && hasSubstr cpp "srs1(" && !hasSubstr cpp "(signed _BitInt(1)"

#guard
  let cpp := EmitCpp.ppUpstreamTestDriver (zeroBitEdge Pp.QVar Pp.QFnName)
  !hasSvErr cpp && !hasSubstr cpp "unsigned _BitInt(0)"

#guard
  let cpp := EmitCpp.ppUpstreamTestDriver (wideConst128 Pp.QVar Pp.QFnName)
  !hasSvErr cpp &&
  hasSubstr cpp "bitint_from_hex<128>(\"fffffffffffffffe0000000000000001\")"

/-! ## 4. `S5-06`: `aigerMaxM` Boundary Rejection on Folded AND -/

/-- At `g.A + 1 + g.nodes.size ≥ aigerMaxM`, `Cec.mkAndChecked` returns `none` even for
trivial folded operands (`0`, `1`, `a == b`, `a == b ^^^ 1`). -/
private theorem mkAndChecked_none_of_ge_aigerMaxM (g : Aig) (a b : UInt32)
    (h : aigerMaxM ≤ g.A + 1 + g.nodes.size) :
    mkAndChecked g a b = none := by
  unfold mkAndChecked
  have hfalse : Nat.blt (g.A + 1 + g.nodes.size) aigerMaxM = false := by
    cases hb : Nat.blt (g.A + 1 + g.nodes.size) aigerMaxM
    · rfl
    · have hlt := Nat.blt_eq.mp hb; omega
  rw [hfalse]

private def aigerMaxMBoundaryWords : List Nat :=
  [BVProg.bvpMagic, BVProg.bvpVersion, 2, 6, 0, 5, 0, 0,
   0, aigerMaxM - 4,
   1, 2,
   0, 2, 1, 0, 0,
   24, 1, 0, 0, 0,
   24, 1, 0, 1, 0,
   27, 1, 1, 2, 0,
   25, 1, 0, 0, 0,
   27, 1, 4, 4, 0]

#guard (blastWordsToCecProb aigerMaxMBoundaryWords).isNone
#guard (blastWordsToAigerMiter aigerMaxMBoundaryWords).isNone

/-! ## 5. `S5-07`: `bv_solve_bytes_arisca_native` `wmem_cap` Clamp (`0x120000 > 0x110000`) -/

/-- Mock `bv_solve_bytes_arisca` returning `ctx[1]` (`mem_len`) to verify the clamp directly. -/
private def mockReadMemLenFn : Fn :=
  tqbe $bv_solve_bytes_arisca(%p:l, %pl:l, %ctx:l, %fuel:l, %wk:l, %wkc:l) -> l {
    %mlPtr:l = add %ctx, 8
    %ml:l = load %mlPtr
    ret %ml
  }

private def nativeClampTestFm : FlatModule :=
  FlatModule.ofModule {
    fns := [mockReadMemLenFn, bvSolveBytesAriscaNativeFn]
    externs := []
    exits := []
  }

private def testAbi (wmemCap workCap : Nat) : NativeAbi :=
  NativeAbi.ofArgs
    #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0, .scratchPtr 1, .scratchLen 1]
    #[wmemCap, workCap]

private def runMemLenAt (wmemCap : Nat) : Option (BitVec 64) :=
  match (interpFlatCallBA nativeClampTestFm "bv_solve_bytes_arisca_native"
      (testAbi wmemCap 0x10000) #[ByteArray.mk #[1, 2, 3, 4]] 20000).toCallResult with
  | .ok obs => some obs.rc
  | _ => none

-- Below minimum `0x120000` returns `3#64` (undersized workspace)
#guard runMemLenAt 0x11FFFF == some 3#64
-- `wmem_cap ∈ [0x120000, 0x23FFFF]` (incl. `tier0WmemCap = 0x200000`) clamps to `0x120000`
#guard runMemLenAt 0x120000 == some 0x120000#64
#guard runMemLenAt 0x200000 == some 0x120000#64
#guard runMemLenAt 0x23FFFF == some 0x120000#64
-- Above `0x240000`, `mem_len = (wmem_cap >> 1) & ~0xFFFF`
#guard runMemLenAt 0x400000 == some 0x200000#64

/-! ## 6. Kernel `#assert_std3` Audit -/

#assert_std3 LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver.bv_solve_bytes_arisca_native_wp
#assert_std3 LeanQbe.T.Examples.Quartz.Emit.EmitCpp.wrapPack_interp
#assert_std3 LeanQbe.T.Examples.Quartz.Emit.EmitCpp.wrapPack_simplifyForEmit_interp
#assert_std3 LeanQbe.T.Examples.Quartz.Emit.EmitCpp.wrapPack_wf
#assert_std3 LeanQbe.T.Examples.Quartz.Emit.EmitSv.ppUpstream_simplify_sound
#assert_std3 LeanQbeTest.T.SoundnessP0QuartzBvDecideTest.mkAndChecked_none_of_ge_aigerMaxM

end LeanQbeTest.T.SoundnessP0QuartzBvDecideTest
