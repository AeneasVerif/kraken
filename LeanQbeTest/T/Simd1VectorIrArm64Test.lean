/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FlatInterp
import LeanQbe.T.LegalFlat
import LeanQbe.T.Spill
import LeanQbe.T.RegaFlatLemmas
import LeanQbe.T.RegaLemmas4
import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.Native.Std3Guard
import LeanQbeTest.T.Common.MemFixtures
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.LegalFlat
meta import LeanQbe.T.Spill
meta import LeanQbe.T.RegaFlat
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbeTest.T.Common.MemFixtures

/-!
# `SIMD-1` AArch64 Scalar Vector Lowering & RegAlloc Suite (`Simd1VectorIrArm64Test`)

Companion M6 private-import leaf test verifying the `SIMD-1` vector `OpCode`s on the scalar-only
AArch64 backend (`armIsa` / `armLegalTarget`, isolated from `Kraken.X64.Syntax` root namespace):
1. `armLegalTarget` scalarization of all `SIMD-1` ops with `FlatInterp` parity against the
   unlegalized function.
2. Scalarized `v4i32` loop latch: `Rega.lowerFn` / `Rega.lowerFlatFn` parity with `0` `.vmov`
   pre-moves.
3. High-pressure scalarized `v8i32` loop (`16` live vectors): no `v128`/`v256` slot plocs, no
   `vzeroupper`, and `Rega.lowerFn` / `Rega.lowerFlatFn` parity.
4. `#assert_std3` audit on `armLabelClean`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Simd1VectorIrArm64Test

open LeanQbe.T
open LeanQbe.T.Arm64

private def let1 {V : Ty → Type} {L : List Ty → Type} {rs sig : List Ty} {r : Ty}
    (c : OpCode sig [r]) (args : Tup (Arg V) sig) (k : V r → Expr V L rs) : Expr V L rs :=
  .let_ { code := c, args := args } (fun (v, _) => k v)

private meta def toTFlatFn (f : Fn) : TFlatFn :=
  ⟨f.name, f.as, f.rs, reifyFunc f.body⟩

private meta def countHintVmov {R V C : Type} (h : Hints R V C) : Nat :=
  let rec go : Trie (PreStep R V C) → Nat
    | .empty => 0
    | .node (some ps) e o =>
      (ps.moves.foldl (fun n mv => match mv with | .vmov .. => n + 1 | _ => n) 0) + go e + go o
    | .node none e o => go e + go o
  go h.pre

private meta def hasVecSlotPloc {R V C : Type} (h : Hints R V C) : Bool :=
  let rec go : Trie (Entry R V C) → Bool
    | .empty => false
    | .node (some en) e o =>
      (en.ploc.any fun | .slot _ .w128 | .slot _ .w256 => true | _ => false) || go e || go o
    | .node none e o => go e || go o
  go h.entry

private def funcArmSimdOps : Func [i64, i8, i32] [i64, i32] :=
  fun _ _ (ptr, byteNeedle, laneVal, _) =>
    let1 (.splat i8 v32i8) (.var byteNeedle, ()) fun vNeedle =>
    let1 (.splat i8 v32i8) (.imm 0x10#8, ()) fun vBase =>
    let1 (.insertLane v32i8 i8 3) (.var vBase, .var byteNeedle, ()) fun v1 =>
    let1 (.insertLane v32i8 i8 19) (.var v1, .var byteNeedle, ()) fun v2 =>
    let1 (.pcmpMask .eq v32i8) (.var v2, .var vNeedle, ()) fun eqMask =>
    let1 (.vmovemask v32i8) (.var eqMask, ()) fun maskBits =>
    let1 (.splat i32 v8i32) (.imm 10#32, ()) fun d0 =>
    let1 (.insertLane v8i32 i32 4) (.var d0, .var laneVal, ()) fun d1 =>
    let1 (.perm128 v8i32 0x01#8) (.var d1, .var d1, ()) fun dSwapped =>
    .store (.var dSwapped) (.var ptr)
      (.load v8i32 (.var ptr) fun dLoaded =>
        let1 (.extractLane v8i32 i32 0) (.var dLoaded, ()) fun out0 =>
          .ret (.var maskBits, .var out0, ()))

private def fnArmSimdOps : Fn := ⟨"arm_simd1_ops", [i64, i8, i32], [i64, i32], funcArmSimdOps⟩

private meta def runArmFunc (f : Func [i64, i8, i32] [i64, i32])
    (b8 : BitVec 8) (v32 : BitVec 32) : Option (BitVec 64 × BitVec 32) :=
  let m0 := LeanQbeTest.T.Common.MemFixtures.seedMemRange 0x40000#64 64 0
  match interpFunc { fns := [] } 2000 f (0x40000#64, b8, v32, ()) m0 with
  | .ok (m64, a, ()) _ => some (m64, a)
  | _ => none

#guard (fnArmSimdOps.legal armLegalTarget).body.isLegal armLegalTarget == true
#guard runArmFunc funcArmSimdOps 0x5A#8 777#32 == some (0x80008#64, 777#32)
#guard runArmFunc (funcArmSimdOps.legal armLegalTarget) 0x5A#8 777#32 ==
  some (0x80008#64, 777#32)

private def fnVecLoopLatchArm : Fn :=
  ({ name := "vec_loop_latch_arm"
     as := [i64, i64]
     rs := [i64]
     body := fun _ _ (ptr, n, _) =>
       .load v4i32 (.var ptr) fun v0 =>
       let1 (.add i64) (.var ptr, .imm 16#64, ()) fun ptr1 =>
       .load v4i32 (.var ptr1) fun v1 =>
       loop1 (ts := [i64, v4i32, v4i32])
         (fun loop (i, a, b, _) =>
           let1 (.cmp .ult i64) (.var i, .var n, ()) fun cond =>
           .jnz (.var cond)
             (let1 (.add v4i32) (.var a, .var b, ()) fun a' =>
              let1 (.xor v4i32) (.var b, .var a', ()) fun b' =>
              let1 (.add i64) (.var i, .imm 1#64, ()) fun i' =>
                .jump loop (.var i', .var a', .var b', ()))
             (.store (.var a) (.var ptr)
               (.store (.var b) (.var ptr1)
                 (.ret (.var i, ())))))
         (fun loop => .jump loop (.imm 0#64, .var v0, .var v1, ())) } : Fn).legal armLegalTarget

#guard
  let hA := Spill.hints armIsa fnVecLoopLatchArm
  let tf := toTFlatFn fnVecLoopLatchArm
  match Rega.lowerFn armIsa hA {} fnVecLoopLatchArm,
      Rega.lowerFlatFn armIsa hA {} tf with
  | .ok code1, .ok code2 => code1 == code2 && countHintVmov hA == 0
  | _, _ => false

private def fnHighPressureArm : Fn :=
  ({ name := "high_pressure_arm"
     as := [i64, i64]
     rs := [i64]
     body := fun _ _ (ptr, n, _) =>
       let ldAt (off : BitVec 64) {V L} (p : V i64) (k : V v8i32 → Expr V L [i64]) :=
         let1 (.add i64) (.var p, .imm off, ()) fun q => .load v8i32 (.var q) k
       let1 (.copy v8i32) (.imm (((0#32, 0#32), (0#32, 0#32)), ((0#32, 0#32), (0#32, 0#32))), ())
         fun zMask =>
       ldAt 0#64 ptr fun v0 => ldAt 32#64 ptr fun v1 =>
       ldAt 64#64 ptr fun v2 => ldAt 96#64 ptr fun v3 =>
       ldAt 128#64 ptr fun v4 => ldAt 160#64 ptr fun v5 =>
       ldAt 192#64 ptr fun v6 => ldAt 224#64 ptr fun v7 =>
       ldAt 256#64 ptr fun v8 => ldAt 288#64 ptr fun v9 =>
       ldAt 320#64 ptr fun v10 => ldAt 352#64 ptr fun v11 =>
       ldAt 384#64 ptr fun v12 => ldAt 416#64 ptr fun v13 =>
       ldAt 448#64 ptr fun v14 => ldAt 480#64 ptr fun v15 =>
       loop1 (ts := [i64, v8i32, v8i32, v8i32, v8i32, v8i32, v8i32, v8i32, v8i32,
                          v8i32, v8i32, v8i32, v8i32, v8i32, v8i32, v8i32, v8i32])
         (fun loop (i, a0, a1, a2, a3, a4, a5, a6, a7,
                       a8, a9, a10, a11, a12, a13, a14, a15, _) =>
           let1 (.cmp .ult i64) (.var i, .var n, ()) fun cond =>
           .jnz (.var cond)
             (let1 (.xor v8i32) (.var a0, .var zMask, ()) fun b0 =>
              let1 (.add v8i32) (.var b0, .var a1, ()) fun c0 =>
              let1 (.add v8i32) (.var a2, .var a3, ()) fun c2 =>
              let1 (.add v8i32) (.var a4, .var a5, ()) fun c4 =>
              let1 (.add v8i32) (.var a6, .var a7, ()) fun c6 =>
              let1 (.add v8i32) (.var a8, .var a9, ()) fun c8 =>
              let1 (.add v8i32) (.var a10, .var a11, ()) fun c10 =>
              let1 (.add v8i32) (.var a12, .var a13, ()) fun c12 =>
              let1 (.add v8i32) (.var a14, .var a15, ()) fun c14 =>
              let1 (.add i64) (.var i, .imm 1#64, ()) fun i' =>
                .jump loop (.var i', .var c0, .var a1, .var c2, .var a3, .var c4, .var a5,
                  .var c6, .var a7, .var c8, .var a9, .var c10, .var a11, .var c12, .var a13,
                  .var c14, .var a15, ()))
             (let1 (.add v8i32) (.var a0, .var a2, ()) fun s0 =>
              let1 (.add v8i32) (.var a4, .var a6, ()) fun s1 =>
              let1 (.add v8i32) (.var a8, .var a10, ()) fun s2 =>
              let1 (.add v8i32) (.var a12, .var a14, ()) fun s3 =>
              let1 (.add v8i32) (.var s0, .var s1, ()) fun q0 =>
              let1 (.add v8i32) (.var s2, .var s3, ()) fun q1 =>
              let1 (.add v8i32) (.var q0, .var q1, ()) fun tot =>
              .store (.var tot) (.var ptr) (.ret (.var i, ()))))
         (fun loop =>
           .jump loop (.imm 0#64, .var v0, .var v1, .var v2, .var v3, .var v4, .var v5, .var v6,
             .var v7, .var v8, .var v9, .var v10, .var v11, .var v12, .var v13, .var v14,
             .var v15, ())) } : Fn).legal armLegalTarget

#guard
  let hA := Spill.hints armIsa fnHighPressureArm
  let tf := toTFlatFn fnHighPressureArm
  !hasVecSlotPloc hA &&
  !Rega.fnUsesYmm hA fnHighPressureArm &&
  match Rega.lowerFn armIsa hA {} fnHighPressureArm,
      Rega.lowerFlatFn armIsa hA {} tf with
  | .ok code1, .ok code2 => code1 == code2
  | _, _ => false

#assert_std3 LeanQbe.T.Arm64.armLabelClean

end LeanQbeTest.T.Simd1VectorIrArm64Test
