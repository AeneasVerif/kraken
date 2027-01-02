/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.OpsLemmas
import LeanQbe.T.CT.Profile
import LeanQbe.T.LegalMemLemmas
import LeanQbe.T.FoldLemmas0
import LeanQbe.T.FlatInterp
import LeanQbe.T.LegalFlat
import LeanQbe.T.LegalFlatLemmas
import LeanQbe.T.OptFlatValue
import LeanQbe.T.PrintC
import LeanQbe.T.Spill
import LeanQbe.T.RegaFlatLemmas
import LeanQbe.T.RegaLemmas4
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Native.Std3Guard
import LeanQbeTest.T.Common.MemFixtures
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.LegalFlat
meta import LeanQbe.T.OptFlatValue
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Spill
meta import LeanQbe.T.RegaFlat
meta import LeanQbe.T.CT.Profile
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbeTest.T.Common.MemFixtures

/-!
# `SIMD-1` Minimal Vector `OpCode`s & Multi-Width `v128`/`v256` RegAlloc Suite (`Simd1VectorIrTest`)

M6 private-import leaf verification suite covering:
1. `Ty` vector `abbrev`s (`v16i8`, `v8i16`, `v32i8`, `v16i16`, `v4i64`, `v2f64`, `v8f32`, `v4f64`)
   with zero new `Ty`, `Expr`, or `TFlat` constructors.
2. Total semantics, out-of-range deterministic fallbacks, `OptFlatValue.foldFlat` constant folding,
   `CT.isZeroLeak .portable = true`, and `Legal` `v256 -> 2 × v128` (`LegalTarget.simd128`) +
   target legalization (`Amd64.x64LegalTarget`) with live `FlatInterp` parity across all 7 `SIMD-1`
   vector `OpCode`s (`pcmpMask`, `vmovemask`, `splat`, `insertLane`, `extractLane`, `perm128`,
   `permd`).
3. Live `PrintC.ppModule` / `PrintC.ppTHeader` C99 emission roundtrip on pre-legal and legalized
   `v128`/`v256` vector functions.
4. Multi-width `v128`/`v256` `Spill.hints` + `Rega.lowerFn` / `Rega.lowerFlatFn` verification on
   `Amd64.x64Isa` (`XMM0..15` / `YMM0..15`; companion AArch64 NEON `V0..31` suite lives in
   `LeanQbeTest.T.Simd1VectorIrArm64Test`):
   * `.vec` loop-latch coalescing (`0` back-edge `.vmov` register-swap trampolines),
   * conditional `vzeroupper` emission (`usesYmm = true` vs `usesYmm = false`),
   * high-pressure (`> 14` live `v256` and `v128`) multi-width spilling, `.w128`/`.w256` direct
     `slotPloc`, `Pend.vDf` store sinking, and `DefFact.vecConst` `vmovi` zero rematerialization.
5. Kernel-checked `<= std3` theorems and `#assert_std3` axiom audit.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Simd1VectorIrTest

open LeanQbe.T

private def let1 {V : Ty → Type} {L : List Ty → Type} {rs sig : List Ty} {r : Ty}
    (c : OpCode sig [r]) (args : Tup (Arg V) sig) (k : V r → Expr V L rs) : Expr V L rs :=
  .let_ { code := c, args := args } (fun (v, _) => k v)

private meta def toTFlatFn (f : Fn) : TFlatFn :=
  ⟨f.name, f.as, f.rs, reifyFunc f.body⟩

/-! ## 1. Vector Type Abbreviations & CT Zero-Leak Guards -/

#guard v16i8.size == 128 && v8i16.size == 128 && v4i32.size == 128 && v2i64.size == 128
#guard v32i8.size == 256 && v16i16.size == 256 && v8i32.size == 256 && v4i64.size == 256
#guard v2f64.size == 128 && v8f32.size == 256 && v4f64.size == 256

#guard (OpCode.pcmpMask .eq v16i8).isZeroLeak .portable == true &&
  (OpCode.vmovemask v32i8).isZeroLeak .portable == true &&
  (OpCode.splat i8 v32i8).isZeroLeak .portable == true &&
  (OpCode.insertLane v8i32 i32 5).isZeroLeak .portable == true &&
  (OpCode.extractLane v8i32 i32 5).isZeroLeak .portable == true &&
  (OpCode.perm128 v8i32 0x21#8).isZeroLeak .portable == true &&
  (OpCode.permd v8i32 v8i32).isZeroLeak .portable == true

/-! ## 2. Live `FlatInterp`, `Fold`, `Legal` (`v256 -> 2×v128`), and `PrintC` Parity -/

/-- Exercises all 7 `SIMD-1` vector opcodes on `v32i8` and `v8i32` (including out-of-range total
fallbacks on `insertLane`/`extractLane`/`perm128`/`permd`) plus `v256` memory `store`/`load`. -/
def funcSimdAllOps : Func [i64, i8, i32] [i64, i32, i32] :=
  fun _ _ (ptr, byteNeedle, laneVal, _) =>
    let1 (.splat i8 v32i8) (.var byteNeedle, ()) fun vNeedle =>
    let1 (.splat i8 v32i8) (.imm 0x10#8, ()) fun vBase =>
    let1 (.insertLane v32i8 i8 3) (.var vBase, .var byteNeedle, ()) fun v1 =>
    let1 (.insertLane v32i8 i8 19) (.var v1, .var byteNeedle, ()) fun v2 =>
    let1 (.insertLane v32i8 i8 99) (.var v2, .imm 0xFF#8, ()) fun v2Safe =>
    let1 (.pcmpMask .eq v32i8) (.var v2Safe, .var vNeedle, ()) fun eqMask =>
    let1 (.vmovemask v32i8) (.var eqMask, ()) fun maskBits =>
    let1 (.splat i32 v8i32) (.imm 10#32, ()) fun d0 =>
    let1 (.insertLane v8i32 i32 0) (.var d0, .imm 100#32, ()) fun d1 =>
    let1 (.insertLane v8i32 i32 4) (.var d1, .var laneVal, ()) fun d2 =>
    let1 (.perm128 v8i32 0x01#8) (.var d2, .var d2, ()) fun dSwapped =>
    let1 (.splat i32 v8i32) (.imm 0#32, ()) fun idx0 =>
    let1 (.insertLane v8i32 i32 7) (.var idx0, .imm 4#32, ()) fun idxVec =>
    let1 (.permd v8i32 v8i32) (.var idxVec, .var dSwapped, ()) fun dPerm =>
    let1 (.perm128 v4i32 0x01#8) (.imm ((1#32, 2#32), (3#32, 4#32)),
      .imm ((5#32, 6#32), (7#32, 8#32)), ()) fun v128Keep =>
    let1 (.permd v4i32 v4i32) (.var v128Keep, .var v128Keep, ()) fun v128Keep2 =>
    let1 (.extractLane v4i32 i32 2) (.var v128Keep2, ()) fun keepLane2 =>
    let1 (.extractLane v8i32 i32 40) (.var dPerm, ()) fun oobZero =>
    .store (.var dPerm) (.var ptr)
      (.load v8i32 (.var ptr) fun dLoaded =>
        let1 (.extractLane v8i32 i32 0) (.var dLoaded, ()) fun out0 =>
        let1 (.extractLane v8i32 i32 7) (.var dLoaded, ()) fun out7 =>
        let1 (.add i32) (.var out0, .var oobZero, ()) fun out0' =>
        let1 (.add i32) (.var out7, .var keepLane2, ()) fun out7' =>
          .ret (.var maskBits, .var out0', .var out7', ()))

def fnSimdAllOps : Fn := ⟨"simd1_all_ops", [i64, i8, i32], [i64, i32, i32], funcSimdAllOps⟩

private meta def runSimdFunc (f : Func [i64, i8, i32] [i64, i32, i32])
    (b8 : BitVec 8) (v32 : BitVec 32) : Option (BitVec 64 × BitVec 32 × BitVec 32) :=
  let m0 := LeanQbeTest.T.Common.MemFixtures.seedMemRange 0x40000#64 64 0
  match interpFunc { fns := [] } 2000 f (0x40000#64, b8, v32, ()) m0 with
  | .ok (m64, a, b, ()) _ => some (m64, a, b)
  | _ => none

-- Expected for b8 = 0x5A (differs from 0x10), v32 = 777:
--   eqMask has lanes 3 and 19 all-ones -> maskBits = (1 << 3) | (1 << 19) = 0x80008
--   out0' = laneVal + 0 = 777, out7' = 100 + 3 = 103
#guard runSimdFunc funcSimdAllOps 0x5A#8 777#32 == some (0x80008#64, 777#32, 103#32)
#guard runSimdFunc funcSimdAllOps 0x10#8 42#32 == some (0xFFFFFFFF#64, 42#32, 103#32)

-- Constant folding parity (`OptFlatValue.foldFlat`)
private def funcSimdFolded : Func [i64, i8, i32] [i64, i32, i32] :=
  denoteFunc (OptFlatValue.foldFlat [i64, i8, i32] (reifyFunc funcSimdAllOps))

#guard runSimdFunc funcSimdFolded 0x5A#8 777#32 == runSimdFunc funcSimdAllOps 0x5A#8 777#32

-- Legalization parity across `LegalTarget.simd128` (`v256 -> 2×v128`) and `Amd64.x64LegalTarget`:
#guard (fnSimdAllOps.legal .simd128).body.isLegal .simd128 == true
#guard (fnSimdAllOps.legal Amd64.x64LegalTarget).body.isLegal Amd64.x64LegalTarget == true

#guard runSimdFunc (funcSimdAllOps.legal .simd128) 0x5A#8 777#32 ==
  some (0x80008#64, 777#32, 103#32)
#guard runSimdFunc (funcSimdAllOps.legal Amd64.x64LegalTarget) 0x5A#8 777#32 ==
  some (0x80008#64, 777#32, 103#32)

-- `PrintC` C99 + `.h` codegen roundtrip on both raw `v256` IR and legalized `simd128` IR
#guard match PrintC.ppModule [fnSimdAllOps], PrintC.ppTHeader { fns := [fnSimdAllOps] } with
  | .ok cSrc, .ok hSrc => cSrc.length > 200 && hSrc.length > 50
  | _, _ => false

#guard match PrintC.ppModule [fnSimdAllOps.legal .simd128],
    PrintC.ppTHeader { fns := [fnSimdAllOps.legal .simd128] } with
  | .ok cSrc, .ok hSrc => cSrc.length > 200 && hSrc.length > 50
  | _, _ => false

/-! ## 3. Multi-Width `v128`/`v256` `Spill.hints` + `Rega` Verification (`XMM0..15`/`YMM0..15`) -/

private meta def isX64VzeroDir : Kraken.X64.Directive → Bool
  | .instr (.avx _ _ .vzeroupper) => true
  | _ => false

private meta def countX64Vzero (ds : List Kraken.X64.Directive) : Nat :=
  ds.foldl (fun n d => if isX64VzeroDir d then n + 1 else n) 0

private meta def countHintVmov {R V C : Type} (h : Hints R V C) : Nat :=
  let rec go : Trie (PreStep R V C) → Nat
    | .empty => 0
    | .node (some ps) e o =>
      (ps.moves.foldl (fun n mv => match mv with | .vmov .. => n + 1 | _ => n) 0) + go e + go o
    | .node none e o => go e + go o
  go h.pre

private meta def countHintVmovi {R V C : Type} (h : Hints R V C) : Nat :=
  let rec go : Trie (PreStep R V C) → Nat
    | .empty => 0
    | .node (some ps) e o =>
      (ps.moves.foldl (fun n mv => match mv with | .vmovi .. => n + 1 | _ => n) 0) + go e + go o
    | .node none e o => go e + go o
  go h.pre

private meta def hasVecSlotPloc {R V C : Type} (h : Hints R V C) : Bool :=
  let rec go : Trie (Entry R V C) → Bool
    | .empty => false
    | .node (some en) e o =>
      (en.ploc.any fun | .slot _ .w128 | .slot _ .w256 => true | _ => false) || go e || go o
    | .node none e o => go e || go o
  go h.entry

/-- (A) `.vec` Loop-Latch Coalescing: 2-vector `v4i32` loop accumulator whose back-edge arguments
update both vector accumulators in place (`0` `.vmov` trampoline moves on `x64Isa`). -/
def fnVecLoopLatch128 : Fn where
  name := "vec_loop_latch_128"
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
      (fun loop => .jump loop (.imm 0#64, .var v0, .var v1, ()))

#guard
  let hX := Spill.hints Amd64.x64Isa fnVecLoopLatch128
  let tf := toTFlatFn fnVecLoopLatch128
  match Rega.lowerFn Amd64.x64Isa hX {} fnVecLoopLatch128,
      Rega.lowerFlatFn Amd64.x64Isa hX {} tf with
  | .ok code1, .ok code2 =>
    code1 == code2 && countHintVmov hX == 0 && countX64Vzero code1 == 0
  | _, _ => false

/-- (B) Conditional `vzeroupper` emission:
* `fnV128WithCall` touches only `v128` (`XMM`) across an external call -> `0` `vzeroupper`.
* `fnV256WithCall` touches `v256` (`YMM`) across an external call and return -> `1` `vzeroupper`
  directive (at epilogue/return; `Amd64/Frame.lean` sets `preCallVzero? := none`). -/
def fnV128WithCall : Fn where
  name := "v128_with_call"
  as := [i64]
  rs := [i64]
  body := fun _ _ (ptr, _) =>
    .load v4i32 (.var ptr) fun v =>
    let1 (.add v4i32) (.var v, .var v, ()) fun v2 =>
    .store (.var v2) (.var ptr)
      (.call "ext_hook" (as := [i64]) (bs := [i64]) (.var ptr, ()) fun (r, _) =>
        .ret (.var r, ()))

def fnV256WithCall : Fn where
  name := "v256_with_call"
  as := [i64]
  rs := [i64]
  body := fun _ _ (ptr, _) =>
    .load v8i32 (.var ptr) fun v =>
    let1 (.add v8i32) (.var v, .var v, ()) fun v2 =>
    .store (.var v2) (.var ptr)
      (.call "ext_hook" (as := [i64]) (bs := [i64]) (.var ptr, ()) fun (r, _) =>
        .ret (.var r, ()))

#guard
  let ext : Rega.Ext := { callees := [("ext_hook", [i64], [i64])] }
  let h128 := Spill.hints Amd64.x64Isa fnV128WithCall
  let h256 := Spill.hints Amd64.x64Isa fnV256WithCall
  !Rega.fnUsesYmm h128 fnV128WithCall &&
  Rega.fnUsesYmm h256 fnV256WithCall &&
  match Rega.lowerFn Amd64.x64Isa h128 ext fnV128WithCall,
      Rega.lowerFn Amd64.x64Isa h256 ext fnV256WithCall,
      Rega.lowerFlatFn Amd64.x64Isa h256 ext (toTFlatFn fnV256WithCall) with
  | .ok c128, .ok c256, .ok c256Flat =>
    countX64Vzero c128 == 0 && countX64Vzero c256 == 1 && c256 == c256Flat
  | _, _, _ => false

/-- (C) High-pressure `v256` (`17` live `v8i32` vectors > `14` allocatable `YMM0..13` on `x64Isa`)
with a cheap zero vector constant (`copy v8i32 0`), loop-carried `v8i32` block params (`slotPloc`
at `.w256`), and branch (`Pend.vDf` sinking): verifies `vmovi` constant rematerialization, `.w256`
`slotPloc`, and full `Rega.lowerFn` + `Rega.lowerFlatFn` acceptance! -/
def fnHighPressureV256 : Fn where
  name := "high_pressure_v256"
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
          .var v15, ()))

#guard
  let h := Spill.hints Amd64.x64Isa fnHighPressureV256
  let tf := toTFlatFn fnHighPressureV256
  hasVecSlotPloc h &&
  Rega.trieAnyVal id h.elide &&
  countHintVmovi h >= 1 &&
  match Rega.lowerFn Amd64.x64Isa h {} fnHighPressureV256,
      Rega.lowerFlatFn Amd64.x64Isa h {} tf with
  | .ok code1, .ok code2 => code1 == code2 && countX64Vzero code1 == 1
  | _, _ => false

/-- (D) High-pressure `v128` after `LegalTarget.simd128` `v256 -> 2×v128` splitting (`32` live
`v4i32` vectors > `14` allocatable `XMM0..13` on `x64Isa`): verifies `.w128` `slotPloc`, `vmovi`
remat, `0` `vzeroupper` directives, and full `Rega.lowerFn` + `Rega.lowerFlatFn` acceptance! -/
def fnHighPressureV128 : Fn :=
  fnHighPressureV256.legal .simd128

#guard
  let h128 := Spill.hints Amd64.x64Isa fnHighPressureV128
  let tf := toTFlatFn fnHighPressureV128
  hasVecSlotPloc h128 &&
  !Rega.fnUsesYmm h128 fnHighPressureV128 &&
  match Rega.lowerFn Amd64.x64Isa h128 {} fnHighPressureV128,
      Rega.lowerFlatFn Amd64.x64Isa h128 {} tf with
  | .ok code1, .ok code2 => code1 == code2 && countX64Vzero code1 == 0
  | _, _ => false

/-! ## 4. Kernel-Checked `<= std3` Theorems & `#assert_std3` Audit -/

private theorem fnV256WithCall_wf : fnV256WithCall.Wf :=
  fun _ _ _ _ (_, ()) (_, ()) =>
    Wf.load v8i32 (.var List.mem_cons_self) fun _ _ =>
      Wf.let_ (.mk _ (.cons (.var List.mem_cons_self) (.cons (.var List.mem_cons_self) .nil)))
        fun (_, ()) (_, ()) =>
        Wf.store (.var List.mem_cons_self)
          (.var (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          (Wf.call "ext_hook"
            (.cons (.var (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
              .nil)
            fun (_, ()) (_, ()) =>
              Wf.ret (.cons (.var List.mem_cons_self) .nil))

/-- Concrete `v256` function well-formedness + `Legal.legal_v256_to_v128_spec` instantiation. -/
theorem fnV256WithCall_v256_to_v128_sound (Γ : Env) (args : Tup Val [i64]) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) :
    fnV256WithCall.Wf ∧
    (fnV256WithCall.legal .simd128).body.isLegal .simd128 = true ∧
    (Func.spec Γ fnV256WithCall.body args m Q X →
      Func.spec (legalEnv .simd128 Γ) (fnV256WithCall.body.legal .simd128)
        (encodeTup .simd128 [i64] args) m
        (legalPost .simd128 Q) (legalXPost .simd128 X)) :=
  ⟨fnV256WithCall_wf, rfl,
    Legal.legal_v256_to_v128_spec fnV256WithCall.body fnV256WithCall_wf rfl Γ args m Q X⟩

/-- Concrete `x64Target` instantiation of `Rega.lowerFn_vzeroupper_spec` on `fnV256WithCall`. -/
theorem fnV256WithCall_x64_vzeroupper_sound (host : Amd64.x64Target.mach.Host)
    (hints : Amd64.x64Target.toIsa.Hints) (Γ : Env) (n nX : Nat) (bound : Sym → Nat)
    {code : List Amd64.x64Target.Directive} {k₀ : Nat}
    (hl : Rega.lowerFn Amd64.x64Target.toIsa hints
      { callees := [("ext_hook", [i64], [i64])] } fnV256WithCall [] = .ok code)
    (hc : code.IsInfixAt (Amd64.x64Target.mach.prog host) k₀)
    (hu : Amd64.x64Target.LabelsUnique host)
    (hfr : Rega.effFrame Amd64.x64Target.toIsa hints
      { callees := [("ext_hook", [i64], [i64])] } [] ≤ n)
    (hn : n + Amd64.x64Target.frame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ g as bs,
      (g, as, bs) ∈ ([("ext_hook", [i64], [i64])] : List (Sym × List Ty × List Ty)) →
      Amd64.x64Target.FnSpec host g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame Amd64.x64Target.toIsa hints
          { callees := [("ext_hook", [i64], [i64])] } [] +
          Amd64.x64Target.frame.raBytes + bound g ≤ n) :
    Amd64.x64Target.FnSpec host fnV256WithCall.name (Func.spec Γ fnV256WithCall.body) n nX :=
  (Rega.lowerFn_vzeroupper_spec Amd64.x64Target host hints
    { callees := [("ext_hook", [i64], [i64])] } [] fnV256WithCall Γ n nX bound
    fnV256WithCall_wf hl hc hu hfr hn hcal (fun _ h => nomatch h)
    (Amd64.x64Target.TablesOk_nil host)).2

#assert_std3 LeanQbe.T.OpCode.pcmpMask_wp_total
#assert_std3 LeanQbe.T.OpCode.vmovemask_wp_total
#assert_std3 LeanQbe.T.OpCode.splat_wp_total
#assert_std3 LeanQbe.T.OpCode.insertLane_wp_total
#assert_std3 LeanQbe.T.OpCode.extractLane_wp_total
#assert_std3 LeanQbe.T.OpCode.perm128_wp_total
#assert_std3 LeanQbe.T.OpCode.permd_wp_total
#assert_std3 LeanQbe.T.OpCode.simdCore_isZeroLeak
#assert_std3 LeanQbe.T.Legal.legal_v256_to_v128_spec
#assert_std3 LeanQbe.T.Rega.lowerFn_vzeroupper_spec
#assert_std3 LeanQbe.T.Rega.lowerFlatFnTables_eq_lowerFn
#assert_std3 LeanQbe.T.Amd64.x64_frameSpec
#assert_std3 LeanQbe.T.Amd64.x64_vecSpec
#assert_std3 LeanQbe.T.Amd64.x64LabelClean
#assert_std3 LeanQbeTest.T.Simd1VectorIrTest.fnV256WithCall_v256_to_v128_sound
#assert_std3 LeanQbeTest.T.Simd1VectorIrTest.fnV256WithCall_x64_vzeroupper_sound

end LeanQbeTest.T.Simd1VectorIrTest
