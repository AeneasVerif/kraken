module

public import LeanQbe.T.CopyWiden
public import LeanQbe.T.Module
import LeanQbe.T.CopyWidenLemmas
import LeanQbe.T.FlatInterp
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Opt
import Kraken.Mem
import LeanQbeTest.T.Common.MemFixtures
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.CopyWiden
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Opt
meta import LeanQbe.T.Module
meta import LeanQbe.T.Ty
meta import LeanQbe.T.IL
meta import LeanQbe.T.Flat
meta import Kraken.Mem
meta import LeanQbeTest.T.Common.MemFixtures

/-!
# Tests of `LeanQbe.T.CopyWiden`

Covers:
1. 1-stream `u32` copy loop (`copy1U32`, 1-IV `i64`): widening emits 8-byte `i64` load/store,
   preserves `Func.Wf`, `checkTFlat`, `callsOk`, and matches scalar execution on both disjoint
   fast paths (even & odd lengths) and overlapping fallback paths (`dst = src + 4`).
2. 2-stream `u64` multi-IV copy loop (`copy2U64`, 2-IV `i32` `(i, o)`): tests both
   `useVec16 := true` (`v4i32` 16-byte loads/stores) and `useVec16 := false` (paired 8-byte `i64`
   loads/stores), plus disjoint fast path, odd tail, overlapping fallback, and secondary `i32` IV
   wrap-around (`o = 0xFFFFFFFF`).
3. 4-stream `(u32 + 3×u64)` multi-IV copy loop (`copy4Arisca`, exact shape of `ar_merge_products`):
   verifies `v4i32` (when `useVec16 := true`) and paired `i64` (when `useVec16 := false`) widening,
   plus concrete execution parity on disjoint fast paths and overlapping fallback paths.
4. Guard & negative cases: `maxFnSize := 1`, non-unit stride (`+2`), non-copy loop.
5. `Module.copyWiden_ok` and `#print axioms` (`<= std3`) across all exported `CopyWiden` theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CopyWidenTest

open LeanQbe.T LeanQbeTest.T.Common.MemFixtures

/-! ## 1. Test Loop Fixtures (exported for X64/Arm64 codegen tests) -/

/-- 1-stream `u32` 1-IV (`i64`) copy loop: `for (i = 0; i < n; i++) dst[i] = src[i]`. -/
@[expose] public def copy1U32 : Func [i64, i64, i64] [i64] := fun _ _ (dst, src, n, ()) =>
  loop1 (ts := [i64])
    (fun loop (i, ()) =>
      .let_ (op2 (.ult i64) (.var i) (.var n)) fun (cond, ()) =>
      .jnz (.var cond)
        (.let_ (op2 (.shl i64) (.var i) (.imm 2)) fun (off, ()) =>
         .let_ (op2 (.add i64) (.var src) (.var off)) fun (ps, ()) =>
         .load i32 (.var ps) fun v =>
         .let_ (op2 (.add i64) (.var dst) (.var off)) fun (pd, ()) =>
         .store (t := i32) (.var v) (.var pd)
           (.let_ (op2 (.add i64) (.var i) (.imm 1)) fun (i', ()) =>
            .jump loop (.var i', ())))
        (.ret (.var i, ())))
    (fun loop => .jump loop (.imm 0, ()))

/-- 2-stream `u64` 2-IV (`i32`) copy loop:
`for (i, o; i < n; i++, o++) { d0[o] = s0[i]; d1[o] = s1[i]; }`. -/
@[expose] public def copy2U64 : Func [i64, i64, i64, i64, i32, i32, i32] [i32] :=
  fun _ _ (d0, d1, s0, s1, o0, i0, n, ()) =>
  loop1 (ts := [i32, i32])
    (fun loop (o, i, ()) =>
      .let_ (op2 (.ult i32) (.var i) (.var n)) fun (cond, ()) =>
      .jnz (.var cond)
        (.let_ (op1 (.zext 32 64) (.var i)) fun (i64v, ()) =>
         .let_ (op2 (.shl i64) (.var i64v) (.imm 3)) fun (si, ()) =>
         .let_ (op1 (.zext 32 64) (.var o)) fun (o64v, ()) =>
         .let_ (op2 (.shl i64) (.var o64v) (.imm 3)) fun (so, ()) =>
         .let_ (op2 (.add i64) (.var s0) (.var si)) fun (ps0, ()) =>
         .load i64 (.var ps0) fun v0 =>
         .let_ (op2 (.add i64) (.var d0) (.var so)) fun (pd0, ()) =>
         .store (t := i64) (.var v0) (.var pd0)
           (.let_ (op2 (.add i64) (.var s1) (.var si)) fun (ps1, ()) =>
            .load i64 (.var ps1) fun v1 =>
            .let_ (op2 (.add i64) (.var d1) (.var so)) fun (pd1, ()) =>
            .store (t := i64) (.var v1) (.var pd1)
              (.let_ (op2 (.add i32) (.var o) (.imm 1)) fun (o', ()) =>
               .let_ (op2 (.add i32) (.var i) (.imm 1)) fun (i', ()) =>
               .jump loop (.var o', .var i', ()))))
        (.ret (.var o, ())))
    (fun loop => .jump loop (.var o0, .var i0, ()))

/-- 4-stream `(u32 + 3×u64)` 2-IV (`i32`) copy loop modeled on Arisca's `ar_merge_products`:
`for (; i < n; i++, o++) { dm[o]=sm[i]; ds[o]=ss[i]; dl[o]=sl[i]; dh[o]=sh[i]; }`. -/
@[expose] public def copy4Arisca :
    Func [i64, i64, i64, i64, i64, i64, i64, i64, i32, i32, i32] [i32] :=
  fun _ _ (dm, ds, dl, dh, sm, ss, sl, sh, o0, i0, n, ()) =>
  loop1 (ts := [i32, i32])
    (fun loop (o, i, ()) =>
      .let_ (op2 (.ult i32) (.var i) (.var n)) fun (cond, ()) =>
      .jnz (.var cond)
        (.let_ (op1 (.zext 32 64) (.var i)) fun (i64v, ()) =>
         .let_ (op1 (.zext 32 64) (.var o)) fun (o64v, ()) =>
         .let_ (op2 (.shl i64) (.var i64v) (.imm 2)) fun (si4, ()) =>
         .let_ (op2 (.add i64) (.var sm) (.var si4)) fun (psm, ()) =>
         .load i32 (.var psm) fun vm =>
         .let_ (op2 (.shl i64) (.var o64v) (.imm 2)) fun (so4, ()) =>
         .let_ (op2 (.add i64) (.var dm) (.var so4)) fun (pdm, ()) =>
         .store (t := i32) (.var vm) (.var pdm)
           (.let_ (op2 (.shl i64) (.var i64v) (.imm 3)) fun (si8, ()) =>
            .let_ (op2 (.shl i64) (.var o64v) (.imm 3)) fun (so8, ()) =>
            .let_ (op2 (.add i64) (.var ss) (.var si8)) fun (pss, ()) =>
            .load i64 (.var pss) fun vs =>
            .let_ (op2 (.add i64) (.var ds) (.var so8)) fun (pds, ()) =>
            .store (t := i64) (.var vs) (.var pds)
              (.let_ (op2 (.add i64) (.var sl) (.var si8)) fun (psl, ()) =>
               .load i64 (.var psl) fun vl =>
               .let_ (op2 (.add i64) (.var dl) (.var so8)) fun (pdl, ()) =>
               .store (t := i64) (.var vl) (.var pdl)
                 (.let_ (op2 (.add i64) (.var sh) (.var si8)) fun (psh, ()) =>
                  .load i64 (.var psh) fun vh =>
                  .let_ (op2 (.add i64) (.var dh) (.var so8)) fun (pdh, ()) =>
                  .store (t := i64) (.var vh) (.var pdh)
                    (.let_ (op2 (.add i32) (.var o) (.imm 1)) fun (o', ()) =>
                     .let_ (op2 (.add i32) (.var i) (.imm 1)) fun (i', ()) =>
                     .jump loop (.var o', .var i', ()))))))
        (.ret (.var o, ())))
    (fun loop => .jump loop (.var o0, .var i0, ()))

/-- SysV-ABI-compatible 4-arg wrapper around `copy2U64` loading pointers from `ctx[0..3]`. -/
@[expose] public def copy2U64Abi : Func [i64, i32, i32, i32] [i32] :=
  fun V L (ctx, o0, i0, n, ()) =>
    .load i64 (.var ctx) fun d0 =>
    .let_ (op2 (.add i64) (.var ctx) (.imm 8)) fun (p1, ()) =>
    .load i64 (.var p1) fun d1 =>
    .let_ (op2 (.add i64) (.var ctx) (.imm 16)) fun (p2, ()) =>
    .load i64 (.var p2) fun s0 =>
    .let_ (op2 (.add i64) (.var ctx) (.imm 24)) fun (p3, ()) =>
    .load i64 (.var p3) fun s1 =>
    copy2U64 V L (d0, d1, s0, s1, o0, i0, n, ())

/-- SysV-ABI-compatible 4-arg wrapper around `copy4Arisca` loading pointers from `ctx[0..7]`. -/
@[expose] public def copy4AriscaAbi : Func [i64, i32, i32, i32] [i32] :=
  fun V L (ctx, o0, i0, n, ()) =>
    .load i64 (.var ctx) fun dm =>
    .let_ (op2 (.add i64) (.var ctx) (.imm 8)) fun (p1, ()) =>
    .load i64 (.var p1) fun ds =>
    .let_ (op2 (.add i64) (.var ctx) (.imm 16)) fun (p2, ()) =>
    .load i64 (.var p2) fun dl =>
    .let_ (op2 (.add i64) (.var ctx) (.imm 24)) fun (p3, ()) =>
    .load i64 (.var p3) fun dh =>
    .let_ (op2 (.add i64) (.var ctx) (.imm 32)) fun (p4, ()) =>
    .load i64 (.var p4) fun sm =>
    .let_ (op2 (.add i64) (.var ctx) (.imm 40)) fun (p5, ()) =>
    .load i64 (.var p5) fun ss =>
    .let_ (op2 (.add i64) (.var ctx) (.imm 48)) fun (p6, ()) =>
    .load i64 (.var p6) fun sl =>
    .let_ (op2 (.add i64) (.var ctx) (.imm 56)) fun (p7, ()) =>
    .load i64 (.var p7) fun sh =>
    copy4Arisca V L (dm, ds, dl, dh, sm, ss, sl, sh, o0, i0, n, ())

/-- Negative fixture: non-unit step (`i += 2`) must NOT be widened. -/
def nonUnitStepLoop : Func [i64, i64, i64] [i64] := fun _ _ (dst, src, n, ()) =>
  loop1 (ts := [i64])
    (fun loop (i, ()) =>
      .let_ (op2 (.ult i64) (.var i) (.var n)) fun (cond, ()) =>
      .jnz (.var cond)
        (.let_ (op2 (.shl i64) (.var i) (.imm 3)) fun (off, ()) =>
         .let_ (op2 (.add i64) (.var src) (.var off)) fun (ps, ()) =>
         .load i64 (.var ps) fun v =>
         .let_ (op2 (.add i64) (.var dst) (.var off)) fun (pd, ()) =>
         .store (t := i64) (.var v) (.var pd)
           (.let_ (op2 (.add i64) (.var i) (.imm 2)) fun (i', ()) =>
            .jump loop (.var i', ())))
        (.ret (.var i, ())))
    (fun loop => .jump loop (.imm 0, ()))

/-- Negative fixture: load + add + store (not a pure copy) must NOT be widened. -/
def nonCopyArithLoop : Func [i64, i64, i64] [i64] := fun _ _ (dst, src, n, ()) =>
  loop1 (ts := [i64])
    (fun loop (i, ()) =>
      .let_ (op2 (.ult i64) (.var i) (.var n)) fun (cond, ()) =>
      .jnz (.var cond)
        (.let_ (op2 (.shl i64) (.var i) (.imm 3)) fun (off, ()) =>
         .let_ (op2 (.add i64) (.var src) (.var off)) fun (ps, ()) =>
         .load i64 (.var ps) fun v =>
         .let_ (op2 (.add i64) (.var v) (.imm 1)) fun (v1, ()) =>
         .let_ (op2 (.add i64) (.var dst) (.var off)) fun (pd, ()) =>
         .store (t := i64) (.var v1) (.var pd)
           (.let_ (op2 (.add i64) (.var i) (.imm 1)) fun (i', ()) =>
            .jump loop (.var i', ())))
        (.ret (.var i, ())))
    (fun loop => .jump loop (.imm 0, ()))

/-- `ZeroPeel`-shaped 8-store `i64` constant-fill loop (`64B/iter`), vectorized by
`CopyWiden.widenFillVec16Single` to `1 × movups` load + `4 × movups` stores when
`useVec16 := true`. -/
@[expose] public def fillWide8U64 : Func [i64, i64, i64] [i64] :=
  fun _ _ (dst, init, lim, ()) =>
  loop1 (ts := [i64])
    (fun loop (i, ()) =>
      .let_ (op2 (.ule i64) (.var i) (.var lim)) fun (cond, ()) =>
      .jnz (.var cond)
        (.let_ (op2 (.shl i64) (.var i) (.imm 3)) fun (off, ()) =>
         .let_ (op2 (.add i64) (.var dst) (.var off)) fun (p0, ()) =>
         .store (t := i64) (.imm 0x0102030405060708#64) (.var p0)
           (.let_ (op2 (.add i64) (.var p0) (.imm 8)) fun (p1, ()) =>
            .store (t := i64) (.imm 0x0102030405060708#64) (.var p1)
              (.let_ (op2 (.add i64) (.var p0) (.imm 16)) fun (p2, ()) =>
               .store (t := i64) (.imm 0x0102030405060708#64) (.var p2)
                 (.let_ (op2 (.add i64) (.var p0) (.imm 24)) fun (p3, ()) =>
                  .store (t := i64) (.imm 0x0102030405060708#64) (.var p3)
                    (.let_ (op2 (.add i64) (.var p0) (.imm 32)) fun (p4, ()) =>
                     .store (t := i64) (.imm 0x0102030405060708#64) (.var p4)
                       (.let_ (op2 (.add i64) (.var p0) (.imm 40)) fun (p5, ()) =>
                        .store (t := i64) (.imm 0x0102030405060708#64) (.var p5)
                          (.let_ (op2 (.add i64) (.var p0) (.imm 48)) fun (p6, ()) =>
                           .store (t := i64) (.imm 0x0102030405060708#64) (.var p6)
                             (.let_ (op2 (.add i64) (.var p0) (.imm 56)) fun (p7, ()) =>
                              .store (t := i64) (.imm 0x0102030405060708#64) (.var p7)
                                (.let_ (op2 (.add i64) (.var i) (.imm 8)) fun (i', ()) =>
                                 .jump loop (.var i', ()))))))))))
        (.ret (.var i, ())))
    (fun loop => .jump loop (.var init, ()))

/-! ## 2. Structural Widening & AST Shape Checks -/

mutual
private def countLoadTy {rs : List Ty} (ty : Ty) : TFlat rs → Nat
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .store _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k | .callInd _ _ _ k =>
      countLoadTy ty k
  | .load t _ k => (if t == ty then 1 else 0) + countLoadTy ty k
  | .jnz _ t e => countLoadTy ty t + countLoadTy ty e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => 0
  | .group bs k => countLoadTyB ty bs + countLoadTy ty k
  | .stackalloc _ _ _ body k => countLoadTy ty body + countLoadTy ty k

private def countLoadTyB {rs : List Ty} (ty : Ty) : {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => countLoadTy ty b + countLoadTyB ty bs
end

mutual
private def countStoreTy {rs : List Ty} (ty : Ty) : TFlat rs → Nat
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k | .callInd _ _ _ k =>
      countStoreTy ty k
  | .store (t := t) _ _ k => (if t == ty then 1 else 0) + countStoreTy ty k
  | .jnz _ t e => countStoreTy ty t + countStoreTy ty e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => 0
  | .group bs k => countStoreTyB ty bs + countStoreTy ty k
  | .stackalloc _ _ _ body k => countStoreTy ty body + countStoreTy ty k

private def countStoreTyB {rs : List Ty} (ty : Ty) : {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => countStoreTy ty b + countStoreTyB ty bs
end

#guard tflatLoops (TFlat.copyWidenWith { useVec16 := true } (reifyFunc copy1U32)) == 2
#guard countLoadTy i64
  (TFlat.copyWidenWith { useVec16 := true, useVec16U32 := false } (reifyFunc copy1U32)) == 4
#guard countLoadTy v4i32
  (TFlat.copyWidenWith { useVec16 := true } (reifyFunc copy1U32)) == 2
#guard Func.checkTFlat (Func.copyWidenWith { useVec16 := true } copy1U32) == true

#guard tflatLoops (TFlat.copyWidenWith { useVec16 := true } (reifyFunc copy2U64)) == 2
#guard countLoadTy v4i32 (TFlat.copyWidenWith { useVec16 := true } (reifyFunc copy2U64)) == 2
#guard tflatLoops (TFlat.copyWidenWith { useVec16 := false } (reifyFunc copy2U64)) == 2
#guard countLoadTy v4i32 (TFlat.copyWidenWith { useVec16 := false } (reifyFunc copy2U64)) == 0
#guard countLoadTy i64 (TFlat.copyWidenWith { useVec16 := false } (reifyFunc copy2U64)) == 10
#guard Func.checkTFlat (Func.copyWidenWith { useVec16 := true } copy2U64) == true
#guard Func.checkTFlat (Func.copyWidenWith { useVec16 := false } copy2U64) == true

#guard tflatLoops (TFlat.copyWidenWith { useVec16 := true } (reifyFunc copy4Arisca)) == 2
#guard countLoadTy v4i32 (TFlat.copyWidenWith { useVec16 := true } (reifyFunc copy4Arisca)) == 3
#guard countLoadTy i64 (TFlat.copyWidenWith { useVec16 := true } (reifyFunc copy4Arisca)) == 4
#guard tflatLoops (TFlat.copyWidenWith { useVec16 := false } (reifyFunc copy4Arisca)) == 2
#guard countLoadTy v4i32 (TFlat.copyWidenWith { useVec16 := false } (reifyFunc copy4Arisca)) == 0
#guard countLoadTy i64 (TFlat.copyWidenWith { useVec16 := false } (reifyFunc copy4Arisca)) == 17
#guard Func.checkTFlat (Func.copyWidenWith { useVec16 := true } copy4Arisca) == true
#guard Func.checkTFlat (Func.copyWidenWith { useVec16 := false } copy4Arisca) == true

-- Guards & negative cases remain unchanged (1 loop)
#guard tflatLoops (TFlat.copyWidenWith { maxFnSize := 1 } (reifyFunc copy4Arisca)) == 1
#guard tflatLoops (TFlat.copyWidenWith { useVec16 := true } (reifyFunc nonUnitStepLoop)) == 1
#guard tflatLoops (TFlat.copyWidenWith { useVec16 := true } (reifyFunc nonCopyArithLoop)) == 1

-- Constant-fill `v4i32` widening (`widenFillVec16Single`): 1 load + 4 stores (`useVec16 := true`)
#guard countLoadTy v4i32 (TFlat.copyWidenWith { useVec16 := true } (reifyFunc fillWide8U64)) == 1
#guard countStoreTy v4i32 (TFlat.copyWidenWith { useVec16 := true } (reifyFunc fillWide8U64)) == 4
#guard countLoadTy v4i32 (TFlat.copyWidenWith { useVec16 := false } (reifyFunc fillWide8U64)) == 0
#guard countStoreTy v4i32 (TFlat.copyWidenWith { useVec16 := false } (reifyFunc fillWide8U64)) == 0
#guard Func.checkTFlat (Func.copyWidenWith { useVec16 := true } fillWide8U64) == true
#guard Func.checkTFlat (Func.copyWidenWith { useVec16 := false } fillWide8U64) == true

/-! ## 3. Concrete Execution: Disjoint Fast Path & Overlapping Fallback Path -/

private def emptyMod : Module := { fns := [], externs := [] }

private def sameResult {rs : List Ty} [DecidableEq (Tup Val rs)]
    (addrs : List (BitVec 64 × Nat)) (r1 r2 : InterpResult rs) : Bool :=
  match r1, r2 with
  | .ok v1 m1, .ok v2 m2 =>
    decide (v1 = v2) && addrs.all fun (b, len) => readMemRange m1 b len == readMemRange m2 b len
  | _, _ => false

-- 1-stream u32: disjoint (n=7, odd tail), overlapping (dst = src + 4), and zero count
private def check1U32 (dst src : BitVec 64) (n : Nat) : Bool :=
  let m0 := seedMemRange 0x1000#64 64 1 (seedMemRange 0x2000#64 64 99 ∅)
  let args : Tup Val [i64, i64, i64] := (dst, src, BitVec.ofNat 64 n, ())
  let rOrig := interpFunc emptyMod 500 copy1U32 args m0
  let rWide := interpFunc emptyMod 500 (Func.copyWidenWith { useVec16 := true } copy1U32) args m0
  sameResult [(0x1000#64, 64), (0x2000#64, 64)] rOrig rWide

#guard check1U32 0x2000#64 0x1000#64 7   -- disjoint fast path + odd tail
#guard check1U32 0x2000#64 0x1000#64 6   -- disjoint fast path (even)
#guard check1U32 0x1004#64 0x1000#64 6   -- overlapping dst = src + 4 (fallback!)
#guard check1U32 0x1000#64 0x1000#64 5   -- self-alias dst = src (fallback!)
#guard check1U32 0x2000#64 0x1000#64 1   -- rem = 1 < 2 (fallback!)
#guard check1U32 0x2000#64 0x1000#64 0   -- empty loop

-- 2-stream u64 (2-IV i32): disjoint, overlapping, and wrapping secondary IV (o0 = 0xFFFFFFFF)
private def check2U64 (useVec16 : Bool) (d0 d1 s0 s1 : BitVec 64) (o0 i0 n : Nat) : Bool :=
  let m0 := seedMemRange 0x1000#64 128 3 (seedMemRange 0x2000#64 128 77 ∅)
  let args : Tup Val [i64, i64, i64, i64, i32, i32, i32] :=
    (d0, d1, s0, s1, BitVec.ofNat 32 o0, BitVec.ofNat 32 i0, BitVec.ofNat 32 n, ())
  let rOrig := interpFunc emptyMod 800 copy2U64 args m0
  let rWide := interpFunc emptyMod 800 (Func.copyWidenWith { useVec16 } copy2U64) args m0
  sameResult [(0x1000#64, 128), (0x2000#64, 128)] rOrig rWide

#guard check2U64 true  0x2000#64 0x2040#64 0x1000#64 0x1040#64 1 1 6  -- disjoint vec16 + odd tail
#guard check2U64 false 0x2000#64 0x2040#64 0x1000#64 0x1040#64 1 1 6  -- disjoint paired i64
#guard check2U64 true  0x1008#64 0x2040#64 0x1000#64 0x1040#64 0 0 5  -- overlap d0 = s0 + 8
#guard check2U64 true  0x2000#64 0x2008#64 0x1000#64 0x1040#64 0 0 5  -- dst overlap d1 = d0 + 8
#guard check2U64 true  0x2000#64 0x2040#64 0x1000#64 0x1040#64 0 0 1  -- rem = 1

-- Secondary i32 IV wrap-around: o0 = 0xFFFFFFFF wraps to 0 on step 1 -> fallback to scalar loop
private def check2U64Wrap : Bool :=
  let base0 : BitVec 64 := 0x100000000#64
  let m0 := seedMemRange 0x1000#64 64 5
    (seedMemRange 0x1040#64 64 11
      (seedMemRange (base0 + (0xFFFFFFFF#64 <<< 3)) 16 21
        (seedMemRange base0 32 31
          (seedMemRange (base0 + 0x1000#64 + (0xFFFFFFFF#64 <<< 3)) 16 41
            (seedMemRange (base0 + 0x1000#64) 32 51 ∅)))))
  let args : Tup Val [i64, i64, i64, i64, i32, i32, i32] :=
    (base0, base0 + 0x1000#64, 0x1000#64, 0x1040#64, 0xFFFFFFFF#32, 0#32, 3#32, ())
  let rOrig := interpFunc emptyMod 800 copy2U64 args m0
  let rWide := interpFunc emptyMod 800 (Func.copyWidenWith { useVec16 := true } copy2U64) args m0
  sameResult
    [(base0 + (0xFFFFFFFF#64 <<< 3), 8), (base0, 16),
     (base0 + 0x1000#64 + (0xFFFFFFFF#64 <<< 3), 8), (base0 + 0x1000#64, 16)] rOrig rWide

#guard check2U64Wrap

-- 4-stream (u32 + 3×u64) Arisca shape: disjoint fast path (vec16 & scalar) + overlap fallback
private def check4Arisca (useVec16 : Bool) (dm ds dl dh sm ss sl sh : BitVec 64)
    (o0 i0 n : Nat) : Bool :=
  let m0 := seedMemRange 0x1000#64 256 7 (seedMemRange 0x2000#64 256 123 ∅)
  let args : Tup Val [i64, i64, i64, i64, i64, i64, i64, i64, i32, i32, i32] :=
    (dm, ds, dl, dh, sm, ss, sl, sh,
     BitVec.ofNat 32 o0, BitVec.ofNat 32 i0, BitVec.ofNat 32 n, ())
  let rOrig := interpFunc emptyMod 1500 copy4Arisca args m0
  let rWide := interpFunc emptyMod 1500 (Func.copyWidenWith { useVec16 } copy4Arisca) args m0
  sameResult [(0x1000#64, 256), (0x2000#64, 256)] rOrig rWide

#guard check4Arisca true  0x2000#64 0x2040#64 0x2080#64 0x20C0#64
                          0x1000#64 0x1040#64 0x1080#64 0x10C0#64 1 0 5  -- disjoint vec16, odd
#guard check4Arisca false 0x2000#64 0x2040#64 0x2080#64 0x20C0#64
                          0x1000#64 0x1040#64 0x1080#64 0x10C0#64 1 0 5  -- disjoint paired i64
#guard check4Arisca true  0x2000#64 0x2040#64 0x2080#64 0x10C8#64
                          0x1000#64 0x1040#64 0x1080#64 0x10C0#64 0 0 4  -- dh overlaps sh
#guard check4Arisca true  0x1004#64 0x2040#64 0x2080#64 0x20C0#64
                          0x1000#64 0x1040#64 0x1080#64 0x10C0#64 0 0 4  -- dm overlaps sm

-- Constant-fill `v4i32` widening concrete parity (0, 1, 2, 3 wide iterations)
private def checkFillWide8 (init lim : Nat) : Bool :=
  let m0 := seedMemRange 0x2000#64 256 0xAA ∅
  let args : Tup Val [i64, i64, i64] :=
    (0x2000#64, BitVec.ofNat 64 init, BitVec.ofNat 64 lim, ())
  let rOrig := interpFunc emptyMod 800 fillWide8U64 args m0
  let rWide := interpFunc emptyMod 800
    (Func.copyWidenWith { useVec16 := true } fillWide8U64) args m0
  sameResult [(0x2000#64, 256)] rOrig rWide

#guard checkFillWide8 16 8   -- 0 iterations (skip)
#guard checkFillWide8 0 0    -- 1 iteration (64B)
#guard checkFillWide8 0 8    -- 2 iterations (128B)
#guard checkFillWide8 0 16   -- 3 iterations (192B)
#guard checkFillWide8 8 16   -- non-zero init (2 iterations, 128B)

/-! ## 4. Formal `Wf`, `Module.copyWiden_ok`, and Standard-Axiom Audit -/

theorem copy1U32_wf : copy1U32.Wf := by t_wf_reify
theorem copy2U64_wf : copy2U64.Wf := by t_wf_reify
theorem copy4Arisca_wf : copy4Arisca.Wf := by t_wf_reify
theorem fillWide8U64_wf : fillWide8U64.Wf := by t_wf_reify

theorem fillWide8U64_widen_wf_vec :
    (Func.copyWidenWith { useVec16 := true } fillWide8U64).Wf :=
  Func.copyWidenWith_wf { useVec16 := true } fillWide8U64_wf

theorem copy4Arisca_widen_wf_vec :
    (Func.copyWidenWith { useVec16 := true } copy4Arisca).Wf :=
  Func.copyWidenWith_wf { useVec16 := true } copy4Arisca_wf

theorem copy4Arisca_widen_wf_scalar :
    (Func.copyWidenWith { useVec16 := false } copy4Arisca).Wf :=
  Func.copyWidenWith_wf { useVec16 := false } copy4Arisca_wf

def copy1U32Fn : Fn := ⟨"copy1_u32", [i64, i64, i64], [i64], copy1U32⟩
def copy4AriscaFn : Fn :=
  ⟨"copy4_arisca", [i64, i64, i64, i64, i64, i64, i64, i64, i32, i32, i32], [i32], copy4Arisca⟩

def sampleMod : Module := { fns := [copy1U32Fn, copy4AriscaFn], externs := [] }

private def emptyEnv : Env := fun _ _ _ _ _ _ _ => False

theorem sampleMod_copyWiden_ok :
    ModuleOk emptyEnv
      { sampleMod with fns := sampleMod.fns.map (Fn.copyWiden · { useVec16 := true }) } := by
  refine Module.copyWiden_ok (Γ := emptyEnv) ?_ { useVec16 := true }
  refine ⟨by simp [Module.namesNodup, Module.names, sampleMod, copy1U32Fn, copy4AriscaFn], ?_⟩
  intro pre fn post hsplit
  dsimp only [sampleMod] at hsplit
  rcases pre with _ | ⟨a, pre⟩
  · cases hsplit
    refine ⟨copy1U32_wf, ?_, fun _ _ _ _ h => False.elim h⟩
    dsimp only [Fn.callsOk, copy1U32Fn, copy1U32, loop1, Expr.callsOk, Blocks.callsOk]
    trivial
  · rcases pre with _ | ⟨_, pre⟩
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsplit
      rcases hsplit with ⟨rfl, rfl, rfl⟩
      refine ⟨copy4Arisca_wf, ?_, fun _ _ _ _ h => False.elim h⟩
      dsimp only [Fn.callsOk, copy4AriscaFn, copy4Arisca, loop1, Expr.callsOk, Blocks.callsOk]
      trivial
    · have hlen := congrArg List.length hsplit
      simp at hlen

#assert_std3 LeanQbe.T.TFlat.wfCheck_copyWidenWith
#assert_std3 LeanQbe.T.Func.copyWidenWith_wf
#assert_std3 LeanQbe.T.Func.copyWidenWith_spec
#assert_std3 LeanQbe.T.Func.copyWidenWith_callsOk
#assert_std3 LeanQbe.T.Func.copyWiden_wf
#assert_std3 LeanQbe.T.Func.copyWiden_spec
#assert_std3 LeanQbe.T.Func.copyWiden_callsOk
#assert_std3 LeanQbe.T.Fn.copyWiden_wf
#assert_std3 LeanQbe.T.Fn.copyWiden_spec
#assert_std3 LeanQbe.T.Fn.copyWiden_callsOk
#assert_std3 LeanQbe.T.Module.copyWiden_ok
#assert_std3 LeanQbeTest.T.CopyWidenTest.sampleMod_copyWiden_ok

end LeanQbeTest.T.CopyWidenTest
