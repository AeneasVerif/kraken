/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.CopyWiden
import LeanQbe.T.CopyWidenLemmas
import LeanQbe.T.ZeroPeel
import LeanQbe.T.ZeroPeelLemmas
import LeanQbe.T.FlatInterp
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Opt
import LeanQbe.T.Driver
import LeanQbe.T.MainFlat
import LeanQbe.T.Arm64.Isa
import LeanQbe.T.Arm64.VecTarg
import LeanQbe.T.Arm64.AsmV2.ElfLower
import LeanQbe.T.Native.Std3Guard
import Kraken.Mem
meta import LeanQbe.T.CopyWiden
meta import LeanQbe.T.ZeroPeel
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Opt
meta import LeanQbe.T.Driver
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.VecTarg
meta import LeanQbe.T.Arm64.AsmV2.ElfLower
meta import LeanQbe.T.Ty
meta import LeanQbe.T.IL
meta import LeanQbe.T.Flat
meta import Kraken.Mem

/-!
# Tier-1 W4-COPYWIDEN-V2-NEON Verification Suite (`W4CopyWidenNeonTest`)

Leaf regression test (private imports only, zero `Amd64`/`Kraken.X64` imports) covering:
1. `ZeroPeel`/`CopyWiden` pass order (`isCopyLikeSingle` protects 1-IV `u32` copy and
   copy+poison loops from `ZeroPeel.unrollCountedSingle` scalar hijacking, while non-copy loops
   still unroll).
2. Copy+poison (`dst[i] = src[i]; src[i] = 0xFFFFFFFF`) widening (`32B/iter` via `4 × i64` or
   `2 × v4i32` + `4 × i64` splat poison) and concrete `interpFunc` parity across disjoint,
   forward-overlap, and tight-overlap cases.
3. Forward-safe overlap (`sHi ≤u dLo ∨ dLo + 32 ≤u sLo`, `kissat_defrag_vectors_impl` shape).
4. 16B/32B `u32`/`u64` widening (`copyStride = 8` for 1-stream `u32`, `4` for 1-stream `u64`).
5. Precomputed `limit = bound - stride` latch (`.cmp .ule`, zero `.sub` inside wide/unrolled loop
   bodies in both `CopyWiden` and `ZeroPeel`).
6. Multi-stream (`≥ 3` streams, `ar_merge_products` shape) `rem ≥ 4` entry threshold and
   symmetric alias-pair deduplication (`dedupIntervalPairs`).
7. AArch64 codegen on BOTH `armIsa`/`armLegalTarget` (`LDP`/`STP` pairs + `Arm64.AsmV2` ELF OK)
   and `armNeonIsa`/`armNeonLegalTarget` (`v128` NEON `VLDR .w128`/`VSTR .w128`, `ldr q`/`str q`).
8. `#assert_std3` axiom checks on `CopyWiden`, `ZeroPeel`, and `Arm64.VecTarg` theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.W4CopyWidenNeonTest

open LeanQbe.T LeanQbe.T.Arm64

/-! ## 1. Loop Fixtures -/

/-- 1-stream `u32` defrag copy loop (`kissat_defrag_vectors_impl` shape):
`for (k = 0; k < n; k++) dst[k] = src[k]`. -/
private def defragCopyU32 : Func [i64, i64, i64] [i64] := fun _ _ (dst, src, n, ()) =>
  loop1 (ts := [i64])
    (fun loop (k, ()) =>
      .let_ (op2 (.ult i64) (.var k) (.var n)) fun (cond, ()) =>
      .jnz (.var cond)
        (.let_ (op2 (.shl i64) (.var k) (.imm 2)) fun (off, ()) =>
         .let_ (op2 (.add i64) (.var src) (.var off)) fun (ps, ()) =>
         .load i32 (.var ps) fun v =>
         .let_ (op2 (.add i64) (.var dst) (.var off)) fun (pd, ()) =>
         .store (t := i32) (.var v) (.var pd)
           (.let_ (op2 (.add i64) (.var k) (.imm 1)) fun (k', ()) =>
            .jump loop (.var k', ())))
        (.ret (.var k, ())))
    (fun loop => .jump loop (.imm 0, ()))

/-- 1-stream `u32` copy+poison loop (`kissat_push_watch_slow` shape):
`for (k = 0; k < n; k++) { dst[k] = src[k]; src[k] = 0xFFFFFFFFu; }`. -/
private def pushWatchCopyPoison : Func [i64, i64, i64] [i64] := fun _ _ (dst, src, n, ()) =>
  loop1 (ts := [i64])
    (fun loop (k, ()) =>
      .let_ (op2 (.ult i64) (.var k) (.var n)) fun (cond, ()) =>
      .jnz (.var cond)
        (.let_ (op2 (.shl i64) (.var k) (.imm 2)) fun (off, ()) =>
         .let_ (op2 (.add i64) (.var src) (.var off)) fun (ps, ()) =>
         .load i32 (.var ps) fun v =>
         .let_ (op2 (.add i64) (.var dst) (.var off)) fun (pd, ()) =>
         .store (t := i32) (.var v) (.var pd)
           (.store (t := i32) (.imm 0xFFFFFFFF#32) (.var ps)
             (.let_ (op2 (.add i64) (.var k) (.imm 1)) fun (k', ()) =>
              .jump loop (.var k', ()))))
        (.ret (.var k, ())))
    (fun loop => .jump loop (.imm 0, ()))

/-- 1-stream `u64` copy loop (`stride = 4`, `32B/iter`). -/
private def copy1U64 : Func [i64, i64, i64] [i64] := fun _ _ (dst, src, n, ()) =>
  loop1 (ts := [i64])
    (fun loop (k, ()) =>
      .let_ (op2 (.ult i64) (.var k) (.var n)) fun (cond, ()) =>
      .jnz (.var cond)
        (.let_ (op2 (.shl i64) (.var k) (.imm 3)) fun (off, ()) =>
         .let_ (op2 (.add i64) (.var src) (.var off)) fun (ps, ()) =>
         .load i64 (.var ps) fun v =>
         .let_ (op2 (.add i64) (.var dst) (.var off)) fun (pd, ()) =>
         .store (t := i64) (.var v) (.var pd)
           (.let_ (op2 (.add i64) (.var k) (.imm 1)) fun (k', ()) =>
            .jump loop (.var k', ())))
        (.ret (.var k, ())))
    (fun loop => .jump loop (.imm 0, ()))

/-- Non-copy 1-IV `u32` map loop (`arr[k] = arr[k] + 1`): MUST still unroll under `ZeroPeel`. -/
private def nonCopyMapU32 : Func [i64, i64] [i64] := fun _ _ (arr, n, ()) =>
  loop1 (ts := [i64])
    (fun loop (k, ()) =>
      .let_ (op2 (.ult i64) (.var k) (.var n)) fun (cond, ()) =>
      .jnz (.var cond)
        (.let_ (op2 (.shl i64) (.var k) (.imm 2)) fun (off, ()) =>
         .let_ (op2 (.add i64) (.var arr) (.var off)) fun (p, ()) =>
         .load i32 (.var p) fun v =>
         .let_ (op2 (.add i32) (.var v) (.imm 1)) fun (v1, ()) =>
         .store (t := i32) (.var v1) (.var p)
           (.let_ (op2 (.add i64) (.var k) (.imm 1)) fun (k', ()) =>
            .jump loop (.var k', ())))
        (.ret (.var k, ())))
    (fun loop => .jump loop (.imm 0, ()))

/-- 2-stream `u64` copy loop (ABI-friendly `6` args, `stride = 2`). -/
private def copy2U64Abi : Func [i64, i64, i64, i64, i32, i32] [i32] :=
  fun _ _ (d0, d1, s0, s1, i0, n, ()) =>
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
    (fun loop => .jump loop (.imm 0, .var i0, ()))

/-- 4-stream `(u32 + 3×u64)` Arisca-shape loop (ABI-friendly `4` args, `rem ≥ 4`). -/
private def copy4AriscaAbi : Func [i64, i64, i32, i32] [i32] :=
  fun _ _ (baseD, baseS, i0, n, ()) =>
  .load i64 (.var baseD) fun dm =>
  .let_ (op2 (.add i64) (.var baseD) (.imm 8)) fun (p1, ()) => .load i64 (.var p1) fun ds =>
  .let_ (op2 (.add i64) (.var baseD) (.imm 16)) fun (p2, ()) => .load i64 (.var p2) fun dl =>
  .let_ (op2 (.add i64) (.var baseD) (.imm 24)) fun (p3, ()) => .load i64 (.var p3) fun dh =>
  .load i64 (.var baseS) fun sm =>
  .let_ (op2 (.add i64) (.var baseS) (.imm 8)) fun (q1, ()) => .load i64 (.var q1) fun ss =>
  .let_ (op2 (.add i64) (.var baseS) (.imm 16)) fun (q2, ()) => .load i64 (.var q2) fun sl =>
  .let_ (op2 (.add i64) (.var baseS) (.imm 24)) fun (q3, ()) => .load i64 (.var q3) fun sh =>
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
    (fun loop => .jump loop (.imm 0, .var i0, ()))

/-! ## 2. IR Inspection Helpers -/

mutual
private def countLoadTy {rs : List Ty} (ty : Ty) : TFlat rs → Nat
  | .let_ _ k | .store _ _ k | .call _ _ _ k => countLoadTy ty k
  | .load t _ k => (if t == ty then 1 else 0) + countLoadTy ty k
  | .jnz _ t e => countLoadTy ty t + countLoadTy ty e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => 0
  | .group bs k => countLoadTyB ty bs + countLoadTy ty k

private def countLoadTyB {rs : List Ty} (ty : Ty) : {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => countLoadTy ty b + countLoadTyB ty bs
end

mutual
private def countStoreTy {rs : List Ty} (ty : Ty) : TFlat rs → Nat
  | .let_ _ k | .load _ _ k | .call _ _ _ k => countStoreTy ty k
  | .store (t := t) _ _ k => (if t == ty then 1 else 0) + countStoreTy ty k
  | .jnz _ t e => countStoreTy ty t + countStoreTy ty e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => 0
  | .group bs k => countStoreTyB ty bs + countStoreTy ty k

private def countStoreTyB {rs : List Ty} (ty : Ty) : {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => countStoreTy ty b + countStoreTyB ty bs
end

private def isSubCode : {as rs : List Ty} → OpCode as rs → Bool
  | _, _, .sub _ => true
  | _, _, _ => false

mutual
private def hasSubOp {rs : List Ty} : TFlat rs → Bool
  | .let_ op k => isSubCode op.code || hasSubOp k
  | .load _ _ k | .store _ _ k | .call _ _ _ k => hasSubOp k
  | .jnz _ t e => hasSubOp t || hasSubOp e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => false
  | .group bs k => hasSubOpB bs || hasSubOp k

private def hasSubOpB {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => false
  | _, .cons b bs => hasSubOp b || hasSubOpB bs
end

/-- Extract inner wide/unrolled loop body from the innermost single-block `.group`. -/
private def firstInnerGroupBody? {rs : List Ty} : TFlat rs → Option (TFlat rs)
  | .let_ _ k | .load _ _ k | .store _ _ k | .call _ _ _ k => firstInnerGroupBody? k
  | .jnz _ t e => firstInnerGroupBody? t |>.orElse fun () => firstInnerGroupBody? e
  | .group (sig := [_]) (.cons body .nil) k =>
    firstInnerGroupBody? k |>.orElse fun () => some body
  | .group _ k => firstInnerGroupBody? k
  | _ => none

/-! ## 3. Structural Checks: Pass Order, 32B Widening, Precomputed `limit`, `rem ≥ 4` -/

-- Pass order: ZeroPeel leaves 1-IV u32 copy and copy+poison untouched for CopyWiden
#guard tflatLoops (TFlat.zeroPeelWith {} (reifyFunc defragCopyU32)) == 1
#guard tflatLoops (TFlat.zeroPeelWith {} (reifyFunc pushWatchCopyPoison)) == 1
-- Non-copy 1-IV store loop IS still unrolled by ZeroPeel (1 -> 2 loops)
#guard tflatLoops (TFlat.zeroPeelWith {} (reifyFunc nonCopyMapU32)) == 2

-- ZeroPeel followed by CopyWiden widens defrag & copy+poison to 32B/iter (stride = 8)
#guard let tf := TFlat.copyWidenWith {} (TFlat.zeroPeelWith {} (reifyFunc defragCopyU32))
  tflatLoops tf == 2 && countLoadTy i64 tf == 4 && countStoreTy i64 tf == 4
#guard let tf := TFlat.copyWidenWith {} (TFlat.zeroPeelWith {} (reifyFunc pushWatchCopyPoison))
  tflatLoops tf == 2 && countLoadTy i64 tf == 4 && countStoreTy i64 tf == 8

-- 16B/32B v4i32 opt-in (`useVec16 := true, useVec16U32 := true`)
#guard
  let tf := TFlat.copyWidenWith { useVec16 := true, useVec16U32 := true } (reifyFunc defragCopyU32)
  tflatLoops tf == 2 && countLoadTy v4i32 tf == 2 && countStoreTy v4i32 tf == 2
#guard
  let tf := TFlat.copyWidenWith { useVec16 := true, useVec16U32 := true }
      (reifyFunc pushWatchCopyPoison)
  tflatLoops tf == 2 && countLoadTy v4i32 tf == 2 && countStoreTy v4i32 tf == 2 &&
    countStoreTy i64 tf == 4
#guard let tf := TFlat.copyWidenWith { useVec16 := true } (reifyFunc copy1U64)
  tflatLoops tf == 2 && countLoadTy v4i32 tf == 2 && countStoreTy v4i32 tf == 2

-- Precomputed `limit = bound - stride` latch: zero `.sub` ops inside wide/unrolled inner loops
#guard match firstInnerGroupBody? (TFlat.copyWidenWith {} (reifyFunc defragCopyU32)) with
  | some wb => !hasSubOp wb
  | none => false
#guard match firstInnerGroupBody? (TFlat.copyWidenWith {} (reifyFunc pushWatchCopyPoison)) with
  | some wb => !hasSubOp wb
  | none => false
#guard match firstInnerGroupBody? (TFlat.zeroPeelWith {} (reifyFunc nonCopyMapU32)) with
  | some ub => !hasSubOp ub
  | none => false

-- Stride, multi-stream `rem ≥ 16/32` threshold, and symmetric alias-pair deduplication
private def dummyAddr : CopyWiden.AddrSpec := { base := .imm 0#64, off? := none, ivIdx := 0 }
private def stU32 : CopyWiden.CopyStream := { is64 := false, src := dummyAddr, dst := dummyAddr }
private def stU64 : CopyWiden.CopyStream := { is64 := true, src := dummyAddr, dst := dummyAddr }

#guard CopyWiden.copyStride [stU32] == 8
#guard CopyWiden.copyStride [stU64] == 4
#guard CopyWiden.copyStride [stU64, stU64] == 2
#guard CopyWiden.copyMinTrip [stU32] == 8
#guard CopyWiden.copyMinTrip [stU64, stU64] == 16
#guard CopyWiden.copyMinTrip [stU32, stU64, stU64] == 32
#guard CopyWiden.copyMinTrip [stU32, stU64, stU64, stU64] == 32
#guard (CopyWiden.dedupIntervalPairs
  [((1, 2), (3, 4)), ((3, 4), (1, 2)), ((5, 6), (1, 2))]).length == 2

/-! ## 4. Concrete Execution Parity: Copy+Poison & Forward-Safe Overlap -/

private def emptyMod : Module := { fns := [], externs := [] }

private def initMemBytes (base : BitVec 64) (n : Nat) (seed : Nat) (m : Mem 64) : Mem 64 :=
  (List.range n).foldl (fun acc j =>
    acc.insert (base + BitVec.ofNat 64 j) (UInt8.ofNat ((seed + j * 37 + 13) % 256))) m

private def readRange (m : Mem 64) (base : BitVec 64) (n : Nat) : List (Option UInt8) :=
  (List.range n).map fun j => m.get? (base + BitVec.ofNat 64 j)

private def sameResult {rs : List Ty} [DecidableEq (Tup Val rs)]
    (addrs : List (BitVec 64 × Nat)) (r1 r2 : InterpResult rs) : Bool :=
  match r1, r2 with
  | .ok v1 m1, .ok v2 m2 =>
    decide (v1 = v2) && addrs.all fun (b, len) => readRange m1 b len == readRange m2 b len
  | _, _ => false

private def checkDefrag (cfg : CopyWidenConfig) (dst src : BitVec 64) (n : Nat) : Bool :=
  let m0 := initMemBytes 0x1000#64 192 5 (initMemBytes 0x2000#64 192 91 ∅)
  let args : Tup Val [i64, i64, i64] := (dst, src, BitVec.ofNat 64 n, ())
  let rOrig := interpFunc emptyMod 2000 defragCopyU32 args m0
  let rWide := interpFunc emptyMod 2000 (Func.copyWidenWith cfg defragCopyU32) args m0
  sameResult [(0x1000#64, 192), (0x2000#64, 192)] rOrig rWide

-- Disjoint fast paths (0, 1, 7, 8, 11, 16, 19) for both 4×i64 and 2×v4i32
#guard checkDefrag {} 0x2000#64 0x1000#64 0
#guard checkDefrag {} 0x2000#64 0x1000#64 7
#guard checkDefrag {} 0x2000#64 0x1000#64 8
#guard checkDefrag {} 0x2000#64 0x1000#64 11
#guard checkDefrag {} 0x2000#64 0x1000#64 19
#guard checkDefrag { useVec16 := true, useVec16U32 := true } 0x2000#64 0x1000#64 19

-- Forward-safe overlap (`dLo + 32 ≤u sLo`, wide fast path!) + tight/backward overlap fallbacks
#guard checkDefrag {} 0x1000#64 0x1020#64 19  -- exact boundary dLo + 32 == sLo
#guard checkDefrag {} 0x1000#64 0x1040#64 25  -- forward overlap dLo + 64 == sLo
#guard checkDefrag {} 0x1000#64 0x1010#64 15  -- dLo + 16 < sLo (scalar fallback!)
#guard checkDefrag {} 0x1004#64 0x1000#64 15  -- backward overlap (scalar fallback!)
#guard checkDefrag {} 0x1000#64 0x1000#64 12  -- self-alias (scalar fallback!)

private def checkPoison (cfg : CopyWidenConfig) (dst src : BitVec 64) (n : Nat) : Bool :=
  let m0 := initMemBytes 0x1000#64 192 17 (initMemBytes 0x2000#64 192 63 ∅)
  let args : Tup Val [i64, i64, i64] := (dst, src, BitVec.ofNat 64 n, ())
  let rOrig := interpFunc emptyMod 2500 pushWatchCopyPoison args m0
  let rWide := interpFunc emptyMod 2500 (Func.copyWidenWith cfg pushWatchCopyPoison) args m0
  sameResult [(0x1000#64, 192), (0x2000#64, 192)] rOrig rWide

#guard checkPoison {} 0x2000#64 0x1000#64 0
#guard checkPoison {} 0x2000#64 0x1000#64 7
#guard checkPoison {} 0x2000#64 0x1000#64 8
#guard checkPoison {} 0x2000#64 0x1000#64 11
#guard checkPoison {} 0x2000#64 0x1000#64 19
#guard checkPoison { useVec16 := true, useVec16U32 := true } 0x2000#64 0x1000#64 19
#guard checkPoison {} 0x1000#64 0x1020#64 19  -- forward overlap with poison!
#guard checkPoison {} 0x1000#64 0x1010#64 15  -- tight overlap fallback with poison!
#guard checkPoison {} 0x1004#64 0x1000#64 12  -- backward overlap fallback with poison!
#guard checkPoison {} 0x1000#64 0x1000#64 10  -- self-alias fallback with poison!

/-! ## 5. AArch64 Scalar (`LDP`/`STP` + `AsmV2`) & NEON `v128` (`VLDR`/`VSTR .w128`) Codegen -/

private def isLdpDir : Directive → Bool
  | .instr ⟨_, .LDP _ _ _⟩ => true
  | _ => false

private def isStpDir : Directive → Bool
  | .instr ⟨_, .STP _ _ _⟩ => true
  | _ => false

private def isNeonVldr128 : Directive → Bool
  | .instr ⟨_, .NEON (.VLDR .w128 _ _)⟩ => true
  | .instr ⟨_, .NEON (.VLDUR .w128 _ _)⟩ => true
  | _ => false

private def isNeonVstr128 : Directive → Bool
  | .instr ⟨_, .NEON (.VSTR .w128 _ _)⟩ => true
  | .instr ⟨_, .NEON (.VSTUR .w128 _ _)⟩ => true
  | _ => false

private def fnDefrag : Fn := ⟨"defrag_u32", _, _, defragCopyU32⟩
private def fnPoison : Fn := ⟨"push_watch_poison", _, _, pushWatchCopyPoison⟩
private def fnCopy1U64 : Fn := ⟨"copy1_u64", _, _, copy1U64⟩
private def fnCopy2U64 : Fn := ⟨"copy2_u64", _, _, copy2U64Abi⟩
private def fnCopy4Arisca : Fn := ⟨"copy4_arisca", _, _, copy4AriscaAbi⟩

-- Scalar armIsa + armLegalTarget: 2×LDP + 2×STP (defrag), 2×LDP + 4×STP (poison), AsmV2 ELF OK
#guard match Driver.compileFnFlatWith {} armIsa armLegalTarget fnDefrag with
  | .ok ds =>
    (ds.filter isLdpDir).length ≥ 2 &&
    (ds.filter isStpDir).length ≥ 2 &&
    (AsmV2.assembleDirectivesToElf64 [] ds true true).isOk
  | .error _ => false

#guard match Driver.compileFnFlatWith {} armIsa armLegalTarget fnPoison with
  | .ok ds =>
    (ds.filter isLdpDir).length ≥ 2 &&
    (ds.filter isStpDir).length ≥ 4 &&
    (AsmV2.assembleDirectivesToElf64 [] ds true true).isOk
  | .error _ => false

#guard match Driver.compileFnFlatWith {} armIsa armLegalTarget fnCopy4Arisca with
  | .ok ds =>
    (ds.filter isLdpDir).length ≥ 3 &&
    (ds.filter isStpDir).length ≥ 3 &&
    (AsmV2.assembleDirectivesToElf64 [] ds true true).isOk
  | .error _ => false

-- Arm64 NEON armNeonIsa + armNeonLegalTarget (`keepsPacked v4i32 = true`): emits `ldr q`/`str q`
#guard armNeonLegalTarget.keepsPacked v4i32 == true

#guard match Driver.compileFnFlatWith {} armNeonIsa armNeonLegalTarget fnCopy1U64 with
  | .ok ds => (ds.filter isNeonVldr128).length ≥ 2 && (ds.filter isNeonVstr128).length ≥ 2
  | .error _ => false

#guard match Driver.compileFnFlatWith {} armNeonIsa armNeonLegalTarget fnCopy2U64 with
  | .ok ds => (ds.filter isNeonVldr128).length ≥ 2 && (ds.filter isNeonVstr128).length ≥ 2
  | .error _ => false

#guard match Driver.compileFnFlatWith {} armNeonIsa armNeonLegalTarget fnCopy4Arisca with
  | .ok ds => (ds.filter isNeonVldr128).length ≥ 3 && (ds.filter isNeonVstr128).length ≥ 3
  | .error _ => false

-- Arm64 NEON explicit `useVec16U32 := true` lowers 1-stream `u32` copy+poison to `ldr q`/`str q`
#guard
  let fnWide : Fn :=
    ⟨"poison_neon", _, _, Func.copyWidenWith { useVec16 := true, useVec16U32 := true }
      pushWatchCopyPoison⟩
  match Driver.compileFnFlatWith { copyWiden := false } armNeonIsa armNeonLegalTarget fnWide with
  | .ok ds => (ds.filter isNeonVldr128).length ≥ 2 && (ds.filter isNeonVstr128).length ≥ 2
  | .error _ => false

/-! ## 6. Standard-Axiom (`<= std3`) Assertions -/

#assert_std3 LeanQbe.T.TFlat.wfCheck_copyWidenWith
#assert_std3 LeanQbe.T.Func.copyWidenWith_wf
#assert_std3 LeanQbe.T.Func.copyWidenWith_spec
#assert_std3 LeanQbe.T.Func.copyWidenWith_callsOk
#assert_std3 LeanQbe.T.Module.copyWiden_ok
#assert_std3 LeanQbe.T.TFlat.wfCheck_zeroPeelWith
#assert_std3 LeanQbe.T.Func.zeroPeel_wf
#assert_std3 LeanQbe.T.Func.zeroPeel_spec
#assert_std3 LeanQbe.T.Func.zeroPeel_callsOk
#assert_std3 LeanQbe.T.Arm64.armNeon_vecSpec
#assert_std3 LeanQbe.T.Arm64.armNeonLegalTarget_valid

end LeanQbeTest.T.W4CopyWidenNeonTest
