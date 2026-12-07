/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Arm64.Targ
import LeanQbe.T.Main
import LeanQbe.T.MainHints
import LeanQbe.T.Spill
import LeanQbeTest.T.Arm64DirPreds
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Main
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Spill
meta import LeanQbeTest.T.Arm64DirPreds

/-!
# W4-ARM64-LOOP-CONST-EVICT Spill & Constant-Hoist Tests

Regression tests for:
1. `SpillW62.hoistLoopConsts`: cold 0-inner-use outer-loop CSR eviction + `maxHoist = 5` on Arm64
   (SplitMix64-shaped call loop with all CSRs occupied by outer-loop cold flags hoists all 4
   64-bit constants out of the inner loop, eliminating inline `MOVK` chains).
2. `SpillW62.reuseBlockImms`: intra-block repeated `imm64` (`cost >= 3`) reuse across interleaved
   64-bit constants in a straight-line block on Arm64.
3. `Spill.tryInnerLoopEvictHolderFast`: Arm64 lockout removed (`!Nat.blt c.nGpr 12`), allowing
   0-inner-use outer-loop holder eviction under CSR saturation on wide-GPR ISAs.
4. `SpillW62.hoistLoopConsts` (`promoteHotLoopSlots`): tight single-entry call-free inner scan
   loop promotes a spilled loop-invariant bound into a GPR by evicting a 0-inner-use outer-loop
   holder dead on an early exit (`kissat_search_propagate` pattern).
5. `SpillEmit.csePreReloads`: same-block redundant stack-slot reload CSE (deleting duplicate
   `.ld d s` when `s` is already held in an unmodified non-scratch GPR, or converting to `.mov`)
   and lookahead reload retargeting (`wasted < 2 ? w : w - 2` `select` pattern).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.W4Arm64LoopConstEvictTest

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbeTest.T.Arm64DirPreds

meta def armOk (f : Fn) (exs : List (SigEntry × Nat) := []) : Bool :=
  let mf := f.mid armLegalTarget
  let h := Spill.hints armTarget.toIsa mf
  (Rega.lowerFn armTarget.toIsa h mf.ext mf).isOk &&
  (compileModule armTarget.toIsa armLegalTarget armTarget.frame.raBytes exs [] 0 [f]
    [Fn.computeHints armTarget.toIsa armLegalTarget f]).isOk

meta def armCompileDirs (f : Fn) (exs : List (SigEntry × Nat) := []) :
    List armTarget.toIsa.Directive :=
  match compileModule armTarget.toIsa armLegalTarget armTarget.frame.raBytes exs [] 0 [f]
      [Fn.computeHints armTarget.toIsa armLegalTarget f] with
  | .ok (d, _) => d
  | .error _ => []

meta def countImmHoisted (I : Isa) (h : I.Hints) (nl : Nat) : Nat :=
  (List.range nl).foldl (fun best l =>
    match h.entry.find? l with
    | none => best
    | some en =>
      let n := (en.live.filter fun (sa, loc) =>
        match sa, loc with | .immBits _ _, .gpr _ => true | _, _ => false).length
      max best n) 0

/-! ## 1. Arm64 Cold 0-Use CSR Eviction & `maxHoist = 5` (`uf_bench_run`-Shaped) -/

/-- Outer loop holding 6 cold outer-loop values across a call-containing inner SplitMix64 loop
with 4 multi-instruction constants (`0x9e37...`, `0xbf58...`, `0x94d0...`, `1315423911`).
All 11 Arm64 CSRs are saturated, forcing `hoistLoopConsts` to evict 4 cold 0-inner-use CSRs
and hoist all 4 constants (`maxHoist = 5`). -/
meta def splitMixCallLoopFn : Fn :=
  let c1 : BitVec 64 := 0x9e3779b97f4a7c15#64
  let c2 : BitVec 64 := 0xbf58476d1ce4e5b9#64
  let c3 : BitVec 64 := 0x94d049bb133111eb#64
  let c4 : BitVec 64 := 1315423911#64
  ⟨"w4SplitMixCallLoop", [i64, i64, i64, i64], [i64], fun _ _ (p, n, rounds, mask, ()) =>
    .let_ (op2 (.add i64) (.var n) (.imm 11#64)) fun (o0, ()) =>
    .let_ (op2 (.add i64) (.var n) (.imm 22#64)) fun (o1, ()) =>
    .let_ (op2 (.add i64) (.var n) (.imm 33#64)) fun (o2, ()) =>
    .let_ (op2 (.add i64) (.var n) (.imm 44#64)) fun (o3, ()) =>
    .let_ (op2 (.add i64) (.var n) (.imm 55#64)) fun (o4, ()) =>
    .let_ (op2 (.add i64) (.var n) (.imm 66#64)) fun (o5, ()) =>
    loop1 (ts := [i64, i64, i64])
      (fun rlp (remR, seed, chk, ()) =>
        .let_ (op2 (.cmp .eq i64) (.var remR) (.imm 0#64)) fun (rd, ()) =>
        .jnz (.var rd)
          (.ret (.var chk, ()))
          (.let_ (op2 (.xor i64) (.var chk) (.var o0)) fun (k0, ()) =>
           .let_ (op2 (.add i64) (.var k0) (.var o1)) fun (k1, ()) =>
           .let_ (op2 (.xor i64) (.var k1) (.var o2)) fun (k2, ()) =>
           .let_ (op2 (.add i64) (.var k2) (.var o3)) fun (k3, ()) =>
           .let_ (op2 (.xor i64) (.var k3) (.var o4)) fun (k4, ()) =>
           .let_ (op2 (.add i64) (.var k4) (.var o5)) fun (k5, ()) =>
           loop1 (ts := [i64, i64, i64])
             (fun flp (remF, sF, cF, ()) =>
               .let_ (op2 (.add i64) (.var sF) (.imm c1)) fun (ns, ()) =>
               .let_ (op2 (.lshr i64) (.var ns) (.imm 30#64)) fun (t1, ()) =>
               .let_ (op2 (.xor i64) (.var ns) (.var t1)) fun (t2, ()) =>
               .let_ (op2 (.mul i64) (.var t2) (.imm c2)) fun (t3, ()) =>
               .let_ (op2 (.lshr i64) (.var t3) (.imm 27#64)) fun (t4, ()) =>
               .let_ (op2 (.xor i64) (.var t3) (.var t4)) fun (t5, ()) =>
               .let_ (op2 (.mul i64) (.var t5) (.imm c3)) fun (t6, ()) =>
               .let_ (op2 (.lshr i64) (.var t6) (.imm 31#64)) fun (t7, ()) =>
               .let_ (op2 (.xor i64) (.var t6) (.var t7)) fun (z, ()) =>
               .let_ (op2 (.and i64) (.var z) (.var mask)) fun (idx, ()) =>
               .call (as := [i64, i64]) (bs := [i64]) "findFn" (.var p, .var idx, ())
                 fun (root, ()) =>
               .let_ (op2 (.mul i64) (.var cF) (.imm c4)) fun (cm, ()) =>
               .let_ (op2 (.xor i64) (.var cm) (.var root)) fun (cF1, ()) =>
               .let_ (op2 (.sub i64) (.var remF) (.imm 1#64)) fun (remF1, ()) =>
               .let_ (op2 (.cmp .eq i64) (.var remF1) (.imm 0#64)) fun (fd, ()) =>
               .jnz (.var fd)
                 (.let_ (op2 (.sub i64) (.var remR) (.imm 1#64)) fun (remR1, ()) =>
                  .jump rlp (.var remR1, .var ns, .var cF1, ()))
                 (.jump flp (.var remF1, .var ns, .var cF1, ())))
             (fun flp => .jump flp (.var n, .var seed, .var k5, ()))))
      (fun rlp => .jump rlp (.var rounds, .imm 0x123456789abcdef0#64, .imm 0#64, ()))⟩

#guard armOk splitMixCallLoopFn [(⟨"findFn", [i64, i64], [i64]⟩, 0)]
-- All 4 constants hoisted into inner loop on Arm64 (`maxHoist = 5` + cold CSR eviction).
#guard
  let mf := splitMixCallLoopFn.mid armLegalTarget
  let h := Spill.hints armTarget.toIsa mf
  let nl := (Live.Tree.ofFn mf).2.2.2.1
  countImmHoisted armTarget.toIsa h nl >= 4

/-! ## 2. Arm64 Intra-Block Repeated `imm64` Reuse (`reuseBlockImms`) -/

/-- Interleaved repeated 4-chunk constants (`c1, c2, c1, c2`) in one straight-line block:
`reuseBlockImms` hoists each once via `PreStep.movi` instead of rematerializing 4× (`12` `MOVK`). -/
meta def interleavedImm64Fn : Fn :=
  let c1 : BitVec 64 := 0xbf58476d1ce4e5b9#64
  let c2 : BitVec 64 := 0x94d049bb133111eb#64
  ⟨"w4InterleavedImm64", [i64, i64], [i64], fun _ _ (a, b, ()) =>
    .let_ (op2 (.mul i64) (.var a) (.imm c1)) fun (a1, ()) =>
    .let_ (op2 (.mul i64) (.var a1) (.imm c2)) fun (a2, ()) =>
    .let_ (op2 (.mul i64) (.var b) (.imm c1)) fun (b1, ()) =>
    .let_ (op2 (.mul i64) (.var b1) (.imm c2)) fun (b2, ()) =>
    .let_ (op2 (.xor i64) (.var a2) (.var b2)) fun (res, ()) =>
    .ret (.var res, ())⟩

#guard armOk interleavedImm64Fn
-- Each 4-chunk constant materialized once (3 `MOVK` each = 6 total, vs 12 without reuse).
#guard
  let dirs := armCompileDirs interleavedImm64Fn
  countDirs isMovkDir dirs <= 6

/-! ## 3. Arm64 `tryInnerLoopEvictHolderFast` Unlocked -/

/-- Eleven outer-loop call-crossing values saturate Arm64's 11 CSRs across a heavy prefix loop,
while having 0 uses inside a tight call-containing inner loop whose local accumulator `iv`
triggers `tryInnerLoopEvictHolderFast` on Arm64. -/
meta def armInnerEvictFn : Fn :=
  ⟨"w4ArmInnerEvict", [i64, i64, i64, i64], [i64], fun _ _ (p, n, m, q, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 8#64)) fun (o0, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 16#64)) fun (o1, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 24#64)) fun (o2, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 32#64)) fun (o3, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 40#64)) fun (o4, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 48#64)) fun (o5, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 56#64)) fun (o6, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 64#64)) fun (o7, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 72#64)) fun (o8, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 80#64)) fun (o9, ()) =>
    loop1 (ts := [i64, i64])
      (fun lOut (oi, oacc, ()) =>
        .let_ (op2 (.cmp .ult i64) (.var oi) (.var n)) fun (co, ()) =>
        .jnz (.var co)
          (loop1 (ts := [i64, i64])
            (fun lPre (pi, pacc, ()) =>
              .let_ (op2 (.cmp .ult i64) (.var pi) (.var m)) fun (cp, ()) =>
              .jnz (.var cp)
                (.call (as := [i64]) (bs := [i64]) "stepFn" (.var pi, ()) fun (rp, ()) =>
                 .let_ (op2 (.xor i64) (.var pacc) (.var o0)) fun (a0, ()) =>
                 .let_ (op2 (.add i64) (.var a0) (.var o1)) fun (a1, ()) =>
                 .let_ (op2 (.xor i64) (.var a1) (.var o2)) fun (a2, ()) =>
                 .let_ (op2 (.add i64) (.var a2) (.var o3)) fun (a3, ()) =>
                 .let_ (op2 (.xor i64) (.var a3) (.var o4)) fun (a4, ()) =>
                 .let_ (op2 (.add i64) (.var a4) (.var o5)) fun (a5, ()) =>
                 .let_ (op2 (.xor i64) (.var a5) (.var o6)) fun (a6, ()) =>
                 .let_ (op2 (.add i64) (.var a6) (.var o7)) fun (a7, ()) =>
                 .let_ (op2 (.xor i64) (.var a7) (.var o8)) fun (a8, ()) =>
                 .let_ (op2 (.add i64) (.var a8) (.var o9)) fun (a9, ()) =>
                 .let_ (op2 (.xor i64) (.var a9) (.var rp)) fun (pacc1, ()) =>
                 .let_ (op2 (.add i64) (.var pi) (.imm 1#64)) fun (pi1, ()) =>
                 .jump lPre (.var pi1, .var pacc1, ()))
                (loop1 (ts := [i64, i64])
                  (fun lIn (ii, iv, ()) =>
                    .let_ (op2 (.cmp .ult i64) (.var ii) (.var q)) fun (ci, ()) =>
                    .jnz (.var ci)
                      (.call (as := [i64, i64]) (bs := [i64]) "innerFn" (.var p, .var ii, ())
                        fun (ri, ()) =>
                       .let_ (op2 (.add i64) (.var iv) (.var ri)) fun (iv1, ()) =>
                       .let_ (op2 (.xor i64) (.var iv1) (.var iv)) fun (iv2, ()) =>
                       .let_ (op2 (.add i64) (.var iv2) (.var iv)) fun (iv3, ()) =>
                       .let_ (op2 (.add i64) (.var ii) (.imm 1#64)) fun (ii1, ()) =>
                       .jump lIn (.var ii1, .var iv3, ()))
                      (.let_ (op2 (.add i64) (.var pacc) (.var oi)) fun (oacc1, ()) =>
                       .let_ (op2 (.add i64) (.var oi) (.imm 1#64)) fun (oi1, ()) =>
                       .jump lOut (.var oi1, .var oacc1, ())))
                  (fun lIn => .jump lIn (.imm 0#64, .imm 1#64, ()))))
            (fun lPre => .jump lPre (.imm 0#64, .var oacc, ())))
          (.ret (.var oacc, ())))
      (fun lOut => .jump lOut (.imm 0#64, .imm 0#64, ()))⟩

#guard armOk armInnerEvictFn
  [(⟨"stepFn", [i64], [i64]⟩, 0), (⟨"innerFn", [i64, i64], [i64]⟩, 0)]

/-! ## 4. Tight Inner-Loop Spilled-Bound Promotion (`promoteHotLoopSlots`) -/

-- Direct unit check on `Spill.hoistLoopConsts` (`promoteHotLoopSlots`): a 1-block call-free
-- inner scan loop whose bound `v0` is in `.slot 0` while outer-loop var `v1` occupies `.gpr r1`
-- with 0 inner uses and 1 exit reload promotes `v0` to `.gpr r1` and evicts `v1` to a fresh slot.
#guard
  let I := armTarget.toIsa
  let r0 := I.frame.allocatable[0]?.getD I.frame.sp
  let r1 := I.frame.allocatable[1]?.getD I.frame.sp
  let r2 := I.frame.allocatable[2]?.getD I.frame.sp
  let gReg : Trie I.Reg := ((Trie.empty.insert 0 r0).insert 1 r1).insert 2 r2
  let b0 : Live.Tree := .jump [0, 1] 0 1 [i64] (.imm 0#64, ())
  let b1 : Live.Tree :=
    .let_ [0, 1, 2] 1 3 [.bool] (op2 (.cmp .ult i64) (.var 2) (.var 0))
      (.jnz [0, 1, 2, 3] 2 3 false
        (.let_ [0, 1, 2] 3 4 [i64] (op2 (.add i64) (.var 2) (.imm 1#64))
          (.jump [0, 1, 4] 4 1 [i64] (.var 4, ())))
        (.jump [1] 5 2 [] ()))
  let b2 : Live.Tree := .ret [1] 6 [i64] (.var 1, ())
  let tBlocks : List (Nat × List (Nat × Ty) × Live.Tree) :=
    [(0, [], b0), (1, [(2, i64)], b1), (2, [], b2)]
  let en0 : Entry I.Reg I.VReg I.Cond :=
    { live := [(.var 0, .slot 0 .w64), (.var 1, .gpr r1)], ploc := [] }
  let en1 : Entry I.Reg I.VReg I.Cond :=
    { live := [(.var 0, .slot 0 .w64), (.var 1, .gpr r1)], ploc := [.gpr r2] }
  let en2 : Entry I.Reg I.VReg I.Cond :=
    { live := [(.var 1, .gpr r1)], ploc := [] }
  let entry0 := ((Trie.empty.insert 0 en0).insert 1 en1).insert 2 en2
  let loops : Trie Bool := Trie.empty.insert 1 true
  let loopReach : Trie (List Nat) := Trie.empty.insert 1 [1]
  let dest : Trie I.Loc := (Trie.empty.insert 3 (.gpr r0)).insert 4 (.gpr r2)
  let tys : Trie Ty := ((Trie.empty.insert 0 i64).insert 1 i64).insert 2 i64
  let (entry1, ns1) := Spill.hoistLoopConsts I gReg [0, 1, 2] [] loops loopReach .empty dest
    .empty entry0 tBlocks tys 1 (.stop 0)
  ns1 == 2 &&
  match entry1.find? 1 with
  | none => false
  | some en1' =>
    en1'.live.any (fun (sa, loc) => Rega.symArgEq sa (.var 0) && Rega.locEq loc (.gpr r1)) &&
    en1'.live.any (fun (sa, loc) => Rega.symArgEq sa (.var 1) && Rega.locEq loc (.slot 1 .w64))

/-! ## 5. `SpillEmit.csePreReloads` Direct Redundant-Reload CSE & Retargeting -/

-- Direct unit check on `Spill.csePreReloads`: duplicate `.ld r s` in the same block is
-- eliminated when `s` is already held in an unmodified non-scratch GPR.
#guard
  let I := armTarget.toIsa
  let r0 := I.frame.allocatable[0]?.getD I.frame.sp
  let r1 := I.frame.allocatable[1]?.getD I.frame.sp
  let body : Live.Tree :=
    .store [0, 1] 1 i64 (.var 0) (.var 1)
      (.store [0, 1] 2 i64 (.var 0) (.var 1) (.ret [0] 3 [i64] (.var 0, ())))
  let en : Entry I.Reg I.VReg I.Cond :=
    { live := [(.var 0, .slot 0 .w64), (.var 1, .gpr r1)], ploc := [] }
  let entry : Trie (Entry I.Reg I.VReg I.Cond) := Trie.empty.insert 0 en
  let pre0 : Trie (PreStep I.Reg I.VReg I.Cond) :=
    (Trie.empty.insert 1 { moves := [.ld r0 0] }).insert 2 { moves := [.ld r0 0] }
  let (pre1, _) := Spill.csePreReloads I [] .empty .empty .empty entry pre0 .empty
    (.stop 0) [(0, [], body)]
  (pre1.find? 1).isSome && (pre1.find? 2).isNone

-- Direct unit check on `Spill.csePreReloads`: `.ld r2 s` into a different register `r2` while
-- `r0` still holds slot `s` is deleted when `r2` is not needed by later `PreStep` moves.
#guard
  let I := armTarget.toIsa
  let r0 := I.frame.allocatable[0]?.getD I.frame.sp
  let r1 := I.frame.allocatable[1]?.getD I.frame.sp
  let r2 := I.frame.allocatable[2]?.getD I.frame.sp
  let body : Live.Tree :=
    .store [0, 1] 1 i64 (.var 0) (.var 1)
      (.store [0, 1] 2 i64 (.var 0) (.var 1) (.ret [0] 3 [i64] (.var 0, ())))
  let en : Entry I.Reg I.VReg I.Cond :=
    { live := [(.var 0, .slot 0 .w64), (.var 1, .gpr r1)], ploc := [] }
  let entry : Trie (Entry I.Reg I.VReg I.Cond) := Trie.empty.insert 0 en
  let pre0 : Trie (PreStep I.Reg I.VReg I.Cond) :=
    (Trie.empty.insert 1 { moves := [.ld r0 0] }).insert 2 { moves := [.ld r2 0] }
  let (pre1, _) := Spill.csePreReloads I [] .empty .empty .empty entry pre0 .empty
    (.stop 0) [(0, [], body)]
  (pre1.find? 1).isSome && (pre1.find? 2).isNone

-- Direct unit check on `Spill.csePreReloads` lookahead retargeting (`wasted < 2 ? w : w - 2`):
-- when `ip1` loads slot 0 into `r2`, `ip2` overwrites `r2` with `sub wasted 2` (`.noFlags`), and
-- `ip3` reloads slot 0 into free `r3`, `csePreReloads` retargets `ip1` to `r3` and drops `ip3`.
#guard
  let I := armTarget.toIsa
  let r2 := I.frame.allocatable[2]?.getD I.frame.sp
  let r3 := I.frame.allocatable[3]?.getD I.frame.sp
  let body : Live.Tree :=
    .let_ [0] 1 1 [.bool] (op2 (.cmp .ult i64) (.var 0) (.imm 2#64))
      (.let_ [0, 1] 2 2 [i64] (op2 (.sub i64) (.var 0) (.imm 2#64))
        (.let_ [0, 1, 2] 3 3 [i64]
          (op3 (.select i64) (.var 1) (.var 0) (.var 2))
          (.ret [3] 4 [i64] (.var 3, ()))))
  let en : Entry I.Reg I.VReg I.Cond :=
    { live := [(.var 0, .slot 0 .w64)], ploc := [] }
  let entry : Trie (Entry I.Reg I.VReg I.Cond) := Trie.empty.insert 0 en
  let dest : Trie I.Loc := (Trie.empty.insert 2 (.gpr r2)).insert 3 (.gpr r2)
  let pre0 : Trie (PreStep I.Reg I.VReg I.Cond) :=
    (Trie.empty.insert 1 { moves := [.ld r2 0] }).insert 3 { moves := [.ld r3 0] }
  let var0 : Trie VariantHint := Trie.empty.insert 2 .noFlags
  let (pre1, _) := Spill.csePreReloads I [] .empty dest .empty entry pre0 var0
    (.stop 0) [(0, [], body)]
  (match pre1.find? 1 with | some ps => ps.moves == [.ld r3 0] | none => false) &&
  (pre1.find? 3).isNone

end LeanQbeTest.T.W4Arm64LoopConstEvictTest

end
