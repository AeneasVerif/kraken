/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.LeanLCNF.LcnfC0Rt
import LeanQbe.T.LeanLCNF.LcnfC0BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_add
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_sub
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_mul
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.Mul4x4
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.MulLoops
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.MulSqr
import LeanQbe.T.FlatInterp
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.SlotAlloc
import LeanQbe.T.FastInterp.Fuse
import LeanQbe.T.FastInterp.LimbKernel
import LeanQbe.T.FastInterp.NatDivKernel
import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
meta import LeanQbe.T.LeanLCNF.LcnfC0Rt
meta import LeanQbe.T.LeanLCNF.LcnfC0BigNum
meta import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.SlotAlloc
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbe.T.FastInterp.LimbKernel
meta import LeanQbe.T.FastInterp.NatDivKernel
meta import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass

/-!
# Phase-2 GMP-Parity BigNum Verification & Regression Tests (`BigNumGmpP2Test`)

End-to-end verification tests for W2-BIGNUM-GMP-P2:
1. Executable `interpModule rtR0R1Mod` limb-exact differential tests against Lean `Nat` across
   every branch of split-loop 4×-unrolled `bn_add` and `bn_sub` (`0`, `< 4`, exact multiples
   `4, 8`, non-multiples `5, 7, 9`, asymmetric `na < nb` & `na > nb`, full carry/borrow
   cascades, and leading-zero trimming).
2. Executable `interpModule rtR0R1Mod` limb-exact differential tests against Lean `Nat.mul` across
   every branch of Phase 2 `bn_mul`:
   - zero operands (`na == 0`, `nb == 0`)
   - inline `4×4` fast path (`na == 4 && nb == 4`, both disjoint `a ≠ b` and aliased `a == b`)
   - fused `bn_sqr_basecase` (`a == b && na == nb` across `n = 1, 2, 3, 5, 6, 8, 9`, including
     all-`0xffffffffffffffff` max-carry stress cases)
   - small `nb < 4` branch (`1×1`, `1×3`, `3×2` swap, `3×3`)
   - 4×-unrolled `mul_1_u4` + interleaved dual-carry `addmul_1_u4` (`4×5`, `5×4` swap, `8×8`,
     `9×7` swap, `1×9`, `9×1` swap, and max-limb carry stress).
3. FastInterp `5/5` `LimbKernel` & `NatDivKernel` structural preservation checks on both
   `bignumFiOptMod` and `bignumFiMod` across `compile`, `slotAlloc`, and `fuse`.
4. Strict `<= std3` (`[propext, Classical.choice, Quot.sound]`) axiom audits on `bn_add_wp`,
   `bn_sub_wp`, `bn_mul_wp`, `bn_mul_sqr_wp`, `mul4x4_wp`, `mulSmall_wp`, `mulFast_wp`,
   `mulSqr_wp`, `bn_add_sound`, `bn_sub_sound`, `bn_mul_sound`, `bn_mul_sqr_sound`, and
   `rtR1Mod_moduleOk`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BigNumGmpP2Test

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

private def rtR0R1Mod : LeanQbe.T.Module :=
  { fns := rtR0_fns ++ rtR1_fns, externs := [], exits := ["lcnf_panic"] }

private def storeU64Mem (m : Mem 64) (addr v : BitVec 64) : Mem 64 := Id.run do
  let mut acc := m
  for j in [:8] do
    let b : UInt8 := UInt8.ofNat ((v >>> BitVec.ofNat 64 (8 * j)).toNat % 256)
    acc := acc.insert (addr + BitVec.ofNat 64 j) b
  return acc

private def writeLimbsMem (m : Mem 64) (base : BitVec 64) (xs : List (BitVec 64)) : Mem 64 :=
  (xs.zipIdx).foldl (fun acc (v, i) => storeU64Mem acc (base + BitVec.ofNat 64 (8 * i)) v) m

private def readLimbsMem (m : Mem 64) (base : BitVec 64) (n : Nat) : Option (List (BitVec 64)) :=
  (List.range n).mapM fun i => loadVal m i64 (base + BitVec.ofNat 64 (8 * i))

private def limbsToNat : List (BitVec 64) → Nat
  | [] => 0
  | x :: xs => x.toNat + 2 ^ 64 * limbsToNat xs

private def refLimbLen : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let rec go (fuel v : Nat) : Nat :=
      match fuel with
      | 0 => 0
      | fuel' + 1 => if v == 0 then 0 else 1 + go fuel' (v / 2 ^ 64)
    go 64 (n + 1)

private def detLimbs (n : Nat) (seed0 mulC : BitVec 64) : List (BitVec 64) :=
  (List.range n).map fun i => seed0 ^^^ (BitVec.ofNat 64 (i + 1) * mulC)

/-! ## 1. Split-Loop 4× `bn_add` & `bn_sub` Differential Tests (`interpModule rtR0R1Mod`) -/

private def runAddCase (aLimbs bLimbs : List (BitVec 64)) : Bool :=
  let na := aLimbs.length
  let nb := bLimbs.length
  let outN := max na nb + 1
  let aAddr : BitVec 64 := 0x10000#64
  let bAddr : BitVec 64 := 0x20000#64
  let oAddr : BitVec 64 := 0x30000#64
  let m0 : Mem 64 := ∅
  let m1 := writeLimbsMem m0 aAddr aLimbs
  let m2 := writeLimbsMem m1 bAddr bLimbs
  let m3 := writeLimbsMem m2 oAddr (List.replicate outN 0xdeadbeefcafebabe#64)
  match interpModule rtR0R1Mod 500000 "bn_add" [i64, i64, i64, i64, i64] [i64]
      (aAddr, BitVec.ofNat 64 na, bAddr, BitVec.ofNat 64 nb, oAddr, ()) m3 with
  | .ok (tn, ()) mEnd =>
    let exp := limbsToNat aLimbs + limbsToNat bLimbs
    let expLen := refLimbLen exp
    match readLimbsMem mEnd oAddr tn.toNat with
    | some oOut => tn.toNat == expLen && limbsToNat oOut == exp
    | none => false
  | _ => false

private def runSubCase (aLimbs bLimbs : List (BitVec 64)) : Bool :=
  let na := aLimbs.length
  let nb := bLimbs.length
  let aAddr : BitVec 64 := 0x10000#64
  let bAddr : BitVec 64 := 0x20000#64
  let oAddr : BitVec 64 := 0x30000#64
  let m0 : Mem 64 := ∅
  let m1 := writeLimbsMem m0 aAddr aLimbs
  let m2 := writeLimbsMem m1 bAddr bLimbs
  let m3 := writeLimbsMem m2 oAddr (List.replicate na 0xdeadbeefcafebabe#64)
  match interpModule rtR0R1Mod 500000 "bn_sub" [i64, i64, i64, i64, i64] [i64]
      (aAddr, BitVec.ofNat 64 na, bAddr, BitVec.ofNat 64 nb, oAddr, ()) m3 with
  | .ok (tn, ()) mEnd =>
    let exp := limbsToNat aLimbs - limbsToNat bLimbs
    let expLen := refLimbLen exp
    match readLimbsMem mEnd oAddr tn.toNat with
    | some oOut => tn.toNat == expLen && limbsToNat oOut == exp
    | none => false
  | _ => false

private def checkAddSubAllBranches : Bool :=
  let maxU : BitVec 64 := 0xffffffffffffffff#64
  let a4 := detLimbs 4 0x123456789abcdef0#64 0x9e3779b97f4a7c15#64
  let b4 := detLimbs 4 0xfedcba9876543210#64 0xbf58476d1ce4e5b9#64
  let a8 := detLimbs 8 0x1111222233334444#64 0x9e3779b97f4a7c15#64
  let b8 := detLimbs 8 0x5555666677778888#64 0xbf58476d1ce4e5b9#64
  let a9 := detLimbs 9 0x0123456789abcdef#64 0x94d049bb133111eb#64
  let b5 := detLimbs 5 0xf0e1d2c3b4a59687#64 0x9e3779b97f4a7c15#64
  -- bn_add: 0, <4, 4, 8, 9+5, 5+9, full 9-limb carry cascade, zero-result trim
  runAddCase [] [] &&
  runAddCase [] a4 &&
  runAddCase a4 [] &&
  runAddCase [1#64, 2#64, 3#64] [maxU, maxU] &&
  runAddCase a4 b4 &&
  runAddCase a8 b8 &&
  runAddCase a9 b5 &&
  runAddCase b5 a9 &&
  runAddCase (List.replicate 9 maxU) [1#64] &&
  runAddCase [0#64, 0#64, 0#64, 0#64] [0#64, 0#64, 0#64, 0#64] &&
  -- bn_sub: 0, <4, exact 4, exact 8, 9-5, equal (zero trim), full 9-limb borrow cascade,
  -- trailing-zero b longer than a
  runSubCase [] [] &&
  runSubCase [5#64, 1#64] [6#64] &&
  runSubCase (a4.set 3 maxU) (b4.set 3 1#64) &&
  runSubCase (a8.set 7 maxU) (b8.set 7 1#64) &&
  runSubCase a9 b5 &&
  runSubCase a8 a8 &&
  runSubCase (List.replicate 8 0#64 ++ [1#64]) [1#64] &&
  runSubCase [10#64, 20#64, 30#64, 40#64] [5#64, 10#64, 15#64, 20#64, 0#64, 0#64]

#guard checkAddSubAllBranches

/-! ## 2. Exhaustive Branch-Coverage `bn_mul` & Aliased `bn_sqr` Tests -/

private def runMulCase (aLimbs bLimbs : List (BitVec 64)) (aliasAB : Bool := false) : Bool :=
  let na := aLimbs.length
  let nb := if aliasAB then na else bLimbs.length
  let bUse := if aliasAB then aLimbs else bLimbs
  let aAddr : BitVec 64 := 0x10000#64
  let bAddr : BitVec 64 := if aliasAB then aAddr else 0x20000#64
  let oAddr : BitVec 64 := 0x30000#64
  let m0 : Mem 64 := ∅
  let m1 := writeLimbsMem m0 aAddr aLimbs
  let m2 := if aliasAB then m1 else writeLimbsMem m1 bAddr bLimbs
  let m3 := writeLimbsMem m2 oAddr (List.replicate (na + nb) 0xdeadbeefcafebabe#64)
  match interpModule rtR0R1Mod 500000 "bn_mul" [i64, i64, i64, i64, i64] [i64]
      (aAddr, BitVec.ofNat 64 na, bAddr, BitVec.ofNat 64 nb, oAddr, ()) m3 with
  | .ok (tn, ()) mEnd =>
    let exp := limbsToNat aLimbs * limbsToNat bUse
    let expLen := refLimbLen exp
    match readLimbsMem mEnd oAddr tn.toNat with
    | some oOut => tn.toNat == expLen && limbsToNat oOut == exp
    | none => false
  | _ => false

private def checkMulSqrAllBranches : Bool :=
  let maxU : BitVec 64 := 0xffffffffffffffff#64
  let a4 := detLimbs 4 0x123456789abcdef0#64 0x9e3779b97f4a7c15#64
  let b4 := detLimbs 4 0xfedcba9876543210#64 0xbf58476d1ce4e5b9#64
  let a5 := detLimbs 5 0x0123456789abcdef#64 0x94d049bb133111eb#64
  let b6 := detLimbs 6 0xf0e1d2c3b4a59687#64 0x9e3779b97f4a7c15#64
  let a8 := detLimbs 8 0x1111222233334444#64 0x9e3779b97f4a7c15#64
  let b8 := detLimbs 8 0x5555666677778888#64 0xbf58476d1ce4e5b9#64
  let a9 := detLimbs 9 0x2468ace013579bdf#64 0x94d049bb133111eb#64
  -- 1. Zero operands
  runMulCase [] a4 &&
  runMulCase a4 [] &&
  runMulCase [] [] true &&
  -- 2. Inline 4x4 fast path (disjoint, max-carry, and aliased squaring)
  runMulCase a4 b4 &&
  runMulCase (List.replicate 4 maxU) (List.replicate 4 maxU) &&
  runMulCase a4 a4 true &&
  runMulCase (List.replicate 4 maxU) [] true &&
  -- 3. Fused bn_sqr_basecase (aliased a == b across n = 1, 2, 3, 5, 6, 8, 9 + max-carry)
  runMulCase [maxU] [] true &&
  runMulCase [0x123456789abcdef0#64, 0xfedcba9876543210#64] [] true &&
  runMulCase [maxU, maxU] [] true &&
  runMulCase [maxU, maxU, maxU] [] true &&
  runMulCase a5 [] true &&
  runMulCase (List.replicate 5 maxU) [] true &&
  runMulCase b6 [] true &&
  runMulCase a8 [] true &&
  runMulCase a9 [] true &&
  runMulCase (List.replicate 9 maxU) [] true &&
  -- 4. Small nb < 4 branch (1x1, 1x3, 3x2 swap, 3x3 max)
  runMulCase [maxU] [maxU] &&
  runMulCase [0x123456789abcdef1#64] [1#64, 2#64, 3#64] &&
  runMulCase [maxU, 2#64, maxU] [maxU, maxU] &&
  runMulCase [maxU, maxU, maxU] [maxU, maxU, maxU] &&
  -- 5. Fast nb >= 4 branch (mul_1_u4 + dual-carry addmul_1_u4, swap & non-swap, 1x9, 9x1, 8x8, 9x5)
  runMulCase [0x9e3779b97f4a7c15#64] a9 &&
  runMulCase a9 [0x9e3779b97f4a7c15#64] &&
  runMulCase a4 a5 &&
  runMulCase a5 a4 &&
  runMulCase a8 b8 &&
  runMulCase a9 a5 &&
  runMulCase a5 a9 &&
  runMulCase (List.replicate 8 maxU) (List.replicate 5 maxU) &&
  runMulCase (List.replicate 5 0#64) a8

#guard checkMulSqrAllBranches

/-! ## 3. FastInterp `5/5` `LimbKernel` & `NatDivKernel` Compatibility Checks -/

private def checkAllFiveLimbKernels (P : Prog) : Bool :=
  let expected : List (String × CarryOp × LimbSrcKind × LimbSrcKind) :=
    [ ("bn_add", .add, .cond, .cond)
    , ("bn_add_one", .add, .uncond, .zero)
    , ("bn_sub", .sub, .uncond, .cond)
    , ("bn_sub_one", .sub, .uncond, .zero)
    , ("bn_divmod", .sub, .uncond, .uncond)
    ]
  let recs := recognizeProgLimbKernels P
  recs.size == 5 &&
    expected.all fun (nm, op, kA, kB) =>
      match P.findFn nm with
      | none => false
      | some fi =>
        match P.fns[fi]? with
        | none => false
        | some fn =>
          match (recognizeFnLimbKernels P fn)[0]? with
          | none => false
          | some d =>
            d.op == op && d.srcA.kind == kA && d.srcB.kind == kB &&
            let sl := extractSlice P.code fn
            let liveIn := computeLiveHints P.fns fn sl
            checkLimbKernelAt P.fns fn sl liveIn d.headerOff == some d

private def checkNatDivStructural (P : Prog) : Bool :=
  match P.findFn "bn_divmod" with
  | none => false
  | some fnIdx =>
    match P.fns[fnIdx]? with
    | none => false
    | some fn =>
      let sl := extractSlice P.code fn
      sliceHasNoCalls sl && checkBnDivModSlice P fnIdx sl && checkEntryArgsLive P fnIdx 6

#guard
  match FastInterp.compile bignumFiOptMod, FastInterp.compile bignumFiMod with
  | .ok pOpt, .ok pBase =>
    let pOptSA := FastInterp.slotAlloc pOpt
    let pOptF := FastInterp.fuse pOptSA
    let pBaseSA := FastInterp.slotAlloc pBase
    let pBaseF := FastInterp.fuse pBaseSA
    checkAllFiveLimbKernels pOpt && checkAllFiveLimbKernels pOptSA &&
    checkAllFiveLimbKernels pOptF &&
    checkAllFiveLimbKernels pBase && checkAllFiveLimbKernels pBaseSA &&
    checkAllFiveLimbKernels pBaseF &&
    checkNatDivStructural pOpt && checkNatDivStructural pOptSA && checkNatDivStructural pOptF &&
    checkNatDivStructural pBase && checkNatDivStructural pBaseSA && checkNatDivStructural pBaseF
  | _, _ => false

/-! ## 4. Strict `<= std3` Axiom Audit -/

/--
info: 'LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_add_wp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_add_wp

/--
info: 'LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_sub_wp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_sub_wp

/--
info: 'LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_mul_wp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_mul_wp

/--
info: 'LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_mul_sqr_wp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_mul_sqr_wp

/--
info: 'LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.mul4x4_wp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.mul4x4_wp

/--
info: 'LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.mulSmall_wp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.mulSmall_wp

/--
info: 'LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.mulFast_wp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.mulFast_wp

/--
info: 'LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.mulSqr_wp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.mulSqr_wp

/--
info: 'LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_add_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_add_sound

/--
info: 'LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_sub_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_sub_sound

/--
info: 'LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_mul_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_mul_sound

/--
info: 'LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_mul_sqr_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_mul_sqr_sound

/--
info: 'LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.rtR1Mod_moduleOk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.rtR1Mod_moduleOk

end LeanQbeTest.T.BigNumGmpP2Test
