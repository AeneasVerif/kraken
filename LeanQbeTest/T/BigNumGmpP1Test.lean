/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.LeanLCNF.LcnfC0Rt
import LeanQbe.T.LeanLCNF.LcnfC0BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_divmod
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_nat_gcd
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.DivModNb2
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.GcdLoops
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
# Phase-1 GMP-Parity BigNum Verification & Regression Tests (`BigNumGmpP1Test`)

End-to-end verification tests for W2-BIGNUM-GMP-P1:
1. Executable `interpModule rtR0R1Mod` limb-exact differential tests against Lean `Nat.div` /
   `Nat.mod` across every branch of Möller-Granlund `inv21` `bn_divmod` (`na < nb`, `1×1`,
   `na == nb && s == 0` with borrow & no-borrow, `nb == 1` with `s == 0` & `s > 0`, `nb >= 2`
   including `inv21` boundary `d1` values, `u1 >= d1`, 4× split-chain `submul_1` at `nb = 4, 5`,
   and conditional pointer-walk add-back).
2. Executable `interpModule rtR0R1Mod` limb-exact differential tests against Lean `Nat.gcd` across
   every branch of iterative 63-bit Lehmer `bn_nat_gcd` (zero operands, `1×1` Stein `gcd_11`,
   `na > 1, nb == 1` divmod + Stein including exact divisibility, `nb >= 2` multi-step Lehmer
   on Fibonacci worst cases, large-quotient `mB == 0` fallback, and swap-first `a < b`).
3. FastInterp `5/5` `LimbKernel` & `NatDivKernel` structural preservation checks on both
   `bignumFiOptMod` and `bignumFiMod` across `compile`, `slotAlloc`, and `fuse`.
4. Strict `<= std3` (`[propext, Classical.choice, Quot.sound]`) axiom audits on `bn_divmod_wp`,
   `bn_nat_gcd_wp`, `bn_divmod_sound`, `bn_nat_gcd_sound`, `divmodNb2_wp`, `gcdWhileLoop_wp`,
   and `rtR1Mod_moduleOk`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BigNumGmpP1Test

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

private def natToLimbs (x : Nat) : List (BitVec 64) :=
  if x == 0 then []
  else
    let rec go (fuel v : Nat) : List (BitVec 64) :=
      match fuel with
      | 0 => []
      | fuel' + 1 =>
        if v == 0 then []
        else BitVec.ofNat 64 (v % 2 ^ 64) :: go fuel' (v / 2 ^ 64)
    go 64 x

private def limbsToNat : List (BitVec 64) → Nat
  | [] => 0
  | x :: xs => x.toNat + 2 ^ 64 * limbsToNat xs

/-! ## 1. Exhaustive Branch-Coverage `bn_divmod` Tests (`interpModule rtR0R1Mod`) -/

private def runDivModCase (aLimbs bLimbs : List (BitVec 64)) : Bool :=
  let na := aLimbs.length
  let nb := bLimbs.length
  let aAddr : BitVec 64 := 0x10000#64
  let bAddr : BitVec 64 := 0x20000#64
  let qAddr : BitVec 64 := 0x30000#64
  let rAddr : BitVec 64 := 0x40000#64
  let m0 : Mem 64 := ∅
  let m1 := writeLimbsMem m0 aAddr aLimbs
  let m2 := writeLimbsMem m1 bAddr bLimbs
  let m3 := writeLimbsMem m2 qAddr (List.replicate na 0xdeadbeefcafebabe#64)
  let m4 := writeLimbsMem m3 rAddr (List.replicate nb 0xfeedface12345678#64)
  match interpModule rtR0R1Mod 500000 "bn_divmod" [i64, i64, i64, i64, i64, i64] []
      (aAddr, BitVec.ofNat 64 na, bAddr, BitVec.ofNat 64 nb, qAddr, rAddr, ()) m4 with
  | .ok () mEnd =>
    match readLimbsMem mEnd qAddr na, readLimbsMem mEnd rAddr nb with
    | some qOut, some rOut =>
      let aVal := limbsToNat aLimbs
      let bVal := limbsToNat bLimbs
      limbsToNat qOut == aVal / bVal && limbsToNat rOut == aVal % bVal
    | _, _ => false
  | _ => false

private def checkDivModAllBranches : Bool :=
  -- 1. na < nb
  runDivModCase [0x123456789abcdef0#64] [1#64, 2#64, 3#64] &&
  -- 2. na == 1 && nb == 1
  runDivModCase [0xffffffffffffffff#64] [0x100000001#64] &&
  -- 3. na == nb && s == 0 (a >= b and a < b)
  runDivModCase [5#64, 0xffffffffffffffff#64] [3#64, 0x8000000000000000#64] &&
  runDivModCase [1#64, 0x8000000000000000#64] [2#64, 0x8000000000000000#64] &&
  -- 4. nb == 1 && s == 0 (inv21 boundaries: 2^63, 0xffffffff00000000, 0xffffffff00000001, 2^64-1)
  runDivModCase [0xffffffffffffffff#64, 0xffffffffffffffff#64, 0x7fffffffffffffff#64]
    [0x8000000000000000#64] &&
  runDivModCase [0x1111222233334444#64, 0x5555666677778888#64, 0x9999aaaabbbbcccc#64]
    [0xffffffff00000000#64] &&
  runDivModCase [0x1111222233334444#64, 0x5555666677778888#64, 0x9999aaaabbbbcccc#64]
    [0xffffffff00000001#64] &&
  runDivModCase [0xffffffffffffffff#64, 0xffffffffffffffff#64, 0xfffffffffffffffe#64]
    [0xffffffffffffffff#64] &&
  -- 5. nb == 1 && s > 0
  runDivModCase [0xfedcba9876543210#64, 0x0123456789abcdef#64, 0x0000000000000007#64] [3#64] &&
  runDivModCase [0xffffffffffffffff#64, 0xffffffffffffffff#64] [1#64] &&
  -- 6. nb == 2, s == 0 & s > 0, including u1 >= d1 and add-back trigger
  runDivModCase [0xffffffffffffffff#64, 0xffffffffffffffff#64, 0x8000000000000000#64]
    [0xffffffffffffffff#64, 0x8000000000000000#64] &&
  runDivModCase [0#64, 0#64, 0x7fffffffffffffff#64, 0x8000000000000000#64]
    [0xffffffffffffffff#64, 0x8000000000000000#64] &&
  runDivModCase [0x1234#64, 0x5678#64, 0x9abc#64, 0xdef0#64]
    [0x0000000000000001#64, 0x0000000000000005#64] &&
  -- 7. nb == 4 and nb == 5 (exercises 4x split-chain submul_1 + 1x tail + add-back)
  runDivModCase
    [0xffffffffffffffff#64, 0xffffffffffffffff#64, 0xffffffffffffffff#64, 0xffffffffffffffff#64,
     0x8000000000000000#64, 0x8000000000000000#64]
    [0xffffffffffffffff#64, 0xffffffffffffffff#64, 0xffffffffffffffff#64, 0x8000000000000000#64] &&
  runDivModCase
    [0x1010101010101010#64, 0x2020202020202020#64, 0x3030303030303030#64, 0x4040404040404040#64,
     0x5050505050505050#64, 0x6060606060606060#64, 0x7070707070707070#64, 0x8080808080808080#64]
    [0x0000000000000001#64, 0x0000000000000002#64, 0x0000000000000003#64, 0x0000000000000004#64,
     0x0000000000000005#64]

#guard checkDivModAllBranches

/-! ## 2. Exhaustive Branch-Coverage `bn_nat_gcd` Tests (`interpModule rtR0R1Mod`) -/

private def mkMpzObj (m : Mem 64) (addr : BitVec 64) (limbs : List (BitVec 64)) : Mem 64 :=
  let n := limbs.length
  let cs := 16 + 8 * n
  let hdr : BitVec 64 :=
    1#64 ||| (BitVec.ofNat 64 cs <<< 32) ||| (0#64 <<< 48) ||| (250#64 <<< 56)
  let metaW : BitVec 64 := BitVec.ofNat 64 n ||| (BitVec.ofNat 64 n <<< 32)
  let m1 := storeU64Mem m addr hdr
  let m2 := storeU64Mem m1 (addr + 8#64) metaW
  writeLimbsMem m2 (addr + 16#64) limbs

private def mkNatArg (m : Mem 64) (addr : BitVec 64) (v : Nat) : Mem 64 × BitVec 64 :=
  if v < 2 ^ 63 then
    (m, (BitVec.ofNat 64 v <<< 1) ||| 1#64)
  else
    (mkMpzObj m addr (natToLimbs v), addr)

private def decodeNatRes (m : Mem 64) (res : BitVec 64) : Option Nat :=
  if (res &&& 1#64) == 1#64 then
    some (res >>> 1).toNat
  else
    match loadVal m i64 (res + 8#64) with
    | some metaW =>
      let n := (metaW &&& 0xffffffff#64).toNat
      (readLimbsMem m (res + 16#64) n).map limbsToNat
    | none => none

/-- Minimal runtime memory for `bn_nat_gcd` with `bump` allocator and `64`-limb scratch buffer. -/
private def mkGcdMem (aVal bVal : Nat) : Mem 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let rtBase : BitVec 64 := 0x100000#64
  let bumpBase : BitVec 64 := 0x200000#64
  let scrBase : BitVec 64 := 0x300000#64
  let aObjAddr : BitVec 64 := 0x400000#64
  let bObjAddr : BitVec 64 := 0x410000#64
  let m0 : Mem 64 := ∅
  -- Initialize freeList (`rt + 33024`, 64 words), LcnfC0Rt hdr (`rt + 33536`, 17 words with
  -- `s_cur` at `+33552` and `s_end` at `+33560`), and BigNum scratch (`rt + 33672`, `rt + 33680`)
  let m1 := writeLimbsMem m0 (rtBase + 33024#64) (List.replicate 64 0#64)
  let m2 := writeLimbsMem m1 (rtBase + 33536#64) (List.replicate 17 0#64)
  let m3 := storeU64Mem m2 (rtBase + 33552#64) bumpBase
  let m4 := storeU64Mem m3 (rtBase + 33560#64) (bumpBase + 0x10000#64)
  let m5 := storeU64Mem m4 (rtBase + 33672#64) scrBase
  let m6 := storeU64Mem m5 (rtBase + 33680#64) 64#64
  let m7 := writeLimbsMem m6 scrBase (List.replicate 64 0#64)
  let m8 := writeLimbsMem m7 bumpBase (List.replicate 64 0#64)
  let (m9, aArg) := mkNatArg m8 aObjAddr aVal
  let (m10, bArg) := mkNatArg m9 bObjAddr bVal
  (m10, rtBase, aArg, bArg)

private def runGcdCase (aVal bVal : Nat) : Bool :=
  let (m0, rt, aArg, bArg) := mkGcdMem aVal bVal
  match interpModule rtR0R1Mod 500000 "bn_nat_gcd" [i64, i64, i64] [i64]
      (rt, aArg, bArg, ()) m0 with
  | .ok (res, ()) mEnd => decodeNatRes mEnd res == some (Nat.gcd aVal bVal)
  | _ => false

private def fibPair : Nat → Nat × Nat
  | 0 => (0, 1)
  | n + 1 =>
    let (a, b) := fibPair n
    (b, a + b)

private def checkGcdAllBranches : Bool :=
  let (f200, f201) := fibPair 200
  let (f280, f281) := fibPair 280
  let bigFactor := 2 ^ 130 + 12345678901234567
  -- 1. Zero cases
  runGcdCase 0 0 &&
  runGcdCase 0 (2 ^ 130 + 7) &&
  runGcdCase (2 ^ 130 + 7) 0 &&
  -- 2. Single-limb Stein `gcd_11` (`na == 1, nb == 1`, swap & non-swap)
  runGcdCase (2 ^ 63 + 123456) (2 ^ 63 + 789012) &&
  runGcdCase (2 ^ 63 + 789012) (2 ^ 63 + 123456) &&
  -- 3. `na > 1, nb == 1` (`bn_divmod` + Stein, including exact divisibility `gu == 0`)
  runGcdCase ((2 ^ 63 + 99991) * (2 ^ 128 + 3)) (2 ^ 63 + 99991) &&
  runGcdCase (2 ^ 192 + 123456789) (2 ^ 63 + 7) &&
  -- 4. Multi-limb Lehmer worst-case Fibonacci (coprime & with multi-limb common factor)
  runGcdCase f201 f200 &&
  runGcdCase f200 f201 &&
  runGcdCase (f201 * bigFactor) (f200 * bigFactor) &&
  runGcdCase f281 f280 &&
  -- 5. Large-quotient `mB == 0` fallback inside Lehmer loop (`na >> nb >= 2`)
  runGcdCase (2 ^ 320 + 2 ^ 192 + 0x123456789abcdef1) (2 ^ 130 + 0xfedcba9876543211)

#guard checkGcdAllBranches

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
info: 'LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_divmod_wp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_divmod_wp

/--
info: 'LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_nat_gcd_wp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_nat_gcd_wp

/--
info: 'LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_divmod_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_divmod_sound

/--
info: 'LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_nat_gcd_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_nat_gcd_sound

/--
info: 'LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.divmodNb2_wp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.divmodNb2_wp

/--
info: 'LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.gcdWhileLoop_wp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.gcdWhileLoop_wp

/--
info: 'LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.rtR1Mod_moduleOk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.rtR1Mod_moduleOk

end LeanQbeTest.T.BigNumGmpP1Test
