/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Instr
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.SlotAlloc
import LeanQbe.T.FastInterp.Fuse
import LeanQbe.T.FastInterp.CallBank
import LeanQbe.T.FastInterp.NatDivKernel
import LeanQbe.T.FastInterp.NatDivKernelLemmas
import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
meta import LeanQbe.T.FastInterp.Instr
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.SlotAlloc
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbe.T.FastInterp.CallBank
meta import LeanQbe.T.FastInterp.CallBankLemmas
meta import LeanQbe.T.FastInterp.NatDivKernel
meta import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass

/-!
# FastInterp Pure-Lean `Nat` `bn_divmod` Kernel Tests (`FastInterpNatDivKernelTest`)

Tests and audits `LeanQbe.T.FastInterp.NatDivKernel` and `NatDivKernelLemmas` (`<= std3`,
zero `sorry`, zero warnings, zero new `@[extern]`, zero `unsafe`):
1. Codec round-trips (`decodeLimbsLE`, `encodeLimbsLE`, `zeroLimbsLE`) across sizes
   `0, 1, 2, 4, 8, 32, 64, 65, 128, 256` (covering `v == 0`, iterative `n ≤ 64`, and
   divide-and-conquer `n > 64`).
2. Exhaustive `O(1)` guard negative checks (`natDivModGuard` / `natDivModMem` returning `none`
   on `na < 4`, `nb < 2`, `na/nb ≥ 2^28`, out-of-bounds ranges, all 6 overlap pairs, and zero
   top limb `b[nb - 1] == 0`).
3. Differential parity (`natDivModMem` == `natDivModStep` == `natDivModBankStep` == compiled
   `bignumFiOptMod` `AVM.run` == exact `Nat.div` / `Nat.mod`) including exact `bn_divmod_64_32`
   benchmark inputs, small/edge cases, `na = 128, nb = 64`, and non-empty caller stacks.
4. Structural validators (`sliceHasNoCalls`, `checkBnDivModSlice`, `checkEntryArgsLive`) on
   real compiled `bignumFiOptMod` across `compile`, `slotAlloc`, and `fuse`.
5. `#guard_msgs (whitespace := lax) in #print axioms` audit (`<= std3`) on all exported
   `NatDivKernel` and `NatDivKernelLemmas` theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterpNatDivKernelTest

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp

/-! ## 1. Pure Helpers -/

private meta def mkZeroBA (n : Nat) : ByteArray :=
  ByteArray.mk (Array.replicate n 0)

private meta def writeU64LEBA (ba : ByteArray) (addr : Nat) (v : UInt64) : ByteArray := Id.run do
  let mut out := ba
  for j in [:8] do
    let byte := UInt8.ofNat ((v >>> UInt64.ofNat (8 * j)).toNat % 256)
    out := out.set! (addr + j) byte
  return out

private meta def writeLimbsBA (ba : ByteArray) (baseOff : Nat) (xs : List UInt64) : ByteArray :=
  Id.run do
    let mut out := ba
    let mut idx := 0
    for v in xs do
      out := writeU64LEBA out (baseOff + idx * 8) v
      idx := idx + 1
    return out

private meta def readU64LEBA (ba : ByteArray) (addr : Nat) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for j in [:8] do
    let b : UInt64 := UInt64.ofNat (ba.get! (addr + j)).toNat
    acc := acc ||| (b <<< UInt64.ofNat (8 * j))
  return acc

private meta def readLimbsBA (ba : ByteArray) (baseOff n : Nat) : List UInt64 :=
  (List.range n).map fun k => readU64LEBA ba (baseOff + k * 8)

private meta def limbsToNat : List UInt64 → Nat
  | [] => 0
  | x :: xs => x.toNat + 2 ^ 64 * limbsToNat xs

private meta def natToU64Limbs (v : Nat) : Nat → List UInt64
  | 0 => []
  | k + 1 => UInt64.ofNat v :: natToU64Limbs (v >>> 64) k

private meta def mkDetLimbs (n : Nat) (seed0 mulC : UInt64) : List UInt64 :=
  (List.range n).map fun i => seed0 ^^^ (UInt64.ofNat i * mulC)

private meta def baToMem64 (ba : ByteArray) : Mem 64 := Id.run do
  let mut m : Mem 64 := ∅
  for addr in [:ba.size] do
    m := m.insert (BitVec.ofNat 64 addr) (ba.get! addr)
  return m

private meta def readLimbsMem64 (m : Mem 64) (base : UInt64) (n : Nat) : Option (List UInt64) :=
  (List.range n).mapM fun k =>
    AVM.memLoad m 8 false (base + UInt64.ofNat (k * 8)) 0xffffffffffffffff

/-! ## 2. Codec Round-Trip Tests (`decodeLimbsLE`, `encodeLimbsLE`, `zeroLimbsLE`) -/

private meta def testCodecRoundTrips : Bool := Id.run do
  let sizes := [0, 1, 2, 4, 8, 32, 64, 65, 128, 256]
  for n in sizes do
    let pad := 16
    let total := pad + n * 8 + pad
    let sentinel : UInt8 := 0xA5
    let mut base := ByteArray.mk (Array.replicate total sentinel)
    let limbs := mkDetLimbs n 0x123456789abcdef0 0x9e3779b97f4a7c15
    let expected := limbsToNat limbs
    let memIn := writeLimbsBA base pad limbs
    if hsz : memIn.size < USize.size then
      if hfit : (USize.ofNat pad).toNat + n * 8 ≤ memIn.size then
        let dec := decodeLimbsLE memIn (USize.ofNat pad) n hfit hsz
        if dec != expected then return false
        -- Round-trip encode into a fresh sentinel-filled buffer
        if hsz2 : base.size < USize.size then
          if hfit2 : (USize.ofNat pad).toNat + n * 8 ≤ base.size then
            let enc := encodeLimbsLE base (USize.ofNat pad) n expected hfit2 hsz2
            if enc.size != base.size then return false
            if readLimbsBA enc pad n != limbs then return false
            -- Check sentinel bytes preserved outside [pad, pad + n*8)
            for j in [:pad] do
              if enc.get! j != sentinel then return false
              if enc.get! (pad + n * 8 + j) != sentinel then return false
            -- Check zero encoding & zero-tail short-circuit
            let encZ := encodeLimbsLE enc (USize.ofNat pad) n 0
              (by rw [size_encodeLimbsLE]; exact hfit2)
              (by rw [size_encodeLimbsLE]; exact hsz2)
            if readLimbsBA encZ pad n != List.replicate n 0 then return false
            -- Small value with long zero tail
            let smallVal : Nat := 0xDEADBEEFCAFEBABE
            let encS := encodeLimbsLE enc (USize.ofNat pad) n smallVal
              (by rw [size_encodeLimbsLE]; exact hfit2) (by rw [size_encodeLimbsLE]; exact hsz2)
            if readLimbsBA encS pad n != natToU64Limbs smallVal n then return false
          else return false
        else return false
      else return false
    else return false
  return true

/-- info: true -/
#guard_msgs in #eval testCodecRoundTrips

/-! ## 3. Exhaustive `O(1)` Guard Negative Tests -/

private meta def testGuardNegatives : Bool := Id.run do
  -- Valid baseline: na=4, nb=2, a=0..32, b=32..48, q=48..80, r=80..96 in 128-byte buffer
  let mut mem := mkZeroBA 128
  mem := writeU64LEBA mem 40 1 -- top limb b[1] = 1
  if !natDivModGuard mem 0 4 32 2 48 80 then return false
  -- na < 4
  if natDivModGuard mem 0 3 32 2 48 80 then return false
  if natDivModGuard mem 0 0 32 2 48 80 then return false
  -- nb < 2
  if natDivModGuard mem 0 4 32 1 48 80 then return false
  if natDivModGuard mem 0 4 32 0 48 80 then return false
  -- na / nb >= 2^28
  if natDivModGuard mem 0 natDivModMaxLimbs 32 2 48 80 then return false
  if natDivModGuard mem 0 4 32 natDivModMaxLimbs 48 80 then return false
  -- Out-of-bounds a, b, q, r (including wrap-around)
  if natDivModGuard mem 104 4 32 2 48 80 then return false
  if natDivModGuard mem 0 4 120 2 48 80 then return false
  if natDivModGuard mem 0 4 32 2 104 80 then return false
  if natDivModGuard mem 0 4 32 2 48 120 then return false
  if natDivModGuard mem 0xfffffffffffffff0 4 32 2 48 80 then return false
  -- All 6 overlap pairs: (q,a), (q,b), (r,a), (r,b), (q,r), (a,b)
  if natDivModGuard mem 0 4 32 2 24 80 then return false  -- q overlaps a
  if natDivModGuard mem 0 4 32 2 40 80 then return false  -- q overlaps b
  if natDivModGuard mem 0 4 32 2 48 16 then return false  -- r overlaps a
  if natDivModGuard mem 0 4 32 2 48 40 then return false  -- r overlaps b
  if natDivModGuard mem 0 4 32 2 48 72 then return false  -- q overlaps r
  if natDivModGuard mem 0 4 24 2 48 80 then return false  -- a overlaps b
  -- Top limb b[nb - 1] == 0
  let memZeroTop := writeU64LEBA mem 40 0
  if natDivModGuard memZeroTop 0 4 32 2 48 80 then return false
  if (natDivModMem memZeroTop 0 4 32 2 48 80).isSome then return false
  return true

/-- info: true -/
#guard_msgs in #eval testGuardNegatives

/-! ## 4. Differential Parity vs Compiled `bignumFiOptMod` & `Nat.div`/`Nat.mod` -/

private meta def runDivModCase (aLimbs bLimbs : List UInt64) (checkAVM : Bool)
    (pOpt : Prog) : Bool := Id.run do
  let na := aLimbs.length
  let nb := bLimbs.length
  let pad := 16
  let aOff := pad
  let bOff := aOff + na * 8 + pad
  let qOff := bOff + nb * 8 + pad
  let rOff := qOff + na * 8 + pad
  let total := rOff + nb * 8 + pad
  let sentinel : UInt8 := 0x5C
  let mut mem := ByteArray.mk (Array.replicate total sentinel)
  mem := writeLimbsBA mem aOff aLimbs
  mem := writeLimbsBA mem bOff bLimbs
  let aU := UInt64.ofNat aOff
  let naU := UInt64.ofNat na
  let bU := UInt64.ofNat bOff
  let nbU := UInt64.ofNat nb
  let qU := UInt64.ofNat qOff
  let rU := UInt64.ofNat rOff
  -- 1. Pure-Lean Nat kernel (`natDivModMem`)
  let some memFast := natDivModMem mem aU naU bU nbU qU rU | return false
  if memFast.size != mem.size then return false
  let aVal := limbsToNat aLimbs
  let bVal := limbsToNat bLimbs
  let qExp := natToU64Limbs (aVal / bVal) na
  let rExp := natToU64Limbs (aVal % bVal) nb
  if readLimbsBA memFast qOff na != qExp then return false
  if readLimbsBA memFast rOff nb != rExp then return false
  -- Inputs & sentinels preserved
  if readLimbsBA memFast aOff na != aLimbs then return false
  if readLimbsBA memFast bOff nb != bLimbs then return false
  for j in [:pad] do
    if memFast.get! j != sentinel then return false
    if memFast.get! (rOff + nb * 8 + j) != sentinel then return false
  -- 2. `natDivModStep` (both top-level `stk = []` and caller return `stk = [saved]`)
  let mut hi := mkZeroBA 64
  hi := writeU64LEBA hi 0 aU
  hi := writeU64LEBA hi 8 naU
  hi := writeU64LEBA hi 16 bU
  hi := writeU64LEBA hi 24 nbU
  hi := writeU64LEBA hi 32 qU
  hi := writeU64LEBA hi 40 rU
  if hhi : hi.size < USize.size then
    if hmem : mem.size < USize.size then
      let sTop : VM.State := ⟨0, hi, mem, [], 0⟩
      match natDivModStep sTop hhi hmem with
      | some (.done [] mOut) => if mOut != memFast then return false
      | _ => return false
      let callerHi := mkZeroBA 32
      let saved : VM.SavedFrame := ⟨77, callerHi, 2, 1⟩
      let sCall : VM.State := ⟨0, hi, mem, [saved], 0⟩
      match natDivModStep sCall hhi hmem with
      | some (.next s1) =>
        if s1.pc != 77 || s1.hi != callerHi || s1.mem != memFast ||
           !s1.stk.isEmpty || s1.retCount != 1 then return false
      | _ => return false
      -- 3. `natDivModBankStep` (clean `dirtyOk = false` and dirty `dirtyOk = true`,
      --    both top-level empty stack and non-empty caller stack)
      for dirty in [false, true] do
        let bank0 := CallBank.initEmpty 0 dirty
        have hbk0 : CallBankOk bank0 := CallBank.initEmpty_ok 0 dirty
        have hstk0 : match bank0.toStack with
            | [] => True
            | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank0.retCount := by
          rw [CallBank.initEmpty_toStack]; trivial
        match natDivModBankStep hi mem bank0 hhi hmem hbk0 hstk0 with
        | some (.done [] mOut) => if mOut != memFast then return false
        | _ => return false
        if hchi : callerHi.size < USize.size then
          let bank1 := CallBank.ofSavedFrames [saved] 0 dirty
          have hbk1 : CallBankOk bank1 := CallBank.ofSavedFrames_ok [saved] 0 dirty
            (fun f hf => by cases hf with | head => exact hchi | tail _ h => cases h)
          have hstk1 : match bank1.toStack with
              | [] => True
              | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank1.retCount := by
            rw [CallBank.ofSavedFrames_toStack]
            exact ⟨hchi, ⟨by dsimp only [saved, bank1, CallBank.ofSavedFrames]; decide,
              fun i hi0 => by cases hi0⟩⟩
          match natDivModBankStep hi mem bank1 hhi hmem hbk1 hstk1 with
          | some (.next pc' hi' mOut bank') =>
            if pc' != 77 || hi' != callerHi || mOut != memFast ||
               bank'.retCount != 1 || bank'.dirtyOk != dirty then return false
          | _ => return false
        else return false
    else return false
  else return false
  -- 4. Optional compiled `bignumFiOptMod` `AVM.run` differential check
  if checkAVM then
    let m0 := baToMem64 mem
    let s0 := AVM.init pOpt "bn_divmod" [aU, naU, bU, nbU, qU, rU] m0
    match AVM.run pOpt 5000000 s0 with
    | .done [] m' =>
      let some qAvm := readLimbsMem64 m' qU na | return false
      let some rAvm := readLimbsMem64 m' rU nb | return false
      if qAvm != qExp || rAvm != rExp then return false
    | _ => return false
  return true

private meta def testDifferentialAndValidators : Bool := Id.run do
  let .ok pRaw := compile bignumFiOptMod | return false
  let pSlot := slotAlloc pRaw
  let pFuse := fuse pSlot
  -- Check structural validators across compile, slotAlloc, and fuse
  for p in [pRaw, pSlot, pFuse] do
    let some fnIdx := p.findFn "bn_divmod" | return false
    let some info := p.fns[fnIdx]? | return false
    let slice := extractSlice p.code info
    if !sliceHasNoCalls slice then return false
    if !checkBnDivModSlice p fnIdx slice then return false
    if !checkEntryArgsLive p fnIdx 6 then return false
    -- Negative slice check: mutate last instruction
    if slice.size > 0 then
      let badSlice := slice.set! 0 .trap
      if badSlice != slice && checkBnDivModSlice p fnIdx badSlice then return false
  -- Differential parity against compiled `pFuse` on small + edge cases:
  -- (a) na=4, nb=2 standard
  let a4 := mkDetLimbs 4 0x123456789abcdef0 0x9e3779b97f4a7c15
  let b2 := mkDetLimbs 2 0xfedcba9876543210 0xbf58476d1ce4e5b9
  if !runDivModCase a4 b2 true pFuse then return false
  -- (b) a < b (q = 0, r = a)
  let aSmall : List UInt64 := [7, 0, 0, 0]
  let bBig : List UInt64 := [0, 1]
  if !runDivModCase aSmall bBig true pFuse then return false
  -- (c) a == b (q = 1, r = 0)
  let aEq : List UInt64 := [0x1111, 0x2222, 0, 0]
  let bEq : List UInt64 := [0x1111, 0x2222]
  if !runDivModCase aEq bEq true pFuse then return false
  -- (d) exact multiple (r = 0)
  let bMul : List UInt64 := [0x5555555555555555, 0xAAAAAAAAAAAAAAAA]
  let aMul := natToU64Limbs (limbsToNat bMul * 0x123456789ABCDEF1) 4
  if !runDivModCase aMul bMul true pFuse then return false
  -- (e) all-1s max limbs
  let aMax := List.replicate 4 0xffffffffffffffff
  let bMax := List.replicate 2 0xffffffffffffffff
  if !runDivModCase aMax bMax true pFuse then return false
  -- (f) Exact `bn_divmod_64_32` benchmark inputs (verified against exact `Nat.div`/`Nat.mod`)
  let a64 := mkDetLimbs 64 0x123456789abcdef0 0x9e3779b97f4a7c15
  let b32 := mkDetLimbs 32 0xfedcba9876543210 0xbf58476d1ce4e5b9
  if !runDivModCase a64 b32 false pFuse then return false
  -- (g) Large `na = 128, nb = 64` exercising `n > 64` divide-and-conquer `encodeLimbsLEAux`
  let a128 := mkDetLimbs 128 0x0123456789abcdef 0x9e3779b97f4a7c15
  let b64 := mkDetLimbs 64 0xfedcba9876543210 0xbf58476d1ce4e5b9
  if !runDivModCase a128 b64 false pFuse then return false
  return true

/-- info: true -/
#guard_msgs in #eval testDifferentialAndValidators

/-! ## 5. Axiom Audit (`<= std3`, Zero Unproved Axioms) -/

/--
info: 'LeanQbe.T.FastInterp.decodeLimbsLE_eq_limbsVal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.decodeLimbsLE_eq_limbsVal

/--
info: 'LeanQbe.T.FastInterp.decodeLimbsLE_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.decodeLimbsLE_lt

/--
info: 'LeanQbe.T.FastInterp.size_encodeLimbsLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.size_encodeLimbsLE

/--
info: 'LeanQbe.T.FastInterp.getElem_encodeLimbsLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.getElem_encodeLimbsLE

/--
info: 'LeanQbe.T.FastInterp.baLimbs_encodeLimbsLE_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.baLimbs_encodeLimbsLE_self

/--
info: 'LeanQbe.T.FastInterp.baLimbs_encodeLimbsLE_disjoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.baLimbs_encodeLimbsLE_disjoint

/--
info: 'LeanQbe.T.FastInterp.natDivModMemFast_size' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.natDivModMemFast_size

/--
info: 'LeanQbe.T.FastInterp.natDivModMemFast_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.natDivModMemFast_spec

/--
info: 'LeanQbe.T.FastInterp.natDivModMemFast_eq_of_bnDivModPost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.natDivModMemFast_eq_of_bnDivModPost

/--
info: 'LeanQbe.T.FastInterp.bnDivModAt_of_module' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.bnDivModAt_of_module

/--
info: 'LeanQbe.T.FastInterp.bnDivModAt_slotAlloc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.bnDivModAt_slotAlloc

/--
info: 'LeanQbe.T.FastInterp.bnDivModAt_fuse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.bnDivModAt_fuse

/--
info: 'LeanQbe.T.FastInterp.bnDivModAt_of_checkBnDivModSlice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.bnDivModAt_of_checkBnDivModSlice

/--
info: 'LeanQbe.T.FastInterp.natDivModStep_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.natDivModStep_sound

/--
info: 'LeanQbe.T.FastInterp.natDivModStep_runSafe_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.natDivModStep_runSafe_eq

/--
info: 'LeanQbe.T.FastInterp.natDivModBankStep_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.natDivModBankStep_sound

/--
info: 'LeanQbe.T.FastInterp.natDivModBankStep_refines' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.natDivModBankStep_refines

end LeanQbeTest.T.FastInterpNatDivKernelTest
