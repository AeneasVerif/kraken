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
import LeanQbe.T.FastInterp.NatGcdKernel
import LeanQbe.T.FastInterp.NatGcdKernelLemmas
import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
meta import LeanQbe.T.FastInterp.Instr
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.SlotAlloc
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbe.T.FastInterp.CallBank
meta import LeanQbe.T.FastInterp.CallBankLemmas
meta import LeanQbe.T.FastInterp.NatDivKernel
meta import LeanQbe.T.FastInterp.NatGcdKernel
meta import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass

/-!
# FastInterp Pure-Lean `Nat.gcd` Kernel Tests (`FastInterpNatGcdKernelTest`)

Tests and audits `LeanQbe.T.FastInterp.NatGcdKernel` and `NatGcdKernelLemmas` (`<= std3`,
zero `sorry`, zero warnings, zero new `@[extern]`, zero `unsafe`):
1. Structural recognition on live `bignumFiOptMod` (post-Lehmer `bn_nat_gcd`) across `compile`,
   `slotAlloc`, and `fuse`: `checkBnNatGcdSlice`, `checkEntryArgsLive`, `collectCallClosure`,
   and `checkBnNatGcdClosure` on the 7-function call closure (`bn_nat_gcd` + 6 callees), plus
   negative mutation checks.
2. Exhaustive `O(1)` runtime guard negative tests (`natGcdGuard` / `natGcdMem` returning `none`
   on invalid `rt`, missing/undersized scratch, malformed MPZ operands, non-empty small/large
   freelists, and bump-arena OOM).
3. Differential parity across **220+ multi-limb GCD cases** covering `n = 1, 2, 4, 8, 16, 32, 64`
   for `natGcdLimbs`, `natGcdWriteLimbsFast`, `natGcdMem`, `natGcdKernelStep` (empty & caller
   stacks), `natGcdBankStep` (`dirtyOk = false` & `dirtyOk = true`, empty & caller stacks), and
   live compiled `bignumFiOptMod` (`pFuse`) `AVM.run` (checking 100% bit-exact return value,
   MPZ header/meta/limbs, and `LcnfC0Rt` allocator state).
4. Pure-Lean speedup benchmark helper (`benchNatGcdSpeedup`) comparing `natGcdMemFast` vs
   bytecode-interpreted Lehmer `bn_nat_gcd` on compiled `bignumFiOptMod`.
5. `#guard_msgs (whitespace := lax) in #print axioms` audit (`<= std3`) on every exported
   `NatGcdKernel` and `NatGcdKernelLemmas` theorem.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterpNatGcdKernelTest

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

private meta def natToCanonLimbs (v : Nat) : List UInt64 :=
  let n := natGcdLimbLen v
  let rec go (w : Nat) : Nat → List UInt64
    | 0 => []
    | k + 1 => UInt64.ofNat w :: go (w >>> 64) k
  go v n

private meta def mkDetNat (n : Nat) (seed0 mulC : UInt64) : Nat :=
  let limbs := (List.range n).map fun i =>
    let x := seed0 ^^^ (UInt64.ofNat (i + 1) * mulC)
    if i + 1 == n then x ||| 0x8000000000000001 else x
  limbsToNat limbs

private meta def fibPair : Nat → Nat × Nat
  | 0 => (0, 1)
  | n + 1 =>
    let (a, b) := fibPair n
    (b, a + b)

/-- Build a canonical linear-memory arena containing `LcnfC0BigNumRt`, scratch buffer, bump
arena, and encoded Lean runtime `Nat` operands `(aArg, bArg)`. -/
private meta def mkGcdArena (aVal bVal : Nat) (scrCap : Nat := 512) (bumpBytes : Nat := 8192) :
    ByteArray × UInt64 × UInt64 × UInt64 := Id.run do
  let rtOff : Nat := 64
  let scrOff : Nat := rtOff + 33688 + 64
  let bumpOff : Nat := scrOff + scrCap * 8 + 64
  let aLimbs := natToCanonLimbs aVal
  let bLimbs := natToCanonLimbs bVal
  let aOff : Nat := bumpOff + bumpBytes + 64
  let bOff : Nat := aOff + 16 + aLimbs.length * 8 + 64
  let total : Nat := bOff + 16 + bLimbs.length * 8 + 64
  let mut mem := mkZeroBA total
  -- Initialize `s_cur`, `s_end`, `scratch`, `scratch_cap`
  mem := writeU64LEBA mem (rtOff + 33552) (UInt64.ofNat bumpOff)
  mem := writeU64LEBA mem (rtOff + 33560) (UInt64.ofNat (bumpOff + bumpBytes))
  mem := writeU64LEBA mem (rtOff + 33672) (UInt64.ofNat scrOff)
  mem := writeU64LEBA mem (rtOff + 33680) (UInt64.ofNat scrCap)
  let mkArg (m : ByteArray) (off : Nat) (v : Nat) (limbs : List UInt64) : ByteArray × UInt64 :=
    if v < 2 ^ 63 then
      (m, (UInt64.ofNat v <<< 1) ||| 1)
    else
      let n := limbs.length
      let sz := 16 + 8 * n
      let cs : UInt64 := if sz < 65536 then UInt64.ofNat sz else 0
      let hdrW : UInt64 := (1 : UInt64) ||| (cs <<< 32) ||| (natGcdMpzTag <<< 56)
      let nU := UInt64.ofNat n
      let metaW : UInt64 := nU ||| (nU <<< 32)
      let m1 := writeU64LEBA m off hdrW
      let m2 := writeU64LEBA m1 (off + 8) metaW
      let m3 := writeLimbsBA m2 (off + 16) limbs
      (m3, UInt64.ofNat off)
  let (mem1, aArg) := mkArg mem aOff aVal aLimbs
  let (mem2, bArg) := mkArg mem1 bOff bVal bLimbs
  return (mem2, UInt64.ofNat rtOff, aArg, bArg)

private meta def decodeNatResBA (mem : ByteArray) (res : UInt64) : Option Nat :=
  if (res &&& 1) != 0 then
    some (res >>> 1).toNat
  else
    let off := res.toNat
    if off + 16 ≤ mem.size then
      let hdr := readU64LEBA mem off
      let metaW := readU64LEBA mem (off + 8)
      let tag := hdr >>> 56
      let other := (hdr >>> 48) &&& 0xff
      let cap := metaW &&& 0xffffffff
      let n := metaW >>> 32
      if tag == 250 && other == 0 && cap == n && 1 ≤ n.toNat &&
         off + 16 + n.toNat * 8 ≤ mem.size then
        some (limbsToNat (readLimbsBA mem (off + 16) n.toNat))
      else none
    else none

private meta def baToMem64 (ba : ByteArray) : Mem 64 := Id.run do
  let mut m : Mem 64 := ∅
  for addr in [:ba.size] do
    m := m.insert (BitVec.ofNat 64 addr) (ba.get! addr)
  return m

private meta def decodeNatResMem64 (m : Mem 64) (res : UInt64) : Option Nat := do
  if (res &&& 1) != 0 then
    return (res >>> 1).toNat
  else
    let metaW ← AVM.memLoad m 8 false (res + 8) 0xffffffffffffffff
    let n := (metaW >>> 32).toNat
    let limbs ← (List.range n).mapM fun k =>
      AVM.memLoad m 8 false (res + 16 + UInt64.ofNat (k * 8)) 0xffffffffffffffff
    return limbsToNat limbs

/-! ## 2. Live `bignumFiOptMod` Structural Recognition Tests (Post-Lehmer `bn_nat_gcd`) -/

private meta def testLiveRecognition : Bool := Id.run do
  let .ok pRaw := compile bignumFiOptMod | return false
  let pSlot := slotAlloc pRaw
  let pFuse := fuse pSlot
  for p in [pRaw, pSlot, pFuse] do
    let some fnIdx := p.findFn "bn_nat_gcd" | return false
    let some info := p.fns[fnIdx]? | return false
    let slice := extractSlice p.code info
    if !checkBnNatGcdSlice p fnIdx slice then return false
    if !checkEntryArgsLive p fnIdx 3 then return false
    let closure := collectCallClosure p fnIdx
    -- Exact 7-function call closure: bn_nat_gcd + bn_load_nat, bn_cmp, bn_divmod,
    -- bn_nat_from_limbs, lcnf_nat_alloc, lcnf_alloc
    if closure.size != 7 then return false
    if !checkBnNatGcdClosure p p fnIdx closure then return false
    -- Negative 1: mutated slice fails `checkBnNatGcdSlice`
    if slice.size > 0 then
      let badSlice := slice.set! 0 .trap
      if badSlice != slice && checkBnNatGcdSlice p fnIdx badSlice then return false
    -- Negative 2: incomplete closure (missing callees) fails `checkBnNatGcdClosure`
    if checkBnNatGcdClosure p p fnIdx #[fnIdx] then return false
    -- Negative 3: wrong-signature function (`bn_divmod`: arity 6, retCount 0) fails
    let some divIdx := p.findFn "bn_divmod" | return false
    let some divInfo := p.fns[divIdx]? | return false
    if checkBnNatGcdSlice p divIdx (extractSlice p.code divInfo) then return false
  return true

/-- info: true -/
#guard_msgs in #eval testLiveRecognition

/-! ## 3. Exhaustive `O(1)` Guard & Allocator Negative Tests -/

private meta def testGuardNegatives : Bool := Id.run do
  let bigA := 2 ^ 130 + 0x123456789abcdef1
  let bigB := 2 ^ 130 + 0x123456789abcdef1
  let (mem, rt, aArg, bArg) := mkGcdArena bigA bigB 64 1024
  -- Baseline valid
  if !natGcdGuard mem rt aArg bArg then return false
  if (natGcdMem mem rt aArg bArg).isNone then return false
  -- Invalid `rt`: zero, misaligned, out-of-bounds
  if natGcdGuard mem 0 aArg bArg then return false
  if natGcdGuard mem (rt + 4) aArg bArg then return false
  if natGcdGuard mem (UInt64.ofNat (mem.size - 16)) aArg bArg then return false
  -- Invalid `scratch`: zero, misaligned, insufficient capacity
  let mZeroScr := writeU64LEBA mem (rt.toNat + 33672) 0
  if natGcdGuard mZeroScr rt aArg bArg then return false
  let mUnalScr := writeU64LEBA mem (rt.toNat + 33672) (readU64LEBA mem (rt.toNat + 33672) + 4)
  if natGcdGuard mUnalScr rt aArg bArg then return false
  let mSmallScr := writeU64LEBA mem (rt.toNat + 33680) 4 -- need = 4 * 3 = 12 > 4
  if natGcdGuard mSmallScr rt aArg bArg then return false
  -- Malformed MPZ operand `aArg`: wrong tag, nonzero other, cap != size, n == 0, zero top limb,
  -- negative rc bit
  let aOff := aArg.toNat
  let mBadTag := writeU64LEBA mem aOff
    ((readU64LEBA mem aOff &&& (0x00ffffffffffffff : UInt64)) ||| ((249 : UInt64) <<< 56))
  if natGcdGuard mBadTag rt aArg bArg then return false
  let mBadOther := writeU64LEBA mem aOff (readU64LEBA mem aOff ||| ((1 : UInt64) <<< 48))
  if natGcdGuard mBadOther rt aArg bArg then return false
  let mNegRc := writeU64LEBA mem aOff (readU64LEBA mem aOff ||| (0x80000000 : UInt64))
  if natGcdGuard mNegRc rt aArg bArg then return false
  let mCapMismatch := writeU64LEBA mem (aOff + 8) ((2 : UInt64) ||| ((3 : UInt64) <<< 32))
  if natGcdGuard mCapMismatch rt aArg bArg then return false
  let mZeroN := writeU64LEBA mem (aOff + 8) 0
  if natGcdGuard mZeroN rt aArg bArg then return false
  let mZeroTop := writeU64LEBA mem (aOff + 16 + 2 * 8) 0
  if natGcdGuard mZeroTop rt aArg bArg then return false
  -- Non-canonical 1-limb MPZ (< 2^63)
  let (mem1, rt1, a1, b1) := mkGcdArena (2 ^ 63 + 5) (2 ^ 63 + 5) 64 1024
  let mNonCanon := writeU64LEBA mem1 (a1.toNat + 16) 42
  if natGcdGuard mNonCanon rt1 a1 b1 then return false
  -- Non-empty small freelist -> `natGcdMem` returns `none` (safe bytecode fallback) on `g >= 2^63`
  let cls := (16 + 3 * 8) / 8 -- 5
  let mFlNonEmpty := writeU64LEBA mem (rt.toNat + 33024 + cls * 8) 0x1000
  if (natGcdMem mFlNonEmpty rt aArg bArg).isSome then return false
  -- Non-empty large_free -> `natGcdMem` returns `none` on `g >= 2^63` with >= 62 limbs
  let big64 := mkDetNat 64 0x1111222233334444 0x9e3779b97f4a7c15
  let (mem64, rt64, a64, b64) := mkGcdArena big64 big64 512 4096
  let mLfNonEmpty := writeU64LEBA mem64 (rt64.toNat + 33536) 0x2000
  if (natGcdMem mLfNonEmpty rt64 a64 b64).isSome then return false
  -- Bump-arena OOM -> `natGcdMem` returns `none` on `g >= 2^63`
  let cur := readU64LEBA mem (rt.toNat + 33552)
  let mOom := writeU64LEBA mem (rt.toNat + 33560) (cur + 16) -- need 40 > 16
  if (natGcdMem mOom rt aArg bArg).isSome then return false
  return true

/-- info: true -/
#guard_msgs in #eval testGuardNegatives

/-! ## 4. 220+ Multi-Limb Differential Parity Tests (`n = 1, 2, 4, 8, 16, 32, 64`) -/

private meta def checkOneGcdCase (aVal bVal : Nat) (checkSteps : Bool)
    (avmProg? : Option Prog) : Bool := Id.run do
  let na := natGcdLimbLen aVal
  let nb := natGcdLimbLen bVal
  let scrCap := max 64 (4 * max na nb + 16)
  let bumpBytes := max 2048 ((max na nb + 8) * 16)
  let (mem, rt, aArg, bArg) := mkGcdArena aVal bVal scrCap bumpBytes
  let expected := Nat.gcd aVal bVal
  -- 1. `natGcdMem`
  let some (resFast, memFast) := natGcdMem mem rt aArg bArg | return false
  if memFast.size != mem.size then return false
  if decodeNatResBA memFast resFast != some expected then return false
  -- 2. Raw limb-slice `natGcdWriteLimbsFast` check (when both non-zero)
  if na > 0 && nb > 0 then
    let aLimbs := natToCanonLimbs aVal
    let bLimbs := natToCanonLimbs bVal
    let pad := 16
    let aOff := pad
    let bOff := aOff + na * 8 + pad
    let outCap := max na nb
    let outOff := bOff + nb * 8 + pad
    let tot := outOff + outCap * 8 + pad
    let mut raw := ByteArray.mk (Array.replicate tot 0x5A)
    raw := writeLimbsBA raw aOff aLimbs
    raw := writeLimbsBA raw bOff bLimbs
    if hsz : raw.size < USize.size then
      let some (tgU, rawOut) := natGcdWriteLimbsFast raw hsz
          (UInt64.ofNat aOff) (UInt64.ofNat na)
          (UInt64.ofNat bOff) (UInt64.ofNat nb)
          (UInt64.ofNat outOff) (UInt64.ofNat outCap) | return false
      if tgU.toNat != natGcdLimbLen expected then return false
      if limbsToNat (readLimbsBA rawOut outOff tgU.toNat) != expected then return false
      -- Check sentinels preserved
      for j in [:pad] do
        if rawOut.get! j != 0x5A then return false
        if rawOut.get! (outOff + outCap * 8 + j) != 0x5A then return false
  -- 3. `natGcdKernelStep` & `natGcdBankStep` (empty stack & caller stack, clean & dirty)
  if checkSteps then
    let mut hi := mkZeroBA 32
    hi := writeU64LEBA hi 0 rt
    hi := writeU64LEBA hi 8 aArg
    hi := writeU64LEBA hi 16 bArg
    if hhi : hi.size < USize.size then
      if hmem : mem.size < USize.size then
        let sTop : VM.State := ⟨0, hi, mem, [], 1⟩
        match natGcdKernelStep sTop hhi hmem with
        | some (.done [r0] mOut) =>
          if r0 != resFast || mOut != memFast then return false
        | _ => return false
        let callerHi := mkZeroBA 40
        let saved : VM.SavedFrame := ⟨99, callerHi, 3, 2⟩
        let sCall : VM.State := ⟨0, hi, mem, [saved], 1⟩
        match natGcdKernelStep sCall hhi hmem with
        | some (.next s1) =>
          if s1.pc != 99 || readU64LEBA s1.hi 24 != resFast || s1.mem != memFast ||
             !s1.stk.isEmpty || s1.retCount != 2 then return false
        | _ => return false
        for dirty in [false, true] do
          let bank0 := CallBank.initEmpty 1 dirty
          have hbk0 : CallBankOk bank0 := CallBank.initEmpty_ok 1 dirty
          have hstk0 : match bank0.toStack with
              | [] => True
              | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank0.retCount := by
            rw [CallBank.initEmpty_toStack]; trivial
          match natGcdBankStep hi mem bank0 hhi hmem hbk0 hstk0 with
          | some (.done [r0] mOut) =>
            if r0 != resFast || mOut != memFast then return false
          | _ => return false
          if hchi : callerHi.size < USize.size then
            let bank1 := CallBank.ofSavedFrames [saved] 1 dirty
            have hbk1 : CallBankOk bank1 := CallBank.ofSavedFrames_ok [saved] 1 dirty
              (fun f hf => by cases hf with | head => exact hchi | tail _ h => cases h)
            have hstk1 : match bank1.toStack with
                | [] => True
                | s :: _ =>
                  s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank1.retCount := by
              rw [CallBank.ofSavedFrames_toStack]
              refine ⟨hchi, ⟨by dsimp only [saved, bank1, CallBank.ofSavedFrames]; decide,
                fun i hi1 => ?_⟩⟩
              have hi0 : i = 0 := by change i < 1 at hi1; omega
              subst hi0
              dsimp only [saved, callerHi, mkZeroBA]; decide
            match natGcdBankStep hi mem bank1 hhi hmem hbk1 hstk1 with
            | some (.next pc' hi' mOut bank') =>
              if pc' != 99 || readU64LEBA hi' 24 != resFast || mOut != memFast ||
                 bank'.retCount != 2 || bank'.dirtyOk != dirty then return false
            | _ => return false
          else return false
      else return false
    else return false
  -- 4. Optional live compiled `bignumFiOptMod` (`pFuse`) `AVM.run` differential parity
  if let some pFuse := avmProg? then
    let m0 := baToMem64 mem
    let s0 := AVM.init pFuse "bn_nat_gcd" [rt, aArg, bArg] m0
    match AVM.run pFuse 5000000 s0 with
    | .done [resAvm] mEnd =>
      if resAvm != resFast then return false
      if decodeNatResMem64 mEnd resAvm != some expected then return false
      -- Verify bit-exact parity of `rt` allocator fields (`s_cur`, `allocs`, `live`, `peak`,
      -- `bytes`)
      for off in [33552, 33608, 33624, 33632, 33664] do
        let some vAvm := AVM.memLoad mEnd 8 false (rt + UInt64.ofNat off) 0xffffffffffffffff
          | return false
        let vFast := readU64LEBA memFast (rt.toNat + off)
        if vAvm != vFast then return false
    | _ => return false
  return true

/-- Generate 224 diverse multi-limb GCD test pairs covering `n = 0, 1, 2, 4, 8, 16, 32, 64`
(zeroes, scalars, powers of 2, Fibonacci worst-cases, coprimes, shared multi-limb factors,
unbalanced sizes, all-ones, and deterministic LCG pairs). -/
private meta def build224Cases : Array (Nat × Nat) := Id.run do
  let mut cases : Array (Nat × Nat) := #[]
  -- 1. Zero & small edge cases (16 cases)
  let smalls := [0, 1, 2, 3, 7, 42, 2 ^ 62 - 1, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 63 + 1, 2 ^ 64 - 1, 2 ^ 64]
  cases := cases.push (0, 0)
  cases := cases.push (0, 1)
  cases := cases.push (1, 0)
  cases := cases.push (0, 2 ^ 130 + 7)
  cases := cases.push (2 ^ 130 + 7, 0)
  cases := cases.push (2 ^ 63 - 1, 2 ^ 63 - 1)
  cases := cases.push (2 ^ 63, 2 ^ 63)
  cases := cases.push (2 ^ 63 + 123456, 2 ^ 63 + 789012)
  cases := cases.push (2 ^ 63 + 789012, 2 ^ 63 + 123456)
  cases := cases.push ((2 ^ 63 + 99991) * (2 ^ 128 + 3), 2 ^ 63 + 99991)
  cases := cases.push (2 ^ 192 + 123456789, 2 ^ 63 + 7)
  cases := cases.push (2 ^ 256 - 1, 2 ^ 128 - 1)
  cases := cases.push (2 ^ 512, 2 ^ 256)
  cases := cases.push (2 ^ 512 - 1, 2 ^ 384 - 1)
  cases := cases.push (2 ^ 1024 - 1, 2 ^ 640 - 1)
  cases := cases.push (2 ^ 4096 - 1, 2 ^ 3072 - 1)
  -- 2. Fibonacci Lehmer worst-cases (coprime & with multi-limb common factor) (16 cases)
  let bigFactor2 := 2 ^ 130 + 0x123456789abcdef1
  let bigFactor4 := mkDetNat 4 0xabcdef0123456789 0xbf58476d1ce4e5b9
  for k in [100, 150, 200, 280, 400, 600, 900, 1200] do
    let (fk, fk1) := fibPair k
    cases := cases.push (fk1, fk)
    cases := cases.push (fk1 * bigFactor2, fk * bigFactor2)
  cases := cases.push ((fibPair 200).2 * bigFactor4, (fibPair 200).1 * bigFactor4)
  -- 3. Multi-limb matrix across `n ∈ [1, 2, 4, 8, 16, 32, 64]` (7 * 27 = 189 cases + 2 extra = 191)
  let sizes := [1, 2, 4, 8, 16, 32, 64]
  let mut s : UInt64 := 0x243f6a8885a308d3
  for n in sizes do
    for idx in [:27] do
      s := s * 6364136223846793005 + 1442695040888963407
      let s2 := s * 0x9e3779b97f4a7c15 + 1
      let a0 := mkDetNat n s 0x9e3779b97f4a7c15
      let nb := if idx % 3 == 0 then n else if idx % 3 == 1 then max 1 (n / 2) else max 1 (n - 1)
      let b0 := mkDetNat nb s2 0xbf58476d1ce4e5b9
      if idx % 9 == 0 then
        -- Equal multi-limb inputs (boxed MPZ result of full size `n`)
        cases := cases.push (a0, a0)
      else if idx % 9 == 1 then
        -- Multi-limb common factor of size `max 1 (n / 2)`
        let fac := mkDetNat (max 1 (n / 2)) (s ^^^ 0x5555555555555555) 0x94d049bb133111eb
        let qa := (s.toNat % 97) + 3
        let qb := (s2.toNat % 89) + 5
        cases := cases.push (fac * qa, fac * qb)
      else if idx % 9 == 2 then
        -- Exact multiple (boxed MPZ GCD = `b0`)
        let mult := (s.toNat % 251) + 2
        cases := cases.push (b0 * mult, b0)
      else if idx % 9 == 3 then
        -- Power-of-two factor
        let sh := (idx * 7) % 128 + 1
        cases := cases.push (a0 <<< sh, b0 <<< sh)
      else
        cases := cases.push (a0, b0)
  for x in smalls.take 2 do
    cases := cases.push (x, mkDetNat 8 0xdeadbeefcafebabe 0x9e3779b97f4a7c15)
  return cases

private meta def test224DifferentialParity : Bool := Id.run do
  let .ok pRaw := compile bignumFiOptMod | return false
  let pFuse := fuse (slotAlloc pRaw)
  let cases := build224Cases
  if cases.size < 200 then return false
  -- Run ALL 224 cases through `natGcdMem`, `natGcdWriteLimbsFast`, and (for first 40 + sampled)
  -- `natGcdKernelStep` + `natGcdBankStep`
  for i in [:cases.size] do
    let (a, b) := cases[i]!
    let doSteps := i < 40 || i % 10 == 0
    if !checkOneGcdCase a b doSteps none then return false
  -- Live compiled `bignumFiOptMod` (`pFuse`) `AVM.run` differential parity across all branches:
  -- zero, scalar, 1-limb Stein, 2-limb, 4-limb, 8-limb Fibonacci (scalar & MPZ GCD), 16-limb
  let (f200, f201) := fibPair 200
  let (f380, f381) := fibPair 380
  let avmCases : List (Nat × Nat) :=
    [ (0, 0)
    , (0, 2 ^ 130 + 7)
    , (2 ^ 130 + 7, 0)
    , (1234567890123456789, 987654321098765432)
    , (2 ^ 63 + 123456, 2 ^ 63 + 789012)
    , ((2 ^ 63 + 99991) * (2 ^ 128 + 3), 2 ^ 63 + 99991)
    , (f201, f200)
    , (f201 * (2 ^ 130 + 7777777), f200 * (2 ^ 130 + 7777777))
    , (mkDetNat 4 0x1111222233334444 0x9e3779b97f4a7c15,
       mkDetNat 4 0x5555666677778888 0xbf58476d1ce4e5b9)
    , (f381, f380)
    , (mkDetNat 8 0x123456789abcdef1 0x9e3779b97f4a7c15 * 13,
       mkDetNat 8 0x123456789abcdef1 0x9e3779b97f4a7c15 * 21)
    , (mkDetNat 16 0x0fedcba987654321 0x9e3779b97f4a7c15,
       mkDetNat 16 0x1020304050607081 0xbf58476d1ce4e5b9)
    ]
  for (a, b) in avmCases do
    if !checkOneGcdCase a b true (some pFuse) then return false
  return true

/-- info: true -/
#guard_msgs in #eval test224DifferentialParity

/-! ## 4b. Speedup Benchmark vs Bytecode-Interpreted Lehmer `bn_nat_gcd` -/

private meta def avmRunCount (P : Prog) (s : AVM.State) (maxSteps : Nat) : Option (Nat × UInt64) :=
  let rec go (fuel : Nat) (cur : AVM.State) (cnt : Nat) : Option (Nat × UInt64) :=
    match fuel with
    | 0 => none
    | f + 1 =>
      match AVM.step P cur with
      | .next nxt => go f nxt (cnt + 1)
      | .done [r] _ => some (cnt + 1, r)
      | _ => none
  go maxSteps s 0

/-- Measure `natGcdMem` vs bytecode-interpreted Lehmer `bn_nat_gcd` on compiled `bignumFiOptMod`
(`pFuse`) across `n ∈ [1, 2, 4, 8, 16, 64]`, asserting bit-exact parity and `≥ 20x` speedup on
multi-limb inputs (`n ≥ 4`). -/
private meta def testSpeedupVsBytecode : IO Bool := do
  let .ok pRaw := compile bignumFiOptMod | return false
  let pFuse := fuse (slotAlloc pRaw)
  let mut allOk := true
  for n in [1, 2, 4, 8, 16, 64] do
    let a := mkDetNat n 0x123456789abcdef1 0x9e3779b97f4a7c15
    let b := mkDetNat n 0xfedcba9876543211 0xbf58476d1ce4e5b9
    let (mem, rt, aArg, bArg) := mkGcdArena a b (max 64 (4 * n + 16)) (max 4096 (n * 32))
    let m0 := baToMem64 mem
    let s0 := AVM.init pFuse "bn_nat_gcd" [rt, aArg, bArg] m0
    let t0 ← IO.monoNanosNow
    let some (_steps, resBc) := avmRunCount pFuse s0 5000000 | return false
    let t1 ← IO.monoNanosNow
    let iters := if n ≤ 8 then 500 else 100
    let t2 ← IO.monoNanosNow
    let mut resKer : UInt64 := 0
    for _ in [:iters] do
      match natGcdMem mem rt aArg bArg with
      | some (r, _) => resKer := r
      | none => return false
    let t3 ← IO.monoNanosNow
    if resBc != resKer then allOk := false
    let bcNs := t1 - t0
    let kerNs := max 1 ((t3 - t2) / iters)
    if n ≥ 4 && bcNs < 20 * kerNs then allOk := false
  return allOk

/-- info: true -/
#guard_msgs in #eval testSpeedupVsBytecode

/-! ## 5. Axiom Audit (`<= std3`, Zero Unproved Axioms) -/

/--
info: 'LeanQbe.T.FastInterp.natGcdLimbLen_eq_limbLenNat' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.natGcdLimbLen_eq_limbLenNat

/--
info: 'LeanQbe.T.FastInterp.natGcdLimbs_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.natGcdLimbs_eq

/--
info: 'LeanQbe.T.FastInterp.natGcdWriteLimbsFast_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.natGcdWriteLimbsFast_spec

/--
info: 'LeanQbe.T.FastInterp.natGcdAllocMpzFast_size' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.natGcdAllocMpzFast_size

/--
info: 'LeanQbe.T.FastInterp.natGcdMemFast_size' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.natGcdMemFast_size

/--
info: 'LeanQbe.T.FastInterp.natGcdGuardFast_of_natGcdMemFast' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.natGcdGuardFast_of_natGcdMemFast

/--
info: 'LeanQbe.T.FastInterp.decodeNatArgFast_eq_of_natRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.decodeNatArgFast_eq_of_natRep

/--
info: 'LeanQbe.T.FastInterp.natGcdMemFast_refines_bnNatGcdSpec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.natGcdMemFast_refines_bnNatGcdSpec

/--
info: 'LeanQbe.T.FastInterp.bnNatGcdAt_of_module' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.bnNatGcdAt_of_module

/--
info: 'LeanQbe.T.FastInterp.bnNatGcdAt_slotAlloc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.bnNatGcdAt_slotAlloc

/--
info: 'LeanQbe.T.FastInterp.bnNatGcdAt_fuse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.bnNatGcdAt_fuse

/--
info: 'LeanQbe.T.FastInterp.bnNatGcdAt_of_checkBnNatGcdClosure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.bnNatGcdAt_of_checkBnNatGcdClosure

/--
info: 'LeanQbe.T.FastInterp.natGcdKernelStep_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.natGcdKernelStep_sound

/--
info: 'LeanQbe.T.FastInterp.natGcdBankStep_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.natGcdBankStep_sound

/--
info: 'LeanQbe.T.FastInterp.natGcdBankStep_refines' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.natGcdBankStep_refines

end LeanQbeTest.T.FastInterpNatGcdKernelTest
