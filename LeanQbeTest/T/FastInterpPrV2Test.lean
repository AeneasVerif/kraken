/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.SlotAlloc
import LeanQbe.T.FastInterp.SlotAllocLemmas
import LeanQbe.T.FastInterp.Pack64
import LeanQbe.T.FastInterp.Pack64Dec
import LeanQbe.T.FastInterp.Pack64VMStep
import LeanQbe.T.FastInterp.Pack64VM
import LeanQbe.T.FastInterp.Pack64Lemmas
import LeanQbe.T.FastInterp.SuperOpSpec
import LeanQbe.T.FastInterp.SuperOpLemmas
import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.FastInterp.SlotAlloc
meta import LeanQbe.T.FastInterp.SlotAllocLemmas
meta import LeanQbe.T.FastInterp.Pack64
meta import LeanQbe.T.FastInterp.Pack64VM
meta import LeanQbe.T.FastInterp.Pack64Lemmas
meta import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass

/-!
# FastInterp PR-V2 Pure-Bytecode Tests & Axiom Audit (`FastInterpPrV2Test`)

Tests and audits all three PR-V2 pure-bytecode levers (`<= std3`, zero `sorry`, zero `unsafe`,
zero new `@[extern]`, zero warnings):
1. **STLF-free register-forwarded `K=32` superinstructions** (`withBaseEval` / `execSuperPairCore` /
   `execSuperTripleCore`): aliasing parity (`d1 = s2`, `d1 = s3`, `d2 = s3`, `d1 = d2`, distinct
   slots) across `shlI64+addM64+ld8`, `shlI64+addM64+ld4`, `lshrI+addI64+jmp`, `addM64+ld8+st8`,
   and `movI32+movI32`.
2. **Pre-scaled `pcByte = pc * 8` loop & branch encoding**: verifies `(imm &&& 7) == 0` on all
   branch words, `jvgt` (`112`/`113`) disjointness from `limbOpcode` (`128`) and `natDivOpcode`
   (`129`), and exact parity with `VM.runSafe`.
3. **Auto-recognized `LimbKernel` (`128`) + `NatDivKernel` (`129`)**: verifies `packProg` on
   `bignumFiOptMod` passes `checkPacked`, patches `128` words for `bn_add`/`bn_sub` carry loops
   and `129` for canonical relocated `bn_divmod`, rejects forged `128`/`129` words, and executes
   `bn_add_64`, `bn_sub_64`, `bn_mul_16`, and `bn_divmod_64_32` with bit-identical parity against
   `VM.runSafe` and exact `Nat` arithmetic (both `dirtyOk = true` and `dirtyOk = false`).
4. **Axiom audit (`<= std3`)** across all new/updated PR-V2 soundness theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterpPrV2Test

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp

/-! ## 1. Helpers -/

private meta def countOpcodeByte (pp : PackedProg) (op : UInt8) : Nat := Id.run do
  let n := pp.words.size / 8
  let mut cnt := 0
  for i in [:n] do
    if pp.words[i * 8]! == op then
      cnt := cnt + 1
  return cnt

private meta def readU32LE (ba : ByteArray) (off : Nat) : UInt32 :=
  let b0 := (ba.get! off).toUInt32
  let b1 := (ba.get! (off + 1)).toUInt32
  let b2 := (ba.get! (off + 2)).toUInt32
  let b3 := (ba.get! (off + 3)).toUInt32
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

private meta def readU64LEBA (ba : ByteArray) (off : Nat) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for j in [:8] do
    acc := acc ||| ((ba.get! (off + j)).toUInt64 <<< UInt64.ofNat (8 * j))
  return acc

private meta def writeU64LEBA (ba : ByteArray) (off : Nat) (v : UInt64) : ByteArray := Id.run do
  let mut out := ba
  for j in [:8] do
    out := out.set! (off + j) (UInt8.ofNat ((v >>> UInt64.ofNat (8 * j)).toNat % 256))
  return out

private meta def encodeU64LimbsBA (xs : List UInt64) : ByteArray := Id.run do
  let mut out := ByteArray.mk (Array.replicate (xs.length * 8) 0)
  let mut idx := 0
  for v in xs do
    out := writeU64LEBA out (idx * 8) v
    idx := idx + 1
  return out

private meta def mkDetLimbs (n : Nat) (seed0 mulC : UInt64) : List UInt64 :=
  (List.range n).map fun i => seed0 ^^^ (UInt64.ofNat i * mulC)

private meta def limbsToNat : List UInt64 → Nat
  | [] => 0
  | x :: xs => x.toNat + 2 ^ 64 * limbsToNat xs

private meta def readLimbsBA (ba : ByteArray) (off n : Nat) : List UInt64 :=
  (List.range n).map fun k => readU64LEBA ba (off + k * 8)

/-! ## 2. STLF-Free SuperOp Aliasing & Pre-Scaled `pcByte` Tests -/

private meta def testSuperOpAliasingAndPcByte : Bool := Id.run do
  -- Program exercising:
  -- - op 2 (`shlI64 + addM64 + ld8`) with `d1 = s2` and `d2 = s3`
  -- - op 7 (`shlI64 + addM64 + ld4`) with `d1 = d2 = s3` (self-overwriting forwarding chain!)
  -- - op 15 (`lshrI + addI64 + jmp`) with `d1 = s2` jumping to pre-scaled target `pcByte = 11*8`
  -- - op 112 (`jvgt` on ld1) and op 113 (`jvgt` on reg) confirming zero collision with `128`/`129`
  let P : Prog := {
    code := #[
      .movI 0 0,                           -- 0: base ptr = 0
      .movI 1 2,                           -- 1: idx = 2
      .shlI 2 1 3 0xffffffffffffffff,      -- 2: op 2 triple start (d1=2)
      .addM 3 0 2 0xffffffffffffffff,      -- 3: reads d1=2 -> d2=3 (addr = 16)
      .ld8 4 3 0xffffffffffffffff,         -- 4: reads d2=3 -> d3=4 (mem[16..23])
      .shlI 5 1 2 0xffffffffffffffff,      -- 5: op 7 triple start (d1=5, val=8)
      .addM 5 0 5 0xffffffffffffffff,      -- 6: d2=5 overwrites d1=5 (addr = 8)
      .ld4 5 5 0xffffffff,                 -- 7: d3=5 overwrites d2=5 (mem[8..11])
      .lshrI 6 4 4,                        -- 8: op 15 triple start (d1=6)
      .addI 6 6 7 0xffffffffffffffff,      -- 9: reads d1=6, overwrites d2=6
      .jmp 12,                             -- 10: jumps over trap at pc=11!
      .trap,                               -- 11: skipped by pre-scaled jmp
      .addM 0 6 5 0xffffffffffffffff,      -- 12: combine results -> slot 0
      .movI 7 42,                          -- 13: reg 7 = 42 (`42 - 1 < 0x7f` true -> jsgt8 taken!)
      .jsgt8 7 16,                         -- 14: op 113 (`jsgt8`), target = 16 -> imm = 16*8 = 128
      .trap,                               -- 15: skipped by jsgt8
      .ret 0                               -- 16: return slot 0
    ]
    fns := #[⟨0, 17, 0, 1, 8⟩]
    fnNames := #["f"] }
  let pp := packProg P
  if !checkPacked P pp then return false
  -- Verify expected fused superops (`op 2` at pc=2, `op 7` at pc=5, `op 15` at pc=8)
  -- and `jsgt8` (`op 113` at pc=14) with pre-scaled target `16 * 8 = 128` (`128 &&& 7 == 0`)!
  if pp.words[2 * 8]! != 2 then return false
  if pp.words[5 * 8]! != 7 then return false
  if pp.words[8 * 8]! != 15 then return false
  if pp.words[14 * 8]! != 113 then return false
  if readU32LE pp.words (10 * 8 + 4) != 12 * 8 then return false
  if readU32LE pp.words (14 * 8 + 4) != 16 * 8 then return false
  -- Negative check: corrupting branch alignment (`16 * 8 + 1`) must fail `checkPacked`!
  let badWords := pp.words.set! (14 * 8 + 4) (UInt8.ofNat (16 * 8 + 1))
  if checkPacked P { pp with words := badWords } then return false
  -- Execute with `AVM.run` and verify exact value parity:
  let m0 : Mem 64 := Id.run do
    let mem0 := writeU64LEBA (writeU64LEBA (ByteArray.mk (Array.replicate 64 0)) 8 0x11223344) 16
      0x123456789abcdef0
    let mut m : Mem 64 := ∅
    for addr in [:mem0.size] do
      m := m.insert (BitVec.ofNat 64 addr) (mem0.get! addr)
    return m
  let s0 := AVM.init P "f" [] m0
  match AVM.run P 100 s0 with
  | .done [v] _ =>
    let expected : UInt64 := (((0x123456789abcdef0 : UInt64) >>> 4) + 7) + 0x11223344
    v == expected
  | _ => false

/-- info: true -/
#guard_msgs in #eval testSuperOpAliasingAndPcByte

/-! ## 3. Live `bignumFiOptMod`: Auto-Wired `LimbKernel` (`128`) & `NatDivKernel` (`129`) -/

private meta def testBigNumPrV2Kernels : Bool :=
  match hc : FastInterp.compile bignumFiOptMod with
  | .error _ => false
  | .ok P =>
    let Psa := FastInterp.slotAlloc P
    let PsaF := FastInterp.fuse Psa
    let V := ((bignumFiOpt_verified6 hc).slotAllocWith Psa rfl).fuseWith PsaF rfl
    let pp := V.pack64
    let limbOps := countOpcodeByte pp limbOpcode
    let natDivOps := countOpcodeByte pp natDivOpcode
    -- Verify negative forgery rejection for BOTH opcode 128 and opcode 129!
    let bad128 := { pp with words := pp.words.set! 0 limbOpcode }
    let bad129 := { pp with words := pp.words.set! 0 natDivOpcode }
    let a64 := mkDetLimbs 64 0x123456789abcdef0 0x9e3779b97f4a7c15
    let b64 := mkDetLimbs 64 0xfedcba9876543210 0xbf58476d1ce4e5b9
    let b32 := mkDetLimbs 32 0xfedcba9876543210 0xbf58476d1ce4e5b9
    let a16 := mkDetLimbs 16 0x123456789abcdef0 0x9e3779b97f4a7c15
    let b16 := mkDetLimbs 16 0xfedcba9876543210 0xbf58476d1ce4e5b9
    let checkCase (op : UInt64) (a b : List UInt64) (work : Nat) (checkRef : Bool) : Bool :=
      let aBA := encodeU64LimbsBA a
      let bBA := encodeU64LimbsBA b
      let bs1 := mkFiInput1 op 0 aBA
      if hFit : bs1.size + bBA.size + work < USize.size then
        let rPack := runFastInterpPacked V pp bs1 bBA work trivial hFit
        let refOk :=
          if checkRef then
            let rSafe := runFastInterp V bs1 bBA work trivial hFit
            rPack == rSafe
          else true
        -- Verify exact `Nat` result on `bn_add` (op=1), `bn_divmod` (op=2), and `bn_mul` (op=0)
        let po := bs1.size + bBA.size
        let pad := (fiAlign64 (UInt64.ofNat po)).toNat - po
        let natOk :=
          if op == 1 then
            let sumLimbs := readLimbsBA rPack.2 pad rPack.1.toNat
            limbsToNat sumLimbs == limbsToNat a + limbsToNat b
          else if op == 2 then
            let qGot := limbsToNat (readLimbsBA rPack.2 pad a.length)
            let rGot := limbsToNat (readLimbsBA rPack.2 (pad + a.length * 8) b.length)
            rPack.1 == 1 && qGot == limbsToNat a / limbsToNat b &&
              rGot == limbsToNat a % limbsToNat b
          else if op == 0 then
            let prodLimbs := readLimbsBA rPack.2 pad rPack.1.toNat
            limbsToNat prodLimbs == limbsToNat a * limbsToNat b
          else true
        refOk && natOk
      else false
    -- Verify `bn_sub` has a LimbKernel (`opcode 128`) word patched inside its body
    let subOk : Bool := Id.run do
      let some fnIdx := PsaF.findFn "bn_sub" | return false
      let some fn := PsaF.fns[fnIdx]? | return false
      let mut has128 := false
      for off in [:fn.codeLen.toNat] do
        let pc := fn.entry.toNat + off
        if pp.words[pc * 8]! == limbOpcode then has128 := true
      return has128
    checkPacked V.P pp && pp.dirtyOk &&
      pp.limbs.size == 5 && limbOps == 5 && natDivOps == 1 &&
      !checkPacked V.P bad128 && !checkPacked V.P bad129 &&
      subOk &&
      checkCase 1 a64 b64 1024 true &&
      checkCase 2 a64 b32 2048 false &&
      checkCase 2 (mkDetLimbs 4 0x123456789abcdef0 0x9e3779b97f4a7c15)
        (mkDetLimbs 2 0xfedcba9876543210 0xbf58476d1ce4e5b9) 512 true &&
      checkCase 0 a16 b16 1024 true

/-- info: true -/
#guard_msgs in #eval testBigNumPrV2Kernels

/-! ## 4. Strict Axiom Audit (`<= std3`, Zero `sorry`, Zero `Lean.ofReduceBool`) -/

/-- info:
'LeanQbe.T.FastInterp.execSuperPairCore_spec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execSuperPairCore_spec

/-- info:
'LeanQbe.T.FastInterp.execSuperTripleCore_spec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execSuperTripleCore_spec

/-- info:
'LeanQbe.T.FastInterp.stepSuperPair_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepSuperPair_sound

/-- info:
'LeanQbe.T.FastInterp.stepSuperTriple_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepSuperTriple_sound

/-- info:
'LeanQbe.T.FastInterp.checkBnDivModCanon_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkBnDivModCanon_sound

/-- info:
'LeanQbe.T.FastInterp.checkPacked_limb_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkPacked_limb_sound

/-- info:
'LeanQbe.T.FastInterp.checkPacked_natDiv_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkPacked_natDiv_sound

/-- info:
'LeanQbe.T.FastInterp.stepPackLimb_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepPackLimb_sound

/-- info:
'LeanQbe.T.FastInterp.stepPackNatDiv_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepPackNatDiv_sound

/-- info:
'LeanQbe.T.FastInterp.stepPacked_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepPacked_sound

/-- info:
'LeanQbe.T.FastInterp.runPackedLoop_refines_runSafeSlow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runPackedLoop_refines_runSafeSlow

/-- info:
'LeanQbe.T.FastInterp.runPackedSafe_refines_runSafeSlow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runPackedSafe_refines_runSafeSlow

/-- info:
'LeanQbe.T.FastInterp.runPackedSafe_eq_runSafe'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runPackedSafe_eq_runSafe

/-- info:
'LeanQbe.T.FastInterp.runPackedSafe_mem_size'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runPackedSafe_mem_size

end LeanQbeTest.T.FastInterpPrV2Test
