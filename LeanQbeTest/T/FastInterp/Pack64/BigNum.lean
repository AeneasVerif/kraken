/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Pack64
import LeanQbe.T.FastInterp.Pack64VM
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.LimbAddKernelLemmas
import LeanQbe.T.FastInterp.SlotAllocLemmas
import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
import LeanQbe.T.Examples.FastInterp.KitLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.FastInterp.Pack64
meta import LeanQbe.T.FastInterp.Pack64VM
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.FastInterp.SlotAlloc
meta import LeanQbe.T.FastInterp.SlotAllocLemmas
meta import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
meta import LeanQbe.T.Examples.FastInterp.Kit
meta import LeanQbe.T.Examples.FastInterp.KitLemmas
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# FastInterp Pack64 `81`-Fn BigNum Tests (`Pack64.BigNum`)

Sharded from `FastInterpPack64Test` (Section 2): live `#guard` `checkPacked = true` +
differential equality on `81`-fn `bignumFiOptMod` (`self_mul4`, `self_add4`, `self_divmod4_2`)
and opaque theorem instantiation `bn_pack64_sound`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.Pack64.BigNum

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp

private def mkDetLimbs (n : Nat) (seed0 mulC : UInt64) : List UInt64 :=
  (List.range n).map fun i => seed0 ^^^ (UInt64.ofNat i * mulC)

private def encodeU64LimbsBA (xs : List UInt64) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (8 * xs.length)
  for v in xs do
    for j in [:8] do
      out := out.push (UInt8.ofNat ((v >>> UInt64.ofNat (8 * j)).toNat % 256))
  return out

private theorem bn_pack64_sound {prog : Prog}
    (hc : FastInterp.compile bignumFiOptMod = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    let V := (bignumFiOpt_verified6 hc).slotAlloc.fuse
    ∃ m' : Mem 64,
      BignumFiPost bs1.data.toList bs2.data.toList n
        (runFastInterpPackedRc V V.pack64 bs1 bs2 n trivial hFit).toBitVec m' := by
  intro V
  obtain ⟨_, m', _, _, hpost⟩ := runFastInterpPackedRc_post V V.pack64 bs1 bs2 n trivial hFit
  exact ⟨m', hpost⟩

private def limbsToNat : List UInt64 → Nat
  | [] => 0
  | x :: xs => x.toNat + 2 ^ 64 * limbsToNat xs

private def natToU64Limbs : Nat → Nat → List UInt64
  | 0, _ => []
  | k + 1, v => UInt64.ofNat v :: natToU64Limbs k (v >>> 64)

private def readOutLimbs (len1 len2 count : Nat) (outSlice : ByteArray) : List UInt64 :=
  let pad := fiAlign64Nat (len1 + len2) - (len1 + len2)
  (List.range count).map fun i => fiReadU64LEBA outSlice (pad + 8 * i)

#guard
  match hc : FastInterp.compile bignumFiOptMod with
  | .error _ => false
  | .ok P =>
    let Psa := FastInterp.slotAlloc P
    let PsaF := FastInterp.fuse Psa
    let V := ((bignumFiOpt_verified6 hc).slotAllocWith Psa rfl).fuseWith PsaF rfl
    let pp := V.pack64
    let a4L := mkDetLimbs 4 0x123456789abcdef0 0x9e3779b97f4a7c15
    let b4L := mkDetLimbs 4 0xfedcba9876543210 0xbf58476d1ce4e5b9
    let b2L := mkDetLimbs 2 0xfedcba9876543210 0xbf58476d1ce4e5b9
    let a64L := mkDetLimbs 64 0x123456789abcdef0 0x9e3779b97f4a7c15
    let b64L := mkDetLimbs 64 0xfedcba9876543210 0xbf58476d1ce4e5b9
    let b19L := mkDetLimbs 19 0xfedcba9876543210 0xbf58476d1ce4e5b9
    let max64L := List.replicate 64 (0xffffffffffffffff : UInt64)
    let one64L := (1 : UInt64) :: List.replicate 63 (0 : UInt64)
    let a4 := encodeU64LimbsBA a4L
    let b4 := encodeU64LimbsBA b4L
    let b2 := encodeU64LimbsBA b2L
    let checkCase (op : UInt64) (a b : ByteArray) (work : Nat := 192) : Bool :=
      let bs1 := mkFiInput1 op 0 a
      if hFit : bs1.size + b.size + work < USize.size then
        let rSafe := runFastInterp V bs1 b work trivial hFit
        let rPack := runFastInterpPacked V pp bs1 b work trivial hFit
        rPack == rSafe
      else false
    let checkAddNat (aL bL : List UInt64) : Bool :=
      let a := encodeU64LimbsBA aL
      let b := encodeU64LimbsBA bL
      let work := 64 + 8 * (aL.length + bL.length + 4)
      let bs1 := mkFiInput1 1 0 a
      let sum := limbsToNat aL + limbsToNat bL
      if hFit : bs1.size + b.size + work < USize.size then
        let rSafe := runFastInterp V bs1 b work trivial hFit
        let rPack := runFastInterpPacked V pp bs1 b work trivial hFit
        let nOut := rPack.1.toNat
        rPack == rSafe &&
          readOutLimbs bs1.size b.size nOut rPack.2 == natToU64Limbs nOut sum
      else false
    let hasLimbAddU4 := pp.stdKernels.any fun e =>
      match e.desc with
      | .limbAdd d => P.fnNames[e.fnIdx.toNat]? == some "bn_add" &&
          d.sAlen? == some d.sLim && d.sBlen?.isNone && d.exitOff == d.headerOff + 18
      | _ => false
    P.fns.size == 81 && checkPacked V.P pp && pp.limbs.size == 5 && hasLimbAddU4 &&
      checkCase 0 a4 b4 && checkCase 1 a4 b4 && checkCase 2 a4 b2 &&
      checkAddNat a64L b64L && checkAddNat max64L one64L && checkAddNat a64L b19L

#assert_std3 LeanQbe.T.FastInterp.limbAddSrc1ModeOkU64_to_align
#assert_std3 LeanQbe.T.FastInterp.limbAddSrc1ModeOkU64_to_src1
#assert_std3 LeanQbe.T.FastInterp.checkLimbAddAt_sound

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``bn_pack64_sound,
  ``LeanQbe.T.FastInterp.limbAdd_concrete_equiv,
  ``LeanQbe.T.FastInterp.execLimbAddHi_refines_frame
]

end LeanQbeTest.T.FastInterp.Pack64.BigNum
