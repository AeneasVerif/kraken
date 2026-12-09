/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Pack64
import LeanQbe.T.FastInterp.Pack64VM
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.SlotAllocLemmas
import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
import LeanQbe.T.Examples.FastInterp.KitLemmas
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

#guard
  match hc : FastInterp.compile bignumFiOptMod with
  | .error _ => false
  | .ok P =>
    let Psa := FastInterp.slotAlloc P
    let PsaF := FastInterp.fuse Psa
    let V := ((bignumFiOpt_verified6 hc).slotAllocWith Psa rfl).fuseWith PsaF rfl
    let pp := V.pack64
    let a4 := encodeU64LimbsBA (mkDetLimbs 4 0x123456789abcdef0 0x9e3779b97f4a7c15)
    let b4 := encodeU64LimbsBA (mkDetLimbs 4 0xfedcba9876543210 0xbf58476d1ce4e5b9)
    let b2 := encodeU64LimbsBA (mkDetLimbs 2 0xfedcba9876543210 0xbf58476d1ce4e5b9)
    let checkCase (op : UInt64) (a b : ByteArray) : Bool :=
      let bs1 := mkFiInput1 op 0 a
      if hFit : bs1.size + b.size + 192 < USize.size then
        let rSafe := runFastInterp V bs1 b 192 trivial hFit
        let rPack := runFastInterpPacked V pp bs1 b 192 trivial hFit
        rPack == rSafe
      else false
    P.fns.size == 81 && checkPacked V.P pp &&
      checkCase 0 a4 b4 && checkCase 1 a4 b4 && checkCase 2 a4 b2


#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [``bn_pack64_sound]

end LeanQbeTest.T.FastInterp.Pack64.BigNum
