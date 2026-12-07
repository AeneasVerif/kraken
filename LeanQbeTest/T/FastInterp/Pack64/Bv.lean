/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Pack64
import LeanQbe.T.FastInterp.Pack64VM
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.SlotAllocLemmas
import LeanQbe.T.Examples.FastInterp.BvFiLemmas
import LeanQbe.T.Examples.FastInterp.KitLemmas
import LeanQbe.T.Examples.Bitblast.Ref.BVProg
meta import LeanQbe.T.FastInterp.Pack64
meta import LeanQbe.T.FastInterp.Pack64VM
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.FastInterp.SlotAlloc
meta import LeanQbe.T.FastInterp.SlotAllocLemmas
meta import LeanQbe.T.Examples.FastInterp.BvFiLemmas
meta import LeanQbe.T.Examples.FastInterp.BvFi
meta import LeanQbe.T.Examples.FastInterp.Kit
meta import LeanQbe.T.Examples.FastInterp.KitLemmas
meta import LeanQbe.T.Examples.Bitblast.Ref.BVProg
meta import LeanQbe.T.Examples.Bitblast.Proofs.FullNvKbMod
meta import LeanQbe.T.Examples.Bitblast.FidelityPlanBridge
meta import LeanQbe.T.Examples.Kissat.Proofs.Full
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# FastInterp Pack64 Bitblast Test (`Pack64.Bv`)

Sharded from `FastInterpPack64Test` (Section 1b): live `#guard` `checkPacked` + differential parity
on `519`-fn `bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)` (`BCONST false -> 20`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.Pack64.Bv

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb
open LeanQbe.T.Examples.Bitblast.FidelityPlanBridge
open LeanQbe.T.Examples.Kissat.Proofs.Full

private def toBA (xs : List UInt8) : ByteArray :=
  ByteArray.mk xs.toArray

private def trivUnsatProgBytes : List UInt8 :=
  BVProg.wordsToBytesLE [0x31505642, 1, 0, 1, 0, 0, 0, 0, 25, 1, 0, 0, 0]

private theorem bvFi_spec6At :
    Spec6At (bvFiEnvOf (kbPlanLinkedMod kissatUnsatPkg) (kbPlanLinkedEnv kissatUnsatPkg))
      (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)) bv_solve_fi
      (fun _ _ _ => True) BvFiBase0Post := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ hfit => ?_⟩
  exact bv_solve_fi_base0_wp_pkg kissatUnsatPkg rfl rfl bs1 bs2 n hfit

#guard
  match hc : FastInterp.compile (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)) with
  | .error _ => false
  | .ok _ =>
    let V0 := Verified6.ofSpec (kbPlanFiMod_moduleOk kissatUnsatPkg rfl rfl) rfl
      (bvFiModOf_entry_mem (kbPlanLinkedMod kissatUnsatPkg)) bvFi_spec6At hc
    let V := V0.slotAlloc.fuse
    let pp := V.pack64
    let bs1 := bvFiInput1 16 (toBA trivUnsatProgBytes)
    if hFit : bs1.size + ByteArray.empty.size + 4096 < USize.size then
      checkPacked V.P pp &&
      runFastInterpPackedRc V pp bs1 ByteArray.empty 4096 trivial hFit ==
        runFastInterpRc V bs1 ByteArray.empty 4096 trivial hFit &&
      runFastInterpPackedRc V pp bs1 ByteArray.empty 4096 trivial hFit == 20
    else false


#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [``bvFi_spec6At]

end LeanQbeTest.T.FastInterp.Pack64.Bv
