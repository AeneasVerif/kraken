/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.Base

/-!
# Spec for `bv_blast_clz` (`Spec.OpsShiftMul.bv_blast_clz`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec

public section

/-- Canonical spec for `bv_blast_clz(h, a_off, w)`. -/
@[expose] def bvBlastClzSpec : Spec [i64, i32, i32] [i32] :=
  fun ⟨h, aOff, w, ⟨⟩⟩ m Q _X =>
    ∃ (hdr : BVHdrState) (g : Aig) (aigWords : List (BitVec 64))
      (htSlots litsPool : List (BitVec 32)) (R : Mem 64 → Prop),
      AigInv hdr g aigWords htSlots ∧
      litsPool.length = hdr.lits_cap.toNat ∧
      (hdr.oom = 0#32 → sliceOkBool hdr aOff w = true →
        SliceLitsWf g litsPool aOff.toNat w.toNat) ∧
      (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
        array (t := i32) hdr.ht_ptr htSlots ⋆
        array (t := i32) hdr.lits_ptr litsPool ⋆ R) m ∧
      ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Aig)
        (aigWords' : List (BitVec 64)) (htSlots' litsPool' : List (BitVec 32)) (m' : Mem 64),
        hdr.OpsFrame hdr' →
        g ≤ g' →
        AigInv hdr' g' aigWords' htSlots' →
        litsPool'.length = litsPool.length →
        hdr.lits_len.toNat ≤ hdr'.lits_len.toNat →
        (hdr.lits_len.toNat ≤ hdr.lits_cap.toNat →
        hdr'.lits_len.toNat ≤ hdr'.lits_cap.toNat) →
        (∀ p < hdr.lits_len.toNat, litsPool'.getD p 0#32 = litsPool.getD p 0#32) →
        (hdr.oom ≠ 0#32 ∨ sliceOkBool hdr aOff w = false → hdr'.oom ≠ 0#32) →
        (hdr'.oom ≠ 0#32 → ret = 0xFFFFFFFF#32) →
        (hdr'.oom = 0#32 →
          hdr.oom = 0#32 ∧ sliceOkBool hdr aOff w = true ∧
          ret = hdr.lits_len ∧
          hdr'.lits_len = hdr.lits_len + w ∧
          SliceLitsWf g' litsPool' ret.toNat w.toNat ∧
          ∀ (ρ : Nat → Bool) (va : BitVec w.toNat),
            SliceDenotes g ρ (litsSlice litsPool aOff.toNat w.toNat) va →
            SliceDenotes g' ρ (litsSlice litsPool' ret.toNat w.toNat) va.clz) →
        (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
          array (t := i32) hdr'.ht_ptr htSlots' ⋆
          array (t := i32) hdr'.lits_ptr litsPool' ⋆ R) m' →
        Q (ret, ⟨⟩) m'

theorem bvBlastClzSpec_xfree : bvBlastClzSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul
