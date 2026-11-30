/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.Base

/-!
# Spec for `bv_coi_mark` (`Spec.Tseitin.bv_coi_mark`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.Tseitin

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.Tseitin
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Src

public section

/-- Canonical spec for `bv_coi_mark(h, root)`. -/
@[expose] def bvCoiMarkSpec : Spec [i64, i32] [] :=
  fun ⟨h, root, ⟨⟩⟩ m Q _X =>
    ∃ (hdr : BVHdrState) (g : Aig) (aigUsed : List (BitVec 64))
      (marks0 : List UInt8) (R : Mem 64 → Prop),
      g.Wf ∧
      hdr.num_atoms.toNat = g.A ∧
      hdr.aig_len.toNat = g.A + 1 + g.nodes.size ∧
      hdr.aig_len.toNat < bvDimacsBound ∧
      AigWordsMatch g aigUsed ∧
      aigUsed.length = hdr.aig_len.toNat ∧
      marks0.length = hdr.aig_len.toNat ∧
      hdr.marks_ptr ≠ 0#64 ∧
      hdr.marks_ptr.toNat + marks0.length < 2 ^ 64 ∧
      (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigUsed ⋆
        bytes hdr.marks_ptr marks0 ⋆ R) m ∧
      ∀ (marks1 : List UInt8) (m' : Mem 64),
        marks1.length = hdr.aig_len.toNat →
        marksToBool marks1 = Ref.Tseitin.coiMark g (UInt32.ofBitVec root) →
        (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigUsed ⋆
          bytes hdr.marks_ptr marks1 ⋆ R) m' →
        Q ⟨⟩ m'

theorem bvCoiMarkSpec_xfree : bvCoiMarkSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.Tseitin
