/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Driver.Base

/-!
# Spec for `bv_init_workspace` (`Spec.Driver.bv_init_workspace`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.Driver

open Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec

public section

/-- Canonical spec for `bv_init_workspace(h, work_base, avail, prog_ptr)`. -/
@[expose] def bvInitWorkspaceSpec : Spec [i64, i64, i64, i64] [.bool] :=
  fun ⟨h, workBase, avail, progPtr, ⟨⟩⟩ m Q _X =>
    ∃ (progBytes : List UInt8) (vars : BinTree VarEntry) (cwords : BinTree Nat)
      (nodes : BinTree ProgNode) (prog : BVLogicalExpr) (R : Mem 64 → Prop),
      h = workBase ∧
      ParsedBVP1 progBytes vars cwords nodes prog ∧
      progPtr.toNat + progBytes.length < 2 ^ 64 ∧
      workBase.toNat + avail.toNat < 2 ^ 64 ∧
      (bytes progPtr progBytes ⋆ region workBase avail.toNat ⋆ R) m ∧
      (bvInitFitsCond progBytes avail.toNat →
        ∀ (cfg : BVWorkspaceCfg) (hdr : BVHdrState)
          (atomBases sliceOffs : List (BitVec 32)) (aigWords : List (BitVec 64))
          (htSlots litsPool : List (BitVec 32)) (m' : Mem 64),
          cfg.work_base = workBase →
          cfg.avail = avail.toNat →
          hdr.oom = 0#32 →
          BlastEvalInv cfg progPtr progBytes vars cwords nodes prog hdr
            ⟨countAtoms progBytes cfg.n_vars - 1, #[]⟩
            atomBases sliceOffs aigWords htSlots litsPool 0 →
          (bytes progPtr progBytes ⋆
            bvBlastMem cfg hdr atomBases sliceOffs aigWords htSlots litsPool ⋆ R) m' →
          Q (true, ⟨⟩) m') ∧
      (¬ bvInitFitsCond progBytes avail.toNat →
        (∀ (cfg : BVWorkspaceCfg) (hdr : BVHdrState)
          (atomBases sliceOffs : List (BitVec 32)) (aigWords : List (BitVec 64))
          (htSlots litsPool : List (BitVec 32)) (m' : Mem 64),
          cfg.work_base = workBase →
          cfg.avail = avail.toNat →
          hdr.oom = 0#32 →
          BlastEvalInv cfg progPtr progBytes vars cwords nodes prog hdr
            ⟨countAtoms progBytes cfg.n_vars - 1, #[]⟩
            atomBases sliceOffs aigWords htSlots litsPool 0 →
          (bytes progPtr progBytes ⋆
            bvBlastMem cfg hdr atomBases sliceOffs aigWords htSlots litsPool ⋆ R) m' →
          Q (true, ⟨⟩) m') ∧
        Q (false, ⟨⟩) m)

theorem bvInitWorkspaceSpec_xfree : bvInitWorkspaceSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.Driver
