/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.ArtSolver.Base

/-!
# Spec for `bv_eval_miter_with_retry` (`Spec.ArtSolver.bv_eval_miter_with_retry`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.ArtSolver

open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec

public section

/-- Canonical spec for `bv_eval_miter_with_retry(prog_ptr, work_base, max_bb_avail)`. -/
@[expose] def bvEvalMiterWithRetrySpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨progPtr, workBase, maxBbAvail, ⟨⟩⟩ m Q _X =>
    ∃ (progBytes : List UInt8) (vars : BinTree VarEntry) (cwords : BinTree Nat)
      (nodes : BinTree ProgNode) (prog : BVLogicalExpr) (R : Mem 64 → Prop),
      ParsedBVP1 progBytes vars cwords nodes prog ∧
      progPtr.toNat + progBytes.length < 2 ^ 64 ∧
      workBase.toNat + maxBbAvail.toNat < 2 ^ 64 ∧
      (bytes progPtr progBytes ⋆ region workBase maxBbAvail.toNat ⋆ R) m ∧
      ∀ (usedBb : BitVec 64) (m' : Mem 64),
        (usedBb = 0#64 →
          (bytes progPtr progBytes ⋆ region workBase maxBbAvail.toNat ⋆ R) m' →
          Q (0#64, ⟨⟩) m') ∧
        (usedBb ≠ 0#64 →
          128 ≤ usedBb.toNat →
          usedBb.toNat ≤ maxBbAvail.toNat →
          ∀ (cfg : BVWorkspaceCfg) (hdr' : BVHdrState) (g' : Aig)
            (atomBases sliceOffs : List (BitVec 32)) (aigWords : List (BitVec 64))
            (htSlots litsPool : List (BitVec 32)),
            cfg.work_base = workBase →
            cfg.avail = usedBb.toNat →
            hdr'.oom = 0#32 →
            BlastEvalInv cfg progPtr progBytes vars cwords nodes prog hdr' g'
              atomBases sliceOffs aigWords htSlots litsPool cfg.n_nodes →
            (bytes progPtr progBytes ⋆
              bvBlastMem cfg hdr' atomBases sliceOffs aigWords htSlots litsPool ⋆
              region (workBase + usedBb) (maxBbAvail.toNat - usedBb.toNat) ⋆ R) m' →
            Q (usedBb, ⟨⟩) m')

theorem bvEvalMiterWithRetrySpec_xfree : bvEvalMiterWithRetrySpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.ArtSolver
