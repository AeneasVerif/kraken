/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Driver.Base
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.AtSpecs

/-!
# Spec for `bv_eval_node` (`Spec.Driver.bv_eval_node`)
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

/-- Canonical spec for `bv_eval_node(h, node_idx)` (extends `bvEvalSubSpec` with `BCONST` NV). -/
@[expose] def bvEvalNodeSpec : Spec [i64, i32] [.bool] :=
  fun ⟨h, nodeIdx, ⟨⟩⟩ m Q _X =>
    ∃ (cfg : BVWorkspaceCfg) (progPtr : BitVec 64) (progBytes : List UInt8)
      (vars : BinTree VarEntry) (cwords : BinTree Nat) (nodes : BinTree ProgNode)
      (prog : BVLogicalExpr) (hdr : BVHdrState) (g : Aig)
      (atomBases sliceOffs : List (BitVec 32)) (aigWords : List (BitVec 64))
      (htSlots litsPool : List (BitVec 32)) (R : Mem 64 → Prop),
      h = cfg.work_base ∧
      nodeIdx.toNat < cfg.n_nodes ∧
      hdr.oom = 0#32 ∧
      BlastEvalInv cfg progPtr progBytes vars cwords nodes prog hdr g
        atomBases sliceOffs aigWords htSlots litsPool nodeIdx.toNat ∧
      (bytes progPtr progBytes ⋆
        bvBlastMem cfg hdr atomBases sliceOffs aigWords htSlots litsPool ⋆ R) m ∧
      ∀ (ret : Bool) (hdr' : BVHdrState) (g' : Aig) (sliceOffs' : List (BitVec 32))
        (aigWords' : List (BitVec 64)) (htSlots' litsPool' : List (BitVec 32)) (m' : Mem 64),
        BVWorkspaceOk cfg hdr' atomBases sliceOffs' aigWords' htSlots' litsPool' →
        AigInv hdr' g' aigWords' htSlots' →
        g ≤ g' →
        hdr'.prog_ptr = progPtr →
        hdr'.n_cwords = hdr.n_cwords →
        hdr'.root_node = hdr.root_node →
        (ret = true →
          hdr'.oom = 0#32 ∧
          BlastEvalInv cfg progPtr progBytes vars cwords nodes prog hdr' g'
            atomBases sliceOffs' aigWords' htSlots' litsPool' (nodeIdx.toNat + 1)) →
        (u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat) = opBConst →
          ret = true ∧ g' = g ∧
          sliceOffs' = sliceOffs.set nodeIdx.toNat
            (BitVec.ofNat 32 (u32At progBytes
              (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat + 2) % 2))) →
        (bytes progPtr progBytes ⋆
          bvBlastMem cfg hdr' atomBases sliceOffs' aigWords' htSlots' litsPool' ⋆ R) m' →
        Q (ret, ⟨⟩) m'

theorem bvEvalNodeSpec_xfree : bvEvalNodeSpec.XFree :=
  fun _ _ _ _ _ h => h

theorem bvEvalNodeSpec_le_genTrue : bvEvalNodeSpec.Le (bvEvalNodeSpecGen true) := by
  rintro ⟨h, nodeIdx, ⟨⟩⟩ m Q X
    ⟨cfg, progPtr, progBytes, vars, cwords, nodes, prog, hdr, g, ab, so, aw, ht, lp, R,
      hh, hni, hoom, hinv, hm, hQ⟩
  subst hh
  exact ⟨cfg, progPtr, progBytes, vars, cwords, nodes, prog, hdr, g, ab, so, aw, ht, lp, R,
    rfl, hni, hoom, hinv, hm, hQ⟩

theorem bvEvalNodeSpecGenTrue_le_spec : (bvEvalNodeSpecGen true).Le bvEvalNodeSpec := by
  rintro ⟨h, nodeIdx, ⟨⟩⟩ m Q X
    ⟨cfg, progPtr, progBytes, vars, cwords, nodes, prog, hdr, g, ab, so, aw, ht, lp, R,
      hh, hni, hoom, hinv, hm, hQ⟩
  have hh' : h = cfg.work_base := hh
  subst hh'
  exact ⟨cfg, progPtr, progBytes, vars, cwords, nodes, prog, hdr, g, ab, so, aw, ht, lp, R,
    rfl, hni, hoom, hinv, hm, hQ⟩

end

end LeanQbe.T.Examples.Bitblast.Spec.Driver
