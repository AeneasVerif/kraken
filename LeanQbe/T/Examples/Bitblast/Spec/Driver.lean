/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Lib.DriverTemplates
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Module for `Driver` (`Spec.Driver`)

Defines all `7` per-function `Driver` contracts together with `specs` matching
`Src.Driver.fns` 1-to-1 (`0` theorems, `0` cross-Spec imports, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Spec.Driver

open Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec

/-- Canonical spec for `bv_eval_ops_core(h, node_idx)`. -/
abbrev bvEvalOpsCoreSpec : Spec [i64, i32] [.bool] :=
  bvEvalSubSpec

/-- Canonical spec for `bv_eval_ops_shift_mul(h, node_idx)`. -/
abbrev bvEvalOpsShiftMulSpec : Spec [i64, i32] [.bool] :=
  bvEvalSubSpec

/-- Canonical spec for `bv_eval_ops_div_cpop(h, node_idx)`. -/
abbrev bvEvalOpsDivCpopSpec : Spec [i64, i32] [.bool] :=
  bvEvalSubSpec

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

/-- Canonical spec for `bv_eval_program(h)`. -/
@[expose] def bvEvalProgramSpec : Spec [i64] [.bool] :=
  fun ⟨h, ⟨⟩⟩ m Q _X =>
    ∃ (cfg : BVWorkspaceCfg) (progPtr : BitVec 64) (progBytes : List UInt8)
      (vars : BinTree VarEntry) (cwords : BinTree Nat) (nodes : BinTree ProgNode)
      (prog : BVLogicalExpr) (hdr : BVHdrState) (g : Aig)
      (atomBases sliceOffs : List (BitVec 32)) (aigWords : List (BitVec 64))
      (htSlots litsPool : List (BitVec 32)) (R : Mem 64 → Prop),
      h = cfg.work_base ∧
      hdr.oom = 0#32 ∧
      BlastEvalInv cfg progPtr progBytes vars cwords nodes prog hdr g
        atomBases sliceOffs aigWords htSlots litsPool 0 ∧
      (bytes progPtr progBytes ⋆
        bvBlastMem cfg hdr atomBases sliceOffs aigWords htSlots litsPool ⋆ R) m ∧
      ∀ (ret : Bool) (hdr' : BVHdrState) (g' : Aig) (sliceOffs' : List (BitVec 32))
        (aigWords' : List (BitVec 64)) (htSlots' litsPool' : List (BitVec 32)) (m' : Mem 64),
        BVWorkspaceOk cfg hdr' atomBases sliceOffs' aigWords' htSlots' litsPool' →
        AigInv hdr' g' aigWords' htSlots' →
        g ≤ g' →
        hdr'.root_node = hdr.root_node →
        (ret = true →
          hdr'.oom = 0#32 ∧
          BlastEvalInv cfg progPtr progBytes vars cwords nodes prog hdr' g'
            atomBases sliceOffs' aigWords' htSlots' litsPool' cfg.n_nodes) →
        ((∀ i < cfg.n_nodes,
            u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * i) = opBConst) →
          ret = true ∧ g' = g ∧
          ∀ i < cfg.n_nodes,
            (sliceOffs'.getD i 0#32).toNat =
              u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * i + 2) % 2) →
        (bytes progPtr progBytes ⋆
          bvBlastMem cfg hdr' atomBases sliceOffs' aigWords' htSlots' litsPool' ⋆ R) m' →
        Q (ret, ⟨⟩) m'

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

/-- Canonical top-level spec for `bv_solve_bytes(prog_ptr, prog_len, work_ptr, work_cap, fuel)`. -/
@[expose] def bvSolveBytesSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨progPtr, progLen, workPtr, workCap, fuel, ⟨⟩⟩ m Q _X =>
    ∃ (progBytes : List UInt8) (R : Mem 64 → Prop),
      progLen.toNat = progBytes.length ∧
      (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R) m' →
        (r = 20#64 → ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog → prog.Unsat) →
        (bvSolveTrivialUnsatCond progPtr progBytes workPtr workCap fuel → r = 20#64) →
        Q (r, ⟨⟩) m'

/-- Canonical `7`-row `SpecEntry` table matching `Src.Driver.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"bv_eval_ops_core", [i64, i32], [.bool], bvEvalOpsCoreSpec, true⟩
  , ⟨"bv_eval_ops_shift_mul", [i64, i32], [.bool], bvEvalOpsShiftMulSpec, true⟩
  , ⟨"bv_eval_ops_div_cpop", [i64, i32], [.bool], bvEvalOpsDivCpopSpec, true⟩
  , ⟨"bv_eval_node", [i64, i32], [.bool], bvEvalNodeSpec, true⟩
  , ⟨"bv_eval_program", [i64], [.bool], bvEvalProgramSpec, true⟩
  , ⟨"bv_init_workspace", [i64, i64, i64, i64], [.bool], bvInitWorkspaceSpec, true⟩
  , ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64], bvSolveBytesSpec, true⟩ ]

end LeanQbe.T.Examples.Bitblast.Spec.Driver

end
