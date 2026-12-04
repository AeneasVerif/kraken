/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Driver.Base
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.Base
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.DriverTemplates

/-!
# Header-Move-Polymorphic `AtSpec` Templates (`Spec.Lib.AtSpecs`)

Collects `bvEvalOps{Core,ShiftMul,DivCpop}AtSpec`, `bvEvalNodeSpecGen` / `bvEvalNodeAtSpec`,
`bvEvalProgramSpecGen` / `bvEvalProgramAtSpec`, and `bvDimacsWriteAtSpec` in `Spec.Lib` so each
per-function `Spec/` file holds only its canonical contract.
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

/-- Header-move-polymorphic spec for `bv_eval_ops_core(h, node_idx)`. -/
abbrev bvEvalOpsCoreAtSpec : Spec [i64, i32] [.bool] :=
  bvEvalSubAtSpec

/-- Header-move-polymorphic spec for `bv_eval_ops_shift_mul(h, node_idx)`. -/
abbrev bvEvalOpsShiftMulAtSpec : Spec [i64, i32] [.bool] :=
  bvEvalSubAtSpec

/-- Header-move-polymorphic spec for `bv_eval_ops_div_cpop(h, node_idx)`. -/
abbrev bvEvalOpsDivCpopAtSpec : Spec [i64, i32] [.bool] :=
  bvEvalSubAtSpec

/-- Header-move-polymorphic spec template for `bv_eval_node(h, node_idx)`. -/
@[expose] def bvEvalNodeSpecGen (pin : Bool) : Spec [i64, i32] [.bool] :=
  fun ⟨h, nodeIdx, ⟨⟩⟩ m Q _X =>
    ∃ (cfg : BVWorkspaceCfg) (progPtr : BitVec 64) (progBytes : List UInt8)
      (vars : BinTree VarEntry) (cwords : BinTree Nat) (nodes : BinTree ProgNode)
      (prog : BVLogicalExpr) (hdr : BVHdrState) (g : Aig)
      (atomBases sliceOffs : List (BitVec 32)) (aigWords : List (BitVec 64))
      (htSlots litsPool : List (BitVec 32)) (R : Mem 64 → Prop),
      (if pin then h = cfg.work_base else True) ∧
      nodeIdx.toNat < cfg.n_nodes ∧
      hdr.oom = 0#32 ∧
      BlastEvalInvGen pin cfg progPtr progBytes vars cwords nodes prog hdr g
        atomBases sliceOffs aigWords htSlots litsPool nodeIdx.toNat ∧
      (bytes progPtr progBytes ⋆
        bvBlastMemAt h cfg hdr atomBases sliceOffs aigWords htSlots litsPool ⋆ R) m ∧
      ∀ (ret : Bool) (hdr' : BVHdrState) (g' : Aig) (sliceOffs' : List (BitVec 32))
        (aigWords' : List (BitVec 64)) (htSlots' litsPool' : List (BitVec 32)) (m' : Mem 64),
        BVWorkspaceOkGen pin cfg hdr' atomBases sliceOffs' aigWords' htSlots' litsPool' →
        AigInv hdr' g' aigWords' htSlots' →
        g ≤ g' →
        hdr'.prog_ptr = progPtr →
        hdr'.n_cwords = hdr.n_cwords →
        hdr'.root_node = hdr.root_node →
        (ret = true →
          hdr'.oom = 0#32 ∧
          BlastEvalInvGen pin cfg progPtr progBytes vars cwords nodes prog hdr' g'
            atomBases sliceOffs' aigWords' htSlots' litsPool' (nodeIdx.toNat + 1)) →
        (u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat) = opBConst →
          ret = true ∧ g' = g ∧
          sliceOffs' = sliceOffs.set nodeIdx.toNat
            (BitVec.ofNat 32 (u32At progBytes
              (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat + 2) % 2))) →
        (bytes progPtr progBytes ⋆
          bvBlastMemAt h cfg hdr' atomBases sliceOffs' aigWords' htSlots' litsPool' ⋆ R) m' →
        Q (ret, ⟨⟩) m'

/-- Header-move-polymorphic spec for `bv_eval_node(h, node_idx)` (`pin = false`). -/
abbrev bvEvalNodeAtSpec : Spec [i64, i32] [.bool] :=
  bvEvalNodeSpecGen false

theorem bvEvalNodeAtSpec_xfree : bvEvalNodeAtSpec.XFree :=
  fun _ _ _ _ _ h => h

/-- Header-move-polymorphic spec template for `bv_eval_program(h)`. -/
@[expose] def bvEvalProgramSpecGen (pin : Bool) : Spec [i64] [.bool] :=
  fun ⟨h, ⟨⟩⟩ m Q _X =>
    ∃ (cfg : BVWorkspaceCfg) (progPtr : BitVec 64) (progBytes : List UInt8)
      (vars : BinTree VarEntry) (cwords : BinTree Nat) (nodes : BinTree ProgNode)
      (prog : BVLogicalExpr) (hdr : BVHdrState) (g : Aig)
      (atomBases sliceOffs : List (BitVec 32)) (aigWords : List (BitVec 64))
      (htSlots litsPool : List (BitVec 32)) (R : Mem 64 → Prop),
      (if pin then h = cfg.work_base else True) ∧
      hdr.oom = 0#32 ∧
      BlastEvalInvGen pin cfg progPtr progBytes vars cwords nodes prog hdr g
        atomBases sliceOffs aigWords htSlots litsPool 0 ∧
      (bytes progPtr progBytes ⋆
        bvBlastMemAt h cfg hdr atomBases sliceOffs aigWords htSlots litsPool ⋆ R) m ∧
      ∀ (ret : Bool) (hdr' : BVHdrState) (g' : Aig) (sliceOffs' : List (BitVec 32))
        (aigWords' : List (BitVec 64)) (htSlots' litsPool' : List (BitVec 32)) (m' : Mem 64),
        BVWorkspaceOkGen pin cfg hdr' atomBases sliceOffs' aigWords' htSlots' litsPool' →
        AigInv hdr' g' aigWords' htSlots' →
        g ≤ g' →
        hdr'.root_node = hdr.root_node →
        (ret = true →
          hdr'.oom = 0#32 ∧
          BlastEvalInvGen pin cfg progPtr progBytes vars cwords nodes prog hdr' g'
            atomBases sliceOffs' aigWords' htSlots' litsPool' cfg.n_nodes) →
        ((∀ i < cfg.n_nodes,
            u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * i) = opBConst) →
          ret = true ∧ g' = g ∧
          ∀ i < cfg.n_nodes,
            (sliceOffs'.getD i 0#32).toNat =
              u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * i + 2) % 2) →
        (bytes progPtr progBytes ⋆
          bvBlastMemAt h cfg hdr' atomBases sliceOffs' aigWords' htSlots' litsPool' ⋆ R) m' →
        Q (ret, ⟨⟩) m'

/-- Header-move-polymorphic spec for `bv_eval_program(h)` (`pin = false`). -/
abbrev bvEvalProgramAtSpec : Spec [i64] [.bool] :=
  bvEvalProgramSpecGen false

theorem bvEvalProgramAtSpec_xfree : bvEvalProgramAtSpec.XFree :=
  fun _ _ _ _ _ h => h

end LeanQbe.T.Examples.Bitblast.Spec.Driver

namespace LeanQbe.T.Examples.Bitblast.Spec.Tseitin

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.Tseitin
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Src

/-- Header-move-polymorphic spec for `bv_dimacs_write(h, root)` (requires `h = workBase` and
`hdr.work_base = workBase` only when `root = 0#32`, and supports arbitrary `dataBase`). -/
@[expose] def bvDimacsWriteAtSpec : Spec [i64, i32] [.bool] :=
  fun ⟨h, root, ⟨⟩⟩ m Q _X =>
    ∃ (dataBase aigPtr marksPtr : BitVec 64) (dataAvail : Nat) (hdr : BVHdrState)
      (g : Aig) (aigUsed : List (BitVec 64)) (marks : List UInt8) (R : Mem 64 → Prop),
      dataBase.toNat + dataAvail < 2 ^ 64 ∧
      (root = 0#32 →
        ∃ workBase : BitVec 64,
          dataBase = workBase + 128#64 ∧
          h = workBase ∧
          workBase.toNat + (dataAvail + 128) < 2 ^ 64 ∧
          hdr.work_base = workBase) ∧
      hdr.work_end = dataBase + BitVec.ofNat 64 dataAvail ∧
      hdr.aig_ptr = aigPtr ∧
      hdr.marks_ptr = marksPtr ∧
      dataBase.toNat ≤ aigPtr.toNat ∧
      marksPtr = aigPtr + BitVec.ofNat 64 (8 * aigUsed.length) ∧
      aigPtr.toNat + 8 * aigUsed.length + marks.length ≤ dataBase.toNat + dataAvail ∧
      g.Wf ∧
      hdr.num_atoms.toNat = g.A ∧
      hdr.aig_len.toNat = g.A + 1 + g.nodes.size ∧
      hdr.aig_len.toNat < bvDimacsBound ∧
      AigWordsMatch g aigUsed ∧
      aigUsed.length = hdr.aig_len.toNat ∧
      marks.length = hdr.aig_len.toNat ∧
      (root >>> 1).toNat < hdr.aig_len.toNat ∧
      marksPtr ≠ 0#64 ∧
      (bvCoiMemDataAt h dataBase aigPtr marksPtr dataAvail hdr aigUsed marks ⋆ R) m ∧
      let cnf := Ref.Tseitin.tseitin g (marksToBool marks) (UInt32.ofBitVec root)
      let dbs := encodeDimacs cnf
      ∀ (ret : Bool) (hdr' : BVHdrState) (m' : Mem 64),
        (ret = true →
          ValidDimacsCnf cnf ∧
          hdr'.dimacs_start.toNat + dbs.length = dataBase.toNat + dataAvail ∧
          hdr'.dimacs_len.toNat = dbs.length ∧
          dataBase.toNat ≤ hdr'.dimacs_start.toNat ∧
          (bvHdrMem h hdr' ⋆
            region dataBase (hdr'.dimacs_start.toNat - dataBase.toNat) ⋆
            bytes hdr'.dimacs_start dbs ⋆ R) m' →
          Q (true, ⟨⟩) m') ∧
        (ret = false →
          (bvHdrMem h hdr' ⋆ region dataBase dataAvail ⋆ R) m' →
          Q (false, ⟨⟩) m')

theorem bvDimacsWriteAtSpec_xfree : bvDimacsWriteAtSpec.XFree :=
  fun _ _ _ _ _ h => h

end LeanQbe.T.Examples.Bitblast.Spec.Tseitin
