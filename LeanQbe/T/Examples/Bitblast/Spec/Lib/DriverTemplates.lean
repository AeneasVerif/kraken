/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Internal.Sat.CNF.Sat
public import LeanQbe.T.Examples.Bitblast.Spec.Core
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.Bvp1
public import LeanQbe.T.Examples.Bitblast.Ref.Tseitin
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Shared Evaluator, Tseitin & Driver Spec Templates (`Spec.Lib.DriverTemplates`)

Defines `NodeDenotes`, `BlastEvalInvGen`, `BlastEvalInv`, `bvInitFitsCond`,
`bvSolveTrivialUnsatCond`, `marksToBool`, `bvEvalSubSpecGen`, `bvEvalSubAtSpec`,
`bvEvalSubSpec`, `kissatSolveBytesUnsatSpec`, `bvEvalOps{Core,ShiftMul,DivCpop}AtSpec`,
`bvEvalNodeSpecGen` / `bvEvalNodeAtSpec`, `bvEvalProgramSpecGen` / `bvEvalProgramAtSpec`, and
`bvDimacsWriteAtSpec` (`0` theorems, `0` cross-Spec imports, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Spec

open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg

@[expose] def NodeDenotes (bs : List UInt8) (nodes : BinTree ProgNode) (g : Aig)
    (sliceOffs litsPool : List (BitVec 32)) (litsLen : Nat) (i : Nat) : Prop :=
  match nodes.get? i with
  | some (.bv w e) =>
    let off := (sliceOffs.getD i 0#32).toNat
    off + w ≤ litsLen ∧
    (∀ j < w, ((litsPool.getD (off + j) 0#32) >>> 1).toNat < g.A + 1 + g.nodes.size) ∧
    (∀ assign : BVExpr.Assignment,
      SliceDenotes g (atomAssign bs assign) (litsSlice litsPool off w) (e.eval assign))
  | some (.bool e) =>
    let lit := sliceOffs.getD i 0#32
    (lit >>> 1).toNat < g.A + 1 + g.nodes.size ∧
    (∀ assign : BVExpr.Assignment,
      g.evalLit (atomAssign bs assign) (UInt32.ofBitVec lit) = e.eval assign)
  | none => False

/-- Combined invariant for bitblasting nodes `0 ..< k` inside `bvBlastMemAt`,
parameterized by `pin` (`true` for pinned `BVWorkspaceOk`, `false` for `BVWorkspaceOkGen`). -/
structure BlastEvalInvGen (pin : Bool) (cfg : BVWorkspaceCfg) (progPtr : BitVec 64)
    (progBytes : List UInt8) (vars : BinTree VarEntry) (cwords : BinTree Nat)
    (nodes : BinTree ProgNode) (prog : BVLogicalExpr) (hdr : BVHdrState) (g : Aig)
    (atomBases sliceOffs : List (BitVec 32)) (aigWords : List (BitVec 64))
    (htSlots litsPool : List (BitVec 32)) (k : Nat) : Prop where
  ws_ok : BVWorkspaceOkGen pin cfg hdr atomBases sliceOffs aigWords htSlots litsPool
  parsed : ParsedBVP1 progBytes vars cwords nodes prog
  prog_ptr_eq : hdr.prog_ptr = progPtr
  prog_fit : progPtr.toNat + progBytes.length < 2 ^ 64
  nv_eq : cfg.n_vars = u32At progBytes 2
  nn_eq : cfg.n_nodes = u32At progBytes 3
  nc_eq : hdr.n_cwords.toNat = u32At progBytes 4
  root_eq : hdr.root_node.toNat = u32At progBytes 5
  lits_le_cap : hdr.lits_len.toNat ≤ cfg.lits_cap
  aig_inv : AigInv hdr g aigWords htSlots
  atoms_eq : g.A = countAtoms progBytes cfg.n_vars - 1
  atom_bases_eq : ∀ v < cfg.n_vars, (atomBases.getD v 0#32).toNat = countAtoms progBytes v
  k_le : k ≤ cfg.n_nodes
  prefix_ok : hdr.oom = 0#32 →
    ∀ i < k, NodeDenotes progBytes nodes g sliceOffs litsPool hdr.lits_len.toNat i

/-- Combined invariant for bitblasting nodes `0 ..< k` inside `bvBlastMem`. -/
abbrev BlastEvalInv := BlastEvalInvGen true

/-- Exact workspace sufficiency condition guaranteeing `bv_init_workspace` returns `true`. -/
@[expose] def bvInitFitsCond (progBytes : List UInt8) (avail : Nat) : Prop :=
  let nv := u32At progBytes 2
  let nn := u32At progBytes 3
  let fixed := 128 + align8 (4 * nv) + align8 (4 * nn)
  fixed + 64 ≤ avail ∧
  countAtoms progBytes nv - 1 < min ((avail - fixed) / 32) (bvDimacsBound - 1)

/-- Concrete trivial-UNSAT condition guaranteeing `bv_solve_bytes` returns `20#64` (used for NV). -/
@[expose] def bvSolveTrivialUnsatCond (progPtr : BitVec 64) (progBytes : List UInt8)
    (workPtr workCap fuel : BitVec 64) : Prop :=
  let pad := (8 - (workPtr.toNat % 8)) % 8
  fuel ≠ 0#64 ∧
  progPtr ≠ 0#64 ∧
  workPtr ≠ 0#64 ∧
  progPtr.toNat + progBytes.length < 2 ^ 64 ∧
  workPtr.toNat + workCap.toNat < 2 ^ 64 ∧
  pad + 128 ≤ workCap.toNat ∧
  ValidBVP1 progBytes ∧
  bvInitFitsCond progBytes (workCap.toNat - pad) ∧
  (∀ i < u32At progBytes 3,
    u32At progBytes (nodesOff (u32At progBytes 2) (u32At progBytes 4) + 5 * i) = opBConst) ∧
  u32At progBytes (nodesOff (u32At progBytes 2) (u32At progBytes 4) +
    5 * u32At progBytes 5 + 2) % 2 = 0

end LeanQbe.T.Examples.Bitblast.Spec

namespace LeanQbe.T.Examples.Bitblast.Spec.Driver

open Std Std.Internal.Sat Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec

/-- Header-move-polymorphic spec template for `bv_eval_ops_{core,shift_mul,div_cpop}` (`pin = true`
pins `h = cfg.work_base`, `pin = false` accepts arbitrary moved header `h`). -/
@[expose] def bvEvalSubSpecGen (pin : Bool) : Spec [i64, i32] [.bool] :=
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
        (bytes progPtr progBytes ⋆
          bvBlastMemAt h cfg hdr' atomBases sliceOffs' aigWords' htSlots' litsPool' ⋆ R) m' →
        Q (ret, ⟨⟩) m'

/-- Header-move-polymorphic spec for `bv_eval_ops_{core,shift_mul,div_cpop}` (`pin = false`). -/
abbrev bvEvalSubAtSpec : Spec [i64, i32] [.bool] :=
  bvEvalSubSpecGen false

/-- Shared canonical spec for `bv_eval_ops_core`/`shift_mul`/`div_cpop`. -/
@[expose] def bvEvalSubSpec : Spec [i64, i32] [.bool] :=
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
        (bytes progPtr progBytes ⋆
          bvBlastMem cfg hdr' atomBases sliceOffs' aigWords' htSlots' litsPool' ⋆ R) m' →
        Q (ret, ⟨⟩) m'

/-- Canonical extern UNSAT spec for `kissat_solve_bytes(cnf_ptr, cnf_len, work_ptr, work_cap,
fuel)`. -/
@[expose] def kissatSolveBytesUnsatSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨cnfPtr, cnfLen, workPtr, workCap, _fuel, ⟨⟩⟩ m Q _X =>
    ∃ (cnfBytes : List UInt8) (R : Mem 64 → Prop),
      cnfLen.toNat = cnfBytes.length ∧
      cnfPtr.toNat + cnfBytes.length < 2 ^ 64 ∧
      workPtr.toNat + workCap.toNat < 2 ^ 64 ∧
      (bytes cnfPtr cnfBytes ⋆ region workPtr workCap.toNat ⋆ R) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (bytes cnfPtr cnfBytes ⋆ region workPtr workCap.toNat ⋆ R) m' →
        (r = 20#64 → ∃ cnf : CNF Nat, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) →
        Q (r, ⟨⟩) m'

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

end LeanQbe.T.Examples.Bitblast.Spec.Driver

namespace LeanQbe.T.Examples.Bitblast.Spec.Tseitin

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.Tseitin
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Src

/-- Convert raw C0 byte marks (`0` vs non-zero) to `Array Bool` for `Ref.Tseitin`. -/
@[expose] def marksToBool (marks : List UInt8) : Array Bool :=
  (marks.map (· != 0)).toArray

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

end LeanQbe.T.Examples.Bitblast.Spec.Tseitin

end
