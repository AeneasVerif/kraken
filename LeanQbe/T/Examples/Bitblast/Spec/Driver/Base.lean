/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Hdr
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.Bvp1
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Shared Evaluator & Driver Invariants (`Spec.Driver.Base`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec

open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg

public section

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

/-- Weakening from pinned `BlastEvalInv` to header-move-polymorphic `BlastEvalInvGen false`. -/
theorem BlastEvalInvGen.toUnpinned {cfg : BVWorkspaceCfg} {progPtr : BitVec 64}
    {progBytes : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {hdr : BVHdrState} {g : Aig}
    {atomBases sliceOffs : List (BitVec 32)} {aigWords : List (BitVec 64)}
    {htSlots litsPool : List (BitVec 32)} {k : Nat}
    (hinv : BlastEvalInv cfg progPtr progBytes vars cwords nodes prog hdr g
      atomBases sliceOffs aigWords htSlots litsPool k) :
    BlastEvalInvGen false cfg progPtr progBytes vars cwords nodes prog hdr g
      atomBases sliceOffs aigWords htSlots litsPool k :=
  { hinv with ws_ok := hinv.ws_ok.toUnpinned }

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

end

end LeanQbe.T.Examples.Bitblast.Spec
