/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Driver.Base
public import LeanQbe.T.Examples.Bitblast.Ref.Tseitin

/-!
# Shared Driver Spec Templates & Extern Contracts (`Spec.Lib.DriverTemplates`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.Driver

open Std Std.Internal.Sat Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec

public section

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

theorem bvEvalSubAtSpec_xfree : bvEvalSubAtSpec.XFree :=
  fun _ _ _ _ _ h => h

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

theorem bvEvalSubSpec_xfree : bvEvalSubSpec.XFree :=
  fun _ _ _ _ _ h => h

theorem bvEvalSubSpec_le_genTrue : bvEvalSubSpec.Le (bvEvalSubSpecGen true) := by
  rintro ⟨h, nodeIdx, ⟨⟩⟩ m Q X
    ⟨cfg, progPtr, progBytes, vars, cwords, nodes, prog, hdr, g, ab, so, aw, ht, lp, R,
      hh, hni, hoom, hinv, hm, hQ⟩
  subst hh
  exact ⟨cfg, progPtr, progBytes, vars, cwords, nodes, prog, hdr, g, ab, so, aw, ht, lp, R,
    rfl, hni, hoom, hinv, hm, hQ⟩

theorem bvEvalSubSpecGenTrue_le_spec : (bvEvalSubSpecGen true).Le bvEvalSubSpec := by
  rintro ⟨h, nodeIdx, ⟨⟩⟩ m Q X
    ⟨cfg, progPtr, progBytes, vars, cwords, nodes, prog, hdr, g, ab, so, aw, ht, lp, R,
      hh, hni, hoom, hinv, hm, hQ⟩
  have hh' : h = cfg.work_base := hh
  subst hh'
  exact ⟨cfg, progPtr, progBytes, vars, cwords, nodes, prog, hdr, g, ab, so, aw, ht, lp, R,
    rfl, hni, hoom, hinv, hm, hQ⟩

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

theorem kissatSolveBytesUnsatSpec_xfree : kissatSolveBytesUnsatSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.Driver
