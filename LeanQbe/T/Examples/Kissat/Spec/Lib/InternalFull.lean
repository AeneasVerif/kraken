/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Full-Array Init Workspace Contract (`Spec.Lib.InternalFull`)

Companion full-array `FullMem`-free contract `Spec.Internal.kissatInitWorkspaceFullSpec`
(housed under `Spec.Lib` to keep `Spec/Internal/kissat_init_workspace.lean` single-contract).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Internal

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

/-- Full-array `FullMem`-free contract for `kissat_init_workspace(cnf_ptr, cend, work_base, avail,
fuel)`, retaining all `41` typed arrays (`initStateArrsMem`) alongside `InitStateHdrOk`. -/
@[expose] def kissatInitWorkspaceFullSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (cnf_ptr, cend, work_base, avail, fuel, ()) m Q _ =>
    ∃ (cnfBytes : List UInt8) (R : Mem 64 → Prop),
      cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length ∧
      cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
      work_base.toNat + avail.toNat < 2 ^ 64 ∧
      (bytes cnf_ptr cnfBytes ⋆ region work_base avail.toNat ⋆ R) m ∧
      (∀ m', (bytes cnf_ptr cnfBytes ⋆ region work_base avail.toNat ⋆ R) m' →
        (avail.toNat < 3456 ∨
          ∀ mv nc rest, parseHeader cnfBytes = some (mv, nc, rest) →
            avail.toNat - 2304 < fullFixedBytes mv + nc * 40 + 136) →
        Q (0#64, ()) m') ∧
      (∀ (h : FullHdr) (ext : List (BitVec 64))
          (a : InitDynArrs h.max_vars.toNat h.arena_cap.toNat h.wcap.toNat
            h.delayed_cap.toNat h.red_cap.toNat h.extend_cap.toNat h.scratch_cap.toNat)
          (j : Nat) (rest : List UInt8) (m' : Mem 64),
        let hp := work_base + 2304#64
        3456 ≤ avail.toNat →
        ext.length = 288 →
        InitStateHdrOk h hp (avail.toNat - 2304) cnf_ptr cnfBytes j rest fuel →
        (bytes cnf_ptr cnfBytes ⋆ array64 work_base ext ⋆ Eq (h.At hp) ⋆
          initStateArrsMem h (avail.toNat - 2304) a ⋆ R) m' →
        Q (hp, ()) m')

end LeanQbe.T.Examples.Kissat.Spec.Internal
