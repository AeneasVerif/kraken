/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kissat_init_state_impl` (`Spec.Internal.kissat_init_state_impl`)

Small-footprint contract for `kissat_init_state_impl(cnf_ptr, cnf_end, hdr_addr, avail, fuel)`
(`0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Internal

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint contract for `kissat_init_state_impl(cnf_ptr, cend, hdr_addr, avail, fuel)`. -/
@[expose] def kissatInitStateImplSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (cnf_ptr, cend, hdr_addr, avail, fuel, ()) m Q _ =>
    ∃ (cnfBytes : List UInt8) (R : Mem 64 → Prop),
      cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length ∧
      cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
      hdr_addr.toNat + avail.toNat < 2 ^ 64 ∧
      1152 ≤ avail.toNat ∧
      (bytes cnf_ptr cnfBytes ⋆ region hdr_addr avail.toNat ⋆ R) m ∧
      (∀ m', (bytes cnf_ptr cnfBytes ⋆ region hdr_addr avail.toNat ⋆ R) m' →
        (∀ mv nc rest, parseHeader cnfBytes = some (mv, nc, rest) →
          avail.toNat < fullFixedBytes mv + nc * 40 + 136) →
        Q (false, ()) m') ∧
      (∀ (hd : FullHdr)
          (a : InitDynArrs hd.max_vars.toNat hd.arena_cap.toNat hd.wcap.toNat
            hd.delayed_cap.toNat hd.red_cap.toNat hd.extend_cap.toNat hd.scratch_cap.toNat)
          (j : Nat) (rest : List UInt8) (m' : Mem 64),
        InitStateHdrOk hd hdr_addr avail.toNat cnf_ptr cnfBytes j rest fuel →
        (bytes cnf_ptr cnfBytes ⋆ Eq (hd.At hdr_addr) ⋆
          initStateArrsMem hd avail.toNat a ⋆ R) m' →
        Q (true, ()) m')

end LeanQbe.T.Examples.Kissat.Spec.Internal
