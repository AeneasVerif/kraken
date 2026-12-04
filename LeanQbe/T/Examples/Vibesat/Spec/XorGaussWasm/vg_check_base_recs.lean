/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.Base

/-!
# Specification of `vg_check_base_recs` (`Vibesat.Spec.XorGaussWasm.vg_check_base_recs`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Search

/-- Validates base XOR rows `0 ..< nBase` against solver `(h.cur_vars, vs.values)` and populates
`row_ok[0 ..< nBase)` inside Wasm linear memory `wmem`. -/
@[expose] def vgCheckBaseRecsSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (hp, memBase, baseOff, nBase, rowOkAddr, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (wmem : List UInt8) (memCap rowOkOff : Nat) (R : Mem 64 → Prop),
      XgHdrInv F0 F_cur hp h ext vs ∧
      wmem.length = memCap ∧ memCap < 2 ^ 32 ∧
      rowOkAddr = memBase + BitVec.ofNat 64 rowOkOff ∧
      baseOff.toNat + 32 * nBase.toNat ≤ rowOkOff ∧
      rowOkOff + nBase.toNat ≤ memCap ∧
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m ∧
      ∀ (ok : Bool) wmem' m', wmem'.length = wmem.length →
        (∀ i < rowOkOff, wmem'[i]? = wmem[i]?) →
        (∀ i, rowOkOff + nBase.toNat ≤ i → i < memCap → wmem'[i]? = wmem[i]?) →
        (ok = true →
          BaseRecsChecked wmem' baseOff.toNat rowOkOff
            nBase.toNat F_cur h.cur_vars.toNat vs.values) →
        (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ R) m' →
        Q (ok, ()) m'

theorem vgCheckBaseRecsSpec_xfree : Spec.XFree vgCheckBaseRecsSpec := by xfree

end LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
