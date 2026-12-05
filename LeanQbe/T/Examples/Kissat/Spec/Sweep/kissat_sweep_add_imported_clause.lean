/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.Base

/-!
# Specification of `kissat_sweep_add_imported_clause`
(`Spec.Sweep.kissat_sweep_add_imported_clause`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Sweep

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-- Small-footprint `ArrSet` (`3` header arrays + `array (t := i32) lits_ptr xs`) specification of
`kissat_sweep_add_imported_clause(h, lits, sz)`: lazily maps cone variable indices to Kitten
indices (`k_imp`, `k_ext`, `glue_used[35]`) and adds the clause via `kitten_add_clause`. -/
@[expose] def sweepAddImportedSpec : Spec [i64, i64, i32] [.bool] :=
  fun (hp, lits_ptr, sz, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals)
      (nv_cone : Nat) (xs : List (BitVec 32)) (R : Mem 64 → Prop),
      let L := kittenLayoutOfCap h.scratch_cap.toNat
      let ks := kittenStateOfScratch L vs.scratch_buf
      SweepKittenHdr h hp ∧ ArrLensOk h sweepAddImportedArrs vs ∧
      nv_cone ≤ L.maxV ∧ nv_cone ≤ h.cur_vars.toNat ∧
      (∀ i < nv_cone, (vs.work_stk1[i]?.getD 0#32).toNat < h.cur_vars.toNat) ∧
      (vs.glue_used[swpGuImported]?.getD 0#32).toNat ≤ L.maxV ∧
      ks.nv = L.mv32 ∧
      (∀ i < nv_cone,
        let ki := vs.scratch_buf[1280 + i]?.getD 0xFFFFFFFF#32
        ki = 0xFFFFFFFF#32 ∨
          (ki.toNat < (vs.glue_used[swpGuImported]?.getD 0#32).toNat ∧
           vs.scratch_buf[1280 + L.maxV + ki.toNat]? = vs.work_stk1[i]?)) ∧
      (∀ ki < (vs.glue_used[swpGuImported]?.getD 0#32).toNat,
        (vs.scratch_buf[1280 + L.maxV + ki]?.getD 0#32).toNat < h.cur_vars.toNat) ∧
      KittenInv L (ConeModelSet F_cur (sweepKExt L vs.scratch_buf) L.maxV) ks ∧
      KittenTrailSynced ks ∧ ks.lvl = 0#32 ∧
      KittenHwmClean L (vs.glue_used[swpGuHwm]?.getD 0#32) ks ∧
      sz.toNat ≤ xs.length ∧ xs.length < 2 ^ 61 ∧ sz.toNat < 2 ^ 28 ∧
      (∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * nv_cone) ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause ((xs.take sz.toNat).map fun l =>
        2 * (vs.work_stk1[l.toNat / 2]?.getD 0#32).toNat + l.toNat % 2)) ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepAddImportedArrs vs ⋆ array (t := i32) lits_ptr xs ⋆ R) m ∧
      ∀ (ok : Bool) (gu' scr' xs' : List (BitVec 32)) (m' : Mem 64),
        let vs' := (vs.set .glue_used gu').set .scratch_buf scr'
        let ks' := kittenStateOfScratch L scr'
        gu'.length = 64 → scr'.length = h.scratch_cap.toNat → xs'.length = xs.length →
        (∀ i < 64, i ≠ 5 → i ≠ swpGuHwm → i ≠ swpGuImported →
          gu'[i]? = vs.glue_used[i]?) →
        (vs'.glue_used[swpGuImported]?.getD 0#32).toNat ≤ L.maxV →
        ks'.nv = L.mv32 →
        (∀ i < nv_cone,
          let ki := scr'[1280 + i]?.getD 0xFFFFFFFF#32
          ki = 0xFFFFFFFF#32 ∨
            (ki.toNat < (gu'[swpGuImported]?.getD 0#32).toNat ∧
             scr'[1280 + L.maxV + ki.toNat]? = vs.work_stk1[i]?)) →
        (∀ ki < (gu'[swpGuImported]?.getD 0#32).toNat,
          (scr'[1280 + L.maxV + ki]?.getD 0#32).toNat < h.cur_vars.toNat) →
        KittenInv L (ConeModelSet F_cur (sweepKExt L scr') L.maxV) ks' ∧
        KittenTrailSynced ks' ∧ ks'.lvl = 0#32 ∧
        KittenHwmClean L (gu'[swpGuHwm]?.getD 0#32) ks' →
        (Eq (h.At hp) ⋆ ArrSet h sweepAddImportedArrs vs' ⋆ array (t := i32) lits_ptr xs' ⋆ R) m' →
        Q (ok, ()) m'

theorem sweepAddImportedSpec_xfree : Spec.XFree sweepAddImportedSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Sweep
