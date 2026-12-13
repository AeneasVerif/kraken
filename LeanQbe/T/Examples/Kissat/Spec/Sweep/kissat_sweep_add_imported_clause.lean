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

open Std.Internal.Sat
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
      let n_imp := (vs.glue_used[swpGuImported]?.getD 0#32).toNat
      SweepKittenHdr h hp ∧ ArrLensOk h sweepAddImportedArrs vs ∧
      nv_cone ≤ L.maxV ∧ nv_cone ≤ h.cur_vars.toNat ∧
      (∀ i < nv_cone, (vs.work_stk1[i]?.getD 0#32).toNat < h.cur_vars.toNat) ∧
      (∀ i < nv_cone, ∀ j < nv_cone, i ≠ j → vs.work_stk1[i]? ≠ vs.work_stk1[j]?) ∧
      n_imp = (List.range nv_cone).countP
        (fun i => vs.scratch_buf[1280 + i]?.getD 0xFFFFFFFF#32 != 0xFFFFFFFF#32) ∧
      (∀ ki < n_imp, ∃ i < nv_cone,
        vs.scratch_buf[1280 + i]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 ki) ∧
      nv_cone ≤ ks.nv.toNat ∧
      (∀ i < nv_cone,
        let ki := vs.scratch_buf[1280 + i]?.getD 0xFFFFFFFF#32
        ki = 0xFFFFFFFF#32 ∨
          (ki.toNat < n_imp ∧
           vs.scratch_buf[1280 + L.maxV + ki.toNat]? = vs.work_stk1[i]?)) ∧
      (∀ ki < n_imp,
        (vs.scratch_buf[1280 + L.maxV + ki]?.getD 0#32).toNat < h.cur_vars.toNat) ∧
      (∀ a < n_imp, ∀ b < n_imp, a ≠ b →
        vs.scratch_buf[1280 + L.maxV + a]? ≠ vs.scratch_buf[1280 + L.maxV + b]?) ∧
      KittenInv L (ConeModelSet F_cur (sweepKExt L vs.scratch_buf) n_imp) ks ∧
      KittenTrailSynced ks ∧ ks.lvl = 0#32 ∧ ks.nassump = 0#32 ∧
      KittenLitsBounded n_imp ks ∧ (∀ l ∈ kittenTrailLits ks, l < 2 * n_imp) ∧
      KittenHwmClean L (vs.glue_used[swpGuHwm]?.getD 0#32) ks ∧
      (vs.glue_used[swpGuHwm]? = some 0xFFFFFFFF#32 ∨
        n_imp ≤ (vs.glue_used[swpGuHwm]?.getD 0#32).toNat) ∧
      sz.toNat ≤ xs.length ∧ xs.length < 2 ^ 61 ∧ sz.toNat < 2 ^ 28 ∧
      (∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * nv_cone) ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause ((xs.take sz.toNat).map fun l =>
        2 * (vs.work_stk1[l.toNat / 2]?.getD 0#32).toNat + l.toNat % 2)) ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepAddImportedArrs vs ⋆ array (t := i32) lits_ptr xs ⋆ R) m ∧
      ∀ (ok : Bool) (gu' scr' xs' : List (BitVec 32)) (m' : Mem 64),
        let vs' := (vs.set .glue_used gu').set .scratch_buf scr'
        let ks' := kittenStateOfScratch L scr'
        let n_imp' := (gu'[swpGuImported]?.getD 0#32).toNat
        gu'.length = 64 → scr'.length = h.scratch_cap.toNat → xs'.length = xs.length →
        (∀ i < 64, i ≠ 5 → i ≠ swpGuHwm → i ≠ swpGuImported →
          gu'[i]? = vs.glue_used[i]?) →
        n_imp' = (List.range nv_cone).countP
          (fun i => scr'[1280 + i]?.getD 0xFFFFFFFF#32 != 0xFFFFFFFF#32) →
        (∀ ki < n_imp', ∃ i < nv_cone,
          scr'[1280 + i]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 ki) →
        ks'.nv = ks.nv →
        (∀ i < nv_cone,
          let ki := scr'[1280 + i]?.getD 0xFFFFFFFF#32
          ki = 0xFFFFFFFF#32 ∨
            (ki.toNat < n_imp' ∧
             scr'[1280 + L.maxV + ki.toNat]? = vs.work_stk1[i]?)) →
        (∀ ki < n_imp',
          (scr'[1280 + L.maxV + ki]?.getD 0#32).toNat < h.cur_vars.toNat) →
        (∀ a < n_imp', ∀ b < n_imp', a ≠ b →
          scr'[1280 + L.maxV + a]? ≠ scr'[1280 + L.maxV + b]?) →
        KittenInv L (ConeModelSet F_cur (sweepKExt L scr') n_imp') ks' ∧
        KittenTrailSynced ks' ∧ ks'.lvl = 0#32 ∧ ks'.nassump = 0#32 ∧
        KittenLitsBounded n_imp' ks' ∧ (∀ l ∈ kittenTrailLits ks', l < 2 * n_imp') ∧
        KittenHwmClean L (gu'[swpGuHwm]?.getD 0#32) ks' ∧
        (gu'[swpGuHwm]? = some 0xFFFFFFFF#32 ∨
          n_imp' ≤ (gu'[swpGuHwm]?.getD 0#32).toNat) →
        (Eq (h.At hp) ⋆ ArrSet h sweepAddImportedArrs vs' ⋆ array (t := i32) lits_ptr xs' ⋆ R) m' →
        Q (ok, ()) m'

theorem sweepAddImportedSpec_xfree : Spec.XFree sweepAddImportedSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Sweep
