/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_count_literal_degree
public import LeanQbe.T.Examples.Kissat.Proofs.Factor.Basic
public import LeanQbe.T.Examples.Kissat.Src.Factor
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Soundness Proof for `kissat_factor_count_literal_degree`
(`Proofs.Factor.kissat_factor_count_literal_degree`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Factor
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Src.Factor

/-- FrameCalc WP soundness proof for `kissat_factor_count_literal_degree`. -/
public theorem kissat_factor_count_literal_degree_wp (Γ : Env) :
    ∀ a m Q X, factorCountLitDegSpec a m Q X →
      Func.wp Γ kissat_factor_count_literal_degree_body a m Q X := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨h, vs, R, hmx, hcv, hlit, hlen, hm, hQ⟩
  unfold dimacsBound at hmx
  have hwv : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have hm' : (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆ R) m := by
    simpa only [factorCountDegArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] using hm
  clear hm
  unfold Func.wp kissat_factor_count_literal_degree_body
  sym =>
    fsteps
    ftactic =>
      have h1 : 2 * lit.toNat + 1 < vs.watch_vec.length := by omega
      have hsz : BitVec.ofNat 32 (watchSize vs.watch_vec lit.toNat) =
          vs.watch_vec[2 * lit.toNat + 1]'h1 := by
        unfold watchSize
        rw [List.getElem?_eq_getElem h1, Option.getD_some, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact (congrArg (fun v => Q (v, ()) m) hsz).mp hQ

end LeanQbe.T.Examples.Kissat.Proofs.Factor
