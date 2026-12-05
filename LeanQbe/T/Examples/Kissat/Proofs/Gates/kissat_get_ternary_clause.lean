/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_get_ternary_clause
public import LeanQbe.T.Examples.Kissat.Proofs.Gates.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_get_ternary_clause`
(`Proofs.Gates.kissat_get_ternary_clause`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Gates
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates

public theorem kissat_get_ternary_clause_wp (Γ : Env) :
    ∀ a m Q X, getTernaryClauseSpec a m Q X →
      Func.wp Γ kissat_get_ternary_clause_body a m Q X := by
  intro (hp, v_lit, cr, out_off, ()) m0 Q X
    ⟨h, ar, vals, scr, nv, R, hvals, hcl, hout, hout32, hm0, hQ⟩
  have ⟨hcr2_lt, hsz_eq⟩ := gateClauseOk_sz_lt hcl
  have hcr2_nat : (cr.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = cr.toNat + 2 := by
    have := cr.isLt; omega
  let sz : BitVec 32 := ar[cr.toNat + 2]'hcr2_lt
  have hsz_nat : sz.toNat = (ar[cr.toNat + 2]?.getD 0#32).toNat := hsz_eq
  unfold Func.wp kissat_get_ternary_clause_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ false scr m0 (scrFrame_refl scr _ _) hm0
    · ftactic => {
        refine wp_loop_group (ts := [i32, i32, i32, i32, i32])
          (fun rem (cnt, a, b, c, i, ()) mi =>
            mi = m0 ∧ i.toNat ≤ sz.toNat ∧ rem = sz.toNat - i.toNat)
          ?_ ?_
        · rintro L rem ⟨cnt, a, b, c, i, ⟨⟩⟩ mi hL ⟨rfl, hi_le, rfl⟩
          sym =>
            fsteps_nogrp
            · ftactic => {
                have hi_lt : i.toNat < sz.toNat := by
                  have hc' : i.toNat <
                      ar[(cr.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat := by
                    assumption
                  simpa only [sz, hcr2_nat] using hc'
                have ⟨hcri_lt, hli_lt⟩ := gateClauseOk_lit_lt hcl (i := i) (by omega)
                have hi1 : (i + 1#32).toNat = i.toNat + 1 := by grind
                have hcri_norm :
                    ((cr.toNat + 3) % 2 ^ 64 + i.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                      cr.toNat + 3 + i.toNat := by grind
                sym =>
                  fsteps_nogrp
                  · ftactic => exact hQ false scr mi (scrFrame_refl scr _ _) hm0
                  · ftactic => {
                      refine wp_join_state_pure (ts := [i32, i32, i32, i32])
                        (α := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32)
                        (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2, ())) (fun _ => True) ?_ ?_
                      · rintro _ ⟨cnt', a', b', c'⟩ _
                        rw [Blocks.get_here]; dsimp only
                        sym =>
                          fsteps
                          ftactic => {
                            exact hL (sz.toNat - (i + 1#32).toNat)
                              (cnt', a', b', c', i + 1#32, ()) mi (by omega)
                              ⟨rfl, by omega, rfl⟩ }
                      · intro J hJ
                        sym =>
                          fsteps_nogrp
                          · ftactic => {
                              refine wp_join_state_pure (ts := [i32, i32, i32])
                                (α := BitVec 32 × BitVec 32 × BitVec 32)
                                (fun p => (p.1, p.2.1, p.2.2, ())) (fun _ => True) ?_ ?_
                              · rintro _ ⟨a', b', c'⟩ _
                                rw [Blocks.get_here]; dsimp only
                                sym =>
                                  fsteps
                                  ftactic => exact hJ (cnt + 1#32, a', b', c') trivial
                              · intro J42 hJ42
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => exact hJ42 (_, b, c) trivial
                                  · ftactic => {
                                      refine wp_join_state_pure (ts := [i32, i32])
                                        (α := BitVec 32 × BitVec 32)
                                        (fun p => (p.1, p.2, ())) (fun _ => True) ?_ ?_
                                      · rintro _ ⟨b', c'⟩ _
                                        rw [Blocks.get_here]; dsimp only
                                        simp only [wp_jump]
                                        exact hJ42 (a, b', c') trivial
                                      · intro J43 hJ43
                                        sym =>
                                          fsteps
                                          · ftactic => exact hJ43 (_, c) trivial
                                          · ftactic => exact hJ43 (b, _) trivial
                                          · ftactic =>
                                              exact hQ false scr mi
                                                (scrFrame_refl scr _ _) hm0 } }
                          · ftactic => exact hJ (cnt, a, b, c) trivial } }
            · ftactic => exact hQ false scr mi (scrFrame_refl scr _ _) hm0
            · ftactic => {
                refine wp_join_state_pure (ts := [i32, i32])
                  (α := BitVec 32 × BitVec 32)
                  (fun p => (p.1, p.2, ())) (fun _ => True) ?_ ?_
                · rintro _ ⟨a', b'⟩ _
                  rw [Blocks.get_here]; dsimp only
                  refine wp_join_state_pure (ts := [i32, i32])
                    (α := BitVec 32 × BitVec 32)
                    (fun p => (p.1, p.2, ())) (fun _ => True) ?_ ?_
                  · rintro _ ⟨a'', c''⟩ _
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact hQ false scr mi (scrFrame_refl scr _ _) hm0
                      · ftactic => {
                          have ho1_eq : (out_off + 1#32).toNat = out_off.toNat + 1 := by grind
                          refine hQ true _ _ ?_ (by simp only [sep_assoc]; assumption)
                          subst_vars
                          exact scrFrame_set_trans
                            (scrFrame_set (by omega) (by omega))
                            (by omega) (by omega) }
                  · intro J52 hJ52
                    sym =>
                      fsteps
                      · ftactic => exact hJ52 (c, a') trivial
                      · ftactic => exact hJ52 (a', c) trivial
                · intro J51 hJ51
                  sym =>
                    fsteps
                    · ftactic => exact hJ51 (b, a) trivial
                    · ftactic => exact hJ51 (a, b) trivial }
        · intro L hL
          simp only [wp_jump]
          exact hL sz.toNat (0#32, 0xFFFFFFFF#32, 0xFFFFFFFF#32, 0xFFFFFFFF#32, 0#32, ()) m0
            ⟨rfl, Nat.zero_le _, by simp⟩ }

end LeanQbe.T.Examples.Kissat.Proofs.Gates
