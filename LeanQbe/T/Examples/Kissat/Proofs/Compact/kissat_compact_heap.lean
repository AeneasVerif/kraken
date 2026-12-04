/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_heap
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_heap_sift
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Deps
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof for `kissat_compact_heap` (`Proofs.Compact.kissat_compact_heap`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Src.Compact

private structure HLoop1St (hparr ps : List (BitVec 32)) (ncv : Nat) where
  i : BitVec 64
  hpL : List (BitVec 32)
  psL : List (BitVec 32)
  hi : i.toNat ≤ ncv
  hlen_hp : hpL.length = hparr.length
  hlen_ps : psL.length = ps.length
  hlo : ∀ k, k < i.toNat → (hpL[k]?.getD 0#32).toNat < ncv

private structure HSortSt (hparr ps : List (BitVec 32)) where
  hpL : List (BitVec 32)
  psL : List (BitVec 32)
  hlen_hp : hpL.length = hparr.length
  hlen_ps : psL.length = ps.length

private structure HHeapifySt (hparr ps : List (BitVec 32)) (ncv : Nat) where
  start : BitVec 64
  hpL : List (BitVec 32)
  psL : List (BitVec 32)
  hst : start.toNat ≤ ncv
  hlen_hp : hpL.length = hparr.length
  hlen_ps : psL.length = ps.length
  hlo : ∀ k, k < ncv → (hpL[k]?.getD 0#32).toNat < ncv

private theorem hinit_step_lo {hpL : List (BitVec 32)} {i : BitVec 64} {ncv : Nat}
    (hi_lt : i.toNat < ncv) (hi_hp : i.toNat < hpL.length) (hncv_bd : ncv < 2 ^ 32)
    (hlo : ∀ k, k < i.toNat → (hpL[k]?.getD 0#32).toNat < ncv) :
    ∀ k, k < i.toNat + 1 →
      ((hpL.set i.toNat (i.setWidth 32))[k]?.getD 0#32).toNat < ncv := by
  intro k hk
  by_cases hki : k = i.toNat
  · subst hki
    rw [List.getElem?_set_self hi_hp, Option.getD_some, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega)]
    exact hi_lt
  · rw [List.getElem?_set_ne (Ne.symm hki)]
    exact hlo k (by omega)

private theorem hsort_lo_of_sift {hpL hp' : List (BitVec 32)} {ncv : Nat}
    (hlo : ∀ k, k < ncv → (hpL[k]?.getD 0#32).toNat < ncv)
    (hhi : ∀ k, ncv ≤ k → hp'[k]? = hpL[k]?)
    (hsift_lo : ∀ k, k < ncv → ∃ j, j < ncv ∧ hp'[k]? = hpL[j]?) :
    ∀ k, k < ncv → (hp'[k]?.getD 0#32).toNat < ncv := by
  intro k hk
  by_cases hkm : k < ncv
  · obtain ⟨j, hj, hj_eq⟩ := hsift_lo k hkm
    rw [hj_eq]
    exact hlo j hj
  · rw [hhi k (Nat.le_of_not_lt hkm)]
    exact hlo k hk

private theorem hsep_lcomm (p q r : Mem 64 → Prop) : (p ⋆ (q ⋆ r)) = (q ⋆ (p ⋆ r)) := by
  rw [← Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm p q, Std.ExtHashMap.sep_assoc]

private theorem hmem_to_sift {h : FullHdr} {hp : BitVec 64}
    {sc : List (BitVec 64)} {hpL psL : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array64 h.score sc ⋆ array (t := i32) h.heap hpL ⋆
      array (t := i32) h.pos psL ⋆ R) m) :
    (array64 h.score sc ⋆ array (t := i32) h.heap hpL ⋆ array (t := i32) h.pos psL ⋆
      (Eq (h.At hp) ⋆ R)) m := by
  simp only [Std.ExtHashMap.sep_assoc] at hm ⊢
  rw [hsep_lcomm (Eq (h.At hp)) (array64 h.score sc)] at hm
  rw [hsep_lcomm (Eq (h.At hp)) (array (t := i32) h.heap hpL)] at hm
  rw [hsep_lcomm (Eq (h.At hp)) (array (t := i32) h.pos psL) R] at hm
  exact hm

private theorem hmem_from_sift {h : FullHdr} {hp : BitVec 64}
    {sc : List (BitVec 64)} {hpL psL : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 h.score sc ⋆ array (t := i32) h.heap hpL ⋆ array (t := i32) h.pos psL ⋆
      (Eq (h.At hp) ⋆ R)) m) :
    (Eq (h.At hp) ⋆ array64 h.score sc ⋆ array (t := i32) h.heap hpL ⋆
      array (t := i32) h.pos psL ⋆ R) m := by
  simp only [Std.ExtHashMap.sep_assoc] at hm ⊢
  rw [hsep_lcomm (array (t := i32) h.pos psL) (Eq (h.At hp)) R] at hm
  rw [hsep_lcomm (array (t := i32) h.heap hpL) (Eq (h.At hp))] at hm
  rw [hsep_lcomm (array64 h.score sc) (Eq (h.At hp))] at hm
  exact hm

/-- Canonical FrameCalc WP proof for `kissat_compact_heap`. -/
public theorem kissat_compact_heap_wp (Γ : Env)
    (hsift : Γ.Has "kissat_compact_heap_sift" compactSiftHSpec) :
    ∀ a m Q X, compactHeapSpec a m Q X →
      Func.wp Γ kissat_compact_heap_body a m Q X := by
  rintro ⟨hp, ncv, ⟨⟩⟩ m Q X ⟨h, sc, hparr, ps, R, hOk, hm, hQ⟩
  rcases hOk with ⟨hncv_bd, hsc_len, hhp_len, hps_len⟩
  have hncv_bd62 : ncv.toNat < 2 ^ 62 := by omega
  unfold Func.wp kissat_compact_heap_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state
        (fun st : HLoop1St hparr ps ncv.toNat => (st.i, ()))
        (fun st => ncv.toNat - st.i.toNat)
        (fun st m1 => (Eq (h.At hp) ⋆ array64 h.score sc ⋆ array (t := i32) h.heap st.hpL ⋆
          array (t := i32) h.pos st.psL ⋆ R) m1)
        ?_ ?_
      · intro J1 hJ1
        exact hJ1 ⟨0#64, hparr, ps, Nat.zero_le _, rfl, rfl,
          fun k hk => absurd hk (Nat.not_lt_zero k)⟩ m
          (by simp only [Std.ExtHashMap.sep_assoc] at hm ⊢; exact hm)
      · rintro J1 st1 m1 hm1 hstep1
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hi_hp : st1.i.toNat < st1.hpL.length := by
                rw [st1.hlen_hp]; exact Nat.lt_of_lt_of_le hc hhp_len
              have hi_ps : st1.i.toNat < st1.psL.length := by
                rw [st1.hlen_ps]; exact Nat.lt_of_lt_of_le hc hps_len
              have hi4_div : (st1.i * 4#64).toNat / 4 = st1.i.toNat :=
                bv64_mul4_div4 (by have := hc; omega)
              have hi4_mod : (st1.i * 4#64).toNat % 4 = 0 :=
                bv64_mul4_mod4 (by have := hc; omega)
              sym =>
                fsteps
                ftactic =>
                  rename_i m1a hp1 hhp1 hlen_hp1 hm1a m1b ps1 hps1 hlen_ps1 hm1b
                  have hi1 : (st1.i + 1#64).toNat = st1.i.toNat + 1 :=
                    bv64_add1_toNat (by have := hc; omega)
                  have hlo' : ∀ k, k < (st1.i + 1#64).toNat →
                      (hp1[k]?.getD 0#32).toNat < ncv.toNat := by
                    rw [hi1, hhp1, hi4_div]
                    exact hinit_step_lo hc hi_hp hncv_bd st1.hlo
                  have hdec : ncv.toNat - (st1.i + 1#64).toNat < ncv.toNat - st1.i.toNat := by
                    rw [hi1]; have := hc; omega
                  exact hstep1 ⟨st1.i + 1#64, hp1, ps1, by omega, by rw [hlen_hp1, st1.hlen_hp],
                    by rw [hlen_ps1, st1.hlen_ps], hlo'⟩ m1b hdec
                    (by simp only [Std.ExtHashMap.sep_assoc] at hm1b ⊢; exact hm1b)
          · ftactic =>
              rename_i m1' hm1'
              let h' := h.set_heap_len ncv
              have hm1'' : (Eq (h'.At hp) ⋆ array64 h'.score sc ⋆
                  array (t := i32) h'.heap st1.hpL ⋆
                  array (t := i32) h'.pos st1.psL ⋆ R) m1' := by
                change (Eq ((h.set_heap_len ncv).toBytes.At hp) ⋆
                  array64 h.score sc ⋆ array (t := i32) h.heap st1.hpL ⋆
                  array (t := i32) h.pos st1.psL ⋆ R) m1'
                simp only [Std.ExtHashMap.sep_assoc] at hm1' ⊢
                exact hm1'
              have hlo_all : ∀ k, k < ncv.toNat → (st1.hpL[k]?.getD 0#32).toNat < ncv.toNat :=
                fun k hk => st1.hlo k (by have := st1.hi; omega)
              refine wp_join_state
                (fun _ : HSortSt hparr ps => ())
                (fun st2 m2 => (Eq (h'.At hp) ⋆ array64 h'.score sc ⋆
                  array (t := i32) h'.heap st2.hpL ⋆ array (t := i32) h'.pos st2.psL ⋆ R) m2)
                ?_ ?_
              · rintro _ st2 m2 hm2
                rw [Blocks.get_here]
                sym =>
                  fstep
                  ftactic => exact hQ st2.hpL st2.psL m2 st2.hlen_hp st2.hlen_ps hm2
              · intro J2 hJ2
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine wp_while_state
                        (fun st3 : HHeapifySt hparr ps ncv.toNat => (st3.start, ()))
                        (fun st3 => st3.start.toNat)
                        (fun st3 m3 => (Eq (h'.At hp) ⋆ array64 h'.score sc ⋆
                          array (t := i32) h'.heap st3.hpL ⋆
                          array (t := i32) h'.pos st3.psL ⋆ R) m3)
                        ?_ ?_
                      · intro J3 hJ3
                        sym =>
                          fstep
                          ftactic =>
                            exact hJ3 ⟨ncv >>> 1#64, st1.hpL, st1.psL,
                              by rw [bv64_shr1_toNat]; exact Nat.div_le_self _ _,
                              st1.hlen_hp, st1.hlen_ps, hlo_all⟩ m1' hm1''
                      · rintro J3 st3 m3 hm3 hstep3
                        rw [Blocks.get_here]; dsimp only
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hst_pos : 0 < st3.start.toNat := hc
                              have hsm1 : (st3.start - 1#64).toNat = st3.start.toNat - 1 :=
                                bv64_sub1_toNat hst_pos
                              let Rs := (Eq (h'.At hp) ⋆ R)
                              let Ps : Post [] := fun _ m' =>
                                ∃ hp' ps' : List (BitVec 32),
                                  hp'.length = st3.hpL.length ∧
                                  ps'.length = st3.psL.length ∧
                                  (∀ k, ncv.toNat ≤ k → hp'[k]? = st3.hpL[k]?) ∧
                                  (∀ k, k < ncv.toNat → ∃ j, j < ncv.toNat ∧
                                    hp'[k]? = st3.hpL[j]?) ∧
                                  (array64 h'.score sc ⋆ array (t := i32) h'.heap hp' ⋆
                                    array (t := i32) h'.pos ps' ⋆ Rs) m'
                              have hlo_sc : ∀ k, k < ncv.toNat →
                                  (st3.hpL[k]?.getD 0#32).toNat < sc.length ∧
                                  (st3.hpL[k]?.getD 0#32).toNat < st3.psL.length := by
                                intro k hk
                                refine ⟨Nat.lt_of_lt_of_le (st3.hlo k hk) hsc_len, ?_⟩
                                rw [st3.hlen_ps]
                                exact Nat.lt_of_lt_of_le (st3.hlo k hk) hps_len
                              unfold wp
                              dsimp only [vals, Arg.val]
                              refine ⟨Ps, X, hsift _ m3 Ps X ?_,
                                fun _ m' hm' => ?_, fun _ _ _ _ hx => hx⟩
                              · refine ⟨sc, st3.hpL, st3.psL, Rs,
                                  by
                                    change (st3.start - 1#64).toNat < ncv.toNat
                                    rw [hsm1]; have := hst_pos; have := st3.hst; omega,
                                  by rw [st3.hlen_hp]; exact hhp_len,
                                  by rw [st3.hlen_ps]; exact hps_len,
                                  hncv_bd62, hlo_sc,
                                  hmem_to_sift (h := h') hm3, ?_⟩
                                intro hp' ps' m' hlen_hp' hlen_ps' hhi' hlo' hm'
                                exact ⟨hp', ps', hlen_hp', hlen_ps', hhi', hlo', hm'⟩
                              · rcases hm' with
                                  ⟨hp', ps', hlen_hp', hlen_ps', hhi', hlo', hm''⟩
                                have hlo_all' : ∀ k, k < ncv.toNat →
                                    (hp'[k]?.getD 0#32).toNat < ncv.toNat :=
                                  hsort_lo_of_sift st3.hlo hhi' hlo'
                                sym =>
                                  fstep
                                  ftactic =>
                                    refine hstep3 ⟨st3.start - 1#64, hp', ps',
                                      by have := hsm1; have := st3.hst; omega,
                                      by rw [hlen_hp', st3.hlen_hp],
                                      by rw [hlen_ps', st3.hlen_ps], hlo_all'⟩ m' ?_
                                      (hmem_from_sift (h := h') hm'')
                                    dsimp only; have := hsm1; have := hst_pos; omega
                          · ftactic =>
                              exact hJ2 ⟨st3.hpL, st3.psL, st3.hlen_hp, st3.hlen_ps⟩ m3 hm3
                  · ftactic =>
                      exact hJ2 ⟨st1.hpL, st1.psL, st1.hlen_hp, st1.hlen_ps⟩ m1' hm1''

end LeanQbe.T.Examples.Kissat.Proofs.Compact
