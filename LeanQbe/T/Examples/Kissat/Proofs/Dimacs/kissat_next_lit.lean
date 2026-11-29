/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_next_lit
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_skip_ws_comments
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_read_nat
public import LeanQbe.T.Examples.Kissat.Src.Dimacs
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep

/-!
# WP Soundness Proof for `kissat_next_lit` (`Proofs.Dimacs.kissat_next_lit`)
-/

set_option autoImplicit false
set_option framecalc.check false

public section

namespace LeanQbe.T.Examples.Kissat.Proofs.Dimacs

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Src.Dimacs

private theorem nextLitPure_pos_none {mv : Nat} {bs rest : List UInt8} {b : UInt8}
    (hsw : skipWsComments bs = b :: rest) (hnb : b ≠ 45)
    (hp : parseNat (b :: rest) = none) :
    nextLitPure mv bs = .err := by
  unfold nextLitPure
  rw [hsw]
  dsimp only
  simp only [beq_eq_false_iff_ne.mpr hnb, Bool.false_eq_true, ↓reduceIte, hp]

private theorem nextLitPure_pos_zero {mv : Nat} {bs rest rest' : List UInt8} {b : UInt8}
    (hsw : skipWsComments bs = b :: rest) (hnb : b ≠ 45)
    (hp : parseNat (b :: rest) = some (0, rest')) :
    nextLitPure mv bs = .endClause rest' := by
  unfold nextLitPure
  rw [hsw]
  dsimp only
  simp only [beq_eq_false_iff_ne.mpr hnb, Bool.false_eq_true, ↓reduceIte, hp]

private theorem nextLitPure_pos_succ {mv k : Nat} {bs rest rest' : List UInt8} {b : UInt8}
    (hsw : skipWsComments bs = b :: rest) (hnb : b ≠ 45)
    (hp : parseNat (b :: rest) = some (k + 1, rest')) :
    nextLitPure mv bs =
      if k + 1 ≤ mv then .lit (mkLit k true) rest' else .err := by
  unfold nextLitPure
  rw [hsw]
  dsimp only
  simp only [beq_eq_false_iff_ne.mpr hnb, Bool.false_eq_true, ↓reduceIte, hp,
    Nat.add_sub_cancel]

theorem kissat_next_lit_wp (Γ : Env)
    (hSwc : Γ.Has "kissat_skip_ws_comments" kissatSkipWsCommentsSpec)
    (hNat : Γ.Has "kissat_read_nat" kissatReadNatSpec) :
    ∀ xs m Q X, kissatNextLitSpec xs m Q X →
      Func.wp Γ kissat_next_lit_body xs m Q X := by
  rintro ⟨cend, d_ptr, ⟨⟩⟩ m Q X ⟨d, cnf_ptr, bs, i0, R, hcur, rfl, hbound, hi0, hm, hQ⟩
  sym =>
    fsteps_nogrp
    ftactic =>
      c0_hcall hSwc
      · refine ⟨cnf_ptr, bs, i0, Eq (d.At d_ptr) ⋆ R, hcur, rfl, hbound, hi0,
          by framecalc, fun j hij hjl hdrop => ?_⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hj_eq : j = bs.length :=
                cursor_eq_of_mod_le_nat hbound hjl (by assumption)
              have hnil : skipWsComments (bs.drop i0) = [] := by
                rw [← hdrop, hj_eq, List.drop_length]
              unfold nextLitPure at hQ
              rw [hnil] at hQ; dsimp only at hQ
              exact hQ d.cur d.val m (by framecalc)
          · ftactic =>
              have hj_lt : j < bs.length :=
                cursor_lt_of_not_mod_le_nat hbound hjl (by assumption)
              have hsw : skipWsComments (bs.drop i0) = bs[j] :: bs.drop (j + 1) := by
                rw [← hdrop, drop_eq_cons_of_lt hj_lt]
              have hb45 : bs[j] = 45 := by
                apply bv64_u8_eq.mp
                rw [← u8_toBitVec_zext64, ← ofInt_ofBytes_take1 bs j hj_lt]
                assumption
              unfold nextLitPure at hQ
              rw [hsw, hb45] at hQ
              simp only [beq_self_eq_true, ↓reduceIte] at hQ
              c0_hcall hNat
              · refine ⟨{ d with cur := cnf_ptr + BitVec.ofNat 64 (j + 1) },
                  cnf_ptr, bs, j + 1, R, rfl, rfl, hbound, hj_lt,
                  by framecalc, ?_⟩
                cases hpn : parseNat (bs.drop (j + 1)) with
                | none =>
                  rw [hpn] at hQ; dsimp only at hQ
                  dsimp only
                  sym =>
                    fsteps
                    ftactic =>
                      refine hQ (cnf_ptr + BitVec.ofNat 64 (j + 1)) d.val _ ?_
                      framecalc
                | some p =>
                  rcases p with ⟨v, rest'⟩
                  rw [hpn] at hQ; dsimp only at hQ
                  intro j' m1 hv hj' hj'l hdrop' hm1
                  dsimp only
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hv0 : ¬(1 ≤ v) := by
                          have hb : (BitVec.ofNat 64 v).toNat < 1 := by assumption
                          unfold dimacsBound at hv
                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hb
                          omega
                        have hc : (1 ≤ v && v ≤ d.mv.toNat) = false := by simp [hv0]
                        rw [hc] at hQ
                        refine hQ (cnf_ptr + BitVec.ofNat 64 j') (BitVec.ofNat 64 v) _ ?_
                        framecalc using hm1
                    · ftactic =>
                        have hgt : ¬(v ≤ d.mv.toNat) := by
                          have hb : d.mv.toNat < (BitVec.ofNat 64 v).toNat := by assumption
                          unfold dimacsBound at hv
                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hb
                          omega
                        have hc : (1 ≤ v && v ≤ d.mv.toNat) = false := by simp [hgt]
                        rw [hc] at hQ
                        refine hQ (cnf_ptr + BitVec.ofNat 64 j') (BitVec.ofNat 64 v) _ ?_
                        framecalc using hm1
                    · ftactic =>
                        have hv1 : 1 ≤ v := by
                          have hb : ¬(BitVec.ofNat 64 v).toNat < 1 := by assumption
                          unfold dimacsBound at hv
                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hb
                          omega
                        have hle : v ≤ d.mv.toNat := by
                          have hb : ¬d.mv.toNat < (BitVec.ofNat 64 v).toNat := by assumption
                          unfold dimacsBound at hv
                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hb
                          omega
                        have hc : (1 ≤ v && v ≤ d.mv.toNat) = true := by simp [hv1, hle]
                        rw [hc] at hQ
                        have hl1 : mkLit (v - 1) false < 2 * d.mv.toNat := by simp [mkLit]; omega
                        have hl2 : mkLit (v - 1) false < 2 * dimacsBound := by
                          unfold dimacsBound at hv ⊢; simp [mkLit]; omega
                        refine hQ j' _ hl1 hl2 (by omega) hj'l hdrop' ?_
                        have henc :
                            ((BitVec.ofNat 64 v - 1#64) <<<
                              ((BitVec.signExtend 64 1#32).toNat % 64)) ||| 1#64 =
                              BitVec.ofNat 64 (mkLit (v - 1) false) := by
                          rw [show (BitVec.signExtend 64 1#32).toNat % 64 = 1 from rfl]
                          exact bv_encode_neg_lit v hv1 hv
                        rw [← henc]
                        framecalc
          · ftactic =>
              have hj_lt : j < bs.length :=
                cursor_lt_of_not_mod_le_nat hbound hjl (by assumption)
              have hsw : skipWsComments (bs.drop i0) = bs[j] :: bs.drop (j + 1) := by
                rw [← hdrop, drop_eq_cons_of_lt hj_lt]
              have hnb45 : bs[j] ≠ 45 := fun h => by
                have h0 :
                    (BitVec.ofInt 8
                      (Int.ofBytes ((bs.drop j).take 1))).setWidth 64 = 45#64 := by
                  rw [ofInt_ofBytes_take1 bs j hj_lt, u8_toBitVec_zext64, h]; rfl
                exact (‹(BitVec.ofInt 8
                  (Int.ofBytes ((bs.drop j).take 1))).setWidth 64 ≠ 45#64›) h0
              c0_hcall hNat
              · refine ⟨{ d with cur := cnf_ptr + BitVec.ofNat 64 j },
                  cnf_ptr, bs, j, R, rfl, rfl, hbound, Nat.le_of_lt hj_lt,
                  by framecalc, ?_⟩
                cases hpn : parseNat (bs.drop j) with
                | none =>
                  rw [nextLitPure_pos_none hsw hnb45
                    (by rw [← drop_eq_cons_of_lt hj_lt]; exact hpn)] at hQ
                  dsimp only at hQ
                  dsimp only
                  sym =>
                    fsteps
                    ftactic =>
                      refine hQ (cnf_ptr + BitVec.ofNat 64 j) d.val _ ?_
                      framecalc
                | some p =>
                  rcases p with ⟨v, rest'⟩
                  intro j' m1 hv hj' hj'l hdrop' hm1
                  dsimp only
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hv0 : v = 0 := by
                          have hb : BitVec.ofNat 64 v = 0#64 := by assumption
                          have ht := congrArg BitVec.toNat hb
                          unfold dimacsBound at hv
                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
                          simpa using ht
                        subst hv0
                        rw [nextLitPure_pos_zero hsw hnb45
                          (by rw [← drop_eq_cons_of_lt hj_lt]; exact hpn)] at hQ
                        dsimp only at hQ
                        refine hQ j' _ (by omega) hj'l hdrop' ?_
                        framecalc using hm1
                    · ftactic =>
                        have hgt : ¬(v ≤ d.mv.toNat) := by
                          have hb : d.mv.toNat < (BitVec.ofNat 64 v).toNat := by assumption
                          unfold dimacsBound at hv
                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hb
                          omega
                        have hvne : v ≠ 0 := by
                          have hb : BitVec.ofNat 64 v ≠ 0#64 := by assumption
                          intro h; subst h; exact hb rfl
                        cases v with
                        | zero => exact absurd rfl hvne
                        | succ k =>
                          rw [nextLitPure_pos_succ hsw hnb45
                            (by rw [← drop_eq_cons_of_lt hj_lt]; exact hpn)] at hQ
                          simp only [show ¬(k + 1 ≤ d.mv.toNat) from by omega,
                            ↓reduceIte] at hQ
                          refine hQ (cnf_ptr + BitVec.ofNat 64 j')
                            (BitVec.ofNat 64 (k + 1)) _ ?_
                          framecalc using hm1
                    · ftactic =>
                        have hle : v ≤ d.mv.toNat := by
                          have hb : ¬d.mv.toNat < (BitVec.ofNat 64 v).toNat := by assumption
                          unfold dimacsBound at hv
                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hb
                          omega
                        have hvne : v ≠ 0 := by
                          have hb : BitVec.ofNat 64 v ≠ 0#64 := by assumption
                          intro h; subst h; exact hb rfl
                        have hv1 : 1 ≤ v := by omega
                        cases v with
                        | zero => exact absurd rfl hvne
                        | succ k =>
                          rw [nextLitPure_pos_succ hsw hnb45
                            (by rw [← drop_eq_cons_of_lt hj_lt]; exact hpn)] at hQ
                          simp only [show k + 1 ≤ d.mv.toNat from by omega,
                            ↓reduceIte] at hQ
                          have hl1 : mkLit k true < 2 * d.mv.toNat := by simp [mkLit]; omega
                          have hl2 : mkLit k true < 2 * dimacsBound := by
                            unfold dimacsBound at hv ⊢; simp [mkLit]; omega
                          refine hQ j' _ hl1 hl2 (by omega) hj'l hdrop' ?_
                          have henc :
                              (BitVec.ofNat 64 (k + 1) - 1#64) <<<
                                ((BitVec.signExtend 64 1#32).toNat % 64) =
                                BitVec.ofNat 64 (mkLit k true) := by
                            rw [show (BitVec.signExtend 64 1#32).toNat % 64 = 1 from rfl]
                            simpa using bv_encode_pos_lit (k + 1) hv1 hv
                          rw [← henc]
                          framecalc

end LeanQbe.T.Examples.Kissat.Proofs.Dimacs
