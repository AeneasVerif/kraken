/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Strings
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.lcnf_char_op
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.r2b_utf8_len
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `lcnf_char_op` (`Runtime.Proofs.Strings.lcnf_char_op`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings

open LeanQbe.T
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

/-- `Γ`-parametric WP soundness proof for `lcnf_char_op` against `lcnfCharOpSpec`. -/
public theorem lcnf_char_op_wp (Γ : Env)
    (hr2b_utf8_len : Γ.Has "r2b_utf8_len" r2bUtf8LenSpec) :
    ∀ xs m Q X, lcnfCharOpSpec xs m Q X → Func.wp Γ lcnf_char_op_body xs m Q X := by
  intro ⟨rt, op, arg, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, lcnf_char_op_body, lcnfCharOpSpec, charOpVal, charOfNatVal] at hPre ⊢
  change LeanQbe.T.wp _ _ _ _ _
  by_cases h0 : op = 0#64
  · subst h0
    rw [ite_eq_left (Or.inl rfl)] at hPre
    simp only [↓reduceIte] at hPre
    have hsh : (arg >>> BitVec.signExtend 64 1#32) = arg >>> 1 := by
      have h1 : (BitVec.signExtend 64 1#32).toNat = 1 := by decide
      rw [BitVec.ushiftRight_eq', h1]
    have heq : BitVec.ofNat 64 (arg >>> 1).toNat = arg >>> 1 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (arg >>> 1).isLt]
    by_cases ha0 : (arg &&& 1#64) = 0#64
    · rw [ite_eq_left ha0] at hPre
      sym =>
        fsteps
        all_goals tactic =>
          first
          | exact hPre
          | omega
    · rw [ite_eq_right ha0] at hPre
      by_cases hv1 : (arg >>> 1).toNat < 0xd800
      · have hv : isValidCharNat (arg >>> 1).toNat = true := by
          dsimp only [isValidCharNat]; rw [decide_eq_true hv1, Bool.true_or]
        rw [hv, ite_eq_left rfl, heq] at hPre
        sym =>
          fsteps
          all_goals tactic =>
            first
            | exact hPre
            | omega
      · by_cases hv2 : 0xe000 ≤ (arg >>> 1).toNat ∧ (arg >>> 1).toNat < 0x110000
        · have hv : isValidCharNat (arg >>> 1).toNat = true := by
            dsimp only [isValidCharNat]
            rw [decide_eq_true hv2.1, decide_eq_true hv2.2, Bool.and_self, Bool.or_true]
          rw [hv, ite_eq_left rfl, heq] at hPre
          sym =>
            fsteps
            all_goals tactic =>
              first
              | exact hPre
              | bv_omega
        · have hv : isValidCharNat (arg >>> 1).toNat = false := by
            simp only [isValidCharNat, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
              decide_eq_false_iff_not]
            exact ⟨hv1, not_and.mp hv2 |> fun h =>
              if hlo : 57344 ≤ (arg >>> 1).toNat then Or.inr (h hlo) else Or.inl hlo⟩
          rw [hv, ite_eq_right (by decide)] at hPre
          sym =>
            fsteps
            all_goals tactic =>
              first
              | exact hPre
              | bv_omega
  · by_cases h1 : op = 1#64
    · subst h1
      rw [ite_eq_left (Or.inr rfl), ite_eq_right (by decide)] at hPre
      sym =>
        fsteps
        all_goals tactic =>
          first
          | omega
          | (refine LeanQbe.T.wp_call_of_spec _ _ (hr2b_utf8_len _ _ _ _ ?_)
             dsimp only [r2bUtf8LenSpec, vals, Tup.map, Arg.val]
             sym =>
               fsteps
               tactic =>
                 unfold boxNat at hPre
                 have hbox : ((BitVec.ofNat 64 (utf8LenNat (arg &&& 4294967295).toNat) <<< 1) |||
                     1) = BitVec.ofNat 64 (2 * utf8LenNat (arg &&& 4294967295#64).toNat + 1) := by
                   have hlenLt : utf8LenNat (arg &&& 4294967295#64).toNat ≤ 4 := by
                     unfold utf8LenNat; (split <;> try split <;> try split) <;> omega
                   rcases hCases : utf8LenNat (arg &&& 4294967295#64).toNat with
                     _ | _ | _ | _ | _ | _
                   · simp
                   · decide
                   · decide
                   · decide
                   · decide
                   · omega
                 rw [hbox]
                 exact hPre)
    · rw [ite_eq_right (fun h => h.elim h0 h1)] at hPre
      sym =>
        fsteps
        all_goals tactic =>
          first
          | exact hPre
          | omega

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings
