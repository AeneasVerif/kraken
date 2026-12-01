/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Strings
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.lcnf_char_op
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.r2b_utf8_len
import LeanQbe.T.Logic.C0Step

/-!
# WP Soundness Proof for `lcnf_char_op` (`Runtime.Proofs.Strings.lcnf_char_op`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings

open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

local macro "r2b_steps" : tactic => `(tactic| (try change LeanQbe.T.wp _ _ _ _ _; c0_steps))
local macro "r2b_call" h:ident : tactic =>
  `(tactic| (refine LeanQbe.T.wp_call_of_spec _ _ ($h _ _ _ _ ?_); try c0_let_simp))

/-- `Γ`-parametric WP soundness proof for `lcnf_char_op` against `lcnfCharOpSpec`. -/
public theorem lcnf_char_op_wp (Γ : Env)
    (hr2b_utf8_len : Γ.Has "r2b_utf8_len" r2bUtf8LenSpec) :
    ∀ xs m Q X, lcnfCharOpSpec xs m Q X → Func.wp Γ lcnf_char_op_body xs m Q X := by
  intro ⟨rt, op, arg, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, lcnf_char_op_body, lcnfCharOpSpec, charOpVal, charOfNatVal] at hPre ⊢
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
      r2b_steps
      all_goals first
        | (exfalso; exact (by assumption : ¬ (0#64 : BitVec 64) = 0#64) rfl)
        | (exfalso; exact (by assumption : ¬ arg &&& 1#64 = 0#64) ha0)
        | exact hPre
    · rw [ite_eq_right ha0] at hPre
      by_cases hv1 : (arg >>> 1).toNat < 0xd800
      · have hv : isValidCharNat (arg >>> 1).toNat = true := by
          dsimp only [isValidCharNat]; rw [decide_eq_true hv1, Bool.true_or]
        rw [hv, ite_eq_left rfl, heq] at hPre
        r2b_steps
        all_goals first
          | (exfalso; exact (by assumption : ¬ (0#64 : BitVec 64) = 0#64) rfl)
          | (exfalso; exact ha0 (by assumption : arg &&& 1 = 0))
          | (exfalso; exact (by assumption : ¬ (arg >>> 1).toNat < 55296) hv1)
          | exact hPre
      · by_cases hv2 : 0xe000 ≤ (arg >>> 1).toNat ∧ (arg >>> 1).toNat < 0x110000
        · have hv : isValidCharNat (arg >>> 1).toNat = true := by
            dsimp only [isValidCharNat]
            rw [decide_eq_true hv2.1, decide_eq_true hv2.2, Bool.and_self, Bool.or_true]
          rw [hv, ite_eq_left rfl, heq] at hPre
          r2b_steps
          all_goals first
            | (exfalso; exact (by assumption : ¬ (0#64 : BitVec 64) = 0#64) rfl)
            | (exfalso; exact ha0 (by assumption : arg &&& 1 = 0))
            | (exfalso; exact hv1 (by simpa using (by assumption : (arg >>> 1).toNat < 55296)))
            | (exfalso; exact (by assumption : ¬ BitVec.toNat 57344 ≤ (arg >>> 1).toNat)
                (by simpa using hv2.1))
            | (exfalso; exact (by assumption : ¬ (arg >>> 1).toNat < BitVec.toNat 1114112)
                (by simpa using hv2.2))
            | exact hPre
        · have hv : isValidCharNat (arg >>> 1).toNat = false := by
            simp only [isValidCharNat, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
              decide_eq_false_iff_not]
            exact ⟨hv1, not_and.mp hv2 |> fun h =>
              if hlo : 57344 ≤ (arg >>> 1).toNat then Or.inr (h hlo) else Or.inl hlo⟩
          rw [hv, ite_eq_right (by decide)] at hPre
          r2b_steps
          all_goals first
            | (exfalso; exact (by assumption : ¬ (0#64 : BitVec 64) = 0#64) rfl)
            | (exfalso; exact ha0 (by assumption : arg &&& 1 = 0))
            | (exfalso; exact hv1 (by simpa using (by assumption : (arg >>> 1).toNat < 55296)))
            | (exfalso
               have hlo : 57344 ≤ (arg >>> 1).toNat :=
                 by simpa using (by assumption : BitVec.toNat 57344 ≤ (arg >>> 1).toNat)
               have hhi : (arg >>> 1).toNat < 1114112 :=
                 by simpa using (by assumption : (arg >>> 1).toNat < BitVec.toNat 1114112)
               exact hv2 ⟨hlo, hhi⟩)
            | exact hPre
  · by_cases h1 : op = 1#64
    · subst h1
      rw [ite_eq_left (Or.inr rfl), ite_eq_right (by decide)] at hPre
      r2b_steps
      · r2b_call hr2b_utf8_len
        dsimp only [r2bUtf8LenSpec, vals, Tup.map, Arg.val]
        r2b_steps
        unfold boxNat at hPre
        have hbox : ((BitVec.ofNat 64 (utf8LenNat (arg &&& 4294967295).toNat) <<< 1) ||| 1) =
            BitVec.ofNat 64 (2 * utf8LenNat (arg &&& 4294967295#64).toNat + 1) := by
          have hlenLt : utf8LenNat (arg &&& 4294967295#64).toNat ≤ 4 := by
            unfold utf8LenNat; (split <;> try split <;> try split) <;> omega
          rcases hCases : utf8LenNat (arg &&& 4294967295#64).toNat with _ | _ | _ | _ | _ | _
          · simp
          · decide
          · decide
          · decide
          · decide
          · omega
        rw [hbox]
        exact hPre
      · exfalso; exact (by assumption : ¬ (1#64 : BitVec 64) = 1#64) rfl
    · rw [ite_eq_right (fun h => h.elim h0 h1)] at hPre
      r2b_steps
      exact hPre

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings
