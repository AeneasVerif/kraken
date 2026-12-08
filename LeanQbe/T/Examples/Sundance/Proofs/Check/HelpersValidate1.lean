/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Check.Validate
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.HelperSpecs
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# FrameCalc WP Proofs: Validation Primitives (`HelpersValidate1`)

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings) the first 8
functions of `Sundance/Check/Validate.lean`:
- `sc_align8`
- `sc_rd32`
- `sc_rd64`
- `sc_is_valid_node_op`
- `sc_is_valid_step_op`
- `sc_prob_section_off`
- `sc_cert_section_off`
- `sc_find_step_off`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Sundance.Proofs.Check

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Check
open LeanQbe.T.Examples.Sundance.Check.Validate
open LeanQbe.T.Examples.Sundance.Proofs.Lib
open scoped LeanQbe.T.FC

public section

/-- `sc_align8` satisfies `scAlign8Spec`. -/
theorem sc_align8_wp (Γ : Env) :
    ∀ xs m Q X, scAlign8Spec xs m Q X → Func.wp Γ sc_align8_body xs m Q X := by
  rintro ⟨n, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp sc_align8_body
  sym =>
    fsteps
    tactic => exact hQ

private theorem ofInt8_ofBytes_singleton (b : UInt8) :
    BitVec.ofInt 8 (Int.ofBytes [b]) = b.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have _ : b.toNat < 256 := b.toBitVec.isLt
  simp [Int.ofBytes]

private theorem ofInt8_take1_drop (bs : List UInt8) (k : Nat) (hk : k < bs.length) :
    BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop k bs))) = (bs.getD k 0).toBitVec := by
  rw [List.drop_eq_getElem_cons hk]
  have hk' : bs[k]'hk = bs.getD k 0 := by simp [List.getD_eq_getElem?_getD, hk]
  rw [hk']
  exact ofInt8_ofBytes_singleton _

/-- `sc_rd32` satisfies `scRd32Spec`. -/
theorem sc_rd32_wp (Γ : Env) :
    ∀ xs m Q X, scRd32Spec xs m Q X → Func.wp Γ sc_rd32_body xs m Q X := by
  rintro ⟨bufPtr, off, ⟨⟩⟩ mem Q X ⟨bs, R, hm, hoff, hlen, hQ⟩
  unfold Func.wp sc_rd32_body
  sym =>
    fsteps
    tactic =>
      simp +zetaDelta only [ofInt8_take1_drop bs off.toNat (by omega),
          ofInt8_take1_drop bs (off.toNat + 1) (by omega),
          ofInt8_take1_drop bs (off.toNat + 2) (by omega),
          ofInt8_take1_drop bs (off.toNat + 3) (by omega)]
      have hpack :
          (BitVec.setWidth 64 (bs.getD off.toNat 0).toBitVec |||
           BitVec.setWidth 64 (bs.getD (off.toNat + 1) 0).toBitVec <<< (8 : BitVec 64) |||
           BitVec.setWidth 64 (bs.getD (off.toNat + 2) 0).toBitVec <<< (16 : BitVec 64) |||
           BitVec.setWidth 64 (bs.getD (off.toNat + 3) 0).toBitVec <<< (24 : BitVec 64)) =
          rd32Bv64 bs off.toNat :=
        bv64_pack_u8_4_eq_rd32Bv64 _ _ _ _
      exact hpack.symm ▸ hQ

/-- `sc_rd64` satisfies `scRd64Spec`. -/
theorem sc_rd64_wp (Γ : Env) (hRd32 : Γ.Has "sc_rd32" scRd32Spec) :
    ∀ xs m Q X, scRd64Spec xs m Q X → Func.wp Γ sc_rd64_body xs m Q X := by
  rintro ⟨bufPtr, off, ⟨⟩⟩ mem Q X ⟨bs, R, hm, hoff, hlen, hQ⟩
  unfold Func.wp sc_rd64_body
  sym =>
    fsteps
    fcall hRd32
    fsteps
    fcall hRd32
    fsteps
    tactic =>
      have hoff4 : (off + 4).toNat = off.toNat + 4 := by bv_omega
      rw [hoff4]
      exact (bv64_pack_u32_2_eq_rd64Bv64 bs off.toNat).symm ▸ hQ

private theorem scValidNodeOp_true_of (n : Nat)
    (h : n ≤ 0x000F ∨ (0x0020 ≤ n ∧ n ≤ 0x003E) ∨ (0x0040 ≤ n ∧ n ≤ 0x006E) ∨
         (0x0080 ≤ n ∧ n ≤ 0x0082) ∨ (0x0090 ≤ n ∧ n ≤ 0x0095) ∨
         (0x00A0 ≤ n ∧ n ≤ 0x00A4) ∨ (0x00B0 ≤ n ∧ n ≤ 0x00D5)) :
    scValidNodeOp n = true := by
  unfold scValidNodeOp
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rcases h with h | h | h | h | h | h | h
  · left; left; left; left; left; left; exact h
  · left; left; left; left; left; right; exact h
  · left; left; left; left; right; exact h
  · left; left; left; right; exact h
  · left; left; right; exact h
  · left; right; exact h
  · right; exact h

private theorem scValidStepOp_true_of (n : Nat)
    (h : (0x0001 ≤ n ∧ n ≤ 0x0004) ∨ (0x0010 ≤ n ∧ n ≤ 0x001A) ∨
         (0x0020 ≤ n ∧ n ≤ 0x003C) ∨ (0x0040 ≤ n ∧ n ≤ 0x0054) ∨
         (0x0060 ≤ n ∧ n ≤ 0x0064) ∨ (0x0070 ≤ n ∧ n ≤ 0x0073) ∨
         (0x0080 ≤ n ∧ n ≤ 0x0088) ∨ (0x0090 ≤ n ∧ n ≤ 0x0099) ∨
         (0x00A0 ≤ n ∧ n ≤ 0x00AC) ∨ (0x00B0 ≤ n ∧ n ≤ 0x00B3) ∨
         (0x00C0 ≤ n ∧ n ≤ 0x00CE) ∨ (0x00D0 ≤ n ∧ n ≤ 0x00D9) ∨
         (0x00E0 ≤ n ∧ n ≤ 0x00E9)) :
    scValidStepOp n = true := by
  unfold scValidStepOp
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h
  · left; left; left; left; left; left; left; left; left; left; left; left; exact h
  · left; left; left; left; left; left; left; left; left; left; left; right; exact h
  · left; left; left; left; left; left; left; left; left; left; right; exact h
  · left; left; left; left; left; left; left; left; left; right; exact h
  · left; left; left; left; left; left; left; left; right; exact h
  · left; left; left; left; left; left; left; right; exact h
  · left; left; left; left; left; left; right; exact h
  · left; left; left; left; left; right; exact h
  · left; left; left; left; right; exact h
  · left; left; left; right; exact h
  · left; left; right; exact h
  · left; right; exact h
  · right; exact h

/-- `sc_is_valid_node_op` satisfies `scIsValidNodeOpSpec`. -/
theorem sc_is_valid_node_op_wp (Γ : Env) :
    ∀ xs m Q X, scIsValidNodeOpSpec xs m Q X → Func.wp Γ sc_is_valid_node_op_body xs m Q X := by
  rintro ⟨op, ⟨⟩⟩ mem Q X hQ
  dsimp only [scIsValidNodeOpSpec] at hQ
  have hret1 : scValidNodeOp op.toNat = true → Q (1#64, ()) mem := fun h => by
    rw [h] at hQ; exact hQ
  have hret0 : scValidNodeOp op.toNat = false → Q (0#64, ()) mem := fun h => by
    rw [h] at hQ; exact hQ
  unfold Func.wp sc_is_valid_node_op_body
  sym =>
    fsteps_nogrp
    · tactic => exact hret1 (scValidNodeOp_true_of _ (.inl (by bv_omega)))
    · ftactic =>
        refine wp_join_group (fun _ ml => ml = mem ∧ ¬(0x0020 ≤ op.toNat ∧ op.toNat ≤ 0x003E))
          (fun _ _ ml ⟨hm, h2⟩ => ?_) (fun J hJ => ?_)
        · subst ml; sym => fsteps_nogrp; ftactic =>
            refine wp_join_group (fun _ ml => ml = mem ∧ ¬(0x0040 ≤ op.toNat ∧ op.toNat ≤ 0x006E))
              (fun _ _ ml ⟨hm, h3⟩ => ?_) (fun J hJ => ?_)
            · subst ml; sym => fsteps_nogrp; ftactic =>
                refine wp_join_group
                  (fun _ ml => ml = mem ∧ ¬(0x0080 ≤ op.toNat ∧ op.toNat ≤ 0x0082))
                  (fun _ _ ml ⟨hm, h4⟩ => ?_) (fun J hJ => ?_)
                · subst ml; sym => fsteps_nogrp; ftactic =>
                    refine wp_join_group
                      (fun _ ml => ml = mem ∧ ¬(0x0090 ≤ op.toNat ∧ op.toNat ≤ 0x0095))
                      (fun _ _ ml ⟨hm, h5⟩ => ?_) (fun J hJ => ?_)
                    · subst ml; sym => fsteps_nogrp; ftactic =>
                        refine wp_join_group
                          (fun _ ml => ml = mem ∧ ¬(0x00A0 ≤ op.toNat ∧ op.toNat ≤ 0x00A4))
                          (fun _ _ ml ⟨hm, h6⟩ => ?_) (fun J hJ => ?_)
                        · subst ml
                          sym =>
                            fsteps
                            · tactic =>
                                exact hret1 (scValidNodeOp_true_of _
                                  (.inr (.inr (.inr (.inr (.inr (.inr (by bv_omega))))))))
                            · tactic =>
                                refine hret0 ?_
                                unfold scValidNodeOp
                                simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff,
                                  decide_eq_false_iff_not]
                                refine ⟨⟨⟨⟨⟨⟨by bv_omega, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, by bv_omega⟩ <;>
                                  omega
                            · tactic =>
                                refine hret0 ?_
                                unfold scValidNodeOp
                                simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff,
                                  decide_eq_false_iff_not]
                                refine ⟨⟨⟨⟨⟨⟨by bv_omega, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, by bv_omega⟩ <;>
                                  omega
                        · sym =>
                            fsteps
                            · tactic =>
                                exact hret1 (scValidNodeOp_true_of _
                                  (.inr (.inr (.inr (.inr (.inr (.inl (by bv_omega))))))))
                            · tactic => exact ⟨rfl, by bv_omega⟩
                            · tactic => exact ⟨rfl, by bv_omega⟩
                    · sym =>
                        fsteps
                        · tactic =>
                            exact hret1 (scValidNodeOp_true_of _
                              (.inr (.inr (.inr (.inr (.inl (by bv_omega)))))))
                        · tactic => exact ⟨rfl, by bv_omega⟩
                        · tactic => exact ⟨rfl, by bv_omega⟩
                · sym =>
                    fsteps
                    · tactic =>
                        exact hret1 (scValidNodeOp_true_of _
                          (.inr (.inr (.inr (.inl (by bv_omega))))))
                    · tactic => exact ⟨rfl, by bv_omega⟩
                    · tactic => exact ⟨rfl, by bv_omega⟩
            · sym =>
                fsteps
                · tactic =>
                    exact hret1 (scValidNodeOp_true_of _ (.inr (.inr (.inl (by bv_omega)))))
                · tactic => exact ⟨rfl, by bv_omega⟩
                · tactic => exact ⟨rfl, by bv_omega⟩
        · sym =>
            fsteps
            · tactic => exact hret1 (scValidNodeOp_true_of _ (.inr (.inl (by bv_omega))))
            · tactic => exact ⟨rfl, by bv_omega⟩
            · tactic => exact ⟨rfl, by bv_omega⟩

/-- `sc_is_valid_step_op` satisfies `scIsValidStepOpSpec`. -/
theorem sc_is_valid_step_op_wp (Γ : Env) :
    ∀ xs m Q X, scIsValidStepOpSpec xs m Q X → Func.wp Γ sc_is_valid_step_op_body xs m Q X := by
  rintro ⟨opc, ⟨⟩⟩ mem Q X hQ
  dsimp only [scIsValidStepOpSpec] at hQ
  have hret1 : scValidStepOp opc.toNat = true → Q (1#64, ()) mem := fun h => by
    rw [h] at hQ; exact hQ
  have hret0 : scValidStepOp opc.toNat = false → Q (0#64, ()) mem := fun h => by
    rw [h] at hQ; exact hQ
  unfold Func.wp sc_is_valid_step_op_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (fun _ ml => ml = mem ∧ ¬(0x0001 ≤ opc.toNat ∧ opc.toNat ≤ 0x0004))
        (fun _ _ ml ⟨hm, h1⟩ => ?_) (fun J hJ => ?_)
      · subst ml; sym => fsteps_nogrp; ftactic =>
          refine wp_join_group (fun _ ml => ml = mem ∧ ¬(0x0010 ≤ opc.toNat ∧ opc.toNat ≤ 0x001A))
            (fun _ _ ml ⟨hm, h2⟩ => ?_) (fun J hJ => ?_)
          · subst ml; sym => fsteps_nogrp; ftactic =>
              refine wp_join_group
                (fun _ ml => ml = mem ∧ ¬(0x0020 ≤ opc.toNat ∧ opc.toNat ≤ 0x003C))
                (fun _ _ ml ⟨hm, h3⟩ => ?_) (fun J hJ => ?_)
              · subst ml; sym => fsteps_nogrp; ftactic =>
                  refine wp_join_group
                    (fun _ ml => ml = mem ∧ ¬(0x0040 ≤ opc.toNat ∧ opc.toNat ≤ 0x0054))
                    (fun _ _ ml ⟨hm, h4⟩ => ?_) (fun J hJ => ?_)
                  · subst ml; sym => fsteps_nogrp; ftactic =>
                      refine wp_join_group
                        (fun _ ml => ml = mem ∧ ¬(0x0060 ≤ opc.toNat ∧ opc.toNat ≤ 0x0064))
                        (fun _ _ ml ⟨hm, h5⟩ => ?_) (fun J hJ => ?_)
                      · subst ml; sym => fsteps_nogrp; ftactic =>
                          refine wp_join_group
                            (fun _ ml => ml = mem ∧ ¬(0x0070 ≤ opc.toNat ∧ opc.toNat ≤ 0x0073))
                            (fun _ _ ml ⟨hm, h6⟩ => ?_) (fun J hJ => ?_)
                          · subst ml; sym => fsteps_nogrp; ftactic =>
                              refine wp_join_group
                                (fun _ ml => ml = mem ∧ ¬(0x0080 ≤ opc.toNat ∧ opc.toNat ≤ 0x0088))
                                (fun _ _ ml ⟨hm, h7⟩ => ?_) (fun J hJ => ?_)
                              · subst ml; sym => fsteps_nogrp; ftactic =>
                                  refine wp_join_group
                                    (fun _ ml =>
                                      ml = mem ∧ ¬(0x0090 ≤ opc.toNat ∧ opc.toNat ≤ 0x0099))
                                    (fun _ _ ml ⟨hm, h8⟩ => ?_) (fun J hJ => ?_)
                                  · subst ml; sym => fsteps_nogrp; ftactic =>
                                      refine wp_join_group
                                        (fun _ ml =>
                                          ml = mem ∧ ¬(0x00A0 ≤ opc.toNat ∧ opc.toNat ≤ 0x00AC))
                                        (fun _ _ ml ⟨hm, h9⟩ => ?_) (fun J hJ => ?_)
                                      · subst ml; sym => fsteps_nogrp; ftactic =>
                                          refine wp_join_group
                                            (fun _ ml =>
                                              ml = mem ∧ ¬(0x00B0 ≤ opc.toNat ∧ opc.toNat ≤ 0x00B3))
                                            (fun _ _ ml ⟨hm, h10⟩ => ?_) (fun J hJ => ?_)
                                          · subst ml; sym => fsteps_nogrp; ftactic =>
                                              refine wp_join_group
                                                (fun _ ml => ml = mem ∧
                                                  ¬(0x00C0 ≤ opc.toNat ∧ opc.toNat ≤ 0x00CE))
                                                (fun _ _ ml ⟨hm, h11⟩ => ?_) (fun J hJ => ?_)
                                              · subst ml; sym => fsteps_nogrp; ftactic =>
                                                  refine wp_join_group
                                                    (fun _ ml => ml = mem ∧
                                                      ¬(0x00D0 ≤ opc.toNat ∧ opc.toNat ≤ 0x00D9))
                                                    (fun _ _ ml ⟨hm, h12⟩ => ?_) (fun J hJ => ?_)
                                                  · subst ml
                                                    sym =>
                                                      fsteps
                                                      · tactic =>
                                                          exact hret1 (scValidStepOp_true_of _
                                                            (.inr (.inr (.inr (.inr (.inr (.inr
                                                              (.inr (.inr (.inr (.inr (.inr
                                                                (.inr (by bv_omega))))))))))))))
                                                      · tactic =>
                                                          refine hret0 ?_
                                                          unfold scValidStepOp
                                                          simp only [Bool.or_eq_false_iff,
                                                            Bool.and_eq_false_iff,
                                                            decide_eq_false_iff_not]
                                                          refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩,
                                                            ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
                                                            ?_⟩, by bv_omega⟩ <;> omega
                                                      · tactic =>
                                                          refine hret0 ?_
                                                          unfold scValidStepOp
                                                          simp only [Bool.or_eq_false_iff,
                                                            Bool.and_eq_false_iff,
                                                            decide_eq_false_iff_not]
                                                          refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩,
                                                            ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
                                                            ?_⟩, by bv_omega⟩ <;> omega
                                                  · sym =>
                                                      fsteps
                                                      · tactic =>
                                                          exact hret1 (scValidStepOp_true_of _
                                                            (.inr (.inr (.inr (.inr (.inr (.inr
                                                              (.inr (.inr (.inr (.inr (.inr (.inl
                                                                (by bv_omega))))))))))))))
                                                      · tactic => exact ⟨rfl, by bv_omega⟩
                                                      · tactic => exact ⟨rfl, by bv_omega⟩
                                              · sym =>
                                                  fsteps
                                                  · tactic =>
                                                      exact hret1 (scValidStepOp_true_of _
                                                        (.inr (.inr (.inr (.inr (.inr (.inr
                                                          (.inr (.inr (.inr (.inr (.inl
                                                            (by bv_omega)))))))))))))
                                                  · tactic => exact ⟨rfl, by bv_omega⟩
                                                  · tactic => exact ⟨rfl, by bv_omega⟩
                                          · sym =>
                                              fsteps
                                              · tactic =>
                                                  exact hret1 (scValidStepOp_true_of _
                                                    (.inr (.inr (.inr (.inr (.inr (.inr
                                                      (.inr (.inr (.inr (.inl
                                                        (by bv_omega))))))))))))
                                              · tactic => exact ⟨rfl, by bv_omega⟩
                                              · tactic => exact ⟨rfl, by bv_omega⟩
                                      · sym =>
                                          fsteps
                                          · tactic =>
                                              exact hret1 (scValidStepOp_true_of _
                                                (.inr (.inr (.inr (.inr (.inr (.inr
                                                  (.inr (.inr (.inl (by bv_omega)))))))))))
                                          · tactic => exact ⟨rfl, by bv_omega⟩
                                          · tactic => exact ⟨rfl, by bv_omega⟩
                                  · sym =>
                                      fsteps
                                      · tactic =>
                                          exact hret1 (scValidStepOp_true_of _
                                            (.inr (.inr (.inr (.inr (.inr (.inr
                                              (.inr (.inl (by bv_omega))))))))))
                                      · tactic => exact ⟨rfl, by bv_omega⟩
                                      · tactic => exact ⟨rfl, by bv_omega⟩
                              · sym =>
                                  fsteps
                                  · tactic =>
                                      exact hret1 (scValidStepOp_true_of _
                                        (.inr (.inr (.inr (.inr (.inr (.inr
                                          (.inl (by bv_omega)))))))))
                                  · tactic => exact ⟨rfl, by bv_omega⟩
                                  · tactic => exact ⟨rfl, by bv_omega⟩
                          · sym =>
                              fsteps
                              · tactic =>
                                  exact hret1 (scValidStepOp_true_of _
                                    (.inr (.inr (.inr (.inr (.inr (.inl (by bv_omega))))))))
                              · tactic => exact ⟨rfl, by bv_omega⟩
                              · tactic => exact ⟨rfl, by bv_omega⟩
                      · sym =>
                          fsteps
                          · tactic =>
                              exact hret1 (scValidStepOp_true_of _
                                (.inr (.inr (.inr (.inr (.inl (by bv_omega)))))))
                          · tactic => exact ⟨rfl, by bv_omega⟩
                          · tactic => exact ⟨rfl, by bv_omega⟩
                  · sym =>
                      fsteps
                      · tactic =>
                          exact hret1 (scValidStepOp_true_of _
                            (.inr (.inr (.inr (.inl (by bv_omega))))))
                      · tactic => exact ⟨rfl, by bv_omega⟩
                      · tactic => exact ⟨rfl, by bv_omega⟩
              · sym =>
                  fsteps
                  · tactic =>
                      exact hret1 (scValidStepOp_true_of _ (.inr (.inr (.inl (by bv_omega)))))
                  · tactic => exact ⟨rfl, by bv_omega⟩
                  · tactic => exact ⟨rfl, by bv_omega⟩
          · sym =>
              fsteps
              · tactic => exact hret1 (scValidStepOp_true_of _ (.inr (.inl (by bv_omega))))
              · tactic => exact ⟨rfl, by bv_omega⟩
              · tactic => exact ⟨rfl, by bv_omega⟩
      · sym =>
          fsteps
          · tactic => exact hret1 (scValidStepOp_true_of _ (.inl (by bv_omega)))
          · tactic => exact ⟨rfl, by bv_omega⟩
          · tactic => exact ⟨rfl, by bv_omega⟩

private theorem align8_add_mul_bv (off : Nat) (n : UInt32) (sz : Nat)
    (hsz : sz < 2 ^ 64) (hfit : off + n.toNat * sz + 7 < 2 ^ 64) :
    scAlign8Bv (BitVec.ofNat 64 off + BitVec.ofNat 64 n.toNat * BitVec.ofNat 64 sz) =
      BitVec.ofNat 64 (align8 (off + n.toNat * sz)) := by
  apply BitVec.eq_of_toNat_eq
  have hlt1 : off < 2 ^ 64 := by omega
  have hlt2 : n.toNat < 2 ^ 64 := Nat.lt_trans n.toBitVec.isLt (by decide)
  have hmul : (BitVec.ofNat 64 n.toNat * BitVec.ofNat 64 sz).toNat = n.toNat * sz := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hsz]
    exact Nat.mod_eq_of_lt (by omega)
  have hsum : (BitVec.ofNat 64 off + BitVec.ofNat 64 n.toNat * BitVec.ofNat 64 sz).toNat =
      off + n.toNat * sz := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, hmul]
    exact Nat.mod_eq_of_lt (by omega)
  rw [scAlign8Bv_toNat (by omega), hsum, BitVec.toNat_ofNat]
  have ha : align8 (off + n.toNat * sz) < 2 ^ 64 := by unfold align8; omega
  exact (Nat.mod_eq_of_lt ha).symm

private theorem align8_add_bv (off : Nat) (n : UInt32) (hfit : off + n.toNat + 7 < 2 ^ 64) :
    scAlign8Bv (BitVec.ofNat 64 off + BitVec.ofNat 64 n.toNat) =
      BitVec.ofNat 64 (align8 (off + n.toNat)) := by
  have h := align8_add_mul_bv off n 1 (by decide) (by omega)
  simpa using h

private theorem align8_le_add7 (x : Nat) : align8 x ≤ x + 7 := by
  unfold align8; omega

/-- `sc_prob_section_off` satisfies `scProbSectionOffSpec`. -/
theorem sc_prob_section_off_wp (Γ : Env)
    (hAlign8 : Γ.Has "sc_align8" scAlign8Spec)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec) :
    ∀ xs m Q X, scProbSectionOffSpec xs m Q X →
      Func.wp Γ sc_prob_section_off_body xs m Q X := by
  rintro ⟨probPtr, secId, ⟨⟩⟩ mem Q X ⟨bs, R, hm, hlen64, hlen60, hQ⟩
  unfold Func.wp sc_prob_section_off_body
  let h := probHdrFromBs bs
  have hSorts : h.nSorts.toNat < 2 ^ 32 := UInt32.toNat_lt_size _
  have hSyms : h.nSyms.toNat < 2 ^ 32 := UInt32.toNat_lt_size _
  have hNodes : h.nNodes.toNat < 2 ^ 32 := UInt32.toNat_lt_size _
  have hPool : h.nPool.toNat < 2 ^ 32 := UInt32.toNat_lt_size _
  have hLit : h.nLit.toNat < 2 ^ 32 := UInt32.toNat_lt_size _
  have hAsserts : h.nAsserts.toNat < 2 ^ 32 := UInt32.toNat_lt_size _
  have hLemmas : h.nLemmas.toNat < 2 ^ 32 := UInt32.toNat_lt_size _
  have hDt : h.nDt.toNat < 2 ^ 32 := UInt32.toNat_lt_size _
  have hQ : Q (BitVec.ofNat 64 (probSecOff h.layout secId.toNat), ()) mem := hQ
  have h0 : h.layout.sortOff = 64 := rfl
  have h1 : h.layout.symOff = align8 (64 + h.nSorts.toNat * 16) := rfl
  have h2 : h.layout.nodeOff = align8 (h.layout.symOff + h.nSyms.toNat * 16) := rfl
  have h3 : h.layout.poolOff = align8 (h.layout.nodeOff + h.nNodes.toNat * 16) := rfl
  have h4 : h.layout.litOff = align8 (h.layout.poolOff + h.nPool.toNat * 4) := rfl
  have h5 : h.layout.assertOff = align8 (h.layout.litOff + h.nLit.toNat * 8) := rfl
  have h6 : h.layout.lemmaOff = align8 (h.layout.assertOff + h.nAsserts.toNat * 4) := rfl
  have h7 : h.layout.dtOff = align8 (h.layout.lemmaOff + h.nLemmas.toNat * 4) := rfl
  have h8 : h.layout.totalBytes = align8 (h.layout.dtOff + h.nDt.toNat * 4) := rfl
  have hb1 : h.layout.symOff ≤ 64 + 2 ^ 32 * 16 + 7 := by
    have := align8_le_add7 (64 + h.nSorts.toNat * 16); omega
  have hb2 : h.layout.nodeOff ≤ h.layout.symOff + 2 ^ 32 * 16 + 7 := by
    have := align8_le_add7 (h.layout.symOff + h.nSyms.toNat * 16); omega
  have hb3 : h.layout.poolOff ≤ h.layout.nodeOff + 2 ^ 32 * 16 + 7 := by
    have := align8_le_add7 (h.layout.nodeOff + h.nNodes.toNat * 16); omega
  have hb4 : h.layout.litOff ≤ h.layout.poolOff + 2 ^ 32 * 4 + 7 := by
    have := align8_le_add7 (h.layout.poolOff + h.nPool.toNat * 4); omega
  have hb5 : h.layout.assertOff ≤ h.layout.litOff + 2 ^ 32 * 8 + 7 := by
    have := align8_le_add7 (h.layout.litOff + h.nLit.toNat * 8); omega
  have hb6 : h.layout.lemmaOff ≤ h.layout.assertOff + 2 ^ 32 * 4 + 7 := by
    have := align8_le_add7 (h.layout.assertOff + h.nAsserts.toNat * 4); omega
  have hb7 : h.layout.dtOff ≤ h.layout.lemmaOff + 2 ^ 32 * 4 + 7 := by
    have := align8_le_add7 (h.layout.lemmaOff + h.nLemmas.toNat * 4); omega
  have he1 : scAlign8Bv (64#64 + rd32Bv64 bs 8 * 16#64) = BitVec.ofNat 64 h.layout.symOff := by
    rw [h1]; exact align8_add_mul_bv 64 h.nSorts 16 (by decide) (by omega)
  have he2 : scAlign8Bv (BitVec.ofNat 64 h.layout.symOff + rd32Bv64 bs 12 * 16#64) =
      BitVec.ofNat 64 h.layout.nodeOff := by
    rw [h2]; exact align8_add_mul_bv h.layout.symOff h.nSyms 16 (by decide) (by omega)
  have he3 : scAlign8Bv (BitVec.ofNat 64 h.layout.nodeOff + rd32Bv64 bs 16 * 16#64) =
      BitVec.ofNat 64 h.layout.poolOff := by
    rw [h3]; exact align8_add_mul_bv h.layout.nodeOff h.nNodes 16 (by decide) (by omega)
  have he4 : scAlign8Bv (BitVec.ofNat 64 h.layout.poolOff + rd32Bv64 bs 20 * 4#64) =
      BitVec.ofNat 64 h.layout.litOff := by
    rw [h4]; exact align8_add_mul_bv h.layout.poolOff h.nPool 4 (by decide) (by omega)
  have he5 : scAlign8Bv (BitVec.ofNat 64 h.layout.litOff + rd32Bv64 bs 24 * 8#64) =
      BitVec.ofNat 64 h.layout.assertOff := by
    rw [h5]; exact align8_add_mul_bv h.layout.litOff h.nLit 8 (by decide) (by omega)
  have he6 : scAlign8Bv (BitVec.ofNat 64 h.layout.assertOff + rd32Bv64 bs 28 * 4#64) =
      BitVec.ofNat 64 h.layout.lemmaOff := by
    rw [h6]; exact align8_add_mul_bv h.layout.assertOff h.nAsserts 4 (by decide) (by omega)
  have he7 : scAlign8Bv (BitVec.ofNat 64 h.layout.lemmaOff + rd32Bv64 bs 32 * 4#64) =
      BitVec.ofNat 64 h.layout.dtOff := by
    rw [h7]; exact align8_add_mul_bv h.layout.lemmaOff h.nLemmas 4 (by decide) (by omega)
  have he8 : scAlign8Bv (BitVec.ofNat 64 h.layout.dtOff + rd32Bv64 bs 36 * 4#64) =
      BitVec.ofNat 64 h.layout.totalBytes := by
    rw [h8]; exact align8_add_mul_bv h.layout.dtOff h.nDt 4 (by decide) (by omega)
  sym =>
    fsteps
    · tactic =>
        have hsec : secId.toNat = 0 := by bv_omega
        simpa [hsec, probSecOff, h0] using hQ
    · fcall hRd32
      fsteps
      fcall hAlign8
      fsteps
      · tactic =>
          have hsec : secId.toNat = 1 := by bv_omega
          simpa [hsec, probSecOff, he1] using hQ
      · fcall hRd32
        fsteps
        fcall hAlign8
        fsteps
        · tactic =>
            have hsec : secId.toNat = 2 := by bv_omega
            simpa [hsec, probSecOff, he1, he2] using hQ
        · fcall hRd32
          fsteps
          fcall hAlign8
          fsteps
          · tactic =>
              have hsec : secId.toNat = 3 := by bv_omega
              simpa [hsec, probSecOff, he1, he2, he3] using hQ
          · fcall hRd32
            fsteps
            fcall hAlign8
            fsteps
            · tactic =>
                have hsec : secId.toNat = 4 := by bv_omega
                simpa [hsec, probSecOff, he1, he2, he3, he4] using hQ
            · fcall hRd32
              fsteps
              fcall hAlign8
              fsteps
              · tactic =>
                  have hsec : secId.toNat = 5 := by bv_omega
                  simpa [hsec, probSecOff, he1, he2, he3, he4, he5] using hQ
              · fcall hRd32
                fsteps
                fcall hAlign8
                fsteps
                · tactic =>
                    have hsec : secId.toNat = 6 := by bv_omega
                    simpa [hsec, probSecOff, he1, he2, he3, he4, he5, he6] using hQ
                · fcall hRd32
                  fsteps
                  fcall hAlign8
                  fsteps
                  · tactic =>
                      have hsec : secId.toNat = 7 := by bv_omega
                      simpa [hsec, probSecOff, he1, he2, he3, he4, he5, he6, he7] using hQ
                  · fcall hRd32
                    fsteps
                    fcall hAlign8
                    fsteps
                    tactic =>
                      have hsec : 8 ≤ secId.toNat := by bv_omega
                      have hp8 : probSecOff h.layout secId.toNat = h.layout.totalBytes := by
                        match k : secId.toNat with
                        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => omega
                        | _ + 8 => rfl
                      simpa [hp8, he1, he2, he3, he4, he5, he6, he7, he8] using hQ

/-- `sc_cert_section_off` satisfies `scCertSectionOffSpec`. -/
theorem sc_cert_section_off_wp (Γ : Env)
    (hAlign8 : Γ.Has "sc_align8" scAlign8Spec)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec) :
    ∀ xs m Q X, scCertSectionOffSpec xs m Q X →
      Func.wp Γ sc_cert_section_off_body xs m Q X := by
  rintro ⟨certPtr, secId, ⟨⟩⟩ mem Q X ⟨bs, R, hm, hlen64, hlen60, hQ⟩
  unfold Func.wp sc_cert_section_off_body
  let h := certHdrFromBs bs
  have hSx : h.nSortsX.toNat < 2 ^ 32 := UInt32.toNat_lt_size _
  have hYmx : h.nSymsX.toNat < 2 ^ 32 := UInt32.toNat_lt_size _
  have hNx : h.nNodesX.toNat < 2 ^ 32 := UInt32.toNat_lt_size _
  have hPx : h.nPoolX.toNat < 2 ^ 32 := UInt32.toNat_lt_size _
  have hLx : h.nLitX.toNat < 2 ^ 32 := UInt32.toNat_lt_size _
  have hSw : h.stepWords.toNat < 2 ^ 32 := UInt32.toNat_lt_size _
  have hAb : h.auxBytes.toNat < 2 ^ 32 := UInt32.toNat_lt_size _
  have hQ : Q (BitVec.ofNat 64 (certSecOff h.layout secId.toNat), ()) mem := hQ
  have h0 : h.layout.sortXOff = 64 := rfl
  have h1 : h.layout.symXOff = align8 (64 + h.nSortsX.toNat * 16) := rfl
  have h2 : h.layout.nodeXOff = align8 (h.layout.symXOff + h.nSymsX.toNat * 16) := rfl
  have h3 : h.layout.poolXOff = align8 (h.layout.nodeXOff + h.nNodesX.toNat * 16) := rfl
  have h4 : h.layout.litXOff = align8 (h.layout.poolXOff + h.nPoolX.toNat * 4) := rfl
  have h5 : h.layout.stepOff = align8 (h.layout.litXOff + h.nLitX.toNat * 8) := rfl
  have h6 : h.layout.auxOff = align8 (h.layout.stepOff + h.stepWords.toNat * 4) := rfl
  have h7 : h.layout.totalBytes = align8 (h.layout.auxOff + h.auxBytes.toNat) := rfl
  have hb1 : h.layout.symXOff ≤ 64 + 2 ^ 32 * 16 + 7 := by
    have := align8_le_add7 (64 + h.nSortsX.toNat * 16); omega
  have hb2 : h.layout.nodeXOff ≤ h.layout.symXOff + 2 ^ 32 * 16 + 7 := by
    have := align8_le_add7 (h.layout.symXOff + h.nSymsX.toNat * 16); omega
  have hb3 : h.layout.poolXOff ≤ h.layout.nodeXOff + 2 ^ 32 * 16 + 7 := by
    have := align8_le_add7 (h.layout.nodeXOff + h.nNodesX.toNat * 16); omega
  have hb4 : h.layout.litXOff ≤ h.layout.poolXOff + 2 ^ 32 * 4 + 7 := by
    have := align8_le_add7 (h.layout.poolXOff + h.nPoolX.toNat * 4); omega
  have hb5 : h.layout.stepOff ≤ h.layout.litXOff + 2 ^ 32 * 8 + 7 := by
    have := align8_le_add7 (h.layout.litXOff + h.nLitX.toNat * 8); omega
  have hb6 : h.layout.auxOff ≤ h.layout.stepOff + 2 ^ 32 * 4 + 7 := by
    have := align8_le_add7 (h.layout.stepOff + h.stepWords.toNat * 4); omega
  have he1 : scAlign8Bv (64#64 + rd32Bv64 bs 8 * 16#64) = BitVec.ofNat 64 h.layout.symXOff := by
    rw [h1]; exact align8_add_mul_bv 64 h.nSortsX 16 (by decide) (by omega)
  have he2 : scAlign8Bv (BitVec.ofNat 64 h.layout.symXOff + rd32Bv64 bs 12 * 16#64) =
      BitVec.ofNat 64 h.layout.nodeXOff := by
    rw [h2]; exact align8_add_mul_bv h.layout.symXOff h.nSymsX 16 (by decide) (by omega)
  have he3 : scAlign8Bv (BitVec.ofNat 64 h.layout.nodeXOff + rd32Bv64 bs 16 * 16#64) =
      BitVec.ofNat 64 h.layout.poolXOff := by
    rw [h3]; exact align8_add_mul_bv h.layout.nodeXOff h.nNodesX 16 (by decide) (by omega)
  have he4 : scAlign8Bv (BitVec.ofNat 64 h.layout.poolXOff + rd32Bv64 bs 20 * 4#64) =
      BitVec.ofNat 64 h.layout.litXOff := by
    rw [h4]; exact align8_add_mul_bv h.layout.poolXOff h.nPoolX 4 (by decide) (by omega)
  have he5 : scAlign8Bv (BitVec.ofNat 64 h.layout.litXOff + rd32Bv64 bs 24 * 8#64) =
      BitVec.ofNat 64 h.layout.stepOff := by
    rw [h5]; exact align8_add_mul_bv h.layout.litXOff h.nLitX 8 (by decide) (by omega)
  have he6 : scAlign8Bv (BitVec.ofNat 64 h.layout.stepOff + rd32Bv64 bs 32 * 4#64) =
      BitVec.ofNat 64 h.layout.auxOff := by
    rw [h6]; exact align8_add_mul_bv h.layout.stepOff h.stepWords 4 (by decide) (by omega)
  have he7 : scAlign8Bv (BitVec.ofNat 64 h.layout.auxOff + rd32Bv64 bs 44) =
      BitVec.ofNat 64 h.layout.totalBytes := by
    rw [h7]; exact align8_add_bv h.layout.auxOff h.auxBytes (by omega)
  sym =>
    fsteps
    · tactic =>
        have hsec : secId.toNat = 0 := by bv_omega
        simpa [hsec, certSecOff, h0] using hQ
    · fcall hRd32
      fsteps
      fcall hAlign8
      fsteps
      · tactic =>
          have hsec : secId.toNat = 1 := by bv_omega
          simpa [hsec, certSecOff, he1] using hQ
      · fcall hRd32
        fsteps
        fcall hAlign8
        fsteps
        · tactic =>
            have hsec : secId.toNat = 2 := by bv_omega
            simpa [hsec, certSecOff, he1, he2] using hQ
        · fcall hRd32
          fsteps
          fcall hAlign8
          fsteps
          · tactic =>
              have hsec : secId.toNat = 3 := by bv_omega
              simpa [hsec, certSecOff, he1, he2, he3] using hQ
          · fcall hRd32
            fsteps
            fcall hAlign8
            fsteps
            · tactic =>
                have hsec : secId.toNat = 4 := by bv_omega
                simpa [hsec, certSecOff, he1, he2, he3, he4] using hQ
            · fcall hRd32
              fsteps
              fcall hAlign8
              fsteps
              · tactic =>
                  have hsec : secId.toNat = 5 := by bv_omega
                  simpa [hsec, certSecOff, he1, he2, he3, he4, he5] using hQ
              · fcall hRd32
                fsteps
                fcall hAlign8
                fsteps
                · tactic =>
                    have hsec : secId.toNat = 6 := by bv_omega
                    simpa [hsec, certSecOff, he1, he2, he3, he4, he5, he6] using hQ
                · fcall hRd32
                  fsteps
                  fcall hAlign8
                  fsteps
                  tactic =>
                    have hsec : 7 ≤ secId.toNat := by bv_omega
                    have hc7 : certSecOff h.layout secId.toNat = h.layout.totalBytes := by
                      match k : secId.toNat with
                      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => omega
                      | _ + 7 => rfl
                    simpa [hc7, he1, he2, he3, he4, he5, he6, he7] using hQ

/-- `sc_find_step_off` satisfies `scFindStepOffSpec`. -/
theorem sc_find_step_off_wp (Γ : Env) (hRd32 : Γ.Has "sc_rd32" scRd32Spec) :
    ∀ xs m Q X, scFindStepOffSpec xs m Q X → Func.wp Γ sc_find_step_off_body xs m Q X := by
  rintro ⟨certPtr, stepOff, stepWords, targetIdx, ⟨⟩⟩ mem Q X
    ⟨bs, R, hm, hfit, hsw, hlen60, hQ⟩
  unfold Func.wp sc_find_step_off_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64])
        (fun (pos, s, ()) ml =>
          ml = mem ∧ s.toNat ≤ targetIdx.toNat ∧ pos.toNat ≤ stepWords.toNat ∧
          stepWordOffAux bs stepOff.toNat (targetIdx.toNat - s.toNat) pos.toNat =
            stepWordOff bs stepOff.toNat targetIdx.toNat)
        (fun (_, s, ()) _ => targetIdx.toNat - s.toNat)
        (fun J hJ => ?_) (fun J (pos, s, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨rfl, Nat.zero_le _, Nat.zero_le _, by simp [stepWordOff]⟩
      · rcases hi with ⟨rfl, hsle, hple, hstep⟩
        sym =>
          fsteps
          · tactic => intro h0; exact absurd rfl h0
          · fcall hRd32
            fsteps
            fcall hRd32
            fsteps
            · tactic => intro h0; exact absurd rfl h0
            · tactic => intro h0; exact absurd rfl h0
            · tactic => intro h0; exact absurd rfl h0
            · tactic => bv_omega
            · tactic =>
                have hpos4 : pos.toNat + 4 ≤ stepWords.toNat := by bv_omega
                have hnp_off : (stepOff + (pos + 2) * 4).toNat =
                    stepOff.toNat + (pos.toNat + 2) * 4 := by bv_omega
                have hna_off : (stepOff + (pos + 3) * 4).toNat =
                    stepOff.toNat + (pos.toNat + 3) * 4 := by bv_omega
                have hnp_m :
                    ((stepOff.toNat +
                      (pos.toNat + BitVec.toNat (2 : BitVec 64)) % 2 ^ 64 *
                        BitVec.toNat (4 : BitVec 64)) % 2 ^ 64) =
                    stepOff.toNat + (pos.toNat + 2) * 4 := by bv_omega
                have hna_m :
                    ((stepOff.toNat +
                      (pos.toNat + BitVec.toNat (3 : BitVec 64)) % 2 ^ 64 *
                        BitVec.toNat (4 : BitVec 64)) % 2 ^ 64) =
                    stepOff.toNat + (pos.toNat + 3) * 4 := by bv_omega
                have hnp_le : (rd32Bs bs (stepOff.toNat + (pos.toNat + 2) * 4)).toNat ≤
                    stepWords.toNat := by
                  have h1 : ¬stepWords.toNat <
                      (rd32Bv64 bs ((stepOff.toNat +
                        (pos.toNat + BitVec.toNat (2 : BitVec 64)) % 2 ^ 64 *
                          BitVec.toNat (4 : BitVec 64)) % 2 ^ 64)).toNat := by assumption
                  rw [hnp_m, rd32Bv64_toNat] at h1; omega
                have hna_le : (rd32Bs bs (stepOff.toNat + (pos.toNat + 3) * 4)).toNat ≤
                    stepWords.toNat := by
                  have h1 : ¬stepWords.toNat <
                      (rd32Bv64 bs ((stepOff.toNat +
                        (pos.toNat + BitVec.toNat (3 : BitVec 64)) % 2 ^ 64 *
                          BitVec.toNat (4 : BitVec 64)) % 2 ^ 64)).toNat := by assumption
                  rw [hna_m, rd32Bv64_toNat] at h1; omega
                have hsum_le : pos.toNat + 4 +
                    (rd32Bs bs (stepOff.toNat + (pos.toNat + 2) * 4)).toNat +
                    (rd32Bs bs (stepOff.toNat + (pos.toNat + 3) * 4)).toNat ≤
                    stepWords.toNat := by
                  have h1 : ¬stepWords.toNat <
                      (pos.toNat + BitVec.toNat (4 : BitVec 64) +
                        (rd32Bv64 bs ((stepOff.toNat +
                          (pos.toNat + BitVec.toNat (2 : BitVec 64)) % 2 ^ 64 *
                            BitVec.toNat (4 : BitVec 64)) % 2 ^ 64)).toNat +
                        (rd32Bv64 bs ((stepOff.toNat +
                          (pos.toNat + BitVec.toNat (3 : BitVec 64)) % 2 ^ 64 *
                            BitVec.toNat (4 : BitVec 64)) % 2 ^ 64)).toNat) %
                        2 ^ 64 := by assumption
                  rw [hnp_m, hna_m, rd32Bv64_toNat, rd32Bv64_toNat] at h1
                  have h4 : (4 : BitVec 64).toNat = 4 := rfl
                  rw [h4] at h1
                  have hlt64 : pos.toNat + 4 +
                      (rd32Bs bs (stepOff.toNat + (pos.toNat + 2) * 4)).toNat +
                      (rd32Bs bs (stepOff.toNat + (pos.toNat + 3) * 4)).toNat < 2 ^ 64 := by omega
                  rw [Nat.mod_eq_of_lt hlt64] at h1; omega
                have hs_lt : s.toNat < targetIdx.toNat := by bv_omega
                have hs1 : (s + 1).toNat = s.toNat + 1 := by bv_omega
                have hpos1 : (pos + 4 + rd32Bv64 bs (stepOff + (pos + 2) * 4).toNat +
                    rd32Bv64 bs (stepOff + (pos + 3) * 4).toNat).toNat =
                    pos.toNat + 4 + (rd32Bs bs (stepOff.toNat + (pos.toNat + 2) * 4)).toNat +
                    (rd32Bs bs (stepOff.toNat + (pos.toNat + 3) * 4)).toNat := by
                  rw [hnp_off, hna_off]
                  have h1 := rd32Bv64_toNat bs (stepOff.toNat + (pos.toNat + 2) * 4)
                  have h2 := rd32Bv64_toNat bs (stepOff.toNat + (pos.toNat + 3) * 4)
                  bv_omega
                refine ⟨rfl, by omega, by omega, ?_⟩
                rw [hs1, hpos1]
                have hsub : targetIdx.toNat - s.toNat =
                    (targetIdx.toNat - (s.toNat + 1)) + 1 := by omega
                rw [hsub, stepWordOffAux] at hstep
                exact hstep
          · tactic => intro h0; exact absurd rfl h0
          · tactic =>
              have hseq : s.toNat = targetIdx.toNat := by bv_omega
              have hpos4 : pos.toNat + 4 ≤ stepWords.toNat := by bv_omega
              rw [hseq, Nat.sub_self, stepWordOffAux] at hstep
              intro _
              refine ⟨pos.toNat, hstep, hpos4, ?_⟩
              apply BitVec.eq_of_toNat_eq
              have hlt : stepOff.toNat + 4 * pos.toNat < 2 ^ 64 := by omega
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
              bv_omega

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
