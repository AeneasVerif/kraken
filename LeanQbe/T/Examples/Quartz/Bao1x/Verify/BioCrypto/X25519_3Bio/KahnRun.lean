/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.KahnStream

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective

/-! ## 1. Closed-Form Non-Local Index Evaluators for Ladder & SafeGCD Rounds -/

private theorem c0NlLr_take_indep :
    ∀ (f : FifoId) (c : Fin 60),
      ((c0NlLadderRound 2).take c.1).count (.push f) =
        ((c0NlLadderRound 1).take c.1).count (.push f) ∧
      ((c0NlLadderRound 2).take c.1).count (.pop f) =
        ((c0NlLadderRound 1).take c.1).count (.pop f) := by
  decide

private theorem c2NlLr_take_indep :
    ∀ (f : FifoId) (c : Fin 50),
      ((c2NlLadderRound 2).take c.1).count (.push f) =
        ((c2NlLadderRound 1).take c.1).count (.push f) ∧
      ((c2NlLadderRound 2).take c.1).count (.pop f) =
        ((c2NlLadderRound 1).take c.1).count (.pop f) := by
  decide

private def c0LrCount (r : Nat) : CommTag → Nat
  | .push 1 => 25 * r
  | .push 2 => 9 * r
  | .push 3 => 8 * r
  | .pop 0 => 16 * r
  | _ => 0

private def c2LrCount (r : Nat) : CommTag → Nat
  | .push 3 => 16 * r
  | .pop 2 => 33 * r
  | _ => 0

private def sgField (s : SgFullRoundData) : Nat → W32
  | 0 => s.u | 1 => s.v | 2 => s.q | _ => s.r

private theorem c0NlCnt_lr (x : CommTag) {r c : Nat} (hr : r < 255) (hc : c < 60)
    (hx : ∀ (f : FifoId), x = .push f ∨ x = .pop f →
      ((c0NlLadderRound (ladderEvFin3 r)).take c).count x =
        ((c0NlLadderRound 1).take c).count x)
    (hfp : (∃ f, x = .push f) ∨ (∃ f, x = .pop f)) :
    c0NlCnt x (34 + 60 * r + c) =
      c0NlStageA.count x + c0NlStageBInit.count x + c0LrCount r x +
        ((c0NlLadderRound 1).take c).count x := by
  have hInd : ((c0NlLadderRound (ladderEvFin3 r)).take c).count x =
      ((c0NlLadderRound 1).take c).count x := by
    rcases hfp with ⟨f, rfl⟩ | ⟨f, rfl⟩
    · exact hx f (Or.inl rfl)
    · exact hx f (Or.inr rfl)
  clear hx
  unfold c0NlCnt
  by_cases h0 : 34 + 60 * r + c = 34
  · have hr0 : r = 0 := by omega
    have hc0 : c = 0 := by omega
    subst hr0
    subst hc0
    have h1 : ¬(34 ≤ 17) := by omega
    have h2 : (34 : Nat) ≤ 34 := Nat.le_refl _
    have hT : c0NlStageBInit.take 17 = c0NlStageBInit := by decide
    simp only [h1, h2, ↓reduceIte, show 34 - 17 = 17 by omega, hT, List.take_zero, List.count_nil]
    rcases hfp with ⟨f, rfl⟩ | ⟨f, rfl⟩
    · rcases f with ⟨_ | _ | _ | _ | _, hf⟩ <;> try omega
      all_goals simp [c0LrCount]
    · rcases f with ⟨_ | _ | _ | _ | _, hf⟩ <;> try omega
      all_goals simp [c0LrCount]
  · have h1 : ¬(34 + 60 * r + c ≤ 17) := by omega
    have h2 : ¬(34 + 60 * r + c ≤ 34) := by omega
    have h3 : 34 + 60 * r + c ≤ 15334 := by omega
    have hdiv : (34 + 60 * r + c - 34) / 60 = r := by omega
    have hmod : (34 + 60 * r + c - 34) % 60 = c := by omega
    simp only [h1, h2, h3, hdiv, hmod, hr, ↓reduceIte, hInd]
    rcases hfp with ⟨f, rfl⟩ | ⟨f, rfl⟩
    · rcases f with ⟨_ | _ | _ | _ | _, hf⟩ <;> try omega
      all_goals simp [c0LrCount, Nat.add_assoc]
    · rcases f with ⟨_ | _ | _ | _ | _, hf⟩ <;> try omega
      all_goals simp [c0LrCount, Nat.add_assoc]

private theorem c0_nlPush1_lr {r c : Nat} (hr : r < 255) (hc : c < 60) :
    nlPushIdx 0 1 (34 + 60 * r + c) =
      16 + 25 * r + ((c0NlLadderRound 1).take c).count (.push 1) := by
  have hlt : 34 + 60 * r + c < 15360 := by omega
  have hind : ∀ f, CommTag.push 1 = .push f ∨ CommTag.push 1 = .pop f →
      ((c0NlLadderRound (ladderEvFin3 r)).take c).count (.push 1) =
        ((c0NlLadderRound 1).take c).count (.push 1) := fun _ _ => by
    unfold ladderEvFin3
    split
    · rfl
    · exact (c0NlLr_take_indep 1 ⟨c, hc⟩).1
  have hCnt := c0NlCnt_lr (.push 1) hr hc hind (Or.inl ⟨1, rfl⟩)
  change (if 34 + 60 * r + c < 15360 then 8 else 9) + c0NlCnt (.push 1) (34 + 60 * r + c) = _
  simp only [hlt, ↓reduceIte, hCnt]
  have ha : c0NlStageA.count (.push 1) = 0 := by decide
  have hb : c0NlStageBInit.count (.push 1) = 8 := by decide
  have hc0 : c0LrCount r (.push 1) = 25 * r := rfl
  rw [ha, hb, hc0]
  omega

private theorem c0_nlPush2_lr {r c : Nat} (hr : r < 255) (hc : c < 60) :
    nlPushIdx 0 2 (34 + 60 * r + c) =
      (if c < 33 then 24 * r else 24 * r + 16) + 8 + 9 * r +
        ((c0NlLadderRound 1).take c).count (.push 2) := by
  have h1 : ¬(34 + 60 * r + c < 34) := by omega
  have h2 : 34 + 60 * r + c < 15334 := by omega
  have hdiv : (34 + 60 * r + c - 34) / 60 = r := by omega
  have hmod : (34 + 60 * r + c - 34) % 60 = c := by omega
  have hind : ∀ f, CommTag.push 2 = .push f ∨ CommTag.push 2 = .pop f →
      ((c0NlLadderRound (ladderEvFin3 r)).take c).count (.push 2) =
        ((c0NlLadderRound 1).take c).count (.push 2) := fun _ _ => by
    unfold ladderEvFin3
    split
    · rfl
    · exact (c0NlLr_take_indep 2 ⟨c, hc⟩).1
  have hCnt := c0NlCnt_lr (.push 2) hr hc hind (Or.inl ⟨2, rfl⟩)
  change (if 34 + 60 * r + c < 34 then 0
    else if 34 + 60 * r + c < 15334 then
      let r' := (34 + 60 * r + c - 34) / 60
      let q' := (34 + 60 * r + c - 34) % 60
      if q' < 33 then 24 * r' else 24 * r' + 16
    else if 34 + 60 * r + c < 15360 then 6120 else 6206) +
      c0NlCnt (.push 2) (34 + 60 * r + c) = _
  simp only [h1, h2, hdiv, hmod, ↓reduceIte, hCnt, c0LrCount]
  have ha : c0NlStageA.count (.push 2) = 0 := by decide
  have hb : c0NlStageBInit.count (.push 2) = 8 := by decide
  rw [ha, hb]
  omega

private theorem c0_nlPush3_lr {r c : Nat} (hr : r < 255) (hc : c < 60) :
    nlPushIdx 0 3 (34 + 60 * r + c) =
      16 * (r + 1) + 8 * r + ((c0NlLadderRound 1).take c).count (.push 3) := by
  have h2 : 34 + 60 * r + c < 15334 := by omega
  have hdiv : (34 + 60 * r + c - 34) / 60 = r := by omega
  have hind : ∀ f, CommTag.push 3 = .push f ∨ CommTag.push 3 = .pop f →
      ((c0NlLadderRound (ladderEvFin3 r)).take c).count (.push 3) =
        ((c0NlLadderRound 1).take c).count (.push 3) := fun _ _ => by
    unfold ladderEvFin3
    split
    · rfl
    · exact (c0NlLr_take_indep 3 ⟨c, hc⟩).1
  have hCnt := c0NlCnt_lr (.push 3) hr hc hind (Or.inl ⟨3, rfl⟩)
  change (if 34 + 60 * r + c < 15334 then 16 * ((34 + 60 * r + c - 34) / 60 + 1) else 4088) +
    c0NlCnt (.push 3) (34 + 60 * r + c) = _
  simp only [h2, hdiv, ↓reduceIte, hCnt, c0LrCount]
  have ha : c0NlStageA.count (.push 3) = 0 := by decide
  have hb : c0NlStageBInit.count (.push 3) = 0 := by decide
  rw [ha, hb]
  omega

private theorem c0_nlPop0_lr {r c : Nat} (hr : r < 255) (hc : c < 60) :
    nlPopIdx 0 0 (34 + 60 * r + c) =
      8 + 16 * r + ((c0NlLadderRound 1).take c).count (.pop 0) := by
  have hind : ∀ f, CommTag.pop 0 = .push f ∨ CommTag.pop 0 = .pop f →
      ((c0NlLadderRound (ladderEvFin3 r)).take c).count (.pop 0) =
        ((c0NlLadderRound 1).take c).count (.pop 0) := fun _ _ => by
    unfold ladderEvFin3
    split
    · rfl
    · exact (c0NlLr_take_indep 0 ⟨c, hc⟩).2
  have hCnt := c0NlCnt_lr (.pop 0) hr hc hind (Or.inr ⟨0, rfl⟩)
  change c0NlCnt (.pop 0) (34 + 60 * r + c) = _
  rw [hCnt]
  have ha : c0NlStageA.count (.pop 0) = 8 := by decide
  have hb : c0NlStageBInit.count (.pop 0) = 0 := by decide
  have hc0 : c0LrCount r (.pop 0) = 16 * r := rfl
  rw [ha, hb, hc0]

private theorem c0NlCnt_sg {i c : Nat} (hi : i < 19) (hc : c < 6) (x : CommTag) :
    c0NlCnt x (15360 + 6 * i + c) =
      c0NlStageA.count x + (c0NlStageBInit.count x +
      ((match x with
       | .push 1 => 25 * 255 | .push 2 => 9 * 255 | .push 3 => 8 * 255 | .pop 0 => 16 * 255
       | .clrEv 1 => 128 | .clrEv 2 => 127 | .waitEv 1 => 128 | .waitEv 2 => 127 | _ => 0) +
      (c0NlFswSgInit.count x + (i * c0NlSgFull.count x + (c0NlSgFull.take c).count x)))) := by
  unfold c0NlCnt
  by_cases h0 : 15360 + 6 * i + c = 15360
  · have hi0 : i = 0 := by omega
    have hc0 : c = 0 := by omega
    subst hi0
    subst hc0
    have hT : c0NlFswSgInit.take 26 = c0NlFswSgInit := by decide
    simp only [show ¬(15360 ≤ 17) by decide, show ¬(15360 ≤ 34) by decide,
      show ¬(15360 ≤ 15334) by decide, show 15360 ≤ 15360 by decide, ↓reduceIte,
      show 15360 - 15334 = 26 by decide, hT, Nat.zero_mul, Nat.add_zero, List.take_zero,
      List.count_nil]
    rfl
  · have h1 : ¬(15360 + 6 * i + c ≤ 17) := by omega
    have h2 : ¬(15360 + 6 * i + c ≤ 34) := by omega
    have h3 : ¬(15360 + 6 * i + c ≤ 15334) := by omega
    have h4 : ¬(15360 + 6 * i + c ≤ 15360) := by omega
    have h5 : 15360 + 6 * i + c ≤ 15474 := by omega
    have hdiv : (15360 + 6 * i + c - 15360) / 6 = i := by omega
    have hmod : (15360 + 6 * i + c - 15360) % 6 = c := by omega
    simp only [h1, h2, h3, h4, h5, hdiv, hmod, hi, ↓reduceIte]
    rfl

private theorem c1NlCnt_lr (x : CommTag) {r c : Nat} (hr : r < 255) (hc : c < 89) :
    c1NlCnt x (9 + 89 * r + c) =
      c1NlStart.count x + r * c1NlLadderRound.count x + (c1NlLadderRound.take c).count x := by
  unfold c1NlCnt
  by_cases h0 : 9 + 89 * r + c = 9
  · have hr0 : r = 0 := by omega
    have hc0 : c = 0 := by omega
    subst hr0
    subst hc0
    have hT : c1NlStart.take 9 = c1NlStart := by decide
    simp only [Nat.le_refl, ↓reduceIte, hT, Nat.zero_mul, Nat.add_zero, List.take_zero,
      List.count_nil]
  · have h1 : ¬(9 + 89 * r + c ≤ 9) := by omega
    have h2 : 9 + 89 * r + c ≤ 22704 := by omega
    have hdiv : (9 + 89 * r + c - 9) / 89 = r := by omega
    have hmod : (9 + 89 * r + c - 9) % 89 = c := by omega
    simp only [h1, h2, hdiv, hmod, hr, ↓reduceIte]
    omega

private theorem c1NlCnt_sg (x : CommTag) {i c : Nat} (hi : i < 19) (hc : c < 10) :
    c1NlCnt x (22738 + 10 * i + c) =
      c1NlStart.count x + 255 * c1NlLadderRound.count x + c1NlFswSgInit.count x +
        i * c1NlSgFull.count x + (c1NlSgFull.take c).count x := by
  unfold c1NlCnt
  by_cases h0 : 22738 + 10 * i + c = 22738
  · have hi0 : i = 0 := by omega
    have hc0 : c = 0 := by omega
    subst hi0
    subst hc0
    have hT : c1NlFswSgInit.take 34 = c1NlFswSgInit := by decide
    simp only [show ¬(22738 ≤ 9) by decide, show ¬(22738 ≤ 22704) by decide,
      show 22738 ≤ 22738 by decide, ↓reduceIte, show 22738 - 22704 = 34 by decide, hT,
      Nat.zero_mul, Nat.add_zero, List.take_zero, List.count_nil]
    omega
  · have h1 : ¬(22738 + 10 * i + c ≤ 9) := by omega
    have h2 : ¬(22738 + 10 * i + c ≤ 22704) := by omega
    have h3 : ¬(22738 + 10 * i + c ≤ 22738) := by omega
    have h4 : 22738 + 10 * i + c ≤ 22928 := by omega
    have hdiv : (22738 + 10 * i + c - 22738) / 10 = i := by omega
    have hmod : (22738 + 10 * i + c - 22738) % 10 = c := by omega
    simp only [h1, h2, h3, h4, hdiv, hmod, hi, ↓reduceIte]
    omega

private theorem c2NlCnt_lr (x : CommTag) {r c : Nat} (hr : r < 255) (hc : c < 50)
    (hx : ∀ (f : FifoId), x = .push f ∨ x = .pop f →
      ((c2NlLadderRound (ladderEvFin3 r)).take c).count x =
        ((c2NlLadderRound 1).take c).count x)
    (hfp : (∃ f, x = .push f) ∨ (∃ f, x = .pop f)) :
    c2NlCnt x (8 + 50 * r + c) =
      c2NlStart.count x + c2LrCount r x + ((c2NlLadderRound 1).take c).count x := by
  have hInd : ((c2NlLadderRound (ladderEvFin3 r)).take c).count x =
      ((c2NlLadderRound 1).take c).count x := by
    rcases hfp with ⟨f, rfl⟩ | ⟨f, rfl⟩
    · exact hx f (Or.inl rfl)
    · exact hx f (Or.inr rfl)
  clear hx
  unfold c2NlCnt
  by_cases h0 : 8 + 50 * r + c = 8
  · have hr0 : r = 0 := by omega
    have hc0 : c = 0 := by omega
    subst hr0
    subst hc0
    have hT : c2NlStart.take 8 = c2NlStart := by decide
    simp only [Nat.le_refl, ↓reduceIte, hT, List.take_zero, List.count_nil]
    rcases hfp with ⟨f, rfl⟩ | ⟨f, rfl⟩
    · rcases f with ⟨_ | _ | _ | _ | _, hf⟩ <;> try omega
      all_goals simp [c2LrCount]
    · rcases f with ⟨_ | _ | _ | _ | _, hf⟩ <;> try omega
      all_goals simp [c2LrCount]
  · have h1 : ¬(8 + 50 * r + c ≤ 8) := by omega
    have h2 : 8 + 50 * r + c ≤ 12758 := by omega
    have hdiv : (8 + 50 * r + c - 8) / 50 = r := by omega
    have hmod : (8 + 50 * r + c - 8) % 50 = c := by omega
    simp only [h1, h2, hdiv, hmod, hr, ↓reduceIte, hInd]
    rcases hfp with ⟨f, rfl⟩ | ⟨f, rfl⟩
    · rcases f with ⟨_ | _ | _ | _ | _, hf⟩ <;> try omega
      all_goals simp [c2LrCount, Nat.add_assoc]
    · rcases f with ⟨_ | _ | _ | _ | _, hf⟩ <;> try omega
      all_goals simp [c2LrCount, Nat.add_assoc]

private theorem c2NlCnt_sg {p c : Nat} (hp : p < 9) (hc : c < 8) :
    c2NlCnt (.pop 2) (12784 + 8 * p + c) = 8432 + 8 * p + c := by
  unfold c2NlCnt
  by_cases h0 : 12784 + 8 * p + c = 12784
  · have hp0 : p = 0 := by omega
    have hc0 : c = 0 := by omega
    subst hp0
    subst hc0
    decide
  · have h1 : ¬(12784 + 8 * p + c ≤ 8) := by omega
    have h2 : ¬(12784 + 8 * p + c ≤ 12758) := by omega
    have h3 : ¬(12784 + 8 * p + c ≤ 12784) := by omega
    have h4 : 12784 + 8 * p + c ≤ 12856 := by omega
    have hdiv : (12784 + 8 * p + c - 12784) / 8 = p := by omega
    have hmod : (12784 + 8 * p + c - 12784) % 8 = c := by omega
    simp only [h1, h2, h3, h4, hdiv, hmod, hp, ↓reduceIte]
    have hS : c2NlStart.count (.pop 2) = 8 := by decide
    have hF : c2NlFswSgInit.count (.pop 2) = 9 := by decide
    have hP : c2NlSgPairFull.count (.pop 2) = 8 := by decide
    have hTk : (c2NlSgPairFull.take c).count (.pop 2) = c := by
      unfold c2NlSgPairFull
      simp only [List.take_replicate, List.count_replicate, beq_self_eq_true, ↓reduceIte]
      omega
    rw [hS, hF, hP, hTk]
    omega

/-! ## 2. Closed-Form Stream Lookup Helpers -/

private theorem fifo0_lr {kW : List W32} {d : FullExecData} {r j : Nat}
    (hr : r < 255) (hj : j < 16) :
    fifo0Word kW d (8 + 16 * r + j) =
      if j < 8 then (d.rds ⟨r, hr⟩).x3W.getD j 0#32 else rot7Get (d.rds ⟨r, hr⟩).z2New (j - 8) := by
  have h1 : ¬(8 + 16 * r + j < 8) := by omega
  have h2 : 8 + 16 * r + j < 4088 := by omega
  have hdiv : (8 + 16 * r + j - 8) / 16 = r := by omega
  have hmod : (8 + 16 * r + j - 8) % 16 = j := by omega
  unfold fifo0Word
  simp only [h1, h2, hdiv, hmod, ↓reduceIte, ↓reduceDIte]

private theorem fifo1_lr {uW : List W32} {d : FullExecData} {r j : Nat}
    (hr : r < 255) (hj : j < 25) :
    fifo1Word uW d (16 + 25 * r + j) =
      if j = 0 then (d.rds ⟨r, hr⟩).mask
      else if j < 9 then (d.rds ⟨r, hr⟩).x2W.getD (j - 1) 0#32
      else if j < 17 then (d.rds ⟨r, hr⟩).aW.getD (j - 9) 0#32
      else (d.rds ⟨r, hr⟩).t2W.getD (j - 17) 0#32 := by
  have h1 : ¬(16 + 25 * r + j < 8) := by omega
  have h2 : ¬(16 + 25 * r + j < 16) := by omega
  have h3 : 16 + 25 * r + j < 6391 := by omega
  have hdiv : (16 + 25 * r + j - 16) / 25 = r := by omega
  have hmod : (16 + 25 * r + j - 16) % 25 = j := by omega
  unfold fifo1Word
  simp only [h1, h2, h3, hdiv, hmod, ↓reduceIte, ↓reduceDIte]

private theorem fifo2_lr {d : FullExecData} {r j : Nat} (hr : r < 255) (hj : j < 33) :
    fifo2Word d (8 + 33 * r + j) =
      if j = 0 then (d.rds ⟨r, hr⟩).mask
      else if j < 9 then (d.rds ⟨r, hr⟩).x3New.getD (j - 1) 0#32
      else if j < 17 then rot7Get (d.rds ⟨r, hr⟩).z2W (j - 9)
      else if j < 25 then (d.rds ⟨r, hr⟩).bW.getD (j - 17) 0#32
      else rot7Get (d.rds ⟨r, hr⟩).daW (j - 25) := by
  have h1 : ¬(8 + 33 * r + j < 8) := by omega
  have h2 : 8 + 33 * r + j < 8423 := by omega
  have hdiv : (8 + 33 * r + j - 8) / 33 = r := by omega
  have hmod : (8 + 33 * r + j - 8) % 33 = j := by omega
  unfold fifo2Word
  simp only [h1, h2, hdiv, hmod, ↓reduceIte, ↓reduceDIte]

private theorem fifo3_lr {clk0 clk1 : BitVec 30} {d : FullExecData} {r j : Nat}
    (hr : r < 255) (hj : j < 24) :
    fifo3Word clk0 clk1 d (24 * r + j) =
      if j < 8 then rot7Get (d.rds ⟨r, hr⟩).z3W j
      else if j < 16 then rot7Get (d.rds ⟨r, hr⟩).cbW (j - 8)
      else (d.rds ⟨r, hr⟩).eW.getD (j - 16) 0#32 := by
  have h1 : 24 * r + j < 6120 := by omega
  have hdiv : (24 * r + j) / 24 = r := by omega
  have hmod : (24 * r + j) % 24 = j := by omega
  unfold fifo3Word
  simp only [h1, hdiv, hmod, ↓reduceDIte]

private theorem fifo0_sg {kW : List W32} {d : FullExecData} {i j : Nat}
    (hi : i < 19) (hj : j < 4) :
    fifo0Word kW d (4104 + 4 * i + j) = sgField (d.sgFin.sgFull ⟨i, hi⟩) j := by
  have hlo : ¬(4104 + 4 * i + j < 8) ∧ ¬(4104 + 4 * i + j < 4088) ∧
      ¬(4104 + 4 * i + j < 4096) ∧ ¬(4104 + 4 * i + j < 4104) ∧
      4104 + 4 * i + j < 4180 := by omega
  have hdiv : (4104 + 4 * i + j - 4104) / 4 = i := by omega
  have hmod : (4104 + 4 * i + j - 4104) % 4 = j := by omega
  unfold fifo0Word sgField
  simp only [hlo, hdiv, hmod, ↓reduceIte, ↓reduceDIte]
  rfl

private theorem fifo1_sg {uW : List W32} {d : FullExecData} {i j : Nat}
    (hi : i < 19) (hj : j < 2) :
    fifo1Word uW d (6401 + 2 * i + j) =
      if j = 0 then (d.sgFin.sgFull ⟨i, hi⟩).f0' else (d.sgFin.sgFull ⟨i, hi⟩).g0' := by
  have hlo : ¬(6401 + 2 * i + j < 8) ∧ ¬(6401 + 2 * i + j < 16) ∧
      ¬(6401 + 2 * i + j < 6391) ∧ ¬(6401 + 2 * i + j = 6391) ∧
      ¬(6401 + 2 * i + j < 6400) ∧ ¬(6401 + 2 * i + j = 6400) ∧
      6401 + 2 * i + j < 6439 := by omega
  have hdiv : (6401 + 2 * i + j - 6401) / 2 = i := by omega
  have hmod : (6401 + 2 * i + j - 6401) % 2 = j := by omega
  unfold fifo1Word
  simp only [hlo, hdiv, hmod, ↓reduceIte, ↓reduceDIte]

private theorem fifo2_sg {d : FullExecData} {i j : Nat} (hi : i < 19) (hj : j < 4) :
    fifo2Word d (8432 + 4 * i + j) = sgField (d.sgFin.sgFull ⟨i, hi⟩) j := by
  have hlo : ¬(8432 + 4 * i + j < 8) ∧ ¬(8432 + 4 * i + j < 8423) ∧
      ¬(8432 + 4 * i + j = 8423) ∧ ¬(8432 + 4 * i + j < 8432) ∧
      8432 + 4 * i + j < 8508 := by omega
  have hdiv : (8432 + 4 * i + j - 8432) / 4 = i := by omega
  have hmod : (8432 + 4 * i + j - 8432) % 4 = j := by omega
  unfold fifo2Word sgField
  simp only [hlo, hdiv, hmod, ↓reduceIte, ↓reduceDIte]
  rfl

/-! ## 3. Core 0 `NlSegOk` Payload Alignment (`c0_nlOk`) -/

private theorem list8_decomp {ws : List W32} (h : ws.length = 8) :
    ws = [ws.getD 0 0#32, ws.getD 1 0#32, ws.getD 2 0#32, ws.getD 3 0#32,
          ws.getD 4 0#32, ws.getD 5 0#32, ws.getD 6 0#32, ws.getD 7 0#32] := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5,
    _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try simp at h
  rfl

private theorem c0_lr_push1_val {uW : List W32} {d : FullExecData} {kW : List W32}
    {clk0 clk1 : BitVec 30} {r c j : Nat} (hr : r < 255) (hc : c < 60) (hj : j < 25)
    (hcnt : ((c0NlLadderRound 1).take c).count (.push 1) = j) :
    dataStream kW uW clk0 clk1 d 1 (nlPushIdx 0 1 (34 + 60 * r + c)) =
      if j = 0 then (d.rds ⟨r, hr⟩).mask
      else if j < 9 then (d.rds ⟨r, hr⟩).x2W.getD (j - 1) 0#32
      else if j < 17 then (d.rds ⟨r, hr⟩).aW.getD (j - 9) 0#32
      else (d.rds ⟨r, hr⟩).t2W.getD (j - 17) 0#32 := by
  change fifo1Word uW d (nlPushIdx 0 1 (34 + 60 * r + c)) = _
  rw [c0_nlPush1_lr hr hc, hcnt, fifo1_lr hr hj]

private theorem c0_lr_push2_val {uW : List W32} {d : FullExecData} {kW : List W32}
    {clk0 clk1 : BitVec 30} {r c j : Nat} (hr : r < 255) (hc : c < 60) (hj : j < 33)
    (hcnt : (if c < 33 then 0 else 16) + ((c0NlLadderRound 1).take c).count (.push 2) = j) :
    dataStream kW uW clk0 clk1 d 2 (nlPushIdx 0 2 (34 + 60 * r + c)) =
      if j = 0 then (d.rds ⟨r, hr⟩).mask
      else if j < 9 then (d.rds ⟨r, hr⟩).x3New.getD (j - 1) 0#32
      else if j < 17 then rot7Get (d.rds ⟨r, hr⟩).z2W (j - 9)
      else if j < 25 then (d.rds ⟨r, hr⟩).bW.getD (j - 17) 0#32
      else rot7Get (d.rds ⟨r, hr⟩).daW (j - 25) := by
  change fifo2Word d (nlPushIdx 0 2 (34 + 60 * r + c)) = _
  have hIdx : nlPushIdx 0 2 (34 + 60 * r + c) = 8 + 33 * r + j := by
    rw [c0_nlPush2_lr hr hc]
    by_cases hlt : c < 33
    · simp only [hlt, ↓reduceIte] at hcnt ⊢
      omega
    · simp only [hlt, ↓reduceIte] at hcnt ⊢
      omega
  rw [hIdx, fifo2_lr hr hj]

private theorem c0_lr_push3_val {uW : List W32} {d : FullExecData} {kW : List W32}
    {clk0 clk1 : BitVec 30} {r c j : Nat} (hr : r < 255) (hc : c < 60) (hj : j < 8)
    (hcnt : ((c0NlLadderRound 1).take c).count (.push 3) = j) :
    dataStream kW uW clk0 clk1 d 3 (nlPushIdx 0 3 (34 + 60 * r + c)) =
      (d.rds ⟨r, hr⟩).eW.getD j 0#32 := by
  change fifo3Word clk0 clk1 d (nlPushIdx 0 3 (34 + 60 * r + c)) = _
  have hIdx : nlPushIdx 0 3 (34 + 60 * r + c) = 24 * r + (16 + j) := by
    rw [c0_nlPush3_lr hr hc, hcnt]
    omega
  rw [hIdx, fifo3_lr hr (by omega)]
  have hlo : ¬(16 + j < 8) ∧ ¬(16 + j < 16) := by omega
  simp only [hlo, ↓reduceIte, show 16 + j - 16 = j by omega]

private theorem c0_lr_pop0_val {uW : List W32} {d : FullExecData} {kW : List W32}
    {clk0 clk1 : BitVec 30} {r c j : Nat} (hr : r < 255) (hc : c < 60) (hj : j < 16)
    (hcnt : ((c0NlLadderRound 1).take c).count (.pop 0) = j) :
    dataStream kW uW clk0 clk1 d 0 (nlPopIdx 0 0 (34 + 60 * r + c)) =
      if j < 8 then (d.rds ⟨r, hr⟩).x3W.getD j 0#32 else rot7Get (d.rds ⟨r, hr⟩).z2New (j - 8) := by
  change fifo0Word kW d (nlPopIdx 0 0 (34 + 60 * r + c)) = _
  rw [c0_nlPop0_lr hr hc, hcnt, fifo0_lr hr hj]

private theorem evsNl_c0StageA {kW uW : List W32} (hk : kW.length = 8)
    (hu : uW.length = 8) :
    evsNl (c0StageAEvs kW uW) =
      [.pop 0 (kW.getD 0 0#32), .pop 1 (uW.getD 0 0#32), .pop 0 (kW.getD 1 0#32),
       .pop 1 (uW.getD 1 0#32), .pop 0 (kW.getD 2 0#32), .pop 1 (uW.getD 2 0#32),
       .pop 0 (kW.getD 3 0#32), .pop 1 (uW.getD 3 0#32), .pop 0 (kW.getD 4 0#32),
       .pop 1 (uW.getD 4 0#32), .pop 0 (kW.getD 5 0#32), .pop 1 (uW.getD 5 0#32),
       .pop 0 (kW.getD 6 0#32), .pop 1 (uW.getD 6 0#32), .pop 0 (kW.getD 7 0#32),
       .pop 1 (uW.getD 7 0#32), .setEv 1#24] := by
  rw [list8_decomp hk, list8_decomp hu]
  rfl

private theorem evsNl_c0StageBInit (clk0 : BitVec 30) {x1W : List W32}
    (hx : x1W.length = 8) :
    evsNl (c0StageBInitEvs clk0 x1W) =
      [.readClk clk0, .push 1 (x1W.getD 0 0#32), .push 2 (x1W.getD 0 0#32),
       .push 1 (x1W.getD 1 0#32), .push 2 (x1W.getD 1 0#32),
       .push 1 (x1W.getD 2 0#32), .push 2 (x1W.getD 2 0#32),
       .push 1 (x1W.getD 3 0#32), .push 2 (x1W.getD 3 0#32),
       .push 1 (x1W.getD 4 0#32), .push 2 (x1W.getD 4 0#32),
       .push 1 (x1W.getD 5 0#32), .push 2 (x1W.getD 5 0#32),
       .push 1 (x1W.getD 6 0#32), .push 2 (x1W.getD 6 0#32),
       .push 1 (x1W.getD 7 0#32), .push 2 (x1W.getD 7 0#32)] := by
  rw [list8_decomp hx]
  rfl

private theorem c0_lr_waitEv_ok {r : Nat} :
    ladderEvBit r = bitMask32 (mask32ToFin3 (ladderEvBit r)) ∧
    ladderWaitObs r = (nlWaitObs 0 (34 + 60 * r + 42)).zeroExtend 32 := by
  have hdiv : (34 + 60 * r + 42 - 34) / 60 = r := by omega
  unfold ladderEvBit ladderWaitObs nlWaitObs
  simp only [hdiv]
  by_cases hev : r % 2 = 0
  · simp only [hev, ↓reduceIte]
    decide
  · simp only [hev, ↓reduceIte]
    decide

private theorem c0_lr_clrEv_ok {r : Nat} :
    (ladderEvBit r).extractLsb' 0 24 =
      bitMask24 (mask24ToFin3 ((ladderEvBit r).extractLsb' 0 24)) := by
  unfold ladderEvBit
  by_cases hev : r % 2 = 0
  · simp only [hev, ↓reduceIte]
    decide
  · simp only [hev, ↓reduceIte]
    decide

private theorem evsNl_c0LadderRound (r : Nat) (rd : LadderRoundData)
    (hx2 : rd.x2W.length = 8) (hx3 : rd.x3W.length = 8) :
    evsNl (c0LadderRoundEvs rd.mask (ladderEvBit r) (ladderWaitObs r) rd.x2W rd.x3W rd.z2New
      rd.aW rd.bW rd.eW rd.t2W (c0LadderTailKind r)) =
      [.push 1 rd.mask, .pop 0 (rd.x3W.getD 0 0#32), .push 2 rd.mask,
       .push 1 (rd.x2W.getD 0 0#32),
       .push 1 (rd.x2W.getD 1 0#32), .pop 0 (rd.x3W.getD 1 0#32),
       .push 1 (rd.x2W.getD 2 0#32), .pop 0 (rd.x3W.getD 2 0#32),
       .push 1 (rd.x2W.getD 3 0#32), .pop 0 (rd.x3W.getD 3 0#32),
       .push 1 (rd.x2W.getD 4 0#32), .pop 0 (rd.x3W.getD 4 0#32),
       .push 1 (rd.x2W.getD 5 0#32), .pop 0 (rd.x3W.getD 5 0#32),
       .push 1 (rd.x2W.getD 6 0#32), .pop 0 (rd.x3W.getD 6 0#32),
       .push 1 (rd.x2W.getD 7 0#32), .pop 0 (rd.x3W.getD 7 0#32),
       .pop 0 (rd.z2New.getD 7 0#32),
       .pop 0 (rd.z2New.getD 0 0#32), .push 1 (rd.aW.getD 0 0#32),
       .pop 0 (rd.z2New.getD 1 0#32), .push 1 (rd.aW.getD 1 0#32),
       .pop 0 (rd.z2New.getD 2 0#32), .push 1 (rd.aW.getD 2 0#32),
       .pop 0 (rd.z2New.getD 3 0#32), .push 1 (rd.aW.getD 3 0#32),
       .pop 0 (rd.z2New.getD 4 0#32), .push 1 (rd.aW.getD 4 0#32),
       .pop 0 (rd.z2New.getD 5 0#32), .push 1 (rd.aW.getD 5 0#32),
       .pop 0 (rd.z2New.getD 6 0#32), .push 1 (rd.aW.getD 6 0#32),
       .push 2 (rd.bW.getD 0 0#32), .push 2 (rd.bW.getD 1 0#32),
       .push 2 (rd.bW.getD 2 0#32), .push 2 (rd.bW.getD 3 0#32),
       .push 2 (rd.bW.getD 4 0#32), .push 2 (rd.bW.getD 5 0#32),
       .push 2 (rd.bW.getD 6 0#32), .push 2 (rd.bW.getD 7 0#32),
       .push 1 (rd.aW.getD 7 0#32),
       .waitEv (ladderEvBit r) (ladderWaitObs r),
       .clrEv ((ladderEvBit r).extractLsb' 0 24),
       .push 3 (rd.eW.getD 0 0#32), .push 3 (rd.eW.getD 1 0#32),
       .push 3 (rd.eW.getD 2 0#32), .push 3 (rd.eW.getD 3 0#32),
       .push 3 (rd.eW.getD 4 0#32), .push 3 (rd.eW.getD 5 0#32),
       .push 3 (rd.eW.getD 6 0#32), .push 3 (rd.eW.getD 7 0#32),
       .push 1 (rd.t2W.getD 0 0#32), .push 1 (rd.t2W.getD 1 0#32),
       .push 1 (rd.t2W.getD 2 0#32), .push 1 (rd.t2W.getD 3 0#32),
       .push 1 (rd.t2W.getD 4 0#32), .push 1 (rd.t2W.getD 5 0#32),
       .push 1 (rd.t2W.getD 6 0#32), .push 1 (rd.t2W.getD 7 0#32)] := by
  have hLoc : ∀ pcs, evsNl (c0LocEvs pcs) = [] :=
    fun _ => evsNl_of_allLocal (allLocalEvs_map_local _ _)
  have hTail : evsNl (c0LadderTailEvs (c0LadderTailKind r)) = [] := by
    unfold c0LadderTailKind
    split
    · exact hLoc _
    · split <;> exact hLoc _
  have hSqr : evsNl (feSqrRegEvs 0x05b0 0x0494) = [] := evsNl_of_allLocal (allLocal_feSqrRegEvs _ _)
  have hSqr0 : evsNl c0FeSqrEvs = [] := evsNl_of_allLocal allLocal_c0FeSqrEvs
  have hMul0 : evsNl c0FeMulEvs = [] := evsNl_of_allLocal allLocal_c0FeMulEvs
  have hEt2Step : ∀ e, evsNl (et2LoopStepEvs e) = [.push 3 e] := fun _ => by
    unfold et2LoopStepEvs
    simp only [evsNl_append, hLoc, List.nil_append, List.append_nil]
    rfl
  have hEt2Fold : ∀ pc w, evsNl (et2FoldEvs pc w) = [.push 1 w] := fun _ _ => rfl
  have hEt2 : ∀ a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7,
      evsNl (c0FeET2Evs a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7) =
        [.push 3 a0, .push 3 a1, .push 3 a2, .push 3 a3, .push 3 a4, .push 3 a5, .push 3 a6,
         .push 3 a7, .push 1 b0, .push 1 b1, .push 1 b2, .push 1 b3, .push 1 b4, .push 1 b5,
         .push 1 b6, .push 1 b7] := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
    unfold c0FeET2Evs
    simp only [evsNl_append, hLoc, hEt2Step, hEt2Fold, List.nil_append]
    rfl
  have hBa : ∀ pc a b, evsNl (c0BaLimbEvs pc a b) = [.pop 0 a, .push 1 b] := fun _ _ _ => by
    unfold c0BaLimbEvs
    simp only [evsNl_append, hLoc, List.append_nil]
    rfl
  have hP0 : ∀ {a b : List W32}, a.length = 8 → b.length = 8 →
      evsNl (c0P0LoopEvs (a.drop 1) (b.drop 1)) =
        [.push 1 (a.getD 1 0#32), .pop 0 (b.getD 1 0#32),
         .push 1 (a.getD 2 0#32), .pop 0 (b.getD 2 0#32),
         .push 1 (a.getD 3 0#32), .pop 0 (b.getD 3 0#32),
         .push 1 (a.getD 4 0#32), .pop 0 (b.getD 4 0#32),
         .push 1 (a.getD 5 0#32), .pop 0 (b.getD 5 0#32),
         .push 1 (a.getD 6 0#32), .pop 0 (b.getD 6 0#32),
         .push 1 (a.getD 7 0#32), .pop 0 (b.getD 7 0#32)] := fun ha hb => by
    rw [list8_decomp ha, list8_decomp hb]
    simp only [List.drop_succ_cons, List.drop_zero, c0P0LoopEvs, evsNl_append, hLoc,
      List.append_nil]
    rfl
  unfold c0LadderRoundEvs
  simp only [evsNl_append, hLoc, hP0 hx2 hx3, hBa, hSqr, hSqr0, hMul0, hEt2, hTail,
    List.nil_append, List.append_nil]
  rfl

private theorem c0_lr_nlOk {kW uW : List W32} {clk0 clk1 : BitVec 30} {d : FullExecData}
    (r : Fin 255) (hx2 : (d.rds r).x2W.length = 8) (hx3 : (d.rds r).x3W.length = 8) :
    NlSegOk (NlEvOk (dataStream kW uW clk0 clk1 d) clk0 clk1 0) (34 + r.1 * 60)
      (evsNl (c0LadderRoundEvs (d.rds r).mask (ladderEvBit r.1) (ladderWaitObs r.1) (d.rds r).x2W
        (d.rds r).x3W (d.rds r).z2New (d.rds r).aW (d.rds r).bW (d.rds r).eW (d.rds r).t2W
        (c0LadderTailKind r.1))) := by
  rw [evsNl_c0LadderRound r.1 (d.rds r) hx2 hx3, Nat.mul_comm r.1 60]
  have hr := r.2
  have p1 : ∀ (c j : Nat) (hc : c < 60) (hj : j < 25),
      ((c0NlLadderRound 1).take c).count (.push 1) = j →
      dataStream kW uW clk0 clk1 d 1 (nlPushIdx 0 1 (34 + (60 * r.1 + c))) =
        if j = 0 then (d.rds r).mask
        else if j < 9 then (d.rds r).x2W.getD (j - 1) 0#32
        else if j < 17 then (d.rds r).aW.getD (j - 9) 0#32
        else (d.rds r).t2W.getD (j - 17) 0#32 :=
    fun c j hc hj hcnt => by rw [← Nat.add_assoc]; exact c0_lr_push1_val hr hc hj hcnt
  have p2 : ∀ (c j : Nat) (hc : c < 60) (hj : j < 33),
      (if c < 33 then 0 else 16) + ((c0NlLadderRound 1).take c).count (.push 2) = j →
      dataStream kW uW clk0 clk1 d 2 (nlPushIdx 0 2 (34 + (60 * r.1 + c))) =
        if j = 0 then (d.rds r).mask
        else if j < 9 then (d.rds r).x3New.getD (j - 1) 0#32
        else if j < 17 then rot7Get (d.rds r).z2W (j - 9)
        else if j < 25 then (d.rds r).bW.getD (j - 17) 0#32
        else rot7Get (d.rds r).daW (j - 25) :=
    fun c j hc hj hcnt => by rw [← Nat.add_assoc]; exact c0_lr_push2_val hr hc hj hcnt
  have p3 : ∀ (c j : Nat) (hc : c < 60) (hj : j < 8),
      ((c0NlLadderRound 1).take c).count (.push 3) = j →
      dataStream kW uW clk0 clk1 d 3 (nlPushIdx 0 3 (34 + (60 * r.1 + c))) =
        (d.rds r).eW.getD j 0#32 :=
    fun c j hc hj hcnt => by rw [← Nat.add_assoc]; exact c0_lr_push3_val hr hc hj hcnt
  have r0 : ∀ (c j : Nat) (hc : c < 60) (hj : j < 16),
      ((c0NlLadderRound 1).take c).count (.pop 0) = j →
      dataStream kW uW clk0 clk1 d 0 (nlPopIdx 0 0 (34 + (60 * r.1 + c))) =
        if j < 8 then (d.rds r).x3W.getD j 0#32 else rot7Get (d.rds r).z2New (j - 8) :=
    fun c j hc hj hcnt => by rw [← Nat.add_assoc]; exact c0_lr_pop0_val hr hc hj hcnt
  have h12 : (1 : Nat) + 1 = 2 := rfl
  have h13 : (1 : Nat) + 2 = 3 := rfl
  have h14 : (1 : Nat) + 3 = 4 := rfl
  have h15 : (1 : Nat) + 4 = 5 := rfl
  simp only [nlSegOk_cons, nlSegOk_nil, NlEvOk, Nat.add_assoc, h12, h13, h14, h15]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact (p1 0 0 (by decide) (by decide) (by decide)).symm
  · exact (r0 1 0 (by decide) (by decide) (by decide)).symm
  · exact (p2 2 0 (by decide) (by decide) (by decide)).symm
  · exact (p1 3 1 (by decide) (by decide) (by decide)).symm
  · exact (p1 4 2 (by decide) (by decide) (by decide)).symm
  · exact (r0 5 1 (by decide) (by decide) (by decide)).symm
  · exact (p1 6 3 (by decide) (by decide) (by decide)).symm
  · exact (r0 7 2 (by decide) (by decide) (by decide)).symm
  · exact (p1 8 4 (by decide) (by decide) (by decide)).symm
  · exact (r0 9 3 (by decide) (by decide) (by decide)).symm
  · exact (p1 10 5 (by decide) (by decide) (by decide)).symm
  · exact (r0 11 4 (by decide) (by decide) (by decide)).symm
  · exact (p1 12 6 (by decide) (by decide) (by decide)).symm
  · exact (r0 13 5 (by decide) (by decide) (by decide)).symm
  · exact (p1 14 7 (by decide) (by decide) (by decide)).symm
  · exact (r0 15 6 (by decide) (by decide) (by decide)).symm
  · exact (p1 16 8 (by decide) (by decide) (by decide)).symm
  · exact (r0 17 7 (by decide) (by decide) (by decide)).symm
  · simpa [rot7Get] using (r0 18 8 (by decide) (by decide) (by decide)).symm
  · simpa [rot7Get] using (r0 19 9 (by decide) (by decide) (by decide)).symm
  · exact (p1 20 9 (by decide) (by decide) (by decide)).symm
  · simpa [rot7Get] using (r0 21 10 (by decide) (by decide) (by decide)).symm
  · exact (p1 22 10 (by decide) (by decide) (by decide)).symm
  · simpa [rot7Get] using (r0 23 11 (by decide) (by decide) (by decide)).symm
  · exact (p1 24 11 (by decide) (by decide) (by decide)).symm
  · simpa [rot7Get] using (r0 25 12 (by decide) (by decide) (by decide)).symm
  · exact (p1 26 12 (by decide) (by decide) (by decide)).symm
  · simpa [rot7Get] using (r0 27 13 (by decide) (by decide) (by decide)).symm
  · exact (p1 28 13 (by decide) (by decide) (by decide)).symm
  · simpa [rot7Get] using (r0 29 14 (by decide) (by decide) (by decide)).symm
  · exact (p1 30 14 (by decide) (by decide) (by decide)).symm
  · simpa [rot7Get] using (r0 31 15 (by decide) (by decide) (by decide)).symm
  · exact (p1 32 15 (by decide) (by decide) (by decide)).symm
  · exact (p2 33 17 (by decide) (by decide) (by decide)).symm
  · exact (p2 34 18 (by decide) (by decide) (by decide)).symm
  · exact (p2 35 19 (by decide) (by decide) (by decide)).symm
  · exact (p2 36 20 (by decide) (by decide) (by decide)).symm
  · exact (p2 37 21 (by decide) (by decide) (by decide)).symm
  · exact (p2 38 22 (by decide) (by decide) (by decide)).symm
  · exact (p2 39 23 (by decide) (by decide) (by decide)).symm
  · exact (p2 40 24 (by decide) (by decide) (by decide)).symm
  · exact (p1 41 16 (by decide) (by decide) (by decide)).symm
  · rw [← Nat.add_assoc]
    exact c0_lr_waitEv_ok
  · exact c0_lr_clrEv_ok
  · exact (p3 44 0 (by decide) (by decide) (by decide)).symm
  · exact (p3 45 1 (by decide) (by decide) (by decide)).symm
  · exact (p3 46 2 (by decide) (by decide) (by decide)).symm
  · exact (p3 47 3 (by decide) (by decide) (by decide)).symm
  · exact (p3 48 4 (by decide) (by decide) (by decide)).symm
  · exact (p3 49 5 (by decide) (by decide) (by decide)).symm
  · exact (p3 50 6 (by decide) (by decide) (by decide)).symm
  · exact (p3 51 7 (by decide) (by decide) (by decide)).symm
  · exact (p1 52 17 (by decide) (by decide) (by decide)).symm
  · exact (p1 53 18 (by decide) (by decide) (by decide)).symm
  · exact (p1 54 19 (by decide) (by decide) (by decide)).symm
  · exact (p1 55 20 (by decide) (by decide) (by decide)).symm
  · exact (p1 56 21 (by decide) (by decide) (by decide)).symm
  · exact (p1 57 22 (by decide) (by decide) (by decide)).symm
  · exact (p1 58 23 (by decide) (by decide) (by decide)).symm
  · exact (p1 59 24 (by decide) (by decide) (by decide)).symm

private theorem sum_replicate_eq (n c : Nat) : (List.replicate n c).sum = n * c := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul]
    omega

private theorem nlSegOk_append_len {P : Nat → CommEvent → Prop} {base n : Nat}
    {a b : List CommEvent} (ha : NlSegOk P base a) (hlen : base + a.length = n)
    (hb : NlSegOk P n b) : NlSegOk P base (a ++ b) :=
  nlSegOk_append ha (hlen ▸ hb)

private theorem nlSegOk_append_ofFn {P : Nat → CommEvent → Prop} {base n L next : Nat}
    {f : Fin n → List CommEvent} {rest : List CommEvent}
    (hlen : ∀ i, (f i).length = L) (hnext : base + n * L = next)
    (hseg : ∀ i, NlSegOk P (base + i.val * L) (f i)) (hrest : NlSegOk P next rest) :
    NlSegOk P base ((List.ofFn f).flatten ++ rest) := by
  refine nlSegOk_append_len (nlSegOk_flatten_ofFn f hlen hseg) ?_ hrest
  rw [List.length_flatten, List.map_ofFn]
  have hEq : List.ofFn (List.length ∘ f) = List.replicate n L := by
    apply List.ext_getElem <;> simp [hlen]
  rw [hEq, sum_replicate_eq, hnext]

private theorem nl_push_idx {s : FifoId → Nat → W32} {cid : Fin 3} {f : FifoId}
    {k idx : Nat} {v : W32} (hi : nlPushIdx cid f k = idx) (hv : s f idx = v) :
    v = s f (nlPushIdx cid f k) := by
  rw [hi, hv]

private theorem nl_pop_idx {s : FifoId → Nat → W32} {cid : Fin 3} {f : FifoId}
    {k idx : Nat} {v : W32} (hi : nlPopIdx cid f k = idx) (hv : s f idx = v) :
    v = s f (nlPopIdx cid f k) := by
  rw [hi, hv]

private theorem c0_sg_nlOk {kW uW : List W32} {clk0 clk1 : BitVec 30} {d : FullExecData}
    (i : Fin 19) :
    NlSegOk (NlEvOk (dataStream kW uW clk0 clk1 d) clk0 clk1 0) (15360 + i.1 * 6)
      (evsNl (c0SgRoundFullEvs (19 - i.1) (d.sgFin.sgFull i).u (d.sgFin.sgFull i).v
        (d.sgFin.sgFull i).q (d.sgFin.sgFull i).r (d.sgFin.sgFull i).f0'
        (d.sgFin.sgFull i).g0')) := by
  have hLoc : ∀ pcs, evsNl (c0LocEvs pcs) = [] :=
    fun _ => evsNl_of_allLocal (allLocalEvs_map_local _ _)
  have hL0 : evsNl c0SgLimb0Evs = [] := evsNl_of_allLocal allLocal_c0SgLimb0Evs
  have hUp : ∀ n, evsNl (c0SgUpdateFgNEvs n) = [] := fun n =>
    evsNl_of_allLocal (allLocal_c0SgUpdateFgNEvs n)
  have hRep : ∀ n, evsNl (List.replicate n (c0LocEvs [0x0eae, 0x0eb0, 0x0eb2, 0x0eb4,
      0x0eb6, 0x0eb8])).flatten = [] := fun n =>
    evsNl_of_allLocal (allLocalEvs_flatten_replicate n (allLocalEvs_map_local _ _))
  have hClamp : ∀ m, evsNl (if m < 8 then c0LocEvs [0x0e7a, 0x0e7c, 0x0e80, 0x0e82, 0x0e84, 0x0e8a]
      else c0LocEvs [0x0e7a, 0x0e7c, 0x0e80, 0x0e82, 0x0e84, 0x0e88, 0x0e8a]) = [] := fun m => by
    split <;> exact hLoc _
  have hEv : evsNl (c0SgRoundFullEvs (19 - i.1) (d.sgFin.sgFull i).u (d.sgFin.sgFull i).v
      (d.sgFin.sgFull i).q (d.sgFin.sgFull i).r (d.sgFin.sgFull i).f0'
      (d.sgFin.sgFull i).g0') =
      [.pop 0 (d.sgFin.sgFull i).u, .pop 0 (d.sgFin.sgFull i).v,
       .pop 0 (d.sgFin.sgFull i).q, .pop 0 (d.sgFin.sgFull i).r,
       .push 1 (d.sgFin.sgFull i).f0', .push 1 (d.sgFin.sgFull i).g0'] := by
    dsimp only [c0SgRoundFullEvs]
    simp only [evsNl_append, hLoc, hL0, hUp, hRep, hClamp, List.append_nil]
    rfl
  rw [hEv, Nat.mul_comm i.1 6]
  have hi := i.2
  have hPop0 : ∀ c (hc : c < 4), nlPopIdx 0 0 (15360 + (6 * i.1 + c)) = 4104 + 4 * i.1 + c := by
    intro c hc
    rw [← Nat.add_assoc]
    change c0NlCnt (.pop 0) (15360 + 6 * i.1 + c) = _
    rw [c0NlCnt_sg hi (by omega) (.pop 0)]
    have hA : c0NlStageA.count (.pop 0) = 8 := by decide
    have hB : c0NlStageBInit.count (.pop 0) = 0 := by decide
    have hF : c0NlFswSgInit.count (.pop 0) = 16 := by decide
    have hS : c0NlSgFull.count (.pop 0) = 4 := by decide
    have hT : (c0NlSgFull.take c).count (.pop 0) = c := by
      have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    rw [hA, hB, hF, hS, hT]
    change 8 + (0 + (16 * 255 + (16 + (i.1 * 4 + c)))) = 4104 + 4 * i.1 + c
    omega
  have hPush1 : ∀ c j (hc : c < 6), c = 4 + j → j < 2 →
      nlPushIdx 0 1 (15360 + (6 * i.1 + c)) = 6401 + 2 * i.1 + j := by
    intro c j hc hcj hj
    rw [← Nat.add_assoc]
    have hge : ¬(15360 + 6 * i.1 + c < 15360) := by omega
    change (if 15360 + 6 * i.1 + c < 15360 then 8 else 9) +
      c0NlCnt (.push 1) (15360 + 6 * i.1 + c) = _
    rw [c0NlCnt_sg hi hc (.push 1)]
    simp only [hge, ↓reduceIte]
    have hA : c0NlStageA.count (.push 1) = 0 := by decide
    have hB : c0NlStageBInit.count (.push 1) = 8 := by decide
    have hF : c0NlFswSgInit.count (.push 1) = 9 := by decide
    have hS : c0NlSgFull.count (.push 1) = 2 := by decide
    have hT : (c0NlSgFull.take c).count (.push 1) = j := by
      subst hcj
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl <;> decide
    rw [hA, hB, hF, hS, hT]
    change 9 + (0 + (8 + (25 * 255 + (9 + (i.1 * 2 + j))))) = 6401 + 2 * i.1 + j
    omega
  have h12 : (1 : Nat) + 1 = 2 := rfl
  have h13 : (1 : Nat) + 2 = 3 := rfl
  have h14 : (1 : Nat) + 3 = 4 := rfl
  have h15 : (1 : Nat) + 4 = 5 := rfl
  simp only [nlSegOk_cons, nlSegOk_nil, NlEvOk, Nat.add_assoc, h12, h13, h14, h15]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · have h0 : nlPopIdx 0 0 (15360 + 6 * i.1) = 4104 + 4 * i.1 + 0 := by
      rw [← Nat.add_zero (6 * i.1)]
      exact hPop0 0 (by decide)
    change _ = fifo0Word kW d (nlPopIdx 0 0 (15360 + 6 * i.1))
    rw [h0, fifo0_sg hi (by decide)]
    rfl
  · change _ = fifo0Word kW d (nlPopIdx 0 0 (15360 + (6 * i.1 + 1)))
    rw [hPop0 1 (by decide), fifo0_sg hi (by decide)]
    rfl
  · change _ = fifo0Word kW d (nlPopIdx 0 0 (15360 + (6 * i.1 + 2)))
    rw [hPop0 2 (by decide), fifo0_sg hi (by decide)]
    rfl
  · change _ = fifo0Word kW d (nlPopIdx 0 0 (15360 + (6 * i.1 + 3)))
    rw [hPop0 3 (by decide), fifo0_sg hi (by decide)]
    rfl
  · change _ = fifo1Word uW d (nlPushIdx 0 1 (15360 + (6 * i.1 + 4)))
    rw [hPush1 4 0 (by decide) rfl (by decide), fifo1_sg hi (by decide)]
    rfl
  · change _ = fifo1Word uW d (nlPushIdx 0 1 (15360 + (6 * i.1 + 5)))
    rw [hPush1 5 1 (by decide) rfl (by decide), fifo1_sg hi (by decide)]
    rfl

private theorem c0_nlOk {kW uW : List W32} {clk0 clk1 : BitVec 30} {d : FullExecData}
    (hk : kW.length = 8) (hu : uW.length = 8) (hx1 : d.x1W.length = 8)
    (hrds : ∀ i : Fin 255, (d.rds i).x2W.length = 8 ∧ (d.rds i).x3W.length = 8)
    (hsx2 : d.sgFin.x2W.length = 8) (hsx3 : d.sgFin.x3W.length = 8)
    (hsg : d.sgFin.gW.length = 8) (hsz : d.sgFin.zInv.length = 8)
    (hso : d.sgFin.outW.length = 8) :
    NlSegOk (NlEvOk (dataStream kW uW clk0 clk1 d) clk0 clk1 0) 0
      (evsNl (c0StageAEvs kW uW ++ c0StageBEvsOf clk0 d ++ c0StageCEvs clk0 clk1)) := by
  have hLoc : ∀ pcs, evsNl (c0LocEvs pcs) = [] :=
    fun _ => evsNl_of_allLocal (allLocalEvs_map_local _ _)
  unfold c0StageBEvsOf
  simp only [evsNl_append, evsNl_flatten, List.map_ofFn, Function.comp_def, List.append_assoc]
  refine nlSegOk_append_len (n := 17) ?_ (by rw [evsNl_c0StageA hk hu]; rfl) ?_
  · rw [evsNl_c0StageA hk hu]
    simp only [nlSegOk_cons, nlSegOk_nil, NlEvOk]
    exact ⟨nl_pop_idx (idx := 0) (by decide) rfl, nl_pop_idx (idx := 0) (by decide) rfl,
      nl_pop_idx (idx := 1) (by decide) rfl, nl_pop_idx (idx := 1) (by decide) rfl,
      nl_pop_idx (idx := 2) (by decide) rfl, nl_pop_idx (idx := 2) (by decide) rfl,
      nl_pop_idx (idx := 3) (by decide) rfl, nl_pop_idx (idx := 3) (by decide) rfl,
      nl_pop_idx (idx := 4) (by decide) rfl, nl_pop_idx (idx := 4) (by decide) rfl,
      nl_pop_idx (idx := 5) (by decide) rfl, nl_pop_idx (idx := 5) (by decide) rfl,
      nl_pop_idx (idx := 6) (by decide) rfl, nl_pop_idx (idx := 6) (by decide) rfl,
      nl_pop_idx (idx := 7) (by decide) rfl, nl_pop_idx (idx := 7) (by decide) rfl,
      by decide, trivial⟩
  refine nlSegOk_append_len (n := 34) ?_ (by rw [evsNl_c0StageBInit clk0 hx1]; rfl) ?_
  · rw [evsNl_c0StageBInit clk0 hx1]
    simp only [nlSegOk_cons, nlSegOk_nil, NlEvOk]
    exact ⟨⟨rfl, rfl⟩,
      nl_push_idx (idx := 8) (by decide) rfl, nl_push_idx (idx := 0) (by decide) rfl,
      nl_push_idx (idx := 9) (by decide) rfl, nl_push_idx (idx := 1) (by decide) rfl,
      nl_push_idx (idx := 10) (by decide) rfl, nl_push_idx (idx := 2) (by decide) rfl,
      nl_push_idx (idx := 11) (by decide) rfl, nl_push_idx (idx := 3) (by decide) rfl,
      nl_push_idx (idx := 12) (by decide) rfl, nl_push_idx (idx := 4) (by decide) rfl,
      nl_push_idx (idx := 13) (by decide) rfl, nl_push_idx (idx := 5) (by decide) rfl,
      nl_push_idx (idx := 14) (by decide) rfl, nl_push_idx (idx := 6) (by decide) rfl,
      nl_push_idx (idx := 15) (by decide) rfl, nl_push_idx (idx := 7) (by decide) rfl,
      trivial⟩
  refine @nlSegOk_append_ofFn (NlEvOk (dataStream kW uW clk0 clk1 d) clk0 clk1 0) 34 255 60 15334
    _ _ (fun r => by rw [evsNl_c0LadderRound r.1 (d.rds r) (hrds r).1 (hrds r).2]; rfl) rfl
    (fun r => @c0_lr_nlOk kW uW clk0 clk1 d r (hrds r).1 (hrds r).2) ?_
  have hPopF0 : ∀ {ws : List W32}, ws.length = 8 →
      evsNl (c0PopF0Evs ws) =
        [.pop 0 (ws.getD 0 0#32), .pop 0 (ws.getD 1 0#32), .pop 0 (ws.getD 2 0#32),
         .pop 0 (ws.getD 3 0#32), .pop 0 (ws.getD 4 0#32), .pop 0 (ws.getD 5 0#32),
         .pop 0 (ws.getD 6 0#32), .pop 0 (ws.getD 7 0#32)] := fun hw => by
    rw [list8_decomp hw]
    rfl
  have hFswEv : evsNl (c0FinalSwapSgInitEvs d.sgFin.finalMask d.sgFin.x2W d.sgFin.x3W d.sgFin.gW) =
      [.push 1 d.sgFin.finalMask, .pop 0 (d.sgFin.x3W.getD 0 0#32), .push 2 d.sgFin.finalMask,
       .push 1 (d.sgFin.x2W.getD 0 0#32),
       .push 1 (d.sgFin.x2W.getD 1 0#32), .pop 0 (d.sgFin.x3W.getD 1 0#32),
       .push 1 (d.sgFin.x2W.getD 2 0#32), .pop 0 (d.sgFin.x3W.getD 2 0#32),
       .push 1 (d.sgFin.x2W.getD 3 0#32), .pop 0 (d.sgFin.x3W.getD 3 0#32),
       .push 1 (d.sgFin.x2W.getD 4 0#32), .pop 0 (d.sgFin.x3W.getD 4 0#32),
       .push 1 (d.sgFin.x2W.getD 5 0#32), .pop 0 (d.sgFin.x3W.getD 5 0#32),
       .push 1 (d.sgFin.x2W.getD 6 0#32), .pop 0 (d.sgFin.x3W.getD 6 0#32),
       .push 1 (d.sgFin.x2W.getD 7 0#32), .pop 0 (d.sgFin.x3W.getD 7 0#32),
       .pop 0 (d.sgFin.gW.getD 0 0#32), .pop 0 (d.sgFin.gW.getD 1 0#32),
       .pop 0 (d.sgFin.gW.getD 2 0#32), .pop 0 (d.sgFin.gW.getD 3 0#32),
       .pop 0 (d.sgFin.gW.getD 4 0#32), .pop 0 (d.sgFin.gW.getD 5 0#32),
       .pop 0 (d.sgFin.gW.getD 6 0#32), .pop 0 (d.sgFin.gW.getD 7 0#32)] := by
    have hFswL : evsNl (c0FswLoopEvs (d.sgFin.x2W.drop 1) (d.sgFin.x3W.drop 1)) =
        [.push 1 (d.sgFin.x2W.getD 1 0#32), .pop 0 (d.sgFin.x3W.getD 1 0#32),
         .push 1 (d.sgFin.x2W.getD 2 0#32), .pop 0 (d.sgFin.x3W.getD 2 0#32),
         .push 1 (d.sgFin.x2W.getD 3 0#32), .pop 0 (d.sgFin.x3W.getD 3 0#32),
         .push 1 (d.sgFin.x2W.getD 4 0#32), .pop 0 (d.sgFin.x3W.getD 4 0#32),
         .push 1 (d.sgFin.x2W.getD 5 0#32), .pop 0 (d.sgFin.x3W.getD 5 0#32),
         .push 1 (d.sgFin.x2W.getD 6 0#32), .pop 0 (d.sgFin.x3W.getD 6 0#32),
         .push 1 (d.sgFin.x2W.getD 7 0#32), .pop 0 (d.sgFin.x3W.getD 7 0#32)] := by
      rw [list8_decomp hsx2, list8_decomp hsx3]
      simp only [List.drop_succ_cons, List.drop_zero, c0FswLoopEvs, evsNl_append, hLoc,
        List.append_nil]
      rfl
    unfold c0FinalSwapSgInitEvs
    simp only [evsNl_append, hLoc, hFswL, hPopF0 hsg, List.nil_append, List.append_nil]
    rfl
  refine nlSegOk_append_len (n := 15360) ?_ (by rw [hFswEv]; rfl) ?_
  · rw [hFswEv]
    simp only [nlSegOk_cons, nlSegOk_nil, NlEvOk]
    exact ⟨nl_push_idx (idx := 6391) (by decide) rfl, nl_pop_idx (idx := 4088) (by decide) rfl,
      nl_push_idx (idx := 8423) (by decide) rfl, nl_push_idx (idx := 6392) (by decide) rfl,
      nl_push_idx (idx := 6393) (by decide) rfl, nl_pop_idx (idx := 4089) (by decide) rfl,
      nl_push_idx (idx := 6394) (by decide) rfl, nl_pop_idx (idx := 4090) (by decide) rfl,
      nl_push_idx (idx := 6395) (by decide) rfl, nl_pop_idx (idx := 4091) (by decide) rfl,
      nl_push_idx (idx := 6396) (by decide) rfl, nl_pop_idx (idx := 4092) (by decide) rfl,
      nl_push_idx (idx := 6397) (by decide) rfl, nl_pop_idx (idx := 4093) (by decide) rfl,
      nl_push_idx (idx := 6398) (by decide) rfl, nl_pop_idx (idx := 4094) (by decide) rfl,
      nl_push_idx (idx := 6399) (by decide) rfl, nl_pop_idx (idx := 4095) (by decide) rfl,
      nl_pop_idx (idx := 4096) (by decide) rfl, nl_pop_idx (idx := 4097) (by decide) rfl,
      nl_pop_idx (idx := 4098) (by decide) rfl, nl_pop_idx (idx := 4099) (by decide) rfl,
      nl_pop_idx (idx := 4100) (by decide) rfl, nl_pop_idx (idx := 4101) (by decide) rfl,
      nl_pop_idx (idx := 4102) (by decide) rfl, nl_pop_idx (idx := 4103) (by decide) rfl,
      trivial⟩
  refine @nlSegOk_append_ofFn (NlEvOk (dataStream kW uW clk0 clk1 d) clk0 clk1 0) 15360 19 6 15474
    _ _ (fun i => by
      have hL0 : evsNl c0SgLimb0Evs = [] := evsNl_of_allLocal allLocal_c0SgLimb0Evs
      have hUp : ∀ n, evsNl (c0SgUpdateFgNEvs n) = [] := fun n =>
        evsNl_of_allLocal (allLocal_c0SgUpdateFgNEvs n)
      have hRep : ∀ n, evsNl (List.replicate n (c0LocEvs [0x0eae, 0x0eb0, 0x0eb2, 0x0eb4,
          0x0eb6, 0x0eb8])).flatten = [] := fun n =>
        evsNl_of_allLocal (allLocalEvs_flatten_replicate n (allLocalEvs_map_local _ _))
      have hClamp : ∀ m, evsNl (if m < 8 then c0LocEvs [0x0e7a, 0x0e7c, 0x0e80, 0x0e82,
          0x0e84, 0x0e8a] else c0LocEvs [0x0e7a, 0x0e7c, 0x0e80, 0x0e82, 0x0e84, 0x0e88,
          0x0e8a]) = [] := fun m => by split <;> exact hLoc _
      dsimp only [c0SgRoundFullEvs]
      simp only [evsNl_append, hLoc, hL0, hUp, hRep, hClamp, List.append_nil]
      rfl) rfl
    (fun i => @c0_sg_nlOk kW uW clk0 clk1 d i) ?_
  have hSgLastEv : evsNl (c0SgRoundLastEvs d.sgFin.uLast d.sgFin.vLast d.sgFin.fSign) =
      [.pop 0 d.sgFin.uLast, .pop 0 d.sgFin.vLast, .push 2 d.sgFin.fSign] := by
    unfold c0SgRoundLastEvs
    simp only [evsNl_append, hLoc, evsNl_of_allLocal (allLocal_c0SgUpdateFgNEvs 2), List.append_nil]
    rfl
  refine nlSegOk_append_len (n := 15477) ?_ (by rw [hSgLastEv]; rfl) ?_
  · rw [hSgLastEv]
    simp only [nlSegOk_cons, nlSegOk_nil, NlEvOk]
    exact ⟨nl_pop_idx (idx := 4180) (by decide) rfl, nl_pop_idx (idx := 4181) (by decide) rfl,
      nl_push_idx (idx := 8510) (by decide) rfl, trivial⟩
  have hFinEv : evsNl (c0StageBFinishEvs d.sgFin.zInv d.sgFin.outW 0#32) =
      [.pop 0 (d.sgFin.zInv.getD 0 0#32), .pop 0 (d.sgFin.zInv.getD 1 0#32),
       .pop 0 (d.sgFin.zInv.getD 2 0#32), .pop 0 (d.sgFin.zInv.getD 3 0#32),
       .pop 0 (d.sgFin.zInv.getD 4 0#32), .pop 0 (d.sgFin.zInv.getD 5 0#32),
       .pop 0 (d.sgFin.zInv.getD 6 0#32), .pop 0 (d.sgFin.zInv.getD 7 0#32),
       .push 2 (d.sgFin.outW.getD 0 0#32), .push 2 (d.sgFin.outW.getD 1 0#32),
       .push 2 (d.sgFin.outW.getD 2 0#32), .push 2 (d.sgFin.outW.getD 3 0#32),
       .push 2 (d.sgFin.outW.getD 4 0#32), .push 2 (d.sgFin.outW.getD 5 0#32),
       .push 2 (d.sgFin.outW.getD 6 0#32), .push 2 (d.sgFin.outW.getD 7 0#32),
       .pop 0 0#32] := by
    have hOut : evsNl (c0OutLoopEvs d.sgFin.outW) =
        [.push 2 (d.sgFin.outW.getD 0 0#32), .push 2 (d.sgFin.outW.getD 1 0#32),
         .push 2 (d.sgFin.outW.getD 2 0#32), .push 2 (d.sgFin.outW.getD 3 0#32),
         .push 2 (d.sgFin.outW.getD 4 0#32), .push 2 (d.sgFin.outW.getD 5 0#32),
         .push 2 (d.sgFin.outW.getD 6 0#32), .push 2 (d.sgFin.outW.getD 7 0#32)] := by
      rw [list8_decomp hso]
      rfl
    unfold c0StageBFinishEvs
    simp only [evsNl_append, hLoc, hPopF0 hsz, evsNl_of_allLocal allLocal_c0FeMulEvs, hOut,
      List.nil_append, List.append_nil]
    rfl
  refine nlSegOk_append_len (n := 15494) ?_ (by rw [hFinEv]; rfl) ?_
  · rw [hFinEv]
    simp only [nlSegOk_cons, nlSegOk_nil, NlEvOk]
    exact ⟨nl_pop_idx (idx := 4182) (by decide) rfl, nl_pop_idx (idx := 4183) (by decide) rfl,
      nl_pop_idx (idx := 4184) (by decide) rfl, nl_pop_idx (idx := 4185) (by decide) rfl,
      nl_pop_idx (idx := 4186) (by decide) rfl, nl_pop_idx (idx := 4187) (by decide) rfl,
      nl_pop_idx (idx := 4188) (by decide) rfl, nl_pop_idx (idx := 4189) (by decide) rfl,
      nl_push_idx (idx := 8511) (by decide) rfl, nl_push_idx (idx := 8512) (by decide) rfl,
      nl_push_idx (idx := 8513) (by decide) rfl, nl_push_idx (idx := 8514) (by decide) rfl,
      nl_push_idx (idx := 8515) (by decide) rfl, nl_push_idx (idx := 8516) (by decide) rfl,
      nl_push_idx (idx := 8517) (by decide) rfl, nl_push_idx (idx := 8518) (by decide) rfl,
      nl_pop_idx (idx := 4190) (by decide) rfl, trivial⟩
  have hCEv : evsNl (c0StageCEvs clk0 clk1) =
      [.readClk clk1, .push 3 ((((0#2 ++ clk1) - (0#2 ++ clk0)) <<< 2).ushiftRight 2), .halt] := by
    simp only [c0StageCEvs, evsNl, List.map, List.filter, evToTag, bne_self_eq_false]
    rfl
  rw [hCEv]
  simp only [nlSegOk_cons, nlSegOk_nil, NlEvOk]
  exact ⟨⟨rfl, rfl⟩, nl_push_idx (idx := 6128) (by decide) rfl, trivial, trivial⟩

/-! ## 4. Core 1 `NlSegOk` Payload Alignment (`c1_nlOk`) -/

private theorem evsNl_wmac3 (pc : Nat) : evsNl (wmac3Evs pc) = [] :=
  evsNl_of_allLocal (allLocalEvs_map_local _ _)

private theorem evsNl_p1Loop (pc : Nat) : evsNl (p1LoopEvs pc) = [] := by
  have hStep : ∀ p, evsNl (p1StepEvs p) = [] := fun p => by
    unfold p1StepEvs
    rw [evsNl_append, evsNl_of_allLocal (allLocalEvs_map_local _ _), evsNl_wmac3]
    rfl
  have hQuad : ∀ p, evsNl (p1QuadEvs p) = [] := fun p => by
    unfold p1QuadEvs
    simp only [evsNl_append, hStep]
    rfl
  unfold p1LoopEvs
  rw [evsNl_append, hQuad]
  rfl

private theorem evsNl_p2LoopEpi (pc : Nat) : evsNl (p2LoopEpiEvs pc) = [] := by
  have hStep : ∀ p, evsNl (p2StepEvs p) = [] := fun p => by
    unfold p2StepEvs
    rw [evsNl_append, evsNl_of_allLocal (allLocalEvs_map_local _ _), evsNl_wmac3]
    rfl
  have hQuad : ∀ p, evsNl (p2QuadEvs p) = [] := fun p => by
    unfold p2QuadEvs
    simp only [evsNl_append, hStep]
    rfl
  unfold p2LoopEpiEvs
  simp only [evsNl_append, hQuad, evsNl_of_allLocal (allLocalEvs_map_local _ _)]
  rfl

private theorem evsNl_reduce512 (pc : Nat) : evsNl (reduce512Evs pc) = [] :=
  evsNl_of_allLocal (allLocalEvs_map_local _ _)

private theorem evsNl_c1FeMul (a0 a1 a2 a3 a4 a5 a6 a7 : W32) :
    evsNl (c1FeMulEvs a0 a1 a2 a3 a4 a5 a6 a7) =
      [.pop 1 a0, .pop 1 a1, .pop 1 a2, .pop 1 a3, .pop 1 a4, .pop 1 a5, .pop 1 a6, .pop 1 a7] := by
  unfold c1FeMulEvs
  simp only [evsNl_append, evsNl_p1Loop, evsNl_p2LoopEpi, evsNl_reduce512, List.append_nil]
  rfl

private theorem evsNl_c1FeMulBfifo (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : W32) :
    evsNl (c1FeMulBfifoEvs a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7) =
      [.pop 1 a0, .pop 1 a1, .pop 1 a2, .pop 1 a3,
       .pop 3 b0, .pop 3 b1, .pop 3 b2, .pop 3 b3, .pop 3 b4, .pop 3 b5, .pop 3 b6, .pop 3 b7,
       .pop 1 a4, .pop 1 a5, .pop 1 a6, .pop 1 a7] := by
  have hStep : ∀ p b, evsNl (p1BfifoStepEvs p b) = [.pop 3 b] := fun p b => by
    unfold p1BfifoStepEvs
    rw [List.cons_append, evsNl, List.map_cons, List.filter_cons]
    have hRest : evsNl (([4, 8, 12, 16, 18, 20, 24].map fun o =>
        (BitVec.ofNat 32 (p + o), CommEvent.local)) ++ wmac3Evs (p + 28)) = [] := by
      rw [evsNl_append, evsNl_of_allLocal (allLocalEvs_map_local _ _), evsNl_wmac3]
      rfl
    change .pop 3 b :: evsNl (([4, 8, 12, 16, 18, 20, 24].map fun o =>
      (BitVec.ofNat 32 (p + o), CommEvent.local)) ++ wmac3Evs (p + 28)) = [.pop 3 b]
    rw [hRest]
  have hQuad : ∀ p x0 x1 x2 x3, evsNl (p1BfifoQuadEvs p x0 x1 x2 x3) =
      [.pop 3 x0, .pop 3 x1, .pop 3 x2, .pop 3 x3] := fun p x0 x1 x2 x3 => by
    unfold p1BfifoQuadEvs
    simp only [evsNl_append, hStep]
    rfl
  unfold c1FeMulBfifoEvs p1BfifoLoopEvs
  simp only [evsNl_append, hQuad, evsNl_p2LoopEpi, evsNl_reduce512, List.append_nil]
  rfl

private theorem evsNl_c1LadderRound (rd : LadderRoundData) :
    evsNl (c1LadderRoundEvs rd.mask rd.x3W rd.x2W rd.x3New rd.z2W rd.z3W rd.z2New rd.aW rd.daW
      rd.cbW rd.t2W rd.eW) =
      [.pop 1 rd.mask,
       .push 0 (rd.x3W.getD 0 0#32), .pop 1 (rd.x2W.getD 0 0#32), .push 2 (rd.x3New.getD 0 0#32),
       .push 0 (rd.x3W.getD 1 0#32), .pop 1 (rd.x2W.getD 1 0#32), .push 2 (rd.x3New.getD 1 0#32),
       .push 0 (rd.x3W.getD 2 0#32), .pop 1 (rd.x2W.getD 2 0#32), .push 2 (rd.x3New.getD 2 0#32),
       .push 0 (rd.x3W.getD 3 0#32), .pop 1 (rd.x2W.getD 3 0#32), .push 2 (rd.x3New.getD 3 0#32),
       .push 0 (rd.x3W.getD 4 0#32), .pop 1 (rd.x2W.getD 4 0#32), .push 2 (rd.x3New.getD 4 0#32),
       .push 0 (rd.x3W.getD 5 0#32), .pop 1 (rd.x2W.getD 5 0#32), .push 2 (rd.x3New.getD 5 0#32),
       .push 0 (rd.x3W.getD 6 0#32), .pop 1 (rd.x2W.getD 6 0#32), .push 2 (rd.x3New.getD 6 0#32),
       .push 0 (rd.x3W.getD 7 0#32), .pop 1 (rd.x2W.getD 7 0#32), .push 2 (rd.x3New.getD 7 0#32),
       .pop 3 (rd.z3W.getD 7 0#32), .push 2 (rd.z2W.getD 7 0#32), .push 0 (rd.z2New.getD 7 0#32),
       .pop 3 (rd.z3W.getD 0 0#32), .push 2 (rd.z2W.getD 0 0#32), .push 0 (rd.z2New.getD 0 0#32),
       .pop 3 (rd.z3W.getD 1 0#32), .push 2 (rd.z2W.getD 1 0#32), .push 0 (rd.z2New.getD 1 0#32),
       .pop 3 (rd.z3W.getD 2 0#32), .push 2 (rd.z2W.getD 2 0#32), .push 0 (rd.z2New.getD 2 0#32),
       .pop 3 (rd.z3W.getD 3 0#32), .push 2 (rd.z2W.getD 3 0#32), .push 0 (rd.z2New.getD 3 0#32),
       .pop 3 (rd.z3W.getD 4 0#32), .push 2 (rd.z2W.getD 4 0#32), .push 0 (rd.z2New.getD 4 0#32),
       .pop 3 (rd.z3W.getD 5 0#32), .push 2 (rd.z2W.getD 5 0#32), .push 0 (rd.z2New.getD 5 0#32),
       .pop 3 (rd.z3W.getD 6 0#32), .push 2 (rd.z2W.getD 6 0#32), .push 0 (rd.z2New.getD 6 0#32),
       .pop 1 (rd.aW.getD 0 0#32), .pop 1 (rd.aW.getD 1 0#32), .pop 1 (rd.aW.getD 2 0#32),
       .pop 1 (rd.aW.getD 3 0#32), .pop 1 (rd.aW.getD 4 0#32), .pop 1 (rd.aW.getD 5 0#32),
       .pop 1 (rd.aW.getD 6 0#32), .pop 1 (rd.aW.getD 7 0#32),
       .push 2 (rd.daW.getD 7 0#32), .pop 3 (rd.cbW.getD 7 0#32),
       .push 2 (rd.daW.getD 0 0#32), .pop 3 (rd.cbW.getD 0 0#32),
       .push 2 (rd.daW.getD 1 0#32), .pop 3 (rd.cbW.getD 1 0#32),
       .push 2 (rd.daW.getD 2 0#32), .pop 3 (rd.cbW.getD 2 0#32),
       .push 2 (rd.daW.getD 3 0#32), .pop 3 (rd.cbW.getD 3 0#32),
       .push 2 (rd.daW.getD 4 0#32), .pop 3 (rd.cbW.getD 4 0#32),
       .push 2 (rd.daW.getD 5 0#32), .pop 3 (rd.cbW.getD 5 0#32),
       .push 2 (rd.daW.getD 6 0#32), .pop 3 (rd.cbW.getD 6 0#32),
       .pop 1 (rd.t2W.getD 0 0#32), .pop 1 (rd.t2W.getD 1 0#32),
       .pop 1 (rd.t2W.getD 2 0#32), .pop 1 (rd.t2W.getD 3 0#32),
       .pop 3 (rd.eW.getD 0 0#32), .pop 3 (rd.eW.getD 1 0#32),
       .pop 3 (rd.eW.getD 2 0#32), .pop 3 (rd.eW.getD 3 0#32),
       .pop 3 (rd.eW.getD 4 0#32), .pop 3 (rd.eW.getD 5 0#32),
       .pop 3 (rd.eW.getD 6 0#32), .pop 3 (rd.eW.getD 7 0#32),
       .pop 1 (rd.t2W.getD 4 0#32), .pop 1 (rd.t2W.getD 5 0#32),
       .pop 1 (rd.t2W.getD 6 0#32), .pop 1 (rd.t2W.getD 7 0#32)] := by
  have hLoc : ∀ pcs, evsNl (c1LocEvs pcs) = [] :=
    fun _ => evsNl_of_allLocal (allLocalEvs_map_local _ _)
  have hD : evsNl c1DPhaseEvs = [] := evsNl_of_allLocal allLocal_c1DPhaseEvs
  have hSqr : evsNl (feSqrRegEvs 0x0648 0x0544) = [] := evsNl_of_allLocal (allLocal_feSqrRegEvs _ _)
  have hP0x : ∀ pc a b c, evsNl (c1P0xLimbEvs pc a b c) = [.push 0 a, .pop 1 b, .push 2 c] :=
    fun _ _ _ _ => rfl
  have hP0z : ∀ pc a b c, evsNl (c1P0zLimbEvs pc a b c) = [.pop 3 b, .push 2 a, .push 0 c] :=
    fun _ _ _ _ => rfl
  have hDacb : ∀ pc sz a b, evsNl (c1DacbLimbEvs pc sz a b) = [.push 2 a, .pop 3 b] :=
    fun _ _ _ _ => rfl
  have hHead : evsNl [(0x0c28#32, CommEvent.pop 1 rd.mask)] = [.pop 1 rd.mask] := rfl
  have hMid : evsNl [(0x0e18#32, CommEvent.push 2 (rd.daW.getD 7 0#32)), (0x0e1a#32, .local),
      (0x0e1c#32, .pop 3 (rd.cbW.getD 7 0#32))] =
      [.push 2 (rd.daW.getD 7 0#32), .pop 3 (rd.cbW.getD 7 0#32)] := rfl
  unfold c1LadderRoundEvs
  simp only [evsNl_append, hLoc, hD, hSqr, hP0x, hP0z, hDacb, hHead, hMid,
    evsNl_c1FeMul, evsNl_c1FeMulBfifo]
  simp only [List.cons_append, List.nil_append]

private theorem c1_lr_push0_val {kW uW : List W32} {clk0 clk1 : BitVec 30}
    {d : FullExecData} {r c j : Nat} (hr : r < 255) (hc : c < 89) (hj : j < 16)
    (hcnt : (c1NlLadderRound.take c).count (.push 0) = j) :
    dataStream kW uW clk0 clk1 d 0 (nlPushIdx 1 0 (9 + 89 * r + c)) =
      if j < 8 then (d.rds ⟨r, hr⟩).x3W.getD j 0#32 else rot7Get (d.rds ⟨r, hr⟩).z2New (j - 8) := by
  have hIdx : nlPushIdx 1 0 (9 + 89 * r + c) = 8 + 16 * r + j := by
    have hlt : 9 + 89 * r + c < 22738 := by omega
    change 8 + (if 9 + 89 * r + c < 22738 then 0 else 8) + c1NlCnt (.push 0) (9 + 89 * r + c) = _
    rw [c1NlCnt_lr (.push 0) hr hc]
    have ha : c1NlStart.count (.push 0) = 0 := by decide
    have hb : c1NlLadderRound.count (.push 0) = 16 := by decide
    simp only [hlt, ↓reduceIte, ha, hb, hcnt]
    omega
  change fifo0Word kW d (nlPushIdx 1 0 (9 + 89 * r + c)) = _
  rw [hIdx, fifo0_lr hr hj]

private theorem c1_lr_push2_val {kW uW : List W32} {clk0 clk1 : BitVec 30}
    {d : FullExecData} {r c j : Nat} (hr : r < 255) (hc : c < 89) (hj : j < 33)
    (hcnt : (if c < 57 then 1 else 9) + (c1NlLadderRound.take c).count (.push 2) = j) :
    dataStream kW uW clk0 clk1 d 2 (nlPushIdx 1 2 (9 + 89 * r + c)) =
      if j = 0 then (d.rds ⟨r, hr⟩).mask
      else if j < 9 then (d.rds ⟨r, hr⟩).x3New.getD (j - 1) 0#32
      else if j < 17 then rot7Get (d.rds ⟨r, hr⟩).z2W (j - 9)
      else if j < 25 then (d.rds ⟨r, hr⟩).bW.getD (j - 17) 0#32
      else rot7Get (d.rds ⟨r, hr⟩).daW (j - 25) := by
  have hIdx : nlPushIdx 1 2 (9 + 89 * r + c) = 8 + 33 * r + j := by
    have hlt : 9 + 89 * r + c < 22704 := by omega
    have hdiv : (9 + 89 * r + c - 9) / 89 = r := by omega
    have hmod : (9 + 89 * r + c - 9) % 89 = c := by omega
    change (if 9 + 89 * r + c < 22704 then
      let r' := (9 + 89 * r + c - 9) / 89
      let q' := (9 + 89 * r + c - 9) % 89
      if q' < 57 then 8 + 9 * r' + 1 else 8 + 9 * (r' + 1)
      else 2304) + c1NlCnt (.push 2) (9 + 89 * r + c) = _
    rw [c1NlCnt_lr (.push 2) hr hc]
    have ha : c1NlStart.count (.push 2) = 0 := by decide
    have hb : c1NlLadderRound.count (.push 2) = 24 := by decide
    simp only [hlt, hdiv, hmod, ↓reduceIte, ha, hb]
    by_cases h57 : c < 57 <;> simp only [h57, ↓reduceIte] at hcnt ⊢ <;> omega
  change fifo2Word d (nlPushIdx 1 2 (9 + 89 * r + c)) = _
  rw [hIdx, fifo2_lr hr hj]

private theorem c1_lr_pop1_val {kW uW : List W32} {clk0 clk1 : BitVec 30}
    {d : FullExecData} {r c j : Nat} (hr : r < 255) (hc : c < 89) (hj : j < 25)
    (hcnt : (c1NlLadderRound.take c).count (.pop 1) = j) :
    dataStream kW uW clk0 clk1 d 1 (nlPopIdx 1 1 (9 + 89 * r + c)) =
      if j = 0 then (d.rds ⟨r, hr⟩).mask
      else if j < 9 then (d.rds ⟨r, hr⟩).x2W.getD (j - 1) 0#32
      else if j < 17 then (d.rds ⟨r, hr⟩).aW.getD (j - 9) 0#32
      else (d.rds ⟨r, hr⟩).t2W.getD (j - 17) 0#32 := by
  change fifo1Word uW d (8 + c1NlCnt (.pop 1) (9 + 89 * r + c)) = _
  rw [c1NlCnt_lr (.pop 1) hr hc]
  have ha : c1NlStart.count (.pop 1) = 8 := by decide
  have hb : c1NlLadderRound.count (.pop 1) = 25 := by decide
  rw [ha, hb, hcnt, show 8 + (8 + r * 25 + j) = 16 + 25 * r + j by omega, fifo1_lr hr hj]

private theorem c1_lr_pop3_val {kW uW : List W32} {clk0 clk1 : BitVec 30}
    {d : FullExecData} {r c j : Nat} (hr : r < 255) (hc : c < 89) (hj : j < 24)
    (hcnt : (c1NlLadderRound.take c).count (.pop 3) = j) :
    dataStream kW uW clk0 clk1 d 3 (nlPopIdx 1 3 (9 + 89 * r + c)) =
      if j < 8 then rot7Get (d.rds ⟨r, hr⟩).z3W j
      else if j < 16 then rot7Get (d.rds ⟨r, hr⟩).cbW (j - 8)
      else (d.rds ⟨r, hr⟩).eW.getD (j - 16) 0#32 := by
  change fifo3Word clk0 clk1 d (c1NlCnt (.pop 3) (9 + 89 * r + c)) = _
  rw [c1NlCnt_lr (.pop 3) hr hc]
  have ha : c1NlStart.count (.pop 3) = 0 := by decide
  have hb : c1NlLadderRound.count (.pop 3) = 24 := by decide
  rw [ha, hb, hcnt, show 0 + r * 24 + j = 24 * r + j by omega, fifo3_lr hr hj]

private theorem c1_lr_nlOk {kW uW : List W32} {clk0 clk1 : BitVec 30} {d : FullExecData}
    (r : Fin 255) :
    NlSegOk (NlEvOk (dataStream kW uW clk0 clk1 d) clk0 clk1 1) (9 + r.1 * 89)
      (evsNl (c1LadderRoundEvs (d.rds r).mask (d.rds r).x3W (d.rds r).x2W (d.rds r).x3New
        (d.rds r).z2W (d.rds r).z3W (d.rds r).z2New (d.rds r).aW (d.rds r).daW (d.rds r).cbW
        (d.rds r).t2W (d.rds r).eW)) := by
  rw [evsNl_c1LadderRound (d.rds r), Nat.mul_comm r.1 89]
  have hr := r.2
  have p0 : ∀ c j (hc : c < 89) (hj : j < 16), (c1NlLadderRound.take c).count (.push 0) = j →
      (if j < 8 then (d.rds r).x3W.getD j 0#32 else rot7Get (d.rds r).z2New (j - 8)) =
        dataStream kW uW clk0 clk1 d 0 (nlPushIdx 1 0 (9 + (89 * r.1 + c))) :=
    fun c j hc hj h => by rw [← Nat.add_assoc]; exact (c1_lr_push0_val hr hc hj h).symm
  have p2 : ∀ c j (hc : c < 89) (hj : j < 33),
      (if c < 57 then 1 else 9) + (c1NlLadderRound.take c).count (.push 2) = j →
      (if j = 0 then (d.rds r).mask else if j < 9 then (d.rds r).x3New.getD (j - 1) 0#32
       else if j < 17 then rot7Get (d.rds r).z2W (j - 9)
       else if j < 25 then (d.rds r).bW.getD (j - 17) 0#32
       else rot7Get (d.rds r).daW (j - 25)) =
        dataStream kW uW clk0 clk1 d 2 (nlPushIdx 1 2 (9 + (89 * r.1 + c))) :=
    fun c j hc hj h => by rw [← Nat.add_assoc]; exact (c1_lr_push2_val hr hc hj h).symm
  have r1 : ∀ c j (hc : c < 89) (hj : j < 25), (c1NlLadderRound.take c).count (.pop 1) = j →
      (if j = 0 then (d.rds r).mask else if j < 9 then (d.rds r).x2W.getD (j - 1) 0#32
       else if j < 17 then (d.rds r).aW.getD (j - 9) 0#32
       else (d.rds r).t2W.getD (j - 17) 0#32) =
        dataStream kW uW clk0 clk1 d 1 (nlPopIdx 1 1 (9 + (89 * r.1 + c))) :=
    fun c j hc hj h => by rw [← Nat.add_assoc]; exact (c1_lr_pop1_val hr hc hj h).symm
  have r3 : ∀ c j (hc : c < 89) (hj : j < 24), (c1NlLadderRound.take c).count (.pop 3) = j →
      (if j < 8 then rot7Get (d.rds r).z3W j else if j < 16 then rot7Get (d.rds r).cbW (j - 8)
       else (d.rds r).eW.getD (j - 16) 0#32) =
        dataStream kW uW clk0 clk1 d 3 (nlPopIdx 1 3 (9 + (89 * r.1 + c))) :=
    fun c j hc hj h => by rw [← Nat.add_assoc]; exact (c1_lr_pop3_val hr hc hj h).symm
  have h12 : (1 : Nat) + 1 = 2 := rfl
  have h13 : (1 : Nat) + 2 = 3 := rfl
  have h14 : (1 : Nat) + 3 = 4 := rfl
  have h15 : (1 : Nat) + 4 = 5 := rfl
  simp only [nlSegOk_cons, nlSegOk_nil, NlEvOk, Nat.add_assoc, h12, h13, h14, h15]
  exact ⟨by rw [← Nat.add_zero (89 * r.1)]; exact r1 0 0 (by decide) (by decide) (by decide),
    p0 1 0 (by decide) (by decide) (by decide), r1 2 1 (by decide) (by decide) (by decide),
    p2 3 1 (by decide) (by decide) (by decide), p0 4 1 (by decide) (by decide) (by decide),
    r1 5 2 (by decide) (by decide) (by decide), p2 6 2 (by decide) (by decide) (by decide),
    p0 7 2 (by decide) (by decide) (by decide), r1 8 3 (by decide) (by decide) (by decide),
    p2 9 3 (by decide) (by decide) (by decide), p0 10 3 (by decide) (by decide) (by decide),
    r1 11 4 (by decide) (by decide) (by decide), p2 12 4 (by decide) (by decide) (by decide),
    p0 13 4 (by decide) (by decide) (by decide), r1 14 5 (by decide) (by decide) (by decide),
    p2 15 5 (by decide) (by decide) (by decide), p0 16 5 (by decide) (by decide) (by decide),
    r1 17 6 (by decide) (by decide) (by decide), p2 18 6 (by decide) (by decide) (by decide),
    p0 19 6 (by decide) (by decide) (by decide), r1 20 7 (by decide) (by decide) (by decide),
    p2 21 7 (by decide) (by decide) (by decide), p0 22 7 (by decide) (by decide) (by decide),
    r1 23 8 (by decide) (by decide) (by decide), p2 24 8 (by decide) (by decide) (by decide),
    r3 25 0 (by decide) (by decide) (by decide), p2 26 9 (by decide) (by decide) (by decide),
    p0 27 8 (by decide) (by decide) (by decide), r3 28 1 (by decide) (by decide) (by decide),
    p2 29 10 (by decide) (by decide) (by decide), p0 30 9 (by decide) (by decide) (by decide),
    r3 31 2 (by decide) (by decide) (by decide), p2 32 11 (by decide) (by decide) (by decide),
    p0 33 10 (by decide) (by decide) (by decide), r3 34 3 (by decide) (by decide) (by decide),
    p2 35 12 (by decide) (by decide) (by decide), p0 36 11 (by decide) (by decide) (by decide),
    r3 37 4 (by decide) (by decide) (by decide), p2 38 13 (by decide) (by decide) (by decide),
    p0 39 12 (by decide) (by decide) (by decide), r3 40 5 (by decide) (by decide) (by decide),
    p2 41 14 (by decide) (by decide) (by decide), p0 42 13 (by decide) (by decide) (by decide),
    r3 43 6 (by decide) (by decide) (by decide), p2 44 15 (by decide) (by decide) (by decide),
    p0 45 14 (by decide) (by decide) (by decide), r3 46 7 (by decide) (by decide) (by decide),
    p2 47 16 (by decide) (by decide) (by decide), p0 48 15 (by decide) (by decide) (by decide),
    r1 49 9 (by decide) (by decide) (by decide), r1 50 10 (by decide) (by decide) (by decide),
    r1 51 11 (by decide) (by decide) (by decide), r1 52 12 (by decide) (by decide) (by decide),
    r1 53 13 (by decide) (by decide) (by decide), r1 54 14 (by decide) (by decide) (by decide),
    r1 55 15 (by decide) (by decide) (by decide), r1 56 16 (by decide) (by decide) (by decide),
    p2 57 25 (by decide) (by decide) (by decide), r3 58 8 (by decide) (by decide) (by decide),
    p2 59 26 (by decide) (by decide) (by decide), r3 60 9 (by decide) (by decide) (by decide),
    p2 61 27 (by decide) (by decide) (by decide), r3 62 10 (by decide) (by decide) (by decide),
    p2 63 28 (by decide) (by decide) (by decide), r3 64 11 (by decide) (by decide) (by decide),
    p2 65 29 (by decide) (by decide) (by decide), r3 66 12 (by decide) (by decide) (by decide),
    p2 67 30 (by decide) (by decide) (by decide), r3 68 13 (by decide) (by decide) (by decide),
    p2 69 31 (by decide) (by decide) (by decide), r3 70 14 (by decide) (by decide) (by decide),
    p2 71 32 (by decide) (by decide) (by decide), r3 72 15 (by decide) (by decide) (by decide),
    r1 73 17 (by decide) (by decide) (by decide), r1 74 18 (by decide) (by decide) (by decide),
    r1 75 19 (by decide) (by decide) (by decide), r1 76 20 (by decide) (by decide) (by decide),
    r3 77 16 (by decide) (by decide) (by decide), r3 78 17 (by decide) (by decide) (by decide),
    r3 79 18 (by decide) (by decide) (by decide), r3 80 19 (by decide) (by decide) (by decide),
    r3 81 20 (by decide) (by decide) (by decide), r3 82 21 (by decide) (by decide) (by decide),
    r3 83 22 (by decide) (by decide) (by decide), r3 84 23 (by decide) (by decide) (by decide),
    r1 85 21 (by decide) (by decide) (by decide), r1 86 22 (by decide) (by decide) (by decide),
    r1 87 23 (by decide) (by decide) (by decide), r1 88 24 (by decide) (by decide) (by decide),
    trivial⟩

private theorem c1_sg_nlOk {kW uW : List W32} {clk0 clk1 : BitVec 30} {d : FullExecData}
    (i : Fin 19) :
    NlSegOk (NlEvOk (dataStream kW uW clk0 clk1 d) clk0 clk1 1) (22738 + i.1 * 10)
      (evsNl (c1SgRoundFullEvs (d.sgFin.sgFull i).u (d.sgFin.sgFull i).v (d.sgFin.sgFull i).q
        (d.sgFin.sgFull i).r (d.sgFin.sgFull i).f0' (d.sgFin.sgFull i).g0')) := by
  have hLoc : ∀ pcs, evsNl (c1LocEvs pcs) = [] :=
    fun _ => evsNl_of_allLocal (allLocalEvs_map_local _ _)
  have hEv : evsNl (c1SgRoundFullEvs (d.sgFin.sgFull i).u (d.sgFin.sgFull i).v
      (d.sgFin.sgFull i).q (d.sgFin.sgFull i).r (d.sgFin.sgFull i).f0'
      (d.sgFin.sgFull i).g0') =
      [.push 2 (d.sgFin.sgFull i).u, .push 2 (d.sgFin.sgFull i).v,
       .push 0 (d.sgFin.sgFull i).u, .push 0 (d.sgFin.sgFull i).v,
       .push 2 (d.sgFin.sgFull i).q, .push 2 (d.sgFin.sgFull i).r,
       .push 0 (d.sgFin.sgFull i).q, .push 0 (d.sgFin.sgFull i).r,
       .pop 1 (d.sgFin.sgFull i).f0', .pop 1 (d.sgFin.sgFull i).g0'] := by
    unfold c1SgRoundFullEvs
    simp only [evsNl_append, hLoc, evsNl_of_allLocal (allLocal_c1DivstepsNEvs 15), List.nil_append]
    rfl
  rw [hEv, Nat.mul_comm i.1 10]
  have hi := i.2
  have p2 : ∀ c j (hc : c < 10) (hj : j < 4), (c1NlSgFull.take c).count (.push 2) = j →
      sgField (d.sgFin.sgFull i) j =
        dataStream kW uW clk0 clk1 d 2 (nlPushIdx 1 2 (22738 + (10 * i.1 + c))) := by
    intro c j hc hj hcnt
    have hIdx : nlPushIdx 1 2 (22738 + (10 * i.1 + c)) = 8432 + 4 * i.1 + j := by
      rw [← Nat.add_assoc]
      have hge : ¬(22738 + 10 * i.1 + c < 22704) := by omega
      change (if 22738 + 10 * i.1 + c < 22704 then
        let r' := (22738 + 10 * i.1 + c - 9) / 89
        let q' := (22738 + 10 * i.1 + c - 9) % 89
        if q' < 57 then 8 + 9 * r' + 1 else 8 + 9 * (r' + 1)
        else 2304) + c1NlCnt (.push 2) (22738 + 10 * i.1 + c) = _
      rw [c1NlCnt_sg (.push 2) hi hc]
      have ha : c1NlStart.count (.push 2) = 0 := by decide
      have hb : c1NlLadderRound.count (.push 2) = 24 := by decide
      have hf : c1NlFswSgInit.count (.push 2) = 8 := by decide
      have hs : c1NlSgFull.count (.push 2) = 4 := by decide
      simp only [hge, ↓reduceIte, ha, hb, hf, hs, hcnt]
      omega
    change _ = fifo2Word d (nlPushIdx 1 2 (22738 + (10 * i.1 + c)))
    rw [hIdx, fifo2_sg hi hj]
  have p0 : ∀ c j (hc : c < 10) (hj : j < 4), (c1NlSgFull.take c).count (.push 0) = j →
      sgField (d.sgFin.sgFull i) j =
        dataStream kW uW clk0 clk1 d 0 (nlPushIdx 1 0 (22738 + (10 * i.1 + c))) := by
    intro c j hc hj hcnt
    have hIdx : nlPushIdx 1 0 (22738 + (10 * i.1 + c)) = 4104 + 4 * i.1 + j := by
      rw [← Nat.add_assoc]
      have hge : ¬(22738 + 10 * i.1 + c < 22738) := by omega
      change 8 + (if 22738 + 10 * i.1 + c < 22738 then 0 else 8) +
        c1NlCnt (.push 0) (22738 + 10 * i.1 + c) = _
      rw [c1NlCnt_sg (.push 0) hi hc]
      have ha : c1NlStart.count (.push 0) = 0 := by decide
      have hb : c1NlLadderRound.count (.push 0) = 16 := by decide
      have hf : c1NlFswSgInit.count (.push 0) = 8 := by decide
      have hs : c1NlSgFull.count (.push 0) = 4 := by decide
      simp only [hge, ↓reduceIte, ha, hb, hf, hs, hcnt]
      omega
    change _ = fifo0Word kW d (nlPushIdx 1 0 (22738 + (10 * i.1 + c)))
    rw [hIdx, fifo0_sg hi hj]
  have r1 : ∀ c j (hc : c < 10) (hj : j < 2), (c1NlSgFull.take c).count (.pop 1) = j →
      (if j = 0 then (d.sgFin.sgFull i).f0' else (d.sgFin.sgFull i).g0') =
        dataStream kW uW clk0 clk1 d 1 (nlPopIdx 1 1 (22738 + (10 * i.1 + c))) := by
    intro c j hc hj hcnt
    rw [← Nat.add_assoc]
    change _ = fifo1Word uW d (8 + c1NlCnt (.pop 1) (22738 + 10 * i.1 + c))
    rw [c1NlCnt_sg (.pop 1) hi hc]
    have ha : c1NlStart.count (.pop 1) = 8 := by decide
    have hb : c1NlLadderRound.count (.pop 1) = 25 := by decide
    have hf : c1NlFswSgInit.count (.pop 1) = 10 := by decide
    have hs : c1NlSgFull.count (.pop 1) = 2 := by decide
    rw [ha, hb, hf, hs, hcnt,
      show 8 + (8 + 255 * 25 + 10 + i.1 * 2 + j) = 6401 + 2 * i.1 + j by omega, fifo1_sg hi hj]
  have h12 : (1 : Nat) + 1 = 2 := rfl
  have h13 : (1 : Nat) + 2 = 3 := rfl
  have h14 : (1 : Nat) + 3 = 4 := rfl
  have h15 : (1 : Nat) + 4 = 5 := rfl
  simp only [nlSegOk_cons, nlSegOk_nil, NlEvOk, Nat.add_assoc, h12, h13, h14, h15]
  exact ⟨by rw [← Nat.add_zero (10 * i.1)]; exact p2 0 0 (by decide) (by decide) (by decide),
    p2 1 1 (by decide) (by decide) (by decide), p0 2 0 (by decide) (by decide) (by decide),
    p0 3 1 (by decide) (by decide) (by decide), p2 4 2 (by decide) (by decide) (by decide),
    p2 5 3 (by decide) (by decide) (by decide), p0 6 2 (by decide) (by decide) (by decide),
    p0 7 3 (by decide) (by decide) (by decide), r1 8 0 (by decide) (by decide) (by decide),
    r1 9 1 (by decide) (by decide) (by decide), trivial⟩

private theorem c1_nlOk {kW uW : List W32} {clk0 clk1 : BitVec 30} {d : FullExecData}
    (hx1 : d.x1W.length = 8) (hsx3 : d.sgFin.x3W.length = 8) (hsx2 : d.sgFin.x2W.length = 8)
    (hsz3 : d.sgFin.z3W.length = 8) (hsz2 : d.sgFin.z2Fin.length = 8) :
    NlSegOk (NlEvOk (dataStream kW uW clk0 clk1 d) clk0 clk1 1) 0
      (evsNl (c1StartToLoopEvs 1#32 d.x1W ++ c1PostEvsOf d)) := by
  have hLoc : ∀ pcs, evsNl (c1LocEvs pcs) = [] :=
    fun _ => evsNl_of_allLocal (allLocalEvs_map_local _ _)
  unfold c1PostEvsOf
  simp only [evsNl_append, evsNl_flatten, List.map_ofFn, Function.comp_def, List.append_assoc]
  have hStart : evsNl (c1StartToLoopEvs 1#32 d.x1W) =
      [.waitEv 1#32 1#32, .pop 1 (d.x1W.getD 0 0#32), .pop 1 (d.x1W.getD 1 0#32),
       .pop 1 (d.x1W.getD 2 0#32), .pop 1 (d.x1W.getD 3 0#32), .pop 1 (d.x1W.getD 4 0#32),
       .pop 1 (d.x1W.getD 5 0#32), .pop 1 (d.x1W.getD 6 0#32), .pop 1 (d.x1W.getD 7 0#32)] := by
    rw [list8_decomp hx1]
    rfl
  refine nlSegOk_append_len (n := 9) ?_ (by rw [hStart]; rfl) ?_
  · rw [hStart]
    simp only [nlSegOk_cons, nlSegOk_nil, NlEvOk]
    exact ⟨⟨by decide, by decide⟩,
      nl_pop_idx (idx := 8) (by decide) rfl, nl_pop_idx (idx := 9) (by decide) rfl,
      nl_pop_idx (idx := 10) (by decide) rfl, nl_pop_idx (idx := 11) (by decide) rfl,
      nl_pop_idx (idx := 12) (by decide) rfl, nl_pop_idx (idx := 13) (by decide) rfl,
      nl_pop_idx (idx := 14) (by decide) rfl, nl_pop_idx (idx := 15) (by decide) rfl, trivial⟩
  refine @nlSegOk_append_ofFn (NlEvOk (dataStream kW uW clk0 clk1 d) clk0 clk1 1) 9 255 89 22704
    _ _ (fun r => by rw [evsNl_c1LadderRound (d.rds r)]; rfl) rfl
    (fun r => @c1_lr_nlOk kW uW clk0 clk1 d r) ?_
  have hFsw : evsNl (c1FinalSwapEvs d.sgFin.finalMask d.sgFin.x3W d.sgFin.x2W d.sgFin.z3W
      d.sgFin.z2Fin) =
      [.pop 1 d.sgFin.finalMask,
       .push 0 (d.sgFin.x3W.getD 0 0#32), .pop 1 (d.sgFin.x2W.getD 0 0#32),
       .push 0 (d.sgFin.x3W.getD 1 0#32), .pop 1 (d.sgFin.x2W.getD 1 0#32),
       .push 0 (d.sgFin.x3W.getD 2 0#32), .pop 1 (d.sgFin.x2W.getD 2 0#32),
       .push 0 (d.sgFin.x3W.getD 3 0#32), .pop 1 (d.sgFin.x2W.getD 3 0#32),
       .push 0 (d.sgFin.x3W.getD 4 0#32), .pop 1 (d.sgFin.x2W.getD 4 0#32),
       .push 0 (d.sgFin.x3W.getD 5 0#32), .pop 1 (d.sgFin.x2W.getD 5 0#32),
       .push 0 (d.sgFin.x3W.getD 6 0#32), .pop 1 (d.sgFin.x2W.getD 6 0#32),
       .push 0 (d.sgFin.x3W.getD 7 0#32), .pop 1 (d.sgFin.x2W.getD 7 0#32),
       .pop 3 (d.sgFin.z3W.getD 0 0#32), .push 2 (d.sgFin.z2Fin.getD 0 0#32),
       .pop 3 (d.sgFin.z3W.getD 1 0#32), .push 2 (d.sgFin.z2Fin.getD 1 0#32),
       .pop 3 (d.sgFin.z3W.getD 2 0#32), .push 2 (d.sgFin.z2Fin.getD 2 0#32),
       .pop 3 (d.sgFin.z3W.getD 3 0#32), .push 2 (d.sgFin.z2Fin.getD 3 0#32),
       .pop 3 (d.sgFin.z3W.getD 4 0#32), .push 2 (d.sgFin.z2Fin.getD 4 0#32),
       .pop 3 (d.sgFin.z3W.getD 5 0#32), .push 2 (d.sgFin.z2Fin.getD 5 0#32),
       .pop 3 (d.sgFin.z3W.getD 6 0#32), .push 2 (d.sgFin.z2Fin.getD 6 0#32),
       .pop 3 (d.sgFin.z3W.getD 7 0#32), .push 2 (d.sgFin.z2Fin.getD 7 0#32)] := by
    rw [list8_decomp hsx3, list8_decomp hsx2, list8_decomp hsz3, list8_decomp hsz2]
    rfl
  refine nlSegOk_append_len (n := 22737) ?_ (by rw [hFsw]; rfl) ?_
  · rw [hFsw]
    simp only [nlSegOk_cons, nlSegOk_nil, NlEvOk]
    exact ⟨nl_pop_idx (idx := 6391) (by decide) rfl,
      nl_push_idx (idx := 4088) (by decide) rfl, nl_pop_idx (idx := 6392) (by decide) rfl,
      nl_push_idx (idx := 4089) (by decide) rfl, nl_pop_idx (idx := 6393) (by decide) rfl,
      nl_push_idx (idx := 4090) (by decide) rfl, nl_pop_idx (idx := 6394) (by decide) rfl,
      nl_push_idx (idx := 4091) (by decide) rfl, nl_pop_idx (idx := 6395) (by decide) rfl,
      nl_push_idx (idx := 4092) (by decide) rfl, nl_pop_idx (idx := 6396) (by decide) rfl,
      nl_push_idx (idx := 4093) (by decide) rfl, nl_pop_idx (idx := 6397) (by decide) rfl,
      nl_push_idx (idx := 4094) (by decide) rfl, nl_pop_idx (idx := 6398) (by decide) rfl,
      nl_push_idx (idx := 4095) (by decide) rfl, nl_pop_idx (idx := 6399) (by decide) rfl,
      nl_pop_idx (idx := 6120) (by decide) rfl, nl_push_idx (idx := 8424) (by decide) rfl,
      nl_pop_idx (idx := 6121) (by decide) rfl, nl_push_idx (idx := 8425) (by decide) rfl,
      nl_pop_idx (idx := 6122) (by decide) rfl, nl_push_idx (idx := 8426) (by decide) rfl,
      nl_pop_idx (idx := 6123) (by decide) rfl, nl_push_idx (idx := 8427) (by decide) rfl,
      nl_pop_idx (idx := 6124) (by decide) rfl, nl_push_idx (idx := 8428) (by decide) rfl,
      nl_pop_idx (idx := 6125) (by decide) rfl, nl_push_idx (idx := 8429) (by decide) rfl,
      nl_pop_idx (idx := 6126) (by decide) rfl, nl_push_idx (idx := 8430) (by decide) rfl,
      nl_pop_idx (idx := 6127) (by decide) rfl, nl_push_idx (idx := 8431) (by decide) rfl, trivial⟩
  have hSgI : evsNl (c1SgInitEvs (d.sgFin.gW.getD 0 0#32)) =
      [.pop 1 (d.sgFin.gW.getD 0 0#32)] := rfl
  refine nlSegOk_append_len (n := 22738) ?_ (by rw [hSgI]; rfl) ?_
  · rw [hSgI]
    simp only [nlSegOk_cons, nlSegOk_nil, NlEvOk]
    exact ⟨nl_pop_idx (idx := 6400) (by decide) rfl, trivial⟩
  refine @nlSegOk_append_ofFn (NlEvOk (dataStream kW uW clk0 clk1 d) clk0 clk1 1) 22738 19 10 22928
    _ _ (fun i => by
      unfold c1SgRoundFullEvs
      simp only [evsNl_append, hLoc, evsNl_of_allLocal (allLocal_c1DivstepsNEvs 15),
        List.nil_append]
      rfl) rfl
    (fun i => @c1_sg_nlOk kW uW clk0 clk1 d i) ?_
  have hSgL : evsNl (c1SgRoundLastEvs d.sgFin.uLast d.sgFin.vLast) =
      [.push 2 d.sgFin.uLast, .push 2 d.sgFin.vLast,
       .push 0 d.sgFin.uLast, .push 0 d.sgFin.vLast] := by
    unfold c1SgRoundLastEvs
    simp only [evsNl_append, hLoc, evsNl_of_allLocal (allLocal_c1DivstepsNEvs 10), List.nil_append]
    rfl
  rw [hSgL]
  simp only [nlSegOk_cons, nlSegOk_nil, NlEvOk]
  exact ⟨nl_push_idx (idx := 8508) (by decide) rfl, nl_push_idx (idx := 8509) (by decide) rfl,
    nl_push_idx (idx := 4180) (by decide) rfl, nl_push_idx (idx := 4181) (by decide) rfl, trivial⟩

/-! ## 5. Core 2 `NlSegOk` Payload Alignment (`c2_nlOk`) -/

private theorem evsNl_c2FeMul (a0 a1 a2 a3 a4 a5 a6 a7 : W32) :
    evsNl (c2FeMulEvs a0 a1 a2 a3 a4 a5 a6 a7) =
      [.pop 2 a0, .pop 2 a1, .pop 2 a2, .pop 2 a3, .pop 2 a4, .pop 2 a5, .pop 2 a6, .pop 2 a7] := by
  unfold c2FeMulEvs
  simp only [evsNl_append, evsNl_p1Loop, evsNl_p2LoopEpi, evsNl_reduce512, List.append_nil]
  rfl

private theorem evsNl_c2LadderRound (r : Nat) (rd : LadderRoundData) :
    evsNl (c2LadderRoundEvs rd.mask (ladderEvBit r) rd.z3W rd.x3New rd.z2W rd.bW rd.cbW rd.daW) =
      [.pop 2 rd.mask,
       .push 3 (rd.z3W.getD 7 0#32), .push 3 (rd.z3W.getD 0 0#32), .push 3 (rd.z3W.getD 1 0#32),
       .push 3 (rd.z3W.getD 2 0#32), .push 3 (rd.z3W.getD 3 0#32), .push 3 (rd.z3W.getD 4 0#32),
       .push 3 (rd.z3W.getD 5 0#32), .push 3 (rd.z3W.getD 6 0#32),
       .pop 2 (rd.x3New.getD 0 0#32), .pop 2 (rd.x3New.getD 1 0#32),
       .pop 2 (rd.x3New.getD 2 0#32), .pop 2 (rd.x3New.getD 3 0#32),
       .pop 2 (rd.x3New.getD 4 0#32), .pop 2 (rd.x3New.getD 5 0#32),
       .pop 2 (rd.x3New.getD 6 0#32), .pop 2 (rd.x3New.getD 7 0#32),
       .pop 2 (rd.z2W.getD 7 0#32), .pop 2 (rd.z2W.getD 0 0#32), .pop 2 (rd.z2W.getD 1 0#32),
       .pop 2 (rd.z2W.getD 2 0#32), .pop 2 (rd.z2W.getD 3 0#32), .pop 2 (rd.z2W.getD 4 0#32),
       .pop 2 (rd.z2W.getD 5 0#32), .pop 2 (rd.z2W.getD 6 0#32),
       .pop 2 (rd.bW.getD 0 0#32), .pop 2 (rd.bW.getD 1 0#32), .pop 2 (rd.bW.getD 2 0#32),
       .pop 2 (rd.bW.getD 3 0#32), .pop 2 (rd.bW.getD 4 0#32), .pop 2 (rd.bW.getD 5 0#32),
       .pop 2 (rd.bW.getD 6 0#32), .pop 2 (rd.bW.getD 7 0#32),
       .push 3 (rd.cbW.getD 7 0#32), .push 3 (rd.cbW.getD 0 0#32), .push 3 (rd.cbW.getD 1 0#32),
       .push 3 (rd.cbW.getD 2 0#32), .push 3 (rd.cbW.getD 3 0#32), .push 3 (rd.cbW.getD 4 0#32),
       .push 3 (rd.cbW.getD 5 0#32), .push 3 (rd.cbW.getD 6 0#32),
       .setEv ((ladderEvBit r).extractLsb' 0 24),
       .pop 2 (rd.daW.getD 7 0#32), .pop 2 (rd.daW.getD 0 0#32), .pop 2 (rd.daW.getD 1 0#32),
       .pop 2 (rd.daW.getD 2 0#32), .pop 2 (rd.daW.getD 3 0#32), .pop 2 (rd.daW.getD 4 0#32),
       .pop 2 (rd.daW.getD 5 0#32), .pop 2 (rd.daW.getD 6 0#32)] := by
  have hLoc : ∀ pcs, evsNl (c2LocEvs pcs) = [] :=
    fun _ => evsNl_of_allLocal (allLocalEvs_map_local _ _)
  have hSqr : evsNl (feSqrRegEvs 0x04c0 0x03bc) = [] := evsNl_of_allLocal (allLocal_feSqrRegEvs _ _)
  have hMem : evsNl c2FeMulMemEvs = [] := evsNl_of_allLocal allLocal_c2FeMulMemEvs
  have hPz : ∀ ws, evsNl (c2PushZ3Evs ws) =
      [.push 3 (ws.getD 7 0#32), .push 3 (ws.getD 0 0#32), .push 3 (ws.getD 1 0#32),
       .push 3 (ws.getD 2 0#32), .push 3 (ws.getD 3 0#32), .push 3 (ws.getD 4 0#32),
       .push 3 (ws.getD 5 0#32), .push 3 (ws.getD 6 0#32)] := fun _ => rfl
  have hPx : ∀ ws, evsNl (c2PopX3Evs ws) =
      [.pop 2 (ws.getD 0 0#32), .pop 2 (ws.getD 1 0#32), .pop 2 (ws.getD 2 0#32),
       .pop 2 (ws.getD 3 0#32), .pop 2 (ws.getD 4 0#32), .pop 2 (ws.getD 5 0#32),
       .pop 2 (ws.getD 6 0#32), .pop 2 (ws.getD 7 0#32)] := fun _ => rfl
  have hC : ∀ pc w, evsNl (c2CLimbEvs pc w) = [.pop 2 w] := fun _ _ => by
    unfold c2CLimbEvs
    simp only [evsNl_append, hLoc, List.append_nil]
    rfl
  have hCb : ∀ ws, evsNl (c2PushCbEvs ws) =
      [.push 3 (ws.getD 7 0#32), .push 3 (ws.getD 0 0#32), .push 3 (ws.getD 1 0#32),
       .push 3 (ws.getD 2 0#32), .push 3 (ws.getD 3 0#32), .push 3 (ws.getD 4 0#32),
       .push 3 (ws.getD 5 0#32), .push 3 (ws.getD 6 0#32)] := fun _ => rfl
  have hDa : ∀ pc w, evsNl (c2DaCbLimbEvs pc w) = [.pop 2 w] := fun _ _ => by
    unfold c2DaCbLimbEvs
    simp only [evsNl_append, hLoc, List.append_nil]
    rfl
  have hH : evsNl [(0x0a90#32, CommEvent.pop 2 rd.mask)] = [.pop 2 rd.mask] := rfl
  have hZ7 : evsNl [(0x0ad8#32, CommEvent.local), (0x0ada#32, .pop 2 (rd.z2W.getD 7 0#32))] =
      [.pop 2 (rd.z2W.getD 7 0#32)] := rfl
  have hEv : evsNl [(0x0c10#32, CommEvent.local),
      (0x0c12#32, .setEv ((ladderEvBit r).extractLsb' 0 24)), (0x0c14#32, .local),
      (0x0c18#32, .local), (0x0c1a#32, .local), (0x0c1c#32, .pop 2 (rd.daW.getD 7 0#32))] =
      [.setEv ((ladderEvBit r).extractLsb' 0 24), .pop 2 (rd.daW.getD 7 0#32)] := rfl
  unfold c2LadderRoundEvs
  simp only [evsNl_append, hLoc, hSqr, hMem, hPz, hPx, hC, hCb, hDa, hH, hZ7, hEv, evsNl_c2FeMul]
  simp only [List.cons_append, List.nil_append]

private theorem c2_lr_pop2_val {kW uW : List W32} {clk0 clk1 : BitVec 30}
    {d : FullExecData} {r c j : Nat} (hr : r < 255) (hc : c < 50) (hj : j < 33)
    (hcnt : ((c2NlLadderRound 1).take c).count (.pop 2) = j) :
    dataStream kW uW clk0 clk1 d 2 (nlPopIdx 2 2 (8 + 50 * r + c)) =
      if j = 0 then (d.rds ⟨r, hr⟩).mask
      else if j < 9 then (d.rds ⟨r, hr⟩).x3New.getD (j - 1) 0#32
      else if j < 17 then rot7Get (d.rds ⟨r, hr⟩).z2W (j - 9)
      else if j < 25 then (d.rds ⟨r, hr⟩).bW.getD (j - 17) 0#32
      else rot7Get (d.rds ⟨r, hr⟩).daW (j - 25) := by
  have hind : ∀ f, CommTag.pop 2 = .push f ∨ CommTag.pop 2 = .pop f →
      ((c2NlLadderRound (ladderEvFin3 r)).take c).count (.pop 2) =
        ((c2NlLadderRound 1).take c).count (.pop 2) := fun _ _ => by
    unfold ladderEvFin3
    split
    · rfl
    · exact (c2NlLr_take_indep 2 ⟨c, hc⟩).2
  have hIdx : nlPopIdx 2 2 (8 + 50 * r + c) = 8 + 33 * r + j := by
    change c2NlCnt (.pop 2) (8 + 50 * r + c) = _
    rw [c2NlCnt_lr (.pop 2) hr hc hind (Or.inr ⟨2, rfl⟩)]
    have ha : c2NlStart.count (.pop 2) = 8 := by decide
    have hc2 : c2LrCount r (.pop 2) = 33 * r := rfl
    rw [ha, hc2, hcnt]
  change fifo2Word d (nlPopIdx 2 2 (8 + 50 * r + c)) = _
  rw [hIdx, fifo2_lr hr hj]

private theorem c2_lr_push3_val {kW uW : List W32} {clk0 clk1 : BitVec 30}
    {d : FullExecData} {r c j : Nat} (hr : r < 255) (hc : c < 50) (hj : j < 16)
    (hcnt : ((c2NlLadderRound 1).take c).count (.push 3) = j) :
    dataStream kW uW clk0 clk1 d 3 (nlPushIdx 2 3 (8 + 50 * r + c)) =
      if j < 8 then rot7Get (d.rds ⟨r, hr⟩).z3W j else rot7Get (d.rds ⟨r, hr⟩).cbW (j - 8) := by
  have hind : ∀ f, CommTag.push 3 = .push f ∨ CommTag.push 3 = .pop f →
      ((c2NlLadderRound (ladderEvFin3 r)).take c).count (.push 3) =
        ((c2NlLadderRound 1).take c).count (.push 3) := fun _ _ => by
    unfold ladderEvFin3
    split
    · rfl
    · exact (c2NlLr_take_indep 3 ⟨c, hc⟩).1
  have hIdx : nlPushIdx 2 3 (8 + 50 * r + c) = 24 * r + j := by
    have hlt : 8 + 50 * r + c < 12758 := by omega
    have hdiv : (8 + 50 * r + c - 8) / 50 = r := by omega
    change (if 8 + 50 * r + c < 12758 then 8 * ((8 + 50 * r + c - 8) / 50) else 2040) +
      c2NlCnt (.push 3) (8 + 50 * r + c) = _
    rw [c2NlCnt_lr (.push 3) hr hc hind (Or.inl ⟨3, rfl⟩)]
    have ha : c2NlStart.count (.push 3) = 0 := by decide
    have hc2 : c2LrCount r (.push 3) = 16 * r := rfl
    simp only [hlt, hdiv, ↓reduceIte, ha, hc2, hcnt]
    omega
  change fifo3Word clk0 clk1 d (nlPushIdx 2 3 (8 + 50 * r + c)) = _
  rw [hIdx, fifo3_lr hr (by omega)]
  by_cases h8 : j < 8
  · simp only [h8, ↓reduceIte]
  · simp only [h8, hj, ↓reduceIte]

private theorem c2_lr_nlOk {kW uW : List W32} {clk0 clk1 : BitVec 30} {d : FullExecData}
    (r : Fin 255) :
    NlSegOk (NlEvOk (dataStream kW uW clk0 clk1 d) clk0 clk1 2) (8 + r.1 * 50)
      (evsNl (c2LadderRoundEvs (d.rds r).mask (ladderEvBit r.1) (d.rds r).z3W (d.rds r).x3New
        (d.rds r).z2W (d.rds r).bW (d.rds r).cbW (d.rds r).daW)) := by
  rw [evsNl_c2LadderRound r.1 (d.rds r), Nat.mul_comm r.1 50]
  have hr := r.2
  have r2 : ∀ c j (hc : c < 50) (hj : j < 33), ((c2NlLadderRound 1).take c).count (.pop 2) = j →
      (if j = 0 then (d.rds r).mask else if j < 9 then (d.rds r).x3New.getD (j - 1) 0#32
       else if j < 17 then rot7Get (d.rds r).z2W (j - 9)
       else if j < 25 then (d.rds r).bW.getD (j - 17) 0#32
       else rot7Get (d.rds r).daW (j - 25)) =
        dataStream kW uW clk0 clk1 d 2 (nlPopIdx 2 2 (8 + (50 * r.1 + c))) :=
    fun c j hc hj h => by rw [← Nat.add_assoc]; exact (c2_lr_pop2_val hr hc hj h).symm
  have p3 : ∀ c j (hc : c < 50) (hj : j < 16), ((c2NlLadderRound 1).take c).count (.push 3) = j →
      (if j < 8 then rot7Get (d.rds r).z3W j else rot7Get (d.rds r).cbW (j - 8)) =
        dataStream kW uW clk0 clk1 d 3 (nlPushIdx 2 3 (8 + (50 * r.1 + c))) :=
    fun c j hc hj h => by rw [← Nat.add_assoc]; exact (c2_lr_push3_val hr hc hj h).symm
  have h12 : (1 : Nat) + 1 = 2 := rfl
  have h13 : (1 : Nat) + 2 = 3 := rfl
  have h14 : (1 : Nat) + 3 = 4 := rfl
  have h15 : (1 : Nat) + 4 = 5 := rfl
  simp only [nlSegOk_cons, nlSegOk_nil, NlEvOk, Nat.add_assoc, h12, h13, h14, h15]
  exact ⟨by rw [← Nat.add_zero (50 * r.1)]; exact r2 0 0 (by decide) (by decide) (by decide),
    p3 1 0 (by decide) (by decide) (by decide), p3 2 1 (by decide) (by decide) (by decide),
    p3 3 2 (by decide) (by decide) (by decide), p3 4 3 (by decide) (by decide) (by decide),
    p3 5 4 (by decide) (by decide) (by decide), p3 6 5 (by decide) (by decide) (by decide),
    p3 7 6 (by decide) (by decide) (by decide), p3 8 7 (by decide) (by decide) (by decide),
    r2 9 1 (by decide) (by decide) (by decide), r2 10 2 (by decide) (by decide) (by decide),
    r2 11 3 (by decide) (by decide) (by decide), r2 12 4 (by decide) (by decide) (by decide),
    r2 13 5 (by decide) (by decide) (by decide), r2 14 6 (by decide) (by decide) (by decide),
    r2 15 7 (by decide) (by decide) (by decide), r2 16 8 (by decide) (by decide) (by decide),
    r2 17 9 (by decide) (by decide) (by decide), r2 18 10 (by decide) (by decide) (by decide),
    r2 19 11 (by decide) (by decide) (by decide), r2 20 12 (by decide) (by decide) (by decide),
    r2 21 13 (by decide) (by decide) (by decide), r2 22 14 (by decide) (by decide) (by decide),
    r2 23 15 (by decide) (by decide) (by decide), r2 24 16 (by decide) (by decide) (by decide),
    r2 25 17 (by decide) (by decide) (by decide), r2 26 18 (by decide) (by decide) (by decide),
    r2 27 19 (by decide) (by decide) (by decide), r2 28 20 (by decide) (by decide) (by decide),
    r2 29 21 (by decide) (by decide) (by decide), r2 30 22 (by decide) (by decide) (by decide),
    r2 31 23 (by decide) (by decide) (by decide), r2 32 24 (by decide) (by decide) (by decide),
    p3 33 8 (by decide) (by decide) (by decide), p3 34 9 (by decide) (by decide) (by decide),
    p3 35 10 (by decide) (by decide) (by decide), p3 36 11 (by decide) (by decide) (by decide),
    p3 37 12 (by decide) (by decide) (by decide), p3 38 13 (by decide) (by decide) (by decide),
    p3 39 14 (by decide) (by decide) (by decide), p3 40 15 (by decide) (by decide) (by decide),
    c0_lr_clrEv_ok,
    r2 42 25 (by decide) (by decide) (by decide), r2 43 26 (by decide) (by decide) (by decide),
    r2 44 27 (by decide) (by decide) (by decide), r2 45 28 (by decide) (by decide) (by decide),
    r2 46 29 (by decide) (by decide) (by decide), r2 47 30 (by decide) (by decide) (by decide),
    r2 48 31 (by decide) (by decide) (by decide), r2 49 32 (by decide) (by decide) (by decide),
    trivial⟩

private theorem c2_sg_nlOk {kW uW : List W32} {clk0 clk1 : BitVec 30} {d : FullExecData}
    (p : Fin 9) :
    NlSegOk (NlEvOk (dataStream kW uW clk0 clk1 d) clk0 clk1 2) (12784 + p.1 * 8)
      (evsNl (c2SgPairFullEvs
        (d.sgFin.sgFull ⟨2 * p.1, by omega⟩).u (d.sgFin.sgFull ⟨2 * p.1, by omega⟩).v
        (d.sgFin.sgFull ⟨2 * p.1, by omega⟩).q (d.sgFin.sgFull ⟨2 * p.1, by omega⟩).r
        (d.sgFin.sgFull ⟨2 * p.1 + 1, by omega⟩).u (d.sgFin.sgFull ⟨2 * p.1 + 1, by omega⟩).v
        (d.sgFin.sgFull ⟨2 * p.1 + 1, by omega⟩).q
        (d.sgFin.sgFull ⟨2 * p.1 + 1, by omega⟩).r)) := by
  have hLoc : ∀ pcs, evsNl (c2LocEvs pcs) = [] :=
    fun _ => evsNl_of_allLocal (allLocalEvs_map_local _ _)
  have hUp : evsNl c2SgUpdateDeEvs = [] := evsNl_of_allLocal allLocal_c2SgUpdateDeEvs
  have hEv : evsNl (c2SgPairFullEvs
      (d.sgFin.sgFull ⟨2 * p.1, by omega⟩).u (d.sgFin.sgFull ⟨2 * p.1, by omega⟩).v
      (d.sgFin.sgFull ⟨2 * p.1, by omega⟩).q (d.sgFin.sgFull ⟨2 * p.1, by omega⟩).r
      (d.sgFin.sgFull ⟨2 * p.1 + 1, by omega⟩).u (d.sgFin.sgFull ⟨2 * p.1 + 1, by omega⟩).v
      (d.sgFin.sgFull ⟨2 * p.1 + 1, by omega⟩).q (d.sgFin.sgFull ⟨2 * p.1 + 1, by omega⟩).r) =
      [.pop 2 (d.sgFin.sgFull ⟨2 * p.1, by omega⟩).u, .pop 2 (d.sgFin.sgFull ⟨2 * p.1, by omega⟩).v,
       .pop 2 (d.sgFin.sgFull ⟨2 * p.1, by omega⟩).q, .pop 2 (d.sgFin.sgFull ⟨2 * p.1, by omega⟩).r,
       .pop 2 (d.sgFin.sgFull ⟨2 * p.1 + 1, by omega⟩).u,
       .pop 2 (d.sgFin.sgFull ⟨2 * p.1 + 1, by omega⟩).v,
       .pop 2 (d.sgFin.sgFull ⟨2 * p.1 + 1, by omega⟩).q,
       .pop 2 (d.sgFin.sgFull ⟨2 * p.1 + 1, by omega⟩).r] := by
    unfold c2SgPairFullEvs
    simp only [evsNl_append, hLoc, hUp, List.append_nil]
    rfl
  rw [hEv, Nat.mul_comm p.1 8]
  have hp := p.2
  have g0 : ∀ c (hc : c < 4),
      sgField (d.sgFin.sgFull ⟨2 * p.1, by omega⟩) c =
        dataStream kW uW clk0 clk1 d 2 (nlPopIdx 2 2 (12784 + (8 * p.1 + c))) := by
    intro c hc
    have hIdx : nlPopIdx 2 2 (12784 + (8 * p.1 + c)) = 8432 + 4 * (2 * p.1) + c := by
      rw [← Nat.add_assoc]
      change c2NlCnt (.pop 2) (12784 + 8 * p.1 + c) = _
      rw [c2NlCnt_sg hp (by omega)]
      omega
    change _ = fifo2Word d (nlPopIdx 2 2 (12784 + (8 * p.1 + c)))
    rw [hIdx, fifo2_sg (by omega) hc]
  have g1 : ∀ c (hc : c < 4),
      sgField (d.sgFin.sgFull ⟨2 * p.1 + 1, by omega⟩) c =
        dataStream kW uW clk0 clk1 d 2 (nlPopIdx 2 2 (12784 + (8 * p.1 + (4 + c)))) := by
    intro c hc
    have hIdx : nlPopIdx 2 2 (12784 + (8 * p.1 + (4 + c))) = 8432 + 4 * (2 * p.1 + 1) + c := by
      rw [← Nat.add_assoc]
      change c2NlCnt (.pop 2) (12784 + 8 * p.1 + (4 + c)) = _
      rw [c2NlCnt_sg hp (by omega)]
      omega
    change _ = fifo2Word d (nlPopIdx 2 2 (12784 + (8 * p.1 + (4 + c))))
    rw [hIdx, fifo2_sg (by omega) hc]
  have h12 : (1 : Nat) + 1 = 2 := rfl
  have h13 : (1 : Nat) + 2 = 3 := rfl
  have h14 : (1 : Nat) + 3 = 4 := rfl
  have h15 : (1 : Nat) + 4 = 5 := rfl
  simp only [nlSegOk_cons, nlSegOk_nil, NlEvOk, Nat.add_assoc, h12, h13, h14, h15]
  exact ⟨by rw [← Nat.add_zero (8 * p.1)]; exact g0 0 (by decide),
    g0 1 (by decide), g0 2 (by decide), g0 3 (by decide),
    g1 0 (by decide), g1 1 (by decide), g1 2 (by decide), g1 3 (by decide), trivial⟩

private theorem c2_nlOk {kW uW : List W32} {clk0 clk1 : BitVec 30} {d : FullExecData}
    (hx1 : d.x1W.length = 8) (hsz3 : d.sgFin.z3W.length = 8) (hsz2 : d.sgFin.z2Fin.length = 8)
    (hsg : d.sgFin.gW.length = 8) (hsz : d.sgFin.zInv.length = 8)
    (hso : d.sgFin.outW.length = 8) (hsc : d.sgFin.outCanon.length = 8) :
    NlSegOk (NlEvOk (dataStream kW uW clk0 clk1 d) clk0 clk1 2) 0
      (evsNl (c2StartToLoopEvs d.x1W ++ c2PostEvsOf d)) := by
  have hLoc : ∀ pcs, evsNl (c2LocEvs pcs) = [] :=
    fun _ => evsNl_of_allLocal (allLocalEvs_map_local _ _)
  have hFrz : evsNl c2FeFreezeEvs = [] := evsNl_of_allLocal allLocal_c2FeFreezeEvs
  have hUp : evsNl c2SgUpdateDeEvs = [] := evsNl_of_allLocal allLocal_c2SgUpdateDeEvs
  have hSgI : evsNl c2SgInitEvs = [] := evsNl_of_allLocal allLocal_c2SgInitEvs
  have hPop18 : ∀ {ws : List W32}, ws.length = 8 →
      evsNl (c2PopX18Evs ws) =
        [.pop 2 (ws.getD 0 0#32), .pop 2 (ws.getD 1 0#32), .pop 2 (ws.getD 2 0#32),
         .pop 2 (ws.getD 3 0#32), .pop 2 (ws.getD 4 0#32), .pop 2 (ws.getD 5 0#32),
         .pop 2 (ws.getD 6 0#32), .pop 2 (ws.getD 7 0#32)] := fun hw => by
    rw [list8_decomp hw]
    rfl
  have hPush16 : ∀ {ws : List W32}, ws.length = 8 →
      evsNl (c2PushX16Evs ws) =
        [.push 0 (ws.getD 0 0#32), .push 0 (ws.getD 1 0#32), .push 0 (ws.getD 2 0#32),
         .push 0 (ws.getD 3 0#32), .push 0 (ws.getD 4 0#32), .push 0 (ws.getD 5 0#32),
         .push 0 (ws.getD 6 0#32), .push 0 (ws.getD 7 0#32)] := fun hw => by
    rw [list8_decomp hw]
    rfl
  unfold c2PostEvsOf
  simp only [evsNl_append, evsNl_flatten, List.map_ofFn, Function.comp_def, hSgI,
    List.nil_append, List.append_assoc]
  have hStart : evsNl (c2StartToLoopEvs d.x1W) =
      [.pop 2 (d.x1W.getD 0 0#32), .pop 2 (d.x1W.getD 1 0#32), .pop 2 (d.x1W.getD 2 0#32),
       .pop 2 (d.x1W.getD 3 0#32), .pop 2 (d.x1W.getD 4 0#32), .pop 2 (d.x1W.getD 5 0#32),
       .pop 2 (d.x1W.getD 6 0#32), .pop 2 (d.x1W.getD 7 0#32)] := by
    rw [list8_decomp hx1]
    rfl
  refine nlSegOk_append_len (n := 8) ?_ (by rw [hStart]; rfl) ?_
  · rw [hStart]
    simp only [nlSegOk_cons, nlSegOk_nil, NlEvOk]
    exact ⟨nl_pop_idx (idx := 0) (by decide) rfl, nl_pop_idx (idx := 1) (by decide) rfl,
      nl_pop_idx (idx := 2) (by decide) rfl, nl_pop_idx (idx := 3) (by decide) rfl,
      nl_pop_idx (idx := 4) (by decide) rfl, nl_pop_idx (idx := 5) (by decide) rfl,
      nl_pop_idx (idx := 6) (by decide) rfl, nl_pop_idx (idx := 7) (by decide) rfl, trivial⟩
  refine @nlSegOk_append_ofFn (NlEvOk (dataStream kW uW clk0 clk1 d) clk0 clk1 2) 8 255 50 12758
    _ _ (fun r => by rw [evsNl_c2LadderRound r.1 (d.rds r)]; rfl) rfl
    (fun r => @c2_lr_nlOk kW uW clk0 clk1 d r) ?_
  have hFsw : evsNl (c2FinalSwapFreezeEvs d.sgFin.finalMask d.sgFin.z3W d.sgFin.z2Fin d.sgFin.gW) =
      [.pop 2 d.sgFin.finalMask,
       .push 3 (d.sgFin.z3W.getD 0 0#32), .push 3 (d.sgFin.z3W.getD 1 0#32),
       .push 3 (d.sgFin.z3W.getD 2 0#32), .push 3 (d.sgFin.z3W.getD 3 0#32),
       .push 3 (d.sgFin.z3W.getD 4 0#32), .push 3 (d.sgFin.z3W.getD 5 0#32),
       .push 3 (d.sgFin.z3W.getD 6 0#32), .push 3 (d.sgFin.z3W.getD 7 0#32),
       .pop 2 (d.sgFin.z2Fin.getD 0 0#32), .pop 2 (d.sgFin.z2Fin.getD 1 0#32),
       .pop 2 (d.sgFin.z2Fin.getD 2 0#32), .pop 2 (d.sgFin.z2Fin.getD 3 0#32),
       .pop 2 (d.sgFin.z2Fin.getD 4 0#32), .pop 2 (d.sgFin.z2Fin.getD 5 0#32),
       .pop 2 (d.sgFin.z2Fin.getD 6 0#32), .pop 2 (d.sgFin.z2Fin.getD 7 0#32),
       .push 0 (d.sgFin.gW.getD 0 0#32), .push 0 (d.sgFin.gW.getD 1 0#32),
       .push 0 (d.sgFin.gW.getD 2 0#32), .push 0 (d.sgFin.gW.getD 3 0#32),
       .push 0 (d.sgFin.gW.getD 4 0#32), .push 0 (d.sgFin.gW.getD 5 0#32),
       .push 0 (d.sgFin.gW.getD 6 0#32), .push 0 (d.sgFin.gW.getD 7 0#32),
       .push 1 (d.sgFin.gW.getD 0 0#32)] := by
    have hZ3 : evsNl (c2PushZ3FinLoopEvs d.sgFin.z3W) =
        [.push 3 (d.sgFin.z3W.getD 0 0#32), .push 3 (d.sgFin.z3W.getD 1 0#32),
         .push 3 (d.sgFin.z3W.getD 2 0#32), .push 3 (d.sgFin.z3W.getD 3 0#32),
         .push 3 (d.sgFin.z3W.getD 4 0#32), .push 3 (d.sgFin.z3W.getD 5 0#32),
         .push 3 (d.sgFin.z3W.getD 6 0#32), .push 3 (d.sgFin.z3W.getD 7 0#32)] := by
      rw [list8_decomp hsz3]
      rfl
    unfold c2FinalSwapFreezeEvs
    simp only [evsNl_append, hZ3, hPop18 hsz2, hFrz, hPush16 hsg]
    rfl
  refine nlSegOk_append_len (n := 12784) ?_ (by rw [hFsw]; rfl) ?_
  · rw [hFsw]
    simp only [nlSegOk_cons, nlSegOk_nil, NlEvOk]
    exact ⟨nl_pop_idx (idx := 8423) (by decide) rfl,
      nl_push_idx (idx := 6120) (by decide) rfl, nl_push_idx (idx := 6121) (by decide) rfl,
      nl_push_idx (idx := 6122) (by decide) rfl, nl_push_idx (idx := 6123) (by decide) rfl,
      nl_push_idx (idx := 6124) (by decide) rfl, nl_push_idx (idx := 6125) (by decide) rfl,
      nl_push_idx (idx := 6126) (by decide) rfl, nl_push_idx (idx := 6127) (by decide) rfl,
      nl_pop_idx (idx := 8424) (by decide) rfl, nl_pop_idx (idx := 8425) (by decide) rfl,
      nl_pop_idx (idx := 8426) (by decide) rfl, nl_pop_idx (idx := 8427) (by decide) rfl,
      nl_pop_idx (idx := 8428) (by decide) rfl, nl_pop_idx (idx := 8429) (by decide) rfl,
      nl_pop_idx (idx := 8430) (by decide) rfl, nl_pop_idx (idx := 8431) (by decide) rfl,
      nl_push_idx (idx := 4096) (by decide) rfl, nl_push_idx (idx := 4097) (by decide) rfl,
      nl_push_idx (idx := 4098) (by decide) rfl, nl_push_idx (idx := 4099) (by decide) rfl,
      nl_push_idx (idx := 4100) (by decide) rfl, nl_push_idx (idx := 4101) (by decide) rfl,
      nl_push_idx (idx := 4102) (by decide) rfl, nl_push_idx (idx := 4103) (by decide) rfl,
      nl_push_idx (idx := 6400) (by decide) rfl, trivial⟩
  refine @nlSegOk_append_ofFn (NlEvOk (dataStream kW uW clk0 clk1 d) clk0 clk1 2) 12784 9 8 12856
    _ _ (fun p => by
      dsimp only [c2SgPairFullEvs]
      simp only [evsNl_append, hLoc, hUp, List.append_nil]
      rfl) rfl
    (fun p => @c2_sg_nlOk kW uW clk0 clk1 d p) ?_
  have hSgL : evsNl (c2SgPairLastEvs (d.sgFin.sgFull ⟨18, by decide⟩).u
      (d.sgFin.sgFull ⟨18, by decide⟩).v (d.sgFin.sgFull ⟨18, by decide⟩).q
      (d.sgFin.sgFull ⟨18, by decide⟩).r d.sgFin.uLast d.sgFin.vLast) =
      [.pop 2 (d.sgFin.sgFull ⟨18, by decide⟩).u, .pop 2 (d.sgFin.sgFull ⟨18, by decide⟩).v,
       .pop 2 (d.sgFin.sgFull ⟨18, by decide⟩).q, .pop 2 (d.sgFin.sgFull ⟨18, by decide⟩).r,
       .pop 2 d.sgFin.uLast, .pop 2 d.sgFin.vLast] := by
    unfold c2SgPairLastEvs
    simp only [evsNl_append, hLoc, hUp, List.append_nil]
    rfl
  refine nlSegOk_append_len (n := 12862) ?_ (by rw [hSgL]; rfl) ?_
  · rw [hSgL]
    simp only [nlSegOk_cons, nlSegOk_nil, NlEvOk]
    exact ⟨nl_pop_idx (idx := 8504) (by decide) rfl, nl_pop_idx (idx := 8505) (by decide) rfl,
      nl_pop_idx (idx := 8506) (by decide) rfl, nl_pop_idx (idx := 8507) (by decide) rfl,
      nl_pop_idx (idx := 8508) (by decide) rfl, nl_pop_idx (idx := 8509) (by decide) rfl, trivial⟩
  have hFin : evsNl (c2FinishOutEvs d.sgFin.fSign d.sgFin.zInv d.sgFin.outW d.sgFin.outCanon) =
      [.pop 2 d.sgFin.fSign,
       .push 0 (d.sgFin.zInv.getD 0 0#32), .push 0 (d.sgFin.zInv.getD 1 0#32),
       .push 0 (d.sgFin.zInv.getD 2 0#32), .push 0 (d.sgFin.zInv.getD 3 0#32),
       .push 0 (d.sgFin.zInv.getD 4 0#32), .push 0 (d.sgFin.zInv.getD 5 0#32),
       .push 0 (d.sgFin.zInv.getD 6 0#32), .push 0 (d.sgFin.zInv.getD 7 0#32),
       .pop 2 (d.sgFin.outW.getD 0 0#32), .pop 2 (d.sgFin.outW.getD 1 0#32),
       .pop 2 (d.sgFin.outW.getD 2 0#32), .pop 2 (d.sgFin.outW.getD 3 0#32),
       .pop 2 (d.sgFin.outW.getD 4 0#32), .pop 2 (d.sgFin.outW.getD 5 0#32),
       .pop 2 (d.sgFin.outW.getD 6 0#32), .pop 2 (d.sgFin.outW.getD 7 0#32),
       .push 2 (d.sgFin.outCanon.getD 0 0#32), .push 2 (d.sgFin.outCanon.getD 1 0#32),
       .push 2 (d.sgFin.outCanon.getD 2 0#32), .push 2 (d.sgFin.outCanon.getD 3 0#32),
       .push 2 (d.sgFin.outCanon.getD 4 0#32), .push 2 (d.sgFin.outCanon.getD 5 0#32),
       .push 2 (d.sgFin.outCanon.getD 6 0#32), .push 2 (d.sgFin.outCanon.getD 7 0#32),
       .push 0 0#32] := by
    have hOut : evsNl (c2OutPushLoopEvs d.sgFin.outCanon) =
        [.push 2 (d.sgFin.outCanon.getD 0 0#32), .push 2 (d.sgFin.outCanon.getD 1 0#32),
         .push 2 (d.sgFin.outCanon.getD 2 0#32), .push 2 (d.sgFin.outCanon.getD 3 0#32),
         .push 2 (d.sgFin.outCanon.getD 4 0#32), .push 2 (d.sgFin.outCanon.getD 5 0#32),
         .push 2 (d.sgFin.outCanon.getD 6 0#32), .push 2 (d.sgFin.outCanon.getD 7 0#32)] := by
      rw [list8_decomp hsc]
      rfl
    have hRep8 : evsNl (List.replicate 8 (c2LocEvs [0x0de2, 0x0de4, 0x0de8, 0x0dec, 0x0df0,
        0x0df2, 0x0df4, 0x0df6, 0x0df8, 0x0dfa, 0x0dfc, 0x0dfe])).flatten = [] :=
      evsNl_of_allLocal (allLocalEvs_flatten_replicate 8 (allLocalEvs_map_local _ _))
    unfold c2FinishOutEvs
    simp only [evsNl_append, hLoc, hFrz, hRep8, hPush16 hsz, hPop18 hso, hOut,
      List.nil_append, List.append_nil]
    rfl
  rw [hFin]
  simp only [nlSegOk_cons, nlSegOk_nil, NlEvOk]
  exact ⟨nl_pop_idx (idx := 8510) (by decide) rfl,
    nl_push_idx (idx := 4182) (by decide) rfl, nl_push_idx (idx := 4183) (by decide) rfl,
    nl_push_idx (idx := 4184) (by decide) rfl, nl_push_idx (idx := 4185) (by decide) rfl,
    nl_push_idx (idx := 4186) (by decide) rfl, nl_push_idx (idx := 4187) (by decide) rfl,
    nl_push_idx (idx := 4188) (by decide) rfl, nl_push_idx (idx := 4189) (by decide) rfl,
    nl_pop_idx (idx := 8511) (by decide) rfl, nl_pop_idx (idx := 8512) (by decide) rfl,
    nl_pop_idx (idx := 8513) (by decide) rfl, nl_pop_idx (idx := 8514) (by decide) rfl,
    nl_pop_idx (idx := 8515) (by decide) rfl, nl_pop_idx (idx := 8516) (by decide) rfl,
    nl_pop_idx (idx := 8517) (by decide) rfl, nl_pop_idx (idx := 8518) (by decide) rfl,
    nl_push_idx (idx := 8519) (by decide) rfl, nl_push_idx (idx := 8520) (by decide) rfl,
    nl_push_idx (idx := 8521) (by decide) rfl, nl_push_idx (idx := 8522) (by decide) rfl,
    nl_push_idx (idx := 8523) (by decide) rfl, nl_push_idx (idx := 8524) (by decide) rfl,
    nl_push_idx (idx := 8525) (by decide) rfl, nl_push_idx (idx := 8526) (by decide) rfl,
    nl_push_idx (idx := 4190) (by decide) rfl, trivial⟩

/-! ## 6. Complete Zero-Hypothesis `KahnRun3` Instantiation (`x25519KahnRun3`) -/

private structure PerClk0Bundle (kW uW : List W32)
    (c0A c1A c2A : BioCoreState) (im0A im1A im2A : Imem) (clk0 : BitVec 30) where
  d : FullExecData
  c0B : BioCoreState
  c1End : BioCoreState
  c2End : BioCoreState
  im0B : Imem
  im1End : Imem
  im2End : Imem
  hx1 : d.x1W = clearTopBitWords uW
  hRdLens : ∀ i : Fin 255,
    (d.rds i).x2W.length = 8 ∧ (d.rds i).x3W.length = 8 ∧ (d.rds i).z2W.length = 8 ∧
    (d.rds i).z3W.length = 8 ∧ (d.rds i).x3New.length = 8 ∧ (d.rds i).z2New.length = 8 ∧
    (d.rds i).aW.length = 8 ∧ (d.rds i).bW.length = 8 ∧ (d.rds i).eW.length = 8 ∧
    (d.rds i).t2W.length = 8 ∧ (d.rds i).daW.length = 8 ∧ (d.rds i).cbW.length = 8
  hsx2 : d.sgFin.x2W.length = 8
  hsx3 : d.sgFin.x3W.length = 8
  hsz2 : d.sgFin.z2W.length = 8
  hsz3 : d.sgFin.z3W.length = 8
  hsz2Fin : d.sgFin.z2Fin.length = 8
  hsg : d.sgFin.gW.length = 8
  hszInv : d.sgFin.zInv.length = 8
  hsout : d.sgFin.outW.length = 8
  hsoutCan : d.sgFin.outCanon.length = 8
  hOutSpec : d.sgFin.outCanon = x25519SpecWords kW uW
  he0B : CoreExec c0Img 0 (c0StageBEvsOf clk0 d) c0A im0A c0B im0B
  he1Post : CoreExec c1Img 1 (c1PostEvsOf d) c1A im1A c1End im1End
  he2Post : CoreExec c2Img 2 (c2PostEvsOf d) c2A im2A c2End im2End
  hld1 : c1Img.Loaded im1End
  hpk1 : CorePark 1 c1End im1End
  hpc1 : c1End.pc = 0x0f58#32
  hld2 : c2Img.Loaded im2End
  hpk2 : CorePark 2 c2End im2End
  hpc2 : c2End.pc = 0x0e24#32
  hStageC : ∀ clk1 : BitVec 30, ∃ c0End : BioCoreState,
    CoreExec c0Img 0 (c0StageCEvs clk0 clk1) c0B im0B c0End im0B ∧
    c0Img.Loaded im0B ∧ c0End.trapped = true

private structure FullBundle (kW uW : List W32) (bio0 : BioSystem) where
  c0A : BioCoreState
  c1A : BioCoreState
  c2A : BioCoreState
  im0A : Imem
  im1A : Imem
  im2A : Imem
  he0A : CoreExec c0Img 0 (c0StageAEvs kW uW) (bio0.cores.get 0) (bio0.shared.imems.get 0) c0A im0A
  he1A : CoreExec c1Img 1 (c1StartToLoopEvs 1#32 (clearTopBitWords uW))
    (bio0.cores.get 1) (bio0.shared.imems.get 1) c1A im1A
  he2A : CoreExec c2Img 2 (c2StartToLoopEvs (clearTopBitWords uW))
    (bio0.cores.get 2) (bio0.shared.imems.get 2) c2A im2A
  perClk0 : ∀ clk0 : BitVec 30, PerClk0Bundle kW uW c0A c1A c2A im0A im1A im2A clk0

private theorem fullBundle_nonempty {kW uW : List W32} {bio0 : BioSystem}
    (hk : kW.length = 8) (hu : uW.length = 8)
    (hR : CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0) :
    Nonempty (FullBundle kW uW bio0) := by
  obtain ⟨c0A, c1A, c2A, im0A, im1A, im2A, he0A, he1A, he2A, hClk⟩ :=
    x25519_3core_full_exec hk hu hR
  have hPer : ∀ clk0 : BitVec 30, Nonempty (PerClk0Bundle kW uW c0A c1A c2A im0A im1A im2A clk0) :=
    fun clk0 => by
      obtain ⟨d, c0B, c1End, c2End, im0B, im1End, im2End, hx1, hRd,
        hsx2, hsx3, hsz2, hsz3, hsz2F, hsg, hszI, hso, hsc, hOut,
        he0B, he1P, he2P, hld1, hpk1, hpc1, hld2, hpk2, hpc2, hStC⟩ := hClk clk0
      exact ⟨⟨d, c0B, c1End, c2End, im0B, im1End, im2End, hx1, hRd,
        hsx2, hsx3, hsz2, hsz3, hsz2F, hsg, hszI, hso, hsc, hOut,
        he0B, he1P, he2P, hld1, hpk1, hpc1, hld2, hpk2, hpc2, hStC⟩⟩
  exact ⟨⟨c0A, c1A, c2A, im0A, im1A, im2A, he0A, he1A, he2A,
    fun clk0 => Classical.choice (hPer clk0)⟩⟩

private noncomputable def getFullBundle {kW uW : List W32} {bio0 : BioSystem}
    (h : kW.length = 8 ∧ uW.length = 8 ∧
      CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0) :
    FullBundle kW uW bio0 :=
  Classical.choice (fullBundle_nonempty h.1 h.2.1 h.2.2)

private noncomputable def x25519GlobalStream (inp : List W32 × List W32)
    (bio0 : BioSystem) (clk0 clk1 : BitVec 30) (f : FifoId) (i : Nat) : W32 :=
  letI := Classical.propDecidable
  if h : inp.1.length = 8 ∧ inp.2.length = 8 ∧
      CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0 then
    dataStream inp.1 inp.2 clk0 clk1 ((getFullBundle h).perClk0 clk0).d f i
  else 0#32

private theorem x25519GlobalStream_eq {inp : List W32 × List W32}
    {bio0 : BioSystem} (clk0 clk1 : BitVec 30)
    (h : inp.1.length = 8 ∧ inp.2.length = 8 ∧
      CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0) :
    x25519GlobalStream inp bio0 clk0 clk1 =
      dataStream inp.1 inp.2 clk0 clk1 ((getFullBundle h).perClk0 clk0).d := by
  funext f i
  unfold x25519GlobalStream
  split
  · rfl
  · contradiction

private theorem idxClk1_of_sk (sk : StaticKahn3)
    (hi0 : sk.idxClk0 = c0RefStageA.length) (ht0 : sk.tags0 = c0Tags) :
    sk.idxClk1 = c0RefStageA.length + c0RefStageB.length := by
  have hlt0 := sk.hClkLt0
  rw [hi0] at hlt0
  have hlt1 : sk.idxClk1 < c0Tags.length := ht0 ▸ sk.hClkLt1
  have htag : c0Tags[sk.idxClk1]'hlt1 = .readClk := by
    have hAux : ∀ {t1 t2 : List CommTag} (he : t1 = t2) {i : Nat}
        (h1 : i < t1.length) (h2 : i < t2.length), t1[i]'h1 = t2[i]'h2 := by
      intro _ _ he _ _ _
      subst he
      rfl
    exact (hAux ht0 sk.hClkLt1 hlt1).symm.trans sk.hClk1Tag
  rcases x25519StaticKahn3_hNoOtherClk0 sk.idxClk1 hlt1 htag with hEq | hEq
  · omega
  · exact hEq

private theorem x25519StaticKahn3_idxClk0_eq :
    x25519StaticKahn3.idxClk0 = c0RefStageA.length := rfl

private theorem x25519StaticKahn3_tags0_eq :
    x25519StaticKahn3.tags0 = c0Tags := rfl

private theorem x25519StaticKahn3_idxClk1_eq :
    x25519StaticKahn3.idxClk1 = c0RefStageA.length + c0RefStageB.length :=
  idxClk1_of_sk x25519StaticKahn3 x25519StaticKahn3_idxClk0_eq x25519StaticKahn3_tags0_eq

private theorem x25519KahnRun3_core0 (inp : List W32 × List W32)
    (bio0 : BioSystem) (h1 : inp.1.length = 8) (h2 : inp.2.length = 8)
    (hR : CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0) :
    ∃ (evsPre : List (W32 × CommEvent)) (cA : BioCoreState) (imA : Imem),
      evsPre.length = x25519StaticKahn3.idxClk0 ∧
      CoreExec c0Img 0 evsPre (bio0.cores.get 0) (bio0.shared.imems.get 0) cA imA ∧
      ∀ clk0 : BitVec 30,
        ∃ (evsMid : List (W32 × CommEvent)) (cB : BioCoreState) (imB : Imem),
          evsMid.length = x25519StaticKahn3.idxClk1 - x25519StaticKahn3.idxClk0 ∧
          CoreExec c0Img 0 evsMid cA imA cB imB ∧
          ∀ clk1 : BitVec 30,
            ∃ (evsPost : List (W32 × CommEvent)) (cEnd : BioCoreState) (imEnd : Imem),
              CoreExec c0Img 0 evsPost cB imB cEnd imEnd ∧
              c0Img.Loaded imEnd ∧ cEnd.trapped = true ∧
              TraceMatchesSpec x25519StaticKahn3 (x25519GlobalStream inp bio0 clk0 clk1) clk0 clk1 0
                x25519StaticKahn3.pcs0 x25519StaticKahn3.tags0
                (evsPre ++ evsMid ++ evsPost) := by
  let h : inp.1.length = 8 ∧ inp.2.length = 8 ∧
      CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0 := ⟨h1, h2, hR⟩
  let b := getFullBundle h
  have hpcs : x25519StaticKahn3.pcs0 = c0Pcs := rfl
  refine ⟨c0StageAEvs inp.1 inp.2, b.c0A, b.im0A,
    x25519StaticKahn3_idxClk0_eq ▸ c0StageAEvs_len h1 h2, b.he0A, fun clk0 => ?_⟩
  let p := b.perClk0 clk0
  have hx1Len : p.d.x1W.length = 8 := by
    rw [p.hx1]
    exact clearTopBitWords_length h2
  have hrds : ∀ i : Fin 255, (p.d.rds i).x2W.length = 8 ∧ (p.d.rds i).x3W.length = 8 :=
    fun i => ⟨(p.hRdLens i).1, (p.hRdLens i).2.1⟩
  have hMidLen : (c0StageBEvsOf clk0 p.d).length =
      x25519StaticKahn3.idxClk1 - x25519StaticKahn3.idxClk0 := by
    rw [x25519StaticKahn3_idxClk0_eq, x25519StaticKahn3_idxClk1_eq, Nat.add_sub_cancel_left]
    exact c0StageBEvsOf_len clk0 p.d hx1Len hrds p.hsx2 p.hsx3 p.hsg p.hszInv p.hsout
  refine ⟨c0StageBEvsOf clk0 p.d, p.c0B, p.im0B, hMidLen, p.he0B, fun clk1 => ?_⟩
  obtain ⟨c0End, he0C, hld0B, htr0⟩ := p.hStageC clk1
  refine ⟨c0StageCEvs clk0 clk1, c0End, p.im0B, he0C, hld0B, htr0, ?_⟩
  rw [x25519GlobalStream_eq clk0 clk1 h, hpcs, x25519StaticKahn3_tags0_eq]
  have hSp : evsToSpec (c0StageAEvs inp.1 inp.2 ++ c0StageBEvsOf clk0 p.d ++
      c0StageCEvs clk0 clk1) = evsToSpec c0RefAll := by
    unfold c0RefAll
    rw [evsToSpec_append, evsToSpec_append, evsToSpec_append, evsToSpec_append,
      c0StageAEvs_spec h1 h2,
      c0StageBEvsOf_spec clk0 p.d hx1Len hrds p.hsx2 p.hsx3 p.hsg p.hszInv p.hsout,
      c0StageCEvs_spec clk0 clk1]
  exact traceMatchesSpec_of_spec_and_nl (dataStream inp.1 inp.2 clk0 clk1 p.d) clk0 clk1 0 _
    hSp (c0_nlOk h1 h2 hx1Len hrds p.hsx2 p.hsx3 p.hsg p.hszInv p.hsout)

private theorem x25519KahnRun3_core1 (inp : List W32 × List W32)
    (bio0 : BioSystem) (h1 : inp.1.length = 8) (h2 : inp.2.length = 8)
    (hR : CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0) :
    ∃ (evs1Pre : List (W32 × CommEvent)) (c1A : BioCoreState) (im1A : Imem),
      evs1Pre.length = c1RefStart.length ∧
      CoreExec c1Img 1 evs1Pre (bio0.cores.get 1) (bio0.shared.imems.get 1) c1A im1A ∧
      ∀ clk0 : BitVec 30,
        ∃ (evs1Post : List (W32 × CommEvent)) (c1End : BioCoreState) (im1End : Imem),
          CoreExec c1Img 1 evs1Post c1A im1A c1End im1End ∧
          c1Img.Loaded im1End ∧ CorePark 1 c1End im1End ∧
          c1End.pc = 0x0f58#32 ∧
          ∀ clk1, TraceMatchesSpec x25519StaticKahn3 (x25519GlobalStream inp bio0 clk0 clk1)
            clk0 clk1 1 x25519StaticKahn3.pcs1 x25519StaticKahn3.tags1
            (evs1Pre ++ evs1Post) := by
  let h : inp.1.length = 8 ∧ inp.2.length = 8 ∧
      CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0 := ⟨h1, h2, hR⟩
  let b := getFullBundle h
  have hpcs : x25519StaticKahn3.pcs1 = c1Pcs := rfl
  have htags : x25519StaticKahn3.tags1 = c1Tags := rfl
  have hx1W : (clearTopBitWords inp.2).length = 8 := clearTopBitWords_length h2
  refine ⟨c1StartToLoopEvs 1#32 (clearTopBitWords inp.2), b.c1A, b.im1A,
    c1StartToLoopEvs_len hx1W, b.he1A, fun clk0 => ?_⟩
  let p := b.perClk0 clk0
  have hx1Len : p.d.x1W.length = 8 := by
    rw [p.hx1]
    exact hx1W
  refine ⟨c1PostEvsOf p.d, p.c1End, p.im1End, p.he1Post, p.hld1, p.hpk1, p.hpc1, fun clk1 => ?_⟩
  rw [x25519GlobalStream_eq clk0 clk1 h, hpcs, htags, ← p.hx1]
  exact traceMatchesSpec_of_spec_and_nl (dataStream inp.1 inp.2 clk0 clk1 p.d) clk0 clk1 1 _
    (c1All_spec p.d hx1Len p.hsx3 p.hsx2 p.hsz3 p.hsz2Fin)
    (c1_nlOk hx1Len p.hsx3 p.hsx2 p.hsz3 p.hsz2Fin)

private theorem x25519KahnRun3_core2 (inp : List W32 × List W32)
    (bio0 : BioSystem) (h1 : inp.1.length = 8) (h2 : inp.2.length = 8)
    (hR : CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0) :
    ∃ (evs2Pre : List (W32 × CommEvent)) (c2A : BioCoreState) (im2A : Imem),
      evs2Pre.length = c2RefStart.length ∧
      CoreExec c2Img 2 evs2Pre (bio0.cores.get 2) (bio0.shared.imems.get 2) c2A im2A ∧
      ∀ clk0 : BitVec 30,
        ∃ (evs2Post : List (W32 × CommEvent)) (c2End : BioCoreState) (im2End : Imem),
          CoreExec c2Img 2 evs2Post c2A im2A c2End im2End ∧
          c2Img.Loaded im2End ∧ CorePark 2 c2End im2End ∧
          c2End.pc = 0x0e24#32 ∧
          ∀ clk1, TraceMatchesSpec x25519StaticKahn3 (x25519GlobalStream inp bio0 clk0 clk1)
            clk0 clk1 2 x25519StaticKahn3.pcs2 x25519StaticKahn3.tags2
            (evs2Pre ++ evs2Post) := by
  let h : inp.1.length = 8 ∧ inp.2.length = 8 ∧
      CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0 := ⟨h1, h2, hR⟩
  let b := getFullBundle h
  have hpcs : x25519StaticKahn3.pcs2 = c2Pcs := rfl
  have htags : x25519StaticKahn3.tags2 = c2Tags := rfl
  have hx1W : (clearTopBitWords inp.2).length = 8 := clearTopBitWords_length h2
  refine ⟨c2StartToLoopEvs (clearTopBitWords inp.2), b.c2A, b.im2A,
    c2StartToLoopEvs_len hx1W, b.he2A, fun clk0 => ?_⟩
  let p := b.perClk0 clk0
  have hx1Len : p.d.x1W.length = 8 := by
    rw [p.hx1]
    exact hx1W
  refine ⟨c2PostEvsOf p.d, p.c2End, p.im2End, p.he2Post, p.hld2, p.hpk2, p.hpc2, fun clk1 => ?_⟩
  rw [x25519GlobalStream_eq clk0 clk1 h, hpcs, htags, ← p.hx1]
  exact traceMatchesSpec_of_spec_and_nl (dataStream inp.1 inp.2 clk0 clk1 p.d) clk0 clk1 2 _
    (c2All_spec p.d hx1Len p.hsz3 p.hsz2Fin p.hsg p.hszInv p.hsout p.hsoutCan)
    (c2_nlOk hx1Len p.hsz3 p.hsz2Fin p.hsg p.hszInv p.hsout p.hsoutCan)

public section

noncomputable def x25519KahnRun3 : KahnRun3 where
  sk := x25519StaticKahn3
  stream := x25519GlobalStream
  hStreamInit0 := fun inp bio0 clk0 clk1 h1 h2 hR => by
    rw [x25519GlobalStream_eq clk0 clk1 ⟨h1, h2, hR⟩]
    exact dataStream_init0 clk0 clk1 _ h1
  hStreamInit1 := fun inp bio0 clk0 clk1 h1 h2 hR => by
    rw [x25519GlobalStream_eq clk0 clk1 ⟨h1, h2, hR⟩]
    exact dataStream_init1 clk0 clk1 _ h2
  hStreamClk1Indep := fun inp bio0 clk0 clk1 clk1' f i hi => by
    unfold x25519GlobalStream
    split
    · exact dataStream_clk1_indep inp.1 inp.2 clk0 clk1 clk1' _ f i hi
    · rfl
  c1PreClk0Len := c1RefStart.length
  c2PreClk0Len := c2RefStart.length
  hAtClk0 := x25519_hAtClk0
  hStreamOut := fun inp bio0 clk0 clk1 h1 h2 hR => by
    let h : inp.1.length = 8 ∧ inp.2.length = 8 ∧
        CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0 := ⟨h1, h2, hR⟩
    rw [x25519GlobalStream_eq clk0 clk1 h]
    exact (dataStream_out inp.1 inp.2 clk0 clk1 _ ((getFullBundle h).perClk0 clk0).hsoutCan).trans
      ((getFullBundle h).perClk0 clk0).hOutSpec
  core0_exec := x25519KahnRun3_core0
  core1_exec := x25519KahnRun3_core1
  core2_exec := x25519KahnRun3_core2

theorem x25519KahnRun3_lastPc :
    @GetElem.getElem (List W32) Nat (BitVec 32) (fun xs i => i < xs.length) _
      x25519KahnRun3.sk.pcs0 (x25519KahnRun3.sk.tags0.length - 1)
      (Nat.lt_of_lt_of_eq (Nat.sub_lt x25519KahnRun3.sk.hPos0 (by decide))
        x25519KahnRun3.sk.hLen0.symm) = 0x0ef8#32 := by
  have hAux : ∀ {sk₁ sk₂ : StaticKahn3} (hsk : sk₁ = sk₂)
      (h1 : sk₁.tags0.length - 1 < sk₁.pcs0.length)
      (h2 : sk₂.tags0.length - 1 < sk₂.pcs0.length),
      sk₁.pcs0[sk₁.tags0.length - 1]'h1 = sk₂.pcs0[sk₂.tags0.length - 1]'h2 := by
    intro sk₁ sk₂ hsk _ _
    subst hsk
    rfl
  exact (hAux (sk₁ := x25519KahnRun3.sk) (sk₂ := x25519StaticKahn3) rfl _ _).trans
    x25519StaticKahn3_lastPc

theorem x25519KahnRun3_sk_eq : x25519KahnRun3.sk = x25519StaticKahn3 := by rfl

theorem x25519KahnRun3_waitClrOther :
    ∀ q0 q1 q2, x25519KahnRun3.sk.SInv q0 q1 q2 → ∀ (cid : Fin 3) (b : Fin 3),
      let ts := match cid.val with
        | 0 => x25519KahnRun3.sk.tags0
        | 1 => x25519KahnRun3.sk.tags1
        | _ => x25519KahnRun3.sk.tags2
      let q := match cid.val with | 0 => q0 | 1 => q1 | _ => q2
      (hq : q < ts.length) → ts[q]'hq = .waitEv b →
      (cid.val ≠ 0 → countClrEv x25519KahnRun3.sk.tags0 b q0 = 0) ∧
      (cid.val ≠ 1 → countClrEv x25519KahnRun3.sk.tags1 b q1 = 0) ∧
      (cid.val ≠ 2 → countClrEv x25519KahnRun3.sk.tags2 b q2 = 0) := by
  have hAux : ∀ {sk₁ sk₂ : StaticKahn3} (hsk : sk₁ = sk₂),
      (∀ q0 q1 q2, sk₂.SInv q0 q1 q2 → ∀ (cid : Fin 3) (b : Fin 3),
        let ts := match cid.val with | 0 => sk₂.tags0 | 1 => sk₂.tags1 | _ => sk₂.tags2
        let q := match cid.val with | 0 => q0 | 1 => q1 | _ => q2
        (hq : q < ts.length) → ts[q]'hq = .waitEv b →
        (cid.val ≠ 0 → countClrEv sk₂.tags0 b q0 = 0) ∧
        (cid.val ≠ 1 → countClrEv sk₂.tags1 b q1 = 0) ∧
        (cid.val ≠ 2 → countClrEv sk₂.tags2 b q2 = 0)) →
      (∀ q0 q1 q2, sk₁.SInv q0 q1 q2 → ∀ (cid : Fin 3) (b : Fin 3),
        let ts := match cid.val with | 0 => sk₁.tags0 | 1 => sk₁.tags1 | _ => sk₁.tags2
        let q := match cid.val with | 0 => q0 | 1 => q1 | _ => q2
        (hq : q < ts.length) → ts[q]'hq = .waitEv b →
        (cid.val ≠ 0 → countClrEv sk₁.tags0 b q0 = 0) ∧
        (cid.val ≠ 1 → countClrEv sk₁.tags1 b q1 = 0) ∧
        (cid.val ≠ 2 → countClrEv sk₁.tags2 b q2 = 0)) := by
    intro sk₁ sk₂ hsk h; subst hsk; exact h
  exact hAux x25519KahnRun3_sk_eq x25519StaticKahn3_waitClrOther

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio
