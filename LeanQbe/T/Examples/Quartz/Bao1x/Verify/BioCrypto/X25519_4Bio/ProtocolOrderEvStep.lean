/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.ProtocolOrderEv

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

/-! ## 1. Parameterized Ladder Core-3 & SafeGCD Counter Helpers -/

private def ladPairVal (isEven : Bool) (P : Nat → Nat → Bool) (r loc : Nat) : Bool :=
  if isEven then (decide (r % 2 = 0) && P r loc) || (decide (r % 2 = 1) && decide (loc < 88))
  else (decide (r % 2 = 1) && P r loc) || (decide (r % 2 = 0) && decide (0 < r) && decide (loc <
    88))

private def ladPairOp (isEven : Bool) (setAt : Nat → Bool) (r loc : Nat) : Nat :=
  if decide (r % 2 = 0) = isEven ∧ setAt loc then 1
  else if decide (r % 2 = 0) != isEven ∧ loc = 87 then 2
  else 0

private theorem lad_c3_step_in (isEven : Bool) (P : Nat → Nat → Bool) (setAt : Nat → Bool)
    {r loc : Nat} (hloc : loc < 88)
    (hSet87 : setAt 87 = false)
    (hSet : setAt loc = true → P r (loc + 1) = true)
    (hKeep : setAt loc = false → P r loc = P r (loc + 1)) :
    applyEvOp (ladPairOp isEven setAt r loc) (ladPairVal isEven P r loc) =
      ladPairVal isEven P r (loc + 1) := by
  by_cases h87 : loc = 87
  · subst h87
    have hK := hKeep hSet87
    cases isEven <;> by_cases hp : r % 2 = 0
    · simp [ladPairOp, ladPairVal, applyEvOp, hSet87, hp]
    · simp [ladPairOp, ladPairVal, applyEvOp, hSet87, show r % 2 = 1 by omega, hK]
    · simp [ladPairOp, ladPairVal, applyEvOp, hSet87, hp, hK]
    · simp [ladPairOp, ladPairVal, applyEvOp, hSet87, hp]
  · have hlt1 : loc < 88 := hloc
    have hlt2 : loc + 1 < 88 := by omega
    cases hs : setAt loc
    · have hK := hKeep hs
      cases isEven <;> by_cases hp : r % 2 = 0 <;>
        simp [ladPairOp, ladPairVal, applyEvOp, hs, h87, hp, hlt1, hlt2, hK,
          show (r % 2 = 1) ↔ ¬(r % 2 = 0) by omega]
    · have hS := hSet hs
      cases isEven <;> by_cases hp : r % 2 = 0 <;>
        simp [ladPairOp, ladPairVal, applyEvOp, hs, h87, hp, hlt1, hlt2, hS,
          show (r % 2 = 1) ↔ ¬(r % 2 = 0) by omega]

private theorem lad_c3_step_wrap (isEven : Bool) (P : Nat → Nat → Bool) (setAt : Nat → Bool)
    {r : Nat} (hNoNext : P (r + 1) 0 = false) (hAt88 : setAt 88 = false → P r 88 = true) :
    applyEvOp (ladPairOp isEven setAt r 88) (ladPairVal isEven P r 88) =
      ladPairVal isEven P (r + 1) 0 := by
  have hp1 : (r + 1) % 2 = 0 ↔ ¬(r % 2 = 0) := by omega
  have hp2 : (r + 1) % 2 = 1 ↔ r % 2 = 0 := by omega
  have hpos : 0 < r + 1 := Nat.succ_pos r
  cases hs : setAt 88
  · have hP := hAt88 hs
    cases isEven <;> by_cases hp : r % 2 = 0 <;>
      simp [ladPairOp, ladPairVal, applyEvOp, hs, hp, hp1, hp2, hpos, hNoNext, hP,
        show (r % 2 = 1) ↔ ¬(r % 2 = 0) by omega]
  · cases isEven <;> by_cases hp : r % 2 = 0 <;>
      simp [ladPairOp, ladPairVal, applyEvOp, hs, hp, hp1, hp2, hpos, hNoNext,
        show (r % 2 = 1) ↔ ¬(r % 2 = 0) by omega]

private theorem lad_c3_step_254 (isEven : Bool) (P : Nat → Nat → Bool) (setAt : Nat → Bool)
    (hAt88 : setAt 88 = false → P 254 88 = true) :
    applyEvOp (ladPairOp isEven setAt 254 88) (ladPairVal isEven P 254 88) = isEven := by
  cases hs : setAt 88
  · have hP := hAt88 hs
    cases isEven <;> simp [ladPairOp, ladPairVal, applyEvOp, hs, hP]
  · cases isEven <;> simp [ladPairOp, ladPairVal, applyEvOp, hs]

private theorem ladEvExp_c3_eq_pair (r loc b : Nat) (hb : 1 ≤ b) (hb9 : b < 9) :
    ladEvExp (decide (r % 2 = 0)) 3 loc b =
      ladPairOp (decide (b % 2 = 1))
        (if b ≤ 2 then (· == 88) else if b ≤ 4 then (· == 34) else fun _ => false) r loc := by
  rw [ladEvExp_c3 _ _ hb9]
  match b, hb, hb9 with
  | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _
  | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _ =>
    by_cases hp : r % 2 = 0 <;> by_cases h34 : loc = 34 <;>
      by_cases h87 : loc = 87 <;> by_cases h88 : loc = 88 <;>
      simp [ladPairOp, hp, h34, h87, h88]

private def sgCnt (base last d thresh k : Nat) : Nat :=
  if k < base then 0
  else if last ≤ k then 19
  else (k - base) / d + if thresh ≤ (k - base) % d then 1 else 0

private theorem sgCnt_step_eq {base last d thresh k : Nat} (ht0 : 0 < thresh) (htd : thresh < d)
    (hlast : last = base + 19 * d ∨ last = base + 18 * d + thresh)
    (hne : ¬(base ≤ k ∧ k < last ∧ (k - base) % d = thresh - 1)) :
    sgCnt base last d thresh (k + 1) = sgCnt base last d thresh k := by
  unfold sgCnt
  by_cases hltB : k < base
  · by_cases hB1 : k + 1 < base
    · simp [hltB, hB1]
    · have hkB : k + 1 = base := by omega
      have hneL : ¬(last ≤ base) := by rcases hlast with h | h <;> omega
      simp [hltB, hkB, hneL, show ¬(thresh ≤ 0) by omega]
  · by_cases hgeL : last ≤ k
    · simp [hltB, hgeL, show ¬(k + 1 < base) by omega, show last ≤ k + 1 by omega]
    · have hgeB' : ¬(k + 1 < base) := by omega
      by_cases hgeL' : last ≤ k + 1
      · have hkeq : k + 1 = last := by omega
        rcases hlast with hL | hL
        · have hsub : k - base = d * 18 + (d - 1) := by
            have : 19 * d = d * 18 + d := by rw [Nat.mul_comm 19 d, Nat.mul_succ]
            omega
          have hdiv : (k - base) / d = 18 := by
            rw [hsub, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hmod : (k - base) % d = d - 1 := by
            rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          simp [hltB, hgeL, hgeB', hgeL', hdiv, hmod, show thresh ≤ d - 1 by omega]
        · exfalso
          apply hne
          refine ⟨by omega, by omega, ?_⟩
          have hsub : k - base = d * 18 + (thresh - 1) := by
            have h18 : 18 * d = d * 18 := Nat.mul_comm _ _; omega
          rw [hsub, Nat.mul_add_mod]
          exact Nat.mod_eq_of_lt (by omega)
      · have hmodNe : (k - base) % d ≠ thresh - 1 := fun hm => hne ⟨by omega, by omega, hm⟩
        have hdm := Nat.div_add_mod (k - base) d
        have hmlt : (k - base) % d < d := Nat.mod_lt _ (by omega)
        simp only [hltB, hgeL, hgeB', hgeL', ↓reduceIte]
        by_cases hwrap : (k - base) % d = d - 1
        · have hsub : k + 1 - base = d * ((k - base) / d + 1) := by rw [Nat.mul_succ]; omega
          have hdiv' : (k + 1 - base) / d = (k - base) / d + 1 := by
            rw [hsub, Nat.mul_div_right _ (by omega)]
          have hmod' : (k + 1 - base) % d = 0 := by rw [hsub, Nat.mul_mod_right]
          simp [hdiv', hmod', hwrap, show thresh ≤ d - 1 by omega, show ¬(thresh ≤ 0) by omega]
        · have hsub : k + 1 - base = d * ((k - base) / d) + ((k - base) % d + 1) := by omega
          have hltD : (k - base) % d + 1 < d := by omega
          have hdiv' : (k + 1 - base) / d = (k - base) / d := by
            rw [hsub, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hltD, Nat.add_zero]
          have hmod' : (k + 1 - base) % d = (k - base) % d + 1 := by
            rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hltD]
          simp only [hdiv', hmod']
          by_cases hge : thresh ≤ (k - base) % d
          · simp [hge, show thresh ≤ (k - base) % d + 1 by omega]
          · simp [hge, show ¬(thresh ≤ (k - base) % d + 1) by omega]

private theorem sgCnt_step_hit {base last d thresh k : Nat} (ht0 : 0 < thresh) (htd : thresh < d)
    (hlast : last = base + 19 * d ∨ last = base + 18 * d + thresh)
    (hlo : base ≤ k) (hhi : k < last) (hmod : (k - base) % d = thresh - 1) :
    sgCnt base last d thresh (k + 1) = (k - base) / d + 1 := by
  unfold sgCnt
  have hgeB' : ¬(k + 1 < base) := by omega
  by_cases hgeL' : last ≤ k + 1
  · have hdm := Nat.div_add_mod (k - base) d
    have hdiv : (k - base) / d = 18 := by
      have hmul : d * ((k - base) / d) = d * 18 := by
        rcases hlast with hL | hL
        · exfalso
          have hsub : k - base = d * 18 + (d - 1) := by
            have : 19 * d = d * 18 + d := by rw [Nat.mul_comm 19 d, Nat.mul_succ]
            omega
          rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hmod
          omega
        · have h18 : 18 * d = d * 18 := Nat.mul_comm _ _; omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
    simp [hgeB', hgeL', hdiv]
  · have hdm := Nat.div_add_mod (k - base) d
    have hsub : k + 1 - base = d * ((k - base) / d) + thresh := by omega
    have hdiv' : (k + 1 - base) / d = (k - base) / d := by
      rw [hsub, Nat.mul_add_div (by omega), Nat.div_eq_of_lt htd, Nat.add_zero]
    have hmod' : (k + 1 - base) % d = thresh := by
      rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt htd]
    simp [hgeB', hgeL', hdiv', hmod']

private theorem sgCnt_le_of_lt {base last d thresh k r : Nat} (_ht0 : 0 < thresh) (htd : thresh < d)
    (hlast : last = base + 19 * d ∨ last = base + 18 * d + thresh)
    (hr : r < 19) (hlt : k < base + d * r + thresh) :
    sgCnt base last d thresh k ≤ r := by
  unfold sgCnt
  by_cases hltB : k < base
  · simp [hltB]
  · have hneL : ¬(last ≤ k) := by
      have hle : d * r ≤ d * 18 := Nat.mul_le_mul_left d (by omega)
      rw [Nat.mul_comm d 18] at hle
      rcases hlast with hL | hL <;> omega
    simp only [hltB, hneL, ↓reduceIte]
    have hdm := Nat.div_add_mod (k - base) d
    by_cases hm : thresh ≤ (k - base) % d
    · simp only [hm, ↓reduceIte]
      have : (k - base) / d < r := Nat.lt_of_mul_lt_mul_left (a := d) (by omega)
      omega
    · simp only [hm, ↓reduceIte, Nat.add_zero]
      have : (k - base) / d < r + 1 :=
        Nat.lt_of_mul_lt_mul_left (a := d) (by rw [Nat.mul_succ]; omega)
      omega

private theorem sgCnt_le_19 {base last d thresh k : Nat} (_hd : 0 < d) (htd : thresh < d)
    (hlast : last = base + 19 * d ∨ last = base + 18 * d + thresh) :
    sgCnt base last d thresh k ≤ 19 := by
  unfold sgCnt
  split
  · omega
  · split
    · exact Nat.le_refl 19
    · rename_i hge hlt
      have hdm := Nat.div_add_mod (k - base) d
      have hdiv : (k - base) / d < 19 :=
        Nat.lt_of_mul_lt_mul_left (a := d) (by
          rw [Nat.mul_comm d 19]; rcases hlast with hL | hL <;> omega)
      split <;> omega

private theorem x4EvBit_c0_lad17_c3 {q0 q1 q2 q3 r0 : Nat} (hc : X4Causal ⟨q0, q1, q2, q3⟩)
    (hr0 : r0 < 255) (hq0 : q0 = x4LadStart 0 r0 + 17) :
    q3 < x4LadStart 3 (r0 + 1) ∧ (0 < r0 → x4LadStart 3 r0 ≤ q3) := by
  refine ⟨Classical.byContradiction fun hge => ?_, fun hpos => ?_⟩
  · have h073 := (x4Causal_lad_c3_to_all hc hr0 (by change x4LadStart 3 (r0 + 1) ≤ q3; omega)).1
    change x4LadStart 0 r0 + 73 ≤ q0 at h073
    omega
  · have hprev : x4LadStart 0 ((r0 - 1) + 1) ≤ q0 := by
      rw [show r0 - 1 + 1 = r0 by omega]; omega
    have := x4Causal_lad_ge3_of_c0 hc (r := r0 - 1) (by omega) hprev
    rw [show r0 - 1 + 1 = r0 by omega] at this; exact this

/-! ## 2. Per-Bit-Group Proofs (`0/10`, `1..8` at Core 3, `5/6`, `7`, `8`, `9`) -/

private theorem x4EvBit_exp_0_10 {q : Vec4 Nat} {cid : CoreId} {b : Nat} (hb : b = 0 ∨ b = 10) :
    applyEvOp (x4TokEvExp cid (q.get cid) b) (x4EvBit q b) =
      x4EvBit (q.set cid (q.get cid + 1)) b := by
  rcases q with ⟨q0, q1, q2, q3⟩
  rcases hb with rfl | rfl
  · rcases fin4_cases cid with rfl | rfl | rfl | rfl
    · by_cases h16 : q0 = 16
      · subst h16
        simp [x4TokEvExp, initEvExp, x4EvBit, applyEvOp, Vec4.get, Vec4.set, x4L]
      · have hop0 : x4TokEvExp 0 q0 0 = 0 := x4TokEvExp_zero_const 0 q0 0
          (fun _ => by simp [initEvExp, h16]) (fun par _ => by cases par <;> simp [ladEvExp])
          (fun _ _ => by simp [finEvExp]) (fun lt18 _ => by cases lt18 <;> simp [sgEvExp])
        change applyEvOp (x4TokEvExp 0 q0 0) _ = _
        rw [hop0]
        simp only [applyEvOp, x4EvBit, Vec4.set, Vec4.get, fid0_val]
        congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
    · have hop0 : x4TokEvExp 1 q1 0 = 0 := x4TokEvExp_zero_const 1 q1 0
        (fun _ => by simp [initEvExp]) (fun par _ => by cases par <;> simp [ladEvExp])
        (fun _ _ => by simp [finEvExp]) (fun lt18 _ => by cases lt18 <;> simp [sgEvExp])
      change applyEvOp (x4TokEvExp 1 q1 0) _ = _
      rw [hop0]
      rfl
    · have hop0 : x4TokEvExp 2 q2 0 = 0 := x4TokEvExp_zero_const 2 q2 0
        (fun _ => by simp [initEvExp]) (fun par _ => by cases par <;> simp [ladEvExp])
        (fun _ _ => by simp [finEvExp]) (fun lt18 _ => by cases lt18 <;> simp [sgEvExp])
      change applyEvOp (x4TokEvExp 2 q2 0) _ = _
      rw [hop0]
      rfl
    · have hop0 : x4TokEvExp 3 q3 0 = 0 := x4TokEvExp_zero_const 3 q3 0
        (fun _ => by simp [initEvExp]) (fun par _ => by cases par <;> simp [ladEvExp])
        (fun _ _ => by simp [finEvExp]) (fun lt18 _ => by cases lt18 <;> simp [sgEvExp])
      change applyEvOp (x4TokEvExp 3 q3 0) _ = _
      rw [hop0]
      rfl
  · rcases fin4_cases cid with rfl | rfl | rfl | rfl
    · by_cases h17 : q0 = x4FinStart 0 + 17
      · have hop1 : x4TokEvExp 0 q0 10 = 1 := by
          rw [h17]
          have h1 : ¬(x4FinStart 0 + 17 < x4L 0) := by simp [x4FinStart, x4LadStart, x4L, x4R]
          have h2 : ¬(x4FinStart 0 + 17 < x4FinStart 0) := by omega
          have h3 : x4FinStart 0 + 17 < x4SgStart 0 := by simp [x4SgStart, x4FinLen]
          simp only [x4TokEvExp, h1, h2, h3, ↓reduceIte, finEvExp]
          decide
        change applyEvOp (x4TokEvExp 0 q0 10) _ = _
        rw [hop1]
        simp [applyEvOp, x4EvBit, Vec4.set, Vec4.get, h17]
      · have hop0 : x4TokEvExp 0 q0 10 = 0 := x4TokEvExp_zero_const 0 q0 10
          (fun _ => by simp [initEvExp]) (fun par _ => by cases par <;> simp [ladEvExp])
          (fun hge _ => by simp [finEvExp, show q0 - x4FinStart 0 ≠ 17 by omega])
          (fun lt18 _ => by cases lt18 <;> simp [sgEvExp])
        change applyEvOp (x4TokEvExp 0 q0 10) _ = _
        rw [hop0]
        simp only [applyEvOp, x4EvBit, Vec4.set, Vec4.get, fid0_val]
        congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
    · have hop0 : x4TokEvExp 1 q1 10 = 0 := x4TokEvExp_zero_const 1 q1 10
        (fun _ => by simp [initEvExp]) (fun par _ => by cases par <;> simp [ladEvExp])
        (fun _ _ => by simp [finEvExp]) (fun lt18 _ => by cases lt18 <;> simp [sgEvExp])
      change applyEvOp (x4TokEvExp 1 q1 10) _ = _
      rw [hop0]
      rfl
    · have hop0 : x4TokEvExp 2 q2 10 = 0 := x4TokEvExp_zero_const 2 q2 10
        (fun _ => by simp [initEvExp]) (fun par _ => by cases par <;> simp [ladEvExp])
        (fun _ _ => by simp [finEvExp]) (fun lt18 _ => by cases lt18 <;> simp [sgEvExp])
      change applyEvOp (x4TokEvExp 2 q2 10) _ = _
      rw [hop0]
      rfl
    · have hop0 : x4TokEvExp 3 q3 10 = 0 := x4TokEvExp_zero_const 3 q3 10
        (fun _ => by simp [initEvExp]) (fun par _ => by cases par <;> simp [ladEvExp])
        (fun _ _ => by simp [finEvExp]) (fun lt18 _ => by cases lt18 <;> simp [sgEvExp])
      change applyEvOp (x4TokEvExp 3 q3 10) _ = _
      rw [hop0]
      rfl

private def ladP (q0 q1 b r loc : Nat) : Bool :=
  if b ≤ 2 then false
  else if b ≤ 4 then decide (35 ≤ loc)
  else if b ≤ 6 then decide (x4LadStart 1 r + 60 ≤ q1)
  else decide (x4LadStart 0 r + 18 ≤ q0)

private theorem x4EvBit_exp_c3_1_8 {q : Vec4 Nat} (hc : X4Causal q) {b : Nat}
    (hb1 : 1 ≤ b) (hb9 : b < 9) :
    applyEvOp (x4TokEvExp 3 (q.get 3) b) (x4EvBit q b) =
      x4EvBit (q.set 3 (q.get 3 + 1)) b := by
  rcases q with ⟨q0, q1, q2, q3⟩
  change applyEvOp (x4TokEvExp 3 q3 b) (x4EvBit ⟨q0, q1, q2, q3⟩ b) =
    x4EvBit ⟨q0, q1, q2, q3 + 1⟩ b
  by_cases hlt8 : q3 < 8
  · have hop0 : x4TokEvExp 3 q3 b = 0 := by simp [x4TokEvExp, x4L, hlt8, initEvExp]
    rw [hop0]
    by_cases h7 : q3 = 7
    · subst h7
      have hltF8 : 8 < x4FinStart 3 := by simp [x4FinStart, x4LadStart, x4L, x4R]
      have hnoF8 : ¬(x4FinStart 3 ≤ 8) := by omega
      have hno1 : ¬(x4LadStart 1 0 + 60 ≤ q1) := by
        intro hge
        have h3 := (hc.2.2.2.2.1 0 (by decide)).2.2.2.2.2.2.2.2.2.1
          (by change x4LadStart 1 0 + 35 ≤ q1; omega)
        simp [x4LadStart, x4L, x4R] at h3
      match b, hb1, hb9 with
      | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ =>
        simp [x4EvBit, applyEvOp, hnoF8, hno1]
      | 7, _, _ | 8, _, _ =>
        simp [x4EvBit, applyEvOp, hltF8]
    · have h8' : q3 + 1 < 8 := by omega
      match b, hb1, hb9 with
      | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _ =>
        simp [x4EvBit, applyEvOp, hlt8, h8']
  · by_cases hltF : q3 < x4FinStart 3
    · let r := (q3 - 8) / 89
      let loc := (q3 - 8) % 89
      have hr : r < 255 := by
        dsimp only [r]
        simp only [x4FinStart, x4LadStart, x4L, x4R, fid3_val] at hltF
        omega
      have hloc : loc < 89 := Nat.mod_lt _ (by decide)
      have h1 : x4TokEvExp 3 q3 b = ladEvExp (decide (r % 2 = 0)) 3 loc b := by
        simp only [x4TokEvExp, x4L, x4R, fid3_val, hlt8, hltF, ↓reduceIte, r, loc]
      rw [h1, ladEvExp_c3_eq_pair r loc b hb1 hb9]
      have hge8' : ¬(q3 + 1 < 8) := by omega
      have hval : ∀ {a : Nat}, ¬(a < 8) → a < x4FinStart 3 →
          x4EvBit ⟨q0, q1, q2, a⟩ b =
            ladPairVal (decide (b % 2 = 1)) (ladP q0 q1 b) ((a - 8) / 89) ((a - 8) % 89) := by
        intro a ha8 haF
        have haNoF : ¬(x4FinStart 3 ≤ a) := by omega
        match b, hb1, hb9 with
        | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ =>
          simp [x4EvBit, ladPairVal, ladP, ha8, haNoF, Bool.and_assoc]
        | 7, _, _ | 8, _, _ =>
          simp [x4EvBit, ladPairVal, ladP, ha8, haF, Bool.and_assoc]
      rw [hval hlt8 hltF]
      change applyEvOp (ladPairOp (decide (b % 2 = 1)) _ r loc)
        (ladPairVal (decide (b % 2 = 1)) (ladP q0 q1 b) r loc) = _
      by_cases h88 : loc = 88
      · have hnext : q3 + 1 = x4LadStart 3 (r + 1) := by
          simp only [x4LadStart, x4L, x4R, fid3_val]
          have := Nat.div_add_mod (q3 - 8) 89; omega
        have h387 : x4LadStart 3 r + 87 ≤ q3 := by
          simp only [x4LadStart, x4L, x4R, fid3_val]
          have := Nat.div_add_mod (q3 - 8) 89; omega
        have h1at88 : x4LadStart 1 r + 60 ≤ q1 :=
          x4Causal_lad_c3_59_to_c1 hc hr (by change x4LadStart 3 r + 59 ≤ q3; omega)
        have h0at88 : x4LadStart 0 r + 18 ≤ q0 := by
          have := x4Causal_lad_c3_87_to_c0 hc hr (by change x4LadStart 3 r + 87 ≤ q3; omega)
          change x4LadStart 0 r + 73 ≤ q0 at this
          omega
        by_cases h254 : r = 254
        · have hqF : q3 + 1 = x4FinStart 3 := by rw [hnext, h254]; rfl
          have hfin : x4EvBit ⟨q0, q1, q2, q3 + 1⟩ b = decide (b % 2 = 1) := by
            rw [hqF]
            have hge8F : ¬(x4FinStart 3 < 8) := by simp [x4FinStart, x4LadStart, x4L, x4R]
            match b, hb1, hb9 with
            | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ =>
              simp [x4EvBit, hge8F]
            | 7, _, _ =>
              have h0ltF : q0 < x4FinStart 0 := Classical.byContradiction fun hge => by
                have h3 := x4Causal_lad_ge3_of_c0 hc (r := 254) (by decide)
                  (by change x4FinStart 0 ≤ q0; omega)
                change x4FinStart 3 ≤ q3 at h3
                omega
              have h0ltS : q0 < x4SgStart 0 := by simp [x4SgStart, x4FinLen]; omega
              simp [x4EvBit, hge8F, h0ltS, show q0 < x4FinStart 0 + 17 by omega]
            | 8, _, _ =>
              have h1ltS : q1 < x4SgStart 1 := Classical.byContradiction fun hge => by
                have h3 := x4Causal_lad_ge3_of_c1 hc (r := 254) (by decide)
                  (by change x4FinStart 1 ≤ q1
                      simp only [x4SgStart, x4FinLen, fid1_val] at hge; omega)
                change x4FinStart 3 ≤ q3 at h3
                omega
              simp [x4EvBit, hge8F, h1ltS]
          rw [hfin, h88, h254]
          refine lad_c3_step_254 _ (ladP q0 q1 b) _ fun hns => ?_
          match b, hb1, hb9 with
          | 1, _, _ | 2, _, _ => simp at hns
          | 3, _, _ | 4, _, _ => rfl
          | 5, _, _ | 6, _, _ =>
            simp [ladP, show x4LadStart 1 254 + 60 ≤ q1 by simpa [h254] using h1at88]
          | 7, _, _ | 8, _, _ =>
            simp [ladP, show x4LadStart 0 254 + 18 ≤ q0 by simpa [h254] using h0at88]
        · have hltF2 : q3 + 1 < x4FinStart 3 := by
            rw [hnext]
            simp only [x4FinStart, x4LadStart, x4L, x4R, fid3_val]
            omega
          have hdiv' : (q3 + 1 - 8) / 89 = r + 1 := by
            rw [hnext]
            simp only [x4LadStart, x4L, x4R, fid3_val]
            omega
          have hmod' : (q3 + 1 - 8) % 89 = 0 := by
            rw [hnext]
            simp only [x4LadStart, x4L, x4R, fid3_val]
            omega
          rw [hval hge8' hltF2, hdiv', hmod', h88]
          refine lad_c3_step_wrap _ (ladP q0 q1 b) _ ?_ ?_
          · match b, hb1, hb9 with
            | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ => rfl
            | 5, _, _ | 6, _, _ =>
              have hno : ¬(x4LadStart 1 (r + 1) + 60 ≤ q1) := fun hge => by
                have h3 := x4Causal_lad_ge3_of_c1 hc hr (by change x4LadStart 1 (r + 1) ≤ q1; omega)
                change x4LadStart 3 (r + 1) ≤ q3 at h3
                omega
              simp [ladP, hno]
            | 7, _, _ | 8, _, _ =>
              have hno : ¬(x4LadStart 0 (r + 1) + 18 ≤ q0) := fun hge => by
                have h3 := x4Causal_lad_ge3_of_c0 hc hr (by change x4LadStart 0 (r + 1) ≤ q0; omega)
                change x4LadStart 3 (r + 1) ≤ q3 at h3
                omega
              simp [ladP, hno]
          · intro hns
            match b, hb1, hb9 with
            | 1, _, _ | 2, _, _ => simp at hns
            | 3, _, _ | 4, _, _ => rfl
            | 5, _, _ | 6, _, _ => simp [ladP, h1at88]
            | 7, _, _ | 8, _, _ => simp [ladP, h0at88]
      · have hltF2 : q3 + 1 < x4FinStart 3 := by
          simp only [x4FinStart, x4LadStart, x4L, x4R, fid3_val] at hltF ⊢
          have := Nat.div_add_mod (q3 - 8) 89; omega
        have hdiv' : (q3 + 1 - 8) / 89 = r := by
          have := Nat.div_add_mod (q3 - 8) 89; omega
        have hmod' : (q3 + 1 - 8) % 89 = loc + 1 := by
          have := Nat.div_add_mod (q3 - 8) 89; omega
        rw [hval hge8' hltF2, hdiv', hmod']
        refine lad_c3_step_in _ (ladP q0 q1 b) _ (by omega) ?_ ?_ ?_
        · match b, hb1, hb9 with
          | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _ => rfl
        · intro hs
          match b, hb1, hb9 with
          | 1, _, _ | 2, _, _ => simp at hs; omega
          | 3, _, _ | 4, _, _ => simp at hs; simp [ladP, hs]
          | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _ => simp at hs
        · intro hns
          match b, hb1, hb9 with
          | 1, _, _ | 2, _, _ | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _ => rfl
          | 3, _, _ | 4, _, _ =>
            have hne34 : loc ≠ 34 := by simpa using hns
            change decide (35 ≤ loc) = decide (35 ≤ loc + 1)
            congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
    · have hgeF : x4FinStart 3 ≤ q3 := by omega
      have hgeF' : x4FinStart 3 ≤ q3 + 1 := by omega
      have hge8' : ¬(q3 + 1 < 8) := by omega
      have hltF' : ¬(q3 + 1 < x4FinStart 3) := by omega
      have hop0 : x4TokEvExp 3 q3 b = 0 := by
        simp only [x4TokEvExp, x4L, fid3_val, hlt8, hltF, ↓reduceIte]
        by_cases h3 : q3 < x4SgStart 3
        · simp [h3, finEvExp, fid3_val]
        · simp only [h3, ↓reduceIte]
          by_cases h4 : q3 < x4LastStart 3
          · simp [h4, sgEvExp, fid3_val]
          · simp [h4]
      rw [hop0]
      match b, hb1, hb9 with
      | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ =>
        simp [applyEvOp, x4EvBit, hlt8, hge8', hgeF, hgeF']
      | 7, _, _ | 8, _, _ =>
        simp [applyEvOp, x4EvBit, hlt8, hge8', hltF, hltF']

private theorem x4EvBit_exp_1_4_non3 {q : Vec4 Nat} {cid : CoreId} (hne3 : cid ≠ 3)
    {b : Nat} (hb : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4) :
    applyEvOp (x4TokEvExp cid (q.get cid) b) (x4EvBit q b) =
      x4EvBit (q.set cid (q.get cid + 1)) b := by
  rcases q with ⟨q0, q1, q2, q3⟩
  rcases fin4_cases cid with rfl | rfl | rfl | rfl
  · have hop0 : x4TokEvExp 0 q0 b = 0 := x4TokEvExp_zero_const 0 q0 b
      (fun _ => by rcases hb with rfl | rfl | rfl | rfl <;> simp [initEvExp])
      (fun par _ => by rcases hb with rfl | rfl | rfl | rfl <;> cases par <;> simp [ladEvExp])
      (fun _ _ => by rcases hb with rfl | rfl | rfl | rfl <;> simp [finEvExp])
      (fun lt18 _ => by rcases hb with rfl | rfl | rfl | rfl <;> cases lt18 <;> simp [sgEvExp])
    change applyEvOp (x4TokEvExp 0 q0 b) _ = _
    rw [hop0]
    rcases hb with rfl | rfl | rfl | rfl <;> rfl
  · have hop0 : x4TokEvExp 1 q1 b = 0 := x4TokEvExp_zero_const 1 q1 b
      (fun _ => by rcases hb with rfl | rfl | rfl | rfl <;> simp [initEvExp])
      (fun par _ => by rcases hb with rfl | rfl | rfl | rfl <;> cases par <;> simp [ladEvExp])
      (fun _ _ => by rcases hb with rfl | rfl | rfl | rfl <;> simp [finEvExp])
      (fun lt18 _ => by rcases hb with rfl | rfl | rfl | rfl <;> cases lt18 <;> simp [sgEvExp])
    change applyEvOp (x4TokEvExp 1 q1 b) _ = _
    rw [hop0]
    rcases hb with rfl | rfl | rfl | rfl <;> rfl
  · have hop0 : x4TokEvExp 2 q2 b = 0 := x4TokEvExp_zero_const 2 q2 b
      (fun _ => by rcases hb with rfl | rfl | rfl | rfl <;> simp [initEvExp])
      (fun par _ => by rcases hb with rfl | rfl | rfl | rfl <;> cases par <;> simp [ladEvExp])
      (fun _ _ => by rcases hb with rfl | rfl | rfl | rfl <;> simp [finEvExp])
      (fun lt18 _ => by rcases hb with rfl | rfl | rfl | rfl <;> cases lt18 <;> simp [sgEvExp])
    change applyEvOp (x4TokEvExp 2 q2 b) _ = _
    rw [hop0]
    rcases hb with rfl | rfl | rfl | rfl <;> rfl
  · exact absurd rfl hne3

private theorem x4EvBit_exp_5_6_non3 {q : Vec4 Nat} {cid : CoreId} (hc : X4Causal q)
    (hne3 : cid ≠ 3) {b : Nat} (hb : b = 5 ∨ b = 6) :
    applyEvOp (x4TokEvExp cid (q.get cid) b) (x4EvBit q b) =
      x4EvBit (q.set cid (q.get cid + 1)) b := by
  rcases q with ⟨q0, q1, q2, q3⟩
  rcases fin4_cases cid with rfl | rfl | rfl | rfl
  · have hop0 : x4TokEvExp 0 q0 b = 0 := x4TokEvExp_zero_const 0 q0 b
      (fun _ => by rcases hb with rfl | rfl <;> simp [initEvExp])
      (fun par _ => by rcases hb with rfl | rfl <;> cases par <;> simp [ladEvExp])
      (fun _ _ => by rcases hb with rfl | rfl <;> simp [finEvExp])
      (fun lt18 _ => by rcases hb with rfl | rfl <;> cases lt18 <;> simp [sgEvExp])
    change applyEvOp (x4TokEvExp 0 q0 b) _ = _
    rw [hop0]
    rcases hb with rfl | rfl <;> rfl
  · change applyEvOp (x4TokEvExp 1 q1 b) (x4EvBit ⟨q0, q1, q2, q3⟩ b) =
      x4EvBit ⟨q0, q1 + 1, q2, q3⟩ b
    have hSame : (∀ r < 255, q1 ≠ x4LadStart 1 r + 59) → x4TokEvExp 1 q1 b = 0 →
        applyEvOp (x4TokEvExp 1 q1 b) (x4EvBit ⟨q0, q1, q2, q3⟩ b) =
          x4EvBit ⟨q0, q1 + 1, q2, q3⟩ b := by
      intro hne hop0
      rw [hop0]
      dsimp only [applyEvOp]
      rcases hb with rfl | rfl <;>
        (by_cases hlt8 : q3 < 8
         · simp [x4EvBit, hlt8]
         · by_cases hgeF : x4FinStart 3 ≤ q3
           · simp [x4EvBit, hlt8, hgeF]
           · have hr : (q3 - 8) / 89 < 255 := by
               simp only [x4FinStart, x4LadStart, x4L, x4R, fid3_val] at hgeF
               omega
             have hneR := hne ((q3 - 8) / 89) hr
             simp only [x4EvBit, hlt8, hgeF, ↓reduceIte]
             congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩)
    by_cases hlt9 : q1 < 9
    · refine hSame (fun r _ => by simp [x4LadStart, x4L, x4R]; omega) ?_
      simp [x4TokEvExp, x4L, hlt9, initEvExp]
    · by_cases hltF1 : q1 < x4FinStart 1
      · let r1 := (q1 - 9) / 61
        let loc1 := (q1 - 9) % 61
        have hr1 : r1 < 255 := by
          dsimp only [r1]
          simp only [x4FinStart, x4LadStart, x4L, x4R, fid1_val] at hltF1
          omega
        have hq1Eq : q1 = x4LadStart 1 r1 + loc1 := by
          dsimp only [r1, loc1]
          simp only [x4LadStart, x4L, x4R, fid1_val]
          have := Nat.div_add_mod (q1 - 9) 61; omega
        by_cases h59 : loc1 = 59
        · have hL := hc.2.2.2.2.1 r1 hr1
          have he3lo : x4LadStart 3 r1 + 35 ≤ q3 := hL.2.2.2.2.2.2.2.2.2.1 (by
            change x4LadStart 1 r1 + 35 ≤ q1; omega)
          have he3hi : q3 < x4LadStart 3 (r1 + 1) := Classical.byContradiction fun hge => by
            have h160 :=
              (x4Causal_lad_c3_to_all hc hr1 (by change x4LadStart 3 (r1 + 1) ≤ q3; omega)).2.1
            change x4LadStart 1 r1 + 60 ≤ q1 at h160
            omega
          have ⟨hdiv3, _⟩ := lad_e3_div (e3 := q3) (r := r1) (by omega) he3hi
          have hge8 : ¬(q3 < 8) := by have := lad_e3_ge8 (r := r1); omega
          have hltF3 : ¬(x4FinStart 3 ≤ q3) := by have := fin3_ge_lad hr1; omega
          have h1 : x4TokEvExp 1 q1 b = ladEvExp (decide (r1 % 2 = 0)) 1 59 b := by
            simp only [x4TokEvExp, x4L, x4R, fid1_val, hlt9, hltF1, ↓reduceIte,
              show (q1 - 9) / 61 = r1 from rfl, show (q1 - 9) % 61 = loc1 from rfl, h59]
          rw [h1, ladEvExp_c1]
          have hyes : x4LadStart 1 r1 + 60 ≤ q1 + 1 := by omega
          by_cases hpar : r1 % 2 = 0
          · rcases hb with rfl | rfl
            · simp [x4EvBit, hge8, hltF3, hdiv3, hpar, hyes, applyEvOp]
            · simp [x4EvBit, hge8, hltF3, hdiv3, hpar, applyEvOp]
          · rcases hb with rfl | rfl
            · simp [x4EvBit, hge8, hltF3, hdiv3, hpar, applyEvOp]
            · simp [x4EvBit, hge8, hltF3, hdiv3, show r1 % 2 = 1 by omega, hyes, applyEvOp]
        · refine hSame (fun r _ heq => h59 ?_) ?_
          · dsimp only [loc1]; simp only [x4LadStart, x4L, x4R, fid1_val] at heq; omega
          · simp only [x4TokEvExp, x4L, x4R, fid1_val, hlt9, hltF1, ↓reduceIte, ladEvExp_c1,
              show (q1 - 9) % 61 = loc1 from rfl, h59, false_and]
      · refine hSame (fun r hr => by
            simp only [x4FinStart, x4LadStart, x4L, x4R, fid1_val] at hltF1 ⊢; omega) ?_
        exact x4TokEvExp_zero 1 q1 b
          (fun h => by simp [x4L] at h; omega) (fun _ h => absurd h hltF1)
          (fun _ _ => by rcases hb with rfl | rfl <;> simp [finEvExp])
          (fun _ _ => by
            cases decide ((q1 - x4SgStart 1) / x4SgR 1 < 18) <;>
              rcases hb with rfl | rfl <;> simp [sgEvExp])
  · have hop0 : x4TokEvExp 2 q2 b = 0 := x4TokEvExp_zero_const 2 q2 b
      (fun _ => by rcases hb with rfl | rfl <;> simp [initEvExp])
      (fun par _ => by rcases hb with rfl | rfl <;> cases par <;> simp [ladEvExp])
      (fun _ _ => by rcases hb with rfl | rfl <;> simp [finEvExp])
      (fun lt18 _ => by rcases hb with rfl | rfl <;> cases lt18 <;> simp [sgEvExp])
    change applyEvOp (x4TokEvExp 2 q2 b) _ = _
    rw [hop0]
    rcases hb with rfl | rfl <;> rfl
  · exact absurd rfl hne3

private theorem x4EvBit_exp_9 {q : Vec4 Nat} {cid : CoreId} (hc : X4Causal q) :
    applyEvOp (x4TokEvExp cid (q.get cid) 9) (x4EvBit q 9) =
      x4EvBit (q.set cid (q.get cid + 1)) 9 := by
  rcases q with ⟨q0, q1, q2, q3⟩
  have hbit9 : ∀ a c, x4EvBit ⟨a, q1, c, q3⟩ 9 =
      decide (sgCnt (x4SgStart 0) (x4LastStart 0) 13 11 a <
        sgCnt (x4SgStart 2) (x4LastStart 2) 12 10 c) := fun _ _ => rfl
  have hL0 : x4LastStart 0 = x4SgStart 0 + 19 * 13 := rfl
  have hL2 : x4LastStart 2 = x4SgStart 2 + 19 * 12 := rfl
  rcases fin4_cases cid with rfl | rfl | rfl | rfl
  · change applyEvOp (x4TokEvExp 0 q0 9) (x4EvBit ⟨q0, q1, q2, q3⟩ 9) =
      x4EvBit ⟨q0 + 1, q1, q2, q3⟩ 9
    rw [hbit9 q0 q2, hbit9 (q0 + 1) q2]
    by_cases hhit : x4SgStart 0 ≤ q0 ∧ q0 < x4LastStart 0 ∧ (q0 - x4SgStart 0) % 13 = 10
    · rcases hhit with ⟨hlo, hhi, hmod⟩
      have h1 : ¬(q0 < x4L 0) := by
        simp only [x4SgStart, x4FinStart, x4LadStart, x4L, x4R, x4FinLen, fid0_val] at hlo ⊢
        omega
      have h2 : ¬(q0 < x4FinStart 0) := by simp only [x4SgStart, x4FinLen, fid0_val] at hlo; omega
      have h3 : ¬(q0 < x4SgStart 0) := by omega
      have hop2 : x4TokEvExp 0 q0 9 = 2 := by
        simp only [x4TokEvExp, h1, h2, h3, hhi, ↓reduceIte, sgEvExp, x4SgR, fid0_val, hmod]
        rfl
      rw [hop2]
      dsimp only [applyEvOp]
      rw [sgCnt_step_hit (by decide) (by decide) (.inl hL0) hlo hhi hmod]
      let r := (q0 - x4SgStart 0) / 13
      have hr : r < 19 := by dsimp only [r]; omega
      have hle2 : sgCnt (x4SgStart 2) (x4LastStart 2) 12 10 q2 ≤ r + 1 := by
        by_cases hr18 : r = 18
        · rw [hr18]; exact sgCnt_le_19 (by decide) (by decide) (.inl hL2)
        · have hr' : r + 1 < 19 := by omega
          have hq2lt : q2 < x4SgStart 2 + 12 * (r + 1) + 10 :=
            Classical.byContradiction fun hge => by
              have h2ge : x4SgPos 2 (r + 1) + 1 ≤ q2 := by
                simp only [x4SgPos, x4SgR, fid2_val]
                omega
              have h1ge := (hc.2.2.2.2.2.2.2.2.2.2.2.1 (r + 1) hr').1 (by omega) h2ge
              have h1ge' : x4SgPos 1 r + 6 ≤ q1 := by
                simp only [x4SgPos, x4SgR, fid1_val] at h1ge ⊢
                omega
              have h0ge := (hc.2.2.2.2.2.2.2.2.2.2.2.1 r hr).2.2.2.2.2 h1ge'
              have hdm := Nat.div_add_mod (q0 - x4SgStart 0) 13
              simp only [x4SgPos, x4SgR, fid0_val] at h0ge
              omega
          exact sgCnt_le_of_lt (by decide) (by decide) (.inl hL2) hr' hq2lt
      exact (decide_eq_false (Nat.not_lt.mpr hle2)).symm
    · have hop0 : x4TokEvExp 0 q0 9 = 0 := x4TokEvExp_zero 0 q0 9
        (fun _ => by simp [initEvExp])
        (fun _ _ => by cases decide ((q0 - x4L 0) / x4R 0 % 2 = 0) <;> simp [ladEvExp])
        (fun _ _ => by simp [finEvExp])
        (fun hge hlt => by
          have hm : (q0 - x4SgStart 0) % 13 ≠ 10 := fun h => hhit ⟨hge, hlt, h⟩
          cases decide ((q0 - x4SgStart 0) / x4SgR 0 < 18) <;> simp [sgEvExp, x4SgR, hm])
      rw [hop0, sgCnt_step_eq (by decide) (by decide) (.inl hL0) hhit]; rfl
  · have hop0 : x4TokEvExp 1 q1 9 = 0 := x4TokEvExp_zero_const 1 q1 9
      (fun _ => by simp [initEvExp]) (fun par _ => by cases par <;> simp [ladEvExp])
      (fun _ _ => by simp [finEvExp]) (fun lt18 _ => by cases lt18 <;> simp [sgEvExp])
    change applyEvOp (x4TokEvExp 1 q1 9) _ = _
    rw [hop0]
    rfl
  · change applyEvOp (x4TokEvExp 2 q2 9) (x4EvBit ⟨q0, q1, q2, q3⟩ 9) =
      x4EvBit ⟨q0, q1, q2 + 1, q3⟩ 9
    rw [hbit9 q0 q2, hbit9 q0 (q2 + 1)]
    by_cases hhit : x4SgStart 2 ≤ q2 ∧ q2 < x4LastStart 2 ∧ (q2 - x4SgStart 2) % 12 = 9
    · rcases hhit with ⟨hlo, hhi, hmod⟩
      have h1 : ¬(q2 < x4L 2) := by
        simp only [x4SgStart, x4FinStart, x4LadStart, x4L, x4R, x4FinLen, fid2_val] at hlo ⊢
        omega
      have h2 : ¬(q2 < x4FinStart 2) := by simp only [x4SgStart, x4FinLen, fid2_val] at hlo; omega
      have h3 : ¬(q2 < x4SgStart 2) := by omega
      have hop1 : x4TokEvExp 2 q2 9 = 1 := by
        simp only [x4TokEvExp, h1, h2, h3, hhi, ↓reduceIte, sgEvExp, x4SgR, fid2_val, hmod]
        rfl
      rw [hop1]
      dsimp only [applyEvOp]
      rw [sgCnt_step_hit (by decide) (by decide) (.inl hL2) hlo hhi hmod]
      let r := (q2 - x4SgStart 2) / 12
      have hr : r < 19 := by dsimp only [r]; omega
      have hq0lt : q0 < x4SgStart 0 + 13 * r + 11 := Classical.byContradiction fun hge => by
        have h0ge : x4SgPos 0 r + 10 ≤ q0 := by simp only [x4SgPos, x4SgR, fid0_val]; omega
        have h2ge := (hc.2.2.2.2.2.2.2.2.2.2.2.1 r hr).2.2.2.2.1 h0ge
        have hdm := Nat.div_add_mod (q2 - x4SgStart 2) 12
        simp only [x4SgPos, x4SgR, fid2_val] at h2ge
        omega
      have hle0 : sgCnt (x4SgStart 0) (x4LastStart 0) 13 11 q0 ≤ r :=
        sgCnt_le_of_lt (by decide) (by decide) (.inl hL0) hr hq0lt
      exact (decide_eq_true (Nat.lt_succ_of_le hle0)).symm
    · have hop0 : x4TokEvExp 2 q2 9 = 0 := x4TokEvExp_zero 2 q2 9
        (fun _ => by simp [initEvExp])
        (fun _ _ => by cases decide ((q2 - x4L 2) / x4R 2 % 2 = 0) <;> simp [ladEvExp])
        (fun _ _ => by simp [finEvExp])
        (fun hge hlt => by
          have hm : (q2 - x4SgStart 2) % 12 ≠ 9 := fun h => hhit ⟨hge, hlt, h⟩
          cases decide ((q2 - x4SgStart 2) / x4SgR 2 < 18) <;> simp [sgEvExp, x4SgR, hm])
      rw [hop0, sgCnt_step_eq (by decide) (by decide) (.inl hL2) hhit]; rfl
  · have hop0 : x4TokEvExp 3 q3 9 = 0 := x4TokEvExp_zero_const 3 q3 9
      (fun _ => by simp [initEvExp]) (fun par _ => by cases par <;> simp [ladEvExp])
      (fun _ _ => by simp [finEvExp]) (fun lt18 _ => by cases lt18 <;> simp [sgEvExp, fid3_val])
    change applyEvOp (x4TokEvExp 3 q3 9) _ = _
    rw [hop0]
    rfl

private theorem min19_div13_step_eq {a base : Nat} (hge : base ≤ a)
    (hne : ¬(base ≤ a ∧ a < base + 19 * 13 ∧ (a - base) % 13 = 12)) :
    min 19 ((a - base) / 13) = min 19 ((a + 1 - base) / 13) := by omega

private theorem min19_div13_step_hit {a base : Nat} (hlo : base ≤ a) (hhi : a < base + 19 * 13)
    (hmod : (a - base) % 13 = 12) :
    min 19 ((a + 1 - base) / 13) = (a - base) / 13 + 1 := by omega

private theorem min19_div13_le_of_lt {a base r : Nat} (hlt : a < base + 13 * (r + 1) + 9) :
    min 19 ((a - base) / 13) ≤ r + 1 := by omega

private theorem div13_lt_19 {a base : Nat} (h : a < base + 19 * 13) : (a - base) / 13 < 19 := by
  omega

private theorem div13_contra {a base : Nat} (h : base + 13 * ((a - base) / 13) + 13 ≤ a) :
    False := by omega

private theorem x4EvBit_exp_7_non3 {q : Vec4 Nat} {cid : CoreId} (hc : X4Causal q)
    (hne3 : cid ≠ 3) :
    applyEvOp (x4TokEvExp cid (q.get cid) 7) (x4EvBit q 7) =
      x4EvBit (q.set cid (q.get cid + 1)) 7 := by
  rcases q with ⟨q0, q1, q2, q3⟩
  have hL1 : x4LastStart 1 = x4SgStart 1 + 18 * 12 + 7 := rfl
  have hL0 : x4LastStart 0 = x4SgStart 0 + 19 * 13 := rfl
  have hc1Eq : ∀ a, (if x4LastStart 1 ≤ a then 19
      else if a < x4SgStart 1 then 0
      else (a - x4SgStart 1) / 12 + if 7 ≤ (a - x4SgStart 1) % 12 then 1 else 0) =
      sgCnt (x4SgStart 1) (x4LastStart 1) 12 7 a := fun a => by
    unfold sgCnt
    by_cases h1 : a < x4SgStart 1
    · have hne : ¬(x4LastStart 1 ≤ a) := by omega
      simp [h1, hne]
    · simp [h1]
  rcases fin4_cases cid with rfl | rfl | rfl | rfl
  · change applyEvOp (x4TokEvExp 0 q0 7) (x4EvBit ⟨q0, q1, q2, q3⟩ 7) =
      x4EvBit ⟨q0 + 1, q1, q2, q3⟩ 7
    have hSameLad : (∀ r < 255, q0 ≠ x4LadStart 0 r + 17) →
        q0 ≠ x4FinStart 0 + 16 →
        ¬(x4SgStart 0 ≤ q0 ∧ q0 < x4LastStart 0 ∧ (q0 - x4SgStart 0) % 13 = 12) →
        x4TokEvExp 0 q0 7 = 0 →
        applyEvOp (x4TokEvExp 0 q0 7) (x4EvBit ⟨q0, q1, q2, q3⟩ 7) =
          x4EvBit ⟨q0 + 1, q1, q2, q3⟩ 7 := by
      intro hneL hneF hneS hop0
      rw [hop0]
      dsimp only [applyEvOp]
      by_cases hlt8 : q3 < 8
      · have hne0 := hneL 0 (by decide)
        simp only [x4EvBit, hlt8, ↓reduceIte]
        congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
      · by_cases hltF3 : q3 < x4FinStart 3
        · have hr : (q3 - 8) / 89 < 255 := by
            simp only [x4FinStart, x4LadStart, x4L, x4R, fid3_val] at hltF3
            omega
          have hneR := hneL ((q3 - 8) / 89) hr
          simp only [x4EvBit, hlt8, hltF3, ↓reduceIte]
          congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
        · by_cases hltS : q0 < x4SgStart 0
          · by_cases hS1 : q0 + 1 < x4SgStart 0
            · simp only [x4EvBit, hlt8, hltF3, hltS, hS1, ↓reduceIte]
              congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
            · have hqS : q0 + 1 = x4SgStart 0 := by omega
              have hnotF : ¬(q0 < x4FinStart 0 + 17) := by
                simp only [x4SgStart, x4FinLen, fid0_val] at hqS
                omega
              simp [x4EvBit, hlt8, hltF3, hltS, hnotF, hqS]
          · have hgeS' : ¬(q0 + 1 < x4SgStart 0) := by omega
            have hminEq : min 19 ((q0 - x4SgStart 0) / 13) =
                min 19 ((q0 + 1 - x4SgStart 0) / 13) :=
              min19_div13_step_eq (Nat.le_of_not_lt hltS) (hL0 ▸ hneS)
            simp only [x4EvBit, hlt8, hltF3, hltS, hgeS', ↓reduceIte, hminEq]
    by_cases hlt41 : q0 < 41
    · refine hSameLad (fun r _ => by simp [x4LadStart, x4L, x4R]; omega)
        (by simp [x4FinStart, x4LadStart, x4L, x4R]; omega)
        (fun h => by simp [x4SgStart, x4FinStart, x4LadStart, x4L, x4R, x4FinLen] at h; omega)
        (by simp [x4TokEvExp, x4L, hlt41, initEvExp])
    · by_cases hltF0 : q0 < x4FinStart 0
      · let r0 := (q0 - 41) / 74
        let loc0 := (q0 - 41) % 74
        have hr0 : r0 < 255 := by
          dsimp only [r0]
          simp only [x4FinStart, x4LadStart, x4L, x4R, fid0_val] at hltF0
          omega
        have hq0Eq : q0 = x4LadStart 0 r0 + loc0 := by
          dsimp only [r0, loc0]
          simp only [x4LadStart, x4L, x4R, fid0_val]
          have := Nat.div_add_mod (q0 - 41) 74; omega
        by_cases h17 : loc0 = 17
        · have ⟨he3hi, he3lo⟩ := x4EvBit_c0_lad17_c3 hc hr0 (by omega)
          have hltF3 : q3 < x4FinStart 3 := by have := fin3_ge_lad hr0; omega
          have hop : x4TokEvExp 0 q0 7 = ladEvExp (decide (r0 % 2 = 0)) 0 17 7 := by
            simp only [x4TokEvExp, x4L, x4R, fid0_val, hlt41, hltF0, ↓reduceIte,
              show (q0 - 41) / 74 = r0 from rfl, show (q0 - 41) % 74 = loc0 from rfl, h17]
          rw [hop, ladEvExp_c0]
          by_cases hpar : r0 % 2 = 0
          · by_cases hlt8 : q3 < 8
            · have hr00 : r0 = 0 := Classical.byContradiction fun hnz => by
                have := he3lo (by omega); have := lad_e3_ge8 (r := r0); omega
              simp [x4EvBit, hlt8, applyEvOp, hr00, hq0Eq, h17]
            · have hlo3 : x4LadStart 3 r0 ≤ q3 := by
                by_cases h0 : r0 = 0
                · rw [h0]; simp [x4LadStart, x4L]; omega
                · exact he3lo (by omega)
              have ⟨hdiv3, _⟩ := lad_e3_div (e3 := q3) (r := r0) hlo3 he3hi
              simp [x4EvBit, hlt8, hltF3, hdiv3, hpar, applyEvOp, hq0Eq, h17]
          · have hpos0 : 0 < r0 := by omega
            have hge8 : ¬(q3 < 8) := by have := he3lo hpos0; have := lad_e3_ge8 (r := r0); omega
            have ⟨hdiv3, _⟩ := lad_e3_div (e3 := q3) (r := r0) (he3lo hpos0) he3hi
            simp [x4EvBit, hge8, hltF3, hdiv3, hpar, applyEvOp]
        · refine hSameLad (fun r _ heq => h17 ?_) (by omega)
            (fun h => by simp [x4SgStart, x4FinLen] at h; omega) ?_
          · dsimp only [loc0]; simp only [x4LadStart, x4L, x4R, fid0_val] at heq; omega
          · simp only [x4TokEvExp, x4L, x4R, fid0_val, hlt41, hltF0, ↓reduceIte, ladEvExp_c0,
              show (q0 - 41) % 74 = loc0 from rfl, h17, false_and]
      · by_cases h16 : q0 = x4FinStart 0 + 16
        · have hgeF3 : x4FinStart 3 ≤ q3 := x4Causal_lad_ge3_of_c0 hc (r := 254) (by omega)
            (by change x4FinStart 0 ≤ q0; omega)
          have hge8 : ¬(q3 < 8) := by simp [x4FinStart, x4LadStart, x4L, x4R] at hgeF3; omega
          have hltF3 : ¬(q3 < x4FinStart 3) := by omega
          have hltS0 : q0 < x4SgStart 0 := by rw [h16]; simp [x4SgStart, x4FinLen]
          have hltS1 : q0 + 1 < x4SgStart 0 := by rw [h16]; simp [x4SgStart, x4FinLen]
          have hop2 : x4TokEvExp 0 q0 7 = 2 := by
            rw [h16]
            have c1 : ¬(x4FinStart 0 + 16 < x4L 0) := by simp [x4FinStart, x4LadStart, x4L, x4R]
            have c2 : ¬(x4FinStart 0 + 16 < x4FinStart 0) := by omega
            have c3 : x4FinStart 0 + 16 < x4SgStart 0 := by simp [x4SgStart, x4FinLen]
            simp only [x4TokEvExp, c1, c2, c3, ↓reduceIte, finEvExp]
            decide
          rw [hop2]
          have hltS1' : x4FinStart 0 + 16 + 1 < x4SgStart 0 := h16 ▸ hltS1
          simp [applyEvOp, x4EvBit, hge8, hltF3, h16, hltS1']
        · by_cases hhit : x4SgStart 0 ≤ q0 ∧ q0 < x4LastStart 0 ∧ (q0 - x4SgStart 0) % 13 = 12
          · rcases hhit with ⟨hlo, hhi, hmod⟩
            have h3ge : x4TotLen 3 ≤ q3 := (x4Causal_sgStart_c0_to_all hc hlo).2.2
            have htot3 : x4TotLen 3 = x4FinStart 3 + 16 := by
              simp only [x4TotLen, x4LastStart, x4LastLen, x4SgStart, x4FinStart, x4FinLen,
                x4LadStart, x4L, x4R]
            rw [htot3] at h3ge
            have hge8 : ¬(q3 < 8) := by simp [x4FinStart, x4LadStart, x4L, x4R] at h3ge; omega
            have hltF3 : ¬(q3 < x4FinStart 3) := by omega
            have hgeS0 : ¬(q0 < x4SgStart 0) := by omega
            have hgeS1 : ¬(q0 + 1 < x4SgStart 0) := by omega
            have hop1 : x4TokEvExp 0 q0 7 = 1 := by
              simp only [x4TokEvExp, x4L, fid0_val, hlt41, hltF0, hgeS0, hhi, ↓reduceIte,
                sgEvExp, x4SgR, hmod]; rfl
            rw [hop1]
            dsimp only [applyEvOp]
            simp only [x4EvBit, hge8, hltF3, hgeS1, ↓reduceIte, hc1Eq]
            have hr : (q0 - x4SgStart 0) / 13 < 19 := div13_lt_19 (hL0 ▸ hhi)
            have hmin' : min 19 ((q0 + 1 - x4SgStart 0) / 13) = (q0 - x4SgStart 0) / 13 + 1 :=
              min19_div13_step_hit hlo (hL0 ▸ hhi) hmod
            have hq1lt : q1 < x4SgStart 1 + 12 * ((q0 - x4SgStart 0) / 13) + 7 :=
              Classical.byContradiction fun hge => by
                have h16' : x4SgPos 1 ((q0 - x4SgStart 0) / 13) + 6 ≤ q1 :=
                  Nat.le_of_succ_le (Nat.not_lt.mp hge)
                have h013 := (hc.2.2.2.2.2.2.2.2.2.2.2.1 _ hr).2.2.2.2.2 h16'
                change x4SgStart 0 + 13 * ((q0 - x4SgStart 0) / 13) + 13 ≤ q0 at h013
                exact div13_contra h013
            have hle1 : sgCnt (x4SgStart 1) (x4LastStart 1) 12 7 q1 ≤ (q0 - x4SgStart 0) / 13 :=
              sgCnt_le_of_lt (by decide) (by decide) (.inr hL1) hr hq1lt
            rw [hmin']
            exact (decide_eq_true (Nat.lt_succ_of_le hle1)).symm
          · refine hSameLad (fun r hr => by
                simp only [x4FinStart, x4LadStart, x4L, x4R, fid0_val] at hltF0 ⊢; omega)
              h16 hhit ?_
            exact x4TokEvExp_zero 0 q0 7
              (fun h => absurd h (by simp [x4L]; omega)) (fun _ h => absurd h hltF0)
              (fun hge _ => by simp [finEvExp, show q0 - x4FinStart 0 ≠ 16 by omega])
              (fun hge hlt => by
                have hm : (q0 - x4SgStart 0) % 13 ≠ 12 := fun h => hhit ⟨hge, hlt, h⟩
                cases decide ((q0 - x4SgStart 0) / x4SgR 0 < 18) <;> simp [sgEvExp, x4SgR, hm])
  · change applyEvOp (x4TokEvExp 1 q1 7) (x4EvBit ⟨q0, q1, q2, q3⟩ 7) =
      x4EvBit ⟨q0, q1 + 1, q2, q3⟩ 7
    by_cases hhit : x4SgStart 1 ≤ q1 ∧ q1 < x4LastStart 1 ∧ (q1 - x4SgStart 1) % 12 = 6
    · rcases hhit with ⟨hlo, hhi, hmod⟩
      have h0ge : x4SgStart 0 ≤ q0 := x4Causal_sgStart_c1_to_c0 hc hlo
      have h3ge : x4TotLen 3 ≤ q3 := (x4Causal_sgStart_c0_to_all hc h0ge).2.2
      have htot3 : x4TotLen 3 = x4FinStart 3 + 16 := by
        simp only [x4TotLen, x4LastStart, x4LastLen, x4SgStart, x4FinStart, x4FinLen,
          x4LadStart, x4L, x4R]
      rw [htot3] at h3ge
      have hge8 : ¬(q3 < 8) := by simp [x4FinStart, x4LadStart, x4L, x4R] at h3ge; omega
      have hltF3 : ¬(q3 < x4FinStart 3) := by omega
      have hltS0 : ¬(q0 < x4SgStart 0) := by omega
      have h1 : ¬(q1 < x4L 1) := by
        simp only [x4SgStart, x4FinStart, x4LadStart, x4L, x4R, x4FinLen, fid1_val] at hlo ⊢
        omega
      have h2 : ¬(q1 < x4FinStart 1) := by simp only [x4SgStart, x4FinLen, fid1_val] at hlo; omega
      have h3 : ¬(q1 < x4SgStart 1) := by omega
      have hop2 : x4TokEvExp 1 q1 7 = 2 := by
        simp only [x4TokEvExp, h1, h2, h3, hhi, ↓reduceIte, sgEvExp, x4SgR, fid1_val, hmod]
        rfl
      rw [hop2]
      dsimp only [applyEvOp]
      simp only [x4EvBit, hge8, hltF3, hltS0, ↓reduceIte, hc1Eq]
      rw [sgCnt_step_hit (by decide) (by decide) (.inr hL1) hlo hhi hmod]
      let r := (q1 - x4SgStart 1) / 12
      have hr : r < 19 := by dsimp only [r]; rw [hL1] at hhi; omega
      have hle0 : min 19 ((q0 - x4SgStart 0) / 13) ≤ r + 1 := by
        by_cases hr18 : r = 18
        · rw [hr18]; exact Nat.min_le_left _ _
        · have hr' : r + 1 < 19 := by omega
          have hq0lt : q0 < x4SgStart 0 + 13 * (r + 1) + 9 :=
            Classical.byContradiction fun hge => by
            have h13 := (hc.2.2.2.2.2.2.2.2.2.2.2.1 (r + 1) hr').2.2.2.1
              (by change x4SgPos 0 (r + 1) + 9 ≤ q0; simp only [x4SgPos, x4SgR, fid0_val]; omega)
            have hdm := Nat.div_add_mod (q1 - x4SgStart 1) 12
            simp only [x4SgPos, x4SgR, fid1_val] at h13
            omega
          exact min19_div13_le_of_lt hq0lt
      exact (decide_eq_false (Nat.not_lt.mpr hle0)).symm
    · have hop0 : x4TokEvExp 1 q1 7 = 0 := x4TokEvExp_zero 1 q1 7
        (fun _ => by simp [initEvExp])
        (fun _ _ => by cases decide ((q1 - x4L 1) / x4R 1 % 2 = 0) <;> simp [ladEvExp])
        (fun _ _ => by simp [finEvExp])
        (fun hge hlt => by
          have hm : (q1 - x4SgStart 1) % 12 ≠ 6 := fun h => hhit ⟨hge, hlt, h⟩
          cases decide ((q1 - x4SgStart 1) / x4SgR 1 < 18) <;> simp [sgEvExp, x4SgR, hm])
      rw [hop0]
      dsimp only [applyEvOp]
      by_cases hlt8 : q3 < 8
      · simp [x4EvBit, hlt8]
      · by_cases hltF3 : q3 < x4FinStart 3
        · simp [x4EvBit, hlt8, hltF3]
        · by_cases hltS0 : q0 < x4SgStart 0
          · simp [x4EvBit, hlt8, hltF3, hltS0]
          · simp only [x4EvBit, hlt8, hltF3, hltS0, ↓reduceIte, hc1Eq,
              sgCnt_step_eq (by decide) (by decide) (.inr hL1) hhit]
  · have hop0 : x4TokEvExp 2 q2 7 = 0 := x4TokEvExp_zero_const 2 q2 7
      (fun _ => by simp [initEvExp]) (fun par _ => by cases par <;> simp [ladEvExp])
      (fun _ _ => by simp [finEvExp]) (fun lt18 _ => by cases lt18 <;> simp [sgEvExp])
    change applyEvOp (x4TokEvExp 2 q2 7) _ = _
    rw [hop0]
    rfl
  · exact absurd rfl hne3

private def c1SetCnt (a : Nat) : Nat :=
  if a < x4SgStart 1 then 0
  else if x4SgStart 1 + 18 * 12 ≤ a then 19
  else 1 + (a - x4SgStart 1) / 12

private theorem x4EvBit_exp_8_non3 {q : Vec4 Nat} {cid : CoreId} (hc : X4Causal q)
    (hne3 : cid ≠ 3) :
    applyEvOp (x4TokEvExp cid (q.get cid) 8) (x4EvBit q 8) =
      x4EvBit (q.set cid (q.get cid + 1)) 8 := by
  rcases q with ⟨q0, q1, q2, q3⟩
  have hL2 : x4LastStart 2 = x4SgStart 2 + 19 * 12 := rfl
  have hc2Eq : ∀ a, (if a < x4SgStart 2 then 0
      else if x4LastStart 2 ≤ a then 19
      else (a - x4SgStart 2) / 12 + if 2 ≤ (a - x4SgStart 2) % 12 then 1 else 0) =
      sgCnt (x4SgStart 2) (x4LastStart 2) 12 2 a := fun _ => rfl
  rcases fin4_cases cid with rfl | rfl | rfl | rfl
  · change applyEvOp (x4TokEvExp 0 q0 8) (x4EvBit ⟨q0, q1, q2, q3⟩ 8) =
      x4EvBit ⟨q0 + 1, q1, q2, q3⟩ 8
    have hSame : (∀ r < 255, q0 ≠ x4LadStart 0 r + 17) → x4TokEvExp 0 q0 8 = 0 →
        applyEvOp (x4TokEvExp 0 q0 8) (x4EvBit ⟨q0, q1, q2, q3⟩ 8) =
          x4EvBit ⟨q0 + 1, q1, q2, q3⟩ 8 := by
      intro hneL hop0
      rw [hop0]
      dsimp only [applyEvOp]
      by_cases hlt8 : q3 < 8
      · simp [x4EvBit, hlt8]
      · by_cases hltF3 : q3 < x4FinStart 3
        · have hr : (q3 - 8) / 89 < 255 := by
            simp only [x4FinStart, x4LadStart, x4L, x4R, fid3_val] at hltF3
            omega
          have hneR := hneL ((q3 - 8) / 89) hr
          simp only [x4EvBit, hlt8, hltF3, ↓reduceIte]
          congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
        · simp [x4EvBit, hlt8, hltF3]
    by_cases hlt41 : q0 < 41
    · refine hSame (fun r _ => by simp [x4LadStart, x4L, x4R]; omega)
        (by simp [x4TokEvExp, x4L, hlt41, initEvExp])
    · by_cases hltF0 : q0 < x4FinStart 0
      · let r0 := (q0 - 41) / 74
        let loc0 := (q0 - 41) % 74
        have hr0 : r0 < 255 := by
          dsimp only [r0]
          simp only [x4FinStart, x4LadStart, x4L, x4R, fid0_val] at hltF0
          omega
        have hq0Eq : q0 = x4LadStart 0 r0 + loc0 := by
          dsimp only [r0, loc0]
          simp only [x4LadStart, x4L, x4R, fid0_val]
          have := Nat.div_add_mod (q0 - 41) 74; omega
        by_cases h17 : loc0 = 17
        · have ⟨he3hi, he3lo⟩ := x4EvBit_c0_lad17_c3 hc hr0 (by omega)
          have hltF3 : q3 < x4FinStart 3 := by have := fin3_ge_lad hr0; omega
          have hop : x4TokEvExp 0 q0 8 = ladEvExp (decide (r0 % 2 = 0)) 0 17 8 := by
            simp only [x4TokEvExp, x4L, x4R, fid0_val, hlt41, hltF0, ↓reduceIte,
              show (q0 - 41) / 74 = r0 from rfl, show (q0 - 41) % 74 = loc0 from rfl, h17]
          rw [hop, ladEvExp_c0]
          by_cases hpar : r0 % 2 = 0
          · by_cases hlt8 : q3 < 8
            · simp [x4EvBit, hlt8, hpar, applyEvOp]
            · have hlo3 : x4LadStart 3 r0 ≤ q3 := by
                by_cases h0 : r0 = 0
                · rw [h0]; simp [x4LadStart, x4L]; omega
                · exact he3lo (by omega)
              have ⟨hdiv3, _⟩ := lad_e3_div (e3 := q3) (r := r0) hlo3 he3hi
              simp [x4EvBit, hlt8, hltF3, hdiv3, hpar, applyEvOp]
          · have hpos0 : 0 < r0 := by omega
            have hge8 : ¬(q3 < 8) := by have := he3lo hpos0; have := lad_e3_ge8 (r := r0); omega
            have ⟨hdiv3, _⟩ := lad_e3_div (e3 := q3) (r := r0) (he3lo hpos0) he3hi
            have hr1 : r0 % 2 = 1 := by omega
            simp [x4EvBit, hge8, hltF3, hdiv3, hr1, applyEvOp, hq0Eq, h17]
        · refine hSame (fun r _ heq => h17 ?_) ?_
          · dsimp only [loc0]; simp only [x4LadStart, x4L, x4R, fid0_val] at heq; omega
          · simp only [x4TokEvExp, x4L, x4R, fid0_val, hlt41, hltF0, ↓reduceIte, ladEvExp_c0,
              show (q0 - 41) % 74 = loc0 from rfl, h17, false_and]
      · refine hSame (fun r hr => by
            simp only [x4FinStart, x4LadStart, x4L, x4R, fid0_val] at hltF0 ⊢; omega) ?_
        exact x4TokEvExp_zero 0 q0 8
          (fun h => absurd h (by simp [x4L]; omega)) (fun _ h => absurd h hltF0)
          (fun _ _ => by simp [finEvExp])
          (fun _ _ => by cases decide ((q0 - x4SgStart 0) / x4SgR 0 < 18) <;> simp [sgEvExp])
  · change applyEvOp (x4TokEvExp 1 q1 8) (x4EvBit ⟨q0, q1, q2, q3⟩ 8) =
      x4EvBit ⟨q0, q1 + 1, q2, q3⟩ 8
    by_cases hhit0 : q1 = x4FinStart 1 + 37
    · have h1ge : x4LadStart 1 255 ≤ q1 := by change x4FinStart 1 ≤ q1; omega
      have h3ge : x4FinStart 3 ≤ q3 := x4Causal_lad_ge3_of_c1 hc (r := 254) (by omega) h1ge
      have hge8 : ¬(q3 < 8) := by simp [x4FinStart, x4LadStart, x4L, x4R] at h3ge; omega
      have hltF3 : ¬(q3 < x4FinStart 3) := by omega
      have hop1 : x4TokEvExp 1 q1 8 = 1 := by
        rw [hhit0]
        have c1 : ¬(x4FinStart 1 + 37 < x4L 1) := by simp [x4FinStart, x4LadStart, x4L, x4R]
        have c2 : ¬(x4FinStart 1 + 37 < x4FinStart 1) := by omega
        have c3 : x4FinStart 1 + 37 < x4SgStart 1 := by simp [x4SgStart, x4FinLen]
        simp only [x4TokEvExp, c1, c2, c3, ↓reduceIte, finEvExp]
        decide
      rw [hop1]
      dsimp only [applyEvOp]
      have hq1' : q1 + 1 = x4SgStart 1 := by rw [hhit0]; simp [x4SgStart, x4FinLen]
      have hq2lt : q2 < x4SgStart 2 + 2 := Classical.byContradiction fun hge => by
        have h1s := hc.2.2.2.2.2.2.2.2.2.2.1 (by change x4SgStart 2 + 1 ≤ q2; omega)
        change x4SgStart 1 ≤ q1 at h1s
        omega
      have hle2 : sgCnt (x4SgStart 2) (x4LastStart 2) 12 2 q2 ≤ 0 :=
        sgCnt_le_of_lt (by decide) (by decide) (.inl hL2) (by decide) (by omega)
      simp only [x4EvBit, hge8, hltF3, ↓reduceIte, hc2Eq, hq1', Nat.lt_irrefl,
        show ¬(x4SgStart 1 + 18 * 12 ≤ x4SgStart 1) by omega, Nat.sub_self, Nat.zero_div]
      simp [show sgCnt (x4SgStart 2) (x4LastStart 2) 12 2 q2 < 1 + 0 by omega]
    · by_cases hhit : x4SgStart 1 ≤ q1 ∧ q1 < x4SgStart 1 + 18 * 12 ∧
          (q1 - x4SgStart 1) % 12 = 11
      · rcases hhit with ⟨hlo, hhi, hmod⟩
        have h0ge : x4SgStart 0 ≤ q0 := x4Causal_sgStart_c1_to_c0 hc hlo
        have h3ge : x4TotLen 3 ≤ q3 := (x4Causal_sgStart_c0_to_all hc h0ge).2.2
        have htot3 : x4TotLen 3 = x4FinStart 3 + 16 := by
          simp only [x4TotLen, x4LastStart, x4LastLen, x4SgStart, x4FinStart, x4FinLen,
            x4LadStart, x4L, x4R]
        rw [htot3] at h3ge
        have hge8 : ¬(q3 < 8) := by simp [x4FinStart, x4LadStart, x4L, x4R] at h3ge; omega
        have hltF3 : ¬(q3 < x4FinStart 3) := by omega
        have hltL1 : q1 < x4LastStart 1 := by
          have : x4LastStart 1 = x4SgStart 1 + 18 * 12 + 7 := rfl; omega
        have c1 : ¬(q1 < x4L 1) := by
          simp only [x4SgStart, x4FinStart, x4LadStart, x4L, x4R, x4FinLen, fid1_val] at hlo ⊢
          omega
        have c2 : ¬(q1 < x4FinStart 1) := by simp only [x4SgStart, x4FinLen, fid1_val] at hlo; omega
        have c3 : ¬(q1 < x4SgStart 1) := by omega
        let r := (q1 - x4SgStart 1) / 12
        have hr18 : r < 18 := by dsimp only [r]; omega
        have hop1 : x4TokEvExp 1 q1 8 = 1 := by
          simp only [x4TokEvExp, c1, c2, c3, hltL1, ↓reduceIte, sgEvExp, x4SgR, fid1_val,
            show (q1 - x4SgStart 1) / 12 = r from rfl, hr18, decide_true, hmod]; rfl
        rw [hop1]
        dsimp only [applyEvOp]
        have hq2lt : q2 < x4SgStart 2 + 12 * (r + 1) + 2 := Classical.byContradiction fun hge => by
          have h2ge : x4SgPos 2 (r + 1) + 1 ≤ q2 := by simp only [x4SgPos, x4SgR, fid2_val]; omega
          have h1ge := (hc.2.2.2.2.2.2.2.2.2.2.2.1 (r + 1) (by omega)).1 (by omega) h2ge
          have hdm := Nat.div_add_mod (q1 - x4SgStart 1) 12
          simp only [x4SgPos, x4SgR, fid1_val] at h1ge
          omega
        have hle2 : sgCnt (x4SgStart 2) (x4LastStart 2) 12 2 q2 ≤ r + 1 :=
          sgCnt_le_of_lt (by decide) (by decide) (.inl hL2) (by omega) hq2lt
        have hgeS' : ¬(q1 + 1 < x4SgStart 1) := by omega
        simp only [x4EvBit, hge8, hltF3, hgeS', ↓reduceIte, hc2Eq]
        by_cases h18' : x4SgStart 1 + 18 * 12 ≤ q1 + 1
        · simp only [h18', ↓reduceIte]
          simp [show sgCnt (x4SgStart 2) (x4LastStart 2) 12 2 q2 < 19 by omega]
        · simp only [h18', ↓reduceIte]
          have hdiv' : (q1 + 1 - x4SgStart 1) / 12 = r + 1 := by dsimp only [r]; omega
          rw [hdiv']; simp [show sgCnt (x4SgStart 2) (x4LastStart 2) 12 2 q2 < 1 + (r + 1) by omega]
      · have hop0 : x4TokEvExp 1 q1 8 = 0 := x4TokEvExp_zero 1 q1 8
          (fun _ => by simp [initEvExp])
          (fun _ _ => by cases decide ((q1 - x4L 1) / x4R 1 % 2 = 0) <;> simp [ladEvExp])
          (fun hge _ => by simp [finEvExp, show q1 - x4FinStart 1 ≠ 37 by omega])
          (fun hge hlt => by
            by_cases hlt18 : (q1 - x4SgStart 1) / 12 < 18
            · have hm : (q1 - x4SgStart 1) % 12 ≠ 11 := fun h => hhit ⟨hge, by omega, h⟩
              simp [sgEvExp, x4SgR, hlt18, hm]
            · simp [sgEvExp, x4SgR, hlt18])
        rw [hop0]
        dsimp only [applyEvOp]
        have hc1Same : c1SetCnt (q1 + 1) = c1SetCnt q1 := by
          unfold c1SetCnt
          by_cases h1 : q1 < x4SgStart 1
          · have h1' : q1 + 1 < x4SgStart 1 := by
              have : x4SgStart 1 = x4FinStart 1 + 38 := rfl; omega
            simp [h1, h1']
          · by_cases h2 : x4SgStart 1 + 18 * 12 ≤ q1
            · simp [h1, h2, show ¬(q1 + 1 < x4SgStart 1) by omega,
                show x4SgStart 1 + 18 * 12 ≤ q1 + 1 by omega]
            · have hm : (q1 - x4SgStart 1) % 12 ≠ 11 := fun h => hhit ⟨by omega, by omega, h⟩
              have h2' : ¬(x4SgStart 1 + 18 * 12 ≤ q1 + 1) := by omega
              have hdiv : (q1 + 1 - x4SgStart 1) / 12 = (q1 - x4SgStart 1) / 12 := by omega
              simp [h1, h2, show ¬(q1 + 1 < x4SgStart 1) by omega, h2', hdiv]
        by_cases hlt8 : q3 < 8
        · simp [x4EvBit, hlt8]
        · by_cases hltF3 : q3 < x4FinStart 3
          · simp [x4EvBit, hlt8, hltF3]
          · simp only [x4EvBit, hlt8, hltF3, ↓reduceIte]
            change decide (_ < c1SetCnt q1) = decide (_ < c1SetCnt (q1 + 1))
            rw [hc1Same]
  · change applyEvOp (x4TokEvExp 2 q2 8) (x4EvBit ⟨q0, q1, q2, q3⟩ 8) =
      x4EvBit ⟨q0, q1, q2 + 1, q3⟩ 8
    by_cases hhit : x4SgStart 2 ≤ q2 ∧ q2 < x4LastStart 2 ∧ (q2 - x4SgStart 2) % 12 = 1
    · rcases hhit with ⟨hlo, hhi, hmod⟩
      have h2ge : x4LadStart 2 255 ≤ q2 := by
        simp only [x4SgStart, x4FinStart, x4FinLen, fid2_val] at hlo
        omega
      have h3ge : x4FinStart 3 ≤ q3 := x4Causal_lad_ge3_of_c2 hc (r := 254) (by omega) h2ge
      have hge8 : ¬(q3 < 8) := by simp [x4FinStart, x4LadStart, x4L, x4R] at h3ge; omega
      have hltF3 : ¬(q3 < x4FinStart 3) := by omega
      have c1 : ¬(q2 < x4L 2) := by
        simp only [x4SgStart, x4FinStart, x4LadStart, x4L, x4R, x4FinLen, fid2_val] at hlo ⊢
        omega
      have c2 : ¬(q2 < x4FinStart 2) := by simp only [x4SgStart, x4FinLen, fid2_val] at hlo; omega
      have c3 : ¬(q2 < x4SgStart 2) := by omega
      have hop2 : x4TokEvExp 2 q2 8 = 2 := by
        simp only [x4TokEvExp, c1, c2, c3, hhi, ↓reduceIte, sgEvExp, x4SgR, fid2_val, hmod]
        rfl
      rw [hop2]
      dsimp only [applyEvOp]
      simp only [x4EvBit, hge8, hltF3, ↓reduceIte, hc2Eq]
      rw [sgCnt_step_hit (by decide) (by decide) (.inl hL2) hlo hhi hmod]
      let r := (q2 - x4SgStart 2) / 12
      have hr : r < 19 := by dsimp only [r]; omega
      have hle1 : c1SetCnt q1 ≤ r + 1 := by
        unfold c1SetCnt
        by_cases h1a : q1 < x4SgStart 1
        · simp [h1a]
        · by_cases hr18 : r = 18
          · simp only [h1a, ↓reduceIte]; split <;> omega
          · have hq1lt : q1 < x4SgPos 1 r + 6 := Classical.byContradiction fun hge => by
              have h16' : x4SgPos 1 r + 6 ≤ q1 := by omega
              have h013 := (hc.2.2.2.2.2.2.2.2.2.2.2.1 r hr).2.2.2.2.2 h16'
              have h210 := (hc.2.2.2.2.2.2.2.2.2.2.2.1 r hr).2.2.2.2.1 (by
                simp only [x4SgPos, x4SgR, fid0_val] at h013 ⊢; omega)
              have hdm := Nat.div_add_mod (q2 - x4SgStart 2) 12
              simp only [x4SgPos, x4SgR, fid2_val] at h210
              omega
            simp only [x4SgPos, x4SgR, fid1_val] at hq1lt
            have hlt18 : ¬(x4SgStart 1 + 18 * 12 ≤ q1) := by omega
            simp only [h1a, hlt18, ↓reduceIte]
            omega
      change false = decide (r + 1 < c1SetCnt q1)
      simp [show ¬(r + 1 < c1SetCnt q1) by omega]
    · have hop0 : x4TokEvExp 2 q2 8 = 0 := x4TokEvExp_zero 2 q2 8
        (fun _ => by simp [initEvExp])
        (fun _ _ => by cases decide ((q2 - x4L 2) / x4R 2 % 2 = 0) <;> simp [ladEvExp])
        (fun _ _ => by simp [finEvExp])
        (fun hge hlt => by
          have hm : (q2 - x4SgStart 2) % 12 ≠ 1 := fun h => hhit ⟨hge, hlt, h⟩
          cases decide ((q2 - x4SgStart 2) / x4SgR 2 < 18) <;> simp [sgEvExp, x4SgR, hm])
      rw [hop0]
      dsimp only [applyEvOp]
      by_cases hlt8 : q3 < 8
      · simp [x4EvBit, hlt8]
      · by_cases hltF3 : q3 < x4FinStart 3
        · simp [x4EvBit, hlt8, hltF3]
        · simp only [x4EvBit, hlt8, hltF3, ↓reduceIte, hc2Eq]
          rw [sgCnt_step_eq (by decide) (by decide) (.inl hL2) hhit]
  · exact absurd rfl hne3

public section

theorem x4EvBit_step {q : Vec4 Nat} {ev : BitVec 24} {cid : CoreId}
    (hinv : X4OrdInv q ev) (hk : q.get cid < (x4Toks cid).length) :
    ∀ b, b < 11 →
      (stepEvBits ev ((x4Toks cid)[q.get cid]'hk)).getLsbD b =
        x4EvBit (q.set cid (q.get cid + 1)) b := by
  intro b hb
  rw [stepEvBits_getLsbD ev _ (by omega), hinv.2.2 b hb]
  change applyEvOp (tokEvOp b ((x4Toks cid)[q.get cid]'hk)) (x4EvBit q b) = _
  rcases x4Tok_evEffect cid hk hb with ⟨rfl, _, hltF, _, hb9, hop⟩ | heq
  · have hq3 : q.e3 < x4FinStart 3 := hltF
    have hf : x4EvBit q b = false := x4EvBit_false_of_c3_lad hinv.2.1 hq3 hb9 hb
    have hf' : x4EvBit (q.set 3 (q.get 3 + 1)) b = false := by
      have hnb : b = 9 ∨ b = 10 := by omega
      rcases hnb with rfl | rfl <;> simpa [x4EvBit, Vec4.set, Vec4.get] using hf
    rw [hf, hf']
    rcases hop with h0 | h2
    · rw [h0]; rfl
    · rw [h2]; rfl
  · rw [heq]
    clear hk heq
    by_cases hc3 : cid = 3
    · subst hc3
      match b, hb with
      | 0, _ => exact x4EvBit_exp_0_10 (.inl rfl)
      | 9, _ => exact x4EvBit_exp_9 hinv.2.1
      | 10, _ => exact x4EvBit_exp_0_10 (.inr rfl)
      | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ =>
        exact x4EvBit_exp_c3_1_8 hinv.2.1 (by omega) (by omega)
    · match b, hb with
      | 0, _ => exact x4EvBit_exp_0_10 (.inl rfl)
      | 1, _ => exact x4EvBit_exp_1_4_non3 hc3 (.inl rfl)
      | 2, _ => exact x4EvBit_exp_1_4_non3 hc3 (.inr (.inl rfl))
      | 3, _ => exact x4EvBit_exp_1_4_non3 hc3 (.inr (.inr (.inl rfl)))
      | 4, _ => exact x4EvBit_exp_1_4_non3 hc3 (.inr (.inr (.inr rfl)))
      | 5, _ => exact x4EvBit_exp_5_6_non3 hinv.2.1 hc3 (.inl rfl)
      | 6, _ => exact x4EvBit_exp_5_6_non3 hinv.2.1 hc3 (.inr rfl)
      | 7, _ => exact x4EvBit_exp_7_non3 hinv.2.1 hc3
      | 8, _ => exact x4EvBit_exp_8_non3 hinv.2.1 hc3
      | 9, _ => exact x4EvBit_exp_9 hinv.2.1
      | 10, _ => exact x4EvBit_exp_0_10 (.inr rfl)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
