/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.StaticSchedule

/-!
# Complete `StaticKahn3` Certificate (`X25519_3Bio.StaticKahnCert`)

Proves the full arbitrary-interleaving Kahn channel-order, event-discipline, and deadlock-freedom
certificate `x25519StaticKahn3 : StaticKahn3` via the compact non-local skeleton
`(c0NlAll, c1NlAll, c2NlAll)` from `StaticSchedule`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

@[expose] public section

/-! ## 1. Non-Local Cumulative Counts, `NlInv` & Static Stream Indices -/

def nlPush (cid : Fin 3) (f : FifoId) (k : Nat) : Nat :=
  match cid.val with
  | 0 => c0NlCnt (.push f) k
  | 1 => c1NlCnt (.push f) k
  | _ => c2NlCnt (.push f) k

def nlPop (cid : Fin 3) (f : FifoId) (k : Nat) : Nat :=
  match cid.val with
  | 0 => c0NlCnt (.pop f) k
  | 1 => c1NlCnt (.pop f) k
  | _ => c2NlCnt (.pop f) k

def nlSet (cid : Fin 3) (b : Fin 3) (k : Nat) : Nat :=
  match cid.val with
  | 0 => c0NlCnt (.setEv b) k
  | 1 => c1NlCnt (.setEv b) k
  | _ => c2NlCnt (.setEv b) k

def nlClr (cid : Fin 3) (b : Fin 3) (k : Nat) : Nat :=
  match cid.val with
  | 0 => c0NlCnt (.clrEv b) k
  | 1 => c1NlCnt (.clrEv b) k
  | _ => c2NlCnt (.clrEv b) k

def nlTotPush (f : FifoId) (k0 k1 k2 : Nat) : Nat :=
  x25519InitFifoLen f + nlPush 0 f k0 + nlPush 1 f k1 + nlPush 2 f k2

def nlTotPop (f : FifoId) (k0 k1 k2 : Nat) : Nat :=
  nlPop 0 f k0 + nlPop 1 f k1 + nlPop 2 f k2

def nlTotSet (b : Fin 3) (k0 k1 k2 : Nat) : Nat :=
  nlSet 0 b k0 + nlSet 1 b k1 + nlSet 2 b k2

def nlTotClr (b : Fin 3) (k0 k1 k2 : Nat) : Nat :=
  nlClr 0 b k0 + nlClr 1 b k1 + nlClr 2 b k2

/-- Inductive invariant on non-local progress triple `(k0, k1, k2)`. -/
def NlInv (k0 k1 k2 : Nat) : Prop :=
  k0 ≤ 15497 ∧ k1 ≤ 22932 ∧ k2 ≤ 12888 ∧
  (∀ f : FifoId, nlTotPop f k0 k1 k2 ≤ nlTotPush f k0 k1 k2 ∧
    nlTotPush f k0 k1 k2 ≤ nlTotPop f k0 k1 k2 + bioFifoDepth) ∧
  (∀ b : Fin 3, nlTotClr b k0 k1 k2 ≤ nlTotSet b k0 k1 k2 ∧
    nlTotSet b k0 k1 k2 ≤ nlTotClr b k0 k1 k2 + 1) ∧
  (0 < k1 → 17 ≤ k0) ∧
  (∀ r < 255, 34 + 60 * r + 42 < k0 → 8 + 50 * r + 41 < k2) ∧
  (12784 ≤ k2 → 15351 ≤ k0) ∧
  (22738 ≤ k1 → 12784 ≤ k2) ∧
  (15476 ≤ k0 → 22932 ≤ k1) ∧
  (12879 ≤ k2 → 15493 ≤ k0)

/-- Exact static global push stream index at non-local step `k` on core `cid`. -/
def nlPushIdx (cid : Fin 3) (f : FifoId) (k : Nat) : Nat :=
  match cid.val, f.val with
  | 0, 1 => (if k < 15360 then 8 else 9) + nlPush 0 1 k
  | 0, 2 =>
    (if k < 34 then 0
     else if k < 15334 then
       let r := (k - 34) / 60
       let q := (k - 34) % 60
       if q < 33 then 24 * r else 24 * r + 16
     else if k < 15360 then 6120
     else 6206) + nlPush 0 2 k
  | 0, 3 =>
    (if k < 15334 then 16 * ((k - 34) / 60 + 1) else 4088) + nlPush 0 3 k
  | 1, 0 => 8 + (if k < 22738 then 0 else 8) + nlPush 1 0 k
  | 1, 2 =>
    (if k < 22704 then
       let r := (k - 9) / 89
       let q := (k - 9) % 89
       if q < 57 then 8 + 9 * r + 1 else 8 + 9 * (r + 1)
     else 2304) + nlPush 1 2 k
  | 2, 0 => 8 + (if k < 12784 then 4088 else 4166) + nlPush 2 0 k
  | 2, 1 => 6400
  | 2, 2 => 8519 + nlPush 2 2 k
  | 2, 3 => (if k < 12758 then 8 * ((k - 8) / 50) else 2040) + nlPush 2 3 k
  | _, _ => 0

/-- Exact static global pop stream index at non-local step `k` on core `cid`. -/
def nlPopIdx (cid : Fin 3) (f : FifoId) (k : Nat) : Nat :=
  match cid.val, f.val with
  | 0, 0 => nlPop 0 0 k
  | 0, 1 => nlPop 0 1 k
  | 1, 1 => 8 + nlPop 1 1 k
  | 1, 3 => nlPop 1 3 k
  | 2, 2 => nlPop 2 2 k
  | _, _ => 0

/-- Expected 24-bit `eventBits` observation at every `waitEv` non-local step `k`. -/
def nlWaitObs (cid : Fin 3) (k : Nat) : BitVec 24 :=
  if cid.val = 1 then 1#24
  else if ((k - 34) / 60) % 2 = 0 then 3#24 else 5#24

end

/-! ## 2. Monotonicity & Fast O(1) Milestone Evaluators -/

private theorem c0NlCnt_mono (x : CommTag) {a b : Nat} (hab : a ≤ b) (hb : b ≤ 15497) :
    c0NlCnt x a ≤ c0NlCnt x b := by
  rw [← c0NlAll_take_count x a (by omega), ← c0NlAll_take_count x b hb]
  exact count_take_mono c0NlAll x hab

private theorem c1NlCnt_mono (x : CommTag) {a b : Nat} (hab : a ≤ b) (hb : b ≤ 22932) :
    c1NlCnt x a ≤ c1NlCnt x b := by
  rw [← c1NlAll_take_count x a (by omega), ← c1NlAll_take_count x b hb]
  exact count_take_mono c1NlAll x hab

private theorem c2NlCnt_mono (x : CommTag) {a b : Nat} (hab : a ≤ b) (hb : b ≤ 12888) :
    c2NlCnt x a ≤ c2NlCnt x b := by
  rw [← c2NlAll_take_count x a (by omega), ← c2NlAll_take_count x b hb]
  exact count_take_mono c2NlAll x hab

private theorem c0NlCnt_le_const (x : CommTag) {k m c : Nat}
    (hkm : k ≤ m) (hm : m ≤ 15497) (hv : c0NlCnt x m = c) : c0NlCnt x k ≤ c :=
  hv ▸ c0NlCnt_mono x hkm hm

private theorem c0NlCnt_ge_const (x : CommTag) {k m c : Nat}
    (hmk : m ≤ k) (hk : k ≤ 15497) (hv : c0NlCnt x m = c) : c ≤ c0NlCnt x k :=
  hv ▸ c0NlCnt_mono x hmk hk

private theorem c1NlCnt_le_const (x : CommTag) {k m c : Nat}
    (hkm : k ≤ m) (hm : m ≤ 22932) (hv : c1NlCnt x m = c) : c1NlCnt x k ≤ c :=
  hv ▸ c1NlCnt_mono x hkm hm

private theorem c1NlCnt_ge_const (x : CommTag) {k m c : Nat}
    (hmk : m ≤ k) (hk : k ≤ 22932) (hv : c1NlCnt x m = c) : c ≤ c1NlCnt x k :=
  hv ▸ c1NlCnt_mono x hmk hk

private theorem c2NlCnt_le_const (x : CommTag) {k m c : Nat}
    (hkm : k ≤ m) (hm : m ≤ 12888) (hv : c2NlCnt x m = c) : c2NlCnt x k ≤ c :=
  hv ▸ c2NlCnt_mono x hkm hm

private theorem c2NlCnt_ge_const (x : CommTag) {k m c : Nat}
    (hmk : m ≤ k) (hk : k ≤ 12888) (hv : c2NlCnt x m = c) : c ≤ c2NlCnt x k :=
  hv ▸ c2NlCnt_mono x hmk hk

private theorem c0_lt_of_cnt_lt (x : CommTag) {k m : Nat} (hk : k ≤ 15497) (_hm : m ≤ 15497)
    (h : c0NlCnt x k < c0NlCnt x m) : k < m := by
  by_cases hlt : k < m
  · exact hlt
  · have := c0NlCnt_mono x (Nat.le_of_not_lt hlt) hk; omega

private theorem c1_lt_of_cnt_lt (x : CommTag) {k m : Nat} (hk : k ≤ 22932) (_hm : m ≤ 22932)
    (h : c1NlCnt x k < c1NlCnt x m) : k < m := by
  by_cases hlt : k < m
  · exact hlt
  · have := c1NlCnt_mono x (Nat.le_of_not_lt hlt) hk; omega

private theorem c2_lt_of_cnt_lt (x : CommTag) {k m : Nat} (hk : k ≤ 12888) (_hm : m ≤ 12888)
    (h : c2NlCnt x k < c2NlCnt x m) : k < m := by
  by_cases hlt : k < m
  · exact hlt
  · have := c2NlCnt_mono x (Nat.le_of_not_lt hlt) hk; omega

private theorem c0_gt_of_cnt_gt (x : CommTag) {k m : Nat} (_hk : k ≤ 15497) (hm : m ≤ 15497)
    (h : c0NlCnt x m < c0NlCnt x k) : m < k := by
  by_cases hgt : m < k
  · exact hgt
  · have := c0NlCnt_mono x (Nat.le_of_not_lt hgt) hm; omega

private theorem c1_gt_of_cnt_gt (x : CommTag) {k m : Nat} (_hk : k ≤ 22932) (hm : m ≤ 22932)
    (h : c1NlCnt x m < c1NlCnt x k) : m < k := by
  by_cases hgt : m < k
  · exact hgt
  · have := c1NlCnt_mono x (Nat.le_of_not_lt hgt) hm; omega

private theorem c2_gt_of_cnt_gt (x : CommTag) {k m : Nat} (_hk : k ≤ 12888) (hm : m ≤ 12888)
    (h : c2NlCnt x m < c2NlCnt x k) : m < k := by
  by_cases hgt : m < k
  · exact hgt
  · have := c2NlCnt_mono x (Nat.le_of_not_lt hgt) hm; omega

private theorem nl_zero_counts {k0 k1 k2 : Nat}
    (hk0 : k0 ≤ 15497) (hk1 : k1 ≤ 22932) (hk2 : k2 ≤ 12888) :
    nlPush 0 0 k0 = 0 ∧ nlPop 0 2 k0 = 0 ∧ nlPop 0 3 k0 = 0 ∧
    nlSet 0 1 k0 = 0 ∧ nlSet 0 2 k0 = 0 ∧ nlClr 0 0 k0 = 0 ∧
    nlPush 1 1 k1 = 0 ∧ nlPush 1 3 k1 = 0 ∧ nlPop 1 0 k1 = 0 ∧ nlPop 1 2 k1 = 0 ∧
    nlSet 1 0 k1 = 0 ∧ nlSet 1 1 k1 = 0 ∧ nlSet 1 2 k1 = 0 ∧
    nlClr 1 0 k1 = 0 ∧ nlClr 1 1 k1 = 0 ∧ nlClr 1 2 k1 = 0 ∧
    nlPop 2 0 k2 = 0 ∧ nlPop 2 1 k2 = 0 ∧ nlPop 2 3 k2 = 0 ∧
    nlSet 2 0 k2 = 0 ∧ nlClr 2 0 k2 = 0 ∧ nlClr 2 1 k2 = 0 ∧ nlClr 2 2 k2 = 0 :=
  ⟨Nat.eq_zero_of_le_zero (c0NlCnt_le_const _ hk0 (Nat.le_refl _) (by decide)),
   Nat.eq_zero_of_le_zero (c0NlCnt_le_const _ hk0 (Nat.le_refl _) (by decide)),
   Nat.eq_zero_of_le_zero (c0NlCnt_le_const _ hk0 (Nat.le_refl _) (by decide)),
   Nat.eq_zero_of_le_zero (c0NlCnt_le_const _ hk0 (Nat.le_refl _) (by decide)),
   Nat.eq_zero_of_le_zero (c0NlCnt_le_const _ hk0 (Nat.le_refl _) (by decide)),
   Nat.eq_zero_of_le_zero (c0NlCnt_le_const _ hk0 (Nat.le_refl _) (by decide)),
   Nat.eq_zero_of_le_zero (c1NlCnt_le_const _ hk1 (Nat.le_refl _) (by decide)),
   Nat.eq_zero_of_le_zero (c1NlCnt_le_const _ hk1 (Nat.le_refl _) (by decide)),
   Nat.eq_zero_of_le_zero (c1NlCnt_le_const _ hk1 (Nat.le_refl _) (by decide)),
   Nat.eq_zero_of_le_zero (c1NlCnt_le_const _ hk1 (Nat.le_refl _) (by decide)),
   Nat.eq_zero_of_le_zero (c1NlCnt_le_const _ hk1 (Nat.le_refl _) (by decide)),
   Nat.eq_zero_of_le_zero (c1NlCnt_le_const _ hk1 (Nat.le_refl _) (by decide)),
   Nat.eq_zero_of_le_zero (c1NlCnt_le_const _ hk1 (Nat.le_refl _) (by decide)),
   Nat.eq_zero_of_le_zero (c1NlCnt_le_const _ hk1 (Nat.le_refl _) (by decide)),
   Nat.eq_zero_of_le_zero (c1NlCnt_le_const _ hk1 (Nat.le_refl _) (by decide)),
   Nat.eq_zero_of_le_zero (c1NlCnt_le_const _ hk1 (Nat.le_refl _) (by decide)),
   Nat.eq_zero_of_le_zero (c2NlCnt_le_const _ hk2 (Nat.le_refl _) (by decide)),
   Nat.eq_zero_of_le_zero (c2NlCnt_le_const _ hk2 (Nat.le_refl _) (by decide)),
   Nat.eq_zero_of_le_zero (c2NlCnt_le_const _ hk2 (Nat.le_refl _) (by decide)),
   Nat.eq_zero_of_le_zero (c2NlCnt_le_const _ hk2 (Nat.le_refl _) (by decide)),
   Nat.eq_zero_of_le_zero (c2NlCnt_le_const _ hk2 (Nat.le_refl _) (by decide)),
   Nat.eq_zero_of_le_zero (c2NlCnt_le_const _ hk2 (Nat.le_refl _) (by decide)),
   Nat.eq_zero_of_le_zero (c2NlCnt_le_const _ hk2 (Nat.le_refl _) (by decide))⟩

private theorem c0_at_lr (x : CommTag) {r c : Nat} (hr : r < 255) (hc : c < 60) :
    c0NlCnt x (34 + 60 * r + c) =
      c0NlStageA.count x + c0NlStageBInit.count x +
      (match x with
       | .push 1 => 25 * r | .push 2 => 9 * r | .push 3 => 8 * r | .pop 0 => 16 * r
       | .clrEv 1 => (r + 1) / 2 | .clrEv 2 => r / 2 | .waitEv 1 => (r + 1) / 2
       | .waitEv 2 => r / 2 | _ => 0) +
      ((c0NlLadderRound (ladderEvFin3 r)).take c).count x := by
  have hdiv : (34 + 60 * r + c - 34) / 60 = r := by omega
  have hmod : (34 + 60 * r + c - 34) % 60 = c := by omega
  unfold c0NlCnt
  by_cases h0 : 34 + 60 * r + c = 34
  · have hr0 : r = 0 := by omega
    have hc0 : c = 0 := by omega
    subst hr0; subst hc0
    have h1 : ¬(34 ≤ 17) := by omega
    have h2 : (34 : Nat) ≤ 34 := Nat.le_refl _
    have hT : c0NlStageBInit.take 17 = c0NlStageBInit :=
      List.take_of_length_le (by rw [c0NlStageBInit_len]; exact Nat.le_refl _)
    simp only [h1, h2, ↓reduceIte, show 34 - 17 = 17 by omega, hT, List.take_zero, List.count_nil]
    cases x with
    | push f => rcases f with ⟨v, hv⟩; match v with | 0 | 1 | 2 | 3 => simp | _ + 4 => omega
    | pop f => rcases f with ⟨v, hv⟩; match v with | 0 | 1 | 2 | 3 => simp | _ + 4 => omega
    | clrEv b => rcases b with ⟨v, hv⟩; match v with | 0 | 1 | 2 => simp | _ + 3 => omega
    | waitEv b => rcases b with ⟨v, hv⟩; match v with | 0 | 1 | 2 => simp | _ + 3 => omega
    | _ => simp
  · have h1 : ¬(34 + 60 * r + c ≤ 17) := by omega
    have h2 : ¬(34 + 60 * r + c ≤ 34) := by omega
    have h3 : 34 + 60 * r + c ≤ 15334 := by omega
    simp only [h1, h2, h3, hdiv, hmod, hr, ↓reduceIte]
    simp only [Nat.add_assoc]; rfl

private theorem c1_at_lr (x : CommTag) {r c : Nat} (hr : r < 255) (hc : c < 89) :
    c1NlCnt x (9 + 89 * r + c) =
      c1NlStart.count x + r * c1NlLadderRound.count x + (c1NlLadderRound.take c).count x := by
  have hdiv : (9 + 89 * r + c - 9) / 89 = r := by omega
  have hmod : (9 + 89 * r + c - 9) % 89 = c := by omega
  unfold c1NlCnt
  by_cases h0 : 9 + 89 * r + c = 9
  · have hr0 : r = 0 := by omega
    have hc0 : c = 0 := by omega
    subst hr0; subst hc0
    have hT : c1NlStart.take 9 = c1NlStart :=
      List.take_of_length_le (by rw [c1NlStart_len]; exact Nat.le_refl _)
    simp only [Nat.le_refl, ↓reduceIte, hT, Nat.zero_mul, Nat.add_zero, List.take_zero,
      List.count_nil]
  · have h1 : ¬(9 + 89 * r + c ≤ 9) := by omega
    have h2 : 9 + 89 * r + c ≤ 22704 := by omega
    simp only [h1, h2, hdiv, hmod, hr, ↓reduceIte]
    omega

private theorem c2_at_lr (x : CommTag) {r c : Nat} (hr : r < 255) (hc : c < 50) :
    c2NlCnt x (8 + 50 * r + c) =
      c2NlStart.count x +
      (match x with
       | .push 3 => 16 * r | .pop 2 => 33 * r | .setEv 1 => (r + 1) / 2 | .setEv 2 => r / 2
       | _ => 0) +
      ((c2NlLadderRound (ladderEvFin3 r)).take c).count x := by
  have hdiv : (8 + 50 * r + c - 8) / 50 = r := by omega
  have hmod : (8 + 50 * r + c - 8) % 50 = c := by omega
  unfold c2NlCnt
  by_cases h0 : 8 + 50 * r + c = 8
  · have hr0 : r = 0 := by omega
    have hc0 : c = 0 := by omega
    subst hr0; subst hc0
    have hT : c2NlStart.take 8 = c2NlStart :=
      List.take_of_length_le (by rw [c2NlStart_len]; exact Nat.le_refl _)
    simp only [Nat.le_refl, ↓reduceIte, hT, List.take_zero, List.count_nil]
    cases x with
    | push f => rcases f with ⟨v, hv⟩; match v with | 0 | 1 | 2 | 3 => simp | _ + 4 => omega
    | pop f => rcases f with ⟨v, hv⟩; match v with | 0 | 1 | 2 | 3 => simp | _ + 4 => omega
    | setEv b => rcases b with ⟨v, hv⟩; match v with | 0 | 1 | 2 => simp | _ + 3 => omega
    | _ => simp
  · have h1 : ¬(8 + 50 * r + c ≤ 8) := by omega
    have h2 : 8 + 50 * r + c ≤ 12758 := by omega
    simp only [h1, h2, hdiv, hmod, hr, ↓reduceIte]
    simp only [Nat.add_assoc]; rfl

/-- Exact ladder round boundary values (`c = 0` and `r = 255` handled uniformly). -/
private theorem c0_at_lr_end (x : CommTag) {r : Nat} (hr : r ≤ 255) :
    c0NlCnt x (34 + 60 * r) =
      c0NlStageA.count x + c0NlStageBInit.count x +
      (match x with
       | .push 1 => 25 * r | .push 2 => 9 * r | .push 3 => 8 * r | .pop 0 => 16 * r
       | .clrEv 1 => (r + 1) / 2 | .clrEv 2 => r / 2 | .waitEv 1 => (r + 1) / 2
       | .waitEv 2 => r / 2 | _ => 0) := by
  by_cases hlt : r < 255
  · simpa using c0_at_lr x hlt (by decide : 0 < 60)
  · have hrEq : r = 255 := by omega
    subst hrEq
    unfold c0NlCnt
    simp only [show ¬(34 + 60 * 255 ≤ 17) by decide, show ¬(34 + 60 * 255 ≤ 34) by decide,
      show 34 + 60 * 255 ≤ 15334 by decide, show (34 + 60 * 255 - 34) / 60 = 255 by decide,
      Nat.lt_irrefl, ↓reduceIte, Nat.add_zero]
    simp only [Nat.add_assoc]; rfl

private theorem c1_at_lr_end (x : CommTag) {r : Nat} (hr : r ≤ 255) :
    c1NlCnt x (9 + 89 * r) = c1NlStart.count x + r * c1NlLadderRound.count x := by
  by_cases hlt : r < 255
  · simpa using c1_at_lr x hlt (by decide : 0 < 89)
  · have hrEq : r = 255 := by omega
    subst hrEq
    unfold c1NlCnt
    simp only [show ¬(9 + 89 * 255 ≤ 9) by decide, show 9 + 89 * 255 ≤ 22704 by decide,
      show (9 + 89 * 255 - 9) / 89 = 255 by decide, Nat.lt_irrefl, ↓reduceIte, Nat.add_zero]

private theorem c2_at_lr_end (x : CommTag) {r : Nat} (hr : r ≤ 255) :
    c2NlCnt x (8 + 50 * r) =
      c2NlStart.count x +
      (match x with
       | .push 3 => 16 * r | .pop 2 => 33 * r | .setEv 1 => (r + 1) / 2 | .setEv 2 => r / 2
       | _ => 0) := by
  by_cases hlt : r < 255
  · simpa using c2_at_lr x hlt (by decide : 0 < 50)
  · have hrEq : r = 255 := by omega
    subst hrEq
    unfold c2NlCnt
    simp only [show ¬(8 + 50 * 255 ≤ 8) by decide, show 8 + 50 * 255 ≤ 12758 by decide,
      show (8 + 50 * 255 - 8) / 50 = 255 by decide, Nat.lt_irrefl, ↓reduceIte, Nat.add_zero]
    rfl

private theorem c0_at_lr_p1 {r c : Nat} (hr : r < 255) (hc : c < 60) :
    c0NlCnt (.push 1) (34 + 60 * r + c) =
      8 + 25 * r + ((c0NlLadderRound (ladderEvFin3 r)).take c).count (.push 1) := by
  rw [c0_at_lr (.push 1) hr hc]
  exact congrArg (· + _) (by simp [show c0NlStageA.count (.push 1) = 0 by decide,
    show c0NlStageBInit.count (.push 1) = 8 by decide])

private theorem c0_at_lr_p2 {r c : Nat} (hr : r < 255) (hc : c < 60) :
    c0NlCnt (.push 2) (34 + 60 * r + c) =
      8 + 9 * r + ((c0NlLadderRound (ladderEvFin3 r)).take c).count (.push 2) := by
  rw [c0_at_lr (.push 2) hr hc]
  exact congrArg (· + _) (by simp [show c0NlStageA.count (.push 2) = 0 by decide,
    show c0NlStageBInit.count (.push 2) = 8 by decide])

private theorem c0_at_lr_p3 {r c : Nat} (hr : r < 255) (hc : c < 60) :
    c0NlCnt (.push 3) (34 + 60 * r + c) =
      8 * r + ((c0NlLadderRound (ladderEvFin3 r)).take c).count (.push 3) := by
  rw [c0_at_lr (.push 3) hr hc]
  exact congrArg (· + _) (by simp [show c0NlStageA.count (.push 3) = 0 by decide,
    show c0NlStageBInit.count (.push 3) = 0 by decide])

private theorem c0_at_lr_r0 {r c : Nat} (hr : r < 255) (hc : c < 60) :
    c0NlCnt (.pop 0) (34 + 60 * r + c) =
      8 + 16 * r + ((c0NlLadderRound (ladderEvFin3 r)).take c).count (.pop 0) := by
  rw [c0_at_lr (.pop 0) hr hc]
  exact congrArg (· + _) (by simp [show c0NlStageA.count (.pop 0) = 8 by decide,
    show c0NlStageBInit.count (.pop 0) = 0 by decide])

private theorem c0_at_lr_end_p3 {r : Nat} (hr : r ≤ 255) :
    c0NlCnt (.push 3) (34 + 60 * r) = 8 * r := by
  rw [c0_at_lr_end (.push 3) hr]
  simp [show c0NlStageA.count (.push 3) = 0 by decide, show c0NlStageBInit.count (.push 3) = 0 by
    decide]

private theorem c2_at_lr_p3 {r c : Nat} (hr : r < 255) (hc : c < 50) :
    c2NlCnt (.push 3) (8 + 50 * r + c) =
      16 * r + ((c2NlLadderRound (ladderEvFin3 r)).take c).count (.push 3) := by
  rw [c2_at_lr (.push 3) hr hc]
  exact congrArg (· + _) (by simp [show c2NlStart.count (.push 3) = 0 by decide])

private theorem c2_at_lr_r2 {r c : Nat} (hr : r < 255) (hc : c < 50) :
    c2NlCnt (.pop 2) (8 + 50 * r + c) =
      8 + 33 * r + ((c2NlLadderRound (ladderEvFin3 r)).take c).count (.pop 2) := by
  rw [c2_at_lr (.pop 2) hr hc]
  exact congrArg (· + _) (by simp [show c2NlStart.count (.pop 2) = 8 by decide])

private theorem c2_at_lr_end_p3 {r : Nat} (hr : r ≤ 255) :
    c2NlCnt (.push 3) (8 + 50 * r) = 16 * r := by
  rw [c2_at_lr_end (.push 3) hr]; simp [show c2NlStart.count (.push 3) = 0 by decide]

/-! ## 3. Core-Coupling Causality Theorems under `NlInv` -/

private theorem nlPush_0 (f : FifoId) (k : Nat) : nlPush 0 f k = c0NlCnt (.push f) k := rfl
private theorem nlPush_1 (f : FifoId) (k : Nat) : nlPush 1 f k = c1NlCnt (.push f) k := rfl
private theorem nlPush_2 (f : FifoId) (k : Nat) : nlPush 2 f k = c2NlCnt (.push f) k := rfl
private theorem nlPop_0 (f : FifoId) (k : Nat) : nlPop 0 f k = c0NlCnt (.pop f) k := rfl
private theorem nlPop_1 (f : FifoId) (k : Nat) : nlPop 1 f k = c1NlCnt (.pop f) k := rfl
private theorem nlPop_2 (f : FifoId) (k : Nat) : nlPop 2 f k = c2NlCnt (.pop f) k := rfl
private theorem nlSet_0 (b : Fin 3) (k : Nat) : nlSet 0 b k = c0NlCnt (.setEv b) k := rfl
private theorem nlSet_1 (b : Fin 3) (k : Nat) : nlSet 1 b k = c1NlCnt (.setEv b) k := rfl
private theorem nlSet_2 (b : Fin 3) (k : Nat) : nlSet 2 b k = c2NlCnt (.setEv b) k := rfl
private theorem nlClr_0 (b : Fin 3) (k : Nat) : nlClr 0 b k = c0NlCnt (.clrEv b) k := rfl
private theorem nlClr_1 (b : Fin 3) (k : Nat) : nlClr 1 b k = c1NlCnt (.clrEv b) k := rfl
private theorem nlClr_2 (b : Fin 3) (k : Nat) : nlClr 2 b k = c2NlCnt (.clrEv b) k := rfl

private theorem nl_totF0_eq {k0 k1 k2 : Nat} (hI : NlInv k0 k1 k2) :
    nlTotPop 0 k0 k1 k2 = c0NlCnt (.pop 0) k0 ∧
    nlTotPush 0 k0 k1 k2 = 8 + c1NlCnt (.push 0) k1 + c2NlCnt (.push 0) k2 := by
  have hz := nl_zero_counts hI.1 hI.2.1 hI.2.2.1
  unfold nlTotPop nlTotPush
  rw [show x25519InitFifoLen 0 = 8 from rfl, nlPop_0, nlPop_1, nlPop_2, nlPush_0, nlPush_1,
    nlPush_2]
  rw [show c0NlCnt (.push 0) k0 = 0 from hz.1,
    show c1NlCnt (.pop 0) k1 = 0 from hz.2.2.2.2.2.2.2.2.1,
    show c2NlCnt (.pop 0) k2 = 0 from hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  omega

private theorem nl_totF1_eq {k0 k1 k2 : Nat} (hI : NlInv k0 k1 k2) :
    nlTotPop 1 k0 k1 k2 = c0NlCnt (.pop 1) k0 + c1NlCnt (.pop 1) k1 ∧
    nlTotPush 1 k0 k1 k2 = 8 + c0NlCnt (.push 1) k0 + c2NlCnt (.push 1) k2 := by
  have hz := nl_zero_counts hI.1 hI.2.1 hI.2.2.1
  unfold nlTotPop nlTotPush
  rw [show x25519InitFifoLen 1 = 8 from rfl, nlPop_0, nlPop_1, nlPop_2, nlPush_0, nlPush_1,
    nlPush_2]
  rw [show c1NlCnt (.push 1) k1 = 0 from hz.2.2.2.2.2.2.1,
    show c2NlCnt (.pop 1) k2 = 0 from hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  omega

private theorem nl_totF2_eq {k0 k1 k2 : Nat} (hI : NlInv k0 k1 k2) :
    nlTotPop 2 k0 k1 k2 = c2NlCnt (.pop 2) k2 ∧
    nlTotPush 2 k0 k1 k2 = c0NlCnt (.push 2) k0 + c1NlCnt (.push 2) k1 + c2NlCnt (.push 2) k2 := by
  have hz := nl_zero_counts hI.1 hI.2.1 hI.2.2.1
  unfold nlTotPop nlTotPush
  rw [show x25519InitFifoLen 2 = 0 from rfl, nlPop_0, nlPop_1, nlPop_2, nlPush_0, nlPush_1,
    nlPush_2]
  rw [show c0NlCnt (.pop 2) k0 = 0 from hz.2.1,
    show c1NlCnt (.pop 2) k1 = 0 from hz.2.2.2.2.2.2.2.2.2.1]
  omega

private theorem nl_totF3_eq {k0 k1 k2 : Nat} (hI : NlInv k0 k1 k2) :
    nlTotPop 3 k0 k1 k2 = c1NlCnt (.pop 3) k1 ∧
    nlTotPush 3 k0 k1 k2 = c0NlCnt (.push 3) k0 + c2NlCnt (.push 3) k2 := by
  have hz := nl_zero_counts hI.1 hI.2.1 hI.2.2.1
  unfold nlTotPop nlTotPush
  rw [show x25519InitFifoLen 3 = 0 from rfl, nlPop_0, nlPop_1, nlPop_2, nlPush_0, nlPush_1,
    nlPush_2]
  rw [show c0NlCnt (.pop 3) k0 = 0 from hz.2.2.1,
    show c1NlCnt (.push 3) k1 = 0 from hz.2.2.2.2.2.2.2.1,
    show c2NlCnt (.pop 3) k2 = 0 from hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  omega

private theorem nl_stageA_k12_zero {k0 k1 k2 : Nat} (hI : NlInv k0 k1 k2) (h0 : k0 < 17) :
    k1 = 0 ∧ k2 = 0 := by
  have ⟨hk0, hk1, hk2, hF, _, hW0, _, _, _, _, hFin⟩ := hI
  have hk1z : k1 = 0 := by
    by_cases h : 0 < k1
    · have := hW0 h; omega
    · omega
  have hp02 : c0NlCnt (.push 2) k0 = 0 :=
    Nat.eq_zero_of_le_zero (c0NlCnt_le_const _ (by omega : k0 ≤ 17) (by decide) (by decide))
  have hp12 : c1NlCnt (.push 2) k1 = 0 := by rw [hk1z]; decide
  have hk2_lt : k2 < 12879 := by
    by_cases h : 12879 ≤ k2
    · have := hFin h; omega
    · omega
  have hp22 : c2NlCnt (.push 2) k2 = 0 :=
    Nat.eq_zero_of_le_zero (c2NlCnt_le_const _ (by omega : k2 ≤ 12878) (by decide) (by decide))
  have hf2 := (hF 2).1
  rw [(nl_totF2_eq hI).1, (nl_totF2_eq hI).2, hp02, hp12, hp22] at hf2
  have hk2z : k2 = 0 := by
    by_cases h : 0 < k2
    · have := c2NlCnt_ge_const (.pop 2) h hk2 (by decide : c2NlCnt (.pop 2) 1 = 1); omega
    · omega
  exact ⟨hk1z, hk2z⟩

private theorem nl_c1_le_22736_imp_c2_le_12774 {k0 k1 k2 : Nat}
    (hI : NlInv k0 k1 k2) (h1 : k1 ≤ 22736) : k2 ≤ 12774 ∧ k0 ≤ 15475 := by
  have ⟨hk0, hk1, hk2, hF, _, _, _, _, _, _, hFin⟩ := hI
  have hp10 : c1NlCnt (.push 0) k1 ≤ 4088 := c1NlCnt_le_const _ h1 (by decide) (by decide)
  have hp20 : c2NlCnt (.push 0) k2 ≤ 17 := c2NlCnt_le_const _ hk2 (by decide) (by decide)
  have hf0 := (hF 0).1
  rw [(nl_totF0_eq hI).1, (nl_totF0_eq hI).2] at hf0
  have hk0Lt : k0 < 15476 := c0_lt_of_cnt_lt (.pop 0) hk0 (by decide) (by
    rw [show c0NlCnt (.pop 0) 15476 = 4182 by decide]; omega)
  have hp02 : c0NlCnt (.push 2) k0 ≤ 2304 :=
    c0NlCnt_le_const _ (by omega : k0 ≤ 15475) (by decide) (by decide)
  have hp12 : c1NlCnt (.push 2) k1 ≤ 6127 := c1NlCnt_le_const _ h1 (by decide) (by decide)
  have hk2LtF : k2 < 12879 := by
    by_cases h : 12879 ≤ k2
    · have := hFin h; omega
    · omega
  have hp22 : c2NlCnt (.push 2) k2 = 0 :=
    Nat.eq_zero_of_le_zero (c2NlCnt_le_const _ (by omega : k2 ≤ 12878) (by decide) (by decide))
  have hf2 := (hF 2).1
  rw [(nl_totF2_eq hI).1, (nl_totF2_eq hI).2, hp22] at hf2
  have hk2Le : k2 < 12775 := c2_lt_of_cnt_lt (.pop 2) hk2 (by decide) (by
    rw [show c2NlCnt (.pop 2) 12775 = 8432 by decide]; omega)
  exact ⟨by omega, by omega⟩

private theorem nl_c0_le_15334_imp {k0 k1 k2 : Nat}
    (hI : NlInv k0 k1 k2) (h0 : k0 ≤ 15334) : k1 ≤ 22736 ∧ k2 ≤ 12774 := by
  have ⟨hk0, hk1, hk2, hF, _, _, _, _, _, _, _⟩ := hI
  have hp01 : c0NlCnt (.push 1) k0 ≤ 6383 := c0NlCnt_le_const _ h0 (by decide) (by decide)
  have hp21 : c2NlCnt (.push 1) k2 ≤ 1 := c2NlCnt_le_const _ hk2 (by decide) (by decide)
  have hf1 := (hF 1).1
  rw [(nl_totF1_eq hI).1, (nl_totF1_eq hI).2] at hf1
  have hr01 : c0NlCnt (.pop 1) k0 = 8 ∨ k0 < 17 := by
    by_cases h17 : 17 ≤ k0
    · exact Or.inl (Nat.le_antisymm (c0NlCnt_le_const _ hk0 (by decide) (by decide))
        (c0NlCnt_ge_const _ h17 hk0 (by decide)))
    · exact Or.inr (by omega)
  have hk1Le : k1 ≤ 22736 := by
    rcases hr01 with h8 | hlt
    · have hk1Lt : k1 < 22737 := c1_lt_of_cnt_lt (.pop 1) hk1 (by decide) (by
        rw [show c1NlCnt (.pop 1) 22737 = 6392 by decide]; omega)
      omega
    · have := (nl_stageA_k12_zero hI hlt).1; omega
  exact ⟨hk1Le, (nl_c1_le_22736_imp_c2_le_12774 hI hk1Le).1⟩

private theorem nl_c0_le_15476_imp_c2_le_12862 {k0 k1 k2 : Nat}
    (hI : NlInv k0 k1 k2) (h0 : k0 ≤ 15476) : k2 ≤ 12862 := by
  have ⟨hk0, hk1, hk2, hF, _, _, _, _, _, _, hFin⟩ := hI
  have hk2LtF : k2 < 12879 := by
    by_cases h : 12879 ≤ k2
    · have := hFin h; omega
    · omega
  have hp02 : c0NlCnt (.push 2) k0 ≤ 2304 := c0NlCnt_le_const _ h0 (by decide) (by decide)
  have hp12 : c1NlCnt (.push 2) k1 ≤ 6206 := c1NlCnt_le_const _ hk1 (by decide) (by decide)
  have hp22 : c2NlCnt (.push 2) k2 = 0 :=
    Nat.eq_zero_of_le_zero (c2NlCnt_le_const _ (by omega : k2 ≤ 12878) (by decide) (by decide))
  have hf2 := (hF 2).1
  rw [(nl_totF2_eq hI).1, (nl_totF2_eq hI).2, hp22] at hf2
  have hk2Lt : k2 < 12863 := c2_lt_of_cnt_lt (.pop 2) hk2 (by decide) (by
    rw [show c2NlCnt (.pop 2) 12863 = 8511 by decide]; omega)
  omega

/-- Helper: C1 F1 pops `≤` C0 F1 pushes when `17 ≤ k0` and `k2 ≤ 12783`. -/
private theorem nl_f1_c1_le_c0 {k0 k1 k2 : Nat} (hI : NlInv k0 k1 k2)
    (h0ge : 17 ≤ k0) (h2le : k2 ≤ 12783) :
    c1NlCnt (.pop 1) k1 ≤ c0NlCnt (.push 1) k0 ∧
    c0NlCnt (.push 1) k0 ≤ c1NlCnt (.pop 1) k1 + 9 := by
  have ⟨hk0, _, _, hF, _, _, _, _, _, _, _⟩ := hI
  have hr01 : c0NlCnt (.pop 1) k0 = 8 :=
    Nat.le_antisymm (c0NlCnt_le_const _ hk0 (by decide) (by decide))
      (c0NlCnt_ge_const _ h0ge hk0 (by decide))
  have hp21 : c2NlCnt (.push 1) k2 = 0 :=
    Nat.eq_zero_of_le_zero (c2NlCnt_le_const _ h2le (by decide) (by decide))
  have hf1 := hF 1
  rw [(nl_totF1_eq hI).1, (nl_totF1_eq hI).2, hr01, hp21, show bioFifoDepth = 9 from rfl] at hf1
  omega

/-- Helper: F0 bounds when `k2 ≤ 12774` (C2 has pushed 0 words to F0). -/
private theorem nl_f0_c0_le_c1 {k0 k1 k2 : Nat} (hI : NlInv k0 k1 k2) (h2le : k2 ≤ 12774) :
    c0NlCnt (.pop 0) k0 ≤ 8 + c1NlCnt (.push 0) k1 := by
  have hp20 : c2NlCnt (.push 0) k2 = 0 :=
    Nat.eq_zero_of_le_zero (c2NlCnt_le_const _ h2le (by decide) (by decide))
  have hf0 := (hI.2.2.2.1 0).1
  rw [(nl_totF0_eq hI).1, (nl_totF0_eq hI).2, hp20] at hf0
  omega

/-- Helper: F2 bounds when `k2 ≤ 12878` (C2 has pushed 0 words to F2). -/
private theorem nl_f2_c2_le_c01 {k0 k1 k2 : Nat} (hI : NlInv k0 k1 k2) (h2le : k2 ≤ 12878) :
    c2NlCnt (.pop 2) k2 ≤ c0NlCnt (.push 2) k0 + c1NlCnt (.push 2) k1 := by
  have hp22 : c2NlCnt (.push 2) k2 = 0 :=
    Nat.eq_zero_of_le_zero (c2NlCnt_le_const _ h2le (by decide) (by decide))
  have hf2 := (hI.2.2.2.1 2).1
  rw [(nl_totF2_eq hI).1, (nl_totF2_eq hI).2, hp22] at hf2
  omega

/-- Small `decide`-checked intra-round counts for key ladder milestones. -/
private theorem c0_lr_key_counts (b : Fin 3) (hb : b = 1 ∨ b = 2) :
    ((c0NlLadderRound b).take 1).count (.push 1) = 1 ∧
    ((c0NlLadderRound b).take 1).count (.pop 0) = 0 ∧
    ((c0NlLadderRound b).take 1).count (.push 2) = 0 ∧
    ((c0NlLadderRound b).take 2).count (.push 1) = 1 ∧
    ((c0NlLadderRound b).take 2).count (.pop 0) = 1 ∧
    ((c0NlLadderRound b).take 2).count (.push 2) = 0 ∧
    ((c0NlLadderRound b).take 3).count (.push 1) = 1 ∧
    ((c0NlLadderRound b).take 3).count (.push 2) = 1 ∧
    ((c0NlLadderRound b).take 4).count (.push 1) = 2 ∧
    ((c0NlLadderRound b).take 4).count (.push 2) = 1 ∧
    ((c0NlLadderRound b).take 32).count (.push 2) = 1 ∧
    ((c0NlLadderRound b).take 33).count (.pop 0) = 16 ∧
    ((c0NlLadderRound b).take 40).count (.push 1) = 16 ∧
    ((c0NlLadderRound b).take 41).count (.push 1) = 16 ∧
    ((c0NlLadderRound b).take 41).count (.push 2) = 9 ∧
    ((c0NlLadderRound b).take 42).count (.push 1) = 17 ∧
    ((c0NlLadderRound b).take 42).count (.push 2) = 9 ∧
    ((c0NlLadderRound b).take 42).count (.push 3) = 0 ∧
    ((c0NlLadderRound b).take 42).count (.clrEv b) = 0 ∧
    ((c0NlLadderRound b).take 43).count (.push 1) = 17 ∧
    ((c0NlLadderRound b).take 43).count (.push 2) = 9 ∧
    ((c0NlLadderRound b).take 43).count (.clrEv b) = 0 ∧
    ((c0NlLadderRound b).take 44).count (.push 1) = 17 ∧
    ((c0NlLadderRound b).take 44).count (.push 2) = 9 ∧
    ((c0NlLadderRound b).take 44).count (.clrEv b) = 1 ∧
    ((c0NlLadderRound b).take 51).count (.push 1) = 17 ∧
    ((c0NlLadderRound b).take 51).count (.push 2) = 9 := by
  rcases hb with rfl | rfl <;> decide

private theorem c1_lr_key_counts :
    (c1NlLadderRound.take 1).count (.push 0) = 0 ∧
    (c1NlLadderRound.take 2).count (.push 0) = 1 ∧
    (c1NlLadderRound.take 2).count (.pop 1) = 1 ∧
    (c1NlLadderRound.take 2).count (.push 2) = 0 ∧
    (c1NlLadderRound.take 3).count (.pop 1) = 2 ∧
    (c1NlLadderRound.take 48).count (.push 0) = 15 ∧
    (c1NlLadderRound.take 48).count (.push 2) = 16 ∧
    (c1NlLadderRound.take 49).count (.push 0) = 16 ∧
    (c1NlLadderRound.take 49).count (.push 2) = 16 ∧
    (c1NlLadderRound.take 56).count (.pop 1) = 16 ∧
    (c1NlLadderRound.take 56).count (.push 2) = 16 ∧
    (c1NlLadderRound.take 57).count (.pop 1) = 17 ∧
    (c1NlLadderRound.take 57).count (.push 2) = 16 ∧
    (c1NlLadderRound.take 72).count (.push 0) = 16 ∧
    (c1NlLadderRound.take 72).count (.pop 1) = 17 ∧
    (c1NlLadderRound.take 73).count (.push 2) = 24 ∧
    (c1NlLadderRound.take 73).count (.pop 1) = 17 := by decide

private theorem c2_lr_key_counts (b : Fin 3) (hb : b = 1 ∨ b = 2) :
    ((c2NlLadderRound b).take 0).count (.pop 2) = 0 ∧
    ((c2NlLadderRound b).take 1).count (.pop 2) = 1 ∧
    ((c2NlLadderRound b).take 40).count (.setEv b) = 0 ∧
    ((c2NlLadderRound b).take 41).count (.pop 2) = 25 ∧
    ((c2NlLadderRound b).take 41).count (.push 3) = 16 ∧
    ((c2NlLadderRound b).take 41).count (.setEv b) = 0 ∧
    ((c2NlLadderRound b).take 42).count (.push 3) = 16 ∧
    ((c2NlLadderRound b).take 42).count (.setEv b) = 1 := by
  rcases hb with rfl | rfl <;> decide

private theorem ladderEvFin3_cases (r : Nat) : ladderEvFin3 r = 1 ∨ ladderEvFin3 r = 2 := by
  unfold ladderEvFin3; split <;> simp

private theorem c1_lr_total_counts :
    c1NlLadderRound.count (.push 0) = 16 ∧ c1NlLadderRound.count (.push 2) = 24 ∧
    c1NlLadderRound.count (.pop 1) = 25 ∧ c1NlLadderRound.count (.pop 3) = 24 ∧
    c1NlStart.count (.push 0) = 0 ∧ c1NlStart.count (.push 2) = 0 ∧
    c1NlStart.count (.pop 1) = 8 ∧ c1NlStart.count (.pop 3) = 0 := by decide

private theorem c0_init_total_counts :
    c0NlStageA.count (.push 1) = 0 ∧ c0NlStageA.count (.push 2) = 0 ∧
    c0NlStageA.count (.push 3) = 0 ∧ c0NlStageA.count (.pop 0) = 8 ∧
    c0NlStageA.count (.clrEv 1) = 0 ∧ c0NlStageA.count (.clrEv 2) = 0 ∧
    c0NlStageBInit.count (.push 1) = 8 ∧ c0NlStageBInit.count (.push 2) = 8 ∧
    c0NlStageBInit.count (.push 3) = 0 ∧ c0NlStageBInit.count (.pop 0) = 0 ∧
    c0NlStageBInit.count (.clrEv 1) = 0 ∧ c0NlStageBInit.count (.clrEv 2) = 0 := by decide

private theorem c2_init_total_counts :
    c2NlStart.count (.push 3) = 0 ∧ c2NlStart.count (.pop 2) = 8 ∧
    c2NlStart.count (.setEv 1) = 0 ∧ c2NlStart.count (.setEv 2) = 0 := by decide

/-- Core 0 at `k0 < 15334`: `k0` in ladder round `r`, `q = (k0 - 34) % 60`.
Proves exact `c1NlCnt (.push 2) k1` at every C0 `push 2` site in `c0NlAll`. -/
private theorem nl_hPushIdx_c0_f2 {k0 k1 k2 : Nat} (hI : NlInv k0 k1 k2)
    (hk : k0 < 15497) (ht : c0NlAt k0 = .push 2) :
    nlTotPush 2 k0 k1 k2 = nlPushIdx 0 2 k0 := by
  have ⟨hk0, hk1, hk2, hF, _, _, _, _, _, _, hFin⟩ := hI
  rw [(nl_totF2_eq hI).2]
  have hPIdx : nlPushIdx 0 2 k0 =
      (if k0 < 34 then 0
       else if k0 < 15334 then
         let r := (k0 - 34) / 60
         let q := (k0 - 34) % 60
         if q < 33 then 24 * r else 24 * r + 16
       else if k0 < 15360 then 6120
       else 6206) + c0NlCnt (.push 2) k0 := rfl
  rw [hPIdx]
  by_cases hA : k0 < 17
  · have ⟨hk1z, hk2z⟩ := nl_stageA_k12_zero hI hA
    have hp12 : c1NlCnt (.push 2) k1 = 0 := by rw [hk1z]; decide
    have hp22 : c2NlCnt (.push 2) k2 = 0 := by rw [hk2z]; decide
    simp only [show k0 < 34 by omega, ↓reduceIte, hp12, hp22]; omega
  · by_cases hB : k0 < 34
    · have h2le : k2 ≤ 12774 := (nl_c0_le_15334_imp hI (by omega)).2
      have h1f := (nl_f1_c1_le_c0 hI (by omega) (by omega)).1
      have hp01 : c0NlCnt (.push 1) k0 ≤ 8 := c0NlCnt_le_const _ (by omega : k0 ≤
        34) (by decide) (by decide)
      have hk1Lt : k1 < 12 := c1_lt_of_cnt_lt (.pop 1) hk1 (by decide) (by
        rw [show c1NlCnt (.pop 1) 12 = 10 by decide]; omega)
      have hp12 : c1NlCnt (.push 2) k1 = 0 :=
        Nat.eq_zero_of_le_zero (c1NlCnt_le_const _ (by omega : k1 ≤ 11) (by decide) (by decide))
      have hp22 : c2NlCnt (.push 2) k2 = 0 :=
        Nat.eq_zero_of_le_zero (c2NlCnt_le_const _ (by omega : k2 ≤ 12878) (by decide) (by decide))
      simp only [hB, ↓reduceIte, hp12, hp22]; omega
    · by_cases hLdr : k0 < 15334
      · have h2le : k2 ≤ 12774 := (nl_c0_le_15334_imp hI (by omega)).2
        have hp22 : c2NlCnt (.push 2) k2 = 0 :=
          Nat.eq_zero_of_le_zero (c2NlCnt_le_const _ (by omega : k2 ≤
            12878) (by decide) (by decide))
        obtain ⟨r, hrEq⟩ : ∃ r, r = (k0 - 34) / 60 := ⟨_, rfl⟩
        obtain ⟨q, hqEq⟩ : ∃ q, q = (k0 - 34) % 60 := ⟨_, rfl⟩
        have hr : r < 255 := by omega
        have hq : q < 60 := by omega
        have hk0Eq : k0 = 34 + 60 * r + q := by omega
        have hAt : (c0NlLadderRound (ladderEvFin3 r))[q]'(by rw [c0NlLadderRound_len]; exact hq) =
          .push 2 := by
          unfold c0NlAt at ht
          simp only [show ¬(k0 < 17) by omega, show ¬(k0 < 34) by omega, hLdr, ↓reduceDIte,
            ← hrEq, ← hqEq] at ht
          exact ht
        have hqCase : q = 2 ∨ (33 ≤ q ∧ q ≤ 40) := by
          have hb := ladderEvFin3_cases r
          have hDec : ∀ b : Fin 3, (b = 1 ∨ b = 2) → ∀ j : Fin 60,
              (c0NlLadderRound b)[j.1]'(by rw [c0NlLadderRound_len]; exact j.2) = .push 2 →
              j.1 = 2 ∨ (33 ≤ j.1 ∧ j.1 ≤ 40) := fun b hb' => by rcases hb' with
                rfl | rfl <;> decide
          exact hDec _ hb ⟨q, hq⟩ hAt
        have hf1 := nl_f1_c1_le_c0 hI (by omega) (by omega)
        have hf0 := nl_f0_c0_le_c1 hI h2le
        simp only [show ¬(k0 < 34) by omega, hLdr, ↓reduceIte, hp22, Nat.add_zero, ← hrEq, ← hqEq]
        rcases hqCase with hq2 | ⟨hq33, hq40⟩
        · simp only [show q < 33 by omega, ↓reduceIte]
          have hp01 : c0NlCnt (.push 1) k0 = 8 + 25 * r + 1 := by
            rw [hk0Eq, hq2, c0_at_lr_p1 hr (by decide),
              (c0_lr_key_counts _ (ladderEvFin3_cases r)).2.2.2.1]
          have hr00 : c0NlCnt (.pop 0) k0 = 8 + 16 * r + 1 := by
            rw [hk0Eq, hq2, c0_at_lr_r0 hr (by decide),
              (c0_lr_key_counts _ (ladderEvFin3_cases r)).2.2.2.2.1]
          have h1Ub : c1NlCnt (.push 2) k1 ≤ 24 * r := by
            have hk1Lt : k1 < 9 + 89 * r + 3 := c1_lt_of_cnt_lt (.pop 1) hk1 (by omega) (by
              rw [c1_at_lr _ hr (by decide), c1_lr_total_counts.2.2.1,
                c1_lr_total_counts.2.2.2.2.2.2.1, c1_lr_key_counts.2.2.2.2.1]; omega)
            have hle := c1NlCnt_mono (.push 2) (by omega : k1 ≤ 9 + 89 * r + 2) (by omega)
            rw [c1_at_lr _ hr (by decide), c1_lr_total_counts.2.1, c1_lr_total_counts.2.2.2.2.2.1,
              c1_lr_key_counts.2.2.2.1] at hle
            omega
          have h1Lb : 24 * r ≤ c1NlCnt (.push 2) k1 := by
            have hk1Gt : 9 + 89 * r + 1 < k1 := c1_gt_of_cnt_gt (.push 0) hk1 (by omega) (by
              rw [c1_at_lr _ hr (by decide), c1_lr_total_counts.1, c1_lr_total_counts.2.2.2.2.1,
                c1_lr_key_counts.1]; omega)
            have hge := c1NlCnt_mono (.push 2) (by omega : 9 + 89 * r ≤ k1) hk1
            rw [c1_at_lr_end _ (by omega : r ≤ 255), c1_lr_total_counts.2.1,
              c1_lr_total_counts.2.2.2.2.2.1] at hge
            omega
          omega
        · simp only [show ¬(q < 33) by omega, ↓reduceIte]
          have hr00 : 8 + 16 * r + 16 ≤ c0NlCnt (.pop 0) k0 := by
            have hge := c0NlCnt_mono (.pop 0) (by omega : 34 + 60 * r + 33 ≤ k0) hk0
            rw [c0_at_lr _ hr (by decide), c0_init_total_counts.2.2.2.1,
              c0_init_total_counts.2.2.2.2.2.2.2.2.2.1,
              (c0_lr_key_counts _ (ladderEvFin3_cases r)).2.2.2.2.2.2.2.2.2.2.2.1] at hge
            omega
          have hp01 : c0NlCnt (.push 1) k0 ≤ 8 + 25 * r + 16 := by
            have hle := c0NlCnt_mono (.push 1) (by omega : k0 ≤ 34 + 60 * r + 40) (by omega)
            rw [c0_at_lr _ hr (by decide), c0_init_total_counts.1,
              c0_init_total_counts.2.2.2.2.2.2.1,
              (c0_lr_key_counts _ (ladderEvFin3_cases r)).2.2.2.2.2.2.2.2.2.2.2.2.1] at hle
            omega
          have h1Lb : 24 * r + 16 ≤ c1NlCnt (.push 2) k1 := by
            have hk1Gt : 9 + 89 * r + 48 < k1 := c1_gt_of_cnt_gt (.push 0) hk1 (by omega) (by
              rw [c1_at_lr _ hr (by decide), c1_lr_total_counts.1, c1_lr_total_counts.2.2.2.2.1,
                c1_lr_key_counts.2.2.2.2.2.1]; omega)
            have hge := c1NlCnt_mono (.push 2) (by omega : 9 + 89 * r + 49 ≤ k1) hk1
            rw [c1_at_lr _ hr (by decide), c1_lr_total_counts.2.1, c1_lr_total_counts.2.2.2.2.2.1,
              c1_lr_key_counts.2.2.2.2.2.2.2.2.1] at hge
            omega
          have h1Ub : c1NlCnt (.push 2) k1 ≤ 24 * r + 16 := by
            have hk1Lt : k1 < 9 + 89 * r + 57 := c1_lt_of_cnt_lt (.pop 1) hk1 (by omega) (by
              rw [c1_at_lr _ hr (by decide), c1_lr_total_counts.2.2.1,
                c1_lr_total_counts.2.2.2.2.2.2.1, c1_lr_key_counts.2.2.2.2.2.2.2.2.2.2.2.1]; omega)
            have hle := c1NlCnt_mono (.push 2) (by omega : k1 ≤ 9 + 89 * r + 56) (by omega)
            rw [c1_at_lr _ hr (by decide), c1_lr_total_counts.2.1, c1_lr_total_counts.2.2.2.2.2.1,
              c1_lr_key_counts.2.2.2.2.2.2.2.2.2.2.1] at hle
            omega
          omega
      · by_cases hFsw : k0 < 15360
        · have hk0Eq : k0 = 15336 := by
            have hDec : ∀ j : Fin 26, c0NlFswSgInit[j.1]'(by rw [c0NlFswSgInit_len]; exact j.2) =
              .push 2 →
                j.1 = 2 := by decide
            unfold c0NlAt at ht
            simp only [show ¬(k0 < 17) by omega, show ¬(k0 < 34) by omega,
              show ¬(k0 < 15334) by omega, hFsw, ↓reduceDIte] at ht
            have := hDec ⟨k0 - 15334, by omega⟩ ht; dsimp only at this; omega
          subst hk0Eq
          have hp01 : c0NlCnt (.push 1) 15336 = 6384 := by decide
          have hr00 : c0NlCnt (.pop 0) 15336 = 4089 := by decide
          have hk2Le : k2 ≤ 12774 := by
            have h1Lt : k1 < 22737 := by
              have hf1 := (hF 1).1
              have hr01 : c0NlCnt (.pop 1) 15336 = 8 := by decide
              have hp21 : c2NlCnt (.push 1) k2 ≤ 1 := c2NlCnt_le_const _ hk2 (by decide) (by decide)
              rw [(nl_totF1_eq hI).1, (nl_totF1_eq hI).2, hr01, hp01] at hf1
              exact c1_lt_of_cnt_lt (.pop 1) hk1 (by decide) (by
                rw [show c1NlCnt (.pop 1) 22737 = 6392 by decide]; omega)
            exact (nl_c1_le_22736_imp_c2_le_12774 hI (by omega)).1
          have hf1 := nl_f1_c1_le_c0 hI (by decide) (by omega)
          have hf0 := nl_f0_c0_le_c1 hI hk2Le
          have h1Lb : 6120 ≤ c1NlCnt (.push 2) k1 := by
            have hk1Gt : 22705 < k1 := c1_gt_of_cnt_gt (.push 0) hk1 (by decide) (by
              rw [show c1NlCnt (.push 0) 22705 = 4080 by decide]; omega)
            exact c1NlCnt_ge_const _ (by omega : 22706 ≤ k1) hk1 (by decide)
          have h1Ub : c1NlCnt (.push 2) k1 ≤ 6120 := by
            have hk1Lt : k1 < 22721 := c1_lt_of_cnt_lt (.pop 1) hk1 (by decide) (by
              rw [show c1NlCnt (.pop 1) 22721 = 6392 by decide]; omega)
            exact c1NlCnt_le_const _ (by omega : k1 ≤ 22720) (by decide) (by decide)
          have hp22 : c2NlCnt (.push 2) k2 = 0 :=
            Nat.eq_zero_of_le_zero (c2NlCnt_le_const _ (by omega : k2 ≤
              12878) (by decide) (by decide))
          simp only [show ¬(15336 < 34) by decide, show ¬(15336 < 15334) by decide,
            show 15336 < 15360 by decide, ↓reduceIte, hp22]; omega
        · have hk0Ge : k0 = 15476 ∨ (15485 ≤ k0 ∧ k0 ≤ 15492) := by
            unfold c0NlAt at ht
            simp only [show ¬(k0 < 17) by omega, show ¬(k0 < 34) by omega,
              show ¬(k0 < 15334) by omega, show ¬(k0 < 15360) by omega, ↓reduceDIte] at ht
            by_cases h5 : k0 < 15474
            · simp only [h5, ↓reduceDIte] at ht
              have hNo : ∀ j : Fin 6, c0NlSgFull[j.1]'(by rw [c0NlSgFull_len]; exact j.2) ≠
                .push 2 := by decide
              exact absurd ht (hNo ⟨(k0 - 15360) % 6, Nat.mod_lt _ (by decide)⟩)
            · simp only [h5, ↓reduceDIte] at ht
              by_cases h6 : k0 < 15477
              · simp only [h6, ↓reduceDIte] at ht
                have hDec : ∀ j : Fin 3, c0NlSgLast[j.1]'(by rw [c0NlSgLast_len]; exact j.2) =
                  .push 2 →
                    j.1 = 2 := by decide
                have := hDec ⟨k0 - 15474, by omega⟩ ht; dsimp only at this; exact Or.inl (by omega)
              · simp only [h6, ↓reduceDIte] at ht
                by_cases h7 : k0 < 15494
                · simp only [h7, ↓reduceDIte] at ht
                  have hDec : ∀ j : Fin 17,
                    c0NlStageBFin[j.1]'(by rw [c0NlStageBFin_len]; exact j.2) = .push 2 →
                      8 ≤ j.1 ∧ j.1 ≤ 15 := by decide
                  have := hDec ⟨k0 - 15477, by
                    omega⟩ ht; dsimp only at this; exact Or.inr (by omega)
                · simp only [h7, hk, ↓reduceDIte] at ht
                  have hNo : ∀ j : Fin 3, c0NlStageC[j.1]'(by rw [c0NlStageC_len]; exact j.2) ≠
                    .push 2 := by decide
                  exact absurd ht (hNo ⟨k0 - 15494, by omega⟩)
          have hk2Lt : k2 < 12879 := by
            by_cases h : 12879 ≤ k2
            · have := hFin h; omega
            · omega
          have hp22 : c2NlCnt (.push 2) k2 = 0 :=
            Nat.eq_zero_of_le_zero (c2NlCnt_le_const _ (by omega : k2 ≤
              12878) (by decide) (by decide))
          have hp12Ub : c1NlCnt (.push 2) k1 ≤ 6206 :=
            c1NlCnt_le_const _ hk1 (by decide) (by decide)
          have hp12Lb : 6206 ≤ c1NlCnt (.push 2) k1 := by
            rcases hk0Ge with hSign | ⟨hk0Lo, _⟩
            · have hk2Le : k2 ≤ 12862 := nl_c0_le_15476_imp_c2_le_12862 hI (by omega)
              have hp20 : c2NlCnt (.push 0) k2 ≤ 8 :=
                c2NlCnt_le_const _ hk2Le (by decide) (by decide)
              have hr00 : c0NlCnt (.pop 0) 15476 = 4182 := by decide
              have hf0 := (hF 0).1
              rw [(nl_totF0_eq hI).1, (nl_totF0_eq hI).2, hSign, hr00] at hf0
              have hk1Gt : 22931 < k1 := c1_gt_of_cnt_gt (.push 0) hk1 (by decide) (by
                rw [show c1NlCnt (.push 0) 22931 = 4165 by decide]; omega)
              exact c1NlCnt_ge_const _ (by omega : 22932 ≤ k1) hk1 (by decide)
            · have hr00 : 4190 ≤ c0NlCnt (.pop 0) k0 :=
                c0NlCnt_ge_const _ hk0Lo hk0 (by decide)
              have hp20 : c2NlCnt (.push 0) k2 ≤ 16 :=
                c2NlCnt_le_const _ (by omega : k2 ≤ 12878) (by decide) (by decide)
              have hf0 := (hF 0).1
              rw [(nl_totF0_eq hI).1, (nl_totF0_eq hI).2] at hf0
              have hk1Gt : 22931 < k1 := c1_gt_of_cnt_gt (.push 0) hk1 (by decide) (by
                rw [show c1NlCnt (.push 0) 22931 = 4165 by decide]; omega)
              exact c1NlCnt_ge_const _ (by omega : 22932 ≤ k1) hk1 (by decide)
          simp only [show ¬(k0 < 34) by omega, show ¬(k0 < 15334) by omega,
            show ¬(k0 < 15360) by omega, ↓reduceIte, hp22]; omega

private theorem nl_hPushIdx_c0_f1 {k0 k1 k2 : Nat} (hI : NlInv k0 k1 k2)
    (hk : k0 < 15497) (ht : c0NlAt k0 = .push 1) :
    nlTotPush 1 k0 k1 k2 = nlPushIdx 0 1 k0 := by
  have ⟨hk0, hk1, hk2, hF, _, _, _, h12784, h22738, _, _⟩ := hI
  rw [(nl_totF1_eq hI).2]
  have hPIdx : nlPushIdx 0 1 k0 = (if k0 < 15360 then 8 else 9) + c0NlCnt (.push 1) k0 := rfl
  rw [hPIdx]
  by_cases hPre : k0 < 15360
  · simp only [hPre, ↓reduceIte]
    have hk0Le : k0 ≤ 15350 := by
      by_cases hL : k0 < 15334
      · omega
      · unfold c0NlAt at ht
        simp only [show ¬(k0 < 17) by omega, show ¬(k0 < 34) by omega, hL, hPre, ↓reduceDIte] at ht
        have hDec : ∀ j : Fin 26, c0NlFswSgInit[j.1]'(by rw [c0NlFswSgInit_len]; exact j.2) =
          .push 1 →
            j.1 ≤ 16 := by decide
        have := hDec ⟨k0 - 15334, by omega⟩ ht; dsimp only at this; omega
    have hk2Le : k2 ≤ 12783 := by
      by_cases h : 12784 ≤ k2
      · have := h12784 h; omega
      · omega
    have hp21 : c2NlCnt (.push 1) k2 = 0 :=
      Nat.eq_zero_of_le_zero (c2NlCnt_le_const _ hk2Le (by decide) (by decide))
    omega
  · simp only [hPre, ↓reduceIte]
    have hk0Ge : 15364 ≤ k0 := by
      unfold c0NlAt at ht
      simp only [show ¬(k0 < 17) by omega, show ¬(k0 < 34) by omega,
        show ¬(k0 < 15334) by omega, hPre, ↓reduceDIte] at ht
      by_cases h5 : k0 < 15474
      · simp only [h5, ↓reduceDIte] at ht
        have hDec : ∀ j : Fin 6, c0NlSgFull[j.1]'(by rw [c0NlSgFull_len]; exact j.2) = .push 1 →
            4 ≤ j.1 := by decide
        have := hDec ⟨(k0 - 15360) % 6, Nat.mod_lt _ (by decide)⟩ ht; dsimp only at this; omega
      · omega
    have hk2Ge : 12784 ≤ k2 := by
      by_cases h : 12784 ≤ k2
      · exact h
      · have hk1Le : k1 ≤ 22737 := by
          by_cases h1 : 22738 ≤ k1
          · have := h22738 h1; omega
          · omega
        have hp10 : c1NlCnt (.push 0) k1 ≤ 4088 := c1NlCnt_le_const _ hk1Le (by decide) (by decide)
        have hp20 : c2NlCnt (.push 0) k2 ≤ 8 :=
          c2NlCnt_le_const _ (by omega : k2 ≤ 12783) (by decide) (by decide)
        have hr00 : 4108 ≤ c0NlCnt (.pop 0) k0 := c0NlCnt_ge_const _ hk0Ge hk0 (by decide)
        have hf0 := (hF 0).1
        rw [(nl_totF0_eq hI).1, (nl_totF0_eq hI).2] at hf0
        omega
    have hp21 : c2NlCnt (.push 1) k2 = 1 :=
      Nat.le_antisymm (c2NlCnt_le_const _ hk2 (by decide) (by decide))
        (c2NlCnt_ge_const _ hk2Ge hk2 (by decide))
    omega

private theorem nl_hPushIdx_c0_f3 {k0 k1 k2 : Nat} (hI : NlInv k0 k1 k2)
    (hk : k0 < 15497) (ht : c0NlAt k0 = .push 3) :
    nlTotPush 3 k0 k1 k2 = nlPushIdx 0 3 k0 := by
  have ⟨hk0, hk1, hk2, hF, _, _, hEvM, _, _, _, _⟩ := hI
  rw [(nl_totF3_eq hI).2]
  have hPIdx : nlPushIdx 0 3 k0 =
      (if k0 < 15334 then 16 * ((k0 - 34) / 60 + 1) else 4088) + c0NlCnt (.push 3) k0 := rfl
  rw [hPIdx]
  by_cases hLdr : k0 < 15334
  · have hk0Ge34 : 34 ≤ k0 := by
      by_cases h1 : k0 < 17
      · unfold c0NlAt at ht; simp only [h1, ↓reduceDIte] at ht
        have hNo : ∀ j : Fin 17, c0NlStageA[j.1]'(by rw [c0NlStageA_len]; exact j.2) ≠ .push 3 :=
          by decide
        exact absurd ht (hNo ⟨k0, h1⟩)
      · by_cases h2 : k0 < 34
        · unfold c0NlAt at ht; simp only [h1, h2, ↓reduceDIte] at ht
          have hNo : ∀ j : Fin 17, c0NlStageBInit[j.1]'(by rw [c0NlStageBInit_len]; exact j.2) ≠
            .push 3 := by decide
          exact absurd ht (hNo ⟨k0 - 17, by omega⟩)
        · omega
    obtain ⟨r, hrEq⟩ : ∃ r, r = (k0 - 34) / 60 := ⟨_, rfl⟩
    obtain ⟨q, hqEq⟩ : ∃ q, q = (k0 - 34) % 60 := ⟨_, rfl⟩
    have hr : r < 255 := by omega
    have hq : q < 60 := by omega
    have hk0Eq : k0 = 34 + 60 * r + q := by omega
    have hAt : (c0NlLadderRound (ladderEvFin3 r))[q]'(by rw [c0NlLadderRound_len]; exact hq) =
      .push 3 := by
      unfold c0NlAt at ht
      simp only [show ¬(k0 < 17) by omega, show ¬(k0 < 34) by omega, hLdr, ↓reduceDIte,
        ← hrEq, ← hqEq] at ht
      exact ht
    have hqB : 44 ≤ q ∧ q ≤ 51 := by
      have hDec : ∀ b : Fin 3, (b = 1 ∨ b = 2) → ∀ j : Fin 60,
          (c0NlLadderRound b)[j.1]'(by rw [c0NlLadderRound_len]; exact j.2) = .push 3 →
          44 ≤ j.1 ∧ j.1 ≤ 51 := fun b hb => by rcases hb with rfl | rfl <;> decide
      exact hDec _ (ladderEvFin3_cases r) ⟨q, hq⟩ hAt
    have h2le : k2 ≤ 12774 := (nl_c0_le_15334_imp hI (by omega)).2
    have h2Gt : 8 + 50 * r + 41 < k2 := hEvM r hr (by omega)
    have h2Lb : 16 * (r + 1) ≤ c2NlCnt (.push 3) k2 := by
      have hge := c2NlCnt_mono (.push 3) (by omega : 8 + 50 * r + 42 ≤ k2) hk2
      rw [c2_at_lr_p3 hr (by decide),
        (c2_lr_key_counts _ (ladderEvFin3_cases r)).2.2.2.2.2.2.1] at hge
      omega
    have h2Ub : c2NlCnt (.push 3) k2 ≤ 16 * (r + 1) := by
      have hp01 : c0NlCnt (.push 1) k0 ≤ 8 + 25 * r + 17 := by
        have hle := c0NlCnt_mono (.push 1) (by omega : k0 ≤ 34 + 60 * r + 51) (by omega)
        rw [c0_at_lr_p1 hr (by decide),
          (c0_lr_key_counts _ (ladderEvFin3_cases
            r)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hle
        omega
      have hp02 : c0NlCnt (.push 2) k0 ≤ 8 + 9 * (r + 1) := by
        have hle := c0NlCnt_mono (.push 2) (by omega : k0 ≤ 34 + 60 * r + 51) (by omega)
        rw [c0_at_lr_p2 hr (by decide),
          (c0_lr_key_counts _ (ladderEvFin3_cases
            r)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at hle
        omega
      have hf1 := (nl_f1_c1_le_c0 hI (by omega) (by omega)).1
      have hk1Lt : k1 < 9 + 89 * (r + 1) := by
        by_cases hrLast : r + 1 < 255
        · exact c1_lt_of_cnt_lt (.pop 1) hk1 (by omega) (by
            rw [c1_at_lr_end _ (by omega : r + 1 ≤ 255), c1_lr_total_counts.2.2.1,
              c1_lr_total_counts.2.2.2.2.2.2.1]; omega)
        · exact c1_lt_of_cnt_lt (.pop 1) hk1 (by omega) (by
            rw [show 9 + 89 * (r + 1) = 22704 by omega,
              show c1NlCnt (.pop 1) 22704 = 6383 by decide]; omega)
      have hp12 : c1NlCnt (.push 2) k1 ≤ 24 * (r + 1) := by
        have hle := c1NlCnt_mono (.push 2) (by omega : k1 ≤ 9 + 89 * (r + 1)) (by omega)
        rw [c1_at_lr_end _ (by omega : r + 1 ≤ 255), c1_lr_total_counts.2.1,
          c1_lr_total_counts.2.2.2.2.2.1] at hle
        omega
      have hf2 := nl_f2_c2_le_c01 hI (by omega)
      have hk2Lt : k2 < 8 + 50 * (r + 1) + 1 := by
        by_cases hrLast : r + 1 < 255
        · exact c2_lt_of_cnt_lt (.pop 2) hk2 (by omega) (by
            rw [c2_at_lr_r2 hrLast (by decide),
              (c2_lr_key_counts _ (ladderEvFin3_cases (r + 1))).2.1]; omega)
        · exact c2_lt_of_cnt_lt (.pop 2) hk2 (by omega) (by
            rw [show 8 + 50 * (r + 1) + 1 = 12759 by omega,
              show c2NlCnt (.pop 2) 12759 = 8424 by decide]; omega)
      have hle := c2NlCnt_mono (.push 3) (by omega : k2 ≤ 8 + 50 * (r + 1)) (by omega)
      rw [c2_at_lr_end_p3 (by omega : r + 1 ≤ 255)] at hle
      omega
    simp only [hLdr, ↓reduceIte, ← hrEq]; omega
  · have hk0Eq : k0 = 15495 := by
      unfold c0NlAt at ht
      simp only [show ¬(k0 < 17) by omega, show ¬(k0 < 34) by omega, hLdr, ↓reduceDIte] at ht
      by_cases h4 : k0 < 15360
      · simp only [h4, ↓reduceDIte] at ht
        have hNo : ∀ j : Fin 26, c0NlFswSgInit[j.1]'(by rw [c0NlFswSgInit_len]; exact j.2) ≠
          .push 3 := by decide
        exact absurd ht (hNo ⟨k0 - 15334, by omega⟩)
      · simp only [h4, ↓reduceDIte] at ht
        by_cases h5 : k0 < 15474
        · simp only [h5, ↓reduceDIte] at ht
          have hNo : ∀ j : Fin 6, c0NlSgFull[j.1]'(by rw [c0NlSgFull_len]; exact j.2) ≠ .push 3 :=
            by decide
          exact absurd ht (hNo ⟨(k0 - 15360) % 6, Nat.mod_lt _ (by decide)⟩)
        · simp only [h5, ↓reduceDIte] at ht
          by_cases h6 : k0 < 15477
          · simp only [h6, ↓reduceDIte] at ht
            have hNo : ∀ j : Fin 3, c0NlSgLast[j.1]'(by rw [c0NlSgLast_len]; exact j.2) ≠
              .push 3 := by decide
            exact absurd ht (hNo ⟨k0 - 15474, by omega⟩)
          · simp only [h6, ↓reduceDIte] at ht
            by_cases h7 : k0 < 15494
            · simp only [h7, ↓reduceDIte] at ht
              have hNo : ∀ j : Fin 17, c0NlStageBFin[j.1]'(by rw [c0NlStageBFin_len]; exact j.2) ≠
                .push 3 := by decide
              exact absurd ht (hNo ⟨k0 - 15477, by omega⟩)
            · simp only [h7, hk, ↓reduceDIte] at ht
              have hDec : ∀ j : Fin 3, c0NlStageC[j.1]'(by rw [c0NlStageC_len]; exact j.2) =
                .push 3 →
                  j.1 = 1 := by decide
              have := hDec ⟨k0 - 15494, by omega⟩ ht; dsimp only at this; omega
    subst hk0Eq
    have hr00 : c0NlCnt (.pop 0) 15495 = 4191 := by decide
    have hp10 : c1NlCnt (.push 0) k1 ≤ 4166 := c1NlCnt_le_const _ hk1 (by decide) (by decide)
    have hf0 := (hF 0).1
    rw [(nl_totF0_eq hI).1, (nl_totF0_eq hI).2, hr00] at hf0
    have hk2Gt : 12887 < k2 := c2_gt_of_cnt_gt (.push 0) (m := 12887) hk2 (by decide) (by
      rw [show c2NlCnt (.push 0) 12887 = 16 by decide]; omega)
    have hp23 : c2NlCnt (.push 3) k2 = 4088 := by
      have : k2 = 12888 := by omega
      rw [this]; decide
    simp only [show ¬(15495 < 15334) by decide, ↓reduceIte, hp23]
    exact Nat.add_comm _ _

private theorem nl_hPushIdx_c1_f0 {k0 k1 k2 : Nat} (hI : NlInv k0 k1 k2)
    (hk : k1 < 22932) (ht : c1NlAt k1 = .push 0) :
    nlTotPush 0 k0 k1 k2 = nlPushIdx 1 0 k1 := by
  have ⟨hk0, hk1, hk2, _, _, _, _, _, h22738, h15476, _⟩ := hI
  rw [(nl_totF0_eq hI).2]
  have hPIdx : nlPushIdx 1 0 k1 = 8 + (if k1 < 22738 then 0 else 8) + c1NlCnt (.push 0) k1 := rfl
  rw [hPIdx]
  by_cases hPre : k1 < 22738
  · have hk1Le : k1 ≤ 22736 := by
      by_cases hEq : k1 = 22737
      · subst hEq; exfalso; exact absurd ht (by decide)
      · omega
    have hk2Le : k2 ≤ 12774 := (nl_c1_le_22736_imp_c2_le_12774 hI hk1Le).1
    have hp20 : c2NlCnt (.push 0) k2 = 0 :=
      Nat.eq_zero_of_le_zero (c2NlCnt_le_const _ hk2Le (by decide) (by decide))
    simp only [hPre, ↓reduceIte, hp20]; omega
  · have hk2Ge : 12784 ≤ k2 := h22738 (by omega)
    have hk0Le : k0 ≤ 15475 := by
      by_cases h0 : 15476 ≤ k0
      · have := h15476 h0; omega
      · omega
    have hk2Le : k2 ≤ 12862 := nl_c0_le_15476_imp_c2_le_12862 hI (by omega)
    have hp20 : c2NlCnt (.push 0) k2 = 8 :=
      Nat.le_antisymm (c2NlCnt_le_const _ hk2Le (by decide) (by decide))
        (c2NlCnt_ge_const _ hk2Ge hk2 (by decide))
    simp only [hPre, ↓reduceIte, hp20]; omega

private theorem nl_hPushIdx_c1_f2 {k0 k1 k2 : Nat} (hI : NlInv k0 k1 k2)
    (hk : k1 < 22932) (ht : c1NlAt k1 = .push 2) :
    nlTotPush 2 k0 k1 k2 = nlPushIdx 1 2 k1 := by
  have ⟨hk0, hk1, hk2, _, _, hW0, _, h12784, h22738, h15476, hFin⟩ := hI
  rw [(nl_totF2_eq hI).2]
  have hPIdx : nlPushIdx 1 2 k1 =
      (if k1 < 22704 then
         let r := (k1 - 9) / 89
         let q := (k1 - 9) % 89
         if q < 57 then 8 + 9 * r + 1 else 8 + 9 * (r + 1)
       else 2304) + c1NlCnt (.push 2) k1 := rfl
  rw [hPIdx]
  have hk0Le15475 : k0 ≤ 15475 := by
    by_cases h0 : 15476 ≤ k0
    · have := h15476 h0; omega
    · omega
  have hk2LtF : k2 < 12879 := by
    by_cases h : 12879 ≤ k2
    · have := hFin h; omega
    · omega
  have hp22 : c2NlCnt (.push 2) k2 = 0 :=
    Nat.eq_zero_of_le_zero (c2NlCnt_le_const _ (by omega : k2 ≤ 12878) (by decide) (by decide))
  by_cases hLdr : k1 < 22704
  · have hk1Ge9 : 9 ≤ k1 := by
      by_cases h1 : k1 < 9
      · unfold c1NlAt at ht; simp only [h1, ↓reduceDIte] at ht
        have hNo : ∀ j : Fin 9, c1NlStart[j.1]'(by rw [c1NlStart_len]; exact j.2) ≠ .push 2 := by
          decide
        exact absurd ht (hNo ⟨k1, h1⟩)
      · omega
    have hk2Le : k2 ≤ 12774 := (nl_c1_le_22736_imp_c2_le_12774 hI (by omega)).1
    have h0ge17 : 17 ≤ k0 := hW0 (by omega)
    have hf1 := (nl_f1_c1_le_c0 hI h0ge17 (by omega)).1
    have hf0 := nl_f0_c0_le_c1 hI hk2Le
    obtain ⟨r, hrEq⟩ : ∃ r, r = (k1 - 9) / 89 := ⟨_, rfl⟩
    obtain ⟨q, hqEq⟩ : ∃ q, q = (k1 - 9) % 89 := ⟨_, rfl⟩
    have hr : r < 255 := by omega
    have hq : q < 89 := by omega
    have hk1Eq : k1 = 9 + 89 * r + q := by omega
    have hAt : c1NlLadderRound[q]'(by rw [c1NlLadderRound_len]; exact hq) = .push 2 := by
      unfold c1NlAt at ht
      simp only [show ¬(k1 < 9) by omega, hLdr, ↓reduceDIte, ← hqEq] at ht
      exact ht
    have hqCase : (3 ≤ q ∧ q ≤ 48) ∨ (57 ≤ q ∧ q ≤ 72) := by
      have hDec : ∀ j : Fin 89, c1NlLadderRound[j.1]'(by rw [c1NlLadderRound_len]; exact j.2) =
        .push 2 →
          (3 ≤ j.1 ∧ j.1 ≤ 48) ∨ (57 ≤ j.1 ∧ j.1 ≤ 72) := by decide
      exact hDec ⟨q, hq⟩ hAt
    simp only [hLdr, ↓reduceIte, hp22, Nat.add_zero, ← hrEq, ← hqEq]
    rcases hqCase with ⟨hq3, hq48⟩ | ⟨hq57, hq72⟩
    · simp only [show q < 57 by omega, ↓reduceIte]
      have hr11 : 8 + 25 * r + 2 ≤ c1NlCnt (.pop 1) k1 := by
        have hge := c1NlCnt_mono (.pop 1) (by omega : 9 + 89 * r + 3 ≤ k1) hk1
        rw [c1_at_lr _ hr (by decide), c1_lr_total_counts.2.2.1, c1_lr_total_counts.2.2.2.2.2.2.1,
          c1_lr_key_counts.2.2.2.2.1] at hge
        omega
      have hp10 : c1NlCnt (.push 0) k1 ≤ 16 * r + 15 := by
        have hle := c1NlCnt_mono (.push 0) (by omega : k1 ≤ 9 + 89 * r + 48) (by omega)
        rw [c1_at_lr _ hr (by decide), c1_lr_total_counts.1, c1_lr_total_counts.2.2.2.2.1,
          c1_lr_key_counts.2.2.2.2.2.1] at hle
        omega
      have h0Lb : 8 + 9 * r + 1 ≤ c0NlCnt (.push 2) k0 := by
        have hk0Gt : 34 + 60 * r + 3 < k0 := c0_gt_of_cnt_gt (.push 1) hk0 (by omega) (by
          rw [c0_at_lr_p1 hr (by decide),
            (c0_lr_key_counts _ (ladderEvFin3_cases r)).2.2.2.2.2.2.1]; omega)
        have hge := c0NlCnt_mono (.push 2) (by omega : 34 + 60 * r + 3 ≤ k0) hk0
        rw [c0_at_lr_p2 hr (by decide),
          (c0_lr_key_counts _ (ladderEvFin3_cases r)).2.2.2.2.2.2.2.1] at hge
        omega
      have h0Ub : c0NlCnt (.push 2) k0 ≤ 8 + 9 * r + 1 := by
        have hk0Lt : k0 < 34 + 60 * r + 33 := c0_lt_of_cnt_lt (.pop 0) hk0 (by omega) (by
          rw [c0_at_lr_r0 hr (by decide),
            (c0_lr_key_counts _ (ladderEvFin3_cases r)).2.2.2.2.2.2.2.2.2.2.2.1]; omega)
        have hle := c0NlCnt_mono (.push 2) (by omega : k0 ≤ 34 + 60 * r + 32) (by omega)
        rw [c0_at_lr_p2 hr (by decide),
          (c0_lr_key_counts _ (ladderEvFin3_cases r)).2.2.2.2.2.2.2.2.2.2.1] at hle
        omega
      omega
    · simp only [show ¬(q < 57) by omega, ↓reduceIte]
      have hr11 : 8 + 25 * r + 17 ≤ c1NlCnt (.pop 1) k1 := by
        have hge := c1NlCnt_mono (.pop 1) (by omega : 9 + 89 * r + 57 ≤ k1) hk1
        rw [c1_at_lr _ hr (by decide), c1_lr_total_counts.2.2.1, c1_lr_total_counts.2.2.2.2.2.2.1,
          c1_lr_key_counts.2.2.2.2.2.2.2.2.2.2.2.1] at hge
        omega
      have hp10 : c1NlCnt (.push 0) k1 ≤ 16 * (r + 1) := by
        have hle := c1NlCnt_mono (.push 0) (by omega : k1 ≤ 9 + 89 * r + 72) (by omega)
        rw [c1_at_lr _ hr (by decide), c1_lr_total_counts.1, c1_lr_total_counts.2.2.2.2.1,
          c1_lr_key_counts.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hle
        omega
      have h0Lb : 8 + 9 * (r + 1) ≤ c0NlCnt (.push 2) k0 := by
        have hk0Gt : 34 + 60 * r + 41 < k0 := c0_gt_of_cnt_gt (.push 1) hk0 (by omega) (by
          rw [c0_at_lr_p1 hr (by decide),
            (c0_lr_key_counts _ (ladderEvFin3_cases r)).2.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega)
        have hge := c0NlCnt_mono (.push 2) (by omega : 34 + 60 * r + 42 ≤ k0) hk0
        rw [c0_at_lr_p2 hr (by decide),
          (c0_lr_key_counts _ (ladderEvFin3_cases r)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hge
        omega
      have h0Ub : c0NlCnt (.push 2) k0 ≤ 8 + 9 * (r + 1) := by
        by_cases hrLast : r + 1 < 255
        · have hk0Lt : k0 < 34 + 60 * (r + 1) + 2 := c0_lt_of_cnt_lt (.pop 0) hk0 (by omega) (by
            rw [c0_at_lr_r0 hrLast (by decide),
              (c0_lr_key_counts _ (ladderEvFin3_cases (r + 1))).2.2.2.2.1]; omega)
          have hle := c0NlCnt_mono (.push 2) (by omega : k0 ≤ 34 + 60 * (r + 1) + 1) (by omega)
          rw [c0_at_lr_p2 hrLast (by decide),
            (c0_lr_key_counts _ (ladderEvFin3_cases (r + 1))).2.2.1] at hle
          omega
        · have hk0Lt : k0 < 15336 := c0_lt_of_cnt_lt (.pop 0) hk0 (by decide) (by
            rw [show c0NlCnt (.pop 0) 15336 = 4089 by decide]; omega)
          have hle : c0NlCnt (.push 2) k0 ≤ 2303 :=
            c0NlCnt_le_const (.push 2) (by omega : k0 ≤ 15335) (by decide) (by decide)
          omega
      omega
  · simp only [hLdr, ↓reduceIte, hp22, Nat.add_zero]
    have h0Ub : c0NlCnt (.push 2) k0 ≤ 2304 :=
      c0NlCnt_le_const _ hk0Le15475 (by decide) (by decide)
    have h0Lb : 2304 ≤ c0NlCnt (.push 2) k0 := by
      by_cases hSg : 22738 ≤ k1
      · have hk0Ge : 15351 ≤ k0 := h12784 (h22738 hSg)
        exact c0NlCnt_ge_const _ hk0Ge hk0 (by decide)
      · have hk1Ge : 22721 ≤ k1 := by
          unfold c1NlAt at ht
          simp only [show ¬(k1 < 9) by omega, hLdr, show k1 < 22738 by omega, ↓reduceDIte] at ht
          have hDec : ∀ j : Fin 34, c1NlFswSgInit[j.1]'(by rw [c1NlFswSgInit_len]; exact j.2) =
            .push 2 →
              17 ≤ j.1 := by decide
          have := hDec ⟨k1 - 22704, by omega⟩ ht; dsimp only at this; omega
        have hk2Le : k2 ≤ 12774 := (nl_c1_le_22736_imp_c2_le_12774 hI (by
          by_cases hEq : k1 = 22737
          · subst hEq; exfalso; exact absurd ht (by decide)
          · omega)).1
        have hf1 := (nl_f1_c1_le_c0 hI (hW0 (by omega)) (by omega)).1
        have hr11 : 6392 ≤ c1NlCnt (.pop 1) k1 := c1NlCnt_ge_const _ hk1Ge hk1 (by decide)
        have hk0Gt : 15350 < k0 := c0_gt_of_cnt_gt (.push 1) hk0 (by decide) (by
          rw [show c0NlCnt (.push 1) 15350 = 6391 by decide]; omega)
        exact c0NlCnt_ge_const _ (by omega : 15351 ≤ k0) hk0 (by decide)
    omega

private theorem nl_hPushIdx_c2 {k0 k1 k2 : Nat} (hI : NlInv k0 k1 k2)
    (f : FifoId) (hk : k2 < 12888) (ht : c2NlAt k2 = .push f) :
    nlTotPush f k0 k1 k2 = nlPushIdx 2 f k2 := by
  have ⟨hk0, hk1, hk2, hF, _, _, hEvM, h12784, h22738, h15476, hFin⟩ := hI
  rcases f with ⟨v, hv⟩
  match v with
  | 0 =>
    change nlTotPush 0 k0 k1 k2 = nlPushIdx 2 0 k2
    rw [(nl_totF0_eq hI).2]
    have hPIdx : nlPushIdx 2 0 k2 = 8 + (if k2 < 12784 then 4088 else 4166) +
      c2NlCnt (.push 0) k2 := rfl
    rw [hPIdx]
    by_cases hPre : k2 < 12784
    · simp only [hPre, ↓reduceIte]
      have hk2Ge : 12775 ≤ k2 := by
        by_cases hL : k2 < 12758
        · exfalso
          by_cases hS : k2 < 8
          · unfold c2NlAt at ht; simp only [hS, ↓reduceDIte] at ht
            have hNo : ∀ j : Fin 8, c2NlStart[j.1]'(by rw [c2NlStart_len]; exact j.2) ≠ .push 0 :=
              by decide
            exact hNo ⟨k2, hS⟩ ht
          · unfold c2NlAt at ht; simp only [hS, hL, ↓reduceDIte] at ht
            have hNo : ∀ b : Fin 3, (b = 1 ∨ b = 2) → ∀ j : Fin 50,
                (c2NlLadderRound b)[j.1]'(by rw [c2NlLadderRound_len]; exact j.2) ≠ .push 0 :=
              fun b hb => by rcases hb with rfl | rfl <;> decide
            exact hNo _ (ladderEvFin3_cases _) ⟨(k2 - 8) % 50, Nat.mod_lt _ (by decide)⟩ ht
        · unfold c2NlAt at ht
          simp only [show ¬(k2 < 8) by omega, hL, hPre, ↓reduceDIte] at ht
          have hDec : ∀ j : Fin 26, c2NlFswSgInit[j.1]'(by rw [c2NlFswSgInit_len]; exact j.2) =
            .push 0 →
              17 ≤ j.1 := by decide
          have := hDec ⟨k2 - 12758, by omega⟩ ht; dsimp only at this; omega
      have hk1Ge : 22737 ≤ k1 := by
        by_cases h1 : k1 ≤ 22736
        · have := (nl_c1_le_22736_imp_c2_le_12774 hI h1).1; omega
        · omega
      have hk1Le : k1 ≤ 22737 := by
        by_cases h1 : 22738 ≤ k1
        · have := h22738 h1; omega
        · omega
      have hp10 : c1NlCnt (.push 0) k1 = 4088 := by
        have : k1 = 22737 := by omega
        rw [this]; decide
      omega
    · simp only [hPre, ↓reduceIte]
      have hk2Ge : 12863 ≤ k2 := by
        unfold c2NlAt at ht
        simp only [show ¬(k2 < 8) by omega, show ¬(k2 < 12758) by omega, hPre, ↓reduceDIte] at ht
        by_cases h4 : k2 < 12856
        · simp only [h4, ↓reduceDIte] at ht
          have hNo : ∀ j : Fin 8, c2NlSgPairFull[j.1]'(by rw [c2NlSgPairFull_len]; exact j.2) ≠
            .push 0 := by decide
          exact absurd ht (hNo ⟨(k2 - 12784) % 8, Nat.mod_lt _ (by decide)⟩)
        · simp only [h4, ↓reduceDIte] at ht
          by_cases h5 : k2 < 12862
          · simp only [h5, ↓reduceDIte] at ht
            have hNo : ∀ j : Fin 6, c2NlSgPairLast[j.1]'(by rw [c2NlSgPairLast_len]; exact j.2) ≠
              .push 0 := by decide
            exact absurd ht (hNo ⟨k2 - 12856, by omega⟩)
          · simp only [h5, hk, ↓reduceDIte] at ht
            have hDec : ∀ j : Fin 26, c2NlFin[j.1]'(by rw [c2NlFin_len]; exact j.2) = .push 0 →
                1 ≤ j.1 := by decide
            have := hDec ⟨k2 - 12862, by omega⟩ ht; dsimp only at this; omega
      have hk0Ge : 15477 ≤ k0 := by
        by_cases h0 : k0 ≤ 15476
        · have := nl_c0_le_15476_imp_c2_le_12862 hI h0; omega
        · omega
      have hk1Eq : k1 = 22932 := by have := h15476 (by omega); omega
      have hp10 : c1NlCnt (.push 0) k1 = 4166 := by rw [hk1Eq]; decide
      omega
  | 1 =>
    change nlTotPush 1 k0 k1 k2 = nlPushIdx 2 1 k2
    have hk2Eq : k2 = 12783 := by
      unfold c2NlAt at ht
      by_cases h1 : k2 < 8
      · simp only [h1, ↓reduceDIte] at ht
        have hNo : ∀ j : Fin 8, c2NlStart[j.1]'(by rw [c2NlStart_len]; exact j.2) ≠ .push 1 := by
          decide
        exact absurd ht (hNo ⟨k2, h1⟩)
      · simp only [h1, ↓reduceDIte] at ht
        by_cases h2 : k2 < 12758
        · simp only [h2, ↓reduceDIte] at ht
          have hNo : ∀ b : Fin 3, (b = 1 ∨ b = 2) → ∀ j : Fin 50,
              (c2NlLadderRound b)[j.1]'(by rw [c2NlLadderRound_len]; exact j.2) ≠ .push 1 :=
            fun b hb => by rcases hb with rfl | rfl <;> decide
          exact absurd ht (hNo _ (ladderEvFin3_cases _) ⟨(k2 - 8) % 50, Nat.mod_lt _ (by decide)⟩)
        · simp only [h2, ↓reduceDIte] at ht
          by_cases h3 : k2 < 12784
          · simp only [h3, ↓reduceDIte] at ht
            have hDec : ∀ j : Fin 26, c2NlFswSgInit[j.1]'(by rw [c2NlFswSgInit_len]; exact j.2) =
              .push 1 →
                j.1 = 25 := by decide
            have := hDec ⟨k2 - 12758, by omega⟩ ht; dsimp only at this; omega
          · simp only [h3, ↓reduceDIte] at ht
            by_cases h4 : k2 < 12856
            · simp only [h4, ↓reduceDIte] at ht
              have hNo : ∀ j : Fin 8, c2NlSgPairFull[j.1]'(by rw [c2NlSgPairFull_len]; exact j.2) ≠
                .push 1 := by decide
              exact absurd ht (hNo ⟨(k2 - 12784) % 8, Nat.mod_lt _ (by decide)⟩)
            · simp only [h4, ↓reduceDIte] at ht
              by_cases h5 : k2 < 12862
              · simp only [h5, ↓reduceDIte] at ht
                have hNo : ∀ j : Fin 6,
                  c2NlSgPairLast[j.1]'(by rw [c2NlSgPairLast_len]; exact j.2) ≠ .push 1 := by decide
                exact absurd ht (hNo ⟨k2 - 12856, by omega⟩)
              · simp only [h5, hk, ↓reduceDIte] at ht
                have hNo : ∀ j : Fin 26, c2NlFin[j.1]'(by rw [c2NlFin_len]; exact j.2) ≠ .push 1 :=
                  by decide
                exact absurd ht (hNo ⟨k2 - 12862, by omega⟩)
    subst hk2Eq
    have hk1Eq : k1 = 22737 := by
      have hGe : 22737 ≤ k1 := by
        by_cases h : k1 ≤ 22736
        · have := (nl_c1_le_22736_imp_c2_le_12774 hI h).1; omega
        · omega
      have hLe : k1 ≤ 22737 := by
        by_cases h : 22738 ≤ k1
        · have := h22738 h; omega
        · omega
      omega
    have hp01Lb : 6392 ≤ c0NlCnt (.push 1) k0 := by
      have hr11 : c1NlCnt (.pop 1) k1 = 6392 := by rw [hk1Eq]; decide
      have hp21 : c2NlCnt (.push 1) 12783 = 0 := by decide
      have hf1 := (hF 1).1
      have hr01 : c0NlCnt (.pop 1) k0 ≤ 8 := c0NlCnt_le_const _ hk0 (by decide) (by decide)
      rw [(nl_totF1_eq hI).1, (nl_totF1_eq hI).2, hr11, hp21] at hf1
      have h0Ge17 : 17 ≤ k0 := hI.2.2.2.2.2.1 (by omega)
      have hr01Eq : c0NlCnt (.pop 1) k0 = 8 :=
        Nat.le_antisymm hr01 (c0NlCnt_ge_const _ h0Ge17 hk0 (by decide))
      omega
    have hp01Ub : c0NlCnt (.push 1) k0 ≤ 6392 := by
      have hp10 : c1NlCnt (.push 0) k1 = 4088 := by rw [hk1Eq]; decide
      have hp20 : c2NlCnt (.push 0) 12783 = 8 := by decide
      have hf0 := (hF 0).1
      rw [(nl_totF0_eq hI).1, (nl_totF0_eq hI).2, hp10, hp20] at hf0
      have hk0Lt : k0 < 15364 := c0_lt_of_cnt_lt (.pop 0) hk0 (by decide) (by
        rw [show c0NlCnt (.pop 0) 15364 = 4108 by decide]; omega)
      exact c0NlCnt_le_const _ (by omega : k0 ≤ 15363) (by decide) (by decide)
    rw [(nl_totF1_eq hI).2, show c2NlCnt (.push 1) 12783 = 0 by decide]
    change 8 + c0NlCnt (.push 1) k0 + 0 = 6400; omega
  | 2 =>
    change nlTotPush 2 k0 k1 k2 = nlPushIdx 2 2 k2
    have hk2Ge : 12879 ≤ k2 := by
      unfold c2NlAt at ht
      by_cases h1 : k2 < 8
      · simp only [h1, ↓reduceDIte] at ht
        have hNo : ∀ j : Fin 8, c2NlStart[j.1]'(by rw [c2NlStart_len]; exact j.2) ≠ .push 2 := by
          decide
        exact absurd ht (hNo ⟨k2, h1⟩)
      · simp only [h1, ↓reduceDIte] at ht
        by_cases h2 : k2 < 12758
        · simp only [h2, ↓reduceDIte] at ht
          have hNo : ∀ b : Fin 3, (b = 1 ∨ b = 2) → ∀ j : Fin 50,
              (c2NlLadderRound b)[j.1]'(by rw [c2NlLadderRound_len]; exact j.2) ≠ .push 2 :=
            fun b hb => by rcases hb with rfl | rfl <;> decide
          exact absurd ht (hNo _ (ladderEvFin3_cases _) ⟨(k2 - 8) % 50, Nat.mod_lt _ (by decide)⟩)
        · simp only [h2, ↓reduceDIte] at ht
          by_cases h3 : k2 < 12784
          · simp only [h3, ↓reduceDIte] at ht
            have hNo : ∀ j : Fin 26, c2NlFswSgInit[j.1]'(by rw [c2NlFswSgInit_len]; exact j.2) ≠
              .push 2 := by decide
            exact absurd ht (hNo ⟨k2 - 12758, by omega⟩)
          · simp only [h3, ↓reduceDIte] at ht
            by_cases h4 : k2 < 12856
            · simp only [h4, ↓reduceDIte] at ht
              have hNo : ∀ j : Fin 8, c2NlSgPairFull[j.1]'(by rw [c2NlSgPairFull_len]; exact j.2) ≠
                .push 2 := by decide
              exact absurd ht (hNo ⟨(k2 - 12784) % 8, Nat.mod_lt _ (by decide)⟩)
            · simp only [h4, ↓reduceDIte] at ht
              by_cases h5 : k2 < 12862
              · simp only [h5, ↓reduceDIte] at ht
                have hNo : ∀ j : Fin 6,
                  c2NlSgPairLast[j.1]'(by rw [c2NlSgPairLast_len]; exact j.2) ≠ .push 2 := by decide
                exact absurd ht (hNo ⟨k2 - 12856, by omega⟩)
              · simp only [h5, hk, ↓reduceDIte] at ht
                have hDec : ∀ j : Fin 26, c2NlFin[j.1]'(by rw [c2NlFin_len]; exact j.2) = .push 2 →
                    17 ≤ j.1 := by decide
                have := hDec ⟨k2 - 12862, by omega⟩ ht; dsimp only at this; omega
    have hk0Ge : 15493 ≤ k0 := hFin hk2Ge
    have hk1Eq : k1 = 22932 := by have := h15476 (by omega); omega
    have hp02 : c0NlCnt (.push 2) k0 = 2313 :=
      Nat.le_antisymm (c0NlCnt_le_const _ hk0 (by decide) (by decide))
        (c0NlCnt_ge_const _ hk0Ge hk0 (by decide))
    have hp12 : c1NlCnt (.push 2) k1 = 6206 := by rw [hk1Eq]; decide
    rw [(nl_totF2_eq hI).2, hp02, hp12]
    change 2313 + 6206 + c2NlCnt (.push 2) k2 = 8519 + c2NlCnt (.push 2) k2; omega
  | 3 =>
    change nlTotPush 3 k0 k1 k2 = nlPushIdx 2 3 k2
    rw [(nl_totF3_eq hI).2]
    have hPIdx : nlPushIdx 2 3 k2 =
        (if k2 < 12758 then 8 * ((k2 - 8) / 50) else 2040) + c2NlCnt (.push 3) k2 := rfl
    rw [hPIdx]
    by_cases hLdr : k2 < 12758
    · have hk2Ge8 : 8 ≤ k2 := by
        by_cases hS : k2 < 8
        · unfold c2NlAt at ht; simp only [hS, ↓reduceDIte] at ht
          have hNo : ∀ j : Fin 8, c2NlStart[j.1]'(by rw [c2NlStart_len]; exact j.2) ≠ .push 3 := by
            decide
          exact absurd ht (hNo ⟨k2, hS⟩)
        · omega
      obtain ⟨r, hrEq⟩ : ∃ r, r = (k2 - 8) / 50 := ⟨_, rfl⟩
      obtain ⟨q, hqEq⟩ : ∃ q, q = (k2 - 8) % 50 := ⟨_, rfl⟩
      have hr : r < 255 := by omega
      have hq : q < 50 := by omega
      have hAt : (c2NlLadderRound (ladderEvFin3 r))[q]'(by rw [c2NlLadderRound_len]; exact hq) =
        .push 3 := by
        unfold c2NlAt at ht
        simp only [show ¬(k2 < 8) by omega, hLdr, ↓reduceDIte, ← hrEq, ← hqEq] at ht
        exact ht
      have hqB : 1 ≤ q ∧ q ≤ 40 := by
        have hDec : ∀ b : Fin 3, (b = 1 ∨ b = 2) → ∀ j : Fin 50,
            (c2NlLadderRound b)[j.1]'(by rw [c2NlLadderRound_len]; exact j.2) = .push 3 →
            1 ≤ j.1 ∧ j.1 ≤ 40 := fun b hb => by rcases hb with rfl | rfl <;> decide
        exact hDec _ (ladderEvFin3_cases r) ⟨q, hq⟩ hAt
      have h0Ub : c0NlCnt (.push 3) k0 ≤ 8 * r := by
        have hk0Le : k0 ≤ 34 + 60 * r + 42 := by
          by_cases h : 34 + 60 * r + 42 < k0
          · have := hEvM r hr h; omega
          · omega
        have hle := c0NlCnt_mono (.push 3) hk0Le (by omega)
        rw [c0_at_lr_p3 hr (by decide),
          (c0_lr_key_counts _ (ladderEvFin3_cases r)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hle
        omega
      have h0Lb : 8 * r ≤ c0NlCnt (.push 3) k0 := by
        have hr22 : 8 + 33 * r + 1 ≤ c2NlCnt (.pop 2) k2 := by
          have hge := c2NlCnt_mono (.pop 2) (by omega : 8 + 50 * r + 1 ≤ k2) hk2
          rw [c2_at_lr_r2 hr (by decide),
            (c2_lr_key_counts _ (ladderEvFin3_cases r)).2.1] at hge
          omega
        have hk0Ge : 34 + 60 * r + 3 ≤ k0 := by
          by_cases h : 34 + 60 * r + 3 ≤ k0
          · exact h
          · have hp02 : c0NlCnt (.push 2) k0 ≤ 8 + 9 * r := by
              have hle := c0NlCnt_mono (.push 2) (by omega : k0 ≤ 34 + 60 * r + 2) (by omega)
              rw [c0_at_lr_p2 hr (by decide),
                (c0_lr_key_counts _ (ladderEvFin3_cases r)).2.2.2.2.2.1] at hle
              omega
            have hp01 : c0NlCnt (.push 1) k0 ≤ 8 + 25 * r + 1 := by
              have hle := c0NlCnt_mono (.push 1) (by omega : k0 ≤ 34 + 60 * r + 2) (by omega)
              rw [c0_at_lr_p1 hr (by decide),
                (c0_lr_key_counts _ (ladderEvFin3_cases r)).2.2.2.1] at hle
              omega
            have hp12 : c1NlCnt (.push 2) k1 ≤ 24 * r := by
              by_cases h17 : 17 ≤ k0
              · have hf1 := (nl_f1_c1_le_c0 hI h17 (by omega)).1
                have hk1Lt : k1 < 9 + 89 * r + 3 := c1_lt_of_cnt_lt (.pop 1) hk1 (by omega) (by
                  rw [c1_at_lr _ hr (by decide), c1_lr_total_counts.2.2.1,
                    c1_lr_total_counts.2.2.2.2.2.2.1, c1_lr_key_counts.2.2.2.2.1]; omega)
                have hle := c1NlCnt_mono (.push 2) (by omega : k1 ≤ 9 + 89 * r + 2) (by omega)
                rw [c1_at_lr _ hr (by decide), c1_lr_total_counts.2.1,
                  c1_lr_total_counts.2.2.2.2.2.1, c1_lr_key_counts.2.2.2.1] at hle
                omega
              · have := (nl_stageA_k12_zero hI (by omega)).1
                rw [this, show c1NlCnt (.push 2) 0 = 0 by decide]; omega
            have hf2 := nl_f2_c2_le_c01 hI (by omega)
            omega
        have hge := c0NlCnt_mono (.push 3) (by omega : 34 + 60 * r ≤ k0) hk0
        rw [c0_at_lr_end_p3 (by omega : r ≤ 255)] at hge
        omega
      simp only [hLdr, ↓reduceIte, ← hrEq]; omega
    · have hk2B : 12759 ≤ k2 ∧ k2 ≤ 12766 := by
        unfold c2NlAt at ht
        simp only [show ¬(k2 < 8) by omega, hLdr, ↓reduceDIte] at ht
        by_cases h3 : k2 < 12784
        · simp only [h3, ↓reduceDIte] at ht
          have hDec : ∀ j : Fin 26, c2NlFswSgInit[j.1]'(by rw [c2NlFswSgInit_len]; exact j.2) =
            .push 3 →
              1 ≤ j.1 ∧ j.1 ≤ 8 := by decide
          have := hDec ⟨k2 - 12758, by omega⟩ ht; dsimp only at this; omega
        · simp only [h3, ↓reduceDIte] at ht
          by_cases h4 : k2 < 12856
          · simp only [h4, ↓reduceDIte] at ht
            have hNo : ∀ j : Fin 8, c2NlSgPairFull[j.1]'(by rw [c2NlSgPairFull_len]; exact j.2) ≠
              .push 3 := by decide
            exact absurd ht (hNo ⟨(k2 - 12784) % 8, Nat.mod_lt _ (by decide)⟩)
          · simp only [h4, ↓reduceDIte] at ht
            by_cases h5 : k2 < 12862
            · simp only [h5, ↓reduceDIte] at ht
              have hNo : ∀ j : Fin 6, c2NlSgPairLast[j.1]'(by rw [c2NlSgPairLast_len]; exact j.2) ≠
                .push 3 := by decide
              exact absurd ht (hNo ⟨k2 - 12856, by omega⟩)
            · simp only [h5, hk, ↓reduceDIte] at ht
              have hNo : ∀ j : Fin 26, c2NlFin[j.1]'(by rw [c2NlFin_len]; exact j.2) ≠ .push 3 :=
                by decide
              exact absurd ht (hNo ⟨k2 - 12862, by omega⟩)
      have h0Ub : c0NlCnt (.push 3) k0 ≤ 2040 := by
        have hk0Le : k0 ≤ 15494 := by
          have hp10 : c1NlCnt (.push 0) k1 ≤ 4166 := c1NlCnt_le_const _ hk1 (by decide) (by decide)
          have hp20 : c2NlCnt (.push 0) k2 = 0 :=
            Nat.eq_zero_of_le_zero (c2NlCnt_le_const _ (by omega : k2 ≤
              12774) (by decide) (by decide))
          have hf0 := (hF 0).1
          rw [(nl_totF0_eq hI).1, (nl_totF0_eq hI).2, hp20] at hf0
          have hk0Lt : k0 < 15494 := c0_lt_of_cnt_lt (.pop 0) hk0 (by decide) (by
            rw [show c0NlCnt (.pop 0) 15494 = 4191 by decide]; omega)
          omega
        exact c0NlCnt_le_const _ hk0Le (by decide) (by decide)
      have h0Lb : 2040 ≤ c0NlCnt (.push 3) k0 := by
        have hr22 : 8424 ≤ c2NlCnt (.pop 2) k2 := c2NlCnt_ge_const _ hk2B.1 hk2 (by decide)
        have hk0Ge : 15334 ≤ k0 := by
          by_cases h : 15334 ≤ k0
          · exact h
          · have hp02 : c0NlCnt (.push 2) k0 ≤ 2303 :=
              c0NlCnt_le_const _ (by omega : k0 ≤ 15334) (by decide) (by decide)
            have hp01 : c0NlCnt (.push 1) k0 ≤ 6383 :=
              c0NlCnt_le_const _ (by omega : k0 ≤ 15334) (by decide) (by decide)
            have hp12 : c1NlCnt (.push 2) k1 ≤ 6120 := by
              by_cases h17 : 17 ≤ k0
              · have hf1 := (nl_f1_c1_le_c0 hI h17 (by omega)).1
                have hk1Lt : k1 < 22707 := c1_lt_of_cnt_lt (.pop 1) hk1 (by decide) (by
                  rw [show c1NlCnt (.pop 1) 22707 = 6385 by decide]; omega)
                exact c1NlCnt_le_const _ (by omega : k1 ≤ 22706) (by decide) (by decide)
              · have := (nl_stageA_k12_zero hI (by omega)).1
                rw [this, show c1NlCnt (.push 2) 0 = 0 by decide]; omega
            have hf2 := nl_f2_c2_le_c01 hI (by omega)
            omega
        exact c0NlCnt_ge_const _ hk0Ge hk0 (by decide)
      simp only [hLdr, ↓reduceIte]; omega
  | _ + 4 => omega

private theorem c0_at_lr_clr1 {r c : Nat} (hr : r < 255) (hc : c < 60) :
    c0NlCnt (.clrEv 1) (34 + 60 * r + c) =
      (r + 1) / 2 + ((c0NlLadderRound (ladderEvFin3 r)).take c).count (.clrEv 1) := by
  rw [c0_at_lr (.clrEv 1) hr hc]
  exact congrArg (· + _) (by simp [show c0NlStageA.count (.clrEv 1) = 0 by decide,
    show c0NlStageBInit.count (.clrEv 1) = 0 by decide])

private theorem c0_at_lr_clr2 {r c : Nat} (hr : r < 255) (hc : c < 60) :
    c0NlCnt (.clrEv 2) (34 + 60 * r + c) =
      r / 2 + ((c0NlLadderRound (ladderEvFin3 r)).take c).count (.clrEv 2) := by
  rw [c0_at_lr (.clrEv 2) hr hc]
  exact congrArg (· + _) (by simp [show c0NlStageA.count (.clrEv 2) = 0 by decide,
    show c0NlStageBInit.count (.clrEv 2) = 0 by decide])

private theorem c2_at_lr_s1 {r c : Nat} (hr : r < 255) (hc : c < 50) :
    c2NlCnt (.setEv 1) (8 + 50 * r + c) =
      (r + 1) / 2 + ((c2NlLadderRound (ladderEvFin3 r)).take c).count (.setEv 1) := by
  rw [c2_at_lr (.setEv 1) hr hc]
  exact congrArg (· + _) (by simp [show c2NlStart.count (.setEv 1) = 0 by decide])

private theorem c2_at_lr_s2 {r c : Nat} (hr : r < 255) (hc : c < 50) :
    c2NlCnt (.setEv 2) (8 + 50 * r + c) =
      r / 2 + ((c2NlLadderRound (ladderEvFin3 r)).take c).count (.setEv 2) := by
  rw [c2_at_lr (.setEv 2) hr hc]
  exact congrArg (· + _) (by simp [show c2NlStart.count (.setEv 2) = 0 by decide])

private theorem c2_at_lr_end_s1 {r : Nat} (hr : r ≤ 255) :
    c2NlCnt (.setEv 1) (8 + 50 * r) = (r + 1) / 2 := by
  rw [c2_at_lr_end (.setEv 1) hr]; simp [show c2NlStart.count (.setEv 1) = 0 by decide]

private theorem c2_at_lr_end_s2 {r : Nat} (hr : r ≤ 255) :
    c2NlCnt (.setEv 2) (8 + 50 * r) = r / 2 := by
  rw [c2_at_lr_end (.setEv 2) hr]; simp [show c2NlStart.count (.setEv 2) = 0 by decide]

private theorem c0_at_lr_end_clr1 {r : Nat} (hr : r ≤ 255) :
    c0NlCnt (.clrEv 1) (34 + 60 * r) = (r + 1) / 2 := by
  rw [c0_at_lr_end (.clrEv 1) hr]
  simp [show c0NlStageA.count (.clrEv 1) = 0 by decide, show c0NlStageBInit.count (.clrEv 1) = 0 by
    decide]

private theorem c0_at_lr_end_clr2 {r : Nat} (hr : r ≤ 255) :
    c0NlCnt (.clrEv 2) (34 + 60 * r) = r / 2 := by
  rw [c0_at_lr_end (.clrEv 2) hr]
  simp [show c0NlStageA.count (.clrEv 2) = 0 by decide, show c0NlStageBInit.count (.clrEv 2) = 0 by
    decide]

private theorem fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  rcases x with ⟨_ | _ | _ | _, h⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
  · omega

private theorem fin4_cases (x : FifoId) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  rcases x with ⟨_ | _ | _ | _ | _, h⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr rfl))
  · omega

private theorem c0NlAll_no_tag {x : CommTag} {k : Nat} (hk : k < 15497)
    (h0 : c0NlCnt x 15497 = 0) (ht : c0NlAt k = x) : False := by
  have h1 := c0NlAll_take_count x (k + 1) (by omega)
  have h2 := c0NlAll_take_count x k (by omega)
  have hL : c0NlAll.length = 15497 := c0NlAll_len
  have hlt : k < c0NlAll.length := by omega
  have hStep : (c0NlAll.take (k + 1)).count x = (c0NlAll.take k).count x + 1 := by
    rw [List.take_succ_eq_append_getElem hlt, List.count_append, List.count_singleton,
      c0NlAll_getElem k hlt, ht, beq_self_eq_true]
    simp
  have hle := c0NlCnt_mono x (by omega : k + 1 ≤ 15497) (Nat.le_refl _)
  omega

private theorem c1NlAll_no_tag {x : CommTag} {k : Nat} (hk : k < 22932)
    (h0 : c1NlCnt x 22932 = 0) (ht : c1NlAt k = x) : False := by
  have h1 := c1NlAll_take_count x (k + 1) (by omega)
  have h2 := c1NlAll_take_count x k (by omega)
  have hL : c1NlAll.length = 22932 := c1NlAll_len
  have hlt : k < c1NlAll.length := by omega
  have hStep : (c1NlAll.take (k + 1)).count x = (c1NlAll.take k).count x + 1 := by
    rw [List.take_succ_eq_append_getElem hlt, List.count_append, List.count_singleton,
      c1NlAll_getElem k hlt, ht, beq_self_eq_true]
    simp
  have hle := c1NlCnt_mono x (by omega : k + 1 ≤ 22932) (Nat.le_refl _)
  omega

private theorem c2NlAll_no_tag {x : CommTag} {k : Nat} (hk : k < 12888)
    (h0 : c2NlCnt x 12888 = 0) (ht : c2NlAt k = x) : False := by
  have h1 := c2NlAll_take_count x (k + 1) (by omega)
  have h2 := c2NlAll_take_count x k (by omega)
  have hL : c2NlAll.length = 12888 := c2NlAll_len
  have hlt : k < c2NlAll.length := by omega
  have hStep : (c2NlAll.take (k + 1)).count x = (c2NlAll.take k).count x + 1 := by
    rw [List.take_succ_eq_append_getElem hlt, List.count_append, List.count_singleton,
      c2NlAll_getElem k hlt, ht, beq_self_eq_true]
    simp
  have hle := c2NlCnt_mono x (by omega : k + 1 ≤ 12888) (Nat.le_refl _)
  omega

/-- Complete non-local push-index exactness across all 3 cores and all 4 FIFOs. -/
public theorem nl_hPushIdx {k0 k1 k2 : Nat} (hI : NlInv k0 k1 k2)
    (cid : Fin 3) (f : FifoId) :
    match cid.val with
    | 0 => k0 < 15497 → c0NlAt k0 = .push f → nlTotPush f k0 k1 k2 = nlPushIdx 0 f k0
    | 1 => k1 < 22932 → c1NlAt k1 = .push f → nlTotPush f k0 k1 k2 = nlPushIdx 1 f k1
    | _ => k2 < 12888 → c2NlAt k2 = .push f → nlTotPush f k0 k1 k2 = nlPushIdx 2 f k2 := by
  rcases fin3_cases cid with rfl | rfl | rfl
  · intro hk ht
    rcases fin4_cases f with rfl | rfl | rfl | rfl
    · exact absurd ht (fun h => c0NlAll_no_tag hk (by decide) h)
    · exact nl_hPushIdx_c0_f1 hI hk ht
    · exact nl_hPushIdx_c0_f2 hI hk ht
    · exact nl_hPushIdx_c0_f3 hI hk ht
  · intro hk ht
    rcases fin4_cases f with rfl | rfl | rfl | rfl
    · exact nl_hPushIdx_c1_f0 hI hk ht
    · exact absurd ht (fun h => c1NlAll_no_tag hk (by decide) h)
    · exact nl_hPushIdx_c1_f2 hI hk ht
    · exact absurd ht (fun h => c1NlAll_no_tag hk (by decide) h)
  · intro hk ht
    exact nl_hPushIdx_c2 hI f hk ht

/-- Complete non-local pop-index exactness across all 3 cores and all 4 FIFOs. -/
public theorem nl_hPopIdx {k0 k1 k2 : Nat} (hI : NlInv k0 k1 k2)
    (cid : Fin 3) (f : FifoId) :
    match cid.val with
    | 0 => k0 < 15497 → c0NlAt k0 = .pop f → nlTotPop f k0 k1 k2 = nlPopIdx 0 f k0
    | 1 => k1 < 22932 → c1NlAt k1 = .pop f → nlTotPop f k0 k1 k2 = nlPopIdx 1 f k1
    | _ => k2 < 12888 → c2NlAt k2 = .pop f → nlTotPop f k0 k1 k2 = nlPopIdx 2 f k2 := by
  have ⟨hk0, hk1, hk2, _, _, h17, _, _, _, _, _⟩ := hI
  rcases fin3_cases cid with rfl | rfl | rfl
  · intro hk ht
    rcases fin4_cases f with rfl | rfl | rfl | rfl
    · rw [(nl_totF0_eq hI).1]
      rfl
    · have hk0Lt17 : k0 < 17 := by
        by_cases h1 : k0 < 17
        · exact h1
        · have hCnt := c0NlCnt_mono (.pop 1) (by omega : 17 ≤ k0) hk0
          have hStep : (c0NlAll.take (k0 + 1)).count (.pop 1) = (c0NlAll.take k0).count (.pop 1) +
            1 := by
            have hlt : k0 < c0NlAll.length := by rw [c0NlAll_len]; exact hk
            rw [List.take_succ_eq_append_getElem hlt, List.count_append, List.count_singleton,
              c0NlAll_getElem k0 hlt, ht, beq_self_eq_true]
            simp
          rw [c0NlAll_take_count _ (k0 + 1) (by omega), c0NlAll_take_count _ k0 hk0] at hStep
          have h17v : c0NlCnt (.pop 1) 17 = 8 := by decide
          have hMax := c0NlCnt_le_const (.pop 1) (by omega : k0 + 1 ≤
            15497) (by decide) (by decide : c0NlCnt (.pop 1) 15497 = 8)
          omega
      have hk1z := (nl_stageA_k12_zero hI hk0Lt17).1
      rw [(nl_totF1_eq hI).1, hk1z, show c1NlCnt (.pop 1) 0 = 0 by decide]
      simp [nlPopIdx, nlPop]
    · exact absurd ht (fun h => c0NlAll_no_tag hk (by decide) h)
    · exact absurd ht (fun h => c0NlAll_no_tag hk (by decide) h)
  · intro hk ht
    rcases fin4_cases f with rfl | rfl | rfl | rfl
    · exact absurd ht (fun h => c1NlAll_no_tag hk (by decide) h)
    · have hk1Pos : 0 < k1 := by
        by_cases hz : k1 = 0
        · subst hz
          exact absurd ht (by decide)
        · omega
      have h0Ge17 := h17 hk1Pos
      have hr01 : c0NlCnt (.pop 1) k0 = 8 :=
        Nat.le_antisymm (c0NlCnt_le_const _ hk0 (by decide) (by decide))
          (c0NlCnt_ge_const _ h0Ge17 hk0 (by decide))
      rw [(nl_totF1_eq hI).1, hr01]
      rfl
    · exact absurd ht (fun h => c1NlAll_no_tag hk (by decide) h)
    · rw [(nl_totF3_eq hI).1]
      rfl
  · intro hk ht
    rcases fin4_cases f with rfl | rfl | rfl | rfl
    · exact absurd ht (fun h => c2NlAll_no_tag hk (by decide) h)
    · exact absurd ht (fun h => c2NlAll_no_tag hk (by decide) h)
    · rw [(nl_totF2_eq hI).1]
      rfl
    · exact absurd ht (fun h => c2NlAll_no_tag hk (by decide) h)

/-- Exact location of every `.setEv b` on C2 (`k2 = 8 + 50 * r + 41` with `b = ladderEvFin3 r`). -/
private theorem c2_setEv_loc {k2 : Nat} {b : Fin 3} (hk : k2 < 12888) (ht : c2NlAt k2 = .setEv b) :
    ∃ r < 255, k2 = 8 + 50 * r + 41 ∧ b = ladderEvFin3 r := by
  unfold c2NlAt at ht
  by_cases h1 : k2 < 8
  · simp only [h1, ↓reduceDIte] at ht
    have hNo : ∀ b' : Fin 3, ∀ j : Fin 8, c2NlStart[j.1]'(by rw [c2NlStart_len]; exact j.2) ≠
      .setEv b' := by decide
    exact absurd ht (hNo b ⟨k2, h1⟩)
  · simp only [h1, ↓reduceDIte] at ht
    by_cases h2 : k2 < 12758
    · simp only [h2, ↓reduceDIte] at ht
      obtain ⟨r, hrEq⟩ : ∃ r, r = (k2 - 8) / 50 := ⟨_, rfl⟩
      obtain ⟨q, hqEq⟩ : ∃ q, q = (k2 - 8) % 50 := ⟨_, rfl⟩
      have hr : r < 255 := by omega
      have hq : q < 50 := by omega
      simp only [← hrEq, ← hqEq] at ht
      have hDec : ∀ b0 : Fin 3, (b0 = 1 ∨ b0 = 2) → ∀ b' : Fin 3, ∀ j : Fin 50,
          (c2NlLadderRound b0)[j.1]'(by rw [c2NlLadderRound_len]; exact j.2) = .setEv b' →
          j.1 = 41 ∧ b' = b0 := fun b0 hb0 => by rcases hb0 with rfl | rfl <;> decide
      have ⟨hq41, hbEq⟩ := hDec _ (ladderEvFin3_cases r) b ⟨q, hq⟩ ht
      dsimp only at hq41
      exact ⟨r, hr, by omega, hbEq⟩
    · simp only [h2, ↓reduceDIte] at ht
      by_cases h3 : k2 < 12784
      · simp only [h3, ↓reduceDIte] at ht
        have hNo : ∀ b' : Fin 3, ∀ j : Fin 26,
          c2NlFswSgInit[j.1]'(by rw [c2NlFswSgInit_len]; exact j.2) ≠ .setEv b' := by decide
        exact absurd ht (hNo b ⟨k2 - 12758, by omega⟩)
      · simp only [h3, ↓reduceDIte] at ht
        by_cases h4 : k2 < 12856
        · simp only [h4, ↓reduceDIte] at ht
          have hNo : ∀ b' : Fin 3, ∀ j : Fin 8,
            c2NlSgPairFull[j.1]'(by rw [c2NlSgPairFull_len]; exact j.2) ≠ .setEv b' := by decide
          exact absurd ht (hNo b ⟨(k2 - 12784) % 8, Nat.mod_lt _ (by decide)⟩)
        · simp only [h4, ↓reduceDIte] at ht
          by_cases h5 : k2 < 12862
          · simp only [h5, ↓reduceDIte] at ht
            have hNo : ∀ b' : Fin 3, ∀ j : Fin 6,
              c2NlSgPairLast[j.1]'(by rw [c2NlSgPairLast_len]; exact j.2) ≠ .setEv b' := by decide
            exact absurd ht (hNo b ⟨k2 - 12856, by omega⟩)
          · simp only [h5, hk, ↓reduceDIte] at ht
            have hNo : ∀ b' : Fin 3, ∀ j : Fin 26, c2NlFin[j.1]'(by rw [c2NlFin_len]; exact j.2) ≠
              .setEv b' := by decide
            exact absurd ht (hNo b ⟨k2 - 12862, by omega⟩)

/-- Exact location of every `.clrEv b` on C0 (`k0 = 34 + 60 * r + 43` with `b = ladderEvFin3 r`). -/
private theorem c0_lr_ev_loc (ctor : Fin 3 → CommTag) (ofs : Nat)
    (hNoA : ∀ b' : Fin 3, ∀ j : Fin 17,
      c0NlStageA[j.1]'(by rw [c0NlStageA_len]; exact j.2) ≠ ctor b')
    (hNoB : ∀ b' : Fin 3, ∀ j : Fin 17,
      c0NlStageBInit[j.1]'(by rw [c0NlStageBInit_len]; exact j.2) ≠ ctor b')
    (hLr : ∀ b0 : Fin 3, (b0 = 1 ∨ b0 = 2) → ∀ b' : Fin 3, ∀ j : Fin 60,
      (c0NlLadderRound b0)[j.1]'(by rw [c0NlLadderRound_len]; exact j.2) = ctor b' →
      j.1 = ofs ∧ b' = b0)
    (hNoF : ∀ b' : Fin 3, ∀ j : Fin 26,
      c0NlFswSgInit[j.1]'(by rw [c0NlFswSgInit_len]; exact j.2) ≠ ctor b')
    (hNoS : ∀ b' : Fin 3, ∀ j : Fin 6,
      c0NlSgFull[j.1]'(by rw [c0NlSgFull_len]; exact j.2) ≠ ctor b')
    (hNoL : ∀ b' : Fin 3, ∀ j : Fin 3,
      c0NlSgLast[j.1]'(by rw [c0NlSgLast_len]; exact j.2) ≠ ctor b')
    (hNoBf : ∀ b' : Fin 3, ∀ j : Fin 17,
      c0NlStageBFin[j.1]'(by rw [c0NlStageBFin_len]; exact j.2) ≠ ctor b')
    (hNoC : ∀ b' : Fin 3, ∀ j : Fin 3,
      c0NlStageC[j.1]'(by rw [c0NlStageC_len]; exact j.2) ≠ ctor b')
    {k0 : Nat} {b : Fin 3} (hk : k0 < 15497) (ht : c0NlAt k0 = ctor b) :
    ∃ r < 255, k0 = 34 + 60 * r + ofs ∧ b = ladderEvFin3 r := by
  unfold c0NlAt at ht
  by_cases h1 : k0 < 17
  · simp only [h1, ↓reduceDIte] at ht
    exact absurd ht (hNoA b ⟨k0, h1⟩)
  · simp only [h1, ↓reduceDIte] at ht
    by_cases h2 : k0 < 34
    · simp only [h2, ↓reduceDIte] at ht
      exact absurd ht (hNoB b ⟨k0 - 17, by omega⟩)
    · simp only [h2, ↓reduceDIte] at ht
      by_cases h3 : k0 < 15334
      · simp only [h3, ↓reduceDIte] at ht
        obtain ⟨r, hrEq⟩ : ∃ r, r = (k0 - 34) / 60 := ⟨_, rfl⟩
        obtain ⟨q, hqEq⟩ : ∃ q, q = (k0 - 34) % 60 := ⟨_, rfl⟩
        have hr : r < 255 := by omega
        have hq : q < 60 := by omega
        simp only [← hrEq, ← hqEq] at ht
        have ⟨hqo, hbEq⟩ := hLr _ (ladderEvFin3_cases r) b ⟨q, hq⟩ ht
        dsimp only at hqo
        exact ⟨r, hr, by omega, hbEq⟩
      · simp only [h3, ↓reduceDIte] at ht
        by_cases h4 : k0 < 15360
        · simp only [h4, ↓reduceDIte] at ht
          exact absurd ht (hNoF b ⟨k0 - 15334, by omega⟩)
        · simp only [h4, ↓reduceDIte] at ht
          by_cases h5 : k0 < 15474
          · simp only [h5, ↓reduceDIte] at ht
            exact absurd ht (hNoS b ⟨(k0 - 15360) % 6, Nat.mod_lt _ (by decide)⟩)
          · simp only [h5, ↓reduceDIte] at ht
            by_cases h6 : k0 < 15477
            · simp only [h6, ↓reduceDIte] at ht
              exact absurd ht (hNoL b ⟨k0 - 15474, by omega⟩)
            · simp only [h6, ↓reduceDIte] at ht
              by_cases h7 : k0 < 15494
              · simp only [h7, ↓reduceDIte] at ht
                exact absurd ht (hNoBf b ⟨k0 - 15477, by omega⟩)
              · simp only [h7, hk, ↓reduceDIte] at ht
                exact absurd ht (hNoC b ⟨k0 - 15494, by omega⟩)

private theorem c0_clrEv_loc {k0 : Nat} {b : Fin 3} (hk : k0 < 15497) (ht : c0NlAt k0 = .clrEv b) :
    ∃ r < 255, k0 = 34 + 60 * r + 43 ∧ b = ladderEvFin3 r :=
  c0_lr_ev_loc .clrEv 43 (by decide) (by decide)
    (fun _ hb => by rcases hb with rfl | rfl <;> decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hk ht

/-- Exact location of every `.waitEv b` on C0 (`k0 = 34 + 60 * r + 42` with `b = ladderEvFin3 r`).
-/
private theorem c0_waitEv_loc {k0 : Nat} {b : Fin 3} (hk : k0 < 15497)
    (ht : c0NlAt k0 = .waitEv b) :
    ∃ r < 255, k0 = 34 + 60 * r + 42 ∧ b = ladderEvFin3 r :=
  c0_lr_ev_loc .waitEv 42 (by decide) (by decide)
    (fun _ hb => by rcases hb with rfl | rfl <;> decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hk ht

/-- Every `.setEv b` fires only when bit `b` is currently 0 (`totSet = totClr`). -/
public theorem nl_hSetEv0 {k0 k1 k2 : Nat} (hI : NlInv k0 k1 k2)
    (cid : Fin 3) (b : Fin 3) :
    match cid.val with
    | 0 => k0 < 15497 → c0NlAt k0 = .setEv b → nlTotSet b k0 k1 k2 = nlTotClr b k0 k1 k2
    | 1 => k1 < 22932 → c1NlAt k1 = .setEv b → nlTotSet b k0 k1 k2 = nlTotClr b k0 k1 k2
    | _ => k2 < 12888 → c2NlAt k2 = .setEv b → nlTotSet b k0 k1 k2 = nlTotClr b k0 k1 k2 := by
  have ⟨hk0, hk1, hk2, _, hE, _, _, _, _, _, _⟩ := hI
  have hz := nl_zero_counts hk0 hk1 hk2
  rcases fin3_cases cid with rfl | rfl | rfl
  · intro hk ht
    rcases fin3_cases b with rfl | rfl | rfl
    · have hk0Eq : k0 = 16 := by
        by_cases h16 : k0 < 16
        · unfold c0NlAt at ht
          simp only [show k0 < 17 by omega, ↓reduceDIte] at ht
          have hDec : ∀ j : Fin 17, c0NlStageA[j.1]'(by rw [c0NlStageA_len]; exact j.2) =
            .setEv 0 → j.1 = 16 := by decide
          have := hDec ⟨k0, by omega⟩ ht
          dsimp only at this
          omega
        · by_cases hEq : k0 = 16
          · exact hEq
          · have hStep : (c0NlAll.take (k0 + 1)).count (.setEv 0) =
              (c0NlAll.take k0).count (.setEv 0) + 1 := by
              have hlt : k0 < c0NlAll.length := by rw [c0NlAll_len]; exact hk
              rw [List.take_succ_eq_append_getElem hlt, List.count_append, List.count_singleton,
                c0NlAll_getElem k0 hlt, ht, beq_self_eq_true]
              simp
            rw [c0NlAll_take_count _ (k0 + 1) (by omega), c0NlAll_take_count _ k0 hk0] at hStep
            have hGe := c0NlCnt_ge_const (.setEv 0) (by omega : 17 ≤
              k0) hk0 (by decide : c0NlCnt (.setEv 0) 17 = 1)
            have hLe := c0NlCnt_le_const (.setEv 0) (by omega : k0 + 1 ≤
              15497) (by decide) (by decide : c0NlCnt (.setEv 0) 15497 = 1)
            omega
      unfold nlTotSet nlTotClr
      rw [nlSet_0, hz.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hk0Eq, show c0NlCnt (.setEv 0) 16 = 0 by decide]
    · exact absurd ht (fun h => c0NlAll_no_tag hk (by decide) h)
    · exact absurd ht (fun h => c0NlAll_no_tag hk (by decide) h)
  · intro hk ht
    rcases fin3_cases b with rfl | rfl | rfl
    · exact absurd ht (fun h => c1NlAll_no_tag hk (by decide) h)
    · exact absurd ht (fun h => c1NlAll_no_tag hk (by decide) h)
    · exact absurd ht (fun h => c1NlAll_no_tag hk (by decide) h)
  · intro hk ht
    obtain ⟨r, hr, hk2Eq, hbEq⟩ := c2_setEv_loc hk ht
    have heB := (hE b).1
    have h0Ge : 34 + 60 * r ≤ k0 := by
      have hr22 : 8 + 33 * r + 1 ≤ c2NlCnt (.pop 2) k2 := by
        have hge := c2NlCnt_mono (.pop 2) (by omega : 8 + 50 * r + 1 ≤ k2) hk2
        rw [c2_at_lr_r2 hr (by decide), (c2_lr_key_counts _ (ladderEvFin3_cases r)).2.1] at hge
        omega
      by_cases h : 34 + 60 * r ≤ k0
      · exact h
      · have hp02 : c0NlCnt (.push 2) k0 ≤ 8 + 9 * r := by
          have hle := c0NlCnt_mono (.push 2) (by omega : k0 ≤ 34 + 60 * r + 2) (by omega)
          rw [c0_at_lr_p2 hr (by decide),
            (c0_lr_key_counts _ (ladderEvFin3_cases r)).2.2.2.2.2.1] at hle
          omega
        have hp01 : c0NlCnt (.push 1) k0 ≤ 8 + 25 * r + 1 := by
          have hle := c0NlCnt_mono (.push 1) (by omega : k0 ≤ 34 + 60 * r + 2) (by omega)
          rw [c0_at_lr_p1 hr (by decide),
            (c0_lr_key_counts _ (ladderEvFin3_cases r)).2.2.2.1] at hle
          omega
        have hp12 : c1NlCnt (.push 2) k1 ≤ 24 * r := by
          by_cases h17 : 17 ≤ k0
          · have hf1 := (nl_f1_c1_le_c0 hI h17 (by omega)).1
            have hk1Lt : k1 < 9 + 89 * r + 3 := c1_lt_of_cnt_lt (.pop 1) hk1 (by omega) (by
              rw [c1_at_lr _ hr (by decide), c1_lr_total_counts.2.2.1,
                c1_lr_total_counts.2.2.2.2.2.2.1, c1_lr_key_counts.2.2.2.2.1]; omega)
            have hle := c1NlCnt_mono (.push 2) (by omega : k1 ≤ 9 + 89 * r + 2) (by omega)
            rw [c1_at_lr _ hr (by decide), c1_lr_total_counts.2.1,
              c1_lr_total_counts.2.2.2.2.2.1, c1_lr_key_counts.2.2.2.1] at hle
            omega
          · have := (nl_stageA_k12_zero hI (by omega)).1
            rw [this, show c1NlCnt (.push 2) 0 = 0 by decide]; omega
        have hf2 := nl_f2_c2_le_c01 hI (by omega)
        omega
    subst hbEq
    rcases ladderEvFin3_cases r with hb1 | hb2
    · rw [hb1] at heB ⊢
      have hTotS : nlTotSet 1 k0 k1 k2 = c2NlCnt (.setEv 1) k2 := by
        unfold nlTotSet; rw [hz.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.2.2.1, nlSet_2]; omega
      have hTotC : nlTotClr 1 k0 k1 k2 = c0NlCnt (.clrEv 1) k0 := by
        unfold nlTotClr; rw [nlClr_0, hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega
      have hs2 : c2NlCnt (.setEv 1) k2 = (r + 1) / 2 := by
        rw [hk2Eq, c2_at_lr_s1 hr (by decide), hb1,
          (c2_lr_key_counts 1 (Or.inl rfl)).2.2.2.2.2.1]; omega
      have hc0 : (r + 1) / 2 ≤ c0NlCnt (.clrEv 1) k0 := by
        have hge := c0NlCnt_mono (.clrEv 1) h0Ge hk0
        rw [c0_at_lr_end_clr1 (by omega)] at hge; exact hge
      rw [hTotS, hTotC] at heB ⊢; omega
    · rw [hb2] at heB ⊢
      have hTotS : nlTotSet 2 k0 k1 k2 = c2NlCnt (.setEv 2) k2 := by
        unfold nlTotSet; rw [hz.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.2.2.2.1, nlSet_2]; omega
      have hTotC : nlTotClr 2 k0 k1 k2 = c0NlCnt (.clrEv 2) k0 := by
        unfold nlTotClr; rw [nlClr_0, hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; omega
      have hs2 : c2NlCnt (.setEv 2) k2 = r / 2 := by
        rw [hk2Eq, c2_at_lr_s2 hr (by decide), hb2,
          (c2_lr_key_counts 2 (Or.inr rfl)).2.2.2.2.2.1]; omega
      have hc0 : r / 2 ≤ c0NlCnt (.clrEv 2) k0 := by
        have hge := c0NlCnt_mono (.clrEv 2) h0Ge hk0
        rw [c0_at_lr_end_clr2 (by omega)] at hge; exact hge
      rw [hTotS, hTotC] at heB ⊢; omega

/-- Every `.clrEv b` fires only when bit `b` is currently 1 (`totSet = totClr + 1`). -/
public theorem nl_hClrEv1 {k0 k1 k2 : Nat} (hI : NlInv k0 k1 k2)
    (cid : Fin 3) (b : Fin 3) :
    match cid.val with
    | 0 => k0 < 15497 → c0NlAt k0 = .clrEv b → nlTotSet b k0 k1 k2 = nlTotClr b k0 k1 k2 + 1
    | 1 => k1 < 22932 → c1NlAt k1 = .clrEv b → nlTotSet b k0 k1 k2 = nlTotClr b k0 k1 k2 + 1
    | _ => k2 < 12888 → c2NlAt k2 = .clrEv b → nlTotSet b k0 k1 k2 = nlTotClr b k0 k1 k2 + 1 := by
  have ⟨hk0, hk1, hk2, _, hE, _, hEvM, _, _, _, _⟩ := hI
  have hz := nl_zero_counts hk0 hk1 hk2
  rcases cid with ⟨_ | _ | _ | _, hc⟩
  · intro hk ht
    obtain ⟨r, hr, hk0Eq, hbEq⟩ := c0_clrEv_loc hk ht
    have h2Gt : 8 + 50 * r + 41 < k2 := hEvM r hr (by omega)
    have heB := (hE b).2
    subst hbEq
    rcases ladderEvFin3_cases r with hb1 | hb2
    · rw [hb1] at heB ⊢
      have hTotS : nlTotSet 1 k0 k1 k2 = c2NlCnt (.setEv 1) k2 := by
        unfold nlTotSet; rw [hz.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.2.2.1, nlSet_2]; omega
      have hTotC : nlTotClr 1 k0 k1 k2 = c0NlCnt (.clrEv 1) k0 := by
        unfold nlTotClr; rw [nlClr_0, hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega
      have hc0 : c0NlCnt (.clrEv 1) k0 = (r + 1) / 2 := by
        rw [hk0Eq, c0_at_lr_clr1 hr (by decide), hb1,
          (c0_lr_key_counts 1 (Or.inl rfl)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega
      have hs2 : (r + 1) / 2 + 1 ≤ c2NlCnt (.setEv 1) k2 := by
        have hge := c2NlCnt_mono (.setEv 1) (by omega : 8 + 50 * r + 42 ≤ k2) hk2
        rw [c2_at_lr_s1 hr (by decide), hb1,
          (c2_lr_key_counts 1 (Or.inl rfl)).2.2.2.2.2.2.2] at hge; exact hge
      rw [hTotS, hTotC] at heB ⊢; omega
    · rw [hb2] at heB ⊢
      have hTotS : nlTotSet 2 k0 k1 k2 = c2NlCnt (.setEv 2) k2 := by
        unfold nlTotSet; rw [hz.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.2.2.2.1, nlSet_2]; omega
      have hTotC : nlTotClr 2 k0 k1 k2 = c0NlCnt (.clrEv 2) k0 := by
        unfold nlTotClr; rw [nlClr_0, hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; omega
      have hc0 : c0NlCnt (.clrEv 2) k0 = r / 2 := by
        rw [hk0Eq, c0_at_lr_clr2 hr (by decide), hb2,
          (c0_lr_key_counts 2 (Or.inr rfl)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega
      have hs2 : r / 2 + 1 ≤ c2NlCnt (.setEv 2) k2 := by
        have hge := c2NlCnt_mono (.setEv 2) (by omega : 8 + 50 * r + 42 ≤ k2) hk2
        rw [c2_at_lr_s2 hr (by decide), hb2,
          (c2_lr_key_counts 2 (Or.inr rfl)).2.2.2.2.2.2.2] at hge; exact hge
      rw [hTotS, hTotC] at heB ⊢; omega
  · intro hk ht
    rcases fin3_cases b with rfl | rfl | rfl
    · exact absurd ht (fun h => c1NlAll_no_tag hk (by decide) h)
    · exact absurd ht (fun h => c1NlAll_no_tag hk (by decide) h)
    · exact absurd ht (fun h => c1NlAll_no_tag hk (by decide) h)
  · intro hk ht
    rcases fin3_cases b with rfl | rfl | rfl
    · exact absurd ht (fun h => c2NlAll_no_tag hk (by decide) h)
    · exact absurd ht (fun h => c2NlAll_no_tag hk (by decide) h)
    · exact absurd ht (fun h => c2NlAll_no_tag hk (by decide) h)
  · omega

/-- Exact 24-bit `eventBits` observation at every unblocked `.waitEv b` across all 3 cores. -/
public theorem nl_hWaitObs {k0 k1 k2 : Nat} (hI : NlInv k0 k1 k2)
    (cid : Fin 3) (b : Fin 3) :
    match cid.val with
    | 0 => k0 < 15497 → c0NlAt k0 = .waitEv b →
        nlTotClr b k0 k1 k2 < nlTotSet b k0 k1 k2 →
        packEvBits (decide (nlTotClr 0 k0 k1 k2 < nlTotSet 0 k0 k1 k2))
          (decide (nlTotClr 1 k0 k1 k2 < nlTotSet 1 k0 k1 k2))
          (decide (nlTotClr 2 k0 k1 k2 < nlTotSet 2 k0 k1 k2)) = nlWaitObs 0 k0
    | 1 => k1 < 22932 → c1NlAt k1 = .waitEv b →
        nlTotClr b k0 k1 k2 < nlTotSet b k0 k1 k2 →
        packEvBits (decide (nlTotClr 0 k0 k1 k2 < nlTotSet 0 k0 k1 k2))
          (decide (nlTotClr 1 k0 k1 k2 < nlTotSet 1 k0 k1 k2))
          (decide (nlTotClr 2 k0 k1 k2 < nlTotSet 2 k0 k1 k2)) = nlWaitObs 1 k1
    | _ => k2 < 12888 → c2NlAt k2 = .waitEv b →
        nlTotClr b k0 k1 k2 < nlTotSet b k0 k1 k2 →
        packEvBits (decide (nlTotClr 0 k0 k1 k2 < nlTotSet 0 k0 k1 k2))
          (decide (nlTotClr 1 k0 k1 k2 < nlTotSet 1 k0 k1 k2))
          (decide (nlTotClr 2 k0 k1 k2 < nlTotSet 2 k0 k1 k2)) = nlWaitObs 2 k2 := by
  have ⟨hk0, hk1, hk2, hF, hE, _, _, _, _, _, _⟩ := hI
  have hz := nl_zero_counts hk0 hk1 hk2
  have hTot0 : nlTotClr 0 k0 k1 k2 = 0 ∧ nlTotSet 0 k0 k1 k2 = c0NlCnt (.setEv 0) k0 := by
    constructor
    · unfold nlTotClr; rw [hz.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    · unfold nlTotSet; rw [nlSet_0, hz.2.2.2.2.2.2.2.2.2.2.1,
        hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega
  have hTot1 : nlTotClr 1 k0 k1 k2 = c0NlCnt (.clrEv 1) k0 ∧
      nlTotSet 1 k0 k1 k2 = c2NlCnt (.setEv 1) k2 := by
    constructor
    · unfold nlTotClr; rw [nlClr_0, hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega
    · unfold nlTotSet; rw [hz.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.2.2.1, nlSet_2]; omega
  have hTot2 : nlTotClr 2 k0 k1 k2 = c0NlCnt (.clrEv 2) k0 ∧
      nlTotSet 2 k0 k1 k2 = c2NlCnt (.setEv 2) k2 := by
    constructor
    · unfold nlTotClr; rw [nlClr_0, hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; omega
    · unfold nlTotSet; rw [hz.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.2.2.2.1, nlSet_2]; omega
  rcases cid with ⟨_ | _ | _ | _, hc⟩
  · intro hk ht hEn
    obtain ⟨r, hr, hk0Eq, hbEq⟩ := c0_waitEv_loc hk ht
    have hBit0 : nlTotClr 0 k0 k1 k2 < nlTotSet 0 k0 k1 k2 := by
      rw [hTot0.1, hTot0.2]
      have := c0NlCnt_ge_const (.setEv 0) (by omega : 17 ≤
        k0) hk0 (by decide : c0NlCnt (.setEv 0) 17 = 1)
      omega
    -- Bound k2 ≤ 8 + 50 * (r + 1) so the OTHER event bit is 0!
    have hk2Le : k2 ≤ 8 + 50 * (r + 1) := by
      have hp01 : c0NlCnt (.push 1) k0 = 8 + 25 * r + 17 := by
        rw [hk0Eq, c0_at_lr_p1 hr (by decide),
          (c0_lr_key_counts _ (ladderEvFin3_cases r)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have hp02 : c0NlCnt (.push 2) k0 = 8 + 9 * (r + 1) := by
        rw [hk0Eq, c0_at_lr_p2 hr (by decide),
          (c0_lr_key_counts _ (ladderEvFin3_cases r)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega
      have h2le := (nl_c0_le_15334_imp hI (by omega)).2
      have hf1 := (nl_f1_c1_le_c0 hI (by omega) (by omega)).1
      have hk1Lt : k1 < 9 + 89 * (r + 1) := by
        by_cases hrLast : r + 1 < 255
        · exact c1_lt_of_cnt_lt (.pop 1) hk1 (by omega) (by
            rw [c1_at_lr_end _ (by omega : r + 1 ≤ 255), c1_lr_total_counts.2.2.1,
              c1_lr_total_counts.2.2.2.2.2.2.1]; omega)
        · exact c1_lt_of_cnt_lt (.pop 1) hk1 (by omega) (by
            rw [show 9 + 89 * (r + 1) = 22704 by omega,
              show c1NlCnt (.pop 1) 22704 = 6383 by decide]; omega)
      have hp12 : c1NlCnt (.push 2) k1 ≤ 24 * (r + 1) := by
        have hle := c1NlCnt_mono (.push 2) (by omega : k1 ≤ 9 + 89 * (r + 1)) (by omega)
        rw [c1_at_lr_end _ (by omega : r + 1 ≤ 255), c1_lr_total_counts.2.1,
          c1_lr_total_counts.2.2.2.2.2.1] at hle; omega
      have hf2 := nl_f2_c2_le_c01 hI (by omega)
      have hk2Lt : k2 < 8 + 50 * (r + 1) + 1 := by
        by_cases hrLast : r + 1 < 255
        · exact c2_lt_of_cnt_lt (.pop 2) hk2 (by omega) (by
            rw [c2_at_lr_r2 hrLast (by decide),
              (c2_lr_key_counts _ (ladderEvFin3_cases (r + 1))).2.1]; omega)
        · exact c2_lt_of_cnt_lt (.pop 2) hk2 (by omega) (by
            rw [show 8 + 50 * (r + 1) + 1 = 12759 by omega,
              show c2NlCnt (.pop 2) 12759 = 8424 by decide]; omega)
      omega
    have hDiv : (k0 - 34) / 60 = r := by omega
    unfold nlWaitObs
    simp only [show ¬((0 : Fin 3).val = 1) by decide, ↓reduceIte, hDiv]
    subst hbEq
    by_cases hEv : r % 2 = 0
    · have hb1 : ladderEvFin3 r = 1 := by unfold ladderEvFin3; simp [hEv]
      rw [hb1] at hEn
      have hBit2F : ¬(nlTotClr 2 k0 k1 k2 < nlTotSet 2 k0 k1 k2) := by
        rw [hTot2.1, hTot2.2]
        have hs2 : c2NlCnt (.setEv 2) k2 ≤ (r + 1) / 2 := by
          have hle := c2NlCnt_mono (.setEv 2) hk2Le (by omega)
          rw [c2_at_lr_end_s2 (by omega)] at hle; exact hle
        have hc0 : c0NlCnt (.clrEv 2) k0 = r / 2 := by
          rw [hk0Eq, c0_at_lr_clr2 hr (by decide), hb1,
            show ((c0NlLadderRound 1).take 42).count (.clrEv 2) = 0 by decide]; omega
        omega
      simp only [hEv, hBit0, hEn, hBit2F, decide_true, decide_false, ↓reduceIte]; rfl
    · have hb2 : ladderEvFin3 r = 2 := by unfold ladderEvFin3; simp [hEv]
      rw [hb2] at hEn
      have hBit1F : ¬(nlTotClr 1 k0 k1 k2 < nlTotSet 1 k0 k1 k2) := by
        rw [hTot1.1, hTot1.2]
        have hs1 : c2NlCnt (.setEv 1) k2 ≤ (r + 2) / 2 := by
          have hle := c2NlCnt_mono (.setEv 1) hk2Le (by omega)
          rw [c2_at_lr_end_s1 (by omega)] at hle; exact hle
        have hc0 : c0NlCnt (.clrEv 1) k0 = (r + 1) / 2 := by
          rw [hk0Eq, c0_at_lr_clr1 hr (by decide), hb2,
            show ((c0NlLadderRound 2).take 42).count (.clrEv 1) = 0 by decide]; omega
        omega
      simp only [hEv, hBit0, hEn, hBit1F, decide_true, decide_false, ↓reduceIte]; rfl
  · intro hk ht hEn
    have hk1Eq : k1 = 0 ∧ b = 0 := by
      have hStep : (c1NlAll.take (k1 + 1)).count (.waitEv b) =
        (c1NlAll.take k1).count (.waitEv b) + 1 := by
        have hlt : k1 < c1NlAll.length := by rw [c1NlAll_len]; exact hk
        rw [List.take_succ_eq_append_getElem hlt, List.count_append, List.count_singleton,
          c1NlAll_getElem k1 hlt, ht, beq_self_eq_true]
        simp
      rw [c1NlAll_take_count _ (k1 + 1) (by omega), c1NlAll_take_count _ k1 hk1] at hStep
      rcases fin3_cases b with rfl | rfl | rfl
      · by_cases hz1 : k1 = 0
        · exact ⟨hz1, rfl⟩
        · have hGe := c1NlCnt_ge_const (.waitEv 0) (by omega : 1 ≤
            k1) hk1 (by decide : c1NlCnt (.waitEv 0) 1 = 1)
          have hLe := c1NlCnt_le_const (.waitEv 0) (by omega : k1 + 1 ≤
            22932) (by decide) (by decide : c1NlCnt (.waitEv 0) 22932 = 1)
          omega
      · exact absurd ht (fun h => c1NlAll_no_tag hk (by decide) h)
      · exact absurd ht (fun h => c1NlAll_no_tag hk (by decide) h)
    rcases hk1Eq with ⟨rfl, rfl⟩
    -- With k1 = 0, C2 cannot get past k2 = 8 so bits 1 and 2 are both 0!
    have hk2Le8 : k2 ≤ 8 := by
      have h2le : k2 ≤ 12774 := (nl_c1_le_22736_imp_c2_le_12774 hI (by decide)).1
      have hp10 : c1NlCnt (.push 0) 0 = 0 := by decide
      have hp20 : c2NlCnt (.push 0) k2 = 0 :=
        Nat.eq_zero_of_le_zero (c2NlCnt_le_const _ h2le (by decide) (by decide))
      have hf0 := (hF 0).1
      rw [(nl_totF0_eq hI).1, (nl_totF0_eq hI).2, hp10, hp20] at hf0
      have hk0Lt : k0 < 36 := c0_lt_of_cnt_lt (.pop 0) hk0 (by decide) (by
        rw [show c0NlCnt (.pop 0) 36 = 9 by decide]; omega)
      have hp02 : c0NlCnt (.push 2) k0 ≤ 8 :=
        c0NlCnt_le_const _ (by omega : k0 ≤ 35) (by decide) (by decide)
      have hp12 : c1NlCnt (.push 2) 0 = 0 := by decide
      have hf2 := nl_f2_c2_le_c01 hI (by omega)
      have hk2Lt : k2 < 9 := c2_lt_of_cnt_lt (.pop 2) hk2 (by decide) (by
        rw [show c2NlCnt (.pop 2) 9 = 9 by decide]; omega)
      omega
    have hs1 : c2NlCnt (.setEv 1) k2 = 0 :=
      Nat.eq_zero_of_le_zero (c2NlCnt_le_const _ hk2Le8 (by decide) (by decide))
    have hs2 : c2NlCnt (.setEv 2) k2 = 0 :=
      Nat.eq_zero_of_le_zero (c2NlCnt_le_const _ hk2Le8 (by decide) (by decide))
    rw [hTot1.2, hTot2.2, hs1, hs2]
    unfold nlWaitObs
    simp only [hEn, decide_true, Nat.not_lt_zero, decide_false, ↓reduceIte]; rfl
  · intro hk ht
    rcases fin3_cases b with rfl | rfl | rfl
    · exact absurd ht (fun h => c2NlAll_no_tag hk (by decide) h)
    · exact absurd ht (fun h => c2NlAll_no_tag hk (by decide) h)
    · exact absurd ht (fun h => c2NlAll_no_tag hk (by decide) h)
  · omega

/-- Before `k0 = 15494` (`idxClk1`), the final FIFO3 cycle word has not been pushed. -/
public theorem nl_hBeforeClk1 {k0 k1 k2 : Nat} (hI : NlInv k0 k1 k2) (hClk : k0 ≤ 15494) :
    nlTotPush 3 k0 k1 k2 ≤ 6128 := by
  rw [(nl_totF3_eq hI).2]
  have h0 : c0NlCnt (.push 3) k0 ≤ 2040 := c0NlCnt_le_const _ hClk (by decide) (by decide)
  have h2 : c2NlCnt (.push 3) k2 ≤ 4088 := c2NlCnt_le_const _ hI.2.2.1 (by decide) (by decide)
  omega

/-- Once C0 completes (`k0 = 15497`), FIFO2 holds `[8519..8527)` and FIFO3 holds `[6128..6129)`. -/
public theorem nl_hDoneFifos {k0 k1 k2 : Nat} (hI : NlInv k0 k1 k2) (hDone : k0 = 15497) :
    (nlTotPop 2 k0 k1 k2 = 8519 ∧ nlTotPush 2 k0 k1 k2 = 8527) ∧
    (nlTotPop 3 k0 k1 k2 = 6128 ∧ nlTotPush 3 k0 k1 k2 = 6129) := by
  have ⟨hk0, hk1, hk2, hF, _, _, _, _, _, h15476, _⟩ := hI
  have hk1Eq : k1 = 22932 := by have := h15476 (by omega); omega
  have hk2Eq : k2 = 12888 := by
    have hr00 : c0NlCnt (.pop 0) k0 = 4191 := by rw [hDone]; decide
    have hp10 : c1NlCnt (.push 0) k1 = 4166 := by rw [hk1Eq]; decide
    have hf0 := (hF 0).1
    rw [(nl_totF0_eq hI).1, (nl_totF0_eq hI).2, hr00, hp10] at hf0
    have hgt : 12887 < k2 := c2_gt_of_cnt_gt (.push 0) (m := 12887) hk2 (by decide) (by
      rw [show c2NlCnt (.push 0) 12887 = 16 by decide]; omega)
    omega
  rw [(nl_totF2_eq hI).1, (nl_totF2_eq hI).2, (nl_totF3_eq hI).1, (nl_totF3_eq hI).2,
    hDone, hk1Eq, hk2Eq]
  decide

/-! ## 3b. Step-Preservation of `NlInv` under Arbitrary Interleaving -/

private theorem nl_count_step_c0 (x : CommTag) {k0 : Nat} (hk : k0 < 15497) :
    c0NlCnt x (k0 + 1) = c0NlCnt x k0 + if c0NlAt k0 == x then 1 else 0 := by
  have hlt : k0 < c0NlAll.length := by rw [c0NlAll_len]; exact hk
  rw [← c0NlAll_take_count x (k0 + 1) (by omega), ← c0NlAll_take_count x k0 (by omega),
    List.take_succ_eq_append_getElem hlt, List.count_append, List.count_singleton,
    c0NlAll_getElem k0 hlt]

private theorem nl_count_step_c1 (x : CommTag) {k1 : Nat} (hk : k1 < 22932) :
    c1NlCnt x (k1 + 1) = c1NlCnt x k1 + if c1NlAt k1 == x then 1 else 0 := by
  have hlt : k1 < c1NlAll.length := by rw [c1NlAll_len]; exact hk
  rw [← c1NlAll_take_count x (k1 + 1) (by omega), ← c1NlAll_take_count x k1 (by omega),
    List.take_succ_eq_append_getElem hlt, List.count_append, List.count_singleton,
    c1NlAll_getElem k1 hlt]

private theorem nl_count_step_c2 (x : CommTag) {k2 : Nat} (hk : k2 < 12888) :
    c2NlCnt x (k2 + 1) = c2NlCnt x k2 + if c2NlAt k2 == x then 1 else 0 := by
  have hlt : k2 < c2NlAll.length := by rw [c2NlAll_len]; exact hk
  rw [← c2NlAll_take_count x (k2 + 1) (by omega), ← c2NlAll_take_count x k2 (by omega),
    List.take_succ_eq_append_getElem hlt, List.count_append, List.count_singleton,
    c2NlAll_getElem k2 hlt]

/-- Non-local enabledness predicate matching `kahnTagEnabled`. -/
@[expose] public def nlTagEnabled (k0 k1 k2 : Nat) : CommTag → Prop
  | .push f => nlTotPush f k0 k1 k2 < nlTotPop f k0 k1 k2 + bioFifoDepth
  | .pop f => nlTotPop f k0 k1 k2 < nlTotPush f k0 k1 k2
  | .waitEv b => nlTotClr b k0 k1 k2 < nlTotSet b k0 k1 k2
  | _ => True

private theorem nl_fifo_step_pres {f : FifoId} {tag : CommTag} {pPush pPop nPush nPop : Nat}
    (hInv : pPop ≤ pPush ∧ pPush ≤ pPop + bioFifoDepth)
    (hPush : nPush = pPush + if tag == .push f then 1 else 0)
    (hPop : nPop = pPop + if tag == .pop f then 1 else 0)
    (hEnPush : tag = .push f → pPush < pPop + bioFifoDepth)
    (hEnPop : tag = .pop f → pPop < pPush) :
    nPop ≤ nPush ∧ nPush ≤ nPop + bioFifoDepth := by
  cases tag with
  | push f' =>
    by_cases h : f' = f
    · subst h
      have := hEnPush rfl
      simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte] at hPush hPop
      omega
    · simp only [beq_iff_eq, CommTag.push.injEq, h, reduceCtorEq, ↓reduceIte] at hPush hPop
      omega
  | pop f' =>
    by_cases h : f' = f
    · subst h
      have := hEnPop rfl
      simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte] at hPush hPop
      omega
    · simp only [beq_iff_eq, CommTag.pop.injEq, h, reduceCtorEq, ↓reduceIte] at hPush hPop
      omega
  | «local» | setEv _ | clrEv _ | waitEv _ | readClk | halt =>
    simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte] at hPush hPop
    omega

private theorem nl_ev_step_pres {b : Fin 3} {tag : CommTag} {pSet pClr nSet nClr : Nat}
    (hInv : pClr ≤ pSet ∧ pSet ≤ pClr + 1)
    (hSet : nSet = pSet + if tag == .setEv b then 1 else 0)
    (hClr : nClr = pClr + if tag == .clrEv b then 1 else 0)
    (hEnSet : tag = .setEv b → pSet = pClr)
    (hEnClr : tag = .clrEv b → pSet = pClr + 1) :
    nClr ≤ nSet ∧ nSet ≤ nClr + 1 := by
  cases tag with
  | setEv b' =>
    by_cases h : b' = b
    · subst h
      have := hEnSet rfl
      simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte] at hSet hClr
      omega
    · simp only [beq_iff_eq, CommTag.setEv.injEq, h, reduceCtorEq, ↓reduceIte] at hSet hClr
      omega
  | clrEv b' =>
    by_cases h : b' = b
    · subst h
      have := hEnClr rfl
      simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte] at hSet hClr
      omega
    · simp only [beq_iff_eq, CommTag.clrEv.injEq, h, reduceCtorEq, ↓reduceIte] at hSet hClr
      omega
  | «local» | push _ | pop _ | waitEv _ | readClk | halt =>
    simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte] at hSet hClr
    omega

public theorem nl_hStep0 {k0 k1 k2 : Nat} (hI : NlInv k0 k1 k2) (hk : k0 < 15497)
    (hEn : nlTagEnabled k0 k1 k2 (c0NlAt k0)) : NlInv (k0 + 1) k1 k2 := by
  have ⟨hk0, hk1, hk2, hF, hE, h17, hEvM, h12784, h22738, h15476, hFin⟩ := hI
  refine ⟨by omega, hk1, hk2, ?_, ?_, fun h => by have := h17 h; omega, ?_,
    fun h => by have := h12784 h; omega, h22738, ?_, fun h => by have := hFin h; omega⟩
  · intro f
    refine nl_fifo_step_pres (tag := c0NlAt k0) (hF f) ?_ ?_ (fun h => by rw [h] at hEn; exact hEn)
      (fun h => by rw [h] at hEn; exact hEn)
    · simp only [nlTotPush, nlPush_0, nl_count_step_c0 (.push f) hk]; omega
    · simp only [nlTotPop, nlPop_0, nl_count_step_c0 (.pop f) hk]; omega
  · intro b
    refine nl_ev_step_pres (tag := c0NlAt k0) (hE b) ?_ ?_
      (nl_hSetEv0 hI 0 b hk) (nl_hClrEv1 hI 0 b hk)
    · simp only [nlTotSet, nlSet_0, nl_count_step_c0 (.setEv b) hk]; omega
    · simp only [nlTotClr, nlClr_0, nl_count_step_c0 (.clrEv b) hk]; omega
  · intro r hr hGt
    by_cases hOld : 34 + 60 * r + 42 < k0
    · exact hEvM r hr hOld
    · have hk0Eq : k0 = 34 + 60 * r + 42 := by omega
      have hAt : c0NlAt k0 = .waitEv (ladderEvFin3 r) := by
        unfold c0NlAt
        simp only [show ¬(k0 < 17) by omega, show ¬(k0 < 34) by omega,
          show k0 < 15334 by omega, ↓reduceDIte,
          show (k0 - 34) / 60 = r by omega, show (k0 - 34) % 60 = 42 by omega]
        have hWait : ∀ b : Fin 3, (b = 1 ∨ b = 2) →
            (c0NlLadderRound b)[42]'(by rw [c0NlLadderRound_len]; omega) = .waitEv b :=
          fun b hb => by rcases hb with rfl | rfl <;> rfl
        exact hWait _ (ladderEvFin3_cases r)
      rw [hAt] at hEn
      have hz := nl_zero_counts hk0 hk1 hk2
      rcases ladderEvFin3_cases r with hb1 | hb2
      · rw [hb1] at hEn; simp only [nlTagEnabled, nlTotClr, nlTotSet] at hEn
        rw [nlClr_0, hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hz.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.2.2.1, nlSet_2] at hEn
        have hc0 : c0NlCnt (.clrEv 1) k0 = (r + 1) / 2 := by
          rw [hk0Eq, c0_at_lr_clr1 hr (by decide), hb1,
            (c0_lr_key_counts 1 (Or.inl rfl)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega
        exact c2_gt_of_cnt_gt (.setEv 1) hk2 (by omega) (by
          rw [c2_at_lr_s1 hr (by decide), hb1,
            (c2_lr_key_counts 1 (Or.inl rfl)).2.2.2.2.2.1]; omega)
      · rw [hb2] at hEn; simp only [nlTagEnabled, nlTotClr, nlTotSet] at hEn
        rw [nlClr_0, hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
          hz.2.2.2.2.1, hz.2.2.2.2.2.2.2.2.2.2.2.2.1, nlSet_2] at hEn
        have hc0 : c0NlCnt (.clrEv 2) k0 = r / 2 := by
          rw [hk0Eq, c0_at_lr_clr2 hr (by decide), hb2,
            (c0_lr_key_counts 2 (Or.inr rfl)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega
        exact c2_gt_of_cnt_gt (.setEv 2) hk2 (by omega) (by
          rw [c2_at_lr_s2 hr (by decide), hb2,
            (c2_lr_key_counts 2 (Or.inr rfl)).2.2.2.2.2.1]; omega)
  · intro hGe
    by_cases hOld : 15476 ≤ k0
    · exact h15476 hOld
    · have hk0Eq : k0 = 15475 := by omega
      have hAt : c0NlAt 15475 = .pop 0 := by decide
      rw [hk0Eq, hAt] at hEn
      have h2le : k2 ≤ 12862 := nl_c0_le_15476_imp_c2_le_12862 hI (by omega)
      have hp20 : c2NlCnt (.push 0) k2 ≤ 8 := c2NlCnt_le_const _ h2le (by decide) (by decide)
      simp only [nlTagEnabled] at hEn
      rw [← hk0Eq, (nl_totF0_eq hI).1, (nl_totF0_eq hI).2, hk0Eq,
        show c0NlCnt (.pop 0) 15475 = 4181 by decide] at hEn
      have hGt : 22931 < k1 := c1_gt_of_cnt_gt (.push 0) (m := 22931) hk1 (by decide) (by
        rw [show c1NlCnt (.push 0) 22931 = 4165 by decide]; omega)
      omega

public theorem nl_hStep1 {k0 k1 k2 : Nat} (hI : NlInv k0 k1 k2) (hk : k1 < 22932)
    (hEn : nlTagEnabled k0 k1 k2 (c1NlAt k1)) : NlInv k0 (k1 + 1) k2 := by
  have ⟨hk0, hk1, hk2, hF, hE, h17, hEvM, h12784, h22738, h15476, hFin⟩ := hI
  refine ⟨hk0, by omega, hk2, ?_, ?_, ?_, hEvM, h12784, ?_,
    fun h => by have := h15476 h; omega, hFin⟩
  · intro f
    refine nl_fifo_step_pres (tag := c1NlAt k1) (hF f) ?_ ?_ (fun h => by rw [h] at hEn; exact hEn)
      (fun h => by rw [h] at hEn; exact hEn)
    · simp only [nlTotPush, nlPush_1, nl_count_step_c1 (.push f) hk]; omega
    · simp only [nlTotPop, nlPop_1, nl_count_step_c1 (.pop f) hk]; omega
  · intro b
    have hb := hE b
    have hz1 := nl_zero_counts hk0 (by omega : k1 + 1 ≤ 22932) hk2
    have hz0 := nl_zero_counts hk0 hk1 hk2
    unfold nlTotSet nlTotClr at hb ⊢
    rcases fin3_cases b with rfl | rfl | rfl
    · rw [hz1.2.2.2.2.2.2.2.2.2.2.1, hz1.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      rw [hz0.2.2.2.2.2.2.2.2.2.2.1, hz0.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hb
      exact hb
    · rw [hz1.2.2.2.2.2.2.2.2.2.2.2.1, hz1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      rw [hz0.2.2.2.2.2.2.2.2.2.2.2.1, hz0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hb
      exact hb
    · rw [hz1.2.2.2.2.2.2.2.2.2.2.2.2.1, hz1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      rw [hz0.2.2.2.2.2.2.2.2.2.2.2.2.1, hz0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hb
      exact hb
  · intro _
    by_cases hz : k1 = 0
    · subst hz
      have hAt : c1NlAt 0 = .waitEv 0 := by decide
      rw [hAt] at hEn
      have hz0 := nl_zero_counts hk0 hk1 hk2
      simp only [nlTagEnabled, nlTotClr, nlTotSet] at hEn
      rw [hz0.2.2.2.2.2.1, hz0.2.2.2.2.2.2.2.2.2.2.1, hz0.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hz0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hz0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        nlSet_0] at hEn
      have hGt : 16 < k0 := c0_gt_of_cnt_gt (.setEv 0) (m := 16) hk0 (by decide) (by
        rw [show c0NlCnt (.setEv 0) 16 = 0 by decide]; omega)
      omega
    · exact h17 (by omega)
  · intro hGe
    by_cases hOld : 22738 ≤ k1
    · exact h22738 hOld
    · have hk1Eq : k1 = 22737 := by omega
      by_cases hDone2 : 12784 ≤ k2
      · exact hDone2
      · have hAt : c1NlAt 22737 = .pop 1 := by decide
        rw [hk1Eq, hAt] at hEn
        have hp10 : c1NlCnt (.push 0) 22737 = 4088 := by decide
        have hp20 : c2NlCnt (.push 0) k2 ≤ 8 :=
          c2NlCnt_le_const _ (by omega : k2 ≤ 12783) (by decide) (by decide)
        have hf0 := (hF 0).1
        rw [(nl_totF0_eq hI).1, (nl_totF0_eq hI).2, hk1Eq, hp10] at hf0
        have hk0Lt : k0 < 15364 := c0_lt_of_cnt_lt (.pop 0) hk0 (by decide) (by
          rw [show c0NlCnt (.pop 0) 15364 = 4108 by decide]; omega)
        have hp01 : c0NlCnt (.push 1) k0 ≤ 6392 :=
          c0NlCnt_le_const _ (by omega : k0 ≤ 15363) (by decide) (by decide)
        have hp21 : c2NlCnt (.push 1) k2 = 0 :=
          Nat.eq_zero_of_le_zero (c2NlCnt_le_const _ (by omega : k2 ≤
            12783) (by decide) (by decide))
        have h0Ge17 := h17 (by omega)
        have hr01 : c0NlCnt (.pop 1) k0 = 8 :=
          Nat.le_antisymm (c0NlCnt_le_const _ hk0 (by decide) (by decide))
            (c0NlCnt_ge_const _ h0Ge17 hk0 (by decide))
        simp only [nlTagEnabled] at hEn
        rw [← hk1Eq, (nl_totF1_eq hI).1, (nl_totF1_eq hI).2, hk1Eq, hr01, hp21,
          show c1NlCnt (.pop 1) 22737 = 6392 by decide] at hEn
        omega

public theorem nl_hStep2 {k0 k1 k2 : Nat} (hI : NlInv k0 k1 k2) (hk : k2 < 12888)
    (hEn : nlTagEnabled k0 k1 k2 (c2NlAt k2)) : NlInv k0 k1 (k2 + 1) := by
  have ⟨hk0, hk1, hk2, hF, hE, h17, hEvM, h12784, h22738, h15476, hFin⟩ := hI
  refine ⟨hk0, hk1, by omega, ?_, ?_, h17, fun r hr h => by have := hEvM r hr h; omega,
    ?_, fun h => by have := h22738 h; omega, h15476, ?_⟩
  · intro f
    refine nl_fifo_step_pres (tag := c2NlAt k2) (hF f) ?_ ?_ (fun h => by rw [h] at hEn; exact hEn)
      (fun h => by rw [h] at hEn; exact hEn)
    · simp only [nlTotPush, nlPush_2, nl_count_step_c2 (.push f) hk]; omega
    · simp only [nlTotPop, nlPop_2, nl_count_step_c2 (.pop f) hk]; omega
  · intro b
    refine nl_ev_step_pres (tag := c2NlAt k2) (hE b) ?_ ?_ (nl_hSetEv0 hI 2 b hk) fun h =>
      absurd h (by
        rcases fin3_cases b with rfl | rfl | rfl <;> exact c2NlAll_no_tag hk (by decide))
    · simp only [nlTotSet, nlSet_2, nl_count_step_c2 (.setEv b) hk]; omega
    · simp only [nlTotClr, nlClr_2, nl_count_step_c2 (.clrEv b) hk]; omega
  · intro hGe
    by_cases hOld : 12784 ≤ k2
    · exact h12784 hOld
    · have hk2Eq : k2 = 12783 := by omega
      by_cases h0Ok : 15351 ≤ k0
      · exact h0Ok
      · have hp02 : c0NlCnt (.push 2) k0 ≤ 2304 :=
          c0NlCnt_le_const _ (by omega : k0 ≤ 15350) (by decide) (by decide)
        have hp01 : c0NlCnt (.push 1) k0 ≤ 6391 :=
          c0NlCnt_le_const _ (by omega : k0 ≤ 15350) (by decide) (by decide)
        have hp12 : c1NlCnt (.push 2) k1 ≤ 6120 := by
          by_cases h17b : 17 ≤ k0
          · have hf1 := (nl_f1_c1_le_c0 hI h17b (by omega)).1
            have hk1Lt : k1 < 22721 := c1_lt_of_cnt_lt (.pop 1) hk1 (by decide) (by
              rw [show c1NlCnt (.pop 1) 22721 = 6392 by decide]; omega)
            exact c1NlCnt_le_const _ (by omega : k1 ≤ 22720) (by decide) (by decide)
          · have := (nl_stageA_k12_zero hI (by omega)).1
            rw [this, show c1NlCnt (.push 2) 0 = 0 by decide]; omega
        have hf2 := nl_f2_c2_le_c01 hI (by omega)
        rw [hk2Eq, show c2NlCnt (.pop 2) 12783 = 8432 by decide] at hf2
        omega
  · intro hGe
    by_cases hOld : 12879 ≤ k2
    · exact hFin hOld
    · have hk2Eq : k2 = 12878 := by omega
      have hAt : c2NlAt 12878 = .pop 2 := by decide
      rw [hk2Eq, hAt] at hEn
      have hp12 : c1NlCnt (.push 2) k1 ≤ 6206 := c1NlCnt_le_const _ hk1 (by decide) (by decide)
      have hp22 : c2NlCnt (.push 2) 12878 = 0 := by decide
      simp only [nlTagEnabled] at hEn
      rw [← hk2Eq, (nl_totF2_eq hI).1, (nl_totF2_eq hI).2, hk2Eq, hp22,
        show c2NlCnt (.pop 2) 12878 = 8518 by decide] at hEn
      have hGt : 15492 < k0 := c0_gt_of_cnt_gt (.push 2) (m := 15492) hk0 (by decide) (by
        rw [show c0NlCnt (.push 2) 15492 = 2312 by decide]; omega)
      omega

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio
