/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.EpochKahn4

/-!
# Wave-Schedule & Counting Soundness Lemmas (`Ecdh4Bio.EpochKahn4Wave`)

Zero-Kraken-TCB auxiliary lemmas for `EpochKahn4`:
- `Vec4` order, `countPushes`/`countPops`/`blockPushes`/`blockPops` monotonicity & step rules,
- `findPush`/`findPop`/`findEvSet`/`countEvSet`/`clearedMask`/`setMask` extraction,
- `checkWaveAux_inv`: push/pop token range & uniqueness, plus the minimum-unfired-op theorem
  for universal deadlock-freedom.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

/-! ## 1. `Vec4` Order, Counting & Mask Helpers -/

theorem vec4Eq_iff (a b : Vec4 Nat) : vec4Eq a b = true ↔ a = b := by
  cases a; cases b
  simp [vec4Eq, Bool.and_eq_true, and_assoc]

theorem vec4Le_iff (a b : Vec4 Nat) :
    vec4Le a b = true ↔ ∀ c : CoreId, a.get c ≤ b.get c := by
  cases a
  cases b
  constructor
  · intro h c
    unfold vec4Le at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases fin4_cases c with rfl | rfl | rfl | rfl
    · exact h.1.1.1
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  · intro h
    unfold vec4Le
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩

theorem vec4Le_trans {a b c : Vec4 Nat} (h1 : vec4Le a b = true) (h2 : vec4Le b c = true) :
    vec4Le a c = true :=
  (vec4Le_iff a c).mpr fun i => Nat.le_trans ((vec4Le_iff a b).mp h1 i) ((vec4Le_iff b c).mp h2 i)

theorem vec4Max_get (a b : Vec4 Nat) (c : CoreId) :
    (vec4Max a b).get c = max (a.get c) (b.get c) := by
  cases a
  cases b
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> rfl

theorem vec4_set_get_same {α : Type _} (v : Vec4 α) (c : CoreId) (x : α) :
    (v.set c x).get c = x := by
  cases v
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> rfl

theorem vec4_ext {α : Type _} {a b : Vec4 α} (h : ∀ c : CoreId, a.get c = b.get c) : a = b := by
  cases a
  cases b
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [Vec4.get] at h0 h1 h2 h3
  subst h0 h1 h2 h3
  rfl

theorem endProg_get (B : EpochBlock4) (c : CoreId) : B.endProg.get c = (B.ops c).length := by
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> rfl

theorem countPushes_append (fid : FifoId) (xs ys : List BlockOp) :
    countPushes fid (xs ++ ys) = countPushes fid xs + countPushes fid ys := by
  induction xs with
  | nil => simp [countPushes]
  | cons x rest ih => cases x <;> simp [countPushes, ih, Nat.add_assoc]

theorem countPops_append (fid : FifoId) (xs ys : List BlockOp) :
    countPops fid (xs ++ ys) = countPops fid xs + countPops fid ys := by
  induction xs with
  | nil => simp [countPops]
  | cons x rest ih => cases x <;> simp [countPops, ih, Nat.add_assoc]

private theorem list_take_succ_of_getElem? {α : Type _} :
    ∀ (xs : List α) (k : Nat) (x : α), xs[k]? = some x → xs.take (k + 1) = xs.take k ++ [x]
  | [], _, _, h => by cases h
  | a :: rest, 0, x, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rfl
  | a :: rest, k + 1, x, h => by
    have ih := list_take_succ_of_getElem? rest k x (by simpa using h)
    simp [ih]

def opPushDelta (fid : FifoId) : BlockOp → Nat
  | .push f _ _ => if f == fid then 1 else 0
  | _ => 0

def opPopDelta (fid : FifoId) : BlockOp → Nat
  | .pop f _ => if f == fid then 1 else 0
  | _ => 0

theorem countPushes_take_succ (fid : FifoId) (ops : List BlockOp) {k : Nat} {op : BlockOp}
    (hk : ops[k]? = some op) :
    countPushes fid (ops.take (k + 1)) = countPushes fid (ops.take k) + opPushDelta fid op := by
  rw [list_take_succ_of_getElem? ops k op hk, countPushes_append]
  cases op <;> simp [countPushes, opPushDelta]

theorem countPops_take_succ (fid : FifoId) (ops : List BlockOp) {k : Nat} {op : BlockOp}
    (hk : ops[k]? = some op) :
    countPops fid (ops.take (k + 1)) = countPops fid (ops.take k) + opPopDelta fid op := by
  rw [list_take_succ_of_getElem? ops k op hk, countPops_append]
  cases op <;> simp [countPops, opPopDelta]

theorem countPushes_take_mono (fid : FifoId) (ops : List BlockOp) {a b : Nat} (h : a ≤ b) :
    countPushes fid (ops.take a) ≤ countPushes fid (ops.take b) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact Nat.le_refl _
  | succ k ih =>
    by_cases hle : a ≤ k
    · have h1 := ih hle
      cases hk : ops[k]? with
      | none =>
        have hlen : ops.length ≤ k := (List.getElem?_eq_none_iff).mp hk
        rw [List.take_of_length_le (Nat.le_trans hlen (Nat.le_succ k))]
        rw [List.take_of_length_le hlen] at h1
        exact h1
      | some op =>
        rw [countPushes_take_succ fid ops hk]
        exact Nat.le_trans h1 (Nat.le_add_right _ _)
    · have ha : a = k + 1 := by omega
      subst ha
      exact Nat.le_refl _

theorem countPops_take_mono (fid : FifoId) (ops : List BlockOp) {a b : Nat} (h : a ≤ b) :
    countPops fid (ops.take a) ≤ countPops fid (ops.take b) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact Nat.le_refl _
  | succ k ih =>
    by_cases hle : a ≤ k
    · have h1 := ih hle
      cases hk : ops[k]? with
      | none =>
        have hlen : ops.length ≤ k := (List.getElem?_eq_none_iff).mp hk
        rw [List.take_of_length_le (Nat.le_trans hlen (Nat.le_succ k))]
        rw [List.take_of_length_le hlen] at h1
        exact h1
      | some op =>
        rw [countPops_take_succ fid ops hk]
        exact Nat.le_trans h1 (Nat.le_add_right _ _)
    · have ha : a = k + 1 := by omega
      subst ha
      exact Nat.le_refl _

theorem blockPushes_mono (B : EpochBlock4) (fid : FifoId) {q₁ q₂ : Vec4 Nat}
    (hle : vec4Le q₁ q₂ = true) :
    blockPushes B fid q₁ ≤ blockPushes B fid q₂ := by
  have h := (vec4Le_iff q₁ q₂).mp hle
  rcases q₁ with ⟨a0, a1, a2, a3⟩
  rcases q₂ with ⟨b0, b1, b2, b3⟩
  have h0 : countPushes fid ((B.ops 0).take a0) ≤ countPushes fid ((B.ops 0).take b0) :=
    countPushes_take_mono fid (B.ops 0) (h 0)
  have h1 : countPushes fid ((B.ops 1).take a1) ≤ countPushes fid ((B.ops 1).take b1) :=
    countPushes_take_mono fid (B.ops 1) (h 1)
  have h2 : countPushes fid ((B.ops 2).take a2) ≤ countPushes fid ((B.ops 2).take b2) :=
    countPushes_take_mono fid (B.ops 2) (h 2)
  have h3 : countPushes fid ((B.ops 3).take a3) ≤ countPushes fid ((B.ops 3).take b3) :=
    countPushes_take_mono fid (B.ops 3) (h 3)
  unfold blockPushes
  dsimp only
  omega

theorem blockPops_mono (B : EpochBlock4) (fid : FifoId) {q₁ q₂ : Vec4 Nat}
    (hle : vec4Le q₁ q₂ = true) :
    blockPops B fid q₁ ≤ blockPops B fid q₂ := by
  have h := (vec4Le_iff q₁ q₂).mp hle
  rcases q₁ with ⟨a0, a1, a2, a3⟩
  rcases q₂ with ⟨b0, b1, b2, b3⟩
  have h0 : countPops fid ((B.ops 0).take a0) ≤ countPops fid ((B.ops 0).take b0) :=
    countPops_take_mono fid (B.ops 0) (h 0)
  have h1 : countPops fid ((B.ops 1).take a1) ≤ countPops fid ((B.ops 1).take b1) :=
    countPops_take_mono fid (B.ops 1) (h 1)
  have h2 : countPops fid ((B.ops 2).take a2) ≤ countPops fid ((B.ops 2).take b2) :=
    countPops_take_mono fid (B.ops 2) (h 2)
  have h3 : countPops fid ((B.ops 3).take a3) ≤ countPops fid ((B.ops 3).take b3) :=
    countPops_take_mono fid (B.ops 3) (h 3)
  unfold blockPops
  dsimp only
  omega

theorem blockPushes_set_succ (B : EpochBlock4) (fid : FifoId) (q : Vec4 Nat) (cid : CoreId)
    {op : BlockOp} (hk : (B.ops cid)[q.get cid]? = some op) :
    blockPushes B fid (q.set cid (q.get cid + 1)) = blockPushes B fid q + opPushDelta fid op := by
  rcases q with ⟨e0, e1, e2, e3⟩
  rcases fin4_cases cid with rfl | rfl | rfl | rfl
  · have h := countPushes_take_succ fid (B.ops 0) (k := e0) hk
    change B.initTok fid + countPushes fid ((B.ops 0).take (e0 + 1)) +
        countPushes fid ((B.ops 1).take e1) + countPushes fid ((B.ops 2).take e2) +
        countPushes fid ((B.ops 3).take e3) = _
    unfold blockPushes
    dsimp only
    rw [h]
    omega
  · have h := countPushes_take_succ fid (B.ops 1) (k := e1) hk
    change B.initTok fid + countPushes fid ((B.ops 0).take e0) +
        countPushes fid ((B.ops 1).take (e1 + 1)) + countPushes fid ((B.ops 2).take e2) +
        countPushes fid ((B.ops 3).take e3) = _
    unfold blockPushes
    dsimp only
    rw [h]
    omega
  · have h := countPushes_take_succ fid (B.ops 2) (k := e2) hk
    change B.initTok fid + countPushes fid ((B.ops 0).take e0) +
        countPushes fid ((B.ops 1).take e1) + countPushes fid ((B.ops 2).take (e2 + 1)) +
        countPushes fid ((B.ops 3).take e3) = _
    unfold blockPushes
    dsimp only
    rw [h]
    omega
  · have h := countPushes_take_succ fid (B.ops 3) (k := e3) hk
    change B.initTok fid + countPushes fid ((B.ops 0).take e0) +
        countPushes fid ((B.ops 1).take e1) + countPushes fid ((B.ops 2).take e2) +
        countPushes fid ((B.ops 3).take (e3 + 1)) = _
    unfold blockPushes
    dsimp only
    rw [h]
    omega

theorem blockPops_set_succ (B : EpochBlock4) (fid : FifoId) (q : Vec4 Nat) (cid : CoreId)
    {op : BlockOp} (hk : (B.ops cid)[q.get cid]? = some op) :
    blockPops B fid (q.set cid (q.get cid + 1)) = blockPops B fid q + opPopDelta fid op := by
  rcases q with ⟨e0, e1, e2, e3⟩
  rcases fin4_cases cid with rfl | rfl | rfl | rfl
  · have h := countPops_take_succ fid (B.ops 0) (k := e0) hk
    change countPops fid ((B.ops 0).take (e0 + 1)) +
        countPops fid ((B.ops 1).take e1) + countPops fid ((B.ops 2).take e2) +
        countPops fid ((B.ops 3).take e3) = _
    unfold blockPops
    dsimp only
    rw [h]
    omega
  · have h := countPops_take_succ fid (B.ops 1) (k := e1) hk
    change countPops fid ((B.ops 0).take e0) +
        countPops fid ((B.ops 1).take (e1 + 1)) + countPops fid ((B.ops 2).take e2) +
        countPops fid ((B.ops 3).take e3) = _
    unfold blockPops
    dsimp only
    rw [h]
    omega
  · have h := countPops_take_succ fid (B.ops 2) (k := e2) hk
    change countPops fid ((B.ops 0).take e0) +
        countPops fid ((B.ops 1).take e1) + countPops fid ((B.ops 2).take (e2 + 1)) +
        countPops fid ((B.ops 3).take e3) = _
    unfold blockPops
    dsimp only
    rw [h]
    omega
  · have h := countPops_take_succ fid (B.ops 3) (k := e3) hk
    change countPops fid ((B.ops 0).take e0) +
        countPops fid ((B.ops 1).take e1) + countPops fid ((B.ops 2).take e2) +
        countPops fid ((B.ops 3).take (e3 + 1)) = _
    unfold blockPops
    dsimp only
    rw [h]
    omega

private theorem findPushInList_sound (fid : FifoId) (tok : Nat) :
    ∀ (ops : List BlockOp) (base k : Nat),
      findPushInList fid tok base ops = some k →
      base ≤ k ∧ ∃ isAny, ops[k - base]? = some (.push fid tok isAny)
  | [], _, _, h => by cases h
  | .push f t isAny :: rest, base, k, h => by
    unfold findPushInList at h
    by_cases hc : (f == fid && t == tok) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨rfl, rfl⟩
      exact ⟨Nat.le_refl _, isAny, by simp⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      rcases findPushInList_sound fid tok rest (base + 1) k h with ⟨hle, ia, hget⟩
      refine ⟨by omega, ia, ?_⟩
      rw [show k - base = (k - (base + 1)) + 1 by omega]
      simpa using hget
  | .pop _ _ :: rest, base, k, h | .evSet _ :: rest, base, k, h
  | .evClr _ :: rest, base, k, h | .evWait _ :: rest, base, k, h | .halt :: rest, base, k, h => by
    unfold findPushInList at h
    rcases findPushInList_sound fid tok rest (base + 1) k h with ⟨hle, ia, hget⟩
    refine ⟨by omega, ia, ?_⟩
    rw [show k - base = (k - (base + 1)) + 1 by omega]
    simpa using hget

theorem findPush_sound {B : EpochBlock4} {fid : FifoId} {tok : Nat} {pc : CoreId} {pk : Nat}
    (h : findPush B fid tok = some (pc, pk)) :
    ∃ isAny, (B.ops pc)[pk]? = some (.push fid tok isAny) := by
  unfold findPush at h
  cases h0 : findPushInList fid tok 0 (B.ops 0) with
  | some k =>
    rw [h0] at h
    cases h
    simpa using (findPushInList_sound fid tok (B.ops 0) 0 pk h0).2
  | none =>
    rw [h0] at h
    cases h1 : findPushInList fid tok 0 (B.ops 1) with
    | some k =>
      rw [h1] at h
      cases h
      simpa using (findPushInList_sound fid tok (B.ops 1) 0 pk h1).2
    | none =>
      rw [h1] at h
      cases h2 : findPushInList fid tok 0 (B.ops 2) with
      | some k =>
        rw [h2] at h
        cases h
        simpa using (findPushInList_sound fid tok (B.ops 2) 0 pk h2).2
      | none =>
        rw [h2] at h
        cases h3 : findPushInList fid tok 0 (B.ops 3) with
        | some k =>
          rw [h3] at h
          cases h
          simpa using (findPushInList_sound fid tok (B.ops 3) 0 pk h3).2
        | none =>
          rw [h3] at h
          cases h

private theorem findPopInList_sound (fid : FifoId) (tok : Nat) :
    ∀ (ops : List BlockOp) (base k : Nat),
      findPopInList fid tok base ops = some k →
      base ≤ k ∧ ops[k - base]? = some (.pop fid tok)
  | [], _, _, h => by cases h
  | .pop f t :: rest, base, k, h => by
    unfold findPopInList at h
    by_cases hc : (f == fid && t == tok) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨rfl, rfl⟩
      exact ⟨Nat.le_refl _, by simp⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      rcases findPopInList_sound fid tok rest (base + 1) k h with ⟨hle, hget⟩
      refine ⟨by omega, ?_⟩
      rw [show k - base = (k - (base + 1)) + 1 by omega]
      simpa using hget
  | .push _ _ _ :: rest, base, k, h | .evSet _ :: rest, base, k, h
  | .evClr _ :: rest, base, k, h | .evWait _ :: rest, base, k, h | .halt :: rest, base, k, h => by
    unfold findPopInList at h
    rcases findPopInList_sound fid tok rest (base + 1) k h with ⟨hle, hget⟩
    refine ⟨by omega, ?_⟩
    rw [show k - base = (k - (base + 1)) + 1 by omega]
    simpa using hget

theorem findPop_sound {B : EpochBlock4} {fid : FifoId} {tok : Nat} {cc : CoreId} {ck : Nat}
    (h : findPop B fid tok = some (cc, ck)) :
    (B.ops cc)[ck]? = some (.pop fid tok) := by
  unfold findPop at h
  cases h0 : findPopInList fid tok 0 (B.ops 0) with
  | some k =>
    rw [h0] at h
    cases h
    simpa using (findPopInList_sound fid tok (B.ops 0) 0 ck h0).2
  | none =>
    rw [h0] at h
    cases h1 : findPopInList fid tok 0 (B.ops 1) with
    | some k =>
      rw [h1] at h
      cases h
      simpa using (findPopInList_sound fid tok (B.ops 1) 0 ck h1).2
    | none =>
      rw [h1] at h
      cases h2 : findPopInList fid tok 0 (B.ops 2) with
      | some k =>
        rw [h2] at h
        cases h
        simpa using (findPopInList_sound fid tok (B.ops 2) 0 ck h2).2
      | none =>
        rw [h2] at h
        cases h3 : findPopInList fid tok 0 (B.ops 3) with
        | some k =>
          rw [h3] at h
          cases h
          simpa using (findPopInList_sound fid tok (B.ops 3) 0 ck h3).2
        | none =>
          rw [h3] at h
          cases h

private theorem findEvSetInList_sound (b : Fin 24) :
    ∀ (ops : List BlockOp) (base k : Nat),
      findEvSetInList b base ops = some k →
      base ≤ k ∧ ops[k - base]? = some (.evSet b)
  | [], _, _, h => by cases h
  | .evSet b' :: rest, base, k, h => by
    unfold findEvSetInList at h
    by_cases hc : (b' == b) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hbe := beq_iff_eq.mp hc
      subst hbe
      exact ⟨Nat.le_refl _, by simp⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      rcases findEvSetInList_sound b rest (base + 1) k h with ⟨hle, hget⟩
      refine ⟨by omega, ?_⟩
      rw [show k - base = (k - (base + 1)) + 1 by omega]
      simpa using hget
  | .push _ _ _ :: rest, base, k, h | .pop _ _ :: rest, base, k, h
  | .evClr _ :: rest, base, k, h | .evWait _ :: rest, base, k, h | .halt :: rest, base, k, h => by
    unfold findEvSetInList at h
    rcases findEvSetInList_sound b rest (base + 1) k h with ⟨hle, hget⟩
    refine ⟨by omega, ?_⟩
    rw [show k - base = (k - (base + 1)) + 1 by omega]
    simpa using hget

theorem findEvSet_sound {B : EpochBlock4} {b : Fin 24} {sc : CoreId} {sk : Nat}
    (h : findEvSet B b = some (sc, sk)) :
    (B.ops sc)[sk]? = some (.evSet b) := by
  unfold findEvSet at h
  cases h0 : findEvSetInList b 0 (B.ops 0) with
  | some k =>
    rw [h0] at h
    cases h
    simpa using (findEvSetInList_sound b (B.ops 0) 0 sk h0).2
  | none =>
    rw [h0] at h
    cases h1 : findEvSetInList b 0 (B.ops 1) with
    | some k =>
      rw [h1] at h
      cases h
      simpa using (findEvSetInList_sound b (B.ops 1) 0 sk h1).2
    | none =>
      rw [h1] at h
      cases h2 : findEvSetInList b 0 (B.ops 2) with
      | some k =>
        rw [h2] at h
        cases h
        simpa using (findEvSetInList_sound b (B.ops 2) 0 sk h2).2
      | none =>
        rw [h2] at h
        cases h3 : findEvSetInList b 0 (B.ops 3) with
        | some k =>
          rw [h3] at h
          cases h
          simpa using (findEvSetInList_sound b (B.ops 3) 0 sk h3).2
        | none =>
          rw [h3] at h
          cases h

private theorem countEvSetInList_pos_of_get (b : Fin 24) :
    ∀ (ops : List BlockOp) (k : Nat),
      ops[k]? = some (.evSet b) → 1 ≤ countEvSetInList b ops
  | [], _, h => by cases h
  | x :: rest, 0, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [countEvSetInList]
  | x :: rest, k + 1, h => by
    have ih := countEvSetInList_pos_of_get b rest k (by simpa using h)
    cases x <;> simp [countEvSetInList] <;> omega

private theorem countEvSetInList_ge2_of_ne (b : Fin 24) :
    ∀ (ops : List BlockOp) (k₁ k₂ : Nat),
      k₁ ≠ k₂ → ops[k₁]? = some (.evSet b) → ops[k₂]? = some (.evSet b) →
      2 ≤ countEvSetInList b ops
  | [], _, _, _, h1, _ => by cases h1
  | x :: rest, 0, 0, hne, _, _ => absurd rfl hne
  | x :: rest, 0, k + 1, _, h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
    subst h1
    have hpos := countEvSetInList_pos_of_get b rest k (by simpa using h2)
    simp [countEvSetInList]
    omega
  | x :: rest, k + 1, 0, _, h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h2
    subst h2
    have hpos := countEvSetInList_pos_of_get b rest k (by simpa using h1)
    simp [countEvSetInList]
    omega
  | x :: rest, k₁ + 1, k₂ + 1, hne, h1, h2 => by
    have ih := countEvSetInList_ge2_of_ne b rest k₁ k₂ (by omega)
      (by simpa using h1) (by simpa using h2)
    cases x <;> simp [countEvSetInList] <;> omega

theorem countEvSet_unique {B : EpochBlock4} {b : Fin 24} (hcnt : countEvSet B b = 1)
    {c₁ c₂ : CoreId} {k₁ k₂ : Nat}
    (h1 : (B.ops c₁)[k₁]? = some (.evSet b)) (h2 : (B.ops c₂)[k₂]? = some (.evSet b)) :
    c₁ = c₂ ∧ k₁ = k₂ := by
  by_cases hc : c₁ = c₂
  · subst hc
    refine ⟨rfl, ?_⟩
    by_cases hk : k₁ = k₂
    · exact hk
    · have h2le := countEvSetInList_ge2_of_ne b (B.ops c₁) k₁ k₂ hk h1 h2
      unfold countEvSet at hcnt
      rcases fin4_cases c₁ with rfl | rfl | rfl | rfl <;> omega
  · exfalso
    have hp1 := countEvSetInList_pos_of_get b (B.ops c₁) k₁ h1
    have hp2 := countEvSetInList_pos_of_get b (B.ops c₂) k₂ h2
    unfold countEvSet at hcnt
    rcases fin4_cases c₁ with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases c₂ with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hc | omega

private theorem listClearedMask_get {ops : List BlockOp} {k : Nat} {m : BitVec 24} {b : Fin 24}
    (hk : ops[k]? = some (.evClr m)) (hm : m.getLsbD b.val = true) :
    (listClearedMask ops).getLsbD b.val = true := by
  induction ops generalizing k with
  | nil => cases hk
  | cons x rest ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      simp [listClearedMask, hm]
    | succ k' =>
      have hih := ih (by simpa using hk)
      cases x <;> simp [listClearedMask, hih]

private theorem listSetMask_get {ops : List BlockOp} {k : Nat} {b : Fin 24}
    (hk : ops[k]? = some (.evSet b)) :
    (listSetMask ops).getLsbD b.val = true := by
  induction ops generalizing k with
  | nil => cases hk
  | cons x rest ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      simp [listSetMask, b.isLt]
    | succ k' =>
      have hih := ih (by simpa using hk)
      cases x <;> simp [listSetMask, hih]

theorem clearedMask_get {B : EpochBlock4} {c : CoreId} {k : Nat} {m : BitVec 24} {b : Fin 24}
    (hk : (B.ops c)[k]? = some (.evClr m)) (hm : m.getLsbD b.val = true) :
    B.clearedMask.getLsbD b.val = true := by
  have h1 := listClearedMask_get hk hm
  unfold EpochBlock4.clearedMask
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> simp [h1]

theorem setMask_get {B : EpochBlock4} {c : CoreId} {k : Nat} {b : Fin 24}
    (hk : (B.ops c)[k]? = some (.evSet b)) :
    B.setMask.getLsbD b.val = true := by
  have h1 := listSetMask_get hk
  unfold EpochBlock4.setMask
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> simp [h1]

private theorem listClearedMask_exists {ops : List BlockOp} {b : Fin 24}
    (h : (listClearedMask ops).getLsbD b.val = true) :
    ∃ (k : Nat) (m : BitVec 24), ops[k]? = some (.evClr m) ∧ m.getLsbD b.val = true := by
  induction ops with
  | nil => simp [listClearedMask] at h
  | cons x rest ih =>
    cases x with
    | evClr m =>
      simp only [listClearedMask, BitVec.getLsbD_or, Bool.or_eq_true] at h
      rcases h with hm | hr
      · exact ⟨0, m, rfl, hm⟩
      · rcases ih hr with ⟨k, m', hk, hm'⟩
        exact ⟨k + 1, m', by simpa using hk, hm'⟩
    | _ =>
      rcases ih h with ⟨k, m', hk, hm'⟩
      exact ⟨k + 1, m', by simpa using hk, hm'⟩

theorem clearedMask_exists {B : EpochBlock4} {b : Fin 24}
    (h : B.clearedMask.getLsbD b.val = true) :
    ∃ (c : CoreId) (k : Nat) (m : BitVec 24),
      (B.ops c)[k]? = some (.evClr m) ∧ m.getLsbD b.val = true := by
  unfold EpochBlock4.clearedMask at h
  simp only [BitVec.getLsbD_or, Bool.or_eq_true] at h
  rcases h with ((h0 | h1) | h2) | h3
  · rcases listClearedMask_exists h0 with ⟨k, m, hk, hm⟩
    exact ⟨0, k, m, hk, hm⟩
  · rcases listClearedMask_exists h1 with ⟨k, m, hk, hm⟩
    exact ⟨1, k, m, hk, hm⟩
  · rcases listClearedMask_exists h2 with ⟨k, m, hk, hm⟩
    exact ⟨2, k, m, hk, hm⟩
  · rcases listClearedMask_exists h3 with ⟨k, m, hk, hm⟩
    exact ⟨3, k, m, hk, hm⟩

private theorem listSetMask_exists {ops : List BlockOp} {b : Fin 24}
    (h : (listSetMask ops).getLsbD b.val = true) :
    ∃ k : Nat, ops[k]? = some (.evSet b) := by
  induction ops with
  | nil => simp [listSetMask] at h
  | cons x rest ih =>
    cases x with
    | evSet b' =>
      simp only [listSetMask, BitVec.getLsbD_or, Bool.or_eq_true] at h
      rcases h with hb | hr
      · have heq : b' = b := by
          simp only [BitVec.getLsbD_shiftLeft, b.isLt, decide_true, Bool.true_and,
            BitVec.getLsbD_ofNat, Nat.testBit_one_eq_true_iff_self_eq_zero,
            Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
            decide_eq_true_eq] at hb
          exact Fin.ext (by omega)
        subst heq
        exact ⟨0, rfl⟩
      · rcases ih hr with ⟨k, hk⟩
        exact ⟨k + 1, by simpa using hk⟩
    | _ =>
      rcases ih h with ⟨k, hk⟩
      exact ⟨k + 1, by simpa using hk⟩

theorem setMask_exists {B : EpochBlock4} {b : Fin 24}
    (h : B.setMask.getLsbD b.val = true) :
    ∃ (c : CoreId) (k : Nat), (B.ops c)[k]? = some (.evSet b) := by
  unfold EpochBlock4.setMask at h
  simp only [BitVec.getLsbD_or, Bool.or_eq_true] at h
  rcases h with ((h0 | h1) | h2) | h3
  · rcases listSetMask_exists h0 with ⟨k, hk⟩
    exact ⟨0, k, hk⟩
  · rcases listSetMask_exists h1 with ⟨k, hk⟩
    exact ⟨1, k, hk⟩
  · rcases listSetMask_exists h2 with ⟨k, hk⟩
    exact ⟨2, k, hk⟩
  · rcases listSetMask_exists h3 with ⟨k, hk⟩
    exact ⟨3, k, hk⟩

private theorem findEvClrInList_sound {b : Fin 24} {ops : List BlockOp} {idx k : Nat}
    (h : findEvClrInList b idx ops = some k) :
    idx ≤ k ∧ ∃ m : BitVec 24, ops[k - idx]? = some (.evClr m) ∧ m.getLsbD b.val = true := by
  induction ops generalizing idx with
  | nil => simp [findEvClrInList] at h
  | cons x rest ih =>
    cases x with
    | evClr m =>
      simp only [findEvClrInList] at h
      by_cases hm : m.getLsbD b.val = true
      · simp only [hm, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨Nat.le_refl _, m, by simp, hm⟩
      · have hmf : m.getLsbD b.val = false := Bool.eq_false_iff.mpr hm
        simp only [hmf, Bool.false_eq_true, ↓reduceIte] at h
        rcases ih h with ⟨hle, m', hk', hm'⟩
        refine ⟨by omega, m', ?_, hm'⟩
        have hsub : k - idx = (k - (idx + 1)) + 1 := by omega
        rw [hsub]
        exact hk'
    | _ =>
      simp only [findEvClrInList] at h
      rcases ih h with ⟨hle, m', hk', hm'⟩
      refine ⟨by omega, m', ?_, hm'⟩
      have hsub : k - idx = (k - (idx + 1)) + 1 := by omega
      rw [hsub]
      exact hk'

theorem findEvClr_sound {B : EpochBlock4} {b : Fin 24} {c : CoreId} {k : Nat}
    (h : findEvClr B b = some (c, k)) :
    ∃ m : BitVec 24, (B.ops c)[k]? = some (.evClr m) ∧ m.getLsbD b.val = true := by
  unfold findEvClr at h
  cases h0 : findEvClrInList b 0 (B.ops 0) with
  | some k0 =>
    rw [h0] at h
    injection h with hEq
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    simpa using (findEvClrInList_sound h0).2
  | none =>
    rw [h0] at h
    cases h1 : findEvClrInList b 0 (B.ops 1) with
    | some k1 =>
      rw [h1] at h
      injection h with hEq
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      simpa using (findEvClrInList_sound h1).2
    | none =>
      rw [h1] at h
      cases h2 : findEvClrInList b 0 (B.ops 2) with
      | some k2 =>
        rw [h2] at h
        injection h with hEq
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        simpa using (findEvClrInList_sound h2).2
      | none =>
        rw [h2] at h
        cases h3 : findEvClrInList b 0 (B.ops 3) with
        | some k3 =>
          rw [h3] at h
          injection h with hEq
          rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          simpa using (findEvClrInList_sound h3).2
        | none =>
          rw [h3] at h
          cases h

theorem allClrsBefore_spec {B : EpochBlock4} {b : Fin 24} {v : Vec4 Nat}
    (h : allClrsBefore B b v = true) {c : CoreId} {k : Nat} {m : BitVec 24}
    (hk : (B.ops c)[k]? = some (.evClr m)) (hm : m.getLsbD b.val = true) :
    k + 1 ≤ v.get c := by
  unfold allClrsBefore at h
  simp only [Bool.and_eq_true] at h
  have hc : allClrsBeforeCore B b v c = true := by
    rcases fin4_cases c with rfl | rfl | rfl | rfl
    · exact h.1.1.1
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  have hlt : k < (B.ops c).length := (List.getElem?_eq_some_iff.mp hk).1
  unfold allClrsBeforeCore at hc
  have hall := List.all_eq_true.mp hc k (List.mem_range.mpr hlt)
  simp only [hk, hm, ↓reduceIte, decide_eq_true_eq] at hall
  exact hall

theorem allSetsBefore_spec {B : EpochBlock4} {b : Fin 24} {v : Vec4 Nat}
    (h : allSetsBefore B b v = true) {c : CoreId} {k : Nat}
    (hk : (B.ops c)[k]? = some (.evSet b)) :
    k + 1 ≤ v.get c := by
  unfold allSetsBefore at h
  simp only [Bool.and_eq_true] at h
  have hc : allSetsBeforeCore B b v c = true := by
    rcases fin4_cases c with rfl | rfl | rfl | rfl
    · exact h.1.1.1
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  have hlt : k < (B.ops c).length := (List.getElem?_eq_some_iff.mp hk).1
  unfold allSetsBeforeCore at hc
  have hall := List.all_eq_true.mp hc k (List.mem_range.mpr hlt)
  simp only [hk, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hall
  exact hall

theorem allClrsAfter_spec {B : EpochBlock4} {b : Fin 24} {wc : CoreId} {wk : Nat}
    (h : allClrsAfter B b wc wk = true) {c : CoreId} {k : Nat} {m : BitVec 24}
    (hk : (B.ops c)[k]? = some (.evClr m)) (hm : m.getLsbD b.val = true) :
    wk + 1 ≤ ((B.need c).getD k ⟨0, 0, 0, 0⟩).get wc := by
  unfold allClrsAfter at h
  simp only [Bool.and_eq_true] at h
  have hc : allClrsAfterCore B b wc wk c = true := by
    rcases fin4_cases c with rfl | rfl | rfl | rfl
    · exact h.1.1.1
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  have hlt : k < (B.ops c).length := (List.getElem?_eq_some_iff.mp hk).1
  unfold allClrsAfterCore at hc
  have hall := List.all_eq_true.mp hc k (List.mem_range.mpr hlt)
  simp only [hk, hm, ↓reduceIte, decide_eq_true_eq] at hall
  exact hall

theorem allClrsOrdForWait_spec {B : EpochBlock4} {b : Fin 24} {sc wc : CoreId} {sk wk : Nat}
    (h : allClrsOrdForWait B b sc sk wc wk = true) {c : CoreId} {k : Nat} {m : BitVec 24}
    (hk : (B.ops c)[k]? = some (.evClr m)) (hm : m.getLsbD b.val = true) :
    k + 1 ≤ ((B.need sc).getD sk ⟨0, 0, 0, 0⟩).get c ∨
    wk + 1 ≤ ((B.need c).getD k ⟨0, 0, 0, 0⟩).get wc := by
  unfold allClrsOrdForWait at h
  simp only [Bool.and_eq_true] at h
  have hc : allClrsOrdForWaitCore B b sc sk wc wk c = true := by
    rcases fin4_cases c with rfl | rfl | rfl | rfl
    · exact h.1.1.1
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  have hlt : k < (B.ops c).length := (List.getElem?_eq_some_iff.mp hk).1
  unfold allClrsOrdForWaitCore at hc
  have hall := List.all_eq_true.mp hc k (List.mem_range.mpr hlt)
  simp only [hk, hm, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hall
  exact hall

/-! ## 2. Factored `checkWaveAux` Soundness & Minimum-Unfired Lemma -/

/-- Property satisfied by the minimum unfired op `(cid, op)` at progress `q'`. -/
def WaveMinReady (B : EpochBlock4) (q' : Vec4 Nat) (op : BlockOp) : Prop :=
  match op with
  | .push fid tok _ => tok < blockPops B fid q' + 9
  | .pop fid tok => tok < blockPushes B fid q'
  | .evWait b =>
    B.initEv1.getLsbD b.val = true ∨
    ∃ c k, (B.ops c)[k]? = some (.evSet b) ∧ k < q'.get c
  | _ => True

private theorem wave_ge_succ_of_ne {q : Vec4 Nat} {cid c : CoreId} {k : Nat}
    (hge : q.get c ≤ k) (hne : ¬(c = cid ∧ k = q.get cid)) :
    (q.set cid (q.get cid + 1)).get c ≤ k := by
  by_cases hc : c = cid
  · subst hc
    rw [vec4_set_get_same]
    have hne' : k ≠ q.get c := fun heq => hne ⟨rfl, heq⟩
    omega
  · rw [vec4_set_get_ne _ hc]
    exact hge

private theorem wave_step_min {B : EpochBlock4} {q q' : Vec4 Nat} {cid : CoreId} {op : BlockOp}
    (hget : (B.ops cid)[q.get cid]? = some op)
    (hqq' : vec4Le q q' = true) (hq'e : vec4Le q' B.endProg = true) (hne : q' ≠ B.endProg)
    (hnow : WaveMinReady B q' op)
    (hmin : ∀ q' : Vec4 Nat, vec4Le (q.set cid (q.get cid + 1)) q' = true →
      vec4Le q' B.endProg = true → q' ≠ B.endProg →
      ∃ cid' op', (B.ops cid')[q'.get cid']? = some op' ∧ WaveMinReady B q' op') :
    ∃ cid' op', (B.ops cid')[q'.get cid']? = some op' ∧ WaveMinReady B q' op' := by
  by_cases hgt : q.get cid < q'.get cid
  · apply hmin q' ((vec4Le_iff _ _).mpr fun c => ?_) hq'e hne
    by_cases hc : c = cid
    · subst hc
      rw [vec4_set_get_same]
      omega
    · rw [vec4_set_get_ne _ hc]
      exact (vec4Le_iff q q').mp hqq' c
  · have heq : q'.get cid = q.get cid :=
      Nat.le_antisymm (by omega) ((vec4Le_iff q q').mp hqq' cid)
    exact ⟨cid, op, by rw [heq]; exact hget, hnow⟩

/-- Complete soundness of `checkWaveAux`: reaches `B.endProg`, witnesses exact token ranges and
uniqueness of every push/pop, and produces a ready minimum unfired op for any `q' ≠ B.endProg`. -/
theorem checkWaveAux_inv {B : EpochBlock4} :
    ∀ (w : List CoreId) (q : Vec4 Nat) (pushed popped : FifoId → Nat) (ev1 : BitVec 24),
      checkWaveAux B w q pushed popped ev1 = true →
      (∀ fid, pushed fid = blockPushes B fid q) →
      (∀ fid, popped fid = blockPops B fid q) →
      (∀ b : Fin 24, ev1.getLsbD b.val = true →
        B.initEv1.getLsbD b.val = true ∨ ∃ c k, (B.ops c)[k]? = some (.evSet b) ∧ k < q.get c) →
      vec4Le q B.endProg = true ∧
      (∀ c k fid tok isAny, q.get c ≤ k → (B.ops c)[k]? = some (.push fid tok isAny) →
        pushed fid ≤ tok ∧ tok < blockPushes B fid B.endProg) ∧
      (∀ c k fid tok, q.get c ≤ k → (B.ops c)[k]? = some (.pop fid tok) →
        popped fid ≤ tok ∧ tok < blockPops B fid B.endProg) ∧
      (∀ c₁ k₁ c₂ k₂ fid tok ia₁ ia₂,
        q.get c₁ ≤ k₁ → q.get c₂ ≤ k₂ →
        (B.ops c₁)[k₁]? = some (.push fid tok ia₁) →
        (B.ops c₂)[k₂]? = some (.push fid tok ia₂) →
        c₁ = c₂ ∧ k₁ = k₂) ∧
      (∀ c₁ k₁ c₂ k₂ fid tok,
        q.get c₁ ≤ k₁ → q.get c₂ ≤ k₂ →
        (B.ops c₁)[k₁]? = some (.pop fid tok) →
        (B.ops c₂)[k₂]? = some (.pop fid tok) →
        c₁ = c₂ ∧ k₁ = k₂) ∧
      (∀ q' : Vec4 Nat, vec4Le q q' = true → vec4Le q' B.endProg = true → q' ≠ B.endProg →
        ∃ cid op, (B.ops cid)[q'.get cid]? = some op ∧ WaveMinReady B q' op)
  | [], q, _, _, _, hw, _, _, _ => by
    unfold checkWaveAux at hw
    have hqEnd : q = B.endProg := (vec4Eq_iff q B.endProg).mp hw
    rw [hqEnd]
    refine ⟨(vec4Le_iff _ _).mpr fun _ => Nat.le_refl _,
      fun c k _ _ _ hge hk => by
        have := (List.getElem?_eq_some_iff.mp hk).1
        rw [endProg_get] at hge
        omega,
      fun c k _ _ hge hk => by
        have := (List.getElem?_eq_some_iff.mp hk).1
        rw [endProg_get] at hge
        omega,
      fun c₁ k₁ _ _ _ _ _ _ hge1 _ hk1 _ => by
        have := (List.getElem?_eq_some_iff.mp hk1).1
        rw [endProg_get] at hge1
        omega,
      fun c₁ k₁ _ _ _ _ hge1 _ hk1 _ => by
        have := (List.getElem?_eq_some_iff.mp hk1).1
        rw [endProg_get] at hge1
        omega,
      fun q' h1 h2 hne => absurd (vec4_ext fun c =>
        Nat.le_antisymm ((vec4Le_iff _ _).mp h2 c) ((vec4Le_iff _ _).mp h1 c)) hne⟩
  | cid :: rest, q, pushed, popped, ev1, hw, hpu, hpo, hev => by
    unfold checkWaveAux at hw
    dsimp only at hw
    cases hget : (B.ops cid)[q.get cid]? with
    | none =>
      rw [hget] at hw
      cases hw
    | some op =>
      rw [hget] at hw
      dsimp only at hw
      let q1 := q.set cid (q.get cid + 1)
      have hqLe1 : vec4Le q q1 = true := (vec4Le_iff q q1).mpr fun c => by
        by_cases h : c = cid
        · subst h
          rw [vec4_set_get_same]
          omega
        · rw [vec4_set_get_ne _ h]
          exact Nat.le_refl _
      have hevMono : ∀ b : Fin 24, ev1.getLsbD b.val = true →
          B.initEv1.getLsbD b.val = true ∨
          ∃ c k, (B.ops c)[k]? = some (.evSet b) ∧ k < q1.get c := fun b hb =>
        (hev b hb).imp id fun ⟨c, k, hk, hlt⟩ =>
          ⟨c, k, hk, Nat.lt_of_lt_of_le hlt ((vec4Le_iff q q1).mp hqLe1 c)⟩
      have hneOp : ∀ {c k} {op' : BlockOp}, op' ≠ op → (B.ops c)[k]? = some op' →
          ¬(c = cid ∧ k = q.get cid) := fun hne hk ⟨hc, hke⟩ => by
        subst hc
        subst hke
        rw [hget] at hk
        cases hk
        exact hne rfl
      cases op with
      | push fid tok isAny =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        rcases hw with ⟨⟨htokB, hlt8⟩, hrest⟩
        have htok : tok = pushed fid := beq_iff_eq.mp htokB
        let pu1 := fun f => if f == fid then pushed f + 1 else pushed f
        have hpu1 : ∀ f, pu1 f = blockPushes B f q1 := fun f => by
          rw [blockPushes_set_succ B f q cid hget, ← hpu f]
          dsimp only [pu1, opPushDelta]
          by_cases hf : f = fid
          · subst hf
            simp
          · simp [beq_false_of_ne hf, beq_false_of_ne (Ne.symm hf)]
        have hpo1 : ∀ f, popped f = blockPops B f q1 := fun f => by
          dsimp only [q1]
          rw [blockPops_set_succ B f q cid hget, ← hpo f]
          rfl
        rcases checkWaveAux_inv rest q1 pu1 popped ev1 hrest hpu1 hpo1 hevMono with
          ⟨hleEnd, hpuBnd, hpoBnd, hpuUniq, hpoUniq, hmin⟩
        refine ⟨vec4Le_trans hqLe1 hleEnd, ?_, ?_, ?_, ?_, ?_⟩
        · intro c k f t ia hge hk
          by_cases hs : c = cid ∧ k = q.get cid
          · rcases hs with ⟨rfl, rfl⟩
            rw [hget] at hk
            cases hk
            have hleE := blockPushes_mono B fid hleEnd
            rw [← hpu1 fid] at hleE
            dsimp only [pu1] at hleE
            simp only [beq_self_eq_true, ↓reduceIte] at hleE
            omega
          · have hb := hpuBnd c k f t ia (wave_ge_succ_of_ne hge hs) hk
            dsimp only [pu1] at hb
            split at hb <;> omega
        · intro c k f t hge hk
          exact hpoBnd c k f t (wave_ge_succ_of_ne hge (hneOp (by intro h; cases h) hk)) hk
        · intro c₁ k₁ c₂ k₂ f t ia₁ ia₂ h1 h2 hk1 hk2
          by_cases hs1 : c₁ = cid ∧ k₁ = q.get cid
          · rcases hs1 with ⟨rfl, rfl⟩
            rw [hget] at hk1
            cases hk1
            by_cases hs2 : c₂ = c₁ ∧ k₂ = q.get c₁
            · exact hs2.imp Eq.symm Eq.symm
            · exfalso
              have hb := hpuBnd c₂ k₂ fid tok ia₂ (wave_ge_succ_of_ne h2 hs2) hk2
              dsimp only [pu1] at hb
              simp only [beq_self_eq_true, ↓reduceIte] at hb
              omega
          · by_cases hs2 : c₂ = cid ∧ k₂ = q.get cid
            · exfalso
              rcases hs2 with ⟨rfl, rfl⟩
              rw [hget] at hk2
              cases hk2
              have hb := hpuBnd c₁ k₁ fid tok ia₁ (wave_ge_succ_of_ne h1 hs1) hk1
              dsimp only [pu1] at hb
              simp only [beq_self_eq_true, ↓reduceIte] at hb
              omega
            · exact hpuUniq c₁ k₁ c₂ k₂ f t ia₁ ia₂
                (wave_ge_succ_of_ne h1 hs1) (wave_ge_succ_of_ne h2 hs2) hk1 hk2
        · intro c₁ k₁ c₂ k₂ f t h1 h2 hk1 hk2
          exact hpoUniq c₁ k₁ c₂ k₂ f t
            (wave_ge_succ_of_ne h1 (hneOp (by intro h; cases h) hk1))
            (wave_ge_succ_of_ne h2 (hneOp (by intro h; cases h) hk2)) hk1 hk2
        · intro q' hqq' hq'e hne
          apply wave_step_min hget hqq' hq'e hne _ hmin
          have hpoLe := blockPops_mono B fid hqq'
          rw [← hpo fid] at hpoLe
          dsimp only [WaveMinReady]
          omega
      | pop fid tok =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        rcases hw with ⟨⟨htokB, hltPu⟩, hrest⟩
        have htok : tok = popped fid := beq_iff_eq.mp htokB
        let po1 := fun f => if f == fid then popped f + 1 else popped f
        have hpu1 : ∀ f, pushed f = blockPushes B f q1 := fun f => by
          dsimp only [q1]
          rw [blockPushes_set_succ B f q cid hget, ← hpu f]
          rfl
        have hpo1 : ∀ f, po1 f = blockPops B f q1 := fun f => by
          rw [blockPops_set_succ B f q cid hget, ← hpo f]
          dsimp only [po1, opPopDelta]
          by_cases hf : f = fid
          · subst hf
            simp
          · simp [beq_false_of_ne hf, beq_false_of_ne (Ne.symm hf)]
        rcases checkWaveAux_inv rest q1 pushed po1 ev1 hrest hpu1 hpo1 hevMono with
          ⟨hleEnd, hpuBnd, hpoBnd, hpuUniq, hpoUniq, hmin⟩
        refine ⟨vec4Le_trans hqLe1 hleEnd, ?_, ?_, ?_, ?_, ?_⟩
        · intro c k f t ia hge hk
          exact hpuBnd c k f t ia (wave_ge_succ_of_ne hge (hneOp (by intro h; cases h) hk)) hk
        · intro c k f t hge hk
          by_cases hs : c = cid ∧ k = q.get cid
          · rcases hs with ⟨rfl, rfl⟩
            rw [hget] at hk
            cases hk
            have hleE := blockPops_mono B fid hleEnd
            rw [← hpo1 fid] at hleE
            dsimp only [po1] at hleE
            simp only [beq_self_eq_true, ↓reduceIte] at hleE
            omega
          · have hb := hpoBnd c k f t (wave_ge_succ_of_ne hge hs) hk
            dsimp only [po1] at hb
            split at hb <;> omega
        · intro c₁ k₁ c₂ k₂ f t ia₁ ia₂ h1 h2 hk1 hk2
          exact hpuUniq c₁ k₁ c₂ k₂ f t ia₁ ia₂
            (wave_ge_succ_of_ne h1 (hneOp (by intro h; cases h) hk1))
            (wave_ge_succ_of_ne h2 (hneOp (by intro h; cases h) hk2)) hk1 hk2
        · intro c₁ k₁ c₂ k₂ f t h1 h2 hk1 hk2
          by_cases hs1 : c₁ = cid ∧ k₁ = q.get cid
          · rcases hs1 with ⟨rfl, rfl⟩
            rw [hget] at hk1
            cases hk1
            by_cases hs2 : c₂ = c₁ ∧ k₂ = q.get c₁
            · exact hs2.imp Eq.symm Eq.symm
            · exfalso
              have hb := hpoBnd c₂ k₂ fid tok (wave_ge_succ_of_ne h2 hs2) hk2
              dsimp only [po1] at hb
              simp only [beq_self_eq_true, ↓reduceIte] at hb
              omega
          · by_cases hs2 : c₂ = cid ∧ k₂ = q.get cid
            · exfalso
              rcases hs2 with ⟨rfl, rfl⟩
              rw [hget] at hk2
              cases hk2
              have hb := hpoBnd c₁ k₁ fid tok (wave_ge_succ_of_ne h1 hs1) hk1
              dsimp only [po1] at hb
              simp only [beq_self_eq_true, ↓reduceIte] at hb
              omega
            · exact hpoUniq c₁ k₁ c₂ k₂ f t
                (wave_ge_succ_of_ne h1 hs1) (wave_ge_succ_of_ne h2 hs2) hk1 hk2
        · intro q' hqq' hq'e hne
          apply wave_step_min hget hqq' hq'e hne _ hmin
          have hpuLe := blockPushes_mono B fid hqq'
          rw [← hpu fid] at hpuLe
          dsimp only [WaveMinReady]
          omega
      | evSet b | evClr m | evWait b | halt =>
        have hpu1 : ∀ f, pushed f = blockPushes B f q1 := fun f => by
          dsimp only [q1]
          rw [blockPushes_set_succ B f q cid hget, ← hpu f]
          rfl
        have hpo1 : ∀ f, popped f = blockPops B f q1 := fun f => by
          dsimp only [q1]
          rw [blockPops_set_succ B f q cid hget, ← hpo f]
          rfl
        have hnonFifo : ∀ {opNow : BlockOp} {ev1' : BitVec 24},
            (B.ops cid)[q.get cid]? = some opNow →
            checkWaveAux B rest q1 pushed popped ev1' = true →
            (∀ b' : Fin 24, ev1'.getLsbD b'.val = true →
              B.initEv1.getLsbD b'.val = true ∨
              ∃ c k, (B.ops c)[k]? = some (.evSet b') ∧ k < q1.get c) →
            (∀ q' : Vec4 Nat, vec4Le q q' = true → WaveMinReady B q' opNow) →
            vec4Le q B.endProg = true ∧
            (∀ c k f t ia, q.get c ≤ k → (B.ops c)[k]? = some (.push f t ia) →
              pushed f ≤ t ∧ t < blockPushes B f B.endProg) ∧
            (∀ c k f t, q.get c ≤ k → (B.ops c)[k]? = some (.pop f t) →
              popped f ≤ t ∧ t < blockPops B f B.endProg) ∧
            (∀ c₁ k₁ c₂ k₂ f t ia₁ ia₂, q.get c₁ ≤ k₁ → q.get c₂ ≤ k₂ →
              (B.ops c₁)[k₁]? = some (.push f t ia₁) →
              (B.ops c₂)[k₂]? = some (.push f t ia₂) → c₁ = c₂ ∧ k₁ = k₂) ∧
            (∀ c₁ k₁ c₂ k₂ f t, q.get c₁ ≤ k₁ → q.get c₂ ≤ k₂ →
              (B.ops c₁)[k₁]? = some (.pop f t) →
              (B.ops c₂)[k₂]? = some (.pop f t) → c₁ = c₂ ∧ k₁ = k₂) ∧
            (∀ q' : Vec4 Nat, vec4Le q q' = true → vec4Le q' B.endProg = true → q' ≠ B.endProg →
              ∃ cid' op', (B.ops cid')[q'.get cid']? = some op' ∧ WaveMinReady B q' op') := by
          intro opNow ev1' hgetNow hrest hev1' hnow
          rcases checkWaveAux_inv rest q1 pushed popped ev1' hrest hpu1 hpo1 hev1' with
            ⟨hleEnd, hpuBnd, hpoBnd, hpuUniq, hpoUniq, hmin⟩
          exact ⟨vec4Le_trans hqLe1 hleEnd,
            fun c k f t ia hge hk =>
              hpuBnd c k f t ia (wave_ge_succ_of_ne hge (hneOp (by intro h; cases h) hk)) hk,
            fun c k f t hge hk =>
              hpoBnd c k f t (wave_ge_succ_of_ne hge (hneOp (by intro h; cases h) hk)) hk,
            fun c₁ k₁ c₂ k₂ f t ia₁ ia₂ h1 h2 hk1 hk2 =>
              hpuUniq c₁ k₁ c₂ k₂ f t ia₁ ia₂
                (wave_ge_succ_of_ne h1 (hneOp (by intro h; cases h) hk1))
                (wave_ge_succ_of_ne h2 (hneOp (by intro h; cases h) hk2)) hk1 hk2,
            fun c₁ k₁ c₂ k₂ f t h1 h2 hk1 hk2 =>
              hpoUniq c₁ k₁ c₂ k₂ f t
                (wave_ge_succ_of_ne h1 (hneOp (by intro h; cases h) hk1))
                (wave_ge_succ_of_ne h2 (hneOp (by intro h; cases h) hk2)) hk1 hk2,
            fun q' hqq' hq'e hne => wave_step_min hgetNow hqq' hq'e hne (hnow q' hqq') hmin⟩
        first
        | exact hnonFifo hget hw (fun b' hb' => by
            simp only [BitVec.getLsbD_or, Bool.or_eq_true] at hb'
            rcases hb' with h1 | h2
            · exact hevMono b' h1
            · have heq : b = b' := by
                simp only [BitVec.getLsbD_shiftLeft, b'.isLt, decide_true, Bool.true_and,
                  BitVec.getLsbD_ofNat, Nat.testBit_one_eq_true_iff_self_eq_zero,
                  Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
                  decide_eq_true_eq] at h2
                exact Fin.ext (by omega)
              subst heq
              exact .inr ⟨cid, q.get cid, hget, by rw [vec4_set_get_same]; omega⟩)
            (fun _ _ => trivial)
        | exact hnonFifo hget hw (fun b' hb' => by
            simp only [BitVec.getLsbD_and, Bool.and_eq_true] at hb'
            exact hevMono b' hb'.1)
            (fun _ _ => trivial)
        | (simp only [Bool.and_eq_true] at hw
           exact hnonFifo hget hw.2 hevMono fun q' hqq' =>
             (hev b hw.1).imp id fun ⟨c, k, hk, hlt⟩ =>
               ⟨c, k, hk, Nat.lt_of_lt_of_le hlt ((vec4Le_iff q q').mp hqq' c)⟩)
        | (simp only [Bool.and_eq_true] at hw
           exact hnonFifo hget hw.2 hevMono fun _ _ => trivial)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
