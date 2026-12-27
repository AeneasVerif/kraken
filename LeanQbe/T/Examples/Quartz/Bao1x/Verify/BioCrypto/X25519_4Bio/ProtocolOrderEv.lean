/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.ProtocolOrderProj

/-!
# Event-Bit & Causal-Edge Preservation for `x25519_4bio` (`ProtocolOrderEv`)

Proves:
1. Bit-mask lemmas for all event masks (including `c3ClrMask iter` on bits `0..8`).
2. `X4Causal` step decomposition into `X4PopEdge` (all `.pop` sources) and `X4WaitEdge` (all
   `.evWait` sources), proving `x4PopEdge_isPop`, `x4WaitEdge_isWait`, and `x4Causal_step`.
3. Complete `evWait` causal-edge discharge (`x4Causal_evWait`) for all 14 wait-edge clauses.
4. Complete `x4EvBit` preservation (`x4EvBit_step`) across every token step.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

@[expose] public section

/-! ## 1. Bit-Mask Helpers -/

theorem c3ClrMask_getLsbD_lt9 (iter b : Nat) (hb : b < 9) :
    (c3ClrMask iter).getLsbD b =
      (if iter % 2 = 0 then 0x154#24 else 0xaa#24).getLsbD b := by
  have hb24 : b < 24 := by omega
  have hb32 : b < 32 := by omega
  unfold c3ClrMask c3PackedWord
  simp only [BitVec.getLsbD_extractLsb', hb24, decide_true, Bool.true_and, Nat.zero_add,
    BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hb32,
    show b < 9 by omega, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_or]
  by_cases hpar : iter % 2 = 0
  · simp only [hpar, ↓reduceIte]
    match b, hb with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => decide
  · simp only [hpar, ↓reduceIte]
    match b, hb with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => decide

theorem evWait_single_bit {ev : BitVec 24} {k : Nat} (_hk : k < 24)
    (h : ((1#32 <<< k) &&& ev.zeroExtend 32) ≠ 0#32) :
    ev.getLsbD k = true := by
  refine Classical.byContradiction fun hne => ?_
  have hf : ev.getLsbD k = false := Bool.eq_false_iff.mpr hne
  apply h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
  by_cases hik : i = k
  · rw [hik, hf]
    simp
  · by_cases hge : k ≤ i
    · have hne0 : i - k ≠ 0 := by omega
      simp [BitVec.getLsbD_one, hne0]
    · simp [hge]

theorem evWait_bit_of_val {ev : BitVec 24} {m : BitVec 32} {k : Nat} (hk : k < 24)
    (hm : m = 1#32 <<< k) (h : (m &&& ev.zeroExtend 32) ≠ 0#32) :
    ev.getLsbD k = true :=
  evWait_single_bit hk (hm ▸ h)

theorem evClr_bit {ev m : BitVec 24} {b : Nat} (hb : b < 24) :
    (ev &&& ~~~m).getLsbD b = (ev.getLsbD b && !m.getLsbD b) := by
  simp [hb]

/-! ## 2. `X4PopEdge` & `X4WaitEdge` Decomposition -/

/-- All `.pop`-sourced causal edges in `X4Causal`. -/
def X4PopEdge (a : CoreId) (X : Nat) (b : CoreId) (Y : Nat) : Prop :=
  (a = 1 ∧ X = 9 ∧ b = 0 ∧ Y = 41) ∨
  (a = 2 ∧ X = 9 ∧ b = 0 ∧ Y = 42) ∨
  (a = 3 ∧ X = 9 ∧ b = 1 ∧ Y = 10) ∨
  (∃ r, r < 255 ∧ (
    (a = 0 ∧ X = x4LadStart 0 r + 17 ∧ b = 2 ∧ Y = x4LadStart 2 r + 16) ∨
    (a = 1 ∧ X = x4LadStart 1 r + 17 ∧ b = 3 ∧ Y = x4LadStart 3 r + 16) ∨
    (a = 3 ∧ X = x4LadStart 3 r + 17 ∧ b = 1 ∧ Y = x4LadStart 1 r + 16) ∨
    (a = 0 ∧ X = x4LadStart 0 r + 19 ∧ b = 1 ∧ Y = x4LadStart 1 r + 19) ∨
    (a = 2 ∧ X = x4LadStart 2 r + 18 ∧ b = 3 ∧ Y = x4LadStart 3 r + 19) ∨
    (a = 3 ∧ X = x4LadStart 3 r + 34 ∧ b = 2 ∧ Y = x4LadStart 2 r + 32) ∨
    (a = 2 ∧ X = x4LadStart 2 r + 41 ∧ b = 0 ∧ Y = x4LadStart 0 r + 43) ∨
    (a = 1 ∧ X = x4LadStart 1 r + 59 ∧ b = 0 ∧ Y = x4LadStart 0 r + 51) ∨
    (a = 3 ∧ X = x4LadStart 3 r + 44 ∧ b = 2 ∧ Y = x4LadStart 2 r + 43) ∨
    (a = 3 ∧ X = x4LadStart 3 r + 59 ∧ b = 2 ∧ Y = x4LadStart 2 r + 57) ∨
    (a = 0 ∧ X = x4LadStart 0 r + 60 ∧ b = 3 ∧ Y = x4LadStart 3 r + 63) ∨
    (a = 3 ∧ X = x4LadStart 3 r + 70 ∧ b = 0 ∧ Y = x4LadStart 0 r + 63) ∨
    (a = 3 ∧ X = x4LadStart 3 r + 83 ∧ b = 2 ∧ Y = x4LadStart 2 r + 72) ∨
    (a = 3 ∧ X = x4LadStart 3 r + 87 ∧ b = 0 ∧ Y = x4LadStart 0 r + 73) ∨
    (0 < r ∧ a = 2 ∧ X = x4LadStart 2 r + 1 ∧ b = 0 ∧ Y = x4LadStart 0 r + 1) ∨
    (0 < r ∧ a = 3 ∧ X = x4LadStart 3 r + 1 ∧ b = 1 ∧ Y = x4LadStart 1 r + 1))) ∨
  (a = 0 ∧ X = x4FinStart 0 + 16 ∧ b = 2 ∧ Y = x4FinStart 2 + 15) ∨
  (a = 1 ∧ X = x4FinStart 1 + 16 ∧ b = 3 ∧ Y = x4FinStart 3 + 16) ∨
  (a = 0 ∧ X = x4FinStart 0 + 26 ∧ b = 1 ∧ Y = x4FinStart 1 + 25) ∨
  (a = 1 ∧ X = x4FinStart 1 + 33 ∧ b = 0 ∧ Y = x4FinStart 0 + 34) ∨
  (∃ r, r < 19 ∧ (
    (a = 1 ∧ X = x4SgPos 1 r + 1 ∧ b = 0 ∧ Y = x4SgPos 0 r + 1) ∨
    (a = 2 ∧ X = x4SgPos 2 r + 7 ∧ b = 0 ∧ Y = x4SgPos 0 r + 3) ∨
    (a = 0 ∧ X = x4SgPos 0 r + 9 ∧ b = 1 ∧ Y = x4SgPos 1 r + 3))) ∨
  (a = 1 ∧ X = x4LastStart 1 + 1 ∧ b = 0 ∧ Y = x4LastStart 0 + 1) ∨
  (a = 2 ∧ X = x4LastStart 2 + 1 ∧ b = 0 ∧ Y = x4LastStart 0 + 3) ∨
  (a = 0 ∧ X = x4LastStart 0 + 5 ∧ b = 1 ∧ Y = x4LastStart 1 + 3) ∨
  (a = 0 ∧ X = x4LastStart 0 + 13 ∧ b = 2 ∧ Y = x4LastStart 2 + 10)

/-- All `.evWait`-sourced causal edges in `X4Causal`. -/
def X4WaitEdge (a : CoreId) (X : Nat) (b : CoreId) (Y : Nat) : Prop :=
  (a = 1 ∧ X = 1 ∧ b = 0 ∧ Y = 17) ∨
  (∃ r, r < 255 ∧ (
    (a = 1 ∧ X = x4LadStart 1 r + 18 ∧ b = 0 ∧ Y = x4LadStart 0 r + 18) ∨
    (a = 3 ∧ X = x4LadStart 3 r + 18 ∧ b = 0 ∧ Y = x4LadStart 0 r + 18) ∨
    (a = 0 ∧ X = x4LadStart 0 r + 35 ∧ b = 3 ∧ Y = x4LadStart 3 r + 35) ∨
    (a = 1 ∧ X = x4LadStart 1 r + 35 ∧ b = 3 ∧ Y = x4LadStart 3 r + 35) ∨
    (a = 2 ∧ X = x4LadStart 2 r + 42 ∧ b = 1 ∧ Y = x4LadStart 1 r + 60) ∨
    (a = 0 ∧ X = x4LadStart 0 (r + 1) ∧ b = 3 ∧ Y = x4LadStart 3 (r + 1)) ∨
    (a = 1 ∧ X = x4LadStart 1 (r + 1) ∧ b = 3 ∧ Y = x4LadStart 3 (r + 1)) ∨
    (a = 2 ∧ X = x4LadStart 2 (r + 1) ∧ b = 3 ∧ Y = x4LadStart 3 (r + 1)))) ∨
  (a = 1 ∧ X = x4FinStart 1 + 17 ∧ b = 0 ∧ Y = x4FinStart 0 + 18) ∨
  (a = 2 ∧ X = x4SgStart 2 + 1 ∧ b = 1 ∧ Y = x4SgStart 1) ∨
  (∃ r, r < 19 ∧ (
    (0 < r ∧ a = 2 ∧ X = x4SgPos 2 r + 1 ∧ b = 1 ∧ Y = x4SgPos 1 (r - 1) + 12) ∨
    (a = 0 ∧ X = x4SgPos 0 r + 10 ∧ b = 2 ∧ Y = x4SgPos 2 r + 10) ∨
    (a = 1 ∧ X = x4SgPos 1 r + 6 ∧ b = 0 ∧ Y = x4SgPos 0 r + 13)))

private theorem edge_step_aux {q : Vec4 Nat} {cid a b : CoreId} {X Y : Nat}
    (hold : X ≤ q.get a → Y ≤ q.get b)
    (hnew : a = cid → q.get cid + 1 = X → Y ≤ q.get b)
    (hX : X ≤ (q.set cid (q.get cid + 1)).get a) :
    Y ≤ (q.set cid (q.get cid + 1)).get b := by
  have hmono : q.get b ≤ (q.set cid (q.get cid + 1)).get b := by
    by_cases hcb : b = cid
    · subst hcb
      rw [Vec4.get_set_same]
      omega
    · rw [Vec4.get_set_of_ne _ (Ne.symm hcb)]
      exact Nat.le_refl _
  by_cases hca : a = cid
  · subst hca
    rw [Vec4.get_set_same] at hX
    by_cases heq : q.get a + 1 = X
    · exact Nat.le_trans (hnew rfl heq) hmono
    · exact Nat.le_trans (hold (by omega)) hmono
  · rw [Vec4.get_set_of_ne _ (Ne.symm hca)] at hX
    exact Nat.le_trans (hold hX) hmono

theorem x4Causal_step {q : Vec4 Nat} {cid : CoreId} (hc : X4Causal q)
    (hpop : ∀ b Y, X4PopEdge cid (q.get cid + 1) b Y → Y ≤ q.get b)
    (hwait : ∀ b Y, X4WaitEdge cid (q.get cid + 1) b Y → Y ≤ q.get b) :
    X4Causal (q.set cid (q.get cid + 1)) := by
  have hp : ∀ (a b : CoreId) {X Y : Nat},
      (X ≤ q.get a → Y ≤ q.get b) → X4PopEdge a X b Y →
      X ≤ (q.set cid (q.get cid + 1)).get a →
      Y ≤ (q.set cid (q.get cid + 1)).get b := fun a b {X Y} hold he hX =>
    edge_step_aux hold (fun ha hXeq => hpop b Y (by subst ha; rw [hXeq]; exact he)) hX
  have hw : ∀ (a b : CoreId) {X Y : Nat},
      (X ≤ q.get a → Y ≤ q.get b) → X4WaitEdge a X b Y →
      X ≤ (q.set cid (q.get cid + 1)).get a →
      Y ≤ (q.set cid (q.get cid + 1)).get b := fun a b {X Y} hold he hX =>
    edge_step_aux hold (fun ha hXeq => hwait b Y (by subst ha; rw [hXeq]; exact he)) hX
  rcases hc with ⟨hi1, hi2, hi3, hi4, hlad, hf1, hf2, hf3, hf4, hf5, hf6, hsg, hl1, hl2, hl3, hl4⟩
  refine ⟨hw 1 0 hi1 (by simp [X4WaitEdge]), hp 1 0 hi2 (by simp [X4PopEdge]),
    hp 2 0 hi3 (by simp [X4PopEdge]), hp 3 1 hi4 (by simp [X4PopEdge]),
    fun r hr => ?_,
    hp 0 2 hf1 (by simp [X4PopEdge]), hp 1 3 hf2 (by simp [X4PopEdge]),
    hw 1 0 hf3 (by simp [X4WaitEdge]), hp 0 1 hf4 (by simp [X4PopEdge]),
    hp 1 0 hf5 (by simp [X4PopEdge]), hw 2 1 hf6 (by simp [X4WaitEdge]),
    fun r hr => ?_,
    hp 1 0 hl1 (by simp [X4PopEdge]), hp 2 0 hl2 (by simp [X4PopEdge]),
    hp 0 1 hl3 (by simp [X4PopEdge]), hp 0 2 hl4 (by simp [X4PopEdge])⟩
  · rcases hlad r hr with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12,
      e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24⟩
    have lp : ∀ a X b Y, _ → X4PopEdge a X b Y := fun _ _ _ _ h =>
      .inr (.inr (.inr (.inl ⟨r, hr, h⟩)))
    have lw : ∀ a X b Y, _ → X4WaitEdge a X b Y := fun _ _ _ _ h => .inr (.inl ⟨r, hr, h⟩)
    refine ⟨hp 0 2 e1 (lp _ _ _ _ (by simp)),
      hp 1 3 e2 (lp _ _ _ _ (by simp)),
      hp 3 1 e3 (lp _ _ _ _ (by simp)),
      hw 1 0 e4 (lw _ _ _ _ (by simp)),
      hw 3 0 e5 (lw _ _ _ _ (by simp)),
      hp 0 1 e6 (lp _ _ _ _ (by simp)),
      hp 2 3 e7 (lp _ _ _ _ (by simp)),
      hp 3 2 e8 (lp _ _ _ _ (by simp)),
      hw 0 3 e9 (lw _ _ _ _ (by simp)),
      hw 1 3 e10 (lw _ _ _ _ (by simp)),
      hp 2 0 e11 (lp _ _ _ _ (by simp)),
      hp 1 0 e12 (lp _ _ _ _ (by simp)),
      hw 2 1 e13 (lw _ _ _ _ (by simp)),
      hp 3 2 e14 (lp _ _ _ _ (by simp)),
      hp 3 2 e15 (lp _ _ _ _ (by simp)),
      hp 0 3 e16 (lp _ _ _ _ (by simp)),
      hp 3 0 e17 (lp _ _ _ _ (by simp)),
      hp 3 2 e18 (lp _ _ _ _ (by simp)),
      hp 3 0 e19 (lp _ _ _ _ (by simp)),
      hw 0 3 e20 (lw _ _ _ _ (by simp)),
      hw 1 3 e21 (lw _ _ _ _ (by simp)),
      hw 2 3 e22 (lw _ _ _ _ (by simp)),
      fun hpos => hp 2 0 (e23 hpos) (lp _ _ _ _ (by simp [hpos])),
      fun hpos => hp 3 1 (e24 hpos) (lp _ _ _ _ (by simp [hpos]))⟩
  · rcases hsg r hr with ⟨s1, s2, s3, s4, s5, s6⟩
    have sp : ∀ a X b Y, _ → X4PopEdge a X b Y := fun _ _ _ _ h =>
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨r, hr, h⟩))))))))
    have sw : ∀ a X b Y, _ → X4WaitEdge a X b Y := fun _ _ _ _ h =>
      .inr (.inr (.inr (.inr ⟨r, hr, h⟩)))
    refine ⟨fun hpos => hw 2 1 (s1 hpos) (sw _ _ _ _ (by simp [hpos])),
      hp 1 0 s2 (sp _ _ _ _ (by simp)),
      hp 2 0 s3 (sp _ _ _ _ (by simp)),
      hp 0 1 s4 (sp _ _ _ _ (by simp)),
      hw 0 2 s5 (sw _ _ _ _ (by simp)),
      hw 1 0 s6 (sw _ _ _ _ (by simp))⟩

private theorem shiftTok_isPop {b : Vec4 Nat} {t : IoTok}
    (h : ∃ f i, t = .pop f i) : ∃ f i, shiftTok b t = .pop f i := by
  rcases h with ⟨f, i, rfl⟩
  exact ⟨f, b.get f + i, rfl⟩

private def isPopTok : IoTok → Bool
  | .pop _ _ => true
  | _ => false

private theorem isPopTok_iff {t : IoTok} (h : isPopTok t = true) : ∃ f i, t = .pop f i := by
  cases t with
  | pop f i => exact ⟨f, i, rfl⟩
  | _ => cases h

private theorem lad_isPop (r : Nat) (hr : r < 255) (cid : CoreId) (loc : Nat) (hloc : loc < x4R cid)
    (h0 : isPopTok ((ladTpl 0 cid)[loc]'(by rw [ladTpl_len]; exact hloc)) = true)
    (hk : x4LadStart cid r + loc < (x4Toks cid).length) :
    ∃ f i, (x4Toks cid)[x4LadStart cid r + loc]'hk = .pop f i := by
  rw [x4Toks_getElem_lad cid hr hloc hk]
  rcases isPopTok_iff h0 with ⟨f, i, hEq⟩
  have h1 := (ladTpl_pushPop_eq 0 (254 - r) cid loc (by rw [ladTpl_len]; exact hloc)
    (by rw [ladTpl_len]; exact hloc)).2.2 f i hEq
  exact ⟨f, (x4BaseLad r).get f + i, by rw [h1]; rfl⟩

/-- Every `X4PopEdge a (k + 1) b Y` has a `.pop` token at `(x4Toks a)[k]`. -/
theorem x4PopEdge_isPop {a b : CoreId} {k Y : Nat} (hk : k < (x4Toks a).length)
    (he : X4PopEdge a (k + 1) b Y) :
    ∃ f idx, (x4Toks a)[k]'hk = .pop f idx := by
  have hEq : ∀ {k' : Nat} (h : k = k'), (∃ f i, (x4Toks a)[k']'(h ▸ hk) = .pop f i) →
      ∃ f i, (x4Toks a)[k]'hk = .pop f i := by
    intro k' h hres
    subst h
    exact hres
  rcases he with ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
    ⟨r, hr, hL⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
    ⟨rfl, hX, rfl, rfl⟩ | ⟨r, hr, hS⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
    ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩
  · refine hEq (show k = 8 by omega) ?_
    rw [x4Toks_getElem_init 1 (k := 8) (by decide)]
    exact isPopTok_iff (by decide)
  · refine hEq (show k = x4LadStart 2 0 + 0 by simp [x4LadStart, x4L]; omega) ?_
    exact lad_isPop 0 (by omega) 2 0 (by decide) (by decide) _
  · refine hEq (show k = x4LadStart 3 0 + 0 by simp [x4LadStart, x4L]; omega) ?_
    exact lad_isPop 0 (by omega) 3 0 (by decide) (by decide) _
  · rcases hL with ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
      ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
      ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
      ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
      ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨_, rfl, hX, rfl, rfl⟩ |
      ⟨_, rfl, hX, rfl, rfl⟩
    · exact hEq (by omega) (lad_isPop r hr 0 16 (by decide) (by decide) _)
    · exact hEq (by omega) (lad_isPop r hr 1 16 (by decide) (by decide) _)
    · exact hEq (by omega) (lad_isPop r hr 3 16 (by decide) (by decide) _)
    · exact hEq (by omega) (lad_isPop r hr 0 18 (by decide) (by decide) _)
    · exact hEq (by omega) (lad_isPop r hr 2 17 (by decide) (by decide) _)
    · exact hEq (by omega) (lad_isPop r hr 3 33 (by decide) (by decide) _)
    · exact hEq (by omega) (lad_isPop r hr 2 40 (by decide) (by decide) _)
    · exact hEq (by omega) (lad_isPop r hr 1 58 (by decide) (by decide) _)
    · exact hEq (by omega) (lad_isPop r hr 3 43 (by decide) (by decide) _)
    · exact hEq (by omega) (lad_isPop r hr 3 58 (by decide) (by decide) _)
    · exact hEq (by omega) (lad_isPop r hr 0 59 (by decide) (by decide) _)
    · exact hEq (by omega) (lad_isPop r hr 3 69 (by decide) (by decide) _)
    · exact hEq (by omega) (lad_isPop r hr 3 82 (by decide) (by decide) _)
    · exact hEq (by omega) (lad_isPop r hr 3 86 (by decide) (by decide) _)
    · exact hEq (by omega) (lad_isPop r hr 2 0 (by decide) (by decide) _)
    · exact hEq (by omega) (lad_isPop r hr 3 0 (by decide) (by decide) _)
  · refine hEq (show k = x4FinStart 0 + 15 by omega) ?_
    rw [x4Toks_getElem_fin 0 (loc := 15) (by decide)]
    exact shiftTok_isPop (isPopTok_iff (by decide))
  · refine hEq (show k = x4FinStart 1 + 15 by omega) ?_
    rw [x4Toks_getElem_fin 1 (loc := 15) (by decide)]
    exact shiftTok_isPop (isPopTok_iff (by decide))
  · refine hEq (show k = x4FinStart 0 + 25 by omega) ?_
    rw [x4Toks_getElem_fin 0 (loc := 25) (by decide)]
    exact shiftTok_isPop (isPopTok_iff (by decide))
  · refine hEq (show k = x4FinStart 1 + 32 by omega) ?_
    rw [x4Toks_getElem_fin 1 (loc := 32) (by decide)]
    exact shiftTok_isPop (isPopTok_iff (by decide))
  · rcases hS with ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩
    · refine hEq (show k = x4SgPos 1 r + 0 by omega) ?_
      rw [x4Toks_getElem_sg 1 hr (by rw [sgRoundToks_len]; split <;> decide)]
      refine shiftTok_isPop ?_
      by_cases hr18 : r < 18
      · simp only [hr18, decide_true]; exact ⟨1, 0, rfl⟩
      · simp only [hr18, decide_false]; exact ⟨1, 0, rfl⟩
    · refine hEq (show k = x4SgPos 2 r + 6 by omega) ?_
      rw [x4Toks_getElem_sg 2 hr (by rw [sgRoundToks_len]; split <;> decide)]
      refine shiftTok_isPop ?_
      by_cases hr18 : r < 18
      · simp only [hr18, decide_true]; exact ⟨2, 0, rfl⟩
      · simp only [hr18, decide_false]; exact ⟨2, 0, rfl⟩
    · refine hEq (show k = x4SgPos 0 r + 8 by omega) ?_
      rw [x4Toks_getElem_sg 0 hr (by rw [sgRoundToks_len]; split <;> decide)]
      refine shiftTok_isPop ?_
      by_cases hr18 : r < 18
      · simp only [hr18, decide_true]; exact ⟨0, 0, rfl⟩
      · simp only [hr18, decide_false]; exact ⟨0, 0, rfl⟩
  · refine hEq (show k = x4LastStart 1 + 0 by omega) ?_
    rw [x4Toks_getElem_last 1 (loc := 0) (by decide)]
    exact shiftTok_isPop (isPopTok_iff (by decide))
  · refine hEq (show k = x4LastStart 2 + 0 by omega) ?_
    rw [x4Toks_getElem_last 2 (loc := 0) (by decide)]
    exact shiftTok_isPop (isPopTok_iff (by decide))
  · refine hEq (show k = x4LastStart 0 + 4 by omega) ?_
    rw [x4Toks_getElem_last 0 (loc := 4) (by decide)]
    exact shiftTok_isPop (isPopTok_iff (by decide))
  · refine hEq (show k = x4LastStart 0 + 12 by omega) ?_
    rw [x4Toks_getElem_last 0 (loc := 12) (by decide)]
    exact shiftTok_isPop (isPopTok_iff (by decide))

/-- Every `X4WaitEdge a (k + 1) b Y` has an `.evWait` token at `(x4Toks a)[k]`. -/
theorem x4WaitEdge_isWait {a b : CoreId} {k Y : Nat} (hk : k < (x4Toks a).length)
    (he : X4WaitEdge a (k + 1) b Y) :
    ∃ m, (x4Toks a)[k]'hk = .evWait m := by
  have hEq : ∀ {k' : Nat} (h : k = k'), (∃ m, (x4Toks a)[k']'(h ▸ hk) = .evWait m) →
      ∃ m, (x4Toks a)[k]'hk = .evWait m := by
    intro k' h hres; subst h; exact hres
  rcases he with ⟨rfl, hX, rfl, rfl⟩ | ⟨r, hr, hL⟩ | ⟨rfl, hX, rfl, rfl⟩ |
    ⟨rfl, hX, rfl, rfl⟩ | ⟨r, hr, hS⟩
  · refine hEq (show k = 0 by omega) ?_
    rw [x4Toks_getElem_init 1 (k := 0) (by decide)]
    exact ⟨1#32, by decide⟩
  · rcases hL with ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
      ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
      ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩
    · refine hEq (show k = x4LadStart 1 r + 17 by omega) ?_
      rw [x4Toks_getElem_lad 1 hr (by decide)]
      exact ⟨c1CswapWaitMask (254 - r), rfl⟩
    · refine hEq (show k = x4LadStart 3 r + 17 by omega) ?_
      rw [x4Toks_getElem_lad 3 hr (by decide)]
      exact ⟨c3CswapWaitMask (254 - r), rfl⟩
    · refine hEq (show k = x4LadStart 0 r + 34 by omega) ?_
      rw [x4Toks_getElem_lad 0 hr (by decide)]
      exact ⟨c0X3WaitMask (254 - r), rfl⟩
    · refine hEq (show k = x4LadStart 1 r + 34 by omega) ?_
      rw [x4Toks_getElem_lad 1 hr (by decide)]
      exact ⟨c1X3WaitMask (254 - r), rfl⟩
    · refine hEq (show k = x4LadStart 2 r + 41 by omega) ?_
      rw [x4Toks_getElem_lad 2 hr (by decide)]
      exact ⟨c2AaWaitMask (254 - r), rfl⟩
    · refine hEq (show k = x4LadStart 0 r + 73 by simp [x4LadStart, x4R] at hX ⊢; omega) ?_
      rw [x4Toks_getElem_lad 0 hr (by decide)]
      exact ⟨c0BarWaitMask (254 - r), rfl⟩
    · refine hEq (show k = x4LadStart 1 r + 60 by simp [x4LadStart, x4R] at hX ⊢; omega) ?_
      rw [x4Toks_getElem_lad 1 hr (by decide)]
      exact ⟨c1BarWaitMask (254 - r), rfl⟩
    · refine hEq (show k = x4LadStart 2 r + 72 by simp [x4LadStart, x4R] at hX ⊢; omega) ?_
      rw [x4Toks_getElem_lad 2 hr (by decide)]
      exact ⟨c2BarWaitMask (254 - r), rfl⟩
  · refine hEq (show k = x4FinStart 1 + 16 by omega) ?_
    rw [x4Toks_getElem_fin 1 (loc := 16) (by decide)]
    exact ⟨1024#32, rfl⟩
  · refine hEq (show k = x4SgPos 2 0 + 0 by simp [x4SgPos]; omega) ?_
    rw [x4Toks_getElem_sg 2 (r := 0) (by omega) (by rw [sgRoundToks_len]; decide)]
    exact ⟨256#32, rfl⟩
  · rcases hS with ⟨_, rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩
    · refine hEq (show k = x4SgPos 2 r + 0 by omega) ?_
      rw [x4Toks_getElem_sg 2 hr (by rw [sgRoundToks_len]; split <;> decide)]
      exact ⟨256#32, by by_cases hr18 : r < 18 <;> simp [sgTpl, shiftTok]⟩
    · refine hEq (show k = x4SgPos 0 r + 9 by omega) ?_
      rw [x4Toks_getElem_sg 0 hr (by rw [sgRoundToks_len]; split <;> decide)]
      exact ⟨512#32, by by_cases hr18 : r < 18 <;> simp [sgTpl, shiftTok]⟩
    · refine hEq (show k = x4SgPos 1 r + 5 by omega) ?_
      rw [x4Toks_getElem_sg 1 hr (by rw [sgRoundToks_len]; split <;> decide)]
      exact ⟨128#32, by by_cases hr18 : r < 18 <;> simp [hr18, sgTpl, shiftTok]⟩

/-! ## 3. Useful Causal Consequences -/

theorem x4Causal_lad_ge3_of_c0 {q : Vec4 Nat} (hc : X4Causal q) {r : Nat} (hr : r < 255)
    (h : x4LadStart 0 (r + 1) ≤ q.e0) : x4LadStart 3 (r + 1) ≤ q.e3 :=
  (hc.2.2.2.2.1 r hr).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h

theorem x4Causal_lad_ge3_of_c1 {q : Vec4 Nat} (hc : X4Causal q) {r : Nat} (hr : r < 255)
    (h : x4LadStart 1 (r + 1) ≤ q.e1) : x4LadStart 3 (r + 1) ≤ q.e3 :=
  (hc.2.2.2.2.1 r hr).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h

theorem x4Causal_lad_ge3_of_c2 {q : Vec4 Nat} (hc : X4Causal q) {r : Nat} (hr : r < 255)
    (h : x4LadStart 2 (r + 1) ≤ q.e2) : x4LadStart 3 (r + 1) ≤ q.e3 :=
  (hc.2.2.2.2.1 r hr).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h

theorem x4Causal_lad_c3_to_all {q : Vec4 Nat} (hc : X4Causal q) {r : Nat} (hr : r < 255)
    (h : x4LadStart 3 (r + 1) ≤ q.e3) :
    x4LadStart 0 r + 73 ≤ q.e0 ∧ x4LadStart 1 r + 60 ≤ q.e1 ∧ x4LadStart 2 r + 72 ≤ q.e2 := by
  have hL := hc.2.2.2.2.1 r hr
  have h87 : x4LadStart 3 r + 87 ≤ q.e3 := by simp [x4LadStart, x4R] at h ⊢; omega
  have h0 : x4LadStart 0 r + 73 ≤ q.e0 := hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h87
  have h2 : x4LadStart 2 r + 72 ≤ q.e2 := hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
  have h2_57 : x4LadStart 2 r + 57 ≤ q.e2 := hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
  have h1 : x4LadStart 1 r + 60 ≤ q.e1 := hL.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
  exact ⟨h0, h1, h2⟩

theorem x4Causal_fin_ge_c3 {q : Vec4 Nat} (hc : X4Causal q)
    (h : x4FinStart 0 + 26 ≤ q.e0) : x4TotLen 3 ≤ q.e3 := by
  have h1 := hc.2.2.2.2.2.2.2.2.1 h
  have h3 := hc.2.2.2.2.2.2.1 (by omega)
  have hEq : x4TotLen 3 = x4FinStart 3 + 16 := by decide
  rw [hEq]
  exact h3

theorem x4Causal_sgStart_c0_to_all {q : Vec4 Nat} (hc : X4Causal q)
    (h : x4SgStart 0 ≤ q.e0) :
    x4FinStart 1 + 25 ≤ q.e1 ∧ x4FinStart 2 + 15 ≤ q.e2 ∧ x4TotLen 3 ≤ q.e3 := by
  have h0_26 : x4FinStart 0 + 26 ≤ q.e0 := by simp [x4SgStart, x4FinLen] at h ⊢; omega
  exact ⟨hc.2.2.2.2.2.2.2.2.1 h0_26, hc.2.2.2.2.2.1 (by omega), x4Causal_fin_ge_c3 hc h0_26⟩

theorem x4Causal_sgStart_c1_to_c0 {q : Vec4 Nat} (hc : X4Causal q)
    (h : x4SgStart 1 ≤ q.e1) : x4SgStart 0 ≤ q.e0 := by
  have h33 : x4FinStart 1 + 33 ≤ q.e1 := by simp [x4SgStart, x4FinLen] at h ⊢; omega
  simpa [x4SgStart, x4FinLen] using hc.2.2.2.2.2.2.2.2.2.1 h33

/-! ## 4. Event-Wait Causal Edge Discharge (`x4Causal_evWait`) -/

theorem lad_e3_div {e3 r : Nat}
    (hlo : x4LadStart 3 r ≤ e3) (hhi : e3 < x4LadStart 3 (r + 1)) :
    (e3 - 8) / 89 = r ∧ (e3 - 8) % 89 = e3 - x4LadStart 3 r := by
  simp only [x4LadStart, x4L, x4R] at hlo hhi ⊢
  constructor <;> omega

theorem fin3_ge_lad {r : Nat} (hr : r < 255) : x4LadStart 3 (r + 1) ≤ x4FinStart 3 := by
  simp only [x4FinStart, x4LadStart, x4L, x4R]; omega

theorem lad_e3_ge8 {r : Nat} : 8 ≤ x4LadStart 3 r := by
  simp only [x4LadStart, x4L, x4R]; omega

theorem x4Causal_lad_c3_59_to_c1 {q : Vec4 Nat} (hc : X4Causal q) {r : Nat} (hr : r < 255)
    (h : x4LadStart 3 r + 59 ≤ q.e3) : x4LadStart 1 r + 60 ≤ q.e1 := by
  have hL := hc.2.2.2.2.1 r hr
  have h2 := hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h
  exact hL.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)

theorem x4Causal_lad_c3_87_to_c0 {q : Vec4 Nat} (hc : X4Causal q) {r : Nat} (hr : r < 255)
    (h : x4LadStart 3 r + 87 ≤ q.e3) : x4LadStart 0 r + 73 ≤ q.e0 :=
  (hc.2.2.2.2.1 r hr).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h

private theorem x4Toks_lad_evWait_c1_17 {r : Nat} (hr : r < 255)
    (hk : x4LadStart 1 r + 17 < (x4Toks 1).length) :
    (x4Toks 1)[x4LadStart 1 r + 17]'hk = .evWait (c1CswapWaitMask (254 - r)) := by
  rw [x4Toks_getElem_lad 1 hr (by decide)]; rfl

private theorem x4Toks_lad_evWait_c3_17 {r : Nat} (hr : r < 255)
    (hk : x4LadStart 3 r + 17 < (x4Toks 3).length) :
    (x4Toks 3)[x4LadStart 3 r + 17]'hk = .evWait (c3CswapWaitMask (254 - r)) := by
  rw [x4Toks_getElem_lad 3 hr (by decide)]; rfl

private theorem x4Toks_lad_evWait_c0_34 {r : Nat} (hr : r < 255)
    (hk : x4LadStart 0 r + 34 < (x4Toks 0).length) :
    (x4Toks 0)[x4LadStart 0 r + 34]'hk = .evWait (c0X3WaitMask (254 - r)) := by
  rw [x4Toks_getElem_lad 0 hr (by decide)]; rfl

private theorem x4Toks_lad_evWait_c1_34 {r : Nat} (hr : r < 255)
    (hk : x4LadStart 1 r + 34 < (x4Toks 1).length) :
    (x4Toks 1)[x4LadStart 1 r + 34]'hk = .evWait (c1X3WaitMask (254 - r)) := by
  rw [x4Toks_getElem_lad 1 hr (by decide)]; rfl

private theorem x4Toks_lad_evWait_c2_41 {r : Nat} (hr : r < 255)
    (hk : x4LadStart 2 r + 41 < (x4Toks 2).length) :
    (x4Toks 2)[x4LadStart 2 r + 41]'hk = .evWait (c2AaWaitMask (254 - r)) := by
  rw [x4Toks_getElem_lad 2 hr (by decide)]; rfl

private theorem x4Toks_lad_evWait_c0_73 {r : Nat} (hr : r < 255)
    (hk : x4LadStart 0 r + 73 < (x4Toks 0).length) :
    (x4Toks 0)[x4LadStart 0 r + 73]'hk = .evWait (c0BarWaitMask (254 - r)) := by
  rw [x4Toks_getElem_lad 0 hr (by decide)]; rfl

private theorem x4Toks_lad_evWait_c1_60 {r : Nat} (hr : r < 255)
    (hk : x4LadStart 1 r + 60 < (x4Toks 1).length) :
    (x4Toks 1)[x4LadStart 1 r + 60]'hk = .evWait (c1BarWaitMask (254 - r)) := by
  rw [x4Toks_getElem_lad 1 hr (by decide)]; rfl

private theorem x4Toks_lad_evWait_c2_72 {r : Nat} (hr : r < 255)
    (hk : x4LadStart 2 r + 72 < (x4Toks 2).length) :
    (x4Toks 2)[x4LadStart 2 r + 72]'hk = .evWait (c2BarWaitMask (254 - r)) := by
  rw [x4Toks_getElem_lad 2 hr (by decide)]; rfl

private theorem x4Causal_evWait_lad {q : Vec4 Nat} {ev : BitVec 24} {cid : CoreId}
    (hc : X4Causal q) (hev : ∀ b, b < 11 → ev.getLsbD b = x4EvBit q b)
    (hk : q.get cid < (x4Toks cid).length)
    {mask : BitVec 32} (htok : (x4Toks cid)[q.get cid]'hk = .evWait mask)
    (hwait : (mask &&& ev.zeroExtend 32) ≠ 0#32)
    {r : Nat} (hr : r < 255) {b : CoreId} {Y : Nat}
    (hL : (cid = 1 ∧ q.get cid + 1 = x4LadStart 1 r + 18 ∧ b = 0 ∧ Y = x4LadStart 0 r + 18) ∨
      (cid = 3 ∧ q.get cid + 1 = x4LadStart 3 r + 18 ∧ b = 0 ∧ Y = x4LadStart 0 r + 18) ∨
      (cid = 0 ∧ q.get cid + 1 = x4LadStart 0 r + 35 ∧ b = 3 ∧ Y = x4LadStart 3 r + 35) ∨
      (cid = 1 ∧ q.get cid + 1 = x4LadStart 1 r + 35 ∧ b = 3 ∧ Y = x4LadStart 3 r + 35) ∨
      (cid = 2 ∧ q.get cid + 1 = x4LadStart 2 r + 42 ∧ b = 1 ∧ Y = x4LadStart 1 r + 60) ∨
      (cid = 0 ∧ q.get cid + 1 = x4LadStart 0 (r + 1) ∧ b = 3 ∧ Y = x4LadStart 3 (r + 1)) ∨
      (cid = 1 ∧ q.get cid + 1 = x4LadStart 1 (r + 1) ∧ b = 3 ∧ Y = x4LadStart 3 (r + 1)) ∨
      (cid = 2 ∧ q.get cid + 1 = x4LadStart 2 (r + 1) ∧ b = 3 ∧ Y = x4LadStart 3 (r + 1))) :
    Y ≤ q.get b := by
  have hbit : ∀ k, k < 11 → mask = 1#32 <<< k → x4EvBit q k = true := fun k hk11 hm => by
    rw [← hev k hk11]
    exact evWait_bit_of_val (by omega) hm hwait
  have hMaskAt : ∀ {k' : Nat} (hq : q.get cid = k') {m : BitVec 32},
      (x4Toks cid)[k']'(hq ▸ hk) = .evWait m → mask = m := by
    intro k' hq m hm
    have h1 : (x4Toks cid)[k']'(hq ▸ hk) = .evWait mask := by simpa only [hq] using htok
    exact IoTok.evWait.inj (h1.symm.trans hm)
  have hpar : (254 - r) % 2 = r % 2 := by omega
  have hL' := hc.2.2.2.2.1 r hr
  have hfin3 := fin3_ge_lad hr
  rcases hL with ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
    ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
    ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩
  -- 2a. C1 loc 17: c1CswapWaitMask
  · have hq : q.get 1 = x4LadStart 1 r + 17 := by omega
    have hq1 : q.e1 = x4LadStart 1 r + 17 := by simpa [Vec4.get] using hq
    have hm := hMaskAt hq (x4Toks_lad_evWait_c1_17 hr _)
    have he3lo : x4LadStart 3 r + 16 ≤ q.e3 := hL'.2.1 (by omega)
    by_cases he3hi : x4LadStart 3 r + 87 ≤ q.e3
    · have := hL'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 he3hi
      simp only [Vec4.get]
      omega
    · have hlt : q.e3 < x4LadStart 3 (r + 1) := by
        simp [x4LadStart, x4R] at he3hi ⊢
        omega
      have ⟨hdiv, _⟩ := lad_e3_div (by omega) hlt
      have hltF : q.e3 < x4FinStart 3 := by omega
      have hge8 : ¬(q.e3 < 8) := by have := lad_e3_ge8 (r := r); omega
      by_cases hev0 : r % 2 = 0
      · have hb := hbit 7 (by omega) (by rw [hm, c1CswapWaitMask, hpar, hev0]; decide)
        simp only [x4EvBit, hge8, hltF, ↓reduceIte, hdiv, hev0] at hb
        rcases of_decide_eq_true hb with ⟨_, h0⟩ | ⟨habs, _⟩
        · exact h0
        · omega
      · have hodd : r % 2 = 1 := by omega
        have hb := hbit 8 (by omega)
          (by rw [hm, c1CswapWaitMask, hpar, ite_eq_right (fun h => absurd h (by omega))]; decide)
        simp only [x4EvBit, hge8, hltF, ↓reduceIte, hdiv, hodd] at hb
        rcases of_decide_eq_true hb with ⟨_, h0⟩ | ⟨habs, _⟩
        · exact h0
        · omega
  -- 2b. C3 loc 17: c3CswapWaitMask
  · have hq : q.get 3 = x4LadStart 3 r + 17 := by omega
    have hq3 : q.e3 = x4LadStart 3 r + 17 := by simpa [Vec4.get] using hq
    have hm := hMaskAt hq (x4Toks_lad_evWait_c3_17 hr _)
    have hlt : q.e3 < x4LadStart 3 (r + 1) := by
      simp [x4LadStart, x4R] at hq3 ⊢
      omega
    have ⟨hdiv, _⟩ := lad_e3_div (by omega) hlt
    have hltF : q.e3 < x4FinStart 3 := by omega
    have hge8 : ¬(q.e3 < 8) := by have := lad_e3_ge8 (r := r); omega
    by_cases hev0 : r % 2 = 0
    · have hb := hbit 7 (by omega) (by rw [hm, c3CswapWaitMask, hpar, hev0]; decide)
      simp only [x4EvBit, hge8, hltF, ↓reduceIte, hdiv, hev0] at hb
      rcases of_decide_eq_true hb with ⟨_, h0⟩ | ⟨habs, _⟩
      · exact h0
      · omega
    · have hodd : r % 2 = 1 := by omega
      have hb := hbit 8 (by omega)
        (by rw [hm, c3CswapWaitMask, hpar, ite_eq_right (fun h => absurd h (by omega))]; decide)
      simp only [x4EvBit, hge8, hltF, ↓reduceIte, hdiv, hodd] at hb
      rcases of_decide_eq_true hb with ⟨_, h0⟩ | ⟨habs, _⟩
      · exact h0
      · omega
  -- 2c. C0 loc 34: c0X3WaitMask
  · have hq : q.get 0 = x4LadStart 0 r + 34 := by omega
    have hq0 : q.e0 = x4LadStart 0 r + 34 := by simpa [Vec4.get] using hq
    have hm := hMaskAt hq (x4Toks_lad_evWait_c0_34 hr _)
    have he1 : x4LadStart 1 r + 19 ≤ q.e1 := hL'.2.2.2.2.2.1 (by omega)
    have he3lo : x4LadStart 3 r + 16 ≤ q.e3 := hL'.2.1 (by omega)
    by_cases he3hi : x4LadStart 3 (r + 1) ≤ q.e3
    · simp [x4LadStart, x4R, Vec4.get] at he3hi ⊢
      omega
    · have ⟨hdiv, hmod⟩ := lad_e3_div (e3 := q.e3) (r := r) (by omega) (by omega)
      have hltF : ¬(x4FinStart 3 ≤ q.e3) := by omega
      have hge8 : ¬(q.e3 < 8) := by have := lad_e3_ge8 (r := r); omega
      by_cases hev0 : r % 2 = 0
      · have hb := hbit 3 (by omega) (by rw [hm, c0X3WaitMask, hpar, hev0]; decide)
        simp only [x4EvBit, hge8, hltF, ↓reduceIte, hdiv, hmod, hev0] at hb
        rcases of_decide_eq_true hb with ⟨_, h0⟩ | ⟨habs, _⟩
        · simp only [Vec4.get]; omega
        · omega
      · have hodd : r % 2 = 1 := by omega
        have hb := hbit 4 (by omega)
          (by rw [hm, c0X3WaitMask, hpar, ite_eq_right (fun h => absurd h (by omega))]; decide)
        simp only [x4EvBit, hge8, hltF, ↓reduceIte, hdiv, hmod, hodd] at hb
        rcases of_decide_eq_true hb with ⟨_, h0⟩ | ⟨habs, _⟩
        · simp only [Vec4.get]; omega
        · omega
  -- 2d. C1 loc 34: c1X3WaitMask
  · have hq : q.get 1 = x4LadStart 1 r + 34 := by omega
    have hq1 : q.e1 = x4LadStart 1 r + 34 := by simpa [Vec4.get] using hq
    have hm := hMaskAt hq (x4Toks_lad_evWait_c1_34 hr _)
    have he3lo : x4LadStart 3 r + 16 ≤ q.e3 := hL'.2.1 (by omega)
    by_cases he3hi : x4LadStart 3 (r + 1) ≤ q.e3
    · simp [x4LadStart, x4R, Vec4.get] at he3hi ⊢
      omega
    · have ⟨hdiv, hmod⟩ := lad_e3_div (e3 := q.e3) (r := r) (by omega) (by omega)
      have hltF : ¬(x4FinStart 3 ≤ q.e3) := by omega
      have hge8 : ¬(q.e3 < 8) := by have := lad_e3_ge8 (r := r); omega
      by_cases hev0 : r % 2 = 0
      · have hb := hbit 3 (by omega) (by rw [hm, c1X3WaitMask, hpar, hev0]; decide)
        simp only [x4EvBit, hge8, hltF, ↓reduceIte, hdiv, hmod, hev0] at hb
        rcases of_decide_eq_true hb with ⟨_, h0⟩ | ⟨habs, _⟩
        · simp only [Vec4.get]; omega
        · omega
      · have hodd : r % 2 = 1 := by omega
        have hb := hbit 4 (by omega)
          (by rw [hm, c1X3WaitMask, hpar, ite_eq_right (fun h => absurd h (by omega))]; decide)
        simp only [x4EvBit, hge8, hltF, ↓reduceIte, hdiv, hmod, hodd] at hb
        rcases of_decide_eq_true hb with ⟨_, h0⟩ | ⟨habs, _⟩
        · simp only [Vec4.get]; omega
        · omega
  -- 2e. C2 loc 41: c2AaWaitMask
  · have hq : q.get 2 = x4LadStart 2 r + 41 := by omega
    have hq2 : q.e2 = x4LadStart 2 r + 41 := by simpa [Vec4.get] using hq
    have hm := hMaskAt hq (x4Toks_lad_evWait_c2_41 hr _)
    have he3lo : x4LadStart 3 r + 19 ≤ q.e3 := hL'.2.2.2.2.2.2.1 (by omega)
    have he3hi : q.e3 < x4LadStart 3 (r + 1) := by
      refine Classical.byContradiction fun hge => ?_
      have h59 : x4LadStart 3 r + 59 ≤ q.e3 := by simp [x4LadStart, x4R] at hge ⊢; omega
      have h57 := hL'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h59
      omega
    have ⟨hdiv, _⟩ := lad_e3_div (by omega) he3hi
    have hltF : ¬(x4FinStart 3 ≤ q.e3) := by omega
    have hge8 : ¬(q.e3 < 8) := by have := lad_e3_ge8 (r := r); omega
    by_cases hev0 : r % 2 = 0
    · have hb := hbit 5 (by omega) (by rw [hm, c2AaWaitMask, hpar, hev0]; decide)
      simp only [x4EvBit, hge8, hltF, ↓reduceIte, hdiv, hev0] at hb
      rcases of_decide_eq_true hb with ⟨_, h0⟩ | ⟨habs, _⟩
      · exact h0
      · omega
    · have hodd : r % 2 = 1 := by omega
      have hb := hbit 6 (by omega)
        (by rw [hm, c2AaWaitMask, hpar, ite_eq_right (fun h => absurd h (by omega))]; decide)
      simp only [x4EvBit, hge8, hltF, ↓reduceIte, hdiv, hodd] at hb
      rcases of_decide_eq_true hb with ⟨_, h0⟩ | ⟨habs, _⟩
      · exact h0
      · omega
  -- 2f. C0 loc 73: c0BarWaitMask
  · have hq : q.get 0 = x4LadStart 0 r + 73 := by simp [x4LadStart, x4R] at hX ⊢; omega
    have hq0 : q.e0 = x4LadStart 0 r + 73 := by simpa [Vec4.get] using hq
    have hm := hMaskAt hq (x4Toks_lad_evWait_c0_73 hr _)
    have he3lo : x4LadStart 3 r + 63 ≤ q.e3 :=
      hL'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
    refine Classical.byContradiction fun hlt => ?_
    simp only [Vec4.get] at hlt
    have ⟨hdiv, _⟩ := lad_e3_div (e3 := q.e3) (r := r) (by omega) (by omega)
    have hltF : ¬(x4FinStart 3 ≤ q.e3) := by omega
    have hge8 : ¬(q.e3 < 8) := by have := lad_e3_ge8 (r := r); omega
    by_cases hev0 : r % 2 = 0
    · have hb := hbit 1 (by omega) (by rw [hm, c0BarWaitMask, hpar, hev0]; decide)
      simp only [x4EvBit, hge8, hltF, ↓reduceIte, hdiv, hev0] at hb
      have := of_decide_eq_true hb
      omega
    · have hodd : r % 2 = 1 := by omega
      have hb := hbit 2 (by omega)
        (by rw [hm, c0BarWaitMask, hpar, ite_eq_right (fun h => absurd h (by omega))]; decide)
      simp only [x4EvBit, hge8, hltF, ↓reduceIte, hdiv, hodd] at hb
      have := of_decide_eq_true hb
      omega
  -- 2g. C1 loc 60: c1BarWaitMask
  · have hq : q.get 1 = x4LadStart 1 r + 60 := by simp [x4LadStart, x4R] at hX ⊢; omega
    have hq1 : q.e1 = x4LadStart 1 r + 60 := by simpa [Vec4.get] using hq
    have hm := hMaskAt hq (x4Toks_lad_evWait_c1_60 hr _)
    have he3lo : x4LadStart 3 r + 35 ≤ q.e3 := hL'.2.2.2.2.2.2.2.2.2.1 (by omega)
    refine Classical.byContradiction fun hlt => ?_
    simp only [Vec4.get] at hlt
    have ⟨hdiv, _⟩ := lad_e3_div (e3 := q.e3) (r := r) (by omega) (by omega)
    have hltF : ¬(x4FinStart 3 ≤ q.e3) := by omega
    have hge8 : ¬(q.e3 < 8) := by have := lad_e3_ge8 (r := r); omega
    by_cases hev0 : r % 2 = 0
    · have hb := hbit 1 (by omega) (by rw [hm, c1BarWaitMask, hpar, hev0]; decide)
      simp only [x4EvBit, hge8, hltF, ↓reduceIte, hdiv, hev0] at hb
      have := of_decide_eq_true hb
      omega
    · have hodd : r % 2 = 1 := by omega
      have hb := hbit 2 (by omega)
        (by rw [hm, c1BarWaitMask, hpar, ite_eq_right (fun h => absurd h (by omega))]; decide)
      simp only [x4EvBit, hge8, hltF, ↓reduceIte, hdiv, hodd] at hb
      have := of_decide_eq_true hb
      omega
  -- 2h. C2 loc 72: c2BarWaitMask
  · have hq : q.get 2 = x4LadStart 2 r + 72 := by simp [x4LadStart, x4R] at hX ⊢; omega
    have hq2 : q.e2 = x4LadStart 2 r + 72 := by simpa [Vec4.get] using hq
    have hm := hMaskAt hq (x4Toks_lad_evWait_c2_72 hr _)
    have he3lo : x4LadStart 3 r + 19 ≤ q.e3 := hL'.2.2.2.2.2.2.1 (by omega)
    refine Classical.byContradiction fun hlt => ?_
    simp only [Vec4.get] at hlt
    have ⟨hdiv, _⟩ := lad_e3_div (e3 := q.e3) (r := r) (by omega) (by omega)
    have hltF : ¬(x4FinStart 3 ≤ q.e3) := by omega
    have hge8 : ¬(q.e3 < 8) := by have := lad_e3_ge8 (r := r); omega
    by_cases hev0 : r % 2 = 0
    · have hb := hbit 1 (by omega) (by rw [hm, c2BarWaitMask, hpar, hev0]; decide)
      simp only [x4EvBit, hge8, hltF, ↓reduceIte, hdiv, hev0] at hb
      have := of_decide_eq_true hb
      omega
    · have hodd : r % 2 = 1 := by omega
      have hb := hbit 2 (by omega)
        (by rw [hm, c2BarWaitMask, hpar, ite_eq_right (fun h => absurd h (by omega))]; decide)
      simp only [x4EvBit, hge8, hltF, ↓reduceIte, hdiv, hodd] at hb
      have := of_decide_eq_true hb
      omega

private theorem x4Toks_sg_evWait {cid : CoreId} {r loc : Nat} (hr : r < 19)
    (hloc : loc < (sgRoundToks r cid).length) {k : Nat} (heq : k = x4SgPos cid r + loc)
    (hk : k < (x4Toks cid).length) {m : BitVec 32}
    (hm : ∀ b, (sgTpl b cid).getD loc .halt = .evWait m) :
    (x4Toks cid)[k]'hk = .evWait m := by
  have h1 := x4Toks_getElem_sg cid hr hloc (heq ▸ hk)
  have hlt : loc < (sgTpl (decide (r < 18)) cid).length := by
    have := sgRoundToks_eq_shift r cid
    rw [this, List.length_map] at hloc
    exact hloc
  have h2 : (sgTpl (decide (r < 18)) cid)[loc]'hlt = .evWait m := by
    have hget := hm (decide (r < 18))
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at hget
  have h3 : (x4Toks cid)[k]'hk = (x4Toks cid)[x4SgPos cid r + loc]'(heq ▸ hk) := by
    subst heq
    rfl
  rw [h3, h1, h2]
  rfl

private theorem sg_div_lt_bound {a s d r m : Nat} (hlt : r < min m ((a - s) / d)) (hd : 0 < d) :
    s + d * r + d ≤ a := by
  have h1 : r < (a - s) / d := Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _)
  have h2 : d * (r + 1) ≤ a - s := by
    have := Nat.mul_le_mul_left d (Nat.succ_le_of_lt h1)
    exact Nat.le_trans this (Nat.mul_div_le (a - s) d)
  rw [Nat.mul_succ] at h2
  omega

private theorem sg_div_ge_bound {a s d r : Nat} (hge : s ≤ a)
    (hlt : r < (a - s) / d + if d - 2 ≤ (a - s) % d then 1 else 0) (hd : 2 ≤ d) :
    s + d * r + (d - 2) ≤ a := by
  have hdm := Nat.div_add_mod (a - s) d
  by_cases hm : d - 2 ≤ (a - s) % d
  · simp only [hm, ↓reduceIte] at hlt
    have hle : r ≤ (a - s) / d := by omega
    have := Nat.mul_le_mul_left d hle
    omega
  · simp only [hm, ↓reduceIte, Nat.add_zero] at hlt
    have hle : r + 1 ≤ (a - s) / d := hlt
    have := Nat.mul_le_mul_left d hle
    rw [Nat.mul_succ] at this
    omega

private theorem x4Causal_evWait_sg5c {q : Vec4 Nat} {ev : BitVec 24}
    (hc : X4Causal q) (hev : ∀ b, b < 11 → ev.getLsbD b = x4EvBit q b)
    (hk : q.get 1 < (x4Toks 1).length)
    {mask : BitVec 32} (htok : (x4Toks 1)[q.get 1]'hk = .evWait mask)
    (hwait : (mask &&& ev.zeroExtend 32) ≠ 0#32)
    {r : Nat} (hr : r < 19) (hX : q.get 1 + 1 = x4SgPos 1 r + 6) :
    x4SgPos 0 r + 13 ≤ q.get 0 := by
  have hq : q.get 1 = x4SgPos 1 r + 5 := by omega
  have hm : mask = 128#32 := IoTok.evWait.inj (htok.symm.trans
    (x4Toks_sg_evWait (cid := 1) hr (by rw [sgRoundToks_len]; split <;> decide) hq hk
      fun b => by cases b <;> rfl))
  have hb : x4EvBit q 7 = true := by
    rw [← hev 7 (by omega)]
    exact evWait_bit_of_val (by omega) (by rw [hm]; decide) hwait
  have h1ge : x4SgStart 1 ≤ q.e1 := by simp [Vec4.get, x4SgPos] at hq; omega
  have h0ge : x4SgStart 0 ≤ q.e0 := x4Causal_sgStart_c1_to_c0 hc h1ge
  have h3ge : x4TotLen 3 ≤ q.e3 := (x4Causal_sgStart_c0_to_all hc h0ge).2.2
  have htot3 : x4TotLen 3 = x4FinStart 3 + 16 := by
    simp only [x4TotLen, x4LastStart, x4LastLen, x4SgStart, x4FinStart, x4FinLen, x4LadStart,
      x4L, x4R]
  rw [htot3] at h3ge
  have hge8 : ¬(q.e3 < 8) := by simp [x4FinStart, x4LadStart, x4L, x4R] at h3ge; omega
  have hltF : ¬(q.e3 < x4FinStart 3) := by omega
  have hlt0 : ¬(q.e0 < x4SgStart 0) := by omega
  have hq1 : q.e1 = x4SgStart 1 + 12 * r + 5 := by simp [Vec4.get, x4SgPos, x4SgR] at hq; omega
  have hlt1 : ¬(q.e1 < x4SgStart 1) := by omega
  have hltL : ¬(x4LastStart 1 ≤ q.e1) := by
    simp [x4LastStart, x4SgStart, x4FinStart, x4LadStart, x4L, x4R, x4FinLen] at hq1 ⊢; omega
  have hdiv1 : (q.e1 - x4SgStart 1) / 12 = r := by omega
  have hmod1 : (q.e1 - x4SgStart 1) % 12 = 5 := by omega
  simp only [x4EvBit, hge8, hltF, hlt0, hlt1, hltL, ↓reduceIte, hdiv1, hmod1,
    show ¬(7 ≤ 5) by decide, Nat.add_zero] at hb
  have hlt := of_decide_eq_true hb
  change x4SgPos 0 r + 13 ≤ q.e0
  simp only [x4SgPos, x4SgR, fid0_val]
  exact sg_div_lt_bound hlt (by decide)

/-- Every `.evWait` edge in `X4WaitEdge` is satisfied whenever the waited event bit holds. -/
theorem x4Causal_evWait {q : Vec4 Nat} {ev : BitVec 24} {cid : CoreId}
    (hinv : X4OrdInv q ev) (hk : q.get cid < (x4Toks cid).length)
    {mask : BitVec 32} (htok : (x4Toks cid)[q.get cid]'hk = .evWait mask)
    (hwait : (mask &&& ev.zeroExtend 32) ≠ 0#32)
    {b : CoreId} {Y : Nat} (he : X4WaitEdge cid (q.get cid + 1) b Y) :
    Y ≤ q.get b := by
  rcases hinv with ⟨_, hc, hev⟩
  have hbit : ∀ k, k < 11 → mask = 1#32 <<< k → x4EvBit q k = true := fun k hk11 hm => by
    rw [← hev k hk11]
    exact evWait_bit_of_val (by omega) hm hwait
  have hMaskAt : ∀ {k' : Nat} (hq : q.get cid = k') {m : BitVec 32},
      (x4Toks cid)[k']'(hq ▸ hk) = .evWait m → mask = m := by
    intro k' hq m hm
    have h1 : (x4Toks cid)[k']'(hq ▸ hk) = .evWait mask := by simpa only [hq] using htok
    exact IoTok.evWait.inj (h1.symm.trans hm)
  rcases he with ⟨rfl, hX, rfl, rfl⟩ | ⟨r, hr, hL⟩ | ⟨rfl, hX, rfl, rfl⟩ |
    ⟨rfl, hX, rfl, rfl⟩ | ⟨r, hr, hS⟩
  -- 1. Init C1 loc 0: evWait 1#32 (bit 0)
  · have hq : q.get 1 = 0 := by omega
    have hm := hMaskAt hq (by rw [x4Toks_getElem_init 1 (by decide)]; rfl)
    have h0 := hbit 0 (by omega) (by rw [hm]; decide)
    simpa [x4EvBit, Vec4.get] using h0
  -- 2. Ladder round r < 255 (8 wait edges)
  · exact x4Causal_evWait_lad hc hev hk htok hwait hr hL
  -- 3. Fin C1 loc 16: evWait 1024#32 (bit 10)
  · have hq : q.get 1 = x4FinStart 1 + 16 := by omega
    have hm := hMaskAt hq (by rw [x4Toks_getElem_fin 1 (by decide)]; rfl)
    have hb := hbit 10 (by omega) (by rw [hm]; decide)
    simpa [x4EvBit, Vec4.get] using hb
  -- 4. Sg0 C2 loc 0: evWait 256#32 (bit 8)
  · have hq : q.get 2 = x4SgPos 2 0 + 0 := by simp [x4SgPos]; omega
    have hm : mask = 256#32 := IoTok.evWait.inj (htok.symm.trans
      (x4Toks_sg_evWait (cid := 2) (r := 0) (by omega)
        (by rw [sgRoundToks_len]; decide) hq hk fun b => by cases b <;> rfl))
    have hb := hbit 8 (by omega) (by rw [hm]; decide)
    have he2 : x4LadStart 2 255 ≤ q.e2 := by
      simp [Vec4.get, x4SgPos, x4SgStart, x4FinStart, x4FinLen] at hq ⊢; omega
    have he3 : x4FinStart 3 ≤ q.e3 := x4Causal_lad_ge3_of_c2 hc (r := 254) (by omega) he2
    have hge8 : ¬(q.e3 < 8) := by simp [x4FinStart, x4LadStart, x4L, x4R] at he3; omega
    have hltF : ¬(q.e3 < x4FinStart 3) := by omega
    have hq2 : q.e2 = x4SgStart 2 := by simpa [Vec4.get, x4SgPos] using hq
    simp only [x4EvBit, hge8, hltF, ↓reduceIte, hq2, Nat.lt_irrefl, Nat.sub_self, Nat.zero_div,
      Nat.zero_mod] at hb
    have hneL : ¬(x4LastStart 2 ≤ x4SgStart 2) := by
      simp only [x4LastStart, x4SgStart, x4FinStart, x4LadStart, x4L, x4R, x4FinLen, fid2_val]
      omega
    simp only [hneL, ↓reduceIte] at hb
    have hlt := of_decide_eq_true hb
    by_cases h1 : q.e1 < x4SgStart 1
    · simp only [h1, ↓reduceIte] at hlt; omega
    · change x4SgStart 1 ≤ q.e1; exact Nat.le_of_not_lt h1
  -- 5. SafeGCD r < 19 (3 wait edges)
  · rcases hS with ⟨hpos, rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩
    -- 5a. C2 loc 0 (r > 0): evWait 256#32 (bit 8)
    · have hq : q.get 2 = x4SgPos 2 r + 0 := by omega
      have hm : mask = 256#32 := IoTok.evWait.inj (htok.symm.trans
        (x4Toks_sg_evWait (cid := 2) hr (by rw [sgRoundToks_len]; split <;> decide) hq hk
          fun b => by cases b <;> rfl))
      have hb := hbit 8 (by omega) (by rw [hm]; decide)
      have he2 : x4LadStart 2 255 ≤ q.e2 := by
        simp [Vec4.get, x4SgPos, x4SgStart, x4FinStart, x4FinLen] at hq ⊢; omega
      have he3 : x4FinStart 3 ≤ q.e3 := x4Causal_lad_ge3_of_c2 hc (r := 254) (by omega) he2
      have hge8 : ¬(q.e3 < 8) := by simp [x4FinStart, x4LadStart, x4L, x4R] at he3; omega
      have hltF : ¬(q.e3 < x4FinStart 3) := by omega
      have hq2 : q.e2 = x4SgStart 2 + 12 * r := by
        simp [Vec4.get, x4SgPos, x4SgR] at hq; omega
      have hlt2 : ¬(q.e2 < x4SgStart 2) := by omega
      have hltL : ¬(x4LastStart 2 ≤ q.e2) := by
        simp [x4LastStart, x4SgStart, x4FinStart, x4LadStart, x4L, x4R, x4FinLen] at hq2 ⊢; omega
      have hdiv2 : (q.e2 - x4SgStart 2) / 12 = r := by omega
      have hmod2 : (q.e2 - x4SgStart 2) % 12 = 0 := by omega
      simp only [x4EvBit, hge8, hltF, hlt2, hltL, ↓reduceIte, hdiv2, hmod2] at hb
      have hlt := of_decide_eq_true hb
      simp only [show ¬(2 ≤ 0) by decide, ↓reduceIte, Nat.add_zero] at hlt
      change x4SgPos 1 (r - 1) + 12 ≤ q.e1
      simp only [x4SgPos, x4SgR, fid1_val]
      by_cases h1a : q.e1 < x4SgStart 1
      · simp only [h1a, ↓reduceIte] at hlt; omega
      · by_cases h1b : x4SgStart 1 + 18 * 12 ≤ q.e1
        · have : 12 * (r - 1) + 12 ≤ 18 * 12 := by omega
          omega
        · simp only [h1a, h1b, ↓reduceIte] at hlt
          have h1 : r - 1 < (q.e1 - x4SgStart 1) / 12 := by omega
          have h2 := Nat.le_trans (Nat.mul_le_mul_left 12 (Nat.succ_le_of_lt h1))
            (Nat.mul_div_le (q.e1 - x4SgStart 1) 12)
          rw [Nat.mul_succ] at h2
          omega
    -- 5b. C0 loc 9: evWait 512#32 (bit 9)
    · have hq : q.get 0 = x4SgPos 0 r + 9 := by omega
      have hm : mask = 512#32 := IoTok.evWait.inj (htok.symm.trans
        (x4Toks_sg_evWait (cid := 0) hr (by rw [sgRoundToks_len]; split <;> decide) hq hk
          fun b => by cases b <;> rfl))
      have hb := hbit 9 (by omega) (by rw [hm]; decide)
      have hq0 : q.e0 = x4SgStart 0 + 13 * r + 9 := by
        simp [Vec4.get, x4SgPos, x4SgR] at hq; omega
      have hlt0 : ¬(q.e0 < x4SgStart 0) := by omega
      have hltL : ¬(x4LastStart 0 ≤ q.e0) := by
        simp [x4LastStart, x4SgStart, x4FinStart, x4LadStart, x4L, x4R, x4FinLen] at hq0 ⊢; omega
      have hdiv0 : (q.e0 - x4SgStart 0) / 13 = r := by omega
      have hmod0 : (q.e0 - x4SgStart 0) % 13 = 9 := by omega
      simp only [x4EvBit, hlt0, hltL, ↓reduceIte, hdiv0, hmod0,
        show ¬(11 ≤ 9) by decide, Nat.add_zero] at hb
      have hlt := of_decide_eq_true hb
      change x4SgPos 2 r + 10 ≤ q.e2
      simp only [x4SgPos, x4SgR, fid2_val]
      by_cases h2a : q.e2 < x4SgStart 2
      · simp only [h2a, ↓reduceIte] at hlt; omega
      · by_cases h2b : x4LastStart 2 ≤ q.e2
        · have hL2 : x4LastStart 2 = x4SgStart 2 + 19 * 12 := rfl
          rw [hL2] at h2b
          omega
        · simp only [h2a, h2b, ↓reduceIte] at hlt
          exact sg_div_ge_bound (d := 12) (Nat.le_of_not_lt h2a) hlt (by decide)
    -- 5c. C1 loc 5: evWait 128#32 (bit 7)
    · exact x4Causal_evWait_sg5c hc hev hk htok hwait hr hX

/-! ## 5. Event-Bit Preservation (`x4EvBit_step`) -/

/-- Effect of an `IoTok` on event bit `b`: `0` = unchanged, `1` = set to `true`, `2` = cleared. -/
def tokEvOp (b : Nat) : IoTok → Nat
  | .evSet m => if m.getLsbD b then 1 else 0
  | .evClr m => if m.getLsbD b then 2 else 0
  | _ => 0

/-- Updated `BitVec 24` event register after retiring token `t`. -/
def stepEvBits (ev : BitVec 24) : IoTok → BitVec 24
  | .evSet m => ev ||| m
  | .evClr m => ev &&& ~~~m
  | _ => ev

theorem stepEvBits_getLsbD (ev : BitVec 24) (t : IoTok) {b : Nat} (hb : b < 24) :
    (stepEvBits ev t).getLsbD b =
      match tokEvOp b t with
      | 1 => true
      | 2 => false
      | _ => ev.getLsbD b := by
  cases t with
  | evSet m =>
    simp only [stepEvBits, tokEvOp, BitVec.getLsbD_or]
    cases hm : m.getLsbD b <;> simp
  | evClr m =>
    simp only [stepEvBits, tokEvOp, evClr_bit hb]
    cases hm : m.getLsbD b <;> simp
  | _ => rfl

private theorem tokEvOp_shiftTok (b : Nat) (base : Vec4 Nat) (t : IoTok) :
    tokEvOp b (shiftTok base t) = tokEvOp b t := by
  cases t <;> rfl

/-- Expected `tokEvOp` on `initToks cid` at `loc` for bit `b`. -/
def initEvExp (cid : CoreId) (loc b : Nat) : Nat :=
  if cid.val = 0 ∧ loc = 16 ∧ b = 0 then 1 else 0

/-- Expected `tokEvOp` on `ladTpl p cid` at `loc` for bit `b < 11` (when `(cid, loc) ≠ (3, 87)`
    or `b < 9`). -/
def ladEvExp (par : Bool) (cid : CoreId) (loc b : Nat) : Nat :=
  if cid.val = 0 ∧ loc = 17 ∧ b = (if par then 7 else 8) then 1
  else if cid.val = 1 ∧ loc = 59 ∧ b = (if par then 5 else 6) then 1
  else if cid.val = 3 ∧ loc = 34 ∧ b = (if par then 3 else 4) then 1
  else if cid.val = 3 ∧ loc = 88 ∧ b = (if par then 1 else 2) then 1
  else if cid.val = 3 ∧ loc = 87 ∧ b < 9 ∧
      (if par then 0x154#24 else 0xaa#24).getLsbD b then 2
  else 0

/-- Expected `tokEvOp` on `finTpl cid` at `loc` for bit `b`. -/
def finEvExp (cid : CoreId) (loc b : Nat) : Nat :=
  if cid.val = 0 ∧ loc = 16 ∧ b = 7 then 2
  else if cid.val = 0 ∧ loc = 17 ∧ b = 10 then 1
  else if cid.val = 1 ∧ loc = 37 ∧ b = 8 then 1
  else 0

/-- Expected `tokEvOp` on `sgTpl lt18 cid` at `loc` for bit `b`. -/
def sgEvExp (lt18 : Bool) (cid : CoreId) (loc b : Nat) : Nat :=
  if cid.val = 0 ∧ loc = 10 ∧ b = 9 then 2
  else if cid.val = 0 ∧ loc = 12 ∧ b = 7 then 1
  else if cid.val = 1 ∧ loc = 6 ∧ b = 7 then 2
  else if cid.val = 1 ∧ lt18 ∧ loc = 11 ∧ b = 8 then 1
  else if cid.val = 2 ∧ loc = 1 ∧ b = 8 then 2
  else if cid.val = 2 ∧ loc = 9 ∧ b = 9 then 1
  else 0

private def checkTplEv (ts : List IoTok) (exp : Nat → Nat → Nat) (maxB : Nat → Nat := fun _ =>
  11) : Bool :=
  (List.range ts.length).all fun loc =>
    (List.range (maxB loc)).all fun b =>
      tokEvOp b (ts.getD loc .halt) == exp loc b

private theorem checkTplEv_sound {ts : List IoTok} {exp : Nat → Nat → Nat} {maxB : Nat → Nat}
    (h : checkTplEv ts exp maxB = true) {loc b : Nat} (hloc : loc < ts.length) (hb : b < maxB loc) :
    tokEvOp b (ts[loc]'hloc) = exp loc b := by
  have h1 := List.all_eq_true.mp h loc (List.mem_range.mpr hloc)
  have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr hb)
  have hget : ts.getD loc .halt = ts[loc]'hloc := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hloc]; rfl
  rw [hget] at h2
  exact beq_iff_eq.mp h2

private theorem initToks_ev_cert :
    ∀ cid : CoreId, checkTplEv (initToks cid) (initEvExp cid) = true := by
  intro cid; rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide

private theorem finTpl_ev_cert :
    ∀ cid : CoreId, checkTplEv (finTpl cid) (finEvExp cid) = true := by
  intro cid; rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide

private theorem sgTpl_ev_cert :
    ∀ lt18 cid, checkTplEv (sgTpl lt18 cid) (sgEvExp lt18 cid) = true := by
  intro lt18 cid
  cases lt18 <;> rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide

private theorem lastTpl_ev_cert :
    ∀ cid : CoreId, checkTplEv (lastTpl cid) (fun _ _ => 0) = true := by
  intro cid; rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide

private def ladMaxB (cid : CoreId) (loc : Nat) : Nat :=
  if cid = 3 ∧ loc = 87 then 9 else 11

private theorem ladTpl_ev_cert0 :
    ∀ cid : CoreId, checkTplEv (ladTpl 0 cid) (ladEvExp true cid) (ladMaxB cid) = true := by
  intro cid; rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide

private theorem ladTpl_ev_cert1 :
    ∀ cid : CoreId, checkTplEv (ladTpl 1 cid) (ladEvExp false cid) (ladMaxB cid) = true := by
  intro cid; rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide

private theorem ladTpl_tokEvOp (iter : Nat) (cid : CoreId) {loc b : Nat}
    (hloc : loc < (ladTpl iter cid).length) (hb : b < 11) :
    (cid = 3 ∧ loc = 87 ∧ 9 ≤ b →
      tokEvOp b ((ladTpl iter cid)[loc]'hloc) = 0 ∨
      tokEvOp b ((ladTpl iter cid)[loc]'hloc) = 2) ∧
    (¬(cid = 3 ∧ loc = 87 ∧ 9 ≤ b) →
      tokEvOp b ((ladTpl iter cid)[loc]'hloc) = ladEvExp (decide (iter % 2 = 0)) cid loc b) := by
  have hp : iter % 2 = 0 ∨ iter % 2 = 1 := by omega
  let p := if iter % 2 = 0 then 0 else 1
  have hpm : p = iter % 2 := by dsimp only [p]; split <;> omega
  have hlocP : loc < (ladTpl p cid).length := by
    rw [ladTpl_len]; rw [ladTpl_len] at hloc; exact hloc
  have hcert : ¬(cid = 3 ∧ loc = 87 ∧ 9 ≤ b) →
      tokEvOp b ((ladTpl p cid)[loc]'hlocP) = ladEvExp (decide (iter % 2 = 0)) cid loc b := by
    intro hnot
    have hbM : b < ladMaxB cid loc := by
      unfold ladMaxB
      by_cases h3 : cid = 3 ∧ loc = 87
      · simp only [h3]; grind
      · simp only [h3, ↓reduceIte]; omega
    rcases hp with h0 | h1'
    · have hp0 : p = 0 := by simp [p, h0]
      have hloc0 : loc < (ladTpl 0 cid).length := hp0 ▸ hlocP
      have hEq : (ladTpl p cid)[loc]'hlocP = (ladTpl 0 cid)[loc]'hloc0 := by
        simp only [hp0]
      rw [hEq, show decide (iter % 2 = 0) = true by simp [h0]]
      exact checkTplEv_sound (ladTpl_ev_cert0 cid) hloc0 hbM
    · have hp1 : p = 1 := by simp [p, show ¬(iter % 2 = 0) by omega]
      have hloc1 : loc < (ladTpl 1 cid).length := hp1 ▸ hlocP
      have hEq : (ladTpl p cid)[loc]'hlocP = (ladTpl 1 cid)[loc]'hloc1 := by
        simp only [hp1]
      rw [hEq, show decide (iter % 2 = 0) = false by simp [show ¬(iter % 2 = 0) by omega]]
      exact checkTplEv_sound (ladTpl_ev_cert1 cid) hloc1 hbM
  have hpar0 : ∀ (m : Nat), m = iter % 2 →
      (c0CswapDoneMask iter = c0CswapDoneMask m ∧
       c0X3WaitMask iter = c0X3WaitMask m ∧
       c0BarWaitMask iter = c0BarWaitMask m ∧
       c1CswapWaitMask iter = c1CswapWaitMask m ∧
       c1X3WaitMask iter = c1X3WaitMask m ∧
       c1AaDoneMask iter = c1AaDoneMask m ∧
       c1BarWaitMask iter = c1BarWaitMask m ∧
       c2AaWaitMask iter = c2AaWaitMask m ∧
       c2BarWaitMask iter = c2BarWaitMask m ∧
       c3CswapWaitMask iter = c3CswapWaitMask m ∧
       c3X3DoneMask iter = c3X3DoneMask m ∧
       c3BarrierMask iter = c3BarrierMask m) := by
    intro m hm
    have hmod : (iter % 2 = 0) ↔ (m % 2 = 0) := by omega
    simp only [c0CswapDoneMask, c0X3WaitMask, c0BarWaitMask, c1CswapWaitMask, c1X3WaitMask,
      c1AaDoneMask, c1BarWaitMask, c2AaWaitMask, c2BarWaitMask, c3CswapWaitMask, c3X3DoneMask,
      c3BarrierMask, hmod, and_self]
  obtain ⟨hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11⟩ := hpar0 p hpm
  rcases fin4_cases cid with rfl | rfl | rfl | rfl
  · have hEq : ladTpl iter 0 = ladTpl p 0 := by
      simp only [ladTpl, ladRoundToks, fid0_val, hm0, hm1, hm2]
    exact ⟨fun ⟨h, _, _⟩ => absurd h (by decide),
      fun hnot => by rw [← hcert hnot]; simp only [hEq]⟩
  · have hEq : ladTpl iter 1 = ladTpl p 1 := by
      simp only [ladTpl, ladRoundToks, fid1_val, hm3, hm4, hm5, hm6]
    exact ⟨fun ⟨h, _, _⟩ => absurd h (by decide),
      fun hnot => by rw [← hcert hnot]; simp only [hEq]⟩
  · have hEq : ladTpl iter 2 = ladTpl p 2 := by
      simp only [ladTpl, ladRoundToks, fid2_val, hm7, hm8]
    exact ⟨fun ⟨h, _, _⟩ => absurd h (by decide),
      fun hnot => by rw [← hcert hnot]; simp only [hEq]⟩
  · by_cases h87 : loc = 87
    · subst h87
      have htokI : (ladTpl iter 3)[87]'hloc = .evClr (c3ClrMask iter) := rfl
      have htokP : (ladTpl p 3)[87]'hlocP = .evClr (c3ClrMask p) := rfl
      constructor
      · intro _
        rw [htokI]
        simp only [tokEvOp]
        cases (c3ClrMask iter).getLsbD b <;> simp
      · intro hnot
        have hb9 : b < 9 := by grind
        rw [← hcert hnot, htokI, htokP]
        simp only [tokEvOp, c3ClrMask_getLsbD_lt9 iter b hb9, c3ClrMask_getLsbD_lt9 p b hb9,
          show (iter % 2 = 0) ↔ (p % 2 = 0) by omega]
    · constructor
      · intro ⟨_, h, _⟩; exact absurd h h87
      · intro hnot
        rw [← hcert hnot]
        have hlen3 : loc < 89 := by rw [ladTpl_len] at hloc; exact hloc
        have hEqAt : (ladTpl iter 3)[loc]'hloc = (ladTpl p 3)[loc]'hlocP := by
          have hpref : (ladTpl iter 3).take 87 = (ladTpl p 3).take 87 := by
            simp only [ladTpl, ladRoundToks, fid3_val, hm9, hm10]
            rfl
          by_cases hlt87 : loc < 87
          · have hltT : loc < min 87 (x4R 3) := by simp only [x4R, fid3_val]; omega
            have htI : ((ladTpl iter 3).take 87)[loc]'(by
                rw [List.length_take, ladTpl_len]; exact hltT) =
                (ladTpl iter 3)[loc]'hloc := List.getElem_take
            have htP : ((ladTpl p 3).take 87)[loc]'(by
                rw [List.length_take, ladTpl_len]; exact hltT) =
                (ladTpl p 3)[loc]'hlocP := List.getElem_take
            rw [← htI, ← htP]
            simp only [hpref]
          · have h88 : loc = 88 := by omega
            subst h88
            change IoTok.evSet (c3BarrierMask iter) = IoTok.evSet (c3BarrierMask p)
            rw [hm11]
        rw [hEqAt]

/-- Expected `tokEvOp` on `(x4Toks cid)[k]` for bit `b < 11` (outside `(3, lad r + 87, b ≥ 9)`). -/
def x4TokEvExp (cid : CoreId) (k b : Nat) : Nat :=
  if k < x4L cid then initEvExp cid k b
  else if k < x4FinStart cid then
    ladEvExp (decide (((k - x4L cid) / x4R cid) % 2 = 0)) cid ((k - x4L cid) % x4R cid) b
  else if k < x4SgStart cid then finEvExp cid (k - x4FinStart cid) b
  else if k < x4LastStart cid then
    sgEvExp (decide ((k - x4SgStart cid) / x4SgR cid < 18)) cid ((k - x4SgStart cid) % x4SgR cid) b
  else 0

theorem x4Tok_evEffect (cid : CoreId) {k b : Nat} (hk : k < (x4Toks cid).length)
    (hb : b < 11) :
    (cid = 3 ∧ 8 ≤ k ∧ k < x4FinStart 3 ∧ (k - 8) % 89 = 87 ∧ 9 ≤ b ∧
      (tokEvOp b ((x4Toks cid)[k]'hk) = 0 ∨ tokEvOp b ((x4Toks cid)[k]'hk) = 2)) ∨
    tokEvOp b ((x4Toks cid)[k]'hk) = x4TokEvExp cid k b := by
  have hkTot : k < x4TotLen cid := by rwa [x4Toks_length] at hk
  have hgetIdx : ∀ {k' : Nat} (heq : k = k'),
      tokEvOp b ((x4Toks cid)[k]'hk) = tokEvOp b ((x4Toks cid)[k']'(heq ▸ hk)) := by
    intro k' heq; subst heq; rfl
  by_cases h1 : k < x4L cid
  · right
    rw [x4Toks_getElem_init cid h1 hk]
    simp only [x4TokEvExp, h1, ↓reduceIte]
    exact checkTplEv_sound (initToks_ev_cert cid) (by rw [initToks_len]; exact h1) hb
  · by_cases h2 : k < x4FinStart cid
    · have hRpos : 0 < x4R cid := by rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide
      let r := (k - x4L cid) / x4R cid
      let loc := (k - x4L cid) % x4R cid
      have hr : r < 255 := by
        dsimp only [r]; unfold x4FinStart x4LadStart at h2
        exact Nat.div_lt_of_lt_mul (by omega)
      have hloc : loc < x4R cid := Nat.mod_lt _ hRpos
      have hkeq : k = x4LadStart cid r + loc := by
        dsimp only [r, loc]; unfold x4LadStart
        have := Nat.div_add_mod (k - x4L cid) (x4R cid); omega
      rw [hgetIdx hkeq, x4Toks_getElem_lad cid hr hloc _, tokEvOp_shiftTok]
      have hltT := ladTpl_tokEvOp (254 - r) cid (by rw [ladTpl_len]; exact hloc) hb
      have hpar : decide ((254 - r) % 2 = 0) = decide (r % 2 = 0) := by
        have : (254 - r) % 2 = r % 2 := by omega
        rw [this]
      by_cases hspec : cid = 3 ∧ loc = 87 ∧ 9 ≤ b
      · left
        rcases hspec with ⟨rfl, hloc87, hb9⟩
        exact ⟨rfl, by simp [x4L] at h1; omega, h2, hloc87, hb9, hltT.1 ⟨rfl, hloc87, hb9⟩⟩
      · right
        simp only [x4TokEvExp, h1, h2, ↓reduceIte]
        simpa only [r, loc, hpar] using hltT.2 hspec
    · by_cases h3 : k < x4SgStart cid
      · right
        let loc := k - x4FinStart cid
        have hloc : loc < x4FinLen cid := by dsimp only [loc]; unfold x4SgStart at h3; omega
        have hkeq : k = x4FinStart cid + loc := by dsimp only [loc]; omega
        rw [hgetIdx hkeq, x4Toks_getElem_fin cid hloc _, tokEvOp_shiftTok]
        simp only [x4TokEvExp, h1, h2, h3, ↓reduceIte]
        exact checkTplEv_sound (finTpl_ev_cert cid) (by
          have := finInitToks_len cid; rw [finInitToks_eq_shift, List.length_map] at this; omega) hb
      · by_cases h4 : k < x4LastStart cid
        · right
          have hcNe3 : cid ≠ 3 := by
            intro h3'; subst h3'
            have hEq3 : x4LastStart 3 = x4SgStart 3 := rfl
            rw [hEq3] at h4; exact h3 h4
          have hSgPos : 0 < x4SgR cid := by
            rcases fin4_cases cid with rfl | rfl | rfl | rfl
            · decide
            · decide
            · decide
            · exact absurd rfl hcNe3
          let r := (k - x4SgStart cid) / x4SgR cid
          let loc := (k - x4SgStart cid) % x4SgR cid
          have hr : r < 19 := by
            dsimp only [r]
            rcases fin4_cases cid with rfl | rfl | rfl | rfl
            · simp [x4LastStart, x4SgR] at h4 ⊢; omega
            · simp [x4LastStart, x4SgR] at h4 ⊢; omega
            · simp [x4LastStart, x4SgR] at h4 ⊢; omega
            · exact absurd rfl hcNe3
          have hloc : loc < (sgRoundToks r cid).length := by
            dsimp only [r, loc]; rw [sgRoundToks_len]
            rcases fin4_cases cid with rfl | rfl | rfl | rfl
            · simp only [x4LastStart, x4SgR, fid0_val] at h4 ⊢
              split <;> omega
            · simp only [x4LastStart, x4SgR, fid1_val] at h4 ⊢
              split <;> omega
            · simp only [x4LastStart, x4SgR, fid2_val] at h4 ⊢
              split <;> omega
            · exact absurd rfl hcNe3
          have hkeq : k = x4SgPos cid r + loc := by
            dsimp only [r, loc]; unfold x4SgPos
            have := Nat.div_add_mod (k - x4SgStart cid) (x4SgR cid); omega
          rw [hgetIdx hkeq, x4Toks_getElem_sg cid hr hloc _, tokEvOp_shiftTok]
          simp only [x4TokEvExp, h1, h2, h3, h4, ↓reduceIte]
          exact checkTplEv_sound (sgTpl_ev_cert (decide (r < 18)) cid) (by
            have := sgRoundToks_eq_shift r cid; rw [this, List.length_map] at hloc; exact hloc) hb
        · right
          let loc := k - x4LastStart cid
          have hloc : loc < x4LastLen cid := by dsimp only [loc]; unfold x4TotLen at hkTot; omega
          have hkeq : k = x4LastStart cid + loc := by dsimp only [loc]; omega
          rw [hgetIdx hkeq, x4Toks_getElem_last cid hloc _, tokEvOp_shiftTok]
          simp only [x4TokEvExp, h1, h2, h3, h4, ↓reduceIte]
          exact checkTplEv_sound (lastTpl_ev_cert cid) (by
            have := sgLastToks_len cid; rw [sgLastToks_eq_shift, List.length_map] at this; omega) hb

def applyEvOp (op : Nat) (cur : Bool) : Bool :=
  match op with | 1 => true | 2 => false | _ => cur

theorem x4EvBit_false_of_c3_lad {q : Vec4 Nat} (hc : X4Causal q)
    (h3 : q.e3 < x4FinStart 3) {b : Nat} (hb9 : 9 ≤ b) (hb11 : b < 11) :
    x4EvBit q b = false := by
  have hb : b = 9 ∨ b = 10 := by omega
  rcases hb with rfl | rfl
  · have hlt2 : q.e2 < x4SgStart 2 := by
      refine Classical.byContradiction fun hge => ?_
      have h255 : x4LadStart 2 255 ≤ q.e2 := by
        simp only [x4SgStart, x4FinStart, x4FinLen, fid2_val] at hge; omega
      have h3ge := x4Causal_lad_ge3_of_c2 hc (r := 254) (by omega) h255
      change x4LadStart 3 255 ≤ q.e3 at h3ge
      change q.e3 < x4LadStart 3 255 at h3
      omega
    simp [x4EvBit, hlt2]
  · have hlt0 : ¬(x4FinStart 0 + 18 ≤ q.e0) := by
      intro hge
      have h255 : x4LadStart 0 255 ≤ q.e0 := by
        simp only [x4FinStart] at hge; omega
      have h3ge := x4Causal_lad_ge3_of_c0 hc (r := 254) (by omega) h255
      change x4LadStart 3 255 ≤ q.e3 at h3ge
      change q.e3 < x4LadStart 3 255 at h3
      omega
    simp [x4EvBit, hlt0]

theorem x4TokEvExp_zero (cid : CoreId) (k b : Nat)
    (h1 : k < x4L cid → initEvExp cid k b = 0)
    (h2 : x4L cid ≤ k → k < x4FinStart cid →
      ladEvExp (decide (((k - x4L cid) / x4R cid) % 2 = 0)) cid ((k - x4L cid) % x4R cid) b = 0)
    (h3 : x4FinStart cid ≤ k → k < x4SgStart cid → finEvExp cid (k - x4FinStart cid) b = 0)
    (h4 : x4SgStart cid ≤ k → k < x4LastStart cid →
      sgEvExp (decide ((k - x4SgStart cid) / x4SgR cid < 18)) cid ((k -
        x4SgStart cid) % x4SgR cid) b = 0) :
    x4TokEvExp cid k b = 0 := by
  unfold x4TokEvExp
  by_cases c1 : k < x4L cid
  · simp only [c1, ↓reduceIte]; exact h1 c1
  · simp only [c1, ↓reduceIte]
    by_cases c2 : k < x4FinStart cid
    · simp only [c2, ↓reduceIte]; exact h2 (by omega) c2
    · simp only [c2, ↓reduceIte]
      by_cases c3 : k < x4SgStart cid
      · simp only [c3, ↓reduceIte]; exact h3 (by omega) c3
      · simp only [c3, ↓reduceIte]
        by_cases c4 : k < x4LastStart cid
        · simp only [c4, ↓reduceIte]; exact h4 (by omega) c4
        · simp only [c4, ↓reduceIte]

theorem x4TokEvExp_zero_const (cid : CoreId) (k b : Nat)
    (h1 : k < x4L cid → initEvExp cid k b = 0)
    (h2 : ∀ par loc, ladEvExp par cid loc b = 0)
    (h3 : x4FinStart cid ≤ k → k < x4SgStart cid → finEvExp cid (k - x4FinStart cid) b = 0)
    (h4 : ∀ lt18 loc, sgEvExp lt18 cid loc b = 0) :
    x4TokEvExp cid k b = 0 :=
  x4TokEvExp_zero cid k b h1 (fun _ _ => h2 _ _) h3 (fun _ _ => h4 _ _)

theorem ladEvExp_c3 (par : Bool) (loc : Nat) {b : Nat} (hb : b < 9) :
    ladEvExp par 3 loc b =
      if loc = 34 ∧ b = (if par then 3 else 4) then 1
      else if loc = 88 ∧ b = (if par then 1 else 2) then 1
      else if loc = 87 ∧ (if par then 0x154#24 else 0xaa#24).getLsbD b then 2
      else 0 := by
  cases par <;> simp [ladEvExp, fid3_val, hb]

theorem ladEvExp_c0 (par : Bool) (loc b : Nat) :
    ladEvExp par 0 loc b = if loc = 17 ∧ b = (if par then 7 else 8) then 1 else 0 := by
  cases par <;> simp [ladEvExp]

theorem ladEvExp_c1 (par : Bool) (loc b : Nat) :
    ladEvExp par 1 loc b = if loc = 59 ∧ b = (if par then 5 else 6) then 1 else 0 := by
  cases par <;> simp [ladEvExp]


end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
