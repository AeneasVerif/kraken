/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Lib.Bvp1
public import LeanQbe.T.Logic.BvBitTactics
import LeanQbe.T.Examples.CircuitLib.RadixTree

/-!
# Pure `BVP1` Bytecode Lemmas, `RadixTree` & `ValidBVP1 -> BVProg.parse` (`Proofs.Lib.Bvp1`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.Lib

open Std.Tactic.BVDecide
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Src

/-! ## 0. Pure `Nat` Arithmetic & Range Micro-Kit -/

private theorem bvp_step256 {a b k : Nat} (ha : a < 256) (hb : b < k) :
    a + 256 * b < 256 * k := by
  have h1 : 256 * (b + 1) ≤ 256 * k := Nat.mul_le_mul_left 256 hb
  rw [Nat.mul_succ, Nat.add_comm] at h1
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right ha (256 * b)) h1
private theorem bvp_lt_of_not_gt_sub {a b c : Nat} (hb : b < c) (h : ¬ a > c - 1 - b) :
    a + b < c := by
  have h1 : a + b ≤ c - 1 - b + b := Nat.add_le_add_right (Nat.le_of_not_lt h) b
  rw [Nat.sub_add_cancel (Nat.le_sub_one_of_lt hb)] at h1
  exact Nat.lt_of_le_of_lt h1 (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le b) hb) (by decide))
private theorem bvp_lt_of_lt_succ_ne {a b : Nat} (h : a < b + 1) (hne : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hne
private theorem bvp_lt2 {a b i : Nat} (h : ¬ (a ≥ i || b ≥ i) = true) : a < i ∧ b < i := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h
  exact ⟨Nat.lt_of_not_ge h.1, Nat.lt_of_not_ge h.2⟩
private theorem bvp_lt3 {a b c i : Nat} (h : ¬ (a ≥ i || b ≥ i || c ≥ i) = true) :
    a < i ∧ b < i ∧ c < i := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h
  exact ⟨Nat.lt_of_not_ge h.1.1, Nat.lt_of_not_ge h.1.2, Nat.lt_of_not_ge h.2⟩
private theorem bvp_bne_of_gt {op k : Nat} (h : k < op) : ¬ (op == k) = true := by
  rw [beq_iff_eq]; exact Nat.ne_of_gt h
private theorem bvp_ge_of_ne {n k : Nat} (hle : k ≤ n) (hne : ¬ (n == k) = true) : k + 1 ≤ n :=
  Nat.lt_of_le_of_ne hle fun h => hne (beq_iff_eq.mpr h.symm)
private theorem bvp_mem_range' {n lo len : Nat} (hlo : lo ≤ n) (hhi : n < lo + len) :
    n ∈ List.range' lo len := by
  induction len generalizing lo with
  | zero => exact absurd hhi (Nat.not_lt_of_ge hlo)
  | succ len ih =>
    rcases Nat.eq_or_lt_of_le hlo with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h (by rwa [Nat.add_right_comm lo 1 len]))
private theorem bvp_eq_31 {n : Nat} (h32 : ¬ n ≥ 32) (h30 : ¬ n ≤ 30) : n = 31 :=
  Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge h32)) (Nat.lt_of_not_ge h30)
private theorem bvp_not_opEq {n : Nat} (h : n ≤ 21) (hge : opEq ≤ n) : False :=
  Nat.not_le_of_gt (Nat.lt_of_le_of_lt h (by decide)) hge
private theorem bvp_not_opEq_eq {n k : Nat} (heq : n = k) (hk : k < 22) (hge : opEq ≤ n) : False :=
  Nat.not_le_of_gt hk (heq ▸ hge)
private theorem bvp_not_lt_opEq {n : Nat} (h : ¬ n ≤ 21) (hlt : n < opEq) : False :=
  Nat.not_lt_of_ge (Nat.lt_of_not_ge h) hlt
private theorem bvp_add_idx_le {base stride idx n len : Nat}
    (h : base + stride * idx + stride * (n + 1) ≤ len) :
    base + stride * (idx + 1) + stride * n ≤ len := by
  have heq : base + stride * (idx + 1) + stride * n = base + stride * idx + stride * (n + 1) := by
    rw [Nat.mul_succ, Nat.mul_succ, ← Nat.add_assoc, Nat.add_assoc (base + stride * idx),
      Nat.add_comm stride (stride * n), Nat.add_assoc]
  exact heq ▸ h
private theorem bvp_add_succ_eq {idx n : Nat} : idx + 1 + n = idx + (n + 1) := by
  rw [Nat.add_assoc, Nat.add_comm 1 n]
private theorem bvp_off_lt {base stride idx n k len : Nat}
    (h : base + stride * idx + stride * (n + 1) ≤ len) (hk : k < stride) :
    base + stride * idx + k < len := by
  have hs : stride ≤ stride * (n + 1) := by rw [Nat.mul_succ]; exact Nat.le_add_left _ _
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hk hs) _) h
private theorem bvp_cword_lt {base idx n len : Nat}
    (h : base + idx + (n + 1) ≤ len) : base + idx < len :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos n)) h
private theorem bvp_cword_step {base idx n len : Nat}
    (h : base + idx + (n + 1) ≤ len) : base + (idx + 1) + n ≤ len := by
  have heq : base + (idx + 1) + n = base + idx + (n + 1) := by
    rw [← Nat.add_assoc base idx 1, Nat.add_assoc (base + idx) 1 n, Nat.add_comm 1 n]
  exact heq ▸ h
private theorem bvp_lt_ceil32 {w j : Nat} (hj : j < w) : j < (w + 31) / 32 * 32 := by
  have h1 : w ≤ (w + 31) / 32 * 32 := by
    have hmod : (w + 31) % 32 ≤ 31 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    rw [Nat.mul_comm]
    have hle : w + 31 ≤ 32 * ((w + 31) / 32) + 31 := by
      calc w + 31 = 32 * ((w + 31) / 32) + (w + 31) % 32 := (Nat.div_add_mod (w + 31) 32).symm
        _ ≤ 32 * ((w + 31) / 32) + 31 := Nat.add_le_add_left hmod _
    exact Nat.le_of_add_le_add_right hle
  exact Nat.lt_of_lt_of_le hj h1
private theorem bvp_div32_eq {nw j : Nat} (hge : ¬ j < nw * 32) (hlt : j < (nw + 1) * 32) :
    j / 32 = nw := by
  have hlo : nw ≤ j / 32 := by
    have := Nat.div_le_div_right (c := 32) (Nat.le_of_not_lt hge)
    rwa [Nat.mul_div_cancel _ (by decide)] at this
  have hhi : j / 32 < nw + 1 := by rw [Nat.mul_comm] at hlt; exact Nat.div_lt_of_lt_mul hlt
  exact Nat.le_antisymm (Nat.le_of_lt_succ hhi) hlo
private theorem bvp_lt_sub_of_le_sub {a k nc m : Nat}
    (hle : a ≤ nc) (hm : m ≤ nc - a) (hk : k < m) : a + k < nc := by
  have h2 : a + m ≤ nc := by rw [← Nat.add_sub_of_le hle]; exact Nat.add_le_add_left hm a
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk a) h2
private theorem bvp_if_false_false {P : Prop} [Decidable P] {e : Bool}
    (h : (if P then false else e) = true) : ¬ P := fun hp => by
  rw [ite_eq_left hp] at h; cases h

/-! ## 1. `u32At`, `countAtoms`, `atomAssign`, & `BVExpr` Eval -/

public theorem u32At_lt (bs : List UInt8) (idx : Nat) : u32At bs idx < u32Bound := by
  unfold u32At u32OfBytesLE u32Bound
  exact bvp_step256 (bs.getD (4 * idx) 0).toNat_lt
    (bvp_step256 (bs.getD (4 * idx + 1) 0).toNat_lt
      (bvp_step256 (bs.getD (4 * idx + 2) 0).toNat_lt (bs.getD (4 * idx + 3) 0).toNat_lt))

private theorem isU32_u32At (bs : List UInt8) (idx : Nat) : isU32 (u32At bs idx) = true := by
  unfold isU32; exact Nat.blt_eq.mpr (u32At_lt bs idx)

public theorem countAtoms_lt (bs : List UInt8) (n : Nat) : countAtoms bs n < bvDimacsBound := by
  induction n with
  | zero => unfold countAtoms bvDimacsBound; decide
  | succ k _ =>
    unfold countAtoms; dsimp only
    by_cases hc :
        (countAtoms bs k == 0 || decide (u32At bs (8 + 2 * k + 1) ≥ bvDimacsBound) ||
          decide (countAtoms bs k > bvDimacsBound - 1 - u32At bs (8 + 2 * k + 1))) = true
    · rw [ite_eq_left hc]; unfold bvDimacsBound; decide
    · rw [ite_eq_right hc]
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hc
      exact bvp_lt_of_not_gt_sub (Nat.lt_of_not_ge hc.1.2) hc.2

public theorem countAtoms_prev_ne_zero {bs : List UInt8} {k : Nat}
    (h : countAtoms bs (k + 1) ≠ 0) :
    countAtoms bs k ≠ 0 ∧
    u32At bs (8 + 2 * k + 1) < bvDimacsBound ∧
    countAtoms bs (k + 1) = countAtoms bs k + u32At bs (8 + 2 * k + 1) := by
  have hdef : countAtoms bs (k + 1) =
      if (countAtoms bs k == 0 || decide (u32At bs (8 + 2 * k + 1) ≥ bvDimacsBound) ||
          decide (countAtoms bs k > bvDimacsBound - 1 - u32At bs (8 + 2 * k + 1))) = true then 0
      else countAtoms bs k + u32At bs (8 + 2 * k + 1) := rfl
  rw [hdef] at h ⊢
  by_cases hc :
      (countAtoms bs k == 0 || decide (u32At bs (8 + 2 * k + 1) ≥ bvDimacsBound) ||
        decide (countAtoms bs k > bvDimacsBound - 1 - u32At bs (8 + 2 * k + 1))) = true
  · simp only [hc, ite_true] at h; exact absurd rfl h
  · simp only [hc, Bool.false_eq_true, ite_false]
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hc
    exact ⟨hc.1.1, Nat.lt_of_not_ge hc.1.2, trivial⟩

public theorem countAtoms_mono_ne_zero {bs : List UInt8} {n k : Nat} (hle : k ≤ n)
    (hn : countAtoms bs n ≠ 0) :
    countAtoms bs k ≠ 0 ∧ countAtoms bs k ≤ countAtoms bs n := by
  induction n with
  | zero => have hk := Nat.eq_zero_of_le_zero hle; subst hk; exact ⟨hn, Nat.le_refl _⟩
  | succ m ih =>
    by_cases hkm : k = m + 1
    · subst hkm; exact ⟨hn, Nat.le_refl _⟩
    · have ⟨hm_ne, _, hm_eq⟩ := countAtoms_prev_ne_zero hn
      have ⟨hk_ne, hk_le⟩ := ih (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hle hkm)) hm_ne
      exact ⟨hk_ne, hm_eq ▸ Nat.le_trans hk_le (Nat.le_add_right _ _)⟩

public theorem countAtoms_pos_of_ne_zero {bs : List UInt8} {n : Nat}
    (hn : countAtoms bs n ≠ 0) : 1 ≤ countAtoms bs n :=
  (countAtoms_mono_ne_zero (Nat.zero_le n) hn).2

private theorem atomAssignAux_eq {bs : List UInt8} {assign : BVExpr.Assignment} {n k j : Nat}
    (hn : countAtoms bs n ≠ 0) (hk : k < n) (hj : j < u32At bs (8 + 2 * k + 1)) :
    atomAssignAux bs assign n (countAtoms bs k + j) =
      (assign.get (u32At bs (8 + 2 * k))).bv.getLsbD j := by
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
    have ⟨hm_ne, _, _⟩ := countAtoms_prev_ne_zero hn
    change (if countAtoms bs m ≤ countAtoms bs k + j &&
        countAtoms bs k + j < countAtoms bs m + u32At bs (8 + 2 * m + 1) then
        (assign.get (u32At bs (8 + 2 * m))).bv.getLsbD (countAtoms bs k + j - countAtoms bs m)
      else atomAssignAux bs assign m (countAtoms bs k + j)) = _
    by_cases hkm : k = m
    · subst hkm
      simp [Nat.le_add_right, Nat.add_lt_add_left hj]
    · have hk_lt : k < m := bvp_lt_of_lt_succ_ne hk hkm
      have ⟨hk1_ne, hk1_le⟩ := countAtoms_mono_ne_zero (k := k + 1) (n := m) hk_lt hm_ne
      have ⟨_, _, hk1_eq⟩ := countAtoms_prev_ne_zero hk1_ne
      have hnot : ¬ (countAtoms bs m ≤ countAtoms bs k + j) :=
        Nat.not_le_of_gt (Nat.lt_of_lt_of_le (hk1_eq ▸ Nat.add_lt_add_left hj _) hk1_le)
      simp only [decide_eq_false hnot, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ih hm_ne hk_lt

public theorem atomAssign_eq {bs : List UInt8} {assign : BVExpr.Assignment} {k j : Nat}
    (hn : countAtoms bs (u32At bs 2) ≠ 0) (hk : k < u32At bs 2)
    (hj : j < u32At bs (8 + 2 * k + 1)) :
    atomAssign bs assign (countAtoms bs k + j) =
      (assign.get (u32At bs (8 + 2 * k))).bv.getLsbD j :=
  atomAssignAux_eq hn hk hj

public theorem bvExpr_var_getLsbD {w : Nat} (bvIdx : Nat) (assign : BVExpr.Assignment)
    {j : Nat} (hj : j < w) :
    ((BVExpr.var bvIdx : BVExpr w).eval assign).getLsbD j =
      (assign.get bvIdx).bv.getLsbD j := by
  simp only [BVExpr.eval]
  by_cases heq : (assign.get bvIdx).w = w
  · rw [dite_eq_left heq]; cases heq; rfl
  · rw [dite_eq_right heq]; simp [BitVec.truncate, hj]

@[bv_bit_simp] public theorem bv_eval_const {w : Nat} (v : BitVec w) (env : BVExpr.Assignment) :
    (BVExpr.const v).eval env = v := rfl

@[bv_bit_simp] public theorem bv_eval_extract {w start len : Nat} (e : BVExpr w)
    (env : BVExpr.Assignment) :
    (BVExpr.extract start len e).eval env = BitVec.extractLsb' start len (e.eval env) := rfl

@[bv_bit_simp] public theorem bv_eval_append {lw rw_ w : Nat} (h : w = lw + rw_)
    (el : BVExpr lw) (er : BVExpr rw_) (env : BVExpr.Assignment) :
    (BVExpr.append el er h).eval env = h ▸ (el.eval env ++ er.eval env) := rfl

@[bv_bit_simp] public theorem bv_eval_replicate {w k w' : Nat} (h : w' = w * k) (e : BVExpr w)
    (env : BVExpr.Assignment) :
    (BVExpr.replicate k e h).eval env = h ▸ BitVec.replicate k (e.eval env) := rfl

@[bv_bit_simp] public theorem bv_eval_shiftLeft {w nw : Nat} (ea : BVExpr w) (eb : BVExpr nw)
    (env : BVExpr.Assignment) :
    (BVExpr.shiftLeft ea eb).eval env = ea.eval env <<< eb.eval env := rfl

@[bv_bit_simp] public theorem bv_eval_shiftRight {w nw : Nat} (ea : BVExpr w) (eb : BVExpr nw)
    (env : BVExpr.Assignment) :
    (BVExpr.shiftRight ea eb).eval env = ea.eval env >>> eb.eval env := rfl

@[bv_bit_simp] public theorem bv_eval_arithShiftRight {w nw : Nat} (ea : BVExpr w) (eb : BVExpr nw)
    (env : BVExpr.Assignment) :
    (BVExpr.arithShiftRight ea eb).eval env = (ea.eval env).sshiftRight' (eb.eval env) := rfl

@[bv_bit_simp] public theorem bv_eval_bin_and {w : Nat} (ea eb : BVExpr w)
    (env : BVExpr.Assignment) :
    (BVExpr.bin ea .and eb).eval env = ea.eval env &&& eb.eval env := rfl

@[bv_bit_simp] public theorem bv_eval_bin_or {w : Nat} (ea eb : BVExpr w)
    (env : BVExpr.Assignment) :
    (BVExpr.bin ea .or eb).eval env = ea.eval env ||| eb.eval env := rfl

@[bv_bit_simp] public theorem bv_eval_bin_xor {w : Nat} (ea eb : BVExpr w)
    (env : BVExpr.Assignment) :
    (BVExpr.bin ea .xor eb).eval env = ea.eval env ^^^ eb.eval env := rfl

@[bv_bit_simp] public theorem bv_eval_un_not {w : Nat} (ea : BVExpr w)
    (env : BVExpr.Assignment) :
    (BVExpr.un .not ea).eval env = ~~~(ea.eval env) := rfl

@[bv_bit_simp] public theorem bv_eval_un_reverse {w : Nat} (ea : BVExpr w)
    (env : BVExpr.Assignment) :
    (BVExpr.un .reverse ea).eval env = (ea.eval env).reverse := rfl

@[bv_bit_simp] public theorem bv_eval_un_rotateLeft {w n : Nat} (ea : BVExpr w)
    (env : BVExpr.Assignment) :
    (BVExpr.un (.rotateLeft n) ea).eval env = (ea.eval env).rotateLeft n := rfl

@[bv_bit_simp] public theorem bv_eval_un_rotateRight {w n : Nat} (ea : BVExpr w)
    (env : BVExpr.Assignment) :
    (BVExpr.un (.rotateRight n) ea).eval env = (ea.eval env).rotateRight n := rfl

/-! ## 3. `RadixTree` Lookup-After-Insert Lemmas (`idx < 2^32`) -/

public theorem radixTree_get?_insert_same {α : Type} (t : RadixTree α) {idx : Nat} (x : α)
    (h : idx < u32Bound) : (t.insert idx x).get? idx = some x :=
  CircuitLib.RadixTree.radixTree_get?_insert_same t x h

public theorem radixTree_get?_insert_ne {α : Type} (t : RadixTree α) {i j : Nat} (x : α)
    (hi : i < u32Bound) (hj : j < u32Bound) (hne : i ≠ j) :
    (t.insert i x).get? j = t.get? j :=
  CircuitLib.RadixTree.radixTree_get?_insert_ne t x hi hj hne

/-! ## 4. `bytesToWordsLE` and `readConstNatAux` Bit Extraction -/

private theorem bvp_len4_contra {n k : Nat} (hk : k < 4) (h : k = 4 * (n + 1)) : False := by
  have hge : 4 ≤ 4 * (n + 1) := by rw [Nat.mul_succ]; exact Nat.le_add_left 4 _
  exact Nat.not_lt_of_ge (h ▸ hge) hk

private theorem bytesToWordsLE_of_mod4 (bs : List UInt8) (hmod : bs.length % 4 = 0) :
    ∃ ws : List Nat,
      bytesToWordsLE bs = some ws ∧
      ws.length = bs.length / 4 ∧
      ∀ i < ws.length, ws[i]! = u32At bs i := by
  have haux : ∀ n (l : List UInt8), l.length = 4 * n →
      ∃ ws : List Nat,
        bytesToWordsLE l = some ws ∧ ws.length = n ∧ ∀ i < n, ws[i]! = u32At l i := by
    intro n
    induction n with
    | zero =>
      intro l hl
      cases l with
      | nil => exact ⟨[], rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      | cons _ _ => simp at hl
    | succ n ih =>
      intro l hl
      rcases l with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
      · simp only [List.length_nil] at hl; exact False.elim (bvp_len4_contra (by decide) hl)
      · simp only [List.length_cons, List.length_nil] at hl
        exact False.elim (bvp_len4_contra (by decide) hl)
      · simp only [List.length_cons, List.length_nil] at hl
        exact False.elim (bvp_len4_contra (by decide) hl)
      · simp only [List.length_cons, List.length_nil] at hl
        exact False.elim (bvp_len4_contra (by decide) hl)
      · have hrl : rest.length = 4 * n := by
          simp only [List.length_cons] at hl
          exact Nat.add_right_cancel (m := 4) (by rwa [Nat.mul_succ] at hl)
        obtain ⟨ws, hbw, hwlen, hget⟩ := ih rest hrl
        refine ⟨u32OfBytesLE b0 b1 b2 b3 :: ws, by simp [bytesToWordsLE, hbw],
          by simp [hwlen], fun i hi => ?_⟩
        cases i with
        | zero => simp [u32At]
        | succ j =>
          simp only [List.getElem!_cons_succ, hget j (Nat.lt_of_succ_lt_succ hi)]
          unfold u32At
          have h4 : ∀ k, (b0 :: b1 :: b2 :: b3 :: rest).getD (4 * (j + 1) + k) 0 =
              rest.getD (4 * j + k) 0 := fun k => by
            rw [show 4 * (j + 1) + k = 4 * j + k + 4 by rw [Nat.mul_succ, Nat.add_right_comm]]
            rfl
          rw [show (b0 :: b1 :: b2 :: b3 :: rest).getD (4 * (j + 1)) 0 = rest.getD (4 * j) 0 from
            by simpa using h4 0, h4 1, h4 2, h4 3]
  have hlen : bs.length = 4 * (bs.length / 4) := by
    have h := Nat.div_add_mod bs.length 4; rw [hmod, Nat.add_zero] at h; exact h.symm
  obtain ⟨ws, hbw, hwlen, hget⟩ := haux (bs.length / 4) bs hlen
  exact ⟨ws, hbw, hwlen, fun i hi => hget i (hwlen ▸ hi)⟩

public theorem readConstNatAux_of_cwords {cwords : BinTree Nat} {f : Nat → Nat} {base : Nat} :
    ∀ nw acc,
      (∀ k < nw, cwords.get? (base + k) = some (f k)) →
      ∃ val : Nat,
        readConstNatAux cwords base nw acc = some val ∧
        (∀ j < nw * 32, (∀ k < nw, f k < u32Bound) →
          val.testBit j = (f (j / 32)).testBit (j % 32)) := by
  intro nw
  induction nw with
  | zero => intro acc _; exact ⟨acc, rfl, fun j hj _ => absurd hj (Nat.not_lt_zero j)⟩
  | succ nw ih =>
    intro acc hget
    have htop := hget nw (Nat.lt_succ_self nw)
    obtain ⟨val, hrec, hbits⟩ := ih (acc * u32Bound + f nw)
      (fun k hk => hget k (Nat.lt_succ_of_lt hk))
    refine ⟨val, by simp only [readConstNatAux, htop, hrec], fun j hj hlt => ?_⟩
    by_cases hlow : j < nw * 32
    · exact hbits j hlow (fun k hk => hlt k (Nat.lt_succ_of_lt hk))
    · have hval_div : ∀ (m a0 v : Nat),
          (∀ k < m, cwords.get? (base + k) = some (f k)) → (∀ k < m, f k < u32Bound) →
          readConstNatAux cwords base m a0 = some v → v / (2 ^ (32 * m)) = a0 := by
        intro m
        induction m with
        | zero =>
          intro a0 v _ _ hr; simp only [readConstNatAux, Option.some.injEq] at hr; subst hr; simp
        | succ m ihm =>
          intro a0 v hg hl hr
          simp only [readConstNatAux, hg m (Nat.lt_succ_self m)] at hr
          have hrec_div := ihm (a0 * u32Bound + f m) v
            (fun k hk => hg k (Nat.lt_succ_of_lt hk)) (fun k hk => hl k (Nat.lt_succ_of_lt hk)) hr
          have hpow : 2 ^ (32 * (m + 1)) = 2 ^ (32 * m) * 2 ^ 32 := by
            rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
          rw [hpow, ← Nat.div_div_eq_div_mul, hrec_div]; unfold u32Bound
          rw [show (4294967296 : Nat) = 2 ^ 32 from rfl, Nat.mul_comm a0 (2 ^ 32),
            Nat.mul_add_div (by decide : 0 < 2 ^ 32),
            Nat.div_eq_of_lt (show f m < 2 ^ 32 from hl m (Nat.lt_succ_self m)), Nat.add_zero]
      have hdiv := hval_div nw (acc * u32Bound + f nw) val
        (fun k hk => hget k (Nat.lt_succ_of_lt hk)) (fun k hk => hlt k (Nat.lt_succ_of_lt hk)) hrec
      have hj_div : j / 32 = nw := bvp_div32_eq hlow hj
      have hj_eq : j = 32 * nw + j % 32 := by rw [← hj_div]; exact (Nat.div_add_mod j 32).symm
      have hmod_lt : j % 32 < 32 := Nat.mod_lt j (by decide)
      rw [hj_div, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      conv => lhs; rw [hj_eq]
      rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, hdiv, show (u32Bound : Nat) = 2 ^ 32 from rfl]
      have hq : 2 ^ 32 = 2 ^ (j % 32) * 2 ^ (32 - j % 32) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hmod_lt)]
      have hmul' : acc * 2 ^ 32 + f nw = f nw + 2 ^ (j % 32) * (acc * 2 ^ (32 - j % 32)) := by
        rw [hq, Nat.add_comm]; congr 1; rw [Nat.mul_left_comm]
      have hsub32 : 32 - j % 32 = (31 - j % 32) + 1 := Nat.succ_sub (Nat.le_of_lt_succ hmod_lt)
      rw [hmul', Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), hsub32, Nat.pow_succ,
        Nat.mul_comm (2 ^ (31 - j % 32)) 2, Nat.mul_left_comm, Nat.add_mul_mod_self_left]

public theorem readConstNatAux_getLsbD {cwords : BinTree Nat} {f : Nat → Nat} {base w val : Nat}
    (hget : ∀ k < (w + 31) / 32, cwords.get? (base + k) = some (f k))
    (hlt : ∀ k < (w + 31) / 32, f k < u32Bound)
    (hr : readConstNatAux cwords base ((w + 31) / 32) 0 = some val)
    {j : Nat} (hj : j < w) :
    (BitVec.ofNat w val).getLsbD j = (f (j / 32)).testBit (j % 32) := by
  have ⟨val', hr', hbits⟩ :=
    readConstNatAux_of_cwords (cwords := cwords) (f := f) (base := base) ((w + 31) / 32) 0 hget
  rw [hr'] at hr; injection hr with heq; subst heq
  rw [BitVec.getLsbD_ofNat, decide_eq_true hj, Bool.true_and]
  exact hbits j (bvp_lt_ceil32 hj) hlt

/-! ## 5. `ValidBVP1 -> ParsedBVP1` (`validBVP1_parse`) -/

private theorem parseVars_drop (bs : List UInt8) (ws : List Nat)
    (hws : ∀ i < ws.length, ws[i]! = u32At bs i) :
    ∀ n (idx : Nat) (acc : BinTree VarEntry),
      8 + 2 * idx + 2 * n ≤ ws.length → idx + n < u32Bound →
      (∀ k < idx, acc.get? k = some ⟨u32At bs (8 + 2 * k), u32At bs (8 + 2 * k + 1)⟩) →
      ∃ vars : BinTree VarEntry,
        parseVars n idx acc (ws.drop (8 + 2 * idx)) =
          some (vars, ws.drop (8 + 2 * (idx + n))) ∧
        ∀ k < idx + n, vars.get? k = some ⟨u32At bs (8 + 2 * k), u32At bs (8 + 2 * k + 1)⟩ := by
  intro n
  induction n with
  | zero => intro idx acc _ _ hacc; exact ⟨acc, by simp [parseVars], by simpa using hacc⟩
  | succ n ih =>
    intro idx acc hlen hlt hacc
    have h0 : 8 + 2 * idx < ws.length := by
      simpa only [Nat.add_zero] using bvp_off_lt (base := 8) (stride := 2) hlen (k := 0) (by decide)
    have h1 : 8 + 2 * idx + 1 < ws.length :=
      bvp_off_lt (base := 8) (stride := 2) hlen (k := 1) (by decide)
    have hdrop : ws.drop (8 + 2 * idx) =
        ws[8 + 2 * idx]! :: ws[8 + 2 * idx + 1]! :: ws.drop (8 + 2 * (idx + 1)) := by
      rw [List.drop_eq_getElem_cons h0, List.drop_eq_getElem_cons h1]
      simp [getElem!_pos, h0, h1, show 8 + 2 * idx + 1 + 1 = 8 + 2 * (idx + 1) by
        rw [Nat.mul_succ]; simp only [Nat.add_assoc]]
    rw [hdrop, hws _ h0, hws _ h1]; unfold parseVars; rw [isU32_u32At, isU32_u32At]
    simp only [Bool.and_self]
    have hidx_lt : idx < u32Bound := Nat.lt_of_le_of_lt (Nat.le_add_right idx (n + 1)) hlt
    have hacc' : ∀ k < idx + 1,
        (acc.insert idx ⟨u32At bs (8 + 2 * idx), u32At bs (8 + 2 * idx + 1)⟩).get? k =
          some ⟨u32At bs (8 + 2 * k), u32At bs (8 + 2 * k + 1)⟩ := fun k hk => by
      by_cases hke : k = idx
      · subst hke; exact radixTree_get?_insert_same acc _ hidx_lt
      · have hk' : k < idx := bvp_lt_of_lt_succ_ne hk hke
        rw [radixTree_get?_insert_ne acc _ hidx_lt (Nat.lt_trans hk' hidx_lt) (Ne.symm hke)]
        exact hacc k hk'
    obtain ⟨vars, hp, hget⟩ :=
      ih (idx + 1) _ (bvp_add_idx_le hlen) (bvp_add_succ_eq.symm ▸ hlt) hacc'
    exact ⟨vars, by rw [bvp_add_succ_eq (idx := idx) (n := n)] at hp; exact hp,
      fun k hk => hget k (bvp_add_succ_eq.symm ▸ hk)⟩

private theorem parseCwords_drop (bs : List UInt8) (ws : List Nat) (nv : Nat)
    (hws : ∀ i < ws.length, ws[i]! = u32At bs i) :
    ∀ n (idx : Nat) (acc : BinTree Nat),
      cwordsOff nv + idx + n ≤ ws.length → idx + n < u32Bound →
      (∀ j < idx, acc.get? j = some (u32At bs (cwordsOff nv + j))) →
      ∃ cwords : BinTree Nat,
        parseCwords n idx acc (ws.drop (cwordsOff nv + idx)) =
          some (cwords, ws.drop (cwordsOff nv + (idx + n))) ∧
        ∀ j < idx + n, cwords.get? j = some (u32At bs (cwordsOff nv + j)) := by
  intro n
  induction n with
  | zero => intro idx acc _ _ hacc; exact ⟨acc, by simp [parseCwords], by simpa using hacc⟩
  | succ n ih =>
    intro idx acc hlen hlt hacc
    have h0 : cwordsOff nv + idx < ws.length := bvp_cword_lt hlen
    have hdrop : ws.drop (cwordsOff nv + idx) =
        ws[cwordsOff nv + idx]! :: ws.drop (cwordsOff nv + (idx + 1)) := by
      rw [List.drop_eq_getElem_cons h0]; simp [getElem!_pos, h0, Nat.add_assoc]
    rw [hdrop, hws _ h0]; unfold parseCwords; rw [isU32_u32At]; dsimp only
    have hidx_lt : idx < u32Bound := Nat.lt_of_le_of_lt (Nat.le_add_right idx (n + 1)) hlt
    have hacc' : ∀ j < idx + 1,
        (acc.insert idx (u32At bs (cwordsOff nv + idx))).get? j =
          some (u32At bs (cwordsOff nv + j)) := fun j hj => by
      by_cases hje : j = idx
      · subst hje; exact radixTree_get?_insert_same acc _ hidx_lt
      · have hj' : j < idx := bvp_lt_of_lt_succ_ne hj hje
        rw [radixTree_get?_insert_ne acc _ hidx_lt (Nat.lt_trans hj' hidx_lt) (Ne.symm hje)]
        exact hacc j hj'
    obtain ⟨cwords, hp, hget⟩ :=
      ih (idx + 1) _ (bvp_cword_step hlen) (bvp_add_succ_eq.symm ▸ hlt) hacc'
    exact ⟨cwords, by rw [bvp_add_succ_eq (idx := idx) (n := n)] at hp; exact hp,
      fun j hj => hget j (bvp_add_succ_eq.symm ▸ hj)⟩

/-- Unified `validNodeAt -> decodeNode` + child-bounds theorem (one 14-branch pass). -/
private theorem decodeNode_of_validNodeAt {bs : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat} {nodes : BinTree ProgNode}
    {nv nc i : Nat}
    (hvars : ∀ k < nv, vars.get? k = some ⟨u32At bs (8 + 2 * k), u32At bs (8 + 2 * k + 1)⟩)
    (hcw : ∀ j < nc, cwords.get? j = some (u32At bs (cwordsOff nv + j)))
    (hnodes : ∀ j < i, ∃ nd : ProgNode, nodes.get? j = some nd ∧
      (u32At bs (nodesOff nv nc + 5 * j) < opEq →
        ∃ e, nd = .bv (u32At bs (nodesOff nv nc + 5 * j + 1)) e) ∧
      (opEq ≤ u32At bs (nodesOff nv nc + 5 * j) → ∃ e, nd = .bool e))
    (hval : validNodeAt bs nv nc i = true) :
    let base := nodesOff nv nc + 5 * i
    ∃ nd : ProgNode,
      (∀ n' : BinTree ProgNode, (∀ k < i, n'.get? k = nodes.get? k) →
        decodeNode vars cwords n' (u32At bs base) (u32At bs (base + 1))
          (u32At bs (base + 2)) (u32At bs (base + 3)) (u32At bs (base + 4)) = some nd) ∧
      (u32At bs base < opEq → ∃ e, nd = .bv (u32At bs (base + 1)) e) ∧
      (opEq ≤ u32At bs base → ∃ e, nd = .bool e) := by
  intro base
  have hgetBv : ∀ idx < i, u32At bs (nodesOff nv nc + 5 * idx) < opEq →
      ∃ e, nodes.get? idx = some (.bv (u32At bs (nodesOff nv nc + 5 * idx + 1)) e) := by
    intro idx hidx hop; obtain ⟨nd, hg, hbv, _⟩ := hnodes idx hidx; obtain ⟨e, rfl⟩ := hbv hop
    exact ⟨e, hg⟩
  have hgetBool : ∀ idx < i, opEq ≤ u32At bs (nodesOff nv nc + 5 * idx) →
      ∃ e, nodes.get? idx = some (.bool e) := by
    intro idx hidx hop; obtain ⟨nd, hg, _, hbo⟩ := hnodes idx hidx; obtain ⟨e, rfl⟩ := hbo hop
    exact ⟨e, hg⟩
  unfold validNodeAt at hval
  dsimp only [opVar, opConst, opExtract, opUmod, opCpop, opAppend, opReplicate, opAshr,
    opUlt, opGetLsbD, opBConst, opBNot, opGateOr, opEq] at hval
  let op := u32At bs base; let w := u32At bs (base + 1)
  let a := u32At bs (base + 2); let b := u32At bs (base + 3); let c := u32At bs (base + 4)
  change (if op ≥ 32 then false
    else if op == 0 then if a ≥ nv then false else u32At bs (8 + 2 * a + 1) == w
    else if op == 1 then
      if (w + 31) / 32 > 0 then decide (a ≤ nc ∧ (w + 31) / 32 ≤ nc - a) else true
    else if op == 2 then if b ≥ i then false else decide (u32At bs (nodesOff nv nc + 5 * b) < 22)
    else if op ≤ 9 then if a ≥ i || b ≥ i then false else
      decide (u32At bs (nodesOff nv nc + 5 * a) < 22 ∧ u32At bs (nodesOff nv nc + 5 * b) < 22 ∧
        u32At bs (nodesOff nv nc + 5 * a + 1) = w ∧ u32At bs (nodesOff nv nc + 5 * b + 1) = w)
    else if op ≤ 16 then if a ≥ i then false else
      decide (u32At bs (nodesOff nv nc + 5 * a) < 22 ∧ u32At bs (nodesOff nv nc + 5 * a + 1) = w)
    else if op == 17 then if a ≥ i || b ≥ i then false else
      decide (u32At bs (nodesOff nv nc + 5 * a) < 22 ∧ u32At bs (nodesOff nv nc + 5 * b) < 22 ∧
        u32At bs (nodesOff nv nc + 5 * a + 1) + u32At bs (nodesOff nv nc + 5 * b + 1) = w)
    else if op == 18 then if a ≥ i then false else
      decide (u32At bs (nodesOff nv nc + 5 * a) < 22 ∧
        u32At bs (nodesOff nv nc + 5 * a + 1) * b = w)
    else if op ≤ 21 then if a ≥ i || b ≥ i then false else
      decide (u32At bs (nodesOff nv nc + 5 * a) < 22 ∧ u32At bs (nodesOff nv nc + 5 * b) < 22 ∧
        u32At bs (nodesOff nv nc + 5 * a + 1) = w)
    else if w ≠ 1 then false
    else if op ≤ 23 then if a ≥ i || b ≥ i then false else
      decide (u32At bs (nodesOff nv nc + 5 * a) < 22 ∧ u32At bs (nodesOff nv nc + 5 * b) < 22 ∧
        u32At bs (nodesOff nv nc + 5 * a + 1) = u32At bs (nodesOff nv nc + 5 * b + 1))
    else if op == 24 then if a ≥ i then false else decide (u32At bs (nodesOff nv nc + 5 * a) < 22)
    else if op == 25 then decide (a < 2)
    else if op == 26 then if a ≥ i then false else decide (u32At bs (nodesOff nv nc + 5 * a) ≥ 22)
    else if op ≤ 30 then if a ≥ i || b ≥ i then false else
      decide (u32At bs (nodesOff nv nc + 5 * a) ≥ 22 ∧ u32At bs (nodesOff nv nc + 5 * b) ≥ 22)
    else if a ≥ i || b ≥ i || c ≥ i then false else
      decide (u32At bs (nodesOff nv nc + 5 * a) ≥ 22 ∧ u32At bs (nodesOff nv nc + 5 * b) ≥ 22 ∧
        u32At bs (nodesOff nv nc + 5 * c) ≥ 22)) = true at hval
  have hop32 := bvp_if_false_false hval; rw [ite_eq_right hop32] at hval
  by_cases h0 : (op == 0) = true
  · rw [ite_eq_left h0] at hval; have hop0 : op = 0 := beq_iff_eq.mp h0
    have ha := bvp_if_false_false hval; rw [ite_eq_right ha] at hval
    have hvw : u32At bs (8 + 2 * a + 1) = w := beq_iff_eq.mp hval
    exact ⟨.bv w (.var (u32At bs (8 + 2 * a))), fun n' _ => by
      show decodeNode vars cwords n' op w a b c = _
      rw [hop0]; dsimp only [decodeNode, Nat.blt, Nat.ble, Nat.beq]
      simp only [hvars a (Nat.lt_of_not_ge ha), hvw, Nat.beq_refl],
      fun _ => ⟨_, rfl⟩, fun hge => False.elim (bvp_not_opEq_eq hop0 (by decide) hge)⟩
  rw [ite_eq_right h0] at hval
  by_cases h1 : (op == 1) = true
  · rw [ite_eq_left h1] at hval; have hop1 : op = 1 := beq_iff_eq.mp h1
    have hcw_ok : ∀ k < (w + 31) / 32,
        cwords.get? (a + k) = some (u32At bs (cwordsOff nv + (a + k))) := fun k hk => by
      have hpos : (w + 31) / 32 > 0 := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
      simp only [hpos, ite_true, decide_eq_true_eq] at hval
      exact hcw (a + k) (bvp_lt_sub_of_le_sub hval.1 hval.2 hk)
    obtain ⟨val, hval_eq, _⟩ := readConstNatAux_of_cwords (cwords := cwords)
      (f := fun k => u32At bs (cwordsOff nv + (a + k))) (base := a) ((w + 31) / 32) 0 hcw_ok
    exact ⟨.bv w (.const (BitVec.ofNat w val)), fun n' _ => by
      show decodeNode vars cwords n' op w a b c = _
      rw [hop1]; dsimp only [decodeNode, Nat.blt, Nat.ble, Nat.beq]; simp only [hval_eq],
      fun _ => ⟨_, rfl⟩, fun hge => False.elim (bvp_not_opEq_eq hop1 (by decide) hge)⟩
  rw [ite_eq_right h1] at hval
  by_cases h2 : (op == 2) = true
  · rw [ite_eq_left h2] at hval; have hop2 : op = 2 := beq_iff_eq.mp h2
    have hb := bvp_if_false_false hval; rw [ite_eq_right hb, decide_eq_true_eq] at hval
    have hblt := Nat.lt_of_not_ge hb; obtain ⟨eb, hgb⟩ := hgetBv b hblt hval
    exact ⟨.bv w (.extract a w eb), fun n' hag => by
      show decodeNode vars cwords n' op w a b c = _
      rw [hop2]; dsimp only [decodeNode, Nat.blt, Nat.ble, Nat.beq]; simp only [hag b hblt, hgb],
      fun _ => ⟨_, rfl⟩, fun hge => False.elim (bvp_not_opEq_eq hop2 (by decide) hge)⟩
  rw [ite_eq_right h2] at hval
  by_cases hle9 : op ≤ 9
  · rw [ite_eq_left hle9] at hval
    have hab := bvp_if_false_false hval; rw [ite_eq_right hab, decide_eq_true_eq] at hval
    have ⟨halt, hblt⟩ := bvp_lt2 hab
    obtain ⟨ea, hga⟩ := hgetBv a halt hval.1; obtain ⟨eb, hgb⟩ := hgetBv b hblt hval.2.1
    let bop : BVBinOp :=
      if op == 3 then .and else if op == 4 then .or else if op == 5 then .xor
      else if op == 6 then .add else if op == 7 then .mul else if op == 8 then .udiv else .umod
    have hge3 := bvp_ge_of_ne (bvp_ge_of_ne (bvp_ge_of_ne (Nat.zero_le op) h0) h1) h2
    have hop_c : op ∈ [3, 4, 5, 6, 7, 8, 9] :=
      bvp_mem_range' (lo := 3) (len := 7) hge3 (Nat.lt_succ_of_le hle9)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop_c
    exact ⟨.bv w (.bin (hval.2.2.1 ▸ ea) bop (hval.2.2.2 ▸ eb)), fun n' hag => by
      show decodeNode vars cwords n' op w a b c = _
      have hga' := (hag a halt).trans hga; have hgb' := (hag b hblt).trans hgb
      rcases hop_c with h | h | h | h | h | h | h <;>
        (dsimp only [bop]; rw [h]; dsimp only [decodeNode, mkBvBin, Nat.blt, Nat.ble, Nat.beq]
         simp only [hga', hgb', hval.2.2.1, hval.2.2.2, Nat.reduceBEq, Bool.false_eq_true,
           ↓reduceIte, ↓reduceDIte]),
      fun _ => ⟨_, rfl⟩, fun hge => False.elim (bvp_not_opEq (Nat.le_trans hle9 (by decide)) hge)⟩
  rw [ite_eq_right hle9] at hval
  by_cases hle16 : op ≤ 16
  · rw [ite_eq_left hle16] at hval
    have ha := bvp_if_false_false hval; rw [ite_eq_right ha, decide_eq_true_eq] at hval
    have halt := Nat.lt_of_not_ge ha; obtain ⟨ea, hga⟩ := hgetBv a halt hval.1
    let uop : BVUnOp :=
      if op == 10 then .not else if op == 11 then .rotateLeft b
      else if op == 12 then .rotateRight b else if op == 13 then .arithShiftRightConst b
      else if op == 14 then .reverse else if op == 15 then .clz else .cpop
    have hop_c : op ∈ [10, 11, 12, 13, 14, 15, 16] :=
      bvp_mem_range' (lo := 10) (len := 7) (Nat.lt_of_not_ge hle9) (Nat.lt_succ_of_le hle16)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop_c
    exact ⟨.bv w (.un uop (hval.2 ▸ ea)), fun n' hag => by
      show decodeNode vars cwords n' op w a b c = _
      have hga' := (hag a halt).trans hga
      rcases hop_c with h | h | h | h | h | h | h <;>
        (dsimp only [uop]; rw [h]; dsimp only [decodeNode, mkBvUn, Nat.blt, Nat.ble, Nat.beq]
         simp only [hga', hval.2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]),
      fun _ => ⟨_, rfl⟩, fun hge => False.elim (bvp_not_opEq (Nat.le_trans hle16 (by decide)) hge)⟩
  rw [ite_eq_right hle16] at hval
  by_cases h17 : (op == 17) = true
  · rw [ite_eq_left h17] at hval; have hop17 : op = 17 := beq_iff_eq.mp h17
    have hab := bvp_if_false_false hval; rw [ite_eq_right hab, decide_eq_true_eq] at hval
    have ⟨halt, hblt⟩ := bvp_lt2 hab
    obtain ⟨ea, hga⟩ := hgetBv a halt hval.1; obtain ⟨eb, hgb⟩ := hgetBv b hblt hval.2.1
    have hw := hval.2.2.symm
    exact ⟨.bv w (.append ea eb hw), fun n' hag => by
      show decodeNode vars cwords n' op w a b c = _
      rw [hop17]; dsimp only [decodeNode, Nat.blt, Nat.ble, Nat.beq]
      simp only [(hag a halt).trans hga, (hag b hblt).trans hgb, hw, ↓reduceDIte],
      fun _ => ⟨_, rfl⟩, fun hge => False.elim (bvp_not_opEq_eq hop17 (by decide) hge)⟩
  rw [ite_eq_right h17] at hval
  by_cases h18 : (op == 18) = true
  · rw [ite_eq_left h18] at hval; have hop18 : op = 18 := beq_iff_eq.mp h18
    have ha := bvp_if_false_false hval; rw [ite_eq_right ha, decide_eq_true_eq] at hval
    have halt := Nat.lt_of_not_ge ha; obtain ⟨ea, hga⟩ := hgetBv a halt hval.1
    have hw := hval.2.symm
    exact ⟨.bv w (.replicate b ea hw), fun n' hag => by
      show decodeNode vars cwords n' op w a b c = _
      rw [hop18]; dsimp only [decodeNode, Nat.blt, Nat.ble, Nat.beq]
      simp only [(hag a halt).trans hga, hw, ↓reduceDIte],
      fun _ => ⟨_, rfl⟩, fun hge => False.elim (bvp_not_opEq_eq hop18 (by decide) hge)⟩
  rw [ite_eq_right h18] at hval
  by_cases hle21 : op ≤ 21
  · rw [ite_eq_left hle21] at hval
    have hab := bvp_if_false_false hval; rw [ite_eq_right hab, decide_eq_true_eq] at hval
    have ⟨halt, hblt⟩ := bvp_lt2 hab
    obtain ⟨ea, hga⟩ := hgetBv a halt hval.1; obtain ⟨eb, hgb⟩ := hgetBv b hblt hval.2.1
    have hge19 := bvp_ge_of_ne (bvp_ge_of_ne (Nat.lt_of_not_ge hle16) h17) h18
    have hop_c : op ∈ [19, 20, 21] :=
      bvp_mem_range' (lo := 19) (len := 3) hge19 (Nat.lt_succ_of_le hle21)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop_c
    rcases hop_c with h | h | h
    · exact ⟨.bv w (.shiftLeft (hval.2.2 ▸ ea) eb), fun n' hag' => by
        show decodeNode vars cwords n' op w a b c = _
        rw [h]; dsimp only [decodeNode, Nat.blt, Nat.ble, Nat.beq]
        simp only [(hag' a halt).trans hga, (hag' b hblt).trans hgb, hval.2.2, ↓reduceDIte],
        fun _ => ⟨_, rfl⟩, fun hge => False.elim (bvp_not_opEq hle21 hge)⟩
    · exact ⟨.bv w (.shiftRight (hval.2.2 ▸ ea) eb), fun n' hag' => by
        show decodeNode vars cwords n' op w a b c = _
        rw [h]; dsimp only [decodeNode, Nat.blt, Nat.ble, Nat.beq]
        simp only [(hag' a halt).trans hga, (hag' b hblt).trans hgb, hval.2.2, ↓reduceDIte],
        fun _ => ⟨_, rfl⟩, fun hge => False.elim (bvp_not_opEq hle21 hge)⟩
    · exact ⟨.bv w (.arithShiftRight (hval.2.2 ▸ ea) eb), fun n' hag' => by
        show decodeNode vars cwords n' op w a b c = _
        rw [h]; dsimp only [decodeNode, Nat.blt, Nat.ble, Nat.beq]
        simp only [(hag' a halt).trans hga, (hag' b hblt).trans hgb, hval.2.2, ↓reduceDIte],
        fun _ => ⟨_, rfl⟩, fun hge => False.elim (bvp_not_opEq hle21 hge)⟩
  rw [ite_eq_right hle21] at hval
  have hw1 : w = 1 := Classical.byContradiction (bvp_if_false_false hval)
  rw [ite_eq_right fun h => h hw1] at hval
  by_cases hle23 : op ≤ 23
  · rw [ite_eq_left hle23] at hval
    have hab := bvp_if_false_false hval; rw [ite_eq_right hab, decide_eq_true_eq] at hval
    have ⟨halt, hblt⟩ := bvp_lt2 hab
    obtain ⟨ea, hga⟩ := hgetBv a halt hval.1; obtain ⟨eb, hgb⟩ := hgetBv b hblt hval.2.1
    have hweq := hval.2.2.symm
    have hop_c : op ∈ [22, 23] :=
      bvp_mem_range' (lo := 22) (len := 2) (Nat.lt_of_not_ge hle21) (Nat.lt_succ_of_le hle23)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop_c
    rcases hop_c with h | h
    · exact ⟨.bool (.literal (.bin ea .eq (hweq ▸ eb))), fun n' hag => by
        show decodeNode vars cwords n' op w a b c = _
        rw [h, hw1]; dsimp only [decodeNode, mkPredBin, Nat.blt, Nat.ble, Nat.beq]
        simp only [(hag a halt).trans hga, (hag b hblt).trans hgb, hweq, ↓reduceDIte],
        fun hlt => False.elim (bvp_not_lt_opEq hle21 hlt), fun _ => ⟨_, rfl⟩⟩
    · exact ⟨.bool (.literal (.bin ea .ult (hweq ▸ eb))), fun n' hag => by
        show decodeNode vars cwords n' op w a b c = _
        rw [h, hw1]; dsimp only [decodeNode, mkPredBin, Nat.blt, Nat.ble, Nat.beq]
        simp only [(hag a halt).trans hga, (hag b hblt).trans hgb, hweq, ↓reduceDIte],
        fun hlt => False.elim (bvp_not_lt_opEq hle21 hlt), fun _ => ⟨_, rfl⟩⟩
  rw [ite_eq_right hle23] at hval
  by_cases h24 : (op == 24) = true
  · rw [ite_eq_left h24] at hval; have hop24 : op = 24 := beq_iff_eq.mp h24
    have ha := bvp_if_false_false hval; rw [ite_eq_right ha, decide_eq_true_eq] at hval
    have halt := Nat.lt_of_not_ge ha; obtain ⟨ea, hga⟩ := hgetBv a halt hval
    exact ⟨.bool (.literal (.getLsbD ea b)), fun n' hag => by
      show decodeNode vars cwords n' op w a b c = _
      rw [hop24, hw1]; dsimp only [decodeNode, Nat.blt, Nat.ble, Nat.beq]
      simp only [(hag a halt).trans hga],
      fun hlt => False.elim (bvp_not_lt_opEq hle21 hlt), fun _ => ⟨_, rfl⟩⟩
  rw [ite_eq_right h24] at hval
  by_cases h25 : (op == 25) = true
  · rw [ite_eq_left h25, decide_eq_true_eq] at hval; have hop25 : op = 25 := beq_iff_eq.mp h25
    exact ⟨.bool (.const (Nat.beq a 1)), fun n' _ => by
      show decodeNode vars cwords n' op w a b c = _
      rw [hop25, hw1]; dsimp only [decodeNode, Nat.blt, Nat.ble]
      rw [show Nat.beq 1 1 = true from rfl, Nat.ble_eq.mpr (Nat.le_of_lt_succ hval)]; rfl,
      fun hlt => False.elim (bvp_not_lt_opEq hle21 hlt), fun _ => ⟨_, rfl⟩⟩
  rw [ite_eq_right h25] at hval
  by_cases h26 : (op == 26) = true
  · rw [ite_eq_left h26] at hval; have hop26 : op = 26 := beq_iff_eq.mp h26
    have ha := bvp_if_false_false hval; rw [ite_eq_right ha, decide_eq_true_eq] at hval
    have halt := Nat.lt_of_not_ge ha; obtain ⟨ea, hga⟩ := hgetBool a halt hval
    exact ⟨.bool (.not ea), fun n' hag => by
      show decodeNode vars cwords n' op w a b c = _
      rw [hop26, hw1]; dsimp only [decodeNode, Nat.blt, Nat.ble, Nat.beq]
      simp only [(hag a halt).trans hga],
      fun hlt => False.elim (bvp_not_lt_opEq hle21 hlt), fun _ => ⟨_, rfl⟩⟩
  rw [ite_eq_right h26] at hval
  by_cases hle30 : op ≤ 30
  · rw [ite_eq_left hle30] at hval
    have hab := bvp_if_false_false hval; rw [ite_eq_right hab, decide_eq_true_eq] at hval
    have ⟨halt, hblt⟩ := bvp_lt2 hab
    obtain ⟨ea, hga⟩ := hgetBool a halt hval.1; obtain ⟨eb, hgb⟩ := hgetBool b hblt hval.2
    let g : Gate :=
      if op == 27 then .and else if op == 28 then .xor else if op == 29 then .beq else .or
    have hge27 := bvp_ge_of_ne (bvp_ge_of_ne (bvp_ge_of_ne (Nat.lt_of_not_ge hle23) h24) h25) h26
    have hop_c : op ∈ [27, 28, 29, 30] :=
      bvp_mem_range' (lo := 27) (len := 4) hge27 (Nat.lt_succ_of_le hle30)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop_c
    exact ⟨.bool (.gate g ea eb), fun n' hag => by
      show decodeNode vars cwords n' op w a b c = _
      have hga' := (hag a halt).trans hga; have hgb' := (hag b hblt).trans hgb
      rcases hop_c with h | h | h | h <;>
        (dsimp only [g]; rw [h, hw1]; dsimp only [decodeNode, mkGateNode, Nat.blt, Nat.ble, Nat.beq]
         simp only [hga', hgb', Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]),
      fun hlt => False.elim (bvp_not_lt_opEq hle21 hlt), fun _ => ⟨_, rfl⟩⟩
  · rw [ite_eq_right hle30] at hval
    have hop31 : op = 31 := bvp_eq_31 hop32 hle30
    have habc := bvp_if_false_false hval; rw [ite_eq_right habc, decide_eq_true_eq] at hval
    have ⟨halt, hblt, hclt⟩ := bvp_lt3 habc
    obtain ⟨ea, hga⟩ := hgetBool a halt hval.1; obtain ⟨eb, hgb⟩ := hgetBool b hblt hval.2.1
    obtain ⟨ec, hgc⟩ := hgetBool c hclt hval.2.2
    exact ⟨.bool (.ite ea eb ec), fun n' hag => by
      show decodeNode vars cwords n' op w a b c = _
      rw [hop31, hw1]; dsimp only [decodeNode, Nat.blt, Nat.ble, Nat.beq]
      simp only [(hag a halt).trans hga, (hag b hblt).trans hgb, (hag c hclt).trans hgc],
      fun hlt => False.elim (bvp_not_lt_opEq hle21 hlt), fun _ => ⟨_, rfl⟩⟩

private theorem parseNodes_drop (bs : List UInt8) (ws : List Nat) (nv nc : Nat)
    (vars : BinTree VarEntry) (cwords : BinTree Nat)
    (hws : ∀ i < ws.length, ws[i]! = u32At bs i)
    (hvars : ∀ k < nv, vars.get? k = some ⟨u32At bs (8 + 2 * k), u32At bs (8 + 2 * k + 1)⟩)
    (hcw : ∀ j < nc, cwords.get? j = some (u32At bs (cwordsOff nv + j))) :
    ∀ n (idx : Nat) (acc : BinTree ProgNode),
      nodesOff nv nc + 5 * idx + 5 * n ≤ ws.length → idx + n < u32Bound →
      (∀ i < idx + n, validNodeAt bs nv nc i = true) →
      (∀ j < idx,
        let base := nodesOff nv nc + 5 * j
        ∃ nd : ProgNode,
          acc.get? j = some nd ∧
          (∀ n' : BinTree ProgNode, (∀ k < j, n'.get? k = acc.get? k) →
            decodeNode vars cwords n' (u32At bs base) (u32At bs (base + 1))
              (u32At bs (base + 2)) (u32At bs (base + 3)) (u32At bs (base + 4)) = some nd) ∧
          (u32At bs base < opEq → ∃ e, nd = .bv (u32At bs (base + 1)) e) ∧
          (opEq ≤ u32At bs base → ∃ e, nd = .bool e)) →
      ∃ nodes : BinTree ProgNode,
        parseNodes vars cwords n idx acc (ws.drop (nodesOff nv nc + 5 * idx)) =
          some (nodes, ws.drop (nodesOff nv nc + 5 * (idx + n))) ∧
        ∀ j < idx + n,
          let base := nodesOff nv nc + 5 * j
          ∃ nd : ProgNode,
            nodes.get? j = some nd ∧
            decodeNode vars cwords nodes (u32At bs base) (u32At bs (base + 1))
              (u32At bs (base + 2)) (u32At bs (base + 3)) (u32At bs (base + 4)) = some nd ∧
            (u32At bs base < opEq → ∃ e, nd = .bv (u32At bs (base + 1)) e) ∧
            (opEq ≤ u32At bs base → ∃ e, nd = .bool e) := by
  intro n
  induction n with
  | zero =>
    intro idx acc _ _ _ hacc
    refine ⟨acc, by simp [parseNodes], fun j hj => ?_⟩
    obtain ⟨nd, hg, hd, hbv, hbo⟩ := hacc j (Nat.add_zero idx ▸ hj)
    exact ⟨nd, hg, hd acc (fun _ _ => rfl), hbv, hbo⟩
  | succ n ih =>
    intro idx acc hlen hlt hvals hacc
    have h0 : nodesOff nv nc + 5 * idx < ws.length := by
      simpa only [Nat.add_zero] using
        bvp_off_lt (base := nodesOff nv nc) (stride := 5) hlen (k := 0) (by decide)
    have h1 := bvp_off_lt (base := nodesOff nv nc) (stride := 5) hlen (k := 1) (by decide)
    have h2 := bvp_off_lt (base := nodesOff nv nc) (stride := 5) hlen (k := 2) (by decide)
    have h3 := bvp_off_lt (base := nodesOff nv nc) (stride := 5) hlen (k := 3) (by decide)
    have h4 := bvp_off_lt (base := nodesOff nv nc) (stride := 5) hlen (k := 4) (by decide)
    have hdrop : ws.drop (nodesOff nv nc + 5 * idx) =
        ws[nodesOff nv nc + 5 * idx]! :: ws[nodesOff nv nc + 5 * idx + 1]! ::
        ws[nodesOff nv nc + 5 * idx + 2]! :: ws[nodesOff nv nc + 5 * idx + 3]! ::
        ws[nodesOff nv nc + 5 * idx + 4]! :: ws.drop (nodesOff nv nc + 5 * (idx + 1)) := by
      rw [List.drop_eq_getElem_cons h0, List.drop_eq_getElem_cons h1,
        List.drop_eq_getElem_cons h2, List.drop_eq_getElem_cons h3, List.drop_eq_getElem_cons h4]
      simp [getElem!_pos, h0, h1, h2, h3, h4,
        show nodesOff nv nc + 5 * idx + 1 + 1 + 1 + 1 + 1 =
          nodesOff nv nc + 5 * (idx + 1) by rw [Nat.mul_succ]; simp only [Nat.add_assoc]]
    rw [hdrop, hws _ h0, hws _ h1, hws _ h2, hws _ h3, hws _ h4]
    have hprev : ∀ j < idx, ∃ nd : ProgNode, acc.get? j = some nd ∧
        (u32At bs (nodesOff nv nc + 5 * j) < opEq →
          ∃ e, nd = .bv (u32At bs (nodesOff nv nc + 5 * j + 1)) e) ∧
        (opEq ≤ u32At bs (nodesOff nv nc + 5 * j) → ∃ e, nd = .bool e) := fun j hj => by
      obtain ⟨nd, hg, _, hbv, hbo⟩ := hacc j hj; exact ⟨nd, hg, hbv, hbo⟩
    have hidx_in : idx < idx + (n + 1) := Nat.lt_add_of_pos_right (Nat.succ_pos n)
    obtain ⟨nd, hdec, hbv, hbo⟩ := decodeNode_of_validNodeAt hvars hcw hprev (hvals idx hidx_in)
    unfold parseNodes
    rw [isU32_u32At, isU32_u32At, isU32_u32At, isU32_u32At, isU32_u32At]
    simp only [Bool.and_self, hdec acc (fun _ _ => rfl)]
    let acc' := acc.insert idx nd
    have hidx_lt : idx < u32Bound := Nat.lt_trans hidx_in hlt
    have hagree : ∀ k < idx, acc'.get? k = acc.get? k := fun k hk =>
      radixTree_get?_insert_ne acc nd hidx_lt (Nat.lt_trans hk hidx_lt) (Nat.ne_of_gt hk)
    have hacc' : ∀ j < idx + 1,
        let base := nodesOff nv nc + 5 * j
        ∃ nd' : ProgNode,
          acc'.get? j = some nd' ∧
          (∀ n' : BinTree ProgNode, (∀ k < j, n'.get? k = acc'.get? k) →
            decodeNode vars cwords n' (u32At bs base) (u32At bs (base + 1))
              (u32At bs (base + 2)) (u32At bs (base + 3)) (u32At bs (base + 4)) = some nd') ∧
          (u32At bs base < opEq → ∃ e, nd' = .bv (u32At bs (base + 1)) e) ∧
          (opEq ≤ u32At bs base → ∃ e, nd' = .bool e) := fun j hj => by
      by_cases hje : j = idx
      · subst hje
        refine ⟨nd, radixTree_get?_insert_same acc nd hidx_lt, fun n' hn' => ?_, hbv, hbo⟩
        exact hdec n' (fun k hk => (hn' k hk).trans (hagree k hk))
      · have hltj : j < idx := bvp_lt_of_lt_succ_ne hj hje
        obtain ⟨nd0, hg0, hd0, hbv0, hbo0⟩ := hacc j hltj
        refine ⟨nd0, by rw [hagree j hltj]; exact hg0, fun n' hn' => ?_, hbv0, hbo0⟩
        exact hd0 n' (fun k hk => (hn' k hk).trans (hagree k (Nat.lt_trans hk hltj)))
    obtain ⟨nodes, hp, hget⟩ := ih (idx + 1) acc' (bvp_add_idx_le hlen)
      (bvp_add_succ_eq.symm ▸ hlt) (fun i hi => hvals i (bvp_add_succ_eq ▸ hi)) hacc'
    exact ⟨nodes, by rw [bvp_add_succ_eq (idx := idx) (n := n)] at hp; exact hp,
      fun j hj => hget j (bvp_add_succ_eq.symm ▸ hj)⟩

/-- Main pure validation-to-parsing soundness theorem:
every `ValidBVP1 bs` byte stream parses via `BVProg.parse bs = some prog` with exact decoded
`vars`, `cwords`, `nodes` tables matching `u32At bs`. -/
public theorem validBVP1_parse {bs : List UInt8} (hv : ValidBVP1 bs) :
    ∃ (vars : BinTree VarEntry) (cwords : BinTree Nat) (nodes : BinTree ProgNode)
      (prog : BVLogicalExpr), ParsedBVP1 bs vars cwords nodes prog := by
  obtain ⟨ws, hbw, hwlen, hws⟩ := bytesToWordsLE_of_mod4 bs hv.len_mod4
  let nv := u32At bs 2; let nn := u32At bs 3; let nc := u32At bs 4; let rt := u32At bs 5
  have hws_len : ws.length = 8 + 2 * nv + nc + 5 * nn := by
    rw [hwlen, ← hv.total_len]; exact Nat.mul_div_cancel_left _ (by decide)
  have h8_le : 8 ≤ ws.length := by
    rw [hws_len]; exact Nat.le_trans (Nat.le_add_right 8 _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hlt8 : ∀ k < 8, k < ws.length := fun k hk => Nat.lt_of_lt_of_le hk h8_le
  have hcons : ws = ws[0]! :: ws[1]! :: ws[2]! :: ws[3]! :: ws[4]! :: ws[5]! :: ws[6]! ::
      ws[7]! :: ws.drop 8 := by
    have hd : ∀ k (hk : k < ws.length), ws.drop k = ws[k]! :: ws.drop (k + 1) := fun k hk => by
      rw [List.drop_eq_getElem_cons hk]; simp [getElem!_pos, hk]
    have h0 := hd 0 (hlt8 0 (by decide)); rw [List.drop_zero] at h0
    conv => lhs; rw [h0, hd 1 (hlt8 1 (by decide)), hd 2 (hlt8 2 (by decide)),
      hd 3 (hlt8 3 (by decide)), hd 4 (hlt8 4 (by decide)), hd 5 (hlt8 5 (by decide)),
      hd 6 (hlt8 6 (by decide)), hd 7 (hlt8 7 (by decide))]
  have hnv_le : 8 + 2 * 0 + 2 * nv ≤ ws.length := by
    rw [hws_len]; simp only [Nat.mul_zero, Nat.add_zero]
    exact Nat.le_trans (Nat.le_add_right _ nc) (Nat.le_add_right _ _)
  have hnc_le : cwordsOff nv + 0 + nc ≤ ws.length := by
    rw [hws_len]; unfold cwordsOff; simp only [Nat.add_zero]; exact Nat.le_add_right _ _
  have hnn_le : nodesOff nv nc + 5 * 0 + 5 * nn ≤ ws.length := by
    rw [hws_len]; unfold nodesOff; simp only [Nat.mul_zero, Nat.add_zero]; exact Nat.le_refl _
  obtain ⟨vars, hpv, hvars⟩ := parseVars_drop bs ws hws nv 0 .empty
    hnv_le (by simpa [nv] using u32At_lt bs 2) (fun _ hk => absurd hk (Nat.not_lt_zero _))
  obtain ⟨cwords, hpc, hcws⟩ := parseCwords_drop bs ws nv hws nc 0 .empty
    hnc_le (by simpa [nc] using u32At_lt bs 4) (fun _ hj => absurd hj (Nat.not_lt_zero _))
  have hvars' : ∀ k < nv, vars.get? k = some ⟨u32At bs (8 + 2 * k), u32At bs (8 + 2 * k + 1)⟩ :=
    fun k hk => hvars k (by simpa using hk)
  have hcws' : ∀ j < nc, cwords.get? j = some (u32At bs (cwordsOff nv + j)) :=
    fun j hj => hcws j (by simpa using hj)
  obtain ⟨nodes, hpn, hnodes⟩ :=
    parseNodes_drop bs ws nv nc vars cwords hws hvars' hcws' nn 0 .empty
      hnn_le (by simpa [nn] using u32At_lt bs 3)
      (fun i hi => hv.nodes_ok i (by simpa [nn] using hi))
      (fun _ hj => absurd hj (Nat.not_lt_zero _))
  obtain ⟨nd_rt, hrt_get, _, _, hrt_bool⟩ := hnodes rt (by simpa [nn, rt] using hv.root_lt)
  obtain ⟨prog, rfl⟩ := hrt_bool hv.root_bool
  have hparse : BVProg.parse bs = some prog := by
    unfold BVProg.parse; rw [hbw]; dsimp only; rw [hcons]; unfold BVProg.parseWords; dsimp only
    rw [hws 0 (hlt8 0 (by decide)), hws 1 (hlt8 1 (by decide)), hws 2 (hlt8 2 (by decide)),
      hws 3 (hlt8 3 (by decide)), hws 4 (hlt8 4 (by decide)), hws 5 (hlt8 5 (by decide)),
      hws 6 (hlt8 6 (by decide)), hws 7 (hlt8 7 (by decide))]
    rw [isU32_u32At, isU32_u32At, isU32_u32At, isU32_u32At, isU32_u32At, isU32_u32At,
      isU32_u32At, isU32_u32At]
    have hmag : Nat.beq (u32At bs 0) bvpMagic = true := by simp [hv.magic_eq, bvMagic, bvpMagic]
    have hver : Nat.beq (u32At bs 1) bvpVersion = true := by simp [hv.ver_eq, bvVersion, bvpVersion]
    have hnp : Nat.blt 0 (u32At bs 3) = true := Nat.blt_eq.mpr hv.nodes_pos
    have hrl : Nat.blt (u32At bs 5) (u32At bs 3) = true := Nat.blt_eq.mpr hv.root_lt
    simp only [hmag, hver, hnp, hrl, Bool.and_self]
    have hpv' : parseVars nv 0 .empty (ws.drop 8) = some (vars, ws.drop (cwordsOff nv)) := by
      simpa [cwordsOff] using hpv
    have hpc' : parseCwords nc 0 .empty (ws.drop (cwordsOff nv)) =
        some (cwords, ws.drop (nodesOff nv nc)) := by simpa [cwordsOff, nodesOff] using hpc
    have hpn' : parseNodes vars cwords nn 0 .empty (ws.drop (nodesOff nv nc)) =
        some (nodes, []) := by
      have hemp : ws.drop (nodesOff nv nc + 5 * (0 + nn)) = [] := by
        rw [List.drop_eq_nil_iff, hws_len]; unfold nodesOff
        simp only [Nat.zero_add]; exact Nat.le_refl _
      rw [hemp] at hpn; simpa using hpn
    change (match parseVars nv 0 .empty (ws.drop 8) with
      | some (vars, r1) => match parseCwords nc 0 .empty r1 with
        | some (cwords, r2) => match parseNodes vars cwords nn 0 .empty r2 with
          | some (nodes, []) => match nodes.get? rt with | some (.bool e) => some e | _ => none
          | _ => none
        | none => none
      | none => none) = some prog
    simp only [hpv', hpc', hpn', hrt_get]
  exact ⟨vars, cwords, nodes, prog, hv, hparse, hvars', hcws',
    fun i hi => by simpa [nv, nn, nc] using hnodes i (by simpa [nn] using hi), hrt_get⟩

public theorem validNodeAt_children {bs : List UInt8} {nv nc i : Nat}
    (hv : validNodeAt bs nv nc i = true) :
    let base := nodesOff nv nc + 5 * i
    let op := u32At bs base
    let w := u32At bs (base + 1)
    let a := u32At bs (base + 2)
    let b := u32At bs (base + 3)
    let c := u32At bs (base + 4)
    op < 32 ∧
    (op = opVar → a < nv ∧ u32At bs (8 + 2 * a + 1) = w) ∧
    (op = opConst → (w + 31) / 32 > 0 → a ≤ nc ∧ (w + 31) / 32 ≤ nc - a) ∧
    (op = opExtract → b < i) ∧
    (opAnd ≤ op ∧ op ≤ opUmod → a < i ∧ b < i) ∧
    (opNot ≤ op ∧ op ≤ opCpop → a < i) ∧
    (op = opAppend → a < i ∧ b < i) ∧
    (op = opReplicate → a < i) ∧
    (opShl ≤ op ∧ op ≤ opAshr → a < i ∧ b < i) ∧
    (opEq ≤ op → w = 1) ∧
    (opEq ≤ op ∧ op ≤ opUlt → a < i ∧ b < i) ∧
    (op = opGetLsbD → a < i) ∧
    (op = opBConst → a < 2) ∧
    (op = opBNot → a < i) ∧
    (opGateAnd ≤ op ∧ op ≤ opGateOr → a < i ∧ b < i) ∧
    (op = opIte → a < i ∧ b < i ∧ c < i) := by
  intro base op w a b c
  unfold validNodeAt at hv
  dsimp only [opVar, opConst, opExtract, opAnd, opUmod, opNot, opCpop, opAppend, opReplicate,
    opShl, opAshr, opEq, opUlt, opGetLsbD, opBConst, opBNot, opGateAnd, opGateOr, opIte] at hv ⊢
  change (if op ≥ 32 then false
    else if op == 0 then if a ≥ nv then false else u32At bs (8 + 2 * a + 1) == w
    else if op == 1 then
      if (w + 31) / 32 > 0 then decide (a ≤ nc ∧ (w + 31) / 32 ≤ nc - a) else true
    else if op == 2 then if b ≥ i then false else decide (u32At bs (nodesOff nv nc + 5 * b) < 22)
    else if op ≤ 9 then if a ≥ i || b ≥ i then false else
      decide (u32At bs (nodesOff nv nc + 5 * a) < 22 ∧ u32At bs (nodesOff nv nc + 5 * b) < 22 ∧
        u32At bs (nodesOff nv nc + 5 * a + 1) = w ∧ u32At bs (nodesOff nv nc + 5 * b + 1) = w)
    else if op ≤ 16 then if a ≥ i then false else
      decide (u32At bs (nodesOff nv nc + 5 * a) < 22 ∧ u32At bs (nodesOff nv nc + 5 * a + 1) = w)
    else if op == 17 then if a ≥ i || b ≥ i then false else
      decide (u32At bs (nodesOff nv nc + 5 * a) < 22 ∧ u32At bs (nodesOff nv nc + 5 * b) < 22 ∧
        u32At bs (nodesOff nv nc + 5 * a + 1) + u32At bs (nodesOff nv nc + 5 * b + 1) = w)
    else if op == 18 then if a ≥ i then false else
      decide (u32At bs (nodesOff nv nc + 5 * a) < 22 ∧
        u32At bs (nodesOff nv nc + 5 * a + 1) * b = w)
    else if op ≤ 21 then if a ≥ i || b ≥ i then false else
      decide (u32At bs (nodesOff nv nc + 5 * a) < 22 ∧ u32At bs (nodesOff nv nc + 5 * b) < 22 ∧
        u32At bs (nodesOff nv nc + 5 * a + 1) = w)
    else if w ≠ 1 then false
    else if op ≤ 23 then if a ≥ i || b ≥ i then false else
      decide (u32At bs (nodesOff nv nc + 5 * a) < 22 ∧ u32At bs (nodesOff nv nc + 5 * b) < 22 ∧
        u32At bs (nodesOff nv nc + 5 * a + 1) = u32At bs (nodesOff nv nc + 5 * b + 1))
    else if op == 24 then if a ≥ i then false else decide (u32At bs (nodesOff nv nc + 5 * a) < 22)
    else if op == 25 then decide (a < 2)
    else if op == 26 then if a ≥ i then false else decide (u32At bs (nodesOff nv nc + 5 * a) ≥ 22)
    else if op ≤ 30 then if a ≥ i || b ≥ i then false else
      decide (u32At bs (nodesOff nv nc + 5 * a) ≥ 22 ∧ u32At bs (nodesOff nv nc + 5 * b) ≥ 22)
    else if a ≥ i || b ≥ i || c ≥ i then false else
      decide (u32At bs (nodesOff nv nc + 5 * a) ≥ 22 ∧ u32At bs (nodesOff nv nc + 5 * b) ≥ 22 ∧
        u32At bs (nodesOff nv nc + 5 * c) ≥ 22)) = true at hv
  have hn32 : ¬ op ≥ 32 := bvp_if_false_false hv
  rw [ite_eq_right hn32] at hv
  have hv1 (h : 0 < op) := by rw [ite_eq_right (bvp_bne_of_gt h)] at hv; exact hv
  have hv2 (h : 1 < op) := by
    have h' := hv1 (Nat.lt_trans (by decide) h)
    rw [ite_eq_right (bvp_bne_of_gt h)] at h'; exact h'
  have hv3 (h : 2 < op) := by
    have h' := hv2 (Nat.lt_trans (by decide) h)
    rw [ite_eq_right (bvp_bne_of_gt h)] at h'; exact h'
  have hv10 (h : 9 < op) := by
    have h' := hv3 (Nat.lt_trans (by decide) h)
    rw [ite_eq_right (Nat.not_le_of_gt h)] at h'; exact h'
  have hv17 (h : 16 < op) := by
    have h' := hv10 (Nat.lt_trans (by decide) h)
    rw [ite_eq_right (Nat.not_le_of_gt h)] at h'; exact h'
  have hv18 (h : 17 < op) := by
    have h' := hv17 (Nat.lt_trans (by decide) h)
    rw [ite_eq_right (bvp_bne_of_gt h)] at h'; exact h'
  have hv19 (h : 18 < op) := by
    have h' := hv18 (Nat.lt_trans (by decide) h)
    rw [ite_eq_right (bvp_bne_of_gt h)] at h'; exact h'
  have hv22 (h : 21 < op) := by
    have h' := hv19 (Nat.lt_trans (by decide) h)
    rw [ite_eq_right (Nat.not_le_of_gt h)] at h'; exact h'
  have hw22 (h : 22 ≤ op) : w = 1 := Classical.byContradiction (bvp_if_false_false (hv22 h))
  have hv22' (h : 21 < op) := by
    have h' := hv22 h; rw [ite_eq_right fun hne => hne (hw22 h)] at h'; exact h'
  have hv24 (h : 23 < op) := by
    have h' := hv22' (Nat.lt_trans (by decide) h)
    rw [ite_eq_right (Nat.not_le_of_gt h)] at h'; exact h'
  have hv25 (h : 24 < op) := by
    have h' := hv24 (Nat.lt_trans (by decide) h)
    rw [ite_eq_right (bvp_bne_of_gt h)] at h'; exact h'
  have hv26 (h : 25 < op) := by
    have h' := hv25 (Nat.lt_trans (by decide) h)
    rw [ite_eq_right (bvp_bne_of_gt h)] at h'; exact h'
  have hv27 (h : 26 < op) := by
    have h' := hv26 (Nat.lt_trans (by decide) h)
    rw [ite_eq_right (bvp_bne_of_gt h)] at h'; exact h'
  have hv31 (h : 30 < op) := by
    have h' := hv27 (Nat.lt_trans (by decide) h)
    rw [ite_eq_right (Nat.not_le_of_gt h)] at h'; exact h'
  refine ⟨Nat.lt_of_not_ge hn32, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hw22, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; rw [h, ite_eq_left (beq_self_eq_true _)] at hv
    have ha := bvp_if_false_false hv
    rw [ite_eq_right ha] at hv; exact ⟨Nat.lt_of_not_ge ha, beq_iff_eq.mp hv⟩
  · intro h hp; have h' := hv1 (h ▸ by decide)
    rw [h, ite_eq_left (beq_self_eq_true _), ite_eq_left hp] at h'; exact decide_eq_true_eq.mp h'
  · intro h; have h' := hv2 (h ▸ by decide); rw [h, ite_eq_left (beq_self_eq_true _)] at h'
    exact Nat.lt_of_not_ge (bvp_if_false_false h')
  · intro h; have h' := hv3 h.1; rw [ite_eq_left h.2] at h'; exact bvp_lt2 (bvp_if_false_false h')
  · intro h; have h' := hv10 h.1; rw [ite_eq_left h.2] at h'
    exact Nat.lt_of_not_ge (bvp_if_false_false h')
  · intro h; have h' := hv17 (h ▸ by decide); rw [h, ite_eq_left (beq_self_eq_true _)] at h'
    exact bvp_lt2 (bvp_if_false_false h')
  · intro h; have h' := hv18 (h ▸ by decide); rw [h, ite_eq_left (beq_self_eq_true _)] at h'
    exact Nat.lt_of_not_ge (bvp_if_false_false h')
  · intro h; have h' := hv19 h.1; rw [ite_eq_left h.2] at h'; exact bvp_lt2 (bvp_if_false_false h')
  · intro h; have h' := hv22' h.1; rw [ite_eq_left h.2] at h'; exact bvp_lt2 (bvp_if_false_false h')
  · intro h; have h' := hv24 (h ▸ by decide); rw [h, ite_eq_left (beq_self_eq_true _)] at h'
    exact Nat.lt_of_not_ge (bvp_if_false_false h')
  · intro h; have h' := hv25 (h ▸ by decide); rw [h, ite_eq_left (beq_self_eq_true _)] at h'
    exact decide_eq_true_eq.mp h'
  · intro h; have h' := hv26 (h ▸ by decide); rw [h, ite_eq_left (beq_self_eq_true _)] at h'
    exact Nat.lt_of_not_ge (bvp_if_false_false h')
  · intro h; have h' := hv27 h.1; rw [ite_eq_left h.2] at h'
    exact bvp_lt2 (bvp_if_false_false h')
  · intro h; exact bvp_lt3 (bvp_if_false_false (hv31 (h ▸ by decide)))

end LeanQbe.T.Examples.Bitblast.Proofs.Lib
