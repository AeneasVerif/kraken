/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Arisca.ArtCore
public import LeanQbe.T.Examples.Arisca.ArtSound
public import LeanQbe.T.Examples.Cec.Seq.Model
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.Aiger19

/-!
# Bridge Between `Cec.Seq.Aiger` / `Aiger19` and `Arisca` (`Cec.Seq.Aiger19Arisca`)

Connects the combinational (`L = 0`) binary AIGER 1.0/1.9 parser and semantics
(`parseAigerSeq`, `parseAiger19`, `AigerSeq.evalComb`) to ARiSCA's independent trusted
parser and semantics (`Arisca.parseAig`, `Arisca.Aig.nodeVal`, `Arisca.Aig.litVal`,
`Arisca.outWord`, `Arisca.outSlice`):
- `AigerSeq.toArisca`: embeds `AigerSeq` into `Arisca.Aig` (swapping gate operands
  `(rhs1, rhs0)` to ARiSCA's `(rhs0, rhs1)`).
- `parseAig_of_parseAigerSeq` & `parseAig_of_parseAiger19`: any combinational (`L = 0`)
  5-field file accepted by `parseAigerSeq` / `parseAiger19` parses under `Arisca.parseAig`
  to `g.toArisca`.
- `toArisca_nodeVal`, `toArisca_litVal`, `toArisca_evalComb`, `toArisca_outWord`,
  `toArisca_outSlice`: semantic agreement between `AigerSeq.evalComb` and ARiSCA evaluation.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Seq

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Arisca

@[expose] public section

/-! ## 1. Embedding `AigerSeq` into `Arisca.Aig` -/

/-- Convert a combinational `AigerSeq` into `Arisca.Aig`. -/
def AigerSeq.toArisca (g : AigerSeq) : Arisca.Aig :=
  ⟨g.M, g.I, g.outs.toList.map UInt32.toNat,
    g.ands.toList.map fun (a, b) => (b.toNat, a.toNat)⟩

/-- Little-endian unsigned `Nat` packed from a list of Booleans (`b_0 + 2*b_1 + ...`). -/
def boolListToNat : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * boolListToNat bs

/-! ## 2. Parser Bridge (`parseAigerSeq` / `parseAiger19` → `Arisca.parseAig`) -/

private theorem drop_map_cons {bs : List UInt8} {pos : Nat} (h : pos < bs.length) :
    (bs.drop pos).map UInt8.toNat =
      bs[pos].toNat :: (bs.drop (pos + 1)).map UInt8.toNat := by
  rw [List.drop_eq_getElem_cons h, List.map_cons]

private theorem parseCh_elim {bs : List UInt8} {pos : Nat} {c : UInt8} {pos' : Nat}
    (h : parseCh bs pos c = some pos') :
    ∃ hlt : pos < bs.length, bs[pos]'hlt = c ∧ pos' = pos + 1 := by
  unfold parseCh at h
  by_cases hlt : pos < bs.length
  · simp only [hlt, ↓reduceDIte] at h
    by_cases hbeq : bs[pos]'hlt = c
    · simp only [hbeq, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      exact ⟨hlt, hbeq, h.symm⟩
    · simp [beq_false_of_ne hbeq] at h
  · simp [hlt] at h

private theorem parseDecAux_pos_lt {bs : List UInt8} :
    ∀ k pos v nd u pos1,
      k = bs.length - pos →
      parseDecAux bs pos v nd = some (u, pos1) →
      (nd = 0 → ∃ hlt : pos < bs.length,
        48 ≤ (bs[pos]'hlt).toNat ∧ (bs[pos]'hlt).toNat ≤ 57) := by
  intro k
  induction k with
  | zero =>
    intro pos v nd u pos1 hk h hnd
    rw [parseDecAux_step] at h
    have hge : ¬ pos < bs.length := by omega
    simp [hge, hnd] at h
  | succ k ih =>
    intro pos v nd u pos1 hk h hnd
    rw [parseDecAux_step] at h
    by_cases hlt : pos < bs.length
    · simp only [hlt, ↓reduceDIte] at h
      by_cases h1 : 48 ≤ (bs[pos]'hlt).toNat <;> by_cases h2 : (bs[pos]'hlt).toNat ≤ 57
      · exact ⟨hlt, h1, h2⟩
      · have h2f : decide ((bs[pos]'hlt).toNat ≤ 57) = false := decide_eq_false h2
        simp [h2f, hnd] at h
      · have h1f : decide (48 ≤ (bs[pos]'hlt).toNat) = false := decide_eq_false h1
        simp [h1f, hnd] at h
      · have h1f : decide (48 ≤ (bs[pos]'hlt).toNat) = false := decide_eq_false h1
        simp [h1f, hnd] at h
    · simp [hlt, hnd] at h

private theorem isDigit_of_bounds {c : Nat} (h1 : 48 ≤ c) (h2 : c ≤ 57) :
    Arisca.isDigit c = true := by
  unfold Arisca.isDigit
  have hb1 : Nat.ble 48 c = true := Nat.ble_eq.mpr h1
  have hb2 : Nat.ble c 57 = true := Nat.ble_eq.mpr h2
  rw [hb1, hb2]

private theorem isDigit_false_of_lt {c : Nat} (h : c < 48) :
    Arisca.isDigit c = false := by
  unfold Arisca.isDigit
  have hb1 : Nat.ble 48 c = false := by
    cases hb : Nat.ble 48 c
    · rfl
    · have := Nat.ble_eq.mp hb; omega
  rw [hb1]

private theorem pnumGo_of_parseDecAux {β : Type} (fail : β) (k : Nat → List Nat → β)
    (bs : List UInt8) (term : UInt8) (ht : term.toNat < 48) :
    ∀ n pos v nd pos1 (u : UInt32),
      n = bs.length - pos →
      v < 2 ^ 32 →
      parseDecAux bs pos v nd = some (u, pos1) →
      parseCh bs pos1 term = some (pos1 + 1) →
      Arisca.pnumGo term.toNat fail k ((bs.drop pos).map UInt8.toNat) v =
        k u.toNat ((bs.drop (pos1 + 1)).map UInt8.toNat) := by
  intro n
  induction n with
  | zero =>
    intro pos v nd pos1 u hk hv hd hc
    rw [parseDecAux_step] at hd
    have hge : ¬ pos < bs.length := by omega
    simp only [hge, ↓reduceDIte] at hd
    split at hd
    · simp at hd
    · simp only [Option.some.injEq, Prod.mk.injEq] at hd
      rcases hd with ⟨_, rfl⟩
      exact absurd (parseCh_elim hc).1 hge
  | succ n ih =>
    intro pos v nd pos1 u hk hv hd hc
    rw [parseDecAux_step] at hd
    by_cases hlt : pos < bs.length
    · simp only [hlt, ↓reduceDIte] at hd
      rw [drop_map_cons hlt]
      by_cases hdig : 48 ≤ bs[pos].toNat ∧ bs[pos].toNat ≤ 57
      · have hdigb : (decide (48 ≤ bs[pos].toNat) && decide (bs[pos].toNat ≤ 57)) = true := by
          simp [hdig.1, hdig.2]
        simp only [hdigb, ↓reduceIte] at hd
        split at hd
        · simp at hd
        · next hov =>
          have hv' : v * 10 + (bs[pos].toNat - 48) < 2 ^ 32 := by
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hov
            omega
          have hstep :
              Arisca.pnumGo term.toNat fail k
                (bs[pos].toNat :: (bs.drop (pos + 1)).map UInt8.toNat) v =
                Arisca.pnumGo term.toNat fail k
                  ((bs.drop (pos + 1)).map UInt8.toNat) (v * 10 + (bs[pos].toNat - 48)) := by
            simp [Arisca.pnumGo, isDigit_of_bounds hdig.1 hdig.2]
          rw [hstep]
          exact ih (pos + 1) (v * 10 + (bs[pos].toNat - 48)) (nd + 1) pos1 u
            (by omega) hv' hd hc
      · have hdigb : (decide (48 ≤ bs[pos].toNat) && decide (bs[pos].toNat ≤ 57)) = false := by
          by_cases h1 : 48 ≤ bs[pos].toNat
          · have h2 : ¬ bs[pos].toNat ≤ 57 := fun h2 => hdig ⟨h1, h2⟩
            simp [decide_eq_false h2]
          · simp [decide_eq_false h1]
        simp only [hdigb, Bool.false_eq_true, ↓reduceIte] at hd
        split at hd
        · simp at hd
        · simp only [Option.some.injEq, Prod.mk.injEq] at hd
          rcases hd with ⟨rfl, rfl⟩
          obtain ⟨_, heq, _⟩ := parseCh_elim hc
          subst heq
          have hu : (UInt32.ofNat v).toNat = v := by
            rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hv]
          rw [hu]
          simp [Arisca.pnumGo, isDigit_false_of_lt ht]
    · simp only [hlt, ↓reduceDIte] at hd
      split at hd
      · simp at hd
      · simp only [Option.some.injEq, Prod.mk.injEq] at hd
        rcases hd with ⟨_, rfl⟩
        exact absurd (parseCh_elim hc).1 hlt

private theorem pnum_of_parseDec_parseCh {β : Type} (fail : β) (k : Nat → List Nat → β)
    {bs : List UInt8} {term : UInt8} {termN : Nat} (htN : termN = term.toNat)
    (ht : term.toNat < 48) {pos pos1 pos2 : Nat} {u : UInt32}
    (hd : parseDec bs pos = some (u, pos1)) (hc : parseCh bs pos1 term = some pos2) :
    Arisca.pnum termN fail ((bs.drop pos).map UInt8.toNat) k =
      k u.toNat ((bs.drop pos2).map UInt8.toNat) := by
  subst htN
  have hc' := parseCh_elim hc
  have hpos2 : pos2 = pos1 + 1 := hc'.2.2
  subst hpos2
  have hc1 : parseCh bs pos1 term = some (pos1 + 1) := hc
  obtain ⟨hpos, h1, h2⟩ := parseDecAux_pos_lt (bs.length - pos) pos 0 0 u pos1 rfl hd rfl
  unfold Arisca.pnum
  rw [drop_map_cons hpos]
  simp only [Arisca.rd, isDigit_of_bounds h1 h2]
  rw [← drop_map_cons hpos]
  exact pnumGo_of_parseDecAux fail k bs term ht (bs.length - pos) pos 0 0 pos1 u rfl
    (by decide) hd hc1

private theorem nat_and_128_eq {c : Nat} (hc : c < 256) :
    (c &&& 128) = if 128 ≤ c then 128 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  by_cases hk : k = 7
  · subst hk
    have hbit : c.testBit 7 = decide (128 ≤ c) := by
      rw [Nat.testBit_eq_decide_div_mod_eq, show (2 : Nat) ^ 7 = 128 from rfl]
      by_cases h : 128 ≤ c
      · have hq : c / 128 = 1 := by omega
        simp [h, hq]
      · have hq : c / 128 = 0 := by omega
        simp [h, hq]
    have h128 : Nat.testBit 128 7 = true := by decide
    rw [h128, Bool.and_true, hbit]
    by_cases h : 128 ≤ c <;> simp [h] <;> decide
  · have h128 : (128 : Nat).testBit k = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      rcases (by omega : k < 7 ∨ 7 < k) with hlt | hgt
      · have hpow : 2 ^ k ∣ 2 ^ 6 := Nat.pow_dvd_pow 2 (by omega)
        obtain ⟨q, hq⟩ := hpow
        have hkpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
        have h128eq : 128 = (2 * q) * 2 ^ k := by
          rw [show (128 : Nat) = 2 * 2 ^ 6 from rfl, hq, Nat.mul_left_comm,
            Nat.mul_comm (2 ^ k) (2 * q)]
        have hdiv : 128 / 2 ^ k = 2 * q := by
          rw [h128eq, Nat.mul_div_cancel _ hkpos]
        simp [hdiv]
      · have hpow : 128 < 2 ^ k := by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 8 ≤ k)
          have : (2 : Nat) ^ 8 = 256 := rfl
          omega
        rw [Nat.div_eq_of_lt hpow]
        decide
    rw [h128, Bool.and_false]
    by_cases h : 128 ≤ c <;> simp [h, h128]

private theorem ble_128_eq_not_and128 {b : UInt8} :
    Nat.ble 128 b.toNat = !((b.toNat &&& 0x80) == 0) := by
  have hlt : b.toNat < 256 := b.toNat_lt
  have hand := nat_and_128_eq hlt
  change Nat.ble 128 b.toNat = !((b.toNat &&& 128) == 0)
  by_cases h : 128 ≤ b.toNat
  · have hb : Nat.ble 128 b.toNat = true := Nat.ble_eq.mpr h
    simp [hb, hand, h]
  · have hb : Nat.ble 128 b.toNat = false := by
      cases hx : Nat.ble 128 b.toNat
      · rfl
      · exact absurd (Nat.ble_eq.mp hx) h
    simp [hb, hand, h]

private theorem pvarGo_of_parseVarintAux {β : Type} (fail : β) (k : Nat → List Nat → β)
    (bs : List UInt8) :
    ∀ n pos x i pos1 (u : UInt32),
      n = 5 - i → i < 5 →
      parseVarintAux bs pos x i = some (u, pos1) →
      Arisca.pvarGo fail k ((bs.drop pos).map UInt8.toNat) x (7 * i) =
        k u.toNat ((bs.drop pos1).map UInt8.toNat) := by
  intro n
  induction n with
  | zero =>
    intro pos x i pos1 u hk hi _
    omega
  | succ n ih =>
    intro pos x i pos1 u hk hi hv
    rw [parseVarintAux_step] at hv
    simp only [hi, ↓reduceIte] at hv
    by_cases hpos : pos < bs.length
    · simp only [hpos, ↓reduceDIte] at hv
      rw [drop_map_cons hpos]
      simp only [Arisca.pvarGo]
      rw [ble_128_eq_not_and128]
      by_cases hhi : (bs[pos].toNat &&& 0x80) == 0
      · simp only [hhi, ↓reduceIte] at hv
        split at hv
        · simp at hv
        · next hov =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hv
          rcases hv with ⟨rfl, rfl⟩
          have hlt32 : x ||| ((bs[pos].toNat &&& 0x7F) <<< (7 * i)) < 2 ^ 32 := by omega
          have hu : (UInt32.ofNat (x ||| ((bs[pos].toNat &&& 0x7F) <<< (7 * i)))).toNat =
              x ||| ((bs[pos].toNat &&& 0x7F) <<< (7 * i)) := by
            rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt32]
          rw [hu]
          have hnot : Bool.not ((bs[pos].toNat &&& 0x80) == 0) = false := by simp [hhi]
          rw [hnot]
          dsimp only
          rfl
      · simp only [hhi, Bool.false_eq_true, ↓reduceIte] at hv
        have hnot : Bool.not ((bs[pos].toNat &&& 0x80) == 0) = true := by simp [hhi]
        rw [hnot]
        dsimp only
        have hi1 : i + 1 < 5 := by
          by_cases hlt5 : i + 1 < 5
          · exact hlt5
          · have heq : i + 1 = 5 := by omega
            rw [parseVarintAux_step] at hv
            simp [heq] at hv
        have hsh : Nat.add (7 * i) 7 = 7 * (i + 1) := by
          change 7 * i + 7 = 7 * (i + 1); omega
        rw [hsh]
        exact ih (pos + 1) _ (i + 1) pos1 u (by omega) hi1 hv
    · simp [hpos] at hv

private theorem pvar_of_parseVarint {β : Type} (fail : β) (k : Nat → List Nat → β)
    {bs : List UInt8} {pos pos1 : Nat} {u : UInt32}
    (hv : parseVarint bs pos = some (u, pos1)) :
    Arisca.pvar fail ((bs.drop pos).map UInt8.toNat) k =
      k u.toNat ((bs.drop pos1).map UInt8.toNat) :=
  pvarGo_of_parseVarintAux fail k bs 5 pos 0 0 pos1 u rfl (by decide) hv

private theorem poutsGo_of_parseAigOutsAux {β : Type} (fail : β)
    (k : List Nat → List Nat → β) (bs : List UInt8) (M : Nat) :
    ∀ cnt pos acc res pos',
      parseAigOutsAux bs M cnt pos acc = some (res, pos') →
      Arisca.poutsGo fail k cnt (acc.toList.map UInt32.toNat).reverse
        ((bs.drop pos).map UInt8.toNat) =
        k (res.toList.map UInt32.toNat) ((bs.drop pos').map UInt8.toNat) := by
  intro cnt
  induction cnt with
  | zero =>
    intro pos acc res pos' h
    simp only [parseAigOutsAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    change k ((acc.toList.map UInt32.toNat).reverse.reverse) _ = _
    rw [List.reverse_reverse]
  | succ cnt ih =>
    intro pos acc res pos' h
    unfold parseAigOutsAux at h
    rcases hd : parseDec bs pos with _ | ⟨lit, pos1⟩
    · simp [hd] at h
    simp only [hd] at h
    split at h
    · simp at h
    · rcases hc : parseCh bs pos1 10 with _ | pos2
      · simp [hc] at h
      simp only [hc] at h
      simp only [Arisca.poutsGo]
      rw [pnum_of_parseDec_parseCh (termN := 10) fail _ rfl (by decide) hd hc]
      have hacc : lit.toNat :: (acc.toList.map UInt32.toNat).reverse =
          ((acc.push lit).toList.map UInt32.toNat).reverse := by
        simp
      rw [hacc]
      exact ih pos2 (acc.push lit) res pos' h

private theorem pandsGo_of_parseAigAndsAux {β : Type} (fail : β)
    (k : List (Nat × Nat) → β) (bs : List UInt8) (I total : Nat)
    (hMax : 2 * (I + total) < 2 ^ 32) :
    ∀ n j pos acc res pos',
      n = total - j → j ≤ total →
      parseAigAndsAux bs I 0 total j pos acc = some (res, pos') →
      Arisca.pandsGo fail k n (2 * (I + 1 + j))
        (acc.toList.map fun (a, b) => (b.toNat, a.toNat)).reverse
        ((bs.drop pos).map UInt8.toNat) =
        k (res.toList.map fun (a, b) => (b.toNat, a.toNat)) := by
  intro n
  induction n with
  | zero =>
    intro j pos acc res pos' hn hj h
    have heq : j = total := by omega
    subst heq
    rw [parseAigAndsAux_step] at h
    simp only [Nat.lt_irrefl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    change k ((acc.toList.map fun (a, b) => (b.toNat, a.toNat)).reverse.reverse) = _
    rw [List.reverse_reverse]
  | succ n ih =>
    intro j pos acc res pos' hn hj h
    have hlt : j < total := by omega
    rw [parseAigAndsAux_step] at h
    simp only [hlt, Nat.add_zero, ↓reduceIte] at h
    rcases hv0 : parseVarint bs pos with _ | ⟨d0, pos1⟩
    · simp [hv0] at h
    simp only [hv0] at h
    by_cases hbad0 : d0 == 0 || decide (2 * (I + 1 + j) < d0.toNat)
    · simp [hbad0] at h
    simp only [hbad0, Bool.false_eq_true, ↓reduceIte] at h
    rcases hv1 : parseVarint bs pos1 with _ | ⟨d1, pos2⟩
    · simp [hv1] at h
    simp only [hv1] at h
    by_cases hbad1 : 2 * (I + 1 + j) - d0.toNat < d1.toNat
    · simp [hbad1] at h
    simp only [hbad1, ↓reduceIte] at h
    let lhs := 2 * (I + 1 + j)
    let r0 := lhs - d0.toNat
    let r1 := r0 - d1.toNat
    have hd0_ne : d0.toNat ≠ 0 := by
      intro h0
      have hd00 : d0 = 0 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0)
      simp [hd00] at hbad0
    have hd0_le : d0.toNat ≤ lhs := by
      cases hx : decide (lhs < d0.toNat)
      · exact Nat.le_of_not_lt (of_decide_eq_false hx)
      · simp [lhs, hx] at hbad0
    have hd1_le : d1.toNat ≤ r0 := by omega
    have hr0_32 : r0 < 2 ^ 32 := by omega
    have hr1_32 : r1 < 2 ^ 32 := by omega
    have hu0 : (UInt32.ofNat r0).toNat = r0 := by
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hr0_32]
    have hu1 : (UInt32.ofNat r1).toNat = r1 := by
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hr1_32]
    change Arisca.pvar fail ((bs.drop pos).map UInt8.toNat) (fun d0n bs1 =>
        Arisca.pvar fail bs1 (fun d1n bs2 =>
          Bool.rec fail
            (Bool.rec fail
              (Arisca.pandsGo fail k n (Nat.add lhs 2)
                ((Nat.sub lhs d0n, Nat.sub (Nat.sub lhs d0n) d1n) ::
                  (acc.toList.map fun (a, b) => (b.toNat, a.toNat)).reverse) bs2)
              (Nat.ble d1n (Nat.sub lhs d0n)))
            (Bool.rec (Nat.ble d0n lhs) false (Nat.beq d0n 0)))) = _
    rw [pvar_of_parseVarint fail _ hv0, pvar_of_parseVarint fail _ hv1]
    have hb0 : Nat.beq d0.toNat 0 = false := by
      cases hx : Nat.beq d0.toNat 0
      · rfl
      · exact absurd (Nat.beq_eq.mp hx) hd0_ne
    have hbl0 : Nat.ble d0.toNat lhs = true := Nat.ble_eq.mpr hd0_le
    have hbl1 : Nat.ble d1.toNat (Nat.sub lhs d0.toNat) = true := Nat.ble_eq.mpr hd1_le
    rw [hb0, hbl0, hbl1]
    dsimp only
    have hacc : (Nat.sub lhs d0.toNat, Nat.sub (Nat.sub lhs d0.toNat) d1.toNat) ::
          (acc.toList.map fun (a, b) => (b.toNat, a.toNat)).reverse =
        ((acc.push (UInt32.ofNat r1, UInt32.ofNat r0)).toList.map
          fun (a, b) => (b.toNat, a.toNat)).reverse := by
      change (r0, r1) :: _ = _
      simp [hu0, hu1, r0, r1, lhs]
    have hlhs2 : Nat.add lhs 2 = 2 * (I + 1 + (j + 1)) := by
      dsimp only [lhs]
      change 2 * (I + 1 + j) + 2 = _
      omega
    rw [hacc, hlhs2]
    exact ih (j + 1) pos2 (acc.push (UInt32.ofNat r1, UInt32.ofNat r0)) res pos'
      (by omega) hlt h

/-- Any combinational (`L = 0`) circuit accepted by `parseAigerSeq` is also accepted by
`Arisca.parseAig` and yields `g.toArisca`. -/
theorem parseAig_of_parseAigerSeq {bs : List UInt8} {g : AigerSeq}
    (h : parseAigerSeq bs = some g) (hL : g.L = 0) :
    Arisca.parseAig (bs.map UInt8.toNat) = some g.toArisca := by
  unfold parseAigerSeq at h
  simp only [bind, Option.bind] at h
  rcases hhdr : parseAigerHdr bs with _ | ⟨hdr, p1⟩ <;> simp only [hhdr] at h
  · simp at h
  rcases hl : parseLatchesAux bs hdr.I hdr.M hdr.L 0 p1 #[] #[] with _ | ⟨lnxt, lrst, p2⟩
  · simp [hl] at h
  simp only [hl] at h
  rcases ho : parseAigOutsAux bs hdr.M hdr.O p2 #[] with _ | ⟨outs, p3⟩
  · simp [ho] at h
  simp only [ho] at h
  rcases ha : parseAigAndsAux bs hdr.I hdr.L hdr.A 0 p3 #[] with _ | ⟨ands, p4⟩
  · simp [ha] at h
  simp only [ha, Option.some.injEq] at h
  subst h
  simp only at hL
  have hhdrL : hdr.L = 0 := hL
  rw [hhdrL] at hl ha
  rw [parseLatchesAux_step] at hl
  simp only [Nat.lt_irrefl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hl
  rcases hl with ⟨_, _, rfl⟩
  unfold parseAigerHdr at hhdr
  simp only [bind, Option.bind] at hhdr
  rcases h0 : parseCh bs 0 97 with _ | pa <;> simp only [h0] at hhdr <;> try (simp at hhdr; done)
  rcases h1 : parseCh bs pa 105 with _ | pi <;> simp only [h1] at hhdr <;> try (simp at hhdr; done)
  rcases h2 : parseCh bs pi 103 with _ | pg <;> simp only [h2] at hhdr <;> try (simp at hhdr; done)
  rcases h3 : parseCh bs pg 32 with _ | ps1 <;> simp only [h3] at hhdr <;> try (simp at hhdr; done)
  rcases h4 : parseDec bs ps1 with _ | ⟨m32, p5⟩ <;>
    simp only [h4] at hhdr <;> try (simp at hhdr; done)
  rcases h5 : parseCh bs p5 32 with _ | p6 <;> simp only [h5] at hhdr <;> try (simp at hhdr; done)
  rcases h6 : parseDec bs p6 with _ | ⟨i32, p7⟩ <;>
    simp only [h6] at hhdr <;> try (simp at hhdr; done)
  rcases h7 : parseCh bs p7 32 with _ | p8 <;> simp only [h7] at hhdr <;> try (simp at hhdr; done)
  rcases h8 : parseDec bs p8 with _ | ⟨l32, p9⟩ <;>
    simp only [h8] at hhdr <;> try (simp at hhdr; done)
  rcases h9 : parseCh bs p9 32 with _ | p10 <;> simp only [h9] at hhdr <;> try (simp at hhdr; done)
  rcases h10 : parseDec bs p10 with _ | ⟨o32, p11⟩ <;>
    simp only [h10] at hhdr <;> try (simp at hhdr; done)
  rcases h11 : parseCh bs p11 32 with _ | p12 <;>
    simp only [h11] at hhdr <;> try (simp at hhdr; done)
  rcases h12 : parseDec bs p12 with _ | ⟨a32, p13⟩ <;>
    simp only [h12] at hhdr <;> try (simp at hhdr; done)
  rcases h13 : parseCh bs p13 10 with _ | p14 <;>
    simp only [h13] at hhdr <;> try (simp at hhdr; done)
  split at hhdr
  · next hchk =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    simp only [Option.some.injEq, Prod.mk.injEq] at hhdr
    rcases hhdr with ⟨rfl, rfl⟩
    obtain ⟨hb0, hc0, rfl⟩ := parseCh_elim h0
    obtain ⟨hb1, hc1, rfl⟩ := parseCh_elim h1
    obtain ⟨hb2, hc2, rfl⟩ := parseCh_elim h2
    obtain ⟨hb3, hc3, rfl⟩ := parseCh_elim h3
    have hL0 : l32.toNat = 0 := by dsimp only at *; omega
    have hMax32 : 2 * (i32.toNat + a32.toNat) < 2 ^ 32 := by
      unfold aigerMaxM at hchk; omega
    unfold Arisca.parseAig
    have hdrop0 : bs.map UInt8.toNat = (bs.drop 0).map UInt8.toNat := by simp
    rw [hdrop0, drop_map_cons hb0, drop_map_cons hb1, drop_map_cons hb2, drop_map_cons hb3]
    simp only [Arisca.rd, hc0, hc1, hc2, hc3]
    have hhdr_ok :
        (Bool.rec false (Bool.rec false (Bool.rec false ((UInt8.toNat 32).beq 32)
          ((UInt8.toNat 103).beq 103)) ((UInt8.toNat 105).beq 105))
          ((UInt8.toNat 97).beq 97) : Bool) = true := by decide
    rw [hhdr_ok]
    dsimp only
    rw [pnum_of_parseDec_parseCh (termN := 32) _ _ rfl (by decide) h4 h5]
    rw [pnum_of_parseDec_parseCh (termN := 32) _ _ rfl (by decide) h6 h7]
    rw [pnum_of_parseDec_parseCh (termN := 32) _ _ rfl (by decide) h8 h9]
    rw [pnum_of_parseDec_parseCh (termN := 32) _ _ rfl (by decide) h10 h11]
    rw [pnum_of_parseDec_parseCh (termN := 10) _ _ rfl (by decide) h12 h13]
    have hchkM : Nat.beq m32.toNat (Nat.add i32.toNat a32.toNat) = true :=
      Nat.beq_eq.mpr (by change m32.toNat = i32.toNat + a32.toNat; omega)
    have hchkL : Nat.beq l32.toNat 0 = true := Nat.beq_eq.mpr hL0
    rw [hchkL]
    dsimp only
    rw [hchkM]
    dsimp only
    have ho' := poutsGo_of_parseAigOutsAux none
      (fun outsL bs' => Arisca.pandsGo none (fun andsL =>
        some (⟨m32.toNat, i32.toNat, outsL, andsL⟩ : Arisca.Aig))
        a32.toNat (Nat.mul 2 (Nat.add i32.toNat 1)) [] bs')
      bs m32.toNat o32.toNat p14 #[] outs p3 ho
    simp only [List.map_nil, List.reverse_nil] at ho'
    rw [ho']
    have ha' := pandsGo_of_parseAigAndsAux none
      (fun andsL =>
        some (⟨m32.toNat, i32.toNat, outs.toList.map UInt32.toNat, andsL⟩ : Arisca.Aig))
      bs i32.toNat a32.toNat hMax32 a32.toNat 0 p3 #[] ands p4 rfl (Nat.zero_le _)
      (by simpa [hL0] using ha)
    simp only [List.map_nil, List.reverse_nil, Nat.add_zero] at ha'
    rw [show Nat.mul 2 (Nat.add i32.toNat 1) = 2 * (i32.toNat + 1 + 0) from
      by change 2 * (i32.toNat + 1) = _; omega, ha']
    simp only [AigerSeq.toArisca, AigerSeq.M]
    rw [← hchk.2]
  · simp at hhdr

/-- Any 5-field combinational (`L = 0`) `Aiger19` circuit accepted by `parseAiger19` is also
accepted by `Arisca.parseAig` and yields `g.base.toArisca`. -/
theorem parseAig_of_parseAiger19 {bs : List UInt8} {g : Aiger19}
    (h : parseAiger19 bs = some g) (hL : g.base.L = 0) (h5 : g.nFields = 5) :
    Arisca.parseAig (bs.map UInt8.toNat) = some g.base.toArisca :=
  parseAig_of_parseAigerSeq (parseAigerSeq_of_parseAiger19 h h5) hL

/-! ## 3. Semantic Agreement (`AigerSeq.evalComb` vs ARiSCA Evaluation) -/

private theorem toArisca_andAt_lt (g : AigerSeq) {i : Nat} (hi : i < g.ands.size) :
    g.toArisca.andAt (g.I + 1 + i) = (g.ands[i].2.toNat, g.ands[i].1.toNat) := by
  simp only [Arisca.Aig.andAt, AigerSeq.toArisca]
  rw [show g.I + 1 + i - g.I - 1 = i by omega]
  have hi' : i < (g.ands.toList.map fun (a, b) => (b.toNat, a.toNat)).length := by
    simpa using hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  simp

private theorem toArisca_andAt_ge (g : AigerSeq) {n : Nat} (hn : g.I + 1 + g.ands.size ≤ n) :
    g.toArisca.andAt n = (0, 0) := by
  simp only [Arisca.Aig.andAt, AigerSeq.toArisca]
  have hle : (g.ands.toList.map fun (a, b) => (b.toNat, a.toNat)).length ≤ n - g.I - 1 := by
    simp only [List.length_map, Array.length_toList]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle, Option.getD_none]

private theorem u32_and1_bne0 (l : UInt32) : ((l &&& 1) != 0) = (l.toNat % 2 == 1) := by
  have h := u32_and1_ne0 l
  rw [h]
  change l.toBitVec.toNat.testBit 0 = (l.toNat % 2 == 1)
  rw [Nat.testBit_zero]
  rfl

/-- Node evaluation equivalence between `g.toArisca` and `g.toAig` when `g.L = 0`. -/
theorem toArisca_nodeVal (g : AigerSeq) (hwf : g.Wf) (hL : g.L = 0)
    (iv : Nat → Bool) (n : Nat) :
    g.toArisca.nodeVal iv n =
      g.toAig.evalNode (AigerSeq.aigEnv (fun i : Fin g.I => iv i.val) (Bits.zero g.L)) n := by
  let ρ := AigerSeq.aigEnv (fun i : Fin g.I => iv i.val) (Bits.zero g.L)
  have hA : g.toAig.A = g.I := by simp [AigerSeq.toAig, hL]
  have hwfA : g.toAig.Wf := AigerSeq.toAig_wf hwf
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      rw [Arisca.Aig.nodeVal_zero, Aig.evalNode_zero]
    · by_cases hnI : n ≤ g.I
      · have hpiI : n ≤ g.toArisca.I := hnI
        rw [Arisca.Aig.nodeVal_pi _ _ _ hn0 hpiI,
          Aig.evalNode_atom _ _ (by omega) (by rw [hA]; exact hnI)]
        dsimp only [ρ, AigerSeq.aigEnv]
        have h1I : 1 ≤ n ∧ n ≤ g.I := ⟨by omega, hnI⟩
        simp [h1I]
      · have hnpiI : ¬ n ≤ g.toArisca.I := hnI
        by_cases hbound : n < g.I + 1 + g.ands.size
        · let i := n - g.I - 1
          have hi : i < g.ands.size := by omega
          have hn_eq : n = g.I + 1 + i := by omega
          have hat : g.toArisca.andAt n = (g.ands[i].2.toNat, g.ands[i].1.toNat) := by
            rw [hn_eq]; exact toArisca_andAt_lt g hi
          have hwf_i := hwf.ands_wf i hi
          have hwf1 : (g.ands[i].1 >>> 1).toNat < n := by rw [hn_eq, hL] at *; omega
          have hwf2 : (g.ands[i].2 >>> 1).toNat < n := by rw [hn_eq, hL] at *; omega
          have hwf1' : (g.toArisca.andAt n).1 / 2 < n := by
            rw [hat, ← u32_lsr1_toNat]; exact hwf2
          have hwf2' : (g.toArisca.andAt n).2 / 2 < n := by
            rw [hat, ← u32_lsr1_toNat]; exact hwf1
          rw [Arisca.Aig.nodeVal_and _ _ _ hn0 hnpiI hwf1' hwf2', hat]
          have hevalGate : g.toAig.evalNode ρ n =
              (g.toAig.evalLit ρ g.ands[i].1 && g.toAig.evalLit ρ g.ands[i].2) := by
            have hn_eq' : n = g.toAig.A + 1 + i := by rw [hA]; exact hn_eq
            rw [hn_eq']
            exact Aig.evalNode_gate hwfA ρ hi
          rw [hevalGate, Bool.and_comm]
          simp only [Arisca.Aig.litVal, Aig.evalLit]
          rw [← u32_lsr1_toNat g.ands[i].1, ← u32_lsr1_toNat g.ands[i].2,
            ← u32_and1_bne0 g.ands[i].1, ← u32_and1_bne0 g.ands[i].2,
            ih _ hwf2, ih _ hwf1]
        · have hge : g.I + 1 + g.ands.size ≤ n := by omega
          have hat : g.toArisca.andAt n = (0, 0) := toArisca_andAt_ge g hge
          have hlt0 : (g.toArisca.andAt n).1 / 2 < n := by rw [hat]; simp; omega
          have hlt0' : (g.toArisca.andAt n).2 / 2 < n := by rw [hat]; simp; omega
          rw [Arisca.Aig.nodeVal_and _ _ _ hn0 hnpiI hlt0 hlt0', hat]
          simp only [Arisca.Aig.litVal, Nat.zero_div, Arisca.Aig.nodeVal_zero]
          have hsz : (Aig.evalNodes g.toAig ρ).size ≤ n := by
            rw [Aig.evalNodes_size, hA]; exact hge
          have hbb : g.toAig.evalNode ρ n = false := by
            simp only [Aig.evalNode, Array.getD_eq_getD_getElem?,
              Array.getElem?_eq_none hsz, Option.getD_none]
          rw [hbb]; decide

/-- Literal evaluation equivalence between `g.toArisca` and `g.evalLit` when `g.L = 0`. -/
theorem toArisca_litVal (g : AigerSeq) (hwf : g.Wf) (hL : g.L = 0)
    (iv : Nat → Bool) (l : UInt32) :
    g.toArisca.litVal iv l.toNat =
      g.evalLit (fun i => iv i.val) (Bits.zero g.L) l := by
  simp only [Arisca.Aig.litVal, AigerSeq.evalLit, Aig.evalLit]
  rw [← u32_lsr1_toNat l, ← u32_and1_bne0 l,
    toArisca_nodeVal g hwf hL iv (l >>> 1).toNat]

/-- Output list agreement between `g.toArisca` and `g.evalComb` when `g.L = 0`. -/
theorem toArisca_evalComb (g : AigerSeq) (hwf : g.Wf) (hL : g.L = 0)
    (iv : Nat → Bool) :
    g.toArisca.outs.map (g.toArisca.litVal iv) = g.evalComb iv := by
  apply List.ext_getElem
  · simp [AigerSeq.toArisca, AigerSeq.evalComb, hwf.outs_sz]
  · intro j hj1 hj2
    simp only [List.length_map, AigerSeq.toArisca] at hj1
    have hjO : j < g.O := by simpa [AigerSeq.evalComb] using hj2
    have hjsz : j < g.outs.size := by rw [hwf.outs_sz]; exact hjO
    simp only [List.getElem_map, AigerSeq.toArisca, AigerSeq.evalComb, List.getElem_ofFn]
    have helem : (g.outs.toList)[j]'(by simpa using hjsz) = g.outs[j] := by simp
    rw [helem, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hjsz, Option.getD_some]
    exact toArisca_litVal g hwf hL iv g.outs[j]

/-- Pointwise output bit agreement for all `j : Nat` (including out-of-bounds `j ≥ g.O`). -/
theorem toArisca_outBit_getD (g : AigerSeq) (hwf : g.Wf) (hL : g.L = 0)
    (iv : Nat → Bool) (j : Nat) :
    g.toArisca.litVal iv (g.toArisca.outs.getD j 0) = (g.evalComb iv).getD j false := by
  by_cases hj : j < g.O
  · have hlen1 : j < g.toArisca.outs.length := by
      simp [AigerSeq.toArisca, hwf.outs_sz, hj]
    have hlen2 : j < (g.evalComb iv).length := by simpa [AigerSeq.evalComb] using hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen1, Option.getD_some]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen2, Option.getD_some]
    have hmap := congrArg (fun xs : List Bool => xs[j]?) (toArisca_evalComb g hwf hL iv)
    simp only [List.getElem?_map, List.getElem?_eq_getElem hlen1,
      List.getElem?_eq_getElem hlen2, Option.map_some, Option.some.injEq] at hmap
    exact hmap
  · have hge1 : g.toArisca.outs.length ≤ j := by
      simp [AigerSeq.toArisca, hwf.outs_sz]; omega
    have hge2 : (g.evalComb iv).length ≤ j := by
      simp [AigerSeq.evalComb]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge1, Option.getD_none]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge2, Option.getD_none]
    simp [Arisca.Aig.litVal, Arisca.Aig.nodeVal_zero]

private theorem outSliceL_range'_eq (g : AigerSeq) (hwf : g.Wf) (hL : g.L = 0)
    (iv : Nat → Bool) (off : Nat) :
    ∀ k s,
      Arisca.outSliceL g.toArisca iv off (List.range' s k) =
        2 ^ s * boolListToNat (((g.evalComb iv).drop (off + s)).take k) := by
  intro k
  induction k with
  | zero =>
    intro s
    simp [List.range', Arisca.outSliceL, boolListToNat]
  | succ k ih =>
    intro s
    rw [List.range'_succ, Arisca.outSliceL, ih (s + 1), toArisca_outBit_getD g hwf hL iv (off + s)]
    have hdrop :
        ((g.evalComb iv).drop (off + s)).take (k + 1) =
          if hlt : off + s < (g.evalComb iv).length then
            (g.evalComb iv)[off + s] :: ((g.evalComb iv).drop (off + (s + 1))).take k
          else [] := by
      by_cases hlt : off + s < (g.evalComb iv).length
      · simp only [hlt, ↓reduceDIte]
        rw [List.drop_eq_getElem_cons hlt, List.take_succ_cons,
          show off + s + 1 = off + (s + 1) by omega]
      · have hge : (g.evalComb iv).length ≤ off + s := Nat.le_of_not_lt hlt
        simp only [hlt, ↓reduceDIte, List.drop_eq_nil_iff.mpr hge, List.take_nil]
    rw [hdrop]
    split
    · next hlt =>
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      simp only [boolListToNat, Nat.pow_succ, Nat.mul_add, Nat.mul_assoc]
    · next hge =>
      have hge' : (g.evalComb iv).length ≤ off + s := Nat.le_of_not_lt hge
      have hge1 : (g.evalComb iv).length ≤ off + (s + 1) := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge', Option.getD_none,
        List.drop_eq_nil_iff.mpr hge1, List.take_nil]
      simp [boolListToNat]

/-- Slice agreement between `Arisca.outSlice` and `AigerSeq.evalComb`. -/
theorem toArisca_outSlice (g : AigerSeq) (hwf : g.Wf) (hL : g.L = 0)
    (iv : Nat → Bool) (off w : Nat) :
    Arisca.outSlice g.toArisca iv off w =
      boolListToNat (((g.evalComb iv).drop off).take w) := by
  unfold Arisca.outSlice
  rw [List.range_eq_range', outSliceL_range'_eq g hwf hL iv off w 0]
  simp

private theorem outWordL_eq_outSliceL (ag : Arisca.Aig) (ρ : Nat → Bool) (js : List Nat) :
    Arisca.outWordL ag ρ js = Arisca.outSliceL ag ρ 0 js := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [Arisca.outWordL, Arisca.outSliceL, ih]

/-- Word-level output agreement between `Arisca.outWord` and `AigerSeq.evalComb`. -/
theorem toArisca_outWord (g : AigerSeq) (hwf : g.Wf) (hL : g.L = 0)
    (iv : Nat → Bool) :
    Arisca.outWord g.toArisca iv = boolListToNat (g.evalComb iv) := by
  unfold Arisca.outWord
  rw [outWordL_eq_outSliceL]
  have hlen : g.toArisca.outs.length = g.O := by simp [AigerSeq.toArisca, hwf.outs_sz]
  rw [hlen, show Arisca.outSliceL g.toArisca iv 0 (List.range g.O) =
    Arisca.outSlice g.toArisca iv 0 g.O from rfl, toArisca_outSlice g hwf hL iv 0 g.O]
  have hlen2 : (g.evalComb iv).length = g.O := by simp [AigerSeq.evalComb]
  rw [← hlen2, List.drop_zero, List.take_length]

end

end LeanQbe.T.Examples.Cec.Seq
