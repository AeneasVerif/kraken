module

public import Kraken.AArch64.Semantics

/-!
# Lemmas for AArch64 NEON Vector Registers (`RegVs`) and Lane Operations
-/

set_option autoImplicit false

public section

namespace RegVs

variable (vregs : RegVs) (r r' : VReg) (v v' : BitVec 128)

@[simp, grind =] theorem get128_set128_same : (vregs.set128 r v).get128 r = v := by
  cases r <;> rfl

@[simp, grind =] theorem get128_set128_of_ne (h : r ≠ r') :
    (vregs.set128 r v).get128 r' = vregs.get128 r' := by
  cases r <;> cases r' <;> first | rfl | exact absurd rfl h

@[grind =] theorem get128_set128 :
    (vregs.set128 r v).get128 r' = if r = r' then v else vregs.get128 r' := by
  split
  · subst r'; exact get128_set128_same ..
  · exact get128_set128_of_ne _ _ _ _ ‹_›

@[simp, grind =] theorem set128_set128_same :
    (vregs.set128 r v).set128 r v' = vregs.set128 r v' := by
  cases r <;> rfl

theorem set128_set128_comm (h : r ≠ r') :
    (vregs.set128 r v).set128 r' v' = (vregs.set128 r' v').set128 r v := by
  cases r <;> cases r' <;> first | rfl | exact absurd rfl h

@[simp, grind =] theorem set128_get128_self : vregs.set128 r (vregs.get128 r) = vregs := by
  cases r <;> rfl

end RegVs

namespace LeanQbe.T.Arm64.Neon

theorem getLsbD_lane {w c : Nat} (x : BitVec w) (k i : Nat) (hi : i < c) :
    (x.lane c k).getLsbD i = x.getLsbD (c * k + i) := by
  simp [BitVec.lane, hi]

theorem getLsbD_ofLanes_fold {w c : Nat} (f : Nat → BitVec c) (hpos : 0 < c) :
    ∀ (n i : Nat), i < w →
      ((List.range n).foldl (fun acc j => acc ||| ((f j).setWidth w <<< (c * j))) 0#w).getLsbD i =
        if i / c < n then (f (i / c)).getLsbD (i % c) else false
  | 0, _, _ => by simp
  | n + 1, i, hi => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih := getLsbD_ofLanes_fold f hpos n i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      ih, hi, decide_true, Bool.true_and]
    have hcn : c * n = n * c := Nat.mul_comm c n
    rcases Nat.lt_or_ge i (c * n) with hlt | hge
    · have hd1 : i / c < n := (Nat.div_lt_iff_lt_mul hpos).mpr (hcn ▸ hlt)
      simp [hlt, hd1, Nat.lt_succ_of_lt hd1]
    · have hge1 : ¬(i / c < n) := fun h => by
        have := (Nat.div_lt_iff_lt_mul hpos).mp h; omega
      rcases Nat.lt_or_ge i (c * (n + 1)) with hlt2 | hge2
      · have hdiv : i / c = n := by
          have := (Nat.div_lt_iff_lt_mul hpos).mpr (Nat.mul_comm c (n + 1) ▸ hlt2)
          have := Nat.div_le_div_right (c := c) hge
          rw [Nat.mul_comm c n, Nat.mul_div_cancel _ hpos] at this
          omega
        have hdm := Nat.div_add_mod i c
        rw [hdiv] at hdm
        simp [hge, hdiv, show i - c * n = i % c by omega,
          Nat.lt_of_le_of_lt (Nat.mod_le i c) hi]
      · have hge2' : ¬(i / c < n + 1) := fun h => by
          have := (Nat.div_lt_iff_lt_mul hpos).mp h; rw [Nat.mul_comm] at hge2; omega
        have hgec : c ≤ i - c * n := by rw [Nat.mul_succ] at hge2; omega
        simp [hge1, hge2', BitVec.getLsbD_of_ge (f n) _ hgec]

theorem getLsbD_ofLanes {w c : Nat} (f : Nat → BitVec c) (hpos : 0 < c) (hdvd : c ∣ w)
    (i : Nat) (hi : i < w) :
    (BitVec.ofLanes w c f).getLsbD i = (f (i / c)).getLsbD (i % c) := by
  rw [BitVec.ofLanes, getLsbD_ofLanes_fold f hpos (w / c) i hi]
  obtain ⟨k, hk⟩ := hdvd
  have hlt : i / c < w / c := by
    rw [hk, Nat.mul_comm c k, Nat.mul_div_cancel k hpos, Nat.div_lt_iff_lt_mul hpos]
    rw [hk, Nat.mul_comm c k] at hi; exact hi
  simp [hlt]

end LeanQbe.T.Arm64.Neon
