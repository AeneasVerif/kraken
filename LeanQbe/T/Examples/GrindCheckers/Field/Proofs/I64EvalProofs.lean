module

public import LeanQbe.T.Examples.GrindCheckers.Field.Program
public import LeanQbe.T.Examples.GrindCheckers.Field.Spec
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.Helpers
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.I64Proofs
import LeanQbe.T.Ops
import LeanQbe.T.OpsLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Loop

/-!
# Verification helpers & tag steps for `frat_i64_eval_expr`

This module proves RPN prefix stepping lemmas, backward WP step combinators, and tag steps
(`tag = 8, 10, 9, 5, 4`) for `frat_i64_eval_expr`. `I64TopProofs` completes the remaining tags
(`11, 0/1, 2/3, 6/7`), `frat_i64_eval_expr_wp`, and `frat_eval_i64_wp`.
-/

namespace LeanQbe.T.Examples.GrindCheckers.Field.Proofs

open LeanQbe.T
open LeanQbe.T.Examples.GrindCheckers.Field
open LeanQbe.T.Examples.GrindCheckers.Field.Wire
open LeanQbe.T.Examples.GrindCheckers.Field.Spec

/-! ## 1. RPN Prefix Stepping & Arithmetic Lemmas -/

/-- Execute `k` prefix steps of `Wire.stepRpnRat` from `(rem, s, stk)`. -/
@[expose] public def runRpnPrefix :
    Nat → Nat → Nat → List Rat → Option (Nat × Nat × List Rat)
  | 0, rem, s, stk => some (rem, s, stk)
  | k + 1, rem, s, stk =>
    match stepRpnRat rem s stk with
    | some (rem', s', stk') => runRpnPrefix k rem' s' stk'
    | none => none

/-- Appending one verified `stepRpnRat` step extends a `k`-step `runRpnPrefix` run. -/
public theorem runRpnPrefix_snoc {k rem s rem' s' rem'' s'' : Nat}
    {stk stk' stk'' : List Rat}
    (hpre : runRpnPrefix k rem s stk = some (rem', s', stk'))
    (hstep : stepRpnRat rem' s' stk' = some (rem'', s'', stk'')) :
    runRpnPrefix (k + 1) rem s stk = some (rem'', s'', stk'') := by
  induction k generalizing rem s stk with
  | zero =>
    simp only [runRpnPrefix] at hpre
    obtain ⟨rfl, rfl, rfl⟩ := hpre
    simp [runRpnPrefix, hstep]
  | succ k ih =>
    simp only [runRpnPrefix] at hpre ⊢
    rcases h1 : stepRpnRat rem s stk with _ | ⟨r1, s1, stk1⟩
    · simp [h1] at hpre
    · simp only [h1] at hpre ⊢
      exact ih hpre

/-- Complete `nOps`-step prefix run ending in `(0, _, [q])` equals `Wire.runRpnRat = some q`. -/
public theorem runRpnRat_of_runRpnPrefix {nOps rem s s' : Nat} {stk : List Rat} {q : Rat}
    (h : runRpnPrefix nOps rem s stk = some (0, s', [q])) :
    runRpnRat nOps rem s stk = some q := by
  induction nOps generalizing rem s stk with
  | zero =>
    simp only [runRpnPrefix] at h
    obtain ⟨rfl, _, rfl⟩ := h
    simp [runRpnRat]
  | succ k ih =>
    simp only [runRpnPrefix] at h
    simp only [runRpnRat]
    rcases h1 : stepRpnRat rem s stk with _ | ⟨r1, s1, stk1⟩
    · simp [h1] at h
    · simp only [h1] at h ⊢
      exact ih h

public theorem umulw64_eq_iff {a b c d : BitVec 64}
    (hlo : a * b = c * d)
    (hhi : BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64) =
      BitVec.ofNat 64 (c.toNat * d.toNat / 2 ^ 64)) :
    a.toNat * b.toNat = c.toNat * d.toNat := by
  have hab : a.toNat * b.toNat < 2 ^ 128 := by
    calc a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt a.isLt b.isLt
      _ = 2 ^ 128 := by decide
  have hcd : c.toNat * d.toNat < 2 ^ 128 := by
    calc c.toNat * d.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt c.isLt d.isLt
      _ = 2 ^ 128 := by decide
  have hmod : a.toNat * b.toNat % 2 ^ 64 = c.toNat * d.toNat % 2 ^ 64 := by
    have h1 := congrArg BitVec.toNat hlo
    simpa [BitVec.toNat_mul] using h1
  have hdiv : a.toNat * b.toNat / 2 ^ 64 = c.toNat * d.toNat / 2 ^ 64 := by
    have h1 := congrArg BitVec.toNat hhi
    simp only [BitVec.toNat_ofNat] at h1
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    exact h1
  omega

public theorem bv64_slot_addr (base idx : BitVec 64) (k : Nat) :
    (base + 24#64 * idx) + (BitVec.ofNat 64 k * 8#64) =
      base + BitVec.ofNat 64 (8 * (3 * idx.toNat + k)) := by
  have h1 : 24#64 * idx = BitVec.ofNat 64 (3 * idx.toNat) * 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by decide : 24 < 2 ^ 64),
      Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
      Nat.mul_comm (3 * idx.toNat % 2 ^ 64) 8, Nat.mul_mod_mod]
    congr 1; omega
  have h2 : BitVec.ofNat 64 (3 * idx.toNat) * 8#64 + BitVec.ofNat 64 k * 8#64 =
      BitVec.ofNat 64 (8 * (3 * idx.toNat + k)) := by
    rw [← BitVec.add_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
    congr 1; omega
  rw [BitVec.add_assoc, h1, h2]

public theorem limbsVal_drop_mask64 {xs : List (BitVec 64)} {i : Nat} (hi : i < xs.length) :
    (limbsVal xs >>> (64 * i)) &&& mask64 = xs[i]!.toNat := by
  exact limbsVal_slice_eq_getElem hi

public theorem nat_mod_two_pow_64 (n : Nat) : n % 2 ^ 64 = n &&& mask64 := by
  rw [show mask64 = 2 ^ 64 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

public theorem nat_shift_drop_one (n pos : Nat) :
    (n >>> (64 * pos)) >>> 64 = n >>> (64 * (pos + 1)) := by
  rw [← Nat.shiftRight_add, show 64 * pos + 64 = 64 * (pos + 1) by omega]

public theorem rat_mul_inv_eq (a b : Rat) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · have hab : a * b ≠ 0 := by
        intro h0
        have := congrArg (· * b⁻¹) h0
        simp only [Rat.mul_assoc, Rat.mul_inv_cancel b hb, Rat.mul_one, Rat.zero_mul] at this
        exact ha this
      have h1 : (a⁻¹ * b⁻¹) * (a * b) = 1 := by
        calc (a⁻¹ * b⁻¹) * (a * b) = a⁻¹ * ((b⁻¹ * b) * a) := by
              rw [Rat.mul_assoc, Rat.mul_assoc, Rat.mul_comm a b]
          _ = a⁻¹ * a := by rw [Rat.inv_mul_cancel b hb, Rat.one_mul]
          _ = 1 := Rat.inv_mul_cancel a ha
      calc (a * b)⁻¹ = (a * b)⁻¹ * 1 := (Rat.mul_one _).symm
        _ = (a * b)⁻¹ * ((a⁻¹ * b⁻¹) * (a * b)) := by rw [← h1]
        _ = (a⁻¹ * b⁻¹) * ((a * b)⁻¹ * (a * b)) := by
            rw [← Rat.mul_assoc, Rat.mul_comm (a * b)⁻¹ _, Rat.mul_assoc]
        _ = a⁻¹ * b⁻¹ := by rw [Rat.inv_mul_cancel _ hab, Rat.mul_one]

public theorem rat_inv_one : (1 : Rat)⁻¹ = 1 := by
  rw [← Rat.mul_one (1 : Rat)⁻¹]
  exact Rat.inv_mul_cancel 1 (by decide)

public theorem natCast_rat_ne_zero {n : Nat} (hn : 0 < n) : (n : Rat) ≠ 0 := by
  intro h
  have := congrArg Rat.num h
  simp at this
  omega

public theorem rat_div_nat_one (n : Nat) : ratOfSigned false n 1 = (n : Rat) := by
  rw [ratOfSigned]
  simp only [Nat.one_ne_zero, ↓reduceIte, Bool.false_eq_true]
  change (n : Rat) / ((1 : Nat) : Rat) = (n : Rat)
  have h1 : ((1 : Nat) : Rat) = 1 := by decide
  rw [h1, Rat.div_def, rat_inv_one, Rat.mul_one]

public theorem rat_pow_inv (a : Rat) (k : Nat) : (a ^ k)⁻¹ = a⁻¹ ^ k := by
  induction k with
  | zero => simp [Rat.pow_zero, rat_inv_one]
  | succ k ih =>
    rw [Rat.pow_succ, Rat.pow_succ, rat_mul_inv_eq, ih]

public theorem zpow_neg_bv64 (a : Rat) (ew : BitVec 64) (hmsb : ew >>> 63#64 ≠ 0#64) :
    a ^ ew.toInt = (a⁻¹) ^ (0#64 - ew).toNat := by
  have hew2 : 2 ^ 63 ≤ ew.toNat := by
    by_cases hlt : ew.toNat < 2 ^ 63
    · exfalso
      apply hmsb
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      change ew.toNat >>> 63 = 0
      rw [Nat.shiftRight_eq_div_pow]
      omega
    · omega
  have hint : ew.toInt = -Int.ofNat (2 ^ 64 - ew.toNat) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have hc : ¬ (2 * ew.toNat < 2 ^ 64) := by omega
    simp only [hc, ↓reduceIte]
    have hlt := ew.isLt
    have hsub : -Int.ofNat (2 ^ 64 - ew.toNat) =
        -((2 ^ 64 : Nat) : Int) + ((ew.toNat : Nat) : Int) := by
      have : Int.ofNat (2 ^ 64 - ew.toNat) = ((2 ^ 64 : Nat) : Int) - ((ew.toNat : Nat) : Int) :=
        Int.ofNat_sub (by omega)
      omega
    rw [hsub]
    omega
  have hsub : (0#64 - ew).toNat = 2 ^ 64 - ew.toNat := by
    rw [BitVec.toNat_sub]
    have hlt := ew.isLt
    change (2 ^ 64 - ew.toNat + 0) % 2 ^ 64 = 2 ^ 64 - ew.toNat
    exact Nat.mod_eq_of_lt (by omega)
  rw [hint, hsub, Rat.zpow_neg]
  change (a ^ (2 ^ 64 - ew.toNat))⁻¹ = a⁻¹ ^ (2 ^ 64 - ew.toNat)
  exact rat_pow_inv a (2 ^ 64 - ew.toNat)

public theorem zpow_nonneg_bv64 (a : Rat) (ew : BitVec 64) (hmsb : ew >>> 63#64 = 0#64) :
    a ^ ew.toInt = a ^ ew.toNat := by
  have h1inv : ((1 : Nat) : Rat)⁻¹ = 1 := by
    change (1 : Rat)⁻¹ = 1
    exact rat_inv_one
  have hewlt : ew.toNat < 2 ^ 63 := by
    have h1 := congrArg BitVec.toNat hmsb
    change ew.toNat >>> 63 = 0 at h1
    rw [Nat.shiftRight_eq_div_pow] at h1
    omega
  have hint : ew.toInt = Int.ofNat ew.toNat := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [show 2 * ew.toNat < 2 ^ 64 by omega, ↓reduceIte]
    rfl
  rw [hint]
  have _ := h1inv
  rfl

public theorem signed_tag10_eq {w : Nat} (isNeg : Bool) (mag : Nat)
    (hneg : isNeg = (w >>> 8 &&& 1 == 1))
    (hmag : mag = w >>> 9) :
    ((if isNeg = true then -↑mag else ↑mag : Int) : Rat) =
      ratOfSigned (if mag == 0 then false else isNeg) mag 1 := by
  subst hneg hmag
  by_cases hm : w >>> 9 = 0
  · simp [hm, ratOfSigned_zero_num]
  · have hnz : (w >>> 9 == 0) = false := beq_false_of_ne hm
    have h1inv : ((1 : Nat) : Rat)⁻¹ = 1 := by
      change (1 : Rat)⁻¹ = 1
      exact rat_inv_one
    simp only [hnz, Bool.false_eq_true, ↓reduceIte]
    rw [ratOfSigned]
    simp only [Nat.one_ne_zero, ↓reduceIte, Rat.div_def, h1inv, Rat.mul_one]
    cases h : (w >>> 8 &&& 1 == 1) <;> simp

public theorem i64StackInv_set0_neg {xs : List (BitVec 64)} {sp : Nat} {a : Rat}
    {rest : List Rat}
    (hsp : 1 ≤ sp) (hinv : I64StackInv xs sp (a :: rest)) :
    let idx := sp - 1
    let news := if xs[3 * idx + 1]! == 0#64 then xs[3 * idx]! else 1#64 - xs[3 * idx]!
    I64StackInv (xs.set (3 * idx) news) sp ((-a) :: rest) := by
  have htop := i64StackInv_top hsp hinv
  rcases htop with ⟨hd, hs, ha⟩
  let idx := sp - 1
  let news := if xs[3 * idx + 1]! == 0#64 then xs[3 * idx]! else 1#64 - xs[3 * idx]!
  let xs' := xs.set (3 * idx) news
  have hlen : xs'.length = xs.length := List.length_set
  have hslot_lt : 3 * idx + 2 < xs.length := by have := hinv.1; omega
  have hx0 : xs'[3 * idx]! = news := by
    rw [getElem!_pos (c := xs') (i := 3 * idx) (by omega), List.getElem_set]
    simp [news, idx]
  have hx1 : xs'[3 * idx + 1]! = xs[3 * idx + 1]! := by
    rw [getElem!_pos xs' (3 * idx + 1) (by omega), List.getElem_set]
    rw [ite_eq_right (by omega)]
    exact (getElem!_pos xs (3 * idx + 1) (by omega)).symm
  have hx2 : xs'[3 * idx + 2]! = xs[3 * idx + 2]! := by
    rw [getElem!_pos xs' (3 * idx + 2) (by omega), List.getElem_set]
    rw [ite_eq_right (by omega)]
    exact (getElem!_pos xs (3 * idx + 2) (by omega)).symm
  have hslot : I64SlotInv xs'[3 * idx]! xs'[3 * idx + 1]! xs'[3 * idx + 2]! (-a) := by
    rw [hx0, hx1, hx2]
    dsimp only [idx, news]
    by_cases hn0 : xs[3 * idx + 1]! = 0#64
    · have hbn : (xs[3 * idx + 1]! == 0#64) = true := beq_iff_eq.mpr hn0
      have ha0 : a = 0 := by
        rw [ha, show xs[3 * idx + 1]!.toNat = 0 by simp [hn0], ratOfSigned_zero_num]
      dsimp only [idx] at hbn ha0 hn0
      simp only [hbn, ↓reduceIte]
      refine ⟨hd, hs, ?_⟩
      simp only [ha0, hn0] at ha ⊢
      simpa [Rat.neg_zero] using ha
    · have hb : (xs[3 * idx + 1]! == 0#64) = false := beq_false_of_ne hn0
      dsimp only [idx] at hb hn0
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rcases hs with hs0 | ⟨hs1, _⟩
      · refine ⟨hd, Or.inr ⟨by rw [hs0]; decide, hn0⟩, ?_⟩
        rw [ha, hs0]
        simpa using (ratOfSigned_neg false xs[3 * (sp - 1) + 1]!.toNat
          xs[3 * (sp - 1) + 2]!.toNat).symm
      · refine ⟨hd, Or.inl (by rw [hs1]; decide), ?_⟩
        rw [ha, hs1]
        simpa using (ratOfSigned_neg true xs[3 * (sp - 1) + 1]!.toNat
          xs[3 * (sp - 1) + 2]!.toNat).symm
  refine i64StackInv_write_range hsp hinv hlen ?_ hslot
  intro j hj
  rw [getElem!_pos xs' j (by omega), List.getElem_set]
  rw [ite_eq_right (by omega)]
  exact (getElem!_pos xs j (by omega)).symm

public theorem i64StackInv_set12_inv {xs : List (BitVec 64)} {sp : Nat} {a : Rat}
    {rest : List Rat}
    (hsp : 1 ≤ sp) (hinv : I64StackInv xs sp (a :: rest))
    (hnum : xs[3 * (sp - 1) + 1]! ≠ 0#64) :
    let idx := sp - 1
    let xs1 := xs.set (3 * idx + 1) xs[3 * idx + 2]!
    let xs2 := xs1.set (3 * idx + 2) xs[3 * idx + 1]!
    I64StackInv xs2 sp (a⁻¹ :: rest) := by
  have htop := i64StackInv_top hsp hinv
  rcases htop with ⟨hd, hs, ha⟩
  let idx := sp - 1
  let xs1 := xs.set (3 * idx + 1) xs[3 * idx + 2]!
  let xs2 := xs1.set (3 * idx + 2) xs[3 * idx + 1]!
  have hlen1 : xs1.length = xs.length := List.length_set
  have hlen2 : xs2.length = xs.length := by rw [List.length_set, hlen1]
  have hslot_lt : 3 * idx + 2 < xs.length := by have := hinv.1; omega
  have hx0 : xs2[3 * idx]! = xs[3 * idx]! := by
    rw [getElem!_pos xs2 (3 * idx) (by omega), List.getElem_set,
      ite_eq_right (by omega), List.getElem_set, ite_eq_right (by omega)]
    exact (getElem!_pos xs (3 * idx) (by omega)).symm
  have hx1 : xs2[3 * idx + 1]! = xs[3 * idx + 2]! := by
    rw [getElem!_pos xs2 (3 * idx + 1) (by omega), List.getElem_set,
      ite_eq_right (by omega), List.getElem_set, ite_eq_left rfl]
  have hx2 : xs2[3 * idx + 2]! = xs[3 * idx + 1]! := by
    rw [getElem!_pos xs2 (3 * idx + 2) (by omega), List.getElem_set, ite_eq_left rfl]
  have hslot : I64SlotInv xs2[3 * idx]! xs2[3 * idx + 1]! xs2[3 * idx + 2]! a⁻¹ := by
    rw [hx0, hx1, hx2]
    refine ⟨hnum, ?_, ?_⟩
    · rcases hs with hs0 | ⟨hs1, _⟩
      · exact Or.inl hs0
      · exact Or.inr ⟨hs1, hd⟩
    · have hnPos : 0 < xs[3 * idx + 1]!.toNat := by
        by_cases h0 : xs[3 * idx + 1]!.toNat = 0
        · exfalso; exact hnum (BitVec.eq_of_toNat_eq (by simpa using h0))
        · omega
      have hdPos : 0 < xs[3 * idx + 2]!.toNat := by
        by_cases h0 : xs[3 * idx + 2]!.toNat = 0
        · exfalso; exact hd (BitVec.eq_of_toNat_eq (by simpa using h0))
        · omega
      rw [ha]
      exact ratOfSigned_inv (xs[3 * idx]! == 1#64) hnPos hdPos
  refine i64StackInv_write_range hsp hinv hlen2 ?_ hslot
  intro j hj
  rw [getElem!_pos xs2 j (by omega), List.getElem_set,
    ite_eq_right (by omega), List.getElem_set, ite_eq_right (by omega)]
  exact (getElem!_pos xs j (by omega)).symm

public theorem stepRpnRat_tag8 {rem s : Nat} {stk : List Rat} (hrem : 1 ≤ rem)
    (htag : (s &&& mask64) &&& 255 = 8) :
    stepRpnRat rem s stk =
      some (rem - 1, s >>> 64, (((s &&& mask64) >>> 8 : Nat) : Rat) :: stk) := by
  unfold stepRpnRat
  rw [ite_eq_right (by omega)]
  dsimp only
  rw [htag]
  rfl

public theorem stepRpnRat_tag10 {rem s : Nat} {stk : List Rat} (hrem : 1 ≤ rem)
    (htag : (s &&& mask64) &&& 255 = 10) :
    let w := s &&& mask64
    let isNeg := w >>> 8 &&& 1 == 1
    let mag := w >>> 9
    let z : Int := if isNeg = true then -↑mag else ↑mag
    stepRpnRat rem s stk = some (rem - 1, s >>> 64, (z : Rat) :: stk) := by
  unfold stepRpnRat
  rw [ite_eq_right (by omega)]
  dsimp only
  rw [htag]
  rfl

public theorem stepRpnRat_tag9 {rem s nl : Nat} {stk : List Rat} (hrem : 1 ≤ rem)
    (htag : (s &&& mask64) &&& 255 = 9)
    (hhi : (s &&& mask64) >>> 24 = 0)
    (hnl : nl = (s &&& mask64) >>> 8 &&& 65535)
    (hnlLe : nl ≤ rem - 1) :
    stepRpnRat rem s stk =
      some ((rem - 1) - nl, (s >>> 64) >>> (64 * nl),
        (((s >>> 64) % 2 ^ (64 * nl) : Nat) : Rat) :: stk) := by
  unfold stepRpnRat
  rw [ite_eq_right (by omega)]
  dsimp only
  rw [htag]
  change (if (s &&& mask64) >>> 24 ≠ 0 then none
    else if rem - 1 < (s &&& mask64) >>> 8 &&& 65535 then none
    else some (rem - 1 - ((s &&& mask64) >>> 8 &&& 65535),
      s >>> 64 >>> (64 * ((s &&& mask64) >>> 8 &&& 65535)),
      ↑(s >>> 64 % 2 ^ (64 * ((s &&& mask64) >>> 8 &&& 65535))) :: stk)) = _
  rw [ite_eq_right (by exact fun h => h hhi), ← hnl, ite_eq_right (by omega)]

public theorem stepRpnRat_tag11 {rem s nl dl : Nat} {stk : List Rat} (hrem : 1 ≤ rem)
    (htag : (s &&& mask64) &&& 255 = 11)
    (hhi : (s &&& mask64) >>> 48 = 0)
    (hnl : nl = (s &&& mask64) >>> 16 &&& 65535)
    (hdl : dl = (s &&& mask64) >>> 32 &&& 65535)
    (hdl0 : dl ≠ 0) (hle : nl + dl ≤ rem - 1)
    (hdnat : ((s >>> 64) >>> (64 * nl)) % 2 ^ (64 * dl) ≠ 0) :
    let w := s &&& mask64
    let isNeg := w >>> 8 &&& 1 == 1
    let nNat := (s >>> 64) % 2 ^ (64 * nl)
    let dNat := ((s >>> 64) >>> (64 * nl)) % 2 ^ (64 * dl)
    let z : Int := if isNeg = true then -↑nNat else ↑nNat
    stepRpnRat rem s stk =
      some ((rem - 1) - (nl + dl), ((s >>> 64) >>> (64 * nl)) >>> (64 * dl),
        ((z : Rat) / (dNat : Rat)) :: stk) := by
  unfold stepRpnRat
  rw [ite_eq_right (by omega)]
  dsimp only
  rw [htag]
  change (if (s &&& mask64) >>> 48 ≠ 0 then none
    else if ((s &&& mask64) >>> 32 &&& 65535 == 0 ||
        decide (rem - 1 < ((s &&& mask64) >>> 16 &&& 65535) +
          ((s &&& mask64) >>> 32 &&& 65535))) = true then none
    else if (s >>> 64 >>> (64 * ((s &&& mask64) >>> 16 &&& 65535)) %
        2 ^ (64 * ((s &&& mask64) >>> 32 &&& 65535)) == 0) = true then none
    else some (rem - 1 - (((s &&& mask64) >>> 16 &&& 65535) +
        ((s &&& mask64) >>> 32 &&& 65535)),
      s >>> 64 >>> (64 * ((s &&& mask64) >>> 16 &&& 65535)) >>>
        (64 * ((s &&& mask64) >>> 32 &&& 65535)),
      ((if ((s &&& mask64) >>> 8 &&& 1 == 1) = true then
          -(↑(s >>> 64 % 2 ^ (64 * ((s &&& mask64) >>> 16 &&& 65535))) : Int)
        else (↑(s >>> 64 % 2 ^ (64 * ((s &&& mask64) >>> 16 &&& 65535))) : Int) : Int) : Rat) /
      ((↑(s >>> 64 >>> (64 * ((s &&& mask64) >>> 16 &&& 65535)) %
        2 ^ (64 * ((s &&& mask64) >>> 32 &&& 65535))) : Nat) : Rat) :: stk)) = _
  rw [ite_eq_right (by exact fun h => h hhi), ← hnl, ← hdl]
  have hc1 : (dl == 0 || decide (rem - 1 < nl + dl)) = false := by
    simp [hdl0, show ¬ (rem - 1 < nl + dl) by omega]
  rw [hc1, ite_eq_right (by decide)]
  have hc2 : (((s >>> 64) >>> (64 * nl) % 2 ^ (64 * dl)) == 0) = false :=
    beq_false_of_ne hdnat
  rw [hc2, ite_eq_right (by decide)]

public theorem stepRpnRat_tag5 {rem s : Nat} {a : Rat} {rest : List Rat} (hrem : 1 ≤ rem)
    (htag : (s &&& mask64) &&& 255 = 5) :
    stepRpnRat rem s (a :: rest) = some (rem - 1, s >>> 64, (-a) :: rest) := by
  unfold stepRpnRat; rw [ite_eq_right (by omega)]; dsimp only; rw [htag]; rfl

public theorem stepRpnRat_tag4 {rem s : Nat} {a : Rat} {rest : List Rat} (hrem : 1 ≤ rem)
    (htag : (s &&& mask64) &&& 255 = 4) (ha : a ≠ 0) :
    stepRpnRat rem s (a :: rest) = some (rem - 1, s >>> 64, a⁻¹ :: rest) := by
  unfold stepRpnRat; rw [ite_eq_right (by omega)]; dsimp only; rw [htag]
  change (if (a == 0) = true then none else some (rem - 1, s >>> 64, a⁻¹ :: rest)) = _
  rw [beq_false_of_ne ha, ite_eq_right (by decide)]

public theorem stepRpnRat_tag0 {rem s : Nat} {b a : Rat} {rest : List Rat} (hrem : 1 ≤ rem)
    (htag : (s &&& mask64) &&& 255 = 0) :
    stepRpnRat rem s (b :: a :: rest) = some (rem - 1, s >>> 64, (a + b) :: rest) := by
  unfold stepRpnRat; rw [ite_eq_right (by omega)]; dsimp only; rw [htag]; rfl

public theorem stepRpnRat_tag1 {rem s : Nat} {b a : Rat} {rest : List Rat} (hrem : 1 ≤ rem)
    (htag : (s &&& mask64) &&& 255 = 1) :
    stepRpnRat rem s (b :: a :: rest) = some (rem - 1, s >>> 64, (a - b) :: rest) := by
  unfold stepRpnRat; rw [ite_eq_right (by omega)]; dsimp only; rw [htag]; rfl

public theorem stepRpnRat_tag2 {rem s : Nat} {b a : Rat} {rest : List Rat} (hrem : 1 ≤ rem)
    (htag : (s &&& mask64) &&& 255 = 2) :
    stepRpnRat rem s (b :: a :: rest) = some (rem - 1, s >>> 64, (a * b) :: rest) := by
  unfold stepRpnRat; rw [ite_eq_right (by omega)]; dsimp only; rw [htag]; rfl

public theorem stepRpnRat_tag3 {rem s : Nat} {b a : Rat} {rest : List Rat} (hrem : 1 ≤ rem)
    (htag : (s &&& mask64) &&& 255 = 3) (hb : b ≠ 0) :
    stepRpnRat rem s (b :: a :: rest) = some (rem - 1, s >>> 64, (a / b) :: rest) := by
  unfold stepRpnRat; rw [ite_eq_right (by omega)]; dsimp only; rw [htag]
  change (if (b == 0) = true then none else some (rem - 1, s >>> 64, a / b :: rest)) = _
  rw [beq_false_of_ne hb, ite_eq_right (by decide)]

public theorem stepRpnRat_tag6 {rem s : Nat} {a : Rat} {rest : List Rat} (hrem : 2 ≤ rem)
    (htag : (s &&& mask64) &&& 255 = 6) :
    stepRpnRat rem s (a :: rest) =
      some (rem - 2, (s >>> 64) >>> 64, (a ^ ((s >>> 64) &&& mask64)) :: rest) := by
  unfold stepRpnRat; rw [ite_eq_right (by omega)]; dsimp only; rw [htag]
  change (if rem - 1 < 1 then none
    else some (rem - 1 - 1, s >>> 64 >>> 64, a ^ (s >>> 64 &&& mask64) :: rest)) = _
  rw [ite_eq_right (by omega)]
  rw [show rem - 1 - 1 = rem - 2 by omega]

public theorem stepRpnRat_tag7 {rem s : Nat} {a : Rat} {rest : List Rat} (hrem : 2 ≤ rem)
    (htag : (s &&& mask64) &&& 255 = 7)
    (hdiv0 : ¬ ((BitVec.ofNat 64 ((s >>> 64) &&& mask64)).toInt < 0 ∧ a = 0)) :
    stepRpnRat rem s (a :: rest) =
      some (rem - 2, (s >>> 64) >>> 64,
        (a ^ (BitVec.ofNat 64 ((s >>> 64) &&& mask64)).toInt) :: rest) := by
  unfold stepRpnRat; rw [ite_eq_right (by omega)]; dsimp only; rw [htag]
  change (if rem - 1 < 1 then none else
    if (decide ((BitVec.ofNat 64 (s >>> 64 &&& mask64)).toInt < 0) && (a == 0)) = true then none
    else some (rem - 1 - 1, s >>> 64 >>> 64,
      a ^ (BitVec.ofNat 64 (s >>> 64 &&& mask64)).toInt :: rest)) = _
  rw [ite_eq_right (by omega)]
  have hc : (decide ((BitVec.ofNat 64 (s >>> 64 &&& mask64)).toInt < 0) && (a == 0)) = false := by
    by_cases h1 : (BitVec.ofNat 64 (s >>> 64 &&& mask64)).toInt < 0
    · have ha : a ≠ 0 := fun h => hdiv0 ⟨h1, h⟩
      simp only [h1, decide_true, Bool.true_and, beq_false_of_ne ha]
    · simp only [h1, decide_false, Bool.false_and]
  rw [hc, ite_eq_right (by decide)]
  rw [show rem - 1 - 1 = rem - 2 by omega]

/-! ## 2. Parametric Step Combinators & Tag Dispatch Helpers -/

public theorem wp_step_cmp_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (o : CmpOp) {a b : Arg Val i64} {k : Tup Val [Ty.bool] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (o.evalBits a.val b.val, ())) m) :
    wp Γ Q X (Expr.let_ (op2 (.cmp o i64 Ty.bool) a b) k) m := by
  rw [wp_let_op2]; dsimp only [OpCode.wp, liftCmp, i64, Ty.hasFloat]
  simpa using hk

public theorem wp_step_mul_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val * b.val, ())) m) :
    wp Γ Q X (Expr.let_ (op2 (.mul i64) a b) k) m := by
  rw [wp_let_op2]; dsimp only [OpCode.wp, lift2, i64, Ty.hasFloat]
  simpa using hk

public theorem wp_step_add_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val + b.val, ())) m) :
    wp Γ Q X (Expr.let_ (op2 (.add i64) a b) k) m := by
  rw [wp_let_op2]; dsimp only [OpCode.wp, lift2, i64, Ty.hasFloat]
  simpa using hk

public theorem wp_step_sub_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val - b.val, ())) m) :
    wp Γ Q X (Expr.let_ (op2 (.sub i64) a b) k) m := by
  rw [wp_let_op2]; dsimp only [OpCode.wp, lift2, i64, Ty.hasFloat]
  simpa using hk

public theorem wp_step_and_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val &&& b.val, ())) m) :
    wp Γ Q X (Expr.let_ (op2 (.and i64) a b) k) m := by
  rw [wp_let_op2]; dsimp only [OpCode.wp, lift2, i64, Ty.hasFloat]
  exact hk

public theorem wp_step_lshr_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val >>> (b.val.toNat % 64), ())) m) :
    wp Γ Q X (Expr.let_ (op2 (.lshr i64) a b) k) m := by
  rw [wp_let_op2]; dsimp only [OpCode.wp, lift2, i64, Ty.hasFloat]
  simpa using hk

public theorem wp_step_sext32_64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val (.bits 32)} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.signExtend 64 a.val, ())) m) :
    wp Γ Q X (Expr.let_ (op1 (.sext 32 64) a) k) m := by
  rw [wp_let_op1]; dsimp only [OpCode.wp]
  exact ⟨by decide, hk⟩

public theorem wp_step_udiv64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hb : b.val ≠ 0#64) (hk : wp Γ Q X (k (a.val / b.val, ())) m) :
    wp Γ Q X (Expr.let_ (op2 (.udiv 64) a b) k) m := by
  rw [wp_let_op2]; dsimp only [OpCode.wp]
  exact ⟨hb, hk⟩

public theorem wp_step_umulw64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64, i64] → Expr Val Cont rs}
    (hk : wp Γ Q X
      (k (a.val * b.val, BitVec.ofNat 64 (a.val.toNat * b.val.toNat / 2 ^ 64), ())) m) :
    wp Γ Q X (Expr.let_ (op2 (.umulw 64) a b) k) m := by
  rw [wp_let_op2]; dsimp only [OpCode.wp]
  exact hk

@[expose] public def ExitOk (Q : Post [i64]) (stkPtr : BitVec 64) (R' : Mem 64 → Prop)
    (stkLen : Nat) : Prop :=
  ∀ (rc : BitVec 64) (stk' : List (BitVec 64)) (ml' : Mem 64),
    (rc = 0#64 ∨ rc = 2#64) →
    stk'.length = stkLen →
    (array64 stkPtr stk' ⋆ R') ml' →
    Q (rc, ()) ml'

@[expose] public def StepJoinOk (wXs : List (BitVec 64)) (stkLen : Nat) (maxStk stkPtr : Val i64)
    (R' : Mem 64 → Prop) (rem s : Nat) (rstk : List Rat) (J : Cont [i64, i64]) : Prop :=
  ∀ (pos' sp' : Val i64) (stk' : List (BitVec 64)) (rstk' : List Rat)
    (rem' s' : Nat) (ml' : Mem 64),
    pos'.toNat ≤ wXs.length →
    sp'.toNat ≤ maxStk.toNat →
    stk'.length = stkLen →
    I64StackInv stk' sp'.toNat rstk' →
    stepRpnRat rem s rstk = some (rem', s', rstk') →
    rem' = wXs.length - pos'.toNat →
    s' = limbsVal wXs >>> (64 * pos'.toNat) →
    (array64 stkPtr stk' ⋆ R') ml' →
    J (pos', sp', ()) ml'

public theorem wp_forward_join2 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {wXs : List (BitVec 64)} {stkLen : Nat} {maxStk stkPtr : Val i64}
    {R' : Mem 64 → Prop} {rem s : Nat} {rstk : List Rat}
    {Js : Cont [i64, i64]}
    {rest : Tup Cont [[i64, i64]] → Expr Val Cont [i64]}
    (hJs : StepJoinOk wXs stkLen maxStk stkPtr R' rem s rstk Js)
    (hk : ∀ (J' : Cont [i64, i64]),
      StepJoinOk wXs stkLen maxStk stkPtr R' rem s rstk J' →
      wp Γ Q X (rest (J', ())) m) :
    wp Γ Q X
      (Expr.group
        (fun (_Js_1 : Tup Cont [[i64, i64]]) =>
          Blocks.cons
            (fun (p : Tup Val [i64, i64]) =>
              Expr.jump Js (Arg.var p.fst, Arg.var p.snd.fst, ()))
            Blocks.nil)
        rest)
      m := by
  refine wp_join
    (fun (p : Tup Val [i64, i64]) => Expr.jump Js (Arg.var p.fst, Arg.var p.snd.fst, ()))
    (fun J' => rest (J', ())) (fun p ml => Js p ml) ?_ ?_
  · intro ⟨a, b, ⟨⟩⟩ ml hml
    rw [wp_jump]
    exact hml
  · intro J' hJ'
    apply hk J'
    intro pos' sp' stk' rstk' rem' s' ml' hp hs hlen hinv hstep hrem hs' hm'
    exact hJ' (pos', sp', ()) ml'
      (hJs pos' sp' stk' rstk' rem' s' ml' hp hs hlen hinv hstep hrem hs' hm')

public theorem wp_store_slot3 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {xs : List (BitVec 64)} {idx : BitVec 64} {slotPtr : BitVec 64}
    {sv nv dv : Arg Val i64} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs}
    (hptr : slotPtr = base + 24#64 * idx)
    (hlt : 3 * idx.toNat + 2 < xs.length)
    (hm : (array64 base xs ⋆ R) m)
    (hk : ∀ xs' m',
      xs'.length = xs.length →
      xs'[3 * idx.toNat]! = sv.val →
      xs'[3 * idx.toNat + 1]! = nv.val →
      xs'[3 * idx.toNat + 2]! = dv.val →
      (∀ j, j < 3 * idx.toNat → xs'[j]! = xs[j]!) →
      (∀ j, 3 * idx.toNat + 3 ≤ j → j < xs.length → xs'[j]! = xs[j]!) →
      (array64 base xs' ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun (p0 : Tup Val [i64]) =>
       Expr.let_ (op2 (.add i64) (Arg.var slotPtr) (Arg.var p0.fst)) fun (p1 : Tup Val [i64]) =>
       Expr.store sv (Arg.var p1.fst)
         (Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun (p2 : Tup Val [i64]) =>
          Expr.let_ (op2 (.add i64) (Arg.var slotPtr) (Arg.var p2.fst)) fun (p3 : Tup Val [i64]) =>
          Expr.store nv (Arg.var p3.fst)
            (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64)) fun (p4 : Tup Val [i64]) =>
             Expr.let_ (op2 (.add i64) (Arg.var slotPtr) (Arg.var p4.fst))
               fun (p5 : Tup Val [i64]) =>
               Expr.store dv (Arg.var p5.fst) k))) m := by
  refine wp_step_mul_i64 ?_
  refine wp_step_add_i64 ?_
  have ha0 : (Arg.var (t := i64) (slotPtr + 0#64 * 8#64)).val =
      base + BitVec.ofNat 64 (8 * (3 * idx.toNat + 0)) := by
    rw [Arg.val, hptr]; exact bv64_slot_addr base idx 0
  refine wp_store_array64 ha0 (by omega) hm ?_
  intro m1 hm1
  refine wp_step_mul_i64 ?_
  refine wp_step_add_i64 ?_
  have ha1 : (Arg.var (t := i64) (slotPtr + 1#64 * 8#64)).val =
      base + BitVec.ofNat 64 (8 * (3 * idx.toNat + 1)) := by
    rw [Arg.val, hptr]; exact bv64_slot_addr base idx 1
  refine wp_store_array64 ha1 (by simp; omega) hm1 ?_
  intro m2 hm2
  refine wp_step_mul_i64 ?_
  refine wp_step_add_i64 ?_
  have ha2 : (Arg.var (t := i64) (slotPtr + 2#64 * 8#64)).val =
      base + BitVec.ofNat 64 (8 * (3 * idx.toNat + 2)) := by
    rw [Arg.val, hptr]; exact bv64_slot_addr base idx 2
  refine wp_store_array64 ha2 (by simp; omega) hm2 ?_
  intro m3 hm3
  let xs1 := xs.set (3 * idx.toNat) sv.val
  let xs2 := xs1.set (3 * idx.toNat + 1) nv.val
  let xs3 := xs2.set (3 * idx.toNat + 2) dv.val
  have hlen1 : xs1.length = xs.length := List.length_set
  have hlen2 : xs2.length = xs.length := by rw [List.length_set, hlen1]
  have hlen3 : xs3.length = xs.length := by rw [List.length_set, hlen2]
  refine hk xs3 m3 hlen3 ?_ ?_ ?_ ?_ ?_ hm3
  · rw [getElem!_pos xs3 (3 * idx.toNat) (by omega), List.getElem_set,
      ite_eq_right (by omega), List.getElem_set, ite_eq_right (by omega),
      List.getElem_set, ite_eq_left rfl]
  · rw [getElem!_pos xs3 (3 * idx.toNat + 1) (by omega), List.getElem_set,
      ite_eq_right (by omega), List.getElem_set, ite_eq_left rfl]
  · rw [getElem!_pos xs3 (3 * idx.toNat + 2) (by omega), List.getElem_set, ite_eq_left rfl]
  · intro j hj
    rw [getElem!_pos xs3 j (by omega), List.getElem_set, ite_eq_right (by omega),
      List.getElem_set, ite_eq_right (by omega), List.getElem_set, ite_eq_right (by omega)]
    exact (getElem!_pos xs j (by omega)).symm
  · intro j hj1 hj2
    rw [getElem!_pos xs3 j (by omega), List.getElem_set, ite_eq_right (by omega),
      List.getElem_set, ite_eq_right (by omega), List.getElem_set, ite_eq_right (by omega)]
    exact (getElem!_pos xs j (by omega)).symm

public theorem eval_tag8_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {wXs stk : List (BitVec 64)} {stkPtr maxStk pos pos1 sp ld tag : Val i64}
    {R' : Mem 64 → Prop} {ml : Mem 64} {rstk : List Rat}
    {Js : Cont [i64, i64]}
    {rest : Tup Cont [[i64, i64]] → Expr Val Cont [i64]}
    (hposLt : pos.toNat < wXs.length)
    (hwLen : wXs.length < 2 ^ 64)
    (hpos1 : pos1 = pos + 1#64)
    (hmaxStk : 3 * maxStk.toNat ≤ stk.length)
    (_hspLe : sp.toNat ≤ maxStk.toNat)
    (hld : ld = wXs[pos.toNat]!)
    (htag : tag = ld &&& 255#64)
    (hinv : I64StackInv stk sp.toNat rstk)
    (hm : (array64 stkPtr stk ⋆ R') ml)
    (hExit : ExitOk Q stkPtr R' stk.length)
    (hJs : StepJoinOk wXs stk.length maxStk stkPtr R'
      (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk Js)
    (hRest : tag ≠ 8#64 →
      ∀ (J' : Cont [i64, i64]),
        StepJoinOk wXs stk.length maxStk stkPtr R'
          (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk J' →
        wp Γ Q X (rest (J', ())) ml) :
    wp Γ Q X
      (Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var tag) (Arg.imm 8#64))
        fun (p9 : Tup Val [Ty.bool]) =>
        Expr.jnz (Arg.var p9.fst)
          (Expr.let_ (op2 (.cmp CmpOp.uge i64 Ty.bool) (Arg.var sp) (Arg.var maxStk))
            fun (p10 : Tup Val [Ty.bool]) =>
            Expr.jnz (Arg.var p10.fst) (Expr.ret (Arg.imm 2#64, ()))
              (Expr.let_ (op1 (.sext 32 64) (Arg.imm 8#32)) fun (p11 : Tup Val [i64]) =>
               Expr.let_ (op2 (.lshr i64) (Arg.var ld) (Arg.var p11.fst))
                 fun (p12 : Tup Val [i64]) =>
                 Expr.let_ (op2 (.mul i64) (Arg.imm 24#64) (Arg.var sp))
                   fun (p13 : Tup Val [i64]) =>
                   Expr.let_ (op2 (.add i64) (Arg.var stkPtr) (Arg.var p13.fst))
                     fun (p : Tup Val [i64]) =>
                     Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64))
                       fun (p14 : Tup Val [i64]) =>
                       Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.var p14.fst))
                         fun (p15 : Tup Val [i64]) =>
                         Expr.store (Arg.imm (t := i64) 0#64) (Arg.var p15.fst)
                           (Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64))
                             fun (p16 : Tup Val [i64]) =>
                             Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.var p16.fst))
                               fun (p17 : Tup Val [i64]) =>
                               Expr.store (Arg.var p12.fst) (Arg.var p17.fst)
                                 (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64))
                                   fun (p18 : Tup Val [i64]) =>
                                   Expr.let_
                                     (op2 (.add i64) (Arg.var p.fst) (Arg.var p18.fst))
                                     fun (p' : Tup Val [i64]) =>
                                     Expr.store (Arg.imm (t := i64) 1#64) (Arg.var p'.fst)
                                       (Expr.let_ (op2 (.add i64) (Arg.var sp) (Arg.imm 1#64))
                                         fun (p'' : Tup Val [i64]) =>
                                         Expr.jump Js
                                           (Arg.var pos1, Arg.var p''.fst, ()))))))
          (Expr.group
            (fun (_Js_1 : Tup Cont [[i64, i64]]) =>
              Blocks.cons
                (fun (p : Tup Val [i64, i64]) =>
                  Expr.jump Js (Arg.var p.fst, Arg.var p.snd.fst, ()))
                Blocks.nil)
            rest))
      ml := by
  rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
  rw [wp_jnz]
  constructor
  · intro heq8B
    have heq8 : tag = 8#64 := decide_eq_true_eq.mp heq8B
    rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val, liftCmp, CmpOp.evalBits, BitVec.ule]
    rw [wp_jnz]
    constructor
    · intro _; rw [wp_ret]; exact hExit 2#64 stk ml (Or.inr rfl) rfl hm
    · intro hspB
      have hspLt : sp.toNat < maxStk.toNat := by
        have h1 : ¬ (maxStk.toNat ≤ sp.toNat) := of_decide_eq_false hspB
        omega
      rw [wp_let_op1]; dsimp only [OpCode.wp, Arg.val]; refine ⟨by decide, ?_⟩
      rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
      rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
      rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
      dsimp only [lift2]
      refine wp_store_slot3 (idx := sp) rfl (by omega) hm ?_
      intro xs' m' hlen hx0 hx1 hx2 hpres _ hm'
      rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val, lift2, i64, Ty.hasFloat]
      rw [wp_jump]
      have hslot : I64SlotInv xs'[3 * sp.toNat]! xs'[3 * sp.toNat + 1]!
          xs'[3 * sp.toNat + 2]!
          (((limbsVal wXs >>> (64 * pos.toNat) &&& mask64) >>> 8 : Nat) : Rat) := by
        rw [hx0, hx1, hx2]
        refine ⟨by decide, Or.inl rfl, ?_⟩
        dsimp only [Arg.val]
        simp only [beq_false_of_ne (by decide : (0#64 : BitVec 64) ≠ 1#64)]
        have hw : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) = ld.toNat := by
          rw [limbsVal_drop_mask64 hposLt, hld]
        have hsh : (BitVec.signExtend 64 8#32).toNat % 64 = 8 := by decide
        have hr1 : (ld >>> ((BitVec.signExtend 64 8#32).toNat % 64)).toNat = ld.toNat >>> 8 := by
          rw [hsh]; exact BitVec.toNat_ushiftRight ld 8
        have h1nat : (1#64 : BitVec 64).toNat = 1 := rfl
        rw [hw, hr1, h1nat]
        exact (rat_div_nat_one (ld.toNat >>> 8)).symm
      have hinv' := i64StackInv_push (by omega) hinv hpres hslot
      have htagW : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) &&& 255 = 8 := by
        rw [limbsVal_drop_mask64 hposLt, ← hld]
        have := congrArg BitVec.toNat heq8
        rw [htag] at this
        simpa [BitVec.toNat_and] using this
      have hpos1N : pos1.toNat = pos.toNat + 1 := by
        rw [hpos1, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      have hsp1N : (sp + 1#64).toNat = sp.toNat + 1 := by
        have := maxStk.isLt
        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      have hstep : stepRpnRat (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk =
          some (wXs.length - pos1.toNat, limbsVal wXs >>> (64 * pos1.toNat),
            (((limbsVal wXs >>> (64 * pos.toNat) &&& mask64) >>> 8 : Nat) : Rat) :: rstk) := by
        rw [stepRpnRat_tag8 (by omega) htagW, hpos1N, nat_shift_drop_one,
          show wXs.length - (pos.toNat + 1) = wXs.length - pos.toNat - 1 by omega]
      rw [← hsp1N] at hinv'
      exact hJs pos1 (sp + 1#64) xs' _ (wXs.length - pos1.toNat)
        (limbsVal wXs >>> (64 * pos1.toNat)) m' (by omega) (by omega) hlen hinv' hstep rfl rfl hm'
  · intro hne8B
    have hne8 : tag ≠ 8#64 := of_decide_eq_false hne8B
    exact wp_forward_join2 hJs (hRest hne8)

public theorem wp_load_words {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {stkPtr wordsPtr : BitVec 64} {stk wXs : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} {idx : Nat} {a : Arg Val i64}
    {k : BitVec 64 → Expr Val Cont rs}
    (ha : a.val = wordsPtr + BitVec.ofNat 64 (8 * idx))
    (hi : idx < wXs.length)
    (hm : (array64 stkPtr stk ⋆ (array64 wordsPtr wXs ⋆ R)) m)
    (hk : wp Γ Q X (k wXs[idx]!) m) :
    wp Γ Q X (Expr.load i64 a k) m := by
  have hm' : (array64 wordsPtr wXs ⋆ (array64 stkPtr stk ⋆ R)) m := by
    rwa [Std.ExtHashMap.sep_comm_l]
  refine wp_load_array64 ha hi hm' ?_
  rwa [getElem!_pos wXs idx hi] at hk

public theorem eval_tag10_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {wXs stk : List (BitVec 64)} {stkPtr maxStk pos pos1 sp ld tag : Val i64}
    {R' : Mem 64 → Prop} {ml : Mem 64} {rstk : List Rat}
    {Js : Cont [i64, i64]}
    {rest : Tup Cont [[i64, i64]] → Expr Val Cont [i64]}
    (hposLt : pos.toNat < wXs.length)
    (hwLen : wXs.length < 2 ^ 64)
    (hpos1 : pos1 = pos + 1#64)
    (hmaxStk : 3 * maxStk.toNat ≤ stk.length)
    (_hspLe : sp.toNat ≤ maxStk.toNat)
    (hld : ld = wXs[pos.toNat]!)
    (htag : tag = ld &&& 255#64)
    (hinv : I64StackInv stk sp.toNat rstk)
    (hm : (array64 stkPtr stk ⋆ R') ml)
    (hExit : ExitOk Q stkPtr R' stk.length)
    (hJs : StepJoinOk wXs stk.length maxStk stkPtr R'
      (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk Js)
    (hRest : tag ≠ 10#64 →
      ∀ (J' : Cont [i64, i64]),
        StepJoinOk wXs stk.length maxStk stkPtr R'
          (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk J' →
        wp Γ Q X (rest (J', ())) ml) :
    wp Γ Q X
      (Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var tag) (Arg.imm 10#64))
        fun (p10 : Tup Val [Ty.bool]) =>
        Expr.jnz (Arg.var p10.fst)
          (Expr.let_ (op2 (.cmp CmpOp.uge i64 Ty.bool) (Arg.var sp) (Arg.var maxStk))
            fun (p11 : Tup Val [Ty.bool]) =>
            Expr.jnz (Arg.var p11.fst) (Expr.ret (Arg.imm 2#64, ()))
              (Expr.let_ (op1 (.sext 32 64) (Arg.imm (t := .bits 32) 8#32))
                 fun (p12 : Tup Val [i64]) =>
               Expr.let_ (op2 (.lshr i64) (Arg.var ld) (Arg.var p12.fst))
                 fun (p13 : Tup Val [i64]) =>
                 Expr.let_ (op2 (.and i64) (Arg.var p13.fst) (Arg.imm 1#64))
                   fun (p14 : Tup Val [i64]) =>
                   Expr.let_ (op1 (.sext 32 64) (Arg.imm (t := .bits 32) 9#32))
                     fun (p15 : Tup Val [i64]) =>
                     Expr.let_ (op2 (.lshr i64) (Arg.var ld) (Arg.var p15.fst))
                       fun (p16 : Tup Val [i64]) =>
                       Expr.let_ (op2 (.mul i64) (Arg.imm 24#64) (Arg.var sp))
                         fun (p17 : Tup Val [i64]) =>
                           Expr.let_ (op2 (.add i64) (Arg.var stkPtr) (Arg.var p17.fst))
                             fun (p : Tup Val [i64]) =>
                           Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64))
                             fun (p18 : Tup Val [i64]) =>
                           Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.var p18.fst))
                             fun (p19 : Tup Val [i64]) =>
                           Expr.group
                             (fun (_Js_1 : Tup Cont [[i64]]) =>
                               Blocks.cons
                                 (fun (p20 : Tup Val [i64]) =>
                                   Expr.store (Arg.var p20.fst) (Arg.var p19.fst)
                                     (Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64))
                                       fun (p21 : Tup Val [i64]) =>
                                       Expr.let_
                                         (op2 (.add i64) (Arg.var p.fst) (Arg.var p21.fst))
                                         fun (p22 : Tup Val [i64]) =>
                                         Expr.store (Arg.var p16.fst) (Arg.var p22.fst)
                                           (Expr.let_
                                             (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64))
                                             fun (p23 : Tup Val [i64]) =>
                                             Expr.let_
                                               (op2 (.add i64) (Arg.var p.fst) (Arg.var p23.fst))
                                               fun (p' : Tup Val [i64]) =>
                                               Expr.store (Arg.imm (t := i64) 1#64)
                                                 (Arg.var p'.fst)
                                                 (Expr.let_
                                                   (op2 (.add i64) (Arg.var sp) (Arg.imm 1#64))
                                                   fun (p'' : Tup Val [i64]) =>
                                                   Expr.jump Js
                                                     (Arg.var pos1, Arg.var p''.fst, ())))))
                                 Blocks.nil)
                             fun (Js_in : Tup Cont [[i64]]) =>
                             Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool)
                               (Arg.var p16.fst) (Arg.imm 0#64))
                               fun (p' : Tup Val [Ty.bool]) =>
                               Expr.jnz (Arg.var p'.fst)
                                 (Expr.jump Js_in.fst (Arg.imm 0#64, ()))
                                 (Expr.jump Js_in.fst (Arg.var p14.fst, ()))))
          (Expr.group
            (fun (_Js_1 : Tup Cont [[i64, i64]]) =>
              Blocks.cons
                (fun (p : Tup Val [i64, i64]) =>
                  Expr.jump Js (Arg.var p.fst, Arg.var p.snd.fst, ()))
                Blocks.nil)
            rest))
      ml := by
  refine wp_step_cmp_i64 .eq ?_
  rw [wp_jnz]
  constructor
  · intro heq10B
    dsimp only [Arg.val, CmpOp.evalBits] at heq10B
    have heq10 : tag = 10#64 := of_decide_eq_true heq10B
    refine wp_step_cmp_i64 .uge ?_
    rw [wp_jnz]
    constructor
    · intro _; rw [wp_ret]; exact hExit 2#64 stk ml (Or.inr rfl) rfl hm
    · intro hspB
      dsimp only [Arg.val, CmpOp.evalBits, BitVec.ule] at hspB
      have hspLt : sp.toNat < maxStk.toNat := by
        have h1 : ¬ (maxStk.toNat ≤ sp.toNat) := of_decide_eq_false hspB
        omega
      refine wp_step_sext32_64 ?_
      refine wp_step_lshr_i64 ?_
      refine wp_step_and_i64 ?_
      refine wp_step_sext32_64 ?_
      refine wp_step_lshr_i64 ?_
      refine wp_step_mul_i64 ?_
      refine wp_step_add_i64 ?_
      refine wp_step_mul_i64 ?_
      refine wp_step_add_i64 ?_
      dsimp only [Arg.val]
      let negVal : BitVec 64 := ld >>> ((BitVec.signExtend 64 8#32).toNat % 64) &&& 1#64
      let magVal : BitVec 64 := ld >>> ((BitVec.signExtend 64 9#32).toNat % 64)
      have hnegEq : negVal = ld >>> 8 &&& 1#64 := by
        dsimp only [negVal]
        rw [show (BitVec.signExtend 64 8#32).toNat % 64 = 8 by decide]
      have hmagEq : magVal = ld >>> 9 := by
        dsimp only [magVal]
        rw [show (BitVec.signExtend 64 9#32).toNat % 64 = 9 by decide]
      intro ⟨Jin, ⟨⟩⟩ ⟨hJin, _⟩
      have hJoin : ∀ (sv : BitVec 64) (ml0 : Mem 64),
          ml0 = ml → (sv = 0#64 ∧ magVal = 0#64 ∨ sv = negVal ∧ magVal ≠ 0#64) →
          Jin (sv, ()) ml0 := by
        intro sv ml0 hml0 hcases
        subst hml0
        apply hJin (sv, ()) ml0
        have ha0 : (Arg.var (t := i64) ((stkPtr + 24#64 * sp) + 0#64 * 8#64)).val =
            stkPtr + BitVec.ofNat 64 (8 * (3 * sp.toNat + 0)) := by
          dsimp only [Arg.val]
          rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 by rfl, bv64_slot_addr]
        have ha1 : (Arg.var (t := i64) ((stkPtr + 24#64 * sp) + 1#64 * 8#64)).val =
            stkPtr + BitVec.ofNat 64 (8 * (3 * sp.toNat + 1)) := by
          dsimp only [Arg.val]
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 by rfl, bv64_slot_addr]
        have ha2 : (Arg.var (t := i64) ((stkPtr + 24#64 * sp) + 2#64 * 8#64)).val =
            stkPtr + BitVec.ofNat 64 (8 * (3 * sp.toNat + 2)) := by
          dsimp only [Arg.val]
          rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 by rfl, bv64_slot_addr]
        refine wp_store_array64 ha0 (by omega) hm ?_
        intro m1 hm1
        refine wp_step_mul_i64 ?_
        refine wp_step_add_i64 ?_
        refine wp_store_array64 ha1 (by simp [List.length_set]; omega) hm1 ?_
        intro m2 hm2
        refine wp_step_mul_i64 ?_
        refine wp_step_add_i64 ?_
        refine wp_store_array64 ha2 (by simp [List.length_set]; omega) hm2 ?_
        intro m' hm'
        let xs' := ((stk.set (3 * sp.toNat) sv).set (3 * sp.toNat + 1) magVal).set
          (3 * sp.toNat + 2) 1#64
        have hlen : xs'.length = stk.length := by simp [xs', List.length_set]
        have hpres : ∀ j, j < 3 * sp.toNat → xs'[j]! = stk[j]! := by
          intro j hj
          simp only [xs']
          rw [getElem!_pos _ j (by simp [List.length_set]; omega), getElem!_pos stk j (by omega),
            List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
            List.getElem_set_ne (by omega)]
        have hx0 : xs'[3 * sp.toNat]! = sv := by
          simp only [xs']
          rw [getElem!_pos _ _ (by simp [List.length_set]; omega),
            List.getElem_set_ne (by omega), List.getElem_set_ne (by omega), List.getElem_set_self]
        have hx1 : xs'[3 * sp.toNat + 1]! = magVal := by
          simp only [xs']
          rw [getElem!_pos _ _ (by simp [List.length_set]; omega),
            List.getElem_set_ne (by omega), List.getElem_set_self]
        have hx2 : xs'[3 * sp.toNat + 2]! = 1#64 := by
          simp only [xs']
          rw [getElem!_pos _ _ (by simp [List.length_set]; omega), List.getElem_set_self]
        refine wp_step_add_i64 ?_
        rw [wp_jump]
        have hw : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) = ld.toNat := by
          rw [limbsVal_drop_mask64 hposLt, hld]
        have hmagN : magVal.toNat = (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) >>> 9 := by
          rw [hmagEq, BitVec.toNat_ushiftRight, hw]
        have hnegN : (negVal == 1#64) =
            ((limbsVal wXs >>> (64 * pos.toNat) &&& mask64) >>> 8 &&& 1 == 1) := by
          have h1 : negVal.toNat =
              ((limbsVal wXs >>> (64 * pos.toNat) &&& mask64) >>> 8) &&& 1 := by
            rw [hnegEq, BitVec.toNat_and, BitVec.toNat_ushiftRight, hw]; rfl
          apply Bool.eq_iff_iff.mpr
          simp only [beq_iff_eq, ← h1]
          exact ⟨fun h => by rw [h]; rfl,
            fun h => BitVec.eq_of_toNat_eq (by simpa using h)⟩
        have hneg01 : negVal = 0#64 ∨ negVal = 1#64 := by
          have hb : negVal.toNat < 2 := by
            rw [hnegEq, BitVec.toNat_and, BitVec.toNat_ofNat]
            exact Nat.and_lt_two_pow _ (n := 1) (by decide)
          by_cases h0 : negVal.toNat = 0
          · exact Or.inl (BitVec.eq_of_toNat_eq (by simpa using h0))
          · exact Or.inr (BitVec.eq_of_toNat_eq (by change negVal.toNat = 1; omega))
        let zInt : Int := if ((limbsVal wXs >>> (64 * pos.toNat) &&& mask64) >>> 8 &&& 1 == 1)
          then -↑((limbsVal wXs >>> (64 * pos.toNat) &&& mask64) >>> 9)
          else ↑((limbsVal wXs >>> (64 * pos.toNat) &&& mask64) >>> 9)
        have hslot : I64SlotInv xs'[3 * sp.toNat]! xs'[3 * sp.toNat + 1]!
            xs'[3 * sp.toNat + 2]! (zInt : Rat) := by
          rw [hx0, hx1, hx2]
          refine ⟨by decide, ?_, ?_⟩
          · rcases hcases with ⟨rfl, _⟩ | ⟨rfl, hm0⟩
            · exact Or.inl rfl
            · rcases hneg01 with h0 | h1
              · exact Or.inl h0
              · exact Or.inr ⟨h1, hm0⟩
          · have hst := signed_tag10_eq
              ((limbsVal wXs >>> (64 * pos.toNat) &&& mask64) >>> 8 &&& 1 == 1)
              ((limbsVal wXs >>> (64 * pos.toNat) &&& mask64) >>> 9) rfl rfl
            change (zInt : Rat) = _ at hst
            rw [hst, ← hmagN]
            rcases hcases with ⟨rfl, hm0⟩ | ⟨rfl, hm0⟩
            · have hmag0 : magVal.toNat = 0 := by rw [hm0]; rfl
              change ratOfSigned
                  (if (magVal.toNat == 0) = true then false else _) magVal.toNat 1 =
                ratOfSigned (0#64 == 1#64) magVal.toNat (1#64 : BitVec 64).toNat
              simp [hmag0, ratOfSigned_zero_num]
            · have hmnz : (magVal.toNat == 0) = false :=
                beq_false_of_ne (fun h => hm0 (BitVec.eq_of_toNat_eq (by simpa using h)))
              simp only [hmnz, Bool.false_eq_true, ↓reduceIte, ← hnegN]
              rfl
        have hinv' := i64StackInv_push (by omega) hinv hpres hslot
        have htagW : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) &&& 255 = 10 := by
          rw [limbsVal_drop_mask64 hposLt, ← hld]
          have := congrArg BitVec.toNat heq10
          rw [htag] at this
          simpa [BitVec.toNat_and] using this
        have hpos1N : pos1.toNat = pos.toNat + 1 := by
          rw [hpos1, BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
        have hsp1N : (sp + 1#64).toNat = sp.toNat + 1 := by
          have := maxStk.isLt
          rw [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
        have hstep : stepRpnRat (wXs.length - pos.toNat)
            (limbsVal wXs >>> (64 * pos.toNat)) rstk =
            some (wXs.length - pos1.toNat, limbsVal wXs >>> (64 * pos1.toNat),
              (zInt : Rat) :: rstk) := by
          rw [stepRpnRat_tag10 (by omega) htagW, hpos1N, nat_shift_drop_one,
            show wXs.length - (pos.toNat + 1) = wXs.length - pos.toNat - 1 by omega]
        rw [← hsp1N] at hinv'
        exact hJs pos1 (sp + 1#64) xs' _ (wXs.length - pos1.toNat)
          (limbsVal wXs >>> (64 * pos1.toNat)) m' (by omega) (by omega) hlen hinv' hstep rfl rfl hm'
      refine wp_step_cmp_i64 .eq ?_
      rw [wp_jnz]
      constructor
      · intro heq0
        dsimp only [Arg.val, CmpOp.evalBits] at heq0
        rw [wp_jump]
        exact hJoin 0#64 ml rfl (Or.inl ⟨rfl, of_decide_eq_true heq0⟩)
      · intro hne0
        dsimp only [Arg.val, CmpOp.evalBits] at hne0
        rw [wp_jump]
        exact hJoin negVal ml rfl (Or.inr ⟨rfl, of_decide_eq_false hne0⟩)
  · intro hne10B
    dsimp only [Arg.val, CmpOp.evalBits] at hne10B
    have hne10 : tag ≠ 10#64 := of_decide_eq_false hne10B
    exact wp_forward_join2 hJs (hRest hne10)

public theorem bv64_words_addr (base idx : BitVec 64) :
    base + idx * 8#64 = base + BitVec.ofNat 64 (8 * idx.toNat) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64), Nat.mul_comm]

public theorem bv64_add_two_small {a b : BitVec 64} (ha : a.toNat < 2 ^ 63)
    (hb : b.toNat < 2 ^ 63) : (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]

public theorem eval_tag9_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {wXs stk : List (BitVec 64)} {wordsPtr nWords stkPtr maxStk pos pos1 sp ld tag : Val i64}
    {R : Mem 64 → Prop} {ml : Mem 64} {rstk : List Rat}
    {Js : Cont [i64, i64]}
    {rest : Tup Cont [[i64, i64]] → Expr Val Cont [i64]}
    (hposLt : pos.toNat < wXs.length)
    (hwLen : wXs.length < 2 ^ 64)
    (hnWords : nWords.toNat = wXs.length)
    (hpos1 : pos1 = pos + 1#64)
    (hmaxStk : 3 * maxStk.toNat ≤ stk.length)
    (_hspLe : sp.toNat ≤ maxStk.toNat)
    (hld : ld = wXs[pos.toNat]!)
    (htag : tag = ld &&& 255#64)
    (hinv : I64StackInv stk sp.toNat rstk)
    (hm : (array64 stkPtr stk ⋆ (array64 wordsPtr wXs ⋆ R)) ml)
    (hExit : ExitOk Q stkPtr (array64 wordsPtr wXs ⋆ R) stk.length)
    (hJs : StepJoinOk wXs stk.length maxStk stkPtr (array64 wordsPtr wXs ⋆ R)
      (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk Js)
    (hRest : tag ≠ 9#64 →
      ∀ (J' : Cont [i64, i64]),
        StepJoinOk wXs stk.length maxStk stkPtr (array64 wordsPtr wXs ⋆ R)
          (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk J' →
        wp Γ Q X (rest (J', ())) ml) :
    wp Γ Q X
      (Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var tag) (Arg.imm 9#64))
        fun (p11 : Tup Val [Ty.bool]) =>
        Expr.jnz (Arg.var p11.fst)
          (Expr.let_ (op1 (.sext 32 64) (Arg.imm (t := .bits 32) 24#32))
            fun (p12 : Tup Val [i64]) =>
            Expr.let_ (op2 (.lshr i64) (Arg.var ld) (Arg.var p12.fst))
              fun (p13 : Tup Val [i64]) =>
              Expr.let_ (op2 (.cmp CmpOp.ne i64 Ty.bool) (Arg.var p13.fst) (Arg.imm 0#64))
                fun (p14 : Tup Val [Ty.bool]) =>
                Expr.jnz (Arg.var p14.fst) (Expr.ret (Arg.imm 0#64, ()))
                  (Expr.let_ (op1 (.sext 32 64) (Arg.imm (t := .bits 32) 8#32))
                    fun (p15 : Tup Val [i64]) =>
                    Expr.let_ (op2 (.lshr i64) (Arg.var ld) (Arg.var p15.fst))
                      fun (p16 : Tup Val [i64]) =>
                      Expr.let_ (op2 (.and i64) (Arg.var p16.fst) (Arg.imm 65535#64))
                        fun (p17 : Tup Val [i64]) =>
                        Expr.let_ (op2 (.sub i64) (Arg.var nWords) (Arg.var pos1))
                          fun (p18 : Tup Val [i64]) =>
                          Expr.let_
                            (op2 (.cmp CmpOp.ugt i64 Ty.bool) (Arg.var p17.fst) (Arg.var p18.fst))
                            fun (p19 : Tup Val [Ty.bool]) =>
                            Expr.jnz (Arg.var p19.fst) (Expr.ret (Arg.imm 0#64, ()))
                              (Expr.let_
                                (op2 (.cmp CmpOp.uge i64 Ty.bool) (Arg.var p17.fst) (Arg.imm 2#64))
                                fun (p20 : Tup Val [Ty.bool]) =>
                                Expr.jnz (Arg.var p20.fst) (Expr.ret (Arg.imm 2#64, ()))
                                  (Expr.let_
                                    (op2 (.cmp CmpOp.uge i64 Ty.bool) (Arg.var sp)
                                      (Arg.var maxStk))
                                    fun (p21 : Tup Val [Ty.bool]) =>
                                    Expr.jnz (Arg.var p21.fst) (Expr.ret (Arg.imm 2#64, ()))
                                      (Expr.group
                                        (fun (_Js_1 : Tup Cont [[i64]]) =>
                                          Blocks.cons
                                            (fun (p22 : Tup Val [i64]) =>
                                              Expr.let_
                                                (op2 (.add i64) (Arg.var pos1) (Arg.var p17.fst))
                                                fun (p23 : Tup Val [i64]) =>
                                                Expr.let_
                                                  (op2 (.mul i64) (Arg.imm 24#64) (Arg.var sp))
                                                  fun (p24 : Tup Val [i64]) =>
                                                  Expr.let_
                                                    (op2 (.add i64) (Arg.var stkPtr)
                                                      (Arg.var p24.fst))
                                                    fun (p : Tup Val [i64]) =>
                                                    Expr.let_
                                                      (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64))
                                                      fun (p25 : Tup Val [i64]) =>
                                                      Expr.let_
                                                        (op2 (.add i64) (Arg.var p.fst)
                                                          (Arg.var p25.fst))
                                                        fun (p26 : Tup Val [i64]) =>
                                                        Expr.store (Arg.imm (t := i64) 0#64)
                                                          (Arg.var p26.fst)
                                                          (Expr.let_
                                                            (op2 (.mul i64) (Arg.imm 1#64)
                                                              (Arg.imm 8#64))
                                                            fun (p27 : Tup Val [i64]) =>
                                                            Expr.let_
                                                              (op2 (.add i64) (Arg.var p.fst)
                                                                (Arg.var p27.fst))
                                                              fun (p28 : Tup Val [i64]) =>
                                                              Expr.store (Arg.var p22.fst)
                                                                (Arg.var p28.fst)
                                                                (Expr.let_
                                                                  (op2 (.mul i64) (Arg.imm 2#64)
                                                                    (Arg.imm 8#64))
                                                                  fun (p29 : Tup Val [i64]) =>
                                                                  Expr.let_
                                                                    (op2 (.add i64) (Arg.var p.fst)
                                                                      (Arg.var p29.fst))
                                                                    fun (p' : Tup Val [i64]) =>
                                                                    Expr.store
                                                                      (Arg.imm (t := i64) 1#64)
                                                                      (Arg.var p'.fst)
                                                                      (Expr.let_
                                                                        (op2 (.add i64)
                                                                          (Arg.var sp)
                                                                          (Arg.imm 1#64))
                                                                        fun (p'' : Tup Val [i64]) =>
                                                                        Expr.jump Js
                                                                          (Arg.var p23.fst,
                                                                            Arg.var p''.fst, ())))))
                                            Blocks.nil)
                                        fun (Js_in : Tup Cont [[i64]]) =>
                                        Expr.let_
                                          (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var p17.fst)
                                            (Arg.imm 0#64))
                                          fun (p22 : Tup Val [Ty.bool]) =>
                                          Expr.jnz (Arg.var p22.fst)
                                            (Expr.jump Js_in.fst (Arg.imm 0#64, ()))
                                            (Expr.let_
                                              (op2 (.mul i64) (Arg.var pos1) (Arg.imm 8#64))
                                              fun (p23 : Tup Val [i64]) =>
                                              Expr.let_
                                                (op2 (.add i64) (Arg.var wordsPtr)
                                                  (Arg.var p23.fst))
                                                fun (p : Tup Val [i64]) =>
                                                Expr.load i64 (Arg.var p.fst) fun ld_w =>
                                                  Expr.jump Js_in.fst (Arg.var ld_w, ())))))))
          (Expr.group
            (fun (_Js_1 : Tup Cont [[i64, i64]]) =>
              Blocks.cons
                (fun (p : Tup Val [i64, i64]) =>
                  Expr.jump Js (Arg.var p.fst, Arg.var p.snd.fst, ()))
                Blocks.nil)
            rest))
      ml := by
  refine wp_step_cmp_i64 .eq ?_
  rw [wp_jnz]
  constructor
  · intro heq9B
    dsimp only [Arg.val, CmpOp.evalBits] at heq9B
    have heq9 : tag = 9#64 := of_decide_eq_true heq9B
    refine wp_step_sext32_64 ?_
    refine wp_step_lshr_i64 ?_
    refine wp_step_cmp_i64 .ne ?_
    rw [wp_jnz]
    constructor
    · intro _; rw [wp_ret]; exact hExit 0#64 stk ml (Or.inl rfl) rfl hm
    · intro hhiB
      dsimp only [Arg.val, CmpOp.evalBits] at hhiB
      have hhi : ld >>> 24 = 0#64 := by
        have h1 := of_decide_eq_false hhiB
        have h2 := Classical.not_not.mp h1
        rw [show (BitVec.signExtend 64 24#32).toNat % 64 = 24 by decide] at h2
        exact h2
      refine wp_step_sext32_64 ?_
      refine wp_step_lshr_i64 ?_
      refine wp_step_and_i64 ?_
      dsimp only [Arg.val]
      let nl : BitVec 64 := ld >>> ((BitVec.signExtend 64 8#32).toNat % 64) &&& 65535#64
      have hnlEq : nl = ld >>> 8 &&& 65535#64 := by
        dsimp only [nl]; rw [show (BitVec.signExtend 64 8#32).toNat % 64 = 8 by decide]
      refine wp_step_sub_i64 ?_
      refine wp_step_cmp_i64 .ugt ?_
      rw [wp_jnz]
      constructor
      · intro _; rw [wp_ret]; exact hExit 0#64 stk ml (Or.inl rfl) rfl hm
      · intro hremB
        dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hremB
        have hpos1N : pos1.toNat = pos.toNat + 1 := by
          rw [hpos1, BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
        have hnlLe : nl.toNat ≤ wXs.length - pos1.toNat := by
          have h1 : ¬ ((nWords - pos1).toNat < nl.toNat) := of_decide_eq_false hremB
          have hsub : (nWords - pos1).toNat = wXs.length - pos1.toNat := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hnWords]
          omega
        refine wp_step_cmp_i64 .uge ?_
        rw [wp_jnz]
        constructor
        · intro _; rw [wp_ret]; exact hExit 2#64 stk ml (Or.inr rfl) rfl hm
        · intro hnlLtB
          dsimp only [Arg.val, CmpOp.evalBits, BitVec.ule] at hnlLtB
          have hnlLt2 : nl.toNat < 2 := by
            have h1 : ¬ (2 ≤ nl.toNat) := of_decide_eq_false hnlLtB
            omega
          refine wp_step_cmp_i64 .uge ?_
          rw [wp_jnz]
          constructor
          · intro _; rw [wp_ret]; exact hExit 2#64 stk ml (Or.inr rfl) rfl hm
          · intro hspB
            dsimp only [Arg.val, CmpOp.evalBits, BitVec.ule] at hspB
            have hspLt : sp.toNat < maxStk.toNat := by
              have h1 : ¬ (maxStk.toNat ≤ sp.toNat) := of_decide_eq_false hspB
              omega
            intro ⟨Jin, ⟨⟩⟩ ⟨hJin, _⟩
            have hJoin : ∀ (val : BitVec 64) (ml0 : Mem 64), ml0 = ml →
                ((nl = 0#64 ∧ val = 0#64) ∨
                  (nl = 1#64 ∧ pos1.toNat < wXs.length ∧ val = wXs[pos1.toNat]!)) →
                Jin (val, ()) ml0 := by
              intro val ml0 hml0 hcases
              subst hml0
              apply hJin (val, ()) ml0
              refine wp_step_add_i64 ?_
              refine wp_step_mul_i64 ?_
              refine wp_step_add_i64 ?_
              dsimp only [Arg.val]
              refine wp_store_slot3 (idx := sp) rfl (by omega) hm ?_
              intro xs' m' hlen hx0 hx1 hx2 hpres _ hm'
              refine wp_step_add_i64 ?_
              rw [wp_jump]
              dsimp only [Arg.val] at hx0 hx1 hx2 ⊢
              have hw : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) = ld.toNat := by
                rw [limbsVal_drop_mask64 hposLt, hld]
              have htagW : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) &&& 255 = 9 := by
                rw [hw]
                have := congrArg BitVec.toNat heq9
                rw [htag] at this
                simpa [BitVec.toNat_and] using this
              have hhiW : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) >>> 24 = 0 := by
                rw [hw]
                have := congrArg BitVec.toNat hhi
                simpa [BitVec.toNat_ushiftRight] using this
              have hnlW : nl.toNat =
                  (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) >>> 8 &&& 65535 := by
                rw [hw, hnlEq, BitVec.toNat_and, BitVec.toNat_ushiftRight]
                rfl
              have hpos2N : (pos1 + nl).toNat = pos1.toNat + nl.toNat := by
                rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
              have hsp1N : (sp + 1#64).toNat = sp.toNat + 1 := by
                have := maxStk.isLt
                rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
              have hvalN : (limbsVal wXs >>> (64 * pos.toNat) >>> 64) % 2 ^ (64 * nl.toNat) =
                  val.toNat := by
                rw [nat_shift_drop_one, ← hpos1N]
                rcases hcases with ⟨h0, rfl⟩ | ⟨h1, hlt, rfl⟩
                · have h0n : nl.toNat = 0 := by rw [h0]; rfl
                  rw [h0n, Nat.mul_zero, Nat.pow_zero, Nat.mod_one, BitVec.toNat_ofNat]
                · have h1n : nl.toNat = 1 := by rw [h1]; rfl
                  rw [h1n, Nat.mul_one, nat_mod_two_pow_64, limbsVal_drop_mask64 hlt]
              have hslot : I64SlotInv xs'[3 * sp.toNat]! xs'[3 * sp.toNat + 1]!
                  xs'[3 * sp.toNat + 2]!
                  (((limbsVal wXs >>> (64 * pos.toNat) >>> 64) % 2 ^ (64 * nl.toNat) : Nat) :
                    Rat) := by
                rw [hx0, hx1, hx2, hvalN]
                refine ⟨by decide, Or.inl rfl, ?_⟩
                rw [show ((0#64 : BitVec 64) == 1#64) = false by decide,
                  show (1#64 : BitVec 64).toNat = 1 by rfl]
                exact (rat_div_nat_one _).symm
              have hinv' := i64StackInv_push (by omega) hinv hpres hslot
              rw [← hsp1N] at hinv'
              have hstep : stepRpnRat (wXs.length - pos.toNat)
                  (limbsVal wXs >>> (64 * pos.toNat)) rstk =
                  some (wXs.length - (pos1 + nl).toNat,
                    limbsVal wXs >>> (64 * (pos1 + nl).toNat),
                    (((limbsVal wXs >>> (64 * pos.toNat) >>> 64) % 2 ^ (64 * nl.toNat) : Nat) :
                      Rat) :: rstk) := by
                rw [stepRpnRat_tag9 (by omega) htagW hhiW hnlW (by omega)]
                rw [hpos2N, nat_shift_drop_one, ← hpos1N, ← Nat.shiftRight_add]
                congr 2; omega
                rw [show 64 * pos1.toNat + 64 * nl.toNat = 64 * (pos1.toNat + nl.toNat) by omega]
              exact hJs (pos1 + nl) (sp + 1#64) xs' _
                (wXs.length - (pos1 + nl).toNat) (limbsVal wXs >>> (64 * (pos1 + nl).toNat))
                m' (by omega) (by omega) hlen hinv' hstep rfl rfl hm'
            refine wp_step_cmp_i64 .eq ?_
            rw [wp_jnz]
            constructor
            · intro hnl0B
              dsimp only [Arg.val, CmpOp.evalBits] at hnl0B
              rw [wp_jump]
              exact hJoin 0#64 ml rfl (Or.inl ⟨of_decide_eq_true hnl0B, rfl⟩)
            · intro hnlNzB
              dsimp only [Arg.val, CmpOp.evalBits] at hnlNzB
              have hnlNz := of_decide_eq_false hnlNzB
              have hnl1 : nl = 1#64 := by
                have hnz : nl.toNat ≠ 0 := fun h =>
                  hnlNz (BitVec.eq_of_toNat_eq (by dsimp only [nl] at h; simpa using h))
                exact BitVec.eq_of_toNat_eq (by change nl.toNat = 1; omega)
              have h1n : nl.toNat = 1 := by rw [hnl1]; rfl
              refine wp_step_mul_i64 ?_
              refine wp_step_add_i64 ?_
              refine wp_load_words (idx := pos1.toNat)
                (by dsimp only [Arg.val]; exact bv64_words_addr wordsPtr pos1)
                (by omega) hm ?_
              rw [wp_jump]
              exact hJoin wXs[pos1.toNat]! ml rfl (Or.inr ⟨hnl1, by omega, rfl⟩)
  · intro hne9B
    dsimp only [Arg.val, CmpOp.evalBits] at hne9B
    exact wp_forward_join2 hJs (hRest (of_decide_eq_false hne9B))

public theorem eval_tag5_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {wXs stk : List (BitVec 64)} {stkPtr maxStk pos pos1 sp ld tag : Val i64}
    {R' : Mem 64 → Prop} {ml : Mem 64} {rstk : List Rat}
    {Js : Cont [i64, i64]}
    {rest : Tup Cont [[i64, i64]] → Expr Val Cont [i64]}
    (hposLt : pos.toNat < wXs.length)
    (hwLen : wXs.length < 2 ^ 64)
    (hpos1 : pos1 = pos + 1#64)
    (_hmaxStk : 3 * maxStk.toNat ≤ stk.length)
    (hspLe : sp.toNat ≤ maxStk.toNat)
    (hld : ld = wXs[pos.toNat]!)
    (htag : tag = ld &&& 255#64)
    (hinv : I64StackInv stk sp.toNat rstk)
    (hm : (array64 stkPtr stk ⋆ R') ml)
    (hExit : ExitOk Q stkPtr R' stk.length)
    (hJs : StepJoinOk wXs stk.length maxStk stkPtr R'
      (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk Js)
    (hRest : tag ≠ 5#64 →
      ∀ (J' : Cont [i64, i64]),
        StepJoinOk wXs stk.length maxStk stkPtr R'
          (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk J' →
        wp Γ Q X (rest (J', ())) ml) :
    wp Γ Q X
      (Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var tag) (Arg.imm 5#64))
        fun (p13 : Tup Val [Ty.bool]) =>
        Expr.jnz (Arg.var p13.fst)
          (Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var sp) (Arg.imm 0#64))
            fun (p14 : Tup Val [Ty.bool]) =>
            Expr.jnz (Arg.var p14.fst) (Expr.ret (Arg.imm 0#64, ()))
              (Expr.let_ (op2 (.sub i64) (Arg.var sp) (Arg.imm 1#64)) fun (p15 : Tup Val [i64]) =>
               Expr.let_ (op2 (.mul i64) (Arg.imm 24#64) (Arg.var p15.fst))
                 fun (p16 : Tup Val [i64]) =>
                 Expr.let_ (op2 (.add i64) (Arg.var stkPtr) (Arg.var p16.fst))
                   fun (p : Tup Val [i64]) =>
                   Expr.group
                     (fun (_Js_1 : Tup Cont [[]]) =>
                       Blocks.cons
                         (fun (_ : Tup Val []) =>
                           Expr.jump Js (Arg.var pos1, Arg.var sp, ()))
                         Blocks.nil)
                     fun (Js_in : Tup Cont [[]]) =>
                     Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64))
                       fun (p17 : Tup Val [i64]) =>
                       Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.var p17.fst))
                         fun (p18 : Tup Val [i64]) =>
                         Expr.load i64 (Arg.var p18.fst) fun ld_n =>
                           Expr.let_
                             (op2 (.cmp CmpOp.ne i64 Ty.bool) (Arg.var ld_n) (Arg.imm 0#64))
                             fun (p19 : Tup Val [Ty.bool]) =>
                             Expr.jnz (Arg.var p19.fst)
                               (Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64))
                                 fun (p20 : Tup Val [i64]) =>
                                 Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.var p20.fst))
                                   fun (p21 : Tup Val [i64]) =>
                                   Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64))
                                     fun (p22 : Tup Val [i64]) =>
                                     Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.var p22.fst))
                                       fun (p' : Tup Val [i64]) =>
                                       Expr.load i64 (Arg.var p'.fst) fun ld_s =>
                                         Expr.let_
                                           (op2 (.sub i64) (Arg.imm 1#64) (Arg.var ld_s))
                                           fun (p'' : Tup Val [i64]) =>
                                           Expr.store (Arg.var p''.fst) (Arg.var p21.fst)
                                             (Expr.jump Js_in.fst ()))
                               (Expr.jump Js_in.fst ())))
          (Expr.group
            (fun (_Js_1 : Tup Cont [[i64, i64]]) =>
              Blocks.cons
                (fun (p : Tup Val [i64, i64]) =>
                  Expr.jump Js (Arg.var p.fst, Arg.var p.snd.fst, ()))
                Blocks.nil)
            rest))
      ml := by
  refine wp_step_cmp_i64 .eq ?_
  rw [wp_jnz]
  constructor
  · intro heq5B
    dsimp only [Arg.val, CmpOp.evalBits] at heq5B
    have heq5 : tag = 5#64 := of_decide_eq_true heq5B
    refine wp_step_cmp_i64 .eq ?_
    rw [wp_jnz]
    constructor
    · intro _; rw [wp_ret]; exact hExit 0#64 stk ml (Or.inl rfl) rfl hm
    · intro hspNzB
      dsimp only [Arg.val, CmpOp.evalBits] at hspNzB
      have hspNz := of_decide_eq_false hspNzB
      have hsp1 : 1 ≤ sp.toNat := by
        by_cases h0 : sp.toNat = 0
        · exfalso; exact hspNz (BitVec.eq_of_toNat_eq (by simpa using h0))
        · omega
      rcases hRstk : rstk with _ | ⟨a, restR⟩
      · exfalso; have := hinv.2.1; rw [hRstk] at this; simp at this; omega
      have hinvA : I64StackInv stk sp.toNat (a :: restR) := by simpa [hRstk] using hinv
      have hstkLt : 3 * (sp.toNat - 1) + 2 < stk.length := by have := hinv.1; omega
      have hsub1 : (sp - 1#64).toNat = sp.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
              rw [show (1#64 : BitVec 64).toNat = 1 by rfl]; omega)),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64)]
      refine wp_step_sub_i64 ?_
      refine wp_step_mul_i64 ?_
      refine wp_step_add_i64 ?_
      dsimp only [Arg.val]
      intro ⟨Jin, ⟨⟩⟩ ⟨hJin, _⟩
      have hDone : ∀ (stk' : List (BitVec 64)) (ml' : Mem 64),
          stk'.length = stk.length →
          I64StackInv stk' sp.toNat ((-a) :: restR) →
          (array64 stkPtr stk' ⋆ R') ml' →
          Jin () ml' := by
        intro stk' ml' hlen' hinv' hm'
        apply hJin () ml'
        rw [wp_jump]
        have hpos1N : pos1.toNat = pos.toNat + 1 := by
          rw [hpos1, BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
        have htagW : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) &&& 255 = 5 := by
          rw [limbsVal_drop_mask64 hposLt, ← hld]
          have := congrArg BitVec.toNat heq5
          rw [htag] at this
          simpa [BitVec.toNat_and] using this
        have hstep : stepRpnRat (wXs.length - pos.toNat)
            (limbsVal wXs >>> (64 * pos.toNat)) rstk =
            some (wXs.length - pos1.toNat, limbsVal wXs >>> (64 * pos1.toNat), (-a) :: restR) := by
          rw [hRstk, stepRpnRat_tag5 (by omega) htagW, hpos1N, nat_shift_drop_one,
            show wXs.length - (pos.toNat + 1) = wXs.length - pos.toNat - 1 by omega]
        exact hJs pos1 sp stk' _ (wXs.length - pos1.toNat)
          (limbsVal wXs >>> (64 * pos1.toNat)) ml' (by omega) hspLe hlen' hinv' hstep rfl rfl hm'
      refine wp_step_mul_i64 ?_
      refine wp_step_add_i64 ?_
      have haNum : (Arg.var (t := i64) ((stkPtr + 24#64 * (sp - 1#64)) + 1#64 * 8#64)).val =
          stkPtr + BitVec.ofNat 64 (8 * (3 * (sp.toNat - 1) + 1)) := by
        dsimp only [Arg.val]
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 by rfl, bv64_slot_addr stkPtr (sp - 1#64) 1,
          hsub1]
      refine wp_load_array64 haNum (by omega) hm ?_
      refine wp_step_cmp_i64 .ne ?_
      rw [wp_jnz]
      constructor
      · intro hnNzB
        dsimp only [Arg.val, CmpOp.evalBits] at hnNzB
        have hnNz := of_decide_eq_true hnNzB
        refine wp_step_mul_i64 ?_
        refine wp_step_add_i64 ?_
        refine wp_step_mul_i64 ?_
        refine wp_step_add_i64 ?_
        have haSig : (Arg.var (t := i64) ((stkPtr + 24#64 * (sp - 1#64)) + 0#64 * 8#64)).val =
            stkPtr + BitVec.ofNat 64 (8 * (3 * (sp.toNat - 1) + 0)) := by
          dsimp only [Arg.val]
          rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 by rfl,
            bv64_slot_addr stkPtr (sp - 1#64) 0, hsub1]
        refine wp_load_array64 haSig (by omega) hm ?_
        refine wp_step_sub_i64 ?_
        refine wp_store_array64 haSig (by omega) hm ?_
        intro m1 hm1
        rw [wp_jump]
        dsimp only [vals, Arg.val] at hm1 ⊢
        simp only [Nat.add_zero] at hm1
        have hinvS := i64StackInv_set0_neg hsp1 hinvA
        have hn1 : stk[3 * (sp.toNat - 1) + 1]! ≠ 0#64 := by
          rwa [getElem!_pos stk _ (by omega)]
        have hb : (stk[3 * (sp.toNat - 1) + 1]! == 0#64) = false := beq_false_of_ne hn1
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hinvS
        rw [getElem!_pos stk (3 * (sp.toNat - 1)) (by omega)] at hinvS
        exact hDone _ m1 (by simp [List.length_set]) hinvS hm1
      · intro hn0B
        dsimp only [Arg.val, CmpOp.evalBits] at hn0B
        have hn0 : stk[3 * (sp.toNat - 1) + 1]! = 0#64 := by
          rw [getElem!_pos stk _ (by omega)]
          exact Classical.not_not.mp (of_decide_eq_false hn0B)
        rw [wp_jump]
        dsimp only [vals]
        have hinvS := i64StackInv_set0_neg hsp1 hinvA
        have hb : (stk[3 * (sp.toNat - 1) + 1]! == 0#64) = true := beq_iff_eq.mpr hn0
        simp only [hb, ↓reduceIte] at hinvS
        have hsetSelf : stk.set (3 * (sp.toNat - 1)) stk[3 * (sp.toNat - 1)]! = stk := by
          rw [getElem!_pos stk (3 * (sp.toNat - 1)) (by omega)]
          exact List.set_getElem_self (by omega)
        rw [hsetSelf] at hinvS
        exact hDone stk ml rfl hinvS hm
  · intro hne5B
    dsimp only [Arg.val, CmpOp.evalBits] at hne5B
    exact wp_forward_join2 hJs (hRest (of_decide_eq_false hne5B))

public theorem eval_tag4_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {wXs stk : List (BitVec 64)} {stkPtr maxStk pos pos1 sp ld tag : Val i64}
    {R' : Mem 64 → Prop} {ml : Mem 64} {rstk : List Rat}
    {Js : Cont [i64, i64]}
    {rest : Tup Cont [[i64, i64]] → Expr Val Cont [i64]}
    (hposLt : pos.toNat < wXs.length)
    (hwLen : wXs.length < 2 ^ 64)
    (hpos1 : pos1 = pos + 1#64)
    (_hmaxStk : 3 * maxStk.toNat ≤ stk.length)
    (hspLe : sp.toNat ≤ maxStk.toNat)
    (hld : ld = wXs[pos.toNat]!)
    (htag : tag = ld &&& 255#64)
    (hinv : I64StackInv stk sp.toNat rstk)
    (hm : (array64 stkPtr stk ⋆ R') ml)
    (hExit : ExitOk Q stkPtr R' stk.length)
    (hJs : StepJoinOk wXs stk.length maxStk stkPtr R'
      (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk Js)
    (hRest : tag ≠ 4#64 →
      ∀ (J' : Cont [i64, i64]),
        StepJoinOk wXs stk.length maxStk stkPtr R'
          (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk J' →
        wp Γ Q X (rest (J', ())) ml) :
    wp Γ Q X
      (Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var tag) (Arg.imm 4#64))
        fun (p14 : Tup Val [Ty.bool]) =>
        Expr.jnz (Arg.var p14.fst)
          (Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var sp) (Arg.imm 0#64))
            fun (p15 : Tup Val [Ty.bool]) =>
            Expr.jnz (Arg.var p15.fst) (Expr.ret (Arg.imm 0#64, ()))
              (Expr.let_ (op2 (.sub i64) (Arg.var sp) (Arg.imm 1#64)) fun (p16 : Tup Val [i64]) =>
               Expr.let_ (op2 (.mul i64) (Arg.imm 24#64) (Arg.var p16.fst))
                 fun (p17 : Tup Val [i64]) =>
                 Expr.let_ (op2 (.add i64) (Arg.var stkPtr) (Arg.var p17.fst))
                   fun (p : Tup Val [i64]) =>
                   Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64))
                     fun (p18 : Tup Val [i64]) =>
                     Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.var p18.fst))
                       fun (p19 : Tup Val [i64]) =>
                       Expr.load i64 (Arg.var p19.fst) fun ld_n =>
                         Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var ld_n) (Arg.imm 0#64))
                           fun (p20 : Tup Val [Ty.bool]) =>
                           Expr.jnz (Arg.var p20.fst) (Expr.ret (Arg.imm 0#64, ()))
                             (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64))
                               fun (p21 : Tup Val [i64]) =>
                               Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.var p21.fst))
                                 fun (p22 : Tup Val [i64]) =>
                                 Expr.load i64 (Arg.var p22.fst) fun ld_d =>
                                   Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64))
                                     fun (p23 : Tup Val [i64]) =>
                                     Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.var p23.fst))
                                       fun (p24 : Tup Val [i64]) =>
                                       Expr.store (Arg.var ld_d) (Arg.var p24.fst)
                                         (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64))
                                           fun (p25 : Tup Val [i64]) =>
                                           Expr.let_
                                             (op2 (.add i64) (Arg.var p.fst) (Arg.var p25.fst))
                                             fun (p' : Tup Val [i64]) =>
                                             Expr.store (Arg.var ld_n) (Arg.var p'.fst)
                                               (Expr.jump Js (Arg.var pos1, Arg.var sp, ()))))))
          (Expr.group
            (fun (_Js_1 : Tup Cont [[i64, i64]]) =>
              Blocks.cons
                (fun (p : Tup Val [i64, i64]) =>
                  Expr.jump Js (Arg.var p.fst, Arg.var p.snd.fst, ()))
                Blocks.nil)
            rest))
      ml := by
  refine wp_step_cmp_i64 .eq ?_
  rw [wp_jnz]
  constructor
  · intro heq4B
    dsimp only [Arg.val, CmpOp.evalBits] at heq4B
    have heq4 : tag = 4#64 := of_decide_eq_true heq4B
    refine wp_step_cmp_i64 .eq ?_
    rw [wp_jnz]
    constructor
    · intro _; rw [wp_ret]; exact hExit 0#64 stk ml (Or.inl rfl) rfl hm
    · intro hspNzB
      dsimp only [Arg.val, CmpOp.evalBits] at hspNzB
      have hspNz := of_decide_eq_false hspNzB
      have hsp1 : 1 ≤ sp.toNat := by
        by_cases h0 : sp.toNat = 0
        · exfalso; exact hspNz (BitVec.eq_of_toNat_eq (by simpa using h0))
        · omega
      rcases hRstk : rstk with _ | ⟨a, restR⟩
      · exfalso; have := hinv.2.1; rw [hRstk] at this; simp at this; omega
      have hinvA : I64StackInv stk sp.toNat (a :: restR) := by simpa [hRstk] using hinv
      have hstkLt : 3 * (sp.toNat - 1) + 2 < stk.length := by have := hinv.1; omega
      have hsub1 : (sp - 1#64).toNat = sp.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
              rw [show (1#64 : BitVec 64).toNat = 1 by rfl]; omega)),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64)]
      refine wp_step_sub_i64 ?_
      refine wp_step_mul_i64 ?_
      refine wp_step_add_i64 ?_
      refine wp_step_mul_i64 ?_
      refine wp_step_add_i64 ?_
      have haNum : (Arg.var (t := i64) ((stkPtr + 24#64 * (sp - 1#64)) + 1#64 * 8#64)).val =
          stkPtr + BitVec.ofNat 64 (8 * (3 * (sp.toNat - 1) + 1)) := by
        dsimp only [Arg.val]
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 by rfl,
          bv64_slot_addr stkPtr (sp - 1#64) 1, hsub1]
      refine wp_load_array64 haNum (by omega) hm ?_
      refine wp_step_cmp_i64 .eq ?_
      rw [wp_jnz]
      constructor
      · intro _; rw [wp_ret]; exact hExit 0#64 stk ml (Or.inl rfl) rfl hm
      · intro hnNzB
        dsimp only [Arg.val, CmpOp.evalBits] at hnNzB
        have hnNz : stk[3 * (sp.toNat - 1) + 1]! ≠ 0#64 := by
          rw [getElem!_pos stk _ (by omega)]
          exact of_decide_eq_false hnNzB
        refine wp_step_mul_i64 ?_
        refine wp_step_add_i64 ?_
        have haDen : (Arg.var (t := i64) ((stkPtr + 24#64 * (sp - 1#64)) + 2#64 * 8#64)).val =
            stkPtr + BitVec.ofNat 64 (8 * (3 * (sp.toNat - 1) + 2)) := by
          dsimp only [Arg.val]
          rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 by rfl,
            bv64_slot_addr stkPtr (sp - 1#64) 2, hsub1]
        refine wp_load_array64 haDen (by omega) hm ?_
        refine wp_step_mul_i64 ?_
        refine wp_step_add_i64 ?_
        refine wp_store_array64 haNum (by omega) hm ?_
        intro m1 hm1
        refine wp_step_mul_i64 ?_
        refine wp_step_add_i64 ?_
        refine wp_store_array64 haDen (by simp [List.length_set]; omega) hm1 ?_
        intro m2 hm2
        rw [wp_jump]
        dsimp only [vals]
        have hinvS := i64StackInv_set12_inv hsp1 hinvA hnNz
        dsimp only at hinvS
        rw [getElem!_pos stk (3 * (sp.toNat - 1) + 1) (by omega),
          getElem!_pos stk (3 * (sp.toNat - 1) + 2) (by omega)] at hinvS
        have hlen2 : ((stk.set (3 * (sp.toNat - 1) + 1) stk[3 * (sp.toNat - 1) + 2]).set
            (3 * (sp.toNat - 1) + 2) stk[3 * (sp.toNat - 1) + 1]).length = stk.length := by
          simp [List.length_set]
        have htop := i64StackInv_top hsp1 hinvA
        have haNz : a ≠ 0 := by
          intro h0
          have hnPos : 0 < stk[3 * (sp.toNat - 1) + 1]!.toNat := by
            by_cases hz : stk[3 * (sp.toNat - 1) + 1]!.toNat = 0
            · exfalso; exact hnNz (BitVec.eq_of_toNat_eq (by simpa using hz))
            · omega
          have hdPos : 0 < stk[3 * (sp.toNat - 1) + 2]!.toNat := by
            by_cases hz : stk[3 * (sp.toNat - 1) + 2]!.toNat = 0
            · exfalso; exact htop.1 (BitVec.eq_of_toNat_eq (by simpa using hz))
            · omega
          rw [h0] at htop
          have hq := htop.2.2
          rw [ratOfSigned] at hq
          simp only [Nat.ne_of_gt hdPos, ↓reduceIte] at hq
          have : (if (stk[3 * (sp.toNat - 1)]! == 1#64) = true
              then -↑(stk[3 * (sp.toNat - 1) + 1]!.toNat)
              else ↑(stk[3 * (sp.toNat - 1) + 1]!.toNat) : Rat) = 0 := by
            have := congrArg (· * (stk[3 * (sp.toNat - 1) + 2]!.toNat : Rat)) hq.symm
            rw [Rat.div_def, Rat.mul_assoc,
              Rat.inv_mul_cancel _ (natCast_rat_ne_zero hdPos),
              Rat.mul_one, Rat.zero_mul] at this
            exact this
          have hxn : (stk[3 * (sp.toNat - 1) + 1]!.toNat : Rat) ≠ 0 := natCast_rat_ne_zero hnPos
          by_cases hsg : (stk[3 * (sp.toNat - 1)]! == 1#64) = true
          · simp only [hsg, ↓reduceIte] at this
            exact hxn (by simpa [Rat.neg_neg, Rat.neg_zero] using congrArg (-·) this)
          · simp only [hsg, Bool.false_eq_true, ↓reduceIte] at this
            exact hxn this
        have hpos1N : pos1.toNat = pos.toNat + 1 := by
          rw [hpos1, BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
        have htagW : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) &&& 255 = 4 := by
          rw [limbsVal_drop_mask64 hposLt, ← hld]
          have := congrArg BitVec.toNat heq4
          rw [htag] at this
          simpa [BitVec.toNat_and] using this
        have hstep : stepRpnRat (wXs.length - pos.toNat)
            (limbsVal wXs >>> (64 * pos.toNat)) rstk =
            some (wXs.length - pos1.toNat, limbsVal wXs >>> (64 * pos1.toNat), a⁻¹ :: restR) := by
          rw [hRstk, stepRpnRat_tag4 (by omega) htagW haNz, hpos1N, nat_shift_drop_one,
            show wXs.length - (pos.toNat + 1) = wXs.length - pos.toNat - 1 by omega]
        exact hJs pos1 sp _ _ (wXs.length - pos1.toNat)
          (limbsVal wXs >>> (64 * pos1.toNat)) m2 (by omega) hspLe hlen2 hinvS hstep rfl rfl hm2
  · intro hne4B
    dsimp only [Arg.val, CmpOp.evalBits] at hne4B
    exact wp_forward_join2 hJs (hRest (of_decide_eq_false hne4B))

end LeanQbe.T.Examples.GrindCheckers.Field.Proofs
