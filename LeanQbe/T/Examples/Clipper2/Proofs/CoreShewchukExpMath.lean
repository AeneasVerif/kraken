/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith
public import LeanQbe.T.Examples.Clipper2.Ref.CoreRobust
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit
import LeanQbe.T.Examples.Clipper2.Proofs.CoreMath
import LeanQbe.T.Examples.Clipper2.Proofs.CoreShewchukMath

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.CoreShewchukExpMath: Shewchuk `GrowExpansion` exactness
  and full `CrossProductSignExact` expansion sign extraction (`shewchukCrossExact_sound`).
  Pure Lean 4 (`Init` only), zero `sorry`s, zero `omega`, zero `grind`, zero extra axioms.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 5b. Shewchuk `GrowExpansion` Exactness & `CrossProductSignExact` Soundness -/

private def IsExpChain : List Rat → Prop
  | [] => True
  | x :: xs =>
    x ≠ 0 ∧ IsExpChain xs ∧
    (xs ≠ [] → ∃ k : Int, -1074 ≤ k ∧ k ≤ 971 ∧
      (∀ y ∈ xs, ∃ m : Int, y = (m : Rat) * pow2Int k) ∧ ratAbs x < pow2Int k)

private theorem growExpansion_preserves_mult {rn : Rat → Rat} (hrn : IsIEEE64Nearest rn)
    (e : List Rat) (k : Int) (hk1 : -1074 ≤ k) (hk2 : k ≤ 971) :
    ∀ (b : Rat) (K : Nat), K + e.length ≤ 960 →
      (∀ x ∈ e, IsBinary64Val x ∧ ratAbs x ≤ ((2^K : Nat) : Rat) ∧
        ∃ m : Int, x = (m : Rat) * pow2Int k) →
      (IsBinary64Val b ∧ ratAbs b ≤ ((2^K : Nat) : Rat) ∧ ∃ m : Int, b = (m : Rat) * pow2Int k) →
      ∀ y ∈ growExpansion rn e b, ∃ m : Int, y = (m : Rat) * pow2Int k := by
  induction e with
  | nil =>
    intro b _ _ _ ⟨_, _, hbM⟩ y hy; unfold growExpansion at hy
    by_cases hz : (b == 0) = true
    · rw [ite_eq_left hz] at hy; cases hy
    · rw [ite_eq_right hz] at hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      exact hy ▸ hbM
  | cons h t ih =>
    intro b K hK he ⟨hb64, hbB, hbM⟩ y hy; unfold growExpansion at hy
    have hKle : K ≤ 960 := Nat.le_trans (Nat.le_add_right K _) hK
    have hh := he h (List.mem_cons_self ..)
    have ht : ∀ x ∈ t, IsBinary64Val x ∧ ratAbs x ≤ ((2^(K + 1) : Nat) : Rat) ∧
        ∃ m : Int, x = (m : Rat) * pow2Int k := fun x hx =>
      ⟨(he x (List.mem_cons_of_mem h hx)).1,
       Rat.le_trans (he x (List.mem_cons_of_mem h hx)).2.1 (rat_pow2_le (Nat.le_succ K)),
       (he x (List.mem_cons_of_mem h hx)).2.2⟩
    have hts := twoSum_exact rn hrn b h hb64 hh.1
      (Rat.le_trans hbB (rat_pow2_le hKle)) (Rat.le_trans hh.2.1 (rat_pow2_le hKle))
    rcases hts_eq : twoSum rn b h with ⟨s, err⟩; rw [hts_eq] at hts hy; dsimp only at hts hy
    have hsEq : s = rn (b + h) := by
      have := congrArg Prod.fst hts_eq; unfold twoSum fadd64 at this; exact this.symm
    have hbhB : ratAbs (b + h) ≤ ((2^(K + 1) : Nat) : Rat) := by
      have h2 : ((2^K : Nat) : Rat) + ((2^K : Nat) : Rat) = ((2^(K + 1) : Nat) : Rat) := by
        rw [← Rat.natCast_add, ← Nat.mul_two, ← Nat.pow_succ]
      exact Rat.le_trans (ratAbs_add_le b h) (h2 ▸ rat_add_le_add hbB hh.2.1)
    have hsB : ratAbs s ≤ ((2^(K + 1) : Nat) : Rat) := by
      rw [hsEq]; exact nearest_abs_pow2_le hrn
        (Nat.le_trans (Nat.add_le_add_right hKle 1) (by decide)) hbhB
    have hsM : ∃ m : Int, s = (m : Rat) * pow2Int k := by
      rw [hsEq]; exact nearest_preserves_mult hrn hk1 hk2
        (Rat.le_trans hbhB (r_pow2_le_f64Max (K + 1)
          (Nat.le_trans (Nat.add_le_add_right hKle 1) (by decide))))
        (mult_add hbM hh.2.2)
    have herrM : ∃ m : Int, err = (m : Rat) * pow2Int k := by
      have heq : err = b + h - s := by
        rw [← hts.1, Rat.add_comm, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel,
            Rat.add_zero]
      rw [heq]; exact mult_sub (mult_add hbM hh.2.2) hsM
    have hK' : K + 1 + t.length ≤ 960 := by
      simp only [List.length_cons] at hK; rwa [Nat.add_right_comm]
    by_cases hz : (err == 0) = true
    · rw [ite_eq_left hz] at hy; exact ih s (K + 1) hK' ht ⟨hts.2.1, hsB, hsM⟩ y hy
    · rw [ite_eq_right hz] at hy; rcases List.mem_cons.mp hy with rfl | hy'
      · exact herrM
      · exact ih s (K + 1) hK' ht ⟨hts.2.1, hsB, hsM⟩ y hy'

private theorem growExpansion_spec {rn : Rat → Rat} (hrn : IsIEEE64Nearest rn) (e : List Rat) :
    ∀ (b : Rat) (K : Nat), K + e.length ≤ 960 →
      (∀ x ∈ e, IsBinary64Val x ∧ ratAbs x ≤ ((2^K : Nat) : Rat)) →
      (IsBinary64Val b ∧ ratAbs b ≤ ((2^K : Nat) : Rat)) →
      expSum (growExpansion rn e b) = expSum e + b ∧
      (∀ x ∈ growExpansion rn e b, IsBinary64Val x ∧ ratAbs x ≤ ((2^(K + e.length) : Nat) : Rat)) ∧
      (growExpansion rn e b).length ≤ e.length + 1 ∧
      (IsExpChain e → IsExpChain (growExpansion rn e b)) := by
  induction e with
  | nil =>
    intro b K _ _ ⟨hb64, hbB⟩; unfold growExpansion; by_cases hz : (b == 0) = true
    · rw [ite_eq_left hz, beq_iff_eq.mp hz]
      exact ⟨by unfold expSum; rw [Rat.add_zero], fun _ h => (by cases h),
        Nat.zero_le _, fun _ => trivial⟩
    · rw [ite_eq_right hz]
      refine ⟨by change b + 0 = 0 + b; rw [Rat.add_zero, Rat.zero_add], fun x hx => ?_,
        Nat.le_refl _, fun _ => ⟨fun h => hz (beq_iff_eq.mpr h), trivial, fun h => absurd rfl h⟩⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rw [hx]; exact ⟨hb64, by simpa using hbB⟩
  | cons h t ih =>
    intro b K hK he ⟨hb64, hbB⟩; unfold growExpansion
    have hKle : K ≤ 960 := Nat.le_trans (Nat.le_add_right K _) hK
    have hh := he h (List.mem_cons_self ..)
    have ht : ∀ x ∈ t, IsBinary64Val x ∧ ratAbs x ≤ ((2^(K + 1) : Nat) : Rat) := fun x hx =>
      ⟨(he x (List.mem_cons_of_mem h hx)).1,
       Rat.le_trans (he x (List.mem_cons_of_mem h hx)).2 (rat_pow2_le (Nat.le_succ K))⟩
    have hts := twoSum_exact rn hrn b h hb64 hh.1
      (Rat.le_trans hbB (rat_pow2_le hKle)) (Rat.le_trans hh.2 (rat_pow2_le hKle))
    rcases hts_eq : twoSum rn b h with ⟨s, err⟩; rw [hts_eq] at hts; dsimp only at hts ⊢
    have hsEq : s = rn (b + h) := by
      have := congrArg Prod.fst hts_eq; unfold twoSum fadd64 at this; exact this.symm
    have hbhB : ratAbs (b + h) ≤ ((2^(K + 1) : Nat) : Rat) := by
      have h2 : ((2^K : Nat) : Rat) + ((2^K : Nat) : Rat) = ((2^(K + 1) : Nat) : Rat) := by
        rw [← Rat.natCast_add, ← Nat.mul_two, ← Nat.pow_succ]
      exact Rat.le_trans (ratAbs_add_le b h) (h2 ▸ rat_add_le_add hbB hh.2)
    have hbhFin := Rat.le_trans hbhB
      (r_pow2_le_f64Max (K + 1) (Nat.le_trans (Nat.add_le_add_right hKle 1) (by decide)))
    have hsB : ratAbs s ≤ ((2^(K + 1) : Nat) : Rat) := by
      rw [hsEq]; exact nearest_abs_pow2_le hrn
        (Nat.le_trans (Nat.add_le_add_right hKle 1) (by decide)) hbhB
    have hK' : K + 1 + t.length ≤ 960 := by
      simp only [List.length_cons] at hK; rwa [Nat.add_right_comm]
    have hKeq : K + 1 + t.length = K + (h :: t).length := by
      simp only [List.length_cons]; rw [Nat.add_right_comm, Nat.add_assoc]
    have ⟨ihSum, ihB, ihLen, ihCh⟩ := ih s (K + 1) hK' ht ⟨hts.2.1, hsB⟩
    have herrB : ratAbs err ≤ ((2^(K + (h :: t).length) : Nat) : Rat) := by
      have hopt := nearest_optimal hrn hbhFin hb64
      have heq : err = -(rn (b + h) - (b + h)) := by
        rw [← hsEq, Rat.neg_sub, ← hts.1, Rat.add_comm, Rat.sub_eq_add_neg, Rat.add_assoc,
            Rat.add_neg_cancel, Rat.add_zero]
      have h1 : ratAbs (b - (b + h)) = ratAbs h := by
        rw [Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add,
            ratAbs_neg]
      rw [heq, ratAbs_neg]; rw [h1] at hopt
      exact Rat.le_trans (Rat.le_trans hopt hh.2) (rat_pow2_le (Nat.le_add_right K _))
    have hsum_step : err + expSum (growExpansion rn t s) = expSum (h :: t) + b := by
      rw [ihSum]; change err + (expSum t + s) = (h + expSum t) + b
      rw [Rat.add_comm (expSum t) s, ← Rat.add_assoc err s, Rat.add_comm err s, hts.1,
          Rat.add_comm b h, Rat.add_assoc h b, Rat.add_comm b (expSum t), ← Rat.add_assoc h]
    by_cases hz : (err == 0) = true
    · rw [ite_eq_left hz]
      refine ⟨by rw [← hsum_step, beq_iff_eq.mp hz, Rat.zero_add],
        fun x hx => hKeq ▸ ihB x hx, Nat.le_trans ihLen (Nat.le_succ _), fun hch => ihCh hch.2.1⟩
    · rw [ite_eq_right hz]
      refine ⟨by unfold expSum; exact hsum_step,
        fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨hts.2.2, herrB⟩
          · exact hKeq ▸ ihB x hx',
        Nat.succ_le_succ ihLen, fun hch => ?_⟩
      refine ⟨fun h => hz (beq_iff_eq.mpr h), ihCh hch.2.1, fun _ => ?_⟩
      rcases hrn.binade (b + h) hbhFin with ⟨ks, hks, hserr⟩
      have herr_lt_es : ratAbs err < pow2Int (b64Exp (b + h)) := by
        have heq : err = -(rn (b + h) - (b + h)) := by
          rw [← hsEq, Rat.neg_sub, ← hts.1, Rat.add_comm, Rat.sub_eq_add_neg, Rat.add_assoc,
              Rat.add_neg_cancel, Rat.add_zero]
        rw [heq, ratAbs_neg]
        refine rat_lt_of_le_of_lt hserr ?_
        have hp := Rat.mul_pos (r_div_pos r_zero_lt_one (by decide : (0 : Rat) < 2))
          (pow2Int_pos (b64Exp (b + h)))
        rw [← r_one_sub_half, r_sub_mul, Rat.one_mul] at hp; exact (Rat.lt_iff_sub_pos _ _).mpr hp
      cases htNil : t with
      | nil =>
        have ⟨hesLo, hesHi, _, _⟩ := b64Exp_bounds hbhFin
        refine ⟨b64Exp (b + h), hesLo, hesHi, fun y hy => ?_, herr_lt_es⟩
        unfold growExpansion at hy
        by_cases hsz : (s == 0) = true
        · rw [ite_eq_left hsz] at hy; cases hy
        · rw [ite_eq_right hsz] at hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          exact ⟨ks, hy.trans (hsEq.trans hks)⟩
      | cons t0 ts =>
        have htNe : t0 :: ts ≠ [] := by intro c; cases c
        have hch' := hch; rw [htNil] at hch' ht hK'
        rcases hch'.2.2 htNe with ⟨kt, hkt1, hkt2, htM, hhLt⟩
        let km := min (b64Exp (b + h)) kt
        have hkm1 : -1074 ≤ km := by
          change -1074 ≤ if b64Exp (b + h) ≤ kt then b64Exp (b + h) else kt
          by_cases hc : b64Exp (b + h) ≤ kt
          · rw [ite_eq_left hc]; exact (b64Exp_bounds hbhFin).1
          · rw [ite_eq_right hc]; exact hkt1
        have hkm2 : km ≤ 971 := Int.le_trans (i_min_le_r _ _) hkt2
        have herr_lt_kt : ratAbs err < pow2Int kt := by
          have hopt := nearest_optimal hrn hbhFin hb64
          have heq : err = -(rn (b + h) - (b + h)) := by
            rw [← hsEq, Rat.neg_sub, ← hts.1, Rat.add_comm, Rat.sub_eq_add_neg, Rat.add_assoc,
                Rat.add_neg_cancel, Rat.add_zero]
          have h1 : ratAbs (b - (b + h)) = ratAbs h := by
            rw [Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add,
                ratAbs_neg]
          rw [heq, ratAbs_neg]; exact rat_lt_of_le_of_lt (h1 ▸ hopt) hhLt
        have herr_lt_km : ratAbs err < pow2Int km := by
          dsimp only [km]; change ratAbs err < pow2Int (if b64Exp (b + h) ≤ kt then _ else _)
          by_cases hc : b64Exp (b + h) ≤ kt
          · rw [ite_eq_left hc]; exact herr_lt_es
          · rw [ite_eq_right hc]; exact herr_lt_kt
        have hsM : ∃ m : Int, s = (m : Rat) * pow2Int km :=
          mult_of_le_exp ⟨ks, hsEq.trans hks⟩ (i_min_le_l _ _)
        have htM' : ∀ x ∈ t0 :: ts, IsBinary64Val x ∧ ratAbs x ≤ ((2^(K + 1) : Nat) : Rat) ∧
            ∃ m : Int, x = (m : Rat) * pow2Int km := fun x hx =>
          ⟨(ht x hx).1, (ht x hx).2, mult_of_le_exp (htM x hx) (i_min_le_r _ _)⟩
        exact ⟨km, hkm1, hkm2, growExpansion_preserves_mult hrn (t0 :: ts) km hkm1 hkm2 s (K + 1)
          hK' htM' ⟨hts.2.1, hsB, hsM⟩, herr_lt_km⟩

private theorem expSum_mult {e : List Rat} {k : Int}
    (hm : ∀ y ∈ e, ∃ m : Int, y = (m : Rat) * pow2Int k) :
    ∃ M : Int, expSum e = (M : Rat) * pow2Int k := by
  induction e with
  | nil => exact ⟨0, by simp [expSum]⟩
  | cons x xs ih =>
    exact mult_add (hm x (List.mem_cons_self ..)) (ih fun y hy => hm y (List.mem_cons_of_mem x hy))

private theorem expSignLast_eq_triSign : ∀ e : List Rat, IsExpChain e →
    (e ≠ [] → expSum e ≠ 0) ∧ expSignLast e = triSignRat (expSum e)
  | [], _ => ⟨fun h => absurd rfl h, rfl⟩
  | [x], hch => ⟨fun _ => by change x + 0 ≠ 0; rw [Rat.add_zero]; exact hch.1,
      by change triSignRat x = triSignRat (x + 0); rw [Rat.add_zero]⟩
  | x :: y :: ys, hch => by
    have ⟨ihNe, ihSgn⟩ := expSignLast_eq_triSign (y :: ys) hch.2.1
    have hne : expSum (y :: ys) ≠ 0 := ihNe (by intro c; cases c)
    rcases hch.2.2 (by intro c; cases c) with ⟨k, _, _, hm, hxLt⟩
    rcases expSum_mult hm with ⟨M, hM⟩
    have hMne : M ≠ 0 := fun h0 => hne (by rw [hM, h0, Rat.intCast_zero, Rat.zero_mul])
    have hge : pow2Int k ≤ ratAbs (expSum (y :: ys)) := by
      rw [hM, ratAbs_mul, ratAbs_intCast, ratAbs_of_nonneg (Rat.le_of_lt (pow2Int_pos k))]
      simpa [Rat.one_mul] using rat_mul_le_mul_of_nonneg_right
        (rat_natCast_le (Int.natAbs_pos.mpr hMne)) (Rat.le_of_lt (pow2Int_pos k))
    have hdom : ratAbs x < ratAbs (expSum (y :: ys)) := rat_lt_of_lt_of_le hxLt hge
    have hsign_add : expSum (x :: y :: ys) ≠ 0 ∧
        triSignRat (expSum (x :: y :: ys)) = triSignRat (expSum (y :: ys)) := by
      change x + expSum (y :: ys) ≠ 0 ∧
        triSignRat (x + expSum (y :: ys)) = triSignRat (expSum (y :: ys))
      generalize hS_eq : expSum (y :: ys) = S at hne hdom ⊢
      unfold triSignRat; by_cases hS : S > 0
      · rw [ratAbs_of_nonneg (Rat.le_of_lt hS)] at hdom
        have hxLo : -S < x := rat_lt_of_lt_of_le (Rat.neg_lt_neg hdom)
          (ratAbs_le_iff.mp (Rat.le_refl (a := ratAbs x))).1
        have hpos : x + S > 0 := by
          have h := (Rat.add_lt_add_right (c := S)).mpr hxLo; rwa [Rat.neg_add_cancel] at h
        exact ⟨rat_ne_zero_of_pos hpos, by rw [ite_eq_left hpos, ite_eq_left hS]⟩
      · have hSneg : S < 0 := r_lt_of_le_ne (Rat.not_lt.mp hS) hne
        rw [ratAbs_of_neg hSneg] at hdom
        have hxHi : x < -S := rat_lt_of_le_of_lt
          (ratAbs_le_iff.mp (Rat.le_refl (a := ratAbs x))).2 hdom
        have hneg : x + S < 0 := by
          have h := (Rat.add_lt_add_right (c := S)).mpr hxHi; rwa [Rat.neg_add_cancel] at h
        exact ⟨fun h0 => Rat.lt_irrefl (h0 ▸ hneg), by
          rw [ite_eq_right (Rat.not_lt.mpr (Rat.le_of_lt hneg)), ite_eq_left hneg,
              ite_eq_right hS, ite_eq_left hSneg]⟩
    exact ⟨fun _ => hsign_add.1, by unfold expSignLast; rw [ihSgn]; exact hsign_add.2.symm⟩

public section

/--
  Shewchuk `Grow-Expansion` exact sum preservation (`clipper.core.h:1238-1255`):
  for ANY `IsIEEE64Nearest rn`, any binary64 expansion `e` and scalar `b` bounded by `2^K`
  (`K + e.length ≤ 960`), `growExpansion rn e b` preserves the exact rational sum identically
  (`expSum (growExpansion rn e b) = expSum e + b`) and keeps all components binary64.
-/
theorem growExpansion_sum_exact (rn : Rat → Rat) (hrn : IsIEEE64Nearest rn)
    (e : List Rat) (b : Rat) (K : Nat) (hK : K + e.length ≤ 960)
    (he : ∀ x ∈ e, IsBinary64Val x ∧ ratAbs x ≤ ((2^K : Nat) : Rat))
    (hb : IsBinary64Val b ∧ ratAbs b ≤ ((2^K : Nat) : Rat)) :
    expSum (growExpansion rn e b) = expSum e + b ∧
    (∀ x ∈ growExpansion rn e b, IsBinary64Val x ∧ ratAbs x ≤ ((2^(K + e.length) : Nat) : Rat)) ∧
    (growExpansion rn e b).length ≤ e.length + 1 :=
  let ⟨h1, h2, h3, _⟩ := growExpansion_spec hrn e b K hK he hb; ⟨h1, h2, h3⟩

end

private theorem coord_mult_m452 {c : Rat} (hb : IsBinary64Val c)
    (hc : c = 0 ∨ ((1 : Rat) / ((2^400 : Nat) : Rat) ≤ ratAbs c ∧
      ratAbs c ≤ ((2^400 : Nat) : Rat))) :
    ratAbs c ≤ ((2^400 : Nat) : Rat) ∧ ∃ m : Int, c = (m : Rat) * pow2Int (-452) := by
  rcases hc with rfl | ⟨hlo, hhi⟩
  · exact ⟨by rw [ratAbs_of_nonneg Rat.le_refl]; exact Rat.natCast_nonneg,
      ⟨0, by rw [Rat.intCast_zero, Rat.zero_mul]⟩⟩
  · refine ⟨hhi, mult_of_le_exp (b64_mult_canon hb) (Int.not_lt.mp fun hlt => ?_)⟩
    have hstep : b64Exp c + 53 ≤ -400 := by
      have h1 := Int.add_le_add_right (Int.lt_iff_add_one_le.mp hlt) 52; rwa [Int.add_assoc] at h1
    have hpow : pow2Int (-400) = (1 : Rat) / ((2^400 : Nat) : Rat) := by
      unfold pow2Int; rw [ite_eq_right (by decide)]; rfl
    exact Rat.not_le.mpr (rat_lt_of_lt_of_le (b64Exp_bounds (isBinary64_le_max hb)).2.2.2
      (hpow ▸ pow2Int_mono hstep)) hlo

private theorem twoDiff_range_props {rn : Rat → Rat} (hrn : IsIEEE64Nearest rn) {p q : Rat}
    (hp : IsBinary64Val p) (hq : IsBinary64Val q)
    (hpM : ratAbs p ≤ ((2^400 : Nat) : Rat) ∧ ∃ m : Int, p = (m : Rat) * pow2Int (-452))
    (hqM : ratAbs q ≤ ((2^400 : Nat) : Rat) ∧ ∃ m : Int, q = (m : Rat) * pow2Int (-452)) :
    let (s, e) := twoDiff rn p q
    s + e = p - q ∧ IsBinary64Val s ∧ IsBinary64Val e ∧
    ratAbs s ≤ ((2^401 : Nat) : Rat) ∧ ratAbs e ≤ ((2^401 : Nat) : Rat) ∧
    (∃ m : Int, s = (m : Rat) * pow2Int (-452)) ∧ (∃ m : Int, e = (m : Rat) * pow2Int (-452)) := by
  have hp960 := Rat.le_trans hpM.1 (rat_pow2_le (by decide : 400 ≤ 960))
  have hq960 := Rat.le_trans hqM.1 (rat_pow2_le (by decide : 400 ≤ 960))
  have htd := twoDiff_exact rn hrn p q hp hq hp960 hq960
  rcases htd_eq : twoDiff rn p q with ⟨s, e⟩; rw [htd_eq] at htd; dsimp only at htd ⊢
  have hsEq : s = rn (p - q) := by
    have := congrArg Prod.fst htd_eq; unfold twoDiff fsub64 at this; exact this.symm
  have hpqB : ratAbs (p - q) ≤ ((2^401 : Nat) : Rat) := by
    have h2 : ((2^400 : Nat) : Rat) + ((2^400 : Nat) : Rat) = ((2^401 : Nat) : Rat) := by
      rw [← Rat.natCast_add, ← Nat.mul_two, ← Nat.pow_succ]
    have htri := ratAbs_add_le p (-q); rw [ratAbs_neg, ← Rat.sub_eq_add_neg] at htri
    exact Rat.le_trans htri (h2 ▸ rat_add_le_add hpM.1 hqM.1)
  have hsB : ratAbs s ≤ ((2^401 : Nat) : Rat) := by
    rw [hsEq]; exact nearest_abs_pow2_le hrn (by decide) hpqB
  have heB : ratAbs e ≤ ((2^401 : Nat) : Rat) := by
    have hopt := nearest_optimal hrn (Rat.le_trans hpqB (r_pow2_le_f64Max 401 (by decide))) hp
    have heq : e = -(rn (p - q) - (p - q)) := by
      rw [← hsEq, Rat.neg_sub, ← htd.1, Rat.add_comm, Rat.sub_eq_add_neg, Rat.add_assoc,
          Rat.add_neg_cancel, Rat.add_zero]
    rw [show p - (p - q) = q by
      rw [Rat.sub_eq_add_neg, Rat.neg_sub, Rat.add_comm, Rat.sub_eq_add_neg, Rat.add_assoc,
          Rat.neg_add_cancel, Rat.add_zero]] at hopt
    rw [heq, ratAbs_neg]
    exact Rat.le_trans hopt (Rat.le_trans hqM.1 (rat_pow2_le (by decide : 400 ≤ 401)))
  have hsM : ∃ m : Int, s = (m : Rat) * pow2Int (-452) := by
    rw [hsEq]; exact nearest_preserves_mult hrn (by decide) (by decide)
      (Rat.le_trans hpqB (r_pow2_le_f64Max 401 (by decide))) (mult_sub hpM.2 hqM.2)
  have heM : ∃ m : Int, e = (m : Rat) * pow2Int (-452) := by
    have heq : e = p - q - s := by
      rw [← htd.1, Rat.add_comm, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel,
          Rat.add_zero]
    rw [heq]; exact mult_sub (mult_sub hpM.2 hqM.2) hsM
  exact ⟨htd.1, htd.2.1, htd.2.2, hsB, heB, hsM, heM⟩

private theorem growProdFMA_step {rn : Rat → Rat} (hrn : IsIEEE64Nearest rn)
    {e : List Rat} {x y : Rat} {K K' L L' : Nat} (hK1 : 802 ≤ K) (hK2 : K + 2 * L + 3 ≤ 960)
    (hK' : K + 2 * L + 1 ≤ K') (hL' : L + 2 ≤ L')
    (hL : e.length ≤ L) (heB : ∀ z ∈ e, IsBinary64Val z ∧ ratAbs z ≤ ((2^K : Nat) : Rat))
    (heCh : IsExpChain e)
    (hx : IsBinary64Val x ∧ ratAbs x ≤ ((2^401 : Nat) : Rat) ∧
      ∃ m : Int, x = (m : Rat) * pow2Int (-452))
    (hy : IsBinary64Val y ∧ ratAbs y ≤ ((2^401 : Nat) : Rat) ∧
      ∃ m : Int, y = (m : Rat) * pow2Int (-452)) :
    let e' := growProdFMA rn e x y
    expSum e' = expSum e + x * y ∧
    (∀ z ∈ e', IsBinary64Val z ∧ ratAbs z ≤ ((2^K' : Nat) : Rat)) ∧
    e'.length ≤ L' ∧ IsExpChain e' := by
  have hxyB : ratAbs (x * y) ≤ ((2^802 : Nat) : Rat) := by
    rw [ratAbs_mul, show (2^802 : Nat) = 2^401 * 2^401 by rw [← Nat.pow_add], Rat.natCast_mul]
    exact Rat.le_trans (rat_mul_le_mul_of_nonneg_right hx.2.1 (ratAbs_nonneg y))
      (rat_mul_le_mul_of_nonneg_left hy.2.1 Rat.natCast_nonneg)
  have hprod : x * y = 0 ∨ ((1 : Rat) / ((2^968 : Nat) : Rat) ≤ ratAbs (x * y) ∧
      ratAbs (x * y) ≤ ((2^1000 : Nat) : Rat)) := by
    by_cases hz : x * y = 0
    · exact Or.inl hz
    · refine Or.inr ⟨?_, Rat.le_trans hxyB (rat_pow2_le (by decide))⟩
      rcases hx.2.2 with ⟨mx, hmx⟩; rcases hy.2.2 with ⟨my, hmy⟩
      have hxy : x * y = ((mx * my : Int) : Rat) * pow2Int (-904) := by
        rw [hmx, hmy, Rat.intCast_mul, show (-904 : Int) = (-452) + (-452) from rfl, pow2Int_add,
            Rat.mul_assoc (mx : Rat), ← Rat.mul_assoc (pow2Int (-452)),
            Rat.mul_comm (pow2Int (-452)) (my : Rat), Rat.mul_assoc (my : Rat), ← Rat.mul_assoc]
      have hmNe : mx * my ≠ 0 := fun h0 => hz (by rw [hxy, h0, Rat.intCast_zero, Rat.zero_mul])
      have hge904 : pow2Int (-904) ≤ ratAbs (x * y) := by
        rw [hxy, ratAbs_mul, ratAbs_intCast, ratAbs_of_nonneg (Rat.le_of_lt (pow2Int_pos _))]
        simpa [Rat.one_mul] using rat_mul_le_mul_of_nonneg_right
          (rat_natCast_le (Int.natAbs_pos.mpr hmNe)) (Rat.le_of_lt (pow2Int_pos _))
      have h968 : (1 : Rat) / ((2^968 : Nat) : Rat) = pow2Int (-968) := by
        unfold pow2Int; rw [ite_eq_right (by decide)]; rfl
      exact Rat.le_trans (h968 ▸ pow2Int_mono (by decide : (-968 : Int) ≤ -904)) hge904
  have htp := twoProdFMA_exact rn hrn x y hx.1 hy.1 hprod
  unfold growProdFMA; rcases htp_eq : twoProdFMA rn x y with ⟨p, err⟩
  rw [htp_eq] at htp; dsimp only at htp ⊢
  have hpEq : p = rn (x * y) := by
    have := congrArg Prod.fst htp_eq; unfold twoProdFMA fmul64 at this; exact this.symm
  have hpB : ratAbs p ≤ ((2^K : Nat) : Rat) :=
    Rat.le_trans (hpEq ▸ nearest_abs_pow2_le hrn (by decide) hxyB) (rat_pow2_le hK1)
  have herrB : ratAbs err ≤ ((2^(K + e.length) : Nat) : Rat) := by
    have h0b64 : IsBinary64Val 0 := ⟨0, 0, by decide, by decide, by decide, by simp⟩
    have hopt := nearest_optimal hrn (Rat.le_trans hxyB (r_pow2_le_f64Max 802 (by decide))) h0b64
    have heq : err = -(rn (x * y) - x * y) := by
      rw [← hpEq, Rat.neg_sub, ← htp.1, Rat.add_comm, Rat.sub_eq_add_neg, Rat.add_assoc,
          Rat.add_neg_cancel, Rat.add_zero]
    rw [heq, ratAbs_neg]
    rw [show (0 : Rat) - x * y = -(x * y) by rw [Rat.sub_eq_add_neg, Rat.zero_add],
        ratAbs_neg] at hopt
    exact Rat.le_trans (Rat.le_trans hopt hxyB)
      (rat_pow2_le (Nat.le_trans hK1 (Nat.le_add_right K _)))
  have hK2' := Nat.le_trans
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hL) K) 3) hK2
  have hK_e : K + e.length ≤ 960 := Nat.le_trans (Nat.le_trans (Nat.add_le_add_left
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) K) (Nat.le_add_right _ 3)) hK2'
  have ⟨hs1, hb1, hl1, hc1⟩ := growExpansion_spec hrn e p K hK_e heB ⟨htp.2.1, hpB⟩
  have hK_e1 : K + e.length + (growExpansion rn e p).length ≤ 960 := by
    have h1 := Nat.add_le_add_left hl1 (K + e.length)
    have h2 : K + e.length + (e.length + 1) ≤ K + 2 * e.length + 3 := by
      rw [Nat.two_mul, ← Nat.add_assoc K e.length e.length, ← Nat.add_assoc]
      exact Nat.add_le_add_left (by decide : 1 ≤ 3) _
    exact Nat.le_trans (Nat.le_trans h1 h2) hK2'
  have ⟨hs2, hb2, hl2, hc2⟩ := growExpansion_spec hrn (growExpansion rn e p) err (K + e.length)
    hK_e1 hb1 ⟨htp.2.2, herrB⟩
  have hKmon : K + e.length + (growExpansion rn e p).length ≤ K' := by
    have h1 : K + e.length + (growExpansion rn e p).length ≤ K + 2 * e.length + 1 := by
      rw [Nat.two_mul, ← Nat.add_assoc K e.length e.length, Nat.add_assoc (K + e.length)]
      exact Nat.add_le_add_left hl1 (K + e.length)
    exact Nat.le_trans (Nat.le_trans h1 (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hL) K) 1)) hK'
  exact ⟨by rw [hs2, hs1, Rat.add_assoc, htp.1],
    fun z hz => ⟨(hb2 z hz).1, Rat.le_trans (hb2 z hz).2 (rat_pow2_le hKmon)⟩,
    Nat.le_trans (Nat.le_trans (Nat.le_trans hl2 (Nat.succ_le_succ hl1))
      (Nat.add_le_add_right hL 2)) hL', hc2 (hc1 heCh)⟩

private theorem cross_expand_alg (ux0 ux1 uy0 uy1 vx0 vx1 vy0 vy1 : Rat) :
    0 + ux0 * vy0 + (-uy0) * vx0 + ux0 * vy1 + (-uy0) * vx1 +
      ux1 * vy0 + (-uy1) * vx0 + ux1 * vy1 + (-uy1) * vx1 =
    (ux0 + ux1) * (vy0 + vy1) - (uy0 + uy1) * (vx0 + vx1) := by
  rw [Rat.zero_add, Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.add_mul, Rat.mul_add, Rat.mul_add,
      Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_add, Rat.neg_add, Rat.neg_mul, Rat.neg_mul,
      Rat.neg_mul, Rat.neg_mul]
  simp only [Rat.add_assoc]
  rw [Rat.add_left_comm (-(uy0 * vx0)) (ux0 * vy1),
      Rat.add_left_comm (-(uy0 * vx1)) (ux1 * vy0), Rat.add_left_comm (-(uy0 * vx0)) (ux1 * vy0),
      Rat.add_left_comm (-(uy1 * vx0)) (ux1 * vy1), Rat.add_left_comm (-(uy0 * vx1)) (ux1 * vy1),
      Rat.add_left_comm (-(uy0 * vx0)) (ux1 * vy1)]

public section

/--
  Full Shewchuk `CrossProductSignExact` expansion soundness (`clipper.core.h:1188-1273`):
  for ANY `IsIEEE64Nearest rn` and any 8 binary64 coordinates in `{0} ∪ [2^-400, 2^400]`,
  `crossProductSignExactExpansion` returns the EXACT rational sign
  `triSignRat ((bx - ax) * (dy - cy) - (by_ - ay) * (dx - cx))` directly from `sum[len - 1]`.
-/
theorem shewchukCrossExact_sound (rn : Rat → Rat) (hrn : IsIEEE64Nearest rn)
    (ax ay bx by_ cx cy dx dy : Rat)
    (hax : IsBinary64Val ax ∧
      (ax = 0 ∨ ((1 : Rat) / ((2^400 : Nat) : Rat) ≤ ratAbs ax ∧
        ratAbs ax ≤ ((2^400 : Nat) : Rat))))
    (hay : IsBinary64Val ay ∧
      (ay = 0 ∨ ((1 : Rat) / ((2^400 : Nat) : Rat) ≤ ratAbs ay ∧
        ratAbs ay ≤ ((2^400 : Nat) : Rat))))
    (hbx : IsBinary64Val bx ∧
      (bx = 0 ∨ ((1 : Rat) / ((2^400 : Nat) : Rat) ≤ ratAbs bx ∧
        ratAbs bx ≤ ((2^400 : Nat) : Rat))))
    (hby : IsBinary64Val by_ ∧
      (by_ = 0 ∨ ((1 : Rat) / ((2^400 : Nat) : Rat) ≤ ratAbs by_ ∧
        ratAbs by_ ≤ ((2^400 : Nat) : Rat))))
    (hcx : IsBinary64Val cx ∧
      (cx = 0 ∨ ((1 : Rat) / ((2^400 : Nat) : Rat) ≤ ratAbs cx ∧
        ratAbs cx ≤ ((2^400 : Nat) : Rat))))
    (hcy : IsBinary64Val cy ∧
      (cy = 0 ∨ ((1 : Rat) / ((2^400 : Nat) : Rat) ≤ ratAbs cy ∧
        ratAbs cy ≤ ((2^400 : Nat) : Rat))))
    (hdx : IsBinary64Val dx ∧
      (dx = 0 ∨ ((1 : Rat) / ((2^400 : Nat) : Rat) ≤ ratAbs dx ∧
        ratAbs dx ≤ ((2^400 : Nat) : Rat))))
    (hdy : IsBinary64Val dy ∧
      (dy = 0 ∨ ((1 : Rat) / ((2^400 : Nat) : Rat) ≤ ratAbs dy ∧
        ratAbs dy ≤ ((2^400 : Nat) : Rat)))) :
    crossProductSignExactExpansion rn ax ay bx by_ cx cy dx dy =
      triSignRat ((bx - ax) * (dy - cy) - (by_ - ay) * (dx - cx)) := by
  unfold crossProductSignExactExpansion
  have hux := twoDiff_range_props hrn hbx.1 hax.1
    (coord_mult_m452 hbx.1 hbx.2) (coord_mult_m452 hax.1 hax.2)
  have huy := twoDiff_range_props hrn hby.1 hay.1
    (coord_mult_m452 hby.1 hby.2) (coord_mult_m452 hay.1 hay.2)
  have hvx := twoDiff_range_props hrn hdx.1 hcx.1
    (coord_mult_m452 hdx.1 hdx.2) (coord_mult_m452 hcx.1 hcx.2)
  have hvy := twoDiff_range_props hrn hdy.1 hcy.1
    (coord_mult_m452 hdy.1 hdy.2) (coord_mult_m452 hcy.1 hcy.2)
  rcases h1 : twoDiff rn bx ax with ⟨ux0, ux1⟩; rw [h1] at hux
  rcases h2 : twoDiff rn by_ ay with ⟨uy0, uy1⟩; rw [h2] at huy
  rcases h3 : twoDiff rn dx cx with ⟨vx0, vx1⟩; rw [h3] at hvx
  rcases h4 : twoDiff rn dy cy with ⟨vy0, vy1⟩; rw [h4] at hvy
  dsimp only at hux huy hvx hvy ⊢
  have hneg : ∀ {u : Rat}, (IsBinary64Val u ∧ ratAbs u ≤ ((2^401 : Nat) : Rat) ∧
      ∃ m : Int, u = (m : Rat) * pow2Int (-452)) →
      IsBinary64Val (-u) ∧ ratAbs (-u) ≤ ((2^401 : Nat) : Rat) ∧
      ∃ m : Int, -u = (m : Rat) * pow2Int (-452) := fun ⟨hb, hB, ⟨m, hm⟩⟩ =>
    ⟨isBinary64_neg hb, by rwa [ratAbs_neg], ⟨-m, by rw [hm, Rat.intCast_neg, Rat.neg_mul]⟩⟩
  have s1 := growProdFMA_step hrn (e := []) (K := 802) (K' := 803) (L := 0) (L' := 2)
    (by decide) (by decide) (by decide) (by decide) (Nat.le_refl 0)
    (fun _ h => by cases h) trivial
    ⟨hux.2.1, hux.2.2.2.1, hux.2.2.2.2.2.1⟩ ⟨hvy.2.1, hvy.2.2.2.1, hvy.2.2.2.2.2.1⟩
  dsimp only at s1; generalize growProdFMA rn [] ux0 vy0 = e1a at s1 ⊢
  have s2 := growProdFMA_step hrn (e := e1a) (K := 803) (K' := 808) (L := 2) (L' := 4)
    (by decide) (by decide) (by decide) (by decide) s1.2.2.1 s1.2.1 s1.2.2.2
    (hneg ⟨huy.2.1, huy.2.2.2.1, huy.2.2.2.2.2.1⟩) ⟨hvx.2.1, hvx.2.2.2.1, hvx.2.2.2.2.2.1⟩
  dsimp only at s2; generalize growProdFMA rn e1a (-uy0) vx0 = e1 at s2 ⊢
  have s3 := growProdFMA_step hrn (e := e1) (K := 808) (K' := 817) (L := 4) (L' := 6)
    (by decide) (by decide) (by decide) (by decide) s2.2.2.1 s2.2.1 s2.2.2.2
    ⟨hux.2.1, hux.2.2.2.1, hux.2.2.2.2.2.1⟩ ⟨hvy.2.2.1, hvy.2.2.2.2.1, hvy.2.2.2.2.2.2⟩
  dsimp only at s3; generalize growProdFMA rn e1 ux0 vy1 = e2a at s3 ⊢
  have s4 := growProdFMA_step hrn (e := e2a) (K := 817) (K' := 830) (L := 6) (L' := 8)
    (by decide) (by decide) (by decide) (by decide) s3.2.2.1 s3.2.1 s3.2.2.2
    (hneg ⟨huy.2.1, huy.2.2.2.1, huy.2.2.2.2.2.1⟩) ⟨hvx.2.2.1, hvx.2.2.2.2.1, hvx.2.2.2.2.2.2⟩
  dsimp only at s4; generalize growProdFMA rn e2a (-uy0) vx1 = e2 at s4 ⊢
  have s5 := growProdFMA_step hrn (e := e2) (K := 830) (K' := 847) (L := 8) (L' := 10)
    (by decide) (by decide) (by decide) (by decide) s4.2.2.1 s4.2.1 s4.2.2.2
    ⟨hux.2.2.1, hux.2.2.2.2.1, hux.2.2.2.2.2.2⟩ ⟨hvy.2.1, hvy.2.2.2.1, hvy.2.2.2.2.2.1⟩
  dsimp only at s5; generalize growProdFMA rn e2 ux1 vy0 = e3a at s5 ⊢
  have s6 := growProdFMA_step hrn (e := e3a) (K := 847) (K' := 868) (L := 10) (L' := 12)
    (by decide) (by decide) (by decide) (by decide) s5.2.2.1 s5.2.1 s5.2.2.2
    (hneg ⟨huy.2.2.1, huy.2.2.2.2.1, huy.2.2.2.2.2.2⟩) ⟨hvx.2.1, hvx.2.2.2.1, hvx.2.2.2.2.2.1⟩
  dsimp only at s6; generalize growProdFMA rn e3a (-uy1) vx0 = e3 at s6 ⊢
  have s7 := growProdFMA_step hrn (e := e3) (K := 868) (K' := 893) (L := 12) (L' := 14)
    (by decide) (by decide) (by decide) (by decide) s6.2.2.1 s6.2.1 s6.2.2.2
    ⟨hux.2.2.1, hux.2.2.2.2.1, hux.2.2.2.2.2.2⟩ ⟨hvy.2.2.1, hvy.2.2.2.2.1, hvy.2.2.2.2.2.2⟩
  dsimp only at s7; generalize growProdFMA rn e3 ux1 vy1 = e4a at s7 ⊢
  have s8 := growProdFMA_step hrn (e := e4a) (K := 893) (K' := 922) (L := 14) (L' := 16)
    (by decide) (by decide) (by decide) (by decide) s7.2.2.1 s7.2.1 s7.2.2.2
    (hneg ⟨huy.2.2.1, huy.2.2.2.2.1, huy.2.2.2.2.2.2⟩) ⟨hvx.2.2.1, hvx.2.2.2.2.1, hvx.2.2.2.2.2.2⟩
  dsimp only at s8; generalize growProdFMA rn e4a (-uy1) vx1 = e4 at s8 ⊢
  rw [(expSignLast_eq_triSign e4 s8.2.2.2).2, s8.1, s7.1, s6.1, s5.1, s4.1, s3.1, s2.1, s1.1,
      show expSum [] = 0 from rfl, cross_expand_alg, hux.1, huy.1, hvx.1, hvy.1]

end

end LeanQbe.T.Examples.Clipper2.Proofs
