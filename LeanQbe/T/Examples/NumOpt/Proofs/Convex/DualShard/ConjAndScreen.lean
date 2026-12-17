/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Helpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualShard.ConjAndScreen`: Conjugates, Column Finish & Cached Screening (`<= std3`)

Verifies `5` functions of `bwen_dual_shard.h` within the default heartbeat budget:
1. `bwen_ds_half_conj_hi_wp`: 1D half-line Fenchel conjugate upper bound.
2. `bwen_ds_coord_conj_hi_wp`: per-coordinate BWEN conjugate upper bound.
3. `bwen_ds_group_is_pure_wp`: zero-ridge unbounded-box detector.
4. `bwen_ds_screen_coord_bwen_wp`: single-coordinate Gap-Safe screening rule.
5. `bwen_ds_bwen_col_finish_wp`: 1-pass Cauchy-Schwarz enclose + conjugate + rare `iv_dot_f64`
   fallback + optional cache / inline screening.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk false
set_option framecalc.normIdx false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualShard.ConjAndScreen

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.DualShard
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Helpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf

/-! ## 1. Pure Half-Line, Bound & `cell64` Framing Helpers -/

private theorem eq_of_lt_succ_not_lt {u i : Nat} (hu : u < i + 1) (hn : ¬u < i) : u = i :=
  Nat.le_antisymm (Nat.lt_succ_iff.mp hu) (Nat.not_lt.mp hn)

private theorem finSum_congr_dim {m1 m2 : Nat} (hm : m1 = m2) (f1 : Fin m1 → Rat)
    (f2 : Fin m2 → Rat) (hall : ∀ k (h1 : k < m1) (h2 : k < m2), f1 ⟨k, h1⟩ = f2 ⟨k, h2⟩) :
    finSum f1 = finSum f2 := by
  subst hm; exact finSum_congr fun i => hall i.val i.isLt i.isLt

private theorem r_neg_nn {a : Rat} (h : a ≤ 0) : 0 ≤ -a :=
  Rat.neg_zero ▸ Rat.neg_le_neg h

private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr (Rat.neg_le_neg h2))

private theorem r_conj_zero (c rho : Rat) : c * 0 - (rho / 2) * ratSq 0 = 0 := by
  unfold ratSq; rw [Rat.mul_zero, Rat.mul_zero, Rat.mul_zero, r_sub_zero]

private theorem r_pos_of_two_mul_pos {a b : Rat} (ha : 0 < a) (hab : a ≤ 2 * b) : 0 < b :=
  Rat.not_le.mp fun hb => Rat.not_le.mpr ha (Rat.le_trans hab (by
    have hm := Rat.mul_le_mul_of_nonneg_left hb (by decide : (0 : Rat) ≤ 2)
    rwa [Rat.mul_zero] at hm))

private theorem r_rearr_sub {a b q psi : Rat} (h : a - b - q ≤ psi) : a ≤ b + q + psi := by
  have h1 := Rat.sub_right_le_iff_le_add.mp (Rat.sub_right_le_iff_le_add.mp h)
  rwa [Rat.add_comm psi q, Rat.add_comm (q + psi) b, ← Rat.add_assoc] at h1

private theorem halfConj_rho0_unb_neg {c bar_c a x : Rat}
    (hc : c ≤ bar_c) (hbar : bar_c ≤ 0) (ha : 0 ≤ a) (hax : a ≤ x) :
    c * x - (0 / 2) * ratSq x ≤ bar_c * a := by
  have h1 := Rat.mul_le_mul_of_nonneg_right hc (Rat.le_trans ha hax)
  have h2 := Rat.mul_le_mul_of_nonneg_left hax (r_neg_nn hbar)
  rw [Rat.neg_mul, Rat.neg_mul] at h2
  have h3 := Rat.neg_le_neg h2; rw [Rat.neg_neg, Rat.neg_neg] at h3
  rw [Rat.div_def, Rat.zero_mul, Rat.zero_mul, r_sub_zero]; exact Rat.le_trans h1 h3

private theorem halfConj_rho0_fin_pos {c bar_c b x : Rat}
    (hc : c ≤ bar_c) (hbar : 0 ≤ bar_c) (hx : 0 ≤ x) (hxb : x ≤ b) :
    c * x - (0 / 2) * ratSq x ≤ bar_c * b := by
  rw [Rat.div_def, Rat.zero_mul, Rat.zero_mul, r_sub_zero]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hc hx)
    (Rat.mul_le_mul_of_nonneg_left hxb hbar)

private theorem halfConj_rho0_zero_a {barC rhoJ a : Rat} {bOpt : Option Rat}
    (hrho0 : rhoJ = 0) (ha0 : a = 0) (hbarLe : barC ≤ 0) :
    ∀ c x : Rat, c ≤ barC → a ≤ x → hiSat bOpt x →
      c * x - (rhoJ / 2) * ratSq x ≤ f64ValRat 0#64 := fun c x hc hax _ => by
  rw [hrho0, f64ValRat_zero]
  have h1 := halfConj_rho0_unb_neg (a := 0) hc hbarLe Rat.le_refl (ha0 ▸ hax)
  rwa [Rat.mul_zero] at h1

private theorem halfConj_quad_step {c barC rho twoRhoLo sqHi r x : Rat}
    (hc : c ≤ barC) (hx : 0 ≤ x) (hrhoPos : 0 < rho)
    (h2rPos : 0 < twoRhoLo) (h2rLe : twoRhoLo ≤ 2 * rho)
    (hsqLe : barC * barC ≤ sqHi) (hdivLe : sqHi / twoRhoLo ≤ r) :
    c * x - (rho / 2) * ratSq x ≤ r := by
  have h1 := halfConj_fenchel_ineq_quad (x := x) hrhoPos hc hx
  have h2 := Rat.mul_le_mul_of_nonneg_left (rat_one_div_le_one_div h2rPos h2rLe) (ratSq_nonneg barC)
  have hmul1 : ∀ a d : Rat, a * (1 / d) = a / d := fun a d => by
    rw [Rat.div_def, Rat.one_mul, ← Rat.div_def]
  rw [hmul1, hmul1] at h2
  have h3 := rat_div_le_div_of_nonneg_right (show ratSq barC ≤ sqHi from hsqLe) h2rPos
  exact Rat.le_trans h1 (Rat.le_trans h2 (Rat.le_trans h3 hdivLe))

private theorem halfConj_endpt_round {barC rho t xxLo rxxLo qLo linHi r : Rat}
    (hrhoNN : 0 ≤ rho) (hlinLe : barC * t ≤ linHi) (hxxLe : xxLo ≤ t * t)
    (hrxxLe : rxxLo ≤ rho * xxLo)
    (hqLe : qLo ≤ f64ValRat (4602678819172646912 : BitVec 64) * rxxLo)
    (hsubLe : linHi - qLo ≤ r) :
    barC * t - (rho / 2) * ratSq t ≤ r := by
  rw [show f64ValRat (4602678819172646912 : BitVec 64) = 1 / 2 from f64ValRat_half] at hqLe
  have hm1 := Rat.le_trans hrxxLe (Rat.mul_le_mul_of_nonneg_left hxxLe hrhoNN)
  have hm2 := Rat.le_trans hqLe
    (Rat.mul_le_mul_of_nonneg_left hm1 (rat_div_nonneg (by decide) (by decide)))
  have heq : (1 / 2 : Rat) * (rho * (t * t)) = (rho / 2) * ratSq t := by
    unfold ratSq
    rw [Rat.div_def, Rat.one_mul, Rat.div_def, ← Rat.mul_assoc, Rat.mul_comm (2 : Rat)⁻¹ rho]
  exact Rat.le_trans (r_sub_le hlinLe (heq ▸ hm2)) hsubLe

private theorem r_coord_pos_rearr {v lp rj z psi : Rat}
    (h : (v - lp) * z - (rj / 2) * ratSq z ≤ psi) :
    v * z ≤ lp * z + (rj / 2) * ratSq z + psi := by
  rw [show (v - lp) * z = v * z - lp * z by
    rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]] at h
  exact r_rearr_sub h

private theorem r_coord_neg_rearr {v ln rj z psi : Rat}
    (h : (-v - ln) * (-z) - (rj / 2) * ratSq z ≤ psi) :
    v * z ≤ ln * (-z) + (rj / 2) * ratSq z + psi := by
  rw [show (-v - ln) * (-z) = v * z - ln * (-z) by
    rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul v (-z), Rat.mul_neg v z, Rat.neg_neg,
      Rat.neg_mul ln (-z), ← Rat.sub_eq_add_neg]] at h
  exact r_rearr_sub h

private theorem f64_le_zero_of_ge_false {x : BitVec 64} (hf : f64IsFinite x = true)
    (h : fcmpLeaf .ge .d x 0#64 = false) : f64ValRat x ≤ 0 :=
  Rat.not_lt.mp fun hlt => by
    have h1 := (fcmpLeaf_ge_zero_iff hf).mpr (Rat.le_of_lt hlt); rw [h] at h1; cases h1

private theorem f64_le_zero_of_gt_false {x : BitVec 64} (hf : f64IsFinite x = true)
    (h : fcmpLeaf .gt .d x 0#64 = false) : f64ValRat x ≤ 0 :=
  Rat.not_lt.mp fun hlt => by
    have h1 := (fcmpLeaf_gt_zero_iff hf).mpr hlt; rw [h] at h1; cases h1

private theorem f64_le_of_gt_false {x y : BitVec 64}
    (hx : f64IsFinite x = true) (hy : f64IsFinite y = true)
    (h : fcmpLeaf .gt .d x y = false) : f64ValRat x ≤ f64ValRat y :=
  Rat.not_lt.mp fun hlt => by
    have h1 := (fcmpLeaf_eq_rat_gt hx hy).mpr hlt; rw [h] at h1; cases h1

private theorem decodeLoBound_cases {b : BitVec 64} {opt : Option Rat}
    (h : decodeLoBound b = some opt) :
    (f64IsFinite b = true ∧ opt = some (f64ValRat b)) ∨ (b = ivNInfBits ∧ opt = none) := by
  unfold decodeLoBound at h; split at h
  · exact Or.inl ⟨‹_›, (Option.some.inj h).symm⟩
  · split at h
    · exact Or.inr ⟨beq_iff_eq.mp ‹_›, (Option.some.inj h).symm⟩
    · cases h

private theorem decodeHiBound_cases {b : BitVec 64} {opt : Option Rat}
    (h : decodeHiBound b = some opt) :
    (f64IsFinite b = true ∧ opt = some (f64ValRat b)) ∨ (b = ivPInfBits ∧ opt = none) := by
  unfold decodeHiBound at h; split at h
  · exact Or.inl ⟨‹_›, (Option.some.inj h).symm⟩
  · split at h
    · exact Or.inr ⟨beq_iff_eq.mp ‹_›, (Option.some.inj h).symm⟩
    · cases h

private theorem decodeHiBound_of_not_nan_le {a b : BitVec 64}
    (ha : f64IsFinite a = true)
    (hNotNan : ¬((9218868437227405312 : BitVec 64).toNat < (b &&& 9223372036854775807).toNat))
    (hle : fcmpLeaf .le .d a b = true) :
    (f64IsFinite b = true ∧ decodeHiBound b = some (some (f64ValRat b)) ∧
      f64ValRat a ≤ f64ValRat b) ∨
    (b = ivPInfBits ∧ decodeHiBound b = some none) := by
  by_cases hbf : f64IsFinite b = true
  · left; exact ⟨hbf, by unfold decodeHiBound; simp [hbf], (fcmpLeaf_eq_rat_le ha hbf).mp hle⟩
  · right
    have hexp : f64Exp b = 2047 :=
      Nat.le_antisymm (Nat.lt_succ_iff.mp (f64Exp_lt b))
        (Nat.not_lt.mp fun hlt => hbf ((f64IsFinite_iff_exp_lt b).mpr hlt))
    have hnotLt : ¬(2047 * 2 ^ 52 < (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat) := hNotNan
    rw [f64AbsBits_eq_exp_mant, hexp] at hnotLt
    have hm0 : f64Mant b = 0 :=
      Nat.eq_zero_of_not_pos fun hp => hnotLt (Nat.lt_add_of_pos_right hp)
    have hdec := f64_toNat_decomp b; rw [hexp, hm0, Nat.add_zero] at hdec
    cases hs : f64Sign b
    · have hb : b = ivPInfBits := by
        apply BitVec.eq_of_toNat_eq; rw [hdec, hs]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; rfl
      exact ⟨hb, by rw [hb]; decide⟩
    · exfalso
      have hb : b = ivNInfBits := by
        apply BitVec.eq_of_toNat_eq; rw [hdec, hs]; simp only [↓reduceIte]; rfl
      rw [hb] at hle
      have hfa : (unpackFloat .d a).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
      unfold fcmpLeaf at hle
      have hni : unpackFloat .d ivNInfBits = .infinity .negative := rfl
      rw [hni] at hle
      cases hu : unpackFloat .d a <;> rw [hu] at hfa hle <;> cases hfa <;> cases hle

private theorem decodeHiBound_none_of_not_fin {a b : BitVec 64}
    (ha : f64IsFinite a = true)
    (hNotNan : ¬((9218868437227405312 : BitVec 64).toNat < (b &&& 9223372036854775807).toNat))
    (hle : fcmpLeaf .le .d a b = true)
    (hNf : (b &&& 9218868437227405312#64) = 9218868437227405312#64) :
    decodeHiBound b = some none := by
  rcases decodeHiBound_of_not_nan_le ha hNotNan hle with ⟨hbF, _, _⟩ | ⟨_, hs⟩
  · exact absurd hNf ((f64IsFinite_iff_expMask b).mp hbF)
  · exact hs

private theorem decodeHiBound_neg_of_lo {lj : BitVec 64} {lOpt : Option Rat}
    (h : decodeLoBound lj = some lOpt) :
    decodeHiBound (lj ^^^ 0x8000000000000000#64) = some (lOpt.map (fun l => -l)) := by
  rcases decodeLoBound_cases h with ⟨hf, rfl⟩ | ⟨rfl, rfl⟩
  · have hnf : f64IsFinite (lj ^^^ 0x8000000000000000#64) = true := by rwa [f64IsFinite_fneg]
    unfold decodeHiBound; simp only [hnf, ↓reduceIte, f64ValRat_neg, Option.map_some]
  · decide

private theorem fcmpLeaf_ge_zero_pinf : fcmpLeaf .ge .d ivPInfBits 0#64 = true := by decide
private theorem fcmpLeaf_le_zero_ninf : fcmpLeaf .le .d ivNInfBits 0#64 = true := by decide

private theorem meta_col_lens {ps : BwenProbStruct} {pb : ProbBufs}
    (h : ValidatedMeta ps pb) :
    ps.p.toNat ≤ bwenMaxDim ∧ pb.lpWs.length = ps.p.toNat ∧ pb.lnWs.length = ps.p.toNat ∧
    pb.rhoWs.length = ps.p.toNat ∧ pb.loWs.length = ps.p.toNat ∧ pb.hiWs.length = ps.p.toNat :=
  ⟨h.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

private theorem bv64_add_const (a c1 c2 c3 : BitVec 64) (h : c1 + c2 = c3) :
    a + c1 + c2 = a + c3 := by rw [BitVec.add_assoc, h]

private theorem array64_cons_off (a c : BitVec 64) (x : BitVec 64) (xs : List (BitVec 64)) :
    array64 (a + c) (x :: xs) = (cell64 (a + c) x ⋆ array64 (a + (c + 8#64)) xs) := by
  rw [array64_cons, BitVec.add_assoc]; rfl

private theorem array64_split_cell {a : BitVec 64} {xs : List (BitVec 64)} (k : Nat)
    (hk : k < xs.length) :
    ∃ R : Mem 64 → Prop,
      array64 a xs = (cell64 (a + BitVec.ofNat 64 (8 * k)) (xs[k]'hk) ⋆ R) ∧
      ∀ v : BitVec 64,
        array64 a (xs.set k v) = (cell64 (a + BitVec.ofNat 64 (8 * k)) v ⋆ R) := by
  refine ⟨array64 a (xs.take k) ⋆
    array64 (a + BitVec.ofNat 64 (8 * k) + 8#64) (xs.drop (k + 1)), ?_, fun v => ?_⟩
  · rw [array64_split_at a xs k (Nat.le_of_lt hk), List.drop_eq_getElem_cons hk, array64_cons]
    fperm
  · have hkl : k < (xs.set k v).length := by rw [List.length_set]; exact hk
    rw [array64_split_at a (xs.set k v) k (Nat.le_of_lt hkl), List.drop_eq_getElem_cons hkl,
      List.take_set_of_le (Nat.le_refl k), List.getElem_set_self hkl,
      List.drop_set_of_lt (Nat.lt_succ_self k), array64_cons]
    fperm

private theorem bwenProbMem_split_coord (p : BitVec 64) (ps : BwenProbStruct) :
    ∃ R : Mem 64 → Prop,
      BwenProbMem p ps =
        (cell64 (p + 40#64) ps.pLamPos ⋆ cell64 (p + 48#64) ps.pLamNeg ⋆
         cell64 (p + 56#64) ps.pRho ⋆ cell64 (p + 64#64) ps.pLo ⋆
         cell64 (p + 72#64) ps.pHi ⋆ R) := by
  have h := array64_split_at p ps.toWords 5 (show 5 ≤ 13 by decide)
  change BwenProbMem p ps =
    (array64 p (ps.toWords.take 5) ⋆
     array64 (p + 40#64)
       [ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi,
        ps.pGroupPtr, ps.pGroupKind, ps.pGroupW]) at h
  rw [array64_cons_off, array64_cons_off, array64_cons_off, array64_cons_off,
    array64_cons_off] at h
  exact ⟨_, by rw [h]; fperm⟩

private theorem probMem_coord_view {probPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ProbMem probPtr ps pb ⋆ R) m) :
    ∃ R', (cell64 (probPtr + 40#64) ps.pLamPos ⋆ cell64 (probPtr + 48#64) ps.pLamNeg ⋆
      cell64 (probPtr + 56#64) ps.pRho ⋆ cell64 (probPtr + 64#64) ps.pLo ⋆
      cell64 (probPtr + 72#64) ps.pHi ⋆ array64 ps.pLamPos pb.lpWs ⋆
      array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
      array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ R') m := by
  obtain ⟨Rp, hRp⟩ := bwenProbMem_split_coord probPtr ps
  unfold ProbMem at hm; rw [hRp] at hm; exact ⟨_, fperm% hm⟩

private theorem probMem_pure_view {probPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ProbMem probPtr ps pb ⋆ R) m) :
    ∃ R', (cell64 (probPtr + 56#64) ps.pRho ⋆ cell64 (probPtr + 64#64) ps.pLo ⋆
      cell64 (probPtr + 72#64) ps.pHi ⋆ array64 ps.pRho pb.rhoWs ⋆
      array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ R') m := by
  obtain ⟨R', h'⟩ := probMem_coord_view hm; exact ⟨_, fperm% h'⟩

private theorem probMem_out_coord_view {probPtr outPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {out0 : BwenDsOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆ BwenDsOutMem outPtr out0 ⋆ R) m) :
    ∃ R', (cell64 (probPtr + 40#64) ps.pLamPos ⋆ cell64 (probPtr + 48#64) ps.pLamNeg ⋆
      cell64 (probPtr + 56#64) ps.pRho ⋆ cell64 (probPtr + 64#64) ps.pLo ⋆
      cell64 (probPtr + 72#64) ps.pHi ⋆ array64 ps.pLamPos pb.lpWs ⋆
      array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
      array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      cell64 (outPtr + 24#64) out0.rad_hi ⋆ R') m := by
  obtain ⟨Rp, hRp⟩ := bwenProbMem_split_coord probPtr ps
  obtain ⟨Ro, hRo, _⟩ := array64_split_cell (a := outPtr) (xs := out0.toWords) 3
    (show 3 < 21 by decide)
  change BwenDsOutMem outPtr out0 = (cell64 (outPtr + 24#64) out0.rad_hi ⋆ Ro) at hRo
  unfold ProbMem at hm; rw [hRp, hRo] at hm; exact ⟨_, fperm% hm⟩

private theorem dsAuxMem_eq_of_metaEq {out1 out0 : BwenDsOutStruct}
    (hme : DsOutMetaEq out1 out0) (ab : DsAuxBufs) :
    DsAuxMem out1 ab = DsAuxMem out0 ab := by
  rcases hme with ⟨_, _, _, h1, h2, h3, h4, h5, h6, _⟩
  unfold DsAuxMem; rw [h1, h2, h3, h4, h5, h6]

private theorem dsAuxMem_split_scr {out0 out2 : BwenDsOutStruct} {ab : DsAuxBufs}
    (hme : DsOutMetaEq out2 out0) (hs0 : out0.pScreenOut ≠ 0#64) :
    ∃ Raux : Mem 64 → Prop,
      ∀ a : DsAuxBufs, a.s4Ws = ab.s4Ws → a.a2Ws = ab.a2Ws →
        a.vloWs = ab.vloWs → a.vhiWs = ab.vhiWs → a.cnWs = ab.cnWs →
        DsAuxMem out2 a = (array (t := i8) out2.pScreenOut a.scrBs ⋆ Raux) := by
  rcases hme with ⟨_, _, _, h1, h2, h3, h4, h5, h6, _⟩
  refine ⟨array64 out0.pS4 ab.s4Ws ⋆ array64 out0.pA2_4 ab.a2Ws ⋆
      (if out0.pCacheVlo = 0#64 then emp
       else array64 out0.pCacheVlo ab.vloWs ⋆ array64 out0.pCacheVhi ab.vhiWs ⋆
            array64 out0.pCacheCn ab.cnWs), fun a ha1 ha2 ha3 ha4 ha5 => ?_⟩
  unfold DsAuxMem
  rw [h1, h2, h3, h4, h5, h6, ha1, ha2, ha3, ha4, ha5, ite_eq_right hs0, ← h6]; fperm

private theorem dsAuxMem_split_cache {out0 out2 : BwenDsOutStruct} {ab : DsAuxBufs}
    (hme : DsOutMetaEq out2 out0) (hc0 : out0.pCacheVlo ≠ 0#64) :
    ∃ Raux : Mem 64 → Prop,
      ∀ a : DsAuxBufs, a.s4Ws = ab.s4Ws → a.a2Ws = ab.a2Ws → a.scrBs = ab.scrBs →
        DsAuxMem out0 a =
          (array64 out2.pCacheVlo a.vloWs ⋆ array64 out2.pCacheVhi a.vhiWs ⋆
           array64 out2.pCacheCn a.cnWs ⋆ Raux) := by
  rcases hme with ⟨_, _, _, _, _, h3, h4, h5, _, _⟩
  refine ⟨array64 out0.pS4 ab.s4Ws ⋆ array64 out0.pA2_4 ab.a2Ws ⋆
      (if out0.pScreenOut = 0#64 then emp else array (t := i8) out0.pScreenOut ab.scrBs),
      fun a ha1 ha2 ha3 => ?_⟩
  unfold DsAuxMem; rw [ha1, ha2, ha3, ite_eq_right hc0, ← h3, ← h4, ← h5]; fperm

private theorem f64ValRat_zero' : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero

private theorem bwenDsOutMem_split_tmp_ex (p : BitVec 64) (s : BwenDsOutStruct) :
    ∃ Rrest : Mem 64 → Prop, ∀ lo' hi',
      BwenDsOutMem p { s with tmp_lo := lo', tmp_hi := hi' } =
        (cell64 (p + 32#64) lo' ⋆ cell64 (p + 40#64) hi' ⋆ Rrest) :=
  ⟨array64 p [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆ array64 (p + 48#64) (s.toWords.drop 6),
    fun lo' hi' => bwenDsOutMem_split_tmp p { s with tmp_lo := lo', tmp_hi := hi' }⟩

private theorem outMem_split_tmp_err (p : BitVec 64) (s : BwenDsOutStruct) :
    ∃ R : Mem 64 → Prop, ∀ e',
      BwenDsOutMem p { s with errCode := e' } =
        (cell64 (p + 32#64) s.tmp_lo ⋆ cell64 (p + 40#64) s.tmp_hi ⋆
         cell64 (p + 160#64) e' ⋆ R) := by
  obtain ⟨Rt, _, ht2⟩ := array64_split_cell (a := p + 48#64) (xs := s.toWords.drop 6) 14
    (show 14 < 15 by decide)
  rw [bv64_add_const p 48#64 (BitVec.ofNat 64 (8 * 14)) 160#64 rfl] at ht2
  refine ⟨array64 p [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆ Rt, fun e' => ?_⟩
  have h2 := ht2 e'
  change array64 (p + 48#64) ({ s with errCode := e' }.toWords.drop 6) = _ at h2
  have h1 := bwenDsOutMem_split_tmp p { s with errCode := e' }
  change BwenDsOutMem p { s with errCode := e' } =
    (cell64 (p + 32#64) s.tmp_lo ⋆ cell64 (p + 40#64) s.tmp_hi ⋆
     (array64 p [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
      array64 (p + 48#64) ({ s with errCode := e' }.toWords.drop 6))) at h1
  rw [h1, h2]; fperm

private theorem outMem_split_cache (p : BitVec 64) (s : BwenDsOutStruct) :
    ∃ R : Mem 64 → Prop,
      BwenDsOutMem p s =
        (cell64 (p + 32#64) s.tmp_lo ⋆ cell64 (p + 40#64) s.tmp_hi ⋆
         cell64 (p + 104#64) s.pCacheVlo ⋆ cell64 (p + 112#64) s.pCacheVhi ⋆
         cell64 (p + 120#64) s.pCacheCn ⋆ R) := by
  have h := bwenDsOutMem_split_tmp p s
  change BwenDsOutMem p s =
    (cell64 (p + 32#64) s.tmp_lo ⋆ cell64 (p + 40#64) s.tmp_hi ⋆
     (array64 p _ ⋆ array64 (p + 48#64) (s.toWords.drop 6))) at h
  rw [array64_split_at (p + 48#64) (s.toWords.drop 6) 7 (show 7 ≤ 15 by decide),
    bv64_add_const p 48#64 (BitVec.ofNat 64 (8 * 7)) 104#64 rfl] at h
  change BwenDsOutMem p s =
    (cell64 (p + 32#64) s.tmp_lo ⋆ cell64 (p + 40#64) s.tmp_hi ⋆
     (array64 p _ ⋆ (array64 (p + 48#64) _ ⋆ array64 (p + 104#64)
       [s.pCacheVlo, s.pCacheVhi, s.pCacheCn, s.pScreenOut, s.screenBase,
        s.certified, s.screenedCount, s.errCode]))) at h
  rw [array64_cons_off, array64_cons_off, array64_cons_off] at h
  exact ⟨_, by rw [h]; fperm⟩

private theorem outMem_split_scr (p : BitVec 64) (s : BwenDsOutStruct) :
    ∃ R : Mem 64 → Prop, ∀ sc,
      BwenDsOutMem p { s with screenedCount := sc } =
        (cell64 (p + 128#64) s.pScreenOut ⋆ cell64 (p + 136#64) s.screenBase ⋆
         cell64 (p + 152#64) sc ⋆ R) := by
  refine ⟨array64 p (s.toWords.take 16) ⋆ cell64 (p + 144#64) s.certified ⋆
      array64 (p + 160#64) [s.errCode], fun sc => ?_⟩
  have h := array64_split_at p ({ s with screenedCount := sc }).toWords 16
    (by rw [bwenDsOutStruct_toWords_length]; decide)
  change BwenDsOutMem p { s with screenedCount := sc } =
    (array64 p (s.toWords.take 16) ⋆
     array64 (p + 128#64) [s.pScreenOut, s.screenBase, s.certified, sc, s.errCode]) at h
  rw [array64_cons_off, array64_cons_off, array64_cons_off, array64_cons_off] at h
  rw [h]; fperm

private theorem focus_out_cell {A B D E : Mem 64 → Prop} {p : BitVec 64} {s : BwenDsOutStruct}
    {m : Mem 64} (k : Nat) (hk : k < s.toWords.length)
    (h : (A ⋆ B ⋆ BwenDsOutMem p s ⋆ D ⋆ E) m) :
    ∃ R', (cell64 (p + BitVec.ofNat 64 (8 * k)) (s.toWords[k]'hk) ⋆ R') m := by
  obtain ⟨Ro, hRo, _⟩ := array64_split_cell (a := p) (xs := s.toWords) k hk
  change BwenDsOutMem p s = _ at hRo; rw [hRo] at h; exact ⟨_, fperm% h⟩

private theorem focus_out_tmp {A B D E : Mem 64 → Prop} {p : BitVec 64} {s : BwenDsOutStruct}
    {m : Mem 64} (h : (A ⋆ B ⋆ BwenDsOutMem p s ⋆ D ⋆ E) m) :
    ∃ R', (cell64 (p + 32#64) s.tmp_lo ⋆ cell64 (p + 40#64) s.tmp_hi ⋆ R') m := by
  rw [bwenDsOutMem_split_tmp p s] at h; exact ⟨_, fperm% h⟩

private theorem focus_out_scr_call {A B D E : Mem 64 → Prop} {p : BitVec 64} {s : BwenDsOutStruct}
    {m : Mem 64} (h : (A ⋆ B ⋆ BwenDsOutMem p s ⋆ D ⋆ E) m) :
    ∃ R', (cell64 (p + 32#64) s.tmp_lo ⋆ cell64 (p + 40#64) s.tmp_hi ⋆
      cell64 (p + 128#64) s.pScreenOut ⋆ R') m := by
  obtain ⟨Rt, ht, _⟩ := array64_split_cell (a := p + 48#64) (xs := s.toWords.drop 6) 10
    (show 10 < 15 by decide)
  rw [bv64_add_const p 48#64 (BitVec.ofNat 64 (8 * 10)) 128#64 rfl] at ht
  rw [bwenDsOutMem_split_tmp p s] at h
  change (A ⋆ B ⋆ (cell64 (p + 32#64) s.tmp_lo ⋆ cell64 (p + 40#64) s.tmp_hi ⋆
    (array64 p _ ⋆ array64 (p + 48#64) (s.toWords.drop 6))) ⋆ D ⋆ E) m at h
  rw [ht] at h; exact ⟨_, fperm% h⟩

private theorem focus_prob_nx {B C D E : Mem 64 → Prop} {p : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {m : Mem 64}
    (hm : (ProbMem p ps pb ⋆ B ⋆ C ⋆ D ⋆ E) m) :
    ∃ R', (cell64 p ps.n ⋆ cell64 (p + 24#64) ps.pX ⋆ R') m := by
  unfold ProbMem BwenProbMem BwenProbStruct.toWords at hm
  rw [array64_cons, array64_cons_off, array64_cons_off, array64_cons_off] at hm
  exact ⟨_, fperm% hm⟩

private theorem dot_xCol_eq_xtVec {ps : BwenProbStruct} {pb : ProbBufs}
    {thetaWs : List (BitVec 64)} {P : UnifiedProb} {j : Nat}
    (hVal : ValidatedProb ps pb P) (hj : j < P.p) :
    dot (fun i : Fin ps.n.toNat => f64ValRat (pb.xWs.getD (j * ps.n.toNat + i.val) 0#64))
      (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)) =
    P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) ⟨j, hj⟩ := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold dot UnifiedProb.xtVec UnifiedProb.col
  exact finSum_congr_dim hPn _ _ fun k _ hk2 => by dsimp only; rw [hPn, (hX ⟨k, hk2⟩ ⟨j, hj⟩).2]

private theorem dot_xSlice_eq_xtVec {ps : BwenProbStruct} {pb : ProbBufs}
    {thetaWs : List (BitVec 64)} {P : UnifiedProb} {j : Nat}
    (hVal : ValidatedProb ps pb P) (hj : j < P.p) :
    dot (fun i : Fin ps.n.toNat =>
        f64ValRat (((pb.xWs.drop (j * ps.n.toNat)).take ps.n.toNat).getD i.val 0#64))
      (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)) =
    P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) ⟨j, hj⟩ := by
  rw [← dot_xCol_eq_xtVec hVal hj]; unfold dot
  refine finSum_congr fun i => ?_
  have h1 : ((pb.xWs.drop (j * ps.n.toNat)).take ps.n.toNat).getD i.val 0#64 =
      pb.xWs.getD (j * ps.n.toNat + i.val) 0#64 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, i.isLt, ↓reduceIte,
      List.getElem?_drop]
  dsimp only; rw [h1]

/-! ## 2. `bwen_ds_half_conj_hi_wp` & `bwen_ds_coord_conj_hi_wp` -/

public theorem bwen_ds_half_conj_hi_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec) :
    ∀ xs m Q X, bwenHalfConjHiSpec xs m Q X →
      Func.wp Γ bwen_ds_half_conj_hi_body xs m Q X := by
  rintro ⟨barC, rhoJ, a, b, ⟨⟩⟩ mem Q X hQ
  dsimp only [Func.wp, bwen_ds_half_conj_hi_body]
  have hPinf : Q (ivPInfBits, ()) mem :=
    hQ ivPInfBits fun hf => by rw [f64IsFinite_pinf] at hf; cases hf
  sym =>
    fstep
    ftactic =>
      have hJpinf : J () mem := by apply hJ () mem; sym => fsteps; tactic => exact hPinf
      clear hJ
      sym =>
        fsteps_nogrp
        · -- `b == 0.0`
          tactic =>
            have hbarF := (f64IsFinite_iff_expMask barC).mpr (by assumption)
            have hrhoF := (f64IsFinite_iff_expMask rhoJ).mpr (by assumption)
            have hrhoNN := (fcmpLeaf_ge_zero_iff hrhoF).mp (by assumption)
            have haF := (f64IsFinite_iff_expMask a).mpr (by assumption)
            have haNN := (fcmpLeaf_ge_zero_iff haF).mp (by assumption)
            rcases decodeHiBound_of_not_nan_le haF (by assumption) (by assumption) with
              ⟨hbF, hbSome, _⟩ | ⟨hbPinf, _⟩
            · have hb0 := (fcmpLeaf_eq_zero_iff hbF).mp (by assumption)
              exact hQ 0#64 fun _ => ⟨hbarF, hrhoF, hrhoNN, haF, haNN, some (f64ValRat b), hbSome,
                fun c x _ hax hxb => by
                  dsimp only [hiSat] at hxb
                  have hx0 : x = 0 := Rat.le_antisymm (hb0 ▸ hxb) (Rat.le_trans haNN hax)
                  subst hx0; rw [f64ValRat_zero, r_conj_zero]; exact Rat.le_refl⟩
            · have hbeq : fcmpLeaf .eq .d b 0 = true := by assumption
              rw [hbPinf] at hbeq; exact absurd hbeq (by decide)
        · -- `rho_j == 0.0`, finite `b`, `bar_c >= 0.0`
          fcall hMulHi; rename_i r hr; fsteps
          tactic =>
            exact hQ r fun hrf => by
              obtain ⟨hbarF, hbF, hle⟩ := hr hrf
              have hrhoF := (f64IsFinite_iff_expMask rhoJ).mpr (by assumption)
              have haF := (f64IsFinite_iff_expMask a).mpr (by assumption)
              have hrho0 := (fcmpLeaf_eq_zero_iff hrhoF).mp (by assumption)
              have haNN := (fcmpLeaf_ge_zero_iff haF).mp (by assumption)
              have hbarNN := (fcmpLeaf_ge_zero_iff hbarF).mp (by assumption)
              refine ⟨hbarF, hrhoF, by rw [hrho0]; decide, haF, haNN, some (f64ValRat b),
                by unfold decodeHiBound; simp [hbF], fun c x hc hax hxb => ?_⟩
              rw [hrho0]
              exact Rat.le_trans (halfConj_rho0_fin_pos hc hbarNN (Rat.le_trans haNN hax) hxb) hle
        · -- `rho_j == 0.0`, finite `b`, `bar_c < 0.0`, `(a == 0) ? 0 : mul_hi(bar_c, a)`
          fsteps
          · tactic =>
              have hbarF := (f64IsFinite_iff_expMask barC).mpr (by assumption)
              have hrhoF := (f64IsFinite_iff_expMask rhoJ).mpr (by assumption)
              have haF := (f64IsFinite_iff_expMask a).mpr (by assumption)
              have hbF := (f64IsFinite_iff_expMask b).mpr (by assumption)
              have hrho0 := (fcmpLeaf_eq_zero_iff hrhoF).mp (by assumption)
              have ha0 := (fcmpLeaf_eq_zero_iff haF).mp (by assumption)
              exact hQ 0#64 fun _ => ⟨hbarF, hrhoF, hrho0 ▸ Rat.le_refl, haF, ha0 ▸ Rat.le_refl,
                some (f64ValRat b), by unfold decodeHiBound; simp [hbF],
                halfConj_rho0_zero_a hrho0 ha0 (f64_le_zero_of_ge_false hbarF (by assumption))⟩
          · fcall hMulHi; rename_i r hr; fsteps
            tactic =>
              exact hQ r fun hrf => by
                obtain ⟨hbarF, haF, hle⟩ := hr hrf
                have hrhoF := (f64IsFinite_iff_expMask rhoJ).mpr (by assumption)
                have hbF := (f64IsFinite_iff_expMask b).mpr (by assumption)
                have hrho0 := (fcmpLeaf_eq_zero_iff hrhoF).mp (by assumption)
                have haNN := (fcmpLeaf_ge_zero_iff haF).mp (by assumption)
                have hbarLe := f64_le_zero_of_ge_false hbarF (by assumption)
                refine ⟨hbarF, hrhoF, hrho0 ▸ Rat.le_refl, haF, haNN, some (f64ValRat b),
                  by unfold decodeHiBound; simp [hbF], fun c x hc hax _ => ?_⟩
                rw [hrho0]; exact Rat.le_trans (halfConj_rho0_unb_neg hc hbarLe haNN hax) hle
        · tactic => exact hPinf
        · -- `rho_j == 0.0`, `!iv_is_finite(b)`, `bar_c <= 0`, `(a == 0) ? 0 : mul_hi(bar_c, a)`
          fsteps
          · tactic =>
              have hbarF := (f64IsFinite_iff_expMask barC).mpr (by assumption)
              have hrhoF := (f64IsFinite_iff_expMask rhoJ).mpr (by assumption)
              have haF := (f64IsFinite_iff_expMask a).mpr (by assumption)
              have hrho0 := (fcmpLeaf_eq_zero_iff hrhoF).mp (by assumption)
              have ha0 := (fcmpLeaf_eq_zero_iff haF).mp (by assumption)
              have hbDec := decodeHiBound_none_of_not_fin haF (by assumption) (by assumption)
                (by assumption)
              exact hQ 0#64 fun _ => ⟨hbarF, hrhoF, by rw [hrho0]; decide, haF, by rw [ha0]; decide,
                none, hbDec,
                halfConj_rho0_zero_a hrho0 ha0 (f64_le_zero_of_gt_false hbarF (by assumption))⟩
          · fcall hMulHi; rename_i r hr; fsteps
            tactic =>
              exact hQ r fun hrf => by
                obtain ⟨hbarF, haF, hle⟩ := hr hrf
                have hrhoF := (f64IsFinite_iff_expMask rhoJ).mpr (by assumption)
                have hrho0 := (fcmpLeaf_eq_zero_iff hrhoF).mp (by assumption)
                have haNN := (fcmpLeaf_ge_zero_iff haF).mp (by assumption)
                have hbDec := decodeHiBound_none_of_not_fin haF (by assumption) (by assumption)
                  (by assumption)
                have hbarLe := f64_le_zero_of_gt_false hbarF (by assumption)
                refine ⟨hbarF, hrhoF, by rw [hrho0]; decide, haF, haNN, none, hbDec,
                  fun c x hc hax _ => ?_⟩
                rw [hrho0]; exact Rat.le_trans (halfConj_rho0_unb_neg hc hbarLe haNN hax) hle
        · -- `rho_j > 0.0`
          fcall hMulLo; rename_i raLo hraLo
          fstep
          ftactic =>
            have hbarF := (f64IsFinite_iff_expMask barC).mpr (by assumption)
            have hrhoF := (f64IsFinite_iff_expMask rhoJ).mpr (by assumption)
            have hrhoNN := (fcmpLeaf_ge_zero_iff hrhoF).mp (by assumption)
            have haF := (f64IsFinite_iff_expMask a).mpr (by assumption)
            have haNN := (fcmpLeaf_ge_zero_iff haF).mp (by assumption)
            have ⟨bOpt, hbDec⟩ : ∃ bOpt, decodeHiBound b = some bOpt := by
              rcases decodeHiBound_of_not_nan_le haF (by assumption) (by assumption) with
                ⟨_, h, _⟩ | ⟨_, h⟩ <;> exact ⟨_, h⟩
            have hAfterLeft : J () mem := by
              apply hJ () mem
              sym =>
                fstep
                ftactic =>
                  have hJquad : J () mem := by
                    apply hJ () mem
                    sym =>
                      fcall hMulLo; rename_i twoRhoLo h2r
                      fstep
                      ftactic =>
                        have hJ2 : J () mem := by
                          apply hJ () mem; sym => fsteps; tactic => exact hPinf
                        clear hJ
                        sym =>
                          fsteps_nogrp
                          fcall hMulHi; rename_i sqHi hsqHi
                          fcall hDivHi; rename_i r hr; fsteps
                          tactic =>
                            have h2rF0 := (f64IsFinite_iff_expMask twoRhoLo).mpr (by assumption)
                            have h2rPos := (fcmpLeaf_gt_zero_iff h2rF0).mp (by assumption)
                            exact hQ r fun hrf => by
                              obtain ⟨hsqF, h2rF, _, hdivLe⟩ := hr hrf
                              obtain ⟨_, _, hsqLe⟩ := hsqHi hsqF
                              obtain ⟨_, _, h2rLe⟩ := h2r h2rF
                              rw [show f64ValRat (4611686018427387904 : BitVec 64) = 2 from
                                f64ValRat_two] at h2rLe
                              have hrhoPos := r_pos_of_two_mul_pos h2rPos h2rLe
                              exact ⟨hbarF, hrhoF, Rat.le_of_lt hrhoPos, haF, haNN, bOpt, hbDec,
                                fun c x hc hax _ =>
                                  halfConj_quad_step hc (Rat.le_trans haNN hax) hrhoPos h2rPos
                                    h2rLe hsqLe hdivLe⟩
                  clear hJ
                  sym =>
                    fsteps_nogrp; fcall hMulHi; rename_i rbHi hrbHi; fsteps_nogrp
                    fcall hMulLo; rename_i bbLo hbbLo; fcall hMulLo; rename_i rbbLo hrbbLo
                    fcall hMulLo; rename_i qLo hqLo; fcall hMulHi; rename_i linHi hlinHi
                    fcall hSubHi; rename_i r hr; fsteps
                    tactic =>
                      have hrbF := (f64IsFinite_iff_expMask rbHi).mpr (by assumption)
                      have hrbLeBar := (fcmpLeaf_eq_rat_ge hbarF hrbF).mp (by assumption)
                      have hrbGe := (hrbHi hrbF).2.2
                      exact hQ r fun hrf => by
                        obtain ⟨hlinF, hqF, hsubLe⟩ := hr hrf
                        obtain ⟨_, hbF, hlinLe⟩ := hlinHi hlinF
                        obtain ⟨_, hrbbF, hqLe⟩ := hqLo hqF
                        obtain ⟨_, hbbF, hrbbLe⟩ := hrbbLo hrbbF
                        obtain ⟨_, _, hbbLe⟩ := hbbLo hbbF
                        refine ⟨hbarF, hrhoF, hrhoNN, haF, haNN, some (f64ValRat b),
                          by unfold decodeHiBound; simp [hbF], fun c x hc hax hxb => ?_⟩
                        exact Rat.le_trans
                          (halfConj_fenchel_ineq_hi hrhoNN hc (Rat.le_trans haNN hax) hxb
                            (Rat.le_trans hrbGe hrbLeBar))
                          (halfConj_endpt_round hrhoNN hlinLe hbbLe hrbbLe hqLe hsubLe)
            clear hJ
            sym =>
              fsteps_nogrp
              · tactic =>
                  have ha0 := (fcmpLeaf_eq_zero_iff haF).mp (by assumption)
                  have hraF := (f64IsFinite_iff_expMask raLo).mpr (by assumption)
                  have hbarLeRa := (fcmpLeaf_eq_rat_le hbarF hraF).mp (by assumption)
                  have hraLe := (hraLo hraF).2.2
                  exact hQ 0#64 fun _ =>
                    ⟨hbarF, hrhoF, hrhoNN, haF, by rw [ha0]; decide, bOpt, hbDec,
                    fun c x hc hax _ => by
                      have h1 := halfConj_fenchel_ineq_lo (a := 0) hrhoNN hc Rat.le_refl
                        (ha0 ▸ hax) (ha0 ▸ Rat.le_trans hbarLeRa hraLe)
                      rw [f64ValRat_zero]; rwa [r_conj_zero] at h1⟩
              · fcall hMulLo; rename_i aaLo haaLo; fcall hMulLo; rename_i raaLo hraaLo
                fcall hMulLo; rename_i qLo hqLo; fcall hMulHi; rename_i linHi hlinHi
                fcall hSubHi; rename_i r hr; fsteps
                tactic =>
                  have hraF := (f64IsFinite_iff_expMask raLo).mpr (by assumption)
                  have hbarLeRa := (fcmpLeaf_eq_rat_le hbarF hraF).mp (by assumption)
                  have hraLe := (hraLo hraF).2.2
                  exact hQ r fun hrf => by
                    obtain ⟨hlinF, hqF, hsubLe⟩ := hr hrf
                    obtain ⟨_, _, hlinLe⟩ := hlinHi hlinF
                    obtain ⟨_, hraaF, hqLe⟩ := hqLo hqF
                    obtain ⟨_, haaF, hraaLe⟩ := hraaLo hraaF
                    obtain ⟨_, _, haaLe⟩ := haaLo haaF
                    refine ⟨hbarF, hrhoF, hrhoNN, haF, haNN, bOpt, hbDec, fun c x hc hax _ => ?_⟩
                    exact Rat.le_trans
                      (halfConj_fenchel_ineq_lo hrhoNN hc haNN hax (Rat.le_trans hbarLeRa hraLe))
                      (halfConj_endpt_round hrhoNN hlinLe haaLe hraaLe hqLe hsubLe)

private theorem coord_conj_combine {ps : BwenProbStruct} {pb : ProbBufs} {j : BitVec 64}
    {vLo vHi : BitVec 64} {loO hiO : Option Rat}
    (hloDec : decodeLoBound (pb.loWs.getD j.toNat 0#64) = some loO)
    (hhiDec : decodeHiBound (pb.hiWs.getD j.toNat 0#64) = some hiO)
    {psiP psiN r : BitVec 64}
    (hP : fcmpLeaf .ge .d (pb.hiWs.getD j.toNat 0#64) 0#64 = true →
      f64IsFinite psiP = true ∧
      ∀ v z : Rat, v ≤ f64ValRat vHi → 0 ≤ z → loSat loO z → hiSat hiO z →
        v * z ≤ f64ValRat (pb.lpWs.getD j.toNat 0#64) * z +
          (f64ValRat (pb.rhoWs.getD j.toNat 0#64) / 2) * ratSq z + f64ValRat psiP)
    (hN : fcmpLeaf .le .d (pb.loWs.getD j.toNat 0#64) 0#64 = true →
      f64IsFinite psiN = true ∧
      ∀ v z : Rat, f64ValRat vLo ≤ v → z ≤ 0 → loSat loO z → hiSat hiO z →
        v * z ≤ f64ValRat (pb.lnWs.getD j.toNat 0#64) * (-z) +
          (f64ValRat (pb.rhoWs.getD j.toNat 0#64) / 2) * ratSq z + f64ValRat psiN)
    (hvLoF : f64IsFinite vLo = true) (hvHiF : f64IsFinite vHi = true)
    (hleP : fcmpLeaf .ge .d (pb.hiWs.getD j.toNat 0#64) 0#64 = true →
      f64ValRat psiP ≤ f64ValRat r)
    (hleN : fcmpLeaf .le .d (pb.loWs.getD j.toNat 0#64) 0#64 = true →
      f64ValRat psiN ≤ f64ValRat r) :
    f64IsFinite vLo = true ∧ f64IsFinite vHi = true ∧
    ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ (hj : j.toNat < P.p) (v z : Rat),
      f64ValRat vLo ≤ v → v ≤ f64ValRat vHi →
      loSat (P.lo ⟨j.toNat, hj⟩) z → hiSat (P.hi ⟨j.toNat, hj⟩) z →
      v * z ≤ P.penCoord ⟨j.toNat, hj⟩ z + f64ValRat r := by
  refine ⟨hvLoF, hvHiF, fun P hVal hj v z hv1 hv2 hloS hhiS => ?_⟩
  have hCj := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hj⟩
  have hloEq : loO = P.lo ⟨j.toNat, hj⟩ := Option.some.inj (hloDec.symm.trans hCj.2.2.2.2.2.2.1)
  have hhiEq : hiO = P.hi ⟨j.toNat, hj⟩ := Option.some.inj (hhiDec.symm.trans hCj.2.2.2.2.2.2.2)
  subst hloEq hhiEq
  unfold UnifiedProb.penCoord ratPosPart ratNegPart
  rw [← hCj.2.1, ← hCj.2.2.2.1, ← hCj.2.2.2.2.2.1]
  by_cases hz : 0 ≤ z
  · have hge0 : fcmpLeaf .ge .d (pb.hiWs.getD j.toNat 0#64) 0#64 = true := by
      rcases decodeHiBound_cases hhiDec with ⟨hhF, hhiS'⟩ | ⟨hpi, _⟩
      · rw [hhiS'] at hhiS; exact (fcmpLeaf_ge_zero_iff hhF).mpr (Rat.le_trans hz hhiS)
      · rw [hpi]; exact fcmpLeaf_ge_zero_pinf
    have h1 := (hP hge0).2 v z hv2 hz hloS hhiS; have h2 := hleP hge0
    by_cases hz0 : z ≤ 0
    · have hzE : z = 0 := Rat.le_antisymm hz0 hz
      subst hzE; simp only [hz, ↓reduceIte] at h1 ⊢
      rw [Rat.neg_zero, Rat.mul_zero (f64ValRat (pb.lnWs.getD j.toNat 0#64)), Rat.add_zero]
      exact Rat.le_trans h1 (Rat.add_le_add_left.mpr h2)
    · simp only [hz, hz0, ↓reduceIte]
      rw [Rat.mul_zero (f64ValRat (pb.lnWs.getD j.toNat 0#64)), Rat.add_zero]
      exact Rat.le_trans h1 (Rat.add_le_add_left.mpr h2)
  · have hzle : z ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hz)
    have hle0 : fcmpLeaf .le .d (pb.loWs.getD j.toNat 0#64) 0#64 = true := by
      rcases decodeLoBound_cases hloDec with ⟨hlF, hloS'⟩ | ⟨hni, _⟩
      · rw [hloS'] at hloS; exact (fcmpLeaf_le_zero_iff hlF).mpr (Rat.le_trans hloS hzle)
      · rw [hni]; exact fcmpLeaf_le_zero_ninf
    have h1 := (hN hle0).2 v z hv1 hzle hloS hhiS; have h2 := hleN hle0
    simp only [hz, hzle, ↓reduceIte]
    rw [Rat.mul_zero (f64ValRat (pb.lpWs.getD j.toNat 0#64)), Rat.zero_add]
    exact Rat.le_trans h1 (Rat.add_le_add_left.mpr h2)

public theorem bwen_ds_coord_conj_hi_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hHalf : Γ.Has "bwen_ds_half_conj_hi" bwenHalfConjHiSpec) :
    ∀ xs m Q X, bwenDsCoordConjHiSpec xs m Q X →
      Func.wp Γ bwen_ds_coord_conj_hi_body xs m Q X := by
  rintro ⟨probPtr, j, vLo, vHi, ⟨⟩⟩ mem Q X ⟨ps, pb, R, hm, hMeta, hjLt, hCol, hQ⟩
  dsimp only [Func.wp, bwen_ds_coord_conj_hi_body]
  obtain ⟨_, hlpL, hlnL, hrhoL, hloL, hhiL⟩ := meta_col_lens hMeta
  obtain ⟨loO, hiO, hloDec, hhiDec, _⟩ := hCol.2.2.2.2.2.2
  have hPinf : Q (ivPInfBits, ()) mem :=
    hQ ivPInfBits fun hf => by rw [f64IsFinite_pinf] at hf; cases hf
  obtain ⟨R', hmU⟩ := probMem_coord_view hm
  clear hm hMeta hCol R
  have hjLp : j.toNat < pb.lpWs.length := hlpL ▸ hjLt
  have hjLn : j.toNat < pb.lnWs.length := hlnL ▸ hjLt
  have hjRh : j.toNat < pb.rhoWs.length := hrhoL ▸ hjLt
  have hjLo : j.toNat < pb.loWs.length := hloL ▸ hjLt
  have hjHi : j.toNat < pb.hiWs.length := hhiL ▸ hjLt
  let lp := pb.lpWs.getD j.toNat 0#64; let ln := pb.lnWs.getD j.toNat 0#64
  let rj := pb.rhoWs.getD j.toNat 0#64; let lj := pb.loWs.getD j.toNat 0#64
  let hjW := pb.hiWs.getD j.toNat 0#64
  have glp : pb.lpWs[j.toNat]'hjLp = lp := getElem_eq_getD _ 0#64 hjLp rfl
  have gln : pb.lnWs[j.toNat]'hjLn = ln := getElem_eq_getD _ 0#64 hjLn rfl
  have grh : pb.rhoWs[j.toNat]'hjRh = rj := getElem_eq_getD _ 0#64 hjRh rfl
  have glo : pb.loWs[j.toNat]'hjLo = lj := getElem_eq_getD _ 0#64 hjLo rfl
  have ghi : pb.hiWs[j.toNat]'hjHi = hjW := getElem_eq_getD _ 0#64 hjHi rfl
  change decodeLoBound lj = some loO at hloDec; change decodeHiBound hjW = some hiO at hhiDec
  sym =>
    fstep
    ftactic =>
      have hJpinf : J () mem := by apply hJ () mem; sym => fsteps; tactic => exact hPinf
      clear hJ
      sym =>
        fsteps_nogrp; fstep
        ftactic =>
          have hvLoF := (f64IsFinite_iff_expMask vLo).mpr (by assumption)
          have hvHiF := (f64IsFinite_iff_expMask vHi).mpr (by assumption)
          have hJpos : ∀ (psiP : BitVec 64),
              (fcmpLeaf .ge .d hjW 0#64 = true →
                f64IsFinite psiP = true ∧
                ∀ v z : Rat, v ≤ f64ValRat vHi → 0 ≤ z → loSat loO z → hiSat hiO z →
                  v * z ≤ f64ValRat lp * z + (f64ValRat rj / 2) * ratSq z + f64ValRat psiP) →
              J (psiP, ()) mem := by
            intro psiP hP; apply hJ (psiP, ()) mem
            sym =>
              fstep
              ftactic =>
                have hJneg : ∀ (psiN : BitVec 64),
                    (fcmpLeaf .le .d lj 0#64 = true →
                      f64IsFinite psiN = true ∧
                      ∀ v z : Rat, f64ValRat vLo ≤ v → z ≤ 0 → loSat loO z → hiSat hiO z →
                        v * z ≤ f64ValRat ln * (-z) + (f64ValRat rj / 2) * ratSq z +
                          f64ValRat psiN) →
                    J (psiN, ()) mem := by
                  intro psiN hN; apply hJ (psiN, ()) mem
                  sym =>
                    fsteps
                    · tactic =>
                        exact hQ ivQNaNBits fun hf => by rw [f64IsFinite_qnan] at hf; cases hf
                    · tactic =>
                        exact hQ ivQNaNBits fun hf => by rw [f64IsFinite_qnan] at hf; cases hf
                    · tactic =>
                        have hpge : fcmpLeaf .ge .d hjW 0#64 = true := by rw [← ghi]; assumption
                        have hnle : fcmpLeaf .le .d lj 0#64 = true := by rw [← glo]; assumption
                        have hgt := (fcmpLeaf_eq_rat_gt (hP hpge).1 (hN hnle).1).mp (by assumption)
                        exact hQ psiP fun _ => coord_conj_combine hloDec hhiDec hP hN hvLoF hvHiF
                          (fun _ => Rat.le_refl) (fun _ => Rat.le_of_lt hgt)
                    · tactic =>
                        have hpge : fcmpLeaf .ge .d hjW 0#64 = true := by rw [← ghi]; assumption
                        have hnle : fcmpLeaf .le .d lj 0#64 = true := by rw [← glo]; assumption
                        have hle := f64_le_of_gt_false (hP hpge).1 (hN hnle).1 (by assumption)
                        exact hQ psiN fun _ => coord_conj_combine hloDec hhiDec hP hN hvLoF hvHiF
                          (fun _ => hle) (fun _ => Rat.le_refl)
                    · tactic =>
                        have hnF : fcmpLeaf .le .d lj 0#64 = false := by rw [← glo]; assumption
                        exact hQ psiP fun _ => coord_conj_combine hloDec hhiDec hP hN hvLoF hvHiF
                          (fun _ => Rat.le_refl) (fun ht => by rw [hnF] at ht; cases ht)
                    · tactic =>
                        have hpF : fcmpLeaf .ge .d hjW 0#64 = false := by rw [← ghi]; assumption
                        exact hQ psiN fun _ => coord_conj_combine hloDec hhiDec hP hN hvLoF hvHiF
                          (fun ht => by rw [hpF] at ht; cases ht) (fun _ => Rat.le_refl)
                clear hJ
                sym =>
                  fsteps_nogrp
                  · fstep
                    ftactic =>
                      have hJan : ∀ aNeg : BitVec 64,
                          (f64IsFinite aNeg = true ∧ 0 ≤ f64ValRat aNeg ∧
                           ∀ z : Rat, z ≤ 0 → hiSat hiO z → f64ValRat aNeg ≤ -z) →
                          J (aNeg, ()) mem := by
                        intro aNeg ⟨haNF, haNN, haNle⟩; apply hJ (aNeg, ()) mem
                        sym =>
                          fsteps_nogrp; fcall hSubHi; rename_i barCn hBarCn
                          fsteps_nogrp; fcall hHalf; rename_i psiN hPsiN; fsteps_nogrp
                          · tactic =>
                              intro _
                              have hpsiNF := (f64IsFinite_iff_expMask psiN).mpr (by assumption)
                              refine ⟨hpsiNF, fun v z hv1 hzle hloS hhiS => ?_⟩
                              obtain ⟨hbcF, _, _, _, _, bOpt, hbDec, hFenc⟩ := hPsiN hpsiNF
                              obtain ⟨_, _, hbcLe⟩ := hBarCn hbcF
                              rw [f64ValRat_neg] at hbcLe
                              have hnegLo := decodeHiBound_neg_of_lo hloDec
                              rw [← glo] at hnegLo; rw [hnegLo, Option.some.injEq] at hbDec
                              have hhiNeg : hiSat bOpt (-z) := by
                                rw [← hbDec]
                                cases hlo : loO with
                                | none => trivial
                                | some l =>
                                  rw [hlo] at hloS; dsimp only [loSat] at hloS
                                  exact Rat.neg_le_neg hloS
                              have hf := hFenc (-v - f64ValRat ln) (-z)
                                (by rw [← gln]
                                    exact Rat.le_trans (r_sub_le (Rat.neg_le_neg hv1) Rat.le_refl)
                                      hbcLe)
                                (haNle z hzle hhiS) hhiNeg
                              have hsq : ratSq (-z) = ratSq z := by
                                unfold ratSq; rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
                              rw [hsq, grh] at hf; exact r_coord_neg_rearr hf
                          · tactic => exact hPinf
                      clear hJ
                      sym =>
                        fsteps_nogrp
                        · tactic =>
                            have hltH : fcmpLeaf .lt .d hjW 0#64 = true := by rw [← ghi]; assumption
                            rcases decodeHiBound_cases hhiDec with ⟨hhF, hhE⟩ | ⟨hpi, _⟩
                            · have hneg := (fcmpLeaf_lt_zero_iff hhF).mp hltH
                              have hnf : f64IsFinite (hjW ^^^ 0x8000000000000000#64) = true := by
                                rwa [f64IsFinite_fneg]
                              refine ⟨by rw [ghi]; exact hnf,
                                by rw [ghi, f64ValRat_neg]; exact r_neg_nn (Rat.le_of_lt hneg),
                                fun z _ hhiS => ?_⟩
                              rw [ghi, f64ValRat_neg]; rw [hhE] at hhiS; exact Rat.neg_le_neg hhiS
                            · exfalso; rw [hpi] at hltH; exact absurd hltH (by decide)
                        · tactic =>
                            exact ⟨f64IsFinite_zero, by rw [f64ValRat_zero']; decide,
                              fun z hz _ => by rw [f64ValRat_zero']; exact r_neg_nn hz⟩
                  · tactic =>
                      intro ht
                      have hnF : fcmpLeaf .le .d lj 0#64 = false := by rw [← glo]; assumption
                      rw [hnF] at ht; cases ht
          clear hJ
          sym =>
            fsteps_nogrp
            · fstep
              ftactic =>
                have hJap : ∀ aPos : BitVec 64,
                    (f64IsFinite aPos = true ∧ 0 ≤ f64ValRat aPos ∧
                     ∀ z : Rat, 0 ≤ z → loSat loO z → f64ValRat aPos ≤ z) →
                    J (aPos, ()) mem := by
                  intro aPos ⟨haPF, haPNN, haPle⟩; apply hJ (aPos, ()) mem
                  sym =>
                    fsteps_nogrp; fcall hSubHi; rename_i barCp hBarCp
                    fsteps_nogrp; fcall hHalf; rename_i psiP hPsiP; fsteps_nogrp
                    · tactic =>
                        intro _
                        have hpsiPF := (f64IsFinite_iff_expMask psiP).mpr (by assumption)
                        refine ⟨hpsiPF, fun v z hv2 hzge hloS hhiS => ?_⟩
                        obtain ⟨hbcF, _, _, _, _, bOpt, hbDec, hFenc⟩ := hPsiP hpsiPF
                        obtain ⟨_, _, hbcLe⟩ := hBarCp hbcF
                        rw [ghi, hhiDec, Option.some.injEq] at hbDec
                        have hf := hFenc (v - f64ValRat lp) z
                          (by rw [← glp]; exact Rat.le_trans (r_sub_le hv2 Rat.le_refl) hbcLe)
                          (haPle z hzge hloS) (hbDec ▸ hhiS)
                        rw [grh] at hf; exact r_coord_pos_rearr hf
                    · tactic => exact hPinf
                clear hJ
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have hgtL : fcmpLeaf .gt .d lj 0#64 = true := by rw [← glo]; assumption
                      rcases decodeLoBound_cases hloDec with ⟨hlF, hlE⟩ | ⟨hni, _⟩
                      · have hpos := (fcmpLeaf_gt_zero_iff hlF).mp hgtL
                        refine ⟨by rw [glo]; exact hlF, by rw [glo]; exact Rat.le_of_lt hpos,
                          fun z _ hloS => ?_⟩
                        rw [glo]; rw [hlE] at hloS; exact hloS
                      · exfalso; rw [hni] at hgtL; exact absurd hgtL (by decide)
                  · tactic =>
                      exact ⟨f64IsFinite_zero, by rw [f64ValRat_zero']; decide,
                        fun z hz _ => by rw [f64ValRat_zero']; exact hz⟩
            · tactic =>
                intro ht
                have hpF : fcmpLeaf .ge .d hjW 0#64 = false := by rw [← ghi]; assumption
                rw [hpF] at ht; cases ht

/-! ## 3. `bwen_ds_group_is_pure_wp`, `bwen_ds_screen_coord_bwen_wp`, `bwen_ds_bwen_col_finish_wp`
-/

public theorem bwen_ds_group_is_pure_wp (Γ : Env) :
    ∀ xs m Q X, bwenDsGroupIsPureSpec xs m Q X →
      Func.wp Γ bwen_ds_group_is_pure_body xs m Q X := by
  rintro ⟨probPtr, g0, g1, ⟨⟩⟩ mem Q X ⟨ps, pb, R, hm, hMeta, hg01, hg1p, hQ⟩
  dsimp only [Func.wp, bwen_ds_group_is_pure_body]
  obtain ⟨hpM, _, _, hrhoL, hloL, hhiL⟩ := meta_col_lens hMeta
  obtain ⟨R', hmU⟩ := probMem_pure_view hm
  clear hm hMeta R
  have hRetF : Q (false, ()) mem := hQ false (fun h => nomatch h)
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_same (ts := [i64])
        (fun (j, ()) => g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
          ∀ (P : UnifiedProb), ValidatedProb ps pb P →
            ∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < j.toNat →
              P.rho k = 0 ∧ P.lo k = none ∧ P.hi k = none)
        (fun (j, ()) => g1.toNat - j.toNat)
        (fun J1 hJ1 => by sym => fsteps_nogrp; tactic =>
          exact ⟨Nat.le_refl _, hg01, fun _ _ _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩)
        (fun J1 (j, ()) hinv1 ih1 => ?_)
      rcases hinv1 with ⟨hjLo, hjHi, hPure⟩
      sym =>
        fsteps_nogrp
        all_goals ftactic => try exact hRetF
        · tactic =>
            have hjLt : j.toNat < g1.toNat := by assumption
            have hj1 := bv64_add1_toNat j
              (Nat.lt_of_le_of_lt (Nat.le_trans hjLt (Nat.le_trans hg1p hpM)) (by decide))
            rw [hj1]; exact Nat.sub_lt_sub_left hjLt (Nat.lt_succ_self _)
        · tactic =>
            have hjLt : j.toNat < g1.toNat := by assumption
            have hjLtP : j.toNat < ps.p.toNat := Nat.lt_of_lt_of_le hjLt hg1p
            have hj1 := bv64_add1_toNat j
              (Nat.lt_of_le_of_lt (Nat.le_trans hjLtP hpM) (by decide))
            refine ⟨hj1 ▸ Nat.le_trans hjLo (Nat.le_succ _), hj1 ▸ hjLt,
              fun P hVal k hk1 hk2 => ?_⟩
            rw [hj1] at hk2
            by_cases hkj : k.val < j.toNat
            · exact hPure P hVal k hk1 hkj
            · have hkeq : k.val = j.toNat := eq_of_lt_succ_not_lt hk2 hkj
              have hCj := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k
              have hjRh : j.toNat < pb.rhoWs.length := hrhoL ▸ hjLtP
              have hjLoW : j.toNat < pb.loWs.length := hloL ▸ hjLtP
              have hjHiW : j.toNat < pb.hiWs.length := hhiL ▸ hjLtP
              have grh := getElem_eq_getD pb.rhoWs 0#64 hjRh hkeq.symm
              have glo := getElem_eq_getD pb.loWs 0#64 hjLoW hkeq.symm
              have ghi := getElem_eq_getD pb.hiWs 0#64 hjHiW hkeq.symm
              have hrho0 : P.rho k = 0 := by
                rw [← hCj.2.2.2.2.2.1]
                by_cases h0 : f64ValRat (pb.rhoWs.getD k.val 0#64) = 0
                · exact h0
                · exfalso
                  have hne := (fcmpLeaf_ne_zero_iff hCj.2.2.2.2.1).mpr h0
                  have hf : fcmpLeaf .ne .d (pb.rhoWs.getD k.val 0#64) 0#64 = false :=
                    grh ▸ by assumption
                  exact Bool.false_ne_true (hf.symm.trans hne)
              have hloN : P.lo k = none := by
                rcases decodeLoBound_cases hCj.2.2.2.2.2.2.1 with ⟨hf, _⟩ | ⟨_, hne⟩
                · exfalso; exact absurd (glo ▸ by assumption) ((f64IsFinite_iff_expMask _).mp hf)
                · exact hne
              have hhiN : P.hi k = none := by
                rcases decodeHiBound_cases hCj.2.2.2.2.2.2.2 with ⟨hf, _⟩ | ⟨_, hne⟩
                · exfalso; exact absurd (ghi ▸ by assumption) ((f64IsFinite_iff_expMask _).mp hf)
                · exact hne
              exact ⟨hrho0, hloN, hhiN⟩
        · tactic =>
            have hjEq : j.toNat = g1.toNat := by
              first
              | exact Nat.le_antisymm hjHi (by assumption)
              | exact Nat.le_antisymm hjHi (Nat.not_lt.mp (by assumption))
            exact hQ true fun _ P hVal k hk1 hk2 => hPure P hVal k hk1 (hjEq.symm ▸ hk2)

public theorem bwen_ds_screen_coord_bwen_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec) :
    ∀ xs m Q X, bwenDsScreenCoordBwenSpec xs m Q X →
      Func.wp Γ bwen_ds_screen_coord_bwen_body xs m Q X := by
  rintro ⟨probPtr, j, vLo, vHi, cnHi, outPtr, ⟨⟩⟩ mem Q X ⟨ps, pb, out0, R, hm, hMeta, hjLt, hQ⟩
  dsimp only [Func.wp, bwen_ds_screen_coord_bwen_body]
  obtain ⟨_, hlpL, hlnL, hrhoL, hloL, hhiL⟩ := meta_col_lens hMeta
  obtain ⟨R', hmU⟩ := probMem_out_coord_view hm
  clear hm hMeta R
  have hRetAny : ∀ r : BitVec 8, Q (r, ()) mem := hQ
  sym =>
    fsteps_nogrp
    · fsteps; all_goals tactic => exact hRetAny _
    · fstep
      ftactic =>
        have hJact1 : J () mem := by apply hJ () mem; sym => fsteps; tactic => exact hRetAny _
        clear hJ
        sym =>
          fsteps_nogrp
          all_goals ftactic => try exact hRetAny _
          · fcall hMulHi; rename_i delta _; fsteps_nogrp
            fcall hSubLo; rename_i vloS _; fsteps_nogrp
            fcall hAddHi; rename_i vhiS _; fsteps_nogrp; fstep
            ftactic =>
              have hJact2 : J () mem := by apply hJ () mem; sym => fsteps; tactic => exact hRetAny _
              clear hJ
              sym =>
                fsteps_nogrp; fstep
                ftactic =>
                  have hJafterZero : J () mem := by
                    apply hJ () mem
                    sym =>
                      fsteps_nogrp; fstep
                      ftactic =>
                        have hJafterLo : J () mem := by
                          apply hJ () mem
                          sym =>
                            fsteps
                            all_goals ftactic =>
                              first
                              | (guard_target = Q _ mem; exact hRetAny _)
                              | (sym =>
                                  fcall hMulHi; rename_i _ _; fsteps
                                  fcall hAddHi; rename_i _ _; fsteps
                                  all_goals tactic => exact hRetAny _)
                        clear hJ
                        sym =>
                          fsteps
                          all_goals ftactic =>
                            first
                            | (guard_target = Q _ mem; exact hRetAny _)
                            | (guard_target = J () mem; exact hJafterLo)
                            | (sym =>
                                fcall hMulLo; rename_i _ _; fsteps
                                fcall hAddLo; rename_i _ _; fsteps
                                all_goals tactic => first | exact hRetAny _ | exact hJafterLo)
                  clear hJ
                  sym =>
                    fsteps
                    all_goals tactic => first | exact hRetAny _ | exact hJafterZero

public theorem bwen_ds_bwen_col_finish_wp (Γ : Env)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hEnc : Γ.Has "bwen_ds_enclose_col" bwenDsEncloseColSpec)
    (hCoord : Γ.Has "bwen_ds_coord_conj_hi" bwenDsCoordConjHiSpec)
    (hScr : Γ.Has "bwen_ds_screen_coord_bwen" bwenDsScreenCoordBwenSpec) :
    ∀ xs m Q X, bwenDsBwenColFinishSpec xs m Q X →
      Func.wp Γ bwen_ds_bwen_col_finish_body xs m Q X := by
  rintro ⟨probPtr, j, s, a2, thetaPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, thetaWs, out0, ab, R, hm, hMeta, hCtx, hjLt, hCol, _, hCacheL, hScrL,
     ⟨_, _, _, hSerr, hXerr⟩, hQ⟩
  dsimp only [Func.wp, bwen_ds_bwen_col_finish_body]
  have hn58 : ps.n.toNat < 2 ^ 58 := Nat.lt_of_le_of_lt hMeta.2.1 (by decide)
  have hthL : thetaWs.length = ps.n.toNat := hCtx.1
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call rfl (hEnc _ mem _ X ⟨out0,
        ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ DsAuxMem out0 ab ⋆ R,
        fperm% hm, fun cn out1 m1 hme1 _ _ _ hm1 hcn => ?_⟩)
      have hm1U : (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
          BwenDsOutMem outPtr out1 ⋆ DsAuxMem out0 ab ⋆ R) m1 := fperm% hm1
      clear hm hm1 hEnc
      sym =>
        fsteps_nogrp; fstep
        ftactic =>
          have hJafterCn : ∀ (cj1 : BitVec 64),
              (f64IsFinite cj1 = true →
                ∀ (P : UnifiedProb), ValidatedProb ps pb P → ∀ (hj : j.toNat < P.p) (z : Rat),
                  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
                  loSat (P.lo ⟨j.toNat, hj⟩) z → hiSat (P.hi ⟨j.toNat, hj⟩) z →
                  P.xtVec θ ⟨j.toNat, hj⟩ * z ≤ P.penCoord ⟨j.toNat, hj⟩ z + f64ValRat cj1) →
              J (cj1, ()) m1 := by
            intro cj1 hcj1; apply hJ (cj1, ()) m1; clear hCtx hSerr hXerr hcn
            sym =>
              fsteps_nogrp; fstep
              ftactic =>
                have hJafterFb : ∀ (cj2 : BitVec 64) (out2 : BwenDsOutStruct) (m2 : Mem 64),
                    DsOutMetaEq out2 out0 →
                    (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                      BwenDsOutMem outPtr out2 ⋆ DsAuxMem out0 ab ⋆ R) m2 →
                    (f64IsFinite cj2 = true →
                      ∀ (P : UnifiedProb), ValidatedProb ps pb P →
                        ∀ (hj : j.toNat < P.p) (z : Rat),
                          let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
                          loSat (P.lo ⟨j.toNat, hj⟩) z → hiSat (P.hi ⟨j.toNat, hj⟩) z →
                          P.xtVec θ ⟨j.toNat, hj⟩ * z ≤
                            P.penCoord ⟨j.toNat, hj⟩ z + f64ValRat cj2) →
                    J (cj2, ()) m2 := by
                  intro cj2 out2 m2 hme2 hm2 hcj2; apply hJ (cj2, ()) m2
                  clear hDot hCoord hCol hn58 hthL hme1 hm1U cj1 hcj1
                  sym =>
                    fsteps_nogrp; fstep
                    ftactic =>
                      have hJafterCache : ∀ (abC : DsAuxBufs) (mC : Mem 64),
                          abC.s4Ws = ab.s4Ws → abC.a2Ws = ab.a2Ws →
                          abC.vloWs.length = ab.vloWs.length → abC.vhiWs.length = ab.vhiWs.length →
                          abC.cnWs.length = ab.cnWs.length → abC.scrBs = ab.scrBs →
                          (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                            BwenDsOutMem outPtr out2 ⋆ DsAuxMem out0 abC ⋆ R) mC →
                          J () mC := by
                        intro abC mC hs4E ha2E hv1L hv2L hcnL hscrE hmC; apply hJ () mC
                        clear hCacheL hm2
                        by_cases hs0 : out0.pScreenOut = 0#64
                        · have hs0' : out2.pScreenOut = 0#64 := hme2.2.2.2.2.2.2.2.2.1.trans hs0
                          obtain ⟨R1, hmCU⟩ := focus_out_cell 16 (show 16 < 21 by decide) hmC
                          change (cell64 (outPtr + 128#64) out2.pScreenOut ⋆ R1) mC at hmCU
                          sym =>
                            fsteps; tactic =>
                              exact hQ cj2 out2 abC mC hme2 hs4E ha2E hv1L hv2L hcnL
                                (by rw [hscrE]) (by rw [dsAuxMem_eq_of_metaEq hme2]; exact hmC) hcj2
                        · have hsNe : out2.pScreenOut ≠ 0#64 := fun h =>
                            hs0 (hme2.2.2.2.2.2.2.2.2.1.symm.trans h)
                          obtain ⟨hBaseLe, hIdxLt⟩ := hScrL hs0
                          have hBaseEq : out2.screenBase = out0.screenBase := hme2.2.2.2.2.2.2.2.2.2
                          have hSubToNat : (j - out2.screenBase).toNat = j.toNat -
                              out0.screenBase.toNat := by
                            rw [hBaseEq, BitVec.toNat_sub_of_le (BitVec.le_def.mpr hBaseLe)]
                          obtain ⟨Raux, hAuxScr⟩ := dsAuxMem_split_scr hme2 hs0 (ab := abC)
                          obtain ⟨R1, hmCU⟩ := focus_out_scr_call hmC
                          sym =>
                            fsteps
                            ftactic =>
                              clear hmCU R1
                              refine head_wp_call
                                (vs := (probPtr, j, out2.tmp_lo, out2.tmp_hi, cn, outPtr, ())) rfl
                                (hScr (probPtr, j, out2.tmp_lo, out2.tmp_hi, cn, outPtr, ()) mC _ X
                                  ⟨ps, pb, out2,
                                    array64 thetaPtr thetaWs ⋆ DsAuxMem out0 abC ⋆ R,
                                    fperm% hmC, hMeta, hjLt, fun sc => ?_⟩)
                              obtain ⟨Rout, hOutS⟩ := outMem_split_scr outPtr out2
                              have hmS : (cell64 (outPtr + 128#64) out2.pScreenOut ⋆
                                  cell64 (outPtr + 136#64) out2.screenBase ⋆
                                  cell64 (outPtr + 152#64) out2.screenedCount ⋆
                                  array (t := i8) out2.pScreenOut abC.scrBs ⋆
                                  (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                                    Rout ⋆ Raux ⋆ R)) mC := by
                                rw [hOutS out2.screenedCount, ← dsAuxMem_eq_of_metaEq hme2,
                                  hAuxScr abC rfl rfl rfl rfl rfl] at hmC
                                exact fperm% hmC
                              clear hmC
                              let abF := { abC with
                                scrBs := abC.scrBs.set (j.toNat - out0.screenBase.toNat) sc }
                              sym =>
                                fsteps
                                · tactic =>
                                    let outF : BwenDsOutStruct :=
                                      { out2 with screenedCount := out2.screenedCount + 1#64 }
                                    have hmeF : DsOutMetaEq outF out0 := hme2
                                    refine hQ cj2 outF abF _ hmeF hs4E ha2E hv1L hv2L hcnL
                                      (by simp [abF, hscrE]) ?_ hcj2
                                    rw [dsAuxMem_eq_of_metaEq hmeF, ← dsAuxMem_eq_of_metaEq hme2,
                                      hAuxScr abF rfl rfl rfl rfl rfl,
                                      hOutS (out2.screenedCount + 1#64)]
                                    dsimp only [abF]; rw [← hSubToNat]; framecalc
                                · tactic =>
                                    refine hQ cj2 out2 abF _ hme2 hs4E ha2E hv1L hv2L hcnL
                                      (by simp [abF, hscrE]) ?_ hcj2
                                    rw [hAuxScr abF rfl rfl rfl rfl rfl, hOutS out2.screenedCount]
                                    dsimp only [abF]; rw [← hSubToNat]; framecalc
                      clear hJ
                      by_cases hc0 : out0.pCacheVlo = 0#64
                      · have hc0' : out2.pCacheVlo = 0#64 := hme2.2.2.2.2.2.1.trans hc0
                        obtain ⟨R1, hm2U⟩ := focus_out_cell 13 (show 13 < 21 by decide) hm2
                        change (cell64 (outPtr + 104#64) out2.pCacheVlo ⋆ R1) m2 at hm2U
                        sym =>
                          fsteps
                          tactic => exact hJafterCache ab m2 rfl rfl rfl rfl rfl rfl hm2
                      · have hcNe : out2.pCacheVlo ≠ 0#64 := fun h =>
                          hc0 (hme2.2.2.2.2.2.1.symm.trans h)
                        obtain ⟨hv1L, hv2L, hcnL⟩ := hCacheL hc0
                        obtain ⟨Rout, hOutC⟩ := outMem_split_cache outPtr out2
                        obtain ⟨Raux, hAuxCache⟩ := dsAuxMem_split_cache hme2 hc0 (ab := ab)
                        have hm2U : (cell64 (outPtr + 32#64) out2.tmp_lo ⋆
                            cell64 (outPtr + 40#64) out2.tmp_hi ⋆
                            cell64 (outPtr + 104#64) out2.pCacheVlo ⋆
                            cell64 (outPtr + 112#64) out2.pCacheVhi ⋆
                            cell64 (outPtr + 120#64) out2.pCacheCn ⋆
                            array64 out2.pCacheVlo ab.vloWs ⋆ array64 out2.pCacheVhi ab.vhiWs ⋆
                            array64 out2.pCacheCn ab.cnWs ⋆
                            (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                              Rout ⋆ Raux ⋆ R)) m2 := by
                          rw [hOutC, hAuxCache ab rfl rfl rfl] at hm2; exact fperm% hm2
                        clear hm2
                        sym =>
                          fsteps_nogrp
                          tactic =>
                            let abC : DsAuxBufs :=
                              { ab with vloWs := ab.vloWs.set j.toNat out2.tmp_lo
                                        vhiWs := ab.vhiWs.set j.toNat out2.tmp_hi
                                        cnWs := ab.cnWs.set j.toNat cn }
                            refine hJafterCache abC _ rfl rfl (by simp [abC]) (by simp [abC])
                              (by simp [abC]) rfl ?_
                            rw [hOutC, hAuxCache abC rfl rfl rfl]; dsimp only [abC]; framecalc
                clear hJ
                sym =>
                  fsteps_nogrp
                  · tactic => exact hJafterFb cj1 out1 m1 hme1 hm1U hcj1
                  · ftactic =>
                      have hcolL : ((pb.xWs.drop (j.toNat * ps.n.toNat)).take ps.n.toNat).length =
                          ps.n.toNat := by
                        have hxL := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.1
                        have h1 : j.toNat * ps.n.toNat + ps.n.toNat ≤ pb.xWs.length := by
                          rw [hxL, Nat.mul_comm j.toNat, ← Nat.mul_succ]
                          exact Nat.mul_le_mul_left _ hjLt
                        exact List.length_take_of_le
                          (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' h1)
                      obtain ⟨R1, hmP⟩ := focus_prob_nx hm1U
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          clear hmP R1
                          obtain ⟨Rrest, hsp⟩ := bwenDsOutMem_split_tmp_ex outPtr out1
                          have hmDot : (cell64 (outPtr + 32#64) out1.tmp_lo ⋆
                              cell64 (outPtr + 40#64) out1.tmp_hi ⋆
                              (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                               Rrest ⋆ DsAuxMem out0 ab ⋆ R)) m1 := by
                            rw [hsp out1.tmp_lo out1.tmp_hi] at hm1U; exact fperm% hm1U
                          clear hm1U
                          refine head_wp_call
                            (vs := (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, outPtr + 32#64,
                              outPtr + 40#64, ())) rfl
                            (hDot _ m1 _ X
                              ⟨(pb.xWs.drop (j.toNat * ps.n.toNat)).take ps.n.toNat, thetaWs,
                               out1.tmp_lo, out1.tmp_hi, _, hmDot,
                               fun mR hmR =>
                                 ⟨probMem_col1_slice_meta
                                    (R := array64 thetaPtr thetaWs ⋆ Rrest ⋆ DsAuxMem out0 ab ⋆ R)
                                    (fperm% hmR) hMeta hjLt,
                                  ⟨ProbMem probPtr ps pb ⋆ Rrest ⋆ DsAuxMem out0 ab ⋆ R,
                                   fperm% hmR⟩⟩,
                               hcolL, hthL, hn58, fun okD lo' hi' mD hmD hokD => ?_⟩)
                          let outD : BwenDsOutStruct := { out1 with tmp_lo := lo', tmp_hi := hi' }
                          have hmeD : DsOutMetaEq outD out0 := hme1
                          have hmDFull : (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                              BwenDsOutMem outPtr outD ⋆ DsAuxMem out0 ab ⋆ R) mD := by
                            rw [hsp lo' hi']; exact fperm% hmD
                          obtain ⟨Rout, hOutE⟩ := outMem_split_tmp_err outPtr outD
                          have hmDU : (cell64 (outPtr + 32#64) outD.tmp_lo ⋆
                              cell64 (outPtr + 40#64) outD.tmp_hi ⋆
                              cell64 (outPtr + 160#64) outD.errCode ⋆
                              (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆
                               Rout ⋆ DsAuxMem out0 ab ⋆ R)) mD := by
                            rw [hOutE outD.errCode] at hmDFull; exact fperm% hmDFull
                          clear hmD hmDot hDot hsp
                          cases okD
                          · clear hmDFull
                            sym =>
                              fsteps_nogrp
                              tactic =>
                                let outE := { outD with errCode := bwenErrDualNonfin }
                                have hmeE : DsOutMetaEq outE out0 := hmeD
                                refine hQ ivPInfBits outE ab _ hmeE rfl rfl rfl rfl rfl rfl ?_
                                  (fun h => by rw [f64IsFinite_pinf] at h; cases h)
                                rw [dsAuxMem_eq_of_metaEq hmeE, hOutE bwenErrDualNonfin]
                                dsimp only [bwenErrDualNonfin]; fperm
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine head_wp_call
                                (vs := (probPtr, j, outD.tmp_lo, outD.tmp_hi, ())) rfl
                                (hCoord (probPtr, j, outD.tmp_lo, outD.tmp_hi, ()) mD _ X
                                  ⟨ps, pb, array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr outD ⋆
                                    DsAuxMem out0 ab ⋆ R, fperm% hmDFull,
                                   hMeta, hjLt, hCol, fun cj2 hcj2 => ?_⟩)
                              sym =>
                                fsteps_nogrp
                                · tactic =>
                                    refine hJafterFb cj2 outD mD hmeD hmDFull
                                      fun hcj2F P hVal hj z hloS hhiS => ?_
                                    obtain ⟨_, _, _, hloLe, hhiGe⟩ := hokD rfl
                                    rw [dot_xSlice_eq_xtVec hVal hj] at hloLe hhiGe
                                    exact (hcj2 hcj2F).2.2 P hVal hj _ z hloLe hhiGe hloS hhiS
                                · tactic =>
                                    let outE := { outD with errCode := bwenErrDualInfeas }
                                    have hmeE : DsOutMetaEq outE out0 := hmeD
                                    refine hQ ivPInfBits outE ab _ hmeE rfl rfl rfl rfl rfl rfl ?_
                                      (fun h => by rw [f64IsFinite_pinf] at h; cases h)
                                    rw [dsAuxMem_eq_of_metaEq hmeE, hOutE bwenErrDualInfeas]
                                    dsimp only [bwenErrDualInfeas]; fperm
          clear hJ
          obtain ⟨R1, hm1Out⟩ := focus_out_tmp hm1U
          sym =>
            fsteps_nogrp
            · ftactic =>
                clear hm1Out R1
                have hcnF := (f64IsFinite_iff_expMask cn).mpr (by assumption)
                obtain ⟨_, _, hcnNN, hBd⟩ := hcn hcnF
                obtain ⟨errHi, _, hcaSq, herrLe, hloLe, hhiGe⟩ := hBd hCtx.2.2.2.1 hCtx.2.2.2.2.2.1
                have hEnc := ds_cs_dot_enclose hCtx hcnF hcnNN hSerr hXerr hcaSq herrLe hloLe hhiGe
                refine head_wp_call (vs := (probPtr, j, out1.tmp_lo, out1.tmp_hi, ())) rfl
                  (hCoord (probPtr, j, out1.tmp_lo, out1.tmp_hi, ()) m1 _ X
                    ⟨ps, pb, array64 thetaPtr thetaWs ⋆ BwenDsOutMem outPtr out1 ⋆
                      DsAuxMem out0 ab ⋆ R, fperm% hm1U,
                     hMeta, hjLt, hCol, fun cj1 hcj1 => ?_⟩)
                sym =>
                  fsteps_nogrp
                  tactic =>
                    intro hcj1F P hVal hj z hloS hhiS
                    dsimp only at hEnc
                    rw [dot_xCol_eq_xtVec hVal hj] at hEnc
                    exact (hcj1 hcj1F).2.2 P hVal hj _ z hEnc.1 hEnc.2 hloS hhiS
            · tactic =>
                intro h; change f64IsFinite ivPInfBits = true at h
                rw [f64IsFinite_pinf] at h; cases h

#assert_std3 bwen_ds_half_conj_hi_wp
#assert_std3 bwen_ds_coord_conj_hi_wp
#assert_std3 bwen_ds_group_is_pure_wp
#assert_std3 bwen_ds_screen_coord_bwen_wp
#assert_std3 bwen_ds_bwen_col_finish_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualShard.ConjAndScreen
